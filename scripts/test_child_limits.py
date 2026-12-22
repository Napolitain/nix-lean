"""Exercise the actual timeout and RSS monitor inside the package sandbox."""
import os
import signal
import subprocess
import sys
import time
import unittest
from unittest.mock import patch

import nix_oracle as runner


class ChildLimits(unittest.TestCase):
    def child(self, delay):
        # No shell and no host tools. Keep these tests runnable inside nix build.
        code = f"import time; data = bytearray(8*1024**2); time.sleep({delay})"
        return subprocess.Popen([sys.executable, "-ISB", "-c", code], start_new_session=True,
                                stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)

    def wait_for_exit(self, pid):
        # Observe the exit without reaping. Signal 0 only checks the group.
        for _ in range(500):
            try:
                os.killpg(pid, 0)
            except PermissionError:
                return
            time.sleep(0.01)
        self.fail("child did not exit")

    def test_timeout(self):
        with self.child(4) as child:
            self.assertEqual(runner.wait(child, 0.05), (-signal.SIGKILL, "timeout"))

    @unittest.skipUnless(sys.platform == "darwin", "Darwin RSS sampler")
    def test_live_rss(self):
        with self.child(0.5) as child:
            sample = runner.darwin_resident
            with patch.object(runner, "darwin_resident", wraps=sample) as seen:
                self.assertEqual(runner.wait(child, 6), (0, ""))
                seen.assert_called_with(child.pid)

    @unittest.skipUnless(sys.platform == "darwin", "Darwin RSS sampler")
    def test_memory_limit(self):
        with self.child(4) as child, patch.object(runner, "MEMORY", 1 << 20):
            self.assertEqual(runner.wait(child, 6), (-signal.SIGKILL, "memory-limit"))

    @unittest.skipUnless(sys.platform == "darwin", "Darwin RSS sampler")
    def test_exit_during_query(self):
        # The task record can go away while waitpid still reports a live PID.
        proc = unittest.mock.Mock()
        proc.wait.side_effect = [subprocess.TimeoutExpired("test", 0.1), 0]
        with patch.object(runner, "darwin_resident", side_effect=ProcessLookupError):
            self.assertEqual(runner.wait(proc, 1), (0, ""))
        self.assertEqual(proc.wait.call_count, 2)
        self.assertLessEqual(proc.wait.call_args.args[0], 0.05)

    @unittest.skipUnless(sys.platform == "darwin", "Darwin RSS sampler")
    def test_exit_before_kill(self):
        # The child exits by itself with 3, but is reaped only after the grace
        # period. Killing its group then fails with EPERM.
        for sampler, failure in ((OSError, ""), (None, "memory-limit")):
            with self.subTest(failure=failure), subprocess.Popen(
                    [sys.executable, "-ISB", "-c", "raise SystemExit(3)"], start_new_session=True) as child:
                self.wait_for_exit(child.pid)
                late = [subprocess.TimeoutExpired("test", 0.1)] * (2 if sampler else 1)
                proc = unittest.mock.Mock(pid=child.pid)
                proc.wait.side_effect = lambda limit=None: (_ for _ in ()).throw(late.pop()) if late else child.wait(limit)
                with patch.object(runner, "darwin_resident", side_effect=sampler, return_value=runner.MEMORY + 1):
                    self.assertEqual(runner.wait(proc, 1), (3, failure))

    @unittest.skipUnless(sys.platform == "darwin", "Darwin RSS sampler")
    def test_failed_monitor_stops_live_child(self):
        with self.child(4) as child, patch.object(runner, "darwin_resident", side_effect=OSError):
            self.assertEqual(runner.wait(child, 6), (-signal.SIGKILL, "memory-monitor"))


if __name__ == "__main__":
    unittest.main()
