"""Exercise the actual timeout and RSS monitor inside the package sandbox."""
import signal
import subprocess
import sys
import unittest
from unittest.mock import patch

import nix_oracle as runner


class ChildLimits(unittest.TestCase):
    def child(self, delay):
        # No shell and no host tools. Keep these tests runnable inside nix build.
        code = f"import time; data = bytearray(8*1024**2); time.sleep({delay})"
        return subprocess.Popen([sys.executable, "-ISB", "-c", code], start_new_session=True,
                                stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)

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
    def test_failed_monitor_stops_live_child(self):
        with self.child(4) as child, patch.object(runner, "darwin_resident", side_effect=OSError):
            self.assertEqual(runner.wait(child, 6), (-signal.SIGKILL, "memory-monitor"))


if __name__ == "__main__":
    unittest.main()
