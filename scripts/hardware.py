"""Read cache geometry without changing scheduling or asking for privileges."""
from pathlib import Path
import platform
import subprocess


def sysctl(key):
    value = subprocess.run(["sysctl", "-n", key], text=True, capture_output=True)
    if value.returncode:
        return None
    text = value.stdout.strip()
    return int(text) if text.isdecimal() else text


def topology():
    if platform.system() == "Darwin":
        levels = []
        for i in range(sysctl("hw.nperflevels") or 0):
            level = {k: sysctl(f"hw.perflevel{i}.{k}") for k in (
                "name", "physicalcpu", "logicalcpu", "l1icachesize", "l1dcachesize",
                "l2cachesize", "cpusperl2")}
            levels.append(level)
        return dict(source="sysctl", lineBytes=sysctl("hw.cachelinesize"),
                    pageBytes=sysctl("hw.pagesize"), levels=levels)
    caches = {}
    for entry in Path("/sys/devices/system/cpu").glob("cpu[0-9]*/cache/index[0-9]*"):
        try:
            item = {key: (entry / key).read_text().strip() for key in
                    ("level", "type", "size", "coherency_line_size", "shared_cpu_list")}
        except OSError:
            continue
        caches[tuple(item.values())] = item
    if caches:
        return dict(source="sysfs", caches=[caches[key] for key in sorted(caches)])
    return dict(source="unavailable")
