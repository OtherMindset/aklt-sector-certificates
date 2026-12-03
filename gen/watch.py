#!/usr/bin/env python3
# watch.py LIMIT_MB TIMEOUT_S cmd...  : run cmd, kill it if RSS of process tree exceeds LIMIT_MB or time exceeds TIMEOUT_S
import sys, subprocess, time, os, signal
lim = int(sys.argv[1]) * 1024; tmo = float(sys.argv[2]); cmd = sys.argv[3:]
p = subprocess.Popen(cmd, start_new_session=True)
t0 = time.time(); killed = None
def tree_rss(pid):
    tot = 0
    try:
        out = subprocess.run(["ps", "-o", "rss=", "--ppid", str(pid), "-p", str(pid)], capture_output=True, text=True).stdout
        pids = subprocess.run(["pgrep", "-g", str(pid)], capture_output=True, text=True).stdout.split()
        for q in pids:
            try:
                for line in open("/proc/%s/status" % q):
                    if line.startswith("VmRSS:"): tot += int(line.split()[1])
            except Exception: pass
    except Exception: pass
    return tot
while p.poll() is None:
    time.sleep(0.5)
    if tree_rss(p.pid) > lim: killed = "MEMLIMIT"; os.killpg(p.pid, signal.SIGKILL); break
    if time.time() - t0 > tmo: killed = "TIMEOUT"; os.killpg(p.pid, signal.SIGKILL); break
rc = p.wait()
if killed: print("WATCHDOG_KILLED", killed, file=sys.stderr)
sys.exit(rc if rc >= 0 else 128 - rc)
