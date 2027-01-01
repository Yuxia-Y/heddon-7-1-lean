"""Run the Lean kernel replay in a fresh process per module to bound memory use."""
from pathlib import Path
import subprocess, re, sys
from concurrent.futures import ThreadPoolExecutor
root=Path(__file__).resolve().parent
modules=re.findall(r'`(Heddon(?:\.\w+)?)', (root/'ReplayCheck.lean').read_text(encoding='utf8').split('def project :')[1].split('def main')[0])
assert len(set(modules))==len(modules)==19
assert set(modules)=={'Heddon'}|{'Heddon.'+p.stem for p in (root/'Heddon').glob('*.lean')}
def one(mod):
    r=subprocess.run(['lean','--run','ReplayCheck.lean',mod],cwd=root,capture_output=True,text=True)
    log=r.stdout+r.stderr
    if r.returncode or 'PANIC' in log or 'PASS ' not in log:
        raise RuntimeError(f'{mod} failed\n{log}')
    return log
if __name__=='__main__':
    jobs=int(sys.argv[1]) if len(sys.argv)>1 else 1
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        for log in ex.map(one,modules):
            print(log.strip(),flush=True)
    print('PASS   all 19 modules')
