"""Run from a clean extraction, standard Python, with assertions on."""
import hashlib
import subprocess
import shutil
from pathlib import Path
import tempfile
import sys
import time

if sys.version_info<(3,10) or not __debug__:raise SystemExit("Use Python 3.10+, assertions enabled.")
if sys.argv[1:] not in ([],['--python'],['--small']):raise SystemExit("python3 -B replay.py [--small|--python]")
here=Path(__file__).resolve().parent
start=time.monotonic()
for line in (here/'SHA256SUMS').read_text().splitlines():
    sha,filename=line.split('  ',1)
    if hashlib.sha256((here/filename).read_bytes()).hexdigest()!=sha:
        raise SystemExit('Hash mismatch in '+filename)
print("All file hashes verified.",flush=True)
number=0

def run(cmd,d,log):
    global number
    out=subprocess.check_output(cmd,cwd=d,text=True,encoding='utf8')
    if out!=(d/log).read_text(encoding='utf8'):
        print(out)
        raise SystemExit('Different output in '+str(d/log))
    number+=1
    print('Passed',d.name+'/'+log,flush=True)

def check(name,log=None,extra=()):
    p=here/(name+'.py')
    run([sys.executable,'-B',p.name,*extra],p.parent,log or p.stem+'.log')

check('lead/distances')
check('lead/returns')
check('lead/winding')
check('dim26_analytic/verify4')
check('dim26_secondopinion/blocks')
check('dim26_secondopinion/walks')
check('dim26_secondopinion/independent')
check('dim26_secondopinion/independent','strict.log',['--strict'])
check('dim26_secondopinion/compare')
check('dim26_hexref/verify_hex')
if '--small' not in sys.argv:
    check('dim26_sqrt/verify')
    check('dim26_sqrt/multigraph')
    check('dim26_base/small_check')
    check('dim26_congreview/arithmetic')
    check('dim26_low/verify_congruence','conic.log')
    check('dim26_low/verify_signed','signed.log')
    check('dim26_signedaudit/audit')
    check('previous/verify')
    check('previous/verify_blocks','blocks.log')
    if '--python' not in sys.argv:
        if not shutil.which('g++'):raise SystemExit('Supply g++ or use --python to omit only the extra C++ enumeration.')
        d=here/'dim26_congreview'
        with tempfile.TemporaryDirectory(dir=here) as tmp:
            program=Path(tmp)/'independent'
            subprocess.run(['g++','-std=c++17','-O2','-Wall','-Wextra','independent.cpp','-o',program],cwd=d,check=True)
            run([program],d,'independent.log')
print('Checks passed:',number,'in %.1f seconds'%(time.monotonic()-start),flush=True)
