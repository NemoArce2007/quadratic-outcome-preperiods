"""Rebuild all seven Lean modules from source, audit the theorem dependencies, rerun checks."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean', default='lean', help='Lean 4.19.0 executable')
    ap.add_argument('--extra', action='store_true', help='include larger independent tests')
    args = ap.parse_args()
    lean = shutil.which(args.lean)
    if not lean:
        raise SystemExit('Lean executable not found. Use --lean /path/to/lean')
    lean = str(Path(lean).resolve())
    version = subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    print(version, flush=True)
    if 'version 4.19.0,' not in version:
        raise SystemExit('This replay targets Lean 4.19.0.')
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        for file in ('Core.lean','Rows.lean','Main.lean','generate.py','generate_table.py','verify.py','lean-toolchain',
                     'Windows.lean','Classes.lean','Mean.lean','Bridge.lean','Kernel.lean'):
            shutil.copy2(ROOT/file,work/file)
        subprocess.run([sys.executable,'generate.py'],check=True,cwd=work)
        if (ROOT/'Rows.lean').read_text(encoding='utf-8') != (work/'Rows.lean').read_text(encoding='utf-8'):
            raise SystemExit('Row proof differs from the regenerated file.')
        print('PASS regenerated Rows.lean',flush=True)
        subprocess.run([sys.executable,'generate_table.py'],check=True,cwd=work)
        if (ROOT/'Classes.lean').read_text(encoding='utf-8') != (work/'Classes.lean').read_text(encoding='utf-8'):
            raise SystemExit('Table differs from regenerated file.')
        print('PASS regenerated Classes.lean',flush=True)
        env = dict(os.environ,LEAN_PATH=str(work))
        report = []
        for name in ('Core','Rows','Main','Bridge','Windows','Classes','Mean'):
            cmd = [lean,'--trust=0','-DwarningAsError=true','-o',name+'.olean',name+'.lean']
            print('Checking',name+'.lean',flush=True)
            run = subprocess.run(cmd,env=env,cwd=work,capture_output=True,encoding='utf-8')
            if run.stdout: print(run.stdout,end='',flush=True)
            if run.stderr: print(run.stderr,end='',file=sys.stderr)
            run.check_returncode()
            report.extend(run.stdout.splitlines())
            if 'warning:' in run.stdout+run.stderr:
                raise SystemExit('Lean warning, please inspect the build.')
        for thm in ('game_rule','result','unbounded','Table.classification','Table.paperTable','Table.corollary4'):
            required = f"'Delay.{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if required not in report:
                raise SystemExit('Unexpected axiom audit for '+thm)
        check = (ROOT/'Examples.lean').read_text(encoding='utf-8')
        audit = ROOT/'scope-v2.md'
        if audit.is_file():
            example = audit.read_text(encoding='utf-8').split('```lean\n')[1].split('```')[0]
            if example.strip() != check.strip():
                raise SystemExit('The audit examples differ from Examples.lean.')
        subprocess.run([lean,'--trust=0','-DwarningAsError=true','--stdin'],input=check,
                       text=True,encoding='utf-8',check=True,cwd=work,env=env)
        print('PASS checked Examples.lean',flush=True)
        subprocess.run([lean,'--trust=0','-DwarningAsError=true','--run','Kernel.lean'],
                       check=True,cwd=work,env=env)
    subprocess.run([sys.executable,str(ROOT/'verify.py')]+(['--extra'] if args.extra else []),check=True)

if __name__=='__main__':
    main()
