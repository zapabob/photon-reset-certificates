"""Build every supplied proof in dependency order and check each named theorem.
Run with Python 3.10+ and the official Lean 4.36.0 release on the PATH.
No network, imports outside this directory, precompiled inputs or elevated rights.
"""
from pathlib import Path
import hashlib, re, os, shutil, sys, subprocess, json, argparse
def need(test, message):
    if not test: raise ValueError(message)
def audit():
    a = argparse.ArgumentParser()
    a.add_argument("fresh", type=Path)
    a.add_argument("--lean", default="lean")
    a.add_argument("--sources", type=Path, help="alternate self-contained Lean source directory")
    opts = a.parse_args()
    target=opts.fresh.resolve()
    target.mkdir(parents=True,exist_ok=False)
    root=opts.sources.resolve() if opts.sources else Path(__file__).resolve().parent
    lean=shutil.which(opts.lean)
    if not lean: raise RuntimeError("Missing Lean 4.36.0")
    env=dict(os.environ,LEAN_PATH=str(target))
    def run(*args):
        p=subprocess.run([lean,*args],cwd=target,capture_output=True,text=True,encoding="utf-8",env=env)
        out=p.stdout.strip()
        with (target/'transcript.txt').open('a',encoding='utf-8',newline='\n') as f:
            f.write('lean '+' '.join(args)+'\n'+p.stdout+p.stderr+'exit '+str(p.returncode)+'\n')
        need(p.returncode==0 and not p.stderr.strip(),p.stderr or out)
        return out.splitlines()
    version=run('--version')[0]
    need('version 4.36.0,' in version and '611c117b' in version,version)
    data={}
    for f in sorted(root.glob('*.lean')):
        raw=f.read_bytes()
        src=raw.decode('utf-8')
        imports=re.findall('^import +([^\\s]+)',src,re.M)
        need(not re.search(r'^\s*(axiom|unsafe|elab|syntax|#eval|run_cmd|macro|partial|initialize|opaque|builtin_initialize)\b|(^|\s)(sorry|admit|native_decide|omega)\s*$',src,re.M),f.name)
        ns=[]; names=[]; entries=[]
        for line in src.splitlines():
            if line.startswith('namespace '): ns.append(line.split()[1])
            if line.startswith('end ') and ns and line.split()[1]==ns[-1]: ns.pop()
            tok=re.match(r'^(?:theorem|lemma) +([^\s:(\[{]+)',line)
            if tok: names.append('.'.join([*ns,tok[1]]))
        need(names,f.name)
        data[f.stem]={'inputs':imports,'sha256':hashlib.sha256(raw).hexdigest(),'names':names}
        (target/f.name).write_bytes(raw)
    need(data,'No Lean modules found')
    done=[]; names=[]
    while len(done)<len(data):
        ready=[m for m,v in data.items() if m not in done and set(v['inputs'])<=set(done)]
        need(ready,'Unknown import or cycle')
        for mod in ready:
            out=run('-j','5','--root=.','-o',mod+'.olean',mod+'.lean')
            for line in out:
                need(line.endswith("does not depend on any axioms"),line)
            names.extend(data[mod]['names']); done.append(mod)
    need(len(names)==len(set(names)),'Reused theorem name')
    queries='\n'.join(['import '+m for m in done]+['#print axioms '+n for n in names])+'\n'
    (target/'FreshAudit.lean').write_text(queries,encoding='utf-8',newline='\n')
    lines=run('-j','5','--root=.','FreshAudit.lean')
    expected=[f"'{n}' does not depend on any axioms" for n in names]
    need(lines==expected,'List or axioms differ from required audit')
    res={'lean':version,'modules':data,'theorems':len(names),'empty_reports':len(lines),'build_order':done}
    (target/'report.json').write_text(json.dumps(res,indent=2,ensure_ascii=False)+'\n',encoding='utf-8',newline='\n')
    print('PASS',len(done),'modules,',len(names),'named theorems and lemmas. All axiom reports empty.')
if __name__=='__main__':audit()
