"""Check each printed type and its paired axiom record against the source inventory."""
from pathlib import Path
import re,sys,hashlib
allowed={'propext','Quot.sound','Classical.choice'}
def inventory():
    names=[]
    for f in sorted(Path('.').glob('*.lean')):
        if f.name=='Audit48.lean':continue
        for match in re.finditer(r'^(?:@\[simp\] )?(?:noncomputable )?(?:lemma|theorem|def|inductive) (\w+)', f.read_text(),re.M):
            names.append('P48.'+match.group(1))
    return names+['P48.Walk.nil','P48.Walk.step']
def check(text, locked=True):
    names=inventory()
    if len(set(names))!=107 or len(names)!=107:raise ValueError('inventory')
    i=0
    for name in names:
        key=re.escape(name)
        match=re.compile(r"@?"+key+r" : [^\n]+(?:\n +[^\n]+)*\n'"+key+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\n").match(text,i)
        if not match:raise ValueError('bad type or record '+name)
        axioms=[] if match[1] is None else [x.strip() for x in match[1].split(',')]
        if len(set(axioms))!=len(axioms) or set(axioms)-allowed:raise ValueError('unexpected axioms '+name)
        i=match.end()
    if i!=len(text):raise ValueError('trailing bytes')
    if locked and hashlib.sha256(text.encode()).hexdigest()!=Path('expected.sha256').read_text().strip():
        raise ValueError('type/axiom output differs from pinned baseline')
if __name__=='__main__':
    data=Path(sys.argv[1]).read_bytes().decode('utf-8')
    check(data)
    print('PASS 107 type and axiom records, ordered and byte-matched')
