#!/usr/bin/env python3
"""One command: a VALUE unit `HasCircuitSize n (T.testBit ∘ tableIndex) k ∧ ∀ t, ... → k ≤ t`
(AND/OR/NOT, fan-in two) -> a ready value file.
Usage: mkval.py n T NAME out.lean [--max K] [--seg H] [--seed S] [--work DIR]
NAME is the file's theorem name, e.g. V_meta_127726__k9 (namespace PEqualNP.Outside.NAME); the
`__k<k>` suffix is checked against the k found.  Steps: gennot.py (all rows, LinkN2's enc2) and
CaDiCaL for s = 1, 2, ... until SAT; that s is k.  The SAT model is decoded into a circuit and
replayed on all 2^n rows here; then the s = k - 1 formula is refuted with LRAT and genrow.py --not
writes the lower half; the upper half (explicit circuit, `decide +kernel`) and the value theorem
are appended."""
import os, subprocess, sys
a = sys.argv[1:]
def opt(nm, d):
    if nm in a:
        i = a.index(nm); v = a[i + 1]; del a[i:i + 2]; return v
    return d
kmax = int(opt('--max', '20')); seg = opt('--seg', '60000'); seed = opt('--seed', '2')
work = opt('--work', '.cache/lrat-value')
n_, T_, name, out = a
n, T = int(n_), int(T_)
R = 1 << n
here = os.path.dirname(os.path.abspath(__file__))
os.makedirs(work, exist_ok=True)
FX = f'({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)'
STMT = f'PEqualNP.MetaComplexity.HasCircuitSize {n} (fun x : Fin {n} → Bool => {FX})'
f = [(T >> r) & 1 == 1 for r in range(R)]


def cnf(s):
    p = os.path.join(work, f'v_{n}_{T}_{s}.cnf')
    subprocess.run([sys.executable, os.path.join(here, 'gennot.py'), str(n), str(s), f'T={T}', p],
                   capture_output=True, check=True)
    return p


def decode(s, model):
    """Gates of the SAT model, padding dropped, as (op, srcs) over wires renumbered without pads."""
    A = R + n + s + 2
    val = {int(x) for line in model.splitlines() if line.startswith('v')
           for x in line.split()[1:] if int(x) > 0}
    t = lambda kd, j, x: ((kd * (s + 1) + j) * A + x + 1) in val
    one = lambda kd, j, m: next(x for x in range(m) if t(kd, j, x))
    gates, ren = [], {}
    for j in range(s):
        op, s1, s2 = one(0, j, 4), one(1, j, n + j + 1), one(2, j, n + j + 1)
        if op == 2:  # padding gate: a prefix, never read
            assert not gates
            continue
        w = lambda k: k if k < n else ren[k]
        ren[n + j] = n + len(gates)
        gates.append(('not', [w(s1)]) if op == 3 else (('and', 'or')[op], [w(s1), w(s2)]))
    o = one(6, 0, n + s + 1)
    assert o < n + s, 'constant-false output'
    return gates, (o if o < n else ren[o])


def evalc(gates, o, r):
    w = [(r >> i) & 1 == 1 for i in range(n)]
    for op, src in gates:
        v = [w[i] for i in src]
        w.append(not v[0] if op == 'not' else all(v) if op == 'and' else any(v))
    return w[o]


def solve(p, lrat=None, plain=False):
    cmd = ['cadical', '-q', f'--seed={seed}', p] + (['--plain'] if plain else []) + \
        (['--lrat', '--no-binary', lrat] if lrat else [])
    return subprocess.run(cmd, capture_output=True, text=True)


k = None
for s in range(1, kmax + 1):
    r = solve(cnf(s))
    print(f's={s}: {"SAT" if r.returncode == 10 else "UNSAT" if r.returncode == 20 else r.returncode}',
          file=sys.stderr, flush=True)
    if r.returncode == 10:
        k = s
        try:
            gates, o = decode(s, r.stdout)
        except StopIteration:  # CaDiCaL 3.1 leaves some eliminated variables out of the model
            gates, o = decode(s, solve(cnf(s), plain=True).stdout)
        break
    if r.returncode != 20:
        sys.exit(f'cadical exit {r.returncode}')
if k is None:
    sys.exit(f'no circuit with at most {kmax} gates')
assert len(gates) == k, (len(gates), k)  # a smaller one would have been SAT earlier
assert all(evalc(gates, o, r) == f[r] for r in range(R)), 'decoded circuit is wrong'
assert name.endswith(f'__k{k}'), f'least size is {k}: name the file ..__k{k}'

ns = f'PEqualNP.Outside.{name}'
rows = ','.join(map(str, range(R)))
if k > 1:
    p = cnf(k - 1); lr = os.path.join(work, f'v_{n}_{T}_{k - 1}.lrat')
    if solve(p, lr).returncode != 20:
        sys.exit('s = k - 1 not UNSAT on the LRAT run')
    subprocess.run([sys.executable, os.path.join(here, 'genrow.py'), p, lr, out, ns, n_, str(k - 1),
                    rows, FX, '--not', '--seg', seg], check=True)
    body = open(out, encoding='utf-8').read()
    assert body.endswith(f'end {ns}\n')
    body = body[:-len(f'end {ns}\n')]
else:
    # shortcut: k = 1 has no refutation file; the lower half is left to the hand (t = 0 is a wire).
    sys.exit('k = 1: write the lower half by hand')

G = 'PEqualNP.CircuitLowerBounds.GateOp'
gl = ', '.join(f'⟨{G}.{op}, {src}⟩'.replace("'", '') for op, src in gates)
pat = ' | '.join(['rfl'] * k)
body += f'''/-- The circuit of {k} gates computing the function. -/
def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[{gl}], {o}⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {pat} <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : {STMT} {k} :=
  ⟨w, fint, by decide, by decide +kernel⟩

end {ns}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem {ns} : {STMT} {k} ∧
  ∀ t : ℕ, {STMT} t → {k} ≤ t :=
  ⟨{ns}.upper, {ns}.lower⟩
'''
with open(out, 'w', encoding='utf-8', newline='\n') as fh:
    fh.write(body)
print(f'k={k} written {out}', file=sys.stderr)
