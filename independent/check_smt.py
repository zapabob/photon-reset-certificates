"""Cross-check local arithmetic obligations using two different SMT systems.
The generated files are stand-alone QF_LIA queries. This is a secondary
specification check, not a proof of induction or model calibration."""
from pathlib import Path
import importlib.metadata, json, sys
import cvc5, z3
OUT = Path(sys.argv[1])
OUT.mkdir(parents=True, exist_ok=False)
cases = {}
def case(name, variables, constraints, want="unsat"):
    assert name not in cases
    defs = [f"(declare-const {v} Int)\n(assert (>= {v} 0))" for v in variables.split()]
    text = "\n".join(["(set-logic QF_LIA)",*defs,*constraints.strip().splitlines(),"(check-sat)",""])
    (OUT / (name+".smt2")).write_text(text, encoding="ascii", newline="\n")
    solver=z3.SolverFor("QF_LIA")
    solver.from_string(text)
    left=str(solver.check())
    tm = cvc5.TermManager()
    second = cvc5.Solver(tm)
    parser = cvc5.InputParser(second)
    parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6,text,name)
    results=[]
    while True:
        c=parser.nextCommand()
        if c.isNull():break
        out=c.invoke(second,parser.getSymbolManager()).strip()
        if out: results.append(out)
    if results!=[want] or left!=want: raise ValueError((name,left,results,want))
    cases[name]=dict(expected=want,Z3=left,cvc5=results[0])

case("sound", "u v r a b", """
(assert (<= u (+ a r)))
(assert (<= b (+ v r)))
(assert (> u (+ v r r)))
(assert (<= a b))""")
case("complete_corner", "u v r", """
(define-fun a () Int (ite (>= u r) (- u r) 0))
(define-fun b () Int (+ v r))
(assert (<= u (+ v r r)))
(assert (not (and (>= a 0) (<= u (+ a r)) (<= a (+ u r)) (<= b (+ v r)) (<= v (+ b r)) (<= a b))))""")
case("tie", "u v r a b", """
(assert (> r 0))
(assert (= u (+ v r r)))
(assert (= b (+ v r)))
(assert (= a (- u r)))
(assert (= a b))""","sat")
case("correlated", "u v s", """
(assert (= u (+ 2 s)))
(assert (= v (+ 1 s)))
(assert (<= u v))""")
# Dominance m <= n with x <= y at equal counts. Check it after the
# reset choice, before applying the common monotone next-state update.
# The alternative can either reset or skip, represented by f.
choice = """
(assert (<= m n))
(assert (=> (= m n) (<= x y)))
(assert (<= h x))
(assert (<= h y))
(assert (<= h cutoff))
(assert (<= f 1))
(assert (=> (= f 0) (<= y cutoff)))
(define-fun inc () Int (ite (<= x cutoff) 0 1))
(define-fun ga () Int (ite (= inc 1) h x))
(define-fun op () Int (ite (= f 1) h y))
(assert (not (and (<= ga cutoff) (<= (+ m inc) (+ n f))
                  (=> (= (+ m inc) (+ n f)) (<= ga op)))))"""
case("dominance", "m n x y h cutoff f",choice)
case("missing_floor", "m n x y h cutoff f",choice.replace("(assert (<= h y))",""),"sat")
# u0=U(eta), u1=U(chosen), eta1 next floor, U monotonicity on this pair.
case("floor", "u0 u1 eta1", """
(assert (<= u0 u1))
(assert (<= eta1 u0))
(assert (> eta1 u1))""")
report=dict(solvers={"z3":z3.get_version_string(),"cvc5":importlib.metadata.version("cvc5")},results=cases)
(OUT/"report.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n",encoding="ascii",newline="\n")
print(report)
