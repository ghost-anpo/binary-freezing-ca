import Binary
import Lean.Util.CollectAxioms

/-! Compile with `lake test`. These examples pin the two statements most directly
used in the manuscript. The dependency check below is separate from the proofs. -/

open BinaryCA

example (k n : ℕ) (hn : (2 * (2 * k + 1)) ^ 2 ≤ n) :
    n ^ k * Nat.log 2 n ≤ 4 * (2 * (2 * k + 1)) ^ k * CC k n ∧
    CC k n ≤ 16 * (k + 2) * 3 ^ k * (n ^ k * Nat.log 2 n) :=
  tight k n hn

example {k q n : ℕ} (a b : Word k q) (hn : (2 * k + 1) * q ≤ n) :
    predict n (half a) (half b) ↔ a ≠ b :=
  reduction a b n hn

-- Query the kernel environment directly, independently of the pretty printer.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``BinaryCA.persists, ``BinaryCA.local_run, ``BinaryCA.symmetry,
               ``BinaryCA.Sources.arrival, ``BinaryCA.reduction, ``BinaryCA.Tree.rectangles,
               ``BinaryCA.lower, ``BinaryCA.exchange_ok, ``BinaryCA.upper, ``BinaryCA.tight] do
    let deps ← Lean.collectAxioms decl
    for ax in deps do
      unless allowed.contains ax do
        throwError s!"{decl} depends on unexpected axiom {ax}"
    Lean.logInfo s!"{decl} depends on {deps}"
