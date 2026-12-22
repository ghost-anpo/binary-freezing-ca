import Binary.Protocol
namespace BinaryCA
open Classical
noncomputable section
variable {k n : ℕ}

def owner (x : ℤ) := decide (x > 0)
def edge (s : Bool) : ℤ := if s then 1 else 0

@[simp] theorem owner_edge (s : Bool) : owner (edge s) = s := by cases s <;> decide

abbrev Patch (k n : ℕ) := {y : Row k // valid n 0 y}

def number (y : Patch k n) : Fin k → Fin (2*n+1) :=
  fun i => ⟨(y.val i + (n : ℤ)).toNat, by have := y.property i; omega⟩

theorem number_inj : Function.Injective (number (k := k) (n := n)) := by
  intro a b h
  apply Subtype.ext; funext i
  have e := congrArg Fin.val (congrFun h i)
  have := a.property i
  have := b.property i
  simp only [number] at e
  omega

instance patchFinite : Fintype (Patch k n) := Fintype.ofInjective _ number_inj

abbrev Port (k n : ℕ) := Bool × Patch k n
abbrev Leftover (k n : ℕ) := Finset (Port k n)
abbrev Log (k : ℕ) := Bool → ℕ → Row k → Prop

theorem ports_bound : Fintype.card (Port k n) ≤ 2 * (2*n+1)^k := by
  have h := Fintype.card_le_of_injective _ (number_inj (k := k) (n := n))
  simpa [Port, Fintype.card_fun] using Nat.mul_le_mul_left 2 h

def Good (a b : Field k) (R : Leftover k n) (L : Log k) : Prop :=
  ∀ (p : Port k n) (t : ℕ), t ≤ n → valid n t p.2.val →
    (L p.1 t p.2.val ↔ p ∉ R ∧ run (input n a b) t (edge p.1) p.2.val)

def pick (a b : Field k) (s : Bool) := if s then b else a

/-- Trial run on one's own half, reading only the public log across the cut. -/
def trial (n : ℕ) (L : Log k) (s : Bool) (a : Field k) : ℕ → Field k
  | 0 => input n a a
  | t+1 => step fun x y => if owner x = s then trial n L s a t x y else L (owner x) t y

def pending (R : Leftover k n) (L : Log k) (s : Bool) (a : Field k)
    (t : ℕ) (p : Port k n) : Prop :=
  p ∈ R ∧ p.1 = s ∧ valid n t p.2.val ∧ trial n L s a t (edge s) p.2.val

def quiet (a b : Field k) (R : Leftover k n) (L : Log k) (t : ℕ) : Prop :=
  ∀ s r p, r < t → ¬pending R L s (pick a b s) r p

theorem correct_until {a b : Field k} {R : Leftover k n} {L : Log k}
    (g : Good a b R L) (t : ℕ) (ht : t ≤ n) (hq : quiet a b R L t)
    (s : Bool) (x : ℤ) (y : Row k) (hx : owner x = s) (hy : valid n t y) :
    trial n L s (pick a b s) t x y = run (input n a b) t x y := by
  induction t generalizing s x y with
  | zero =>
    subst s
    by_cases h : x ≤ 0
    · simp [run, trial, input, pick, owner, h, not_lt.mpr h]
    · simp [run, trial, input, pick, owner, h, lt_of_not_ge h]
  | succ t ih =>
    have prev := ih (by omega) (fun u r p hr => hq u r p (by omega))
    let f : Field k := fun z v =>
      if owner z = s then trial n L s (pick a b s) t z v else L (owner z) t v
    have same (z : ℤ) (v : Row k) (hz : x-1 ≤ z ∧ z ≤ x+1) (hv : valid n t v) :
        f z v = run (input n a b) t z v := by
      unfold f
      split
      · rename_i e; exact prev s z v e hv
      · rename_i he
        have ez : edge (owner z) = z := by
          subst s; simp only [edge,owner,decide_eq_true_eq] at *
          split <;> simp_all <;> omega
        let p : Port k n := (owner z, ⟨v, fun i => by have := hv i; omega⟩)
        have hl := g p t (by omega) hv
        change L (owner z) t v ↔ p ∉ R ∧ run _ t (edge (owner z)) v at hl
        rw [ez] at hl
        apply propext
        rw [hl]
        refine and_iff_right_of_imp fun live hmem => hq (owner z) t p (by omega) ?_
        refine ⟨hmem,rfl,hv,?_⟩
        rw [prev _ _ _ (owner_edge _) hv,ez]
        exact live
    change step f x y = step (run (input n a b) t) x y
    unfold step
    rw [same x y (by omega) hy.earlier, same (x-1) y (by omega) hy.earlier,
        same (x+1) y (by omega) hy.earlier]
    congr 2
    apply propext; apply exists_congr; intro i
    rw [same x _ (by omega) (hy.shift i (-1) (.inl rfl)),
        same x _ (by omega) (hy.shift i 1 (.inr rfl))]
end
end BinaryCA
