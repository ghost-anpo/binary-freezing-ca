import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first coordinate is singled out for the cut only. A live bit is a true proposition. -/
namespace BinaryCA
abbrev Row (k : ℕ) := Fin k → ℤ
abbrev Field (k : ℕ) := ℤ → Row k → Prop
variable {k : ℕ}

def move (y : Row k) (i : Fin k) (s : ℤ) : Row k :=
  fun j => y j + if i = j then s else 0

def height (y : Row k) : ℤ := ∑ i, y i

@[simp] theorem height_move (y : Row k) (i : Fin k) (s : ℤ) :
    height (move y i s) = height y + s := by
  simp [height, move, Finset.sum_add_distrib]

@[simp] theorem move_back (y : Row k) (i : Fin k) :
    move (move y i (-1)) i 1 = y := by
  funext j
  by_cases h : i = j <;> simp [move, h]

def step (f : Field k) : Field k := fun x y =>
  f x y ∨ (f (x-1) y ≠ f (x+1) y) ∨
  ∃ i, f x (move y i (-1)) ≠ f x (move y i 1)

def run (f : Field k) : ℕ → Field k
  | 0 => f
  | t+1 => step (run f t)

theorem persists {f : Field k} {x y t u} (h : run f t x y) (le : t ≤ u) :
    run f u x y := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

def valid (n t : ℕ) (y : Row k) : Prop := ∀ i, (y i).natAbs + t ≤ n

theorem valid.earlier {y : Row k} {n t} (h : valid n (t+1) y) : valid n t y :=
  fun i => by have := h i; omega

theorem valid.shift {y : Row k} {n t} (h : valid n (t+1) y) (i : Fin k)
    (s : ℤ) (hs : s = -1 ∨ s = 1) : valid n t (move y i s) := by
  intro j
  have := h j
  unfold move
  split <;> omega

theorem local_run {f g : Field k} {n : ℕ}
    (h : ∀ x y, Int.natAbs x ≤ n → valid n 0 y → f x y = g x y)
    (t : ℕ) (x : ℤ) (y : Row k) (hx : x.natAbs + t ≤ n) (hy : valid n t y) :
    run f t x y = run g t x y := by
  induction t generalizing x y with
  | zero => exact h x y (by omega) hy
  | succ t ih =>
    simp only [run, step]
    have h0 := ih x y (by omega) hy.earlier
    have hl := ih (x-1) y (by omega) hy.earlier
    have hr := ih (x+1) y (by omega) hy.earlier
    rw [h0, hl, hr]
    congr 2
    apply propext; apply exists_congr; intro i
    rw [ih x _ (by omega) (hy.shift i (-1) (.inl rfl)),
        ih x _ (by omega) (hy.shift i 1 (.inr rfl))]

-- Arbitrary functions supply the finite inputs. No information outside the box is used.
def input (n : ℕ) (a b : Field k) : Field k := fun x y =>
  x.natAbs ≤ n ∧ valid n 0 y ∧ (if x ≤ 0 then a x y else b x y)

def predict (n : ℕ) (a b : Field k) : Prop := run (input n a b) n 0 0

end BinaryCA
