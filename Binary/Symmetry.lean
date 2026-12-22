import Binary.Grid

namespace BinaryCA
variable {k : ℕ}

abbrev Axis (k : ℕ) := Option (Fin k)
abbrev Vec (k : ℕ) := Axis k → ℤ

def readAt (f : Field k) (z : Vec k) := f (z none) (fun j => z (some j))
def shift (z : Vec k) (i : Axis k) (s : ℤ) : Vec k :=
  fun j => z j + if i = j then s else 0

theorem uniform (f : Field k) (z : Vec k) :
    readAt (step f) z ↔ readAt f z ∨
      ∃ i, readAt f (shift z i (-1)) ≠ readAt f (shift z i 1) := by
  simp [readAt, step, shift, Option.exists, sub_eq_add_neg]
  rfl

def signed (σ : Equiv.Perm (Axis k)) (rev : Axis k → Bool) (z : Vec k) : Vec k :=
  fun j => if rev j then -z (σ j) else z (σ j)

theorem signed_shift (σ : Equiv.Perm (Axis k)) (rev : Axis k → Bool)
    (z : Vec k) (i : Axis k) (s : ℤ) :
    signed σ rev (shift z (σ i) s) =
      shift (signed σ rev z) i (if rev i then -s else s) := by
  funext j
  by_cases e : i = j
  · subst j; cases h : rev i <;> simp [signed, shift, h, add_comm]
  · simp [signed, shift, σ.injective.eq_iff, e]

/-- Equivariance of the update under permutations and independent sign reversals. -/
theorem symmetry (σ : Equiv.Perm (Axis k)) (rev : Axis k → Bool)
    (f g : Field k) (eq : ∀ z, readAt g z = readAt f (signed σ rev z)) (z : Vec k) :
    readAt (step g) z ↔ readAt (step f) (signed σ rev z) := by
  rw [uniform,uniform,eq]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨i,rfl⟩ := σ.surjective j
    refine ⟨i,?_⟩
    rw [eq,eq,signed_shift,signed_shift] at h
    cases he : rev i
    · simpa [he] using h
    · simpa [he] using Ne.symm h
  · rintro ⟨i,h⟩
    refine ⟨σ i,?_⟩
    rw [eq,eq,signed_shift,signed_shift]
    cases he : rev i
    · simpa using h
    · simpa using Ne.symm h

#print axioms symmetry
end BinaryCA
