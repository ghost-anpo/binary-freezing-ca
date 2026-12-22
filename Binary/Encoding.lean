import Binary.Arrival

namespace BinaryCA
variable {k q : ℕ}
abbrev Slot (k q : ℕ) := Fin k → Fin q
abbrev Word (k q : ℕ) := Slot k q → Fin q

def loc (u : Slot k q) : Row k := fun i => 2 * (u i).val

theorem loc_inj : Function.Injective (loc (k := k) (q := q)) := by
  intro u v e
  funext i
  have h := congrFun e i
  simp only [loc] at h
  apply Fin.ext; omega

theorem separated (u v : Slot k q) (i : Fin k) (s : ℤ) (hs : s = -1 ∨ s = 1) :
    move (loc u) i s ≠ loc v := by
  intro e
  have h := congrFun e i
  simp [loc, move] at h
  omega

/-- Non-data rows start full except on x = 0. -/
def half (a : Word k q) : Field k := fun x y =>
  x ≠ 0 ∧ ∀ u, y = loc u → x.natAbs = (a u).val + 1

def tape (a b : Word k q) : Field k := fun x y =>
  if x ≤ 0 then half a x y else half b x y

theorem spacer (a b : Word k q) (y : Row k) (hy : ∀ u : Slot k q, y ≠ loc u)
    (t : ℕ) (x : ℤ) (hx : x ≠ 0) : run (tape a b) t x y := by
  apply persists (t := 0) _ (Nat.zero_le t)
  simp only [run, tape, half]
  split <;> exact ⟨hx, fun u h => (hy u h).elim⟩

theorem axial (a b : Word k q) (u : Slot k q) (t : ℕ) (x : ℤ) (hx : x ≠ 0) :
    run (tape a b) (t+1) x (loc u) ↔ run (tape a b) t x (loc u) ∨
    (run (tape a b) t (x-1) (loc u) ≠ run (tape a b) t (x+1) (loc u)) := by
  have both (i : Fin k) (s : ℤ) (hs : s = -1 ∨ s = 1) :=
    spacer a b _ (fun v => separated u v i s hs) t x hx
  constructor
  · rintro (h|h|⟨i,hi⟩)
    · exact .inl h
    · exact .inr h
    · exact (hi (propext (iff_of_true (both i (-1) (.inl rfl)) (both i 1 (.inr rfl))))).elim
  · exact fun h => h.imp_right Or.inl

theorem half_loc (a : Word k q) (x : ℤ) (u : Slot k q) :
    half a x (loc u) ↔ x.natAbs = (a u).val + 1 := by
  constructor
  · exact fun h => h.2 u rfl
  · intro h
    refine ⟨by omega, fun v e => ?_⟩
    rw [← loc_inj e]; exact h

theorem compare_row (a b : Word k q) (u : Slot k q) (t : ℕ)
    (off : ¬run (tape a b) t 0 (loc u)) :
    (run (tape a b) t (-1) (loc u) ↔ (a u).val ≤ t) ∧
    (run (tape a b) t 1 (loc u) ↔ (b u).val ≤ t) := by
  have left := front (fun t j => run (tape a b) t (-(j : ℤ)) (loc u)) ((a u).val+1)
    (by intro j; simp [run, tape, half_loc])
    (by
      intro r j
      dsimp only
      rw [axial a b u r _ (by omega)]
      rw [show -((↑(j+1 : ℕ)) : ℤ)-1 = -↑(j+2 : ℕ) by omega,
          show -((↑(j+1 : ℕ)) : ℤ)+1 = -↑j by omega, ne_comm])
    (fun _ h => Or.inl h) t (by simpa using off) 1 (by omega) (by omega)
  have right := front (fun t j => run (tape a b) t (j : ℤ) (loc u)) ((b u).val+1)
    (by
      intro j
      simp only [run, tape, half_loc]
      split <;> omega)
    (by
      intro r j
      dsimp only
      rw [axial a b u r _ (by omega)]
      rw [show ((↑(j+1 : ℕ)) : ℤ)-1 = ↑j by omega,
          show ((↑(j+1 : ℕ)) : ℤ)+1 = ↑(j+2 : ℕ) by omega])
    (fun _ h => Or.inl h) t (by simpa using off) 1 (by omega) (by omega)
  simp only [Nat.cast_one] at left right
  rw [left, right]
  omega

def fires (a b : Word k q) (y : Row k) (s : ℕ) : Prop :=
  ∃ u, y = loc u ∧ a u ≠ b u ∧ s = min (a u).val (b u).val + 1

theorem source_laws (a b : Word k q) : Sources (tape a b) (fires a b) where
  dark y := by simp [tape, half]
  first t y off diff := by
    by_cases h : ∃ u : Slot k q, y = loc u
    · obtain ⟨u,rfl⟩ := h
      obtain ⟨l,r⟩ := compare_row a b u t off
      rw [propext l, propext r] at diff
      have neq : a u ≠ b u := by intro e; rw [e] at diff; contradiction
      refine ⟨_,⟨u,rfl,neq,rfl⟩,?_⟩
      by_contra! late
      exact diff (propext (iff_of_false (by omega) (by omega)))
    · push Not at h
      exact (diff (propext (iff_of_true (spacer a b _ h t _ (by decide))
        (spacer a b _ h t _ (by decide))))).elim
  ignite y s hs := by
    obtain ⟨u,rfl,neq,rfl⟩ := hs
    by_cases on : run (tape a b) (min (a u).val (b u).val) 0 (loc u)
    · exact Or.inl on
    obtain ⟨l,r⟩ := compare_row a b u _ on
    refine Or.inr (Or.inl ?_)
    change run _ _ (-1) _ ≠ run _ _ 1 _
    rw [propext l, propext r]
    intro h
    have he := Iff.of_eq h
    exact neq (Fin.ext (by omega))
  side y s hs := by
    obtain ⟨u,rfl,_⟩ := hs
    intro i; unfold loc; omega

theorem reduction (a b : Word k q) (n : ℕ) (bound : (2*k+1)*q ≤ n) :
    predict n (half a) (half b) ↔ a ≠ b := by
  have eq := local_run (f := input n (half a) (half b)) (g := tape a b) (n := n)
    (fun x y hx hy => by simp [input, hx, hy, tape]) n 0 0 (by simp) (by intro i; simp)
  rw [predict, eq, (source_laws a b).arrival]
  constructor
  · rintro ⟨_,_,⟨u,_,hne,_⟩,_⟩ e
    exact hne (congrFun e u)
  intro h
  obtain ⟨u,ne⟩ : ∃ u, a u ≠ b u := by
    by_contra! h'; exact h (funext h')
  have le : height (loc u) ≤ ∑ _i : Fin k, (2:ℤ)*q :=
    Finset.sum_le_sum fun i _ => by unfold loc; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at le
  have hn : (2*(k:ℤ)+1)*q ≤ n := by exact_mod_cast bound
  refine ⟨_,_,⟨u,rfl,ne,rfl⟩,?_⟩
  rw [Int.natCast_add, Int.natCast_one]
  have hu : (↑(min (a u).val (b u).val) : ℤ) + 1 ≤ q := by omega
  linarith

end BinaryCA
