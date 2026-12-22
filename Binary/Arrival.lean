import Binary.Grid

namespace BinaryCA
variable {k : ℕ}

/-- The two half-line fronts, stopped at the first activation of the plane. -/
theorem front (p : ℕ → ℕ → Prop) (a : ℕ)
    (init : ∀ j, p 0 j ↔ j = a)
    (next : ∀ t j, p (t+1) (j+1) ↔ p t (j+1) ∨ (p t j ≠ p t (j+2)))
    (keep : ∀ t, p t 0 → p (t+1) 0)
    (t : ℕ) (off : ¬p t 0) (j : ℕ) (hj : 0 < j) (ha : j ≤ a) :
    p t j ↔ a ≤ j+t := by
  induction t generalizing j with
  | zero => rw [init]; omega
  | succ t ih =>
    have h := mt (keep t) off
    obtain _ | j := j
    · omega
    rw [next, ih h (j+1) (by omega) ha]
    by_cases done : a ≤ j+1+t
    · exact iff_of_true (.inl done) (by omega)
    have low : ¬p t j := by
      by_cases hj0 : j = 0
      · exact hj0.symm ▸ h
      rw [ih h j (by omega) (by omega)]
      omega
    rw [propext (iff_false_intro low), propext (ih h (j+2) (by omega) (by omega))]
    simp [done]
    omega

/-- A plane source at y first fires at s, unless a transverse signal gets there first. -/
structure Sources (f : Field k) (fire : Row k → ℕ → Prop) : Prop where
  dark : ∀ y, ¬f 0 y
  first : ∀ t y, ¬run f t 0 y → (run f t (-1) y ≠ run f t 1 y) →
    ∃ s, fire y s ∧ s ≤ t+1
  ignite : ∀ y s, fire y s → run f s 0 y
  side : ∀ y s, fire y s → ∀ i, 0 ≤ y i

namespace Sources
variable {f : Field k} {fire : Row k → ℕ → Prop}

/-- Signed height, valid even at a point with negative coordinates. -/
theorem back (S : Sources f fire) (t : ℕ) (y : Row k) (h : run f t 0 y) :
    ∃ u s, fire u s ∧ (s : ℤ) + height u ≤ t + height y := by
  induction t generalizing y with
  | zero => exact (S.dark y h).elim
  | succ t ih =>
    by_cases on : run f t 0 y
    · obtain ⟨u,s,hs,hb⟩ := ih y on
      exact ⟨u,s,hs,by omega⟩
    rcases h with h|h|⟨i,hi⟩
    · contradiction
    · obtain ⟨s,hs,le⟩ := S.first t y on h
      exact ⟨y,s,hs,by omega⟩
    · have either : run f t 0 (move y i (-1)) ∨ run f t 0 (move y i 1) := by
        by_contra! hn
        exact hi (propext (iff_of_false hn.1 hn.2))
      rcases either with hl | hr
      · obtain ⟨u,s,hs,hb⟩ := ih _ hl
        rw [height_move] at hb
        exact ⟨u,s,hs,by omega⟩
      · obtain ⟨u,s,hs,hb⟩ := ih _ hr
        rw [height_move] at hb
        exact ⟨u,s,hs,by omega⟩

theorem height_pos {v : Row k} (hv : ∀ i, 0 ≤ v i) : 0 ≤ height v :=
  Finset.sum_nonneg fun i _ => hv i

theorem descend (S : Sources f fire) {n : ℕ}
    (early : ∀ u s, fire u s → (n : ℤ) ≤ s + height u)
    (m : ℕ) (v : Row k) (hv : ∀ i, 0 ≤ v i) (hm : height v = m)
    (t : ℕ) (ht : t + m = n) (on : run f t 0 v) : run f n 0 0 := by
  induction m generalizing v t with
  | zero =>
    have vz : v = 0 := by
      funext i
      have le : v i ≤ height v := Finset.single_le_sum (f := v)
        (fun j _ => hv j) (Finset.mem_univ i)
      change v i = 0
      have := hv i
      omega
    subst v
    simpa [← ht] using on
  | succ m ih =>
    obtain ⟨i,hi⟩ : ∃ i, 0 < v i := by
      by_contra! h
      have zv : v = 0 := funext fun j => le_antisymm (h j) (hv j)
      simp [zv, height] at hm; omega
    let w := move v i (-1)
    have hw : ∀ j, 0 ≤ w j := by
      intro j
      by_cases he : i = j
      · subst j; simp [w, move]; omega
      simp [w, move, he, hv j]
    have he : height w = m := by unfold w; rw [height_move]; omega
    apply ih w hw he (t+1) (by omega)
    have off : ¬run f t 0 (move w i (-1)) := by
      intro hr
      obtain ⟨u,s,hs,le⟩ := S.back _ _ hr
      have := early u s hs
      rw [height_move] at le
      omega
    refine Or.inr (Or.inr ⟨i, ?_⟩)
    unfold w
    rw [move_back]
    exact fun h => off (h.symm ▸ on)

theorem arrival (S : Sources f fire) (n : ℕ) :
    run f n 0 0 ↔ ∃ y s, fire y s ∧ (s : ℤ) + height y ≤ n := by
  constructor
  · intro h
    simpa [height] using S.back n 0 h
  rintro ⟨y,s,hs,le⟩
  classical
  let p := fun t : ℕ => ∃ v r, fire v r ∧ (r : ℤ) + height v = t
  have ex : ∃ t, p t := ⟨s + (height y).toNat,y,s,hs,by
    have := height_pos (S.side _ _ hs); omega⟩
  have first : ∀ v r, fire v r → (Nat.find ex : ℤ) ≤ r + height v := by
    intro v r h
    have := height_pos (S.side _ _ h)
    have hmin := Nat.find_min' ex (m := r + (height v).toNat) ⟨v,r,h,by omega⟩
    omega
  obtain ⟨v,r,h,eq⟩ := Nat.find_spec ex
  have := height_pos (S.side _ _ h)
  have lt := first y s hs
  apply persists (t := Nat.find ex) _ (by omega)
  exact S.descend first (height v).toNat v (S.side _ _ h) (by omega) r
    (by omega) (S.ignite _ _ h)

end Sources
end BinaryCA
