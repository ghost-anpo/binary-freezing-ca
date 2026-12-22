import Binary.Boundary

namespace BinaryCA
open Classical
noncomputable section
variable {k n : ℕ}
abbrev Event (k n : ℕ) := Fin (n+1) × Port k n
abbrev Report (k n : ℕ) := Option (Event k n)

def time : Report k n → ℕ
  | none => n+1
  | some e => e.1.val

def announce (R : Leftover k n) (L : Log k) (s : Bool) (x : Field k) : Report k n :=
  let p := fun t => t ≤ n ∧ ∃ z, pending R L s x t z
  if h : ∃ t, p t then
    some (⟨Nat.find h, Nat.lt_succ_of_le (Nat.find_spec h).1⟩,
      Classical.choose (Nat.find_spec h).2)
  else none

theorem announce_le {R : Leftover k n} {L : Log k} {s x t p}
    (ht : t ≤ n) (h : pending R L s x t p) : time (announce R L s x) ≤ t := by
  unfold announce
  dsimp only
  split
  · rename_i ex; exact Nat.find_min' ex ⟨ht,p,h⟩
  · rename_i no; exact (no ⟨t,ht,p,h⟩).elim

theorem announce_event {R : Leftover k n} {L : Log k} {s x} {e : Event k n}
    (h : announce R L s x = some e) : pending R L s x e.1.val e.2 := by
  unfold announce at h
  dsimp only at h
  split at h
  · rename_i ex
    cases h
    exact Classical.choose_spec (Nat.find_spec ex).2
  · contradiction

def earlier (x y : Report k n) := if time x ≤ time y then x else y

def selected (R : Leftover k n) (L : Log k) (a b : Field k) :=
  earlier (announce R L false a) (announce R L true b)

theorem quiet_selected (R : Leftover k n) (L : Log k) (a b : Field k) :
    quiet a b R L (time (selected R L a b)) := by
  intro s r p hr he
  have top : time (selected R L a b) ≤ n+1 := by
    cases selected R L a b with
    | none => exact le_rfl
    | some e => exact e.1.isLt.le
  have eq := announce_le (by omega) he
  cases s <;> simp only [pick, Bool.false_eq_true, ↓reduceIte] at eq <;>
    unfold selected earlier at hr <;> split at hr <;> omega

def insert (L : Log k) (e : Event k n) : Log k := fun s r y =>
  if s = e.2.1 ∧ y = e.2.2.val then e.1.val ≤ r else L s r y

theorem progress {R : Leftover k n} {L : Log k} {a b : Field k} {e : Event k n}
    (good : Good a b R L) (sel : selected R L a b = some e) :
    e.2 ∈ R ∧ Good a b (R.erase e.2) (insert L e) := by
  have hq := quiet_selected R L a b
  rw [sel,time] at hq
  have hit : ∃ s, pending R L s (pick a b s) e.1.val e.2 := by
    unfold selected earlier at sel
    split at sel
    · exact ⟨false,announce_event sel⟩
    · exact ⟨true,announce_event sel⟩
  obtain ⟨s,mem,hs,hv,live⟩ := hit
  subst s
  rw [correct_until good _ (by omega) hq _ _ _ (owner_edge _) hv] at live
  refine ⟨mem,?_⟩
  intro p t ht validp
  unfold insert
  rw [Finset.mem_erase]
  split
  · rename_i same
    have hp : p = e.2 := Prod.ext same.1 (Subtype.ext same.2)
    subst p
    simp only [ne_eq,not_true_eq_false,false_and,not_false_eq_true,true_and]
    refine ⟨fun le => persists live le, fun h => ?_⟩
    by_contra! lt
    have qr : quiet a b R L t := fun u r z hr => hq u r z (by omega)
    apply hq e.2.1 t e.2 lt
    refine ⟨mem,rfl,validp,?_⟩
    rw [correct_until good _ ht qr _ _ _ (owner_edge _) validp]
    exact h
  · rename_i diff
    have hp : p ≠ e.2 := fun he => diff (by rw [he]; simp)
    simp [hp, good p t ht validp]

def finish (n : ℕ) (L : Log k) := L false n 0

theorem finished {R : Leftover k n} {L : Log k} {a b : Field k}
    (good : Good a b R L) (sel : selected R L a b = none) :
    finish n L ↔ predict n a b := by
  have hq := quiet_selected R L a b
  rw [sel,time] at hq
  let p : Port k n := (false, ⟨0, by intro i; simp⟩)
  have hv : valid n n (0 : Row k) := by intro i; simp
  have hl : finish n L ↔ p ∉ R ∧ predict n a b := good p n le_rfl hv
  rw [hl]
  apply and_iff_right_of_imp
  intro h mem
  have qn : quiet a b R L n := fun u r z hr => hq u r z (by omega)
  apply hq false n p (by omega)
  refine ⟨mem,rfl,hv,?_⟩
  rw [correct_until good _ le_rfl qn _ _ _ (owner_edge _) hv]
  exact h

def budget (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => w + (w + budget w r)

theorem budget_eq (w r : ℕ) : budget w r = (w+w)*r := by
  induction r with
  | zero => simp [budget]
  | succ r ih => rw [budget, ih]; ring

def exchange (n w : ℕ) (fits : Fintype.card (Report k n) ≤ 2^w) :
    (r : ℕ) → Leftover k n → Log k → Tree (Field k) (budget w r)
  | 0, _, L => .leaf (finish n L)
  | r+1, R,L =>
    .ask _ fits false (announce R L false) fun l =>
        .ask _ fits true (announce R L true) fun b =>
          match earlier l b with
          | none => .leaf (finish n L)
          | some e => exchange n w fits r (R.erase e.2) (insert L e)

theorem exchange_ok (w : ℕ) (fits : Fintype.card (Report k n) ≤ 2^w)
    (a b : Field k) (r : ℕ) (R : Leftover k n) (L : Log k)
    (g : Good a b R L) (enough : R.card ≤ r) :
    (exchange n w fits r R L).eval a b ↔ predict n a b := by
  induction r generalizing R L with
  | zero =>
    rw [exchange,Tree.eval]
    apply finished g
    cases e : selected R L a b with
    | none => rfl
    | some z =>
      have := Finset.card_pos.mpr (show R.Nonempty from ⟨_,(progress g e).1⟩)
      omega
  | succ r ih =>
    rw [exchange]
    simp only [Tree.eval, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i eq; exact finished g eq
    · rename_i z eq
      obtain ⟨mem,h⟩ := progress g eq
      apply ih _ _ h
      rw [Finset.card_erase_of_mem mem]; omega

end
end BinaryCA
