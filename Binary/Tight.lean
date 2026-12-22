import Binary.Exchange

namespace BinaryCA
open Classical
noncomputable section

def width (k n : ℕ) := (Nat.log 2 n + 3) * (k+2)

theorem fits (k n : ℕ) : Fintype.card (Report k n) ≤ 2^(width k n) := by
  let B := 2^(Nat.log 2 n + 3)
  have small : 2*n+2 ≤ B := by
    unfold B
    have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [show Nat.log 2 n + 3 = (Nat.log 2 n).succ + 2 by omega, pow_add]
    omega
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, width, pow_mul]
  change (n+1) * Fintype.card (Port k n) + 1 ≤ B^(k+2)
  have hb : 0 < B := by omega
  have hp : 0 < B^k := by positivity
  have h := Nat.mul_le_mul_left (n+1)
    ((ports_bound (k:=k) (n:=n)).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (show 2*n+1 ≤ B by omega) k)))
  have h1 : (n+1)*(2*B^k) ≤ B^(k+1) := by
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (B^k) small]
  have h2 : B^(k+1) < B^(k+2) := by
    rw [show k+2 = k+1+1 by omega, pow_succ _ (k+1)]
    have : 0 < B^(k+1) := by positivity
    nlinarith [Nat.mul_le_mul_left (B^(k+1)) (show 2 ≤ B by omega)]
  omega

def cost (k n : ℕ) := budget (width k n) (Fintype.card (Port k n))

theorem upper (k n : ℕ) : ∃ T : Tree (Field k) (cost k n), Solves n T := by
  refine ⟨exchange n _ (fits k n) _ Finset.univ (fun _ _ _ => False), ?_⟩
  intro a b
  apply exchange_ok
  · intro p t ht hv; simp
  · exact Finset.card_univ.le

def CC (k n : ℕ) := Nat.find (show ∃ c, ∃ T : Tree (Field k) c, Solves n T from
  ⟨_,upper k n⟩)

theorem upper_estimate (k n : ℕ) (hn : 2 ≤ n) :
    CC k n ≤ (16 * (k+2) * 3^k) * (n^k * Nat.log 2 n) := by
  have hcc : CC k n ≤ cost k n := Nat.find_min' _ (upper k n)
  have hl : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hwidth : width k n ≤ (4 * Nat.log 2 n) * (k+2) :=
    Nat.mul_le_mul_right _ (by omega)
  have hp := (ports_bound (n:=n) (k:=k)).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (show 2*n+1 ≤ 3*n by omega) k))
  rw [mul_pow] at hp
  apply hcc.trans
  unfold cost
  rw [budget_eq]
  apply (Nat.mul_le_mul (Nat.add_le_add hwidth hwidth) hp).trans
  exact le_of_eq (by ring)

theorem lower_estimate (k n : ℕ) (hn : (2*(2*k+1))^2 ≤ n) :
    n^k * Nat.log 2 n ≤ (4 * (2*(2*k+1))^k) * CC k n := by
  let h := 2*k+1
  let q := n/h
  have hh : h > 0 := by unfold h; omega
  have hq : 2*h ≤ q := by
    apply (Nat.le_div_iff_mul_le hh).mpr
    exact le_trans (Nat.mul_le_mul_left (2*h) (show h ≤ 2*h by omega))
      (by rw [← sq]; exact hn)
  have hq2 : 2 ≤ q := by omega
  have hqn : h*q ≤ n := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have np : n ≤ (2*h)*q := by
    have h' : n < h*(q+1) := Nat.lt_mul_div_succ _ hh
    nlinarith
  have ns := np.trans (Nat.mul_le_mul_right q hq)
  have lq : 1 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by decide) hq2
  have ln : Nat.log 2 n ≤ 4 * Nat.log 2 q := by
    have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
    have nn : 0 < n := by nlinarith
    have z := (Nat.pow_log_le_self 2 nn.ne').trans
      (ns.trans (Nat.mul_le_mul t.le t.le))
    rw [← pow_add] at z
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp z
    omega
  obtain ⟨T,ok⟩ : ∃ T : Tree (Field k) (CC k n), Solves n T :=
    Nat.find_spec (show ∃ c, ∃ T : Tree (Field k) c, Solves n T from ⟨_, upper k n⟩)
  have hb : Nat.log 2 q * q^k ≤ CC k n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : q ≠ 0)) _).trans
      (lower hqn T ok)
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left np k) ln).trans
  rw [mul_pow]
  change _ ≤ (4 * (2*h)^k) * CC k n
  apply le_trans _ (Nat.mul_le_mul_left _ hb)
  exact le_of_eq (by ring)

/-- d = k+1. The two bounds have positive constants depending only on k. -/
theorem tight (k n : ℕ) (hn : (2*(2*k+1))^2 ≤ n) :
    n^k * Nat.log 2 n ≤ (4 * (2*(2*k+1))^k) * CC k n ∧
    CC k n ≤ (16 * (k+2) * 3^k) * (n^k * Nat.log 2 n) :=
  ⟨lower_estimate k n hn, upper_estimate k n (by nlinarith [Nat.zero_le k, Nat.zero_le (k*k)])⟩

#print axioms tight
#print axioms Sources.arrival
#print axioms reduction
#print axioms upper
end
end BinaryCA
