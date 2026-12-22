import Binary.Encoding

namespace BinaryCA

/-- A deterministic protocol of bit budget c. One message uses a fixed number
of bits at its node. Bit-by-bit trees are included by taking M = Bool. -/
inductive Tree (X : Type) : ℕ → Type 1 where
  | leaf {c : ℕ} (answer : Prop) : Tree X c
  | ask {w c : ℕ} (M : Type) [Fintype M] (size : Fintype.card M ≤ 2^w)
      (bob : Bool) (msg : X → M) (next : M → Tree X c) : Tree X (w+c)

namespace Tree
variable {X : Type} {c : ℕ}

def eval : {d : ℕ} → Tree X d → X → X → Prop
  | _, .leaf p, _, _ => p
  | _, @Tree.ask _ _ _ _M _inst _ bob msg next, a,b => eval (next (msg (if bob then b else a))) a b

theorem rectangles (T : Tree X c) :
    ∃ code : X → X → Fin (2^c), ∀ a b a' b', code a b = code a' b' →
      (T.eval a b ↔ T.eval a b') := by
  induction T with
  | leaf p => exact ⟨fun _ _ => ⟨0,by positivity⟩, fun _ _ _ _ _ => Iff.rfl⟩
  | @ask w c M inst h bob msg next ih =>
    choose code hk using ih
    obtain ⟨pack⟩ := Function.Embedding.nonempty_of_card_le
      (α := M × Fin (2^c)) (β := Fin (2^(w+c))) (by
        rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,pow_add]
        exact Nat.mul_le_mul_right _ h)
    let label := fun a b => msg (if bob then b else a)
    refine ⟨fun a b => pack (label a b, code (label a b) a b), ?_⟩
    intro a b a' b' eq
    have pair := pack.injective eq
    have same : label a b = label a' b' := congrArg Prod.fst pair
    have cross : label a b = label a b' := by
      unfold label at *
      cases bob <;> simp_all only [Bool.false_eq_true, ↓reduceIte]
    have hs : code (label a b) a b = code (label a' b') a' b' := congrArg Prod.snd pair
    rw [← same] at hs
    change (next (label a b)).eval a b ↔ (next (label a b')).eval a b'
    rw [← cross]; exact hk _ _ _ _ _ hs

end Tree

def Solves {k : ℕ} (n : ℕ) {c : ℕ} (T : Tree (Field k) c) : Prop :=
  ∀ a b, T.eval a b ↔ predict n a b

theorem lower {k q n c : ℕ} (bound : (2*k+1)*q ≤ n)
    (T : Tree (Field k) c) (ok : Solves n T) : q^(q^k) ≤ 2^c := by
  obtain ⟨code,rect⟩ := T.rectangles
  have h : Function.Injective (fun a : Word k q => code (half a) (half a)) := by
    intro a b eq
    have same := rect _ _ _ _ eq
    rw [ok,ok,reduction _ _ _ bound,reduction _ _ _ bound] at same
    exact Classical.byContradiction fun ne => same.mpr ne rfl
  simpa [Word, Slot, Fintype.card_fun] using Fintype.card_le_of_injective _ h

end BinaryCA
