import DiagCounts
import Mathlib.Logic.Encodable.Pi

/-!
# Passing from an arbitrary oracle with many classes to closed advice

A lower bound on the number of classes supplies a tuple by closed choice.
Its entries are used to replay the answers of a finite-alphabet oracle.
The proposed preprocessing need only work on the promised domain.
-/
namespace Diag

structure Wide (D : Input → Prop) (m : ℕ) where
  E : Input → Rel
  eqv : ∀ p, D p → Equivalence (E p)
  many : ∀ p, D p → ∃ a : Fin m → ℕ, Distinct (E p) a
  positive : ∀ p, D p → ∀ x y, E p x y → ∃ n, ∀ q, D q → View q p n → E q x y

namespace Wide
variable {D : Input → Prop} {m : ℕ} (A : Wide D (m+1))

def tuple (m a : ℕ) : Fin (m+1) → ℕ := (Encodable.decode a).iget
def pick (m a i : ℕ) := tuple m a ⟨i % (m+1),Nat.mod_lt i (Nat.succ_pos m)⟩
def Good (a : ℕ) (p : Input) := Distinct (A.E p) (tuple m a)
def Ban (a : ℕ) (p : Input) : Rel := fun i j => j < m+1 ∧ A.E p i (pick m a j)

theorem choose (p : Input) (dp : D p) : ∃ a, A.Good a p := by
  obtain ⟨t,ht⟩ := A.many p dp
  exact ⟨Encodable.encode t,by simpa [Good,tuple] using ht⟩

theorem lost (a : ℕ) (p : Input) (dp : D p) (bad : ¬ A.Good a p) :
    ∃ n, ∀ q, D q → View q p n → ¬A.Good a q := by
  unfold Good Distinct at bad
  push_neg at bad
  obtain ⟨i,j,e,ne⟩ := bad
  obtain ⟨n,hn⟩ := A.positive p dp _ _ e
  exact ⟨n,fun q dq v good => ne (good i j (hn q dq v))⟩

theorem unique (a : ℕ) (p : Input) (dp : D p) (good : A.Good a p) :
    Single (A.Ban a p) := by
  intro x y z hy hz
  have e := (A.eqv p dp).trans ((A.eqv p dp).symm hy.2) hz.2
  have same := congrArg Fin.val (good _ _ e)
  change y % (m+1) = z % (m+1) at same
  rwa [Nat.mod_eq_of_lt hy.1,Nat.mod_eq_of_lt hz.1] at same

theorem replay (a : ℕ) (p : Input) (f : Labels)
    (hf : Below (m+1) f) (legal : ∀ x, ¬A.Ban a p x (f x)) :
    Diagonal (A.E p) (pick m a ∘ f) ∧ Uses (m+1) (pick m a ∘ f) := by
  exact ⟨fun i e => legal i ⟨hf i,e⟩,tuple m a,
    fun i => ⟨⟨f i % (m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩,rfl⟩⟩

def Walker (p : Input) (g : Labels) := Diagonal (A.E p) g ∧ Uses (m+1) g

def advice (out : Input → Labels → Labels) (cont : Tracks D A.Walker out)
    (correct : ∀ p f, D p → A.Walker p f → Diagonal (Components p) (out p f)) :
    Advice D (Below (m+1)) where
  ok := A.Good
  exists_ok := A.choose
  lost := A.lost
  ban := A.Ban
  single := A.unique
  visible := by
    intro a p dp _ x y b
    obtain ⟨n,hn⟩ := A.positive p dp _ _ b.2
    exact ⟨n,fun q dq _ v => ⟨b.1,hn q dq v⟩⟩
  out := fun a p f => out p (pick m a ∘ f)
  cont := by
    intro a p f hp hf x
    obtain ⟨n,hn⟩ := cont p _ hp.1 (A.replay a p f hf.1 hf.2) x
    refine ⟨n,fun q g hq hg v same => hn q _ hq.1 (A.replay a q g hg.1 hg.2)
      v (fun i hi => congrArg _ (same i hi))⟩
  correct := fun a p f dp _ hf legal => correct p _ dp (A.replay a p f hf legal)

theorem strict_floor (hm : 2 ≤ m) (B : Wide (Counts m) (m+1))
    (out : Input → Labels → Labels) (cont : Tracks (Counts m) B.Walker out) :
    ¬∀ p f, Counts m p → B.Walker p f → Diagonal (Components p) (out p f) := by
  intro correct
  exact Counts.obstruction hm (B.advice out cont correct)

end Wide
end Diag

#print axioms Diag.Wide.choose
#print axioms Diag.Wide.lost
#print axioms Diag.Wide.unique
#print axioms Diag.Wide.replay
#print axioms Diag.Wide.strict_floor
