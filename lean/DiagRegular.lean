import DiagSignal
import Mathlib.Data.Fintype.Prod

/-!
# A dense set of stable inputs

In the auxiliary topology the positive diagram becomes locally decidable
one pair at a time on a dense intersection of open sets. This fact does
not assert effective decidability.
-/
namespace Diag

abbrev Rel := ℕ → ℕ → Prop
def Diagonal (E : Rel) (f : Labels) := ∀ x, ¬E x (f x)
def Distinct {m : ℕ} (E : Rel) (a : Fin m → ℕ) :=
  ∀ i j, E (a i) (a j) → i = j

structure Family where
  E : Input → Rel
  eqv : ∀ p, Equivalence (E p)
  apart : ∀ p, ∃ a b, ¬E p a b
  positive : ∀ p x y, E p x y → ∃ n, ∀ q, View q p n → E q x y

namespace Family
variable (A : Family)

def Settled (p : Input) (x y : ℕ) :=
  ∃ n, ∀ q, Match q p n → (A.E q x y ↔ A.E p x y)
def Regular (p : Input) := ∀ x y, A.Settled p x y

theorem regular_near (p : Input) (n : ℕ) :
    ∃ q, Match q p n ∧ A.Regular q := by
  let P (t : ℕ) (q : Input) := A.Settled q (Nat.unpair t).1 (Nat.unpair t).2
  have step (t : ℕ) (q : Input) (m : ℕ) :
      ∃ r k, m < k ∧ Match r q m ∧ ∀ z, Match z r k → P t z := by
    let x := (Nat.unpair t).1
    let y := (Nat.unpair t).2
    by_cases g : ∃ r, Match r q m ∧ A.E r x y
    · obtain ⟨r,hr,er⟩ := g
      obtain ⟨l,hl⟩ := A.positive r x y er
      refine ⟨r,max (m+1) l,by omega,hr,fun z hz => ⟨l,fun w hw => ?_⟩⟩
      have s := hz.cut (show l ≤ max (m+1) l by omega)
      exact iff_of_true (hl _ (hw.trans s).view) (hl _ s.view)
    refine ⟨q,m+1,by omega,Match.self _ _,fun z hz => ⟨m,fun w hw => ?_⟩⟩
    have a := hz.cut (Nat.le_succ m)
    exact iff_of_false (fun v => g ⟨w,hw.trans a,v⟩) (fun v => g ⟨z,a,v⟩)
  obtain ⟨q,hq,reg⟩ := dense_meet P step p n
  refine ⟨q,hq,fun x y => ?_⟩
  simpa [P] using reg (Nat.pair x y)

theorem Regular.secure {A : Family} {p : Input} (reg : A.Regular p)
    (f : Labels) (n : ℕ) (ok : Diagonal (A.E p) f) :
    ∃ b, ∀ q, Match q p b → ∀ i < n, ¬A.E q i (f i) := by
  choose w hw using fun i => reg i (f i)
  refine ⟨(Finset.range n).sup w, fun q h i hi r => ?_⟩
  have sub := h.cut (Finset.le_sup (f:=w) (Finset.mem_range.mpr hi))
  exact ok i ((hw i q sub).mp r)

theorem Regular.secure_set {A : Family} {p : Input} (reg : A.Regular p)
    {m : ℕ} (a : Fin m → ℕ) (ok : Distinct (A.E p) a) :
    ∃ b, ∀ q, Match q p b → Distinct (A.E q) a := by
  choose w hw using fun ij : Fin m × Fin m => reg (a ij.1) (a ij.2)
  refine ⟨Finset.univ.sup w, fun q h i j e => ?_⟩
  exact ok i j ((hw (i,j) q (h.cut (Finset.le_sup (Finset.mem_univ (i,j))))).mp e)

theorem possible (p : Input) : ∃ f, Diagonal (A.E p) f := by
  classical
  obtain ⟨a,b,ab⟩ := A.apart p
  refine ⟨fun i => if A.E p i a then b else a,fun i => ?_⟩
  dsimp only
  split
  next h => exact fun v => ab ((A.eqv p).trans ((A.eqv p).symm h) v)
  next h => exact h

theorem regular_blank (p : Input) (n : ℕ) :
    ∃ q, A.Regular q ∧ Match q p n ∧ q n = none := by
  let v : Input := fun i => if i = n then none else p i
  obtain ⟨q,hq,reg⟩ := A.regular_near v (n+1)
  exact ⟨q,reg,fun i hi => (hq i (by omega)).trans (if_neg (ne_of_lt hi)),
    (hq n (by omega)).trans (if_pos rfl)⟩

theorem regular_late (p : Input) (x t j : ℕ) (blank : p x = none) :
    ∃ q, A.Regular q ∧ Match q p x ∧ Forbid q x j ∧
      ∀ n ≤ t, View q p n := by
  obtain ⟨q,hq,reg⟩ := A.regular_near (Prompt p x t j) (max (x+1) t)
  refine ⟨q,reg,(hq.cut (by omega : x ≤ max (x+1) t)).trans (prompt_match le_rfl),
    ⟨t,(hq x (by omega)).trans (if_pos rfl)⟩,fun n hn i hi => ?_⟩
  rw [hq i (by omega)]
  exact prompt_blank (j:=j) blank hn i hi

theorem closed (p : Input) (q : ℕ → Input) (g : ℕ → Labels) (f : Labels)
    (near : ∀ t n, n ≤ t → View (q t) p n)
    (ok : ∀ t, Diagonal (A.E (q t)) (g t)) (limit : Acc g f) :
    Diagonal (A.E p) f := by
  intro i h
  obtain ⟨n,hn⟩ := A.positive p i (f i) h
  obtain ⟨t,ht,ag⟩ := limit (max n (i+1))
  apply ok t i
  rw [ag i (by omega)]
  exact hn _ (near t n (by omega))

end Family
end Diag

#print axioms Diag.Family.regular_near
#print axioms Diag.Family.Regular.secure
#print axioms Diag.Family.Regular.secure_set
#print axioms Diag.Family.possible
#print axioms Diag.Family.regular_blank
#print axioms Diag.Family.regular_late
#print axioms Diag.Family.closed
