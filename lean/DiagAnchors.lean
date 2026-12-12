import DiagPatch
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The extra class

If a guaranteed set of representatives happened to cover a regular
input with a fresh silent row, the already read finite part of a diagonal
would persist under a late announcement at that row. The announcement
can be chosen to forbid precisely the value just read.
-/
namespace Diag
theorem View.cut {p q : Input} {m n : ℕ} (h : View p q n) (le : m ≤ n) : View p q m := by
  intro i hi
  have cut (s : Signal) : showAt m (showAt n s) = showAt m s := by
    cases s with
    | none => rfl
    | some z =>
      by_cases b : z.1 < n
      · simp [showAt,Option.filter,b]
      have a : ¬ z.1 < m := fun v => b (lt_of_lt_of_le v le)
      simp [showAt,Option.filter,b,a]
  exact (cut _).symm.trans ((congrArg _ (h i (lt_of_lt_of_le hi le))).trans (cut _))

namespace Patch
variable {A : Family} {P : Patch A}

structure Block (P : Patch A) (m : ℕ) where
  p : Input
  n : ℕ
  wide : P.width ≤ n
  inside : Match p P.base P.width
  a : Fin m → ℕ
  steady : ∀ q, Match q p n → Distinct (A.E q) a

theorem Block.domain {m : ℕ} (B : Block P m)
    {q : Input} (r : A.Regular q) (h : Match q B.p B.n) :
    P.domain q := ⟨r,(h.cut B.wide).trans B.inside⟩

theorem two (P : Patch A) : Nonempty (Block P 2) := by
  obtain ⟨p,hp,reg⟩ := A.regular_near P.base P.width
  obtain ⟨x,y,xy⟩ := A.apart p
  let a : Fin 2 → ℕ := fun i => if i.val = 0 then x else y
  have d : Distinct (A.E p) a := by
    intro i j e
    dsimp [a] at e
    split at e <;> split at e
    · omega
    · exact (xy e).elim
    · exact (xy ((A.eqv p).symm e)).elim
    · omega
  obtain ⟨l,hl⟩ := reg.secure_set a d
  exact ⟨p,max P.width l,le_max_left _ _,hp,a,fun q h => hl q (h.cut (le_max_right _ _))⟩

theorem extend_set {m : ℕ} {E : Rel} (eq : Equivalence E) {a : Fin m → ℕ}
    (d : Distinct E a) (x : ℕ) (hx : ∀ j, ¬E x (a j)) :
    ∃ b : Fin (m+1) → ℕ, Distinct E b := by
  let b : Fin (m+1) → ℕ := Fin.cons x a
  refine ⟨b,fun i j => ?_⟩
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun _ => rfl
  · intro e
    exact (hx _ (by simpa [b] using e)).elim
  · intro e
    exact (hx _ (by simpa [b] using eq.symm e)).elim
  · intro e
    apply congrArg Fin.succ
    exact d _ _ (by simpa [b] using e)

/-- Persistence of the observed part of a solution. For the variable tail
we insist on the original palette. -/
theorem persistent {m : ℕ} (B : Block P m) {p : Input}
    (cover : ∀ i, ∃ j, A.E p i (B.a j))
    {f : Labels} (ok : Diagonal (A.E p) f) (pa : P.Accepts B.a f) (l : ℕ) :
    ∃ t, ∀ q, Match q B.p B.n → View q p t → ∀ i < l, ¬ A.E q i (f i) := by
  choose j hj using cover
  choose u hu using fun i => A.positive p i (B.a (j i)) (hj i)
  refine ⟨(Finset.range l).sup u,fun q hq near i hi e => ?_⟩
  by_cases small : i < P.cut
  · rw [pa.1 i small] at e
    exact P.initial q ((hq.cut B.wide).trans B.inside) i small e
  obtain ⟨v,hv⟩ := pa.2 i (not_lt.mp small)
  rw [hv] at e
  have u_le := Finset.le_sup (f:=u) (Finset.mem_range.mpr hi)
  have view := near.cut u_le
  have same := B.steady q hq (j i) v
    ((A.eqv q).trans ((A.eqv q).symm (hu i q view)) e)
  apply ok i
  rw [hv,← same]
  exact hj i

theorem extra (S : P.Solver) {m : ℕ} (hm : 2 ≤ m) (le : m ≤ P.k+1)
    (B : Block P m) {p : Input} (reg : A.Regular p) (here : Match p B.p B.n)
    (blank : p B.n = none) :
    ∃ i, ∀ j, ¬ A.E p i (B.a j) := by
  by_contra! cover
  have hp := B.domain reg here
  obtain ⟨f,ok,pa⟩ := P.default_response hm hp B.a (B.steady p here)
  obtain ⟨l,hl⟩ := S.tracks p f hp (pa.reply le ok) B.n
  obtain ⟨t,ht⟩ := persistent B cover ok pa l
  obtain ⟨q,rq,agree,no,near⟩ := A.regular_late p B.n (max t l) (S.out p f B.n) blank
  have here' := agree.trans here
  have hq := B.domain rq here'
  obtain ⟨g,og,ga⟩ := P.default_response hm hq B.a (B.steady q here')
  let z := join l f g
  have both : P.Accepts B.a z := by
    constructor
    · intro i hi
      by_cases b : i < l
      · exact (join_left l f g i b).trans (pa.1 i hi)
      · exact (join_right (not_lt.mp b)).trans (ga.1 i hi)
    intro i hi
    by_cases b : i < l
    · rw [show z i = f i from join_left _ _ _ i b]
      exact pa.2 i hi
    rw [show z i = g i from join_right (not_lt.mp b)]
    exact ga.2 i hi
  have valid : Diagonal (A.E q) z := by
    intro i
    by_cases b : i < l
    · rw [show z i = f i from join_left _ _ _ i b]
      exact ht q here' (near t (le_max_left _ _)) i b
    rw [show z i = g i from join_right (not_lt.mp b)]
    exact og i
  have answer := both.reply le valid
  apply S.correct q z hq answer B.n
  rw [hl q z hq answer (near l (le_max_right _ _)) (join_left _ _ _)]
  exact no

theorem block (S : P.Solver) (m : ℕ) (hm : 2 ≤ m) (le : m ≤ P.k + 1) :
    Nonempty (Block P m) := by
  induction m,hm using Nat.le_induction with
  | base => exact two P
  | succ m h ih =>
    obtain ⟨B⟩ := ih (by omega)
    obtain ⟨p,reg,here,blank⟩ := A.regular_blank B.p B.n
    obtain ⟨x,hx⟩ := extra S h (by omega) B reg here blank
    obtain ⟨a,d⟩ := extend_set (A.eqv p) (B.steady p here) x hx
    obtain ⟨l,hl⟩ := reg.secure_set a d
    exact ⟨p,max P.width l,le_max_left _ _,(B.domain reg here).2,a,
      fun q k => hl q (k.cut (le_max_right _ _))⟩

end Patch
end Diag

#print axioms Diag.View.cut
#print axioms Diag.Patch.Block.domain
#print axioms Diag.Patch.two
#print axioms Diag.Patch.extend_set
#print axioms Diag.Patch.persistent
#print axioms Diag.Patch.extra
#print axioms Diag.Patch.block
