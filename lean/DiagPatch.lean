import DiagBound

/-!
# From local boundedness to a uniform bound on an open family

The finite prefix and its labels stay fixed. In the remaining coordinates
we may use a fresh palette. A closed-choice procedure for a finite alphabet
will be ruled out even on such a restricted family of replies.
-/
namespace Diag
noncomputable section

def UsesFrom (k h : ℕ) (f : Labels) := ∃ a : Fin k → ℕ, ∀ i ≥ h, ∃ j, f i = a j

theorem from_zero {k : ℕ} {f : Labels} : UsesFrom k 0 f ↔ Uses k f := by
  simp [UsesFrom,Uses]

structure Patch (A : Family) where
  k : ℕ
  lower : 2 ≤ k
  base : Input
  width : ℕ
  start : Labels
  cut : ℕ
  initial : ∀ p, Match p base width → ∀ i < cut, ¬A.E p i (start i)

namespace Patch
variable {A : Family} (P : Patch A)

def domain (p : Input) := A.Regular p ∧ Match p P.base P.width
def response (p : Input) (f : Labels) :=
  Diagonal (A.E p) f ∧ Match f P.start P.cut ∧ UsesFrom (P.k+1) P.cut f

structure Solver (P : Patch A) where
  out : Input → Labels → Labels
  tracks : Tracks P.domain P.response out
  small : ∀ p f, P.domain p → P.response p f → ∀ x, out p f x < P.k
  correct : ∀ p f, P.domain p → P.response p f → Avoid p (out p f)

theorem finite_to_patch (A : Family) (out : Input → Labels → Labels)
    (cont : Tracks (fun _ => True) A.Free out)
    (correct : ∀ p f, A.Free p f → Avoid p (out p f))
    (finite : ∀ p f, A.Free p f → ∃ b, ∀ i, out p f i < b) :
    ∃ Q : Patch A, Nonempty Q.Solver := by
  obtain ⟨s,n,b,h⟩ := A.bounded_patch out cont finite
  obtain ⟨l,hl⟩ := s.reg.secure s.f n s.legal
  let Q : Patch A := ⟨max b 2,le_max_right _ _,s.p,max n l,s.f,n,
    fun q a => hl q (a.cut (le_max_right _ _))⟩
  refine ⟨Q,⟨out,?_,?_,fun p f _ hf => correct p f hf.1⟩⟩
  · intro p f _ hf x
    obtain ⟨m,hm⟩ := cont p f trivial hf.1 x
    exact ⟨m,fun q g _ hg => hm q g trivial hg.1⟩
  · intro p f hp hf x
    let u : A.State := ⟨p,f,hp.1,hf.1⟩
    exact lt_of_lt_of_le
      (h u (hp.2.cut (le_max_left n l)) hf.2.1 x) (le_max_left b 2)

theorem fixed_to_patch (A : Family) (k : ℕ) (hk : 2 ≤ k)
    (out : Input → Labels → Labels)
    (cont : Tracks (fun _ => True) (fun p f => A.Free p f ∧ Uses (k+1) f) out)
    (correct : ∀ p f, A.Free p f → Uses (k+1) f → Avoid p (out p f))
    (small : ∀ p f, A.Free p f → Uses (k+1) f → ∀ x, out p f x < k) :
    ∃ Q : Patch A, Nonempty Q.Solver := by
  let Q : Patch A := ⟨k,hk,fun _ => none,0,fun _ => 0,0,
    fun _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  have u {p f} (h : Q.response p f) : Uses (k+1) f := from_zero.mp h.2.2
  refine ⟨Q,⟨out,?_,fun p f _ h => small p f h.1 (u h),
    fun p f _ h => correct p f h.1 (u h)⟩⟩
  intro p f _ hf x
  obtain ⟨m,hm⟩ := cont p f trivial ⟨hf.1,u hf⟩ x
  exact ⟨m,fun q g _ hg => hm q g trivial ⟨hg.1,u hg⟩⟩

def join (n : ℕ) (f g : Labels) : Labels := fun i => if i < n then f i else g i

theorem join_left (n : ℕ) (f g : Labels) : Match (join n f g) f n :=
  fun _ h => if_pos h

theorem join_right {n i : ℕ} {f g : Labels} (h : n ≤ i) : join n f g i = g i :=
  if_neg (not_lt.mpr h)

def Accepts {m : ℕ} (a : Fin m → ℕ) (f : Labels) :=
  Match f P.start P.cut ∧ ∀ i ≥ P.cut, ∃ j, f i = a j

theorem Accepts.reply {P : Patch A} {m : ℕ} {a : Fin m → ℕ} {p : Input} {f : Labels}
    (h : P.Accepts a f) (hm : m ≤ P.k+1) (diag : Diagonal (A.E p) f) :
    P.response p f := by
  refine ⟨diag,h.1,fun i => if h : i.val < m then a ⟨i.val,h⟩ else 0,fun i hi => ?_⟩
  obtain ⟨j,hj⟩ := h.2 i hi
  exact ⟨j.castLE hm,by simpa [j.isLt] using hj⟩

theorem default_response {m : ℕ} (hm : 2 ≤ m) {p : Input} (hp : P.domain p)
    (a : Fin m → ℕ) (d : Distinct (A.E p) a) :
    ∃ f, Diagonal (A.E p) f ∧ P.Accepts a f := by
  have pick (i : ℕ) : ∃ j, ¬A.E p i (a j) := by
    by_contra! every
    have e := d ⟨0,by omega⟩ ⟨1,by omega⟩
      ((A.eqv p).trans ((A.eqv p).symm (every _)) (every _))
    exact (Nat.zero_ne_one (congrArg Fin.val e))
  choose v hv using pick
  refine ⟨join P.cut P.start (fun i => a (v i)),fun i => ?_,
    join_left _ _ _,fun i hi => ⟨v i,join_right hi⟩⟩
  by_cases h : i < P.cut
  · rw [join_left _ _ _ i h]
    exact P.initial p hp.2 i h
  rw [join_right (not_lt.mp h)]
  exact hv i

end Patch
end
end Diag

#print axioms Diag.from_zero
#print axioms Diag.Patch.finite_to_patch
#print axioms Diag.Patch.fixed_to_patch
#print axioms Diag.Patch.join_left
#print axioms Diag.Patch.join_right
#print axioms Diag.Patch.Accepts.reply
#print axioms Diag.Patch.default_response
