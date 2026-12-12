import DiagAdvice

/-!
# Closed advice fails already on two neighboring class counts

To find a common advice value we only need total assignments of
non-roots to roots. Silence at one extra point supplies the limit name.
-/
namespace Diag

def Exactly (E : Rel) (k : ℕ) :=
  ∃ a : Fin k → ℕ, Distinct E a ∧ ∀ i, ∃ j, E i (a j)

def Counts (m : ℕ) (p : Input) :=
  Exactly (Components p) m ∨ Exactly (Components p) (m+1)

abbrev Table (m : ℕ) := ℕ → ℕ × Fin m

namespace Counts

def full {m : ℕ} (v : Table m) : Input :=
  fun i => if i < m then none else some ((v i).1,(v i).2.val)

def hole {m : ℕ} (v : Table m) (x : ℕ) : Input :=
  fun i => if i = x then none else full v i

theorem count_full {m : ℕ} (v : Table m) : Exactly (Components (full v)) m := by
  refine ⟨Fin.val,fun i j e => Fin.ext (separate (p:=full v)
    (if_pos i.isLt) (if_pos j.isLt) e),fun i => ?_⟩
  by_cases hi : i < m
  · exact ⟨⟨i,hi⟩,Relation.EqvGen.refl _⟩
  exact ⟨(v i).2,Relation.EqvGen.rel _ _ ⟨(v i).1,if_neg hi⟩⟩

theorem count_hole {m : ℕ} (v : Table m) (x : ℕ) (mx : m ≤ x) :
    Exactly (Components (hole v x)) (m+1) := by
  let E := Components (hole v x)
  let a : Fin (m+1) → ℕ := Fin.cons x Fin.val
  have roots (j : Fin m) : hole v x j.val = none := by
    simp [hole,full,show j.val ≠ x by omega,j.isLt]
  have hx : hole v x x = none := if_pos rfl
  have d : Distinct E a := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · intro e
      rename_i j
      have bad := separate hx (roots j) (by simpa [E,a] using e)
      omega
    · intro e
      rename_i i
      have bad := separate (roots i) hx (by simpa [E,a] using e)
      omega
    · intro e
      rename_i i j
      exact congrArg Fin.succ (Fin.ext (separate (roots i) (roots j) (by simpa [E,a] using e)))
  refine ⟨a,d,fun i => ?_⟩
  by_cases h : i = x
  · subst i
    exact ⟨0,by simpa [a] using (Relation.EqvGen.refl (r:=Forbid (hole v x)) x)⟩
  by_cases hi : i < m
  · refine ⟨(⟨i,hi⟩ : Fin m).succ,?_⟩
    simpa [a] using (Relation.EqvGen.refl (r:=Forbid (hole v x)) i)
  refine ⟨(v i).2.succ,Relation.EqvGen.rel _ _ ⟨(v i).1,?_⟩⟩
  simp [hole,full,h,hi,a]

theorem stable {m : ℕ} (hm : 0 < m) {V : Labels → Prop} (S : Advice (Counts m) V) :
    ∃ a, ∃ v : Table m, ∃ n, ∀ w, Match w v n → S.ok a (full w) := by
  classical
  by_contra! bad
  let P (a : ℕ) (w : Table m) := ¬ S.ok a (full w)
  have step (a : ℕ) (v : Table m) (n : ℕ) :
      ∃ w r, n < r ∧ Match w v n ∧ ∀ u, Match u w r → P a u := by
    obtain ⟨w,hw,fail⟩ := bad a v n
    obtain ⟨l,hl⟩ := S.lost a (full w) (.inl (count_full w)) fail
    refine ⟨w,max (n+1) l,by omega,hw,fun u hu => hl _ (.inl (count_full u)) ?_⟩
    apply Match.view
    intro i hi
    simp only [full,hu i (by omega)]
  obtain ⟨w,_,hw⟩ := dense_meet P step (fun _ => (0,⟨0,hm⟩)) 0
  obtain ⟨a,ha⟩ := S.exists_ok _ (.inl (count_full w))
  exact hw a ha

theorem obstruction {m : ℕ} (hm : 2 ≤ m) (S : Advice (Counts m) (Below (m+1))) :
    False := by
  have pos : 0 < m := by omega
  obtain ⟨a,v,n,st⟩ := stable pos S
  let x := max m n
  let p := hole v x
  have dp : Counts m p := .inr (count_hole v x (le_max_left _ _))
  let w (t : ℕ) (j : Fin m) : Table m := fun i => if i = x then (t,j) else v i
  let q (t : ℕ) (j : Fin m) := full (w t j)
  have ok (t : ℕ) (j : Fin m) : Counts m (q t j) ∧ S.ok a (q t j) := by
    refine ⟨.inl (count_full _),st _ (fun i hi => ?_)⟩
    exact if_neg (by unfold x; omega)
  have mx : ¬x < m := not_lt.mpr (le_max_left _ _)
  have near (t : ℕ) (j : Fin m) (l : ℕ) (lt : l ≤ t) : View (q t j) p l := by
    intro i _
    by_cases h : i = x
    · subst i
      simp [p,hole,q,full,w,mx,showAt,lt]
    simp [p,hole,q,full,w,h]
  have kept : S.ok a p := by
    by_contra fail
    obtain ⟨u,hu⟩ := S.lost a p dp fail
    let j : Fin m := ⟨0,pos⟩
    exact hu _ (ok u j).1 (near u j u le_rfl) (ok u j).2
  apply S.obstruct pos (fun _ h => h) a x p dp kept q ok near
  intro y
  by_cases small : y < m
  · exact ⟨⟨y,small⟩,fun t => Relation.EqvGen.rel _ _ ⟨t,by simp [q,full,w,mx]⟩⟩
  by_cases eq : y = x
  · subst y
    exact ⟨⟨0,pos⟩,fun _ => Relation.EqvGen.refl _⟩
  let j := (v y).2
  refine ⟨j,fun t => Relation.EqvGen.trans _ j.val _
    (Relation.EqvGen.rel _ _ ⟨t,by simp [q,full,w,mx]⟩)
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨(v y).1,?_⟩))⟩
  simp [q,full,w,eq,small,j]

end Counts
end Diag

#print axioms Diag.Counts.count_full
#print axioms Diag.Counts.count_hole
#print axioms Diag.Counts.stable
#print axioms Diag.Counts.obstruction
