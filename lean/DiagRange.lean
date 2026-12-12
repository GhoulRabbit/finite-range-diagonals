import DiagAnchors

/-!
# The range obstruction

For k continuations there is one common diagonal chosen from k+1 labels.
The common answer may depend on how late the new value arrives. Compactness
is used only after the answers have been synchronized across continuations.
-/
namespace Diag
namespace Patch
variable {A : Family} {P : Patch A}

theorem together (B : Block P (P.k+1)) (q : Fin P.k → Input)
    (near : ∀ j, Match (q j) B.p B.n) :
    ∃ f, P.Accepts B.a f ∧ ∀ j, Diagonal (A.E (q j)) f := by
  have pick (i : ℕ) := common (k:=P.k) (fun j v => A.E (q j) i (B.a v))
    (fun j u v hu hv => B.steady _ (near j) u v
      ((A.eqv _).trans ((A.eqv _).symm hu) hv))
  choose v hv using pick
  refine ⟨join P.cut P.start (fun i => B.a (v i)),
    ⟨join_left _ _ _,fun i hi => ⟨v i,join_right hi⟩⟩,fun j i => ?_⟩
  by_cases h : i < P.cut
  · rw [join_left _ _ _ i h]
    exact P.initial _ (((near j).cut B.wide).trans B.inside) i h
  rw [join_right (not_lt.mp h)]
  exact hv i j

theorem compact_palette {m : ℕ} (a : Fin m → ℕ)
    (g : ℕ → Labels) (pa : ∀ t, P.Accepts a (g t)) :
    ∃ f, Acc g f ∧ P.Accepts a f := by
  let bound (i : ℕ) := max (P.start i) (Finset.univ.sup a)
  have le (t i : ℕ) : g t i ≤ bound i := by
    by_cases b : i < P.cut
    · rw [(pa t).1 i b]
      exact le_max_left _ _
    obtain ⟨v,hv⟩ := (pa t).2 i (not_lt.mp b)
    rw [hv]
    exact le_trans (Finset.le_sup (Finset.mem_univ v)) (le_max_right _ _)
  obtain ⟨f,hf⟩ := accumulate g bound le
  refine ⟨f,hf,fun i hi => ?_,fun i hi => ?_⟩
  · obtain ⟨t,_,same⟩ := hf P.cut
    exact (same i hi).symm.trans ((pa t).1 i hi)
  obtain ⟨t,_,same⟩ := hf (i+1)
  rw [← same i (by omega)]
  exact (pa t).2 i hi

theorem impossible (S : P.Solver) : False := by
  obtain ⟨B⟩ := block S (P.k+1) (le_trans P.lower (Nat.le_succ _)) le_rfl
  obtain ⟨p,reg,here,blank⟩ := A.regular_blank B.p B.n
  choose q rq keep no near using fun t (j : Fin P.k) => A.regular_late p B.n t j.val blank
  have same (t : ℕ) (j : Fin P.k) := (keep t j).trans here
  choose g pa dg using fun t => together B (q t) (same t)
  have reply (t : ℕ) (j : Fin P.k) := (pa t).reply le_rfl (dg t j)
  have valid (t : ℕ) (j : Fin P.k) := B.domain (rq t j) (same t j)
  obtain ⟨f,ac,fa⟩ := compact_palette B.a g pa
  let j0 : Fin P.k := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) P.lower⟩
  have df := A.closed p (fun t => q t j0) g f (fun t => near t j0)
    (fun t => dg t j0) ac
  apply clash (x:=B.n) S.tracks (B.domain reg here) q g near
    (fun t j => ⟨valid t j,reply t j⟩) ⟨f,ac,fa.reply le_rfl df⟩
  intro y
  by_cases sm : y < P.k
  · let j : Fin P.k := ⟨y,sm⟩
    refine ⟨j,0,fun t _ e => ?_⟩
    apply S.correct _ _ (valid t j) (reply t j) B.n
    rw [e]
    exact no t j
  exact ⟨j0,0,fun t _ e => sm (e ▸ S.small _ _ (valid t j0) (reply t j0) B.n)⟩

end Patch

theorem adjacent (A : Family) (k : ℕ) (hk : 2 ≤ k)
    (out : Input → Labels → Labels)
    (cont : Tracks (fun _ => True) (fun p f => A.Free p f ∧ Uses (k+1) f) out)
    (correct : ∀ p f, A.Free p f → Uses (k+1) f → Avoid p (out p f))
    (small : ∀ p f, A.Free p f → Uses (k+1) f → ∀ x, out p f x < k) : False := by
  obtain ⟨_,⟨S⟩⟩ := Patch.fixed_to_patch A k hk out cont correct small
  exact Patch.impossible S

theorem finite_range (A : Family) (out : Input → Labels → Labels)
    (cont : Tracks (fun _ => True) A.Free out)
    (correct : ∀ p f, A.Free p f → Avoid p (out p f))
    (finite : ∀ p f, A.Free p f → ∃ b, ∀ i, out p f i < b) : False := by
  obtain ⟨_,⟨S⟩⟩ := Patch.finite_to_patch A out cont correct finite
  exact Patch.impossible S

end Diag

#print axioms Diag.Patch.together
#print axioms Diag.Patch.compact_palette
#print axioms Diag.Patch.impossible
#print axioms Diag.adjacent
#print axioms Diag.finite_range
