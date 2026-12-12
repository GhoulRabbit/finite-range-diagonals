import DiagSpec

/-!
# Necessity of the two inequalities

An infinite transversal on the hard instance tests range inclusion.
Two adjacent finite class counts test the remaining class inequality.
-/
namespace Diag.Spec
variable {A B : Spec}

theorem fixed_test (red : A.Reduces B) {k : ℕ} (hk : 2 ≤ k)
    (a : A.cap = .fixed k hk) (room : B.cap.admits (k+1)) : False := by
  obtain ⟨V,out,cont,correct⟩ := red _ (hard A)
  have widen (p : Input) (f : Labels) (d : V.family.Free p f) (u : Uses (k+1) f) :
      V.Sol p f := ⟨d,Cap.grant room u⟩
  apply strict_step V.family k hk out
  constructor
  · intro p f _ h x
    obtain ⟨n,hn⟩ := cont p f trivial (widen p f h.1 h.2) x
    exact ⟨n,fun q g _ hg => hn q g trivial (widen q g hg.1 hg.2)⟩
  intro p f d u
  obtain ⟨h,v⟩ := correct p f trivial (widen p f d u)
  rw [a] at v
  exact ⟨h,v⟩

theorem finite_test (red : A.Reduces B) (b : B.cap = .free) : A.cap = .free := by
  by_contra a
  obtain ⟨V,out,cont,correct⟩ := red _ (hard A)
  have widen (p : Input) (f : Labels) (d : V.family.Free p f) :
      V.Sol p f := ⟨d,by rw [b]; trivial⟩
  apply strict_finite V.family out
  constructor
  · intro p f _ h x
    obtain ⟨n,hn⟩ := cont p f trivial (widen p f h.1) x
    exact ⟨n,fun q g _ hg => hn q g trivial (widen q g hg.1)⟩
  intro p f d _
  obtain ⟨h,v⟩ := correct p f trivial (widen p f d)
  exact ⟨h,Cap.finite_of_ne a v⟩

theorem range_test (red : A.Reduces B) : A.cap.Covers B.cap := by
  refine ⟨finite_test red,fun i hi => ?_⟩
  cases a : A.cap with
  | finite | free => trivial
  | fixed k hk =>
    change i ≤ k
    by_contra! gt
    exact fixed_test red hk a (Cap.cut hi gt)

theorem floor_test (red : A.Reduces B) (i : ℕ) (hi : B.needs i)
    (cap : B.cap.admits i) : A.needs i := by
  intro m eq
  by_contra! gt
  have hm := A.valid m eq
  obtain ⟨V,out,cont,correct⟩ := red _ (narrow A eq)
  let W := V.wide (cut hi (show m+1 ≤ i from gt))
  have widen (p : Input) (f : Labels) (h : W.Walker p f) : V.Sol p f :=
    ⟨h.1,Cap.grant (Cap.cut cap gt) h.2⟩
  have tracks : Tracks (Counts m) W.Walker out := by
    intro p f hp hf x
    obtain ⟨n,hn⟩ := cont p f hp (widen p f hf) x
    exact ⟨n,fun q g dq hg => hn q g dq (widen q g hg)⟩
  exact Wide.strict_floor hm W out tracks
    (fun p f dp h => (correct p f dp (widen p f h)).1)

theorem necessity (red : A.Reduces B) : A.Fits B :=
  ⟨range_test red,floor_test red⟩

end Diag.Spec

#print axioms Diag.Spec.fixed_test
#print axioms Diag.Spec.finite_test
#print axioms Diag.Spec.range_test
#print axioms Diag.Spec.floor_test
#print axioms Diag.Spec.necessity
