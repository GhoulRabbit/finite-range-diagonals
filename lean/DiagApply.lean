import DiagRange
import DiagRepeat

/-!
# Applying the range obstruction to one explicit family of graph inputs

The family on the hard side is fixed. On the proposed oracle side
we allow an arbitrary continuous positive diagram for each input.
-/
namespace Diag

def Transfer (A : Family) (V W : Labels → Prop)
    (out : Input → Labels → Labels) :=
  Tracks (fun _ => True) (fun p f => A.Free p f ∧ V f) out ∧
  ∀ p f, A.Free p f → V f →
    Diagonal (Universal.Model p) (out p f) ∧ W (out p f)

theorem decode_continuous {A : Family} {V W : Labels → Prop}
    {out : Input → Labels → Labels} (red : Transfer A V W out)
    (finite : ∀ f, W f → ∃ k, Uses k f) :
    Tracks (fun _ => True) (fun p f => A.Free p f ∧ V f)
      (fun p f => Universal.answer (out p f)) := by
  intro p f _ hf x
  obtain ⟨k,u⟩ := finite _ (red.2 p f hf.1 hf.2).2
  obtain ⟨l,hl⟩ := Universal.continuous_at u x
  choose b hb using red.1 p f trivial hf
  refine ⟨(Finset.range l).sup b,fun q g _ hg v a => hl _ ?_⟩
  intro i hi
  have le := Finset.le_sup (f:=b) (Finset.mem_range.mpr hi)
  exact hb i q g trivial hg (v.cut le) (a.cut le)

theorem strict_step (A : Family) (k : ℕ) (hk : 2 ≤ k)
    (out : Input → Labels → Labels) :
    ¬Transfer A (Uses (k+1)) (Uses k) out := by
  intro red
  have cont := decode_continuous red (fun _ h => ⟨k,h⟩)
  apply adjacent A k hk _ cont
  · intro p f hf u
    obtain ⟨d,v⟩ := red.2 p f hf u
    exact (Universal.bounded_decode d v).2.1
  intro p f hf u
  obtain ⟨d,v⟩ := red.2 p f hf u
  exact (Universal.bounded_decode d v).1

theorem strict_finite (A : Family) (out : Input → Labels → Labels) :
    ¬Transfer A (fun _ => True) (fun f => ∃ k, Uses k f) out := by
  intro red
  have cont := decode_continuous red (fun _ h => h)
  apply finite_range A (fun p f => Universal.answer (out p f))
  · intro p f _ hf x
    obtain ⟨n,hn⟩ := cont p f trivial ⟨hf,trivial⟩ x
    exact ⟨n,fun q g _ hg => hn q g trivial ⟨hg,trivial⟩⟩
  · intro p f hf
    obtain ⟨d,k,v⟩ := red.2 p f hf trivial
    exact (Universal.bounded_decode d v).2.1
  intro p f hf
  obtain ⟨d,k,v⟩ := red.2 p f hf trivial
  exact ⟨k,(Universal.bounded_decode d v).1⟩

end Diag

#print axioms Diag.decode_continuous
#print axioms Diag.strict_step
#print axioms Diag.strict_finite
