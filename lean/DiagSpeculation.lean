import DiagRepeat
import Mathlib.Data.Finset.Union

/-!
# A single finite batch eventually suffices for each fixed oracle

An initial batch can include every query with a short list of small
labels. The first-repeat procedure can then reuse those answers. At
large enough coordinates all queries are present in that initial batch.
-/
namespace Diag.Universal

def menus (n : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | l+1 => insert [] ((Finset.range (n+1)).biUnion fun y =>
      (menus n l).image (fun L => y :: L))

def speculative (n : ℕ) : Finset ℕ := (menus n n).image (fun L => slot L n)

theorem menus_complete (n l : ℕ) (L : List ℕ)
    (short : L.length ≤ l) (small : ∀ y ∈ L, y ≤ n) : L ∈ menus n l := by
  induction l generalizing L with
  | zero =>
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this,menus]
  | succ l ih =>
    cases L with
    | nil => simp [menus]
    | cons y L =>
      have hy := small y (by simp)
      rw [menus]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      refine ⟨y,Finset.mem_range.mpr (by omega),Finset.mem_image.mpr ⟨L,?_,rfl⟩⟩
      exact ih L (by simpa using short) (fun i hi => small i (by simp [hi]))

theorem eventual {k : ℕ} {f : Labels} (u : Uses k f) :
    ∃ b, ∀ n ≥ b, ∀ g : Labels, (∀ i ∈ speculative n, g i = f i) →
      endAt g n = endAt f n ∧ answer g n = answer f n := by
  obtain ⟨l,hl⟩ := u.bound
  refine ⟨max k l,fun n hn g h => replay u (fun t ht => h _ ?_)⟩
  apply Finset.mem_image.mpr
  refine ⟨record f n t,menus_complete _ _ _ ?_ ?_,rfl⟩
  · rw [length_record]
    have := (first u n).1
    omega
  intro y mem
  obtain ⟨i,rfl⟩ := obtained _ _ _ _ mem
  specialize hl i
  omega

end Diag.Universal

#print axioms Diag.Universal.menus_complete
#print axioms Diag.Universal.eventual
