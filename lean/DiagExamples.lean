import DiagMain

/-!
# Worked examples for the two comparison tests

`rect m k` represents D(m+2, k+2). The two subtractions of 2 let us
quantify over all allowed integer bounds without separate inequalities.
-/
namespace Diag.Spec
def rect (m k : ℕ) : Spec :=
  ⟨some (m+2), by intro a e; simp at e; omega, .fixed (k+2) (by omega)⟩

theorem rect_iff (m k n l : ℕ) :
    (rect m k).Reduces (rect n l) ↔ l ≤ k ∧ min n l ≤ min m k := by
  rw [classification]
  simp [Fits, Cap.Covers, Cap.admits, needs, rect]
  constructor
  · rintro ⟨a,b⟩
    have a' := a (l + 2) (le_refl _)
    have b' := b (min n l + 2) (by omega) (by omega)
    omega
  · rintro ⟨a,b⟩
    constructor
    · intros; omega
    · intros; omega

theorem ordered_pair :
    (rect 2 4).Reduces (rect 1 3) ∧ ¬(rect 1 3).Reduces (rect 2 4) := by
  simp only [rect_iff]
  decide

theorem crossed_pair :
    ¬ (rect 1 4).Reduces (rect 2 3) ∧ ¬(rect 2 3).Reduces (rect 1 4) := by
  simp only [rect_iff]
  decide
end Diag.Spec
#print axioms Diag.Spec.rect_iff
#print axioms Diag.Spec.ordered_pair
#print axioms Diag.Spec.crossed_pair
