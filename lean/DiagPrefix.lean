import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Relation

/-!
# Cylinders and finite palettes

All limits below use only finite information. The second argument of
`Diag.Acc` is an accumulation point along an unbounded set of stages.
-/
namespace Diag

abbrev Labels := ℕ → ℕ
def Match {α : Type} (p q : ℕ → α) (n : ℕ) : Prop := ∀ i < n, p i = q i

namespace Match
variable {α : Type} {p q r : ℕ → α} {n m : ℕ}
theorem self (p : ℕ → α) (n : ℕ) : Match p p n := fun _ _ => rfl
theorem symm (h : Match p q n) : Match q p n := fun i hi => (h i hi).symm
theorem trans (h : Match p q n) (g : Match q r n) : Match p r n :=
  fun i hi => (h i hi).trans (g i hi)
theorem cut (h : Match p q n) (le : m ≤ n) : Match p q m :=
  fun i hi => h i (lt_of_lt_of_le hi le)
end Match

theorem fuse {α : Type} (p : ℕ → ℕ → α) (n : ℕ → ℕ)
    (grow : ∀ t, n t < n (t+1)) (same : ∀ t, Match (p (t+1)) (p t) (n t)) :
    ∃ q, ∀ t, Match q (p t) (n t) := by
  have inc : StrictMono n := strictMono_nat_of_lt_succ grow
  have tower (t u : ℕ) (le : t ≤ u) : Match (p u) (p t) (n t) := by
    induction u, le using Nat.le_induction with
    | base => exact Match.self _ _
    | succ i h ih => exact ((same i).cut (inc.monotone h)).trans ih
  refine ⟨fun i => p (i+1) i, fun t i hi => ?_⟩
  rcases le_total t (i+1) with h|h
  · exact tower t _ h i hi
  · exact (tower _ t h i (lt_of_lt_of_le (Nat.lt_succ_self i) (inc.id_le _))).symm

/-- A countable family of dense requirements imposed one cylinder at a time. -/
theorem dense_meet {α : Type} (P : ℕ → (ℕ → α) → Prop)
    (step : ∀ t p n, ∃ q m, n < m ∧ Match q p n ∧ ∀ z, Match z q m → P t z)
    (p : ℕ → α) (n : ℕ) :
    ∃ z, Match z p n ∧ ∀ t, P t z := by
  choose q m grow same full using step
  let c : ℕ → (ℕ → α) × ℕ :=
    Nat.rec (p,n) fun t a => (q t a.1 a.2, m t a.1 a.2)
  obtain ⟨z,hz⟩ := fuse (fun t => (c t).1) (fun t => (c t).2)
    (fun t => grow t (c t).1 (c t).2) (fun t => same t (c t).1 (c t).2)
  exact ⟨z,hz 0,fun t => full t (c t).1 (c t).2 z (hz (t+1))⟩

def Often (P : ℕ → Prop) := ∀ n, ∃ t ≥ n, P t
def Acc (g : ℕ → Labels) (f : Labels) := ∀ n, ∃ t ≥ n, Match (g t) f n

theorem often_colour {P : ℕ → Prop} (h : Often P) (g : ℕ → ℕ)
    (b : ℕ) (bound : ∀ t, g t ≤ b) :
    ∃ i ≤ b, Often fun t => P t ∧ g t = i := by
  classical
  by_contra bad
  have fail (i : ℕ) : ∃ n, ∀ t ≥ n, P t → g t ≠ i := by
    by_cases small : i ≤ b
    · have v : ¬ Often (fun t => P t ∧ g t = i) := fun H => bad ⟨i,small,H⟩
      simpa [Often,not_forall] using v
    exact ⟨0,fun t _ _ => (lt_of_le_of_lt (bound t) (not_le.mp small)).ne⟩
  choose n hn using fail
  obtain ⟨t,ht,p⟩ := h ((Finset.range (b+1)).sup n)
  have hgt : g t ∈ Finset.range (b+1) := Finset.mem_range.mpr (by specialize bound t; omega)
  exact hn (g t) t (le_trans (Finset.le_sup (f:=n) hgt) ht) p rfl

theorem accumulate (g : ℕ → Labels) (b : Labels) (bound : ∀ t i, g t i ≤ b i) :
    ∃ f, Acc g f := by
  classical
  let Good (n : ℕ) (p : Labels) := Often fun t => Match (g t) p n
  have step (n : ℕ) (p : {p // Good n p}) :
      ∃ q : {q // Good (n+1) q}, Match q.1 p.1 n := by
    obtain ⟨v,_,hv⟩ := often_colour p.2 (fun t => g t n) (b n) (fun t => bound t n)
    let q : Labels := fun i => if i = n then v else p.val i
    have same : Match q p.val n := fun i hi => if_neg (ne_of_lt hi)
    refine ⟨⟨q,?_⟩,same⟩
    intro k
    obtain ⟨t,ht,h1,h2⟩ := hv k
    refine ⟨t,ht,fun i hi => ?_⟩
    by_cases he : i = n
    · subst i
      simpa [q] using h2
    exact (h1 i (by omega)).trans (same i (by omega)).symm
  choose q same using step
  let p : (n : ℕ) → {p // Good n p} :=
    Nat.rec ⟨fun _ => 0,fun n => ⟨n,le_rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩ q
  obtain ⟨f,hf⟩ := fuse (fun i => (p i).val) id (fun i => Nat.lt_succ_self i)
    (fun i => same i (p i))
  refine ⟨f,fun n => ?_⟩
  obtain ⟨t,ht,hh⟩ := (p n).property n
  exact ⟨t,ht,hh.trans (hf n).symm⟩

/-- A row of the common answer has to omit at most one label per input. -/
theorem common {k : ℕ} (ban : Fin k → Fin (k+1) → Prop)
    (one : ∀ j a b, ban j a → ban j b → a = b) :
    ∃ a, ∀ j, ¬ban j a := by
  by_contra! fail
  choose j hj using fail
  have inj : Function.Injective j := by
    intro a b h
    exact one (j b) a b (h ▸ hj a) (hj b)
  have h := Fintype.card_le_of_injective j inj
  simp only [Fintype.card_fin] at h
  omega

end Diag

#print axioms Diag.Match.self
#print axioms Diag.Match.symm
#print axioms Diag.Match.trans
#print axioms Diag.Match.cut
#print axioms Diag.fuse
#print axioms Diag.dense_meet
#print axioms Diag.often_colour
#print axioms Diag.accumulate
#print axioms Diag.common
