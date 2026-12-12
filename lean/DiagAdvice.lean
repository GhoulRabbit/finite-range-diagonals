import DiagEdges

/-!
# A compactness obstruction with closed natural-number advice

Advice may be chosen before the avoidance instance is prepared. This
even permits the individual exclusion tests to depend on the advice.
Continuity of the decoder is required only for valid joint answers.
-/
namespace Diag

def Below (m : ℕ) (h : Labels) := ∀ x, h x < m
def Bounded (h : Labels) := ∃ m, Below m h

structure Advice (D : Input → Prop) (V : Labels → Prop) where
  ok : ℕ → Input → Prop
  exists_ok : ∀ p, D p → ∃ a, ok a p
  lost : ∀ a p, D p → ¬ok a p →
    ∃ n, ∀ q, D q → View q p n → ¬ok a q
  ban : ℕ → Input → Rel
  single : ∀ a p, D p → ok a p → Single (ban a p)
  visible : ∀ a p, D p → ok a p → ∀ x y, ban a p x y →
    ∃ n, ∀ q, D q → ok a q → View q p n → ban a q x y
  out : ℕ → Input → Labels → Labels
  cont : ∀ a, Tracks (fun p => D p ∧ ok a p)
    (fun p f => V f ∧ ∀ x, ¬ban a p x (f x)) (out a)
  correct : ∀ a p f, D p → ok a p → V f → (∀ x, ¬ban a p x (f x)) →
    Diagonal (Components p) (out a p f)

namespace Advice
variable {D : Input → Prop} {V : Labels → Prop}
variable (S : Advice D V)

theorem obstruct {k : ℕ} (hk : 0 < k) (capacity : ∀ f, Below (k+1) f → V f)
    (a x : ℕ) (p : Input) (base : D p) (stable : S.ok a p)
    (q : ℕ → Fin k → Input)
    (legal : ∀ t j, D (q t j) ∧ S.ok a (q t j))
    (near : ∀ t j n, n ≤ t → View (q t j) p n)
    (cover : ∀ y, ∃ j, ∀ t, Components (q t j) x y) : False := by
  have pick (t i : ℕ) := common (k:=k)
    (fun j v => S.ban a (q t j) i v.val) (fun j u v hu hv =>
      Fin.ext (S.single a _ (legal t j).1 (legal t j).2 i _ _ hu hv))
  choose v hv using pick
  let g : ℕ → Labels := fun t i => (v t i).val
  have small (t : ℕ) : Below (k+1) (g t) := fun i => (v t i).isLt
  have safe (t : ℕ) (j : Fin k) : ∀ i, ¬S.ban a (q t j) i (g t i) := fun i => hv t i j
  obtain ⟨f,ac⟩ := accumulate g (fun _ => k)
    (fun t i => Nat.le_of_lt_succ (small t i))
  have sf : Below (k+1) f := by
    intro i
    obtain ⟨t,_,h⟩ := ac (i+1)
    rw [← h i (by omega)]
    exact small t i
  have lim : ∀ i, ¬S.ban a p i (f i) := by
    intro i bad
    let j : Fin k := ⟨0,hk⟩
    obtain ⟨n,hn⟩ := S.visible a p base stable i (f i) bad
    obtain ⟨t,ht,matchAt⟩ := ac (max n (i+1))
    apply safe t j i
    rw [matchAt i (by omega)]
    exact hn _ (legal t j).1 (legal t j).2 (near t j n (by omega))
  apply clash (x:=x) (S.cont a) ⟨base,stable⟩ q g near
    (fun t j => ⟨legal t j,capacity _ (small t),safe t j⟩)
    ⟨f,ac,capacity _ sf,lim⟩
  intro y
  obtain ⟨j,hj⟩ := cover y
  refine ⟨j,0,fun t _ ey => ?_⟩
  apply S.correct a _ (g t) (legal t j).1 (legal t j).2
    (capacity _ (small t)) (safe t j) x
  rw [ey]
  exact hj t

end Advice
end Diag

#print axioms Diag.Advice.obstruct
