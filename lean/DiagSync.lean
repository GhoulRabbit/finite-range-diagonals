import DiagPanels

/-!
# Synchronizing replies to a finite list of oracles

Different continuations need agree only on an increasing prefix.
A large palette synchronizes at once. A small complete palette
synchronizes after the class of the coordinate has been seen.
-/
namespace Diag.Power

variable {m r s : ℕ}

def Possible (m : ℕ) (A : ℕ → Fin m → ℕ → ℕ → Prop) :=
  ∀ x, (∀ t j, ∃ y, A t j x y) ∧ ∃ b, ∀ t ≥ b, ∃ y, ∀ j, A t j x y

theorem synchronize {A : ℕ → Fin m → ℕ → ℕ → Prop} (h : Possible m A)
    (hm : 2 ≤ m) (B : Labels) (bound : ∀ t j x y, A t j x y → y ≤ B x) :
    ∃ f : Labels, ∀ n, ∃ t ≥ n, ∀ j, ∃ g : Labels, Match g f n ∧ ∀ x, A t j x (g x) := by
  classical
  choose b hb using fun x => (h x).2
  choose y hy using fun t j x => (h x).1 t j
  let zero : Fin m := ⟨0,by omega⟩
  have chooseAll (t x : ℕ) : ∃ z, z ≤ B x ∧ (b x ≤ t → ∀ j, A t j x z) := by
    by_cases lt : b x ≤ t
    · obtain ⟨z,hz⟩ := hb x t lt
      exact ⟨z,bound t zero x z (hz zero),fun _ => hz⟩
    exact ⟨0,Nat.zero_le _,fun le => (lt le).elim⟩
  choose a ha using chooseAll
  obtain ⟨f,ac⟩ := accumulate a B (fun t x => (ha t x).1)
  refine ⟨f,fun n => ?_⟩
  obtain ⟨t,ht,eq⟩ := ac (max n ((Finset.range n).sup b))
  refine ⟨t,by omega,fun j =>
    ⟨fun x => if x < n then a t x else y t j x,fun x hx =>
      (if_pos hx).trans (eq x (by omega)),fun x => ?_⟩⟩
  dsimp only
  split
  · rename_i hx
    have le := Finset.le_sup (f:=b) (Finset.mem_range.mpr hx)
    exact (ha t x).2 (by omega) j
  exact hy t j x

def Allowed (a : Fin (m+1) → ℕ) (E : ℕ → Fin m → Rel) (t : ℕ) (j : Fin m)
    (x y : ℕ) := (∃ l, y = a l) ∧ ¬E t j x y

theorem large_sync (a : Fin (m+1) → ℕ) (E : ℕ → Fin m → Rel)
    (e : ∀ t j, Equivalence (E t j)) (d : ∀ t j, Distinct (E t j) a) :
    Possible m (Allowed a E) := by
  intro x
  have shared (t : ℕ) := common (k:=m) (fun j u => E t j x (a u))
    (fun j u v g h => d t j u v ((e t j).trans ((e t j).symm g) h))
  constructor
  · intro t j
    obtain ⟨u,hu⟩ := shared t
    exact ⟨a u,⟨u,rfl⟩,hu j⟩
  refine ⟨0,fun t _ => ?_⟩
  obtain ⟨u,hu⟩ := shared t
  exact ⟨a u,fun j => ⟨⟨u,rfl⟩,hu j⟩⟩

theorem small_sync (hm : 2 ≤ m) (a : Fin m → ℕ) (E : ℕ → Fin m → Rel)
    (e : ∀ t j, Equivalence (E t j)) (d : ∀ t j, Distinct (E t j) a)
    (cover : ∀ x, ∃ b l, ∀ t ≥ b, ∀ j, E t j x (a l)) :
    ∃ c, Possible m (Allowed c E) := by
  let z : Fin m := ⟨0,by omega⟩
  let o : Fin m := ⟨1,by omega⟩
  let c : Fin (m+1) → ℕ := Fin.cons (a z) a
  have on (i : Fin m) : ∃ l, a i = c l := ⟨i.succ,by simp [c]⟩
  have diff (i : Fin m) : ∃ l, l ≠ i := by
    by_cases h : i = z
    · subst i
      exact ⟨o,fun eq => absurd (congrArg Fin.val eq) (by decide : (1 : ℕ) ≠ 0)⟩
    exact ⟨z,Ne.symm h⟩
  have safe (t : ℕ) (j : Fin m) (x : ℕ) {l i : Fin m}
      (h : E t j x (a i)) (ne : l ≠ i) : ¬E t j x (a l) :=
    fun g => ne (d t j _ _ ((e t j).trans ((e t j).symm g) h))
  refine ⟨c,fun x => ⟨fun t j => ?_,?_⟩⟩
  · by_cases h : E t j x (a z)
    · obtain ⟨l,ne⟩ := diff z
      exact ⟨a l,on l,safe t j x h ne⟩
    exact ⟨a z,on z,h⟩
  obtain ⟨b,i,h⟩ := cover x
  obtain ⟨l,ne⟩ := diff i
  exact ⟨b,fun t ht => ⟨a l,fun j => ⟨on l,safe t j x (h t ht j) ne⟩⟩⟩

theorem boards (hm : 2 ≤ m) (E : Fin r → ℕ → Fin m → Rel)
    (choices : ∀ i, ∃ c, Possible m (Allowed c (E i))) :
    ∃ (c : Fin r → Fin (m+1) → ℕ) (f : Labels), ∀ n, ∃ t ≥ n, ∀ j, ∃ g : Labels,
      Match g f n ∧ ∀ i : Fin r, Diagonal (E i t j) (row g i) ∧ ∀ x, ∃ l, row g i x = c i l := by
  classical
  choose c hc using choices
  let A (t : ℕ) (j : Fin m) (x y : ℕ) :=
    if h : x.unpair.1 < r then
      let i : Fin r := ⟨x.unpair.1,h⟩
      Allowed (c i) (E i) t j x.unpair.2 y
    else y = 0
  have ok : Possible m A := by
    intro x
    by_cases h : x.unpair.1 < r
    · simpa only [A,dif_pos h] using hc ⟨x.unpair.1,h⟩ x.unpair.2
    simp only [A,dif_neg h]
    exact ⟨fun _ _ => ⟨0,rfl⟩,0,fun _ _ => ⟨0,fun _ => rfl⟩⟩
  let B := Finset.univ.sup fun i => Finset.univ.sup (c i)
  have bound (t j x y) (a : A t j x y) : y ≤ B := by
    unfold A at a
    split at a
    · rename_i h
      let i : Fin r := ⟨x.unpair.1,h⟩
      obtain ⟨⟨l,rfl⟩,_⟩ := a
      exact le_trans (Finset.le_sup (f:=c i) (Finset.mem_univ l))
        (Finset.le_sup (f:=fun z => Finset.univ.sup (c z)) (Finset.mem_univ i))
    subst y
    exact Nat.zero_le _
  obtain ⟨f,hf⟩ := synchronize ok hm (fun _ => B) bound
  refine ⟨c,f,fun n => ?_⟩
  obtain ⟨t,ge,ht⟩ := hf n
  refine ⟨t,ge,fun j => ?_⟩
  obtain ⟨g,eq,hg⟩ := ht j
  refine ⟨g,eq,fun i => ?_⟩
  have localOK (x : ℕ) : Allowed (c i) (E i) t j x (row g i x) := by
    simpa [A,row,i.isLt] using hg (Nat.pair i x)
  exact ⟨fun x => (localOK x).2,fun x => (localOK x).1⟩

end Diag.Power

#print axioms Diag.Power.synchronize
#print axioms Diag.Power.large_sync
#print axioms Diag.Power.small_sync
#print axioms Diag.Power.boards
