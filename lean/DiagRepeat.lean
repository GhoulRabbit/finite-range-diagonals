import DiagUniversal
import DiagAdvice
import Mathlib.Data.Finset.Card

/-!
# Adaptive decoding without a bound as input

At time t the list contains t replies. The first hit is detected by
one further call. Its zero-based position is a legal answer, and it is
less than every upper bound on the number of distinct oracle labels.
-/
namespace Diag
namespace Universal
noncomputable section

def record (f : Labels) (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | t+1 => f (slot (record f n t) n) :: record f n t

def query (f : Labels) (n t : ℕ) := slot (record f n t) n
def Hit (f : Labels) (n t : ℕ) := f (query f n t) ∈ record f n t

theorem length_record (f : Labels) (n t : ℕ) : (record f n t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [record,ih]

theorem obtained (f : Labels) (n t y : ℕ) (mem : y ∈ record f n t) :
    ∃ i, y = f i := by
  induction t with
  | zero => simp [record] at mem
  | succ t ih =>
    rw [record,List.mem_cons] at mem
    exact mem.elim (fun h => ⟨_,h⟩) ih

theorem fresh (f : Labels) (n t : ℕ) (h : ∀ i < t, ¬Hit f n i) :
    (record f n t).Nodup := by
  induction t with
  | zero => exact List.nodup_nil
  | succ t ih =>
    rw [record,List.nodup_cons]
    exact ⟨h t (by omega),ih (fun i hi => h i (by omega))⟩

theorem repeat_by {k : ℕ} {f : Labels} (u : Uses k f) (n : ℕ) :
    ∃ t ≤ k, Hit f n t := by
  by_contra! never
  have nd := fresh f n (k+1) (fun i h => never i (by omega))
  obtain ⟨a,ha⟩ := u
  have sub : (record f n (k+1)).toFinset ⊆ Finset.univ.image a := by
    intro y hy
    obtain ⟨i,rfl⟩ := obtained _ _ _ _ (List.mem_toFinset.mp hy)
    obtain ⟨j,hj⟩ := ha i
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj.symm⟩
  have c := le_trans (Finset.card_le_card sub) Finset.card_image_le
  rw [List.toFinset_card_of_nodup nd,length_record,Finset.card_fin] at c
  omega

open scoped Classical in
def endAt (f : Labels) (n : ℕ) : ℕ :=
  if h : ∃ t, Hit f n t then Nat.find h else 0

def answer (f : Labels) (n : ℕ) : ℕ :=
  (record f n (endAt f n)).idxOf (f (query f n (endAt f n)))

theorem first {k : ℕ} {f : Labels} (u : Uses k f) (n : ℕ) :
    endAt f n ≤ k ∧ Hit f n (endAt f n) ∧ ∀ i < endAt f n, ¬Hit f n i := by
  classical
  obtain ⟨t,ht,h⟩ := repeat_by u n
  have ex : ∃ i, Hit f n i := ⟨t,h⟩
  rw [endAt,dif_pos ex]
  exact ⟨le_trans (Nat.find_min' ex h) ht,Nat.find_spec ex,fun _ a => Nat.find_min ex a⟩

theorem bounded_decode {p : Input} {k : ℕ} {f : Labels} (d : Diagonal (Model p) f)
    (u : Uses k f) : Below k (answer f) ∧ Avoid p (answer f) ∧
      ∀ n, endAt f n + 1 ≤ k+1 := by
  refine ⟨fun n => ?_,fun n => ?_,fun n => Nat.succ_le_succ (first u n).1⟩
  · obtain ⟨le,h,_⟩ := first u n
    have small := List.idxOf_lt_length_iff.mpr h
    rw [length_record] at small
    exact lt_of_lt_of_le small le
  exact decode d n _ (first u n).2.1

theorem agree_history {f g : Labels} {n l : ℕ}
    (a : ∀ t < l, g (query f n t) = f (query f n t)) :
    ∀ t ≤ l, record g n t = record f n t := by
  intro t
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    intro h
    rw [record,record,ih (by omega),show g (slot (record f n t) n) = _ from a t h]
    rfl
 
theorem replay {k : ℕ} {f g : Labels} {n : ℕ} (u : Uses k f)
    (a : ∀ t ≤ endAt f n, g (query f n t) = f (query f n t)) :
    endAt g n = endAt f n ∧ answer g n = answer f n := by
  classical
  let l := endAt f n
  have eq := agree_history (n:=n) (l:=l) (fun t h => a t (le_of_lt h))
  have same (t : ℕ) (h : t ≤ l) : Hit g n t ↔ Hit f n t := by
    unfold Hit query
    rw [eq t h,show g (slot (record f n t) n) = _ from a t h]
    rfl
  have hit : Hit g n l := (same l le_rfl).mpr (first u n).2.1
  have ex : ∃ t, Hit g n t := ⟨l,hit⟩
  have eg : endAt g n = l := by
    rw [endAt,dif_pos ex]
    refine le_antisymm (Nat.find_min' ex hit) (le_of_not_gt fun h => ?_)
    exact (first u n).2.2 _ h ((same _ h.le).mp (Nat.find_spec ex))
  refine ⟨eg,?_⟩
  unfold answer query
  rw [eg,eq l le_rfl,show g (slot (record f n l) n) = _ from a l le_rfl]
  rfl

theorem continuous_at {k : ℕ} {f : Labels} (u : Uses k f) (n : ℕ) :
    ∃ b, ∀ g, Match g f b → answer g n = answer f n := by
  let Q := Finset.range (endAt f n + 1)
  refine ⟨Q.sup (query f n) + 1,fun g h => (replay (n:=n) u (g:=g) ?_).2⟩
  exact fun t ht => h _ (Nat.lt_succ_of_le (Finset.le_sup
    (show t ∈ Q from Finset.mem_range.mpr (Nat.lt_succ_of_le ht))))

end
end Universal
end Diag

#print axioms Diag.Universal.length_record
#print axioms Diag.Universal.obtained
#print axioms Diag.Universal.fresh
#print axioms Diag.Universal.repeat_by
#print axioms Diag.Universal.first
#print axioms Diag.Universal.bounded_decode
#print axioms Diag.Universal.agree_history
#print axioms Diag.Universal.replay
#print axioms Diag.Universal.continuous_at
