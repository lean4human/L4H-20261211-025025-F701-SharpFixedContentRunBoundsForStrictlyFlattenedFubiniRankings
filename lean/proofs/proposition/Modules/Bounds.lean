import D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent
import Mathlib

open Finset
open D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent

def fubiniLabel {m : ℕ} (i : Fin m) : ℕ := i.val + 1

theorem fubiniLabel_mem {m : ℕ} (i : Fin m) : fubiniLabel i ∈ Icc 1 m := by
  have := i.isLt
  simp only [mem_Icc, fubiniLabel]
  omega

theorem fubiniSup (m : ℕ) (a : ℕ → ℕ) :
    maxMultiplicity (fun i : Fin m => a (fubiniLabel i)) = (Icc 1 m).sup a := by
  unfold maxMultiplicity
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    exact Finset.le_sup (fubiniLabel_mem i)
  · apply Finset.sup_le
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    let i : Fin m := ⟨j - 1, by omega⟩
    have h : fubiniLabel i = j := by change j - 1 + 1 = j; omega
    simpa only [h] using (Finset.le_sup (s := (univ : Finset (Fin m)))
      (f := fun i => a (fubiniLabel i)) (mem_univ i))

theorem fubiniTail (m : ℕ) (a : ℕ → ℕ) (t : ℕ) (ht : 1 ≤ t) :
    tail (fun i : Fin m => a (fubiniLabel i)) (t - 1) = ∑ j ∈ Icc t m, a j := by
  unfold tail
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun i _ => fubiniLabel i)
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    have hb := i.isLt
    simp only [mem_Icc, fubiniLabel]
    omega
  · intro x hx y hy h
    exact Fin.ext (by unfold fubiniLabel at h; omega)
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    let i : Fin m := ⟨j - 1, by omega⟩
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · change t - 1 ≤ j - 1
      omega
    · change j - 1 + 1 = j
      omega
  · intro i _
    rfl

def fubiniFoldBound (m : ℕ) (a : ℕ → ℕ) : ℕ :=
  (List.range (m - 1)).foldl
    (fun bound k =>
      let t := k + 2
      min bound (t - 1 + (∑ i ∈ Icc t m, a i) / 2)) m

private theorem fubiniFold_iff (f : ℕ → ℕ) (xs : List ℕ) (b r : ℕ) :
    r ≤ xs.foldl (fun c k => min c (f k)) b ↔ r ≤ b ∧ ∀ k ∈ xs, r ≤ f k := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, le_min_iff, List.forall_mem_cons]
    tauto

theorem fubiniFoldBound_iff (m : ℕ) (a : ℕ → ℕ) (r : ℕ) :
    r ≤ fubiniFoldBound m a ↔
      r ≤ m ∧ ∀ t : ℕ, 2 ≤ t → t ≤ r →
        2 * (r - t + 1) ≤ tail (fun i : Fin m => a (fubiniLabel i)) (t - 1) := by
  rw [fubiniFoldBound, fubiniFold_iff]
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨hr, fun t ht htr => ?_⟩
    have hk : t - 2 ∈ List.range (m - 1) := List.mem_range.mpr (by omega)
    have hineq := h _ hk
    rw [show t - 2 + 2 = t by omega] at hineq
    rw [fubiniTail m a t (by omega)]
    omega
  · rintro ⟨hr, h⟩
    refine ⟨hr, fun k hk => ?_⟩
    by_cases hit : k + 2 ≤ r
    · have hineq := h (k+2) (by omega) hit
      rw [fubiniTail m a (k+2) (by omega)] at hineq
      omega
    · omega
