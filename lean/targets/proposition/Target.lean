import Mathlib

def wishpool_target_prop : Prop :=
  let runStarts := fun (w : List ℕ) =>
    (List.range w.length).filter
      (fun i => decide (i = 0 ∨ w.getD i 0 ≤ w.getD (i - 1) 0))
  let hasContent := fun (m : ℕ) (a : ℕ → ℕ) (w : List ℕ) =>
    (∀ x ∈ w, 1 ≤ x ∧ x ≤ m) ∧
    (∀ i ∈ Finset.Icc 1 m, w.count i = a i)
  let strictlyFlattened := fun (w : List ℕ) =>
    ∀ i ∈ runStarts w, ∀ j ∈ runStarts w,
      i < j → w.getD i 0 < w.getD j 0
  ∀ (m : ℕ) (a : ℕ → ℕ), 0 < m →
    (∀ i ∈ Finset.Icc 1 m, 0 < a i ∧ a i ≤ i) →
    let minimum := (Finset.Icc 1 m).sup a
    let maximum := (List.range (m - 1)).foldl
      (fun bound k =>
        let t := k + 2
        min bound (t - 1 + (Finset.sum (Finset.Icc t m) a) / 2))
      m
    (∀ w : List ℕ, hasContent m a w → strictlyFlattened w →
      minimum ≤ (runStarts w).length ∧ (runStarts w).length ≤ maximum) ∧
    (∃ w : List ℕ, hasContent m a w ∧ strictlyFlattened w ∧
      (runStarts w).length = minimum) ∧
    (∃ w : List ℕ, hasContent m a w ∧ strictlyFlattened w ∧
      (runStarts w).length = maximum)
