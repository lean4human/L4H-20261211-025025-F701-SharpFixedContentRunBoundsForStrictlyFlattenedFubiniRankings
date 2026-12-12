import Mathlib

private def leadersAfter [LinearOrder α] (previous : α) : List α → List α
  | [] => []
  | x :: xs =>
    if x ≤ previous then x :: leadersAfter x xs else leadersAfter x xs

private theorem split_leaders_loop [LinearOrder α] (remaining : List α) (previous : α)
    (working : List α) (complete : List (List α)) :
    (List.splitBy.loop (fun x y => decide (x < y)) remaining previous working complete).filterMap
        List.head? =
      complete.reverse.filterMap List.head? ++
        (working.reverse ++ [previous]).head?.toList ++ leadersAfter previous remaining := by
  induction remaining generalizing previous working complete with
  | nil =>
    simp [List.splitBy.loop, List.reverse_cons, List.filterMap_append, leadersAfter]
  | cons x xs ih =>
    by_cases h : previous < x
    · rw [List.splitBy.loop]
      simp only [h, decide_true, ih, List.reverse_cons, leadersAfter,
        ite_eq_right (not_le.mpr h), List.append_assoc]
      cases hr : working.reverse <;> simp
    · have hle : x ≤ previous := le_of_not_gt h
      rw [List.splitBy.loop]
      simp only [h, decide_false, ih, List.reverse_cons, List.filterMap_append,
        leadersAfter, ite_eq_left hle, List.reverse_nil, List.nil_append, List.head?_cons,
        Option.toList_some, List.append_assoc]
      cases hr : working.reverse <;> simp

private theorem filterMap_heads [LinearOrder α] (x : α) (xs : List α) :
    (List.splitBy (fun x y => decide (x < y)) (x :: xs)).filterMap List.head? =
      x :: leadersAfter x xs := by
  rw [List.splitBy, split_leaders_loop]
  rfl

def inspectedIndices (w : List ℕ) : List ℕ :=
  (List.range w.length).filter
    (fun i => decide (i = 0 ∨ w.getD i 0 ≤ w.getD (i - 1) 0))

private def followingIndices (x : ℕ) (xs : List ℕ) : List ℕ :=
  (List.range xs.length).filter (fun i => decide (xs.getD i 0 ≤ (x :: xs).getD i 0))

private theorem following_leaders (x : ℕ) (xs : List ℕ) :
    (followingIndices x xs).map (fun i => xs.getD i 0) = leadersAfter x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [followingIndices, List.length_cons, List.range_succ_eq_map]
    simp only [List.filter_cons, List.getD_cons_zero, List.filter_map, Function.comp_def,
      List.getD_cons_succ, decide_eq_true_eq, leadersAfter]
    have hr : ((fun i => (y :: ys).getD i 0) ∘ Nat.succ) =
        fun i => ys.getD i 0 := by funext i; simp
    split <;> simp only [List.map_cons, List.getD_cons_zero, List.map_map, hr] <;>
      first | exact congrArg (y :: ·) (ih y) | exact ih y

private theorem inspected_leaders (w : List ℕ) :
    (inspectedIndices w).map (fun i => w.getD i 0) =
      (List.splitBy (fun x y => decide (x < y)) w).filterMap List.head? := by
  cases w with
  | nil => rfl
  | cons x xs =>
    rw [filterMap_heads, inspectedIndices, List.length_cons, List.range_succ_eq_map]
    simp only [List.filter_cons, true_or, decide_true, ↓reduceIte, List.map_cons,
      List.getD_cons_zero, List.filter_map, Function.comp_def, List.getD_cons_succ,
      Nat.succ_ne_zero, false_or, Nat.succ_sub_one, List.map_map]
    exact congrArg (x :: ·) (following_leaders x xs)


private theorem head_count_eq [LinearOrder α] (rows : List (List α)) (h : [] ∉ rows) :
    (rows.filterMap List.head?).length = rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have htail : [] ∉ rows := fun hn => h (List.mem_cons_of_mem _ hn)
    cases row with
    | nil => exact (h (by simp)).elim
    | cons x xs => simp [ih htail]

theorem inspected_count (w : List ℕ) :
    (inspectedIndices w).length = (List.splitBy (fun x y => decide (x < y)) w).length := by
  rw [← List.length_map (f := fun i => w.getD i 0), inspected_leaders]
  exact head_count_eq _ (List.nil_notMem_splitBy _ _)

theorem inspected_flat (w : List ℕ) :
    (∀ i ∈ inspectedIndices w, ∀ j ∈ inspectedIndices w, i < j → w.getD i 0 < w.getD j 0) ↔
      ((List.splitBy (fun x y => decide (x < y)) w).filterMap List.head?).Pairwise (· < ·) := by
  rw [← inspected_leaders, List.pairwise_map]
  have hs : (inspectedIndices w).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  rw [List.pairwise_iff_getElem] at hs ⊢
  constructor
  · intro h i j hi hj hij
    exact h _ (List.getElem_mem hi) _ (List.getElem_mem hj) (hs i j hi hj hij)
  · intro h i hi j hj hij
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hi
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hj
    have hab : a < b := by
      by_contra hn
      rcases lt_or_eq_of_le (Nat.le_of_not_gt hn) with hlt | rfl
      · exact (not_lt_of_gt (hs b a hb ha hlt)) hij
      · exact (lt_irrefl _) hij
    exact h a b ha hb hab

private theorem leadersAfter_map [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (x : α) (xs : List α) :
    leadersAfter (f x) (xs.map f) = (leadersAfter x xs).map f := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, leadersAfter, hf.le_iff_le, ih]
    split <;> rfl

private theorem mapped_leaders [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) :
    (List.splitBy (fun x y => decide (x < y)) (w.map f)).filterMap List.head? =
      ((List.splitBy (fun x y => decide (x < y)) w).filterMap List.head?).map f := by
  cases w with
  | nil => rfl
  | cons x xs => simp only [List.map_cons, filterMap_heads, leadersAfter_map hf]

theorem mapped_runs [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) :
    (List.splitBy (fun x y => decide (x < y)) (w.map f)).length =
      (List.splitBy (fun x y => decide (x < y)) w).length := by
  rw [← head_count_eq _ (List.nil_notMem_splitBy _ _), mapped_leaders hf, List.length_map,
    head_count_eq _ (List.nil_notMem_splitBy _ _)]

theorem mapped_flat [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) :
    ((List.splitBy (fun x y => decide (x < y)) (w.map f)).filterMap List.head?).Pairwise (· < ·) ↔
      ((List.splitBy (fun x y => decide (x < y)) w).filterMap List.head?).Pairwise (· < ·) := by
  simp only [mapped_leaders hf, List.pairwise_map, hf.lt_iff_lt]
