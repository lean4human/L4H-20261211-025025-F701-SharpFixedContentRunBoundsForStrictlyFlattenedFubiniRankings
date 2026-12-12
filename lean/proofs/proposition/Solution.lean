-- trureturing-ref: 56ced393df294cd6700b4ce4ba452237fab76d70
import Target
import Bounds
import Bridge
import D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent

open Finset
open D5.S3.Combinatorics.FlattenedFubini.FixedContent
open D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent

private theorem fubiniLabel_mono {m : ℕ} : StrictMono (fubiniLabel (m := m)) := by
  intro i j hij
  change i.val + 1 < j.val + 1
  exact Nat.succ_lt_succ hij

private def hasFubiniContent (m : ℕ) (a : ℕ → ℕ) (w : List ℕ) : Prop :=
  (∀ x ∈ w, 1 ≤ x ∧ x ≤ m) ∧ (∀ i ∈ Finset.Icc 1 m, w.count i = a i)

private def strictlyFlattenedWord (w : List ℕ) : Prop :=
  ∀ i ∈ inspectedIndices w, ∀ j ∈ inspectedIndices w,
    i < j → w.getD i 0 < w.getD j 0

private theorem fubiniPack {m : ℕ} (w : List ℕ) (h : ∀ x ∈ w, 1 ≤ x ∧ x ≤ m) :
    ∃ v : List (Fin m), v.map fubiniLabel = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    have hx := h x (by simp)
    obtain ⟨xs', hxs⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨⟨x - 1, by omega⟩ :: xs', ?_⟩
    rw [List.map_cons, hxs]
    congr 1
    change x - 1 + 1 = x
    omega

private theorem fubiniPackedContent {m : ℕ} {a : ℕ → ℕ} (v : List (Fin m)) :
    hasFubiniContent m a (v.map fubiniLabel) ↔ PackedContent (fun i => a (fubiniLabel i)) v := by
  constructor
  · intro h i
    have hi := h.2 _ (fubiniLabel_mem i)
    simpa only [List.count_map_of_injective _ _ fubiniLabel_mono.injective] using hi
  · intro h
    constructor
    · intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact mem_Icc.mp (fubiniLabel_mem i)
    · intro x hx
      have hx := mem_Icc.mp hx
      let i : Fin m := ⟨x - 1, by omega⟩
      have heq : fubiniLabel i = x := by change x - 1 + 1 = x; omega
      rw [← heq, List.count_map_of_injective _ _ fubiniLabel_mono.injective]
      exact h i

private theorem fubiniRealizes {m : ℕ} {a : ℕ → ℕ} (hm : 0 < m)
    (ha : ∀ i : Fin m, 0 < a (fubiniLabel i)) (r : ℕ) :
    Realizes (fun i : Fin m => a (fubiniLabel i)) r ↔
      ∃ w : List ℕ, hasFubiniContent m a w ∧ strictlyFlattenedWord w ∧
        (inspectedIndices w).length = r := by
  let b : Fin m → ℕ := fun i => a (fubiniLabel i)
  have hRank := rank_strictMono b ha
  constructor
  · rintro ⟨u, _, hc, hd, hf, hr⟩
    obtain ⟨v, rfl, hv⟩ := (rank_word_iff b ha u).mp ⟨hc, hd⟩
    refine ⟨v.map fubiniLabel, (fubiniPackedContent v).mpr hv, ?_, ?_⟩
    · exact (inspected_flat _).mpr ((mapped_flat fubiniLabel_mono v).mpr
        ((mapped_flat hRank v).mp hf))
    · rw [inspected_count, mapped_runs fubiniLabel_mono]
      rw [runs, mapped_runs hRank] at hr
      exact hr
  · rintro ⟨w, hc, hf, hr⟩
    obtain ⟨v, rfl⟩ := fubiniPack w hc.1
    have hv := (fubiniPackedContent v).mp hc
    have hcount := hv ⟨0, hm⟩
    have hnonempty : v ≠ [] := by
      intro h
      rw [h, List.count_nil] at hcount
      exact (Nat.ne_of_gt (ha ⟨0, hm⟩)) hcount.symm
    obtain ⟨hComp, hRed⟩ := (rank_word_iff b ha (v.map (rank b))).mpr ⟨v, rfl, hv⟩
    refine ⟨v.map (rank b), by simpa using hnonempty, hComp, hRed, ?_, ?_⟩
    · exact (mapped_flat hRank v).mpr
        ((mapped_flat fubiniLabel_mono v).mp ((inspected_flat _).mp hf))
    · rw [runs, mapped_runs hRank]
      rw [inspected_count, mapped_runs fubiniLabel_mono] at hr
      exact hr

theorem wishpool_solution : wishpool_target_prop := by
  intro m a hm ha
  let b : Fin m → ℕ := fun i => a (fubiniLabel i)
  have hpos (i : Fin m) : 0 < b i := (ha _ (fubiniLabel_mem i)).1
  have hadm (i : Fin m) : b i ≤ i.val + 1 := (ha _ (fubiniLabel_mem i)).2
  have spec (r : ℕ) : Spectrum b r ↔ (Icc 1 m).sup a ≤ r ∧ r ≤ fubiniFoldBound m a := by
    unfold Spectrum b
    rw [fubiniSup, fubiniFoldBound_iff]
  have bounds (r : ℕ) :
      (∃ w : List ℕ, hasFubiniContent m a w ∧ strictlyFlattenedWord w ∧
        (inspectedIndices w).length = r) ↔
      (Icc 1 m).sup a ≤ r ∧ r ≤ fubiniFoldBound m a := by
    rw [← fubiniRealizes hm hpos, realizable_iff hm b hpos, and_iff_right hadm, spec]
  obtain ⟨R, hR, _, _, hAll⟩ := fixed_content_run_extrema hm b hpos hadm
  have hmin : (Icc 1 m).sup a ≤ fubiniFoldBound m a := by
    exact ((spec R).mp hR).1.trans ((spec R).mp hR).2
  change (∀ w : List ℕ, hasFubiniContent m a w → strictlyFlattenedWord w →
      (Icc 1 m).sup a ≤ (inspectedIndices w).length ∧
        (inspectedIndices w).length ≤ fubiniFoldBound m a) ∧ _
  exact ⟨fun w hc hf => (bounds _).mp ⟨w, hc, hf, rfl⟩,
    (bounds _).mpr ⟨le_rfl, hmin⟩, (bounds _).mpr ⟨hmin, le_rfl⟩⟩
