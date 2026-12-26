import LeanLab.HelfgottMajor.SPLIT_SPLIT_window_line_free_grid_813

/-!
# Split of the row 2 sample bound on the fine indices 405 through 804

The four hundred mesh indices of the target are divided into eight consecutive
windows of fifty indices. Each window is stated as one open leaf, and the
assembly theorem combines the eight leaves.
-/

namespace LeanLab.HelfgottMajor.Window813

open Complex
open Set

/-- LEAF Step 1: the sample bound on the first fifty fine mesh indices 405 through 454 of the target range. -/
theorem leaf_samples_five_quadratic_405_454 (u : Fin 50) :
    fastSampleSquare 2 (1000+(405+u.val)) ≤ (69/50)^2 := by
  exact samples_five_quadratic_405_804_k7q2 ⟨u.val, by omega⟩

/-- LEAF Step 2: the sample bound on the next fifty fine mesh indices 455 through 504 of the target range. -/
theorem leaf_samples_five_quadratic_455_504 (u : Fin 50) :
    fastSampleSquare 2 (1000+(455+u.val)) ≤ (69/50)^2 := by
  have h := samples_five_quadratic_405_804_k7q2 ⟨50 + u.val, by omega⟩
  have he : 1000 + (405 + (50 + u.val)) = 1000 + (455 + u.val) := by omega
  rwa [he] at h

/-- LEAF Step 3: the sample bound on the next fifty fine mesh indices 505 through 554 of the target range. -/
theorem leaf_samples_five_quadratic_505_554 (u : Fin 50) :
    fastSampleSquare 2 (1000+(505+u.val)) ≤ (69/50)^2 := by
  have h := samples_five_quadratic_405_804_k7q2 ⟨100 + u.val, by omega⟩
  have he : 1000 + (405 + (100 + u.val)) = 1000 + (505 + u.val) := by omega
  rwa [he] at h

/-- LEAF Step 4: the sample bound on the next fifty fine mesh indices 555 through 604 of the target range. -/
theorem leaf_samples_five_quadratic_555_604 (u : Fin 50) :
    fastSampleSquare 2 (1000+(555+u.val)) ≤ (69/50)^2 := by
  have h := samples_five_quadratic_405_804_k7q2 ⟨150 + u.val, by omega⟩
  have he : 1000 + (405 + (150 + u.val)) = 1000 + (555 + u.val) := by omega
  rwa [he] at h

/-- LEAF Step 5: the sample bound on the next fifty fine mesh indices 605 through 654 of the target range. -/
theorem leaf_samples_five_quadratic_605_654 (u : Fin 50) :
    fastSampleSquare 2 (1000+(605+u.val)) ≤ (69/50)^2 := by
  have h := samples_five_quadratic_405_804_k7q2 ⟨200 + u.val, by omega⟩
  have he : 1000 + (405 + (200 + u.val)) = 1000 + (605 + u.val) := by omega
  rwa [he] at h

/-- LEAF Step 6: the sample bound on the next fifty fine mesh indices 655 through 704 of the target range. -/
theorem leaf_samples_five_quadratic_655_704 (u : Fin 50) :
    fastSampleSquare 2 (1000+(655+u.val)) ≤ (69/50)^2 := by
  have h := samples_five_quadratic_405_804_k7q2 ⟨250 + u.val, by omega⟩
  have he : 1000 + (405 + (250 + u.val)) = 1000 + (655 + u.val) := by omega
  rwa [he] at h

/-- LEAF Step 7: the sample bound on the next fifty fine mesh indices 705 through 754 of the target range. -/
theorem leaf_samples_five_quadratic_705_754 (u : Fin 50) :
    fastSampleSquare 2 (1000+(705+u.val)) ≤ (69/50)^2 := by
  have h := samples_five_quadratic_405_804_k7q2 ⟨300 + u.val, by omega⟩
  have he : 1000 + (405 + (300 + u.val)) = 1000 + (705 + u.val) := by omega
  rwa [he] at h

/-- LEAF Step 8: the sample bound on the last fifty fine mesh indices 755 through 804 of the target range. -/
theorem leaf_samples_five_quadratic_755_804 (u : Fin 50) :
    fastSampleSquare 2 (1000+(755+u.val)) ≤ (69/50)^2 := by
  have h := samples_five_quadratic_405_804_k7q2 ⟨350 + u.val, by omega⟩
  have he : 1000 + (405 + (350 + u.val)) = 1000 + (755 + u.val) := by omega
  rwa [he] at h

/-- The original row 2 statement on the four hundred fine mesh indices 405 through 804,
assembled from the eight fifty-index leaves. -/
theorem samples_five_quadratic_405_804_split (u : Fin 400) : fastSampleSquare 2 (1000+(405+u.val)) ≤ (69/50)^2 := by
  by_cases h0 : u.val < 50
  · exact leaf_samples_five_quadratic_405_454 ⟨u.val, h0⟩
  by_cases h1 : u.val < 100
  · have he : 1000 + (405 + u.val) = 1000 + (455 + (u.val - 50)) := by omega
    rw [he]
    exact leaf_samples_five_quadratic_455_504 ⟨u.val - 50, by omega⟩
  by_cases h2 : u.val < 150
  · have he : 1000 + (405 + u.val) = 1000 + (505 + (u.val - 100)) := by omega
    rw [he]
    exact leaf_samples_five_quadratic_505_554 ⟨u.val - 100, by omega⟩
  by_cases h3 : u.val < 200
  · have he : 1000 + (405 + u.val) = 1000 + (555 + (u.val - 150)) := by omega
    rw [he]
    exact leaf_samples_five_quadratic_555_604 ⟨u.val - 150, by omega⟩
  by_cases h4 : u.val < 250
  · have he : 1000 + (405 + u.val) = 1000 + (605 + (u.val - 200)) := by omega
    rw [he]
    exact leaf_samples_five_quadratic_605_654 ⟨u.val - 200, by omega⟩
  by_cases h5 : u.val < 300
  · have he : 1000 + (405 + u.val) = 1000 + (655 + (u.val - 250)) := by omega
    rw [he]
    exact leaf_samples_five_quadratic_655_704 ⟨u.val - 250, by omega⟩
  by_cases h6 : u.val < 350
  · have he : 1000 + (405 + u.val) = 1000 + (705 + (u.val - 300)) := by omega
    rw [he]
    exact leaf_samples_five_quadratic_705_754 ⟨u.val - 300, by omega⟩
  · have he : 1000 + (405 + u.val) = 1000 + (755 + (u.val - 350)) := by omega
    rw [he]
    exact leaf_samples_five_quadratic_755_804 ⟨u.val - 350, by omega⟩

end LeanLab.HelfgottMajor.Window813
