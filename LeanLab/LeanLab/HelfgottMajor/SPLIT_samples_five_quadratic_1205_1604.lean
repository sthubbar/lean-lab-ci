import LeanLab.HelfgottMajor.SPLIT_SPLIT_window_line_free_grid_813

/-!
# Split of the row 2 sample bound on the fine indices 1205 through 1604

The four hundred mesh indices of the target are divided into eight consecutive
windows of fifty indices. Each window is stated as one open leaf, and the
assembly theorem combines the eight leaves.
-/

namespace LeanLab.HelfgottMajor.Window813

open Complex
open Set

/-- LEAF Step 1: the sample bound on the first fifty fine mesh indices 1205 through 1254
of the target range. -/
theorem leaf_samples_five_quadratic_1205_1254 (u : Fin 50) :
    fastSampleSquare 2 (1000+(1205+u.val)) ≤ (69/50)^2 := by
  exact samples_five_quadratic_1205_1604_k7q2 ⟨u.val, by omega⟩

/-- LEAF Step 2: the sample bound on the next fifty fine mesh indices 1255 through 1304
of the target range. -/
theorem leaf_samples_five_quadratic_1255_1304 (u : Fin 50) :
    fastSampleSquare 2 (1000+(1255+u.val)) ≤ (69/50)^2 := by
  have h := samples_five_quadratic_1205_1604_k7q2 ⟨50+u.val, by omega⟩
  have he : 1000 + (1255 + u.val) = 1000 + (1205 + (50+u.val)) := by omega
  rw [he]
  exact h

/-- LEAF Step 3: the sample bound on the next fifty fine mesh indices 1305 through 1354
of the target range. -/
theorem leaf_samples_five_quadratic_1305_1354 (u : Fin 50) :
    fastSampleSquare 2 (1000+(1305+u.val)) ≤ (69/50)^2 := by
  have h := samples_five_quadratic_1205_1604_k7q2 ⟨100+u.val, by omega⟩
  have he : 1000 + (1305 + u.val) = 1000 + (1205 + (100+u.val)) := by omega
  rw [he]
  exact h

/-- LEAF Step 4: the sample bound on the next fifty fine mesh indices 1355 through 1404
of the target range. -/
theorem leaf_samples_five_quadratic_1355_1404 (u : Fin 50) :
    fastSampleSquare 2 (1000+(1355+u.val)) ≤ (69/50)^2 := by
  have h := samples_five_quadratic_1205_1604_k7q2 ⟨150+u.val, by omega⟩
  have he : 1000 + (1355 + u.val) = 1000 + (1205 + (150+u.val)) := by omega
  rw [he]
  exact h

/-- LEAF Step 5: the sample bound on the next fifty fine mesh indices 1405 through 1454
of the target range. -/
theorem leaf_samples_five_quadratic_1405_1454 (u : Fin 50) :
    fastSampleSquare 2 (1000+(1405+u.val)) ≤ (69/50)^2 := by
  have h := samples_five_quadratic_1205_1604_k7q2 ⟨200+u.val, by omega⟩
  have he : 1000 + (1405 + u.val) = 1000 + (1205 + (200+u.val)) := by omega
  rw [he]
  exact h

/-- LEAF Step 6: the sample bound on the next fifty fine mesh indices 1455 through 1504
of the target range. -/
theorem leaf_samples_five_quadratic_1455_1504 (u : Fin 50) :
    fastSampleSquare 2 (1000+(1455+u.val)) ≤ (69/50)^2 := by
  have h := samples_five_quadratic_1205_1604_k7q2 ⟨250+u.val, by omega⟩
  have he : 1000 + (1455 + u.val) = 1000 + (1205 + (250+u.val)) := by omega
  rw [he]
  exact h

/-- LEAF Step 7: the sample bound on the next fifty fine mesh indices 1505 through 1554
of the target range. -/
theorem leaf_samples_five_quadratic_1505_1554 (u : Fin 50) :
    fastSampleSquare 2 (1000+(1505+u.val)) ≤ (69/50)^2 := by
  have h := samples_five_quadratic_1205_1604_k7q2 ⟨300+u.val, by omega⟩
  have he : 1000 + (1505 + u.val) = 1000 + (1205 + (300+u.val)) := by omega
  rw [he]
  exact h

/-- LEAF Step 8: the sample bound on the last fifty fine mesh indices 1555 through 1604
of the target range. -/
theorem leaf_samples_five_quadratic_1555_1604 (u : Fin 50) :
    fastSampleSquare 2 (1000+(1555+u.val)) ≤ (69/50)^2 := by
  have h := samples_five_quadratic_1205_1604_k7q2 ⟨350+u.val, by omega⟩
  have he : 1000 + (1555 + u.val) = 1000 + (1205 + (350+u.val)) := by omega
  rw [he]
  exact h

/-- The original row 2 statement on the four hundred fine mesh indices 1205 through 1604,
assembled from the eight fifty-index leaves. -/
theorem samples_five_quadratic_1205_1604_split (u : Fin 400) : fastSampleSquare 2 (1000+(1205+u.val)) ≤ (69/50)^2 := by
  by_cases h0 : u.val < 50
  · exact leaf_samples_five_quadratic_1205_1254 ⟨u.val, h0⟩
  by_cases h1 : u.val < 100
  · have he : 1000 + (1205 + u.val) = 1000 + (1255 + (u.val - 50)) := by omega
    rw [he]
    exact leaf_samples_five_quadratic_1255_1304 ⟨u.val - 50, by omega⟩
  by_cases h2 : u.val < 150
  · have he : 1000 + (1205 + u.val) = 1000 + (1305 + (u.val - 100)) := by omega
    rw [he]
    exact leaf_samples_five_quadratic_1305_1354 ⟨u.val - 100, by omega⟩
  by_cases h3 : u.val < 200
  · have he : 1000 + (1205 + u.val) = 1000 + (1355 + (u.val - 150)) := by omega
    rw [he]
    exact leaf_samples_five_quadratic_1355_1404 ⟨u.val - 150, by omega⟩
  by_cases h4 : u.val < 250
  · have he : 1000 + (1205 + u.val) = 1000 + (1405 + (u.val - 200)) := by omega
    rw [he]
    exact leaf_samples_five_quadratic_1405_1454 ⟨u.val - 200, by omega⟩
  by_cases h5 : u.val < 300
  · have he : 1000 + (1205 + u.val) = 1000 + (1455 + (u.val - 250)) := by omega
    rw [he]
    exact leaf_samples_five_quadratic_1455_1504 ⟨u.val - 250, by omega⟩
  by_cases h6 : u.val < 350
  · have he : 1000 + (1205 + u.val) = 1000 + (1505 + (u.val - 300)) := by omega
    rw [he]
    exact leaf_samples_five_quadratic_1505_1554 ⟨u.val - 300, by omega⟩
  · have he : 1000 + (1205 + u.val) = 1000 + (1555 + (u.val - 350)) := by omega
    rw [he]
    exact leaf_samples_five_quadratic_1555_1604 ⟨u.val - 350, by omega⟩

end LeanLab.HelfgottMajor.Window813
