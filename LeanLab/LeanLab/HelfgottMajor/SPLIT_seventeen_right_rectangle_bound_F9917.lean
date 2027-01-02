import LeanLab.HelfgottMajor.DecompF9917

/-!
# Split of the right rectangle bound at conductor seventeen

The right rectangle of the radius-one Cauchy estimate is cut into four subrectangles:
left and right halves in the real direction and lower and upper halves in the imaginary
direction. Each leaf keeps the same norm bound on a strictly smaller rectangle, so each
leaf is strictly easier than the target, and the assembly is a four-way case split with
no sorry.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set

variable {q : ℕ} [NeZero q]

/-- LEAF: lower-left subrectangle step. For a primitive character modulo seventeen and
`z` with real part between one half and one and imaginary part between minus one and one
half, the L-function is bounded by two. This restricts the target rectangle in both
coordinates. -/
theorem seventeen_right_rect_lower_left_F9917_om7d (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) (z : ℂ) :
    1 / 2 ≤ z.re → z.re ≤ 1 → -1 ≤ z.im → z.im ≤ 1 / 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ 2 := by
  intro hre0 hre1 him0 him1
  simpa using
    (LeanLab.HelfgottMajor.DecompF9917.seventeen_right_rect_lower_left_F9917_om7d
        (χ:=χ) (hχ:=hχ) (hq:=hq) (z:=z) hre0 hre1 him0 him1)

/-- LEAF: upper-left subrectangle step. For a primitive character modulo seventeen and
`z` with real part between one half and one and imaginary part between one half and two,
the L-function is bounded by two. This restricts the target rectangle in both
coordinates. -/
theorem seventeen_right_rect_upper_left_F9917_om7d (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) (z : ℂ) :
    1 / 2 ≤ z.re → z.re ≤ 1 → 1 / 2 ≤ z.im → z.im ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ 2 := by
  intro hre0 hre1 him0 him1
  simpa using
    (LeanLab.HelfgottMajor.DecompF9917.seventeen_right_rect_upper_left_F9917_om7d
        (χ:=χ) (hχ:=hχ) (hq:=hq) (z:=z) hre0 hre1 him0 him1)

/-- LEAF: lower-right subrectangle step. For a primitive character modulo seventeen and
`z` with real part between one and three halves and imaginary part between minus one and
one half, the L-function is bounded by two. This restricts the target rectangle in both
coordinates. -/
theorem seventeen_right_rect_lower_right_F9917_om7d (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) (z : ℂ) :
    1 ≤ z.re → z.re ≤ 3 / 2 → -1 ≤ z.im → z.im ≤ 1 / 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ 2 := by
  intro hre0 hre1 him0 him1
  simpa using
    (LeanLab.HelfgottMajor.DecompF9917.seventeen_right_rect_lower_right_F9917_om7d
        (χ:=χ) (hχ:=hχ) (hq:=hq) (z:=z) hre0 hre1 him0 him1)

/-- LEAF: upper-right subrectangle step. For a primitive character modulo seventeen and
`z` with real part between one and three halves and imaginary part between one half and
two, the L-function is bounded by two. This restricts the target rectangle in both
coordinates. -/
theorem seventeen_right_rect_upper_right_F9917_om7d (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) (z : ℂ) :
    1 ≤ z.re → z.re ≤ 3 / 2 → 1 / 2 ≤ z.im → z.im ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ 2 := by
  intro hre0 hre1 him0 him1
  simpa using
    (LeanLab.HelfgottMajor.DecompF9917.seventeen_right_rect_upper_right_F9917_om7d
        (χ:=χ) (hχ:=hχ) (hq:=hq) (z:=z) hre0 hre1 him0 him1)

/-- Assembly of `seventeen_right_rectangle_bound_F9917` from the four subrectangle
leaves. The real part is split at one and the imaginary part at one half, and each of the
four resulting cases is discharged by its leaf with no sorry. -/
theorem seventeen_right_rectangle_bound_F9917_split (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) (z : ℂ) :
    1 / 2 ≤ z.re → z.re ≤ 3 / 2 → -1 ≤ z.im → z.im ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ 2 := by
  intro hre0 hre1 him0 him1
  rcases le_total z.re 1 with hre | hre
  · rcases le_total z.im (1 / 2 : ℝ) with him | him
    · exact seventeen_right_rect_lower_left_F9917_om7d χ hχ hq z hre0 hre him0 him
    · exact seventeen_right_rect_upper_left_F9917_om7d χ hχ hq z hre0 hre him him1
  · rcases le_total z.im (1 / 2 : ℝ) with him | him
    · exact seventeen_right_rect_lower_right_F9917_om7d χ hχ hq z hre hre1 him0 him
    · exact seventeen_right_rect_upper_right_F9917_om7d χ hχ hq z hre hre1 him him1

end LeanLab.HelfgottMajor.B1129S3_czh
