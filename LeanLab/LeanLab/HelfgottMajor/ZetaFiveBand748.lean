import LeanLab.HelfgottMajor.ZetaFivePhases748

/-! The first zeta zero in the open strip. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex Real Set

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 18000 in
/-- The real part minus the imaginary part of the five term approximation
stays above 0.097 throughout the prezero rectangle. -/
theorem zeta_five_rectangle_projection (s : ℂ) (hr : 1/2 ≤ s.re) (hr' : s.re ≤ 1)
    (hi : 10 ≤ s.im) (hi' : s.im ≤ 14) :
    let F := 5/(s-1)+1/2+s/60-s*(s+1)*(s+2)/90000
    let M := 1+(2:ℂ)^(-s)+(3:ℂ)^(-s)+(4:ℂ)^(-s)+(5:ℂ)^(-s)*F
    0.097 ≤ M.re-M.im := by
  let L : Fin 4 → ℝ := ![0.69314718,1.09861229,1.38629436,1.60943791]
  let LQ : Fin 4 → ℚ := ![0.69314718,1.09861229,1.38629436,1.60943791]
  let cells : Fin 58 → Fin 30 × ℕ × ℕ := ![(0, 32, 64), (1, 32, 64), (2, 32, 64), (3, 32, 64), (4, 32, 64), (5, 32, 64), (6, 32, 64), (7, 32, 64), (8, 32, 64), (9, 32, 64), (10, 32, 48), (10, 48, 64), (11, 32, 48), (13, 32, 40), (13, 40, 48), (12, 48, 64), (14, 32, 40), (14, 40, 48), (15, 32, 40), (17, 32, 36), (17, 36, 40), (16, 40, 48), (14, 48, 64), (16, 48, 64), (18, 32, 36), (18, 36, 40), (20, 32, 34), (20, 34, 36), (20, 36, 40), (18, 40, 48), (20, 40, 48), (21, 32, 34), (24, 32, 34), (21, 34, 36), (24, 34, 36), (22, 36, 38), (22, 38, 40), (25, 32, 33), (25, 33, 34), (27, 32, 33), (29, 32, 33), (27, 33, 34), (29, 33, 34), (25, 34, 36), (28, 34, 35), (28, 35, 36), (25, 36, 38), (28, 36, 38), (26, 38, 40), (22, 40, 44), (22, 44, 48), (26, 40, 42), (26, 42, 44), (26, 44, 48), (19, 48, 56), (19, 56, 64), (23, 48, 56), (23, 56, 64)]
  let ampsQ : Fin 58 → Fin 4 → ℚ × ℚ :=
    ![![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.594603, 0.707107), (0.438691, 0.577351), (0.353553, 0.5), (0.299069, 0.447214)],
    ![(0.5, 0.594604), (0.333333, 0.438692), (0.25, 0.353554), (0.2, 0.29907)],
    ![(0.594603, 0.707107), (0.438691, 0.577351), (0.353553, 0.5), (0.299069, 0.447214)],
    ![(0.648419, 0.707107), (0.503267, 0.577351), (0.420448, 0.5), (0.365715, 0.447214)],
    ![(0.594603, 0.64842), (0.438691, 0.503268), (0.353553, 0.420449), (0.299069, 0.365716)],
    ![(0.5, 0.594604), (0.333333, 0.438692), (0.25, 0.353554), (0.2, 0.29907)],
    ![(0.648419, 0.707107), (0.503267, 0.577351), (0.420448, 0.5), (0.365715, 0.447214)],
    ![(0.594603, 0.64842), (0.438691, 0.503268), (0.353553, 0.420449), (0.299069, 0.365716)],
    ![(0.648419, 0.707107), (0.503267, 0.577351), (0.420448, 0.5), (0.365715, 0.447214)],
    ![(0.677127, 0.707107), (0.539037, 0.577351), (0.458502, 0.5), (0.404416, 0.447214)],
    ![(0.648419, 0.677128), (0.503267, 0.539038), (0.420448, 0.458503), (0.365715, 0.404417)],
    ![(0.594603, 0.64842), (0.438691, 0.503268), (0.353553, 0.420449), (0.299069, 0.365716)],
    ![(0.5, 0.594604), (0.333333, 0.438692), (0.25, 0.353554), (0.2, 0.29907)],
    ![(0.5, 0.594604), (0.333333, 0.438692), (0.25, 0.353554), (0.2, 0.29907)],
    ![(0.677127, 0.707107), (0.539037, 0.577351), (0.458502, 0.5), (0.404416, 0.447214)],
    ![(0.648419, 0.677128), (0.503267, 0.539038), (0.420448, 0.458503), (0.365715, 0.404417)],
    ![(0.691954, 0.707107), (0.557865, 0.577351), (0.478801, 0.5), (0.425277, 0.447214)],
    ![(0.677127, 0.691955), (0.539037, 0.557866), (0.458502, 0.478802), (0.404416, 0.425278)],
    ![(0.648419, 0.677128), (0.503267, 0.539038), (0.420448, 0.458503), (0.365715, 0.404417)],
    ![(0.594603, 0.64842), (0.438691, 0.503268), (0.353553, 0.420449), (0.299069, 0.365716)],
    ![(0.594603, 0.64842), (0.438691, 0.503268), (0.353553, 0.420449), (0.299069, 0.365716)],
    ![(0.691954, 0.707107), (0.557865, 0.577351), (0.478801, 0.5), (0.425277, 0.447214)],
    ![(0.691954, 0.707107), (0.557865, 0.577351), (0.478801, 0.5), (0.425277, 0.447214)],
    ![(0.677127, 0.691955), (0.539037, 0.557866), (0.458502, 0.478802), (0.404416, 0.425278)],
    ![(0.677127, 0.691955), (0.539037, 0.557866), (0.458502, 0.478802), (0.404416, 0.425278)],
    ![(0.662618, 0.677128), (0.520845, 0.539038), (0.439063, 0.458503), (0.384579, 0.404417)],
    ![(0.648419, 0.662619), (0.503267, 0.520846), (0.420448, 0.439064), (0.365715, 0.38458)],
    ![(0.699489, 0.707107), (0.567524, 0.577351), (0.489286, 0.5), (0.436107, 0.447214)],
    ![(0.691954, 0.69949), (0.557865, 0.567525), (0.478801, 0.489287), (0.425277, 0.436108)],
    ![(0.699489, 0.707107), (0.567524, 0.577351), (0.489286, 0.5), (0.436107, 0.447214)],
    ![(0.699489, 0.707107), (0.567524, 0.577351), (0.489286, 0.5), (0.436107, 0.447214)],
    ![(0.691954, 0.69949), (0.557865, 0.567525), (0.478801, 0.489287), (0.425277, 0.436108)],
    ![(0.691954, 0.69949), (0.557865, 0.567525), (0.478801, 0.489287), (0.425277, 0.436108)],
    ![(0.677127, 0.691955), (0.539037, 0.557866), (0.458502, 0.478802), (0.404416, 0.425278)],
    ![(0.684501, 0.691955), (0.54837, 0.557866), (0.468541, 0.478802), (0.414715, 0.425278)],
    ![(0.677127, 0.684502), (0.539037, 0.548371), (0.458502, 0.468542), (0.404416, 0.414716)],
    ![(0.662618, 0.677128), (0.520845, 0.539038), (0.439063, 0.458503), (0.384579, 0.404417)],
    ![(0.662618, 0.677128), (0.520845, 0.539038), (0.439063, 0.458503), (0.384579, 0.404417)],
    ![(0.648419, 0.662619), (0.503267, 0.520846), (0.420448, 0.439064), (0.365715, 0.38458)],
    ![(0.620928, 0.64842), (0.469871, 0.503268), (0.385552, 0.420449), (0.330718, 0.365716)],
    ![(0.594603, 0.620929), (0.438691, 0.469872), (0.353553, 0.385553), (0.299069, 0.330719)],
    ![(0.634525, 0.64842), (0.486283, 0.503268), (0.402622, 0.420449), (0.347777, 0.365716)],
    ![(0.620928, 0.634526), (0.469871, 0.486284), (0.385552, 0.402623), (0.330718, 0.347778)],
    ![(0.594603, 0.620929), (0.438691, 0.469872), (0.353553, 0.385553), (0.299069, 0.330719)],
    ![(0.545253, 0.594604), (0.3824, 0.438692), (0.297301, 0.353554), (0.244568, 0.29907)],
    ![(0.5, 0.545254), (0.333333, 0.382401), (0.25, 0.297302), (0.2, 0.244569)],
    ![(0.545253, 0.594604), (0.3824, 0.438692), (0.297301, 0.353554), (0.244568, 0.29907)],
    ![(0.5, 0.545254), (0.333333, 0.382401), (0.25, 0.297302), (0.2, 0.244569)]]
  let invQ : Fin 30 → ℚ × ℚ := ![(0.009049, 0.01), (0.008247, 0.009071), (0.007547, 0.008265), (0.006932, 0.007562), (0.006389, 0.006945), (0.006142, 0.0064), (0.005908, 0.006152), (0.005687, 0.005918), (0.005582, 0.005696), (0.005479, 0.005591), (0.005379, 0.005487), (0.00533, 0.005387), (0.005282, 0.005387), (0.005282, 0.005338), (0.005234, 0.00529), (0.005211, 0.005242), (0.005187, 0.005242), (0.005187, 0.005218), (0.005164, 0.005195), (0.005141, 0.005195), (0.005141, 0.005172), (0.005129, 0.005148), (0.005118, 0.005148), (0.005095, 0.005148), (0.005118, 0.005137), (0.005106, 0.005125), (0.005095, 0.005125), (0.005101, 0.005114), (0.005095, 0.005114), (0.005095, 0.005108)]
  let amps (i : Fin 58) (j : Fin 4) : ℝ × ℝ := ((ampsQ i j).1,(ampsQ i j).2)
  let reciprocal (k : Fin 30) : ℝ × ℝ := ((invQ k).1,(invQ k).2)
  have cover (x t : ℝ) (h0 : 0.5 ≤ x) (h1 : x ≤ 1) (h2 : 10 ≤ t) (h3 : t ≤ 14) :
      ∃ i : Fin 58, x ∈ Icc ((((cells i).2.1:ℕ):ℝ)/64) ((((cells i).2.2:ℕ):ℝ)/64) ∧ t ∈ Icc ((zetaFiveIntervals (cells i).1).1) ((zetaFiveIntervals (cells i).1).2) := by
    by_cases cut : t ≤ 12
    ·
      by_cases cut : t ≤ 11
      ·
        by_cases cut : t ≤ 10.5
        ·
          refine ⟨0,?_⟩
          change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 10 10.5
          constructor <;> constructor <;> norm_num <;> linarith
        ·
          refine ⟨1,?_⟩
          change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 10.5 11
          constructor <;> constructor <;> norm_num <;> linarith
      ·
        by_cases cut : t ≤ 11.5
        ·
          refine ⟨2,?_⟩
          change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 11 11.5
          constructor <;> constructor <;> norm_num <;> linarith
        ·
          refine ⟨3,?_⟩
          change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 11.5 12
          constructor <;> constructor <;> norm_num <;> linarith
    ·
      by_cases cut : t ≤ 13
      ·
        by_cases cut : t ≤ 12.5
        ·
          refine ⟨4,?_⟩
          change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 12 12.5
          constructor <;> constructor <;> norm_num <;> linarith
        ·
          by_cases cut : t ≤ 12.75
          ·
            refine ⟨5,?_⟩
            change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 12.5 12.75
            constructor <;> constructor <;> norm_num <;> linarith
          ·
            refine ⟨6,?_⟩
            change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 12.75 13
            constructor <;> constructor <;> norm_num <;> linarith
      ·
        by_cases cut : t ≤ 13.5
        ·
          by_cases cut : t ≤ 13.25
          ·
            refine ⟨7,?_⟩
            change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13 13.25
            constructor <;> constructor <;> norm_num <;> linarith
          ·
            by_cases cut : t ≤ 13.375
            ·
              refine ⟨8,?_⟩
              change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.25 13.375
              constructor <;> constructor <;> norm_num <;> linarith
            ·
              refine ⟨9,?_⟩
              change x ∈ Icc ((32:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.375 13.5
              constructor <;> constructor <;> norm_num <;> linarith
        ·
          by_cases cut : t ≤ 13.75
          ·
            by_cases cut : t ≤ 13.625
            ·
              by_cases cut : x ≤ 0.75
              ·
                refine ⟨10,?_⟩
                change x ∈ Icc ((32:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.5 13.625
                constructor <;> constructor <;> norm_num <;> linarith
              ·
                refine ⟨11,?_⟩
                change x ∈ Icc ((48:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.5 13.625
                constructor <;> constructor <;> norm_num <;> linarith
            ·
              by_cases cut : x ≤ 0.75
              ·
                by_cases cut : t ≤ 13.6875
                ·
                  refine ⟨12,?_⟩
                  change x ∈ Icc ((32:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.625 13.6875
                  constructor <;> constructor <;> norm_num <;> linarith
                ·
                  by_cases cut : x ≤ 0.625
                  ·
                    refine ⟨13,?_⟩
                    change x ∈ Icc ((32:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.6875 13.75
                    constructor <;> constructor <;> norm_num <;> linarith
                  ·
                    refine ⟨14,?_⟩
                    change x ∈ Icc ((40:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.6875 13.75
                    constructor <;> constructor <;> norm_num <;> linarith
              ·
                refine ⟨15,?_⟩
                change x ∈ Icc ((48:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.625 13.75
                constructor <;> constructor <;> norm_num <;> linarith
          ·
            by_cases cut : t ≤ 13.875
            ·
              by_cases cut : t ≤ 13.8125
              ·
                by_cases cut : x ≤ 0.75
                ·
                  by_cases cut : x ≤ 0.625
                  ·
                    refine ⟨16,?_⟩
                    change x ∈ Icc ((32:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.75 13.8125
                    constructor <;> constructor <;> norm_num <;> linarith
                  ·
                    refine ⟨17,?_⟩
                    change x ∈ Icc ((40:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.75 13.8125
                    constructor <;> constructor <;> norm_num <;> linarith
                ·
                  refine ⟨22,?_⟩
                  change x ∈ Icc ((48:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.75 13.8125
                  constructor <;> constructor <;> norm_num <;> linarith
              ·
                by_cases cut : x ≤ 0.75
                ·
                  by_cases cut : x ≤ 0.625
                  ·
                    by_cases cut : t ≤ 13.84375
                    ·
                      refine ⟨18,?_⟩
                      change x ∈ Icc ((32:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.8125 13.84375
                      constructor <;> constructor <;> norm_num <;> linarith
                    ·
                      by_cases cut : x ≤ 0.5625
                      ·
                        refine ⟨19,?_⟩
                        change x ∈ Icc ((32:ℝ)/64) ((36:ℝ)/64) ∧ t ∈ Icc 13.84375 13.875
                        constructor <;> constructor <;> norm_num <;> linarith
                      ·
                        refine ⟨20,?_⟩
                        change x ∈ Icc ((36:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.84375 13.875
                        constructor <;> constructor <;> norm_num <;> linarith
                  ·
                    refine ⟨21,?_⟩
                    change x ∈ Icc ((40:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.8125 13.875
                    constructor <;> constructor <;> norm_num <;> linarith
                ·
                  refine ⟨23,?_⟩
                  change x ∈ Icc ((48:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.8125 13.875
                  constructor <;> constructor <;> norm_num <;> linarith
            ·
              by_cases cut : t ≤ 13.9375
              ·
                by_cases cut : x ≤ 0.75
                ·
                  by_cases cut : t ≤ 13.90625
                  ·
                    by_cases cut : x ≤ 0.625
                    ·
                      by_cases cut : x ≤ 0.5625
                      ·
                        refine ⟨24,?_⟩
                        change x ∈ Icc ((32:ℝ)/64) ((36:ℝ)/64) ∧ t ∈ Icc 13.875 13.90625
                        constructor <;> constructor <;> norm_num <;> linarith
                      ·
                        refine ⟨25,?_⟩
                        change x ∈ Icc ((36:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.875 13.90625
                        constructor <;> constructor <;> norm_num <;> linarith
                    ·
                      refine ⟨29,?_⟩
                      change x ∈ Icc ((40:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.875 13.90625
                      constructor <;> constructor <;> norm_num <;> linarith
                  ·
                    by_cases cut : x ≤ 0.625
                    ·
                      by_cases cut : x ≤ 0.5625
                      ·
                        by_cases cut : x ≤ 0.53125
                        ·
                          refine ⟨26,?_⟩
                          change x ∈ Icc ((32:ℝ)/64) ((34:ℝ)/64) ∧ t ∈ Icc 13.90625 13.9375
                          constructor <;> constructor <;> norm_num <;> linarith
                        ·
                          refine ⟨27,?_⟩
                          change x ∈ Icc ((34:ℝ)/64) ((36:ℝ)/64) ∧ t ∈ Icc 13.90625 13.9375
                          constructor <;> constructor <;> norm_num <;> linarith
                      ·
                        refine ⟨28,?_⟩
                        change x ∈ Icc ((36:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.90625 13.9375
                        constructor <;> constructor <;> norm_num <;> linarith
                    ·
                      refine ⟨30,?_⟩
                      change x ∈ Icc ((40:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.90625 13.9375
                      constructor <;> constructor <;> norm_num <;> linarith
                ·
                  by_cases cut : x ≤ 0.875
                  ·
                    refine ⟨54,?_⟩
                    change x ∈ Icc ((48:ℝ)/64) ((56:ℝ)/64) ∧ t ∈ Icc 13.875 13.9375
                    constructor <;> constructor <;> norm_num <;> linarith
                  ·
                    refine ⟨55,?_⟩
                    change x ∈ Icc ((56:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.875 13.9375
                    constructor <;> constructor <;> norm_num <;> linarith
              ·
                by_cases cut : x ≤ 0.75
                ·
                  by_cases cut : t ≤ 13.96875
                  ·
                    by_cases cut : x ≤ 0.625
                    ·
                      by_cases cut : x ≤ 0.5625
                      ·
                        by_cases cut : t ≤ 13.953125
                        ·
                          by_cases cut : x ≤ 0.53125
                          ·
                            refine ⟨31,?_⟩
                            change x ∈ Icc ((32:ℝ)/64) ((34:ℝ)/64) ∧ t ∈ Icc 13.9375 13.953125
                            constructor <;> constructor <;> norm_num <;> linarith
                          ·
                            refine ⟨33,?_⟩
                            change x ∈ Icc ((34:ℝ)/64) ((36:ℝ)/64) ∧ t ∈ Icc 13.9375 13.953125
                            constructor <;> constructor <;> norm_num <;> linarith
                        ·
                          by_cases cut : x ≤ 0.53125
                          ·
                            refine ⟨32,?_⟩
                            change x ∈ Icc ((32:ℝ)/64) ((34:ℝ)/64) ∧ t ∈ Icc 13.953125 13.96875
                            constructor <;> constructor <;> norm_num <;> linarith
                          ·
                            refine ⟨34,?_⟩
                            change x ∈ Icc ((34:ℝ)/64) ((36:ℝ)/64) ∧ t ∈ Icc 13.953125 13.96875
                            constructor <;> constructor <;> norm_num <;> linarith
                      ·
                        by_cases cut : x ≤ 0.59375
                        ·
                          refine ⟨35,?_⟩
                          change x ∈ Icc ((36:ℝ)/64) ((38:ℝ)/64) ∧ t ∈ Icc 13.9375 13.96875
                          constructor <;> constructor <;> norm_num <;> linarith
                        ·
                          refine ⟨36,?_⟩
                          change x ∈ Icc ((38:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.9375 13.96875
                          constructor <;> constructor <;> norm_num <;> linarith
                    ·
                      by_cases cut : x ≤ 0.6875
                      ·
                        refine ⟨49,?_⟩
                        change x ∈ Icc ((40:ℝ)/64) ((44:ℝ)/64) ∧ t ∈ Icc 13.9375 13.96875
                        constructor <;> constructor <;> norm_num <;> linarith
                      ·
                        refine ⟨50,?_⟩
                        change x ∈ Icc ((44:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.9375 13.96875
                        constructor <;> constructor <;> norm_num <;> linarith
                  ·
                    by_cases cut : x ≤ 0.625
                    ·
                      by_cases cut : x ≤ 0.5625
                      ·
                        by_cases cut : t ≤ 13.984375
                        ·
                          by_cases cut : x ≤ 0.53125
                          ·
                            by_cases cut : x ≤ 0.515625
                            ·
                              refine ⟨37,?_⟩
                              change x ∈ Icc ((32:ℝ)/64) ((33:ℝ)/64) ∧ t ∈ Icc 13.96875 13.984375
                              constructor <;> constructor <;> norm_num <;> linarith
                            ·
                              refine ⟨38,?_⟩
                              change x ∈ Icc ((33:ℝ)/64) ((34:ℝ)/64) ∧ t ∈ Icc 13.96875 13.984375
                              constructor <;> constructor <;> norm_num <;> linarith
                          ·
                            refine ⟨43,?_⟩
                            change x ∈ Icc ((34:ℝ)/64) ((36:ℝ)/64) ∧ t ∈ Icc 13.96875 13.984375
                            constructor <;> constructor <;> norm_num <;> linarith
                        ·
                          by_cases cut : x ≤ 0.53125
                          ·
                            by_cases cut : t ≤ 13.9921875
                            ·
                              by_cases cut : x ≤ 0.515625
                              ·
                                refine ⟨39,?_⟩
                                change x ∈ Icc ((32:ℝ)/64) ((33:ℝ)/64) ∧ t ∈ Icc 13.984375 13.9921875
                                constructor <;> constructor <;> norm_num <;> linarith
                              ·
                                refine ⟨41,?_⟩
                                change x ∈ Icc ((33:ℝ)/64) ((34:ℝ)/64) ∧ t ∈ Icc 13.984375 13.9921875
                                constructor <;> constructor <;> norm_num <;> linarith
                            ·
                              by_cases cut : x ≤ 0.515625
                              ·
                                refine ⟨40,?_⟩
                                change x ∈ Icc ((32:ℝ)/64) ((33:ℝ)/64) ∧ t ∈ Icc 13.9921875 14
                                constructor <;> constructor <;> norm_num <;> linarith
                              ·
                                refine ⟨42,?_⟩
                                change x ∈ Icc ((33:ℝ)/64) ((34:ℝ)/64) ∧ t ∈ Icc 13.9921875 14
                                constructor <;> constructor <;> norm_num <;> linarith
                          ·
                            by_cases cut : x ≤ 0.546875
                            ·
                              refine ⟨44,?_⟩
                              change x ∈ Icc ((34:ℝ)/64) ((35:ℝ)/64) ∧ t ∈ Icc 13.984375 14
                              constructor <;> constructor <;> norm_num <;> linarith
                            ·
                              refine ⟨45,?_⟩
                              change x ∈ Icc ((35:ℝ)/64) ((36:ℝ)/64) ∧ t ∈ Icc 13.984375 14
                              constructor <;> constructor <;> norm_num <;> linarith
                      ·
                        by_cases cut : x ≤ 0.59375
                        ·
                          by_cases cut : t ≤ 13.984375
                          ·
                            refine ⟨46,?_⟩
                            change x ∈ Icc ((36:ℝ)/64) ((38:ℝ)/64) ∧ t ∈ Icc 13.96875 13.984375
                            constructor <;> constructor <;> norm_num <;> linarith
                          ·
                            refine ⟨47,?_⟩
                            change x ∈ Icc ((36:ℝ)/64) ((38:ℝ)/64) ∧ t ∈ Icc 13.984375 14
                            constructor <;> constructor <;> norm_num <;> linarith
                        ·
                          refine ⟨48,?_⟩
                          change x ∈ Icc ((38:ℝ)/64) ((40:ℝ)/64) ∧ t ∈ Icc 13.96875 14
                          constructor <;> constructor <;> norm_num <;> linarith
                    ·
                      by_cases cut : x ≤ 0.6875
                      ·
                        by_cases cut : x ≤ 0.65625
                        ·
                          refine ⟨51,?_⟩
                          change x ∈ Icc ((40:ℝ)/64) ((42:ℝ)/64) ∧ t ∈ Icc 13.96875 14
                          constructor <;> constructor <;> norm_num <;> linarith
                        ·
                          refine ⟨52,?_⟩
                          change x ∈ Icc ((42:ℝ)/64) ((44:ℝ)/64) ∧ t ∈ Icc 13.96875 14
                          constructor <;> constructor <;> norm_num <;> linarith
                      ·
                        refine ⟨53,?_⟩
                        change x ∈ Icc ((44:ℝ)/64) ((48:ℝ)/64) ∧ t ∈ Icc 13.96875 14
                        constructor <;> constructor <;> norm_num <;> linarith
                ·
                  by_cases cut : x ≤ 0.875
                  ·
                    refine ⟨56,?_⟩
                    change x ∈ Icc ((48:ℝ)/64) ((56:ℝ)/64) ∧ t ∈ Icc 13.9375 14
                    constructor <;> constructor <;> norm_num <;> linarith
                  ·
                    refine ⟨57,?_⟩
                    change x ∈ Icc ((56:ℝ)/64) ((64:ℝ)/64) ∧ t ∈ Icc 13.9375 14
                    constructor <;> constructor <;> norm_num <;> linarith
  have numerical (i : Fin 58) (x t v a2 a3 a4 a5 c2 s2 c3 s3 c4 s4 c5 s5 : ℝ)
      (hx : x ∈ Icc ((((cells i).2.1:ℕ):ℝ)/64) ((((cells i).2.2:ℕ):ℝ)/64)) (ht : t ∈ Icc ((zetaFiveIntervals (cells i).1).1) ((zetaFiveIntervals (cells i).1).2))
      (hv : v ∈ Icc (reciprocal (cells i).1).1 (reciprocal (cells i).1).2)
      (ha2 : a2 ∈ Icc (amps i 0).1 (amps i 0).2)
      (hc2 : c2 ∈ Icc ((zetaFivePhases (cells i).1 0).re-(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 0+0.00002)) ((zetaFivePhases (cells i).1 0).re+(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 0+0.00002)))
      (hs2 : s2 ∈ Icc ((zetaFivePhases (cells i).1 0).im-(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 0+0.00002)) ((zetaFivePhases (cells i).1 0).im+(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 0+0.00002)))
      (ha3 : a3 ∈ Icc (amps i 1).1 (amps i 1).2)
      (hc3 : c3 ∈ Icc ((zetaFivePhases (cells i).1 1).re-(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 1+0.00002)) ((zetaFivePhases (cells i).1 1).re+(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 1+0.00002)))
      (hs3 : s3 ∈ Icc ((zetaFivePhases (cells i).1 1).im-(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 1+0.00002)) ((zetaFivePhases (cells i).1 1).im+(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 1+0.00002)))
      (ha4 : a4 ∈ Icc (amps i 2).1 (amps i 2).2)
      (hc4 : c4 ∈ Icc ((zetaFivePhases (cells i).1 2).re-(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 2+0.00002)) ((zetaFivePhases (cells i).1 2).re+(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 2+0.00002)))
      (hs4 : s4 ∈ Icc ((zetaFivePhases (cells i).1 2).im-(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 2+0.00002)) ((zetaFivePhases (cells i).1 2).im+(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 2+0.00002)))
      (ha5 : a5 ∈ Icc (amps i 3).1 (amps i 3).2)
      (hc5 : c5 ∈ Icc ((zetaFivePhases (cells i).1 3).re-(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 3+0.00002)) ((zetaFivePhases (cells i).1 3).re+(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 3+0.00002)))
      (hs5 : s5 ∈ Icc ((zetaFivePhases (cells i).1 3).im-(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 3+0.00002)) ((zetaFivePhases (cells i).1 3).im+(((zetaFiveIntervals (cells i).1).2-(zetaFiveIntervals (cells i).1).1)/2*L 3+0.00002)))
      : 8730 ≤ 90000*(1+a2*(c2+s2)+a3*(c3+s3)+a4*(c4+s4))+a5*(
      (c5+s5)*(45000+1500*x+450000*(x-1)*v-
        (x*(x+1)*(x+2)-3*(x+1)*t^2))+
      (s5-c5)*(1500*t-450000*t*v-((3*x^2+6*x+2)*t-t^3))) := by
    let J (a : ℚ × ℚ) := Icc (a.1:ℝ) (a.2:ℝ)
    let lit (n : ℕ) : ℚ × ℚ := (n,n)
    let add (a b : ℚ × ℚ) := (a.1+b.1,a.2+b.2)
    let sub (a b : ℚ × ℚ) := (a.1-b.2,a.2-b.1)
    let mul (a b : ℚ × ℚ) :=
      (min (min (a.1*b.1) (a.2*b.1)) (min (a.1*b.2) (a.2*b.2)),
       max (max (a.1*b.1) (a.2*b.1)) (max (a.1*b.2) (a.2*b.2)))
    have constM (n : ℕ) : (n:ℝ) ∈ J (lit n) := by simp [J,lit]
    have addM {a b : ℚ × ℚ} {x y : ℝ} (h : x ∈ J a) (k : y ∈ J b) : x+y ∈ J (add a b) := by
      simpa [J,add] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)
    have subM {a b : ℚ × ℚ} {x y : ℝ} (h : x ∈ J a) (k : y ∈ J b) : x-y ∈ J (sub a b) := by
      simpa [J,sub] using And.intro (sub_le_sub h.1 k.2) (sub_le_sub h.2 k.1)
    have linear (l u z b : ℝ) (h : z ∈ Icc l u) :
        min (l*b) (u*b) ≤ z*b ∧ z*b ≤ max (l*b) (u*b) := by
      by_cases hb : 0 ≤ b
      · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h.1 hb),
          (mul_le_mul_of_nonneg_right h.2 hb).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h.2 (le_of_not_ge hb)),
          (mul_le_mul_of_nonpos_right h.1 (le_of_not_ge hb)).trans (le_max_left _ _)⟩
    have mulM {a b : ℚ × ℚ} {x y : ℝ} (h : x ∈ J a) (k : y ∈ J b) : x*y ∈ J (mul a b) := by
      have e := linear _ _ x (b.1:ℝ) h
      have f := linear _ _ x (b.2:ℝ) h
      have g := linear _ _ y x k
      rw [mul_comm (b.1:ℝ) x,mul_comm (b.2:ℝ) x,mul_comm y x] at g
      dsimp [J,mul]
      push_cast
      exact ⟨(le_min ((min_le_left _ _).trans e.1) ((min_le_right _ _).trans f.1)).trans g.1,
        g.2.trans (max_le (e.2.trans (le_max_left _ _)) (f.2.trans (le_max_right _ _)))⟩
    let phase (u : Fin 58) (j : Fin 4) (imag : Bool) : ℚ × ℚ :=
      let k := (cells u).1
      let p := zetaFiveRationalPhases k j
      let c := if imag then p.2 else p.1
      let v := zetaFiveRationalIntervals k
      let w := (v.2-v.1)/2*LQ j+0.00002
      (c-w,c+w)
    let box (u : Fin 58) : Fin 15 → ℚ × ℚ := ![
      (((cells u).2.1:ℚ)/64,((cells u).2.2:ℚ)/64),zetaFiveRationalIntervals (cells u).1,invQ (cells u).1,
      ampsQ u 0,ampsQ u 1,ampsQ u 2,ampsQ u 3,phase u 0 false,phase u 0 true,
      phase u 1 false,phase u 1 true,phase u 2 false,phase u 2 true,phase u 3 false,phase u 3 true]
    let poly (vs : Fin 15 → ℚ × ℚ) := (add (mul (lit 90000) (add (add (add (lit 1) (mul (vs 3) (add (vs 7) (vs 8)))) (mul (vs 4) (add (vs 9) (vs 10)))) (mul (vs 5) (add (vs 11) (vs 12))))) (mul (vs 6) (add (mul (add (vs 13) (vs 14)) (sub (add (add (lit 45000) (mul (lit 1500) (vs 0))) (mul (mul (lit 450000) (sub (vs 0) (lit 1))) (vs 2))) (sub (mul (mul (vs 0) (add (vs 0) (lit 1))) (add (vs 0) (lit 2))) (mul (mul (lit 3) (add (vs 0) (lit 1))) (mul (vs 1) (vs 1)))))) (mul (sub (vs 14) (vs 13)) (sub (sub (mul (lit 1500) (vs 1)) (mul (mul (lit 450000) (vs 1)) (vs 2))) (sub (mul (add (add (mul (lit 3) (mul (vs 0) (vs 0))) (mul (lit 6) (vs 0))) (lit 2)) (vs 1)) (mul (mul (vs 1) (vs 1)) (vs 1))))))))
    have verified : ∀ u, (8730:ℚ) ≤ (poly (box u)).1 := by decide +kernel
    have lc (j : Fin 4) : (LQ j:ℝ) = L j := by fin_cases j <;> rfl
    have Hx : x ∈ J (box i 0) := by
      simpa [J,box] using hx
    have Ht : t ∈ J (box i 1) := by
      exact ht
    have Hv : v ∈ J (box i 2) := by
      exact hv
    have Ha2 : a2 ∈ J (box i 3) := by
      exact ha2
    have Ha3 : a3 ∈ J (box i 4) := by
      exact ha3
    have Ha4 : a4 ∈ J (box i 5) := by
      exact ha4
    have Ha5 : a5 ∈ J (box i 6) := by
      exact ha5
    have Hc2 : c2 ∈ J (box i 7) := by
      simpa [J,box,phase,zetaFiveIntervals,zetaFivePhases,Rat.cast_ofScientific,lc] using hc2
    have Hs2 : s2 ∈ J (box i 8) := by
      simpa [J,box,phase,zetaFiveIntervals,zetaFivePhases,Rat.cast_ofScientific,lc] using hs2
    have Hc3 : c3 ∈ J (box i 9) := by
      simpa [J,box,phase,zetaFiveIntervals,zetaFivePhases,Rat.cast_ofScientific,lc] using hc3
    have Hs3 : s3 ∈ J (box i 10) := by
      simpa [J,box,phase,zetaFiveIntervals,zetaFivePhases,Rat.cast_ofScientific,lc] using hs3
    have Hc4 : c4 ∈ J (box i 11) := by
      simpa [J,box,phase,zetaFiveIntervals,zetaFivePhases,Rat.cast_ofScientific,lc] using hc4
    have Hs4 : s4 ∈ J (box i 12) := by
      simpa [J,box,phase,zetaFiveIntervals,zetaFivePhases,Rat.cast_ofScientific,lc] using hs4
    have Hc5 : c5 ∈ J (box i 13) := by
      simpa [J,box,phase,zetaFiveIntervals,zetaFivePhases,Rat.cast_ofScientific,lc] using hc5
    have Hs5 : s5 ∈ J (box i 14) := by
      simpa [J,box,phase,zetaFiveIntervals,zetaFivePhases,Rat.cast_ofScientific,lc] using hs5
    have bound := (addM (mulM (constM 90000) (addM (addM (addM (constM 1) (mulM Ha2 (addM Hc2 Hs2))) (mulM Ha3 (addM Hc3 Hs3))) (mulM Ha4 (addM Hc4 Hs4)))) (mulM Ha5 (addM (mulM (addM Hc5 Hs5) (subM (addM (addM (constM 45000) (mulM (constM 1500) Hx)) (mulM (mulM (constM 450000) (subM Hx (constM 1))) Hv)) (subM (mulM (mulM Hx (addM Hx (constM 1))) (addM Hx (constM 2))) (mulM (mulM (constM 3) (addM Hx (constM 1))) (mulM Ht Ht))))) (mulM (subM Hs5 Hc5) (subM (subM (mulM (constM 1500) Ht) (mulM (mulM (constM 450000) Ht) Hv)) (subM (mulM (addM (addM (mulM (constM 3) (mulM Hx Hx)) (mulM (constM 6) Hx)) (constM 2)) Ht) (mulM (mulM Ht Ht) Ht)))))))
    have lower := (Rat.cast_le (K := ℝ)).mpr (verified i)
    have num := lower.trans (show ((poly (box i)).1:ℝ) ≤ _ from bound.1)
    simpa only [Rat.cast_ofNat,Rat.cast_one,Nat.cast_ofNat,Nat.cast_one,pow_zero,pow_succ,one_mul,mul_one] using num
  have invTest (k : Fin 30) :
      0 ≤ (reciprocal k).1 ∧ 0 ≤ (reciprocal k).2 ∧ 0 ≤ (zetaFiveIntervals k).1 ∧
      (reciprocal k).1*(0.25+(zetaFiveIntervals k).2^2) ≤ 1 ∧
      1 ≤ (reciprocal k).2*(zetaFiveIntervals k).1^2 := by
    have qtest : ∀ k : Fin 30, 0 ≤ (invQ k).1 ∧ 0 ≤ (invQ k).2 ∧ 0 ≤ (zetaFiveRationalIntervals k).1 ∧
        (invQ k).1*(0.25+(zetaFiveRationalIntervals k).2^2) ≤ 1 ∧ 1 ≤ (invQ k).2*(zetaFiveRationalIntervals k).1^2 := by decide +kernel
    obtain ⟨h1,h2,h3,h4,h5⟩ := qtest k
    dsimp only [reciprocal,zetaFiveIntervals]
    refine ⟨by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h3,?_,?_⟩
    · have H := (Rat.cast_le (K := ℝ)).mpr h4
      push_cast at H
      simpa only [Rat.cast_ofScientific] using H
    · exact_mod_cast h5
  have invOk (i : Fin 58) (x t : ℝ) (hx : x ∈ Icc 0.5 1)
      (ht : t ∈ Icc (zetaFiveIntervals (cells i).1).1 (zetaFiveIntervals (cells i).1).2)
      (hD : 0 < (x-1)^2+t^2) : 1/((x-1)^2+t^2) ∈ Icc (reciprocal (cells i).1).1 (reciprocal (cells i).1).2 := by
    obtain ⟨ha,hb,hl,hlo,hhi⟩ := invTest (cells i).1
    have ht0 := hl.trans ht.1
    have hm : (x-1)^2 ≤ 0.25 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (by linarith [hx.2] : 0 ≤ 1.5-x)]
    have hu := sq_le_sq₀ ht0 (ht0.trans ht.2) |>.mpr ht.2
    have hlow := sq_le_sq₀ hl ht0 |>.mpr ht.1
    constructor
    · apply (le_div_iff₀ hD).mpr
      exact (mul_le_mul_of_nonneg_left (add_le_add hm hu) ha).trans hlo
    · apply (div_le_iff₀ hD).mpr
      exact hhi.trans (mul_le_mul_of_nonneg_left (by linarith only [hlow,sq_nonneg (x-1)]) hb)
  have ampOk (i : Fin 58) (j : Fin 4) (x : ℝ)
      (hx : x ∈ Icc ((((cells i).2.1:ℕ):ℝ)/64) ((((cells i).2.2:ℕ):ℝ)/64)) :
      (↑(j.val+2:ℕ):ℝ)^(-x) ∈ Icc (amps i j).1 (amps i j).2 := by
    let xl : Fin 21 → ℕ × ℕ := ![(32, 33), (32, 34), (32, 36), (32, 40), (32, 48), (32, 64), (33, 34), (34, 35), (34, 36), (35, 36), (36, 38), (36, 40), (38, 40), (40, 42), (40, 44), (40, 48), (42, 44), (44, 48), (48, 56), (48, 64), (56, 64)]
    let azQ : Fin 21 → Fin 4 → ℚ × ℚ :=
      ![![(0.699489, 0.707107), (0.567524, 0.577351), (0.489286, 0.5), (0.436107, 0.447214)],
    ![(0.691954, 0.707107), (0.557865, 0.577351), (0.478801, 0.5), (0.425277, 0.447214)],
    ![(0.677127, 0.707107), (0.539037, 0.577351), (0.458502, 0.5), (0.404416, 0.447214)],
    ![(0.648419, 0.707107), (0.503267, 0.577351), (0.420448, 0.5), (0.365715, 0.447214)],
    ![(0.594603, 0.707107), (0.438691, 0.577351), (0.353553, 0.5), (0.299069, 0.447214)],
    ![(0.5, 0.707107), (0.333333, 0.577351), (0.25, 0.5), (0.2, 0.447214)],
    ![(0.691954, 0.69949), (0.557865, 0.567525), (0.478801, 0.489287), (0.425277, 0.436108)],
    ![(0.684501, 0.691955), (0.54837, 0.557866), (0.468541, 0.478802), (0.414715, 0.425278)],
    ![(0.677127, 0.691955), (0.539037, 0.557866), (0.458502, 0.478802), (0.404416, 0.425278)],
    ![(0.677127, 0.684502), (0.539037, 0.548371), (0.458502, 0.468542), (0.404416, 0.414716)],
    ![(0.662618, 0.677128), (0.520845, 0.539038), (0.439063, 0.458503), (0.384579, 0.404417)],
    ![(0.648419, 0.677128), (0.503267, 0.539038), (0.420448, 0.458503), (0.365715, 0.404417)],
    ![(0.648419, 0.662619), (0.503267, 0.520846), (0.420448, 0.439064), (0.365715, 0.38458)],
    ![(0.634525, 0.64842), (0.486283, 0.503268), (0.402622, 0.420449), (0.347777, 0.365716)],
    ![(0.620928, 0.64842), (0.469871, 0.503268), (0.385552, 0.420449), (0.330718, 0.365716)],
    ![(0.594603, 0.64842), (0.438691, 0.503268), (0.353553, 0.420449), (0.299069, 0.365716)],
    ![(0.620928, 0.634526), (0.469871, 0.486284), (0.385552, 0.402623), (0.330718, 0.347778)],
    ![(0.594603, 0.620929), (0.438691, 0.469872), (0.353553, 0.385553), (0.299069, 0.330719)],
    ![(0.545253, 0.594604), (0.3824, 0.438692), (0.297301, 0.353554), (0.244568, 0.29907)],
    ![(0.5, 0.594604), (0.333333, 0.438692), (0.25, 0.353554), (0.2, 0.29907)],
    ![(0.5, 0.545254), (0.333333, 0.382401), (0.25, 0.297302), (0.2, 0.244569)]]
    let az (u : Fin 21) (v : Fin 4) : ℝ × ℝ := ((azQ u v).1,(azQ u v).2)
    let xi : Fin 58 → Fin 21 := ![5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 19, 4, 3, 15, 19, 3, 15, 3, 2, 11, 15, 19, 19, 2, 11, 1, 8, 11, 15, 15, 1, 1, 8, 8, 10, 12, 0, 6, 0, 0, 6, 6, 8, 7, 9, 10, 10, 12, 14, 17, 13, 16, 17, 18, 20, 18, 20]
    have matchX (k : Fin 58) : (cells k).2=xl (xi k) ∧ amps k=az (xi k) := by
      fin_cases k <;> exact ⟨rfl,rfl⟩
    have result (k : Fin 21) (j : Fin 4) (x : ℝ)
        (h : x ∈ Icc (((xl k).1:ℝ)/64) (((xl k).2:ℝ)/64)) :
        ((j.val+2:ℕ):ℝ)^(-x) ∈ Icc (az k j).1 (az k j).2 := by
      apply zeta_amplitude_cell (i := (xl k).1) (j := (xl k).2) (by omega) h.1 h.2
      all_goals
        have qtest : ∀ (u : Fin 21) (v : Fin 4), 0 ≤ (azQ u v).1 ∧ 0 ≤ (azQ u v).2 ∧
            (azQ u v).1^64*((v.val+2:ℕ):ℚ)^(xl u).2 ≤ 1 ∧
            1 ≤ (azQ u v).2^64*((v.val+2:ℕ):ℚ)^(xl u).1 := by decide +kernel
        obtain ⟨h1,h2,h3,h4⟩ := qtest k j
        dsimp only [az]
        first | exact_mod_cast h1 | exact_mod_cast h2 | exact_mod_cast h3 | exact_mod_cast h4
    rw [(matchX i).2]
    rw [(matchX i).1] at hx
    exact result (xi i) j x hx
  let x := s.re
  let t := s.im
  obtain ⟨i,hx,ht⟩ := cover x t (by dsimp [x]; linarith) hr' hi hi'
  let v := 1/((x-1)^2+t^2)
  have himpos : 0 < s.im := by linarith
  have hD : 0 < (x-1)^2+t^2 := by dsimp [t]; positivity
  have hv := invOk i x t ⟨by dsimp [x]; linarith,hr'⟩ ht hD
  have amps_ok (j : Fin 4) := ampOk i j x hx
  let angle (n : ℕ) := t*Real.log (n:ℝ)
  let amp (n : ℕ) := (n:ℝ)^(-x)
  have h2 := zeta_five_interval_phases (cells i).1 0 t ht
  have h3 := zeta_five_interval_phases (cells i).1 1 t ht
  have h4 := zeta_five_interval_phases (cells i).1 2 t ht
  have h5 := zeta_five_interval_phases (cells i).1 3 t ht
  have hnum := numerical i x t v (amp 2) (amp 3) (amp 4) (amp 5)
    (Real.cos (angle 2)) (Real.sin (angle 2)) (Real.cos (angle 3)) (Real.sin (angle 3))
    (Real.cos (angle 4)) (Real.sin (angle 4)) (Real.cos (angle 5)) (Real.sin (angle 5))
    hx ht hv (amps_ok 0) h2.1 h2.2 (amps_ok 1) h3.1 h3.2 (amps_ok 2) h4.1 h4.2 (amps_ok 3) h5.1 h5.2
  let F := 5/(s-1)+1/2+s/60-s*(s+1)*(s+2)/90000
  have hre : F.re = 0.5+x/60+5*(x-1)*v-(x*(x+1)*(x+2)-3*(x+1)*t^2)/90000 := by
    dsimp [F,x,t,v]
    norm_num [div_re,mul_re,mul_im,add_re,add_im,sub_re,sub_im,Complex.normSq_apply]
    ring
  have him : F.im = t/60-5*t*v-((3*x^2+6*x+2)*t-t^3)/90000 := by
    dsimp [F,x,t,v]
    norm_num [div_im,mul_re,mul_im,add_re,add_im,sub_re,sub_im,Complex.normSq_apply]
    ring
  have trig (n : ℕ) (hn : 0<n) :
      ((n:ℂ)^(-s)).re = amp n*Real.cos (angle n) ∧ ((n:ℂ)^(-s)).im = -amp n*Real.sin (angle n) := by
    have hpos : 0<(n:ℝ) := by exact_mod_cast hn
    rw [← Complex.ofReal_natCast,Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),
      ← Complex.ofReal_log hpos.le,Complex.exp_re,Complex.exp_im]
    simp only [mul_re,mul_im,ofReal_re,ofReal_im,neg_re,neg_im,zero_mul,sub_zero,add_zero]
    dsimp [amp,angle,x,t]
    rw [Real.rpow_def_of_pos hpos]
    simp only [mul_neg,Real.cos_neg,Real.sin_neg]
    constructor <;> congr 1 <;> ring
  let M := 1+(2:ℂ)^(-s)+(3:ℂ)^(-s)+(4:ℂ)^(-s)+(5:ℂ)^(-s)*F
  change 0.097 ≤ M.re-M.im
  have h₂ := trig 2 (by decide)
  have h₃ := trig 3 (by decide)
  have h₄ := trig 4 (by decide)
  have h₅ := trig 5 (by decide)
  norm_num only [Nat.cast_ofNat] at h₂ h₃ h₄ h₅
  dsimp only [M]
  simp only [add_re,add_im,one_re,one_im,mul_re,mul_im,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2,hre,him]
  linarith only [hnum]

end LeanLab.HelfgottMajor
