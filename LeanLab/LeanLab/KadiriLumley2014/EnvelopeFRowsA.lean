/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 5 display 2.21 and page 9 display 2.58,
Table 2 on page 13. ROUTE BURST S1 burst-20261209, unit S1-01: the sixteen per row leaves
envelope_F_row0_P3 and envelope_F_row43_P3 to envelope_F_row57_P3 of SPLIT_envelope_F_low.lean,
part A, rows 0, 43, 44, 45, 46, 47, 48, certificates for the reduction higherFactor_le_of_certOK of
EnvelopeFCert.lean, used in that file. For each row the
data is a list of rational brackets, width 2 10^-K, one around each of the m roots of the shifted
Legendre polynomial P_m, found by mpmath root isolation; the kernel checks by exact rational
arithmetic, with decide +kernel, the sign change of P_m across each bracket and that (2m+1)!/m!
times the exact antiderivative differences of (1 + delta t)^(m+1) P_m(t) over the gaps plus the
coefficient bound over the brackets is at most the value envelopeFLowS3 of the row. The rounded up mpmath
values leave relative slack between 8e-19 and 3e-13, which the brackets respect.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.EnvelopeFCertDefs

namespace LeanLab.KadiriLumley2014.Task92.FCert

/-- Bracket endpoint numerators over 3 10^18 for Table 2 row 0, m = 5: a_0, b_0, ..., with
b_i = a_i + 2 10^-18 around the i-th root of the shifted Legendre polynomial. -/
def numsRow0 : List ℤ := [
  140730231092004008, 140730231092004014, 692296034841475361, 692296034841475367,
  1499999999999999999, 1500000000000000005, 2307703965158524634, 2307703965158524640,
  2859269768907995987, 2859269768907995993]

/-- Certificate points for Table 2 row 0. -/
def clRow0 : List ℚ :=
  0 :: (numsRow0.map (fun n : ℤ => (n : ℚ) / (3 * 10 ^ 18))) ++ [1]

/-- Kernel check of the certificate for Table 2 row 0, delta = deltaQ of the row,
deltaUnits / 10^12, and the bound E = envelopeFLowS3 0 as a rational. -/
theorem certOK_row0 :
    certOK 5 (((35800 : ℕ) : ℚ) / 10 ^ 12) clRow0 (86235.4157817) = true := by
  decide +kernel

/-- Bracket endpoint numerators over 3 10^18 for Table 2 row 43, m = 5: a_0, b_0, ..., with
b_i = a_i + 2 10^-18 around the i-th root of the shifted Legendre polynomial. -/
def numsRow43 : List ℤ := [
  140730231092004008, 140730231092004014, 692296034841475361, 692296034841475367,
  1499999999999999999, 1500000000000000005, 2307703965158524634, 2307703965158524640,
  2859269768907995987, 2859269768907995993]

/-- Certificate points for Table 2 row 43. -/
def clRow43 : List ℚ :=
  0 :: (numsRow43.map (fun n : ℤ => (n : ℚ) / (3 * 10 ^ 18))) ++ [1]

/-- Kernel check of the certificate for Table 2 row 43, delta = deltaQ of the row,
deltaUnits / 10^12, and the bound E = envelopeFLowS3 43 as a rational. -/
theorem certOK_row43 :
    certOK 5 (((33490 : ℕ) : ℚ) / 10 ^ 12) clRow43 (86235.4151841) = true := by
  decide +kernel

/-- Bracket endpoint numerators over 3 10^20 for Table 2 row 44, m = 6: a_0, b_0, ..., with
b_i = a_i + 2 10^-20 around the i-th root of the shifted Legendre polynomial. -/
def numsRow44 : List ℤ := [
  10129572869527195826, 10129572869527195832, 50818592030060322947, 50818592030060322953,
  114207122087520463703, 114207122087520463709, 185792877912479536292, 185792877912479536298,
  249181407969939677048, 249181407969939677054, 289870427130472804169, 289870427130472804175]

/-- Certificate points for Table 2 row 44. -/
def clRow44 : List ℚ :=
  0 :: (numsRow44.map (fun n : ℤ => (n : ℚ) / (3 * 10 ^ 20))) ++ [1]

/-- Kernel check of the certificate for Table 2 row 44, delta = deltaQ of the row,
deltaUnits / 10^12, and the bound E = envelopeFLowS3 44 as a rational. -/
theorem certOK_row44 :
    certOK 6 (((23300 : ℕ) : ℚ) / 10 ^ 12) clRow44 (2062644.0897507) = true := by
  decide +kernel

/-- Bracket endpoint numerators over 3 10^23 for Table 2 row 45, m = 7: a_0, b_0, ..., with
b_i = a_i + 2 10^-23 around the i-th root of the shifted Legendre polynomial. -/
def numsRow45 : List ℤ := [
  7633813148586221321069, 7633813148586221321075, 38770322160090834020417, 38770322160090834020423,
  89123227293390424964006, 89123227293390424964012, 149999999999999999999999,
  150000000000000000000005, 210876772706609575035989, 210876772706609575035995,
  261229677839909165979578, 261229677839909165979584, 292366186851413778678926,
  292366186851413778678932]

/-- Certificate points for Table 2 row 45. -/
def clRow45 : List ℚ :=
  0 :: (numsRow45.map (fun n : ℤ => (n : ℚ) / (3 * 10 ^ 23))) ++ [1]

/-- Kernel check of the certificate for Table 2 row 45, delta = deltaQ of the row,
deltaUnits / 10^12, and the bound E = envelopeFLowS3 45 as a rational. -/
theorem certOK_row45 :
    certOK 7 (((16280 : ℕ) : ℚ) / 10 ^ 12) clRow45 (57611888.1223261) = true := by
  decide +kernel

/-- Bracket endpoint numerators over 3 10^22 for Table 2 row 46, m = 8: a_0, b_0, ..., with
b_i = a_i + 2 10^-22 around the i-th root of the shifted Legendre polynomial. -/
def numsRow46 : List ℤ := [
  595652152536956524745, 595652152536956524751, 3050002838795598906125, 3050002838795598906131,
  7117013851255065212732, 7117013851255065212738, 12248480362565252925905,
  12248480362565252925911, 17751519637434747074090, 17751519637434747074096,
  22882986148744934787263, 22882986148744934787269, 26949997161204401093870,
  26949997161204401093876, 29404347847463043475250, 29404347847463043475256]

/-- Certificate points for Table 2 row 46. -/
def clRow46 : List ℚ :=
  0 :: (numsRow46.map (fun n : ℤ => (n : ℚ) / (3 * 10 ^ 22))) ++ [1]

/-- Kernel check of the certificate for Table 2 row 46, delta = deltaQ of the row,
deltaUnits / 10^12, and the bound E = envelopeFLowS3 46 as a rational. -/
theorem certOK_row46 :
    certOK 8 (((11340 : ℕ) : ℚ) / 10 ^ 12) clRow46 (1840130367.9381) = true := by
  decide +kernel

/-- Bracket endpoint numerators over 3 10^24 for Table 2 row 47, m = 9: a_0, b_0, ..., with
b_i = a_i + 2 10^-24 around the i-th root of the shifted Legendre polynomial. -/
def numsRow47 : List ℤ := [
  47759640738560865246632, 47759640738560865246638, 245953339010046308550854,
  245953339010046308550860, 579942850949114404036943, 579942850949114404036949,
  1013619864894286606442189, 1013619864894286606442195, 1499999999999999999999999,
  1500000000000000000000005, 1986380135105713393557806, 1986380135105713393557812,
  2420057149050885595963052, 2420057149050885595963058, 2754046660989953691449141,
  2754046660989953691449147, 2952240359261439134753363, 2952240359261439134753369]

/-- Certificate points for Table 2 row 47. -/
def clRow47 : List ℚ :=
  0 :: (numsRow47.map (fun n : ℤ => (n : ℚ) / (3 * 10 ^ 24))) ++ [1]

/-- Kernel check of the certificate for Table 2 row 47, delta = deltaQ of the row,
deltaUnits / 10^12, and the bound E = envelopeFLowS3 47 as a rational. -/
theorem certOK_row47 :
    certOK 9 (((8080 : ℕ) : ℚ) / 10 ^ 12) clRow47 (66147205743.9286) = true := by
  decide +kernel

/-- Bracket endpoint numerators over 3 10^25 for Table 2 row 48, m = 11: a_0, b_0, ..., with
b_i = a_i + 2 10^-25 around the i-th root of the shifted Legendre polynomial. -/
def numsRow48 : List ℤ := [
  326570127809145107940926, 326570127809145107940932, 1694061003478570513872632,
  1694061003478570513872638, 4047719916389260138598753, 4047719916389260138598759,
  7213558061897822761114112, 7213558061897822761114118, 10956852660714825415027019,
  10956852660714825415027025, 14999999999999999999999999, 15000000000000000000000005,
  19043147339285174584972976, 19043147339285174584972982, 22786441938102177238885883,
  22786441938102177238885889, 25952280083610739861401242, 25952280083610739861401248,
  28305938996521429486127363, 28305938996521429486127369, 29673429872190854892059069,
  29673429872190854892059075]

/-- Certificate points for Table 2 row 48. -/
def clRow48 : List ℚ :=
  0 :: (numsRow48.map (fun n : ℤ => (n : ℚ) / (3 * 10 ^ 25))) ++ [1]

/-- Kernel check of the certificate for Table 2 row 48, delta = deltaQ of the row,
deltaUnits / 10^12, and the bound E = envelopeFLowS3 48 as a rational. -/
theorem certOK_row48 :
    certOK 11 (((6000 : ℕ) : ℚ) / 10 ^ 12) clRow48 (116166861825001) = true := by
  decide +kernel

end LeanLab.KadiriLumley2014.Task92.FCert
