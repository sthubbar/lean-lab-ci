import LeanLab.DtRS1998.Shift
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c0_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c1_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c2_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c3_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c4_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c5_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c6_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c7_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c8_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c9_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c10_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c11_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c12_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c13_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c14_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf1_c15_k7q2

namespace LeanLab.Ramare1995.Decomp369a
open LeanLab.Verifications.Top50.Bits LeanLab.DtRS1998 LeanLab.Saouter1998

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem goldbach_chain_leaf1_0001_k7q2 : GoldbachOn (1000002) (21000022+20000018) :=
  goldbachOn_join (b := 21000020) (by decide) goldbach_block_0000_k7q2 goldbach_block_0001_k7q2

private theorem goldbach_chain_leaf1_0002_k7q2 : GoldbachOn (1000002) (41000042+20000018) :=
  goldbachOn_join (b := 41000040) (by decide) goldbach_chain_leaf1_0001_k7q2 goldbach_block_0002_k7q2

private theorem goldbach_chain_leaf1_0003_k7q2 : GoldbachOn (1000002) (61000062+20000018) :=
  goldbachOn_join (b := 61000060) (by decide) goldbach_chain_leaf1_0002_k7q2 goldbach_block_0003_k7q2

private theorem goldbach_chain_leaf1_0004_k7q2 : GoldbachOn (1000002) (81000082+20000018) :=
  goldbachOn_join (b := 81000080) (by decide) goldbach_chain_leaf1_0003_k7q2 goldbach_block_0004_k7q2

private theorem goldbach_chain_leaf1_0005_k7q2 : GoldbachOn (1000002) (101000102+20000018) :=
  goldbachOn_join (b := 101000100) (by decide) goldbach_chain_leaf1_0004_k7q2 goldbach_block_0005_k7q2

private theorem goldbach_chain_leaf1_0006_k7q2 : GoldbachOn (1000002) (121000122+20000018) :=
  goldbachOn_join (b := 121000120) (by decide) goldbach_chain_leaf1_0005_k7q2 goldbach_block_0006_k7q2

private theorem goldbach_chain_leaf1_0007_k7q2 : GoldbachOn (1000002) (141000142+20000018) :=
  goldbachOn_join (b := 141000140) (by decide) goldbach_chain_leaf1_0006_k7q2 goldbach_block_0007_k7q2

private theorem goldbach_chain_leaf1_0008_k7q2 : GoldbachOn (1000002) (161000162+20000018) :=
  goldbachOn_join (b := 161000160) (by decide) goldbach_chain_leaf1_0007_k7q2 goldbach_block_0008_k7q2

private theorem goldbach_chain_leaf1_0009_k7q2 : GoldbachOn (1000002) (181000182+20000018) :=
  goldbachOn_join (b := 181000180) (by decide) goldbach_chain_leaf1_0008_k7q2 goldbach_block_0009_k7q2

private theorem goldbach_chain_leaf1_0010_k7q2 : GoldbachOn (1000002) (201000202+20000018) :=
  goldbachOn_join (b := 201000200) (by decide) goldbach_chain_leaf1_0009_k7q2 goldbach_block_0010_k7q2

private theorem goldbach_chain_leaf1_0011_k7q2 : GoldbachOn (1000002) (221000222+20000018) :=
  goldbachOn_join (b := 221000220) (by decide) goldbach_chain_leaf1_0010_k7q2 goldbach_block_0011_k7q2

private theorem goldbach_chain_leaf1_0012_k7q2 : GoldbachOn (1000002) (241000242+20000018) :=
  goldbachOn_join (b := 241000240) (by decide) goldbach_chain_leaf1_0011_k7q2 goldbach_block_0012_k7q2

private theorem goldbach_chain_leaf1_0013_k7q2 : GoldbachOn (1000002) (261000262+20000018) :=
  goldbachOn_join (b := 261000260) (by decide) goldbach_chain_leaf1_0012_k7q2 goldbach_block_0013_k7q2

private theorem goldbach_chain_leaf1_0014_k7q2 : GoldbachOn (1000002) (281000282+20000018) :=
  goldbachOn_join (b := 281000280) (by decide) goldbach_chain_leaf1_0013_k7q2 goldbach_block_0014_k7q2

private theorem goldbach_chain_leaf1_0015_k7q2 : GoldbachOn (1000002) (301000302+20000018) :=
  goldbachOn_join (b := 301000300) (by decide) goldbach_chain_leaf1_0014_k7q2 goldbach_block_0015_k7q2

private theorem goldbach_chain_leaf1_0016_k7q2 : GoldbachOn (1000002) (321000322+20000018) :=
  goldbachOn_join (b := 321000320) (by decide) goldbach_chain_leaf1_0015_k7q2 goldbach_block_0016_k7q2

private theorem goldbach_chain_leaf1_0017_k7q2 : GoldbachOn (1000002) (341000342+20000018) :=
  goldbachOn_join (b := 341000340) (by decide) goldbach_chain_leaf1_0016_k7q2 goldbach_block_0017_k7q2

private theorem goldbach_chain_leaf1_0018_k7q2 : GoldbachOn (1000002) (361000362+20000018) :=
  goldbachOn_join (b := 361000360) (by decide) goldbach_chain_leaf1_0017_k7q2 goldbach_block_0018_k7q2

private theorem goldbach_chain_leaf1_0019_k7q2 : GoldbachOn (1000002) (381000382+20000018) :=
  goldbachOn_join (b := 381000380) (by decide) goldbach_chain_leaf1_0018_k7q2 goldbach_block_0019_k7q2

private theorem goldbach_chain_leaf1_0020_k7q2 : GoldbachOn (1000002) (401000402+20000018) :=
  goldbachOn_join (b := 401000400) (by decide) goldbach_chain_leaf1_0019_k7q2 goldbach_block_0020_k7q2

private theorem goldbach_chain_leaf1_0021_k7q2 : GoldbachOn (1000002) (421000422+20000018) :=
  goldbachOn_join (b := 421000420) (by decide) goldbach_chain_leaf1_0020_k7q2 goldbach_block_0021_k7q2

private theorem goldbach_chain_leaf1_0022_k7q2 : GoldbachOn (1000002) (441000442+20000018) :=
  goldbachOn_join (b := 441000440) (by decide) goldbach_chain_leaf1_0021_k7q2 goldbach_block_0022_k7q2

private theorem goldbach_chain_leaf1_0023_k7q2 : GoldbachOn (1000002) (461000462+20000018) :=
  goldbachOn_join (b := 461000460) (by decide) goldbach_chain_leaf1_0022_k7q2 goldbach_block_0023_k7q2

private theorem goldbach_chain_leaf1_0024_k7q2 : GoldbachOn (1000002) (481000482+20000018) :=
  goldbachOn_join (b := 481000480) (by decide) goldbach_chain_leaf1_0023_k7q2 goldbach_block_0024_k7q2

private theorem goldbach_chain_leaf1_0025_k7q2 : GoldbachOn (1000002) (501000502+20000018) :=
  goldbachOn_join (b := 501000500) (by decide) goldbach_chain_leaf1_0024_k7q2 goldbach_block_0025_k7q2

private theorem goldbach_chain_leaf1_0026_k7q2 : GoldbachOn (1000002) (521000522+20000018) :=
  goldbachOn_join (b := 521000520) (by decide) goldbach_chain_leaf1_0025_k7q2 goldbach_block_0026_k7q2

private theorem goldbach_chain_leaf1_0027_k7q2 : GoldbachOn (1000002) (541000542+20000018) :=
  goldbachOn_join (b := 541000540) (by decide) goldbach_chain_leaf1_0026_k7q2 goldbach_block_0027_k7q2

private theorem goldbach_chain_leaf1_0028_k7q2 : GoldbachOn (1000002) (561000562+20000018) :=
  goldbachOn_join (b := 561000560) (by decide) goldbach_chain_leaf1_0027_k7q2 goldbach_block_0028_k7q2

private theorem goldbach_chain_leaf1_0029_k7q2 : GoldbachOn (1000002) (581000582+20000018) :=
  goldbachOn_join (b := 581000580) (by decide) goldbach_chain_leaf1_0028_k7q2 goldbach_block_0029_k7q2

private theorem goldbach_chain_leaf1_0030_k7q2 : GoldbachOn (1000002) (601000602+20000018) :=
  goldbachOn_join (b := 601000600) (by decide) goldbach_chain_leaf1_0029_k7q2 goldbach_block_0030_k7q2

private theorem goldbach_chain_leaf1_0031_k7q2 : GoldbachOn (1000002) (621000622+20000018) :=
  goldbachOn_join (b := 621000620) (by decide) goldbach_chain_leaf1_0030_k7q2 goldbach_block_0031_k7q2

private theorem goldbach_chain_leaf1_0032_k7q2 : GoldbachOn (1000002) (641000642+20000018) :=
  goldbachOn_join (b := 641000640) (by decide) goldbach_chain_leaf1_0031_k7q2 goldbach_block_0032_k7q2

private theorem goldbach_chain_leaf1_0033_k7q2 : GoldbachOn (1000002) (661000662+20000018) :=
  goldbachOn_join (b := 661000660) (by decide) goldbach_chain_leaf1_0032_k7q2 goldbach_block_0033_k7q2

private theorem goldbach_chain_leaf1_0034_k7q2 : GoldbachOn (1000002) (681000682+20000018) :=
  goldbachOn_join (b := 681000680) (by decide) goldbach_chain_leaf1_0033_k7q2 goldbach_block_0034_k7q2

private theorem goldbach_chain_leaf1_0035_k7q2 : GoldbachOn (1000002) (701000702+20000018) :=
  goldbachOn_join (b := 701000700) (by decide) goldbach_chain_leaf1_0034_k7q2 goldbach_block_0035_k7q2

private theorem goldbach_chain_leaf1_0036_k7q2 : GoldbachOn (1000002) (721000722+20000018) :=
  goldbachOn_join (b := 721000720) (by decide) goldbach_chain_leaf1_0035_k7q2 goldbach_block_0036_k7q2

private theorem goldbach_chain_leaf1_0037_k7q2 : GoldbachOn (1000002) (741000742+20000018) :=
  goldbachOn_join (b := 741000740) (by decide) goldbach_chain_leaf1_0036_k7q2 goldbach_block_0037_k7q2

private theorem goldbach_chain_leaf1_0038_k7q2 : GoldbachOn (1000002) (761000762+20000018) :=
  goldbachOn_join (b := 761000760) (by decide) goldbach_chain_leaf1_0037_k7q2 goldbach_block_0038_k7q2

private theorem goldbach_chain_leaf1_0039_k7q2 : GoldbachOn (1000002) (781000782+20000018) :=
  goldbachOn_join (b := 781000780) (by decide) goldbach_chain_leaf1_0038_k7q2 goldbach_block_0039_k7q2

private theorem goldbach_chain_leaf1_0040_k7q2 : GoldbachOn (1000002) (801000802+20000018) :=
  goldbachOn_join (b := 801000800) (by decide) goldbach_chain_leaf1_0039_k7q2 goldbach_block_0040_k7q2

private theorem goldbach_chain_leaf1_0041_k7q2 : GoldbachOn (1000002) (821000822+20000018) :=
  goldbachOn_join (b := 821000820) (by decide) goldbach_chain_leaf1_0040_k7q2 goldbach_block_0041_k7q2

private theorem goldbach_chain_leaf1_0042_k7q2 : GoldbachOn (1000002) (841000842+20000018) :=
  goldbachOn_join (b := 841000840) (by decide) goldbach_chain_leaf1_0041_k7q2 goldbach_block_0042_k7q2

private theorem goldbach_chain_leaf1_0043_k7q2 : GoldbachOn (1000002) (861000862+20000018) :=
  goldbachOn_join (b := 861000860) (by decide) goldbach_chain_leaf1_0042_k7q2 goldbach_block_0043_k7q2

private theorem goldbach_chain_leaf1_0044_k7q2 : GoldbachOn (1000002) (881000882+20000018) :=
  goldbachOn_join (b := 881000880) (by decide) goldbach_chain_leaf1_0043_k7q2 goldbach_block_0044_k7q2

private theorem goldbach_chain_leaf1_0045_k7q2 : GoldbachOn (1000002) (901000902+20000018) :=
  goldbachOn_join (b := 901000900) (by decide) goldbach_chain_leaf1_0044_k7q2 goldbach_block_0045_k7q2

private theorem goldbach_chain_leaf1_0046_k7q2 : GoldbachOn (1000002) (921000922+20000018) :=
  goldbachOn_join (b := 921000920) (by decide) goldbach_chain_leaf1_0045_k7q2 goldbach_block_0046_k7q2

private theorem goldbach_chain_leaf1_0047_k7q2 : GoldbachOn (1000002) (941000942+20000018) :=
  goldbachOn_join (b := 941000940) (by decide) goldbach_chain_leaf1_0046_k7q2 goldbach_block_0047_k7q2

private theorem goldbach_chain_leaf1_0048_k7q2 : GoldbachOn (1000002) (961000962+20000018) :=
  goldbachOn_join (b := 961000960) (by decide) goldbach_chain_leaf1_0047_k7q2 goldbach_block_0048_k7q2

private theorem goldbach_chain_leaf1_0049_k7q2 : GoldbachOn (1000002) (981000982+20000018) :=
  goldbachOn_join (b := 981000980) (by decide) goldbach_chain_leaf1_0048_k7q2 goldbach_block_0049_k7q2

private theorem goldbach_chain_leaf1_0050_k7q2 : GoldbachOn (1000002) (1001001002+20000018) :=
  goldbachOn_join (b := 1001001000) (by decide) goldbach_chain_leaf1_0049_k7q2 goldbach_block_0050_k7q2

private theorem goldbach_chain_leaf1_0051_k7q2 : GoldbachOn (1000002) (1021001022+20000018) :=
  goldbachOn_join (b := 1021001020) (by decide) goldbach_chain_leaf1_0050_k7q2 goldbach_block_0051_k7q2

private theorem goldbach_chain_leaf1_0052_k7q2 : GoldbachOn (1000002) (1041001042+20000018) :=
  goldbachOn_join (b := 1041001040) (by decide) goldbach_chain_leaf1_0051_k7q2 goldbach_block_0052_k7q2

private theorem goldbach_chain_leaf1_0053_k7q2 : GoldbachOn (1000002) (1061001062+20000018) :=
  goldbachOn_join (b := 1061001060) (by decide) goldbach_chain_leaf1_0052_k7q2 goldbach_block_0053_k7q2

private theorem goldbach_chain_leaf1_0054_k7q2 : GoldbachOn (1000002) (1081001082+20000018) :=
  goldbachOn_join (b := 1081001080) (by decide) goldbach_chain_leaf1_0053_k7q2 goldbach_block_0054_k7q2

private theorem goldbach_chain_leaf1_0055_k7q2 : GoldbachOn (1000002) (1101001102+20000018) :=
  goldbachOn_join (b := 1101001100) (by decide) goldbach_chain_leaf1_0054_k7q2 goldbach_block_0055_k7q2

private theorem goldbach_chain_leaf1_0056_k7q2 : GoldbachOn (1000002) (1121001122+20000018) :=
  goldbachOn_join (b := 1121001120) (by decide) goldbach_chain_leaf1_0055_k7q2 goldbach_block_0056_k7q2

private theorem goldbach_chain_leaf1_0057_k7q2 : GoldbachOn (1000002) (1141001142+20000018) :=
  goldbachOn_join (b := 1141001140) (by decide) goldbach_chain_leaf1_0056_k7q2 goldbach_block_0057_k7q2

private theorem goldbach_chain_leaf1_0058_k7q2 : GoldbachOn (1000002) (1161001162+20000018) :=
  goldbachOn_join (b := 1161001160) (by decide) goldbach_chain_leaf1_0057_k7q2 goldbach_block_0058_k7q2

private theorem goldbach_chain_leaf1_0059_k7q2 : GoldbachOn (1000002) (1181001182+20000018) :=
  goldbachOn_join (b := 1181001180) (by decide) goldbach_chain_leaf1_0058_k7q2 goldbach_block_0059_k7q2

private theorem goldbach_chain_leaf1_0060_k7q2 : GoldbachOn (1000002) (1201001202+20000018) :=
  goldbachOn_join (b := 1201001200) (by decide) goldbach_chain_leaf1_0059_k7q2 goldbach_block_0060_k7q2

private theorem goldbach_chain_leaf1_0061_k7q2 : GoldbachOn (1000002) (1221001222+20000018) :=
  goldbachOn_join (b := 1221001220) (by decide) goldbach_chain_leaf1_0060_k7q2 goldbach_block_0061_k7q2

private theorem goldbach_chain_leaf1_0062_k7q2 : GoldbachOn (1000002) (1241001242+20000018) :=
  goldbachOn_join (b := 1241001240) (by decide) goldbach_chain_leaf1_0061_k7q2 goldbach_block_0062_k7q2

private theorem goldbach_chain_leaf1_0063_k7q2 : GoldbachOn (1000002) (1261001262+20000018) :=
  goldbachOn_join (b := 1261001260) (by decide) goldbach_chain_leaf1_0062_k7q2 goldbach_block_0063_k7q2

private theorem goldbach_chain_leaf1_0064_k7q2 : GoldbachOn (1000002) (1281001282+20000018) :=
  goldbachOn_join (b := 1281001280) (by decide) goldbach_chain_leaf1_0063_k7q2 goldbach_block_0064_k7q2

private theorem goldbach_chain_leaf1_0065_k7q2 : GoldbachOn (1000002) (1301001302+20000018) :=
  goldbachOn_join (b := 1301001300) (by decide) goldbach_chain_leaf1_0064_k7q2 goldbach_block_0065_k7q2

private theorem goldbach_chain_leaf1_0066_k7q2 : GoldbachOn (1000002) (1321001322+20000018) :=
  goldbachOn_join (b := 1321001320) (by decide) goldbach_chain_leaf1_0065_k7q2 goldbach_block_0066_k7q2

private theorem goldbach_chain_leaf1_0067_k7q2 : GoldbachOn (1000002) (1341001342+20000018) :=
  goldbachOn_join (b := 1341001340) (by decide) goldbach_chain_leaf1_0066_k7q2 goldbach_block_0067_k7q2

private theorem goldbach_chain_leaf1_0068_k7q2 : GoldbachOn (1000002) (1361001362+20000018) :=
  goldbachOn_join (b := 1361001360) (by decide) goldbach_chain_leaf1_0067_k7q2 goldbach_block_0068_k7q2

private theorem goldbach_chain_leaf1_0069_k7q2 : GoldbachOn (1000002) (1381001382+20000018) :=
  goldbachOn_join (b := 1381001380) (by decide) goldbach_chain_leaf1_0068_k7q2 goldbach_block_0069_k7q2

private theorem goldbach_chain_leaf1_0070_k7q2 : GoldbachOn (1000002) (1401001402+20000018) :=
  goldbachOn_join (b := 1401001400) (by decide) goldbach_chain_leaf1_0069_k7q2 goldbach_block_0070_k7q2

private theorem goldbach_chain_leaf1_0071_k7q2 : GoldbachOn (1000002) (1421001422+20000018) :=
  goldbachOn_join (b := 1421001420) (by decide) goldbach_chain_leaf1_0070_k7q2 goldbach_block_0071_k7q2

private theorem goldbach_chain_leaf1_0072_k7q2 : GoldbachOn (1000002) (1441001442+20000018) :=
  goldbachOn_join (b := 1441001440) (by decide) goldbach_chain_leaf1_0071_k7q2 goldbach_block_0072_k7q2

private theorem goldbach_chain_leaf1_0073_k7q2 : GoldbachOn (1000002) (1461001462+20000018) :=
  goldbachOn_join (b := 1461001460) (by decide) goldbach_chain_leaf1_0072_k7q2 goldbach_block_0073_k7q2

private theorem goldbach_chain_leaf1_0074_k7q2 : GoldbachOn (1000002) (1481001482+20000018) :=
  goldbachOn_join (b := 1481001480) (by decide) goldbach_chain_leaf1_0073_k7q2 goldbach_block_0074_k7q2

private theorem goldbach_chain_leaf1_0075_k7q2 : GoldbachOn (1000002) (1501001502+20000018) :=
  goldbachOn_join (b := 1501001500) (by decide) goldbach_chain_leaf1_0074_k7q2 goldbach_block_0075_k7q2

private theorem goldbach_chain_leaf1_0076_k7q2 : GoldbachOn (1000002) (1521001522+20000018) :=
  goldbachOn_join (b := 1521001520) (by decide) goldbach_chain_leaf1_0075_k7q2 goldbach_block_0076_k7q2

private theorem goldbach_chain_leaf1_0077_k7q2 : GoldbachOn (1000002) (1541001542+20000018) :=
  goldbachOn_join (b := 1541001540) (by decide) goldbach_chain_leaf1_0076_k7q2 goldbach_block_0077_k7q2

private theorem goldbach_chain_leaf1_0078_k7q2 : GoldbachOn (1000002) (1561001562+20000018) :=
  goldbachOn_join (b := 1561001560) (by decide) goldbach_chain_leaf1_0077_k7q2 goldbach_block_0078_k7q2

private theorem goldbach_chain_leaf1_0079_k7q2 : GoldbachOn (1000002) (1581001582+20000018) :=
  goldbachOn_join (b := 1581001580) (by decide) goldbach_chain_leaf1_0078_k7q2 goldbach_block_0079_k7q2

private theorem goldbach_chain_leaf1_0080_k7q2 : GoldbachOn (1000002) (1601001602+20000018) :=
  goldbachOn_join (b := 1601001600) (by decide) goldbach_chain_leaf1_0079_k7q2 goldbach_block_0080_k7q2

private theorem goldbach_chain_leaf1_0081_k7q2 : GoldbachOn (1000002) (1621001622+20000018) :=
  goldbachOn_join (b := 1621001620) (by decide) goldbach_chain_leaf1_0080_k7q2 goldbach_block_0081_k7q2

private theorem goldbach_chain_leaf1_0082_k7q2 : GoldbachOn (1000002) (1641001642+20000018) :=
  goldbachOn_join (b := 1641001640) (by decide) goldbach_chain_leaf1_0081_k7q2 goldbach_block_0082_k7q2

private theorem goldbach_chain_leaf1_0083_k7q2 : GoldbachOn (1000002) (1661001662+20000018) :=
  goldbachOn_join (b := 1661001660) (by decide) goldbach_chain_leaf1_0082_k7q2 goldbach_block_0083_k7q2

private theorem goldbach_chain_leaf1_0084_k7q2 : GoldbachOn (1000002) (1681001682+20000018) :=
  goldbachOn_join (b := 1681001680) (by decide) goldbach_chain_leaf1_0083_k7q2 goldbach_block_0084_k7q2

private theorem goldbach_chain_leaf1_0085_k7q2 : GoldbachOn (1000002) (1701001702+20000018) :=
  goldbachOn_join (b := 1701001700) (by decide) goldbach_chain_leaf1_0084_k7q2 goldbach_block_0085_k7q2

private theorem goldbach_chain_leaf1_0086_k7q2 : GoldbachOn (1000002) (1721001722+20000018) :=
  goldbachOn_join (b := 1721001720) (by decide) goldbach_chain_leaf1_0085_k7q2 goldbach_block_0086_k7q2

private theorem goldbach_chain_leaf1_0087_k7q2 : GoldbachOn (1000002) (1741001742+20000018) :=
  goldbachOn_join (b := 1741001740) (by decide) goldbach_chain_leaf1_0086_k7q2 goldbach_block_0087_k7q2

private theorem goldbach_chain_leaf1_0088_k7q2 : GoldbachOn (1000002) (1761001762+20000018) :=
  goldbachOn_join (b := 1761001760) (by decide) goldbach_chain_leaf1_0087_k7q2 goldbach_block_0088_k7q2

private theorem goldbach_chain_leaf1_0089_k7q2 : GoldbachOn (1000002) (1781001782+20000018) :=
  goldbachOn_join (b := 1781001780) (by decide) goldbach_chain_leaf1_0088_k7q2 goldbach_block_0089_k7q2

private theorem goldbach_chain_leaf1_0090_k7q2 : GoldbachOn (1000002) (1801001802+20000018) :=
  goldbachOn_join (b := 1801001800) (by decide) goldbach_chain_leaf1_0089_k7q2 goldbach_block_0090_k7q2

private theorem goldbach_chain_leaf1_0091_k7q2 : GoldbachOn (1000002) (1821001822+20000018) :=
  goldbachOn_join (b := 1821001820) (by decide) goldbach_chain_leaf1_0090_k7q2 goldbach_block_0091_k7q2

private theorem goldbach_chain_leaf1_0092_k7q2 : GoldbachOn (1000002) (1841001842+20000018) :=
  goldbachOn_join (b := 1841001840) (by decide) goldbach_chain_leaf1_0091_k7q2 goldbach_block_0092_k7q2

private theorem goldbach_chain_leaf1_0093_k7q2 : GoldbachOn (1000002) (1861001862+20000018) :=
  goldbachOn_join (b := 1861001860) (by decide) goldbach_chain_leaf1_0092_k7q2 goldbach_block_0093_k7q2

private theorem goldbach_chain_leaf1_0094_k7q2 : GoldbachOn (1000002) (1881001882+20000018) :=
  goldbachOn_join (b := 1881001880) (by decide) goldbach_chain_leaf1_0093_k7q2 goldbach_block_0094_k7q2

private theorem goldbach_chain_leaf1_0095_k7q2 : GoldbachOn (1000002) (1901001902+20000018) :=
  goldbachOn_join (b := 1901001900) (by decide) goldbach_chain_leaf1_0094_k7q2 goldbach_block_0095_k7q2

private theorem goldbach_chain_leaf1_0096_k7q2 : GoldbachOn (1000002) (1921001922+20000018) :=
  goldbachOn_join (b := 1921001920) (by decide) goldbach_chain_leaf1_0095_k7q2 goldbach_block_0096_k7q2

private theorem goldbach_chain_leaf1_0097_k7q2 : GoldbachOn (1000002) (1941001942+20000018) :=
  goldbachOn_join (b := 1941001940) (by decide) goldbach_chain_leaf1_0096_k7q2 goldbach_block_0097_k7q2

private theorem goldbach_chain_leaf1_0098_k7q2 : GoldbachOn (1000002) (1961001962+20000018) :=
  goldbachOn_join (b := 1961001960) (by decide) goldbach_chain_leaf1_0097_k7q2 goldbach_block_0098_k7q2

private theorem goldbach_chain_leaf1_0099_k7q2 : GoldbachOn (1000002) (1981001982+20000018) :=
  goldbachOn_join (b := 1981001980) (by decide) goldbach_chain_leaf1_0098_k7q2 goldbach_block_0099_k7q2

private theorem goldbach_chain_leaf1_0100_k7q2 : GoldbachOn (1000002) (2001002002+20000018) :=
  goldbachOn_join (b := 2001002000) (by decide) goldbach_chain_leaf1_0099_k7q2 goldbach_block_0100_k7q2

private theorem goldbach_chain_leaf1_0101_k7q2 : GoldbachOn (1000002) (2021002022+20000018) :=
  goldbachOn_join (b := 2021002020) (by decide) goldbach_chain_leaf1_0100_k7q2 goldbach_block_0101_k7q2

private theorem goldbach_chain_leaf1_0102_k7q2 : GoldbachOn (1000002) (2041002042+20000018) :=
  goldbachOn_join (b := 2041002040) (by decide) goldbach_chain_leaf1_0101_k7q2 goldbach_block_0102_k7q2

private theorem goldbach_chain_leaf1_0103_k7q2 : GoldbachOn (1000002) (2061002062+20000018) :=
  goldbachOn_join (b := 2061002060) (by decide) goldbach_chain_leaf1_0102_k7q2 goldbach_block_0103_k7q2

private theorem goldbach_chain_leaf1_0104_k7q2 : GoldbachOn (1000002) (2081002082+20000018) :=
  goldbachOn_join (b := 2081002080) (by decide) goldbach_chain_leaf1_0103_k7q2 goldbach_block_0104_k7q2

private theorem goldbach_chain_leaf1_0105_k7q2 : GoldbachOn (1000002) (2101002102+20000018) :=
  goldbachOn_join (b := 2101002100) (by decide) goldbach_chain_leaf1_0104_k7q2 goldbach_block_0105_k7q2

private theorem goldbach_chain_leaf1_0106_k7q2 : GoldbachOn (1000002) (2121002122+20000018) :=
  goldbachOn_join (b := 2121002120) (by decide) goldbach_chain_leaf1_0105_k7q2 goldbach_block_0106_k7q2

private theorem goldbach_chain_leaf1_0107_k7q2 : GoldbachOn (1000002) (2141002142+20000018) :=
  goldbachOn_join (b := 2141002140) (by decide) goldbach_chain_leaf1_0106_k7q2 goldbach_block_0107_k7q2

private theorem goldbach_chain_leaf1_0108_k7q2 : GoldbachOn (1000002) (2161002162+20000018) :=
  goldbachOn_join (b := 2161002160) (by decide) goldbach_chain_leaf1_0107_k7q2 goldbach_block_0108_k7q2

private theorem goldbach_chain_leaf1_0109_k7q2 : GoldbachOn (1000002) (2181002182+20000018) :=
  goldbachOn_join (b := 2181002180) (by decide) goldbach_chain_leaf1_0108_k7q2 goldbach_block_0109_k7q2

private theorem goldbach_chain_leaf1_0110_k7q2 : GoldbachOn (1000002) (2201002202+20000018) :=
  goldbachOn_join (b := 2201002200) (by decide) goldbach_chain_leaf1_0109_k7q2 goldbach_block_0110_k7q2

private theorem goldbach_chain_leaf1_0111_k7q2 : GoldbachOn (1000002) (2221002222+20000018) :=
  goldbachOn_join (b := 2221002220) (by decide) goldbach_chain_leaf1_0110_k7q2 goldbach_block_0111_k7q2

private theorem goldbach_chain_leaf1_0112_k7q2 : GoldbachOn (1000002) (2241002242+20000018) :=
  goldbachOn_join (b := 2241002240) (by decide) goldbach_chain_leaf1_0111_k7q2 goldbach_block_0112_k7q2

private theorem goldbach_chain_leaf1_0113_k7q2 : GoldbachOn (1000002) (2261002262+20000018) :=
  goldbachOn_join (b := 2261002260) (by decide) goldbach_chain_leaf1_0112_k7q2 goldbach_block_0113_k7q2

private theorem goldbach_chain_leaf1_0114_k7q2 : GoldbachOn (1000002) (2281002282+20000018) :=
  goldbachOn_join (b := 2281002280) (by decide) goldbach_chain_leaf1_0113_k7q2 goldbach_block_0114_k7q2

private theorem goldbach_chain_leaf1_0115_k7q2 : GoldbachOn (1000002) (2301002302+20000018) :=
  goldbachOn_join (b := 2301002300) (by decide) goldbach_chain_leaf1_0114_k7q2 goldbach_block_0115_k7q2

private theorem goldbach_chain_leaf1_0116_k7q2 : GoldbachOn (1000002) (2321002322+20000018) :=
  goldbachOn_join (b := 2321002320) (by decide) goldbach_chain_leaf1_0115_k7q2 goldbach_block_0116_k7q2

private theorem goldbach_chain_leaf1_0117_k7q2 : GoldbachOn (1000002) (2341002342+20000018) :=
  goldbachOn_join (b := 2341002340) (by decide) goldbach_chain_leaf1_0116_k7q2 goldbach_block_0117_k7q2

private theorem goldbach_chain_leaf1_0118_k7q2 : GoldbachOn (1000002) (2361002362+20000018) :=
  goldbachOn_join (b := 2361002360) (by decide) goldbach_chain_leaf1_0117_k7q2 goldbach_block_0118_k7q2

private theorem goldbach_chain_leaf1_0119_k7q2 : GoldbachOn (1000002) (2381002382+20000018) :=
  goldbachOn_join (b := 2381002380) (by decide) goldbach_chain_leaf1_0118_k7q2 goldbach_block_0119_k7q2

private theorem goldbach_chain_leaf1_0120_k7q2 : GoldbachOn (1000002) (2401002402+20000018) :=
  goldbachOn_join (b := 2401002400) (by decide) goldbach_chain_leaf1_0119_k7q2 goldbach_block_0120_k7q2

private theorem goldbach_chain_leaf1_0121_k7q2 : GoldbachOn (1000002) (2421002422+20000018) :=
  goldbachOn_join (b := 2421002420) (by decide) goldbach_chain_leaf1_0120_k7q2 goldbach_block_0121_k7q2

private theorem goldbach_chain_leaf1_0122_k7q2 : GoldbachOn (1000002) (2441002442+20000018) :=
  goldbachOn_join (b := 2441002440) (by decide) goldbach_chain_leaf1_0121_k7q2 goldbach_block_0122_k7q2

private theorem goldbach_chain_leaf1_0123_k7q2 : GoldbachOn (1000002) (2461002462+20000018) :=
  goldbachOn_join (b := 2461002460) (by decide) goldbach_chain_leaf1_0122_k7q2 goldbach_block_0123_k7q2

private theorem goldbach_chain_leaf1_0124_k7q2 : GoldbachOn (1000002) (2481002482+20000018) :=
  goldbachOn_join (b := 2481002480) (by decide) goldbach_chain_leaf1_0123_k7q2 goldbach_block_0124_k7q2

private theorem goldbach_chain_leaf1_0125_k7q2 : GoldbachOn (1000002) (2501002502+20000018) :=
  goldbachOn_join (b := 2501002500) (by decide) goldbach_chain_leaf1_0124_k7q2 goldbach_block_0125_k7q2

private theorem goldbach_chain_leaf1_0126_k7q2 : GoldbachOn (1000002) (2521002522+20000018) :=
  goldbachOn_join (b := 2521002520) (by decide) goldbach_chain_leaf1_0125_k7q2 goldbach_block_0126_k7q2

private theorem goldbach_chain_leaf1_0127_k7q2 : GoldbachOn (1000002) (2541002542+20000018) :=
  goldbachOn_join (b := 2541002540) (by decide) goldbach_chain_leaf1_0126_k7q2 goldbach_block_0127_k7q2

private theorem goldbach_chain_leaf1_0128_k7q2 : GoldbachOn (1000002) (2561002562+20000018) :=
  goldbachOn_join (b := 2561002560) (by decide) goldbach_chain_leaf1_0127_k7q2 goldbach_block_0128_k7q2

private theorem goldbach_chain_leaf1_0129_k7q2 : GoldbachOn (1000002) (2581002582+20000018) :=
  goldbachOn_join (b := 2581002580) (by decide) goldbach_chain_leaf1_0128_k7q2 goldbach_block_0129_k7q2

private theorem goldbach_chain_leaf1_0130_k7q2 : GoldbachOn (1000002) (2601002602+20000018) :=
  goldbachOn_join (b := 2601002600) (by decide) goldbach_chain_leaf1_0129_k7q2 goldbach_block_0130_k7q2

private theorem goldbach_chain_leaf1_0131_k7q2 : GoldbachOn (1000002) (2621002622+20000018) :=
  goldbachOn_join (b := 2621002620) (by decide) goldbach_chain_leaf1_0130_k7q2 goldbach_block_0131_k7q2

private theorem goldbach_chain_leaf1_0132_k7q2 : GoldbachOn (1000002) (2641002642+20000018) :=
  goldbachOn_join (b := 2641002640) (by decide) goldbach_chain_leaf1_0131_k7q2 goldbach_block_0132_k7q2

private theorem goldbach_chain_leaf1_0133_k7q2 : GoldbachOn (1000002) (2661002662+20000018) :=
  goldbachOn_join (b := 2661002660) (by decide) goldbach_chain_leaf1_0132_k7q2 goldbach_block_0133_k7q2

private theorem goldbach_chain_leaf1_0134_k7q2 : GoldbachOn (1000002) (2681002682+20000018) :=
  goldbachOn_join (b := 2681002680) (by decide) goldbach_chain_leaf1_0133_k7q2 goldbach_block_0134_k7q2

private theorem goldbach_chain_leaf1_0135_k7q2 : GoldbachOn (1000002) (2701002702+20000018) :=
  goldbachOn_join (b := 2701002700) (by decide) goldbach_chain_leaf1_0134_k7q2 goldbach_block_0135_k7q2

private theorem goldbach_chain_leaf1_0136_k7q2 : GoldbachOn (1000002) (2721002722+20000018) :=
  goldbachOn_join (b := 2721002720) (by decide) goldbach_chain_leaf1_0135_k7q2 goldbach_block_0136_k7q2

private theorem goldbach_chain_leaf1_0137_k7q2 : GoldbachOn (1000002) (2741002742+20000018) :=
  goldbachOn_join (b := 2741002740) (by decide) goldbach_chain_leaf1_0136_k7q2 goldbach_block_0137_k7q2

private theorem goldbach_chain_leaf1_0138_k7q2 : GoldbachOn (1000002) (2761002762+20000018) :=
  goldbachOn_join (b := 2761002760) (by decide) goldbach_chain_leaf1_0137_k7q2 goldbach_block_0138_k7q2

private theorem goldbach_chain_leaf1_0139_k7q2 : GoldbachOn (1000002) (2781002782+20000018) :=
  goldbachOn_join (b := 2781002780) (by decide) goldbach_chain_leaf1_0138_k7q2 goldbach_block_0139_k7q2

private theorem goldbach_chain_leaf1_0140_k7q2 : GoldbachOn (1000002) (2801002802+20000018) :=
  goldbachOn_join (b := 2801002800) (by decide) goldbach_chain_leaf1_0139_k7q2 goldbach_block_0140_k7q2

private theorem goldbach_chain_leaf1_0141_k7q2 : GoldbachOn (1000002) (2821002822+20000018) :=
  goldbachOn_join (b := 2821002820) (by decide) goldbach_chain_leaf1_0140_k7q2 goldbach_block_0141_k7q2

private theorem goldbach_chain_leaf1_0142_k7q2 : GoldbachOn (1000002) (2841002842+20000018) :=
  goldbachOn_join (b := 2841002840) (by decide) goldbach_chain_leaf1_0141_k7q2 goldbach_block_0142_k7q2

private theorem goldbach_chain_leaf1_0143_k7q2 : GoldbachOn (1000002) (2861002862+20000018) :=
  goldbachOn_join (b := 2861002860) (by decide) goldbach_chain_leaf1_0142_k7q2 goldbach_block_0143_k7q2

private theorem goldbach_chain_leaf1_0144_k7q2 : GoldbachOn (1000002) (2881002882+20000018) :=
  goldbachOn_join (b := 2881002880) (by decide) goldbach_chain_leaf1_0143_k7q2 goldbach_block_0144_k7q2

private theorem goldbach_chain_leaf1_0145_k7q2 : GoldbachOn (1000002) (2901002902+20000018) :=
  goldbachOn_join (b := 2901002900) (by decide) goldbach_chain_leaf1_0144_k7q2 goldbach_block_0145_k7q2

private theorem goldbach_chain_leaf1_0146_k7q2 : GoldbachOn (1000002) (2921002922+20000018) :=
  goldbachOn_join (b := 2921002920) (by decide) goldbach_chain_leaf1_0145_k7q2 goldbach_block_0146_k7q2

private theorem goldbach_chain_leaf1_0147_k7q2 : GoldbachOn (1000002) (2941002942+20000018) :=
  goldbachOn_join (b := 2941002940) (by decide) goldbach_chain_leaf1_0146_k7q2 goldbach_block_0147_k7q2

private theorem goldbach_chain_leaf1_0148_k7q2 : GoldbachOn (1000002) (2961002962+20000018) :=
  goldbachOn_join (b := 2961002960) (by decide) goldbach_chain_leaf1_0147_k7q2 goldbach_block_0148_k7q2

private theorem goldbach_chain_leaf1_0149_k7q2 : GoldbachOn (1000002) (2981002982+20000018) :=
  goldbachOn_join (b := 2981002980) (by decide) goldbach_chain_leaf1_0148_k7q2 goldbach_block_0149_k7q2

private theorem goldbach_chain_leaf1_0150_k7q2 : GoldbachOn (1000002) (3001003002+20000018) :=
  goldbachOn_join (b := 3001003000) (by decide) goldbach_chain_leaf1_0149_k7q2 goldbach_block_0150_k7q2

private theorem goldbach_chain_leaf1_0151_k7q2 : GoldbachOn (1000002) (3021003022+20000018) :=
  goldbachOn_join (b := 3021003020) (by decide) goldbach_chain_leaf1_0150_k7q2 goldbach_block_0151_k7q2

private theorem goldbach_chain_leaf1_0152_k7q2 : GoldbachOn (1000002) (3041003042+20000018) :=
  goldbachOn_join (b := 3041003040) (by decide) goldbach_chain_leaf1_0151_k7q2 goldbach_block_0152_k7q2

private theorem goldbach_chain_leaf1_0153_k7q2 : GoldbachOn (1000002) (3061003062+20000018) :=
  goldbachOn_join (b := 3061003060) (by decide) goldbach_chain_leaf1_0152_k7q2 goldbach_block_0153_k7q2

private theorem goldbach_chain_leaf1_0154_k7q2 : GoldbachOn (1000002) (3081003082+20000018) :=
  goldbachOn_join (b := 3081003080) (by decide) goldbach_chain_leaf1_0153_k7q2 goldbach_block_0154_k7q2

private theorem goldbach_chain_leaf1_0155_k7q2 : GoldbachOn (1000002) (3101003102+20000018) :=
  goldbachOn_join (b := 3101003100) (by decide) goldbach_chain_leaf1_0154_k7q2 goldbach_block_0155_k7q2

private theorem goldbach_chain_leaf1_0156_k7q2 : GoldbachOn (1000002) (3121003122+20000018) :=
  goldbachOn_join (b := 3121003120) (by decide) goldbach_chain_leaf1_0155_k7q2 goldbach_block_0156_k7q2

private theorem goldbach_chain_leaf1_0157_k7q2 : GoldbachOn (1000002) (3141003142+20000018) :=
  goldbachOn_join (b := 3141003140) (by decide) goldbach_chain_leaf1_0156_k7q2 goldbach_block_0157_k7q2

private theorem goldbach_chain_leaf1_0158_k7q2 : GoldbachOn (1000002) (3161003162+20000018) :=
  goldbachOn_join (b := 3161003160) (by decide) goldbach_chain_leaf1_0157_k7q2 goldbach_block_0158_k7q2

private theorem goldbach_chain_leaf1_0159_k7q2 : GoldbachOn (1000002) (3181003182+20000018) :=
  goldbachOn_join (b := 3181003180) (by decide) goldbach_chain_leaf1_0158_k7q2 goldbach_block_0159_k7q2

private theorem goldbach_chain_leaf1_0160_k7q2 : GoldbachOn (1000002) (3201003202+20000018) :=
  goldbachOn_join (b := 3201003200) (by decide) goldbach_chain_leaf1_0159_k7q2 goldbach_block_0160_k7q2

private theorem goldbach_chain_leaf1_0161_k7q2 : GoldbachOn (1000002) (3221003222+20000018) :=
  goldbachOn_join (b := 3221003220) (by decide) goldbach_chain_leaf1_0160_k7q2 goldbach_block_0161_k7q2

private theorem goldbach_chain_leaf1_0162_k7q2 : GoldbachOn (1000002) (3241003242+20000018) :=
  goldbachOn_join (b := 3241003240) (by decide) goldbach_chain_leaf1_0161_k7q2 goldbach_block_0162_k7q2

private theorem goldbach_chain_leaf1_0163_k7q2 : GoldbachOn (1000002) (3261003262+20000018) :=
  goldbachOn_join (b := 3261003260) (by decide) goldbach_chain_leaf1_0162_k7q2 goldbach_block_0163_k7q2

private theorem goldbach_chain_leaf1_0164_k7q2 : GoldbachOn (1000002) (3281003282+20000018) :=
  goldbachOn_join (b := 3281003280) (by decide) goldbach_chain_leaf1_0163_k7q2 goldbach_block_0164_k7q2

private theorem goldbach_chain_leaf1_0165_k7q2 : GoldbachOn (1000002) (3301003302+20000018) :=
  goldbachOn_join (b := 3301003300) (by decide) goldbach_chain_leaf1_0164_k7q2 goldbach_block_0165_k7q2

private theorem goldbach_chain_leaf1_0166_k7q2 : GoldbachOn (1000002) (3321003322+20000018) :=
  goldbachOn_join (b := 3321003320) (by decide) goldbach_chain_leaf1_0165_k7q2 goldbach_block_0166_k7q2

private theorem goldbach_chain_leaf1_0167_k7q2 : GoldbachOn (1000002) (3341003342+20000018) :=
  goldbachOn_join (b := 3341003340) (by decide) goldbach_chain_leaf1_0166_k7q2 goldbach_block_0167_k7q2

private theorem goldbach_chain_leaf1_0168_k7q2 : GoldbachOn (1000002) (3361003362+20000018) :=
  goldbachOn_join (b := 3361003360) (by decide) goldbach_chain_leaf1_0167_k7q2 goldbach_block_0168_k7q2

private theorem goldbach_chain_leaf1_0169_k7q2 : GoldbachOn (1000002) (3381003382+20000018) :=
  goldbachOn_join (b := 3381003380) (by decide) goldbach_chain_leaf1_0168_k7q2 goldbach_block_0169_k7q2

private theorem goldbach_chain_leaf1_0170_k7q2 : GoldbachOn (1000002) (3401003402+20000018) :=
  goldbachOn_join (b := 3401003400) (by decide) goldbach_chain_leaf1_0169_k7q2 goldbach_block_0170_k7q2

private theorem goldbach_chain_leaf1_0171_k7q2 : GoldbachOn (1000002) (3421003422+20000018) :=
  goldbachOn_join (b := 3421003420) (by decide) goldbach_chain_leaf1_0170_k7q2 goldbach_block_0171_k7q2

private theorem goldbach_chain_leaf1_0172_k7q2 : GoldbachOn (1000002) (3441003442+20000018) :=
  goldbachOn_join (b := 3441003440) (by decide) goldbach_chain_leaf1_0171_k7q2 goldbach_block_0172_k7q2

private theorem goldbach_chain_leaf1_0173_k7q2 : GoldbachOn (1000002) (3461003462+20000018) :=
  goldbachOn_join (b := 3461003460) (by decide) goldbach_chain_leaf1_0172_k7q2 goldbach_block_0173_k7q2

private theorem goldbach_chain_leaf1_0174_k7q2 : GoldbachOn (1000002) (3481003482+20000018) :=
  goldbachOn_join (b := 3481003480) (by decide) goldbach_chain_leaf1_0173_k7q2 goldbach_block_0174_k7q2

private theorem goldbach_chain_leaf1_0175_k7q2 : GoldbachOn (1000002) (3501003502+20000018) :=
  goldbachOn_join (b := 3501003500) (by decide) goldbach_chain_leaf1_0174_k7q2 goldbach_block_0175_k7q2

private theorem goldbach_chain_leaf1_0176_k7q2 : GoldbachOn (1000002) (3521003522+20000018) :=
  goldbachOn_join (b := 3521003520) (by decide) goldbach_chain_leaf1_0175_k7q2 goldbach_block_0176_k7q2

private theorem goldbach_chain_leaf1_0177_k7q2 : GoldbachOn (1000002) (3541003542+20000018) :=
  goldbachOn_join (b := 3541003540) (by decide) goldbach_chain_leaf1_0176_k7q2 goldbach_block_0177_k7q2

private theorem goldbach_chain_leaf1_0178_k7q2 : GoldbachOn (1000002) (3561003562+20000018) :=
  goldbachOn_join (b := 3561003560) (by decide) goldbach_chain_leaf1_0177_k7q2 goldbach_block_0178_k7q2

private theorem goldbach_chain_leaf1_0179_k7q2 : GoldbachOn (1000002) (3581003582+20000018) :=
  goldbachOn_join (b := 3581003580) (by decide) goldbach_chain_leaf1_0178_k7q2 goldbach_block_0179_k7q2

private theorem goldbach_chain_leaf1_0180_k7q2 : GoldbachOn (1000002) (3601003602+20000018) :=
  goldbachOn_join (b := 3601003600) (by decide) goldbach_chain_leaf1_0179_k7q2 goldbach_block_0180_k7q2

private theorem goldbach_chain_leaf1_0181_k7q2 : GoldbachOn (1000002) (3621003622+20000018) :=
  goldbachOn_join (b := 3621003620) (by decide) goldbach_chain_leaf1_0180_k7q2 goldbach_block_0181_k7q2

private theorem goldbach_chain_leaf1_0182_k7q2 : GoldbachOn (1000002) (3641003642+20000018) :=
  goldbachOn_join (b := 3641003640) (by decide) goldbach_chain_leaf1_0181_k7q2 goldbach_block_0182_k7q2

private theorem goldbach_chain_leaf1_0183_k7q2 : GoldbachOn (1000002) (3661003662+20000018) :=
  goldbachOn_join (b := 3661003660) (by decide) goldbach_chain_leaf1_0182_k7q2 goldbach_block_0183_k7q2

private theorem goldbach_chain_leaf1_0184_k7q2 : GoldbachOn (1000002) (3681003682+20000018) :=
  goldbachOn_join (b := 3681003680) (by decide) goldbach_chain_leaf1_0183_k7q2 goldbach_block_0184_k7q2

private theorem goldbach_chain_leaf1_0185_k7q2 : GoldbachOn (1000002) (3701003702+20000018) :=
  goldbachOn_join (b := 3701003700) (by decide) goldbach_chain_leaf1_0184_k7q2 goldbach_block_0185_k7q2

private theorem goldbach_chain_leaf1_0186_k7q2 : GoldbachOn (1000002) (3721003722+20000018) :=
  goldbachOn_join (b := 3721003720) (by decide) goldbach_chain_leaf1_0185_k7q2 goldbach_block_0186_k7q2

private theorem goldbach_chain_leaf1_0187_k7q2 : GoldbachOn (1000002) (3741003742+20000018) :=
  goldbachOn_join (b := 3741003740) (by decide) goldbach_chain_leaf1_0186_k7q2 goldbach_block_0187_k7q2

private theorem goldbach_chain_leaf1_0188_k7q2 : GoldbachOn (1000002) (3761003762+20000018) :=
  goldbachOn_join (b := 3761003760) (by decide) goldbach_chain_leaf1_0187_k7q2 goldbach_block_0188_k7q2

private theorem goldbach_chain_leaf1_0189_k7q2 : GoldbachOn (1000002) (3781003782+20000018) :=
  goldbachOn_join (b := 3781003780) (by decide) goldbach_chain_leaf1_0188_k7q2 goldbach_block_0189_k7q2

private theorem goldbach_chain_leaf1_0190_k7q2 : GoldbachOn (1000002) (3801003802+20000018) :=
  goldbachOn_join (b := 3801003800) (by decide) goldbach_chain_leaf1_0189_k7q2 goldbach_block_0190_k7q2

private theorem goldbach_chain_leaf1_0191_k7q2 : GoldbachOn (1000002) (3821003822+20000018) :=
  goldbachOn_join (b := 3821003820) (by decide) goldbach_chain_leaf1_0190_k7q2 goldbach_block_0191_k7q2

private theorem goldbach_chain_leaf1_0192_k7q2 : GoldbachOn (1000002) (3841003842+20000018) :=
  goldbachOn_join (b := 3841003840) (by decide) goldbach_chain_leaf1_0191_k7q2 goldbach_block_0192_k7q2

private theorem goldbach_chain_leaf1_0193_k7q2 : GoldbachOn (1000002) (3861003862+20000018) :=
  goldbachOn_join (b := 3861003860) (by decide) goldbach_chain_leaf1_0192_k7q2 goldbach_block_0193_k7q2

private theorem goldbach_chain_leaf1_0194_k7q2 : GoldbachOn (1000002) (3881003882+20000018) :=
  goldbachOn_join (b := 3881003880) (by decide) goldbach_chain_leaf1_0193_k7q2 goldbach_block_0194_k7q2

private theorem goldbach_chain_leaf1_0195_k7q2 : GoldbachOn (1000002) (3901003902+20000018) :=
  goldbachOn_join (b := 3901003900) (by decide) goldbach_chain_leaf1_0194_k7q2 goldbach_block_0195_k7q2

private theorem goldbach_chain_leaf1_0196_k7q2 : GoldbachOn (1000002) (3921003922+20000018) :=
  goldbachOn_join (b := 3921003920) (by decide) goldbach_chain_leaf1_0195_k7q2 goldbach_block_0196_k7q2

private theorem goldbach_chain_leaf1_0197_k7q2 : GoldbachOn (1000002) (3941003942+20000018) :=
  goldbachOn_join (b := 3941003940) (by decide) goldbach_chain_leaf1_0196_k7q2 goldbach_block_0197_k7q2

private theorem goldbach_chain_leaf1_0198_k7q2 : GoldbachOn (1000002) (3961003962+20000018) :=
  goldbachOn_join (b := 3961003960) (by decide) goldbach_chain_leaf1_0197_k7q2 goldbach_block_0198_k7q2

private theorem goldbach_chain_leaf1_0199_k7q2 : GoldbachOn (1000002) (3981003982+20000018) :=
  goldbachOn_join (b := 3981003980) (by decide) goldbach_chain_leaf1_0198_k7q2 goldbach_block_0199_k7q2

private theorem goldbach_chain_leaf1_0200_k7q2 : GoldbachOn (1000002) (4001004002+20000018) :=
  goldbachOn_join (b := 4001004000) (by decide) goldbach_chain_leaf1_0199_k7q2 goldbach_block_0200_k7q2

private theorem goldbach_chain_leaf1_0201_k7q2 : GoldbachOn (1000002) (4021004022+20000018) :=
  goldbachOn_join (b := 4021004020) (by decide) goldbach_chain_leaf1_0200_k7q2 goldbach_block_0201_k7q2

private theorem goldbach_chain_leaf1_0202_k7q2 : GoldbachOn (1000002) (4041004042+20000018) :=
  goldbachOn_join (b := 4041004040) (by decide) goldbach_chain_leaf1_0201_k7q2 goldbach_block_0202_k7q2

private theorem goldbach_chain_leaf1_0203_k7q2 : GoldbachOn (1000002) (4061004062+20000018) :=
  goldbachOn_join (b := 4061004060) (by decide) goldbach_chain_leaf1_0202_k7q2 goldbach_block_0203_k7q2

private theorem goldbach_chain_leaf1_0204_k7q2 : GoldbachOn (1000002) (4081004082+20000018) :=
  goldbachOn_join (b := 4081004080) (by decide) goldbach_chain_leaf1_0203_k7q2 goldbach_block_0204_k7q2

private theorem goldbach_chain_leaf1_0205_k7q2 : GoldbachOn (1000002) (4101004102+20000018) :=
  goldbachOn_join (b := 4101004100) (by decide) goldbach_chain_leaf1_0204_k7q2 goldbach_block_0205_k7q2

private theorem goldbach_chain_leaf1_0206_k7q2 : GoldbachOn (1000002) (4121004122+20000018) :=
  goldbachOn_join (b := 4121004120) (by decide) goldbach_chain_leaf1_0205_k7q2 goldbach_block_0206_k7q2

private theorem goldbach_chain_leaf1_0207_k7q2 : GoldbachOn (1000002) (4141004142+20000018) :=
  goldbachOn_join (b := 4141004140) (by decide) goldbach_chain_leaf1_0206_k7q2 goldbach_block_0207_k7q2

private theorem goldbach_chain_leaf1_0208_k7q2 : GoldbachOn (1000002) (4161004162+20000018) :=
  goldbachOn_join (b := 4161004160) (by decide) goldbach_chain_leaf1_0207_k7q2 goldbach_block_0208_k7q2

private theorem goldbach_chain_leaf1_0209_k7q2 : GoldbachOn (1000002) (4181004182+20000018) :=
  goldbachOn_join (b := 4181004180) (by decide) goldbach_chain_leaf1_0208_k7q2 goldbach_block_0209_k7q2

private theorem goldbach_chain_leaf1_0210_k7q2 : GoldbachOn (1000002) (4201004202+20000018) :=
  goldbachOn_join (b := 4201004200) (by decide) goldbach_chain_leaf1_0209_k7q2 goldbach_block_0210_k7q2

private theorem goldbach_chain_leaf1_0211_k7q2 : GoldbachOn (1000002) (4221004222+20000018) :=
  goldbachOn_join (b := 4221004220) (by decide) goldbach_chain_leaf1_0210_k7q2 goldbach_block_0211_k7q2

private theorem goldbach_chain_leaf1_0212_k7q2 : GoldbachOn (1000002) (4241004242+20000018) :=
  goldbachOn_join (b := 4241004240) (by decide) goldbach_chain_leaf1_0211_k7q2 goldbach_block_0212_k7q2

private theorem goldbach_chain_leaf1_0213_k7q2 : GoldbachOn (1000002) (4261004262+20000018) :=
  goldbachOn_join (b := 4261004260) (by decide) goldbach_chain_leaf1_0212_k7q2 goldbach_block_0213_k7q2

private theorem goldbach_chain_leaf1_0214_k7q2 : GoldbachOn (1000002) (4281004282+20000018) :=
  goldbachOn_join (b := 4281004280) (by decide) goldbach_chain_leaf1_0213_k7q2 goldbach_block_0214_k7q2

private theorem goldbach_chain_leaf1_0215_k7q2 : GoldbachOn (1000002) (4301004302+20000018) :=
  goldbachOn_join (b := 4301004300) (by decide) goldbach_chain_leaf1_0214_k7q2 goldbach_block_0215_k7q2

private theorem goldbach_chain_leaf1_0216_k7q2 : GoldbachOn (1000002) (4321004322+20000018) :=
  goldbachOn_join (b := 4321004320) (by decide) goldbach_chain_leaf1_0215_k7q2 goldbach_block_0216_k7q2

private theorem goldbach_chain_leaf1_0217_k7q2 : GoldbachOn (1000002) (4341004342+20000018) :=
  goldbachOn_join (b := 4341004340) (by decide) goldbach_chain_leaf1_0216_k7q2 goldbach_block_0217_k7q2

private theorem goldbach_chain_leaf1_0218_k7q2 : GoldbachOn (1000002) (4361004362+20000018) :=
  goldbachOn_join (b := 4361004360) (by decide) goldbach_chain_leaf1_0217_k7q2 goldbach_block_0218_k7q2

private theorem goldbach_chain_leaf1_0219_k7q2 : GoldbachOn (1000002) (4381004382+20000018) :=
  goldbachOn_join (b := 4381004380) (by decide) goldbach_chain_leaf1_0218_k7q2 goldbach_block_0219_k7q2

private theorem goldbach_chain_leaf1_0220_k7q2 : GoldbachOn (1000002) (4401004402+20000018) :=
  goldbachOn_join (b := 4401004400) (by decide) goldbach_chain_leaf1_0219_k7q2 goldbach_block_0220_k7q2

private theorem goldbach_chain_leaf1_0221_k7q2 : GoldbachOn (1000002) (4421004422+20000018) :=
  goldbachOn_join (b := 4421004420) (by decide) goldbach_chain_leaf1_0220_k7q2 goldbach_block_0221_k7q2

private theorem goldbach_chain_leaf1_0222_k7q2 : GoldbachOn (1000002) (4441004442+20000018) :=
  goldbachOn_join (b := 4441004440) (by decide) goldbach_chain_leaf1_0221_k7q2 goldbach_block_0222_k7q2

private theorem goldbach_chain_leaf1_0223_k7q2 : GoldbachOn (1000002) (4461004462+20000018) :=
  goldbachOn_join (b := 4461004460) (by decide) goldbach_chain_leaf1_0222_k7q2 goldbach_block_0223_k7q2

private theorem goldbach_chain_leaf1_0224_k7q2 : GoldbachOn (1000002) (4481004482+20000018) :=
  goldbachOn_join (b := 4481004480) (by decide) goldbach_chain_leaf1_0223_k7q2 goldbach_block_0224_k7q2

private theorem goldbach_chain_leaf1_0225_k7q2 : GoldbachOn (1000002) (4501004502+20000018) :=
  goldbachOn_join (b := 4501004500) (by decide) goldbach_chain_leaf1_0224_k7q2 goldbach_block_0225_k7q2

private theorem goldbach_chain_leaf1_0226_k7q2 : GoldbachOn (1000002) (4521004522+20000018) :=
  goldbachOn_join (b := 4521004520) (by decide) goldbach_chain_leaf1_0225_k7q2 goldbach_block_0226_k7q2

private theorem goldbach_chain_leaf1_0227_k7q2 : GoldbachOn (1000002) (4541004542+20000018) :=
  goldbachOn_join (b := 4541004540) (by decide) goldbach_chain_leaf1_0226_k7q2 goldbach_block_0227_k7q2

private theorem goldbach_chain_leaf1_0228_k7q2 : GoldbachOn (1000002) (4561004562+20000018) :=
  goldbachOn_join (b := 4561004560) (by decide) goldbach_chain_leaf1_0227_k7q2 goldbach_block_0228_k7q2

private theorem goldbach_chain_leaf1_0229_k7q2 : GoldbachOn (1000002) (4581004582+20000018) :=
  goldbachOn_join (b := 4581004580) (by decide) goldbach_chain_leaf1_0228_k7q2 goldbach_block_0229_k7q2

private theorem goldbach_chain_leaf1_0230_k7q2 : GoldbachOn (1000002) (4601004602+20000018) :=
  goldbachOn_join (b := 4601004600) (by decide) goldbach_chain_leaf1_0229_k7q2 goldbach_block_0230_k7q2

private theorem goldbach_chain_leaf1_0231_k7q2 : GoldbachOn (1000002) (4621004622+20000018) :=
  goldbachOn_join (b := 4621004620) (by decide) goldbach_chain_leaf1_0230_k7q2 goldbach_block_0231_k7q2

private theorem goldbach_chain_leaf1_0232_k7q2 : GoldbachOn (1000002) (4641004642+20000018) :=
  goldbachOn_join (b := 4641004640) (by decide) goldbach_chain_leaf1_0231_k7q2 goldbach_block_0232_k7q2

private theorem goldbach_chain_leaf1_0233_k7q2 : GoldbachOn (1000002) (4661004662+20000018) :=
  goldbachOn_join (b := 4661004660) (by decide) goldbach_chain_leaf1_0232_k7q2 goldbach_block_0233_k7q2

private theorem goldbach_chain_leaf1_0234_k7q2 : GoldbachOn (1000002) (4681004682+20000018) :=
  goldbachOn_join (b := 4681004680) (by decide) goldbach_chain_leaf1_0233_k7q2 goldbach_block_0234_k7q2

private theorem goldbach_chain_leaf1_0235_k7q2 : GoldbachOn (1000002) (4701004702+20000018) :=
  goldbachOn_join (b := 4701004700) (by decide) goldbach_chain_leaf1_0234_k7q2 goldbach_block_0235_k7q2

private theorem goldbach_chain_leaf1_0236_k7q2 : GoldbachOn (1000002) (4721004722+20000018) :=
  goldbachOn_join (b := 4721004720) (by decide) goldbach_chain_leaf1_0235_k7q2 goldbach_block_0236_k7q2

private theorem goldbach_chain_leaf1_0237_k7q2 : GoldbachOn (1000002) (4741004742+20000018) :=
  goldbachOn_join (b := 4741004740) (by decide) goldbach_chain_leaf1_0236_k7q2 goldbach_block_0237_k7q2

private theorem goldbach_chain_leaf1_0238_k7q2 : GoldbachOn (1000002) (4761004762+20000018) :=
  goldbachOn_join (b := 4761004760) (by decide) goldbach_chain_leaf1_0237_k7q2 goldbach_block_0238_k7q2

private theorem goldbach_chain_leaf1_0239_k7q2 : GoldbachOn (1000002) (4781004782+20000018) :=
  goldbachOn_join (b := 4781004780) (by decide) goldbach_chain_leaf1_0238_k7q2 goldbach_block_0239_k7q2

private theorem goldbach_chain_leaf1_0240_k7q2 : GoldbachOn (1000002) (4801004802+20000018) :=
  goldbachOn_join (b := 4801004800) (by decide) goldbach_chain_leaf1_0239_k7q2 goldbach_block_0240_k7q2

private theorem goldbach_chain_leaf1_0241_k7q2 : GoldbachOn (1000002) (4821004822+20000018) :=
  goldbachOn_join (b := 4821004820) (by decide) goldbach_chain_leaf1_0240_k7q2 goldbach_block_0241_k7q2

private theorem goldbach_chain_leaf1_0242_k7q2 : GoldbachOn (1000002) (4841004842+20000018) :=
  goldbachOn_join (b := 4841004840) (by decide) goldbach_chain_leaf1_0241_k7q2 goldbach_block_0242_k7q2

private theorem goldbach_chain_leaf1_0243_k7q2 : GoldbachOn (1000002) (4861004862+20000018) :=
  goldbachOn_join (b := 4861004860) (by decide) goldbach_chain_leaf1_0242_k7q2 goldbach_block_0243_k7q2

private theorem goldbach_chain_leaf1_0244_k7q2 : GoldbachOn (1000002) (4881004882+20000018) :=
  goldbachOn_join (b := 4881004880) (by decide) goldbach_chain_leaf1_0243_k7q2 goldbach_block_0244_k7q2

private theorem goldbach_chain_leaf1_0245_k7q2 : GoldbachOn (1000002) (4901004902+20000018) :=
  goldbachOn_join (b := 4901004900) (by decide) goldbach_chain_leaf1_0244_k7q2 goldbach_block_0245_k7q2

private theorem goldbach_chain_leaf1_0246_k7q2 : GoldbachOn (1000002) (4921004922+20000018) :=
  goldbachOn_join (b := 4921004920) (by decide) goldbach_chain_leaf1_0245_k7q2 goldbach_block_0246_k7q2

private theorem goldbach_chain_leaf1_0247_k7q2 : GoldbachOn (1000002) (4941004942+20000018) :=
  goldbachOn_join (b := 4941004940) (by decide) goldbach_chain_leaf1_0246_k7q2 goldbach_block_0247_k7q2

private theorem goldbach_chain_leaf1_0248_k7q2 : GoldbachOn (1000002) (4961004962+20000018) :=
  goldbachOn_join (b := 4961004960) (by decide) goldbach_chain_leaf1_0247_k7q2 goldbach_block_0248_k7q2

private theorem goldbach_chain_leaf1_0249_k7q2 : GoldbachOn (1000002) (4981004982+20000018) :=
  goldbachOn_join (b := 4981004980) (by decide) goldbach_chain_leaf1_0248_k7q2 goldbach_block_0249_k7q2

theorem goldbach_shift_leaf1_k7q2 : GoldbachOn (1000002) (4981004982+20000018) := goldbach_chain_leaf1_0249_k7q2
end LeanLab.Ramare1995.Decomp369a
