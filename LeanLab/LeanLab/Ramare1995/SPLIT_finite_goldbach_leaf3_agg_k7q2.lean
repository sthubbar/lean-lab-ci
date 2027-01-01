import LeanLab.DtRS1998.Shift
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c0_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c1_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c2_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c3_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c4_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c5_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c6_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c7_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c8_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c9_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c10_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c11_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c12_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c13_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c14_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf3_c15_k7q2

namespace LeanLab.Ramare1995.Decomp369a
open LeanLab.Verifications.Top50.Bits LeanLab.DtRS1998 LeanLab.Saouter1998

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem goldbach_leaf3_chain_0001_k7q2 : GoldbachOn (10001010002) (10021010022+20000018) :=
  goldbachOn_join (b := 10021010020) (by decide) goldbach_leaf3_block_0000_k7q2 goldbach_leaf3_block_0001_k7q2

private theorem goldbach_leaf3_chain_0002_k7q2 : GoldbachOn (10001010002) (10041010042+20000018) :=
  goldbachOn_join (b := 10041010040) (by decide) goldbach_leaf3_chain_0001_k7q2 goldbach_leaf3_block_0002_k7q2

private theorem goldbach_leaf3_chain_0003_k7q2 : GoldbachOn (10001010002) (10061010062+20000018) :=
  goldbachOn_join (b := 10061010060) (by decide) goldbach_leaf3_chain_0002_k7q2 goldbach_leaf3_block_0003_k7q2

private theorem goldbach_leaf3_chain_0004_k7q2 : GoldbachOn (10001010002) (10081010082+20000018) :=
  goldbachOn_join (b := 10081010080) (by decide) goldbach_leaf3_chain_0003_k7q2 goldbach_leaf3_block_0004_k7q2

private theorem goldbach_leaf3_chain_0005_k7q2 : GoldbachOn (10001010002) (10101010102+20000018) :=
  goldbachOn_join (b := 10101010100) (by decide) goldbach_leaf3_chain_0004_k7q2 goldbach_leaf3_block_0005_k7q2

private theorem goldbach_leaf3_chain_0006_k7q2 : GoldbachOn (10001010002) (10121010122+20000018) :=
  goldbachOn_join (b := 10121010120) (by decide) goldbach_leaf3_chain_0005_k7q2 goldbach_leaf3_block_0006_k7q2

private theorem goldbach_leaf3_chain_0007_k7q2 : GoldbachOn (10001010002) (10141010142+20000018) :=
  goldbachOn_join (b := 10141010140) (by decide) goldbach_leaf3_chain_0006_k7q2 goldbach_leaf3_block_0007_k7q2

private theorem goldbach_leaf3_chain_0008_k7q2 : GoldbachOn (10001010002) (10161010162+20000018) :=
  goldbachOn_join (b := 10161010160) (by decide) goldbach_leaf3_chain_0007_k7q2 goldbach_leaf3_block_0008_k7q2

private theorem goldbach_leaf3_chain_0009_k7q2 : GoldbachOn (10001010002) (10181010182+20000018) :=
  goldbachOn_join (b := 10181010180) (by decide) goldbach_leaf3_chain_0008_k7q2 goldbach_leaf3_block_0009_k7q2

private theorem goldbach_leaf3_chain_0010_k7q2 : GoldbachOn (10001010002) (10201010202+20000018) :=
  goldbachOn_join (b := 10201010200) (by decide) goldbach_leaf3_chain_0009_k7q2 goldbach_leaf3_block_0010_k7q2

private theorem goldbach_leaf3_chain_0011_k7q2 : GoldbachOn (10001010002) (10221010222+20000018) :=
  goldbachOn_join (b := 10221010220) (by decide) goldbach_leaf3_chain_0010_k7q2 goldbach_leaf3_block_0011_k7q2

private theorem goldbach_leaf3_chain_0012_k7q2 : GoldbachOn (10001010002) (10241010242+20000018) :=
  goldbachOn_join (b := 10241010240) (by decide) goldbach_leaf3_chain_0011_k7q2 goldbach_leaf3_block_0012_k7q2

private theorem goldbach_leaf3_chain_0013_k7q2 : GoldbachOn (10001010002) (10261010262+20000018) :=
  goldbachOn_join (b := 10261010260) (by decide) goldbach_leaf3_chain_0012_k7q2 goldbach_leaf3_block_0013_k7q2

private theorem goldbach_leaf3_chain_0014_k7q2 : GoldbachOn (10001010002) (10281010282+20000018) :=
  goldbachOn_join (b := 10281010280) (by decide) goldbach_leaf3_chain_0013_k7q2 goldbach_leaf3_block_0014_k7q2

private theorem goldbach_leaf3_chain_0015_k7q2 : GoldbachOn (10001010002) (10301010302+20000018) :=
  goldbachOn_join (b := 10301010300) (by decide) goldbach_leaf3_chain_0014_k7q2 goldbach_leaf3_block_0015_k7q2

private theorem goldbach_leaf3_chain_0016_k7q2 : GoldbachOn (10001010002) (10321010322+20000018) :=
  goldbachOn_join (b := 10321010320) (by decide) goldbach_leaf3_chain_0015_k7q2 goldbach_leaf3_block_0016_k7q2

private theorem goldbach_leaf3_chain_0017_k7q2 : GoldbachOn (10001010002) (10341010342+20000018) :=
  goldbachOn_join (b := 10341010340) (by decide) goldbach_leaf3_chain_0016_k7q2 goldbach_leaf3_block_0017_k7q2

private theorem goldbach_leaf3_chain_0018_k7q2 : GoldbachOn (10001010002) (10361010362+20000018) :=
  goldbachOn_join (b := 10361010360) (by decide) goldbach_leaf3_chain_0017_k7q2 goldbach_leaf3_block_0018_k7q2

private theorem goldbach_leaf3_chain_0019_k7q2 : GoldbachOn (10001010002) (10381010382+20000018) :=
  goldbachOn_join (b := 10381010380) (by decide) goldbach_leaf3_chain_0018_k7q2 goldbach_leaf3_block_0019_k7q2

private theorem goldbach_leaf3_chain_0020_k7q2 : GoldbachOn (10001010002) (10401010402+20000018) :=
  goldbachOn_join (b := 10401010400) (by decide) goldbach_leaf3_chain_0019_k7q2 goldbach_leaf3_block_0020_k7q2

private theorem goldbach_leaf3_chain_0021_k7q2 : GoldbachOn (10001010002) (10421010422+20000018) :=
  goldbachOn_join (b := 10421010420) (by decide) goldbach_leaf3_chain_0020_k7q2 goldbach_leaf3_block_0021_k7q2

private theorem goldbach_leaf3_chain_0022_k7q2 : GoldbachOn (10001010002) (10441010442+20000018) :=
  goldbachOn_join (b := 10441010440) (by decide) goldbach_leaf3_chain_0021_k7q2 goldbach_leaf3_block_0022_k7q2

private theorem goldbach_leaf3_chain_0023_k7q2 : GoldbachOn (10001010002) (10461010462+20000018) :=
  goldbachOn_join (b := 10461010460) (by decide) goldbach_leaf3_chain_0022_k7q2 goldbach_leaf3_block_0023_k7q2

private theorem goldbach_leaf3_chain_0024_k7q2 : GoldbachOn (10001010002) (10481010482+20000018) :=
  goldbachOn_join (b := 10481010480) (by decide) goldbach_leaf3_chain_0023_k7q2 goldbach_leaf3_block_0024_k7q2

private theorem goldbach_leaf3_chain_0025_k7q2 : GoldbachOn (10001010002) (10501010502+20000018) :=
  goldbachOn_join (b := 10501010500) (by decide) goldbach_leaf3_chain_0024_k7q2 goldbach_leaf3_block_0025_k7q2

private theorem goldbach_leaf3_chain_0026_k7q2 : GoldbachOn (10001010002) (10521010522+20000018) :=
  goldbachOn_join (b := 10521010520) (by decide) goldbach_leaf3_chain_0025_k7q2 goldbach_leaf3_block_0026_k7q2

private theorem goldbach_leaf3_chain_0027_k7q2 : GoldbachOn (10001010002) (10541010542+20000018) :=
  goldbachOn_join (b := 10541010540) (by decide) goldbach_leaf3_chain_0026_k7q2 goldbach_leaf3_block_0027_k7q2

private theorem goldbach_leaf3_chain_0028_k7q2 : GoldbachOn (10001010002) (10561010562+20000018) :=
  goldbachOn_join (b := 10561010560) (by decide) goldbach_leaf3_chain_0027_k7q2 goldbach_leaf3_block_0028_k7q2

private theorem goldbach_leaf3_chain_0029_k7q2 : GoldbachOn (10001010002) (10581010582+20000018) :=
  goldbachOn_join (b := 10581010580) (by decide) goldbach_leaf3_chain_0028_k7q2 goldbach_leaf3_block_0029_k7q2

private theorem goldbach_leaf3_chain_0030_k7q2 : GoldbachOn (10001010002) (10601010602+20000018) :=
  goldbachOn_join (b := 10601010600) (by decide) goldbach_leaf3_chain_0029_k7q2 goldbach_leaf3_block_0030_k7q2

private theorem goldbach_leaf3_chain_0031_k7q2 : GoldbachOn (10001010002) (10621010622+20000018) :=
  goldbachOn_join (b := 10621010620) (by decide) goldbach_leaf3_chain_0030_k7q2 goldbach_leaf3_block_0031_k7q2

private theorem goldbach_leaf3_chain_0032_k7q2 : GoldbachOn (10001010002) (10641010642+20000018) :=
  goldbachOn_join (b := 10641010640) (by decide) goldbach_leaf3_chain_0031_k7q2 goldbach_leaf3_block_0032_k7q2

private theorem goldbach_leaf3_chain_0033_k7q2 : GoldbachOn (10001010002) (10661010662+20000018) :=
  goldbachOn_join (b := 10661010660) (by decide) goldbach_leaf3_chain_0032_k7q2 goldbach_leaf3_block_0033_k7q2

private theorem goldbach_leaf3_chain_0034_k7q2 : GoldbachOn (10001010002) (10681010682+20000018) :=
  goldbachOn_join (b := 10681010680) (by decide) goldbach_leaf3_chain_0033_k7q2 goldbach_leaf3_block_0034_k7q2

private theorem goldbach_leaf3_chain_0035_k7q2 : GoldbachOn (10001010002) (10701010702+20000018) :=
  goldbachOn_join (b := 10701010700) (by decide) goldbach_leaf3_chain_0034_k7q2 goldbach_leaf3_block_0035_k7q2

private theorem goldbach_leaf3_chain_0036_k7q2 : GoldbachOn (10001010002) (10721010722+20000018) :=
  goldbachOn_join (b := 10721010720) (by decide) goldbach_leaf3_chain_0035_k7q2 goldbach_leaf3_block_0036_k7q2

private theorem goldbach_leaf3_chain_0037_k7q2 : GoldbachOn (10001010002) (10741010742+20000018) :=
  goldbachOn_join (b := 10741010740) (by decide) goldbach_leaf3_chain_0036_k7q2 goldbach_leaf3_block_0037_k7q2

private theorem goldbach_leaf3_chain_0038_k7q2 : GoldbachOn (10001010002) (10761010762+20000018) :=
  goldbachOn_join (b := 10761010760) (by decide) goldbach_leaf3_chain_0037_k7q2 goldbach_leaf3_block_0038_k7q2

private theorem goldbach_leaf3_chain_0039_k7q2 : GoldbachOn (10001010002) (10781010782+20000018) :=
  goldbachOn_join (b := 10781010780) (by decide) goldbach_leaf3_chain_0038_k7q2 goldbach_leaf3_block_0039_k7q2

private theorem goldbach_leaf3_chain_0040_k7q2 : GoldbachOn (10001010002) (10801010802+20000018) :=
  goldbachOn_join (b := 10801010800) (by decide) goldbach_leaf3_chain_0039_k7q2 goldbach_leaf3_block_0040_k7q2

private theorem goldbach_leaf3_chain_0041_k7q2 : GoldbachOn (10001010002) (10821010822+20000018) :=
  goldbachOn_join (b := 10821010820) (by decide) goldbach_leaf3_chain_0040_k7q2 goldbach_leaf3_block_0041_k7q2

private theorem goldbach_leaf3_chain_0042_k7q2 : GoldbachOn (10001010002) (10841010842+20000018) :=
  goldbachOn_join (b := 10841010840) (by decide) goldbach_leaf3_chain_0041_k7q2 goldbach_leaf3_block_0042_k7q2

private theorem goldbach_leaf3_chain_0043_k7q2 : GoldbachOn (10001010002) (10861010862+20000018) :=
  goldbachOn_join (b := 10861010860) (by decide) goldbach_leaf3_chain_0042_k7q2 goldbach_leaf3_block_0043_k7q2

private theorem goldbach_leaf3_chain_0044_k7q2 : GoldbachOn (10001010002) (10881010882+20000018) :=
  goldbachOn_join (b := 10881010880) (by decide) goldbach_leaf3_chain_0043_k7q2 goldbach_leaf3_block_0044_k7q2

private theorem goldbach_leaf3_chain_0045_k7q2 : GoldbachOn (10001010002) (10901010902+20000018) :=
  goldbachOn_join (b := 10901010900) (by decide) goldbach_leaf3_chain_0044_k7q2 goldbach_leaf3_block_0045_k7q2

private theorem goldbach_leaf3_chain_0046_k7q2 : GoldbachOn (10001010002) (10921010922+20000018) :=
  goldbachOn_join (b := 10921010920) (by decide) goldbach_leaf3_chain_0045_k7q2 goldbach_leaf3_block_0046_k7q2

private theorem goldbach_leaf3_chain_0047_k7q2 : GoldbachOn (10001010002) (10941010942+20000018) :=
  goldbachOn_join (b := 10941010940) (by decide) goldbach_leaf3_chain_0046_k7q2 goldbach_leaf3_block_0047_k7q2

private theorem goldbach_leaf3_chain_0048_k7q2 : GoldbachOn (10001010002) (10961010962+20000018) :=
  goldbachOn_join (b := 10961010960) (by decide) goldbach_leaf3_chain_0047_k7q2 goldbach_leaf3_block_0048_k7q2

private theorem goldbach_leaf3_chain_0049_k7q2 : GoldbachOn (10001010002) (10981010982+20000018) :=
  goldbachOn_join (b := 10981010980) (by decide) goldbach_leaf3_chain_0048_k7q2 goldbach_leaf3_block_0049_k7q2

private theorem goldbach_leaf3_chain_0050_k7q2 : GoldbachOn (10001010002) (11001011002+20000018) :=
  goldbachOn_join (b := 11001011000) (by decide) goldbach_leaf3_chain_0049_k7q2 goldbach_leaf3_block_0050_k7q2

private theorem goldbach_leaf3_chain_0051_k7q2 : GoldbachOn (10001010002) (11021011022+20000018) :=
  goldbachOn_join (b := 11021011020) (by decide) goldbach_leaf3_chain_0050_k7q2 goldbach_leaf3_block_0051_k7q2

private theorem goldbach_leaf3_chain_0052_k7q2 : GoldbachOn (10001010002) (11041011042+20000018) :=
  goldbachOn_join (b := 11041011040) (by decide) goldbach_leaf3_chain_0051_k7q2 goldbach_leaf3_block_0052_k7q2

private theorem goldbach_leaf3_chain_0053_k7q2 : GoldbachOn (10001010002) (11061011062+20000018) :=
  goldbachOn_join (b := 11061011060) (by decide) goldbach_leaf3_chain_0052_k7q2 goldbach_leaf3_block_0053_k7q2

private theorem goldbach_leaf3_chain_0054_k7q2 : GoldbachOn (10001010002) (11081011082+20000018) :=
  goldbachOn_join (b := 11081011080) (by decide) goldbach_leaf3_chain_0053_k7q2 goldbach_leaf3_block_0054_k7q2

private theorem goldbach_leaf3_chain_0055_k7q2 : GoldbachOn (10001010002) (11101011102+20000018) :=
  goldbachOn_join (b := 11101011100) (by decide) goldbach_leaf3_chain_0054_k7q2 goldbach_leaf3_block_0055_k7q2

private theorem goldbach_leaf3_chain_0056_k7q2 : GoldbachOn (10001010002) (11121011122+20000018) :=
  goldbachOn_join (b := 11121011120) (by decide) goldbach_leaf3_chain_0055_k7q2 goldbach_leaf3_block_0056_k7q2

private theorem goldbach_leaf3_chain_0057_k7q2 : GoldbachOn (10001010002) (11141011142+20000018) :=
  goldbachOn_join (b := 11141011140) (by decide) goldbach_leaf3_chain_0056_k7q2 goldbach_leaf3_block_0057_k7q2

private theorem goldbach_leaf3_chain_0058_k7q2 : GoldbachOn (10001010002) (11161011162+20000018) :=
  goldbachOn_join (b := 11161011160) (by decide) goldbach_leaf3_chain_0057_k7q2 goldbach_leaf3_block_0058_k7q2

private theorem goldbach_leaf3_chain_0059_k7q2 : GoldbachOn (10001010002) (11181011182+20000018) :=
  goldbachOn_join (b := 11181011180) (by decide) goldbach_leaf3_chain_0058_k7q2 goldbach_leaf3_block_0059_k7q2

private theorem goldbach_leaf3_chain_0060_k7q2 : GoldbachOn (10001010002) (11201011202+20000018) :=
  goldbachOn_join (b := 11201011200) (by decide) goldbach_leaf3_chain_0059_k7q2 goldbach_leaf3_block_0060_k7q2

private theorem goldbach_leaf3_chain_0061_k7q2 : GoldbachOn (10001010002) (11221011222+20000018) :=
  goldbachOn_join (b := 11221011220) (by decide) goldbach_leaf3_chain_0060_k7q2 goldbach_leaf3_block_0061_k7q2

private theorem goldbach_leaf3_chain_0062_k7q2 : GoldbachOn (10001010002) (11241011242+20000018) :=
  goldbachOn_join (b := 11241011240) (by decide) goldbach_leaf3_chain_0061_k7q2 goldbach_leaf3_block_0062_k7q2

private theorem goldbach_leaf3_chain_0063_k7q2 : GoldbachOn (10001010002) (11261011262+20000018) :=
  goldbachOn_join (b := 11261011260) (by decide) goldbach_leaf3_chain_0062_k7q2 goldbach_leaf3_block_0063_k7q2

private theorem goldbach_leaf3_chain_0064_k7q2 : GoldbachOn (10001010002) (11281011282+20000018) :=
  goldbachOn_join (b := 11281011280) (by decide) goldbach_leaf3_chain_0063_k7q2 goldbach_leaf3_block_0064_k7q2

private theorem goldbach_leaf3_chain_0065_k7q2 : GoldbachOn (10001010002) (11301011302+20000018) :=
  goldbachOn_join (b := 11301011300) (by decide) goldbach_leaf3_chain_0064_k7q2 goldbach_leaf3_block_0065_k7q2

private theorem goldbach_leaf3_chain_0066_k7q2 : GoldbachOn (10001010002) (11321011322+20000018) :=
  goldbachOn_join (b := 11321011320) (by decide) goldbach_leaf3_chain_0065_k7q2 goldbach_leaf3_block_0066_k7q2

private theorem goldbach_leaf3_chain_0067_k7q2 : GoldbachOn (10001010002) (11341011342+20000018) :=
  goldbachOn_join (b := 11341011340) (by decide) goldbach_leaf3_chain_0066_k7q2 goldbach_leaf3_block_0067_k7q2

private theorem goldbach_leaf3_chain_0068_k7q2 : GoldbachOn (10001010002) (11361011362+20000018) :=
  goldbachOn_join (b := 11361011360) (by decide) goldbach_leaf3_chain_0067_k7q2 goldbach_leaf3_block_0068_k7q2

private theorem goldbach_leaf3_chain_0069_k7q2 : GoldbachOn (10001010002) (11381011382+20000018) :=
  goldbachOn_join (b := 11381011380) (by decide) goldbach_leaf3_chain_0068_k7q2 goldbach_leaf3_block_0069_k7q2

private theorem goldbach_leaf3_chain_0070_k7q2 : GoldbachOn (10001010002) (11401011402+20000018) :=
  goldbachOn_join (b := 11401011400) (by decide) goldbach_leaf3_chain_0069_k7q2 goldbach_leaf3_block_0070_k7q2

private theorem goldbach_leaf3_chain_0071_k7q2 : GoldbachOn (10001010002) (11421011422+20000018) :=
  goldbachOn_join (b := 11421011420) (by decide) goldbach_leaf3_chain_0070_k7q2 goldbach_leaf3_block_0071_k7q2

private theorem goldbach_leaf3_chain_0072_k7q2 : GoldbachOn (10001010002) (11441011442+20000018) :=
  goldbachOn_join (b := 11441011440) (by decide) goldbach_leaf3_chain_0071_k7q2 goldbach_leaf3_block_0072_k7q2

private theorem goldbach_leaf3_chain_0073_k7q2 : GoldbachOn (10001010002) (11461011462+20000018) :=
  goldbachOn_join (b := 11461011460) (by decide) goldbach_leaf3_chain_0072_k7q2 goldbach_leaf3_block_0073_k7q2

private theorem goldbach_leaf3_chain_0074_k7q2 : GoldbachOn (10001010002) (11481011482+20000018) :=
  goldbachOn_join (b := 11481011480) (by decide) goldbach_leaf3_chain_0073_k7q2 goldbach_leaf3_block_0074_k7q2

private theorem goldbach_leaf3_chain_0075_k7q2 : GoldbachOn (10001010002) (11501011502+20000018) :=
  goldbachOn_join (b := 11501011500) (by decide) goldbach_leaf3_chain_0074_k7q2 goldbach_leaf3_block_0075_k7q2

private theorem goldbach_leaf3_chain_0076_k7q2 : GoldbachOn (10001010002) (11521011522+20000018) :=
  goldbachOn_join (b := 11521011520) (by decide) goldbach_leaf3_chain_0075_k7q2 goldbach_leaf3_block_0076_k7q2

private theorem goldbach_leaf3_chain_0077_k7q2 : GoldbachOn (10001010002) (11541011542+20000018) :=
  goldbachOn_join (b := 11541011540) (by decide) goldbach_leaf3_chain_0076_k7q2 goldbach_leaf3_block_0077_k7q2

private theorem goldbach_leaf3_chain_0078_k7q2 : GoldbachOn (10001010002) (11561011562+20000018) :=
  goldbachOn_join (b := 11561011560) (by decide) goldbach_leaf3_chain_0077_k7q2 goldbach_leaf3_block_0078_k7q2

private theorem goldbach_leaf3_chain_0079_k7q2 : GoldbachOn (10001010002) (11581011582+20000018) :=
  goldbachOn_join (b := 11581011580) (by decide) goldbach_leaf3_chain_0078_k7q2 goldbach_leaf3_block_0079_k7q2

private theorem goldbach_leaf3_chain_0080_k7q2 : GoldbachOn (10001010002) (11601011602+20000018) :=
  goldbachOn_join (b := 11601011600) (by decide) goldbach_leaf3_chain_0079_k7q2 goldbach_leaf3_block_0080_k7q2

private theorem goldbach_leaf3_chain_0081_k7q2 : GoldbachOn (10001010002) (11621011622+20000018) :=
  goldbachOn_join (b := 11621011620) (by decide) goldbach_leaf3_chain_0080_k7q2 goldbach_leaf3_block_0081_k7q2

private theorem goldbach_leaf3_chain_0082_k7q2 : GoldbachOn (10001010002) (11641011642+20000018) :=
  goldbachOn_join (b := 11641011640) (by decide) goldbach_leaf3_chain_0081_k7q2 goldbach_leaf3_block_0082_k7q2

private theorem goldbach_leaf3_chain_0083_k7q2 : GoldbachOn (10001010002) (11661011662+20000018) :=
  goldbachOn_join (b := 11661011660) (by decide) goldbach_leaf3_chain_0082_k7q2 goldbach_leaf3_block_0083_k7q2

private theorem goldbach_leaf3_chain_0084_k7q2 : GoldbachOn (10001010002) (11681011682+20000018) :=
  goldbachOn_join (b := 11681011680) (by decide) goldbach_leaf3_chain_0083_k7q2 goldbach_leaf3_block_0084_k7q2

private theorem goldbach_leaf3_chain_0085_k7q2 : GoldbachOn (10001010002) (11701011702+20000018) :=
  goldbachOn_join (b := 11701011700) (by decide) goldbach_leaf3_chain_0084_k7q2 goldbach_leaf3_block_0085_k7q2

private theorem goldbach_leaf3_chain_0086_k7q2 : GoldbachOn (10001010002) (11721011722+20000018) :=
  goldbachOn_join (b := 11721011720) (by decide) goldbach_leaf3_chain_0085_k7q2 goldbach_leaf3_block_0086_k7q2

private theorem goldbach_leaf3_chain_0087_k7q2 : GoldbachOn (10001010002) (11741011742+20000018) :=
  goldbachOn_join (b := 11741011740) (by decide) goldbach_leaf3_chain_0086_k7q2 goldbach_leaf3_block_0087_k7q2

private theorem goldbach_leaf3_chain_0088_k7q2 : GoldbachOn (10001010002) (11761011762+20000018) :=
  goldbachOn_join (b := 11761011760) (by decide) goldbach_leaf3_chain_0087_k7q2 goldbach_leaf3_block_0088_k7q2

private theorem goldbach_leaf3_chain_0089_k7q2 : GoldbachOn (10001010002) (11781011782+20000018) :=
  goldbachOn_join (b := 11781011780) (by decide) goldbach_leaf3_chain_0088_k7q2 goldbach_leaf3_block_0089_k7q2

private theorem goldbach_leaf3_chain_0090_k7q2 : GoldbachOn (10001010002) (11801011802+20000018) :=
  goldbachOn_join (b := 11801011800) (by decide) goldbach_leaf3_chain_0089_k7q2 goldbach_leaf3_block_0090_k7q2

private theorem goldbach_leaf3_chain_0091_k7q2 : GoldbachOn (10001010002) (11821011822+20000018) :=
  goldbachOn_join (b := 11821011820) (by decide) goldbach_leaf3_chain_0090_k7q2 goldbach_leaf3_block_0091_k7q2

private theorem goldbach_leaf3_chain_0092_k7q2 : GoldbachOn (10001010002) (11841011842+20000018) :=
  goldbachOn_join (b := 11841011840) (by decide) goldbach_leaf3_chain_0091_k7q2 goldbach_leaf3_block_0092_k7q2

private theorem goldbach_leaf3_chain_0093_k7q2 : GoldbachOn (10001010002) (11861011862+20000018) :=
  goldbachOn_join (b := 11861011860) (by decide) goldbach_leaf3_chain_0092_k7q2 goldbach_leaf3_block_0093_k7q2

private theorem goldbach_leaf3_chain_0094_k7q2 : GoldbachOn (10001010002) (11881011882+20000018) :=
  goldbachOn_join (b := 11881011880) (by decide) goldbach_leaf3_chain_0093_k7q2 goldbach_leaf3_block_0094_k7q2

private theorem goldbach_leaf3_chain_0095_k7q2 : GoldbachOn (10001010002) (11901011902+20000018) :=
  goldbachOn_join (b := 11901011900) (by decide) goldbach_leaf3_chain_0094_k7q2 goldbach_leaf3_block_0095_k7q2

private theorem goldbach_leaf3_chain_0096_k7q2 : GoldbachOn (10001010002) (11921011922+20000018) :=
  goldbachOn_join (b := 11921011920) (by decide) goldbach_leaf3_chain_0095_k7q2 goldbach_leaf3_block_0096_k7q2

private theorem goldbach_leaf3_chain_0097_k7q2 : GoldbachOn (10001010002) (11941011942+20000018) :=
  goldbachOn_join (b := 11941011940) (by decide) goldbach_leaf3_chain_0096_k7q2 goldbach_leaf3_block_0097_k7q2

private theorem goldbach_leaf3_chain_0098_k7q2 : GoldbachOn (10001010002) (11961011962+20000018) :=
  goldbachOn_join (b := 11961011960) (by decide) goldbach_leaf3_chain_0097_k7q2 goldbach_leaf3_block_0098_k7q2

private theorem goldbach_leaf3_chain_0099_k7q2 : GoldbachOn (10001010002) (11981011982+20000018) :=
  goldbachOn_join (b := 11981011980) (by decide) goldbach_leaf3_chain_0098_k7q2 goldbach_leaf3_block_0099_k7q2

private theorem goldbach_leaf3_chain_0100_k7q2 : GoldbachOn (10001010002) (12001012002+20000018) :=
  goldbachOn_join (b := 12001012000) (by decide) goldbach_leaf3_chain_0099_k7q2 goldbach_leaf3_block_0100_k7q2

private theorem goldbach_leaf3_chain_0101_k7q2 : GoldbachOn (10001010002) (12021012022+20000018) :=
  goldbachOn_join (b := 12021012020) (by decide) goldbach_leaf3_chain_0100_k7q2 goldbach_leaf3_block_0101_k7q2

private theorem goldbach_leaf3_chain_0102_k7q2 : GoldbachOn (10001010002) (12041012042+20000018) :=
  goldbachOn_join (b := 12041012040) (by decide) goldbach_leaf3_chain_0101_k7q2 goldbach_leaf3_block_0102_k7q2

private theorem goldbach_leaf3_chain_0103_k7q2 : GoldbachOn (10001010002) (12061012062+20000018) :=
  goldbachOn_join (b := 12061012060) (by decide) goldbach_leaf3_chain_0102_k7q2 goldbach_leaf3_block_0103_k7q2

private theorem goldbach_leaf3_chain_0104_k7q2 : GoldbachOn (10001010002) (12081012082+20000018) :=
  goldbachOn_join (b := 12081012080) (by decide) goldbach_leaf3_chain_0103_k7q2 goldbach_leaf3_block_0104_k7q2

private theorem goldbach_leaf3_chain_0105_k7q2 : GoldbachOn (10001010002) (12101012102+20000018) :=
  goldbachOn_join (b := 12101012100) (by decide) goldbach_leaf3_chain_0104_k7q2 goldbach_leaf3_block_0105_k7q2

private theorem goldbach_leaf3_chain_0106_k7q2 : GoldbachOn (10001010002) (12121012122+20000018) :=
  goldbachOn_join (b := 12121012120) (by decide) goldbach_leaf3_chain_0105_k7q2 goldbach_leaf3_block_0106_k7q2

private theorem goldbach_leaf3_chain_0107_k7q2 : GoldbachOn (10001010002) (12141012142+20000018) :=
  goldbachOn_join (b := 12141012140) (by decide) goldbach_leaf3_chain_0106_k7q2 goldbach_leaf3_block_0107_k7q2

private theorem goldbach_leaf3_chain_0108_k7q2 : GoldbachOn (10001010002) (12161012162+20000018) :=
  goldbachOn_join (b := 12161012160) (by decide) goldbach_leaf3_chain_0107_k7q2 goldbach_leaf3_block_0108_k7q2

private theorem goldbach_leaf3_chain_0109_k7q2 : GoldbachOn (10001010002) (12181012182+20000018) :=
  goldbachOn_join (b := 12181012180) (by decide) goldbach_leaf3_chain_0108_k7q2 goldbach_leaf3_block_0109_k7q2

private theorem goldbach_leaf3_chain_0110_k7q2 : GoldbachOn (10001010002) (12201012202+20000018) :=
  goldbachOn_join (b := 12201012200) (by decide) goldbach_leaf3_chain_0109_k7q2 goldbach_leaf3_block_0110_k7q2

private theorem goldbach_leaf3_chain_0111_k7q2 : GoldbachOn (10001010002) (12221012222+20000018) :=
  goldbachOn_join (b := 12221012220) (by decide) goldbach_leaf3_chain_0110_k7q2 goldbach_leaf3_block_0111_k7q2

private theorem goldbach_leaf3_chain_0112_k7q2 : GoldbachOn (10001010002) (12241012242+20000018) :=
  goldbachOn_join (b := 12241012240) (by decide) goldbach_leaf3_chain_0111_k7q2 goldbach_leaf3_block_0112_k7q2

private theorem goldbach_leaf3_chain_0113_k7q2 : GoldbachOn (10001010002) (12261012262+20000018) :=
  goldbachOn_join (b := 12261012260) (by decide) goldbach_leaf3_chain_0112_k7q2 goldbach_leaf3_block_0113_k7q2

private theorem goldbach_leaf3_chain_0114_k7q2 : GoldbachOn (10001010002) (12281012282+20000018) :=
  goldbachOn_join (b := 12281012280) (by decide) goldbach_leaf3_chain_0113_k7q2 goldbach_leaf3_block_0114_k7q2

private theorem goldbach_leaf3_chain_0115_k7q2 : GoldbachOn (10001010002) (12301012302+20000018) :=
  goldbachOn_join (b := 12301012300) (by decide) goldbach_leaf3_chain_0114_k7q2 goldbach_leaf3_block_0115_k7q2

private theorem goldbach_leaf3_chain_0116_k7q2 : GoldbachOn (10001010002) (12321012322+20000018) :=
  goldbachOn_join (b := 12321012320) (by decide) goldbach_leaf3_chain_0115_k7q2 goldbach_leaf3_block_0116_k7q2

private theorem goldbach_leaf3_chain_0117_k7q2 : GoldbachOn (10001010002) (12341012342+20000018) :=
  goldbachOn_join (b := 12341012340) (by decide) goldbach_leaf3_chain_0116_k7q2 goldbach_leaf3_block_0117_k7q2

private theorem goldbach_leaf3_chain_0118_k7q2 : GoldbachOn (10001010002) (12361012362+20000018) :=
  goldbachOn_join (b := 12361012360) (by decide) goldbach_leaf3_chain_0117_k7q2 goldbach_leaf3_block_0118_k7q2

private theorem goldbach_leaf3_chain_0119_k7q2 : GoldbachOn (10001010002) (12381012382+20000018) :=
  goldbachOn_join (b := 12381012380) (by decide) goldbach_leaf3_chain_0118_k7q2 goldbach_leaf3_block_0119_k7q2

private theorem goldbach_leaf3_chain_0120_k7q2 : GoldbachOn (10001010002) (12401012402+20000018) :=
  goldbachOn_join (b := 12401012400) (by decide) goldbach_leaf3_chain_0119_k7q2 goldbach_leaf3_block_0120_k7q2

private theorem goldbach_leaf3_chain_0121_k7q2 : GoldbachOn (10001010002) (12421012422+20000018) :=
  goldbachOn_join (b := 12421012420) (by decide) goldbach_leaf3_chain_0120_k7q2 goldbach_leaf3_block_0121_k7q2

private theorem goldbach_leaf3_chain_0122_k7q2 : GoldbachOn (10001010002) (12441012442+20000018) :=
  goldbachOn_join (b := 12441012440) (by decide) goldbach_leaf3_chain_0121_k7q2 goldbach_leaf3_block_0122_k7q2

private theorem goldbach_leaf3_chain_0123_k7q2 : GoldbachOn (10001010002) (12461012462+20000018) :=
  goldbachOn_join (b := 12461012460) (by decide) goldbach_leaf3_chain_0122_k7q2 goldbach_leaf3_block_0123_k7q2

private theorem goldbach_leaf3_chain_0124_k7q2 : GoldbachOn (10001010002) (12481012482+20000018) :=
  goldbachOn_join (b := 12481012480) (by decide) goldbach_leaf3_chain_0123_k7q2 goldbach_leaf3_block_0124_k7q2

private theorem goldbach_leaf3_chain_0125_k7q2 : GoldbachOn (10001010002) (12501012502+20000018) :=
  goldbachOn_join (b := 12501012500) (by decide) goldbach_leaf3_chain_0124_k7q2 goldbach_leaf3_block_0125_k7q2

private theorem goldbach_leaf3_chain_0126_k7q2 : GoldbachOn (10001010002) (12521012522+20000018) :=
  goldbachOn_join (b := 12521012520) (by decide) goldbach_leaf3_chain_0125_k7q2 goldbach_leaf3_block_0126_k7q2

private theorem goldbach_leaf3_chain_0127_k7q2 : GoldbachOn (10001010002) (12541012542+20000018) :=
  goldbachOn_join (b := 12541012540) (by decide) goldbach_leaf3_chain_0126_k7q2 goldbach_leaf3_block_0127_k7q2

private theorem goldbach_leaf3_chain_0128_k7q2 : GoldbachOn (10001010002) (12561012562+20000018) :=
  goldbachOn_join (b := 12561012560) (by decide) goldbach_leaf3_chain_0127_k7q2 goldbach_leaf3_block_0128_k7q2

private theorem goldbach_leaf3_chain_0129_k7q2 : GoldbachOn (10001010002) (12581012582+20000018) :=
  goldbachOn_join (b := 12581012580) (by decide) goldbach_leaf3_chain_0128_k7q2 goldbach_leaf3_block_0129_k7q2

private theorem goldbach_leaf3_chain_0130_k7q2 : GoldbachOn (10001010002) (12601012602+20000018) :=
  goldbachOn_join (b := 12601012600) (by decide) goldbach_leaf3_chain_0129_k7q2 goldbach_leaf3_block_0130_k7q2

private theorem goldbach_leaf3_chain_0131_k7q2 : GoldbachOn (10001010002) (12621012622+20000018) :=
  goldbachOn_join (b := 12621012620) (by decide) goldbach_leaf3_chain_0130_k7q2 goldbach_leaf3_block_0131_k7q2

private theorem goldbach_leaf3_chain_0132_k7q2 : GoldbachOn (10001010002) (12641012642+20000018) :=
  goldbachOn_join (b := 12641012640) (by decide) goldbach_leaf3_chain_0131_k7q2 goldbach_leaf3_block_0132_k7q2

private theorem goldbach_leaf3_chain_0133_k7q2 : GoldbachOn (10001010002) (12661012662+20000018) :=
  goldbachOn_join (b := 12661012660) (by decide) goldbach_leaf3_chain_0132_k7q2 goldbach_leaf3_block_0133_k7q2

private theorem goldbach_leaf3_chain_0134_k7q2 : GoldbachOn (10001010002) (12681012682+20000018) :=
  goldbachOn_join (b := 12681012680) (by decide) goldbach_leaf3_chain_0133_k7q2 goldbach_leaf3_block_0134_k7q2

private theorem goldbach_leaf3_chain_0135_k7q2 : GoldbachOn (10001010002) (12701012702+20000018) :=
  goldbachOn_join (b := 12701012700) (by decide) goldbach_leaf3_chain_0134_k7q2 goldbach_leaf3_block_0135_k7q2

private theorem goldbach_leaf3_chain_0136_k7q2 : GoldbachOn (10001010002) (12721012722+20000018) :=
  goldbachOn_join (b := 12721012720) (by decide) goldbach_leaf3_chain_0135_k7q2 goldbach_leaf3_block_0136_k7q2

private theorem goldbach_leaf3_chain_0137_k7q2 : GoldbachOn (10001010002) (12741012742+20000018) :=
  goldbachOn_join (b := 12741012740) (by decide) goldbach_leaf3_chain_0136_k7q2 goldbach_leaf3_block_0137_k7q2

private theorem goldbach_leaf3_chain_0138_k7q2 : GoldbachOn (10001010002) (12761012762+20000018) :=
  goldbachOn_join (b := 12761012760) (by decide) goldbach_leaf3_chain_0137_k7q2 goldbach_leaf3_block_0138_k7q2

private theorem goldbach_leaf3_chain_0139_k7q2 : GoldbachOn (10001010002) (12781012782+20000018) :=
  goldbachOn_join (b := 12781012780) (by decide) goldbach_leaf3_chain_0138_k7q2 goldbach_leaf3_block_0139_k7q2

private theorem goldbach_leaf3_chain_0140_k7q2 : GoldbachOn (10001010002) (12801012802+20000018) :=
  goldbachOn_join (b := 12801012800) (by decide) goldbach_leaf3_chain_0139_k7q2 goldbach_leaf3_block_0140_k7q2

private theorem goldbach_leaf3_chain_0141_k7q2 : GoldbachOn (10001010002) (12821012822+20000018) :=
  goldbachOn_join (b := 12821012820) (by decide) goldbach_leaf3_chain_0140_k7q2 goldbach_leaf3_block_0141_k7q2

private theorem goldbach_leaf3_chain_0142_k7q2 : GoldbachOn (10001010002) (12841012842+20000018) :=
  goldbachOn_join (b := 12841012840) (by decide) goldbach_leaf3_chain_0141_k7q2 goldbach_leaf3_block_0142_k7q2

private theorem goldbach_leaf3_chain_0143_k7q2 : GoldbachOn (10001010002) (12861012862+20000018) :=
  goldbachOn_join (b := 12861012860) (by decide) goldbach_leaf3_chain_0142_k7q2 goldbach_leaf3_block_0143_k7q2

private theorem goldbach_leaf3_chain_0144_k7q2 : GoldbachOn (10001010002) (12881012882+20000018) :=
  goldbachOn_join (b := 12881012880) (by decide) goldbach_leaf3_chain_0143_k7q2 goldbach_leaf3_block_0144_k7q2

private theorem goldbach_leaf3_chain_0145_k7q2 : GoldbachOn (10001010002) (12901012902+20000018) :=
  goldbachOn_join (b := 12901012900) (by decide) goldbach_leaf3_chain_0144_k7q2 goldbach_leaf3_block_0145_k7q2

private theorem goldbach_leaf3_chain_0146_k7q2 : GoldbachOn (10001010002) (12921012922+20000018) :=
  goldbachOn_join (b := 12921012920) (by decide) goldbach_leaf3_chain_0145_k7q2 goldbach_leaf3_block_0146_k7q2

private theorem goldbach_leaf3_chain_0147_k7q2 : GoldbachOn (10001010002) (12941012942+20000018) :=
  goldbachOn_join (b := 12941012940) (by decide) goldbach_leaf3_chain_0146_k7q2 goldbach_leaf3_block_0147_k7q2

private theorem goldbach_leaf3_chain_0148_k7q2 : GoldbachOn (10001010002) (12961012962+20000018) :=
  goldbachOn_join (b := 12961012960) (by decide) goldbach_leaf3_chain_0147_k7q2 goldbach_leaf3_block_0148_k7q2

private theorem goldbach_leaf3_chain_0149_k7q2 : GoldbachOn (10001010002) (12981012982+20000018) :=
  goldbachOn_join (b := 12981012980) (by decide) goldbach_leaf3_chain_0148_k7q2 goldbach_leaf3_block_0149_k7q2

private theorem goldbach_leaf3_chain_0150_k7q2 : GoldbachOn (10001010002) (13001013002+20000018) :=
  goldbachOn_join (b := 13001013000) (by decide) goldbach_leaf3_chain_0149_k7q2 goldbach_leaf3_block_0150_k7q2

private theorem goldbach_leaf3_chain_0151_k7q2 : GoldbachOn (10001010002) (13021013022+20000018) :=
  goldbachOn_join (b := 13021013020) (by decide) goldbach_leaf3_chain_0150_k7q2 goldbach_leaf3_block_0151_k7q2

private theorem goldbach_leaf3_chain_0152_k7q2 : GoldbachOn (10001010002) (13041013042+20000018) :=
  goldbachOn_join (b := 13041013040) (by decide) goldbach_leaf3_chain_0151_k7q2 goldbach_leaf3_block_0152_k7q2

private theorem goldbach_leaf3_chain_0153_k7q2 : GoldbachOn (10001010002) (13061013062+20000018) :=
  goldbachOn_join (b := 13061013060) (by decide) goldbach_leaf3_chain_0152_k7q2 goldbach_leaf3_block_0153_k7q2

private theorem goldbach_leaf3_chain_0154_k7q2 : GoldbachOn (10001010002) (13081013082+20000018) :=
  goldbachOn_join (b := 13081013080) (by decide) goldbach_leaf3_chain_0153_k7q2 goldbach_leaf3_block_0154_k7q2

private theorem goldbach_leaf3_chain_0155_k7q2 : GoldbachOn (10001010002) (13101013102+20000018) :=
  goldbachOn_join (b := 13101013100) (by decide) goldbach_leaf3_chain_0154_k7q2 goldbach_leaf3_block_0155_k7q2

private theorem goldbach_leaf3_chain_0156_k7q2 : GoldbachOn (10001010002) (13121013122+20000018) :=
  goldbachOn_join (b := 13121013120) (by decide) goldbach_leaf3_chain_0155_k7q2 goldbach_leaf3_block_0156_k7q2

private theorem goldbach_leaf3_chain_0157_k7q2 : GoldbachOn (10001010002) (13141013142+20000018) :=
  goldbachOn_join (b := 13141013140) (by decide) goldbach_leaf3_chain_0156_k7q2 goldbach_leaf3_block_0157_k7q2

private theorem goldbach_leaf3_chain_0158_k7q2 : GoldbachOn (10001010002) (13161013162+20000018) :=
  goldbachOn_join (b := 13161013160) (by decide) goldbach_leaf3_chain_0157_k7q2 goldbach_leaf3_block_0158_k7q2

private theorem goldbach_leaf3_chain_0159_k7q2 : GoldbachOn (10001010002) (13181013182+20000018) :=
  goldbachOn_join (b := 13181013180) (by decide) goldbach_leaf3_chain_0158_k7q2 goldbach_leaf3_block_0159_k7q2

private theorem goldbach_leaf3_chain_0160_k7q2 : GoldbachOn (10001010002) (13201013202+20000018) :=
  goldbachOn_join (b := 13201013200) (by decide) goldbach_leaf3_chain_0159_k7q2 goldbach_leaf3_block_0160_k7q2

private theorem goldbach_leaf3_chain_0161_k7q2 : GoldbachOn (10001010002) (13221013222+20000018) :=
  goldbachOn_join (b := 13221013220) (by decide) goldbach_leaf3_chain_0160_k7q2 goldbach_leaf3_block_0161_k7q2

private theorem goldbach_leaf3_chain_0162_k7q2 : GoldbachOn (10001010002) (13241013242+20000018) :=
  goldbachOn_join (b := 13241013240) (by decide) goldbach_leaf3_chain_0161_k7q2 goldbach_leaf3_block_0162_k7q2

private theorem goldbach_leaf3_chain_0163_k7q2 : GoldbachOn (10001010002) (13261013262+20000018) :=
  goldbachOn_join (b := 13261013260) (by decide) goldbach_leaf3_chain_0162_k7q2 goldbach_leaf3_block_0163_k7q2

private theorem goldbach_leaf3_chain_0164_k7q2 : GoldbachOn (10001010002) (13281013282+20000018) :=
  goldbachOn_join (b := 13281013280) (by decide) goldbach_leaf3_chain_0163_k7q2 goldbach_leaf3_block_0164_k7q2

private theorem goldbach_leaf3_chain_0165_k7q2 : GoldbachOn (10001010002) (13301013302+20000018) :=
  goldbachOn_join (b := 13301013300) (by decide) goldbach_leaf3_chain_0164_k7q2 goldbach_leaf3_block_0165_k7q2

private theorem goldbach_leaf3_chain_0166_k7q2 : GoldbachOn (10001010002) (13321013322+20000018) :=
  goldbachOn_join (b := 13321013320) (by decide) goldbach_leaf3_chain_0165_k7q2 goldbach_leaf3_block_0166_k7q2

private theorem goldbach_leaf3_chain_0167_k7q2 : GoldbachOn (10001010002) (13341013342+20000018) :=
  goldbachOn_join (b := 13341013340) (by decide) goldbach_leaf3_chain_0166_k7q2 goldbach_leaf3_block_0167_k7q2

private theorem goldbach_leaf3_chain_0168_k7q2 : GoldbachOn (10001010002) (13361013362+20000018) :=
  goldbachOn_join (b := 13361013360) (by decide) goldbach_leaf3_chain_0167_k7q2 goldbach_leaf3_block_0168_k7q2

private theorem goldbach_leaf3_chain_0169_k7q2 : GoldbachOn (10001010002) (13381013382+20000018) :=
  goldbachOn_join (b := 13381013380) (by decide) goldbach_leaf3_chain_0168_k7q2 goldbach_leaf3_block_0169_k7q2

private theorem goldbach_leaf3_chain_0170_k7q2 : GoldbachOn (10001010002) (13401013402+20000018) :=
  goldbachOn_join (b := 13401013400) (by decide) goldbach_leaf3_chain_0169_k7q2 goldbach_leaf3_block_0170_k7q2

private theorem goldbach_leaf3_chain_0171_k7q2 : GoldbachOn (10001010002) (13421013422+20000018) :=
  goldbachOn_join (b := 13421013420) (by decide) goldbach_leaf3_chain_0170_k7q2 goldbach_leaf3_block_0171_k7q2

private theorem goldbach_leaf3_chain_0172_k7q2 : GoldbachOn (10001010002) (13441013442+20000018) :=
  goldbachOn_join (b := 13441013440) (by decide) goldbach_leaf3_chain_0171_k7q2 goldbach_leaf3_block_0172_k7q2

private theorem goldbach_leaf3_chain_0173_k7q2 : GoldbachOn (10001010002) (13461013462+20000018) :=
  goldbachOn_join (b := 13461013460) (by decide) goldbach_leaf3_chain_0172_k7q2 goldbach_leaf3_block_0173_k7q2

private theorem goldbach_leaf3_chain_0174_k7q2 : GoldbachOn (10001010002) (13481013482+20000018) :=
  goldbachOn_join (b := 13481013480) (by decide) goldbach_leaf3_chain_0173_k7q2 goldbach_leaf3_block_0174_k7q2

private theorem goldbach_leaf3_chain_0175_k7q2 : GoldbachOn (10001010002) (13501013502+20000018) :=
  goldbachOn_join (b := 13501013500) (by decide) goldbach_leaf3_chain_0174_k7q2 goldbach_leaf3_block_0175_k7q2

private theorem goldbach_leaf3_chain_0176_k7q2 : GoldbachOn (10001010002) (13521013522+20000018) :=
  goldbachOn_join (b := 13521013520) (by decide) goldbach_leaf3_chain_0175_k7q2 goldbach_leaf3_block_0176_k7q2

private theorem goldbach_leaf3_chain_0177_k7q2 : GoldbachOn (10001010002) (13541013542+20000018) :=
  goldbachOn_join (b := 13541013540) (by decide) goldbach_leaf3_chain_0176_k7q2 goldbach_leaf3_block_0177_k7q2

private theorem goldbach_leaf3_chain_0178_k7q2 : GoldbachOn (10001010002) (13561013562+20000018) :=
  goldbachOn_join (b := 13561013560) (by decide) goldbach_leaf3_chain_0177_k7q2 goldbach_leaf3_block_0178_k7q2

private theorem goldbach_leaf3_chain_0179_k7q2 : GoldbachOn (10001010002) (13581013582+20000018) :=
  goldbachOn_join (b := 13581013580) (by decide) goldbach_leaf3_chain_0178_k7q2 goldbach_leaf3_block_0179_k7q2

private theorem goldbach_leaf3_chain_0180_k7q2 : GoldbachOn (10001010002) (13601013602+20000018) :=
  goldbachOn_join (b := 13601013600) (by decide) goldbach_leaf3_chain_0179_k7q2 goldbach_leaf3_block_0180_k7q2

private theorem goldbach_leaf3_chain_0181_k7q2 : GoldbachOn (10001010002) (13621013622+20000018) :=
  goldbachOn_join (b := 13621013620) (by decide) goldbach_leaf3_chain_0180_k7q2 goldbach_leaf3_block_0181_k7q2

private theorem goldbach_leaf3_chain_0182_k7q2 : GoldbachOn (10001010002) (13641013642+20000018) :=
  goldbachOn_join (b := 13641013640) (by decide) goldbach_leaf3_chain_0181_k7q2 goldbach_leaf3_block_0182_k7q2

private theorem goldbach_leaf3_chain_0183_k7q2 : GoldbachOn (10001010002) (13661013662+20000018) :=
  goldbachOn_join (b := 13661013660) (by decide) goldbach_leaf3_chain_0182_k7q2 goldbach_leaf3_block_0183_k7q2

private theorem goldbach_leaf3_chain_0184_k7q2 : GoldbachOn (10001010002) (13681013682+20000018) :=
  goldbachOn_join (b := 13681013680) (by decide) goldbach_leaf3_chain_0183_k7q2 goldbach_leaf3_block_0184_k7q2

private theorem goldbach_leaf3_chain_0185_k7q2 : GoldbachOn (10001010002) (13701013702+20000018) :=
  goldbachOn_join (b := 13701013700) (by decide) goldbach_leaf3_chain_0184_k7q2 goldbach_leaf3_block_0185_k7q2

private theorem goldbach_leaf3_chain_0186_k7q2 : GoldbachOn (10001010002) (13721013722+20000018) :=
  goldbachOn_join (b := 13721013720) (by decide) goldbach_leaf3_chain_0185_k7q2 goldbach_leaf3_block_0186_k7q2

private theorem goldbach_leaf3_chain_0187_k7q2 : GoldbachOn (10001010002) (13741013742+20000018) :=
  goldbachOn_join (b := 13741013740) (by decide) goldbach_leaf3_chain_0186_k7q2 goldbach_leaf3_block_0187_k7q2

private theorem goldbach_leaf3_chain_0188_k7q2 : GoldbachOn (10001010002) (13761013762+20000018) :=
  goldbachOn_join (b := 13761013760) (by decide) goldbach_leaf3_chain_0187_k7q2 goldbach_leaf3_block_0188_k7q2

private theorem goldbach_leaf3_chain_0189_k7q2 : GoldbachOn (10001010002) (13781013782+20000018) :=
  goldbachOn_join (b := 13781013780) (by decide) goldbach_leaf3_chain_0188_k7q2 goldbach_leaf3_block_0189_k7q2

private theorem goldbach_leaf3_chain_0190_k7q2 : GoldbachOn (10001010002) (13801013802+20000018) :=
  goldbachOn_join (b := 13801013800) (by decide) goldbach_leaf3_chain_0189_k7q2 goldbach_leaf3_block_0190_k7q2

private theorem goldbach_leaf3_chain_0191_k7q2 : GoldbachOn (10001010002) (13821013822+20000018) :=
  goldbachOn_join (b := 13821013820) (by decide) goldbach_leaf3_chain_0190_k7q2 goldbach_leaf3_block_0191_k7q2

private theorem goldbach_leaf3_chain_0192_k7q2 : GoldbachOn (10001010002) (13841013842+20000018) :=
  goldbachOn_join (b := 13841013840) (by decide) goldbach_leaf3_chain_0191_k7q2 goldbach_leaf3_block_0192_k7q2

private theorem goldbach_leaf3_chain_0193_k7q2 : GoldbachOn (10001010002) (13861013862+20000018) :=
  goldbachOn_join (b := 13861013860) (by decide) goldbach_leaf3_chain_0192_k7q2 goldbach_leaf3_block_0193_k7q2

private theorem goldbach_leaf3_chain_0194_k7q2 : GoldbachOn (10001010002) (13881013882+20000018) :=
  goldbachOn_join (b := 13881013880) (by decide) goldbach_leaf3_chain_0193_k7q2 goldbach_leaf3_block_0194_k7q2

private theorem goldbach_leaf3_chain_0195_k7q2 : GoldbachOn (10001010002) (13901013902+20000018) :=
  goldbachOn_join (b := 13901013900) (by decide) goldbach_leaf3_chain_0194_k7q2 goldbach_leaf3_block_0195_k7q2

private theorem goldbach_leaf3_chain_0196_k7q2 : GoldbachOn (10001010002) (13921013922+20000018) :=
  goldbachOn_join (b := 13921013920) (by decide) goldbach_leaf3_chain_0195_k7q2 goldbach_leaf3_block_0196_k7q2

private theorem goldbach_leaf3_chain_0197_k7q2 : GoldbachOn (10001010002) (13941013942+20000018) :=
  goldbachOn_join (b := 13941013940) (by decide) goldbach_leaf3_chain_0196_k7q2 goldbach_leaf3_block_0197_k7q2

private theorem goldbach_leaf3_chain_0198_k7q2 : GoldbachOn (10001010002) (13961013962+20000018) :=
  goldbachOn_join (b := 13961013960) (by decide) goldbach_leaf3_chain_0197_k7q2 goldbach_leaf3_block_0198_k7q2

private theorem goldbach_leaf3_chain_0199_k7q2 : GoldbachOn (10001010002) (13981013982+20000018) :=
  goldbachOn_join (b := 13981013980) (by decide) goldbach_leaf3_chain_0198_k7q2 goldbach_leaf3_block_0199_k7q2

private theorem goldbach_leaf3_chain_0200_k7q2 : GoldbachOn (10001010002) (14001014002+20000018) :=
  goldbachOn_join (b := 14001014000) (by decide) goldbach_leaf3_chain_0199_k7q2 goldbach_leaf3_block_0200_k7q2

private theorem goldbach_leaf3_chain_0201_k7q2 : GoldbachOn (10001010002) (14021014022+20000018) :=
  goldbachOn_join (b := 14021014020) (by decide) goldbach_leaf3_chain_0200_k7q2 goldbach_leaf3_block_0201_k7q2

private theorem goldbach_leaf3_chain_0202_k7q2 : GoldbachOn (10001010002) (14041014042+20000018) :=
  goldbachOn_join (b := 14041014040) (by decide) goldbach_leaf3_chain_0201_k7q2 goldbach_leaf3_block_0202_k7q2

private theorem goldbach_leaf3_chain_0203_k7q2 : GoldbachOn (10001010002) (14061014062+20000018) :=
  goldbachOn_join (b := 14061014060) (by decide) goldbach_leaf3_chain_0202_k7q2 goldbach_leaf3_block_0203_k7q2

private theorem goldbach_leaf3_chain_0204_k7q2 : GoldbachOn (10001010002) (14081014082+20000018) :=
  goldbachOn_join (b := 14081014080) (by decide) goldbach_leaf3_chain_0203_k7q2 goldbach_leaf3_block_0204_k7q2

private theorem goldbach_leaf3_chain_0205_k7q2 : GoldbachOn (10001010002) (14101014102+20000018) :=
  goldbachOn_join (b := 14101014100) (by decide) goldbach_leaf3_chain_0204_k7q2 goldbach_leaf3_block_0205_k7q2

private theorem goldbach_leaf3_chain_0206_k7q2 : GoldbachOn (10001010002) (14121014122+20000018) :=
  goldbachOn_join (b := 14121014120) (by decide) goldbach_leaf3_chain_0205_k7q2 goldbach_leaf3_block_0206_k7q2

private theorem goldbach_leaf3_chain_0207_k7q2 : GoldbachOn (10001010002) (14141014142+20000018) :=
  goldbachOn_join (b := 14141014140) (by decide) goldbach_leaf3_chain_0206_k7q2 goldbach_leaf3_block_0207_k7q2

private theorem goldbach_leaf3_chain_0208_k7q2 : GoldbachOn (10001010002) (14161014162+20000018) :=
  goldbachOn_join (b := 14161014160) (by decide) goldbach_leaf3_chain_0207_k7q2 goldbach_leaf3_block_0208_k7q2

private theorem goldbach_leaf3_chain_0209_k7q2 : GoldbachOn (10001010002) (14181014182+20000018) :=
  goldbachOn_join (b := 14181014180) (by decide) goldbach_leaf3_chain_0208_k7q2 goldbach_leaf3_block_0209_k7q2

private theorem goldbach_leaf3_chain_0210_k7q2 : GoldbachOn (10001010002) (14201014202+20000018) :=
  goldbachOn_join (b := 14201014200) (by decide) goldbach_leaf3_chain_0209_k7q2 goldbach_leaf3_block_0210_k7q2

private theorem goldbach_leaf3_chain_0211_k7q2 : GoldbachOn (10001010002) (14221014222+20000018) :=
  goldbachOn_join (b := 14221014220) (by decide) goldbach_leaf3_chain_0210_k7q2 goldbach_leaf3_block_0211_k7q2

private theorem goldbach_leaf3_chain_0212_k7q2 : GoldbachOn (10001010002) (14241014242+20000018) :=
  goldbachOn_join (b := 14241014240) (by decide) goldbach_leaf3_chain_0211_k7q2 goldbach_leaf3_block_0212_k7q2

private theorem goldbach_leaf3_chain_0213_k7q2 : GoldbachOn (10001010002) (14261014262+20000018) :=
  goldbachOn_join (b := 14261014260) (by decide) goldbach_leaf3_chain_0212_k7q2 goldbach_leaf3_block_0213_k7q2

private theorem goldbach_leaf3_chain_0214_k7q2 : GoldbachOn (10001010002) (14281014282+20000018) :=
  goldbachOn_join (b := 14281014280) (by decide) goldbach_leaf3_chain_0213_k7q2 goldbach_leaf3_block_0214_k7q2

private theorem goldbach_leaf3_chain_0215_k7q2 : GoldbachOn (10001010002) (14301014302+20000018) :=
  goldbachOn_join (b := 14301014300) (by decide) goldbach_leaf3_chain_0214_k7q2 goldbach_leaf3_block_0215_k7q2

private theorem goldbach_leaf3_chain_0216_k7q2 : GoldbachOn (10001010002) (14321014322+20000018) :=
  goldbachOn_join (b := 14321014320) (by decide) goldbach_leaf3_chain_0215_k7q2 goldbach_leaf3_block_0216_k7q2

private theorem goldbach_leaf3_chain_0217_k7q2 : GoldbachOn (10001010002) (14341014342+20000018) :=
  goldbachOn_join (b := 14341014340) (by decide) goldbach_leaf3_chain_0216_k7q2 goldbach_leaf3_block_0217_k7q2

private theorem goldbach_leaf3_chain_0218_k7q2 : GoldbachOn (10001010002) (14361014362+20000018) :=
  goldbachOn_join (b := 14361014360) (by decide) goldbach_leaf3_chain_0217_k7q2 goldbach_leaf3_block_0218_k7q2

private theorem goldbach_leaf3_chain_0219_k7q2 : GoldbachOn (10001010002) (14381014382+20000018) :=
  goldbachOn_join (b := 14381014380) (by decide) goldbach_leaf3_chain_0218_k7q2 goldbach_leaf3_block_0219_k7q2

private theorem goldbach_leaf3_chain_0220_k7q2 : GoldbachOn (10001010002) (14401014402+20000018) :=
  goldbachOn_join (b := 14401014400) (by decide) goldbach_leaf3_chain_0219_k7q2 goldbach_leaf3_block_0220_k7q2

private theorem goldbach_leaf3_chain_0221_k7q2 : GoldbachOn (10001010002) (14421014422+20000018) :=
  goldbachOn_join (b := 14421014420) (by decide) goldbach_leaf3_chain_0220_k7q2 goldbach_leaf3_block_0221_k7q2

private theorem goldbach_leaf3_chain_0222_k7q2 : GoldbachOn (10001010002) (14441014442+20000018) :=
  goldbachOn_join (b := 14441014440) (by decide) goldbach_leaf3_chain_0221_k7q2 goldbach_leaf3_block_0222_k7q2

private theorem goldbach_leaf3_chain_0223_k7q2 : GoldbachOn (10001010002) (14461014462+20000018) :=
  goldbachOn_join (b := 14461014460) (by decide) goldbach_leaf3_chain_0222_k7q2 goldbach_leaf3_block_0223_k7q2

private theorem goldbach_leaf3_chain_0224_k7q2 : GoldbachOn (10001010002) (14481014482+20000018) :=
  goldbachOn_join (b := 14481014480) (by decide) goldbach_leaf3_chain_0223_k7q2 goldbach_leaf3_block_0224_k7q2

private theorem goldbach_leaf3_chain_0225_k7q2 : GoldbachOn (10001010002) (14501014502+20000018) :=
  goldbachOn_join (b := 14501014500) (by decide) goldbach_leaf3_chain_0224_k7q2 goldbach_leaf3_block_0225_k7q2

private theorem goldbach_leaf3_chain_0226_k7q2 : GoldbachOn (10001010002) (14521014522+20000018) :=
  goldbachOn_join (b := 14521014520) (by decide) goldbach_leaf3_chain_0225_k7q2 goldbach_leaf3_block_0226_k7q2

private theorem goldbach_leaf3_chain_0227_k7q2 : GoldbachOn (10001010002) (14541014542+20000018) :=
  goldbachOn_join (b := 14541014540) (by decide) goldbach_leaf3_chain_0226_k7q2 goldbach_leaf3_block_0227_k7q2

private theorem goldbach_leaf3_chain_0228_k7q2 : GoldbachOn (10001010002) (14561014562+20000018) :=
  goldbachOn_join (b := 14561014560) (by decide) goldbach_leaf3_chain_0227_k7q2 goldbach_leaf3_block_0228_k7q2

private theorem goldbach_leaf3_chain_0229_k7q2 : GoldbachOn (10001010002) (14581014582+20000018) :=
  goldbachOn_join (b := 14581014580) (by decide) goldbach_leaf3_chain_0228_k7q2 goldbach_leaf3_block_0229_k7q2

private theorem goldbach_leaf3_chain_0230_k7q2 : GoldbachOn (10001010002) (14601014602+20000018) :=
  goldbachOn_join (b := 14601014600) (by decide) goldbach_leaf3_chain_0229_k7q2 goldbach_leaf3_block_0230_k7q2

private theorem goldbach_leaf3_chain_0231_k7q2 : GoldbachOn (10001010002) (14621014622+20000018) :=
  goldbachOn_join (b := 14621014620) (by decide) goldbach_leaf3_chain_0230_k7q2 goldbach_leaf3_block_0231_k7q2

private theorem goldbach_leaf3_chain_0232_k7q2 : GoldbachOn (10001010002) (14641014642+20000018) :=
  goldbachOn_join (b := 14641014640) (by decide) goldbach_leaf3_chain_0231_k7q2 goldbach_leaf3_block_0232_k7q2

private theorem goldbach_leaf3_chain_0233_k7q2 : GoldbachOn (10001010002) (14661014662+20000018) :=
  goldbachOn_join (b := 14661014660) (by decide) goldbach_leaf3_chain_0232_k7q2 goldbach_leaf3_block_0233_k7q2

private theorem goldbach_leaf3_chain_0234_k7q2 : GoldbachOn (10001010002) (14681014682+20000018) :=
  goldbachOn_join (b := 14681014680) (by decide) goldbach_leaf3_chain_0233_k7q2 goldbach_leaf3_block_0234_k7q2

private theorem goldbach_leaf3_chain_0235_k7q2 : GoldbachOn (10001010002) (14701014702+20000018) :=
  goldbachOn_join (b := 14701014700) (by decide) goldbach_leaf3_chain_0234_k7q2 goldbach_leaf3_block_0235_k7q2

private theorem goldbach_leaf3_chain_0236_k7q2 : GoldbachOn (10001010002) (14721014722+20000018) :=
  goldbachOn_join (b := 14721014720) (by decide) goldbach_leaf3_chain_0235_k7q2 goldbach_leaf3_block_0236_k7q2

private theorem goldbach_leaf3_chain_0237_k7q2 : GoldbachOn (10001010002) (14741014742+20000018) :=
  goldbachOn_join (b := 14741014740) (by decide) goldbach_leaf3_chain_0236_k7q2 goldbach_leaf3_block_0237_k7q2

private theorem goldbach_leaf3_chain_0238_k7q2 : GoldbachOn (10001010002) (14761014762+20000018) :=
  goldbachOn_join (b := 14761014760) (by decide) goldbach_leaf3_chain_0237_k7q2 goldbach_leaf3_block_0238_k7q2

private theorem goldbach_leaf3_chain_0239_k7q2 : GoldbachOn (10001010002) (14781014782+20000018) :=
  goldbachOn_join (b := 14781014780) (by decide) goldbach_leaf3_chain_0238_k7q2 goldbach_leaf3_block_0239_k7q2

private theorem goldbach_leaf3_chain_0240_k7q2 : GoldbachOn (10001010002) (14801014802+20000018) :=
  goldbachOn_join (b := 14801014800) (by decide) goldbach_leaf3_chain_0239_k7q2 goldbach_leaf3_block_0240_k7q2

private theorem goldbach_leaf3_chain_0241_k7q2 : GoldbachOn (10001010002) (14821014822+20000018) :=
  goldbachOn_join (b := 14821014820) (by decide) goldbach_leaf3_chain_0240_k7q2 goldbach_leaf3_block_0241_k7q2

private theorem goldbach_leaf3_chain_0242_k7q2 : GoldbachOn (10001010002) (14841014842+20000018) :=
  goldbachOn_join (b := 14841014840) (by decide) goldbach_leaf3_chain_0241_k7q2 goldbach_leaf3_block_0242_k7q2

private theorem goldbach_leaf3_chain_0243_k7q2 : GoldbachOn (10001010002) (14861014862+20000018) :=
  goldbachOn_join (b := 14861014860) (by decide) goldbach_leaf3_chain_0242_k7q2 goldbach_leaf3_block_0243_k7q2

private theorem goldbach_leaf3_chain_0244_k7q2 : GoldbachOn (10001010002) (14881014882+20000018) :=
  goldbachOn_join (b := 14881014880) (by decide) goldbach_leaf3_chain_0243_k7q2 goldbach_leaf3_block_0244_k7q2

private theorem goldbach_leaf3_chain_0245_k7q2 : GoldbachOn (10001010002) (14901014902+20000018) :=
  goldbachOn_join (b := 14901014900) (by decide) goldbach_leaf3_chain_0244_k7q2 goldbach_leaf3_block_0245_k7q2

private theorem goldbach_leaf3_chain_0246_k7q2 : GoldbachOn (10001010002) (14921014922+20000018) :=
  goldbachOn_join (b := 14921014920) (by decide) goldbach_leaf3_chain_0245_k7q2 goldbach_leaf3_block_0246_k7q2

private theorem goldbach_leaf3_chain_0247_k7q2 : GoldbachOn (10001010002) (14941014942+20000018) :=
  goldbachOn_join (b := 14941014940) (by decide) goldbach_leaf3_chain_0246_k7q2 goldbach_leaf3_block_0247_k7q2

private theorem goldbach_leaf3_chain_0248_k7q2 : GoldbachOn (10001010002) (14961014962+20000018) :=
  goldbachOn_join (b := 14961014960) (by decide) goldbach_leaf3_chain_0247_k7q2 goldbach_leaf3_block_0248_k7q2

private theorem goldbach_leaf3_chain_0249_k7q2 : GoldbachOn (10001010002) (14981014982+20000018) :=
  goldbachOn_join (b := 14981014980) (by decide) goldbach_leaf3_chain_0248_k7q2 goldbach_leaf3_block_0249_k7q2

theorem goldbach_shift_leaf3_k7q2 : GoldbachOn (10001010002) (14981014982+20000018) := goldbach_leaf3_chain_0249_k7q2
end LeanLab.Ramare1995.Decomp369a
