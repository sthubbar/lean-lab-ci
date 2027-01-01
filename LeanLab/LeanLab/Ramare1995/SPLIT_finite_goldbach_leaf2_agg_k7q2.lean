import LeanLab.DtRS1998.Shift
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c0_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c1_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c2_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c3_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c4_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c5_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c6_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c7_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c8_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c9_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c10_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c11_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c12_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c13_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c14_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf2_c15_k7q2

namespace LeanLab.Ramare1995.Decomp369a
open LeanLab.Verifications.Top50.Bits LeanLab.DtRS1998 LeanLab.Saouter1998

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem goldbach_leaf2_chain_0001_k7q2 : GoldbachOn (5001005002) (5021005022+20000018) :=
  goldbachOn_join (b := 5021005020) (by decide) goldbach_leaf2_block_0000_k7q2 goldbach_leaf2_block_0001_k7q2

private theorem goldbach_leaf2_chain_0002_k7q2 : GoldbachOn (5001005002) (5041005042+20000018) :=
  goldbachOn_join (b := 5041005040) (by decide) goldbach_leaf2_chain_0001_k7q2 goldbach_leaf2_block_0002_k7q2

private theorem goldbach_leaf2_chain_0003_k7q2 : GoldbachOn (5001005002) (5061005062+20000018) :=
  goldbachOn_join (b := 5061005060) (by decide) goldbach_leaf2_chain_0002_k7q2 goldbach_leaf2_block_0003_k7q2

private theorem goldbach_leaf2_chain_0004_k7q2 : GoldbachOn (5001005002) (5081005082+20000018) :=
  goldbachOn_join (b := 5081005080) (by decide) goldbach_leaf2_chain_0003_k7q2 goldbach_leaf2_block_0004_k7q2

private theorem goldbach_leaf2_chain_0005_k7q2 : GoldbachOn (5001005002) (5101005102+20000018) :=
  goldbachOn_join (b := 5101005100) (by decide) goldbach_leaf2_chain_0004_k7q2 goldbach_leaf2_block_0005_k7q2

private theorem goldbach_leaf2_chain_0006_k7q2 : GoldbachOn (5001005002) (5121005122+20000018) :=
  goldbachOn_join (b := 5121005120) (by decide) goldbach_leaf2_chain_0005_k7q2 goldbach_leaf2_block_0006_k7q2

private theorem goldbach_leaf2_chain_0007_k7q2 : GoldbachOn (5001005002) (5141005142+20000018) :=
  goldbachOn_join (b := 5141005140) (by decide) goldbach_leaf2_chain_0006_k7q2 goldbach_leaf2_block_0007_k7q2

private theorem goldbach_leaf2_chain_0008_k7q2 : GoldbachOn (5001005002) (5161005162+20000018) :=
  goldbachOn_join (b := 5161005160) (by decide) goldbach_leaf2_chain_0007_k7q2 goldbach_leaf2_block_0008_k7q2

private theorem goldbach_leaf2_chain_0009_k7q2 : GoldbachOn (5001005002) (5181005182+20000018) :=
  goldbachOn_join (b := 5181005180) (by decide) goldbach_leaf2_chain_0008_k7q2 goldbach_leaf2_block_0009_k7q2

private theorem goldbach_leaf2_chain_0010_k7q2 : GoldbachOn (5001005002) (5201005202+20000018) :=
  goldbachOn_join (b := 5201005200) (by decide) goldbach_leaf2_chain_0009_k7q2 goldbach_leaf2_block_0010_k7q2

private theorem goldbach_leaf2_chain_0011_k7q2 : GoldbachOn (5001005002) (5221005222+20000018) :=
  goldbachOn_join (b := 5221005220) (by decide) goldbach_leaf2_chain_0010_k7q2 goldbach_leaf2_block_0011_k7q2

private theorem goldbach_leaf2_chain_0012_k7q2 : GoldbachOn (5001005002) (5241005242+20000018) :=
  goldbachOn_join (b := 5241005240) (by decide) goldbach_leaf2_chain_0011_k7q2 goldbach_leaf2_block_0012_k7q2

private theorem goldbach_leaf2_chain_0013_k7q2 : GoldbachOn (5001005002) (5261005262+20000018) :=
  goldbachOn_join (b := 5261005260) (by decide) goldbach_leaf2_chain_0012_k7q2 goldbach_leaf2_block_0013_k7q2

private theorem goldbach_leaf2_chain_0014_k7q2 : GoldbachOn (5001005002) (5281005282+20000018) :=
  goldbachOn_join (b := 5281005280) (by decide) goldbach_leaf2_chain_0013_k7q2 goldbach_leaf2_block_0014_k7q2

private theorem goldbach_leaf2_chain_0015_k7q2 : GoldbachOn (5001005002) (5301005302+20000018) :=
  goldbachOn_join (b := 5301005300) (by decide) goldbach_leaf2_chain_0014_k7q2 goldbach_leaf2_block_0015_k7q2

private theorem goldbach_leaf2_chain_0016_k7q2 : GoldbachOn (5001005002) (5321005322+20000018) :=
  goldbachOn_join (b := 5321005320) (by decide) goldbach_leaf2_chain_0015_k7q2 goldbach_leaf2_block_0016_k7q2

private theorem goldbach_leaf2_chain_0017_k7q2 : GoldbachOn (5001005002) (5341005342+20000018) :=
  goldbachOn_join (b := 5341005340) (by decide) goldbach_leaf2_chain_0016_k7q2 goldbach_leaf2_block_0017_k7q2

private theorem goldbach_leaf2_chain_0018_k7q2 : GoldbachOn (5001005002) (5361005362+20000018) :=
  goldbachOn_join (b := 5361005360) (by decide) goldbach_leaf2_chain_0017_k7q2 goldbach_leaf2_block_0018_k7q2

private theorem goldbach_leaf2_chain_0019_k7q2 : GoldbachOn (5001005002) (5381005382+20000018) :=
  goldbachOn_join (b := 5381005380) (by decide) goldbach_leaf2_chain_0018_k7q2 goldbach_leaf2_block_0019_k7q2

private theorem goldbach_leaf2_chain_0020_k7q2 : GoldbachOn (5001005002) (5401005402+20000018) :=
  goldbachOn_join (b := 5401005400) (by decide) goldbach_leaf2_chain_0019_k7q2 goldbach_leaf2_block_0020_k7q2

private theorem goldbach_leaf2_chain_0021_k7q2 : GoldbachOn (5001005002) (5421005422+20000018) :=
  goldbachOn_join (b := 5421005420) (by decide) goldbach_leaf2_chain_0020_k7q2 goldbach_leaf2_block_0021_k7q2

private theorem goldbach_leaf2_chain_0022_k7q2 : GoldbachOn (5001005002) (5441005442+20000018) :=
  goldbachOn_join (b := 5441005440) (by decide) goldbach_leaf2_chain_0021_k7q2 goldbach_leaf2_block_0022_k7q2

private theorem goldbach_leaf2_chain_0023_k7q2 : GoldbachOn (5001005002) (5461005462+20000018) :=
  goldbachOn_join (b := 5461005460) (by decide) goldbach_leaf2_chain_0022_k7q2 goldbach_leaf2_block_0023_k7q2

private theorem goldbach_leaf2_chain_0024_k7q2 : GoldbachOn (5001005002) (5481005482+20000018) :=
  goldbachOn_join (b := 5481005480) (by decide) goldbach_leaf2_chain_0023_k7q2 goldbach_leaf2_block_0024_k7q2

private theorem goldbach_leaf2_chain_0025_k7q2 : GoldbachOn (5001005002) (5501005502+20000018) :=
  goldbachOn_join (b := 5501005500) (by decide) goldbach_leaf2_chain_0024_k7q2 goldbach_leaf2_block_0025_k7q2

private theorem goldbach_leaf2_chain_0026_k7q2 : GoldbachOn (5001005002) (5521005522+20000018) :=
  goldbachOn_join (b := 5521005520) (by decide) goldbach_leaf2_chain_0025_k7q2 goldbach_leaf2_block_0026_k7q2

private theorem goldbach_leaf2_chain_0027_k7q2 : GoldbachOn (5001005002) (5541005542+20000018) :=
  goldbachOn_join (b := 5541005540) (by decide) goldbach_leaf2_chain_0026_k7q2 goldbach_leaf2_block_0027_k7q2

private theorem goldbach_leaf2_chain_0028_k7q2 : GoldbachOn (5001005002) (5561005562+20000018) :=
  goldbachOn_join (b := 5561005560) (by decide) goldbach_leaf2_chain_0027_k7q2 goldbach_leaf2_block_0028_k7q2

private theorem goldbach_leaf2_chain_0029_k7q2 : GoldbachOn (5001005002) (5581005582+20000018) :=
  goldbachOn_join (b := 5581005580) (by decide) goldbach_leaf2_chain_0028_k7q2 goldbach_leaf2_block_0029_k7q2

private theorem goldbach_leaf2_chain_0030_k7q2 : GoldbachOn (5001005002) (5601005602+20000018) :=
  goldbachOn_join (b := 5601005600) (by decide) goldbach_leaf2_chain_0029_k7q2 goldbach_leaf2_block_0030_k7q2

private theorem goldbach_leaf2_chain_0031_k7q2 : GoldbachOn (5001005002) (5621005622+20000018) :=
  goldbachOn_join (b := 5621005620) (by decide) goldbach_leaf2_chain_0030_k7q2 goldbach_leaf2_block_0031_k7q2

private theorem goldbach_leaf2_chain_0032_k7q2 : GoldbachOn (5001005002) (5641005642+20000018) :=
  goldbachOn_join (b := 5641005640) (by decide) goldbach_leaf2_chain_0031_k7q2 goldbach_leaf2_block_0032_k7q2

private theorem goldbach_leaf2_chain_0033_k7q2 : GoldbachOn (5001005002) (5661005662+20000018) :=
  goldbachOn_join (b := 5661005660) (by decide) goldbach_leaf2_chain_0032_k7q2 goldbach_leaf2_block_0033_k7q2

private theorem goldbach_leaf2_chain_0034_k7q2 : GoldbachOn (5001005002) (5681005682+20000018) :=
  goldbachOn_join (b := 5681005680) (by decide) goldbach_leaf2_chain_0033_k7q2 goldbach_leaf2_block_0034_k7q2

private theorem goldbach_leaf2_chain_0035_k7q2 : GoldbachOn (5001005002) (5701005702+20000018) :=
  goldbachOn_join (b := 5701005700) (by decide) goldbach_leaf2_chain_0034_k7q2 goldbach_leaf2_block_0035_k7q2

private theorem goldbach_leaf2_chain_0036_k7q2 : GoldbachOn (5001005002) (5721005722+20000018) :=
  goldbachOn_join (b := 5721005720) (by decide) goldbach_leaf2_chain_0035_k7q2 goldbach_leaf2_block_0036_k7q2

private theorem goldbach_leaf2_chain_0037_k7q2 : GoldbachOn (5001005002) (5741005742+20000018) :=
  goldbachOn_join (b := 5741005740) (by decide) goldbach_leaf2_chain_0036_k7q2 goldbach_leaf2_block_0037_k7q2

private theorem goldbach_leaf2_chain_0038_k7q2 : GoldbachOn (5001005002) (5761005762+20000018) :=
  goldbachOn_join (b := 5761005760) (by decide) goldbach_leaf2_chain_0037_k7q2 goldbach_leaf2_block_0038_k7q2

private theorem goldbach_leaf2_chain_0039_k7q2 : GoldbachOn (5001005002) (5781005782+20000018) :=
  goldbachOn_join (b := 5781005780) (by decide) goldbach_leaf2_chain_0038_k7q2 goldbach_leaf2_block_0039_k7q2

private theorem goldbach_leaf2_chain_0040_k7q2 : GoldbachOn (5001005002) (5801005802+20000018) :=
  goldbachOn_join (b := 5801005800) (by decide) goldbach_leaf2_chain_0039_k7q2 goldbach_leaf2_block_0040_k7q2

private theorem goldbach_leaf2_chain_0041_k7q2 : GoldbachOn (5001005002) (5821005822+20000018) :=
  goldbachOn_join (b := 5821005820) (by decide) goldbach_leaf2_chain_0040_k7q2 goldbach_leaf2_block_0041_k7q2

private theorem goldbach_leaf2_chain_0042_k7q2 : GoldbachOn (5001005002) (5841005842+20000018) :=
  goldbachOn_join (b := 5841005840) (by decide) goldbach_leaf2_chain_0041_k7q2 goldbach_leaf2_block_0042_k7q2

private theorem goldbach_leaf2_chain_0043_k7q2 : GoldbachOn (5001005002) (5861005862+20000018) :=
  goldbachOn_join (b := 5861005860) (by decide) goldbach_leaf2_chain_0042_k7q2 goldbach_leaf2_block_0043_k7q2

private theorem goldbach_leaf2_chain_0044_k7q2 : GoldbachOn (5001005002) (5881005882+20000018) :=
  goldbachOn_join (b := 5881005880) (by decide) goldbach_leaf2_chain_0043_k7q2 goldbach_leaf2_block_0044_k7q2

private theorem goldbach_leaf2_chain_0045_k7q2 : GoldbachOn (5001005002) (5901005902+20000018) :=
  goldbachOn_join (b := 5901005900) (by decide) goldbach_leaf2_chain_0044_k7q2 goldbach_leaf2_block_0045_k7q2

private theorem goldbach_leaf2_chain_0046_k7q2 : GoldbachOn (5001005002) (5921005922+20000018) :=
  goldbachOn_join (b := 5921005920) (by decide) goldbach_leaf2_chain_0045_k7q2 goldbach_leaf2_block_0046_k7q2

private theorem goldbach_leaf2_chain_0047_k7q2 : GoldbachOn (5001005002) (5941005942+20000018) :=
  goldbachOn_join (b := 5941005940) (by decide) goldbach_leaf2_chain_0046_k7q2 goldbach_leaf2_block_0047_k7q2

private theorem goldbach_leaf2_chain_0048_k7q2 : GoldbachOn (5001005002) (5961005962+20000018) :=
  goldbachOn_join (b := 5961005960) (by decide) goldbach_leaf2_chain_0047_k7q2 goldbach_leaf2_block_0048_k7q2

private theorem goldbach_leaf2_chain_0049_k7q2 : GoldbachOn (5001005002) (5981005982+20000018) :=
  goldbachOn_join (b := 5981005980) (by decide) goldbach_leaf2_chain_0048_k7q2 goldbach_leaf2_block_0049_k7q2

private theorem goldbach_leaf2_chain_0050_k7q2 : GoldbachOn (5001005002) (6001006002+20000018) :=
  goldbachOn_join (b := 6001006000) (by decide) goldbach_leaf2_chain_0049_k7q2 goldbach_leaf2_block_0050_k7q2

private theorem goldbach_leaf2_chain_0051_k7q2 : GoldbachOn (5001005002) (6021006022+20000018) :=
  goldbachOn_join (b := 6021006020) (by decide) goldbach_leaf2_chain_0050_k7q2 goldbach_leaf2_block_0051_k7q2

private theorem goldbach_leaf2_chain_0052_k7q2 : GoldbachOn (5001005002) (6041006042+20000018) :=
  goldbachOn_join (b := 6041006040) (by decide) goldbach_leaf2_chain_0051_k7q2 goldbach_leaf2_block_0052_k7q2

private theorem goldbach_leaf2_chain_0053_k7q2 : GoldbachOn (5001005002) (6061006062+20000018) :=
  goldbachOn_join (b := 6061006060) (by decide) goldbach_leaf2_chain_0052_k7q2 goldbach_leaf2_block_0053_k7q2

private theorem goldbach_leaf2_chain_0054_k7q2 : GoldbachOn (5001005002) (6081006082+20000018) :=
  goldbachOn_join (b := 6081006080) (by decide) goldbach_leaf2_chain_0053_k7q2 goldbach_leaf2_block_0054_k7q2

private theorem goldbach_leaf2_chain_0055_k7q2 : GoldbachOn (5001005002) (6101006102+20000018) :=
  goldbachOn_join (b := 6101006100) (by decide) goldbach_leaf2_chain_0054_k7q2 goldbach_leaf2_block_0055_k7q2

private theorem goldbach_leaf2_chain_0056_k7q2 : GoldbachOn (5001005002) (6121006122+20000018) :=
  goldbachOn_join (b := 6121006120) (by decide) goldbach_leaf2_chain_0055_k7q2 goldbach_leaf2_block_0056_k7q2

private theorem goldbach_leaf2_chain_0057_k7q2 : GoldbachOn (5001005002) (6141006142+20000018) :=
  goldbachOn_join (b := 6141006140) (by decide) goldbach_leaf2_chain_0056_k7q2 goldbach_leaf2_block_0057_k7q2

private theorem goldbach_leaf2_chain_0058_k7q2 : GoldbachOn (5001005002) (6161006162+20000018) :=
  goldbachOn_join (b := 6161006160) (by decide) goldbach_leaf2_chain_0057_k7q2 goldbach_leaf2_block_0058_k7q2

private theorem goldbach_leaf2_chain_0059_k7q2 : GoldbachOn (5001005002) (6181006182+20000018) :=
  goldbachOn_join (b := 6181006180) (by decide) goldbach_leaf2_chain_0058_k7q2 goldbach_leaf2_block_0059_k7q2

private theorem goldbach_leaf2_chain_0060_k7q2 : GoldbachOn (5001005002) (6201006202+20000018) :=
  goldbachOn_join (b := 6201006200) (by decide) goldbach_leaf2_chain_0059_k7q2 goldbach_leaf2_block_0060_k7q2

private theorem goldbach_leaf2_chain_0061_k7q2 : GoldbachOn (5001005002) (6221006222+20000018) :=
  goldbachOn_join (b := 6221006220) (by decide) goldbach_leaf2_chain_0060_k7q2 goldbach_leaf2_block_0061_k7q2

private theorem goldbach_leaf2_chain_0062_k7q2 : GoldbachOn (5001005002) (6241006242+20000018) :=
  goldbachOn_join (b := 6241006240) (by decide) goldbach_leaf2_chain_0061_k7q2 goldbach_leaf2_block_0062_k7q2

private theorem goldbach_leaf2_chain_0063_k7q2 : GoldbachOn (5001005002) (6261006262+20000018) :=
  goldbachOn_join (b := 6261006260) (by decide) goldbach_leaf2_chain_0062_k7q2 goldbach_leaf2_block_0063_k7q2

private theorem goldbach_leaf2_chain_0064_k7q2 : GoldbachOn (5001005002) (6281006282+20000018) :=
  goldbachOn_join (b := 6281006280) (by decide) goldbach_leaf2_chain_0063_k7q2 goldbach_leaf2_block_0064_k7q2

private theorem goldbach_leaf2_chain_0065_k7q2 : GoldbachOn (5001005002) (6301006302+20000018) :=
  goldbachOn_join (b := 6301006300) (by decide) goldbach_leaf2_chain_0064_k7q2 goldbach_leaf2_block_0065_k7q2

private theorem goldbach_leaf2_chain_0066_k7q2 : GoldbachOn (5001005002) (6321006322+20000018) :=
  goldbachOn_join (b := 6321006320) (by decide) goldbach_leaf2_chain_0065_k7q2 goldbach_leaf2_block_0066_k7q2

private theorem goldbach_leaf2_chain_0067_k7q2 : GoldbachOn (5001005002) (6341006342+20000018) :=
  goldbachOn_join (b := 6341006340) (by decide) goldbach_leaf2_chain_0066_k7q2 goldbach_leaf2_block_0067_k7q2

private theorem goldbach_leaf2_chain_0068_k7q2 : GoldbachOn (5001005002) (6361006362+20000018) :=
  goldbachOn_join (b := 6361006360) (by decide) goldbach_leaf2_chain_0067_k7q2 goldbach_leaf2_block_0068_k7q2

private theorem goldbach_leaf2_chain_0069_k7q2 : GoldbachOn (5001005002) (6381006382+20000018) :=
  goldbachOn_join (b := 6381006380) (by decide) goldbach_leaf2_chain_0068_k7q2 goldbach_leaf2_block_0069_k7q2

private theorem goldbach_leaf2_chain_0070_k7q2 : GoldbachOn (5001005002) (6401006402+20000018) :=
  goldbachOn_join (b := 6401006400) (by decide) goldbach_leaf2_chain_0069_k7q2 goldbach_leaf2_block_0070_k7q2

private theorem goldbach_leaf2_chain_0071_k7q2 : GoldbachOn (5001005002) (6421006422+20000018) :=
  goldbachOn_join (b := 6421006420) (by decide) goldbach_leaf2_chain_0070_k7q2 goldbach_leaf2_block_0071_k7q2

private theorem goldbach_leaf2_chain_0072_k7q2 : GoldbachOn (5001005002) (6441006442+20000018) :=
  goldbachOn_join (b := 6441006440) (by decide) goldbach_leaf2_chain_0071_k7q2 goldbach_leaf2_block_0072_k7q2

private theorem goldbach_leaf2_chain_0073_k7q2 : GoldbachOn (5001005002) (6461006462+20000018) :=
  goldbachOn_join (b := 6461006460) (by decide) goldbach_leaf2_chain_0072_k7q2 goldbach_leaf2_block_0073_k7q2

private theorem goldbach_leaf2_chain_0074_k7q2 : GoldbachOn (5001005002) (6481006482+20000018) :=
  goldbachOn_join (b := 6481006480) (by decide) goldbach_leaf2_chain_0073_k7q2 goldbach_leaf2_block_0074_k7q2

private theorem goldbach_leaf2_chain_0075_k7q2 : GoldbachOn (5001005002) (6501006502+20000018) :=
  goldbachOn_join (b := 6501006500) (by decide) goldbach_leaf2_chain_0074_k7q2 goldbach_leaf2_block_0075_k7q2

private theorem goldbach_leaf2_chain_0076_k7q2 : GoldbachOn (5001005002) (6521006522+20000018) :=
  goldbachOn_join (b := 6521006520) (by decide) goldbach_leaf2_chain_0075_k7q2 goldbach_leaf2_block_0076_k7q2

private theorem goldbach_leaf2_chain_0077_k7q2 : GoldbachOn (5001005002) (6541006542+20000018) :=
  goldbachOn_join (b := 6541006540) (by decide) goldbach_leaf2_chain_0076_k7q2 goldbach_leaf2_block_0077_k7q2

private theorem goldbach_leaf2_chain_0078_k7q2 : GoldbachOn (5001005002) (6561006562+20000018) :=
  goldbachOn_join (b := 6561006560) (by decide) goldbach_leaf2_chain_0077_k7q2 goldbach_leaf2_block_0078_k7q2

private theorem goldbach_leaf2_chain_0079_k7q2 : GoldbachOn (5001005002) (6581006582+20000018) :=
  goldbachOn_join (b := 6581006580) (by decide) goldbach_leaf2_chain_0078_k7q2 goldbach_leaf2_block_0079_k7q2

private theorem goldbach_leaf2_chain_0080_k7q2 : GoldbachOn (5001005002) (6601006602+20000018) :=
  goldbachOn_join (b := 6601006600) (by decide) goldbach_leaf2_chain_0079_k7q2 goldbach_leaf2_block_0080_k7q2

private theorem goldbach_leaf2_chain_0081_k7q2 : GoldbachOn (5001005002) (6621006622+20000018) :=
  goldbachOn_join (b := 6621006620) (by decide) goldbach_leaf2_chain_0080_k7q2 goldbach_leaf2_block_0081_k7q2

private theorem goldbach_leaf2_chain_0082_k7q2 : GoldbachOn (5001005002) (6641006642+20000018) :=
  goldbachOn_join (b := 6641006640) (by decide) goldbach_leaf2_chain_0081_k7q2 goldbach_leaf2_block_0082_k7q2

private theorem goldbach_leaf2_chain_0083_k7q2 : GoldbachOn (5001005002) (6661006662+20000018) :=
  goldbachOn_join (b := 6661006660) (by decide) goldbach_leaf2_chain_0082_k7q2 goldbach_leaf2_block_0083_k7q2

private theorem goldbach_leaf2_chain_0084_k7q2 : GoldbachOn (5001005002) (6681006682+20000018) :=
  goldbachOn_join (b := 6681006680) (by decide) goldbach_leaf2_chain_0083_k7q2 goldbach_leaf2_block_0084_k7q2

private theorem goldbach_leaf2_chain_0085_k7q2 : GoldbachOn (5001005002) (6701006702+20000018) :=
  goldbachOn_join (b := 6701006700) (by decide) goldbach_leaf2_chain_0084_k7q2 goldbach_leaf2_block_0085_k7q2

private theorem goldbach_leaf2_chain_0086_k7q2 : GoldbachOn (5001005002) (6721006722+20000018) :=
  goldbachOn_join (b := 6721006720) (by decide) goldbach_leaf2_chain_0085_k7q2 goldbach_leaf2_block_0086_k7q2

private theorem goldbach_leaf2_chain_0087_k7q2 : GoldbachOn (5001005002) (6741006742+20000018) :=
  goldbachOn_join (b := 6741006740) (by decide) goldbach_leaf2_chain_0086_k7q2 goldbach_leaf2_block_0087_k7q2

private theorem goldbach_leaf2_chain_0088_k7q2 : GoldbachOn (5001005002) (6761006762+20000018) :=
  goldbachOn_join (b := 6761006760) (by decide) goldbach_leaf2_chain_0087_k7q2 goldbach_leaf2_block_0088_k7q2

private theorem goldbach_leaf2_chain_0089_k7q2 : GoldbachOn (5001005002) (6781006782+20000018) :=
  goldbachOn_join (b := 6781006780) (by decide) goldbach_leaf2_chain_0088_k7q2 goldbach_leaf2_block_0089_k7q2

private theorem goldbach_leaf2_chain_0090_k7q2 : GoldbachOn (5001005002) (6801006802+20000018) :=
  goldbachOn_join (b := 6801006800) (by decide) goldbach_leaf2_chain_0089_k7q2 goldbach_leaf2_block_0090_k7q2

private theorem goldbach_leaf2_chain_0091_k7q2 : GoldbachOn (5001005002) (6821006822+20000018) :=
  goldbachOn_join (b := 6821006820) (by decide) goldbach_leaf2_chain_0090_k7q2 goldbach_leaf2_block_0091_k7q2

private theorem goldbach_leaf2_chain_0092_k7q2 : GoldbachOn (5001005002) (6841006842+20000018) :=
  goldbachOn_join (b := 6841006840) (by decide) goldbach_leaf2_chain_0091_k7q2 goldbach_leaf2_block_0092_k7q2

private theorem goldbach_leaf2_chain_0093_k7q2 : GoldbachOn (5001005002) (6861006862+20000018) :=
  goldbachOn_join (b := 6861006860) (by decide) goldbach_leaf2_chain_0092_k7q2 goldbach_leaf2_block_0093_k7q2

private theorem goldbach_leaf2_chain_0094_k7q2 : GoldbachOn (5001005002) (6881006882+20000018) :=
  goldbachOn_join (b := 6881006880) (by decide) goldbach_leaf2_chain_0093_k7q2 goldbach_leaf2_block_0094_k7q2

private theorem goldbach_leaf2_chain_0095_k7q2 : GoldbachOn (5001005002) (6901006902+20000018) :=
  goldbachOn_join (b := 6901006900) (by decide) goldbach_leaf2_chain_0094_k7q2 goldbach_leaf2_block_0095_k7q2

private theorem goldbach_leaf2_chain_0096_k7q2 : GoldbachOn (5001005002) (6921006922+20000018) :=
  goldbachOn_join (b := 6921006920) (by decide) goldbach_leaf2_chain_0095_k7q2 goldbach_leaf2_block_0096_k7q2

private theorem goldbach_leaf2_chain_0097_k7q2 : GoldbachOn (5001005002) (6941006942+20000018) :=
  goldbachOn_join (b := 6941006940) (by decide) goldbach_leaf2_chain_0096_k7q2 goldbach_leaf2_block_0097_k7q2

private theorem goldbach_leaf2_chain_0098_k7q2 : GoldbachOn (5001005002) (6961006962+20000018) :=
  goldbachOn_join (b := 6961006960) (by decide) goldbach_leaf2_chain_0097_k7q2 goldbach_leaf2_block_0098_k7q2

private theorem goldbach_leaf2_chain_0099_k7q2 : GoldbachOn (5001005002) (6981006982+20000018) :=
  goldbachOn_join (b := 6981006980) (by decide) goldbach_leaf2_chain_0098_k7q2 goldbach_leaf2_block_0099_k7q2

private theorem goldbach_leaf2_chain_0100_k7q2 : GoldbachOn (5001005002) (7001007002+20000018) :=
  goldbachOn_join (b := 7001007000) (by decide) goldbach_leaf2_chain_0099_k7q2 goldbach_leaf2_block_0100_k7q2

private theorem goldbach_leaf2_chain_0101_k7q2 : GoldbachOn (5001005002) (7021007022+20000018) :=
  goldbachOn_join (b := 7021007020) (by decide) goldbach_leaf2_chain_0100_k7q2 goldbach_leaf2_block_0101_k7q2

private theorem goldbach_leaf2_chain_0102_k7q2 : GoldbachOn (5001005002) (7041007042+20000018) :=
  goldbachOn_join (b := 7041007040) (by decide) goldbach_leaf2_chain_0101_k7q2 goldbach_leaf2_block_0102_k7q2

private theorem goldbach_leaf2_chain_0103_k7q2 : GoldbachOn (5001005002) (7061007062+20000018) :=
  goldbachOn_join (b := 7061007060) (by decide) goldbach_leaf2_chain_0102_k7q2 goldbach_leaf2_block_0103_k7q2

private theorem goldbach_leaf2_chain_0104_k7q2 : GoldbachOn (5001005002) (7081007082+20000018) :=
  goldbachOn_join (b := 7081007080) (by decide) goldbach_leaf2_chain_0103_k7q2 goldbach_leaf2_block_0104_k7q2

private theorem goldbach_leaf2_chain_0105_k7q2 : GoldbachOn (5001005002) (7101007102+20000018) :=
  goldbachOn_join (b := 7101007100) (by decide) goldbach_leaf2_chain_0104_k7q2 goldbach_leaf2_block_0105_k7q2

private theorem goldbach_leaf2_chain_0106_k7q2 : GoldbachOn (5001005002) (7121007122+20000018) :=
  goldbachOn_join (b := 7121007120) (by decide) goldbach_leaf2_chain_0105_k7q2 goldbach_leaf2_block_0106_k7q2

private theorem goldbach_leaf2_chain_0107_k7q2 : GoldbachOn (5001005002) (7141007142+20000018) :=
  goldbachOn_join (b := 7141007140) (by decide) goldbach_leaf2_chain_0106_k7q2 goldbach_leaf2_block_0107_k7q2

private theorem goldbach_leaf2_chain_0108_k7q2 : GoldbachOn (5001005002) (7161007162+20000018) :=
  goldbachOn_join (b := 7161007160) (by decide) goldbach_leaf2_chain_0107_k7q2 goldbach_leaf2_block_0108_k7q2

private theorem goldbach_leaf2_chain_0109_k7q2 : GoldbachOn (5001005002) (7181007182+20000018) :=
  goldbachOn_join (b := 7181007180) (by decide) goldbach_leaf2_chain_0108_k7q2 goldbach_leaf2_block_0109_k7q2

private theorem goldbach_leaf2_chain_0110_k7q2 : GoldbachOn (5001005002) (7201007202+20000018) :=
  goldbachOn_join (b := 7201007200) (by decide) goldbach_leaf2_chain_0109_k7q2 goldbach_leaf2_block_0110_k7q2

private theorem goldbach_leaf2_chain_0111_k7q2 : GoldbachOn (5001005002) (7221007222+20000018) :=
  goldbachOn_join (b := 7221007220) (by decide) goldbach_leaf2_chain_0110_k7q2 goldbach_leaf2_block_0111_k7q2

private theorem goldbach_leaf2_chain_0112_k7q2 : GoldbachOn (5001005002) (7241007242+20000018) :=
  goldbachOn_join (b := 7241007240) (by decide) goldbach_leaf2_chain_0111_k7q2 goldbach_leaf2_block_0112_k7q2

private theorem goldbach_leaf2_chain_0113_k7q2 : GoldbachOn (5001005002) (7261007262+20000018) :=
  goldbachOn_join (b := 7261007260) (by decide) goldbach_leaf2_chain_0112_k7q2 goldbach_leaf2_block_0113_k7q2

private theorem goldbach_leaf2_chain_0114_k7q2 : GoldbachOn (5001005002) (7281007282+20000018) :=
  goldbachOn_join (b := 7281007280) (by decide) goldbach_leaf2_chain_0113_k7q2 goldbach_leaf2_block_0114_k7q2

private theorem goldbach_leaf2_chain_0115_k7q2 : GoldbachOn (5001005002) (7301007302+20000018) :=
  goldbachOn_join (b := 7301007300) (by decide) goldbach_leaf2_chain_0114_k7q2 goldbach_leaf2_block_0115_k7q2

private theorem goldbach_leaf2_chain_0116_k7q2 : GoldbachOn (5001005002) (7321007322+20000018) :=
  goldbachOn_join (b := 7321007320) (by decide) goldbach_leaf2_chain_0115_k7q2 goldbach_leaf2_block_0116_k7q2

private theorem goldbach_leaf2_chain_0117_k7q2 : GoldbachOn (5001005002) (7341007342+20000018) :=
  goldbachOn_join (b := 7341007340) (by decide) goldbach_leaf2_chain_0116_k7q2 goldbach_leaf2_block_0117_k7q2

private theorem goldbach_leaf2_chain_0118_k7q2 : GoldbachOn (5001005002) (7361007362+20000018) :=
  goldbachOn_join (b := 7361007360) (by decide) goldbach_leaf2_chain_0117_k7q2 goldbach_leaf2_block_0118_k7q2

private theorem goldbach_leaf2_chain_0119_k7q2 : GoldbachOn (5001005002) (7381007382+20000018) :=
  goldbachOn_join (b := 7381007380) (by decide) goldbach_leaf2_chain_0118_k7q2 goldbach_leaf2_block_0119_k7q2

private theorem goldbach_leaf2_chain_0120_k7q2 : GoldbachOn (5001005002) (7401007402+20000018) :=
  goldbachOn_join (b := 7401007400) (by decide) goldbach_leaf2_chain_0119_k7q2 goldbach_leaf2_block_0120_k7q2

private theorem goldbach_leaf2_chain_0121_k7q2 : GoldbachOn (5001005002) (7421007422+20000018) :=
  goldbachOn_join (b := 7421007420) (by decide) goldbach_leaf2_chain_0120_k7q2 goldbach_leaf2_block_0121_k7q2

private theorem goldbach_leaf2_chain_0122_k7q2 : GoldbachOn (5001005002) (7441007442+20000018) :=
  goldbachOn_join (b := 7441007440) (by decide) goldbach_leaf2_chain_0121_k7q2 goldbach_leaf2_block_0122_k7q2

private theorem goldbach_leaf2_chain_0123_k7q2 : GoldbachOn (5001005002) (7461007462+20000018) :=
  goldbachOn_join (b := 7461007460) (by decide) goldbach_leaf2_chain_0122_k7q2 goldbach_leaf2_block_0123_k7q2

private theorem goldbach_leaf2_chain_0124_k7q2 : GoldbachOn (5001005002) (7481007482+20000018) :=
  goldbachOn_join (b := 7481007480) (by decide) goldbach_leaf2_chain_0123_k7q2 goldbach_leaf2_block_0124_k7q2

private theorem goldbach_leaf2_chain_0125_k7q2 : GoldbachOn (5001005002) (7501007502+20000018) :=
  goldbachOn_join (b := 7501007500) (by decide) goldbach_leaf2_chain_0124_k7q2 goldbach_leaf2_block_0125_k7q2

private theorem goldbach_leaf2_chain_0126_k7q2 : GoldbachOn (5001005002) (7521007522+20000018) :=
  goldbachOn_join (b := 7521007520) (by decide) goldbach_leaf2_chain_0125_k7q2 goldbach_leaf2_block_0126_k7q2

private theorem goldbach_leaf2_chain_0127_k7q2 : GoldbachOn (5001005002) (7541007542+20000018) :=
  goldbachOn_join (b := 7541007540) (by decide) goldbach_leaf2_chain_0126_k7q2 goldbach_leaf2_block_0127_k7q2

private theorem goldbach_leaf2_chain_0128_k7q2 : GoldbachOn (5001005002) (7561007562+20000018) :=
  goldbachOn_join (b := 7561007560) (by decide) goldbach_leaf2_chain_0127_k7q2 goldbach_leaf2_block_0128_k7q2

private theorem goldbach_leaf2_chain_0129_k7q2 : GoldbachOn (5001005002) (7581007582+20000018) :=
  goldbachOn_join (b := 7581007580) (by decide) goldbach_leaf2_chain_0128_k7q2 goldbach_leaf2_block_0129_k7q2

private theorem goldbach_leaf2_chain_0130_k7q2 : GoldbachOn (5001005002) (7601007602+20000018) :=
  goldbachOn_join (b := 7601007600) (by decide) goldbach_leaf2_chain_0129_k7q2 goldbach_leaf2_block_0130_k7q2

private theorem goldbach_leaf2_chain_0131_k7q2 : GoldbachOn (5001005002) (7621007622+20000018) :=
  goldbachOn_join (b := 7621007620) (by decide) goldbach_leaf2_chain_0130_k7q2 goldbach_leaf2_block_0131_k7q2

private theorem goldbach_leaf2_chain_0132_k7q2 : GoldbachOn (5001005002) (7641007642+20000018) :=
  goldbachOn_join (b := 7641007640) (by decide) goldbach_leaf2_chain_0131_k7q2 goldbach_leaf2_block_0132_k7q2

private theorem goldbach_leaf2_chain_0133_k7q2 : GoldbachOn (5001005002) (7661007662+20000018) :=
  goldbachOn_join (b := 7661007660) (by decide) goldbach_leaf2_chain_0132_k7q2 goldbach_leaf2_block_0133_k7q2

private theorem goldbach_leaf2_chain_0134_k7q2 : GoldbachOn (5001005002) (7681007682+20000018) :=
  goldbachOn_join (b := 7681007680) (by decide) goldbach_leaf2_chain_0133_k7q2 goldbach_leaf2_block_0134_k7q2

private theorem goldbach_leaf2_chain_0135_k7q2 : GoldbachOn (5001005002) (7701007702+20000018) :=
  goldbachOn_join (b := 7701007700) (by decide) goldbach_leaf2_chain_0134_k7q2 goldbach_leaf2_block_0135_k7q2

private theorem goldbach_leaf2_chain_0136_k7q2 : GoldbachOn (5001005002) (7721007722+20000018) :=
  goldbachOn_join (b := 7721007720) (by decide) goldbach_leaf2_chain_0135_k7q2 goldbach_leaf2_block_0136_k7q2

private theorem goldbach_leaf2_chain_0137_k7q2 : GoldbachOn (5001005002) (7741007742+20000018) :=
  goldbachOn_join (b := 7741007740) (by decide) goldbach_leaf2_chain_0136_k7q2 goldbach_leaf2_block_0137_k7q2

private theorem goldbach_leaf2_chain_0138_k7q2 : GoldbachOn (5001005002) (7761007762+20000018) :=
  goldbachOn_join (b := 7761007760) (by decide) goldbach_leaf2_chain_0137_k7q2 goldbach_leaf2_block_0138_k7q2

private theorem goldbach_leaf2_chain_0139_k7q2 : GoldbachOn (5001005002) (7781007782+20000018) :=
  goldbachOn_join (b := 7781007780) (by decide) goldbach_leaf2_chain_0138_k7q2 goldbach_leaf2_block_0139_k7q2

private theorem goldbach_leaf2_chain_0140_k7q2 : GoldbachOn (5001005002) (7801007802+20000018) :=
  goldbachOn_join (b := 7801007800) (by decide) goldbach_leaf2_chain_0139_k7q2 goldbach_leaf2_block_0140_k7q2

private theorem goldbach_leaf2_chain_0141_k7q2 : GoldbachOn (5001005002) (7821007822+20000018) :=
  goldbachOn_join (b := 7821007820) (by decide) goldbach_leaf2_chain_0140_k7q2 goldbach_leaf2_block_0141_k7q2

private theorem goldbach_leaf2_chain_0142_k7q2 : GoldbachOn (5001005002) (7841007842+20000018) :=
  goldbachOn_join (b := 7841007840) (by decide) goldbach_leaf2_chain_0141_k7q2 goldbach_leaf2_block_0142_k7q2

private theorem goldbach_leaf2_chain_0143_k7q2 : GoldbachOn (5001005002) (7861007862+20000018) :=
  goldbachOn_join (b := 7861007860) (by decide) goldbach_leaf2_chain_0142_k7q2 goldbach_leaf2_block_0143_k7q2

private theorem goldbach_leaf2_chain_0144_k7q2 : GoldbachOn (5001005002) (7881007882+20000018) :=
  goldbachOn_join (b := 7881007880) (by decide) goldbach_leaf2_chain_0143_k7q2 goldbach_leaf2_block_0144_k7q2

private theorem goldbach_leaf2_chain_0145_k7q2 : GoldbachOn (5001005002) (7901007902+20000018) :=
  goldbachOn_join (b := 7901007900) (by decide) goldbach_leaf2_chain_0144_k7q2 goldbach_leaf2_block_0145_k7q2

private theorem goldbach_leaf2_chain_0146_k7q2 : GoldbachOn (5001005002) (7921007922+20000018) :=
  goldbachOn_join (b := 7921007920) (by decide) goldbach_leaf2_chain_0145_k7q2 goldbach_leaf2_block_0146_k7q2

private theorem goldbach_leaf2_chain_0147_k7q2 : GoldbachOn (5001005002) (7941007942+20000018) :=
  goldbachOn_join (b := 7941007940) (by decide) goldbach_leaf2_chain_0146_k7q2 goldbach_leaf2_block_0147_k7q2

private theorem goldbach_leaf2_chain_0148_k7q2 : GoldbachOn (5001005002) (7961007962+20000018) :=
  goldbachOn_join (b := 7961007960) (by decide) goldbach_leaf2_chain_0147_k7q2 goldbach_leaf2_block_0148_k7q2

private theorem goldbach_leaf2_chain_0149_k7q2 : GoldbachOn (5001005002) (7981007982+20000018) :=
  goldbachOn_join (b := 7981007980) (by decide) goldbach_leaf2_chain_0148_k7q2 goldbach_leaf2_block_0149_k7q2

private theorem goldbach_leaf2_chain_0150_k7q2 : GoldbachOn (5001005002) (8001008002+20000018) :=
  goldbachOn_join (b := 8001008000) (by decide) goldbach_leaf2_chain_0149_k7q2 goldbach_leaf2_block_0150_k7q2

private theorem goldbach_leaf2_chain_0151_k7q2 : GoldbachOn (5001005002) (8021008022+20000018) :=
  goldbachOn_join (b := 8021008020) (by decide) goldbach_leaf2_chain_0150_k7q2 goldbach_leaf2_block_0151_k7q2

private theorem goldbach_leaf2_chain_0152_k7q2 : GoldbachOn (5001005002) (8041008042+20000018) :=
  goldbachOn_join (b := 8041008040) (by decide) goldbach_leaf2_chain_0151_k7q2 goldbach_leaf2_block_0152_k7q2

private theorem goldbach_leaf2_chain_0153_k7q2 : GoldbachOn (5001005002) (8061008062+20000018) :=
  goldbachOn_join (b := 8061008060) (by decide) goldbach_leaf2_chain_0152_k7q2 goldbach_leaf2_block_0153_k7q2

private theorem goldbach_leaf2_chain_0154_k7q2 : GoldbachOn (5001005002) (8081008082+20000018) :=
  goldbachOn_join (b := 8081008080) (by decide) goldbach_leaf2_chain_0153_k7q2 goldbach_leaf2_block_0154_k7q2

private theorem goldbach_leaf2_chain_0155_k7q2 : GoldbachOn (5001005002) (8101008102+20000018) :=
  goldbachOn_join (b := 8101008100) (by decide) goldbach_leaf2_chain_0154_k7q2 goldbach_leaf2_block_0155_k7q2

private theorem goldbach_leaf2_chain_0156_k7q2 : GoldbachOn (5001005002) (8121008122+20000018) :=
  goldbachOn_join (b := 8121008120) (by decide) goldbach_leaf2_chain_0155_k7q2 goldbach_leaf2_block_0156_k7q2

private theorem goldbach_leaf2_chain_0157_k7q2 : GoldbachOn (5001005002) (8141008142+20000018) :=
  goldbachOn_join (b := 8141008140) (by decide) goldbach_leaf2_chain_0156_k7q2 goldbach_leaf2_block_0157_k7q2

private theorem goldbach_leaf2_chain_0158_k7q2 : GoldbachOn (5001005002) (8161008162+20000018) :=
  goldbachOn_join (b := 8161008160) (by decide) goldbach_leaf2_chain_0157_k7q2 goldbach_leaf2_block_0158_k7q2

private theorem goldbach_leaf2_chain_0159_k7q2 : GoldbachOn (5001005002) (8181008182+20000018) :=
  goldbachOn_join (b := 8181008180) (by decide) goldbach_leaf2_chain_0158_k7q2 goldbach_leaf2_block_0159_k7q2

private theorem goldbach_leaf2_chain_0160_k7q2 : GoldbachOn (5001005002) (8201008202+20000018) :=
  goldbachOn_join (b := 8201008200) (by decide) goldbach_leaf2_chain_0159_k7q2 goldbach_leaf2_block_0160_k7q2

private theorem goldbach_leaf2_chain_0161_k7q2 : GoldbachOn (5001005002) (8221008222+20000018) :=
  goldbachOn_join (b := 8221008220) (by decide) goldbach_leaf2_chain_0160_k7q2 goldbach_leaf2_block_0161_k7q2

private theorem goldbach_leaf2_chain_0162_k7q2 : GoldbachOn (5001005002) (8241008242+20000018) :=
  goldbachOn_join (b := 8241008240) (by decide) goldbach_leaf2_chain_0161_k7q2 goldbach_leaf2_block_0162_k7q2

private theorem goldbach_leaf2_chain_0163_k7q2 : GoldbachOn (5001005002) (8261008262+20000018) :=
  goldbachOn_join (b := 8261008260) (by decide) goldbach_leaf2_chain_0162_k7q2 goldbach_leaf2_block_0163_k7q2

private theorem goldbach_leaf2_chain_0164_k7q2 : GoldbachOn (5001005002) (8281008282+20000018) :=
  goldbachOn_join (b := 8281008280) (by decide) goldbach_leaf2_chain_0163_k7q2 goldbach_leaf2_block_0164_k7q2

private theorem goldbach_leaf2_chain_0165_k7q2 : GoldbachOn (5001005002) (8301008302+20000018) :=
  goldbachOn_join (b := 8301008300) (by decide) goldbach_leaf2_chain_0164_k7q2 goldbach_leaf2_block_0165_k7q2

private theorem goldbach_leaf2_chain_0166_k7q2 : GoldbachOn (5001005002) (8321008322+20000018) :=
  goldbachOn_join (b := 8321008320) (by decide) goldbach_leaf2_chain_0165_k7q2 goldbach_leaf2_block_0166_k7q2

private theorem goldbach_leaf2_chain_0167_k7q2 : GoldbachOn (5001005002) (8341008342+20000018) :=
  goldbachOn_join (b := 8341008340) (by decide) goldbach_leaf2_chain_0166_k7q2 goldbach_leaf2_block_0167_k7q2

private theorem goldbach_leaf2_chain_0168_k7q2 : GoldbachOn (5001005002) (8361008362+20000018) :=
  goldbachOn_join (b := 8361008360) (by decide) goldbach_leaf2_chain_0167_k7q2 goldbach_leaf2_block_0168_k7q2

private theorem goldbach_leaf2_chain_0169_k7q2 : GoldbachOn (5001005002) (8381008382+20000018) :=
  goldbachOn_join (b := 8381008380) (by decide) goldbach_leaf2_chain_0168_k7q2 goldbach_leaf2_block_0169_k7q2

private theorem goldbach_leaf2_chain_0170_k7q2 : GoldbachOn (5001005002) (8401008402+20000018) :=
  goldbachOn_join (b := 8401008400) (by decide) goldbach_leaf2_chain_0169_k7q2 goldbach_leaf2_block_0170_k7q2

private theorem goldbach_leaf2_chain_0171_k7q2 : GoldbachOn (5001005002) (8421008422+20000018) :=
  goldbachOn_join (b := 8421008420) (by decide) goldbach_leaf2_chain_0170_k7q2 goldbach_leaf2_block_0171_k7q2

private theorem goldbach_leaf2_chain_0172_k7q2 : GoldbachOn (5001005002) (8441008442+20000018) :=
  goldbachOn_join (b := 8441008440) (by decide) goldbach_leaf2_chain_0171_k7q2 goldbach_leaf2_block_0172_k7q2

private theorem goldbach_leaf2_chain_0173_k7q2 : GoldbachOn (5001005002) (8461008462+20000018) :=
  goldbachOn_join (b := 8461008460) (by decide) goldbach_leaf2_chain_0172_k7q2 goldbach_leaf2_block_0173_k7q2

private theorem goldbach_leaf2_chain_0174_k7q2 : GoldbachOn (5001005002) (8481008482+20000018) :=
  goldbachOn_join (b := 8481008480) (by decide) goldbach_leaf2_chain_0173_k7q2 goldbach_leaf2_block_0174_k7q2

private theorem goldbach_leaf2_chain_0175_k7q2 : GoldbachOn (5001005002) (8501008502+20000018) :=
  goldbachOn_join (b := 8501008500) (by decide) goldbach_leaf2_chain_0174_k7q2 goldbach_leaf2_block_0175_k7q2

private theorem goldbach_leaf2_chain_0176_k7q2 : GoldbachOn (5001005002) (8521008522+20000018) :=
  goldbachOn_join (b := 8521008520) (by decide) goldbach_leaf2_chain_0175_k7q2 goldbach_leaf2_block_0176_k7q2

private theorem goldbach_leaf2_chain_0177_k7q2 : GoldbachOn (5001005002) (8541008542+20000018) :=
  goldbachOn_join (b := 8541008540) (by decide) goldbach_leaf2_chain_0176_k7q2 goldbach_leaf2_block_0177_k7q2

private theorem goldbach_leaf2_chain_0178_k7q2 : GoldbachOn (5001005002) (8561008562+20000018) :=
  goldbachOn_join (b := 8561008560) (by decide) goldbach_leaf2_chain_0177_k7q2 goldbach_leaf2_block_0178_k7q2

private theorem goldbach_leaf2_chain_0179_k7q2 : GoldbachOn (5001005002) (8581008582+20000018) :=
  goldbachOn_join (b := 8581008580) (by decide) goldbach_leaf2_chain_0178_k7q2 goldbach_leaf2_block_0179_k7q2

private theorem goldbach_leaf2_chain_0180_k7q2 : GoldbachOn (5001005002) (8601008602+20000018) :=
  goldbachOn_join (b := 8601008600) (by decide) goldbach_leaf2_chain_0179_k7q2 goldbach_leaf2_block_0180_k7q2

private theorem goldbach_leaf2_chain_0181_k7q2 : GoldbachOn (5001005002) (8621008622+20000018) :=
  goldbachOn_join (b := 8621008620) (by decide) goldbach_leaf2_chain_0180_k7q2 goldbach_leaf2_block_0181_k7q2

private theorem goldbach_leaf2_chain_0182_k7q2 : GoldbachOn (5001005002) (8641008642+20000018) :=
  goldbachOn_join (b := 8641008640) (by decide) goldbach_leaf2_chain_0181_k7q2 goldbach_leaf2_block_0182_k7q2

private theorem goldbach_leaf2_chain_0183_k7q2 : GoldbachOn (5001005002) (8661008662+20000018) :=
  goldbachOn_join (b := 8661008660) (by decide) goldbach_leaf2_chain_0182_k7q2 goldbach_leaf2_block_0183_k7q2

private theorem goldbach_leaf2_chain_0184_k7q2 : GoldbachOn (5001005002) (8681008682+20000018) :=
  goldbachOn_join (b := 8681008680) (by decide) goldbach_leaf2_chain_0183_k7q2 goldbach_leaf2_block_0184_k7q2

private theorem goldbach_leaf2_chain_0185_k7q2 : GoldbachOn (5001005002) (8701008702+20000018) :=
  goldbachOn_join (b := 8701008700) (by decide) goldbach_leaf2_chain_0184_k7q2 goldbach_leaf2_block_0185_k7q2

private theorem goldbach_leaf2_chain_0186_k7q2 : GoldbachOn (5001005002) (8721008722+20000018) :=
  goldbachOn_join (b := 8721008720) (by decide) goldbach_leaf2_chain_0185_k7q2 goldbach_leaf2_block_0186_k7q2

private theorem goldbach_leaf2_chain_0187_k7q2 : GoldbachOn (5001005002) (8741008742+20000018) :=
  goldbachOn_join (b := 8741008740) (by decide) goldbach_leaf2_chain_0186_k7q2 goldbach_leaf2_block_0187_k7q2

private theorem goldbach_leaf2_chain_0188_k7q2 : GoldbachOn (5001005002) (8761008762+20000018) :=
  goldbachOn_join (b := 8761008760) (by decide) goldbach_leaf2_chain_0187_k7q2 goldbach_leaf2_block_0188_k7q2

private theorem goldbach_leaf2_chain_0189_k7q2 : GoldbachOn (5001005002) (8781008782+20000018) :=
  goldbachOn_join (b := 8781008780) (by decide) goldbach_leaf2_chain_0188_k7q2 goldbach_leaf2_block_0189_k7q2

private theorem goldbach_leaf2_chain_0190_k7q2 : GoldbachOn (5001005002) (8801008802+20000018) :=
  goldbachOn_join (b := 8801008800) (by decide) goldbach_leaf2_chain_0189_k7q2 goldbach_leaf2_block_0190_k7q2

private theorem goldbach_leaf2_chain_0191_k7q2 : GoldbachOn (5001005002) (8821008822+20000018) :=
  goldbachOn_join (b := 8821008820) (by decide) goldbach_leaf2_chain_0190_k7q2 goldbach_leaf2_block_0191_k7q2

private theorem goldbach_leaf2_chain_0192_k7q2 : GoldbachOn (5001005002) (8841008842+20000018) :=
  goldbachOn_join (b := 8841008840) (by decide) goldbach_leaf2_chain_0191_k7q2 goldbach_leaf2_block_0192_k7q2

private theorem goldbach_leaf2_chain_0193_k7q2 : GoldbachOn (5001005002) (8861008862+20000018) :=
  goldbachOn_join (b := 8861008860) (by decide) goldbach_leaf2_chain_0192_k7q2 goldbach_leaf2_block_0193_k7q2

private theorem goldbach_leaf2_chain_0194_k7q2 : GoldbachOn (5001005002) (8881008882+20000018) :=
  goldbachOn_join (b := 8881008880) (by decide) goldbach_leaf2_chain_0193_k7q2 goldbach_leaf2_block_0194_k7q2

private theorem goldbach_leaf2_chain_0195_k7q2 : GoldbachOn (5001005002) (8901008902+20000018) :=
  goldbachOn_join (b := 8901008900) (by decide) goldbach_leaf2_chain_0194_k7q2 goldbach_leaf2_block_0195_k7q2

private theorem goldbach_leaf2_chain_0196_k7q2 : GoldbachOn (5001005002) (8921008922+20000018) :=
  goldbachOn_join (b := 8921008920) (by decide) goldbach_leaf2_chain_0195_k7q2 goldbach_leaf2_block_0196_k7q2

private theorem goldbach_leaf2_chain_0197_k7q2 : GoldbachOn (5001005002) (8941008942+20000018) :=
  goldbachOn_join (b := 8941008940) (by decide) goldbach_leaf2_chain_0196_k7q2 goldbach_leaf2_block_0197_k7q2

private theorem goldbach_leaf2_chain_0198_k7q2 : GoldbachOn (5001005002) (8961008962+20000018) :=
  goldbachOn_join (b := 8961008960) (by decide) goldbach_leaf2_chain_0197_k7q2 goldbach_leaf2_block_0198_k7q2

private theorem goldbach_leaf2_chain_0199_k7q2 : GoldbachOn (5001005002) (8981008982+20000018) :=
  goldbachOn_join (b := 8981008980) (by decide) goldbach_leaf2_chain_0198_k7q2 goldbach_leaf2_block_0199_k7q2

private theorem goldbach_leaf2_chain_0200_k7q2 : GoldbachOn (5001005002) (9001009002+20000018) :=
  goldbachOn_join (b := 9001009000) (by decide) goldbach_leaf2_chain_0199_k7q2 goldbach_leaf2_block_0200_k7q2

private theorem goldbach_leaf2_chain_0201_k7q2 : GoldbachOn (5001005002) (9021009022+20000018) :=
  goldbachOn_join (b := 9021009020) (by decide) goldbach_leaf2_chain_0200_k7q2 goldbach_leaf2_block_0201_k7q2

private theorem goldbach_leaf2_chain_0202_k7q2 : GoldbachOn (5001005002) (9041009042+20000018) :=
  goldbachOn_join (b := 9041009040) (by decide) goldbach_leaf2_chain_0201_k7q2 goldbach_leaf2_block_0202_k7q2

private theorem goldbach_leaf2_chain_0203_k7q2 : GoldbachOn (5001005002) (9061009062+20000018) :=
  goldbachOn_join (b := 9061009060) (by decide) goldbach_leaf2_chain_0202_k7q2 goldbach_leaf2_block_0203_k7q2

private theorem goldbach_leaf2_chain_0204_k7q2 : GoldbachOn (5001005002) (9081009082+20000018) :=
  goldbachOn_join (b := 9081009080) (by decide) goldbach_leaf2_chain_0203_k7q2 goldbach_leaf2_block_0204_k7q2

private theorem goldbach_leaf2_chain_0205_k7q2 : GoldbachOn (5001005002) (9101009102+20000018) :=
  goldbachOn_join (b := 9101009100) (by decide) goldbach_leaf2_chain_0204_k7q2 goldbach_leaf2_block_0205_k7q2

private theorem goldbach_leaf2_chain_0206_k7q2 : GoldbachOn (5001005002) (9121009122+20000018) :=
  goldbachOn_join (b := 9121009120) (by decide) goldbach_leaf2_chain_0205_k7q2 goldbach_leaf2_block_0206_k7q2

private theorem goldbach_leaf2_chain_0207_k7q2 : GoldbachOn (5001005002) (9141009142+20000018) :=
  goldbachOn_join (b := 9141009140) (by decide) goldbach_leaf2_chain_0206_k7q2 goldbach_leaf2_block_0207_k7q2

private theorem goldbach_leaf2_chain_0208_k7q2 : GoldbachOn (5001005002) (9161009162+20000018) :=
  goldbachOn_join (b := 9161009160) (by decide) goldbach_leaf2_chain_0207_k7q2 goldbach_leaf2_block_0208_k7q2

private theorem goldbach_leaf2_chain_0209_k7q2 : GoldbachOn (5001005002) (9181009182+20000018) :=
  goldbachOn_join (b := 9181009180) (by decide) goldbach_leaf2_chain_0208_k7q2 goldbach_leaf2_block_0209_k7q2

private theorem goldbach_leaf2_chain_0210_k7q2 : GoldbachOn (5001005002) (9201009202+20000018) :=
  goldbachOn_join (b := 9201009200) (by decide) goldbach_leaf2_chain_0209_k7q2 goldbach_leaf2_block_0210_k7q2

private theorem goldbach_leaf2_chain_0211_k7q2 : GoldbachOn (5001005002) (9221009222+20000018) :=
  goldbachOn_join (b := 9221009220) (by decide) goldbach_leaf2_chain_0210_k7q2 goldbach_leaf2_block_0211_k7q2

private theorem goldbach_leaf2_chain_0212_k7q2 : GoldbachOn (5001005002) (9241009242+20000018) :=
  goldbachOn_join (b := 9241009240) (by decide) goldbach_leaf2_chain_0211_k7q2 goldbach_leaf2_block_0212_k7q2

private theorem goldbach_leaf2_chain_0213_k7q2 : GoldbachOn (5001005002) (9261009262+20000018) :=
  goldbachOn_join (b := 9261009260) (by decide) goldbach_leaf2_chain_0212_k7q2 goldbach_leaf2_block_0213_k7q2

private theorem goldbach_leaf2_chain_0214_k7q2 : GoldbachOn (5001005002) (9281009282+20000018) :=
  goldbachOn_join (b := 9281009280) (by decide) goldbach_leaf2_chain_0213_k7q2 goldbach_leaf2_block_0214_k7q2

private theorem goldbach_leaf2_chain_0215_k7q2 : GoldbachOn (5001005002) (9301009302+20000018) :=
  goldbachOn_join (b := 9301009300) (by decide) goldbach_leaf2_chain_0214_k7q2 goldbach_leaf2_block_0215_k7q2

private theorem goldbach_leaf2_chain_0216_k7q2 : GoldbachOn (5001005002) (9321009322+20000018) :=
  goldbachOn_join (b := 9321009320) (by decide) goldbach_leaf2_chain_0215_k7q2 goldbach_leaf2_block_0216_k7q2

private theorem goldbach_leaf2_chain_0217_k7q2 : GoldbachOn (5001005002) (9341009342+20000018) :=
  goldbachOn_join (b := 9341009340) (by decide) goldbach_leaf2_chain_0216_k7q2 goldbach_leaf2_block_0217_k7q2

private theorem goldbach_leaf2_chain_0218_k7q2 : GoldbachOn (5001005002) (9361009362+20000018) :=
  goldbachOn_join (b := 9361009360) (by decide) goldbach_leaf2_chain_0217_k7q2 goldbach_leaf2_block_0218_k7q2

private theorem goldbach_leaf2_chain_0219_k7q2 : GoldbachOn (5001005002) (9381009382+20000018) :=
  goldbachOn_join (b := 9381009380) (by decide) goldbach_leaf2_chain_0218_k7q2 goldbach_leaf2_block_0219_k7q2

private theorem goldbach_leaf2_chain_0220_k7q2 : GoldbachOn (5001005002) (9401009402+20000018) :=
  goldbachOn_join (b := 9401009400) (by decide) goldbach_leaf2_chain_0219_k7q2 goldbach_leaf2_block_0220_k7q2

private theorem goldbach_leaf2_chain_0221_k7q2 : GoldbachOn (5001005002) (9421009422+20000018) :=
  goldbachOn_join (b := 9421009420) (by decide) goldbach_leaf2_chain_0220_k7q2 goldbach_leaf2_block_0221_k7q2

private theorem goldbach_leaf2_chain_0222_k7q2 : GoldbachOn (5001005002) (9441009442+20000018) :=
  goldbachOn_join (b := 9441009440) (by decide) goldbach_leaf2_chain_0221_k7q2 goldbach_leaf2_block_0222_k7q2

private theorem goldbach_leaf2_chain_0223_k7q2 : GoldbachOn (5001005002) (9461009462+20000018) :=
  goldbachOn_join (b := 9461009460) (by decide) goldbach_leaf2_chain_0222_k7q2 goldbach_leaf2_block_0223_k7q2

private theorem goldbach_leaf2_chain_0224_k7q2 : GoldbachOn (5001005002) (9481009482+20000018) :=
  goldbachOn_join (b := 9481009480) (by decide) goldbach_leaf2_chain_0223_k7q2 goldbach_leaf2_block_0224_k7q2

private theorem goldbach_leaf2_chain_0225_k7q2 : GoldbachOn (5001005002) (9501009502+20000018) :=
  goldbachOn_join (b := 9501009500) (by decide) goldbach_leaf2_chain_0224_k7q2 goldbach_leaf2_block_0225_k7q2

private theorem goldbach_leaf2_chain_0226_k7q2 : GoldbachOn (5001005002) (9521009522+20000018) :=
  goldbachOn_join (b := 9521009520) (by decide) goldbach_leaf2_chain_0225_k7q2 goldbach_leaf2_block_0226_k7q2

private theorem goldbach_leaf2_chain_0227_k7q2 : GoldbachOn (5001005002) (9541009542+20000018) :=
  goldbachOn_join (b := 9541009540) (by decide) goldbach_leaf2_chain_0226_k7q2 goldbach_leaf2_block_0227_k7q2

private theorem goldbach_leaf2_chain_0228_k7q2 : GoldbachOn (5001005002) (9561009562+20000018) :=
  goldbachOn_join (b := 9561009560) (by decide) goldbach_leaf2_chain_0227_k7q2 goldbach_leaf2_block_0228_k7q2

private theorem goldbach_leaf2_chain_0229_k7q2 : GoldbachOn (5001005002) (9581009582+20000018) :=
  goldbachOn_join (b := 9581009580) (by decide) goldbach_leaf2_chain_0228_k7q2 goldbach_leaf2_block_0229_k7q2

private theorem goldbach_leaf2_chain_0230_k7q2 : GoldbachOn (5001005002) (9601009602+20000018) :=
  goldbachOn_join (b := 9601009600) (by decide) goldbach_leaf2_chain_0229_k7q2 goldbach_leaf2_block_0230_k7q2

private theorem goldbach_leaf2_chain_0231_k7q2 : GoldbachOn (5001005002) (9621009622+20000018) :=
  goldbachOn_join (b := 9621009620) (by decide) goldbach_leaf2_chain_0230_k7q2 goldbach_leaf2_block_0231_k7q2

private theorem goldbach_leaf2_chain_0232_k7q2 : GoldbachOn (5001005002) (9641009642+20000018) :=
  goldbachOn_join (b := 9641009640) (by decide) goldbach_leaf2_chain_0231_k7q2 goldbach_leaf2_block_0232_k7q2

private theorem goldbach_leaf2_chain_0233_k7q2 : GoldbachOn (5001005002) (9661009662+20000018) :=
  goldbachOn_join (b := 9661009660) (by decide) goldbach_leaf2_chain_0232_k7q2 goldbach_leaf2_block_0233_k7q2

private theorem goldbach_leaf2_chain_0234_k7q2 : GoldbachOn (5001005002) (9681009682+20000018) :=
  goldbachOn_join (b := 9681009680) (by decide) goldbach_leaf2_chain_0233_k7q2 goldbach_leaf2_block_0234_k7q2

private theorem goldbach_leaf2_chain_0235_k7q2 : GoldbachOn (5001005002) (9701009702+20000018) :=
  goldbachOn_join (b := 9701009700) (by decide) goldbach_leaf2_chain_0234_k7q2 goldbach_leaf2_block_0235_k7q2

private theorem goldbach_leaf2_chain_0236_k7q2 : GoldbachOn (5001005002) (9721009722+20000018) :=
  goldbachOn_join (b := 9721009720) (by decide) goldbach_leaf2_chain_0235_k7q2 goldbach_leaf2_block_0236_k7q2

private theorem goldbach_leaf2_chain_0237_k7q2 : GoldbachOn (5001005002) (9741009742+20000018) :=
  goldbachOn_join (b := 9741009740) (by decide) goldbach_leaf2_chain_0236_k7q2 goldbach_leaf2_block_0237_k7q2

private theorem goldbach_leaf2_chain_0238_k7q2 : GoldbachOn (5001005002) (9761009762+20000018) :=
  goldbachOn_join (b := 9761009760) (by decide) goldbach_leaf2_chain_0237_k7q2 goldbach_leaf2_block_0238_k7q2

private theorem goldbach_leaf2_chain_0239_k7q2 : GoldbachOn (5001005002) (9781009782+20000018) :=
  goldbachOn_join (b := 9781009780) (by decide) goldbach_leaf2_chain_0238_k7q2 goldbach_leaf2_block_0239_k7q2

private theorem goldbach_leaf2_chain_0240_k7q2 : GoldbachOn (5001005002) (9801009802+20000018) :=
  goldbachOn_join (b := 9801009800) (by decide) goldbach_leaf2_chain_0239_k7q2 goldbach_leaf2_block_0240_k7q2

private theorem goldbach_leaf2_chain_0241_k7q2 : GoldbachOn (5001005002) (9821009822+20000018) :=
  goldbachOn_join (b := 9821009820) (by decide) goldbach_leaf2_chain_0240_k7q2 goldbach_leaf2_block_0241_k7q2

private theorem goldbach_leaf2_chain_0242_k7q2 : GoldbachOn (5001005002) (9841009842+20000018) :=
  goldbachOn_join (b := 9841009840) (by decide) goldbach_leaf2_chain_0241_k7q2 goldbach_leaf2_block_0242_k7q2

private theorem goldbach_leaf2_chain_0243_k7q2 : GoldbachOn (5001005002) (9861009862+20000018) :=
  goldbachOn_join (b := 9861009860) (by decide) goldbach_leaf2_chain_0242_k7q2 goldbach_leaf2_block_0243_k7q2

private theorem goldbach_leaf2_chain_0244_k7q2 : GoldbachOn (5001005002) (9881009882+20000018) :=
  goldbachOn_join (b := 9881009880) (by decide) goldbach_leaf2_chain_0243_k7q2 goldbach_leaf2_block_0244_k7q2

private theorem goldbach_leaf2_chain_0245_k7q2 : GoldbachOn (5001005002) (9901009902+20000018) :=
  goldbachOn_join (b := 9901009900) (by decide) goldbach_leaf2_chain_0244_k7q2 goldbach_leaf2_block_0245_k7q2

private theorem goldbach_leaf2_chain_0246_k7q2 : GoldbachOn (5001005002) (9921009922+20000018) :=
  goldbachOn_join (b := 9921009920) (by decide) goldbach_leaf2_chain_0245_k7q2 goldbach_leaf2_block_0246_k7q2

private theorem goldbach_leaf2_chain_0247_k7q2 : GoldbachOn (5001005002) (9941009942+20000018) :=
  goldbachOn_join (b := 9941009940) (by decide) goldbach_leaf2_chain_0246_k7q2 goldbach_leaf2_block_0247_k7q2

private theorem goldbach_leaf2_chain_0248_k7q2 : GoldbachOn (5001005002) (9961009962+20000018) :=
  goldbachOn_join (b := 9961009960) (by decide) goldbach_leaf2_chain_0247_k7q2 goldbach_leaf2_block_0248_k7q2

private theorem goldbach_leaf2_chain_0249_k7q2 : GoldbachOn (5001005002) (9981009982+20000018) :=
  goldbachOn_join (b := 9981009980) (by decide) goldbach_leaf2_chain_0248_k7q2 goldbach_leaf2_block_0249_k7q2

theorem goldbach_shift_leaf2_k7q2 : GoldbachOn (5001005002) (9981009982+20000018) := goldbach_leaf2_chain_0249_k7q2
end LeanLab.Ramare1995.Decomp369a
