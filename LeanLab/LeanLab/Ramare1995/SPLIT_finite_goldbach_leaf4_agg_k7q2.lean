import LeanLab.DtRS1998.Shift
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c0_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c1_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c2_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c3_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c4_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c5_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c6_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c7_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c8_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c9_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c10_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c11_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c12_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c13_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c14_k7q2
import LeanLab.Ramare1995.SPLIT_finite_goldbach_leaf4_c15_k7q2

namespace LeanLab.Ramare1995.Decomp369a
open LeanLab.Verifications.Top50.Bits LeanLab.DtRS1998 LeanLab.Saouter1998

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem goldbach_leaf4_chain_0001_k7q2 : GoldbachOn (15001015002) (15021015022+20000018) :=
  goldbachOn_join (b := 15021015020) (by decide) goldbach_leaf4_block_0000_k7q2 goldbach_leaf4_block_0001_k7q2

private theorem goldbach_leaf4_chain_0002_k7q2 : GoldbachOn (15001015002) (15041015042+20000018) :=
  goldbachOn_join (b := 15041015040) (by decide) goldbach_leaf4_chain_0001_k7q2 goldbach_leaf4_block_0002_k7q2

private theorem goldbach_leaf4_chain_0003_k7q2 : GoldbachOn (15001015002) (15061015062+20000018) :=
  goldbachOn_join (b := 15061015060) (by decide) goldbach_leaf4_chain_0002_k7q2 goldbach_leaf4_block_0003_k7q2

private theorem goldbach_leaf4_chain_0004_k7q2 : GoldbachOn (15001015002) (15081015082+20000018) :=
  goldbachOn_join (b := 15081015080) (by decide) goldbach_leaf4_chain_0003_k7q2 goldbach_leaf4_block_0004_k7q2

private theorem goldbach_leaf4_chain_0005_k7q2 : GoldbachOn (15001015002) (15101015102+20000018) :=
  goldbachOn_join (b := 15101015100) (by decide) goldbach_leaf4_chain_0004_k7q2 goldbach_leaf4_block_0005_k7q2

private theorem goldbach_leaf4_chain_0006_k7q2 : GoldbachOn (15001015002) (15121015122+20000018) :=
  goldbachOn_join (b := 15121015120) (by decide) goldbach_leaf4_chain_0005_k7q2 goldbach_leaf4_block_0006_k7q2

private theorem goldbach_leaf4_chain_0007_k7q2 : GoldbachOn (15001015002) (15141015142+20000018) :=
  goldbachOn_join (b := 15141015140) (by decide) goldbach_leaf4_chain_0006_k7q2 goldbach_leaf4_block_0007_k7q2

private theorem goldbach_leaf4_chain_0008_k7q2 : GoldbachOn (15001015002) (15161015162+20000018) :=
  goldbachOn_join (b := 15161015160) (by decide) goldbach_leaf4_chain_0007_k7q2 goldbach_leaf4_block_0008_k7q2

private theorem goldbach_leaf4_chain_0009_k7q2 : GoldbachOn (15001015002) (15181015182+20000018) :=
  goldbachOn_join (b := 15181015180) (by decide) goldbach_leaf4_chain_0008_k7q2 goldbach_leaf4_block_0009_k7q2

private theorem goldbach_leaf4_chain_0010_k7q2 : GoldbachOn (15001015002) (15201015202+20000018) :=
  goldbachOn_join (b := 15201015200) (by decide) goldbach_leaf4_chain_0009_k7q2 goldbach_leaf4_block_0010_k7q2

private theorem goldbach_leaf4_chain_0011_k7q2 : GoldbachOn (15001015002) (15221015222+20000018) :=
  goldbachOn_join (b := 15221015220) (by decide) goldbach_leaf4_chain_0010_k7q2 goldbach_leaf4_block_0011_k7q2

private theorem goldbach_leaf4_chain_0012_k7q2 : GoldbachOn (15001015002) (15241015242+20000018) :=
  goldbachOn_join (b := 15241015240) (by decide) goldbach_leaf4_chain_0011_k7q2 goldbach_leaf4_block_0012_k7q2

private theorem goldbach_leaf4_chain_0013_k7q2 : GoldbachOn (15001015002) (15261015262+20000018) :=
  goldbachOn_join (b := 15261015260) (by decide) goldbach_leaf4_chain_0012_k7q2 goldbach_leaf4_block_0013_k7q2

private theorem goldbach_leaf4_chain_0014_k7q2 : GoldbachOn (15001015002) (15281015282+20000018) :=
  goldbachOn_join (b := 15281015280) (by decide) goldbach_leaf4_chain_0013_k7q2 goldbach_leaf4_block_0014_k7q2

private theorem goldbach_leaf4_chain_0015_k7q2 : GoldbachOn (15001015002) (15301015302+20000018) :=
  goldbachOn_join (b := 15301015300) (by decide) goldbach_leaf4_chain_0014_k7q2 goldbach_leaf4_block_0015_k7q2

private theorem goldbach_leaf4_chain_0016_k7q2 : GoldbachOn (15001015002) (15321015322+20000018) :=
  goldbachOn_join (b := 15321015320) (by decide) goldbach_leaf4_chain_0015_k7q2 goldbach_leaf4_block_0016_k7q2

private theorem goldbach_leaf4_chain_0017_k7q2 : GoldbachOn (15001015002) (15341015342+20000018) :=
  goldbachOn_join (b := 15341015340) (by decide) goldbach_leaf4_chain_0016_k7q2 goldbach_leaf4_block_0017_k7q2

private theorem goldbach_leaf4_chain_0018_k7q2 : GoldbachOn (15001015002) (15361015362+20000018) :=
  goldbachOn_join (b := 15361015360) (by decide) goldbach_leaf4_chain_0017_k7q2 goldbach_leaf4_block_0018_k7q2

private theorem goldbach_leaf4_chain_0019_k7q2 : GoldbachOn (15001015002) (15381015382+20000018) :=
  goldbachOn_join (b := 15381015380) (by decide) goldbach_leaf4_chain_0018_k7q2 goldbach_leaf4_block_0019_k7q2

private theorem goldbach_leaf4_chain_0020_k7q2 : GoldbachOn (15001015002) (15401015402+20000018) :=
  goldbachOn_join (b := 15401015400) (by decide) goldbach_leaf4_chain_0019_k7q2 goldbach_leaf4_block_0020_k7q2

private theorem goldbach_leaf4_chain_0021_k7q2 : GoldbachOn (15001015002) (15421015422+20000018) :=
  goldbachOn_join (b := 15421015420) (by decide) goldbach_leaf4_chain_0020_k7q2 goldbach_leaf4_block_0021_k7q2

private theorem goldbach_leaf4_chain_0022_k7q2 : GoldbachOn (15001015002) (15441015442+20000018) :=
  goldbachOn_join (b := 15441015440) (by decide) goldbach_leaf4_chain_0021_k7q2 goldbach_leaf4_block_0022_k7q2

private theorem goldbach_leaf4_chain_0023_k7q2 : GoldbachOn (15001015002) (15461015462+20000018) :=
  goldbachOn_join (b := 15461015460) (by decide) goldbach_leaf4_chain_0022_k7q2 goldbach_leaf4_block_0023_k7q2

private theorem goldbach_leaf4_chain_0024_k7q2 : GoldbachOn (15001015002) (15481015482+20000018) :=
  goldbachOn_join (b := 15481015480) (by decide) goldbach_leaf4_chain_0023_k7q2 goldbach_leaf4_block_0024_k7q2

private theorem goldbach_leaf4_chain_0025_k7q2 : GoldbachOn (15001015002) (15501015502+20000018) :=
  goldbachOn_join (b := 15501015500) (by decide) goldbach_leaf4_chain_0024_k7q2 goldbach_leaf4_block_0025_k7q2

private theorem goldbach_leaf4_chain_0026_k7q2 : GoldbachOn (15001015002) (15521015522+20000018) :=
  goldbachOn_join (b := 15521015520) (by decide) goldbach_leaf4_chain_0025_k7q2 goldbach_leaf4_block_0026_k7q2

private theorem goldbach_leaf4_chain_0027_k7q2 : GoldbachOn (15001015002) (15541015542+20000018) :=
  goldbachOn_join (b := 15541015540) (by decide) goldbach_leaf4_chain_0026_k7q2 goldbach_leaf4_block_0027_k7q2

private theorem goldbach_leaf4_chain_0028_k7q2 : GoldbachOn (15001015002) (15561015562+20000018) :=
  goldbachOn_join (b := 15561015560) (by decide) goldbach_leaf4_chain_0027_k7q2 goldbach_leaf4_block_0028_k7q2

private theorem goldbach_leaf4_chain_0029_k7q2 : GoldbachOn (15001015002) (15581015582+20000018) :=
  goldbachOn_join (b := 15581015580) (by decide) goldbach_leaf4_chain_0028_k7q2 goldbach_leaf4_block_0029_k7q2

private theorem goldbach_leaf4_chain_0030_k7q2 : GoldbachOn (15001015002) (15601015602+20000018) :=
  goldbachOn_join (b := 15601015600) (by decide) goldbach_leaf4_chain_0029_k7q2 goldbach_leaf4_block_0030_k7q2

private theorem goldbach_leaf4_chain_0031_k7q2 : GoldbachOn (15001015002) (15621015622+20000018) :=
  goldbachOn_join (b := 15621015620) (by decide) goldbach_leaf4_chain_0030_k7q2 goldbach_leaf4_block_0031_k7q2

private theorem goldbach_leaf4_chain_0032_k7q2 : GoldbachOn (15001015002) (15641015642+20000018) :=
  goldbachOn_join (b := 15641015640) (by decide) goldbach_leaf4_chain_0031_k7q2 goldbach_leaf4_block_0032_k7q2

private theorem goldbach_leaf4_chain_0033_k7q2 : GoldbachOn (15001015002) (15661015662+20000018) :=
  goldbachOn_join (b := 15661015660) (by decide) goldbach_leaf4_chain_0032_k7q2 goldbach_leaf4_block_0033_k7q2

private theorem goldbach_leaf4_chain_0034_k7q2 : GoldbachOn (15001015002) (15681015682+20000018) :=
  goldbachOn_join (b := 15681015680) (by decide) goldbach_leaf4_chain_0033_k7q2 goldbach_leaf4_block_0034_k7q2

private theorem goldbach_leaf4_chain_0035_k7q2 : GoldbachOn (15001015002) (15701015702+20000018) :=
  goldbachOn_join (b := 15701015700) (by decide) goldbach_leaf4_chain_0034_k7q2 goldbach_leaf4_block_0035_k7q2

private theorem goldbach_leaf4_chain_0036_k7q2 : GoldbachOn (15001015002) (15721015722+20000018) :=
  goldbachOn_join (b := 15721015720) (by decide) goldbach_leaf4_chain_0035_k7q2 goldbach_leaf4_block_0036_k7q2

private theorem goldbach_leaf4_chain_0037_k7q2 : GoldbachOn (15001015002) (15741015742+20000018) :=
  goldbachOn_join (b := 15741015740) (by decide) goldbach_leaf4_chain_0036_k7q2 goldbach_leaf4_block_0037_k7q2

private theorem goldbach_leaf4_chain_0038_k7q2 : GoldbachOn (15001015002) (15761015762+20000018) :=
  goldbachOn_join (b := 15761015760) (by decide) goldbach_leaf4_chain_0037_k7q2 goldbach_leaf4_block_0038_k7q2

private theorem goldbach_leaf4_chain_0039_k7q2 : GoldbachOn (15001015002) (15781015782+20000018) :=
  goldbachOn_join (b := 15781015780) (by decide) goldbach_leaf4_chain_0038_k7q2 goldbach_leaf4_block_0039_k7q2

private theorem goldbach_leaf4_chain_0040_k7q2 : GoldbachOn (15001015002) (15801015802+20000018) :=
  goldbachOn_join (b := 15801015800) (by decide) goldbach_leaf4_chain_0039_k7q2 goldbach_leaf4_block_0040_k7q2

private theorem goldbach_leaf4_chain_0041_k7q2 : GoldbachOn (15001015002) (15821015822+20000018) :=
  goldbachOn_join (b := 15821015820) (by decide) goldbach_leaf4_chain_0040_k7q2 goldbach_leaf4_block_0041_k7q2

private theorem goldbach_leaf4_chain_0042_k7q2 : GoldbachOn (15001015002) (15841015842+20000018) :=
  goldbachOn_join (b := 15841015840) (by decide) goldbach_leaf4_chain_0041_k7q2 goldbach_leaf4_block_0042_k7q2

private theorem goldbach_leaf4_chain_0043_k7q2 : GoldbachOn (15001015002) (15861015862+20000018) :=
  goldbachOn_join (b := 15861015860) (by decide) goldbach_leaf4_chain_0042_k7q2 goldbach_leaf4_block_0043_k7q2

private theorem goldbach_leaf4_chain_0044_k7q2 : GoldbachOn (15001015002) (15881015882+20000018) :=
  goldbachOn_join (b := 15881015880) (by decide) goldbach_leaf4_chain_0043_k7q2 goldbach_leaf4_block_0044_k7q2

private theorem goldbach_leaf4_chain_0045_k7q2 : GoldbachOn (15001015002) (15901015902+20000018) :=
  goldbachOn_join (b := 15901015900) (by decide) goldbach_leaf4_chain_0044_k7q2 goldbach_leaf4_block_0045_k7q2

private theorem goldbach_leaf4_chain_0046_k7q2 : GoldbachOn (15001015002) (15921015922+20000018) :=
  goldbachOn_join (b := 15921015920) (by decide) goldbach_leaf4_chain_0045_k7q2 goldbach_leaf4_block_0046_k7q2

private theorem goldbach_leaf4_chain_0047_k7q2 : GoldbachOn (15001015002) (15941015942+20000018) :=
  goldbachOn_join (b := 15941015940) (by decide) goldbach_leaf4_chain_0046_k7q2 goldbach_leaf4_block_0047_k7q2

private theorem goldbach_leaf4_chain_0048_k7q2 : GoldbachOn (15001015002) (15961015962+20000018) :=
  goldbachOn_join (b := 15961015960) (by decide) goldbach_leaf4_chain_0047_k7q2 goldbach_leaf4_block_0048_k7q2

private theorem goldbach_leaf4_chain_0049_k7q2 : GoldbachOn (15001015002) (15981015982+20000018) :=
  goldbachOn_join (b := 15981015980) (by decide) goldbach_leaf4_chain_0048_k7q2 goldbach_leaf4_block_0049_k7q2

private theorem goldbach_leaf4_chain_0050_k7q2 : GoldbachOn (15001015002) (16001016002+20000018) :=
  goldbachOn_join (b := 16001016000) (by decide) goldbach_leaf4_chain_0049_k7q2 goldbach_leaf4_block_0050_k7q2

private theorem goldbach_leaf4_chain_0051_k7q2 : GoldbachOn (15001015002) (16021016022+20000018) :=
  goldbachOn_join (b := 16021016020) (by decide) goldbach_leaf4_chain_0050_k7q2 goldbach_leaf4_block_0051_k7q2

private theorem goldbach_leaf4_chain_0052_k7q2 : GoldbachOn (15001015002) (16041016042+20000018) :=
  goldbachOn_join (b := 16041016040) (by decide) goldbach_leaf4_chain_0051_k7q2 goldbach_leaf4_block_0052_k7q2

private theorem goldbach_leaf4_chain_0053_k7q2 : GoldbachOn (15001015002) (16061016062+20000018) :=
  goldbachOn_join (b := 16061016060) (by decide) goldbach_leaf4_chain_0052_k7q2 goldbach_leaf4_block_0053_k7q2

private theorem goldbach_leaf4_chain_0054_k7q2 : GoldbachOn (15001015002) (16081016082+20000018) :=
  goldbachOn_join (b := 16081016080) (by decide) goldbach_leaf4_chain_0053_k7q2 goldbach_leaf4_block_0054_k7q2

private theorem goldbach_leaf4_chain_0055_k7q2 : GoldbachOn (15001015002) (16101016102+20000018) :=
  goldbachOn_join (b := 16101016100) (by decide) goldbach_leaf4_chain_0054_k7q2 goldbach_leaf4_block_0055_k7q2

private theorem goldbach_leaf4_chain_0056_k7q2 : GoldbachOn (15001015002) (16121016122+20000018) :=
  goldbachOn_join (b := 16121016120) (by decide) goldbach_leaf4_chain_0055_k7q2 goldbach_leaf4_block_0056_k7q2

private theorem goldbach_leaf4_chain_0057_k7q2 : GoldbachOn (15001015002) (16141016142+20000018) :=
  goldbachOn_join (b := 16141016140) (by decide) goldbach_leaf4_chain_0056_k7q2 goldbach_leaf4_block_0057_k7q2

private theorem goldbach_leaf4_chain_0058_k7q2 : GoldbachOn (15001015002) (16161016162+20000018) :=
  goldbachOn_join (b := 16161016160) (by decide) goldbach_leaf4_chain_0057_k7q2 goldbach_leaf4_block_0058_k7q2

private theorem goldbach_leaf4_chain_0059_k7q2 : GoldbachOn (15001015002) (16181016182+20000018) :=
  goldbachOn_join (b := 16181016180) (by decide) goldbach_leaf4_chain_0058_k7q2 goldbach_leaf4_block_0059_k7q2

private theorem goldbach_leaf4_chain_0060_k7q2 : GoldbachOn (15001015002) (16201016202+20000018) :=
  goldbachOn_join (b := 16201016200) (by decide) goldbach_leaf4_chain_0059_k7q2 goldbach_leaf4_block_0060_k7q2

private theorem goldbach_leaf4_chain_0061_k7q2 : GoldbachOn (15001015002) (16221016222+20000018) :=
  goldbachOn_join (b := 16221016220) (by decide) goldbach_leaf4_chain_0060_k7q2 goldbach_leaf4_block_0061_k7q2

private theorem goldbach_leaf4_chain_0062_k7q2 : GoldbachOn (15001015002) (16241016242+20000018) :=
  goldbachOn_join (b := 16241016240) (by decide) goldbach_leaf4_chain_0061_k7q2 goldbach_leaf4_block_0062_k7q2

private theorem goldbach_leaf4_chain_0063_k7q2 : GoldbachOn (15001015002) (16261016262+20000018) :=
  goldbachOn_join (b := 16261016260) (by decide) goldbach_leaf4_chain_0062_k7q2 goldbach_leaf4_block_0063_k7q2

private theorem goldbach_leaf4_chain_0064_k7q2 : GoldbachOn (15001015002) (16281016282+20000018) :=
  goldbachOn_join (b := 16281016280) (by decide) goldbach_leaf4_chain_0063_k7q2 goldbach_leaf4_block_0064_k7q2

private theorem goldbach_leaf4_chain_0065_k7q2 : GoldbachOn (15001015002) (16301016302+20000018) :=
  goldbachOn_join (b := 16301016300) (by decide) goldbach_leaf4_chain_0064_k7q2 goldbach_leaf4_block_0065_k7q2

private theorem goldbach_leaf4_chain_0066_k7q2 : GoldbachOn (15001015002) (16321016322+20000018) :=
  goldbachOn_join (b := 16321016320) (by decide) goldbach_leaf4_chain_0065_k7q2 goldbach_leaf4_block_0066_k7q2

private theorem goldbach_leaf4_chain_0067_k7q2 : GoldbachOn (15001015002) (16341016342+20000018) :=
  goldbachOn_join (b := 16341016340) (by decide) goldbach_leaf4_chain_0066_k7q2 goldbach_leaf4_block_0067_k7q2

private theorem goldbach_leaf4_chain_0068_k7q2 : GoldbachOn (15001015002) (16361016362+20000018) :=
  goldbachOn_join (b := 16361016360) (by decide) goldbach_leaf4_chain_0067_k7q2 goldbach_leaf4_block_0068_k7q2

private theorem goldbach_leaf4_chain_0069_k7q2 : GoldbachOn (15001015002) (16381016382+20000018) :=
  goldbachOn_join (b := 16381016380) (by decide) goldbach_leaf4_chain_0068_k7q2 goldbach_leaf4_block_0069_k7q2

private theorem goldbach_leaf4_chain_0070_k7q2 : GoldbachOn (15001015002) (16401016402+20000018) :=
  goldbachOn_join (b := 16401016400) (by decide) goldbach_leaf4_chain_0069_k7q2 goldbach_leaf4_block_0070_k7q2

private theorem goldbach_leaf4_chain_0071_k7q2 : GoldbachOn (15001015002) (16421016422+20000018) :=
  goldbachOn_join (b := 16421016420) (by decide) goldbach_leaf4_chain_0070_k7q2 goldbach_leaf4_block_0071_k7q2

private theorem goldbach_leaf4_chain_0072_k7q2 : GoldbachOn (15001015002) (16441016442+20000018) :=
  goldbachOn_join (b := 16441016440) (by decide) goldbach_leaf4_chain_0071_k7q2 goldbach_leaf4_block_0072_k7q2

private theorem goldbach_leaf4_chain_0073_k7q2 : GoldbachOn (15001015002) (16461016462+20000018) :=
  goldbachOn_join (b := 16461016460) (by decide) goldbach_leaf4_chain_0072_k7q2 goldbach_leaf4_block_0073_k7q2

private theorem goldbach_leaf4_chain_0074_k7q2 : GoldbachOn (15001015002) (16481016482+20000018) :=
  goldbachOn_join (b := 16481016480) (by decide) goldbach_leaf4_chain_0073_k7q2 goldbach_leaf4_block_0074_k7q2

private theorem goldbach_leaf4_chain_0075_k7q2 : GoldbachOn (15001015002) (16501016502+20000018) :=
  goldbachOn_join (b := 16501016500) (by decide) goldbach_leaf4_chain_0074_k7q2 goldbach_leaf4_block_0075_k7q2

private theorem goldbach_leaf4_chain_0076_k7q2 : GoldbachOn (15001015002) (16521016522+20000018) :=
  goldbachOn_join (b := 16521016520) (by decide) goldbach_leaf4_chain_0075_k7q2 goldbach_leaf4_block_0076_k7q2

private theorem goldbach_leaf4_chain_0077_k7q2 : GoldbachOn (15001015002) (16541016542+20000018) :=
  goldbachOn_join (b := 16541016540) (by decide) goldbach_leaf4_chain_0076_k7q2 goldbach_leaf4_block_0077_k7q2

private theorem goldbach_leaf4_chain_0078_k7q2 : GoldbachOn (15001015002) (16561016562+20000018) :=
  goldbachOn_join (b := 16561016560) (by decide) goldbach_leaf4_chain_0077_k7q2 goldbach_leaf4_block_0078_k7q2

private theorem goldbach_leaf4_chain_0079_k7q2 : GoldbachOn (15001015002) (16581016582+20000018) :=
  goldbachOn_join (b := 16581016580) (by decide) goldbach_leaf4_chain_0078_k7q2 goldbach_leaf4_block_0079_k7q2

private theorem goldbach_leaf4_chain_0080_k7q2 : GoldbachOn (15001015002) (16601016602+20000018) :=
  goldbachOn_join (b := 16601016600) (by decide) goldbach_leaf4_chain_0079_k7q2 goldbach_leaf4_block_0080_k7q2

private theorem goldbach_leaf4_chain_0081_k7q2 : GoldbachOn (15001015002) (16621016622+20000018) :=
  goldbachOn_join (b := 16621016620) (by decide) goldbach_leaf4_chain_0080_k7q2 goldbach_leaf4_block_0081_k7q2

private theorem goldbach_leaf4_chain_0082_k7q2 : GoldbachOn (15001015002) (16641016642+20000018) :=
  goldbachOn_join (b := 16641016640) (by decide) goldbach_leaf4_chain_0081_k7q2 goldbach_leaf4_block_0082_k7q2

private theorem goldbach_leaf4_chain_0083_k7q2 : GoldbachOn (15001015002) (16661016662+20000018) :=
  goldbachOn_join (b := 16661016660) (by decide) goldbach_leaf4_chain_0082_k7q2 goldbach_leaf4_block_0083_k7q2

private theorem goldbach_leaf4_chain_0084_k7q2 : GoldbachOn (15001015002) (16681016682+20000018) :=
  goldbachOn_join (b := 16681016680) (by decide) goldbach_leaf4_chain_0083_k7q2 goldbach_leaf4_block_0084_k7q2

private theorem goldbach_leaf4_chain_0085_k7q2 : GoldbachOn (15001015002) (16701016702+20000018) :=
  goldbachOn_join (b := 16701016700) (by decide) goldbach_leaf4_chain_0084_k7q2 goldbach_leaf4_block_0085_k7q2

private theorem goldbach_leaf4_chain_0086_k7q2 : GoldbachOn (15001015002) (16721016722+20000018) :=
  goldbachOn_join (b := 16721016720) (by decide) goldbach_leaf4_chain_0085_k7q2 goldbach_leaf4_block_0086_k7q2

private theorem goldbach_leaf4_chain_0087_k7q2 : GoldbachOn (15001015002) (16741016742+20000018) :=
  goldbachOn_join (b := 16741016740) (by decide) goldbach_leaf4_chain_0086_k7q2 goldbach_leaf4_block_0087_k7q2

private theorem goldbach_leaf4_chain_0088_k7q2 : GoldbachOn (15001015002) (16761016762+20000018) :=
  goldbachOn_join (b := 16761016760) (by decide) goldbach_leaf4_chain_0087_k7q2 goldbach_leaf4_block_0088_k7q2

private theorem goldbach_leaf4_chain_0089_k7q2 : GoldbachOn (15001015002) (16781016782+20000018) :=
  goldbachOn_join (b := 16781016780) (by decide) goldbach_leaf4_chain_0088_k7q2 goldbach_leaf4_block_0089_k7q2

private theorem goldbach_leaf4_chain_0090_k7q2 : GoldbachOn (15001015002) (16801016802+20000018) :=
  goldbachOn_join (b := 16801016800) (by decide) goldbach_leaf4_chain_0089_k7q2 goldbach_leaf4_block_0090_k7q2

private theorem goldbach_leaf4_chain_0091_k7q2 : GoldbachOn (15001015002) (16821016822+20000018) :=
  goldbachOn_join (b := 16821016820) (by decide) goldbach_leaf4_chain_0090_k7q2 goldbach_leaf4_block_0091_k7q2

private theorem goldbach_leaf4_chain_0092_k7q2 : GoldbachOn (15001015002) (16841016842+20000018) :=
  goldbachOn_join (b := 16841016840) (by decide) goldbach_leaf4_chain_0091_k7q2 goldbach_leaf4_block_0092_k7q2

private theorem goldbach_leaf4_chain_0093_k7q2 : GoldbachOn (15001015002) (16861016862+20000018) :=
  goldbachOn_join (b := 16861016860) (by decide) goldbach_leaf4_chain_0092_k7q2 goldbach_leaf4_block_0093_k7q2

private theorem goldbach_leaf4_chain_0094_k7q2 : GoldbachOn (15001015002) (16881016882+20000018) :=
  goldbachOn_join (b := 16881016880) (by decide) goldbach_leaf4_chain_0093_k7q2 goldbach_leaf4_block_0094_k7q2

private theorem goldbach_leaf4_chain_0095_k7q2 : GoldbachOn (15001015002) (16901016902+20000018) :=
  goldbachOn_join (b := 16901016900) (by decide) goldbach_leaf4_chain_0094_k7q2 goldbach_leaf4_block_0095_k7q2

private theorem goldbach_leaf4_chain_0096_k7q2 : GoldbachOn (15001015002) (16921016922+20000018) :=
  goldbachOn_join (b := 16921016920) (by decide) goldbach_leaf4_chain_0095_k7q2 goldbach_leaf4_block_0096_k7q2

private theorem goldbach_leaf4_chain_0097_k7q2 : GoldbachOn (15001015002) (16941016942+20000018) :=
  goldbachOn_join (b := 16941016940) (by decide) goldbach_leaf4_chain_0096_k7q2 goldbach_leaf4_block_0097_k7q2

private theorem goldbach_leaf4_chain_0098_k7q2 : GoldbachOn (15001015002) (16961016962+20000018) :=
  goldbachOn_join (b := 16961016960) (by decide) goldbach_leaf4_chain_0097_k7q2 goldbach_leaf4_block_0098_k7q2

private theorem goldbach_leaf4_chain_0099_k7q2 : GoldbachOn (15001015002) (16981016982+20000018) :=
  goldbachOn_join (b := 16981016980) (by decide) goldbach_leaf4_chain_0098_k7q2 goldbach_leaf4_block_0099_k7q2

private theorem goldbach_leaf4_chain_0100_k7q2 : GoldbachOn (15001015002) (17001017002+20000018) :=
  goldbachOn_join (b := 17001017000) (by decide) goldbach_leaf4_chain_0099_k7q2 goldbach_leaf4_block_0100_k7q2

private theorem goldbach_leaf4_chain_0101_k7q2 : GoldbachOn (15001015002) (17021017022+20000018) :=
  goldbachOn_join (b := 17021017020) (by decide) goldbach_leaf4_chain_0100_k7q2 goldbach_leaf4_block_0101_k7q2

private theorem goldbach_leaf4_chain_0102_k7q2 : GoldbachOn (15001015002) (17041017042+20000018) :=
  goldbachOn_join (b := 17041017040) (by decide) goldbach_leaf4_chain_0101_k7q2 goldbach_leaf4_block_0102_k7q2

private theorem goldbach_leaf4_chain_0103_k7q2 : GoldbachOn (15001015002) (17061017062+20000018) :=
  goldbachOn_join (b := 17061017060) (by decide) goldbach_leaf4_chain_0102_k7q2 goldbach_leaf4_block_0103_k7q2

private theorem goldbach_leaf4_chain_0104_k7q2 : GoldbachOn (15001015002) (17081017082+20000018) :=
  goldbachOn_join (b := 17081017080) (by decide) goldbach_leaf4_chain_0103_k7q2 goldbach_leaf4_block_0104_k7q2

private theorem goldbach_leaf4_chain_0105_k7q2 : GoldbachOn (15001015002) (17101017102+20000018) :=
  goldbachOn_join (b := 17101017100) (by decide) goldbach_leaf4_chain_0104_k7q2 goldbach_leaf4_block_0105_k7q2

private theorem goldbach_leaf4_chain_0106_k7q2 : GoldbachOn (15001015002) (17121017122+20000018) :=
  goldbachOn_join (b := 17121017120) (by decide) goldbach_leaf4_chain_0105_k7q2 goldbach_leaf4_block_0106_k7q2

private theorem goldbach_leaf4_chain_0107_k7q2 : GoldbachOn (15001015002) (17141017142+20000018) :=
  goldbachOn_join (b := 17141017140) (by decide) goldbach_leaf4_chain_0106_k7q2 goldbach_leaf4_block_0107_k7q2

private theorem goldbach_leaf4_chain_0108_k7q2 : GoldbachOn (15001015002) (17161017162+20000018) :=
  goldbachOn_join (b := 17161017160) (by decide) goldbach_leaf4_chain_0107_k7q2 goldbach_leaf4_block_0108_k7q2

private theorem goldbach_leaf4_chain_0109_k7q2 : GoldbachOn (15001015002) (17181017182+20000018) :=
  goldbachOn_join (b := 17181017180) (by decide) goldbach_leaf4_chain_0108_k7q2 goldbach_leaf4_block_0109_k7q2

private theorem goldbach_leaf4_chain_0110_k7q2 : GoldbachOn (15001015002) (17201017202+20000018) :=
  goldbachOn_join (b := 17201017200) (by decide) goldbach_leaf4_chain_0109_k7q2 goldbach_leaf4_block_0110_k7q2

private theorem goldbach_leaf4_chain_0111_k7q2 : GoldbachOn (15001015002) (17221017222+20000018) :=
  goldbachOn_join (b := 17221017220) (by decide) goldbach_leaf4_chain_0110_k7q2 goldbach_leaf4_block_0111_k7q2

private theorem goldbach_leaf4_chain_0112_k7q2 : GoldbachOn (15001015002) (17241017242+20000018) :=
  goldbachOn_join (b := 17241017240) (by decide) goldbach_leaf4_chain_0111_k7q2 goldbach_leaf4_block_0112_k7q2

private theorem goldbach_leaf4_chain_0113_k7q2 : GoldbachOn (15001015002) (17261017262+20000018) :=
  goldbachOn_join (b := 17261017260) (by decide) goldbach_leaf4_chain_0112_k7q2 goldbach_leaf4_block_0113_k7q2

private theorem goldbach_leaf4_chain_0114_k7q2 : GoldbachOn (15001015002) (17281017282+20000018) :=
  goldbachOn_join (b := 17281017280) (by decide) goldbach_leaf4_chain_0113_k7q2 goldbach_leaf4_block_0114_k7q2

private theorem goldbach_leaf4_chain_0115_k7q2 : GoldbachOn (15001015002) (17301017302+20000018) :=
  goldbachOn_join (b := 17301017300) (by decide) goldbach_leaf4_chain_0114_k7q2 goldbach_leaf4_block_0115_k7q2

private theorem goldbach_leaf4_chain_0116_k7q2 : GoldbachOn (15001015002) (17321017322+20000018) :=
  goldbachOn_join (b := 17321017320) (by decide) goldbach_leaf4_chain_0115_k7q2 goldbach_leaf4_block_0116_k7q2

private theorem goldbach_leaf4_chain_0117_k7q2 : GoldbachOn (15001015002) (17341017342+20000018) :=
  goldbachOn_join (b := 17341017340) (by decide) goldbach_leaf4_chain_0116_k7q2 goldbach_leaf4_block_0117_k7q2

private theorem goldbach_leaf4_chain_0118_k7q2 : GoldbachOn (15001015002) (17361017362+20000018) :=
  goldbachOn_join (b := 17361017360) (by decide) goldbach_leaf4_chain_0117_k7q2 goldbach_leaf4_block_0118_k7q2

private theorem goldbach_leaf4_chain_0119_k7q2 : GoldbachOn (15001015002) (17381017382+20000018) :=
  goldbachOn_join (b := 17381017380) (by decide) goldbach_leaf4_chain_0118_k7q2 goldbach_leaf4_block_0119_k7q2

private theorem goldbach_leaf4_chain_0120_k7q2 : GoldbachOn (15001015002) (17401017402+20000018) :=
  goldbachOn_join (b := 17401017400) (by decide) goldbach_leaf4_chain_0119_k7q2 goldbach_leaf4_block_0120_k7q2

private theorem goldbach_leaf4_chain_0121_k7q2 : GoldbachOn (15001015002) (17421017422+20000018) :=
  goldbachOn_join (b := 17421017420) (by decide) goldbach_leaf4_chain_0120_k7q2 goldbach_leaf4_block_0121_k7q2

private theorem goldbach_leaf4_chain_0122_k7q2 : GoldbachOn (15001015002) (17441017442+20000018) :=
  goldbachOn_join (b := 17441017440) (by decide) goldbach_leaf4_chain_0121_k7q2 goldbach_leaf4_block_0122_k7q2

private theorem goldbach_leaf4_chain_0123_k7q2 : GoldbachOn (15001015002) (17461017462+20000018) :=
  goldbachOn_join (b := 17461017460) (by decide) goldbach_leaf4_chain_0122_k7q2 goldbach_leaf4_block_0123_k7q2

private theorem goldbach_leaf4_chain_0124_k7q2 : GoldbachOn (15001015002) (17481017482+20000018) :=
  goldbachOn_join (b := 17481017480) (by decide) goldbach_leaf4_chain_0123_k7q2 goldbach_leaf4_block_0124_k7q2

private theorem goldbach_leaf4_chain_0125_k7q2 : GoldbachOn (15001015002) (17501017502+20000018) :=
  goldbachOn_join (b := 17501017500) (by decide) goldbach_leaf4_chain_0124_k7q2 goldbach_leaf4_block_0125_k7q2

private theorem goldbach_leaf4_chain_0126_k7q2 : GoldbachOn (15001015002) (17521017522+20000018) :=
  goldbachOn_join (b := 17521017520) (by decide) goldbach_leaf4_chain_0125_k7q2 goldbach_leaf4_block_0126_k7q2

private theorem goldbach_leaf4_chain_0127_k7q2 : GoldbachOn (15001015002) (17541017542+20000018) :=
  goldbachOn_join (b := 17541017540) (by decide) goldbach_leaf4_chain_0126_k7q2 goldbach_leaf4_block_0127_k7q2

private theorem goldbach_leaf4_chain_0128_k7q2 : GoldbachOn (15001015002) (17561017562+20000018) :=
  goldbachOn_join (b := 17561017560) (by decide) goldbach_leaf4_chain_0127_k7q2 goldbach_leaf4_block_0128_k7q2

private theorem goldbach_leaf4_chain_0129_k7q2 : GoldbachOn (15001015002) (17581017582+20000018) :=
  goldbachOn_join (b := 17581017580) (by decide) goldbach_leaf4_chain_0128_k7q2 goldbach_leaf4_block_0129_k7q2

private theorem goldbach_leaf4_chain_0130_k7q2 : GoldbachOn (15001015002) (17601017602+20000018) :=
  goldbachOn_join (b := 17601017600) (by decide) goldbach_leaf4_chain_0129_k7q2 goldbach_leaf4_block_0130_k7q2

private theorem goldbach_leaf4_chain_0131_k7q2 : GoldbachOn (15001015002) (17621017622+20000018) :=
  goldbachOn_join (b := 17621017620) (by decide) goldbach_leaf4_chain_0130_k7q2 goldbach_leaf4_block_0131_k7q2

private theorem goldbach_leaf4_chain_0132_k7q2 : GoldbachOn (15001015002) (17641017642+20000018) :=
  goldbachOn_join (b := 17641017640) (by decide) goldbach_leaf4_chain_0131_k7q2 goldbach_leaf4_block_0132_k7q2

private theorem goldbach_leaf4_chain_0133_k7q2 : GoldbachOn (15001015002) (17661017662+20000018) :=
  goldbachOn_join (b := 17661017660) (by decide) goldbach_leaf4_chain_0132_k7q2 goldbach_leaf4_block_0133_k7q2

private theorem goldbach_leaf4_chain_0134_k7q2 : GoldbachOn (15001015002) (17681017682+20000018) :=
  goldbachOn_join (b := 17681017680) (by decide) goldbach_leaf4_chain_0133_k7q2 goldbach_leaf4_block_0134_k7q2

private theorem goldbach_leaf4_chain_0135_k7q2 : GoldbachOn (15001015002) (17701017702+20000018) :=
  goldbachOn_join (b := 17701017700) (by decide) goldbach_leaf4_chain_0134_k7q2 goldbach_leaf4_block_0135_k7q2

private theorem goldbach_leaf4_chain_0136_k7q2 : GoldbachOn (15001015002) (17721017722+20000018) :=
  goldbachOn_join (b := 17721017720) (by decide) goldbach_leaf4_chain_0135_k7q2 goldbach_leaf4_block_0136_k7q2

private theorem goldbach_leaf4_chain_0137_k7q2 : GoldbachOn (15001015002) (17741017742+20000018) :=
  goldbachOn_join (b := 17741017740) (by decide) goldbach_leaf4_chain_0136_k7q2 goldbach_leaf4_block_0137_k7q2

private theorem goldbach_leaf4_chain_0138_k7q2 : GoldbachOn (15001015002) (17761017762+20000018) :=
  goldbachOn_join (b := 17761017760) (by decide) goldbach_leaf4_chain_0137_k7q2 goldbach_leaf4_block_0138_k7q2

private theorem goldbach_leaf4_chain_0139_k7q2 : GoldbachOn (15001015002) (17781017782+20000018) :=
  goldbachOn_join (b := 17781017780) (by decide) goldbach_leaf4_chain_0138_k7q2 goldbach_leaf4_block_0139_k7q2

private theorem goldbach_leaf4_chain_0140_k7q2 : GoldbachOn (15001015002) (17801017802+20000018) :=
  goldbachOn_join (b := 17801017800) (by decide) goldbach_leaf4_chain_0139_k7q2 goldbach_leaf4_block_0140_k7q2

private theorem goldbach_leaf4_chain_0141_k7q2 : GoldbachOn (15001015002) (17821017822+20000018) :=
  goldbachOn_join (b := 17821017820) (by decide) goldbach_leaf4_chain_0140_k7q2 goldbach_leaf4_block_0141_k7q2

private theorem goldbach_leaf4_chain_0142_k7q2 : GoldbachOn (15001015002) (17841017842+20000018) :=
  goldbachOn_join (b := 17841017840) (by decide) goldbach_leaf4_chain_0141_k7q2 goldbach_leaf4_block_0142_k7q2

private theorem goldbach_leaf4_chain_0143_k7q2 : GoldbachOn (15001015002) (17861017862+20000018) :=
  goldbachOn_join (b := 17861017860) (by decide) goldbach_leaf4_chain_0142_k7q2 goldbach_leaf4_block_0143_k7q2

private theorem goldbach_leaf4_chain_0144_k7q2 : GoldbachOn (15001015002) (17881017882+20000018) :=
  goldbachOn_join (b := 17881017880) (by decide) goldbach_leaf4_chain_0143_k7q2 goldbach_leaf4_block_0144_k7q2

private theorem goldbach_leaf4_chain_0145_k7q2 : GoldbachOn (15001015002) (17901017902+20000018) :=
  goldbachOn_join (b := 17901017900) (by decide) goldbach_leaf4_chain_0144_k7q2 goldbach_leaf4_block_0145_k7q2

private theorem goldbach_leaf4_chain_0146_k7q2 : GoldbachOn (15001015002) (17921017922+20000018) :=
  goldbachOn_join (b := 17921017920) (by decide) goldbach_leaf4_chain_0145_k7q2 goldbach_leaf4_block_0146_k7q2

private theorem goldbach_leaf4_chain_0147_k7q2 : GoldbachOn (15001015002) (17941017942+20000018) :=
  goldbachOn_join (b := 17941017940) (by decide) goldbach_leaf4_chain_0146_k7q2 goldbach_leaf4_block_0147_k7q2

private theorem goldbach_leaf4_chain_0148_k7q2 : GoldbachOn (15001015002) (17961017962+20000018) :=
  goldbachOn_join (b := 17961017960) (by decide) goldbach_leaf4_chain_0147_k7q2 goldbach_leaf4_block_0148_k7q2

private theorem goldbach_leaf4_chain_0149_k7q2 : GoldbachOn (15001015002) (17981017982+20000018) :=
  goldbachOn_join (b := 17981017980) (by decide) goldbach_leaf4_chain_0148_k7q2 goldbach_leaf4_block_0149_k7q2

private theorem goldbach_leaf4_chain_0150_k7q2 : GoldbachOn (15001015002) (18001018002+20000018) :=
  goldbachOn_join (b := 18001018000) (by decide) goldbach_leaf4_chain_0149_k7q2 goldbach_leaf4_block_0150_k7q2

private theorem goldbach_leaf4_chain_0151_k7q2 : GoldbachOn (15001015002) (18021018022+20000018) :=
  goldbachOn_join (b := 18021018020) (by decide) goldbach_leaf4_chain_0150_k7q2 goldbach_leaf4_block_0151_k7q2

private theorem goldbach_leaf4_chain_0152_k7q2 : GoldbachOn (15001015002) (18041018042+20000018) :=
  goldbachOn_join (b := 18041018040) (by decide) goldbach_leaf4_chain_0151_k7q2 goldbach_leaf4_block_0152_k7q2

private theorem goldbach_leaf4_chain_0153_k7q2 : GoldbachOn (15001015002) (18061018062+20000018) :=
  goldbachOn_join (b := 18061018060) (by decide) goldbach_leaf4_chain_0152_k7q2 goldbach_leaf4_block_0153_k7q2

private theorem goldbach_leaf4_chain_0154_k7q2 : GoldbachOn (15001015002) (18081018082+20000018) :=
  goldbachOn_join (b := 18081018080) (by decide) goldbach_leaf4_chain_0153_k7q2 goldbach_leaf4_block_0154_k7q2

private theorem goldbach_leaf4_chain_0155_k7q2 : GoldbachOn (15001015002) (18101018102+20000018) :=
  goldbachOn_join (b := 18101018100) (by decide) goldbach_leaf4_chain_0154_k7q2 goldbach_leaf4_block_0155_k7q2

private theorem goldbach_leaf4_chain_0156_k7q2 : GoldbachOn (15001015002) (18121018122+20000018) :=
  goldbachOn_join (b := 18121018120) (by decide) goldbach_leaf4_chain_0155_k7q2 goldbach_leaf4_block_0156_k7q2

private theorem goldbach_leaf4_chain_0157_k7q2 : GoldbachOn (15001015002) (18141018142+20000018) :=
  goldbachOn_join (b := 18141018140) (by decide) goldbach_leaf4_chain_0156_k7q2 goldbach_leaf4_block_0157_k7q2

private theorem goldbach_leaf4_chain_0158_k7q2 : GoldbachOn (15001015002) (18161018162+20000018) :=
  goldbachOn_join (b := 18161018160) (by decide) goldbach_leaf4_chain_0157_k7q2 goldbach_leaf4_block_0158_k7q2

private theorem goldbach_leaf4_chain_0159_k7q2 : GoldbachOn (15001015002) (18181018182+20000018) :=
  goldbachOn_join (b := 18181018180) (by decide) goldbach_leaf4_chain_0158_k7q2 goldbach_leaf4_block_0159_k7q2

private theorem goldbach_leaf4_chain_0160_k7q2 : GoldbachOn (15001015002) (18201018202+20000018) :=
  goldbachOn_join (b := 18201018200) (by decide) goldbach_leaf4_chain_0159_k7q2 goldbach_leaf4_block_0160_k7q2

private theorem goldbach_leaf4_chain_0161_k7q2 : GoldbachOn (15001015002) (18221018222+20000018) :=
  goldbachOn_join (b := 18221018220) (by decide) goldbach_leaf4_chain_0160_k7q2 goldbach_leaf4_block_0161_k7q2

private theorem goldbach_leaf4_chain_0162_k7q2 : GoldbachOn (15001015002) (18241018242+20000018) :=
  goldbachOn_join (b := 18241018240) (by decide) goldbach_leaf4_chain_0161_k7q2 goldbach_leaf4_block_0162_k7q2

private theorem goldbach_leaf4_chain_0163_k7q2 : GoldbachOn (15001015002) (18261018262+20000018) :=
  goldbachOn_join (b := 18261018260) (by decide) goldbach_leaf4_chain_0162_k7q2 goldbach_leaf4_block_0163_k7q2

private theorem goldbach_leaf4_chain_0164_k7q2 : GoldbachOn (15001015002) (18281018282+20000018) :=
  goldbachOn_join (b := 18281018280) (by decide) goldbach_leaf4_chain_0163_k7q2 goldbach_leaf4_block_0164_k7q2

private theorem goldbach_leaf4_chain_0165_k7q2 : GoldbachOn (15001015002) (18301018302+20000018) :=
  goldbachOn_join (b := 18301018300) (by decide) goldbach_leaf4_chain_0164_k7q2 goldbach_leaf4_block_0165_k7q2

private theorem goldbach_leaf4_chain_0166_k7q2 : GoldbachOn (15001015002) (18321018322+20000018) :=
  goldbachOn_join (b := 18321018320) (by decide) goldbach_leaf4_chain_0165_k7q2 goldbach_leaf4_block_0166_k7q2

private theorem goldbach_leaf4_chain_0167_k7q2 : GoldbachOn (15001015002) (18341018342+20000018) :=
  goldbachOn_join (b := 18341018340) (by decide) goldbach_leaf4_chain_0166_k7q2 goldbach_leaf4_block_0167_k7q2

private theorem goldbach_leaf4_chain_0168_k7q2 : GoldbachOn (15001015002) (18361018362+20000018) :=
  goldbachOn_join (b := 18361018360) (by decide) goldbach_leaf4_chain_0167_k7q2 goldbach_leaf4_block_0168_k7q2

private theorem goldbach_leaf4_chain_0169_k7q2 : GoldbachOn (15001015002) (18381018382+20000018) :=
  goldbachOn_join (b := 18381018380) (by decide) goldbach_leaf4_chain_0168_k7q2 goldbach_leaf4_block_0169_k7q2

private theorem goldbach_leaf4_chain_0170_k7q2 : GoldbachOn (15001015002) (18401018402+20000018) :=
  goldbachOn_join (b := 18401018400) (by decide) goldbach_leaf4_chain_0169_k7q2 goldbach_leaf4_block_0170_k7q2

private theorem goldbach_leaf4_chain_0171_k7q2 : GoldbachOn (15001015002) (18421018422+20000018) :=
  goldbachOn_join (b := 18421018420) (by decide) goldbach_leaf4_chain_0170_k7q2 goldbach_leaf4_block_0171_k7q2

private theorem goldbach_leaf4_chain_0172_k7q2 : GoldbachOn (15001015002) (18441018442+20000018) :=
  goldbachOn_join (b := 18441018440) (by decide) goldbach_leaf4_chain_0171_k7q2 goldbach_leaf4_block_0172_k7q2

private theorem goldbach_leaf4_chain_0173_k7q2 : GoldbachOn (15001015002) (18461018462+20000018) :=
  goldbachOn_join (b := 18461018460) (by decide) goldbach_leaf4_chain_0172_k7q2 goldbach_leaf4_block_0173_k7q2

private theorem goldbach_leaf4_chain_0174_k7q2 : GoldbachOn (15001015002) (18481018482+20000018) :=
  goldbachOn_join (b := 18481018480) (by decide) goldbach_leaf4_chain_0173_k7q2 goldbach_leaf4_block_0174_k7q2

private theorem goldbach_leaf4_chain_0175_k7q2 : GoldbachOn (15001015002) (18501018502+20000018) :=
  goldbachOn_join (b := 18501018500) (by decide) goldbach_leaf4_chain_0174_k7q2 goldbach_leaf4_block_0175_k7q2

private theorem goldbach_leaf4_chain_0176_k7q2 : GoldbachOn (15001015002) (18521018522+20000018) :=
  goldbachOn_join (b := 18521018520) (by decide) goldbach_leaf4_chain_0175_k7q2 goldbach_leaf4_block_0176_k7q2

private theorem goldbach_leaf4_chain_0177_k7q2 : GoldbachOn (15001015002) (18541018542+20000018) :=
  goldbachOn_join (b := 18541018540) (by decide) goldbach_leaf4_chain_0176_k7q2 goldbach_leaf4_block_0177_k7q2

private theorem goldbach_leaf4_chain_0178_k7q2 : GoldbachOn (15001015002) (18561018562+20000018) :=
  goldbachOn_join (b := 18561018560) (by decide) goldbach_leaf4_chain_0177_k7q2 goldbach_leaf4_block_0178_k7q2

private theorem goldbach_leaf4_chain_0179_k7q2 : GoldbachOn (15001015002) (18581018582+20000018) :=
  goldbachOn_join (b := 18581018580) (by decide) goldbach_leaf4_chain_0178_k7q2 goldbach_leaf4_block_0179_k7q2

private theorem goldbach_leaf4_chain_0180_k7q2 : GoldbachOn (15001015002) (18601018602+20000018) :=
  goldbachOn_join (b := 18601018600) (by decide) goldbach_leaf4_chain_0179_k7q2 goldbach_leaf4_block_0180_k7q2

private theorem goldbach_leaf4_chain_0181_k7q2 : GoldbachOn (15001015002) (18621018622+20000018) :=
  goldbachOn_join (b := 18621018620) (by decide) goldbach_leaf4_chain_0180_k7q2 goldbach_leaf4_block_0181_k7q2

private theorem goldbach_leaf4_chain_0182_k7q2 : GoldbachOn (15001015002) (18641018642+20000018) :=
  goldbachOn_join (b := 18641018640) (by decide) goldbach_leaf4_chain_0181_k7q2 goldbach_leaf4_block_0182_k7q2

private theorem goldbach_leaf4_chain_0183_k7q2 : GoldbachOn (15001015002) (18661018662+20000018) :=
  goldbachOn_join (b := 18661018660) (by decide) goldbach_leaf4_chain_0182_k7q2 goldbach_leaf4_block_0183_k7q2

private theorem goldbach_leaf4_chain_0184_k7q2 : GoldbachOn (15001015002) (18681018682+20000018) :=
  goldbachOn_join (b := 18681018680) (by decide) goldbach_leaf4_chain_0183_k7q2 goldbach_leaf4_block_0184_k7q2

private theorem goldbach_leaf4_chain_0185_k7q2 : GoldbachOn (15001015002) (18701018702+20000018) :=
  goldbachOn_join (b := 18701018700) (by decide) goldbach_leaf4_chain_0184_k7q2 goldbach_leaf4_block_0185_k7q2

private theorem goldbach_leaf4_chain_0186_k7q2 : GoldbachOn (15001015002) (18721018722+20000018) :=
  goldbachOn_join (b := 18721018720) (by decide) goldbach_leaf4_chain_0185_k7q2 goldbach_leaf4_block_0186_k7q2

private theorem goldbach_leaf4_chain_0187_k7q2 : GoldbachOn (15001015002) (18741018742+20000018) :=
  goldbachOn_join (b := 18741018740) (by decide) goldbach_leaf4_chain_0186_k7q2 goldbach_leaf4_block_0187_k7q2

private theorem goldbach_leaf4_chain_0188_k7q2 : GoldbachOn (15001015002) (18761018762+20000018) :=
  goldbachOn_join (b := 18761018760) (by decide) goldbach_leaf4_chain_0187_k7q2 goldbach_leaf4_block_0188_k7q2

private theorem goldbach_leaf4_chain_0189_k7q2 : GoldbachOn (15001015002) (18781018782+20000018) :=
  goldbachOn_join (b := 18781018780) (by decide) goldbach_leaf4_chain_0188_k7q2 goldbach_leaf4_block_0189_k7q2

private theorem goldbach_leaf4_chain_0190_k7q2 : GoldbachOn (15001015002) (18801018802+20000018) :=
  goldbachOn_join (b := 18801018800) (by decide) goldbach_leaf4_chain_0189_k7q2 goldbach_leaf4_block_0190_k7q2

private theorem goldbach_leaf4_chain_0191_k7q2 : GoldbachOn (15001015002) (18821018822+20000018) :=
  goldbachOn_join (b := 18821018820) (by decide) goldbach_leaf4_chain_0190_k7q2 goldbach_leaf4_block_0191_k7q2

private theorem goldbach_leaf4_chain_0192_k7q2 : GoldbachOn (15001015002) (18841018842+20000018) :=
  goldbachOn_join (b := 18841018840) (by decide) goldbach_leaf4_chain_0191_k7q2 goldbach_leaf4_block_0192_k7q2

private theorem goldbach_leaf4_chain_0193_k7q2 : GoldbachOn (15001015002) (18861018862+20000018) :=
  goldbachOn_join (b := 18861018860) (by decide) goldbach_leaf4_chain_0192_k7q2 goldbach_leaf4_block_0193_k7q2

private theorem goldbach_leaf4_chain_0194_k7q2 : GoldbachOn (15001015002) (18881018882+20000018) :=
  goldbachOn_join (b := 18881018880) (by decide) goldbach_leaf4_chain_0193_k7q2 goldbach_leaf4_block_0194_k7q2

private theorem goldbach_leaf4_chain_0195_k7q2 : GoldbachOn (15001015002) (18901018902+20000018) :=
  goldbachOn_join (b := 18901018900) (by decide) goldbach_leaf4_chain_0194_k7q2 goldbach_leaf4_block_0195_k7q2

private theorem goldbach_leaf4_chain_0196_k7q2 : GoldbachOn (15001015002) (18921018922+20000018) :=
  goldbachOn_join (b := 18921018920) (by decide) goldbach_leaf4_chain_0195_k7q2 goldbach_leaf4_block_0196_k7q2

private theorem goldbach_leaf4_chain_0197_k7q2 : GoldbachOn (15001015002) (18941018942+20000018) :=
  goldbachOn_join (b := 18941018940) (by decide) goldbach_leaf4_chain_0196_k7q2 goldbach_leaf4_block_0197_k7q2

private theorem goldbach_leaf4_chain_0198_k7q2 : GoldbachOn (15001015002) (18961018962+20000018) :=
  goldbachOn_join (b := 18961018960) (by decide) goldbach_leaf4_chain_0197_k7q2 goldbach_leaf4_block_0198_k7q2

private theorem goldbach_leaf4_chain_0199_k7q2 : GoldbachOn (15001015002) (18981018982+20000018) :=
  goldbachOn_join (b := 18981018980) (by decide) goldbach_leaf4_chain_0198_k7q2 goldbach_leaf4_block_0199_k7q2

private theorem goldbach_leaf4_chain_0200_k7q2 : GoldbachOn (15001015002) (19001019002+20000018) :=
  goldbachOn_join (b := 19001019000) (by decide) goldbach_leaf4_chain_0199_k7q2 goldbach_leaf4_block_0200_k7q2

private theorem goldbach_leaf4_chain_0201_k7q2 : GoldbachOn (15001015002) (19021019022+20000018) :=
  goldbachOn_join (b := 19021019020) (by decide) goldbach_leaf4_chain_0200_k7q2 goldbach_leaf4_block_0201_k7q2

private theorem goldbach_leaf4_chain_0202_k7q2 : GoldbachOn (15001015002) (19041019042+20000018) :=
  goldbachOn_join (b := 19041019040) (by decide) goldbach_leaf4_chain_0201_k7q2 goldbach_leaf4_block_0202_k7q2

private theorem goldbach_leaf4_chain_0203_k7q2 : GoldbachOn (15001015002) (19061019062+20000018) :=
  goldbachOn_join (b := 19061019060) (by decide) goldbach_leaf4_chain_0202_k7q2 goldbach_leaf4_block_0203_k7q2

private theorem goldbach_leaf4_chain_0204_k7q2 : GoldbachOn (15001015002) (19081019082+20000018) :=
  goldbachOn_join (b := 19081019080) (by decide) goldbach_leaf4_chain_0203_k7q2 goldbach_leaf4_block_0204_k7q2

private theorem goldbach_leaf4_chain_0205_k7q2 : GoldbachOn (15001015002) (19101019102+20000018) :=
  goldbachOn_join (b := 19101019100) (by decide) goldbach_leaf4_chain_0204_k7q2 goldbach_leaf4_block_0205_k7q2

private theorem goldbach_leaf4_chain_0206_k7q2 : GoldbachOn (15001015002) (19121019122+20000018) :=
  goldbachOn_join (b := 19121019120) (by decide) goldbach_leaf4_chain_0205_k7q2 goldbach_leaf4_block_0206_k7q2

private theorem goldbach_leaf4_chain_0207_k7q2 : GoldbachOn (15001015002) (19141019142+20000018) :=
  goldbachOn_join (b := 19141019140) (by decide) goldbach_leaf4_chain_0206_k7q2 goldbach_leaf4_block_0207_k7q2

private theorem goldbach_leaf4_chain_0208_k7q2 : GoldbachOn (15001015002) (19161019162+20000018) :=
  goldbachOn_join (b := 19161019160) (by decide) goldbach_leaf4_chain_0207_k7q2 goldbach_leaf4_block_0208_k7q2

private theorem goldbach_leaf4_chain_0209_k7q2 : GoldbachOn (15001015002) (19181019182+20000018) :=
  goldbachOn_join (b := 19181019180) (by decide) goldbach_leaf4_chain_0208_k7q2 goldbach_leaf4_block_0209_k7q2

private theorem goldbach_leaf4_chain_0210_k7q2 : GoldbachOn (15001015002) (19201019202+20000018) :=
  goldbachOn_join (b := 19201019200) (by decide) goldbach_leaf4_chain_0209_k7q2 goldbach_leaf4_block_0210_k7q2

private theorem goldbach_leaf4_chain_0211_k7q2 : GoldbachOn (15001015002) (19221019222+20000018) :=
  goldbachOn_join (b := 19221019220) (by decide) goldbach_leaf4_chain_0210_k7q2 goldbach_leaf4_block_0211_k7q2

private theorem goldbach_leaf4_chain_0212_k7q2 : GoldbachOn (15001015002) (19241019242+20000018) :=
  goldbachOn_join (b := 19241019240) (by decide) goldbach_leaf4_chain_0211_k7q2 goldbach_leaf4_block_0212_k7q2

private theorem goldbach_leaf4_chain_0213_k7q2 : GoldbachOn (15001015002) (19261019262+20000018) :=
  goldbachOn_join (b := 19261019260) (by decide) goldbach_leaf4_chain_0212_k7q2 goldbach_leaf4_block_0213_k7q2

private theorem goldbach_leaf4_chain_0214_k7q2 : GoldbachOn (15001015002) (19281019282+20000018) :=
  goldbachOn_join (b := 19281019280) (by decide) goldbach_leaf4_chain_0213_k7q2 goldbach_leaf4_block_0214_k7q2

private theorem goldbach_leaf4_chain_0215_k7q2 : GoldbachOn (15001015002) (19301019302+20000018) :=
  goldbachOn_join (b := 19301019300) (by decide) goldbach_leaf4_chain_0214_k7q2 goldbach_leaf4_block_0215_k7q2

private theorem goldbach_leaf4_chain_0216_k7q2 : GoldbachOn (15001015002) (19321019322+20000018) :=
  goldbachOn_join (b := 19321019320) (by decide) goldbach_leaf4_chain_0215_k7q2 goldbach_leaf4_block_0216_k7q2

private theorem goldbach_leaf4_chain_0217_k7q2 : GoldbachOn (15001015002) (19341019342+20000018) :=
  goldbachOn_join (b := 19341019340) (by decide) goldbach_leaf4_chain_0216_k7q2 goldbach_leaf4_block_0217_k7q2

private theorem goldbach_leaf4_chain_0218_k7q2 : GoldbachOn (15001015002) (19361019362+20000018) :=
  goldbachOn_join (b := 19361019360) (by decide) goldbach_leaf4_chain_0217_k7q2 goldbach_leaf4_block_0218_k7q2

private theorem goldbach_leaf4_chain_0219_k7q2 : GoldbachOn (15001015002) (19381019382+20000018) :=
  goldbachOn_join (b := 19381019380) (by decide) goldbach_leaf4_chain_0218_k7q2 goldbach_leaf4_block_0219_k7q2

private theorem goldbach_leaf4_chain_0220_k7q2 : GoldbachOn (15001015002) (19401019402+20000018) :=
  goldbachOn_join (b := 19401019400) (by decide) goldbach_leaf4_chain_0219_k7q2 goldbach_leaf4_block_0220_k7q2

private theorem goldbach_leaf4_chain_0221_k7q2 : GoldbachOn (15001015002) (19421019422+20000018) :=
  goldbachOn_join (b := 19421019420) (by decide) goldbach_leaf4_chain_0220_k7q2 goldbach_leaf4_block_0221_k7q2

private theorem goldbach_leaf4_chain_0222_k7q2 : GoldbachOn (15001015002) (19441019442+20000018) :=
  goldbachOn_join (b := 19441019440) (by decide) goldbach_leaf4_chain_0221_k7q2 goldbach_leaf4_block_0222_k7q2

private theorem goldbach_leaf4_chain_0223_k7q2 : GoldbachOn (15001015002) (19461019462+20000018) :=
  goldbachOn_join (b := 19461019460) (by decide) goldbach_leaf4_chain_0222_k7q2 goldbach_leaf4_block_0223_k7q2

private theorem goldbach_leaf4_chain_0224_k7q2 : GoldbachOn (15001015002) (19481019482+20000018) :=
  goldbachOn_join (b := 19481019480) (by decide) goldbach_leaf4_chain_0223_k7q2 goldbach_leaf4_block_0224_k7q2

private theorem goldbach_leaf4_chain_0225_k7q2 : GoldbachOn (15001015002) (19501019502+20000018) :=
  goldbachOn_join (b := 19501019500) (by decide) goldbach_leaf4_chain_0224_k7q2 goldbach_leaf4_block_0225_k7q2

private theorem goldbach_leaf4_chain_0226_k7q2 : GoldbachOn (15001015002) (19521019522+20000018) :=
  goldbachOn_join (b := 19521019520) (by decide) goldbach_leaf4_chain_0225_k7q2 goldbach_leaf4_block_0226_k7q2

private theorem goldbach_leaf4_chain_0227_k7q2 : GoldbachOn (15001015002) (19541019542+20000018) :=
  goldbachOn_join (b := 19541019540) (by decide) goldbach_leaf4_chain_0226_k7q2 goldbach_leaf4_block_0227_k7q2

private theorem goldbach_leaf4_chain_0228_k7q2 : GoldbachOn (15001015002) (19561019562+20000018) :=
  goldbachOn_join (b := 19561019560) (by decide) goldbach_leaf4_chain_0227_k7q2 goldbach_leaf4_block_0228_k7q2

private theorem goldbach_leaf4_chain_0229_k7q2 : GoldbachOn (15001015002) (19581019582+20000018) :=
  goldbachOn_join (b := 19581019580) (by decide) goldbach_leaf4_chain_0228_k7q2 goldbach_leaf4_block_0229_k7q2

private theorem goldbach_leaf4_chain_0230_k7q2 : GoldbachOn (15001015002) (19601019602+20000018) :=
  goldbachOn_join (b := 19601019600) (by decide) goldbach_leaf4_chain_0229_k7q2 goldbach_leaf4_block_0230_k7q2

private theorem goldbach_leaf4_chain_0231_k7q2 : GoldbachOn (15001015002) (19621019622+20000018) :=
  goldbachOn_join (b := 19621019620) (by decide) goldbach_leaf4_chain_0230_k7q2 goldbach_leaf4_block_0231_k7q2

private theorem goldbach_leaf4_chain_0232_k7q2 : GoldbachOn (15001015002) (19641019642+20000018) :=
  goldbachOn_join (b := 19641019640) (by decide) goldbach_leaf4_chain_0231_k7q2 goldbach_leaf4_block_0232_k7q2

private theorem goldbach_leaf4_chain_0233_k7q2 : GoldbachOn (15001015002) (19661019662+20000018) :=
  goldbachOn_join (b := 19661019660) (by decide) goldbach_leaf4_chain_0232_k7q2 goldbach_leaf4_block_0233_k7q2

private theorem goldbach_leaf4_chain_0234_k7q2 : GoldbachOn (15001015002) (19681019682+20000018) :=
  goldbachOn_join (b := 19681019680) (by decide) goldbach_leaf4_chain_0233_k7q2 goldbach_leaf4_block_0234_k7q2

private theorem goldbach_leaf4_chain_0235_k7q2 : GoldbachOn (15001015002) (19701019702+20000018) :=
  goldbachOn_join (b := 19701019700) (by decide) goldbach_leaf4_chain_0234_k7q2 goldbach_leaf4_block_0235_k7q2

private theorem goldbach_leaf4_chain_0236_k7q2 : GoldbachOn (15001015002) (19721019722+20000018) :=
  goldbachOn_join (b := 19721019720) (by decide) goldbach_leaf4_chain_0235_k7q2 goldbach_leaf4_block_0236_k7q2

private theorem goldbach_leaf4_chain_0237_k7q2 : GoldbachOn (15001015002) (19741019742+20000018) :=
  goldbachOn_join (b := 19741019740) (by decide) goldbach_leaf4_chain_0236_k7q2 goldbach_leaf4_block_0237_k7q2

private theorem goldbach_leaf4_chain_0238_k7q2 : GoldbachOn (15001015002) (19761019762+20000018) :=
  goldbachOn_join (b := 19761019760) (by decide) goldbach_leaf4_chain_0237_k7q2 goldbach_leaf4_block_0238_k7q2

private theorem goldbach_leaf4_chain_0239_k7q2 : GoldbachOn (15001015002) (19781019782+20000018) :=
  goldbachOn_join (b := 19781019780) (by decide) goldbach_leaf4_chain_0238_k7q2 goldbach_leaf4_block_0239_k7q2

private theorem goldbach_leaf4_chain_0240_k7q2 : GoldbachOn (15001015002) (19801019802+20000018) :=
  goldbachOn_join (b := 19801019800) (by decide) goldbach_leaf4_chain_0239_k7q2 goldbach_leaf4_block_0240_k7q2

private theorem goldbach_leaf4_chain_0241_k7q2 : GoldbachOn (15001015002) (19821019822+20000018) :=
  goldbachOn_join (b := 19821019820) (by decide) goldbach_leaf4_chain_0240_k7q2 goldbach_leaf4_block_0241_k7q2

private theorem goldbach_leaf4_chain_0242_k7q2 : GoldbachOn (15001015002) (19841019842+20000018) :=
  goldbachOn_join (b := 19841019840) (by decide) goldbach_leaf4_chain_0241_k7q2 goldbach_leaf4_block_0242_k7q2

private theorem goldbach_leaf4_chain_0243_k7q2 : GoldbachOn (15001015002) (19861019862+20000018) :=
  goldbachOn_join (b := 19861019860) (by decide) goldbach_leaf4_chain_0242_k7q2 goldbach_leaf4_block_0243_k7q2

private theorem goldbach_leaf4_chain_0244_k7q2 : GoldbachOn (15001015002) (19881019882+20000018) :=
  goldbachOn_join (b := 19881019880) (by decide) goldbach_leaf4_chain_0243_k7q2 goldbach_leaf4_block_0244_k7q2

private theorem goldbach_leaf4_chain_0245_k7q2 : GoldbachOn (15001015002) (19901019902+20000018) :=
  goldbachOn_join (b := 19901019900) (by decide) goldbach_leaf4_chain_0244_k7q2 goldbach_leaf4_block_0245_k7q2

private theorem goldbach_leaf4_chain_0246_k7q2 : GoldbachOn (15001015002) (19921019922+20000018) :=
  goldbachOn_join (b := 19921019920) (by decide) goldbach_leaf4_chain_0245_k7q2 goldbach_leaf4_block_0246_k7q2

private theorem goldbach_leaf4_chain_0247_k7q2 : GoldbachOn (15001015002) (19941019942+20000018) :=
  goldbachOn_join (b := 19941019940) (by decide) goldbach_leaf4_chain_0246_k7q2 goldbach_leaf4_block_0247_k7q2

private theorem goldbach_leaf4_chain_0248_k7q2 : GoldbachOn (15001015002) (19961019962+20000018) :=
  goldbachOn_join (b := 19961019960) (by decide) goldbach_leaf4_chain_0247_k7q2 goldbach_leaf4_block_0248_k7q2

private theorem goldbach_leaf4_chain_0249_k7q2 : GoldbachOn (15001015002) (19981019982+20000018) :=
  goldbachOn_join (b := 19981019980) (by decide) goldbach_leaf4_chain_0248_k7q2 goldbach_leaf4_block_0249_k7q2

theorem goldbach_shift_leaf4_k7q2 : GoldbachOn (15001015002) (19981019982+20000018) := goldbach_leaf4_chain_0249_k7q2
end LeanLab.Ramare1995.Decomp369a
