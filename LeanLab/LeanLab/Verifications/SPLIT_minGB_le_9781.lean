import LeanLab.Verifications.OeSHPTables

namespace LeanLab.Verifications.OeSHP

/-- LEAF: Step 1 of the proof, the low band, bounds `minGB n` by 9781 for every even
`n` from 4 up to 10^18. -/
theorem leaf_minGB_le_9781_low :
    ∀ n, Even n → 4 ≤ n → n ≤ 10 ^ 18 → minGB n ≤ 9781 := by
  sorry

/-- LEAF: Step 2 of the proof, the next band, bounds `minGB n` by 9781 for every even
`n` strictly above 10^18 and at most 2 * 10^18. -/
theorem leaf_minGB_le_9781_mid_low :
    ∀ n, Even n → 10 ^ 18 < n → n ≤ 2 * 10 ^ 18 → minGB n ≤ 9781 := by
  sorry

/-- LEAF: Step 3 of the proof, the third band, bounds `minGB n` by 9781 for every even
`n` strictly above 2 * 10^18 and at most 3 * 10^18. -/
theorem leaf_minGB_le_9781_mid_high :
    ∀ n, Even n → 2 * 10 ^ 18 < n → n ≤ 3 * 10 ^ 18 → minGB n ≤ 9781 := by
  sorry

/-- LEAF: Step 4 of the proof, the top band, bounds `minGB n` by 9781 for every even
`n` strictly above 3 * 10^18 and at most 4 * 10^18. -/
theorem leaf_minGB_le_9781_high :
    ∀ n, Even n → 3 * 10 ^ 18 < n → n ≤ 4 * 10 ^ 18 → minGB n ≤ 9781 := by
  sorry

/-- Assembly of the four band leaves over the whole range up to 4 * 10^18. -/
theorem minGB_le_9781_split :
    ∀ n, Even n → 4 ≤ n → n ≤ 4 * 10 ^ 18 → minGB n ≤ 9781 := by
  intro n hn h4 hN
  by_cases h1 : n ≤ 10 ^ 18
  · exact leaf_minGB_le_9781_low n hn h4 h1
  · by_cases h2 : n ≤ 2 * 10 ^ 18
    · exact leaf_minGB_le_9781_mid_low n hn (by omega) h2
    · by_cases h3 : n ≤ 3 * 10 ^ 18
      · exact leaf_minGB_le_9781_mid_high n hn (by omega) h3
      · exact leaf_minGB_le_9781_high n hn (by omega) hN

end LeanLab.Verifications.OeSHP
