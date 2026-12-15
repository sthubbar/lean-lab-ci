/-
Superseded pointer. This module was added by the branch claude/Cai2002-S1-b1211-p5 as a
compatibility host for the LEAF `leaf_wu_R2_block_case_one` after an earlier main moved the
statement out of Split118WuR2Large.lean. Main has since landed the same repair in
Split118WuR2Block.lean, with the identical statement, so the declaration is not repeated here:
two modules declaring one name would clash for any module importing both. Nothing else in the
tree imports this file.

The statement and its LEAF status now live in Split118WuR2Block.lean. No declarations here.
Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2Block
