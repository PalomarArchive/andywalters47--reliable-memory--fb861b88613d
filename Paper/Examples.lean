module

public import Gacs.Paper.S04.Proposition417
public import Gacs.Paper.S05.Unused
public import Gacs.Printed.S07.Afterwards
public import Gacs.Paper.S09.Universality
public import Gacs.Paper.S10.Rule
public import Gacs.Paper.S11.Medium
public import Gacs.Adaptive.Shift
public import Gacs.Paper.S14.Stationary
public import Gacs.Paper.S14.Crossed
public import Paper.Results

/-! # Examples which show where a condition is needed

Every entry of Appendix C with the status "adjusted", except those marked there as computations by hand, refers to one of the
declarations below. They are not used in the proofs of Theorems A and B. The file stops the build if one of them needs an
additional axiom beyond the three standard ones. -/

@[expose] public section

/-- 4.17. The inverse of a block code by a sliding decoder needs a marker for the block boundaries. -/
alias Memory.decoder_needs_marker := Gacs.Paper.proposition417_failure

/-- Example 7.14. With six cells and errors of probability 1/10, exactly two errors have a probability above the printed
price for a pair. -/
theorem Memory.example714 : 3 * (1/10 : ℝ)^2 < (Nat.choose 6 2 : ℝ) * (1/10)^2 * (9/10)^4 := by
  norm_num [Nat.choose]

/-- info: 'Memory.example714' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.example714
/-- info: 'Memory.printedRing_needs_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.printedRing_needs_time
/-- info: 'Memory.decoder_needs_marker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.decoder_needs_marker
/-- info: 'Gacs.Paper.Example47.nonsummable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gacs.Paper.Example47.nonsummable
/-- info: 'Gacs.Printed.Seven.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gacs.Printed.Seven.obstruction
/-- info: 'Gacs.Printed.Seven.ordinary_insufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gacs.Printed.Seven.ordinary_insufficient
/-- info: 'Gacs.Paper.Nine.no_literal91' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gacs.Paper.Nine.no_literal91
/-- info: 'Gacs.Paper.Ten.no_emergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gacs.Paper.Ten.no_emergence
/-- info: 'Gacs.Paper.Eleven.first_unstable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gacs.Paper.Eleven.first_unstable
/-- info: 'Gacs.Adaptive.original_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gacs.Adaptive.original_pair
/-- info: 'Gacs.Paper.Fourteen.line_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gacs.Paper.Fourteen.line_halts
/-- info: 'Gacs.Paper.Fourteen.crossed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gacs.Paper.Fourteen.crossed
