module

public import Paper.Results
public import Paper.LockRules
public import Paper.Frozen
public import Paper.Literal
public import Paper.Noise
public import Paper.Examples
public import Paper.Continuous
public import Paper.SmallNoise

/-! The build stops here unless every result of the paper rests on the three standard axioms of Lean and nothing else. -/

@[expose] public section

/-- info: 'Memory.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.theoremA
/-- info: 'Memory.theoremB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.theoremB
/-- info: 'Memory.one_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.one_matrix
/-- info: 'Memory.printedRing_needs_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.printedRing_needs_time
/-- info: 'Memory.noisy_exist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.noisy_exist
/-- info: 'Mathathon.P18.exists_positiveRates_two_invariant_measures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mathathon.P18.exists_positiveRates_two_invariant_measures
/-- info: 'Gacs.Paper.Race.Lock.printed_locks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gacs.Paper.Race.Lock.printed_locks
/-- info: 'Memory.noisy_iff_perturbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.noisy_iff_perturbed
/-- info: 'Memory.noisy_of_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.noisy_of_hidden
/-- info: 'Memory.ring_memory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.ring_memory
/-- info: 'Gacs.Paper.Race.Lock.frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gacs.Paper.Race.Lock.frozen
/-- info: 'Gacs.Paper.Literal.never_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gacs.Paper.Literal.never_grows
/-- info: 'Memory.theoremD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.theoremD
/-- info: 'Memory.process_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.process_exists
/-- info: 'Memory.process_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.process_unique
/-- info: 'Memory.theoremE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.theoremE
/-- info: 'Memory.theoremE'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.theoremE'
/-- info: 'Memory.one_matrix_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.one_matrix_keeps
/-- info: 'Memory.early_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Memory.early_ring
