module

public import Gacs.Paper.S14.Record

/-! Use the chosen direction at the center itself
in 14.14 (#4109, #4112). Away from the center
the sign continues to control the attempted side.
Keep every conjunct of the 14.15 active guard. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (x : Sprout s) (r : Time) (j : Bool)

def outwardAttempt := if x.addr.val = center s then x.dir else attempt x

def readyArm :=
  pushWindow x r ∧ x.age.val < s.stop ∧
  germEnd s false < x.addr.val ∧ x.addr.val < germEnd s true ∧
  j = x.dir ∧ centerDist x.toCell < x.size.val

def armIntent : Option Kind :=
  if x.kind = .germ ∧ j = outwardAttempt x then
    if readyArm x r j then some .germ else some .latent
  else none

/-- Exact accepted direction and 14.15 guard. -/
theorem intent :
    armIntent x r j = some .germ ↔
      x.kind = .germ ∧ j = outwardAttempt x ∧ readyArm x r j := by
  unfold armIntent
  split_ifs <;> simp_all

/-- With local units already equal to physical
ones and off the center, the corrected proposal
gives exactly the printed result. -/
theorem off_center (c : s.high = 1) (n : x.addr.val ≠ center s) :
    armIntent x r j = gOffer x r j := by
  have q := in_periods x r
  rw [c,mul_one] at q
  have e : readyArm x r j = gProposal x r j := by
    unfold readyArm gProposal pushWindow gActive
    rw [q]
  by_cases t : gProposal x r j <;> simp [armIntent,gOffer,outwardAttempt,n,e,t]

variable (e : Ends s)

/-- At the chosen shorter, unsaturated end, all
non-time guards pass, including the center case,
once the count and the direction agree. -/
theorem end_intent (c : coversCenter e) (n : ¬(finished e false ∧ finished e true))
    (d : shorter e = j) (a : x.addr = e j) (g : x.kind = .germ)
    (h : x.dir = shorter e) (v : x.size = report e)
    (b : pushWindow x r) (t : x.age.val < s.stop) :
    armIntent x r j = some .germ := by
  have u := (open_direction e).2 n
  rw [d] at u
  have q := (stages s).1
  have l := (e j).property
  rw [Set.mem_Ico] at l
  have p : (e j).val ∈ Set.Icc (e false).val (e true).val := by
    unfold coversCenter at c; cases j <;> rw [Set.mem_Icc] <;> omega
  have z := shorter_than e c _ p
  have o : j = x.dir := d.symm.trans h.symm
  have y : j = outwardAttempt x := by
    unfold outwardAttempt
    split
    · exact o
    · rename_i f
      rw [a] at f
      unfold coversCenter at c
      cases j <;> simp [attempt,a] <;> omega
  refine (intent x r j).mpr ⟨g,y,b,t,?_,?_,o,?_⟩
  · cases j <;> simp [a,finished,germEnd,center,coversCenter] at u c l ⊢ <;> omega
  · cases j <;> simp [a,finished,germEnd,center,coversCenter] at u c l ⊢ <;> omega
  · simpa only [centerDist,a,v] using z

/-- The same reach cap as in the original
procedure bounds the address of every child. -/
theorem arm_destination (a : armIntent x r j = some .germ) :
    ∃ i : Address s, i.val = x.addr.val+sign j ∧ |i.val-center s| ≤ x.size.val := by
  obtain ⟨_,_,_,_,l,m,_,d⟩ := (intent x r j).mp a
  have h := abs_lt.mp d
  change -(x.size.val:ℤ) < x.addr.val-center s ∧ x.addr.val-center s < x.size.val at h
  simp only [germEnd,Bool.false_eq_true,ite_false,ite_true] at l m
  refine ⟨⟨x.addr.val+sign j,?_⟩,rfl,?_⟩
  · rw [Set.mem_Ico]
    cases j <;> simp [sign] <;> omega
  · change |x.addr.val+sign j-center s| ≤ _
    rw [abs_le]
    cases j <;> simp [sign] <;> omega

end
end Gacs.Paper.Fourteen
