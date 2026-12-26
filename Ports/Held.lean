module

public import Ports.Life
public import Ports.Prior
public import Renewal21.Continuity
public import Return21.Letters
public import Wait.WindowSplit

/-! CLAUDE_1, 24 December 2026. §§5, 19.5. **A capture on a clean band is not forgotten.** If a colony was captured on a
clean band, then at a later capture either the first is linked to it, or the row carries a first print. This is a fact
about the cells; no displayed letter is needed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
variable {g : Goal} {j : MachineStage g} {o x y : ℤ} {c d a b f u z t v₀ : Time} {scar : Fin 2 → ℕ}

/-- An earlier linked capture is a prior commitment. -/
theorem linked_prior {q : j.RecoveryWindow} (cap : captures j.r j.h q.y q.u) (first : captures j.r j.h q.y c) (cu : c < q.u)
    (lead : q.u ≤ c+2*j.s.next.high) (link : linkedDates j.r j.h q.y c q.u) : Any.Prior q := by
  obtain ⟨m,hm⟩ := grid_candidate _ _ _ j.gridline cap.1
  obtain ⟨l,hl⟩ := grid_candidate _ _ _ j.gridline first.1
  have lm : l < m := by rw [hm,hl] at cu;exact_mod_cast cu
  obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
  have eq : (n:Time)+1 = q.u := by rw [hm];push_cast;rfl
  have nu : (n:Time) ≤ q.u := le_self_add.trans eq.le
  have cn : c ≤ (n:Time) := by rw [hl];exact_mod_cast (show l ≤ n by omega)
  obtain ⟨r,cr,rn,near,cand⟩ := link n ⟨cn,nu⟩
  obtain ⟨r,rfl⟩ := grid_candidate _ _ _ j.gridline cand
  have some : (choices j.r j.h q.y ⌊(n:Time)⌋₊).Nonempty :=
    ⟨r,(in_choices _ _ _).mpr ⟨rn,near,cand⟩⟩
  have last := Nineteen.latest j.r j.h q.y j.gridline (n:Time) some
  let k : Time := ((choices j.r j.h q.y ⌊(n:Time)⌋₊).max' some : ℕ)
  change Nineteen.last j.r j.h q.y k n at last
  have rk : (r:Time) ≤ k := by
    by_contra! small
    exact last.2.2.2 r small rn cand
  have ck : c ≤ k := cr.trans rk
  have ku : k ≤ q.u := last.1.trans nu
  have sup : Nineteen.supported j.r j.h q.y c k :=
    ⟨first,ck,ku.trans lead,fun q hq => link q ⟨hq.1,hq.2.trans ku⟩⟩
  have any : (commits j.r j.h q.y k).Nonempty := ⟨l,(Nineteen.in_commits j.r j.h q.y).mpr (hl ▸ sup)⟩
  refine ⟨n,k,((commits j.r j.h q.y k).max' any : ℕ),eq,last,
    (Nineteen.in_commits j.r j.h q.y).mp (Finset.max'_mem _ any),?_⟩
  intro w late bad
  obtain ⟨b,rfl⟩ := grid_candidate _ _ _ j.gridline bad.1.1
  exact late.not_ge (Nat.cast_le.mpr (Finset.le_max' _ b ((Nineteen.in_commits j.r j.h q.y).mpr bad)))

/-- Whole rows on a clean band link two captures. -/
theorem link_rows (first : captures j.r j.h o c) (dry : j.clearBand o d t) (paid : d+56000001*j.s.high ≤ c)
    (rows : ∀ q ∈ Set.Icc c t, cohort j.r j.h o q) : linkedDates j.r j.h o c t := by
  apply Nineteen.cohort.link (M:=j.M) first.1 j.ground.regular rfl rfl rfl j.ground.tests rows
  rintro r ht z l k ⟨y,i,h⟩
  have bound := lt_of_add_lt_add_right ((paid.trans ht.1).trans_lt l)
  refine dry y ?_ z (bound.trans_le le_self_add) (k.trans (add_le_add_left ht.2 _)) h
  rw [Ten.in_I] at i
  simp only [Bool.false_eq_true,ite_false] at i
  change 10*o-1*(j.s.next.B:ℤ) ≤ 10*y ∧ 10*y < 10*o+11*(j.s.next.B:ℤ) at i
  unfold Stage.reach
  omega

/-- **A capture on a clean band stays linked, or the row is newly printed.** -/
theorem captured_before {q : j.RecoveryWindow} (init : j.startBirth) (cap : captures j.r j.h q.y q.u)
    (first : captures j.r j.h q.y c) (cu : c < q.u) (dry : j.clearBand q.y d q.u) (dc : d+1000000000000*j.s.high ≤ c)
    (lead : q.u ≤ c+2*j.s.next.high) :
    Any.Prior q ∨ ∃ dye, Duet.Letters (g:=g) j q.y q.u dye (fun _ => 0) := by
  obtain ⟨one,half,big,small⟩ := arc_sizes j
  have paid : d+56000001*j.s.high ≤ c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans dc
  have paid' : d+56000010*j.s.high ≤ c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans dc
  have linked (rows : ∀ r ∈ Set.Icc c q.u, cohort j.r j.h q.y r) : Any.Prior q :=
    linked_prior cap first cu lead (link_rows first dry paid rows)
  let a := c-900000000000*j.s.high
  have ac : a+900000000000*j.s.high = c := tsub_add_cancel_of_le (by
    refine le_trans ?_ dc
    exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self)
  have da : d+j.s.high ≤ a := by rify at dc ac ⊢; linarith only [dc,ac,NNReal.coe_nonneg j.s.high]
  have held {T : Time} (cT : c ≤ T) (Tq : T ≤ q.u) (near : 2*T ≤ 2*c+j.s.next.low) :
      ∀ r ∈ Set.Icc c T, cohort j.r j.h q.y r := fun r h =>
    ((after_capture first (dry_to dry Tq) ac da cT near).rows r ⟨(le_self_add.trans_eq ac).trans h.1,h.2⟩).cohort
  by_cases brief : 2*q.u ≤ 2*c+j.s.next.low
  · exact .inl (linked (held cu.le le_rfl brief))
  push Not at brief
  let T := c+j.s.next.low/2
  have twice : 2*T = 2*c+j.s.next.low := by
    unfold T; rify; ring
  have Tq : T < q.u := by rify at twice brief ⊢; linarith only [twice,brief]
  have cT : c ≤ T := le_self_add
  have rows := held cT Tq.le twice.le
  have span := (repair_time j).1
  let p := c+attribSpan j.s+56000010*j.s.high
  have dc' : d ≤ c := le_self_add.trans dc
  have pT : p+2400*(j.s.Q:Time)*j.s.high+2*j.s.high ≤ T := by
    have e : 2400*(j.s.Q:Time)*j.s.high = 2400*halfRead j.s := mul_assoc _ _ _
    rw [e]
    have := NNReal.coe_nonneg (halfRead j.s)
    unfold p
    rify at span big small half twice one ⊢
    linarith only [span,big,small,half,twice,this,one]
  have pT' : p ≤ T := (le_self_add.trans le_self_add).trans pT
  have cp : c ≤ p := le_self_add.trans le_self_add
  have at_p := rows p ⟨cp,pT'⟩
  have on : 0 < j.s.Q := by have := (stages j.s).1; omega
  have broken : BrokenRow j q.y d p q.u := {
    dry := dry
    paid := by
      unfold p
      exact add_le_add_left (add_le_add_left dc' _) _
    absent := fun dye mark => by
      obtain ⟨old,_⟩ := mark 0 on
      exact old.former (at_p.2 0 on).2 }
  have entry := broken.entry
  have low : Nineteen.settled j.r j.h q.y q.u := cap.2.1
  by_cases spent : Spent (g:=g) j q.y (p+2400*(j.s.Q:Time)*j.s.high) q.u
  · left
    have ban : ∀ t ∈ Set.Ioc c q.u, ¬j.physicalConversion q.y t := by
      intro e date conv
      rcases le_or_gt e T with early|late
      · obtain ⟨i,on,r,sw,step,mem,live,other⟩ := conv
        have re : r < e := step.1
        have rc : r < c := by
          by_contra! h
          exact other ((rows r ⟨h,re.le.trans early⟩).2 i on).2
        have hold := throughout j.ground.regular.right step rc.le date.1
        have same : atCell j.A ⟨Nineteen.place j.s q.y i,c⟩ = atCell j.A ⟨Nineteen.place j.s q.y i,r⟩ :=
          congrArg (fun z => (j.A.F z).toCell) hold
        exact other ((congrArg (fun z : Cell j.s => z.kind) same).symm.trans (first.1.2.2.2 i on).2)
      obtain ⟨i,on,r,re,er,read⟩ := entry.window.terminalRead ⟨pT'.trans_lt late,date.2⟩ conv
      refine spent r ⟨?_,re.le.trans date.2⟩ _ read.base
        ⟨read.stock.live,read.stock.former,read.stock.age.trans (Nat.add_le_add_left (Nat.zero_le _) _)⟩
      have := NNReal.coe_nonneg j.s.high
      rify at pT late er ⊢; linarith only [pT,late,er,this]
    refine linked (renewed_rows (a:=d) ⟨dry,?_,cu,first,ban,low⟩)
    simpa only [clockDate,Nat.cast_ofNat] using paid'
  rcases entry.split init low (fun s => absurd s spent) with recent|⟨e,pe,eq,stamp,after⟩
  · exact .inr (recent.letters cap.1.2.2)
  left
  have ce : c ≤ e := cp.trans (le_self_add.trans pe)
  exact linked_prior cap stamp eq (lead.trans (add_le_add_left ce _)) (link_rows stamp dry (paid.trans ce) after)

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.captured_before
