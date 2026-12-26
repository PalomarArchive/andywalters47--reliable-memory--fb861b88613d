module

public import Gacs.Paper.S17.DeepTip
public import Gacs.Paper.S17.ApertureAdvert
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! One control step of a member that is offering to its left. If its right neighbour is linked, awake
and alive, the offer can only be withdrawn by its own mark. -/

@[expose] public section

namespace Gacs.Paper.Control
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven Twelve Thirteen Fourteen Seventeen Fifteen
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {i : Ten.Input (S s)} {z : D s}

/-- A stored Member wish to the left was announced at the read that wrote it. -/
theorem bid_read (rule : Follows i z) (occ : z.kind ≠ .vac)
    (showing : z.repair.wish false = .member) : announces i false := by
  obtain ⟨x,rfl⟩ := rule.on occ
  rw [put_repair] at showing
  simp only [D.repair,D.actor,Control.assembled] at showing
  by_cases c : wishStep i false = Kind.member
  · exact (wish_member i false).mp c
  simp [c] at showing

/-- A member linked to a member on every side that is not a true end is not charged. -/
theorem linked_call (m : i.center.2.kind = .member)
    (links : ∀ r, endCell r (cells i).center.toHead ∨
      (Thirteen.paired (cells i) r ∧ (i.side r).2.kind = .member)) : ¬charged i := by
  rintro (q|⟨r,q⟩|⟨r,q,d,_⟩|⟨_,r,q⟩|⟨_,r,g,q⟩|⟨⟨r,q⟩,_⟩|old)
  · exact q.1 m
  · exact Kind.noConfusion (m.symm.trans q.1.1)
  · rcases links r with endc|ok
    · exact Control.purge_member _ m d (Or.inl ⟨m,endc⟩)
    exact q ⟨ok.1,fun _ => ok.2⟩
  · rcases links r with endc|ok
    · exact q.2.2 (Or.inl ⟨m,endc⟩)
    exact q.2.1 ok.1
  · have l := q.1.2.2.1.1
    rw [Fourteen.intended,q.1.2.2.2.1] at l
    change stronger r (Fourteen.ext g (!r)) i.center.2.kind at l
    rw [m] at l
    cases g <;> cases r <;> simp [stronger,Fourteen.ext,Kind.strength] at l
  · exact Kind.noConfusion (m.symm.trans q)
  · exact old.1.2.1 m

/-- An uncharged surviving member shows no death flag. -/
theorem rested (h : Follows i z) (m : i.center.2.kind = .member) (new : z.kind = .member)
    (no : ¬charged i) : z.death.dying = false := by
  have a : timerOut i = some (fresh p₁) := ite_eq_right no
  have z₀ := (h.survivor (by simp [m,Kind.live]) (by simp [new,Kind.live])).1
  rw [a] at z₀
  rw [←Option.some.inj z₀]
  rfl

theorem legit_member {x : Cell s} {j : Bool} (m : x.kind = .member) :
    legitimate x j ↔ endCell j x.toHead := by
  simp [legitimate,m,Kind.extension]

/-- A member is late and doomed after a step only if it was so before, or stood exactly at the date. -/
theorem late_before (h : Follows i z) (m : i.center.2.kind = .member) (new : z.kind = .member)
    (mid : (cells i).center.doomed = true → (cells i).center.age.val ≠ s.U-2*s.Q)
    (step : |offset (cells i).center.age z.repair.age| ≤ 1)
    (late : z.repair.doomed = true ∧ s.U-2*s.Q < z.repair.age.val) :
    (cells i).center.doomed = true ∧ s.U-2*s.Q < (cells i).center.age.val := by
  have live : z.kind.live := by rw [new]; trivial
  have size := stages s
  have big : s.stop+4*s.Q = s.U := rfl
  have head := h.head live.1
  have age := congrArg Head.age head
  have doom := congrArg Head.doomed head
  rcases (h.survivor (by rw [m]; trivial) live).2 with ⟨_,e⟩|⟨_,_,e⟩
  · rw [e] at doom
    change z.repair.doomed = (if decision i then i.center.2.result.doomed else headDoom i) at doom
    rw [late.1] at doom
    rcases ordinary_upper step with up|⟨zero,_⟩
    · have near : s.U-2*s.Q ≤ (cells i).center.age.val := by omega
      have nd : ¬decision i := by
        intro q
        have := q.1
        omega
      rw [ite_eq_right nd] at doom
      have mark := (end_retained i (by omega)).symm.trans (headDoom_true i doom.symm)
      have := mid mark
      exact ⟨mark,by omega⟩
    have nd : ¬decision i := by
      intro q
      have := q.1
      omega
    rw [ite_eq_right nd,headDoom_zero i m zero] at doom
    exact Bool.noConfusion doom
  rw [e] at age
  change z.repair.age = zeroAge s at age
  have := late.2
  rw [age] at this
  change _ < 0 at this
  omega

/-- The offer survives the step, or the member has just been marked. -/
theorem still_gives (h : Follows i z) (new : z.kind = .member) (ann : announces i false)
    (right : supportsAt (cells i) true) (far : ¬endCell true (cells i).center.toHead)
    (side : (i.side true).2.kind = .member) (awake : (i.side true).2.death.dying = false)
    (mid : (cells i).center.doomed = true → (cells i).center.age.val ≠ s.U-2*s.Q)
    (site : z.repair.addr = (cells i).center.addr)
    (step : |offset (cells i).center.age z.repair.age| ≤ 1) :
    z.repair.decaying = true ∨ canGive z.repair true := by
  obtain ⟨⟨_,give⟩,deep,_⟩ := ann
  have give : canGive i.center.2.repair true := give
  have deep : delta < (i.center.2.depth true).val := deep
  have m : i.center.2.kind = .member := give.1
  have live : z.kind.live := by rw [new]; trivial
  have dry : ¬((cells i).center.doomed = true ∧ s.U-2*s.Q < (cells i).center.age.val) :=
    give.2.2.2.2.2.1
  by_cases hot : z.repair.decaying = true
  · exact .inl hot
  have watch := h.watch live true
  refine .inr ⟨new,?_,?_,?_,by simpa using hot,fun q => dry (late_before h m new mid step q),?_,?_,?_⟩
  · intro bad
    apply give.2.1
    have e := (legit_member (x:=z.repair.toCell) new).mp bad
    refine (legit_member (x:=i.center.2.repair.toCell) m).mpr ?_
    unfold endCell index at e ⊢
    rw [show z.repair.toCell.addr = i.center.2.repair.toCell.addr from site] at e
    exact e
  · have d := give.2.2.1
    unfold directionOK towards at d ⊢
    rw [show z.repair.toCell.addr = i.center.2.repair.toCell.addr from site]
    exact d
  · have heal : z.repair.healing = (controlStep i).1 := by
      obtain ⟨x,e⟩ := h.on live.1
      have c : (change i).healing = (controlStep i).1 := by
        rcases (h.survivor (by rw [m]; trivial) live).2 with ⟨_,w⟩|⟨_,_,w⟩
        · rw [w]; rfl
        rw [w]
      have l : (change i).kind.live := h.kind ▸ live
      rw [e,put_repair]
      change (if (change i).kind.live then (change i).healing else _) = _
      rw [ite_eq_left l]
      exact c
    rw [heal]
    change (if _ then (0:Reach) else i.center.2.repair.healing).val < _
    split
    · decide
    exact give.2.2.2.1
  · exact Seventeen.no_tip_call h new m right deep give.2.2.2.2.1 dry
  · refine (h.atLeast live true).trans_lt' ?_
    exact (watch_iff _ _ (by decide : 0+1 < healSpan)).mpr
      ⟨⟨⟨right.1,far⟩,awake⟩,((i.side true).2.depth true).property.1⟩
  rw [watch.2]
  unfold observeDeath watchDying
  dsimp only
  have there : ((front i).side true).kind ≠ .vac := by
    change (i.side true).2.kind ≠ .vac
    rw [side]; decide
  rw [ite_eq_left there]
  exact awake
end
end Gacs.Paper.Control
#print axioms Gacs.Paper.Control.still_gives
