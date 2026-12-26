module

public import Gacs.Paper.Gap15.ClockBranches

/-! G · §16.4 → §20.2. On a wide watched interval only one cluster of damage can interrupt the clock. Locate the first real obstruction instead of assuming that the historical clock resets within a fixed number of ages. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


theorem facing_island (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (unpaid : e.unresolved) (bad : ∃ z w, j.strike e.y e.u e.v z w)
    (deep : windowEnd j.s e.u ≤ b) (stop : b ≤ e.v) (jump : b ≤ u)
    (span : u ≤ b+36*j.s.high) (old : j.clearBand e.y e.u b)
    (new : j.clearBand e.y u e.v) : e.Trouble := by
  have big := room_of_width j.s room
  have area := paid_area (a:=e.u) (u:=e.u) j.s room (le_self_add.trans le_self_add)
  by_cases regular : e.opens e.u (windowEnd j.s e.u)
  swap
  · exact .dimmed e.u (e.dim_of_missing big le_rfl (deep.trans stop)
      (fun z r t l h => old z r t l (h.trans (add_le_add_left deep _))) regular)
  obtain ⟨a,m,lo,hi,start⟩ := opens.extend e regular deep
  have startPaid := hi.trans area.1
  rcases e.warm_piece f room old le_rfl stop lo start with ⟨t,tb,late,left,cut⟩|late
  swap
  · exact .late e.u a b m le_rfl stop lo old start late
  have long : t+(bridgeLimit j.s:Time)*j.s.high < e.v := lt_of_not_ge
    (fun pay => unpaid.2.1 ⟨a,t,m,startPaid,pay,left⟩)
  have warm : a+2*j.s.high ≤ t := by
    rcases cut with eq|g
    · exact start.2.2.1.trans eq.ge
    refine le_trans ?_ g.1
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ zero_le
    unfold lead
    push_cast
    exact le_trans (by norm_num : (2:Time) ≤ 2822) le_self_add
  by_cases age : e.reserveAt t m
  swap
  · exact .threatened ⟨a,t,b,u,m,lo,warm,tb,late,jump,span,left,age,old,new,long,bad⟩
  have keep : t = b := cut.resolve_right (fun low => low.2 (by
    unfold reserveAt at age
    unfold belowAt
    omega))
  subst t
  by_cases back : e.restored b u
  · obtain ⟨c,i,d,_,_,g,h⟩ :=
      e.after_damage f room unpaid lo startPaid warm left age jump new back
    exact .late u c e.v i (((le_self_add.trans lo).trans (le_self_add.trans warm)).trans jump)
      le_rfl d new g h
  have end' := (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (short_width j.s) zero_le)).trans long.le
  exact .lost a b u m ⟨lo,warm,left,age,jump,span,new,end',
    e.guard_loss e.band f big lo warm left age jump span end' back,
    e.protected_service e.band f big lo warm left age end',back⟩


end Stage.Pending

end
end Gacs.Paper.Frontier
