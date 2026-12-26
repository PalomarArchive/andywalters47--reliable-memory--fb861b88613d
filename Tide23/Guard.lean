module

public import Tide23.Pin
public import Tide23.LastPitch
public import Tide23.OuterStamp

public import Tide23.Slab

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {a c t : Time} {o y : ℤ} {k i : ℕ} {d : Bool}


namespace Tide
variable {p q x : ℤ} {b u v P w s : Time}

def focus (s : Level) (x : ℤ) (d : Bool) := leftEdge s x d+(s.next.B:ℤ)

theorem width (s : Level) : 210*(s.B:ℤ) ≤ (s.next.B:ℤ) := by
  rw [(limits s).1]
  exact_mod_cast Nat.mul_le_mul_right s.B (stages s).1

/-- The two displaced guards each cover their three colonies,
the 5% enlargement, and all five extra physical pitches. -/
theorem reach_of_band (inBand : band j.s e.x d p) (close : |x-p| ≤ 6*(j.s.B:ℤ)) :
    j.reach (focus j.s e.x d) x := by
  have size := width j.s
  unfold Stage.reach focus
  unfold band at inBand
  rw [abs_le] at close
  omega

theorem Epoch.watch (h : Epoch j e P w k) (start : u+3*j.s.high = P) (d : Bool) :
    j.protectedBand (focus j.s e.x d) e.a u e.v := by
  have cost : attribSpan j.s ≤ j.s.next.high :=
    le_add_self.trans (history_paid (Ridge.Sprout.funds j))
  have len := inside_full j.s
  have left : e.a+j.s.next.high < e.v := e.late
  have right : e.v ≤ e.a+2*j.s.next.high := e.soon
  have H := high_pos j
  have window := h.span
  have safe : 0 ≤ reachSpan j.s := zero_le
  apply j.flank_watch e.wideAt
  · unfold focus leftEdge
    rw [abs_le]
    split <;> omega
  · rify at cost len left start window H safe ⊢
    linarith only [cost,len,left,start,window,H,safe]
  rify at cost len right safe H ⊢
  linarith only [cost,len,right,safe,H]

def Joint (j : MachineStage g) (e : j.New) (P : Time) (d : Bool) : Prop :=
  ∀ p q, band j.s e.x d p → band j.s e.x d q →
  ∀ a b u v, P ≤ a → b ≤ e.v → P ≤ u → v ≤ e.v →
    ¬Quiet j.s j.L j.h p a b → ¬Quiet j.s j.L j.h q u v →
    |p-q| ≤ 28*(j.s.B:ℤ) ∧ u < b+23*j.s.high

theorem Epoch.joint (h : Epoch j e P w k) (d : Bool) : Joint j e P d := by
  have warm : 3*j.s.high ≤ P :=
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 10) zero_le).trans h.early
  obtain ⟨r,date⟩ := exists_add_of_le warm
  have start : r+3*j.s.high = P := (add_comm ..).trans date.symm
  have guard := h.watch start d
  have strike {z : ℤ} {a b : Time} (site : band j.s e.x d z)
      (since : P ≤ a) (endAt : b ≤ e.v) (bad : ¬Quiet j.s j.L j.h z a b) :
      ∃ x t, j.strike (focus j.s e.x d) r e.v x t ∧ |x-z| ≤ 6*(j.s.B:ℤ) ∧
        a < t+5*j.s.high ∧ t ≤ b+3*j.s.high := by
    unfold Quiet at bad
    push Not at bad
    obtain ⟨x,close,t,lo,hi,damage⟩ := bad
    refine ⟨x,t,⟨reach_of_band site close,?_,hi.trans (add_le_add_left endAt _),damage⟩,
      close,lo,hi⟩
    have H := high_pos j
    rify at start since lo H ⊢
    linarith only [start,since,lo,H]
  intro p q ip iq a b u v pa bv pu vv failP failQ
  obtain ⟨x,t,sx,px,_,upper⟩ := strike ip pa bv failP
  obtain ⟨y,l,sy,qy,lower,_⟩ := strike iq pu vv failQ
  obtain ⟨close,late,_⟩ := j.near_hit guard sx sy
  constructor
  · unfold Restore.near at close
    rw [abs_le] at px qy ⊢
    omega
  rify at upper lower late ⊢
  linarith only [upper,lower,late]

theorem Epoch.slab (h : Epoch j e P w k) (one : Joint j e P d) :
    ∃ s, Slab j e P s d := by
  let next := P+2100*halfRead j.s
  have H := high_pos j
  have L := large_half j
  have endAt := h.wait
  have early : P+2000*halfRead j.s ≤ w := by
    rify at H L endAt ⊢;linarith only [H,L,endAt]
  have late : next+2000*halfRead j.s ≤ w := by
    unfold next
    rify at H L endAt ⊢;linarith only [H,L,endAt]
  by_cases good : ∀ p, band j.s e.x d p → Quiet j.s j.L j.h p P (P+2000*halfRead j.s)
  · exact ⟨P,le_rfl,le_self_add,good⟩
  push Not at good
  obtain ⟨p,ip,bad⟩ := good
  refine ⟨next,le_self_add,le_rfl,?_⟩
  intro q iq
  by_contra fail
  have near := (one p q ip iq _ _ _ _ le_rfl (early.trans h.before)
    (show P ≤ next from le_self_add) (late.trans h.before) bad fail).2
  unfold next at near
  rify at H L near
  linarith only [H,L,near]

end Tide
end
end Gacs.Paper.Frontier.Cradle.Glass
