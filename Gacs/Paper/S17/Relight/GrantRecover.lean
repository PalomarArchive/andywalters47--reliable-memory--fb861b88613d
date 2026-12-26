module

public import Gacs.Paper.S17.Relight.SecondReading

/-! §17.2 → §20.2. A direct branch for two live fronts, of which
at least one is a fresh member. No designated purge instant, no
test that an earlier scar still contains zero members. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Seventeen Gap15
open Chain Turn
open scoped Classical ENNReal
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored

variable {p : Design} {η : ℝ} {j : Stage p η} {k i : ℕ}
  {a b u t v : Time} {e : j.RecoveryWindow} (q : e.Urgent i v a b)
include q

/-- If the track has not relit, this physical pair had to stay
apart on the entire correction interval. The other bonds need
only be seen in the first two dwell intervals. -/
theorem grant_duel (f : funded j.s) (w : Band j e.y k u t)
    (start : v+200*j.s.high ≤ u) (room : u+3205*j.s.high ≤ t)
    (stop : t ≤ v+60000000*j.s.high) (frame : ∀ r ∈ Set.Icc u t, e.framed v r) (miss : ¬e.lit v) :
    Duel j e.y k u (u+3119*j.s.high) := by
  let z := u+3119*j.s.high
  have reserve : z+2*j.s.high ≤ t := by
    refine le_trans ?_ room
    calc
      z+2*j.s.high = u+3121*j.s.high := by unfold z; ring
      _ ≤ _ := by gcongr; norm_num
  have clip : z ≤ t := le_self_add.trans reserve
  have span (h : Time) (on : h ∈ Set.Icc u z) : h ∈ Set.Icc u t := ⟨on.1,on.2.trans clip⟩
  have size : 2000000 < j.s.U := by
    have c := q.core.size
    have d := q.initial_age (t:=b) ⟨le_self_add.trans q.land.near.le,le_rfl⟩
      (k:=0) (by omega)
    omega
  refine ⟨w.left,w.right,le_rfl,size,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun n on => (w.owns n on).until le_self_add clip
  · exact fun h on n r => w.pos f (span h on) r
  · exact fun h on => w.cut h (span h on)
  · exact fun h on _ l => w.others f (span h on) l
  · exact fun h on => w.ready f (span h on)
  · intro h on bond
    have end_at : h+2*j.s.high ≤ t :=
      (add_le_add_left on.2 _).trans reserve
    apply miss
    exact ⟨h,start.trans on.1,end_at.trans stop,
      fun y hy => w.same f on.1 hy.1 (hy.2.le.trans end_at) bond,.inl (frame h (span h on))⟩
  exact fun h on => w.near (span h on)

/-- At an actual post-grant examination, a 41-link phase fit
puts the colony in the two-dwell ordinary period required by §20.2. -/
theorem lit_grant (f : funded j.s) (w : Band j e.y k u t)
    (start : v+200*j.s.high ≤ u) (room : u+3205*j.s.high ≤ t)
    (stop : t ≤ v+60000000*j.s.high) (frame : ∀ r ∈ Set.Icc u t, e.framed v r)
    (fit : let r := plate j e.y (u+2773*j.s.high)
      |axis (r (k-20))-axis (r (k+21))| ≤ 41) :
    e.lit v := by
  by_contra miss
  exact fit.not_gt (q.grant_duel f w start room stop frame miss).sample

/-- Starting from any phase of the actual repeating lower clock,
a failure of the direct service would require more than 20 net
steps of relative drift between the two named pitches. -/
theorem lit_grant_net (f : funded j.s) (w : Band j e.y k u t)
    (start : v+200*j.s.high ≤ u) (room : u+3205*j.s.high ≤ t)
    (stop : t ≤ v+60000000*j.s.high) (frame : ∀ r ∈ Set.Icc u t, e.framed v r) {n : ℕ}
    (phase : entered j e.y k b n)
    (l : 0 < (stateRow j.r j.h e.y b (k-20)).age.on)
    (r : 0 < (stateRow j.r j.h e.y b (k+21)).age.on)
    (pay : let h := net j e.y b (u+2773*j.s.high)
      |h (k-20)-h (k+21)| ≤ 20) :
    e.lit v := by
  by_contra miss
  have d := q.grant_duel f w start room stop frame miss
  have left := d.L
  have right := d.R
  have full := (q.land.base b ⟨le_self_add.trans q.land.near.le,le_rfl⟩).1.2.1
  have g := connected_age (s:=j.s) (m:=k-20) (n:=k+21) full (by omega) (by omega)
  have sz := d.range
  have arr : arrivedTogether j.s (k-20:ℕ) (k+21:ℕ) n := by
    obtain ⟨a₀,b₀⟩ := phase
    apply common_turn (by omega) <;> omega
  have cost := d.shifted n arr
  unfold offsetAt Turn.bias at cost
  dsimp only at cost
  rw [← phase.1,← phase.2] at cost
  exact pay.not_gt cost

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent
