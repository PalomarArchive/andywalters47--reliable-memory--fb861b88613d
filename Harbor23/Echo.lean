module

public import Harbor23.WingRead23

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.SingleFlag
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Control
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} {k : ℕ}

/-- No new sender color on a step between two member letters, outside
the direct decision. A grant may use either field port. -/
def LocalEcho (s : Level) : Prop :=
  ∀ (i : Ten.Input (Control.S s)) (z : Control.D s),
    Follows i z → i.center.2.kind = .member → z.kind = .member → ¬Control.decision i →
      z.core.val.color = i.center.2.core.val.color ∨
        ∃ d, fieldPort i d ∧ z.core.val.color = (i.side d).2.core.val.color

theorem localEcho (s : Level) : LocalEcho s := by
  intro i z f source endAt _
  exact .inl (f.live_hue (by rw [source]; trivial) (by rw [endAt]; decide))

def chroma (d : Bool) (x : Control.D s) (k : ℕ) :=
  close x.core.val.age k ∧ x.core.val.color = d

theorem preserveChroma (localRule : LocalEcho s) (d : Bool)
    (f : Follows i z) (fromM : i.center.2.kind = .member) (toM : z.kind = .member)
    (low : k < s.process) (high : s.process+k < s.U)
    (prior : chroma d i.center.2 k)
    (sides : ∀ b, fieldPort i b → chroma d (i.side b).2 k) :
    chroma d z (k+1) := by
  have active : i.center.2.kind.live := by rw [fromM];trivial
  have live : z.kind.live := by rw [toM];trivial
  have head := f.head live.1
  have no : ¬Control.decision i := by
    intro dec
    have cut : i.center.2.core.val.age.val = s.process := dec.1
    have limit := prior.1
    unfold close at limit
    omega
  refine ⟨?_,?_⟩
  · rcases (f.survivor active live).2 with ⟨_,liveEq⟩|⟨_,_,finEq⟩
    · rw [liveEq] at head
      have drift : z.core.val.age = ageOut i := congrArg Head.age head
      rw [drift]
      exact age prior.1
    rw [finEq] at head
    have zero : z.core.val.age.val = 0 := congrArg (fun y => y.age.val) head
    exact Or.inl (zero.trans_le (Nat.zero_le _))
  rcases localRule i z f fromM toM no with h|⟨b,grant,h⟩
  · exact h.trans prior.2
  exact h.trans (sides b grant).2

end
end Gacs.Paper.Frontier.Stage.SingleFlag
namespace Gacs.Paper.Frontier.Cradle.Glass.Wings
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.SingleFlag
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o X x : ℤ} {d b T v u : Time} {N : ℕ}


theorem colorEpisode {bit : Bool} (localRule : LocalEcho j.s)
    (all : ∀ t, b ≤ t+2*j.s.high → t ≤ T → Nineteen.cohort j.r j.h o t) (dry : j.clearBand o d T) (warm : d+10*j.s.high ≤ b)
    (left : 2*j.s.Q+N < j.s.process) (right : j.s.process+2*j.s.Q+N < j.s.U)
    (seed : ∀ t x, b ≤ t+2*j.s.high → t ≤ b → belonging j.A o x t →
      chroma bit (j.data x t) (2*j.s.Q)) :
    ∀ n, n ≤ N → ∀ t x, t ≤ T → b ≤ t+2*j.s.high →
      t < b+n*(j.s.low/4) → belonging j.A o x t → chroma bit (j.data x t) (2*j.s.Q+n) := by
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  intro n
  induction n with
  | zero =>
    intro _ t x _ recent prior here
    rw [Nat.cast_zero,zero_mul,add_zero] at prior
    exact seed t x recent prior.le here
  | succ n ih =>
    intro cap t x stop recent cost here
    rcases le_total t b with past|bt
    · obtain ⟨age,off⟩ := seed t x recent past here
      refine ⟨?_,off⟩
      unfold SingleFlag.close at *
      omega
    have cold : d+2*j.s.high < t := by
      refine lt_of_lt_of_le ?_ (warm.trans bt)
      exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
    have resident_now : resident j.r j.h o ⟨x,t⟩ := by
      have own : x-(j.data x t).core.val.addr.val*j.s.B = o := here.1
      have kind : (headAt j.r j.h ⟨x,t⟩).kind = .member := here.2
      refine ⟨by rw [kind];trivial,by simp [kind],?_⟩
      change x = o + (j.data x t).core.val.addr.val*j.s.B
      omega
    have high : j.s.high ≤ t :=
      (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans
        (le_add_self.trans cold.le)
    obtain ⟨q,qt,since,atQ⟩ := Gap15.recent_live j.ground
      (j.clear_view dry x t cold.not_ge stop resident_now) resident_now.1 high
    obtain ⟨v,vt,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x t
    have lag : t < v+j.s.high := since.trans_le (add_le_add_left (last q qt atQ) _)
    have late : d+2*j.s.high < v := by
      rify at pos warm bt lag ⊢
      linarith only [warm,bt,lag,pos]
    have same : j.data x t = j.data x v := congrArg (fun h => (j.cell h).2) eq
    have place : belonging j.A o x v := by
      have e₀ : x-(j.data x t).core.val.addr.val*j.s.B = o := here.1
      have e₁ : (j.data x t).kind = .member := here.2
      rw [same] at e₀ e₁
      exact ⟨e₀,e₁⟩
    have stamp : resident j.r j.h o ⟨x,v⟩ := by
      have e₀ : x-(j.data x v).core.val.addr.val*j.s.B = o := place.1
      have kind : (headAt j.r j.h ⟨x,v⟩).kind = .member := place.2
      refine ⟨by rw [kind];trivial,by simp [kind],?_⟩
      change x = o + (j.data x v).core.val.addr.val*j.s.B
      omega
    have nonzero := zero_le.trans_lt late
    obtain ⟨w,stampW,step,_⟩ := Thirteen.prior j.ground.regular.finite nonzero sw
    have guard := j.clear_view dry _ v late.not_ge (vt.trans stop) stamp v le_rfl
      (lt_add_of_pos_right _ pos)
    have old := (j.late_prior dry late.not_ge (vt.trans stop) stamp step).1
    obtain ⟨u,_,early,near,_,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stampW step old guard.2
    change u+j.s.low/4 ≤ v at early
    change v < u+j.s.high at near
    have before : u < b+n*(j.s.low/4) := by
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at cost
      exact lt_of_add_lt_add_right (early.trans_lt (vt.trans_lt cost))
    have paid : b ≤ u+2*j.s.high := by
      rw [two_mul,←add_assoc]
      exact bt.trans (lag.le.trans (add_le_add_left near.le _))
    have inside : u ≤ T := (le_self_add.trans early).trans (vt.trans stop)
    have recAt := ih (Nat.le_of_succ_le cap) u
    have prev (y : ℤ) (was : belonging j.A o y u) : chroma bit (j.data y u) (2*j.s.Q+n) :=
      recAt y inside paid before was
    have f : Control.Follows (j.inputAt x u) (j.data x v) := j.physical _ _ _ hit
    rw [same]
    have origin : x-(j.data x v).core.val.addr.val*j.s.B = o := place.1
    obtain ⟨i,on,rfl⟩ := Doom.aligned (j:=j) place
    have row := all u paid inside
    have home (l : ℕ) (site : l < j.s.Q) :
        belonging j.A o (Nineteen.place j.s o l) u :=
      ⟨sub_eq_iff_eq_add.mpr (j.cohort_resident row site).2.2,(row.2 l site).2⟩
    have past : d+2*j.s.high < u := by
      rify at pos warm paid ⊢;linarith only [pos,warm,paid]
    have guard₀ := (j.clear_view dry _ u past.not_ge inside (j.cohort_resident row on)
        u le_rfl (lt_add_of_pos_right _ pos)).2
    refine preserveChroma (s:=j.s) (i:=j.inputAt (Nineteen.place j.s o i) u) (k:=2*j.s.Q+n)
      localRule bit f (home i on).2 place.2 (by omega) (by omega) (prev _ (home i on)) ?_
    intro side ok
    obtain ⟨l,loc,_,eq₀⟩ := j.field_neighbor on row guard₀ side ok
    rw [eq₀]
    exact prev _ (home l loc)

end
end Gacs.Paper.Frontier.Cradle.Glass.Wings
