module

public import Gacs.Paper.Frontier.HueRow
public import Gacs.Paper.Frontier.HueEdge

/-! §§14.13–15, 21.7. An arm of a wrong colour needs an older wrong arm or member:
its own cell, or an occupied neighbour. With `no_wrong_member` a wrong nongerm can
enter the region only across its rim. Nothing here reads the germ rules. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ}

/-- An arm or a member. -/
def Kind.solid (k : Kind) : Prop := k.live ∧ k ≠ .germ

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s}

/-- A waking cell becomes an arm or a member only beside one of the same colour. -/
theorem wake_solid {e : Edit s} (w : Wake i e) (lat : i.center.2.kind = .latent)
    (out : Kind.solid e.kind) :
    ∃ j, i.adjacent j = true ∧ Kind.solid (i.side j).2.kind ∧
      e.core.val.color = (i.side j).2.core.val.color := by
  cases w with
  | start => exact (out.2 rfl).elim
  | hold => exact (out.1.2 lat).elim
  | gone => exact (out.1.1 rfl).elim
  | member j q a _ =>
    have m : (i.side j).2.kind = .member := q.1.1
    exact ⟨j,a,by rw [m]; exact ⟨by simp [Kind.live],by decide⟩,rfl⟩
  | expand j k x _ _ a _ c =>
    exact ⟨j,a,⟨c.2.1,fun g => out.2 (c.2.2.1.mpr g)⟩,rfl⟩

/-- One call which ends in an arm or a member: the cell was one, it was a germ
which became a member, or it was dormant beside one of the same colour. -/
theorem call_solid (step : Follows i d) (on : i.center.2.kind ≠ .vac)
    (out : Kind.solid d.kind) :
    (Kind.solid i.center.2.kind ∧ d.core.val.color = i.center.2.core.val.color) ∨
    (i.center.2.kind = .germ ∧ d.kind = .member) ∨
    ∃ j, i.adjacent j = true ∧ Kind.solid (i.side j).2.kind ∧
      d.core.val.color = (i.side j).2.core.val.color := by
  by_cases lat : i.center.2.kind = .latent
  · right; right
    have wake := change_latent _ step.clean lat
    obtain ⟨j,a,k,c⟩ := wake_solid wake lat (step.kind ▸ out)
    exact ⟨j,a,k,(congrArg Head.color (step.head out.1.1)).trans c⟩
  have live : i.center.2.kind.live := ⟨on,lat⟩
  by_cases germ : i.center.2.kind = .germ
  · right; left
    refine ⟨germ,?_⟩
    obtain ⟨_,⟨_,go⟩|⟨_,_,go⟩⟩ := step.survivor live out.1
    · have same : d.kind = i.center.2.kind := by rw [step.kind,go]; rfl
      exact (out.2 (same.trans germ)).elim
    rw [step.kind,go]; rfl
  exact .inl ⟨⟨live,germ⟩,step.live_hue live out.1.1⟩

end call

/-- `previous` with the strict date of the read. -/
theorem prior_call {j : Stage p δ} {y : ℤ} {t : Time} (init : j.startBirth)
    (guarded : ∀ v ≤ t, Fourteen.guard j.M j.h y v true)
    (on : j.present y t) (old : ¬Control.firstRead (j.data y t)) :
    ∃ r q, r+j.s.low ≤ t ∧ q < t ∧ j.present y r ∧
      (j.inputAt y q).center.2 = j.data y r ∧ Follows (j.inputAt y q) (j.data y t) := by
  obtain ⟨v,early,sw,eq,_⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite y t
  change j.h y t = j.h y v at eq
  unfold Stage.data at old ⊢
  change j.M.L.present (j.h y t) at on
  rw [eq] at on old ⊢
  have checked := guarded v early
  obtain ⟨r,stamp,next,present,delay,_⟩ := Stage.trace_old init checked sw on old
  obtain ⟨q,_,lag,_,seen,act⟩ := observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp next present checked
  have pos := j.M.P.pos
  have strict : q < v := (lt_add_of_pos_right _ (by positivity : 0 < j.M.P.lower/4)).trans_le lag
  refine ⟨r,q,delay.trans early,strict.trans_le early,present,?_,j.physical _ _ _ act⟩
  exact congrArg (fun z => (j.cell z).2) seen

/-- A wrong arm or member at `z`. -/
def Wrong (R : Rise p δ) (z : ℤ) (u : Time) : Prop :=
  Kind.solid ((lower R).data z u).kind ∧ (lower R).hue ((lower R).h z u) ≠ R.m.msg 0

/-- While the strip beyond the padding is clean, a wrong arm or member in the
inner region was preceded by one just outside its rim. -/
theorem solid_enters (R : Rise p δ) (funds : funded (lower R).s)
    (init : (lower R).startBirth) {P l h y : ℤ} {b t : Time}
    (tiny : 3*(h-l) < Lift21.big p.plan R.n) (slim : 4*P ≤ Lift21.big p.plan R.n)
    (date : byStart R b)
    (clean : ∀ w ∈ beyond R P l h, ∀ v < b, (lower R).present w v →
      (lower R).hue ((lower R).h w v) = R.m.msg 0)
    (near : |y-R.x| ≤ 195*Lift21.big p.plan R.n) (tb : t ≤ b) (bad : Wrong R y t) :
    ∃ z v, v < t ∧ Wrong R z v ∧ 195*Lift21.big p.plan R.n < |z-R.x| ∧
      |z-R.x| ≤ 195*Lift21.big p.plan R.n+(B p.plan.R R.n:ℤ) := by
  let r := lower R
  have reg : Regular r.M.L.vacancy r.M.B r.h := r.ground.regular
  let I : Set ℤ := {w | |w-R.x| ≤ 195*Lift21.big p.plan R.n}
  have fin : I.Finite :=
    (Set.finite_Icc (R.x-195*Lift21.big p.plan R.n) (R.x+195*Lift21.big p.plan R.n)).subset
      fun z hz => by
        have := abs_le.mp (show |z-R.x| ≤ 195*Lift21.big p.plan R.n from hz)
        exact ⟨by omega,by omega⟩
  have width : (r.s.B:ℤ) = (B p.plan.R R.n:ℤ) := rfl
  have mem : ∀ z ∈ I, ∀ u ≤ b, Wrong R z u → (r.data z u).kind ≠ .member := by
    intro z at' u ub wrong m
    let o := Fifteen.baseAt r.A ⟨z,u⟩
    have owner : Owned r o z u (atCell r.A ⟨z,u⟩).color := ⟨⟨rfl,m⟩,rfl⟩
    refine wrong.2 (no_wrong_member R funds init tiny slim ?_ (ub.trans date)
      (fun w hw v hv => clean w hw v (hv.trans_le ub)) owner)
    obtain ⟨k,idx,eq⟩ := spot owner.1
    have step : (k:ℤ)*r.s.B ≤ (r.s.next.B:ℤ) := by
      rw [(limits r.s).1]
      exact_mod_cast Nat.mul_le_mul_right _ idx.le
    have lo : 0 ≤ (k:ℤ)*r.s.B := by positivity
    change z = o+k*(r.s.B:ℤ) at eq
    change |z-R.x| ≤ 195*(r.s.next.B:ℤ) at at'
    change |o-R.x| ≤ 198*(r.s.next.B:ℤ)
    rw [abs_le] at at' ⊢
    omega
  -- the call before a wrong arm
  have back : ∀ z ∈ I, ∀ u ≤ b, Wrong R z u →
      (∃ v < u, Wrong R z v) ∨ ∃ j, ∃ v < u, Wrong R (Ten.shift z j r.M.B) v := by
    intro z at' u ub wrong
    have far : |z-R.x| ≤ 5400*Lift21.big p.plan R.n := by
      have : 0 ≤ (Lift21.big p.plan R.n:ℤ) := by positivity
      exact (show |z-R.x| ≤ 195*Lift21.big p.plan R.n from at').trans (by omega)
    have on : r.present z u := (p.present _ _).mpr wrong.1.1.1
    obtain ⟨q₀,q,lag,qu,pr,seen,step⟩ := prior_call (j:=r) init
      (strip_guard R far (ub.trans date)) on (fun f => wrong.1.1.2 f.1)
    have pos : 0 < r.s.low := (limits r.s).2.2.1
    have early : q₀ < u := (lt_add_of_pos_right _ pos).trans_le lag
    have occ : (r.inputAt z q).center.2.kind ≠ .vac := by
      rw [seen]; exact (p.present _ _).mp pr
    rcases call_solid step occ wrong.1 with ⟨k,c⟩ | ⟨_,m⟩ | ⟨j,adj,k,c⟩
    · rw [seen] at k c
      exact .inl ⟨q₀,early,k,fun e => wrong.2 (c.trans e)⟩
    · exact (mem z at' u ub wrong m).elim
    obtain ⟨_,eq⟩ := Stage.nearby (j:=r) adj
    rw [eq] at k c
    exact .inr ⟨j,q,qu,k,fun e => wrong.2 (c.trans e)⟩
  have zero : ∀ z ∈ I, ¬(Kind.solid (r.cell (r.h z 0)).2.kind ∧
      r.hue (r.h z 0) ≠ R.m.msg 0) := by
    intro z at' wrong
    rcases back z at' 0 zero_le wrong with ⟨v,l,_⟩ | ⟨_,v,l,_⟩ <;> exact (zero_le.not_gt l)
  obtain ⟨z,at',u,pos,ut,wrong,least⟩ :=
    first_bad reg.right fin (fun _ s => Kind.solid (r.cell s).2.kind ∧ r.hue s ≠ R.m.msg 0)
      (show y ∈ I from near) zero_le zero bad
  rcases back z at' u (ut.trans tb) wrong with ⟨v,l,w⟩ | ⟨j,v,l,w⟩
  · exact (least z at' v zero_le l w).elim
  refine ⟨_,v,l.trans_le ut,w,?_,?_⟩
  · by_contra inside
    exact least _ (show _ ∈ I from not_lt.mp inside) v zero_le l w
  have at'' : |z-R.x| ≤ 195*Lift21.big p.plan R.n := at'
  change |Ten.shift z j (B p.plan.R R.n)-R.x| ≤ _
  have wide : 0 < (B p.plan.R R.n:ℤ) := by exact_mod_cast (scales_pos p.plan.large R.n).1
  rw [abs_le] at at'' ⊢
  cases j <;> simp only [Ten.shift] <;> constructor <;> simp <;> omega

#print axioms call_solid
#print axioms solid_enters
end
end Gacs.Paper.Frontier.Cradle.Splice
