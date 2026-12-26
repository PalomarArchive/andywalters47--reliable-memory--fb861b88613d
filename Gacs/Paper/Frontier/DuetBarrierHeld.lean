module

public import Gacs.Paper.Frontier.DuetBarrierPeer

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

namespace Barrier
variable {n m : ℕ} {l r : Time}

theorem livePrecludes (on : (j.data x z).kind = .member) (hue : (atCell j.A ⟨x,z⟩).color = dye) :
    ¬Blocked (g:=g) j dye x z := by
  rintro ⟨p,zp,bad,wait⟩
  rcases zp.eq_or_lt with rfl|less
  · exact bad.elim (fun vac => Kind.noConfusion (vac.symm.trans on)) (fun b => b.2 hue)
  exact Kind.noConfusion ((wait z ⟨le_rfl,less⟩).symm.trans on)

/-- A held member cannot be exposed toward the middle throughout
both its marking and death service intervals. -/
theorem held (w : RimTests j.A o X true a b) (cnt : i < 120)
    (early : beginRim j.s a ≤ u) (length : u+3206010*j.s.high ≤ t)
    (done : t ≤ b)
    (life : ∀ q ∈ Set.Icc (u+j.s.high) t, Tint.tinted j.A dye o ((ray j.s X true).place i) q) :
    ∃ v, u ≤ v ∧ v ≤ t ∧ Tint.tinted j.A dye o ((ray j.s X true).place (i+1)) v ∧
      ∀ z ∈ Set.Icc v t, ¬Blocked (g:=g) j dye ((ray j.s X true).place i) z := by
  let x := (Locus.ray j.s X true).place i
  by_contra falsehood
  have exposed (v) (r : v ∈ Set.Icc (u+j.s.high) t) :
      anyExposed (j.fields.input (Fields.nearby (A:=j.A) x v)) := by
    have uv := le_self_add.trans r.1
    apply toward w cnt (early.trans uv) (r.2.trans done) (life _ r)
    exact fun on => falsehood ⟨v,uv,r.2,on,fun q e =>
      livePrecludes (life q ⟨r.1.trans e.1,e.2⟩).1.2 (life q ⟨r.1.trans e.1,e.2⟩).2⟩
  have arc (l r : Time) (lo : u+j.s.high ≤ l) (hi : r ≤ t) :
      ServiceArc j.fields x l r := by
    have col := w.columns i cnt.le
    refine ⟨col.ground,col.high,j.writes,j.clearClock.active,
      fun q e => (life q ⟨lo.trans e.1,e.2.trans hi⟩).1.2,fun q e => ?_⟩
    exact w.see i cnt.le q ⟨(show a ≤ beginRim j.s a from le_self_add).trans
      (early.trans (le_self_add.trans (lo.trans e.1))),e.2.trans (hi.trans done)⟩
  let M := u+j.s.high+3200007*j.s.high
  have finish : M+6000*j.s.high ≤ t := by
    unfold M
    apply le_trans _ length
    rw [add_assoc,add_assoc,←add_mul,←one_add_mul]
    gcongr; norm_num
  have start : u+j.s.high ≤ M := le_self_add
  apply (arc M t start le_rfl).dies _ (fun q e => exposed q ⟨start.trans e.1,e.2⟩) finish
  exact fun q e => (arc _ _ le_rfl e.2).marked (fun y l => .inl (exposed y
    ⟨l.1,l.2.trans e.2⟩)) e.1

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

