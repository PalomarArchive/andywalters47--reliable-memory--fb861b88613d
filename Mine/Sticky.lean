module

public import Mine.Spare
public import Gacs.Paper.S17.Relight.SupportUse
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

/-! Under the keeping rule for Watch-depth, a depth once shown by a member is kept for as
long as its rear row stands, whatever the death announcements in that row. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (viewed producedAt near)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {t : Time}

/-- `reads_back`, recording that every later call of the same site reads after the read
found here. -/
theorem reads_back_first (q : Ground A) (c : viewed A x t)
    (m : (atCell A ⟨x,t⟩).kind.live) (e : A.M.P.upper ≤ t) :
    ∃ u, u < t ∧ t < u+2*A.M.P.upper ∧ producedAt A x u t ∧
      ∀ i v, PhysicalRead A x i v → t < v → u < i := by
  obtain ⟨f,l,f₀,z⟩ := Gap15.recent_live q c m e
  obtain ⟨b,k,sw,eq,last₀⟩ := latest q.regular.right q.regular.finite x t
  have recent := f₀.trans_le (add_le_add_left (last₀ f l z) _)
  have pos : 0 < b := by
    by_contra! y
    exact recent.not_ge ((add_le_add_left y _).trans (by simpa))
  obtain ⟨w,b₀,wb,_⟩ := prior q.regular.finite pos sw
  obtain ⟨test,act⟩ := c b k recent
  have live : (atCell A ⟨x,b⟩).kind.live := by
    change (A.F (A.h x t)).kind.live at m
    rw [eq] at m
    exact m
  have old : A.M.L.present (A.h x w) := by
    rcases Fifteen.prior_live A q test live with ⟨d,_⟩|⟨y,j,yp⟩
    · exact (pos.ne' d).elim
    have pre : leftValue A.h x b (A.h x w) :=
      ⟨w,wb.1,fun _ i d => throughout q.regular.right wb i.le d⟩
    rwa [left_unique pre j]
  obtain ⟨u,wu,lag,age,_,r⟩ := observation q.tests q.regular.right q.regular.finite b₀ wb old act
  have ub : u < b := (lt_add_of_pos_right _ (by have := A.M.P.pos; positivity :
    0 < A.M.P.lower/4)).trans_le lag
  have short : t < u+2*A.M.P.upper := by
    rw [two_mul,←add_assoc]; exact recent.trans (add_lt_add_left age _)
  refine ⟨u,ub.trans_le k,short,by unfold producedAt; rwa [eq],?_⟩
  intro i v read late
  by_contra no
  rw [not_lt] at no
  exact read.stable b (no.trans_lt ub) (k.trans_lt late) sw

/-- `depth_step`, recording that every later call of the same site reads after the read
found here. -/
theorem depth_step_first {j : Bool} {n : ℕ} (q : Ground A) (w : liveWatch A)
    (c : viewed A x t) (m : (atCell A ⟨x,t⟩).kind.live) (e : A.M.P.upper ≤ t)
    (l : n+1 < depthAt A x t j) :
    ∃ u, u < t ∧ t < u+2*A.M.P.upper ∧
      n < depthAt A (near A x j) u j ∧
      siblings (atCell A ⟨x,u⟩) (atCell A ⟨near A x j,u⟩) j ∧
      ¬endCell j (atCell A ⟨x,u⟩).toHead ∧
      ∀ i v, PhysicalRead A x i v → t < v → u < i := by
  obtain ⟨u,a,b,y,z⟩ := reads_back_first q c m e
  have cap := ((A.F (A.h x t)).depth j).property.2
  unfold depthAt at l
  have k := (w (atTime A.h u) x _ y m j).1
  have test := k.high (l.trans_le cap) l
  obtain ⟨⟨⟨adj,sib⟩,ne⟩,d⟩ := test
  change (view A.M.L A.F A.M.B (atTime A.h u) x).adjacent j at adj
  have eq := (location A.M.L A.F adj).2.2
  unfold basis at sib
  dsimp only at sib
  rw [eq] at sib d
  exact ⟨u,a,b,d,sib,ne,z⟩

end
end Gacs.Paper.Seventeen

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace Support
variable {r : Rims j.s} {u : Time} {n : ℕ}

/-- In a constant stretch, a depth above Δ-n shown by the n-th member behind a donor is
kept to the end of the stretch. -/
theorem Fixed.kept (h : Fixed j x r a b) (f : funded j.s) (turn : k < r.length) :
    ∀ g n, n+g = delta → ∀ z, since j a n ≤ z → z ≤ b →
      MemberRun j.A (Seventeen.baseAt j.A x (r.behind k n)) a b →
      delta-n < depthAt j.A (Seventeen.baseAt j.A x (r.behind k n)) z (!r.rightward) →
      ∀ v, z ≤ v → v ≤ b →
        delta-n < depthAt j.A (Seventeen.baseAt j.A x (r.behind k n)) v (!r.rightward) := by
  intro g
  induction g with
  | zero =>
    intro n hn z _ _ _ _ v _ _
    rw [show delta-n = 0 by omega]
    exact ((j.A.F (j.A.h _ v)).depth _).property.1
  | succ g ih =>
    intro n hn z early zb left high v zv vb
    have small : n < delta := by omega
    let y := Seventeen.baseAt j.A x (r.behind k n)
    let dir := !r.rightward
    have at₀ : a ≤ z := le_self_add.trans (le_self_add.trans early)
    have warm : j.M.P.upper ≤ z :=
      le_trans (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 41))
        (le_add_self.trans (le_self_add.trans early))
    have pay : delta-(n+1)+1 < depthAt j.A y z dir := by
      rw [show delta-(n+1)+1=delta-n by omega]
      exact high
    obtain ⟨w,wz,delay,amount,met,interior,order⟩ :=
      depth_step_first j.ground (actualStrict j).watch
        (inspect (h.safe (r.behind k n) (r.enough turn small.le)) at₀ zb)
        (left.active ⟨at₀,zb⟩) warm pay
    have fw : since j a (n+1) ≤ w := by
      rw [step_price _ _ small] at early
      exact le_of_add_le_add_right (early.trans delay.le)
    have age : a+41*j.M.P.upper ≤ w := le_self_add.trans fw
    have l : a ≤ w := le_self_add.trans age
    have wb : w ≤ b := wz.le.trans zb
    have row : w ∈ Set.Icc a b := ⟨l,wb⟩
    have eq := pitches (j:=j) x turn small
    have right := h.peer f (r.enough turn small) row eq (left.live w row) interior met
    have far : ∀ c, w ≤ c → c ≤ b →
        delta-(n+1) < depthAt j.A (Seventeen.baseAt j.A x (r.behind k (n+1))) c dir :=
      fun c wc cb => ih (n+1) (by omega) w fw wb right (by rw [←eq]; exact amount) c wc cb
    have joint : ∀ c, w ≤ c → c ≤ b → rearRow j.A x r k n c := by
      intro c wc cb
      have held := right.during le_rfl (l.trans wc) cb
      refine heldPair.rear turn small (measured turn small
        ⟨left.live c ⟨l.trans wc,cb⟩,right.live c ⟨l.trans wc,cb⟩,eq,?_⟩)
      rw [←eq] at held
      exact Lasting.permanent f (left.during le_rfl (l.trans wc) cb) held age wc met
    by_contra no
    obtain ⟨e,ze,ev,sw,bad,all⟩ := firstExit (x:=y)
      (P:=fun cell => delta-n < ((j.A.F cell).depth dir).val)
      j.ground.regular.right j.ground.regular.finite zv high no
    have part := left.during at₀ zv vb
    obtain ⟨q,read⟩ := part.read_switch ze ev sw
    have mid : max q z < e := max_lt read.before ze
    have keep := read.held (max q z) (le_max_left _ _) mid
    have old : delta-n < ((j.A.F (j.A.h y q)).depth dir).val := by
      have hh := all (max q z) (le_max_right _ _) mid
      rw [← keep]
      exact hh
    have wq : w < q := order q e read ze
    have qb : q ≤ b := read.before.le.trans (ev.trans vb)
    have aq : a ≤ q := l.trans wq.le
    obtain ⟨active,_,_,paired₀⟩ := joint q wq.le qb
    have iq := r.enough turn small.le
    have actor : ∀ c, (j.portal.repair c).toActor = j.A.F c := fun _ => rfl
    obtain ⟨pair,_⟩ := actual_pair actor j.ground (h.safe.checks _ iq _ ⟨aq,qb⟩) paired₀
    have id₀ := h.stay.aligned _ iq q aq qb active
    have rear : observesRear (localView j.portal j.h y q) dir := by
      refine ⟨pair,?_⟩
      change ¬endCell (!r.rightward) (j.A.F (j.A.h y q)).toHead
      rw [endCell,index,id₀,Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (by exact_mod_cast iq)]
      exact r.open_rear turn small
    have cap : delta-(n+1)+1 < healSpan := by
      have : delta < healSpan := by decide
      omega
    have deepFar : delta-(n+1) <
        ((j.portal.repair (j.h (Gap15.near j.A y dir) q)).depth dir).val := by
      have hh := far q wq.le qb
      rw [←eq] at hh
      exact hh
    have step := (slow_write (j:=j) (x:=y) (u:=q) (w:=e) (dir:=dir) cap read.called rear
      deepFar).1
    rw [show delta-(n+1)+1=delta-n by omega] at step
    exact bad (step old)

/-- A donor that has shown a full depth in a constant stretch keeps it to the end. -/
theorem Fixed.deep_kept (h : Fixed j x r a b) (f : funded j.s) (turn : k < r.length)
    (stop : t ≤ b) (seen : ReadDepth j x r a b t k 0) :
    ∀ v, t ≤ v → v ≤ b →
      delta < ((j.portal.repair (j.h (r.point j.A x k) v)).depth (!r.rightward)).val := by
  unfold ReadDepth at seen
  obtain ⟨run,z,⟨early,late⟩,high⟩ := seen
  intro v tv vb
  have all := h.kept f turn delta 0 (by omega) z early (late.trans stop) run high v
    (late.trans tv) vb
  rw [show r.behind k 0 = r.addr k by simp [Rims.behind],Nat.sub_zero] at all
  exact all

end Support
end Stage

end
end Gacs.Paper.Frontier
