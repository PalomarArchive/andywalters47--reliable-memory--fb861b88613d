module

public import Gacs.Paper.Frontier.Way23

/-! §18. A route of real cells as a relay road. `Route` lists only what the cells are:
occupied, tested, not yet in Process, with their addresses, roles
and the neighbours they really read. No phase, rack, letter, sender or date is named. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Road23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Rack23 Rail23
open Gacs.Paper.Uniform.Live.Desk.Wave.Line23
set_option maxRecDepth 4600
set_option maxHeartbeats 400000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

structure Route (w : Way) (lo hi : Time) : Prop where
  form : w.Shape j.s
  path : Set.InjOn w.site (Set.Iio w.n)
  live : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi, (j.A.F (j.h (w.site i) t)).kind.live
  tests : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi, guard j.M j.h (w.site i) t true
  young : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi, ageAt j (w.site i) t < j.s.process
  address : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi,
    ((j.cell (j.h (w.site i) t)).2.core.val.addr.val:ℤ) = Mail.place j.s w.k (w.loc j.s i)
  member : ∀ i < w.n, ∀ t ∈ Set.Icc lo hi,
    ((j.cell (j.h (w.site i) t)).2.kind = .member ↔
      (w.active = true ∧ i < j.s.Q) ∨ w.n-j.s.Q ≤ i)
  ahead : ∀ i, i+1 < w.n → ∀ t ∈ Set.Icc lo hi,
    (Caller.Field.readAt a j (w.site i) t).side w.k = j.h (w.site (i+1)) t
  behind : ∀ i, i+1 < w.n → ∀ t ∈ Set.Icc lo hi,
    (Caller.Field.readAt a j (w.site (i+1)) t).side (!w.k) = j.h (w.site i) t
  crossed : w.active = true → w.n = 2*j.s.Q → ∀ i, i+1 = w.seam → ∀ t ∈ Set.Icc lo hi,
    (rowAt a j (w.site i) t).adjacent w.k = w.touch ∧
    (rowAt a j (w.site (i+1)) t).adjacent (!w.k) = w.touch
  /-- Places on the same side of the seam touch. -/
  joined : ∀ i, i+1 < w.n → i+1 ≠ w.seam → ∀ t ∈ Set.Icc lo hi,
    (rowAt a j (w.site (i+1)) t).adjacent (!w.k) = true
  /-- With no sender the first cell sees no usable neighbour behind it. -/
  quiet : w.active = false → ∀ t ∈ Set.Icc lo hi,
    edge j.s (rowAt a j (w.site 0) t).center.here ((rowAt a j (w.site 0) t).side (!w.k)).here
      (!w.k) ((rowAt a j (w.site 0) t).adjacent (!w.k)) = .absent

theorem ratio : 2*j.A.M.P.upper ≤ 3*j.A.M.P.lower := (limits j.s).2.2.2.2

/-- The stage's cells with the unused age tag wiped. -/
def cards : Relay23.Column :=
  { Column23.column a j (ratio a j) with
    bank := fun z => { Caller.bank a.frame j.n z with rack := wipe (Caller.bank a.frame j.n z).rack }
    view := fun x t => wipeView (rowAt a j x t) }

theorem timing {x : ℤ} {lo hi : Time} (r : MemberRun (occ j.A) x lo hi) :
    Relay23.Run (cards a j) x lo hi where
  previous := by
    intro t low high sw
    obtain ⟨y,_,before,lag,z,_⟩ := Fourteen.recent_switch low high sw r.run
    obtain ⟨q,hit,prev,last⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt before) sw
    exact ⟨q,hit,prev,lag.trans (add_le_add_left (last y before z) _)⟩
  latest := by
    intro t low high
    have x := r.run
    have y : Fourteen.up j.M j.h _ t :=
      fun u ut tu => x.occupied u (le_of_add_le_add_right (low.trans tu)) (ut.trans high)
    have z : Fourteen.observed j.M j.h _ t :=
      fun u ut tu => x.checks u (le_of_add_le_add_right (low.trans tu.le)) (ut.trans high)
    exact Fourteen.last_switch x.passed y z (le_add_self.trans low)
  separated_calls := fun l e k c f => r.separated_calls l e k c f

def road (w : Way) : Relay23.Road (cards a j) where
  n := w.n
  k := w.k
  active := w.active
  seam := w.seam
  touch := w.touch
  site := w.site
  aux := fun z => twin (Caller.bank a.frame j.n z).narrow
  read := fun i t => if h : ∃ u, PhysicalRead j.A (w.site i) u t then h.choose else 0

variable {a j} {w : Way} {lo hi t : Time} (r : Route a j w lo hi) {i : ℕ}
include r

theorem center (on : i < w.n) (d : t ∈ Set.Icc lo hi) :
    let c := (rowAt a j (w.site i) t).center
    c.here.live = true ∧ c.here.addr = Mail.place j.s w.k (w.loc j.s i) ∧
    (c.here.member = true ↔ (w.active = true ∧ i < j.s.Q) ∨ w.n-j.s.Q ≤ i) ∧
    c.mail = (Caller.bank a.frame j.n (j.h (w.site i) t)).rack := by
  have l := r.live i on t d
  have h := itself a.frame j.n (Caller.Field.readAt a j (w.site i) t) l
  dsimp only
  refine ⟨(congrArg Face.live h.1).trans (decide_eq_true l),(congrArg Face.addr h.1).trans (r.address i on t d),?_,
    congrArg Memory.rack h.2⟩
  refine Iff.trans (Eq.congr_left (congrArg Face.member h.1)) ?_
  exact decide_eq_true_iff.trans (r.member i on t d)

theorem next (on : i+1 < w.n) (d : t ∈ Set.Icc lo hi) :
    let c := (rowAt a j (w.site i) t).side w.k
    c.here.live = true ∧ c.here.addr = Mail.place j.s w.k (w.loc j.s (i+1)) ∧
    c.mail = (Caller.bank a.frame j.n (j.h (w.site (i+1)) t)).rack ∧
    ((Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j (w.site i) t)).side w.k).old.narrow =
      (Caller.bank a.frame j.n (j.h (w.site (i+1)) t)).narrow := by
  have e := r.ahead i on t d
  have h := shown a.frame j.n (Caller.Field.readAt a j (w.site i) t) w.k (e.symm ▸ r.live _ on t d)
  refine ⟨h.1,h.2.2.2.trans ?_,h.2.2.1.trans (congrArg (fun z => (Caller.bank a.frame j.n z).rack) e),
    h.2.1.trans (congrArg (fun z => (Caller.bank a.frame j.n z).narrow) e)⟩
  exact (congrArg (fun z => ((a.frame.cell j.n z).2.core.val.addr.val:ℤ)) e).trans (r.address _ on t d)

theorem prev (on : i+1 < w.n) (d : t ∈ Set.Icc lo hi) :
    let c := (rowAt a j (w.site (i+1)) t).side (!w.k)
    c.here.live = true ∧ c.here.addr = Mail.place j.s w.k (w.loc j.s i) ∧
    c.mail = (Caller.bank a.frame j.n (j.h (w.site i) t)).rack ∧
    ((Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j (w.site (i+1)) t)).side (!w.k)).old.narrow =
      (Caller.bank a.frame j.n (j.h (w.site i) t)).narrow := by
  have e := r.behind i on t d
  have h := shown a.frame j.n (Caller.Field.readAt a j (w.site (i+1)) t) (!w.k) (e.symm ▸ r.live _ (by omega) t d)
  refine ⟨h.1,h.2.2.2.trans ?_,h.2.2.1.trans (congrArg (fun z => (Caller.bank a.frame j.n z).rack) e),
    h.2.1.trans (congrArg (fun z => (Caller.bank a.frame j.n z).narrow) e)⟩
  exact (congrArg (fun z => ((a.frame.cell j.n z).2.core.val.addr.val:ℤ)) e).trans (r.address _ (by omega) t d)

/-- The relay's own survey, read off the cells. -/
theorem survey : Relay23.Survey (road a j w) lo hi where
  count := (stages j.s).1
  bounds := r.form.bounds
  shape := r.form.shape
  path := r.path
  run := fun i on => by
    have m : MemberRun (occ j.A) (w.site i) lo hi ∨ hi < lo := by
      rcases lt_or_ge hi lo with z|z
      · exact .inr z
      exact .inl (occupied j z (r.live i on) (r.tests i on))
    rcases m with m|z
    · exact timing a j m
    exact {
      previous := fun t p q => absurd (le_self_add.trans (p.trans q)) z.not_ge
      latest := fun t p q => absurd (le_self_add.trans (p.trans q)) z.not_ge
      separated_calls := fun p q s => absurd (p.trans (q.le.trans s)) z.not_ge }
  own := fun i on t d => congrArg wipe (center r on d).2.2.2
  head := fun i on t d m hm => by
    obtain ⟨-,p,q,-⟩ := center r on d
    exact Way.heads r.form hm p q
  rear := fun i on t d => by
    obtain ⟨l,p,-,-⟩ := center r on d
    refine Way.port_rear r.form (v:=wipeView (rowAt a j (w.site i) t)) p ?_ ?_
    · intro z ac; subst z; exact r.quiet ac t d
    intro z
    obtain ⟨i,rfl⟩ : ∃ q, i = q+1 := ⟨i-1,by omega⟩
    obtain ⟨b,q,-,-⟩ := prev r on d
    exact Way.contact_back r.form on l b p q (fun ac two se => (r.crossed ac two i se t d).2)
  fore := fun i on t d => by
    obtain ⟨l,p,-,-⟩ := center r on d
    refine Way.port_fore r.form (v:=wipeView (rowAt a j (w.site i) t)) on p ?_
    intro z
    obtain ⟨b,q,-,-⟩ := next r z d
    exact Way.contact_fore r.form z l b p q (fun ac two se => (r.crossed ac two i se t d).1)
  up := fun i on z t d => by
    obtain ⟨l,p,-,-⟩ := center r on d
    obtain ⟨i,rfl⟩ : ∃ q, i = q+1 := ⟨i-1,by omega⟩
    obtain ⟨b,q,m,-⟩ := prev r on d
    exact ⟨congrArg wipe m,
      Way.contact_back r.form on l b p q (fun ac two se => (r.crossed ac two i se t d).2)⟩
  down := fun i _ z t d => congrArg wipe (next r z d).2.2.1

/-- A member on the route stands at an address of its colony. -/
theorem home (on : i < w.n) (d : t ∈ Set.Icc lo hi)
    (m : (j.cell (j.h (w.site i) t)).2.kind = .member) :
    Gacs.Paper.Uniform.Live.Desk.Wave.inside j.s (j.cell (j.h (w.site i) t)).2.core.val.addr.val := by
  have ad := r.address i on t d
  have mem := (r.member i on t d).mp m
  have f := r.form
  have sh := f.shape
  have b := f.bounds
  unfold Gacs.Paper.Uniform.Live.Desk.Wave.inside
  rw [ad]
  unfold Way.loc Mail.place
  split at sh
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- Every switch on the route is one relay step, whatever is standing on it. -/
theorem effects : Relay23.effects (road a j w) lo hi := by
  intro i on t lt top sw
  have ex : ∃ u, PhysicalRead j.A (w.site i) u t :=
    Rail23.before j lt (r.tests i on t ⟨lt.le,top⟩) sw (fun v d => r.live i on v ⟨d.1,d.2.le.trans top⟩)
  have call : PhysicalRead j.A (w.site i) ((road a j w).read i t) t := by
    change PhysicalRead j.A (w.site i) (if h : _ then _ else _) t
    rw [dite_eq_left ex]
    exact ex.choose_spec
  dsimp only
  generalize (road a j w).read i t = u at call
  refine ⟨⟨call.before,call.short,call.held,call.stable⟩,fun low => ?_⟩
  have du : u ∈ Set.Icc lo hi := ⟨low,call.before.le.trans top⟩
  have live := r.live i on t ⟨lt.le,top⟩
  have rails := fun b => (railStep a j call live (home r on du) (r.young i on u du) w.k (decide (w.seam ≤ i)) b).trans
    (command_local j.s (wipeView (rowAt a j (w.site i) u)) w.k (decide (w.seam ≤ i)) b _ _
      (Caller.bank a.frame j.n (j.h (w.site (i-1)) u)).narrow _
      (Caller.bank a.frame j.n (j.h (w.site (i+1)) u)).narrow (fun e pe => by
        have rear := (survey r).rear i on u du
        rcases Nat.eq_zero_or_pos i with z|z
        · rw [ite_eq_left z] at rear
          exact absurd (rear.symm.trans pe) (by simp)
        obtain ⟨i,rfl⟩ : ∃ q, i = q+1 := ⟨i-1,by omega⟩
        exact (prev r on du).2.2.2))
  refine ⟨fun f => rackStep a j call live w.k (decide (w.seam ≤ i)) f,fun pay b => ?_⟩
  cases pay with
  | false => exact rails b
  | true =>
    refine (twin_link _ _ _ _).trans ((rails b).trans ?_)
    exact (command_twin j.s (wipeView (rowAt a j (w.site i) u)) w.k (decide (w.seam ≤ i)) b _ _ _).symm

#print axioms survey
#print axioms effects
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Road23
