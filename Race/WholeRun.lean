module

public import Race.EndRecord

/-! §§14.12, 14.16, 21.11. A whole run at any size. `Tip d r L m e` is the state of an outermost
cell, facing away from side r, which may still take `m` cells, is paid for all of them, and has `e`
ages to spare. `Tip.step`: beside a weaker cell it takes that cell within one price, and the newborn
is a `Tip` for one cell less. `Tip.runs` repeats it. The premises, cell by cell, are that the new tip
stands while it takes, and that the next cell and the one behind that are weaker. The reserve in
`Heading` is the corrected one (`runCost`). -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {s : Level} {p : Design} {δ : ℝ} {j : Stage p δ} {x y z : ℤ} {a b t u v : Time}
  {r : Bool} {L m e : ℕ}

structure Tip (d : D s) (r : Bool) (L m e : ℕ) : Prop where
  run : running d
  paid : 10*d.sprout.age.val + (s.plan.R+230)*d.sprout.size.val + owed d.sprout + 10*e < 10*d.sprout.stageEnd.val
  face : facing d.sprout (!r)
  large : L ≤ d.sprout.size.val
  early : d.sprout.age.val + 23*m + e < Gap15.stopAt s
  more : (centerDist d.sprout.toCell).toNat + m < d.sprout.size.val
  room : ∀ i : ℕ, i < m → germEnd s false < d.sprout.addr.val - i*sign r ∧
    d.sprout.addr.val - i*sign r < germEnd s true
  last : d.sprout.ends (!r) = d.sprout.addr
  due : 20*d.sprout.stageStart.val + 3*(s.plan.R*d.sprout.size.val) ≤ 20*d.sprout.age.val

/-- A tip with a cell to take bids for it, with the corrected reserve. -/
theorem Tip.wants {d : D s} (h : Tip d r L (m+1) e) : germWants d.sprout (!r) := by
  have paid := h.paid
  have early := h.early
  have more := h.more
  have room := h.room 0 m.succ_pos
  rw [Nat.cast_zero,zero_mul,sub_zero] at room
  refine ⟨h.run.1,h.run.2.1,?_,by omega,room.1,room.2,h.face.1,h.face.2,?_,h.last,h.due⟩
  · rw [Nat.add_mul] at paid; omega
  · have b := dist_toNat d.sprout.toCell
    change |d.sprout.addr.val-center s| < (d.sprout.size.val:ℤ)
    change _ = |d.sprout.addr.val-center s| at b
    rw [←b]
    exact_mod_cast (by omega : (centerDist d.sprout.toCell).toNat < d.sprout.size.val)

/-- It is the same tip, with 23 ages less to spare, as long as it stands and one price is not spent. -/
theorem Tip.stands (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (h : Tip (j.data y v) r L m 23) (later : v ≤ t) (span : t ≤ v+(4+responseCalls:Time)*j.s.high)
    (cap : t ≤ byFinish p.plan j.n + 3*j.s.high)
    (on : ∀ q ∈ Set.Icc v t, (j.data y q).kind = .germ)
    (free : ∀ q, v ≤ q+j.s.high → q < t → (switch j.h y v → v < q) → ¬alignedGerm (j.inputAt y q) (!r)) : Tip (j.data y t) r L m 0 := by
  have paid := h.paid
  obtain ⟨same,run,older,new⟩ := steadyRun loc safe later cap span on h.run (by
    change (j.data y v).sprout.age.val + 23 < (j.data y v).sprout.stageEnd.val
    omega)
  have size : (j.data y t).sprout.size.val = (j.data y v).sprout.size.val := congrArg Fin.val same.size
  have addr : (j.data y t).sprout.addr = (j.data y v).sprout.addr := same.addr
  have stop : (j.data y t).sprout.stageEnd.val = (j.data y v).sprout.stageEnd.val := congrArg Fin.val same.stop
  have way : (j.data y t).sprout.dir = (j.data y v).sprout.dir := same.dir
  have start : (j.data y t).sprout.stageStart.val = (j.data y v).sprout.stageStart.val := congrArg Fin.val same.start
  have dist : centerDist (j.data y t).sprout.toCell = centerDist (j.data y v).sprout.toCell := by
    change |(j.data y t).sprout.addr.val - center j.s| = |(j.data y v).sprout.addr.val - center j.s|
    rw [addr]
  change (j.data y t).sprout.age.val ≤ (j.data y v).sprout.age.val + 23 at new
  have early := h.early
  refine ⟨run,?_,?_,h.large.trans_eq size.symm,by omega,?_,?_,?_,?_⟩
  · unfold owed at paid ⊢
    rw [size,stop,dist]; omega
  · unfold facing outwardAttempt Fourteen.attempt
    rw [addr,way]; exact h.face
  · rw [dist,size]; exact h.more
  · rw [addr]; exact h.room
  · rw [addr]; exact (endHeld loc safe later cap on free).trans h.last
  · rw [start,size]
    refine h.due.trans (Nat.mul_le_mul_left 20 ?_)
    exact older

/-- The newborn of a tip is a tip for one cell less, and it has its 23 ages back. -/
theorem Taking.tip (h : Taking j y r L u v) (d : Tip ((sight j y u).side r).2 r L (m+1) 0) :
    Tip (j.data y v) r L m 23 := by
  obtain ⟨germ,pos,age,size,lo,hi,_,_,dir⟩ := h.born
  obtain ⟨dist,way,out⟩ := outward_dist d.face pos
  have grown := d.run.2.1
  have done := d.run.2.2
  have paid := d.paid
  have early := d.early
  have more := d.more
  let w := ((sight j y u).side r).2
  let k := j.data y v
  change k.sprout.age.val = w.sprout.age.val at age
  change k.sprout.size.val = w.sprout.size.val at size
  change k.sprout.stageStart.val = w.sprout.stageStart.val at lo
  change k.sprout.stageEnd.val = w.sprout.stageEnd.val at hi
  change (centerDist w.sprout.toCell).toNat + (m+1) < w.sprout.size.val at more
  change (centerDist k.sprout.toCell).toNat = (centerDist w.sprout.toCell).toNat + 1 at dist
  change 10*w.sprout.age.val + (j.s.plan.R+230)*w.sprout.size.val +
    230*(w.sprout.size.val-1-(centerDist w.sprout.toCell).toNat) + 10*0 < 10*w.sprout.stageEnd.val at paid
  change w.sprout.age.val + 23*(m+1) + 0 < _ at early
  refine ⟨⟨germ,⟨?_,?_⟩,?_⟩,?_,⟨way.trans dir.symm,?_⟩,?_,?_,?_,?_,h.own out,?_⟩
  · change w.sprout.stageStart.val + j.s.plan.R*w.sprout.size.val/10 ≤ w.sprout.age.val ∧ _ at grown
    change k.sprout.stageStart.val + j.s.plan.R*k.sprout.size.val/10 ≤ k.sprout.age.val
    rw [lo,size,age]; exact grown.1
  · change k.sprout.age.val < k.sprout.stageEnd.val
    rw [age,hi]; exact grown.2
  · change w.sprout.stageStart.val + (w.sprout.stageEnd.val-w.sprout.stageStart.val)/10 ≤
      w.sprout.age.val + 1 at done
    change k.sprout.stageStart.val + (k.sprout.stageEnd.val-k.sprout.stageStart.val)/10 ≤ k.sprout.age.val + 1
    rw [lo,hi,age]; exact done
  · change 10*k.sprout.age.val + (j.s.plan.R+230)*k.sprout.size.val +
      230*(k.sprout.size.val-1-(centerDist k.sprout.toCell).toNat) + 10*23 < 10*k.sprout.stageEnd.val
    rw [age,size,hi,dist]; omega
  · unfold outwardAttempt Fourteen.attempt
    by_cases mid : (j.data y v).sprout.addr.val = center j.s
    · rw [ite_eq_left mid]; exact way.trans dir.symm
    · rw [ite_eq_right mid]; exact out
  · exact d.large.trans_eq size.symm
  · change k.sprout.age.val + 23*m + 23 < _; omega
  · change (centerDist k.sprout.toCell).toNat + m < k.sprout.size.val; omega
  · intro i hi
    have old := d.room (i+1) (Nat.succ_lt_succ hi)
    change w.sprout.addr.val = k.sprout.addr.val + sign r at pos
    change germEnd j.s false < w.sprout.addr.val - _ ∧ w.sprout.addr.val - _ < germEnd j.s true at old
    change germEnd j.s false < k.sprout.addr.val - _ ∧ k.sprout.addr.val - _ < germEnd j.s true
    rw [pos,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at old
    constructor <;> linarith [old.1,old.2]
  · have due := d.due
    change 20*w.sprout.stageStart.val + 3*(j.s.plan.R*w.sprout.size.val) ≤ 20*w.sprout.age.val at due
    change 20*k.sprout.stageStart.val + 3*(j.s.plan.R*k.sprout.size.val) ≤ 20*k.sprout.age.val
    rw [lo,size,age]; exact due

/-- Nothing has struck the tip: it is a germ, its bit is up, it is not dying. -/
structure Upright (j : Stage p δ) (y : ℤ) (a b : Time) : Prop where
  on : ∀ t ∈ Set.Icc a b, (j.data y t).kind = .germ
  bit : ∀ t ∈ Set.Icc a b, (j.data y t).core.val.dominant = true
  clean : ∀ t ∈ Set.Icc a b, (j.data y t).death.dying = false

theorem Tip.heading (h : Tip (j.data y t) r L (m+1) 0) (next : donor j z r = y)
    (bit : (j.data y t).core.val.dominant = true) (clean : (j.data y t).death.dying = false) :
    Heading j z r L t := by
  have same : tip j z r t = (j.data y t).sprout := by unfold tip; rw [next]
  constructor
  · have paid := h.paid
    rw [Nat.mul_zero,Nat.add_zero] at paid
    rw [same]; exact (lt_of_le_of_lt (Nat.le_add_right _ _) paid)
  · rw [same]; exact h.wants
  · rw [same]; exact h.large
  · rw [same]; exact bit
  · rw [next]; exact clean

/-- What one step of a run asks of the cells ahead, from date v for one price. -/
structure Clear (j : Stage p δ) (y z : ℤ) (r : Bool) (L : ℕ) (v : Time) : Prop where
  next : donor j z r = y
  up : Upright j y v (v+(4+responseCalls:Time)*j.s.high)
  weak : ∀ t ∈ Set.Icc v (v+(4+responseCalls:Time)*j.s.high), ¬taken j z r L v t → Receiver j z r L t
  ink : (j.data z v).core.val.color = (j.data y v).core.val.color
  own : bold j z (v+(4+responseCalls:Time)*j.s.high)
  there : bold j y (v+(4+responseCalls:Time)*j.s.high)
  /-- Until it is taken, the next cell is not already a cell of the same arm. -/
  apart : ∀ t, v ≤ t+j.s.high → t < v+(4+responseCalls:Time)*j.s.high → (switch j.h y v → v < t) →
    ¬taken j z r L v t → ¬alignedGerm (j.inputAt y t) (!r)

/-- One cell of the run. -/
theorem Tip.step (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (site : inner p.plan j.n x z) (h : Tip (j.data y v) r L (m+1) 23) (c : Clear j y z r L v)
    (cap : v+(4+responseCalls:Time)*j.s.high ≤ byFinish p.plan j.n + 3*j.s.high) :
    ∃ u q, v < u ∧ u < q ∧ q ≤ v+(4+responseCalls:Time)*j.s.high ∧ Taking j z r L u q ∧
      Tip (j.data z q) r L m 23 := by
  have still (t : Time) (ht : t ∈ Set.Icc v (v+(4+responseCalls:Time)*j.s.high)) (no : ¬taken j z r L v t) :
      Tip (j.data y t) r L (m+1) 0 :=
    h.stands loc safe ht.1 ht.2 (ht.2.trans cap) (fun q hq => c.up.on q ⟨hq.1,hq.2.trans ht.2⟩)
      fun q lo hi fresh => c.apart q lo (hi.trans_le ht.2) fresh fun k => no (k.more le_rfl hi.le)
  have heads (t : Time) (ht : t ∈ Set.Icc v (v+(4+responseCalls:Time)*j.s.high)) (no : ¬taken j z r L v t) :
      Heading j z r L t :=
    (still t ht no).heading c.next (c.up.bit t ht) (c.up.clean t ht)
  have siege : Siege j z r L v (v+(4+responseCalls:Time)*j.s.high) := ⟨le_rfl,cap,heads,c.weak⟩
  obtain ⟨u,q,first,then',last,got,fresh⟩ := (siege.takes loc site (by rw [c.next]; exact safe) c.own
    (by rw [c.next]; exact c.there) (by rw [c.next]; exact c.ink)).first
  have hu : u ∈ Set.Icc v (v+(4+responseCalls:Time)*j.s.high) := ⟨first.le,then'.le.trans last⟩
  have on : j.present z u := (p.present _ _).mpr
    ((show (j.data z u).kind = .latent from got.empty).trans_ne (by decide : Kind.latent ≠ .vac))
  obtain ⟨side,_⟩ := livePort_raw loc site (hu.2.trans cap) (heads u hu fresh).live on
  refine ⟨u,q,first,then',last,got,got.tip ?_⟩
  rw [side,c.next]
  exact still u hu fresh

/-- The run up to date t: its k-th cell stands at `landing j.s y r k`, and each cell was taken by a paid call. -/
inductive Trail (j : Stage p δ) (y : ℤ) (r : Bool) (L : ℕ) (a : Time) : ℕ → Time → Prop where
  | nil : Trail j y r L a 0 a
  | step {k t u v} : Trail j y r L a k t → t < u → u < v → v ≤ t+(4+responseCalls:Time)*j.s.high →
      Taking j (landing j.s y r (k+1)) r L u v → Trail j y r L a (k+1) v

theorem Trail.time {k : ℕ} (h : Trail j y r L a k t) :
    a ≤ t ∧ t ≤ a+(k:Time)*((4+responseCalls:Time)*j.s.high) := by
  induction h with
  | nil => simp
  | step old l k late _ ih =>
    refine ⟨ih.1.trans (l.trans k).le,late.trans ((add_le_add_left ih.2 _).trans_eq ?_)⟩
    push_cast; ring

/-- A tip with room for m cells takes m cells, one price for each, while its arm stands and the cells
ahead stay weaker. No condition on the size of the home. -/
theorem Tip.runs (loc : LocalInput j.trial p.orbit j.n x j.w) (h : Tip (j.data y a) r L m 23)
    (ahead : ∀ k < m, ∀ t, Trail j y r L a k t →
      inner p.plan j.n x (landing j.s y r k) ∧ inner p.plan j.n x (landing j.s y r (k+1)) ∧
      Clear j (landing j.s y r k) (landing j.s y r (k+1)) r L t ∧
      t+(4+responseCalls:Time)*j.s.high ≤ byFinish p.plan j.n + 3*j.s.high) :
    ∃ t, Trail j y r L a m t ∧ a ≤ t ∧ t ≤ a+(m:Time)*((4+responseCalls:Time)*j.s.high) ∧
      Tip (j.data (landing j.s y r m) t) r L 0 23 := by
  suffices ∀ k ≤ m, ∃ t, Trail j y r L a k t ∧ Tip (j.data (landing j.s y r k) t) r L (m-k) 23 by
    obtain ⟨t,path,last⟩ := this m le_rfl
    rw [Nat.sub_self] at last
    exact ⟨t,path,path.time.1,path.time.2,last⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨a,.nil,?_⟩
    rw [show landing j.s y r 0 = y by unfold landing; simp]
    exact h
  | succ k ih =>
    intro le
    obtain ⟨t,path,tip⟩ := ih (Nat.le_of_succ_le le)
    obtain ⟨here,site,clear,cap⟩ := ahead k le t path
    rw [show m-k = (m-(k+1))+1 by omega] at tip
    obtain ⟨u,q,first,then',last,got,new⟩ := tip.step loc here site clear cap
    exact ⟨q,.step path first then' last got,new⟩

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Tip.runs
