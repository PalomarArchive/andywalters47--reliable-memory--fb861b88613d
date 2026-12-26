module

public import Gacs.Paper.Frontier.Road23
public import Gacs.Paper.Frontier.Glow23

/-! §18. Signal E along a real route. With a safe donor end the lane is lit up to the
receiver after a few dwells per cell. With no sender it goes dark at the same speed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Road23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Rack23 Rail23 Glow23
open Gacs.Paper.Uniform.Live.Desk.Wave.Line23
set_option maxRecDepth 4600
set_option maxHeartbeats 400000

/-- What every late call of a run writes, the column shows one dwell later. -/
theorem settle {A : Relay23.Column} {x : ℤ} {lo hi b : Time} (run : Relay23.Run A x lo hi)
    (P : A.S → Prop) (lb : lo ≤ b)
    (write : ∀ t, b ≤ t → t ≤ hi → switch A.h x t → P (A.h x t)) :
    ∀ t, b+A.high ≤ t → t ≤ hi → P (A.h x t) := by
  intro t low high
  obtain ⟨w,wt,tw,sw⟩ := run.latest t ((add_le_add_left lb _).trans low) high
  have bw : b ≤ w := (lt_of_add_lt_add_right (low.trans_lt tw)).le
  by_contra bad
  obtain ⟨q,wq,qt,qs,no,-⟩ := firstExit A.right A.finite wt (write w bw (wt.trans high) sw) bad
  exact no (write q (bw.trans wq.le) (qt.trans high) qs)

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {w : Way} {lo hi b : Time}

/-- The light standing in the lane at place `i`. -/
def shine (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)) (j : Stage a.design δ)
    (w : Way) (i : ℕ) (z : j.L.S) : Bool :=
  glow (Caller.bank a.frame j.n z) w.k (decide (w.seam ≤ i))

variable (r : Route a j w lo hi) {i : ℕ}
include r

theorem cellRun (on : i < w.n) (nonempty : lo ≤ hi) : Relay23.Run (cards a j) (w.site i) lo hi :=
  timing a j (occupied j nonempty (r.live i on) (r.tests i on))

/-- The exact light one switch on the route writes. -/
theorem written_light (on : i < w.n) {t : Time} (lb : lo+j.A.M.P.upper ≤ t) (top : t ≤ hi)
    (sw : switch j.h (w.site i) t) :
    ∃ u, u ∈ Set.Icc lo hi ∧ t < u+j.A.M.P.upper ∧ u < t ∧
      shine a j w i (j.h (w.site i) t) =
        Sign23.bit j.s (rowAt a j (w.site i) u) true w.k (decide (w.seam ≤ i)) := by
  have p : 0 < j.A.M.P.upper := j.A.M.P.pos.trans_le j.A.M.P.ordered
  have lt : lo < t := (lt_add_of_pos_right lo p).trans_le lb
  obtain ⟨u,call⟩ := Rail23.before j lt (r.tests i on t ⟨lt.le,top⟩) sw
    (fun v d => r.live i on v ⟨d.1,d.2.le.trans top⟩)
  have du : u ∈ Set.Icc lo hi :=
    ⟨(lt_of_add_lt_add_right (lb.trans_lt call.short)).le,call.before.le.trans top⟩
  refine ⟨u,du,call.short,call.before,?_⟩
  refine glowStep a j call (r.live i on t ⟨lt.le,top⟩) ?_ _ _
  exact_mod_cast (r.address i on t ⟨lt.le,top⟩).trans (r.address i on u du).symm

/-- The lane bit at a place behind another place is exactly the light standing there. -/
theorem bit_next (on : i+1 < w.n) {u : Time} (d : u ∈ Set.Icc lo hi)
    (far : w.active = true → j.s.Q ≤ i+1) (short : w.n < 3*j.s.Q) :
    Sign23.bit j.s (rowAt a j (w.site (i+1)) u) true w.k (decide (w.seam ≤ i+1)) =
      shine a j w i (j.h (w.site i) u) := by
  have q := (stages j.s).1
  have f := r.form.bounds
  have geo : (j.s.Q ≤ w.seam ∧ w.seam ≤ w.n-j.s.Q ∧ (w.seam = j.s.Q ∨ w.seam = w.n-j.s.Q) ∧ j.s.Q ≤ i+1) ∨
      (w.n = j.s.Q ∧ w.seam = 0) := by
    have e := r.form.shape
    rcases Bool.eq_false_or_eq_true w.active with act|act
    · rw [ite_eq_left act] at e
      exact .inl ⟨e.1,e.2,r.form.arms act,far act⟩
    rw [ite_eq_right (by rw [act]; decide)] at e
    exact .inr e
  obtain ⟨live,addr,-,-⟩ := center r on d
  obtain ⟨live',addr',mail,-⟩ := prev r on d
  have c : Sign23.coord j.s w.k (rowAt a j (w.site (i+1)) u).center.here.addr = w.loc j.s (i+1) := by
    rw [addr,coord_place]
  have c' : Sign23.coord j.s w.k ((rowAt a j (w.site (i+1)) u).side (!w.k)).here.addr = w.loc j.s i := by
    rw [addr',coord_place]
  have lt : ∀ l, l = decide (w.seam ≤ i) →
      Sign23.lit ((rowAt a j (w.site (i+1)) u).side (!w.k)) w.k l = shine a j w i (j.h (w.site i) u) := by
    rintro l rfl
    exact congrArg (fun m => (m w.k (decide (w.seam ≤ i)) .age).any Stamp.adj) mail
  unfold Sign23.bit Sign23.cause
  simp only [c,c',live,live',Bool.true_and]
  generalize shine a j w i (j.h (w.site i) u) = p at lt
  rcases lt_trichotomy (i+1) w.seam with z|z|z
  · have ad := r.joined i on z.ne u d
    have x := Way.near (s:=j.s) z
    have y := Way.near (s:=j.s) (show i < w.seam by omega)
    rw [decide_eq_false (show ¬w.seam ≤ i+1 by omega),x,y,ad,lt false (decide_eq_false (by omega)).symm]
    cases p
    · rw [Bool.eq_false_iff]
      simp only [Sign23.lane,Bool.false_eq_true,ite_false,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
        Bool.true_and,Bool.not_false,ne_eq,and_false,or_false]
      push_cast
      omega
    simp only [Sign23.lane,Bool.false_eq_true,ite_false,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      Bool.true_and,Bool.and_true,Bool.not_false]
    push_cast
    omega
  · have x := Way.far (s:=j.s) (show ¬i+1 < w.seam by omega)
    have y := Way.near (s:=j.s) (show i < w.seam by omega)
    rw [decide_eq_true (show w.seam ≤ i+1 by omega),x,y,lt false (decide_eq_false (by omega)).symm]
    cases p
    · rw [Bool.eq_false_iff]
      simp only [Sign23.lane,Bool.false_eq_true,ite_false,ite_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
        Bool.true_and,Bool.not_true,Bool.false_and,Bool.false_or,ne_eq,and_false,or_false]
      push_cast
      omega
    simp only [Sign23.lane,Bool.false_eq_true,ite_false,ite_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      Bool.true_and,Bool.and_true,Bool.not_true,Bool.false_and,Bool.false_or]
    push_cast
    omega
  have ad := r.joined i on z.ne' u d
  have x := Way.far (s:=j.s) (show ¬i+1 < w.seam by omega)
  have y := Way.far (s:=j.s) (show ¬i < w.seam by omega)
  rw [decide_eq_true (show w.seam ≤ i+1 by omega),x,y,ad,lt true (decide_eq_true (by omega)).symm]
  cases p
  · rw [Bool.eq_false_iff]
    simp only [Sign23.lane,ite_true,Bool.false_eq_true,ite_false,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      Bool.true_and,Bool.not_true,Bool.false_and,Bool.false_or,ne_eq,and_false,false_or]
    push_cast
    rintro ⟨-,h1,-,h3,-⟩
    omega
  simp only [Sign23.lane,ite_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Bool.true_and,Bool.and_true,Bool.not_true,Bool.false_and,Bool.false_or]
  push_cast
  omega

/-- The sending end lights its own lane exactly while its age is safe. -/
theorem bit_first (on : j.s.Q-1 < w.n) {u : Time} (d : u ∈ Set.Icc lo hi) (act : w.active = true) :
    Sign23.bit j.s (rowAt a j (w.site (j.s.Q-1)) u) true w.k (decide (w.seam ≤ j.s.Q-1)) =
      safe j.s (some (ageAt j (w.site (j.s.Q-1)) u)) := by
  have q := (stages j.s).1
  have e := r.form.shape
  rw [ite_eq_left act] at e
  obtain ⟨live,addr,mem,-⟩ := center r on d
  have back := prev r (i:=j.s.Q-2) (show j.s.Q-2+1 < w.n by omega) d
  rw [show j.s.Q-2+1 = j.s.Q-1 by omega] at back
  obtain ⟨live',addr',-,-⟩ := back
  have c : Sign23.coord j.s w.k (rowAt a j (w.site (j.s.Q-1)) u).center.here.addr = w.loc j.s (j.s.Q-1) := by
    rw [addr,coord_place]
  have c' : Sign23.coord j.s w.k ((rowAt a j (w.site (j.s.Q-1)) u).side (!w.k)).here.addr =
      w.loc j.s (j.s.Q-2) := by
    rw [addr',coord_place]
  have age : (rowAt a j (w.site (j.s.Q-1)) u).center.here.age = ageAt j (w.site (j.s.Q-1)) u :=
    congrArg Face.age (itself a.frame j.n (Caller.Field.readAt a j (w.site (j.s.Q-1)) u) (r.live _ on u d)).1
  unfold Sign23.bit Sign23.cause
  simp only [c,c',live,live',mem.mpr (.inl ⟨act,by omega⟩),age,Bool.true_and,
    Way.near (s:=j.s) (show j.s.Q-1 < w.seam by omega),Way.near (s:=j.s) (show j.s.Q-2 < w.seam by omega),
    decide_eq_false (show ¬w.seam ≤ j.s.Q-1 by omega)]
  have off : Sign23.lane j.s false ((j.s.Q-2 : ℕ) : ℤ) = false := by
    simp only [Sign23.lane,Bool.false_eq_true,ite_false,decide_eq_false_iff_not]
    omega
  have here : Sign23.lane j.s false ((j.s.Q-1 : ℕ) : ℤ) = true := by
    simp only [Sign23.lane,Bool.false_eq_true,ite_false,decide_eq_true_eq]
    omega
  have eq : decide (((j.s.Q-1 : ℕ) : ℤ) = (j.s.Q:ℤ)-1) = true := decide_eq_true (by omega)
  simp only [off,here,eq,Bool.true_and,Bool.false_and,Bool.and_false,Bool.or_false,Bool.not_false]

/-- With no sender the first place never lights. -/
theorem bit_zero (on : 0 < w.n) {u : Time} (d : u ∈ Set.Icc lo hi) (act : w.active = false) :
    Sign23.bit j.s (rowAt a j (w.site 0) u) true w.k (decide (w.seam ≤ 0)) = false := by
  have q := (stages j.s).1
  have e := r.form.shape
  rw [ite_eq_right (by rw [act]; decide)] at e
  obtain ⟨live,addr,-,-⟩ := center r on d
  have l0 : w.loc j.s 0 = 0 := by
    rw [Way.far (by omega)]
    push_cast
    omega
  rw [l0] at addr
  have quiet := r.quiet act u d
  by_contra h
  rw [Bool.not_eq_false] at h
  unfold Sign23.bit Sign23.cause at h
  simp only [live,decide_eq_true (show w.seam ≤ 0 by omega),Bool.true_and,Bool.not_true,Bool.false_and,
    Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Sign23.lane,ite_true,Bool.false_eq_true,
    ite_false,addr] at h
  obtain ⟨-,yl,h⟩ := h
  simp only [edge,live,yl,Bool.not_true,Bool.or_self,Bool.false_eq_true,ite_false,addr] at quiet
  split at quiet
  · cases quiet
  rename_i n1
  split at quiet
  · cases quiet
  rename_i n2
  split at quiet
  · cases quiet
  rename_i n3
  cases hk : w.k <;> simp only [hk,Sign23.coord,Mail.place,Live.endAddr,Live.dir,Bool.false_eq_true,ite_false,
    ite_true,Bool.not_false,Bool.not_true] at h n1 n3 <;> omega

/-- A lane bit that is constant at one place becomes the light of every later place,
one place every two dwells. -/
theorem carried (short : w.n < 3*j.s.Q) (v : Bool) {s₀ : ℕ} (far : w.active = true → j.s.Q ≤ s₀+1)
    (first : ∀ u ∈ Set.Icc lo hi,
      Sign23.bit j.s (rowAt a j (w.site s₀) u) true w.k (decide (w.seam ≤ s₀)) = v) :
    ∀ m, s₀+m < w.n → ∀ t, lo+((m+1 : ℕ) : Time)*(2*j.A.M.P.upper) ≤ t → t ≤ hi →
      shine a j w (s₀+m) (j.h (w.site (s₀+m)) t) = v := by
  intro m
  induction m with
  | zero =>
    intro on t low high
    have st : lo+((0+1 : ℕ) : Time)*(2*j.A.M.P.upper) = lo+j.A.M.P.upper+j.A.M.P.upper := by
      rw [zero_add,Nat.cast_one,one_mul,two_mul,add_assoc]
    rw [st] at low
    have ne : lo ≤ hi := ((le_self_add.trans le_self_add).trans low).trans high
    refine settle (cellRun r on ne) (fun z => shine a j w (s₀+0) z = v)
      (b:=lo+j.A.M.P.upper) le_self_add ?_ t low high
    intro x lx xh sw
    obtain ⟨u,du,-,-,eq⟩ := written_light r on lx xh sw
    exact eq.trans (first u du)
  | succ m ih =>
    intro on t low high
    have st : lo+((m+1+1 : ℕ) : Time)*(2*j.A.M.P.upper) =
        lo+((m+1 : ℕ) : Time)*(2*j.A.M.P.upper)+j.A.M.P.upper+j.A.M.P.upper := by
      rw [Nat.cast_add (m+1) 1,Nat.cast_one,add_one_mul,two_mul]
      simp only [add_assoc]
    rw [st] at low
    have l0 : lo ≤ lo+((m+1 : ℕ) : Time)*(2*j.A.M.P.upper) := le_self_add
    generalize lo+((m+1 : ℕ) : Time)*(2*j.A.M.P.upper) = b at low ih l0
    have ne : lo ≤ hi := ((l0.trans le_self_add).trans (le_self_add.trans low)).trans high
    refine settle (cellRun r on ne) (fun z => shine a j w (s₀+(m+1)) z = v)
      (b:=b+j.A.M.P.upper) (l0.trans le_self_add) ?_ t low high
    intro x lx xh sw
    obtain ⟨u,du,xu,-,eq⟩ := written_light r on ((add_le_add_left l0 _).trans lx) xh sw
    refine eq.trans ((bit_next r (i:=s₀+m) on du (fun act => (far act).trans (by omega)) short).trans ?_)
    exact ih (by omega) u (lt_of_add_lt_add_right (lx.trans_lt xu)).le du.2

/-- When the light has reached place `i` of a road with a sender. -/
def reach (j : Stage a.design δ) (lo : Time) (i : ℕ) : Time :=
  lo+((i+2-j.s.Q : ℕ) : Time)*(2*j.A.M.P.upper)

/-- While the sending end's safety does not change, every place beyond it shows exactly that. -/
theorem lane_safe (short : w.n < 3*j.s.Q) (act : w.active = true) (v : Bool)
    (ok : ∀ u ∈ Set.Icc lo hi, safe j.s (some (ageAt j (w.site (j.s.Q-1)) u)) = v)
    (far : j.s.Q ≤ i+1) (on : i < w.n) {t : Time} (low : reach j lo i ≤ t) (high : t ≤ hi) :
    shine a j w i (j.h (w.site i) t) = v := by
  have q := (stages j.s).1
  have h := carried r short v (s₀:=j.s.Q-1) (fun _ => by omega)
    (fun u du => (bit_first r (by omega) du act).trans (ok u du)) (i+1-j.s.Q) (by omega) t ?_ high
  · rwa [show j.s.Q-1+(i+1-j.s.Q) = i by omega] at h
  unfold reach at low
  rwa [show i+1-j.s.Q+1 = i+2-j.s.Q by omega]

/-- With no sender every place goes dark. -/
theorem lane_dark (short : w.n < 3*j.s.Q) (act : w.active = false) (on : i < w.n) {t : Time}
    (low : lo+((i+1 : ℕ) : Time)*(2*j.A.M.P.upper) ≤ t) (high : t ≤ hi) :
    shine a j w i (j.h (w.site i) t) = false := by
  have h := carried r short false (s₀:=0) (fun on' => (Bool.false_ne_true (act.symm.trans on')).elim)
    (fun u du => bit_zero r (by omega) du act) i (by omega) t low high
  rwa [zero_add] at h

/-- What a landing place hears is its own lane's light. -/
theorem heard_eq (land : w.seam ≤ i) (on : i < w.n) {t : Time} (d : t ∈ Set.Icc lo hi) :
    Deck23.heard (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j (w.site i) t)) (!w.k) =
      shine a j w i (j.h (w.site i) t) := by
  unfold Deck23.heard Sign23.lit shine glow
  rw [Bool.not_not,decide_eq_true land]
  exact congrArg (fun m => (m w.k true .age).any Stamp.adj) (center r on d).2.2.2

/-- So a landing place hears its lane exactly when the sending end is safe. -/
theorem hears (short : w.n < 3*j.s.Q) (act : w.active = true) (v : Bool)
    (ok : ∀ u ∈ Set.Icc lo hi, safe j.s (some (ageAt j (w.site (j.s.Q-1)) u)) = v)
    (land : w.seam ≤ i) (on : i < w.n) {t : Time} (low : reach j lo i ≤ t) (high : t ≤ hi) :
    Deck23.heard (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j (w.site i) t)) (!w.k) = v := by
  have e := r.form.shape
  rw [ite_eq_left act] at e
  exact (heard_eq r land on ⟨le_self_add.trans low,high⟩).trans
    (lane_safe r short act v ok (by omega) on low high)

/-- And with no sender it hears nothing. -/
theorem deaf (short : w.n < 3*j.s.Q) (act : w.active = false) (on : i < w.n) {t : Time}
    (low : lo+((i+1 : ℕ) : Time)*(2*j.A.M.P.upper) ≤ t) (high : t ≤ hi) :
    Deck23.heard (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j (w.site i) t)) (!w.k) = false := by
  have e := r.form.shape
  rw [ite_eq_right (by rw [act]; decide)] at e
  exact (heard_eq r (by omega) on ⟨le_self_add.trans low,high⟩).trans (lane_dark r short act on low high)
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Road23
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Road23.hears
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Road23.deaf
