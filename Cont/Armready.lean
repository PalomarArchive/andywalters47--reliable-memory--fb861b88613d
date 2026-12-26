module

public import Cont.Growbit

/-! **A full arm gets ready to convert.** On a strip where a full arm toward D stands over the row of z: from date 2 H on no cell carries a
pin or a wish, from 269 H on neighbours are siblings, from 271 H on no cell is dying, and from 357 H on the watch depths are full. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s}

/-- **One call raises the watch depth** beside a sibling which is not on its last count. -/
theorem depth_gain (f : Follows i d) (lv : d.kind.live) (dir : Bool) (c r : ℕ) (cs : c+1 ≤ healSpan)
    (en : endCell dir (read i).center.toHead → r ≤ 1)
    (inn : ¬endCell dir (read i).center.toHead →
      paired (cells i) dir ∧ min c (r-1) ≤ ((i.side dir).2.depth dir).val ∧ ¬lastCount (i.side dir).2) :
    min (c+1) r ≤ (d.repair.depth dir).val := by
  obtain ⟨x,rfl⟩ := f.on lv.1
  rw [put_repair]
  change _ ≤ (depthStep i dir).val
  unfold depthStep
  by_cases e : endCell dir (read i).center.toHead
  · have := en e
    rw [ite_eq_right (fun o : observesRear (read i) dir => o.2 e)]
    change _ ≤ min healSpan (max 1 1)
    omega
  · obtain ⟨pr,dp,nl⟩ := inn e
    rw [ite_eq_left (show observesRear (read i) dir from ⟨pr,e⟩),ite_eq_right nl]
    have dp' : min c (r-1) ≤ (((read i).side dir).depth dir).val := dp
    change _ ≤ min healSpan (max 1 (((read i).side dir).depth dir).val.succ)
    omega

/-- An uncharged call leaves no announced death. -/
theorem fit_call (f : Follows i d) (l : i.center.2.kind.live) (lv : d.kind.live) (h : ¬charged i) : d.death.dying = false := by
  have k := (f.survivor l lv).1
  rw [timer_free h] at k
  rw [← Option.some.inj k]
  rfl

end call

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n m i : ℕ} {D dir : Bool}

namespace Clean
variable (C : Clean j z a N) (F : fullArm j z a N D)
include C F

/-- **What every call writes from date m on, every cell has from date m+2H on.** -/
theorem arm_gets (iQ : i < j.s.Q) {P : Control.D j.s → Prop} (mn : m+2*highN j.s ≤ n) (nN : n ≤ N)
    (call : ∀ q, m ≤ q → q ≤ N → ∀ e, Follows (j.readControl (pt j z (spot j D i)) (date a q)) e → e.kind.live → P e) :
    P (j.cell (j.A.h (pt j z (spot j D i)) (date a n))).2 := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  by_contra bad
  have key : ∀ q, n ≤ q+highN j.s → q ≤ n → j.A.h (pt j z (spot j D i)) (date a q) = j.A.h (pt j z (spot j D i)) (date a n) := by
    intro q
    induction hr : n-q generalizing q with
    | zero => intro _ h; rw [show q = n by omega]
    | succ r ih =>
      intro h1 h2
      have nx := ih (q+1) (by omega) (by omega) (by omega)
      by_contra ne
      obtain ⟨u,r,_⟩ := C.watched.follows k0 kQ (by omega) (fun e => ne (e.symm.trans nx)) (F i iQ (q+1) (by omega)).live
      obtain ⟨w,w1,w2,st⟩ := read_date r (by omega)
      have f : Follows (j.readControl (pt j z (spot j D i)) u) (j.cell (j.A.h (pt j z (spot j D i)) (date a (q+1)))).2 :=
        j.physical (atTime j.A.h u) _ _ r.called
      rw [read_same st,nx] at f
      exact bad (call w (by omega) (by omega) _ f (F i iQ n nN).live)
  exact C.watched.moves k0 kQ (by omega) nN (fun q h1 h2 => (F i iQ q (by omega)).live)
    fun q h1 h2 => (key q h1 h2).trans (key _ (by omega) (by omega)).symm

/-- **No pins from 2 H on.** -/
theorem arm_pins (iQ : i < j.s.Q) (late : 2*highN j.s ≤ n) (nN : n ≤ N) : (cellAt j z a D i n).frozen.val = 0 := by
  refine C.arm_gets F (m := 0) (P := fun e => e.repair.frozen.val = 0) iQ (by omega) nN fun q _ qN e f lv => ?_
  have g : (j.readControl (pt j z (spot j D i)) (date a q)).center.2.kind = .growth D := (F i iQ q qN).1
  exact blank_call f (by simp [g,Kind.live]) (by simp [g]) lv

/-- **No wishes from 2 H on.** -/
theorem arm_mute (iQ : i < j.s.Q) (late : 2*highN j.s ≤ n) (nN : n ≤ N) (dir : Bool) : tMute j z a D i n dir := by
  refine C.arm_gets F (m := 0) (P := fun e => e.repair.wish dir = .latent) iQ (by omega) nN fun q _ qN e f lv => ?_
  have g : (j.readControl (pt j z (spot j D i)) (date a q)).center.2.kind = .growth D := (F i iQ q qN).1
  exact mute_call f lv dir (wish_arm C.fund g (F i iQ q qN).2.2 dir)

/-- **Neighbours are siblings from 269 H on.** -/
theorem arm_sib (iQ : i+1 < j.s.Q) (late : 269*highN j.s ≤ n) (nN : n ≤ N) : tSib j z a D i n := by
  obtain ⟨h1,h2⟩ := C.arm_linked F iQ late nN
  exact (C.arm_row F (by omega)).arms iQ (F.at' (by omega) nN) (F.at' iQ nN) h1 h2

/-- **No read is charged from 269 H on**, when no cell comes to the last age. -/
theorem arm_free (Sh : Shore j z a N D) (Sp : Spry j z a N D)
    (Top : ∀ i, i < j.s.Q → ∀ n, n ≤ N → tAge j z a D i n+1 < j.s.U) (iQ : i < j.s.Q) (late : 269*highN j.s ≤ n) (nN : n ≤ N) :
    ¬charged (j.readControl (pt j z (spot j D i)) (date a n)) := by
  have x := F.at' iQ nN
  have g : (j.readControl (pt j z (spot j D i)) (date a n)).center.2.kind = .growth D := x.2.2.1
  obtain ⟨c1,_,c3⟩ := C.calm_at Sh iQ nN (fun k kQ m mn => .inl (F k kQ m (mn.trans nN))) fun k dir kQ _ => C.arm_mute F kQ (by omega) nN dir
  refine arm_quiet g (fun pr => (pressure_cases pr).elim c1 fun h => ?_) (fun dir => ?_) c3 (Sp i n x fun q qn => (F i iQ q (by omega)).live)
  · rcases h with h|h
    · have e : tAge j z a D i n = j.s.U-1 := h.1
      have := Top i iQ n nN
      omega
    have low : tAge j z a D i n ≤ stopAt j.s-expandAges*j.s.Q := h.2
    have high : stopAt j.s < tAge j z a D i n := x.2.2.2.2
    omega
  by_cases inn : SteadyBirth.inner j (spot j D i) dir
  · obtain ⟨i',iQ',_,pr,sd,_⟩ := C.inner_side iQ nN inn fun k kQ => C.arm_sib F kQ late nN
    refine .inl ⟨pr,fun c => ?_⟩
    rw [sd] at c
    have h1 : stopAt j.s < (cellAt j z a D i' n).age.val := (F i' iQ' n nN).2.2
    have h2 : (cellAt j z a D i' n).age.val = 0 := c.1
    omega
  · exact .inr (.inr (.inr (.inl ⟨⟨D,g⟩,x.2.2.2.2,(row_end (.inl x)).mpr inn⟩)))

/-- **No cell is dying from 271 H on.** -/
theorem arm_fit (Sh : Shore j z a N D) (Sp : Spry j z a N D)
    (Top : ∀ i, i < j.s.Q → ∀ n, n ≤ N → tAge j z a D i n+1 < j.s.U) (iQ : i < j.s.Q) (late : 271*highN j.s ≤ n) (nN : n ≤ N) :
    (j.cell (j.A.h (pt j z (spot j D i)) (date a n))).2.death.dying = false := by
  refine C.arm_gets F (m := 269*highN j.s) (P := fun e => e.death.dying = false) iQ (by omega) nN fun q mq qN e f lv => ?_
  have g : (j.readControl (pt j z (spot j D i)) (date a q)).center.2.kind = .growth D := (F i iQ q qN).1
  exact fit_call f (by simp [g,Kind.live]) lv (C.arm_free F Sh Sp Top iQ mq qN)

/-- The watch depths rise by one every 2 H. -/
theorem arm_rise (Sh : Shore j z a N D) (Sp : Spry j z a N D)
    (Top : ∀ i, i < j.s.Q → ∀ n, n ≤ N → tAge j z a D i n+1 < j.s.U) (c : ℕ) (cs : c ≤ healSpan) :
    ∀ i, i < j.s.Q → ∀ n, 271*highN j.s+c*(2*highN j.s) ≤ n → n ≤ N → ∀ dir, min c (room j.s.Q D dir i) ≤ tDep j z a D i n dir := by
  induction c with
  | zero => intro i _ n _ _ dir; simp
  | succ c ih =>
    intro i iQ n late nN dir
    have e1 : (c+1)*(2*highN j.s) = c*(2*highN j.s)+2*highN j.s := by ring
    rw [e1] at late
    refine C.arm_gets F (m := 271*highN j.s+c*(2*highN j.s)) (P := fun e => min (c+1) (room j.s.Q D dir i) ≤ (e.repair.depth dir).val)
      iQ (by omega) nN fun q mq qN e f lv => ?_
    have x := F.at' iQ qN
    refine depth_gain f lv dir c _ cs (fun e => room_end iQ ((row_end (.inl x)).mp e)) fun ne => ?_
    have inn : SteadyBirth.inner j (spot j D i) dir := by
      by_contra no
      exact ne ((row_end (.inl x)).mpr no)
    obtain ⟨i',iQ',rm,pr,_,sd⟩ := C.inner_side iQ qN inn fun k kQ => C.arm_sib F kQ (by omega) qN
    refine ⟨pr,?_,?_⟩
    · rw [sd,show room j.s.Q D dir i-1 = room j.s.Q D dir i' by omega]
      exact ih (by omega) i' iQ' q mq qN dir
    · rw [sd]
      exact awake_spare (C.arm_fit F Sh Sp Top iQ' (by omega) qN)

/-- **The watch depths are full from 357 H on.** -/
theorem arm_deep (Sh : Shore j z a N D) (Sp : Spry j z a N D)
    (Top : ∀ i, i < j.s.Q → ∀ n, n ≤ N → tAge j z a D i n+1 < j.s.U) (iQ : i < j.s.Q) (late : 357*highN j.s ≤ n) (nN : n ≤ N) (dir : Bool) :
    min healSpan (room j.s.Q D dir i) ≤ tDep j z a D i n dir := by
  have e : healSpan = 43 := by decide
  refine C.arm_rise F Sh Sp Top healSpan le_rfl i iQ n ?_ nN dir
  rw [e]
  omega

end Clean
end
end Gacs.Paper.SteadyBirth
