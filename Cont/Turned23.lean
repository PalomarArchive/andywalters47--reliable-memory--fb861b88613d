module

public import Cont.Turned22

/-! **`Calm` on a clean strip**: `pressure`, `rival` and `extPressure` are no longer hypotheses.

Split of the four parts of `Calm` at a read of a live row cell (see `Mine.Turned22`):

| part          | inner cause                                    | closed by                       | outer cause            |
| `rival`       | none (a row cell is not a germ)                | `Clean.calm_at`                 | none                   |
| `pressure`    | the row neighbour wishes a member              | `Mute` (`Clean.mute_step`)      | `Shore.offer`          |
| `extPressure` | the row neighbour wishes an extension          | `Mute` (`Clean.mute_step`)      | `Shore.ext`            |
| `expired`     | an arm cell 100 U changes in its last ages     | NOT closed: hypothesis `Spry`   | none (centre only)     |

* `Mute`: a live row cell has no wish toward a side inside the row. Start condition `quiet` (dates 0..s+5H); kept by every
  call (`wish_arm`, `wish_member`; a member is paired on an inner side by `Clean.inner_side`).
* `Shore`: the outside conditions, on reads of the cells at pitch 0 (side false) and pitch Q-1 (side true) only.
  `Shore.rim` gives the `Rim` of `Mine.Turned20`.
* `Spry`: no arm cell of the row is expired. This is a statement on cells INSIDE the row and it is not proved here: the
  residence count of an arm cell rises with every change in its last 12000 Q ages, and the record of the row (`Turn`) has no
  rate for the march of the arm, so the number of those changes is not bounded by `Row` or `Low`. Members never expire.
  `Clean.spry` (`Mine.Turned25`) reduces it to the count at date 0 and a rate for the last ages.
* `Clean.live_side`: in a full row a read shows the row neighbour on an inner side (from `sees_live`, no sibling test).
* `Clean.calm_at`: the three parts at one date, from a full row and `Mute` at that date.
* `Clean.next_full`: the row is full at date M+1, from `Row`, `Sight`, `Hush` at horizon M only (as `Row.die`, with the
  neighbours siblings over the last two dwells). This breaks the circle: `Hush` at horizon M+1 needs `Calm` at date M+1,
  which needs the row full at M+1.
* `Clean.row_calm`: `Row`, `Low`, `Hush`, `Cold`, `Still`, `Mute` at every horizon. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N M n m i : ℕ} {D dir : Bool}

/-- The wish of position i toward dir at date n is latent. -/
def tMute (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (i n : ℕ) (dir : Bool) : Prop :=
  (j.cell (j.A.h (pt j z (spot j D i)) (date a n))).2.repair.wish dir = .latent

/-- No live cell of the row has a wish toward a side inside the row. -/
def Mute (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop :=
  ∀ i n dir, i < j.s.Q → n ≤ N → liveAt j z (spot j D i) (date a n) → SteadyBirth.inner j (spot j D i) dir →
    tMute j z a D i n dir

/-- No arm cell of the row which was live at all dates so far is expired (inside the row; not proved here, see
`Clean.spry` in `Mine.Turned25` for what it follows from). -/
def Spry (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop :=
  ∀ i n, tArm j z a N D i n → (∀ q, q ≤ n → liveAt j z (spot j D i) (date a q)) →
    ¬(j.readControl (pt j z (spot j D i)) (date a n)).center.2.expired

/-- **The outside conditions of a row.** Each field speaks of a read of an end cell of the row (pitch 0 with side false,
pitch Q-1 with side true) and of what that read shows on the side beyond the end (the cell at pitch -1 or Q). -/
structure Shore (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop where
  /-- No running pin which points into the row stands on the sibling beyond an end member. -/
  pin : ∀ (k : ℤ) (dir : Bool) (n : ℕ), 0 ≤ k → k < j.s.Q → ¬SteadyBirth.inner j k dir → n ≤ N → claim j z k (date a n) →
    ¬receives (cells (j.readControl (pt j z k) (date a n))) dir
  /-- No member beyond an end offers membership to an end cell which is not a member (an end arm cell). -/
  offer : ∀ (k : ℤ) (dir : Bool) (n : ℕ), 0 ≤ k → k < j.s.Q → ¬SteadyBirth.inner j k dir → n ≤ N → liveAt j z k (date a n) →
    (j.readControl (pt j z k) (date a n)).center.2.kind ≠ .member →
    ¬Seventeen.offer (read (j.readControl (pt j z k) (date a n))) dir
  /-- No cell beyond an end has a due request to extend its own arm or channel onto the site of an end cell, which was in the row at all
  dates before. -/
  ext : ∀ (k : ℤ) (dir : Bool) (n : ℕ), 0 ≤ k → k < j.s.Q → ¬SteadyBirth.inner j k dir → n ≤ N → (∀ m ≤ n, mixedAt j z D k (date a m)) →
    ∀ g, ¬dueExt (j.readControl (pt j z k) (date a n)) dir g

/-- The end condition for pins of `Mine.Turned20`. -/
theorem Shore.rim (Sh : Shore j z a N D) : Rim j z a N := by
  have Q2 := two_le j
  exact ⟨fun n nN c => Sh.pin 0 false n le_rfl (by omega) (by simp [SteadyBirth.inner]) nN c,
    fun n nN c => Sh.pin ((j.s.Q:ℤ)-1) true n (by omega) (by omega) (by simp [SteadyBirth.inner]) nN c⟩

namespace Clean

/-- **In a full row a read shows the row neighbour** on a side inside the row. -/
theorem live_side (C : Clean j z a N) (iQ : i < j.s.Q) (nN : n ≤ N) (inn : SteadyBirth.inner j (spot j D i) dir)
    (full : ∀ k, k < j.s.Q → mixedAt j z D (spot j D k) (date a n)) :
    ∃ i', i' < j.s.Q ∧ SteadyBirth.inner j (spot j D i') (!dir) ∧
      ((j.readControl (pt j z (spot j D i)) (date a n)).side dir).2 =
        (j.cell (j.A.h (pt j z (spot j D i')) (date a n))).2 := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  have m0 : 0 ≤ mate (spot j D i) dir ∧ mate (spot j D i) dir < j.s.Q := by
    cases dir <;> simp only [SteadyBirth.inner,mate,Bool.false_eq_true,ite_false,ite_true] at inn ⊢ <;> omega
  obtain ⟨i',iQ',e⟩ := spot_onto (j := j) m0.1 m0.2 D
  have lx : liveAt j z (spot j D i) (date a n) := (full i iQ).elim (fun x => x.live) (fun x => x.live)
  have ly : liveAt j z (spot j D i') (date a n) := (full i' iQ').elim (fun x => x.live) (fun x => x.live)
  have ly' : (j.A.F (j.A.h (Gap15.near j.A (pt j z (spot j D i)) dir) (date a n))).kind.live := by
    rw [near_mate,← e]
    exact ly
  obtain ⟨_,sd⟩ := sees_live lx ly' (C.no_shadow (by omega) (by omega) nN)
  refine ⟨i',iQ',?_,sd.trans (congrArg (fun y => j.data y (date a n))
    ((near_mate j z _ dir).trans (congrArg (pt j z) e.symm)))⟩
  rw [e]
  cases dir <;>
    simp only [SteadyBirth.inner,mate,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at inn ⊢ <;>
    omega

/-- **No member offer, no rival and no due extension at a read of a row cell**, in a full row without inner wishes. -/
theorem calm_at (C : Clean j z a N) (Sh : Shore j z a N D) (iQ : i < j.s.Q) (nN : n ≤ N)
    (hist : ∀ k, k < j.s.Q → ∀ m ≤ n, mixedAt j z D (spot j D k) (date a m))
    (mute : ∀ k dir, k < j.s.Q → SteadyBirth.inner j (spot j D k) dir → tMute j z a D k n dir) :
    ¬beset (j.readControl (pt j z (spot j D i)) (date a n)) ∧
      ¬rival (j.readControl (pt j z (spot j D i)) (date a n)) ∧
      ¬extPressure (j.readControl (pt j z (spot j D i)) (date a n)) := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  have full : ∀ k, k < j.s.Q → mixedAt j z D (spot j D k) (date a n) := fun k kQ => hist k kQ n le_rfl
  have lx : liveAt j z (spot j D i) (date a n) := (full i iQ).elim (fun x => x.live) (fun x => x.live)
  have quiet : ∀ dir, SteadyBirth.inner j (spot j D i) dir →
      ((j.readControl (pt j z (spot j D i)) (date a n)).side dir).2.repair.wish (!dir) = .latent := fun dir inn => by
    obtain ⟨i',iQ',inn',sd⟩ := C.live_side iQ nN inn full
    rw [sd]
    exact mute i' (!dir) iQ' inn'
  refine ⟨fun pr => ?_,fun rv => ?_,fun ep => ?_⟩
  · obtain ⟨nm,dir,of⟩ := pr
    by_cases inn : SteadyBirth.inner j (spot j D i) dir
    · exact Kind.noConfusion ((quiet dir inn).symm.trans of.2.1)
    · exact Sh.offer _ dir n k0 kQ inn nN lx nm of
  · obtain ⟨dir,h⟩ := rv
    have g : (cellAt j z a D i n).kind = .germ := h.1.1
    rcases full i iQ with x|x
    · exact Kind.noConfusion (g.symm.trans x.1)
    · exact Kind.noConfusion (g.symm.trans x.1)
  · obtain ⟨_,dir,g,due⟩ := ep
    by_cases inn : SteadyBirth.inner j (spot j D i) dir
    · have h := (quiet dir inn).symm.trans due.1.2.2.2.1
      cases g <;> simp [Fourteen.ext] at h
    · exact Sh.ext _ dir n k0 kQ inn nN (hist i iQ) g due

/-- **One date keeps a position of the row without a wish toward an inner side.** -/
theorem mute_step (C : Clean j z a N) (late : highN j.s ≤ n) (nN : n+1 ≤ N)
    (lx : tArm j z a N D i n ∨ tMem j z a N D i n) (ly : liveAt j z (spot j D i) (date a (n+1)))
    (full : ∀ k q, k < j.s.Q → q ≤ n → n < q+highN j.s → tArm j z a N D k q ∨ tMem j z a N D k q)
    (sib : ∀ k q, k+1 < j.s.Q → q ≤ n → n < q+highN j.s → tSib j z a D k q)
    (inn : SteadyBirth.inner j (spot j D i) dir) (old : tMute j z a D i n dir) : tMute j z a D i (n+1) dir := by
  have iQ : i < j.s.Q := lx.elim (fun x => x.1) (fun x => x.1)
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  by_cases ch : j.A.h (pt j z (spot j D i)) (date a (n+1)) = j.A.h (pt j z (spot j D i)) (date a n)
  · unfold tMute at old ⊢
    rw [ch]
    exact old
  obtain ⟨u,r,_⟩ := C.watched.follows k0 kQ nN ch ly
  obtain ⟨q,qn,nq,st⟩ := read_date r late
  have f : Follows (j.readControl (pt j z (spot j D i)) u) (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  rw [read_same st] at f
  have lv : (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2.kind.live := ly
  refine mute_call f lv dir ?_
  rcases full i q iQ qn nq with x|x
  · have g : (j.readControl (pt j z (spot j D i)) (date a q)).center.2.kind = .growth D := x.2.2.1
    exact wish_arm C.fund g x.2.2.2.2 dir
  · have m : (j.readControl (pt j z (spot j D i)) (date a q)).center.2.kind = .member := x.2.2.1
    obtain ⟨_,_,_,pr,_⟩ := C.inner_side (D := D) (dir := dir) iQ (by omega) inn (fun k kQ => sib k q kQ qn nq)
    refine wish_member m pr fun e => ?_
    have ad : (j.readControl (pt j z (spot j D i)) (date a q)).center.2.core.val.addr.val = spot j D i := x.2.2.2
    have e' : spot j D i = endAddr j.s dir := ad.symm.trans e
    cases dir <;> simp only [endAddr,SteadyBirth.inner,Bool.false_eq_true,ite_false,ite_true] at inn e' <;> omega

/-- **The row is full at the next date.** From the record up to date M only: a lost cell would have been seen beside a
neighbour which was not its sibling, or waiting at the last age, and it cannot have waited for five dwells. -/
theorem next_full (C : Clean j z a (M+1)) (R : Row j z a M D) (V : Sight j z a M D) (Qt : Hush j z a M D)
    (iQ : i < j.s.Q) (late : 12*highN j.s ≤ M)
    (full : ∀ k, k < j.s.Q → ∀ q ≤ M, tArm j z a M D k q ∨ tMem j z a M D k q)
    (sib : ∀ k q, k+1 < j.s.Q → q ≤ M → M ≤ q+7*highN j.s → tSib j z a D k q) :
    mixedAt j z D (spot j D i) (date a (M+1)) := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  by_contra lost
  have S := C.rowsites _ k0 kQ
  have lv (q : ℕ) (qn : q ≤ M) : liveAt j z (spot j D i) (date a q) :=
    (full i iQ q qn).elim (fun x => x.2.2.live) (fun x => x.2.2.live)
  have gone : ¬aliveAt j (pt j z (spot j D i)) (date a (M+1)) := fun al => by
    have mx : mixedAt j z D (spot j D i) (date a M) :=
      (full i iQ M le_rfl).elim (fun x => .inl x.2.2) (fun x => .inr x.2.2)
    exact lost (C.watched.mixed_step le_rfl k0 kQ mx al).1
  have off : ∀ u, j.A.h (pt j z (spot j D i)) u = j.A.h (pt j z (spot j D i)) (date a M) →
      ¬Gap15.terminal (Control.actor (j.readControl (pt j z (spot j D i)) u).center) := by
    intro u e t
    have t' : Gap15.terminal (j.cell (j.A.h (pt j z (spot j D i)) u)).2.repair.toActor := t
    rw [e] at t'
    rcases t'.2 with dm|⟨g,_⟩
    · exact Bool.noConfusion ((Qt.plain i M iQ le_rfl).symm.trans dm)
    · rcases full i iQ M le_rfl with x|x
      · exact Kind.noConfusion ((show (cellAt j z a D i M).kind = .germ from g).symm.trans x.2.2.1)
      · exact Kind.noConfusion ((show (cellAt j z a D i M).kind = .germ from g).symm.trans x.2.2.1)
  have lp := low_pos j.s
  have rt := ratio j.s
  have ask : ∀ q, M ≤ q+7*highN j.s → q+2*highN j.s ≤ M → ∃ r, q ≤ r ∧ r ≤ q+2*highN j.s ∧
      i+1 < j.s.Q ∧ tArm j z a M D i r ∧ tAge j z a D i r+1 = j.s.U ∧ tArm j z a M D (i+1) r ∧ tAge j z a D (i+1) r+1 ≠ j.s.U := by
    intro q Mq qM
    obtain ⟨u,qu,uq,ch⟩ := S.fate le_rfl (m := M-12*highN j.s) (q := q) (fun r _ y => lv r y) gone off
      (by omega) (by omega) (by omega)
    obtain ⟨r,qr,rq,_,st⟩ := grid_of (j := j) qu uq
    rw [read_same st] at ch
    rcases R.lone V Qt iQ (by omega) (fun k kq => full k kq r (by omega)) ch with ⟨kq,ns⟩|⟨k,rfl,ns⟩|wt
    · exact (ns (sib i r kq (by omega) (by omega))).elim
    · exact (ns (sib k r iQ (by omega) (by omega))).elim
    · exact ⟨r,qr,rq,wt⟩
  obtain ⟨r,r1,r2,iq,x,_,y,ne⟩ := ask (M-2*highN j.s) (by omega) (by omega)
  obtain ⟨r',r3,r4,_,x',top,_,_⟩ := ask (M-7*highN j.s) (by omega) (by omega)
  have T := turn R V Qt
  have pr := Qt.wave.prompt R.watched iq (n := r') (by omega) (by omega) (fun k kQ q qr => full k kQ q (by omega))
    (fun q _ qr => (T.since (full (i+1) iq) (by omega : q ≤ r) (by omega) y).1) (fun q qr rq => ?_) x'
  · have := (T.since (full (i+1) iq) (by omega : r'+3*highN j.s ≤ r) (by omega) y).2
    have := T.cap (i+1) r y
    exact ne (by omega)
  · have xq := (T.since (full i iQ) (by omega : q ≤ r) (by omega) x).1
    have := (T.since (full i iQ) qr (by omega) xq).2
    have := T.cap i q xq
    exact .inr ⟨xq,by omega⟩

end Clean

/-- **`Row`, `Low`, `Hush` (with `Calm`), `Cold`, `Still` and `Mute` on a clean strip.** No hypothesis `Calm`: no wish toward
an inner side on the first stretch (`quiet`), the outside conditions `Shore`, and `Spry` for the arm cells. -/
theorem Clean.row_calm (C : Clean j z a N) (O : Order j z a N D) (Sh : Shore j z a N D) (Sp : Spry j z a N D)
    {s e : ℕ} (sH : 7*highN j.s ≤ s)
    (fill : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a N D i m)
    (link : ∀ i, i+1 < j.s.Q → ∀ m, s ≤ m → m ≤ s+15*highN j.s →
      tAge j z a D (i+1) m ≤ tAge j z a D i m ∧ tAge j z a D i m ≤ tAge j z a D (i+1) m+1)
    (wave0 : Wave j z a (s+15*highN j.s) D) (eS : e ≤ s+15*highN j.s)
    (hue : ∀ i, i+1 < j.s.Q → tone (cellAt j z a D i e) = tone (cellAt j z a D (i+1) e))
    (bits : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → (cellAt j z a D i m).doomed = false)
    (pins : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → (cellAt j z a D i m).frozen.val = 0)
    (deep : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → ∀ dir, min healSpan (room j.s.Q D dir i) ≤ tDep j z a D i m dir)
    (quiet : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → ∀ dir, SteadyBirth.inner j (spot j D i) dir → tMute j z a D i m dir)
    (wide : 160000000000000000 ≤ j.s.Q)
    (span : ∀ q, q ≤ N → (∀ i, i < j.s.Q → tMem j z a N D i q) → N ≤ q+2000000000000*highN j.s) :
    ∀ M, M ≤ N → Row j z a M D ∧ Low j z a M D ∧ Hush j z a M D ∧ Cold j z a M D ∧ Still j z a M D ∧
      Mute j z a M D := by
  have B := Sh.rim
  have Q2 := two_le j
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have U4 : j.s.U = j.s.stop+4*j.s.Q := rfl
  have far := process_far C.fund
  have sN : s+15*highN j.s ≤ N := (fill 0 (by omega) _ le_rfl).2.1
  have const : ∀ i, i < j.s.Q → ∀ n, n ≤ s+15*highN j.s → tone (cellAt j z a D i n) = tone (cellAt j z a D i 0) := by
    intro i iQ n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro h
      obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
      exact (C.watched.tone_step k0 kQ (by omega) (fill i iQ n (by omega)).2.2.live (fill i iQ (n+1) h).2.2).trans
        (ih (by omega))
  have early : ∀ i n, i+1 < j.s.Q → n ≤ s+15*highN j.s →
      tone (cellAt j z a D i n) = tone (cellAt j z a D (i+1) n) := fun i n iQ h =>
    (const i (by omega) n h).trans ((const i (by omega) e eS).symm.trans ((hue i iQ).trans
      ((const (i+1) iQ e eS).trans (const (i+1) iQ n h).symm)))
  have none : ∀ M, M ≤ s+15*highN j.s → Low j z a M D := fun M h i n x =>
    (Row.one (fill i x.1 n (by have := x.2.1; omega)) ⟨x.1,by have := x.2.1; omega,x.2.2⟩).elim
  have cold0 : ∀ M, M ≤ s+15*highN j.s → Cold j z a M D := fun M h i n x => pins i x.1 n (by have := x.2.1; omega)
  have still0 : ∀ M, M ≤ s+15*highN j.s → Still j z a M D := fun M h i n iQ nM _ =>
    ⟨pins i iQ n (by omega),deep i iQ n (by omega)⟩
  have calm0 : Calm j z a (s+15*highN j.s) D := by
    intro i n iQ h _
    obtain ⟨c1,c2,c3⟩ := C.calm_at Sh iQ (h.trans sN) (fun k kQ m mn => .inl (fill k kQ m (mn.trans h)).2.2)
      (fun k dir kQ inn => quiet k kQ n h dir inn)
    exact ⟨c1,c2,c3,Sp i n (fill i iQ n h) fun q qn => (fill i iQ q (by omega)).2.2.live⟩
  have mute0 : ∀ M, M ≤ s+15*highN j.s → Mute j z a M D := fun M h i n dir iQ nM _ inn =>
    quiet i iQ n (by omega) dir inn
  intro M
  induction M with
  | zero =>
    intro MN
    exact ⟨⟨(C.first MN).watched,fun i n iQ nM _ _ => .of_tone (early i n iQ (by omega)),fun i n iQ nM => O i n iQ (nM.trans MN)⟩,
      none 0 (by omega),⟨fun i n iQ nM lv => calm0 i n iQ (by omega) lv,fun i n iQ nM => bits i iQ n (by omega),wave0.first (by omega)⟩,
      cold0 0 (by omega),still0 0 (by omega),mute0 0 (by omega)⟩
  | succ M ih =>
    intro MN
    have MN' : M ≤ N := by omega
    obtain ⟨R,L,Qt,Cd,St,Mu⟩ := ih MN'
    rcases Nat.lt_or_ge M (s+15*highN j.s) with b|b
    · exact ⟨⟨(C.first MN).watched,fun i n iQ nM _ _ => .of_tone (early i n iQ (by omega)),
        fun i n iQ nM => O i n iQ (nM.trans MN)⟩,none (M+1) (by omega),⟨fun i n iQ nM lv => calm0 i n iQ (by omega) lv,
        fun i n iQ nM => bits i iQ n (by omega),wave0.first (by omega)⟩,cold0 (M+1) (by omega),still0 (M+1) (by omega),mute0 (M+1) (by omega)⟩
    have fillM : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a M D i m := fun i iQ m h =>
      ⟨iQ,by omega,(fill i iQ m h).2.2⟩
    have F := ((C.first MN').layered R Cd Qt L sH fillM link M le_rfl).1
    have lv : ∀ i, i < j.s.Q → liveAt j z (spot j D i) (date a M) := fun i iQ =>
      (F i iQ).elim (fun x => x.2.2.live) (fun x => x.2.2.live)
    have bound : ∀ i, tMem j z a M D i M → tAge j z a D i M ≤ j.s.Q+16000000000 := fun i w =>
      (C.first MN').aged R Cd Qt L sH fillM link
        (fun q qM all => by
          have := span q (by omega) fun i iQ => ⟨iQ,by omega,(all i iQ).2.2⟩
          omega) le_rfl w
    have fullM : ∀ k q, k < j.s.Q → q ≤ M → tArm j z a M D k q ∨ tMem j z a M D k q := fun k q kQ qM =>
      ((C.first MN').layered R Cd Qt L sH fillM link q qM).1 k kQ
    have sibs2 : ∀ k q, k+1 < j.s.Q → q ≤ M → M ≤ q+7*highN j.s → tSib j z a D k q := fun k q kQ qM Mq =>
      (C.first MN').linked R Cd Qt L sH fillM link (by omega) qM kQ
    have sibs : ∀ k q, k+1 < j.s.Q → q ≤ M → M < q+highN j.s → tSib j z a D k q := fun k q kQ qM Mq =>
      sibs2 k q kQ qM (by omega)
    have up : ∀ k q, (tArm j z a M D k q ∨ tMem j z a M D k q) →
        (tArm j z a (M+1) D k q ∨ tMem j z a (M+1) D k q) := fun k q h =>
      h.elim (fun x => .inl ⟨x.1,by have := x.2.1; omega,x.2.2⟩) (fun x => .inr ⟨x.1,by have := x.2.1; omega,x.2.2⟩)
    have St1 : Still j z a (M+1) D := by
      intro i n iQ nM ln
      rcases Nat.lt_or_ge n (M+1) with h|h
      · exact St i n iQ (by omega) ln
      obtain rfl : n = M+1 := by omega
      exact (C.first MN).still_step (B.first MN) (by omega) le_rfl (up _ _ (F i iQ)) ln
        (fun k q kQ qM _ => up _ _ (fullM k q kQ qM)) sibs
        (fun k q kQ qM _ => St k q kQ qM ((fullM k q kQ qM).elim (fun x => x.2.2.live) (fun x => x.2.2.live)))
    have Cd1 : Cold j z a (M+1) D := fun i n x => (St1 i n x.1 x.2.1 x.2.2.live).1
    have R1 : Row j z a (M+1) D := by
      refine ⟨(C.first MN).watched,fun i n iQ nM lx ly => ?_,fun i n iQ nM => O i n iQ (nM.trans MN)⟩
      rcases Nat.lt_or_ge n (M+1) with h|h
      · exact R.hue i n iQ (by omega) lx ly
      obtain rfl : n = M+1 := by omega
      obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) (show i < j.s.Q by omega)
      obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iQ
      exact (R.hue i M iQ le_rfl (lv i (by omega)) (lv (i+1) iQ)).step (C.watched.hold_step k0 kQ MN (lv i (by omega)) lx)
        (C.watched.hold_step l0 lQ MN (lv (i+1) iQ) ly)
    have Mu1 : Mute j z a (M+1) D := by
      intro i n dir iQ nM ln inn
      rcases Nat.lt_or_ge n (M+1) with h|h
      · exact Mu i n dir iQ (by omega) ln inn
      obtain rfl : n = M+1 := by omega
      exact (C.first MN).mute_step (by omega) le_rfl (up _ _ (F i iQ)) ln
        (fun k q kQ qM _ => up _ _ (fullM k q kQ qM)) sibs inn (Mu i M dir iQ le_rfl (lv i iQ) inn)
    have F1 : ∀ k, k < j.s.Q → mixedAt j z D (spot j D k) (date a (M+1)) := fun k kQ =>
      (C.first MN).next_full R ((C.first MN').sight Cd) Qt kQ (by omega) (fun k kQ q qM => fullM k q kQ qM) sibs2
    have Wv1 : Wave j z a (M+1) D := by
      have F' : Rowful j z a M (2*highN j.s) D := ⟨fun i n iQ nM => (C.first MN').sight_clear D i n iQ nM,
        fun i n iQ nM _ => fullM i n iQ nM,
        fun i n iQ nM _ => (((C.first MN').layered R Cd Qt L sH fillM link n nM).2 (by omega) i iQ).1,
        fun i n iQ nM lx ly => (R.hue i n iQ nM lx ly).1⟩
      exact F'.step Qt.wave (C.first MN).watched le_rfl (by omega)
    have calm1 : Calm j z a (M+1) D := by
      intro i n iQ nM ln
      rcases Nat.lt_or_ge n (M+1) with h|h
      · exact Qt.calm i n iQ (by omega) ln
      obtain rfl : n = M+1 := by omega
      have hist : ∀ k, k < j.s.Q → ∀ m ≤ M+1, mixedAt j z D (spot j D k) (date a m) := fun k kQ m mM => by
        rcases Nat.lt_or_ge m (M+1) with h|h
        · exact (fullM k m kQ (by omega)).elim (fun x => .inl x.2.2) (fun x => .inr x.2.2)
        · obtain rfl : m = M+1 := by omega
          exact F1 k kQ
      obtain ⟨c1,c2,c3⟩ := C.calm_at Sh iQ MN hist (fun k dir kQ inn =>
        Mu1 k (M+1) dir kQ le_rfl ((F1 k kQ).elim (fun x => x.live) (fun x => x.live)) inn)
      refine ⟨c1,c2,c3,?_⟩
      rcases F1 i iQ with x|x
      · refine Sp i (M+1) ⟨iQ,MN,x⟩ fun q qn => ?_
        rcases Nat.lt_or_ge q (M+1) with h|h
        · exact (fullM i q iQ (by omega)).elim (fun y => y.2.2.live) (fun y => y.2.2.live)
        · obtain rfl : q = M+1 := by omega
          exact ln
      · exact member_unexpired x
    refine ⟨R1,fun i n x => ?_,⟨calm1,fun i n iQ nM => ?_,Wv1⟩,Cd1,St1,Mu1⟩
    · rcases Nat.lt_or_ge n (M+1) with h|h
      · exact L i n ⟨x.1,by omega,x.2.2⟩
      have nM := x.2.1
      obtain rfl : n = M+1 := by omega
      rcases F i x.1 with w|w
      · have z0 : tAge j z a D i (M+1) = 0 := (R1.wait (by omega) le_rfl ⟨w.1,by omega,w.2.2⟩ x).2.1
        show _ ≤ j.s.U
        rw [z0,U4]
        omega
      · have bd := bound i w
        have lowM : tAge j z a D i M+3 ≤ j.s.U := by
          rw [U4]
          omega
        have w1 : tAge j z a D i (M+1) ≤ tAge j z a D i M+1 := by
          have := R1.walk ((C.first MN).sight Cd1) (by omega) le_rfl ⟨w.1,by omega,w.2.2⟩ x lowM
          omega
        show _ ≤ j.s.U
        rw [U4]
        omega
    · rcases Nat.lt_or_ge n (M+1) with h|h
      · exact Qt.plain i n iQ (by omega)
      obtain rfl : n = M+1 := by omega
      obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
      refine R1.plain_any ((C.first MN).rowsites _ k0 kQ) (by omega) le_rfl
        ((F i iQ).elim (fun x => .inl ⟨x.1,by omega,x.2.2⟩) (fun x => .inr ⟨x.1,by omega,x.2.2⟩)) (fun x => ?_)
        fun k q kQ qM _ => Qt.plain k q kQ qM
      have := bound i ⟨x.1,le_rfl,x.2.2⟩
      omega

end
end Gacs.Paper.SteadyBirth
