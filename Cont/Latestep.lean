module

public import Cont.Latearm
public import Cont.Ordered

/-! **One date of the last ages of a row**: `Wave.step`. The row is full, its neighbours agree (`Joint`), and the last ages pass in
order up to date M; then they pass in order at date M+1.

`sees_live`: a read shows a live cell one pitch away. `open_step`: the last step of a cell with one call left is allowed. `keep`:
a late cell stays late. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N M n m q i : ℕ} {D : Bool}

/-- **A read shows a live cell one pitch away.** With no bad letter between the two pitches the side is adjacent and shows
the record of that cell. No sibling test is asked. -/
theorem sees_live {x : ℤ} {dir : Bool} {u : Time} (lx : (j.A.F (j.A.h x u)).kind.live)
    (ly : (j.A.F (j.A.h (Gap15.near j.A x dir) u)).kind.live) (clear : ¬shadow j.A x dir u) :
    ((j.data x u).core.val.color = (j.data (Gap15.near j.A x dir) u).core.val.color → (j.readControl x u).adjacent dir = true) ∧
      ((j.readControl x u).side dir).2 = j.data (Gap15.near j.A x dir) u := by
  have here := (j.ground.letters _ lx).1
  have there := j.ground.letters _ ly
  have nb : Ten.neighbor j.A.M.L j.A.M.B (atTime j.A.h u) x dir (Gap15.near j.A x dir) := by
    refine ⟨here,there.1,?_,fun y f e => clear ⟨y,f,e⟩⟩
    have k := j.A.M.width
    cases dir <;> simp [Gap15.near,Ten.shift,Ten.nearSide] <;> omega
  have port := Ten.port_of_neighbor j.A.M.L (j.ground.regular.legal u) nb
  have seen : (ports j.A.M.L (Gap15.Fields.nearby (A := j.A) x u)).side dir = j.A.h (Gap15.near j.A x dir) u := by
    simp only [ports,Gap15.Fields.nearby,Ten.neighborhood,port,atTime]
    exact ite_eq_left there
  refine ⟨fun hue => ?_,congrArg (fun c => (j.cell c).2) seen⟩
  have fit : j.A.M.L.fits (j.A.h x u) (j.A.h (Gap15.near j.A x dir) u) := p.fits_ink j.n hue
  change (ports j.A.M.L (Gap15.Fields.nearby (A := j.A) x u)).adjacent dir = true
  have both : j.A.M.L.present (j.A.h x u) ∧ seenLetter j.A.M.L (j.A.h (Gap15.near j.A x dir) u) := ⟨here,there⟩
  simp only [ports,Gap15.Fields.nearby,Ten.neighborhood,port,atTime]
  rw [ite_eq_left both]
  exact decide_eq_true ⟨rfl,fit⟩

/-- The read at a time at which the row is the row of date q. -/
theorem read_same {x : ℤ} {q : ℕ} {u : Time} (st : ∀ y, j.A.h y u = j.A.h y (date a q)) :
    j.readControl x u = j.readControl x (date a q) := by
  have key : ∀ c c' : Config ℤ j.L.S, c = c' →
      j.take (Fourteen.ports j.M.L (Ten.neighborhood j.M.L j.M.B c x)) =
        j.take (Fourteen.ports j.M.L (Ten.neighborhood j.M.L j.M.B c' x)) := fun _ _ h => by rw [h]
  exact key _ _ (funext st)

/-- An adjacent side of a read of position i is the cell of the next position. -/
theorem side_out (ad : (j.readControl (pt j z (spot j D i)) (date a q)).adjacent D = true) :
    ((j.readControl (pt j z (spot j D i)) (date a q)).side D).2 = j.data (pt j z (spot j D (i+1))) (date a q) := by
  have h := (Stage.nearby (j := j) (x := pt j z (spot j D i)) (t := date a q) (i := D) ad).2
  change _ = j.data (Gap15.near j.A (pt j z (spot j D i)) D) (date a q) at h
  rw [near_mate,spot_mate] at h
  exact h

theorem side_in (ad : (j.readControl (pt j z (spot j D (i+1))) (date a q)).adjacent (!D) = true) :
    ((j.readControl (pt j z (spot j D (i+1))) (date a q)).side (!D)).2 = j.data (pt j z (spot j D i)) (date a q) := by
  have h := (Stage.nearby (j := j) (x := pt j z (spot j D (i+1))) (t := date a q) (i := !D) ad).2
  change _ = j.data (Gap15.near j.A (pt j z (spot j D (i+1))) (!D)) (date a q) at h
  rw [near_mate,spot_back] at h
  exact h

theorem spot_away (x : armAt j z D (spot j D i) (date a q)) : away j.s D (cellAt j z a D i q).addr.val = i+1 := by
  have e : (cellAt j z a D i q).addr.val = spot j D i+sign D*j.s.Q := x.2.1
  rw [e]
  cases D <;> simp only [away,spot,sign,Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- The facts on the row up to date M: full, and neighbours agree over the last stretch. -/
structure Rowful (j : Stage p d) (z : ℤ) (a M L : ℕ) (D : Bool) : Prop where
  clear : ∀ i n, i+1 < j.s.Q → n ≤ M → ¬shadow j.A (pt j z (spot j D i)) D (date a n) ∧
    ¬shadow j.A (pt j z (spot j D (i+1))) (!D) (date a n)
  full : ∀ i n, i < j.s.Q → n ≤ M → M < n+L → tArm j z a M D i n ∨ tMem j z a M D i n
  joint : ∀ i n, i+1 < j.s.Q → n ≤ M → M < n+L → Joint j.s.U (tArm j z a M D) (tMem j z a M D) (tAge j z a D) i n
  hue : ∀ i n, i+1 < j.s.Q → n ≤ M → liveAt j z (spot j D i) (date a n) → liveAt j z (spot j D (i+1)) (date a n) →
    (cellAt j z a D i n).color = (cellAt j z a D (i+1) n).color

/-- **The last step is allowed**: the outer neighbour has come to U-2, the inner one has the last age or has converted. -/
theorem Wave.open_step (w : Wave j z a M D) (full : ∀ k, k < j.s.Q → tArm j z a M D k q ∨ tMem j z a M D k q)
    (iQ : i+1 < j.s.Q) (x : tArm j z a M D (i+1) q)
    (at2 : tAge j z a D (i+1) q+2 = j.s.U) (one : tWait j z a D (i+1) q = 1) :
    mayMarch (cells (j.readControl (pt j z (spot j D (i+1))) (date a q))) := by
  have hc : (cells (j.readControl (pt j z (spot j D (i+1))) (date a q))).center = cellAt j z a D (i+1) q := rfl
  have at2' : (cellAt j z a D (i+1) q).age.val+2 = j.s.U := at2
  have big := (stages j.s).1
  have U4 : 4 ≤ j.s.U := by unfold Level.U; omega
  have ax := spot_away x.2.2
  refine ⟨w.cool _ _ x,show (cellAt j z a D (i+1) q).age.val < j.s.U-1 by omega,fun dir ad sib => .inl ?_⟩
  rw [hc] at sib ⊢
  have lx : Twelve.legal (cellAt j z a D (i+1) q).toHead := Control.legal_actor (j.cell (j.A.h (pt j z (spot j D (i+1))) (date a q)))
  have ly : Twelve.legal ((cells (j.readControl (pt j z (spot j D (i+1))) (date a q))).side dir).toHead :=
    Control.legal_actor ((j.readControl (pt j z (spot j D (i+1))) (date a q)).side dir)
  refine wing_loose (s := j.s) (D := D) (by omega) sib (.inr x.2.2.1) lx ly (show (cellAt j z a D (i+1) q).age.val+1 < j.s.U by omega)
    (fun h => by have h : (cellAt j z a D (i+1) q).age.val = 0 := h; omega) (fun e ky aw => ?_) (fun e who aw _ => ?_)
  · subst e
    rw [ax] at aw
    have iQ2 : i+1+1 < j.s.Q := by
      have := (wing_away (s := j.s) ky ly).2
      omega
    have sd : (cells (j.readControl (pt j z (spot j dir (i+1))) (date a q))).side dir = cellAt j z a dir (i+1+1) q :=
      congrArg (fun c : Control.D j.s => c.repair.toActor.toCell) (side_out ad)
    rw [sd] at ky ⊢
    rcases full (i+1+1) iQ2 with y|y
    · have l := w.pass (i+1) q iQ2 ⟨x,.inr ⟨at2,by unfold tWait at one; omega,by unfold tWait at one; omega⟩⟩ y
      have l2 : (cellAt j z a dir (i+1+1) q).age.val+1 = j.s.U ∨ ((cellAt j z a dir (i+1+1) q).age.val+2 = j.s.U ∧ _) := l.2
      omega
    · have k : (cellAt j z a dir (i+1+1) q).kind = .member := y.2.2.1
      rw [k] at ky
      rcases ky with h|h <;> exact Kind.noConfusion h
  · subst e
    rw [ax] at aw
    have sd : (cells (j.readControl (pt j z (spot j D (i+1))) (date a q))).side (!D) = cellAt j z a D i q :=
      congrArg (fun c : Control.D j.s => c.repair.toActor.toCell) (side_in ad)
    rw [sd] at who aw ⊢
    rcases who with ky|⟨_,e⟩
    · rcases full i (by omega) with y|y
      · have t := w.turn i q iQ x at2 one y
        unfold tAge at t
        omega
      · have k : (cellAt j z a D i q).kind = .member := y.2.2.1
        rw [k] at ky
        rcases ky with h|h <;> exact Kind.noConfusion h
    · rw [e] at aw
      cases D <;> simp only [away,endAddr,Bool.false_eq_true,ite_false,ite_true] at aw <;> omega

/-- **A late cell stays late** at the next date. -/
theorem Wave.keep (w : Wave j z a M D) (W : Watched j z a N) (mN : m+1 ≤ N)
    (full : ∀ q, q ≤ m → m < q+highN j.s → ∀ k, k < j.s.Q → tArm j z a M D k q ∨ tMem j z a M D k q)
    (late : highN j.s ≤ m) (l : tLate j z a M D (i+1) m)
    (y : armAt j z D (spot j D (i+1)) (date a (m+1))) :
    lateCell (j.cell (j.A.h (pt j z (spot j D (i+1))) (date a (m+1)))).2 := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) l.1.1
  have mM := l.1.2.1
  by_cases ch : j.A.h (pt j z (spot j D (i+1))) (date a (m+1)) = j.A.h (pt j z (spot j D (i+1))) (date a m)
  · rw [ch]; exact l.2
  obtain ⟨u,r,same⟩ := W.follows k0 kQ mN ch y.live
  obtain ⟨q,qm,mq,st⟩ := read_date r late
  have f : Follows (j.readControl (pt j z (spot j D (i+1))) u) (j.cell (j.A.h (pt j z (spot j D (i+1))) (date a (m+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  rw [read_same st] at f
  have e : j.A.h (pt j z (spot j D (i+1))) (date a q) = j.A.h (pt j z (spot j D (i+1))) (date a m) := (st _).symm.trans same
  have x : tArm j z a M D (i+1) q := ⟨l.1.1,by omega,(armAt_congr e).mpr l.1.2.2⟩
  have lq : lateCell (j.cell (j.A.h (pt j z (spot j D (i+1))) (date a q))).2 := by rw [e]; exact l.2
  have out : (j.cell (j.A.h (pt j z (spot j D (i+1))) (date a (m+1)))).2.kind ≠ .member := fun h =>
    Kind.noConfusion ((show (j.cell (j.A.h (pt j z (spot j D (i+1))) (date a (m+1)))).2.kind = .growth D from y.1).symm.trans h)
  exact late_keep f x.2.2.1 y.live out lq fun at2 one => w.open_step (full q qm mq) l.1.1 x at2 one

/-- **The cell outside an arm cell** is read as the next position of the row, or it is no arm cell of this arm: past the last
position of the row no legal address is left. -/
theorem outer_read (iQ : i < j.s.Q) (here : armAt j z D (spot j D i) (date a q))
    (ad : (j.readControl (pt j z (spot j D i)) (date a q)).adjacent D = true)
    (g : ((j.readControl (pt j z (spot j D i)) (date a q)).side D).2.kind = .growth D)
    (e : ((cells (j.readControl (pt j z (spot j D i)) (date a q))).side D).addr.val =
      (cells (j.readControl (pt j z (spot j D i)) (date a q))).center.addr.val+sign D) : i+1 < j.s.Q := by
  by_contra no
  have law : Twelve.legal (Control.actor ((j.readControl (pt j z (spot j D i)) (date a q)).side D)).toHead := Control.legal_actor _
  have k : (Control.actor ((j.readControl (pt j z (spot j D i)) (date a q)).side D)).toHead.kind = .growth D := g
  simp only [Twelve.legal,k] at law
  have u : usual j.s ((cells (j.readControl (pt j z (spot j D i)) (date a q))).side D).addr.val := law.1
  have h : (cells (j.readControl (pt j z (spot j D i)) (date a q))).center.addr.val = spot j D i+sign D*j.s.Q := here.2.1
  have := ad
  rw [e,h] at u
  unfold usual spot at u
  cases D <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at u <;> omega

/-- **An arm cell waits at the last age** only beside an outer arm cell of the row which is not there yet. -/
theorem wait_side (x : tArm j z a N D i q) (h : armWait (j.readControl (pt j z (spot j D i)) (date a q))) :
    i+1 < j.s.Q ∧ tAge j z a D i q+1 = j.s.U ∧ (cellAt j z a D (i+1) q).kind = .growth D ∧ tAge j z a D (i+1) q+1 ≠ j.s.U := by
  replace h := h.resolve_right fun e => not_lt.mpr e.2 (lt_of_le_of_lt (Nat.sub_le _ _) x.2.2.2.2)
  have top : tAge j z a D i q = j.s.U-1 := h.1
  have cp := (cellAt j z a D i q).age.isLt
  have big := (stages j.s).1
  have U4 : 4 ≤ j.s.U := by unfold Level.U; omega
  have no := h.2
  unfold armCut at no
  push Not at no
  obtain ⟨E,g,ad,gs,ea,ne⟩ := no
  obtain rfl : D = E := Kind.growth.inj ((show _ = Kind.growth D from x.2.2.1).symm.trans g)
  have iq := outer_read x.1 x.2.2 ad gs ea
  have sd := side_out ad
  have sc : (cells (j.readControl (pt j z (spot j D i)) (date a q))).side D = cellAt j z a D (i+1) q :=
    congrArg (fun c : Control.D j.s => c.repair.toActor.toCell) sd
  rw [sc] at ne
  have ne' : ¬tAge j z a D (i+1) q = j.s.U-1 := ne
  rw [sd] at gs
  exact ⟨iq,by omega,gs,by omega⟩

theorem wait_out (x : tArm j z a N D i q) (full : ∀ k, k < j.s.Q → tArm j z a N D k q ∨ tMem j z a N D k q)
    (h : armWait (j.readControl (pt j z (spot j D i)) (date a q))) :
    i+1 < j.s.Q ∧ tAge j z a D i q+1 = j.s.U ∧ tArm j z a N D (i+1) q ∧ tAge j z a D (i+1) q+1 ≠ j.s.U := by
  obtain ⟨iq,top,g,ne⟩ := wait_side x h
  exact ⟨iq,top,(full (i+1) iq).resolve_right fun y =>
    Kind.noConfusion ((show (cellAt j z a D (i+1) q).kind = .member from y.2.2.1).symm.trans g),ne⟩

namespace Rowful
variable {L : ℕ} (F : Rowful j z a M L D) (w : Wave j z a M D) (W : Watched j z a (M+1)) (wide : 2*highN j.s ≤ L)
include F w W wide

omit w wide in
/-- An arm cell at the next date was an arm cell on the last stretch. -/
theorem back_arm (y : tArm j z a (M+1) D i (M+1)) (qM : q ≤ M) (near : M < q+L) : tArm j z a M D i q := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) y.1
  refine (F.full i q y.1 qM near).resolve_right fun c => y.2.2.not_claim ?_
  refine W.claim_on (by omega) le_rfl k0 kQ c.2.2 fun r qr rM => ?_
  rcases Nat.lt_or_ge M r with h|h
  · obtain rfl : r = M+1 := by omega
    exact y.2.2.live
  · exact (F.full i r y.1 h (by omega)).elim (fun x => x.2.2.live) (fun x => x.2.2.live)

/-- A late cell stays late up to the next date. -/
theorem keep_on (late : highN j.s ≤ q) (qM : q ≤ M) (near : M < q+highN j.s) (l : tLate j z a M D (i+1) q)
    (y : tArm j z a (M+1) D (i+1) (M+1)) : tLate j z a (M+1) D (i+1) (M+1) := by
  have arms : ∀ r, q ≤ r → r ≤ M+1 → armAt j z D (spot j D (i+1)) (date a r) := fun r qr rM => by
    rcases Nat.lt_or_ge M r with h|h
    · obtain rfl : r = M+1 := by omega
      exact y.2.2
    · exact (F.back_arm W y h (by omega)).2.2
  have all : ∀ r, q ≤ r → r ≤ M+1 → lateCell (j.cell (j.A.h (pt j z (spot j D (i+1))) (date a r))).2 := by
    intro r qr
    induction r, qr using Nat.le_induction with
    | base => exact fun _ => l.2
    | succ r qr ih =>
      intro rM
      exact w.keep W rM (fun v vr rv k kQ => F.full k v kQ (by omega) (by omega)) (by omega) ⟨⟨y.1,by omega,arms r qr (by omega)⟩,ih (by omega)⟩
        (arms (r+1) (by omega) rM)
  exact ⟨y,all (M+1) (by omega) le_rfl⟩

/-- **The last ages pass in order at the next date.** -/
theorem step (late : 2*highN j.s ≤ M) : Wave j z a (M+1) D := by
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have down : ∀ {k n}, n ≤ M → tArm j z a (M+1) D k n → tArm j z a M D k n := fun h x => ⟨x.1,h,x.2.2⟩
  -- the call which wrote the arm cell of the next date
  have called : ∀ k, tArm j z a (M+1) D k (M+1) →
      j.A.h (pt j z (spot j D k)) (date a (M+1)) ≠ j.A.h (pt j z (spot j D k)) (date a M) →
      ∃ q, q ≤ M ∧ M < q+highN j.s ∧ j.A.h (pt j z (spot j D k)) (date a q) = j.A.h (pt j z (spot j D k)) (date a M) ∧
        Follows (j.readControl (pt j z (spot j D k)) (date a q)) (j.cell (j.A.h (pt j z (spot j D k)) (date a (M+1)))).2 := by
    intro k y ch
    obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) y.1
    obtain ⟨u,r,same⟩ := W.follows k0 kQ le_rfl ch y.2.2.live
    obtain ⟨q,qm,mq,st⟩ := read_date r (by omega)
    have f : Follows (j.readControl (pt j z (spot j D k)) u) (j.cell (j.A.h (pt j z (spot j D k)) (date a (M+1)))).2 :=
      j.physical (atTime j.A.h u) _ _ r.called
    rw [read_same st] at f
    exact ⟨q,qm,mq,(st _).symm.trans same,f⟩
  have out : ∀ k, tArm j z a (M+1) D k (M+1) → (j.cell (j.A.h (pt j z (spot j D k)) (date a (M+1)))).2.kind ≠ .member :=
    fun k y h => Kind.noConfusion ((show (j.cell (j.A.h (pt j z (spot j D k)) (date a (M+1)))).2.kind = .growth D from y.2.2.1).symm.trans h)
  refine ⟨fun i n iQ x y => ?_,fun i n iQ x at2 one y => ?_,fun i n x => ?_⟩
  · rcases Nat.lt_or_ge M n with h|h
    swap
    · exact ⟨y,(w.pass i n iQ ⟨down h x.1,x.2⟩ (down h y)).2⟩
    have nM := y.2.1
    obtain rfl : n = M+1 := by omega
    have x0 := F.back_arm W x.1 le_rfl (by omega)
    have y0 := F.back_arm W y le_rfl (by omega)
    by_cases l0 : tLate j z a M D i M
    · exact F.keep_on w W wide (by omega) le_rfl (by omega) (w.pass i M iQ l0 y0) y
    have ch : j.A.h (pt j z (spot j D i)) (date a (M+1)) ≠ j.A.h (pt j z (spot j D i)) (date a M) := fun e =>
      l0 ⟨x0,by have := x.2; rwa [e] at this⟩
    obtain ⟨q,qM,Mq,e,f⟩ := called i x.1 ch
    have xq := F.back_arm W x.1 qM (by omega)
    have yq := F.back_arm W y qM (by omega)
    have g : (j.readControl (pt j z (spot j D i)) (date a q)).center.2.kind = .growth D := xq.2.2.1
    have same : (j.readControl (pt j z (spot j D i)) (date a q)).center.2 = (j.cell (j.A.h (pt j z (spot j D i)) (date a M))).2 :=
      congrArg (fun v => (j.cell v).2) e
    have nl : ¬lateCell (j.readControl (pt j z (spot j D i)) (date a q)).center.2 := fun h => l0 ⟨x0,by rwa [same] at h⟩
    rcases x.2 with top|⟨top,lo,hi⟩
    · exact (nl (before_last f g x.1.2.2.live (out i x.1) top)).elim
    obtain ⟨at2,c⟩ := after_low f g x.1.2.2.live (out i x.1) top lo hi
    rcases c with ⟨two,_⟩|⟨_,_,ready⟩
    · exact (nl (.inr ⟨at2,by omega,by omega⟩)).elim
    have ly : (j.A.F (j.A.h (Gap15.near j.A (pt j z (spot j D i)) D) (date a q))).kind.live := by
      rw [near_mate,spot_mate]
      exact yq.2.2.live
    have ad := (sees_live xq.2.2.live ly (F.clear i q iQ qM).1).1 (by
      have h := F.hue i q iQ qM xq.2.2.live yq.2.2.live
      rw [near_mate,spot_mate]; exact h)
    have sd := side_out ad
    have a1 : (cellAt j z a D i q).addr.val = spot j D i+sign D*j.s.Q := xq.2.2.2.1
    have a2 : (cellAt j z a D (i+1) q).addr.val = spot j D (i+1)+sign D*j.s.Q := yq.2.2.2.1
    have sc : (cells (j.readControl (pt j z (spot j D i)) (date a q))).side D = cellAt j z a D (i+1) q :=
      congrArg (fun c : Control.D j.s => c.repair.toActor.toCell) sd
    have r := ready D g ad (by rw [sd]; exact yq.2.2.1) (by
      rw [sc]
      change (cellAt j z a D (i+1) q).addr.val = (cellAt j z a D i q).addr.val+sign D
      rw [a1,a2,spot_next]
      ring)
    rw [sc,sd] at r
    have lay := (F.joint i q iQ qM (by omega)).1 xq yq
    have at2' : tAge j z a D i q+2 = j.s.U := at2
    refine F.keep_on w W wide (by omega) qM Mq ⟨yq,?_⟩ y
    have U1 := Row.cap (j := j) (z := z) (a := a) (D := D) (i+1) q
    rcases r with (r|⟨r,r2⟩)|r
    · left
      change (cellAt j z a D (i+1) q).age.val+1 = j.s.U
      have r' : (cellAt j z a D (i+1) q).age.val = j.s.U-1 := r
      omega
    · right
      have r' : (cellAt j z a D (i+1) q).age.val = j.s.U-2 := r
      have r2' : (j.cell (j.A.h (pt j z (spot j D (i+1))) (date a q))).2.marchWait.val = 2 := r2
      refine ⟨?_,by omega,by omega⟩
      change (cellAt j z a D (i+1) q).age.val+2 = j.s.U
      omega
    · have r' : tAge j z a D (i+1) q+3 < j.s.U := r
      omega
  · rcases Nat.lt_or_ge M n with h|h
    swap
    · exact w.turn i n iQ (down h x) at2 one (down h y)
    have nM := y.2.1
    obtain rfl : n = M+1 := by omega
    obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) y.1
    have U1 := Row.cap (j := j) (z := z) (a := a) (D := D) i (M+1)
    -- the inner cell keeps the last age up to the next date
    have up : ∀ q, q ≤ M → M < q+highN j.s → tAge j z a D i q+1 = j.s.U → tAge j z a D i (M+1)+1 = j.s.U := fun q qM Mq top => by
      have := W.arm_ages (D := D) (show q ≤ M+1 by omega) le_rfl k0 kQ fun r qr rM => by
        rcases Nat.lt_or_ge M r with h|h
        · obtain rfl : r = M+1 := by omega
          exact y.2.2
        · exact (F.back_arm W y h (by omega)).2.2
      unfold tAge cellAt at top U1 ⊢
      omega
    by_cases ch : j.A.h (pt j z (spot j D (i+1))) (date a (M+1)) = j.A.h (pt j z (spot j D (i+1))) (date a M)
    · refine up M le_rfl (by omega) (w.turn i M iQ (F.back_arm W x le_rfl (by omega)) ?_ ?_ (F.back_arm W y le_rfl (by omega)))
      · unfold tAge cellAt atCell at at2 ⊢
        rwa [ch] at at2
      · unfold tWait at one ⊢
        rwa [ch] at one
    obtain ⟨q,qM,Mq,_,f⟩ := called (i+1) x ch
    have xq := F.back_arm W x qM (by omega)
    have yq := F.back_arm W y qM (by omega)
    have g : (j.readControl (pt j z (spot j D (i+1))) (date a q)).center.2.kind = .growth D := xq.2.2.1
    have one' : (j.cell (j.A.h (pt j z (spot j D (i+1))) (date a (M+1)))).2.marchWait.val = 1 := one
    obtain ⟨at2q,c⟩ := after_low f g x.2.2.live (out (i+1) x) at2 (by omega) (by omega)
    rcases c with ⟨_,follow⟩|⟨_,bad,_⟩
    swap
    · omega
    have ly : (j.A.F (j.A.h (Gap15.near j.A (pt j z (spot j D (i+1))) (!D)) (date a q))).kind.live := by
      rw [near_mate,spot_back]
      exact yq.2.2.live
    have ad := (sees_live xq.2.2.live ly (F.clear i q iQ qM).2).1 (by
      have h := F.hue i q iQ qM yq.2.2.live xq.2.2.live
      rw [near_mate,spot_back]; exact h.symm)
    have sd := side_in ad
    have a1 : (cellAt j z a D i q).addr.val = spot j D i+sign D*j.s.Q := yq.2.2.2.1
    have a2 : (cellAt j z a D (i+1) q).addr.val = spot j D (i+1)+sign D*j.s.Q := xq.2.2.2.1
    have sc : (cells (j.readControl (pt j z (spot j D (i+1))) (date a q))).side (!D) = cellAt j z a D i q :=
      congrArg (fun c : Control.D j.s => c.repair.toActor.toCell) sd
    have r := follow one' D g ad (by rw [sd]; exact yq.2.2.1) (by
      rw [sc]
      change (cellAt j z a D i q).addr.val = (cellAt j z a D (i+1) q).addr.val+sign (!D)
      rw [a1,a2,spot_next]
      cases D <;> simp [sign] <;> ring)
    rw [sc] at r
    have lay := (F.joint i q iQ qM (by omega)).1 yq xq
    have at2' : tAge j z a D (i+1) q+2 = j.s.U := at2q
    have r' : ¬tAge j z a D i q = j.s.U-2 := r
    have U2 := Row.cap (j := j) (z := z) (a := a) (D := D) i q
    exact up q qM Mq (by omega)
  · rcases Nat.lt_or_ge M n with h|h
    swap
    · exact w.cool i n (down h x)
    have nM := x.2.1
    obtain rfl : n = M+1 := by omega
    by_cases ch : j.A.h (pt j z (spot j D i)) (date a (M+1)) = j.A.h (pt j z (spot j D i)) (date a M)
    · have := w.cool i M (F.back_arm W x le_rfl (by omega))
      unfold cellAt atCell at this ⊢
      rwa [ch]
    obtain ⟨q,qM,Mq,_,f⟩ := called i x ch
    have g : (j.readControl (pt j z (spot j D i)) (date a q)).center.2.kind = .growth D := (F.back_arm W x qM (by omega)).2.2.1
    exact extension_cold f (growth_live g) x.2.2.live (out i x)

end Rowful
end
end Gacs.Paper.SteadyBirth
