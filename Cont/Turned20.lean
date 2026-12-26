module

public import Cont.Turned19

/-! **`Cold` on a clean strip**: no member of the row carries a pin. `Cold` is no longer a hypothesis.

Start conditions, on the dates 0..s+5H (the full linked arm): `pins`: no cell of the row carries a pin; `deep`: the watch
depth of every cell of the row toward each side is at least min(healSpan, cells to the end of the row on that side, the end
included) (`room`).

End condition `Rim`, the only statement on cells outside the row: on a read of the member at pitch 0 the left side, and on
a read of the member at pitch Q-1 the right side, is not received: `receives` asks that the side (the cell at pitch -1 or Q)
is adjacent, is a sibling of the end member, and carries a running pin (1 ≤ |pin| < reach) which points into the row. Nothing
is asked while the end position holds an arm cell.

* `Clean.linked`: all neighbouring positions of the row are siblings at every date from s on. New against `Clean.layered`:
  an arm cell at the last age beside an OUTER member; that member is at age 0 (it converted within four dwells), so the two
  are siblings across the cut.
* `Clean.inner_side`: a read of a row cell shows, on a side inside the row, the neighbouring row cell as an adjacent sibling.
* `Clean.still_step`: one date of one position: no pin and full depth, from the same over the last upper dwell.
* `Clean.row_cold`: `Row`, `Low`, `Hush`, `Cold`, `Still` at every horizon, by the induction of `Clean.row_plain`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N M n m i : ℕ} {D dir : Bool}

/-- The cells from position i to the end of the row on the side dir, the end included. -/
def room (Q : ℕ) (D dir : Bool) (i : ℕ) : ℕ := if dir = D then Q-i else i+1

theorem room_at (iQ : i < j.s.Q) : roomAt j.s (spot j D i) dir = (room j.s.Q D dir i : ℕ) := by
  cases D <;> cases dir <;> simp [roomAt,room,spot] <;> omega

theorem room_end (iQ : i < j.s.Q) (no : ¬SteadyBirth.inner j (spot j D i) dir) : room j.s.Q D dir i ≤ 1 := by
  cases D <;> cases dir <;> simp [SteadyBirth.inner,room,spot] at no ⊢ <;> omega

/-- The watch depth of position i toward dir at date n. -/
def tDep (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (i n : ℕ) (dir : Bool) : ℕ :=
  ((j.cell (j.A.h (pt j z (spot j D i)) (date a n))).2.depth dir).val

/-- No live cell of the row carries a pin, and its depths are full. -/
def Still (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop :=
  ∀ i n, i < j.s.Q → n ≤ N → liveAt j z (spot j D i) (date a n) →
    (cellAt j z a D i n).frozen.val = 0 ∧ ∀ dir, min healSpan (room j.s.Q D dir i) ≤ tDep j z a D i n dir

/-- **The end condition for pins.** The end members of the row receive no pin from outside the row. -/
structure Rim (j : Stage p d) (z : ℤ) (a N : ℕ) : Prop where
  left : ∀ n, n ≤ N → claim j z 0 (date a n) → ¬receives (cells (j.readControl (pt j z 0) (date a n))) false
  right : ∀ n, n ≤ N → claim j z ((j.s.Q:ℤ)-1) (date a n) →
    ¬receives (cells (j.readControl (pt j z ((j.s.Q:ℤ)-1)) (date a n))) true

theorem Rim.first (B : Rim j z a N) (MN : M ≤ N) : Rim j z a M :=
  ⟨fun n nM => B.left n (nM.trans MN),fun n nM => B.right n (nM.trans MN)⟩

theorem Rim.out (B : Rim j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (no : ¬SteadyBirth.inner j k dir) (nN : n ≤ N)
    (c : claim j z k (date a n)) : ¬receives (cells (j.readControl (pt j z k) (date a n))) dir := by
  cases dir
  · obtain rfl : k = 0 := by
      simp only [SteadyBirth.inner,Bool.false_eq_true,ite_false] at no
      omega
    exact B.left n nN c
  · obtain rfl : k = (j.s.Q:ℤ)-1 := by
      simp only [SteadyBirth.inner,ite_true] at no
      omega
    exact B.right n nN c

/-- A cell of the row is an end cell on a side exactly when that side is not inside the row. -/
theorem row_end (lq : tArm j z a N D i n ∨ tMem j z a N D i n) :
    endCell dir (cellAt j z a D i n).toHead ↔ ¬SteadyBirth.inner j (spot j D i) dir := by
  have iQ : i < j.s.Q := lq.elim (fun x => x.1) (fun x => x.1)
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  have ix : index (cellAt j z a D i n).toHead = spot j D i := by
    change ((cellAt j z a D i n).addr.val:ℤ)%(j.s.Q:ℤ) = _
    rcases lq with x|x
    · rw [show ((cellAt j z a D i n).addr.val:ℤ) = spot j D i+sign D*j.s.Q from x.2.2.2.1,Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt k0 kQ
    · rw [show ((cellAt j z a D i n).addr.val:ℤ) = spot j D i from x.2.2.2]
      exact Int.emod_eq_of_lt k0 kQ
  unfold endCell
  rw [ix]
  cases dir <;> simp only [endAddr,SteadyBirth.inner,Bool.false_eq_true,ite_false,ite_true] <;> omega

namespace Clean
section
variable (C : Clean j z a N) (R : Row j z a N D) (Cd : Cold j z a N D) (Qt : Hush j z a N D) (Lw : Low j z a N D)
include C R Cd Qt Lw

/-- **All neighbouring positions of the row are siblings**, at every date from s on. -/
theorem linked {s : ℕ} (sH : 7*highN j.s ≤ s)
    (fill : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a N D i m)
    (link : ∀ i, i+1 < j.s.Q → ∀ m, s ≤ m → m ≤ s+15*highN j.s →
      tAge j z a D (i+1) m ≤ tAge j z a D i m ∧ tAge j z a D i m ≤ tAge j z a D (i+1) m+1)
    (sn : s ≤ n) (nN : n ≤ N) (iQ : i+1 < j.s.Q) : tSib j z a D i n := by
  have lay := C.layered R Cd Qt Lw sH fill link
  obtain ⟨F,JL⟩ := lay n nN
  obtain ⟨J,L⟩ := JL sn i iQ
  rcases F i (by omega) with x|x <;> rcases F (i+1) iQ with y|y
  · exact R.arms iQ x y (J.1 x y).1 (J.1 x y).2
  · have old := J.2.2 x y
    have young : tAge j z a D (i+1) n = 0 := by
      rcases Nat.lt_or_ge (s+15*highN j.s) n with far|near
      swap
      · exact (Row.one (fill (i+1) iQ n near) y).elim
      have full : ∀ k, k < j.s.Q → ∀ m ≤ N, tArm j z a N D k m ∨ tMem j z a N D k m := fun k kQ m mN =>
        (lay m mN).1 k kQ
      rcases full (i+1) iQ (n-3*highN j.s) (by omega) with w|w
      · exact (C.knit R Cd Qt).young (i+1) (n-3*highN j.s) n iQ (by omega) (by omega) (by omega) nN
          (fun q _ qn => full (i+1) iQ q (by omega)) w y
      · have T := turn R (C.sight Cd) Qt
        have x1 := (T.since (full i (by omega)) (Nat.sub_le n (3*highN j.s)) nN x).1
        have := T.brief iQ (by omega) (by omega : n-3*highN j.s+3*highN j.s ≤ N) full
          ((lay (n-3*highN j.s) (by omega)).2 (by omega) i iQ).1 x1 w
        rw [Nat.sub_add_cancel (by omega)] at this
        exact (Row.one x this).elim
    obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
    obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) x.1
    have e : spot j D i = spot j D (i+1)+sign (!D) := by
      rw [spot_next]
      cases D <;> simp [sign]
    have S : Seam (cellAt j z a D (i+1) n) (cellAt j z a D i n) D (!D) (spot j D (i+1)) :=
      ⟨y.2.2.1,x.2.2.1,y.2.2.2,x.2.2.2.1.trans (by rw [← e]),k0,kQ,by rw [← e]; exact l0,by rw [← e]; exact lQ⟩
    have sb := S.link young (by unfold tAge at old; omega) (R.hue i n iQ x.2.1 x.2.2.live y.2.2.live).1.symm
    have := Thirteen.swap _ _ (!D) sb
    rw [Bool.not_not] at this
    exact this
  · exact R.seam iQ x y (J.2.1 x y).1 (J.2.1 x y).2
  · exact R.pair iQ x y (L x y)

end

/-- **A read of a row cell shows the neighbouring row cell**, on a side inside the row, as an adjacent sibling. -/
theorem inner_side (C : Clean j z a N) (iQ : i < j.s.Q) (nN : n ≤ N) (inn : SteadyBirth.inner j (spot j D i) dir)
    (sib : ∀ k, k+1 < j.s.Q → tSib j z a D k n) :
    ∃ i', i' < j.s.Q ∧ room j.s.Q D dir i'+1 = room j.s.Q D dir i ∧
      paired (cells (j.readControl (pt j z (spot j D i)) (date a n))) dir ∧
      (cells (j.readControl (pt j z (spot j D i)) (date a n))).side dir = cellAt j z a D i' n ∧
      ((j.readControl (pt j z (spot j D i)) (date a n)).side dir).2 =
        (j.cell (j.A.h (pt j z (spot j D i')) (date a n))).2 := by
  have hc : (cells (j.readControl (pt j z (spot j D i)) (date a n))).center = cellAt j z a D i n := rfl
  by_cases e : D = dir
  · subst e
    have iq := inner_out inn
    have sb := sib i iq
    have pc : j.contact (pt j z (spot j D i)) D (date a n) := by
      change siblings (atCell j.A ⟨pt j z (spot j D i),date a n⟩)
        (atCell j.A ⟨Gap15.near j.A (pt j z (spot j D i)) D,date a n⟩) D
      rw [near_mate,spot_mate]
      exact sb
    obtain ⟨adj,sd⟩ := sees pc (C.sight_clear D i n iq nN).1
    have sd' : (cells (j.readControl (pt j z (spot j D i)) (date a n))).side D = cellAt j z a D (i+1) n := by
      rw [sd,near_mate,spot_mate]
      rfl
    have nb := (Stage.nearby (j := j) (x := pt j z (spot j D i)) (t := date a n) (i := D) adj).2
    have sd2 : ((j.readControl (pt j z (spot j D i)) (date a n)).side D).2 =
        j.data (Gap15.near j.A (pt j z (spot j D i)) D) (date a n) := nb
    refine ⟨i+1,iq,?_,⟨adj,by rw [sd',hc]; exact sb⟩,sd',sd2.trans ?_⟩
    · simp only [room,ite_true]
      omega
    · exact congrArg (fun y => j.data y (date a n)) ((near_mate j z _ D).trans (congrArg (pt j z) (spot_mate j D i)))
  · obtain rfl : dir = !D := by cases dir <;> cases D <;> simp_all
    have i0 := inner_in inn
    obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
    have link := Thirteen.swap _ _ D (sib k iQ)
    have pc : j.contact (pt j z (spot j D (k+1))) (!D) (date a n) := by
      change siblings (atCell j.A ⟨pt j z (spot j D (k+1)),date a n⟩)
        (atCell j.A ⟨Gap15.near j.A (pt j z (spot j D (k+1))) (!D),date a n⟩) (!D)
      rw [near_mate,spot_back]
      exact link
    obtain ⟨adj,sd⟩ := sees pc (C.sight_clear D k n iQ nN).2
    have sd' : (cells (j.readControl (pt j z (spot j D (k+1))) (date a n))).side (!D) = cellAt j z a D k n := by
      rw [sd,near_mate,spot_back]
      rfl
    have nb := (Stage.nearby (j := j) (x := pt j z (spot j D (k+1))) (t := date a n) (i := !D) adj).2
    have sd2 : ((j.readControl (pt j z (spot j D (k+1))) (date a n)).side (!D)).2 =
        j.data (Gap15.near j.A (pt j z (spot j D (k+1))) (!D)) (date a n) := nb
    refine ⟨k,by omega,?_,⟨adj,by rw [sd',hc]; exact link⟩,sd',sd2.trans ?_⟩
    · cases D <;> simp [room]
    · exact congrArg (fun y => j.data y (date a n)) ((near_mate j z _ (!D)).trans (congrArg (pt j z) (spot_back j D k)))

/-- **One date keeps a position of the row free of a pin, with full depths.** -/
theorem still_step (C : Clean j z a N) (B : Rim j z a N) (late : highN j.s ≤ n) (nN : n+1 ≤ N)
    (lx : tArm j z a N D i n ∨ tMem j z a N D i n) (ly : liveAt j z (spot j D i) (date a (n+1)))
    (full : ∀ k q, k < j.s.Q → q ≤ n → n < q+highN j.s → tArm j z a N D k q ∨ tMem j z a N D k q)
    (sib : ∀ k q, k+1 < j.s.Q → q ≤ n → n < q+highN j.s → tSib j z a D k q)
    (old : ∀ k q, k < j.s.Q → q ≤ n → n < q+highN j.s →
      (cellAt j z a D k q).frozen.val = 0 ∧ ∀ dir, min healSpan (room j.s.Q D dir k) ≤ tDep j z a D k q dir) :
    (cellAt j z a D i (n+1)).frozen.val = 0 ∧
      ∀ dir, min healSpan (room j.s.Q D dir i) ≤ tDep j z a D i (n+1) dir := by
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have iQ : i < j.s.Q := lx.elim (fun x => x.1) (fun x => x.1)
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  by_cases ch : j.A.h (pt j z (spot j D i)) (date a (n+1)) = j.A.h (pt j z (spot j D i)) (date a n)
  · have := old i n iQ le_rfl (by omega)
    unfold cellAt atCell tDep at this ⊢
    rw [ch]
    exact this
  obtain ⟨u,r,same⟩ := C.watched.follows k0 kQ nN ch ly
  obtain ⟨q,qn,nq,st⟩ := read_date r late
  have f : Follows (j.readControl (pt j z (spot j D i)) u) (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  rw [read_same st] at f
  have qN : q ≤ N := by omega
  have lq := full i q iQ qn nq
  have lv : (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2.kind.live := ly
  have l : (j.readControl (pt j z (spot j D i)) (date a q)).center.2.kind.live :=
    lq.elim (fun x => x.2.2.live) (fun x => x.2.2.live)
  obtain ⟨c0,od⟩ := old i q iQ qn nq
  have side := fun dir inn => C.inner_side (D := D) (dir := dir) iQ qN inn (fun k kQ => sib k q kQ qn nq)
  have en : ∀ dir, endCell dir (cellAt j z a D i q).toHead ↔ ¬SteadyBirth.inner j (spot j D i) dir := fun dir =>
    row_end lq
  constructor
  · rcases lq with x|x
    · have g : (j.readControl (pt j z (spot j D i)) (date a q)).center.2.kind = .growth D := x.2.2.1
      exact blank_call f l (fun h => Kind.noConfusion (h.symm.trans g)) lv
    · have m : (j.readControl (pt j z (spot j D i)) (date a q)).center.2.kind = .member := x.2.2.1
      refine cold_call f m lv c0 (fun dir ex => ?_) (fun dir rc => ?_) fun dir lk => ?_
      · by_cases inn : SteadyBirth.inner j (spot j D i) dir
        · obtain ⟨_,_,_,pr,_⟩ := side dir inn
          exact (ex.2.1 pr).elim
        · exact (ex.2.2 (.inl ⟨x.2.2.1,(en dir).mpr inn⟩)).elim
      · by_cases inn : SteadyBirth.inner j (spot j D i) dir
        · obtain ⟨i',iQ',_,_,sd,_⟩ := side dir inn
          have z0 : ((cells (j.readControl (pt j z (spot j D i)) (date a q))).side dir).frozen.val = 0 := by
            rw [sd]
            exact (old i' q iQ' qn nq).1
          have r1 := rc.2.1.1
          rw [z0] at r1
          exact absurd r1 (by norm_num)
        · exact B.out k0 kQ inn qN x.2.2 rc
      · have ad : (j.readControl (pt j z (spot j D i)) (date a q)).center.2.core.val.addr.val = spot j D i := x.2.2.2
        have h2 := lk.2.2
        rw [ad,room_at iQ] at h2
        have h3 : ((j.readControl (pt j z (spot j D i)) (date a q)).center.2.depth dir).val < room j.s.Q D dir i := by
          exact_mod_cast h2
        have h4 : min healSpan (room j.s.Q D dir i) ≤
            ((j.readControl (pt j z (spot j D i)) (date a q)).center.2.depth dir).val := od dir
        have h5 := lk.2.1
        omega
  · intro dir
    refine depth_call f lv dir _ (od dir) (fun e => room_end iQ ((en dir).mp e)) fun ne => ?_
    have inn : SteadyBirth.inner j (spot j D i) dir := by
      by_contra no
      exact ne ((en dir).mpr no)
    obtain ⟨i',iQ',rm,pr,_,sd⟩ := side dir inn
    refine ⟨pr,?_⟩
    rw [sd]
    have := (old i' q iQ' qn nq).2 dir
    have e : room j.s.Q D dir i-1 = room j.s.Q D dir i' := by omega
    rw [e]
    exact this

end Clean

end
end Gacs.Paper.SteadyBirth
