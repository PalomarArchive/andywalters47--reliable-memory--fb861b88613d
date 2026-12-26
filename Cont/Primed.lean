module

public import Cont.Edge

/-! **A full arm becomes a fresh row.** `Primed` collects what the conversion theorem asks at its start. A full arm which stood for
391 H on a clean strip gives it, and then the first claim is followed by a fresh row within 533 Q H dates. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z l : ℤ} {a N M n s i : ℕ} {D : Bool}

/-- **The start of a conversion.** -/
structure Primed (j : Stage p d) (z : ℤ) (a N s : ℕ) (D : Bool) : Prop where
  clean : Clean j z a N
  order : Order j z a N D
  shore : Shore j z a N D
  room : 7*highN j.s ≤ s
  len : s+15*highN j.s ≤ N
  fill : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → armAt j z D (spot j D i) (date a m)
  link : ∀ i, i+1 < j.s.Q → ∀ m, s ≤ m → m ≤ s+15*highN j.s →
    tAge j z a D (i+1) m ≤ tAge j z a D i m ∧ tAge j z a D i m ≤ tAge j z a D (i+1) m+1
  wave : Wave j z a (s+15*highN j.s) D
  hue : ∀ i, i+1 < j.s.Q → tone (cellAt j z a D i s) = tone (cellAt j z a D (i+1) s)
  bits : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → (cellAt j z a D i m).doomed = false
  pins : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → (cellAt j z a D i m).frozen.val = 0
  deep : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → ∀ dir, min healSpan (SteadyBirth.room j.s.Q D dir i) ≤ tDep j z a D i m dir
  quiet : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → ∀ dir, SteadyBirth.inner j (spot j D i) dir → tMute j z a D i m dir
  spry : Spry j z a N D

namespace Primed

/-- The start does not look at the end of the strip. -/
theorem cut (P : Primed j z a N s D) (MN : M ≤ N) (len : s+15*highN j.s ≤ M) : Primed j z a M s D := by
  have C' : Clean j z a M := ⟨P.clean.fund,P.clean.warm,fun k x y v l h => P.clean.tests k x y v l (h.trans (date_le.mpr MN))⟩
  refine ⟨C',fun i n iQ nN => P.order i n iQ (by omega),⟨?_,?_,?_⟩,P.room,len,P.fill,P.link,P.wave,P.hue,P.bits,P.pins,P.deep,P.quiet,
    fun i n x => P.spry i n ⟨x.1,by have := x.2.1; omega,x.2.2⟩⟩
  · exact fun k dir n k0 kQ o nN => P.shore.pin k dir n k0 kQ o (by omega)
  · exact fun k dir n k0 kQ o nN => P.shore.offer k dir n k0 kQ o (by omega)
  · exact fun k dir n k0 kQ o nN => P.shore.ext k dir n k0 kQ o (by omega)

variable (P : Primed j z a N s D)
include P

theorem fills (i : ℕ) (iQ : i < j.s.Q) (m : ℕ) (h : m ≤ s+15*highN j.s) : tArm j z a N D i m :=
  ⟨iQ,h.trans P.len,P.fill i iQ m h⟩

/-- **The row stays full while it converts.** -/
theorem filled (wide : 160000000000000000 ≤ j.s.Q)
    (span : ∀ q, q ≤ N → (∀ i, i < j.s.Q → tMem j z a N D i q) → N ≤ q+2000000000000*highN j.s)
    (iQ : i < j.s.Q) (nN : n ≤ N) : tArm j z a N D i n ∨ tMem j z a N D i n := by
  obtain ⟨R,Lw,Qt,Cd,_⟩ := P.clean.row_calm P.order P.shore P.spry P.room P.fills P.link P.wave
    (e := s) (by omega) P.hue P.bits P.pins P.deep P.quiet wide span N le_rfl
  exact (P.clean.layered R Cd Qt Lw P.room P.fills P.link n nN).1 i iQ

/-- **An arm cell at the last age becomes a claim** within 267 H. -/
theorem first (wide : 160000000000000000 ≤ j.s.Q) (iQ : i < j.s.Q) (last : tAge j z a D i n = j.s.U-1)
    (long : s+15*highN j.s ≤ n+267*highN j.s) (rest : n+267*highN j.s ≤ N) :
    ∃ m, m ≤ n+267*highN j.s ∧ claim j z (spot j D i) (date a m) := by
  by_contra! none
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  have P1 := P.cut (M := n+267*highN j.s) (by omega) long
  refine burnt (P1.clean.rowsites _ k0 kQ) (m := n) (n := n+267*highN j.s) le_rfl le_rfl (fun q _ qn => ?_) last
  have x := (P1.filled wide (fun r rN h => (none r rN (h i iQ).2.2).elim) iQ qn).resolve_right fun h => none q qn h.2.2
  exact x.2.2.arm

/-- **The first claim is followed by a fresh row.** -/
theorem done (wide : 160000000000000000 ≤ j.s.Q)
    (l0 : 0 ≤ l) (lQ : l < j.s.Q) (c : claim j z l (date a n))
    (rest : n+533*(j.s.Q*highN j.s)+2000000000000*highN j.s ≤ N) :
    ∃ q, s+15*highN j.s < q ∧ q ≤ n+533*(j.s.Q*highN j.s) ∧
      (∃ i₀, i₀ < j.s.Q ∧ ∀ m, m < q → armAt j z D (spot j D i₀) (date a m)) ∧
      (∀ m, q ≤ m → m ≤ q+2000000000000*highN j.s → fresh j z a m) ∧
      ∀ i, i < j.s.Q → ∀ m, m ≤ q+2000000000000*highN j.s → mixedAt j z D (spot j D i) (date a m) := by
  have Q2 := two_le j
  have ns : s+15*highN j.s < n := by
    by_contra! h
    obtain ⟨i,iQ,e⟩ := spot_onto (j := j) l0 lQ D
    have x := P.fill i iQ n h
    rw [e] at x
    exact x.not_claim c
  let all (q : ℕ) : Prop := ∀ i, i < j.s.Q → claim j z (spot j D i) (date a q)
  have ex : ∃ q, q ≤ n+533*(j.s.Q*highN j.s) ∧ all q := by
    by_contra! none
    have P1 := P.cut (M := n+533*(j.s.Q*highN j.s)) (by omega) (by omega)
    refine none _ le_rfl fun i iQ => ?_
    obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
    exact P1.clean.turned6 P1.order P1.shore P1.spry P1.room P1.fills P1.link P1.wave (e := s) (by omega) P1.hue P1.bits P1.pins P1.deep P1.quiet
      wide (fun q qN h => (none q qN fun i iQ => (h i iQ).2.2).elim) l0 lQ c _ le_rfl le_rfl _ k0 kQ
  have first := Nat.find_spec ex
  have least := fun n h => Nat.find_min' ex (m := n) h
  generalize Nat.find ex = q at first least
  obtain ⟨qn,full⟩ := first
  have sq : s+15*highN j.s < q := by
    by_contra! h
    exact (P.fill 0 (by omega) q h).not_claim (full 0 (by omega))
  have P2 := P.cut (M := q+2000000000000*highN j.s) (by omega) (by omega)
  have span : ∀ r, r ≤ q+2000000000000*highN j.s →
      (∀ i, i < j.s.Q → tMem j z a (q+2000000000000*highN j.s) D i r) → q+2000000000000*highN j.s ≤ r+2000000000000*highN j.s := by
    intro r rN h
    by_contra! lt
    have := least r ⟨by omega,fun i iQ => (h i iQ).2.2⟩
    omega
  have mix : ∀ i, i < j.s.Q → ∀ m, m ≤ q+2000000000000*highN j.s → mixedAt j z D (spot j D i) (date a m) := fun i iQ m mN =>
    (P2.filled wide span iQ mN).imp (fun x => x.2.2) (fun x => x.2.2)
  obtain ⟨i₀,iQ₀,no⟩ : ∃ i₀, i₀ < j.s.Q ∧ ¬claim j z (spot j D i₀) (date a (q-1)) := by
    by_contra! h
    have := least (q-1) ⟨by omega,h⟩
    omega
  have x₀ : armAt j z D (spot j D i₀) (date a (q-1)) := (mix i₀ iQ₀ (q-1) (by omega)).resolve_right no
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ₀
  refine ⟨q,sq,qn,⟨i₀,iQ₀,fun m mq => ?_⟩,fun m qm mN => ?_,mix⟩
  · refine (mix i₀ iQ₀ m (by omega)).resolve_right fun cm => no ?_
    exact P2.clean.watched.claim_on (by omega) (by omega) k0 kQ cm fun r _ h =>
      (mix i₀ iQ₀ r (by omega)).elim (fun x => x.live) (fun x => x.live)
  · refine P2.clean.fresh_row4 P2.order P2.shore P2.spry P2.room P2.fills P2.link P2.wave (e := s) (by omega) P2.hue P2.bits P2.pins P2.deep P2.quiet
      wide span (q := q-1) (i₀ := i₀) (by omega) ⟨iQ₀,by omega,x₀⟩ ?_ (by omega) (by omega) mN
    intro k k0 kQ
    obtain ⟨i,iQ,e⟩ := spot_onto (j := j) k0 kQ D
    rw [show q-1+1 = q by omega,← e]
    exact full i iQ

end Primed

theorem cell_shift (r m : ℕ) : cellAt j z (a+r) D i m = cellAt j z a D i (r+m) := by unfold cellAt; rw [date_shift]

theorem Order.part (O : Order j z a N D) {r : ℕ} (rN : r+n ≤ N) : Order j z (a+r) n D := by
  intro i m iQ mn u rd
  rw [date_shift] at rd ⊢
  exact O i (r+m) iQ (by omega) u rd

/-- **A full arm, which stood for 391 H on a clean strip, is primed**, when no overlapping base has a claim,
no cell of it comes to the last age, and its last ages pass in order. -/
theorem Clean.prime {D : Bool} (C : Clean j z a N) (Ta : Tame j z a N D) (al : alone j z a N) (O : Order j z a N D) (F : fullArm j z a M D) (MN : M ≤ N)
    (big : 391*highN j.s ≤ M) (top : ∀ i, i < j.s.Q → ∀ m, m ≤ M → tAge j z a D i m+1 < j.s.U)
    (wv : Wave j z (a+(M-22*highN j.s)) (7*highN j.s+15*highN j.s) D)
    (old : ∀ i, i < j.s.Q → j.s.U-1 ≤ (cellAt j z a D i 0).age.val+12000*j.s.Q)
    (bits : ∀ i, i < j.s.Q → ∀ m, m ≤ M → (cellAt j z a D i m).doomed = false)
    (sp : ∀ i n, tArm j z a N D i n → ¬(j.readControl (pt j z (spot j D i)) (date a n)).center.2.expired) :
    Primed j z (a+(M-22*highN j.s)) (N-(M-22*highN j.s)) (7*highN j.s) D := by
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have CM : Clean j z a M := ⟨C.fund,C.warm,fun k x y v l h => C.tests k x y v l (h.trans (date_le.mpr MN))⟩
  have alM : alone j z a M := fun z' ne lt k n nN => al z' ne lt k n (by omega)
  have oldM : ∀ m, m ≤ M → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → j.s.U-1 ≤ (atCell j.A ⟨pt j z k,date a m⟩).age.val+12000*j.s.Q := fun m mM k k0 kQ => by
    obtain ⟨i,iQ,e⟩ := spot_onto (j := j) k0 kQ D
    have x := CM.watched.arm_ages (D := D) (Nat.zero_le m) mM k0 kQ fun q _ qm => by rw [← e]; exact F i iQ q (by omega)
    have y := old i iQ
    unfold cellAt at y
    rw [e] at y
    omega
  have ShM := CM.shore (D := D) (fun k dir n k0 kQ nN => Ta k dir n k0 kQ (by omega)) alM (by omega) (oldM _ (by omega))
  have C2 : Clean j z (a+2*highN j.s) (M-2*highN j.s) := CM.part (by omega)
  have F2 : fullArm j z (a+2*highN j.s) (M-2*highN j.s) D := fun i iQ n nN => by rw [date_shift]; exact F i iQ _ (by omega)
  have Sp2 : Spry j z (a+2*highN j.s) (M-2*highN j.s) D := fun i n x _ => by
    have h := x.2.2
    rw [date_shift] at h ⊢
    exact sp i _ ⟨x.1,by have := x.2.1; omega,h⟩
  have Top2 : ∀ i, i < j.s.Q → ∀ m, m ≤ M-2*highN j.s → tAge j z (a+2*highN j.s) D i m+1 < j.s.U := fun i iQ m mM => by
    unfold tAge
    rw [cell_shift]
    exact top i iQ _ (by omega)
  have back (i m : ℕ) (h : m ≤ 7*highN j.s+15*highN j.s) : cellAt j z (a+(M-22*highN j.s)) D i m =
      cellAt j z (a+2*highN j.s) D i (M-24*highN j.s+m) := by
    rw [cell_shift,cell_shift]; congr 1; omega
  have eD (m : ℕ) : date (a+(M-22*highN j.s)) m = date (a+2*highN j.s) (M-24*highN j.s+m) := by
    rw [date_shift,date_shift]; congr 1; omega
  have C' : Clean j z (a+(M-22*highN j.s)) (N-(M-22*highN j.s)) := C.part (by omega)
  have Sh' : Shore j z (a+(M-22*highN j.s)) (N-(M-22*highN j.s)) D := by
    have h := (C.part (m := M-24*highN j.s) (n := N-(M-24*highN j.s)) (by omega)).shore (D := D) (Ta.part (by omega))
      (fun z' ne lt k n nN => by rw [date_shift]; exact al z' ne lt k _ (by omega)) (by omega)
      (fun k k0 kQ => by rw [date_shift]; exact oldM _ (by omega) k k0 kQ)
    rwa [show a+(M-24*highN j.s)+2*highN j.s = a+(M-22*highN j.s) by omega,
      show N-(M-24*highN j.s)-2*highN j.s = N-(M-22*highN j.s) by omega] at h
  refine ⟨C',O.part (by omega),Sh',le_rfl,by omega,fun i iQ m h => ?_,fun i iQ m _ h => ?_,wv,fun i iQ => ?_,fun i iQ m h => ?_,
    fun i iQ m h => ?_,fun i iQ m h dir => ?_,fun i iQ m h dir _ => ?_,fun i n x _ => ?_⟩
  · rw [eD]; exact F2 i iQ _ (by omega)
  · unfold tAge
    rw [back _ _ h,back _ _ h]
    exact C2.arm_linked F2 iQ (by omega) (by omega)
  · rw [back _ _ (by omega),back _ _ (by omega)]
    exact C2.arm_hue F2 (by omega) iQ (by omega)
  · rw [cell_shift]; exact bits i iQ _ (by omega)
  · rw [back _ _ h]
    exact C2.arm_pins F2 iQ (by omega) (by omega)
  · unfold tDep
    rw [eD]
    exact C2.arm_deep F2 ShM Sp2 Top2 iQ (by omega) (by omega) dir
  · unfold tMute
    rw [eD]
    exact C2.arm_mute F2 iQ (by omega) (by omega) dir
  · have h := x.2.2
    rw [date_shift] at h ⊢
    exact sp i _ ⟨x.1,by have := x.2.1; omega,h⟩

end
end Gacs.Paper.SteadyBirth
