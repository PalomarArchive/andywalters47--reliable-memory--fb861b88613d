module

public import Cont.Hotrun

/-! **The last ages pass in order along the long full arm before a hot date.** The arm is followed back to a date at which a cell of
it is far below the last ages (`hot_run`), and from there to the last date f at which that cell is 50000 Q ages below the last one.
From f+1 on all cells are arm cells over stopAt (`line_by`), their ages differ by at most Q, so 1000 upper dwells later no cell is at
U-2 yet and `Wave` holds for want of a late cell; `Rowful.step` takes it from date to date. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o z : ℤ} {a N n m r h i : ℕ} {D : Bool} {lo : Time}

theorem Wave.part (W : Wave j z a N D) (rn : r+n ≤ N) : Wave j z (a+r) n D := by
  have up : ∀ i m, tArm j z (a+r) n D i m → tArm j z a N D i (r+m) := fun i m x =>
    ⟨x.1,by have := x.2.1; omega,by have := x.2.2; rwa [date_shift] at this⟩
  refine ⟨fun i m iQ x y => ⟨y,?_⟩,fun i m iQ x e w y => ?_,fun i m x => ?_⟩
  · have := (W.pass i (r+m) iQ ⟨up _ _ x.1,by have := x.2; rwa [date_shift] at this⟩ (up _ _ y)).2
    rwa [← date_shift] at this
  · unfold tAge at e ⊢
    unfold tWait at w
    rw [cell_shift] at e ⊢
    rw [date_shift] at w
    exact W.turn i (r+m) iQ (up _ _ x) e w (up _ _ y)
  · rw [cell_shift]
    exact W.cool i (r+m) (up _ _ x)

/-- **The last ages of a full arm pass in order**, if 1000 upper dwells after its start no cell is at the last two ages. -/
theorem Clean.wave_long (C : Clean j z a N) (F : fullArm j z a N D) (big : 1000*highN j.s ≤ N)
    (young : ∀ i, i < j.s.Q → tAge j z a D i (1000*highN j.s)+2 < j.s.U) : Wave j z (a+2*highN j.s) (N-2*highN j.s) D := by
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have C2 : Clean j z (a+2*highN j.s) (N-2*highN j.s) := C.part (by omega)
  have F2 : fullArm j z (a+2*highN j.s) (N-2*highN j.s) D := fun i iQ n nN => by rw [date_shift]; exact F i iQ _ (by omega)
  have cool : ∀ M, M ≤ N-2*highN j.s → ∀ i n, tArm j z (a+2*highN j.s) M D i n → (cellAt j z (a+2*highN j.s) D i n).frozen.val = 0 := by
    intro M MN i n x
    rw [cell_shift]
    exact C.arm_pins F x.1 (by omega) (by have := x.2.1; omega)
  suffices key : ∀ M, 998*highN j.s ≤ M → M ≤ N-2*highN j.s → Wave j z (a+2*highN j.s) M D from key _ (by omega) le_rfl
  intro M late
  induction M, late using Nat.le_induction with
  | base =>
    intro MN
    have low : ∀ i n, tArm j z (a+2*highN j.s) (998*highN j.s) D i n → tAge j z (a+2*highN j.s) D i n+2 < j.s.U := by
      intro i n x
      obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) x.1
      have g := C2.watched.arm_ages (D := D) x.2.1 MN k0 kQ fun q _ qm => F2 i x.1 q (by omega)
      have y := young i x.1
      unfold tAge at y ⊢
      rw [show 1000*highN j.s = 2*highN j.s+998*highN j.s by omega,← cell_shift] at y
      unfold cellAt at y ⊢
      omega
    refine ⟨fun i n _ x _ => ?_,fun i n _ x e _ _ => ?_,cool _ MN⟩
    · exfalso
      have := low i n x.1
      have l : tAge j z (a+2*highN j.s) D i n+1 = j.s.U ∨ (tAge j z (a+2*highN j.s) D i n+2 = j.s.U ∧ _) := x.2
      omega
    · have := low _ n x
      omega
  | succ M late ih =>
    intro MN
    have R : Rowful j z (a+2*highN j.s) M (2*highN j.s) D :=
      ⟨fun i n iQ nM => C2.sight_clear D i n iQ (by omega),fun i n iQ nM _ => .inl ⟨iQ,nM,F2 i iQ n (by omega)⟩,fun i n iQ nM near =>
        ⟨fun _ _ => C2.arm_linked F2 iQ (by omega) (by omega),fun x _ => (Row.one ⟨x.1,nM,F2 i (by omega) n (by omega)⟩ x).elim,
          fun _ y => (Row.one ⟨iQ,nM,F2 (i+1) iQ n (by omega)⟩ y).elim⟩,
        fun i n iQ nM _ _ => congrArg Prod.fst (C2.arm_hue F2 (by omega) iQ (by omega))⟩
    exact R.step (ih (by omega)) (C2.part (m := 0) (n := M+1) (by omega)).watched le_rfl (by omega)

/-- The ages of a full arm differ by less than Q. -/
theorem Clean.arm_even (C : Clean j z a N) (F : fullArm j z a N D) (late : 269*highN j.s ≤ n) (nN : n ≤ N) {i i' : ℕ}
    (iQ : i < j.s.Q) (iQ' : i' < j.s.Q) : tAge j z a D i n ≤ tAge j z a D i' n+j.s.Q := by
  have key : ∀ i, i < j.s.Q → tAge j z a D i n ≤ tAge j z a D 0 n ∧ tAge j z a D 0 n ≤ tAge j z a D i n+i := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨le_rfl,le_rfl⟩
    | succ i ih =>
      intro iQ
      have h1 := ih (by omega)
      have h2 := C.arm_linked F iQ late nN
      omega
  have h1 := key i iQ
  have h2 := key i' iQ'
  omega

/-- **The last ages of the arm before a hot date pass in order.** -/
theorem Clean.hot_wave (P : Clean j o a N) (A : armSites j o a N) (dry : j.rimClear o lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (ez : z = pt j o (sign D*j.s.Q)) (C : Clean j z a N)
    (late : bareN j+1000*(j.s.Q*highN j.s) ≤ h) (hN : h ≤ N) {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (on : arm j (pt j z k) (date a h)) (ng : ¬seedAt j (pt j z k) (date a h)) (ad : rawAt j (pt j z k) (date a h) = k+sign D*j.s.Q)
    (last : ageOf j (pt j z k) (date a h) = j.s.U-1) :
    Wave j z (a+(h-1000*(j.s.Q*highN j.s))+(467*(j.s.Q*highN j.s)-267*highN j.s-22*highN j.s)) (7*highN j.s+15*highN j.s) D := by
  have Q1 := (stages j.s).1
  have F := P.hot_full A dry l K wide ez C late hN k0 kQ on ng ad last
  obtain ⟨s,sh,aims,k₁,k10,k1Q,low₁⟩ := P.hot_run A dry l K wide ez C late hN k0 kQ on ng ad last
  have big := Nat.mul_le_mul_right (highN j.s) wide
  have H1 := highN_pos j
  have L1 := low_pos j.s
  have HL := low_high j.s
  have g := grow_place P.fund
  have g2 : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have rt0 := ratio j.s
  have rt := Nat.mul_le_mul_left j.s.Q (ratio j.s)
  have r1 : j.s.Q*(402*highN j.s) = 402*(j.s.Q*highN j.s) := by ring
  have r2 : j.s.Q*(403*lowN j.s) = 403*(j.s.Q*lowN j.s) := by ring
  rw [r1,r2] at rt
  obtain ⟨X,hX⟩ : ∃ X, X = j.s.Q*highN j.s := ⟨_,rfl⟩
  rw [← hX] at late F big rt sh aims ⊢
  obtain ⟨r,hr⟩ : ∃ r, r = h-1000*X := ⟨_,rfl⟩
  rw [← hr] at F ⊢
  have early : ∀ l : ℤ, 0 ≤ l → l < j.s.Q → ∀ m, h ≤ m+1000*X → m+533*X ≤ h → armAt j z D l (date a m) := fun l l0 lQ m m1 m2 => by
    obtain ⟨i',iQ',e'⟩ := spot_onto (j := j) l0 lQ D
    have x := F i' iQ' (m-r) (by omega)
    rwa [e',date_shift,show r+(m-r) = m by omega] at x
  -- the last date at which the cell of k₁ is 50000 Q ages below the last one
  have old : j.s.U-1 ≤ ageOf j (pt j z k₁) (date a r)+12000*j.s.Q := by
    have e : r+1000*X = h := by omega
    exact (C.part (m := r) (n := 1000*X) (by omega)).rowsites.old_start k0 kQ (by rw [date_shift,e]; exact aim_of on ad k0 kQ)
      (by rw [date_shift,e]; exact last) hX k10 k1Q
  obtain ⟨f,fr,all,st⟩ := run_start (P := fun i => j.s.U ≤ ageOf j (pt j z k₁) (date a i)+50000*j.s.Q) (n := r) (by omega)
  have S := C.rowsites k₁ k10 k1Q
  have sf : s < f := by
    by_contra! c
    have := all s c (by omega)
    change _ ≤ _ at this
    omega
  have low₂ : ageOf j (pt j z k₁) (date a (f-1))+50000*j.s.Q < j.s.U := not_le.mp (st.resolve_left (by omega))
  have at' : j.s.U ≤ ageOf j (pt j z k₁) (date a f)+50000*j.s.Q := all f le_rfl fr
  have far : s+533*X ≤ f := by
    have sp := S.speed (m := s) (n := f) (by omega) (by omega) fun i i1 i2 => (aims i i1 (by omega) k₁ k10 k1Q).1
    have t1 := tread_low (j.data (pt j z k₁) (date a f))
    have t2 := tread_high (j.data (pt j z k₁) (date a s))
    change (j.data (pt j z k₁) (date a s)).repair.age.val ≤ stopAt j.s at low₁
    change j.s.U ≤ (j.data (pt j z k₁) (date a f)).repair.age.val+50000*j.s.Q at at'
    have gap : tread (j.data (pt j z k₁) (date a s))+1+1000000*j.s.Q ≤ tread (j.data (pt j z k₁) (date a f)) := by omega
    have mul := Nat.mul_le_mul_left (lowN j.s) gap
    have r3 : lowN j.s*(tread (j.data (pt j z k₁) (date a s))+1+1000000*j.s.Q) =
        lowN j.s*(tread (j.data (pt j z k₁) (date a s))+1)+1000000*(j.s.Q*lowN j.s) := by ring
    rw [r3] at mul
    omega
  -- from f on the row is a full arm
  have aimf (l : ℤ) (l0 : 0 ≤ l) (lQ : l < j.s.Q) (i : ℕ) (fi : f ≤ i) (ih : i+533*X ≤ h) : arm j (pt j z l) (date a i) :=
    (aims i (by omega) ih l l0 lQ).1
  have ages (l : ℤ) (l0 : 0 ≤ l) (lQ : l < j.s.Q) : stopAt j.s < ageOf j (pt j z l) (date a f) := by
    have C3 : Clean j z (a+(f-533*X)) (533*X) := C.part (by omega)
    have e : date (a+(f-533*X)) (533*X) = date a f := by rw [date_shift]; congr 1; omega
    obtain ⟨_,_,_,i,_,iN,_,_,old⟩ := C3.rowsites.line_by (c := 50000*j.s.Q) (n := 533*X) (m := 0) (by rw [← hX]; omega) le_rfl
      (by rw [e]; exact aims f (by omega) (by omega) k₁ k10 k1Q) (by rw [e]; omega) (by omega) k10 k1Q l0 lQ (by rw [← hX]; omega)
    rw [date_shift] at old
    have := ((C.rowsites l l0 lQ).keeps (m := f-533*X+i) (n := f) (by omega) (by omega) fun q q1 q2 =>
      (aims q (by omega) (by omega) l l0 lQ).1).2
    omega
  have FF : fullArm j z (a+f) (h-533*X-f) D := by
    intro i iQ n nN
    obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iQ
    have T := C.rowsites _ l0 lQ
    have x := early _ l0 lQ (h-533*X) (by omega) (by omega)
    have run : ∀ q, f+n ≤ q → q ≤ h-533*X → arm j (pt j z (spot j D i)) (date a q) := fun q q1 q2 =>
      aimf _ l0 lQ q (by omega) (by omega)
    rw [date_shift]
    refine ⟨(T.kind_keep (by omega) (by omega) run).trans x.1,(T.keeps (by omega) (by omega) run).1.trans x.2.1,?_⟩
    exact (ages _ l0 lQ).trans_le (T.keeps (m := f) (n := f+n) (by omega) (by omega) fun q q1 q2 => aimf _ l0 lQ q q1 (by omega)).2
  have CF : Clean j z (a+f) (h-533*X-f) := C.part (by omega)
  have W := CF.wave_long FF (by omega) fun i iQ => by
    obtain ⟨i₁,iQ₁,e₁⟩ := spot_onto (j := j) k10 k1Q D
    have ev := CF.arm_even FF (n := 1000*highN j.s) (by omega) (by omega) iQ iQ₁
    have sp := S.speed (m := f-1) (n := f+1000*highN j.s) (by omega) (by omega) fun q q1 q2 => (aims q (by omega) (by omega) k₁ k10 k1Q).1
    have t1 := tread_low (j.data (pt j z k₁) (date a (f+1000*highN j.s)))
    have t2 := tread_high (j.data (pt j z k₁) (date a (f-1)))
    have a1 : tAge j z (a+f) D i₁ (1000*highN j.s) = (j.data (pt j z k₁) (date a (f+1000*highN j.s))).repair.age.val := by
      unfold tAge cellAt
      rw [date_shift,e₁]
      rfl
    change (j.data (pt j z k₁) (date a (f-1))).repair.age.val+50000*j.s.Q < j.s.U at low₂
    by_contra! no
    have gap : tread (j.data (pt j z k₁) (date a (f-1)))+1+2000 ≤ tread (j.data (pt j z k₁) (date a (f+1000*highN j.s))) := by omega
    have mul := Nat.mul_le_mul_left (lowN j.s) gap
    have r3 : lowN j.s*(tread (j.data (pt j z k₁) (date a (f-1)))+1+2000) =
        lowN j.s*(tread (j.data (pt j z k₁) (date a (f-1)))+1)+2000*lowN j.s := by ring
    rw [r3] at mul
    omega
  have W' := W.part (r := r+(467*X-267*highN j.s-22*highN j.s)-(f+2*highN j.s)) (n := 7*highN j.s+15*highN j.s) (by omega)
  rwa [show a+f+2*highN j.s+(r+(467*X-267*highN j.s-22*highN j.s)-(f+2*highN j.s)) = a+r+(467*X-267*highN j.s-22*highN j.s) by omega] at W'

end
end Gacs.Paper.SteadyBirth
