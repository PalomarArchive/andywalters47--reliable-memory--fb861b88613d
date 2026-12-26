module

public import Bind22.EarlyFeedD
public import Bind22.PaceFastA
public import Bind22.PaceFastC
public import Bind22.TollEndD
public import Bind22.WallWorn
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

/-! The quiet stretch of a band at an end of the row whose last 22 pitches stand linked at the start. The marks are the
first losses of the other pitches, at most 20. While n marks are open at most 20-n pitches are empty before the collapse,
and at most 42-n after it. The proof is written once for both ends: φ sends our pitch to the pitch of the account. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R i : ℤ} {s : ℝ} {M : ℤ → ℝ → Prop} {D₀ : ℤ → ℝ → ℝ → Prop}

theorem stubMarks_first (hi : i ∈ stubMarks L R s M D₀) : FirstAt s M D₀ i (markDate s M D₀ i) := by
  have ex := (Finset.mem_filter.mp hi).2
  unfold markDate
  rw [dite_eq_left ex]
  exact ex.choose_spec

theorem stubMarks_low (hi : i ∈ stubMarks L R s M D₀) : L ≤ i ∧ i < R-22 :=
  Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
end
end Gacs.Paper.Frontier.Front

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n P : ℕ} {a b c g o s t u v w x z E T F : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (gs : g+133*j.s.high ≤ s)
include q f init big clear seen Td clean calm gd old gs

/-- The quiet stretch from an account of the losses, for either end. -/
theorem Urgent.quiet_stub_core {Lz Rz : ℤ} {φ : ℕ → ℤ} {Mz : ℤ → ℝ → Prop} {Dz : ℤ → ℝ → ℝ → Prop}
    {Az : ℤ → ℝ → ℕ} {Z : ℝ} (hP : 2536 ≤ P) (P2600 : P ≤ 2600) (inj : Function.Injective φ)
    (bandφ : ∀ k, r.L ≤ k → k < r.R → Lz ≤ φ k ∧ φ k < Rz)
    (memφ : ∀ k, k < r.R → ∀ u : Time, Mz (φ k) (u:ℝ) ↔ member j.A (Seventeen.baseAt j.A e.y k) u)
    (lostφ : ∀ {k : ℕ} {t o : Time}, e.CentreLoss r v T k t o → g < o → Dz (φ k) (t:ℝ) (o:ℝ))
    (ofD : ∀ {n : ℤ} {t w : ℝ}, Dz n t w → ∃ (k : ℕ) (t' o : Time), n = φ k ∧ w = o ∧ e.CentreLoss r v T k t' o ∧ g < o)
    (lastφ : ∃ k, r.L ≤ k ∧ k < r.R ∧ φ k = Rz-1) (sizeZ : Rz ≤ Lz+42)
    (acc : Front.StubAccount Lz Rz (j.s.high:ℝ) (s:ℝ) (E:ℝ) Mz Dz Az Z)
    (edge : r.L = 0 ∨ r.R = j.s.Q) (shape : e.Brim r)
    (offc : ∀ k, r.L ≤ k → k < r.R → ¬Control.midway j.s (k:ℤ))
    (FE : F+29300*j.s.high ≤ E) (ET : E ≤ T) (span : F ≤ s+3050000*j.s.high)
    (dry : e.settledMid r s F) (rim : ¬j.RimLate e.y s F)
    (room : (s:ℝ)+47*j.s.high+(Front.due'' P 20 22 20 0:ℝ)*j.s.high ≤ F) :
    ∃ x : ℝ, (s:ℝ)+47*j.s.high ≤ x ∧ x+276100*j.s.high ≤ F ∧
      ∀ w, e.lostDate r v T g w → x < w → x+276100*j.s.high < w := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have hp : (0:ℝ) < j.s.high := NNReal.coe_pos.mpr pos
  have FE' : (F:ℝ)+29300*j.s.high ≤ E := by exact_mod_cast real_le.mp FE
  have FT : F ≤ T := (le_self_add.trans FE).trans ET
  have ds : dawn j v ≤ s := le_self_add.trans (gd.trans (le_self_add.trans gs))
  have gs' : g ≤ s := le_self_add.trans gs
  have lossiff (w : ℝ) : (∃ n t, Dz n t w) ↔ e.lostDate r v T g w := by
    constructor
    · rintro ⟨n,t,d⟩
      obtain ⟨k,t',o,-,rfl,h,gw⟩ := ofD d
      exact ⟨o,rfl,k,t',h,gw⟩
    rintro ⟨o,rfl,k,t,h,gw⟩
    exact ⟨φ k,t,lostφ h gw⟩
  have band : ∀ {n : ℤ} {t w : ℝ}, Dz n t w → Lz ≤ n ∧ n < Rz := by
    intro n t w d
    obtain ⟨k,t',o,rfl,rfl,h,-⟩ := ofD d
    exact bandφ k h.lo h.hi
  have gone : ∀ {n : ℤ} {t w : ℝ}, Dz n t w → ¬Mz n w := by
    intro n t w d mem
    obtain ⟨k,t',o,rfl,rfl,h,-⟩ := ofD d
    exact h.gone ((memφ k h.hi o).mp mem)
  -- an open mark stands
  have stands {n : ℤ} {x : Time} (hn : n ∈ Front.stubMarks Lz Rz (s:ℝ) Mz Dz) (sx : s ≤ x)
      (xD : (x:ℝ) < Front.markDate (s:ℝ) Mz Dz n) :
      ∃ k, r.L ≤ k ∧ k < r.R ∧ φ k = n ∧ member j.A (Seventeen.baseAt j.A e.y k) x := by
    obtain ⟨⟨t,d⟩,-,all⟩ := Front.stubMarks_first hn
    obtain ⟨k,t',o,rfl,-,h,-⟩ := ofD d
    exact ⟨k,h.lo,h.hi,rfl,(memφ k h.hi x).mp (all x (real_le.mp sx) xD)⟩
  -- the empty pitches and the open marks
  have count {x : Time} (sx : s ≤ x) (U : ℤ) (low : Rz-22 ≤ U) (cover : ∀ k ∈ e.bare r x, φ k < U) :
      (e.bare r x).card+((Front.stubMarks Lz Rz (s:ℝ) Mz Dz).filter
        ((x:ℝ) < Front.markDate (s:ℝ) Mz Dz ·)).card ≤ (U-Lz).toNat := by
    rw [←Finset.card_image_of_injective _ inj,←Finset.card_union_of_disjoint,←Int.card_Ico]
    · refine Finset.card_le_card fun n hn => ?_
      rcases Finset.mem_union.mp hn with hn|hn
      · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hb,-⟩ := Finset.mem_filter.mp (show k ∈ e.bare r x from hk)
        obtain ⟨lk,kr⟩ := Finset.mem_Ico.mp hb
        exact Finset.mem_Ico.mpr ⟨(bandφ k lk kr).1,cover k hk⟩
      have := Front.stubMarks_low (Finset.mem_filter.mp hn).1
      exact Finset.mem_Ico.mpr ⟨this.1,by omega⟩
    refine Finset.disjoint_left.mpr fun n hn hn' => ?_
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hm,xD⟩ := Finset.mem_filter.mp hn'
    obtain ⟨k',-,-,eq,mem⟩ := stands hm sx xD
    obtain rfl := inj eq
    exact (Finset.mem_filter.mp (show k' ∈ e.bare r x from hk)).2 mem
  have least' {x : Time} {w : ℝ} (sx : s ≤ x) (wF : w ≤ F)
      (min₀ : ∀ w', (∃ n t, Dz n t w') → (x:ℝ) < w' → w ≤ w') (n : ℕ) (z : Time) (ln : r.L ≤ n) (nr : n < r.R)
      (fz : e.falls n x z) : w ≤ z := by
    by_contra! zw
    have xz : x < z := by
      obtain ⟨-,-,c',xc,cz,-⟩ := fz
      exact xc.trans_lt cz
    have zT : z ≤ T := (real_le.mpr (zw.le.trans wF)).trans FT
    have lz := q.lost_of_falls_w f init big Td calm gd old ln nr (lt_of_le_of_lt (gs'.trans sx) xz) zT
      (fz.back (ds.trans sx))
    exact absurd (min₀ _ ((lossiff _).mpr lz) (real_lt.mp xz)) (not_le.mpr zw)
  have res := Front.quiet_before'' (P:=P) (N:=20) (Far:=22) (Loss:=fun w => ∃ n t, Dz n t w)
    (Worn:=e.wornReal r v) (I:=Front.stubMarks Lz Rz (s:ℝ) Mz Dz) (D:=Front.markDate (s:ℝ) Mz Dz) (Z:=Z)
    (h:=(j.s.high:ℝ)) (s₀:=(s:ℝ)+47*j.s.high) (T:=(F:ℝ)) hp
    (by simp only [lossiff]; exact first_date e r v T g F) ?fast ?near₁ P2600 (Front.stubMarks_card sizeZ) le_rfl
    ?near₀ ?late ?own
    (q.worn_few f init big clear edge seen (dusk_room55 j v) (real_le.mp (FT.trans Td))
      (by have := real_le.mp span; push_cast at this; linarith))
    (q.worn_apart f init big clear edge seen (dusk_room55 j v) (real_le.mp (FT.trans Td))) room
  case near₀ =>
    intro w lw sw wF
    exact Front.stub_near (M:=Mz) (D₀:=Dz) (A:=Az) hp band gone acc.toll acc.stub FE' w lw (by linarith) wF
  case near₁ =>
    rintro w ⟨n,t,d⟩ sw Zw wF
    exact acc.after d (by linarith) Zw (by linarith)
  case own =>
    intro w ww sw wF
    obtain ⟨o,rfl,k,t,h,gw,mem⟩ := q.worn_first f init big Td gd old gs ww (by linarith) (wF.trans (real_le.mp FT))
    refine Front.stub_own (M:=Mz) (D₀:=Dz) hp band gone acc.stub (by linarith) (n:=φ k) ⟨⟨(t:ℝ),lostφ h gw⟩,by linarith,fun u su uo => ?_⟩ wF
    obtain ⟨u,rfl⟩ := real_date su
    exact (memφ k h.hi u).mpr (mem u (ds.trans (real_le.mpr su)) (real_lt.mpr uo))
  case late =>
    intro x w sx xZ lw xw wF min₀ slow
    obtain ⟨o,rfl,k,t,h,gw⟩ := (lossiff w).mp lw
    obtain ⟨x,rfl⟩ := real_date (g:=s) (by linarith : (s:ℝ) ≤ x)
    have sx' : s ≤ x := real_le.mpr (by linarith)
    have sx47 : s+47*j.s.high ≤ x := real_le.mpr (by push_cast; linarith)
    have xo : x < o := real_lt.mpr xw
    have oF : o ≤ F := real_le.mpr wF
    have oT : o ≤ T := oF.trans FT
    have hw : o ≤ v+60000000*j.s.high := oT.trans (Td.trans (dusk_room55 j v))
    have lk := h.lo
    have kr := h.hi
    have bad : e.falls k x o := ⟨h.switch,h.gone,max t x,le_max_right _ _,max_lt h.act.before xo,fun u hu => by
      have same : j.A.h (Seventeen.baseAt j.A e.y k) u = j.A.h (Seventeen.baseAt j.A e.y k) t :=
        h.act.held u ((le_max_left _ _).trans hu.1) hu.2
      unfold member
      rw [same]
      exact h.live⟩
    have few := count sx' (Rz-22) le_rfl fun k hk => by
      obtain ⟨hb,empty⟩ := Finset.mem_filter.mp (show k ∈ e.bare r x from hk)
      obtain ⟨lk',kr'⟩ := Finset.mem_Ico.mp hb
      by_contra! near
      exact empty ((memφ k kr' x).mp (acc.stand (φ k) (bandφ k lk' kr').1 (bandφ k lk' kr').2 (by omega) x
        (by linarith) (by linarith) (by linarith)))
    obtain ⟨n₀,hn⟩ : ∃ n₀, n₀ = ((Front.stubMarks Lz Rz (s:ℝ) Mz Dz).filter
        ((x:ℝ) < Front.markDate (s:ℝ) Mz Dz ·)).card := ⟨_,rfl⟩
    rw [←hn] at slow few
    obtain ⟨N₀,hN⟩ : ∃ N₀, N₀ = 20-n₀ := ⟨_,rfl⟩
    have few' : (e.bare r x).card ≤ N₀ := by omega
    have long : pace' j P x N₀+4001*j.s.high ≤ o := by
      apply real_le.mpr
      have e₁ : (Front.seat' P 20 n₀:ℝ) = (P:ℝ)*(N₀:ℝ)+4001 := by
        unfold Front.seat'
        rw [←hN]
        push_cast
        ring
      rw [e₁] at slow
      unfold pace'
      push_cast
      linarith
    have out : e.heldFlanks r c o := fun n fl z y => seen n fl z ⟨y.1,y.2.trans (oT.trans Td)⟩
    exact ⟨o,rfl,q.brim_worn_clear hP f init big shape hw out ((dawn_late j v).trans (ds.trans sx')) few' lk kr bad
        (least' sx' wF min₀) (fun c' b' xc bo => dry c' b' (sx'.trans xc) (bo.trans oF)) (offc _ lk kr) long
        (clean.shorter ((eve_dawn_w j v).trans (ds.trans sx')) oT) (fun h => rim (h.wider sx' oF))⟩
  case fast =>
    intro x w sx Zx lw xw wF min₀
    refine Front.fast_of_end (ρ:=fun x => (Front.refit' P 20 22 ((Front.stubMarks Lz Rz (s:ℝ) Mz Dz).filter
      (x < Front.markDate (s:ℝ) Mz Dz ·)).card:ℝ)) hp (by linarith) (fun w lw => lw) acc.date ?_ x w (by linarith) Zx lw
      xw wF min₀
    intro x w sx Zx lw xw wF min₀ slow
    refine ⟨Nat.cast_nonneg _,?_⟩
    obtain ⟨x,rfl⟩ := real_date sx
    have sx' : s ≤ x := real_le.mpr sx
    obtain ⟨n₀,hn⟩ : ∃ n₀, n₀ = ((Front.stubMarks Lz Rz (s:ℝ) Mz Dz).filter
        ((x:ℝ) < Front.markDate (s:ℝ) Mz Dz ·)).card := ⟨_,rfl⟩
    rw [←hn] at slow ⊢
    have few := count sx' Rz (by omega) fun k hk => by
      obtain ⟨hb,-⟩ := Finset.mem_filter.mp (show k ∈ e.bare r x from hk)
      obtain ⟨lk',kr'⟩ := Finset.mem_Ico.mp hb
      exact (bandφ k lk' kr').2
    rw [←hn] at few
    have few' : (e.bare r x).card ≤ 20-n₀+22 := by omega
    let y : Time := x+((Front.refit' P 20 22 n₀:ℕ):Time)*j.s.high
    have yr : (y:ℝ) = (x:ℝ)+(Front.refit' P 20 22 n₀:ℝ)*j.s.high := by
      change ((x+((Front.refit' P 20 22 n₀:ℕ):Time)*j.s.high:Time):ℝ) = _
      push_cast
      rfl
    rw [←yr] at slow ⊢
    have yF : y ≤ F := real_le.mpr (slow.le.trans wF)
    have yT : y ≤ T := yF.trans FT
    obtain ⟨E₀,hE⟩ : ∃ E₀, E₀ = 20-n₀+22 := ⟨_,rfl⟩
    rw [←hE] at few'
    have rf : Front.refit' P 20 22 n₀ = P*E₀+100 := by unfold Front.refit'; rw [hE]
    have long : pace' j P x E₀ ≤ y := by
      apply real_le.mpr
      rw [yr,rf]
      unfold pace'
      push_cast
      nlinarith [mul_pos (show (0:ℝ) < 100 by norm_num) hp]
    have out : e.heldFlanks r c y := fun n fl z a => seen n fl z ⟨a.1,a.2.trans (yT.trans Td)⟩
    have whole := q.brim_full_sharp' hP f init big shape (yT.trans (Td.trans (dusk_room55 j v))) out
      ((dawn_late j v).trans (ds.trans sx')) few' long
      (fun n ln nr ⟨z,hz,fz⟩ => absurd (least' sx' wF min₀ n z ln nr fz) (not_le.mpr ((real_le.mp hz.2).trans_lt slow)))
      (clean.shorter ((eve_dawn_w j v).trans (ds.trans sx')) yT) (fun h => rim (h.wider sx' yF))
    obtain ⟨k,lk,kr,eq⟩ := lastφ
    rw [←eq]
    exact (memφ k kr y).mpr (whole y ⟨long,le_rfl⟩ k (kr.trans_le r.inside))
  obtain ⟨x,sx,xF,none⟩ := res
  exact ⟨x,sx,xF,fun w lw xw => none w ((lossiff w).mpr lw) xw⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
