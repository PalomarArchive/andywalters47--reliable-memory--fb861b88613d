module

public import Bind22.WallFrame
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

/-! A member with fewer than 21 pitches between it and the end of the row does not stay open on its other side for
267 dwells. With this the facts at the wall hold in both orientations. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (lends : j.Lends) (gs : g+133*j.s.high ≤ s) (ET : E+40*j.s.high ≤ T)
include q f init big clear seen Td clean gd lends

/-- A member of the row with fewer than 21 pitches behind it is linked on its other side within 267 dwells. -/
theorem Urgent.wall_purge_w (on : k < j.s.Q) (off : onward j.s k side) (short : ¬roomy_w j.s k (!side) 21)
    (gs : g+130*j.s.high ≤ s) (ET : s+271*j.s.high ≤ T)
    (stay : ∀ z ∈ Set.Icc s (s+271*j.s.high), member j.A (Seventeen.baseAt j.A e.y k) z) :
    ∃ z ∈ Set.Icc s (s+267*j.s.high), member j.A (Seventeen.baseAt j.A e.y (Support.walk side k 1)) z ∧
      j.contact (Seventeen.baseAt j.A e.y k) side z := by
  by_contra! bare
  have low : v+45560*j.s.high ≤ g := (stride (by norm_num) v).trans (le_self_add.trans gd)
  have gs' : g ≤ s := le_self_add.trans gs
  have Td' := Td.trans (dusk_room55 j v)
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) s (s+266*j.s.high) := ⟨j.ground,le_self_add,
    fun z hz => stay z ⟨hz.1,hz.2.trans (stride (by norm_num) s)⟩,
    fun z hz => (q.early_tests on (((stride (by norm_num) s).trans ET).trans Td')).check (.inl rfl)
      (low.trans (gs'.trans hz.1)) hz.2⟩
  obtain ⟨z,sz,zE,no⟩ := (actualPurge j).interrupt run.run le_rfl
  have zE : z ≤ s+266*j.s.high := zE
  have z₇ : z ≤ s+267*j.s.high := zE.trans (stride (by norm_num) s)
  have zT : z ≤ T := (z₇.trans (stride (by norm_num) s)).trans ET
  have zd := zT.trans Td
  have m : member j.A (Seventeen.baseAt j.A e.y k) z := stay z ⟨sz,z₇.trans (stride (by norm_num) s)⟩
  have live : (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).kind.live := by
    rw [show (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).kind = .member from m]; trivial
  have dz : dawn j v ≤ z := le_self_add.trans (gd.trans (gs'.trans sz))
  have inner : ¬endCell side (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) z)).toHead :=
    (q.wall_inner_w f clear seen Td clean on ((eve_dawn_w j v).trans dz) zT m side).mpr off
  have on' := walk_on_w on off
  have eq := beside_walk_w (j:=j) (x:=e.y) off
  have deep : delta < depthAt j.A (Seventeen.baseAt j.A e.y k) z (!side) := by
    by_contra! small
    refine no ⟨side,⟨live,fun h => ?_,?_⟩,.inl small⟩
    · have sib := paired_sibling h.1
      have test₁ := q.early_tests on' (zd.trans (dusk_room55 j v))
      have back : near j.A (Seventeen.baseAt j.A e.y (Support.walk side k 1)) (!side) = Seventeen.baseAt j.A e.y k := by
        rw [←eq,opposite_pitch]
      have claim := actual_peer (j:= !side) test₁ j.ground (j.protocol f).table (low.trans (gs'.trans sz)) le_rfl
        (q.old_young55 f init big on' zd)
      rw [back,Bool.not_not] at claim
      rw [eq] at sib
      have meet : j.contact (Seventeen.baseAt j.A e.y k) side z := by
        unfold contact
        rw [eq]
        exact sib
      exact bare z ⟨sz,z₇⟩ (claim m inner sib) meet
    intro h
    change protectedNow (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩) side at h
    rcases h with ⟨_,tip⟩|⟨ext,_⟩|⟨⟨k,g⟩,_⟩|⟨g,_⟩
    · exact inner tip
    · rw [show (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).kind = .member from m] at ext
      simp [Kind.extension] at ext
    · exact Kind.noConfusion (m.symm.trans g)
    exact Kind.noConfusion (m.symm.trans g)
  have lo : g+((20+1:ℕ):Time)*(2*j.s.high) ≤ z := by
    refine le_trans ?_ (gs.trans sz)
    rw [←mul_assoc]
    exact stride (by norm_num) g
  exact short (q.deep_room_w f init big clear seen Td clean gd lends 20 k z on lo zT m deep)

include calm old gs ET in
/-- The facts at the wall when the band reaches the right end of the row. -/
theorem Urgent.wall_at_w (hR : r.R = j.s.Q) : Front.WallEnd (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w
    (e.WBorn_w r s E true) := by
  have Qp := row_pos_w j
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  refine ⟨fun z => ?_,fun {n x} near₀ h => ?_,fun {n c'} Ln nR near₀ sc cE all => ?_⟩
  · obtain ⟨z,rfl⟩|neg := (le_total 0 z).imp (fun h => real_date (g:=0) (z:=z) (by simpa using h)) id
    · rw [hR,wtie_top_w Qp,show ((j.s.Q:ℤ)-1) = ((j.s.Q-1:ℕ):ℤ) by omega,wmem_iff_w (by omega)]
    rw [hR]
    unfold WTie_w WMem_w
    rw [ite_eq_right (by omega),ite_eq_left rfl]
    exact ⟨.inl,fun h => h.resolve_right (by omega)⟩
  · have := q.wall_shallow_w f init big clear seen Td clean calm gd old lends gs ET h
    simp only [ite_true] at this
    omega
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat,by omega⟩
  have on : k < j.s.Q := by omega
  obtain ⟨c',rfl⟩ := real_date sc
  have sc' : s ≤ c' := by exact_mod_cast sc
  have cE' : c'+271*j.s.high ≤ E := by exact_mod_cast cE
  have here (u : Time) (hu : u ∈ Set.Icc c' (c'+271*j.s.high)) : member j.A (Seventeen.baseAt j.A e.y k) u :=
    (wmem_iff_w on).mp (all u (by exact_mod_cast hu.1) (by exact_mod_cast hu.2))
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · exact ⟨c',le_rfl,by linarith,wtie_zero_w.mpr (here c' ⟨le_rfl,le_self_add⟩)⟩
  obtain ⟨z,hz,peer,meet⟩ := q.wall_purge_w (side:=false) f init big clear seen Td clean gd lends on pos
    (by simp only [roomy_w,Bool.not_false,ite_true]; omega) ((stride (by norm_num) g).trans (gs.trans sc'))
    (cE'.trans (le_self_add.trans ET)) here
  exact ⟨z,by exact_mod_cast hz.1,by exact_mod_cast hz.2,(wtie_left_w on).mpr
    ⟨here z ⟨hz.1,hz.2.trans (stride (by norm_num) c')⟩,fun _ => ⟨peer,meet⟩⟩⟩

include calm old gs ET in
/-- The facts at the wall when the band reaches the left end of the row, mirrored. -/
theorem Urgent.wall_at_flip_w (hL : r.L = 0) : Front.WallEnd (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (s:ℝ) (E:ℝ)
    (fun m => e.WMem_w (-m)) (fun m => e.WTie_w (1-m)) (fun m => e.WBorn_w r s E false (-m)) := by
  have Qp := row_pos_w j
  have ins := r.inside
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  refine ⟨fun z => ?_,fun {n x} near₀ h => ?_,fun {n c'} Ln nR near₀ sc cE all => ?_⟩
  · rw [hL]
    rw [show 1-(1-((0:ℕ):ℤ)) = 0 by simp,show -(1-((0:ℕ):ℤ)-1) = 0 by simp]
    unfold WTie_w WMem_w
    rw [ite_eq_left rfl]
    exact ⟨.inl,fun h => h.resolve_right (by omega)⟩
  · have := q.wall_shallow_w f init big clear seen Td clean calm gd old lends gs ET h
    simp only [Bool.false_eq_true,ite_false] at this
    omega
  obtain ⟨k,hk⟩ : ∃ k : ℕ, -n = k := ⟨(-n).toNat,by omega⟩
  have on : k < j.s.Q := by omega
  obtain ⟨c',rfl⟩ := real_date sc
  have sc' : s ≤ c' := by exact_mod_cast sc
  have cE' : c'+271*j.s.high ≤ E := by exact_mod_cast cE
  have here (u : Time) (hu : u ∈ Set.Icc c' (c'+271*j.s.high)) : member j.A (Seventeen.baseAt j.A e.y k) u := by
    have := all u (by exact_mod_cast hu.1) (by exact_mod_cast hu.2)
    simp only [hk] at this
    exact (wmem_iff_w on).mp this
  change ∃ u, (c':ℝ) ≤ u ∧ u ≤ c'+267*j.s.high ∧ e.WTie_w (1-n) u
  rw [show 1-n = (k:ℤ)+1 by omega]
  by_cases last : k+1 = j.s.Q
  · refine ⟨c',le_rfl,by linarith,?_⟩
    rw [show (k:ℤ)+1 = (j.s.Q:ℤ) by omega,wtie_top_w Qp,show j.s.Q-1 = k by omega]
    exact here c' ⟨le_rfl,le_self_add⟩
  obtain ⟨z,hz,peer,meet⟩ := q.wall_purge_w (side:=true) f init big clear seen Td clean gd lends on
    (show k+1 < j.s.Q by omega) (by simp only [roomy_w,Bool.not_true,Bool.false_eq_true,ite_false]; omega)
    ((stride (by norm_num) g).trans (gs.trans sc')) (cE'.trans (le_self_add.trans ET)) here
  exact ⟨z,by exact_mod_cast hz.1,by exact_mod_cast hz.2,(wtie_right_w on).mpr
    ⟨here z ⟨hz.1,hz.2.trans (stride (by norm_num) c')⟩,fun _ => ⟨peer,meet⟩⟩⟩
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
