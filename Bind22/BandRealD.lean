module

public import Bind22.BandRealC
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

/-! The band of an opening at the right end of the row: its births come from the left neighbour, a refill within 21
pitches of the lip is tied through to the lip, a member open on the left for 267 dwells has 21 linked pitches on its right
for 4 dwells. With `Front.band_ties` every stay is tied to an end, once the members that stood far from the lip at the
start are tied to an end there. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir : Bool}

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (lends : j.Lends)
include q f init big clear seen Td clean calm gd old lends

omit clear seen clean lends in
/-- A band member away later was lost in between. -/
theorem Urgent.band_gone (gs : g ≤ s) (ET : E ≤ T) {n : ℤ} {y z : ℝ} (Ln : (r.L:ℤ) ≤ n) (nR : n < r.R)
    (sy : (s:ℝ) ≤ y) (yz : y ≤ z) (zE : z ≤ E) (live : e.WMem_w n y) (gone : ¬e.WMem_w n z) :
    ∃ t w, e.CentreLost r v T g n t w ∧ y < w ∧ w ≤ z := by
  have ins := r.inside
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat,by omega⟩
  have on : k < j.s.Q := by omega
  obtain ⟨y,rfl⟩ := real_date sy
  obtain ⟨z,rfl⟩ := real_date yz
  have sy' : s ≤ y := by exact_mod_cast sy
  have yz' : y ≤ z := by exact_mod_cast yz
  have zE' : z ≤ E := by exact_mod_cast zE
  obtain ⟨t,w,h,yw,wz,-⟩ := q.wall_loss_between_w f init big Td calm gd old (k:=k) (by omega) (by omega)
    (gs.trans sy') yz' (zE'.trans ET) ((wmem_iff_w on).mp live) (fun m => gone ((wmem_iff_w on).mpr m))
  exact ⟨t,w,⟨k,t,w,rfl,rfl,rfl,h,lt_of_le_of_lt (gs.trans sy') yw⟩,by exact_mod_cast yw,by exact_mod_cast wz⟩

/-- The births of a band at the right end of the row come from the left neighbour, and a refill within 21 pitches of
the lip is tied through to the lip. -/
theorem Urgent.band_kids_right (hR : r.R = j.s.Q) (size : r.R ≤ r.L+42) (gs : g+133*j.s.high ≤ s)
    (ET : E+71*j.s.high ≤ T) (W : Front.World (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (g:ℝ) (T:ℝ) e.WMem_w e.WTie_w (e.CentreLost r v T g) Ev) :
    Front.LeftKids (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w := by
  have ins := r.inside
  have wideQ : 210 ≤ j.s.Q := (stages j.s).1
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  constructor
  · intro x o z Lx xR so oz zE no live
    obtain ⟨F,hF⟩ : ∃ F, F = E+31*j.s.high := ⟨_,rfl⟩
    have FT : F+40*j.s.high ≤ T := by
      rw [hF]; exact le_trans (le_of_eq (by ring)) ET
    have EF : (E:ℝ)+31*j.s.high = F := by rw [hF]; push_cast; ring
    obtain ⟨b',ob,bz,run,new,side⟩ := q.wall_born_at_w f init big Td gd gs FT Lx xR so oz
      (by linarith) no live
    refine ⟨b',ob,bz,run,new,?_⟩
    rcases side with h|h
    · obtain ⟨tie,u,ub,all⟩ := q.wall_firm_w f init big clear seen Td clean calm gd old lends gs FT Lx xR (by linarith)
        (by linarith) h
      simp only [tieOf,kinOf,Bool.false_eq_true,ite_false] at tie all
      exact ⟨tie,fun _ => ⟨u,ub,fun v a b _ => all v a b⟩⟩
    obtain ⟨k,u,x',rfl,rfl,h⟩ := h
    have sx : s ≤ x' := by exact_mod_cast so.trans ob.le
    have xE : x' ≤ E := by exact_mod_cast bz.trans zE
    have ET' : E ≤ T := le_self_add.trans ET
    exact Bool.noConfusion (q.donor_left f clear seen Td clean gd (k:=k) (by omega) (gs.trans sx) (xE.trans ET') h
      (by omega))
  intro x o y z Lx xR close so oy yz zE no stay u yu uz
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat,by omega⟩
  obtain ⟨o,rfl⟩ := real_date so
  obtain ⟨y,rfl⟩ := real_date oy
  obtain ⟨z,rfl⟩ := real_date yz
  obtain ⟨u,rfl⟩ := real_date yu
  have so' : s ≤ o := by exact_mod_cast so
  have zE' : z ≤ E := by exact_mod_cast zE
  have ET' : E+40*j.s.high ≤ T := (stride (by norm_num) E).trans ET
  exact q.near_left f init big clear seen Td clean calm gd old lends W (fun h => h) ins le_rfl (k:=k) (o:=o)
    (s:=y) (E:=z) (by omega) (by omega) (by omega) (by omega) (gs.trans so') (by exact_mod_cast oy)
    (by exact_mod_cast yz) (by exact_mod_cast zE'.trans (le_self_add.trans ET'))
    ((add_le_add_left zE' _).trans ET') (fun h => no ((wmem_iff_w (by omega)).mpr h)) (fun u hu =>
      (wmem_iff_w (by omega)).mp (stay u (by exact_mod_cast hu.1) (by exact_mod_cast hu.2)))
    u ⟨by exact_mod_cast yu,by exact_mod_cast uz⟩

/-- A member of a band at the right end of the row that is open on the left for 267 dwells has 21 linked pitches on its
right for 4 dwells, when the refills of the band are tied to the lip and its old members far from the lip to an end. -/
theorem Urgent.band_bare_right {s₀ : Time} (hR : r.R = j.s.Q) (gs : g+133*j.s.high ≤ s₀) (ET : E+71*j.s.high ≤ T)
    (room : (s₀:ℝ)+3*j.s.high ≤ E)
    (W : Front.World (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (g:ℝ) (T:ℝ) e.WMem_w e.WTie_w (e.CentreLost r v T g) Ev)
    (K : Front.LeftKids (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s₀:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (A : Front.Rooted (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s₀:ℝ) e.WMem_w e.WTie_w)
    {n : ℤ} {c' : ℝ} (Ln : (r.L:ℤ) ≤ n) (nR : n < r.R) (sc : (s₀:ℝ)+200*j.s.high ≤ c')
    (cE : c'+271*j.s.high ≤ E) (stay : ∀ u, c' ≤ u → u ≤ c'+271*j.s.high → e.WMem_w n u)
    (bare : ∀ u, c' ≤ u → u ≤ c'+267*j.s.high → ¬e.WTie_w n u) :
    ∃ z, c' ≤ z ∧ z ≤ c'+267*j.s.high ∧ ∀ u, z ≤ u → u ≤ z+4*j.s.high → ∀ m, n < m → m ≤ n+21 → m ≤ r.R →
      e.WTie_w m u := by
  have ins := r.inside
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  have ET' : E ≤ T := le_self_add.trans ET
  have gs' : g ≤ s₀ := le_self_add.trans gs
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat,by omega⟩
  have on : k < j.s.Q := by omega
  obtain ⟨c',rfl⟩ := real_date (g:=s₀) (z:=c') (by linarith)
  have sc' : s₀+200*j.s.high ≤ c' := by exact_mod_cast sc
  have s₀c : s₀ ≤ c' := le_self_add.trans sc'
  have cE' : c'+271*j.s.high ≤ E := by exact_mod_cast cE
  have here (u : Time) (hu : u ∈ Set.Icc c' (c'+271*j.s.high)) : member j.A (Seventeen.baseAt j.A e.y k) u :=
    (wmem_iff_w on).mp (stay u (by exact_mod_cast hu.1) (by exact_mod_cast hu.2))
  have kpos : 0 < k := by
    by_contra zero
    obtain rfl : k = 0 := by omega
    exact bare c' le_rfl (by linarith) (wtie_zero_w.mpr (here c' ⟨le_rfl,le_self_add⟩))
  obtain ⟨z,hz,deep⟩ := q.band_deep (side:=false) f init big clear seen Td clean gd on
    (by simpa only [onward,Bool.false_eq_true,ite_false] using kpos) (gs'.trans s₀c) (cE'.trans ET') here
    (fun u hu both => bare u (by exact_mod_cast hu.1) (by
      have : (u:ℝ) ≤ (c'+267*j.s.high:Time) := by exact_mod_cast hu.2
      push_cast at this
      linarith) ((wtie_left_w on).mpr ⟨here u ⟨hu.1,hu.2.trans (stride (by norm_num) c')⟩,fun _ => both⟩))
  have deep' : 21 < depthAt j.A (Seventeen.baseAt j.A e.y k) z true := deep
  have zc : z ≤ c'+271*j.s.high := hz.2.trans (stride (by norm_num) c')
  have mz := here z ⟨hz.1,zc⟩
  have zT : z ≤ T := (zc.trans cE').trans ET'
  have g130 : g+130*j.s.high ≤ z := (stride (by norm_num) g).trans (gs.trans (s₀c.trans hz.1))
  have lo : g+((20+1:ℕ):Time)*(2*j.s.high) ≤ z := by
    refine le_trans ?_ g130
    rw [←mul_assoc]
    exact stride (by norm_num) g
  have room' := q.deep_room_w f init big clear seen Td clean gd lends 20 k z on lo zT mz deep'
  simp only [roomy_w,ite_true] at room'
  have back : g+((21:ℕ):Time)*(6*j.s.high) ≤ z := by
    refine le_trans ?_ g130
    rw [←mul_assoc]
    exact stride (by norm_num) g
  obtain ⟨cc,hc⟩ := q.wall_right_dates_w (r:=r) f init big clear seen Td clean gd lends (Q:=k+21) (by omega) 21 k z rfl
    back zT mz deep'
  obtain ⟨r₀,rz,zr,mr⟩ := q.raw_far (dir:=true) f init big clear seen Td clean gd lends 21 k z on lo zT mz deep'
  simp only [Support.walk,ite_true] at mr
  let C : ℤ → ℝ := fun m => cc (m-1).toNat
  have Cin (m : ℕ) : C ((m:ℤ)+1) = cc m := by simp only [C]; congr 2; omega
  have row := W.deep_row K @A (q.wall_slow_w f init big clear seen Td clean gd (s:=s₀) gs')
    (fun a b c d e' f' g' => q.band_gone f init big Td calm gd old gs' ET' a b c d e' f' g')
    (by exact_mod_cast gs') (by exact_mod_cast ET') room (n:=(k:ℤ)) (c:=(c':ℝ)) (z:=(z:ℝ)) (r:=(r₀:ℝ)) Ln
    (by omega) sc cE stay bare (by exact_mod_cast hz.1) (by
      have : (z:ℝ) ≤ (c'+266*j.s.high:Time) := by exact_mod_cast hz.2
      push_cast at this
      linarith) C (fun m l h' => ?_) (fun m l h' => ?_) ?_ (fun y t₁ w₁ l h' d cl cr => ?_) ?_
    (by exact_mod_cast rz) ?_
  · refine ⟨z,by exact_mod_cast hz.1,?_,fun u a b m p q' _ => row u a b m p q'⟩
    have : (z:ℝ) ≤ (c'+267*j.s.high:Time) := by exact_mod_cast hz.2.trans (stride (by norm_num) c')
    push_cast at this
    linarith
  · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = m'+1 := ⟨(m-1).toNat,by omega⟩
    rw [Cin]
    obtain ⟨x₁,x₂,x₃,-,-⟩ := hc m (by omega) (by omega)
    exact ⟨(wtie_iff_w (by omega)).mpr x₁.1,by exact_mod_cast x₃⟩
  · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = m'+1 := ⟨(m-1).toNat,by omega⟩
    have e₁ : ((m:ℤ)+1+1) = ((m+1:ℕ):ℤ)+1 := by omega
    rw [e₁,Cin,Cin]
    obtain ⟨y₁,y₂⟩ := (hc m (by omega) (by omega)).2.2.2.2 (by omega)
    have y₂' : (cc m:ℝ) ≤ cc (m+1)+6*j.s.high := by exact_mod_cast y₂
    exact ⟨by exact_mod_cast y₁,y₂'⟩
  · rw [Cin]
    have := (hc k le_rfl (by omega)).2.2.2.1 rfl
    exact_mod_cast this
  · obtain ⟨m,t₂,w₂,rfl,rfl,rfl,loss',gw⟩ := d
    obtain ⟨m,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
    push_cast at cl cr
    rw [Cin] at cl cr
    obtain ⟨x₁,-⟩ := hc m (by omega) (by omega)
    exact x₁.2 loss' (by exact_mod_cast cl.le) (by exact_mod_cast cr)
  · have : (z:ℝ) ≤ (r₀+((21:ℕ):Time)*(2*j.s.high):Time) := by exact_mod_cast zr
    push_cast at this
    linarith
  have := (wmem_iff_w (e:=e) (z:=r₀) (k:=k+21) (by omega)).mpr mr
  push_cast at this
  exact this

/-- The ties of a band at the right end of the row. If the members that stood at 21 pitches or more from the lip at s₀
are tied to an end there, every stay from 50400 dwells after s on is tied through to one end. -/
theorem Urgent.band_right {s₀ : Time} (hR : r.R = j.s.Q) (size : r.R ≤ r.L+42) (gs : g+133*j.s.high ≤ s₀)
    (ss : s₀+200*j.s.high ≤ s) (ET : E+71*j.s.high ≤ T)
    (A : Front.Rooted (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s₀:ℝ) e.WMem_w e.WTie_w) :
    Front.Ties (r.L:ℤ) (r.R:ℤ) ((s:ℝ)+50400*j.s.high) (E:ℝ) e.WMem_w e.WTie_w := by
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  have ss' : (s₀:ℝ)+200*j.s.high ≤ s := by exact_mod_cast ss
  intro n y z Ln' nR' sy yz zE stay'
  have long : (s:ℝ)+50400*j.s.high ≤ E := sy.trans (yz.trans zE)
  have ET' : E ≤ T := le_self_add.trans ET
  have gs' : g ≤ s₀ := le_self_add.trans gs
  obtain ⟨Ev,W⟩ := q.wall_world_w f init big clear seen Td clean calm gd old
  have low : (g:ℝ) ≤ s₀ := by exact_mod_cast gs'
  have top : (E:ℝ) ≤ T := by exact_mod_cast ET'
  have K₀ := q.band_kids_right f init big clear seen Td clean calm gd old lends hR size gs ET W
  have A' : Front.Rooted (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) e.WMem_w e.WTie_w :=
    Front.Rooted.later W K₀ @A low top (by linarith) (s':=(s:ℝ)) (by linarith) (by linarith)
  have G₀ := q.wall_slow_w f init big clear seen Td clean gd (s:=s₀) gs'
  refine Front.band_ties W ⟨fun a b c d e' f' g' => K₀.born a b (by linarith) d e' f' g',
    fun a b c d e' f' g' h' i' => K₀.near a b c (by linarith) e' f' g' h' i'⟩ @A' (by linarith) top (by linarith)
    (by exact_mod_cast size) ⟨fun a b c d => G₀.late (by linarith) b c d⟩ ?_ Ln' nR' sy yz zE stay'
  intro n c' Ln nR sc cE stay bare
  exact q.band_bare_right f init big clear seen Td clean calm gd old lends hR gs ET (by linarith) W K₀ @A Ln nR
    (by linarith) cE stay bare
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
