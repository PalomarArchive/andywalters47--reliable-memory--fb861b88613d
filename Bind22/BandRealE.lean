module

public import Bind22.BandRealD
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

/-! The band of an opening at the left end of the row, read from right to left as `Urgent.wall_left` does: its births come
from the right neighbour, a refill within 21 pitches of the lip is tied through to the lip, a member open on the right
for 267 dwells has 21 linked pitches on its left for 4 dwells. With `Front.band_ties` every stay is tied to an end, once
the members that stood far from the lip at the start are tied to an end there. -/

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

/-- The births of a band at the left end of the row come from the right neighbour, and a refill within 21 pitches of
the lip is tied through to the lip. Mirrored. -/
theorem Urgent.band_kids_left (hL : r.L = 0) (size : r.R ≤ r.L+42) (gs : g+133*j.s.high ≤ s)
    (ET : E+71*j.s.high ≤ T) (W : Front.World (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (g:ℝ) (T:ℝ) e.WMem_w e.WTie_w (e.CentreLost r v T g) Ev) :
    Front.LeftKids (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (s:ℝ) (E:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.WTie_w (1-m)) := by
  have ins := r.inside
  have wideQ : 210 ≤ j.s.Q := (stages j.s).1
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  constructor
  · intro x o z Lx xR so oz zE no live
    obtain ⟨F,hF⟩ : ∃ F, F = E+31*j.s.high := ⟨_,rfl⟩
    have FT : F+40*j.s.high ≤ T := by
      rw [hF]; exact le_trans (le_of_eq (by ring)) ET
    have EF : (E:ℝ)+31*j.s.high = F := by rw [hF]; push_cast; ring
    obtain ⟨b',ob,bz,run,new,side⟩ := q.wall_born_at_w (r:=r) f init big Td gd gs FT (y:=-x) (by omega) (by omega) so oz
      (by linarith) no live
    refine ⟨b',ob,bz,run,new,?_⟩
    rcases side with h|h
    · obtain ⟨k,u,x',eq,rfl,h⟩ := h
      have sx : s ≤ x' := by exact_mod_cast so.trans ob.le
      have xE : x' ≤ E := by exact_mod_cast bz.trans zE
      have ET' : E ≤ T := le_self_add.trans ET
      exact Bool.noConfusion (q.donor_right f clear seen Td clean gd (k:=k) (by omega) (gs.trans sx) (xE.trans ET') h
        (by omega))
    obtain ⟨tie,u,ub,all⟩ := q.wall_firm_w (r:=r) f init big clear seen Td clean calm gd old lends gs FT (y:=-x) (by omega)
      (by omega) (by linarith) (by linarith) h
    simp only [tieOf,kinOf,ite_true] at tie all
    refine ⟨?_,fun _ => ⟨u,ub,fun v a b _ => ?_⟩⟩
    · show e.WTie_w (1-x) b'
      rw [show 1-x = -x+1 by ring]
      exact tie
    show e.WMem_w (-(x-1)) v
    rw [show -(x-1) = -x+1 by ring]
    exact all v a b
  intro x o y z Lx xR close so oy yz zE no stay u yu uz
  obtain ⟨k,hk⟩ : ∃ k : ℕ, -x = k := ⟨(-x).toNat,by omega⟩
  obtain rfl : x = -(k:ℤ) := by omega
  obtain ⟨o,rfl⟩ := real_date so
  obtain ⟨y,rfl⟩ := real_date oy
  obtain ⟨z,rfl⟩ := real_date yz
  obtain ⟨u,rfl⟩ := real_date yu
  have so' : s ≤ o := by exact_mod_cast so
  have zE' : z ≤ E := by exact_mod_cast zE
  have ET' : E+40*j.s.high ≤ T := (stride (by norm_num) E).trans ET
  have no' : ¬e.WMem_w (k:ℤ) (o:ℝ) := fun h => no (by
    show e.WMem_w (-(-(k:ℤ))) _
    rw [neg_neg]; exact h)
  have stay' (u : ℝ) (a : (y:ℝ) ≤ u) (b : u ≤ z) : e.WMem_w (k:ℤ) u := by
    have := stay u a b
    simp only [neg_neg] at this
    exact this
  exact Front.flip_left.mpr (q.near_right f init big clear seen Td clean calm gd old lends W (fun h => h) ins le_rfl
    (k:=k) (o:=o) (s:=y) (E:=z) (by omega) (by omega) (by omega) (by omega) (gs.trans so') (by exact_mod_cast oy)
    (by exact_mod_cast yz) (by exact_mod_cast zE'.trans (le_self_add.trans ET'))
    ((add_le_add_left zE' _).trans ET') (fun h => no' ((wmem_iff_w (by omega)).mpr h)) (fun u hu =>
      (wmem_iff_w (by omega)).mp (stay' u (by exact_mod_cast hu.1) (by exact_mod_cast hu.2)))
    u ⟨by exact_mod_cast yu,by exact_mod_cast uz⟩)

/-- A member of a band at the left end of the row that is open on the right for 267 dwells has 21 linked pitches on its
left for 4 dwells, when the refills of the band are tied to the lip and its old members far from the lip to an end.
Mirrored. -/
theorem Urgent.band_bare_left {s₀ : Time} (hL : r.L = 0) (roomR : r.R+22 ≤ j.s.Q) (gs : g+133*j.s.high ≤ s₀)
    (ET : E+71*j.s.high ≤ T) (room : (s₀:ℝ)+3*j.s.high ≤ E)
    (W : Front.World (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (g:ℝ) (T:ℝ) e.WMem_w e.WTie_w (e.CentreLost r v T g) Ev)
    (K : Front.LeftKids (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (s₀:ℝ) (E:ℝ) (fun m => e.WMem_w (-m))
      (fun m => e.WTie_w (1-m)))
    (A : Front.Rooted (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (s₀:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.WTie_w (1-m)))
    {n : ℤ} {c' : ℝ} (Ln : 1-(r.R:ℤ) ≤ n) (nR : n < 1-(r.L:ℤ)) (sc : (s₀:ℝ)+200*j.s.high ≤ c')
    (cE : c'+271*j.s.high ≤ E) (stay : ∀ u, c' ≤ u → u ≤ c'+271*j.s.high → e.WMem_w (-n) u)
    (bare : ∀ u, c' ≤ u → u ≤ c'+267*j.s.high → ¬e.WTie_w (1-n) u) :
    ∃ z, c' ≤ z ∧ z ≤ c'+267*j.s.high ∧ ∀ u, z ≤ u → u ≤ z+4*j.s.high → ∀ m, n < m → m ≤ n+21 → m ≤ 1-(r.L:ℤ) →
      e.WTie_w (1-m) u := by
  have ins := r.inside
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  have ET' : E ≤ T := le_self_add.trans ET
  have gs' : g ≤ s₀ := le_self_add.trans gs
  obtain ⟨k,hk⟩ : ∃ k : ℕ, -n = k := ⟨(-n).toNat,by omega⟩
  obtain rfl : n = -(k:ℤ) := by omega
  have on : k < j.s.Q := by omega
  obtain ⟨c',rfl⟩ := real_date (g:=s₀) (z:=c') (by linarith)
  have sc' : s₀+200*j.s.high ≤ c' := by exact_mod_cast sc
  have s₀c : s₀ ≤ c' := le_self_add.trans sc'
  have cE' : c'+271*j.s.high ≤ E := by exact_mod_cast cE
  have here (u : Time) (hu : u ∈ Set.Icc c' (c'+271*j.s.high)) : member j.A (Seventeen.baseAt j.A e.y k) u := by
    have := stay u (by exact_mod_cast hu.1) (by exact_mod_cast hu.2)
    rw [neg_neg] at this
    exact (wmem_iff_w on).mp this
  obtain ⟨z,hz,deep⟩ := q.band_deep (side:=true) f init big clear seen Td clean gd on
    (by simp only [onward,ite_true]; omega) (gs'.trans s₀c) (cE'.trans ET') here
    (fun u hu both => bare u (by exact_mod_cast hu.1) (by
      have : (u:ℝ) ≤ (c'+267*j.s.high:Time) := by exact_mod_cast hu.2
      push_cast at this
      linarith) (by
      rw [show 1 - -(k:ℤ) = (k:ℤ)+1 by ring]
      exact (wtie_right_w on).mpr ⟨here u ⟨hu.1,hu.2.trans (stride (by norm_num) c')⟩,fun _ => both⟩))
  have deep' : 21 < depthAt j.A (Seventeen.baseAt j.A e.y k) z false := deep
  have zc : z ≤ c'+271*j.s.high := hz.2.trans (stride (by norm_num) c')
  have mz := here z ⟨hz.1,zc⟩
  have zT : z ≤ T := (zc.trans cE').trans ET'
  have g130 : g+130*j.s.high ≤ z := (stride (by norm_num) g).trans (gs.trans (s₀c.trans hz.1))
  have lo : g+((20+1:ℕ):Time)*(2*j.s.high) ≤ z := by
    refine le_trans ?_ g130
    rw [←mul_assoc]
    exact stride (by norm_num) g
  have room' := q.deep_room_w f init big clear seen Td clean gd lends 20 k z on lo zT mz deep'
  simp only [roomy_w,Bool.false_eq_true,ite_false] at room'
  have back : g+((21:ℕ):Time)*(6*j.s.high) ≤ z := by
    refine le_trans ?_ g130
    rw [←mul_assoc]
    exact stride (by norm_num) g
  obtain ⟨cc,hc⟩ := q.wall_left_dates_w (r:=r) f init big clear seen Td clean gd lends (P:=k-20) (by omega) 21 k z on
    (by omega) back zT mz deep'
  obtain ⟨r₀,rz,zr,mr⟩ := q.raw_far (dir:=false) f init big clear seen Td clean gd lends 21 k z on lo zT mz deep'
  simp only [Support.walk,Bool.false_eq_true,ite_false] at mr
  let C : ℤ → ℝ := fun m => cc (-m).toNat
  have Cin (m : ℕ) : C (-(m:ℤ)) = cc m := by simp [C]
  have row := W.flip.deep_row K @A (q.wall_slow_w f init big clear seen Td clean gd (s:=s₀) gs').flip
    (fun {n y z} a b c d e' f' g' => q.band_gone f init big Td calm gd old gs' ET' (n:=-n) (by omega) (by omega)
      c d e' f' g')
    (by exact_mod_cast gs') (by exact_mod_cast ET') room (n:=-(k:ℤ)) (c:=(c':ℝ)) (z:=(z:ℝ)) (r:=(r₀:ℝ)) Ln
    (by omega) sc cE stay bare (by exact_mod_cast hz.1) (by
      have : (z:ℝ) ≤ (c'+266*j.s.high:Time) := by exact_mod_cast hz.2
      push_cast at this
      linarith) C (fun m l h' => ?_) (fun m l h' => ?_) ?_ (fun y t₁ w₁ l h' d cl cr => ?_) ?_
    (by exact_mod_cast rz) ?_
  · refine ⟨z,by exact_mod_cast hz.1,?_,fun u a b m p q' _ => row u a b m p q'⟩
    have : (z:ℝ) ≤ (c'+267*j.s.high:Time) := by exact_mod_cast hz.2.trans (stride (by norm_num) c')
    push_cast at this
    linarith
  · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = -(m':ℤ) := ⟨(-m).toNat,by omega⟩
    show e.WTie_w (1 - -(m:ℤ)) (C (-(m:ℤ))) ∧ C (-(m:ℤ)) ≤ z
    rw [Cin,show 1 - -(m:ℤ) = (m:ℤ)+1 by ring]
    obtain ⟨x₁,x₂,x₃,-,-⟩ := hc m (by omega) (by omega)
    exact ⟨(wtie_iff_w (by omega)).mpr x₁.1,by exact_mod_cast x₃⟩
  · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = -(m':ℤ) := ⟨(-m).toNat,by omega⟩
    have e₁ : -(m:ℤ)+1 = -((m-1:ℕ):ℤ) := by omega
    rw [e₁,Cin,Cin]
    obtain ⟨y₁,y₂⟩ := (hc m (by omega) (by omega)).2.2.2.2 (by omega)
    have y₂' : (cc m:ℝ) ≤ cc (m-1)+6*j.s.high := by exact_mod_cast y₂
    exact ⟨by exact_mod_cast y₁,y₂'⟩
  · rw [show -(k:ℤ)+1 = -((k-1:ℕ):ℤ) by omega,Cin]
    have := (hc (k-1) (by omega) (by omega)).2.2.2.1 (by omega)
    exact_mod_cast this
  · obtain ⟨m,t₂,w₂,e1,rfl,rfl,loss',gw⟩ := d
    obtain rfl : y = -(m:ℤ) := by omega
    rw [Cin] at cl cr
    obtain ⟨x₁,-⟩ := hc m (by omega) (by omega)
    exact x₁.2 loss' (by exact_mod_cast cl.le) (by exact_mod_cast cr)
  · have : (z:ℝ) ≤ (r₀+((21:ℕ):Time)*(2*j.s.high):Time) := by exact_mod_cast zr
    push_cast at this
    linarith
  show e.WMem_w (-(-(k:ℤ)+21)) r₀
  rw [show -(-(k:ℤ)+21) = ((k-21:ℕ):ℤ) by omega]
  exact (wmem_iff_w (by omega)).mpr mr

/-- The ties of a band at the left end of the row. If the members that stood at 21 pitches or more from the lip at s₀
are tied to an end there, every stay from 50400 dwells after s on is tied through to one end. The roots are stated for
the band read from right to left, the ties for the band as it lies. -/
theorem Urgent.band_left {s₀ : Time} (hL : r.L = 0) (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q)
    (gs : g+133*j.s.high ≤ s₀) (ss : s₀+200*j.s.high ≤ s) (ET : E+71*j.s.high ≤ T)
    (A : Front.Rooted (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (s₀:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.WTie_w (1-m))) :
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
  have K₀ := q.band_kids_left f init big clear seen Td clean calm gd old lends hL size gs ET W
  have A' : Front.Rooted (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (s:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.WTie_w (1-m)) :=
    Front.Rooted.later W.flip K₀ @A low top (by linarith) (s':=(s:ℝ)) (by linarith) (by linarith)
  have G₀ := (q.wall_slow_w f init big clear seen Td clean gd (s:=s₀) gs').flip
  have all : Front.Ties (1-(r.R:ℤ)) (1-(r.L:ℤ)) ((s:ℝ)+50400*j.s.high) (E:ℝ) (fun m => e.WMem_w (-m))
      (fun m => e.WTie_w (1-m)) := by
    refine Front.band_ties W.flip ⟨fun a b c d e' f' g' => K₀.born a b (by linarith) d e' f' g',
      fun a b c d e' f' g' h' i' => K₀.near a b c (by linarith) e' f' g' h' i'⟩ @A' (by linarith) top (by linarith)
      (by have : (r.R:ℤ) ≤ r.L+42 := by exact_mod_cast size
          omega) ⟨fun a b c d => G₀.late (by linarith) b c d⟩ ?_
    intro n c' Ln nR sc cE stay bare
    exact q.band_bare_left f init big clear seen Td clean calm gd old lends hL roomR gs ET (by linarith) W K₀ @A Ln nR
      (by linarith) cE stay bare
  rcases all (n:=-n) (by omega) (by omega) sy yz zE (fun u a b => by simpa using stay' u a b) with g'|g'
  · exact .inr fun u a b => Front.flip_right.mp (g' u a b)
  exact .inl fun u a b => Front.flip_left.mp (g' u a b)
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
