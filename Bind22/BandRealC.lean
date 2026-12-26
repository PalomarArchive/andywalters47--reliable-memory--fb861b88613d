module

public import Bind22.BandRealB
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

/-! Rows and refills of a band that may reach an end of the row, of any width: `Urgent.part_right_w`, `Urgent.part_left_w`
and `Urgent.part_newborn_w` with the band in place of a thin part. Only the pitches between the member and the end of the
band matter, and there are at most 21 of them. The direction of the donor comes from `Urgent.donor_left` and
`Urgent.donor_right`. -/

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
  (clean : j.Swept e.y r (eve_w j v) T) (gd : dawn j v+j.s.high ≤ g)
  {P Q : ℕ} {s₀ : Time} {z₁ : ℝ} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  (V : Front.World (P:ℤ) (Q:ℤ) (j.s.high:ℝ) (s₀:ℝ) z₁ e.WMem_w e.WTie_w D Ev)
  (sub : ∀ {y t w}, D y t w → e.CentreLost r v T g y t w) (QB : Q ≤ j.s.Q) (gs₀ : g ≤ s₀)
include q f init big clear seen Td clean gd V sub QB gs₀

/-- A deep row on the right stands up to the end of the band, at most 21 pitches on, as long as its member. -/
theorem Urgent.band_row_right (lends : j.Lends) (Pk : P ≤ k) (kQ : k < Q) (close : Q ≤ k+21) (lo : s₀+130*j.s.high ≤ s) (sE : s ≤ E)
    (top : (E:ℝ) ≤ z₁) (ET : E ≤ T) (stay : ∀ z ∈ Set.Icc s E, member j.A (Seventeen.baseAt j.A e.y k) z)
    (deep : 21 < depthAt j.A (Seventeen.baseAt j.A e.y k) s true) :
    ∀ z ∈ Set.Icc s E, Front.right e.WTie_w Q k (z:ℝ) := by
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  have gd₀ := gd.trans gs₀
  have room := q.deep_room_w f init big clear seen Td clean gd₀ lends 20 k s (by omega)
    (le_trans (by rw [←mul_assoc]; exact stride (by norm_num) s₀) lo) (sE.trans ET) (stay s ⟨le_rfl,sE⟩) deep
  simp only [roomy_w,ite_true] at room
  have QB' : Q < j.s.Q := by omega
  have back : s₀+((Q-k:ℕ):Time)*(6*j.s.high) ≤ s := by
    refine le_trans ?_ lo
    rw [←mul_assoc]
    refine stride ?_ s₀
    have : ((Q-k:ℕ):Time) ≤ 21 := by exact_mod_cast (show Q-k ≤ 21 by omega)
    calc ((Q-k:ℕ):Time)*6 ≤ 21*6 := mul_le_mul_of_nonneg_right this zero_le
      _ ≤ 130 := by norm_num
  obtain ⟨c,hc⟩ := q.wall_right_dates_w (r:=r) f init big clear seen Td clean gd₀ lends QB' (Q-k) k s (by omega)
    back (sE.trans ET) (stay s ⟨le_rfl,sE⟩) (lt_of_le_of_lt (by omega) deep)
  let C : ℤ → ℝ := fun m => c (m-1).toNat
  have Cin (m : ℕ) : C ((m:ℤ)+1) = c m := by simp only [C]; congr 2; omega
  have first := hc k le_rfl kQ
  have run := V.chain_right55 (x:=(k:ℤ)) (s:=s) (E:=E) C (by omega) (by exact_mod_cast sE) top
    (fun m l r => ?_) (fun m l r => ?_) (fun u lo h' => ?_) (fun y t₁ w₁ l r d cl cr => ?_)
  · intro z hz
    exact run z (by exact_mod_cast hz.1) (by exact_mod_cast hz.2)
  · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = m'+1 := ⟨(m-1).toNat,by omega⟩
    rw [Cin]
    obtain ⟨x₁,x₂,x₃,-,-⟩ := hc m (by omega) (by omega)
    exact ⟨(wtie_iff_w (by omega)).mpr x₁.1,by exact_mod_cast x₂,by exact_mod_cast x₃⟩
  · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = m'+1 := ⟨(m-1).toNat,by omega⟩
    have e₁ : ((m:ℤ)+1+1) = ((m+1:ℕ):ℤ)+1 := by omega
    rw [e₁,Cin,Cin]
    obtain ⟨y₁,y₂⟩ := (hc m (by omega) (by omega)).2.2.2.2 (by omega)
    have y₂' : (c m:ℝ) ≤ c (m+1)+6*j.s.high := by exact_mod_cast y₂
    exact ⟨by exact_mod_cast y₁,by linarith⟩
  · rw [Cin] at lo
    obtain ⟨x₁,x₂,x₃,x₄,-⟩ := first
    obtain ⟨u,rfl⟩ := real_date lo
    rcases le_total s u with su|us
    · exact (wmem_iff_w (by omega)).mpr (stay u ⟨su,by exact_mod_cast h'⟩)
    by_contra gone
    have := V.back (y:=k) (by omega) (by omega) (show (s₀:ℝ) ≤ c k by exact_mod_cast x₂) lo
      (show (u:ℝ) ≤ s by exact_mod_cast us) ((show (s:ℝ) ≤ E by exact_mod_cast sE).trans top)
      ((wmem_iff_w (by omega)).mpr x₁.1.1) gone ((wmem_iff_w (by omega)).mpr (stay s ⟨le_rfl,sE⟩))
    have y₁ : (s:ℝ) ≤ c k+6*j.s.high := by exact_mod_cast x₄ rfl
    linarith
  obtain ⟨m,t₂,w₂,rfl,rfl,rfl,loss',gw⟩ := sub d
  obtain ⟨m,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
  push_cast at cl cr
  rw [Cin] at cl cr
  obtain ⟨x₁,-⟩ := hc m (by omega) (by omega)
  exact (x₁.2 loss' (by exact_mod_cast cl.le) (by exact_mod_cast cr)).elim

/-- A deep row on the left stands down to the end of the band, at most 21 pitches on, as long as its member. -/
theorem Urgent.band_row_left (lends : j.Lends) (Pk : P ≤ k) (kQ : k < Q) (close : k+1 ≤ P+21) (lo : s₀+130*j.s.high ≤ s) (sE : s ≤ E)
    (top : (E:ℝ) ≤ z₁) (ET : E ≤ T) (stay : ∀ z ∈ Set.Icc s E, member j.A (Seventeen.baseAt j.A e.y k) z)
    (deep : 21 < depthAt j.A (Seventeen.baseAt j.A e.y k) s false) :
    ∀ z ∈ Set.Icc s E, Front.left e.WTie_w P k (z:ℝ) := by
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  have gd₀ := gd.trans gs₀
  have room := q.deep_room_w f init big clear seen Td clean gd₀ lends 20 k s (by omega)
    (le_trans (by rw [←mul_assoc]; exact stride (by norm_num) s₀) lo) (sE.trans ET) (stay s ⟨le_rfl,sE⟩) deep
  simp only [roomy_w,Bool.false_eq_true,ite_false] at room
  have ll : 0 < P := by omega
  have back : s₀+((k+1-P:ℕ):Time)*(6*j.s.high) ≤ s := by
    refine le_trans ?_ lo
    rw [←mul_assoc]
    refine stride ?_ s₀
    have : ((k+1-P:ℕ):Time) ≤ 21 := by exact_mod_cast (show k+1-P ≤ 21 by omega)
    calc ((k+1-P:ℕ):Time)*6 ≤ 21*6 := mul_le_mul_of_nonneg_right this zero_le
      _ ≤ 130 := by norm_num
  obtain ⟨c,hc⟩ := q.wall_left_dates_w (r:=r) f init big clear seen Td clean gd₀ lends ll (k+1-P) k s (by omega) (by omega)
    back (sE.trans ET) (stay s ⟨le_rfl,sE⟩) (lt_of_le_of_lt (by omega) deep)
  let C : ℤ → ℝ := fun m => c (m-1).toNat
  have Cin (m : ℕ) : C ((m:ℤ)+1) = c m := by simp only [C]; congr 2; omega
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  have first := hc n (by omega) (by omega)
  have run := V.chain_left55 (x:=((n+1:ℕ):ℤ)) (s:=s) (E:=E) C (by omega) (by exact_mod_cast sE) top
    (fun m l r => ?_) (fun m l r => ?_) (fun u lo h' => ?_) (fun y t₁ w₁ l r d cl cr => ?_)
  · intro z hz
    exact run z (by exact_mod_cast hz.1) (by exact_mod_cast hz.2)
  · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = m'+1 := ⟨(m-1).toNat,by omega⟩
    rw [Cin]
    obtain ⟨x₁,x₂,x₃,-,-⟩ := hc m (by omega) (by omega)
    exact ⟨(wtie_iff_w (by omega)).mpr x₁.1,by exact_mod_cast x₂,by exact_mod_cast x₃⟩
  · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = m'+1 := ⟨(m-1).toNat,by omega⟩
    have e₁ : ((m:ℤ)+1+1) = ((m+1:ℕ):ℤ)+1 := by omega
    rw [e₁,Cin,Cin]
    obtain ⟨y₁,y₂⟩ := (hc (m+1) (by omega) (by omega)).2.2.2.2 (by omega)
    rw [Nat.add_sub_cancel] at y₁ y₂
    have y₂' : (c (m+1):ℝ) ≤ c m+6*j.s.high := by exact_mod_cast y₂
    exact ⟨by exact_mod_cast y₁,by linarith⟩
  · rw [show ((n+1:ℕ):ℤ) = (n:ℤ)+1 by omega,Cin] at lo
    obtain ⟨x₁,x₂,x₃,x₄,-⟩ := first
    obtain ⟨u,rfl⟩ := real_date lo
    rcases le_total s u with su|us
    · exact (wmem_iff_w (by omega)).mpr (stay u ⟨su,by exact_mod_cast h'⟩)
    by_contra gone
    have := V.back (y:=((n+1:ℕ):ℤ)) (by omega) (by omega) (show (s₀:ℝ) ≤ c n by exact_mod_cast x₂) lo
      (show (u:ℝ) ≤ s by exact_mod_cast us) ((show (s:ℝ) ≤ E by exact_mod_cast sE).trans top)
      ((wmem_iff_w (by omega)).mpr x₁.1.2.1) gone ((wmem_iff_w (by omega)).mpr (stay s ⟨le_rfl,sE⟩))
    have y₁ : (s:ℝ) ≤ c n+6*j.s.high := by exact_mod_cast x₄ rfl
    linarith
  obtain ⟨m,t₂,w₂,rfl,rfl,rfl,loss',gw⟩ := sub d
  rw [Cin] at cl cr
  obtain ⟨x₁,-⟩ := hc m (by omega) (by omega)
  exact (x₁.2 loss' (by exact_mod_cast cl.le) (by exact_mod_cast cr)).elim
end

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (lends : j.Lends)
  {P Q : ℕ} {s₀ : Time} {z₁ : ℝ} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  (V : Front.World (P:ℤ) (Q:ℤ) (j.s.high:ℝ) (s₀:ℝ) z₁ e.WMem_w e.WTie_w D Ev)
  (sub : ∀ {y t w}, D y t w → e.CentreLost r v T g y t w) (QB : Q ≤ j.s.Q) (gs₀ : g ≤ s₀)
include q f init big clear seen Td clean calm gd old lends V sub QB gs₀

/-- A refill at most 21 pitches from the left end of the band, far to the right of the centre, is tied through to that
end as long as it lives. -/
theorem Urgent.near_left (Pk : P ≤ k) (kQ : k < Q) (close : k ≤ P+21) (wide : j.s.Q+44 ≤ 2*k)
    (go : s₀+133*j.s.high ≤ o) (oy : o ≤ s) (sE : s ≤ E)
    (top : (E:ℝ) ≤ z₁) (ET : E+40*j.s.high ≤ T) (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) o)
    (stay : ∀ z ∈ Set.Icc s E, member j.A (Seventeen.baseAt j.A e.y k) z) :
    ∀ z ∈ Set.Icc s E, Front.left e.WTie_w P k (z:ℝ) := by
  have on : k < j.s.Q := by omega
  have gd₀ := gd.trans gs₀
  have ET' : E ≤ T := le_self_add.trans ET
  have Ed := ET'.trans Td
  have low : v+45560*j.s.high ≤ s₀ := (stride (by norm_num) v).trans (le_self_add.trans gd₀)
  have low' : v+45560*j.s.high ≤ o := low.trans (le_self_add.trans go)
  obtain ⟨dir,u,a,oa,as,grant,run,-,-⟩ := reborn f (q.early_tests on ((sE.trans Ed).trans (dusk_room55 j v)))
    (q.old_young55 f init big on (sE.trans Ed)) (stay s ⟨le_rfl,sE⟩) low' oy gone
  have here (z : Time) (hz : z ∈ Set.Icc a E) : member j.A (Seventeen.baseAt j.A e.y k) z := by
    rcases le_total z s with l|l
    · exact run.live z ⟨hz.1,l⟩
    exact stay z ⟨l,hz.2⟩
  have aE := as.trans sE
  have new := here a ⟨le_rfl,aE⟩
  obtain ⟨-,-,can,wish,-⟩ := grant.born.issued new (j.protocol f).heal
  have gu : s₀+132*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) ((go.trans oa.le).trans grant.short.le))
    ring
  have gu' : s₀ ≤ u := le_self_add.trans gu
  have ua := grant.before.le
  have ud : u ≤ dusk55 j v := (ua.trans aE).trans Ed
  have meet := (grant.parent j.ground (j.protocol f)
    (tests_narrow (q.early_tests on ((sE.trans Ed).trans (dusk_room55 j v))) (low.trans gu') le_rfl)
    grant.before as).2
  have ga : s₀ ≤ a := gu'.trans ua
  have da : dawn j v ≤ a := le_self_add.trans (gd₀.trans ga)
  have au : a+30*j.s.high ≤ T := (add_le_add_left aE _).trans ((stride (by norm_num) E).trans ET)
  have inn := grant.inward_w j.ground (j.protocol f)
    (tests_narrow (q.early_tests on ((sE.trans Ed).trans (dusk_room55 j v))) (low.trans gu') le_rfl)
    grant.before as
  have off : onward j.s k dir := q.grant_onward_w f clear seen Td clean on ((eve_dawn_w j v).trans da) (aE.trans ET') new inn
  -- the donor lives for thirty dwells more, and read a deep row at most three dwells before the birth
  have donor {m : ℕ} (on' : m < j.s.Q) (eq : near j.A (Seventeen.baseAt j.A e.y k) dir = Seventeen.baseAt j.A e.y m) :
      (∀ z, u ≤ z → z ≤ a+30*j.s.high → member j.A (Seventeen.baseAt j.A e.y m) z) ∧
      ∃ s', s₀+130*j.s.high ≤ s' ∧ s' ≤ u ∧
        (∀ z, s' ≤ z → z ≤ u → member j.A (Seventeen.baseAt j.A e.y m) z) ∧
        21 < depthAt j.A (Seventeen.baseAt j.A e.y m) s' dir := by
    rw [eq] at can wish
    have there : member j.A (Seventeen.baseAt j.A e.y m) u := (actor_kind _).symm.trans can.1
    have act : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) u)).kind.live := by
      rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) u)).kind = .member from there]; trivial
    refine ⟨?_,?_⟩
    · intro z uz zs
      by_cases band : r.L ≤ m ∧ m < r.R
      · refine q.wall_lives_w f init big clear seen Td clean calm gd old band.1 band.2 (gs₀.trans gu') uz (zs.trans au) ?_
          there can.2.2.2.2.2.2.1
        refine zs.trans_lt ((add_lt_add_left grant.short _).trans_le (le_trans (le_of_eq ?_)
          (stride (show (31:Time) ≤ 42 by norm_num) u)))
        change u+j.s.high+30*j.s.high = _
        ring
      exact q.held_outer seen on' (by omega) ((le_self_add.trans gd₀).trans (gu'.trans uz)) ((zs.trans au).trans Td)
    obtain ⟨s',su,us,made⟩ := recent_input j.ground
      (Support.inspect (q.early_tests on' (ud.trans (dusk_room55 j v))) (low.trans gu') le_rfl) act (by
        refine le_trans ?_ (le_add_self.trans gu)
        exact le_mul_of_one_le_left zero_le (by norm_num))
    have rule : Control.Follows (j.readControl (Seventeen.baseAt j.A e.y m) s')
      (j.cell (j.A.h (Seventeen.baseAt j.A e.y m) u)).2 := j.physical (atTime j.A.h s') _ _ made
    have ann := wish_read rule (by
      intro no
      exact Kind.noConfusion ((show Kind.member = Kind.vac from there.symm.trans no))) wish
    have gs : s₀+130*j.s.high ≤ s' := by
      refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (gu.trans us.le))
      ring
    refine ⟨s',gs,su.le,fun z sz zu => ?_,?_⟩
    · by_contra no
      have := q.return_wait (k:=m) on' ((le_self_add.trans gd₀).trans (le_self_add.trans gs))
        (ud.trans (dusk_room55 j v)) ann.1.2.1 sz zu no there
      have : s'+88*j.s.high < s'+2*j.s.high := this.trans_lt us
      exact this.not_ge (stride (by norm_num) s')
    have := ann.2.1
    rw [Bool.not_not] at this
    exact this
  have ga' : (s₀:ℝ) ≤ a := by exact_mod_cast ga
  -- from the first thirty dwells to the whole life
  have grow (Side : ℝ → Prop)
      (firm : (∀ z, (a:ℝ) ≤ z → z ≤ a+3*j.s.high → Side z) → a+3*j.s.high ≤ E → ∀ z, (a:ℝ) ≤ z → z ≤ E → Side z)
      (start : ∀ z : Time, a ≤ z → z ≤ a+30*j.s.high → z ≤ E → Side z) : ∀ z ∈ Set.Icc s E, Side (z:ℝ) := by
    intro z hz
    by_cases short : a+3*j.s.high ≤ E
    · refine firm (fun y l h => ?_) short z (by exact_mod_cast as.trans hz.1) (by exact_mod_cast hz.2)
      obtain ⟨y,rfl⟩ := real_date l
      have h₃ : y ≤ a+3*j.s.high := by exact_mod_cast h
      exact start y (by exact_mod_cast l) (h₃.trans (stride (by norm_num) a)) (h₃.trans short)
    exact start z (as.trans hz.1) ((hz.2.trans (not_le.mp short).le).trans (stride (by norm_num) a)) hz.2
  have own (u : ℝ) (l : (a:ℝ) ≤ u) (h' : u ≤ E) : e.WMem_w k u := by
    obtain ⟨u,rfl⟩ := real_date l
    exact (wmem_iff_w on).mpr (here u ⟨by exact_mod_cast l,by exact_mod_cast h'⟩)
  have cap {z : Time} (zE : z ≤ E) : (z:ℝ) ≤ z₁ := le_trans (by exact_mod_cast zE) top
  cases dir
  · obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by simp only [onward,Bool.false_eq_true,ite_false] at off; omega⟩
    obtain ⟨old',s',gs,su,mid,deep⟩ := donor (m:=n) (by omega) (prior_site j.A e.y n)
    refine grow (Front.left e.WTie_w P ((n+1:ℕ):ℤ)) (fun st sh => ?_) fun z az z₃ zE => ?_
    · exact V.firm_left (by omega) ga' top own st
    have tie : e.tied n z := ⟨old' z (ua.trans az) z₃,here z ⟨az,zE⟩,
      q.link_stays55 f init big (by omega) da az (zE.trans Ed) (fun o ho => old' o (ua.trans ho.1) (ho.2.trans z₃))
        (fun o ho => here o ⟨ho.1,ho.2.trans zE⟩) (joint_back.mpr meet)⟩
    intro m Pm mk
    rcases eq_or_lt_of_le mk with rfl|lt
    · exact (wtie_iff_w (by omega)).mpr tie
    exact q.band_row_left f init big clear seen Td clean gd V sub QB gs₀ lends (k:=n) (s:=s') (E:=z) (by omega) (by omega)
      (by omega) gs (su.trans (ua.trans az)) (cap zE) (zE.trans ET') (fun y hy => by
        rcases le_total y u with l|l
        · exact mid y hy.1 l
        exact old' y l (hy.2.trans z₃)) deep z ⟨su.trans (ua.trans az),le_rfl⟩ m Pm (by omega)
  exact Bool.noConfusion (q.donor_left f clear seen Td clean gd₀ on (go.trans oa.le) (aE.trans ET')
    ⟨grant.before,grant.short,grant.started,grant.born,le_rfl,fun y hy => grant.held y ⟨hy.1,hy.2.trans as⟩⟩ wide)

/-- A refill at most 21 pitches from the right end of the band, far to the left of the centre, is tied through to that
end as long as it lives. -/
theorem Urgent.near_right (Pk : P ≤ k) (kQ : k < Q) (close : Q ≤ k+22) (wide : 2*k+44 ≤ j.s.Q)
    (go : s₀+133*j.s.high ≤ o) (oy : o ≤ s) (sE : s ≤ E)
    (top : (E:ℝ) ≤ z₁) (ET : E+40*j.s.high ≤ T) (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) o)
    (stay : ∀ z ∈ Set.Icc s E, member j.A (Seventeen.baseAt j.A e.y k) z) :
    ∀ z ∈ Set.Icc s E, Front.right e.WTie_w Q k (z:ℝ) := by
  have on : k < j.s.Q := by omega
  have gd₀ := gd.trans gs₀
  have ET' : E ≤ T := le_self_add.trans ET
  have Ed := ET'.trans Td
  have low : v+45560*j.s.high ≤ s₀ := (stride (by norm_num) v).trans (le_self_add.trans gd₀)
  have low' : v+45560*j.s.high ≤ o := low.trans (le_self_add.trans go)
  obtain ⟨dir,u,a,oa,as,grant,run,-,-⟩ := reborn f (q.early_tests on ((sE.trans Ed).trans (dusk_room55 j v)))
    (q.old_young55 f init big on (sE.trans Ed)) (stay s ⟨le_rfl,sE⟩) low' oy gone
  have here (z : Time) (hz : z ∈ Set.Icc a E) : member j.A (Seventeen.baseAt j.A e.y k) z := by
    rcases le_total z s with l|l
    · exact run.live z ⟨hz.1,l⟩
    exact stay z ⟨l,hz.2⟩
  have aE := as.trans sE
  have new := here a ⟨le_rfl,aE⟩
  obtain ⟨-,-,can,wish,-⟩ := grant.born.issued new (j.protocol f).heal
  have gu : s₀+132*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) ((go.trans oa.le).trans grant.short.le))
    ring
  have gu' : s₀ ≤ u := le_self_add.trans gu
  have ua := grant.before.le
  have ud : u ≤ dusk55 j v := (ua.trans aE).trans Ed
  have meet := (grant.parent j.ground (j.protocol f)
    (tests_narrow (q.early_tests on ((sE.trans Ed).trans (dusk_room55 j v))) (low.trans gu') le_rfl)
    grant.before as).2
  have ga : s₀ ≤ a := gu'.trans ua
  have da : dawn j v ≤ a := le_self_add.trans (gd₀.trans ga)
  have au : a+30*j.s.high ≤ T := (add_le_add_left aE _).trans ((stride (by norm_num) E).trans ET)
  have inn := grant.inward_w j.ground (j.protocol f)
    (tests_narrow (q.early_tests on ((sE.trans Ed).trans (dusk_room55 j v))) (low.trans gu') le_rfl)
    grant.before as
  have off : onward j.s k dir := q.grant_onward_w f clear seen Td clean on ((eve_dawn_w j v).trans da) (aE.trans ET') new inn
  -- the donor lives for thirty dwells more, and read a deep row at most three dwells before the birth
  have donor {m : ℕ} (on' : m < j.s.Q) (eq : near j.A (Seventeen.baseAt j.A e.y k) dir = Seventeen.baseAt j.A e.y m) :
      (∀ z, u ≤ z → z ≤ a+30*j.s.high → member j.A (Seventeen.baseAt j.A e.y m) z) ∧
      ∃ s', s₀+130*j.s.high ≤ s' ∧ s' ≤ u ∧
        (∀ z, s' ≤ z → z ≤ u → member j.A (Seventeen.baseAt j.A e.y m) z) ∧
        21 < depthAt j.A (Seventeen.baseAt j.A e.y m) s' dir := by
    rw [eq] at can wish
    have there : member j.A (Seventeen.baseAt j.A e.y m) u := (actor_kind _).symm.trans can.1
    have act : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) u)).kind.live := by
      rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) u)).kind = .member from there]; trivial
    refine ⟨?_,?_⟩
    · intro z uz zs
      by_cases band : r.L ≤ m ∧ m < r.R
      · refine q.wall_lives_w f init big clear seen Td clean calm gd old band.1 band.2 (gs₀.trans gu') uz (zs.trans au) ?_
          there can.2.2.2.2.2.2.1
        refine zs.trans_lt ((add_lt_add_left grant.short _).trans_le (le_trans (le_of_eq ?_)
          (stride (show (31:Time) ≤ 42 by norm_num) u)))
        change u+j.s.high+30*j.s.high = _
        ring
      exact q.held_outer seen on' (by omega) ((le_self_add.trans gd₀).trans (gu'.trans uz)) ((zs.trans au).trans Td)
    obtain ⟨s',su,us,made⟩ := recent_input j.ground
      (Support.inspect (q.early_tests on' (ud.trans (dusk_room55 j v))) (low.trans gu') le_rfl) act (by
        refine le_trans ?_ (le_add_self.trans gu)
        exact le_mul_of_one_le_left zero_le (by norm_num))
    have rule : Control.Follows (j.readControl (Seventeen.baseAt j.A e.y m) s')
      (j.cell (j.A.h (Seventeen.baseAt j.A e.y m) u)).2 := j.physical (atTime j.A.h s') _ _ made
    have ann := wish_read rule (by
      intro no
      exact Kind.noConfusion ((show Kind.member = Kind.vac from there.symm.trans no))) wish
    have gs : s₀+130*j.s.high ≤ s' := by
      refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (gu.trans us.le))
      ring
    refine ⟨s',gs,su.le,fun z sz zu => ?_,?_⟩
    · by_contra no
      have := q.return_wait (k:=m) on' ((le_self_add.trans gd₀).trans (le_self_add.trans gs))
        (ud.trans (dusk_room55 j v)) ann.1.2.1 sz zu no there
      have : s'+88*j.s.high < s'+2*j.s.high := this.trans_lt us
      exact this.not_ge (stride (by norm_num) s')
    have := ann.2.1
    rw [Bool.not_not] at this
    exact this
  have ga' : (s₀:ℝ) ≤ a := by exact_mod_cast ga
  -- from the first thirty dwells to the whole life
  have grow (Side : ℝ → Prop)
      (firm : (∀ z, (a:ℝ) ≤ z → z ≤ a+3*j.s.high → Side z) → a+3*j.s.high ≤ E → ∀ z, (a:ℝ) ≤ z → z ≤ E → Side z)
      (start : ∀ z : Time, a ≤ z → z ≤ a+30*j.s.high → z ≤ E → Side z) : ∀ z ∈ Set.Icc s E, Side (z:ℝ) := by
    intro z hz
    by_cases short : a+3*j.s.high ≤ E
    · refine firm (fun y l h => ?_) short z (by exact_mod_cast as.trans hz.1) (by exact_mod_cast hz.2)
      obtain ⟨y,rfl⟩ := real_date l
      have h₃ : y ≤ a+3*j.s.high := by exact_mod_cast h
      exact start y (by exact_mod_cast l) (h₃.trans (stride (by norm_num) a)) (h₃.trans short)
    exact start z (as.trans hz.1) ((hz.2.trans (not_le.mp short).le).trans (stride (by norm_num) a)) hz.2
  have own (u : ℝ) (l : (a:ℝ) ≤ u) (h' : u ≤ E) : e.WMem_w k u := by
    obtain ⟨u,rfl⟩ := real_date l
    exact (wmem_iff_w on).mpr (here u ⟨by exact_mod_cast l,by exact_mod_cast h'⟩)
  have cap {z : Time} (zE : z ≤ E) : (z:ℝ) ≤ z₁ := le_trans (by exact_mod_cast zE) top
  cases dir
  · exact Bool.noConfusion (q.donor_right f clear seen Td clean gd₀ on (go.trans oa.le) (aE.trans ET')
      ⟨grant.before,grant.short,grant.started,grant.born,le_rfl,fun y hy => grant.held y ⟨hy.1,hy.2.trans as⟩⟩ wide)
  simp only [onward,ite_true] at off
  obtain ⟨old',s',gs,su,mid,deep⟩ := donor (m:=k+1) off (forward_site j.A e.y k)
  refine grow (Front.right e.WTie_w Q (k:ℤ)) (fun st sh => ?_) fun z az z₃ zE => ?_
  · exact V.firm_right (by omega) ga' top own st
  have tie : e.tied k z := ⟨here z ⟨az,zE⟩,old' z (ua.trans az) z₃,
    q.link_stays55 f init big off da az (zE.trans Ed) (fun o ho => here o ⟨ho.1,ho.2.trans zE⟩)
      (fun o ho => old' o (ua.trans ho.1) (ho.2.trans z₃)) (joint_contact.mpr meet)⟩
  intro m km mQ
  rcases eq_or_lt_of_le (show (k:ℤ)+1 ≤ m by omega) with rfl|lt
  · exact (wtie_iff_w off).mpr tie
  exact q.band_row_right f init big clear seen Td clean gd V sub QB gs₀ lends (k:=k+1) (s:=s') (E:=z) (by omega) (by omega)
    (by omega) gs (su.trans (ua.trans az)) (cap zE) (zE.trans ET') (fun y hy => by
      rcases le_total y u with l|l
      · exact mid y hy.1 l
      exact old' y l (hy.2.trans z₃)) deep z ⟨su.trans (ua.trans az),le_rfl⟩ m (by omega) mQ
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
