module

public import Bind22.EndCollapse
public import Middle22.OrphanBand
public import Bind22.WallMain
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

/-! A part [P,Q) of at most 21 pitches of a band that may reach an end of the row. The facts of `Mine/OrphanBand` for it:
a deep row stands as long as its member, a refill is tied through to an end of the part, and a member open on the left has a
deep row on its right. The part is a `Front.World` of its own, whether the pitch next to it stands or is away. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir : Bool}

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T) (gd : dawn j v+j.s.high ≤ g)
include q f init big clear seen Td clean gd

/-- The step back can be read at a date where no loss of the neighbour is under way. -/
theorem Urgent.wall_awake_link_w (lends : j.Lends) {dir : Bool} (on : k < j.s.Q) (on' : m < j.s.Q)
    (eq : near j.A (Seventeen.baseAt j.A e.y k) dir = Seventeen.baseAt j.A e.y m)
    (lo : g+6*j.s.high ≤ s) (hi : s ≤ T) (live : member j.A (Seventeen.baseAt j.A e.y k) s)
    (deep : n+1 < depthAt j.A (Seventeen.baseAt j.A e.y k) s dir) :
    ∃ u < s, s < u+6*j.s.high ∧ member j.A (Seventeen.baseAt j.A e.y k) u ∧
      member j.A (Seventeen.baseAt j.A e.y m) u ∧ j.contact (Seventeen.baseAt j.A e.y k) dir u ∧
      n < depthAt j.A (Seventeen.baseAt j.A e.y m) u dir ∧ e.firm r v T m u := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wide {s t : Time} (st : s ≤ t) (z : Time) : z+s*j.s.high ≤ z+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  obtain ⟨u,us,su,-,mk,mm,meet,far,keep⟩ := q.raw_link f init big Td gd lends on on' eq
    ((wide (by norm_num) g).trans lo) hi live deep
  by_cases calm : e.firm r v T m u
  · exact ⟨u,us,su.trans_le (wide (by norm_num) u),mk,mm,meet,far,calm⟩
  unfold firm at calm
  push Not at calm
  obtain ⟨t,w,loss,tu,uw⟩ := calm
  have same := loss.act.held u tu uw
  have spent : j.dieLeft (Seventeen.baseAt j.A e.y m) u = 1 := by
    unfold dieLeft; rw [same]; exact (q.wall_loss_ready_w f clear seen Td clean loss).1
  have gu : g+4*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (lo.trans su.le)); ring
  have low : v+45560*j.s.high ≤ g :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v).trans (le_self_add.trans gd)
  have uT := us.le.trans hi
  have test := q.early_tests on' ((uT.trans Td).trans (dusk_room55 j v))
  have young := q.old_young55 f init big on' (uT.trans Td)
  -- the date o at which the neighbour came to its last count
  obtain ⟨o,ou,sw,eo,top⟩ := Gacs.Paper.Thirteen.latest j.ground.regular.right j.ground.regular.finite
    (Seventeen.baseAt j.A e.y m) u
  have flat (z) (oz : o < z) (zu : z ≤ u) : ¬switch j.A.h (Seventeen.baseAt j.A e.y m) z :=
    fun h => (top z zu h).not_gt oz
  have const (z) (oz : o ≤ z) (zu : z ≤ u) : j.A.h (Seventeen.baseAt j.A e.y m) z = j.A.h (Seventeen.baseAt j.A e.y m) u := by
    by_contra ne
    obtain ⟨b,h₁,h₂,h₃⟩ := change_between j.ground.regular.right zu (Ne.symm ne)
    exact flat b (oz.trans_lt h₁) h₂ h₃
  have as (z) (oz : o ≤ z) (zu : z ≤ u) : member j.A (Seventeen.baseAt j.A e.y m) z ∧
      j.dieLeft (Seventeen.baseAt j.A e.y m) z = 1 := by
    have h := const z oz zu
    refine ⟨?_,?_⟩
    · unfold member at mm ⊢; rwa [h]
    unfold dieLeft at spent ⊢; rwa [h]
  have uo : u < o+2*j.s.high := by
    by_contra! long
    let z := max o g
    have gz : g ≤ z := le_max_right _ _
    have oz : o ≤ z := le_max_left _ _
    have zu : z ≤ u := max_le ou (le_self_add.trans gu)
    have run : MemberRun j.A (Seventeen.baseAt j.A e.y m) z u :=
      ⟨j.ground,zu,fun y hy => (as y (oz.trans hy.1) hy.2).1,
        fun y hy => test.check (.inl rfl) (low.trans (gz.trans hy.1)) hy.2⟩
    have := spent_short run (fun y hy => flat y (oz.trans_lt hy.1) hy.2) (as z oz zu).2
    rcases max_choice o g with h|h
    · exact (h ▸ this : u < o+2*j.s.high).not_ge long
    exact (this.trans_le ((show z = g from h) ▸ wide (show (2:Time) ≤ 4 by norm_num) g)).not_ge gu
  have go : g+2*j.s.high ≤ o := by
    refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (gu.trans uo.le)); ring
  have so : s < o+4*j.s.high := by
    refine su.trans ((add_lt_add_left uo _).trans_le (le_of_eq ?_)); ring
  -- the reader was as deep at a date b whose read came before o
  have early : ∃ b, o ≤ b ∧ b ≤ u ∧ member j.A (Seventeen.baseAt j.A e.y k) b ∧
      n+1 < depthAt j.A (Seventeen.baseAt j.A e.y k) b dir ∧
      ∀ z, o ≤ z → z < b → ¬(member j.A (Seventeen.baseAt j.A e.y k) z ∧
        n+1 < depthAt j.A (Seventeen.baseAt j.A e.y k) z dir) := by
    by_cases now : member j.A (Seventeen.baseAt j.A e.y k) o ∧ n+1 < depthAt j.A (Seventeen.baseAt j.A e.y k) o dir
    · exact ⟨o,le_rfl,ou,now.1,now.2,fun z h₁ h₂ => (h₂.not_ge h₁).elim⟩
    obtain ⟨b,ob,bu,-,yes,no⟩ := firstExit (x:=Seventeen.baseAt j.A e.y k)
      (P:=fun y => ¬((j.A.F y).kind = .member ∧ n+1 < ((j.A.F y).depth dir).val))
      j.ground.regular.right j.ground.regular.finite ou now (not_not.mpr ⟨mk,keep spent⟩)
    exact ⟨b,ob.le,bu,(not_not.mp yes).1,(not_not.mp yes).2,no⟩
  obtain ⟨b,ob,bu,mb,db,first⟩ := early
  obtain ⟨u',ub,bu',-,mk',mm',meet',far',keep'⟩ := q.raw_link f init big Td gd lends on on' eq
    (go.trans ob) (bu.trans uT) mb db
  have uo' : u' < o := by
    by_contra! late
    exact first u' late ub ⟨mk',keep' (as u' late (ub.le.trans bu)).2⟩
  have ou' : o < u'+2*j.s.high := ob.trans_lt bu'
  refine ⟨u',ub.trans_le (bu.trans us.le),so.trans ((add_lt_add_left ou' _).trans_le (le_of_eq (by ring))),
    mk',mm',meet',far',?_⟩
  intro t' w' loss' tu' uw'
  rcases lt_or_ge o w' with ow|wo
  · exact loss'.act.stable o (tu'.trans_lt uo') ow sw
  have gu' : g ≤ u' := le_of_add_le_add_right (go.trans ou'.le)
  have gw : g ≤ w' := gu'.trans uw'.le
  obtain ⟨-,-,b',wb,bo,-,run,-,full⟩ := reborn f (tests_narrow test (low.trans gu') ou)
    (young_narrow young (low.trans gu') ou) (as o le_rfl ou).1 uw'.le wo loss'.gone
  have := last_margin run full.ge (as o le_rfl ou).2
  have := (this.trans ou').trans_le (add_le_add_left (uw'.le.trans wb.le) _)
  exact absurd (lt_of_add_lt_add_left this) (not_lt.mpr (mul_le_mul_of_nonneg_right (by norm_num) zero_le))

/-- The stored depth to the right as a chain of links, each read at most six dwells before the one before it. -/
theorem Urgent.wall_right_dates_w (lends : j.Lends) {Q : ℕ} (hh : Q < j.s.Q) (N : ℕ) : ∀ k s, k+N = Q → g+((N:ℕ):Time)*(6*j.s.high) ≤ s →
    s ≤ T → member j.A (Seventeen.baseAt j.A e.y k) s → N < depthAt j.A (Seventeen.baseAt j.A e.y k) s true →
    ∃ c : ℕ → Time, ∀ m, k ≤ m → m < Q → (e.tied m (c m) ∧ e.firm r v T (m+1) (c m)) ∧ g ≤ c m ∧ c m ≤ s ∧ (m = k → s ≤ c m+6*j.s.high) ∧
      (m+1 < Q → c (m+1) ≤ c m ∧ c m ≤ c (m+1)+6*j.s.high) := by
  induction N with
  | zero => intro k s kr _ _ _ _; exact ⟨fun _ => s,fun m km mr => by omega⟩
  | succ N ih =>
    intro k s kr lo sT live deep
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at lo
    obtain ⟨u,us,su,here,there,meet,far,up⟩ := q.wall_awake_link_w f init big clear seen Td clean gd lends (k:=k) (m:=k+1) (by omega) (by omega)
      (forward_site j.A e.y k) ((add_le_add_left le_self_add _).trans lo) sT live deep
    have gu : g+((N:ℕ):Time)*(6*j.s.high) ≤ u := le_of_add_le_add_right (lo.trans su.le)
    obtain ⟨c,hc⟩ := ih (k+1) u (by omega) gu (us.le.trans sT) there far
    refine ⟨fun m => if m = k then u else c m,fun m km mr => ?_⟩
    rcases eq_or_lt_of_le km with rfl|lt
    · simp only [ite_true]
      refine ⟨⟨⟨here,there,joint_contact.mpr meet⟩,up⟩,le_self_add.trans gu,us.le,fun _ => su.le,fun more => ?_⟩
      obtain ⟨-,-,x,y,-⟩ := hc (k+1) le_rfl more
      rw [ite_eq_right (by omega)]
      exact ⟨x,y rfl⟩
    obtain ⟨x₁,x₂,x₃,-,x₅⟩ := hc m lt mr
    beta_reduce
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨x₁,x₂,x₃.trans us.le,fun h => by omega,x₅⟩

/-- The same to the left. The link m joins the pitches m and m+1. -/
theorem Urgent.wall_left_dates_w (lends : j.Lends) {P : ℕ} (ll : 0 < P) (N : ℕ) : ∀ k s, k < j.s.Q → k+1 = P+N →
    g+((N:ℕ):Time)*(6*j.s.high) ≤ s → s ≤ T → member j.A (Seventeen.baseAt j.A e.y k) s →
    N < depthAt j.A (Seventeen.baseAt j.A e.y k) s false →
    ∃ c : ℕ → Time, ∀ m, P ≤ m+1 → m < k → (e.tied m (c m) ∧ e.firm r v T m (c m)) ∧ g ≤ c m ∧ c m ≤ s ∧ (m+1 = k → s ≤ c m+6*j.s.high) ∧
      (P ≤ m → c (m-1) ≤ c m ∧ c m ≤ c (m-1)+6*j.s.high) := by
  induction N with
  | zero => intro k s _ kl _ _ _ _; exact ⟨fun _ => s,fun m ml mk => by omega⟩
  | succ N ih =>
    intro k s on kl lo sT live deep
    obtain ⟨k,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at lo
    obtain ⟨u,us,su,here,there,meet,far,up⟩ := q.wall_awake_link_w f init big clear seen Td clean gd lends (k:=k+1) (m:=k) on (by omega)
      (prior_site j.A e.y k) ((add_le_add_left le_self_add _).trans lo) sT live deep
    have gu : g+((N:ℕ):Time)*(6*j.s.high) ≤ u := le_of_add_le_add_right (lo.trans su.le)
    obtain ⟨c,hc⟩ := ih k u (by omega) (by omega) gu (us.le.trans sT) there far
    refine ⟨fun m => if m = k then u else c m,fun m ml mk => ?_⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp mk) with rfl|lt
    · simp only [ite_true]
      refine ⟨⟨⟨there,here,joint_back.mpr meet⟩,up⟩,le_self_add.trans gu,us.le,fun _ => su.le,fun more => ?_⟩
      obtain ⟨-,-,x,y,-⟩ := hc (m-1) (by omega) (by omega)
      rw [ite_eq_right (by omega)]
      exact ⟨x,y (by omega)⟩
    obtain ⟨x₁,x₂,x₃,-,x₅⟩ := hc m ml lt
    beta_reduce
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨x₁,x₂,x₃.trans us.le,fun h => by omega,x₅⟩

variable {P Q : ℕ} {s₀ : Time} {z₁ : ℝ} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  (V : Front.World (P:ℤ) (Q:ℤ) (j.s.high:ℝ) (s₀:ℝ) z₁ e.WMem_w e.WTie_w D Ev)
  (sub : ∀ {y t w}, D y t w → e.CentreLost r v T g y t w) (QB : Q ≤ j.s.Q) (thin : Q ≤ P+21) (gs₀ : g ≤ s₀)
include V sub QB thin gs₀

/-- A deep row on the right stands up to the end of the part as long as its member. -/
theorem Urgent.part_right_w (lends : j.Lends) (Pk : P ≤ k) (kQ : k < Q) (lo : s₀+130*j.s.high ≤ s) (sE : s ≤ E)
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

/-- A deep row on the left stands down to the end of the part as long as its member. -/
theorem Urgent.part_left_w (lends : j.Lends) (Pk : P ≤ k) (kQ : k < Q) (lo : s₀+130*j.s.high ≤ s) (sE : s ≤ E)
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
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
