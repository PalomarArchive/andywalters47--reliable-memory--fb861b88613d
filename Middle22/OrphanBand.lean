module

public import Middle22.AwakeChain
public import Middle22.OrphanFront
public import Mine.Island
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

/-! The band under the rule "a dying cell lends no depth": a deep row stands as long as its member, a newborn is tied
through to an end until it is lost, and a member open on one side with no deep row behind it is purged. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

theorem stride {s t : Time} (st : s ≤ t) (z : Time) : z+s*j.s.high ≤ z+t*j.s.high :=
  add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (lane : e.Bay r) (seen : e.planted r c (dusk55 j v)) (lends : j.Lends) (Td : T ≤ dusk55 j v)
  (gd : dawn j v+j.s.high ≤ g) (loyal : e.centreUnretired r v g T)
include q f init big lane seen lends Td gd loyal

/-- A deep row on the right stands as long as its member. -/
theorem Urgent.right_of_deep (kl : r.L ≤ k) (kr : k < r.R) (gs : g+130*j.s.high ≤ s) (sE : s ≤ E) (ET : E ≤ T)
    (stay : ∀ z ∈ Set.Icc s E, member j.A (Seventeen.baseAt j.A e.y k) z)
    (deep : 21 < depthAt j.A (Seventeen.baseAt j.A e.y k) s true) : ∀ z ∈ Set.Icc s E, e.toRight r k z := by
  have hh := lane.h
  have ll := lane.l
  have thin : r.R ≤ r.L+21 := by
    have := r.middle (by omega) (by omega)
    unfold delta at this
    omega
  have back : g+((r.R-k:ℕ):Time)*(6*j.s.high) ≤ s := by
    refine le_trans ?_ gs
    rw [←mul_assoc]
    refine stride ?_ g
    have : ((r.R-k:ℕ):Time) ≤ 21 := by exact_mod_cast (show r.R-k ≤ 21 by omega)
    calc ((r.R-k:ℕ):Time)*6 ≤ 21*6 := mul_le_mul_of_nonneg_right this zero_le
      _ ≤ 130 := by norm_num
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨Ev,W⟩ := q.world55 f init big lane seen Td gd loyal
  obtain ⟨c,hc⟩ := q.awake_right_dates (r:=r) f init big Td gd lane lends (by omega) (r.R-k) k s (by omega)
    back (sE.trans ET) (stay s ⟨le_rfl,sE⟩) (lt_of_le_of_lt (by omega) deep)
  let C : ℤ → ℝ := fun m => c (m-1).toNat
  have Cin (m : ℕ) : C ((m:ℤ)+1) = c m := by simp only [C]; congr 2; omega
  have first := hc k le_rfl kr
  have run := W.chain_right55 (x:=(k:ℤ)) (s:=s) (E:=E) C (by omega) (by exact_mod_cast sE) (by exact_mod_cast ET)
    (fun m l r => ?_) (fun m l r => ?_) (fun u lo h' => ?_) (fun y t₁ w₁ l r d cl cr => ?_)
  · intro z hz
    exact right_iff.mp (run z (by exact_mod_cast hz.1) (by exact_mod_cast hz.2))
  · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = m'+1 := ⟨(m-1).toNat,by omega⟩
    rw [Cin]
    obtain ⟨x₁,x₂,x₃,-,-⟩ := hc m (by omega) (by omega)
    exact ⟨tie_iff.mpr x₁.1,by exact_mod_cast x₂,by exact_mod_cast x₃⟩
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
    · exact mem_iff.mpr (stay u ⟨su,by exact_mod_cast h'⟩)
    by_contra gone
    have := W.back (y:=k) (by omega) (by omega) (show (g:ℝ) ≤ c k by exact_mod_cast x₂) lo
      (show (u:ℝ) ≤ s by exact_mod_cast us) (by exact_mod_cast sE.trans ET) (mem_iff.mpr x₁.1.1) gone
      (mem_iff.mpr (stay s ⟨le_rfl,sE⟩))
    have y₁ : (s:ℝ) ≤ c k+6*j.s.high := by exact_mod_cast x₄ rfl
    linarith
  obtain ⟨m,t₂,w₂,rfl,rfl,rfl,loss',gw⟩ := d
  obtain ⟨m,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
  push_cast at cl cr
  rw [Cin] at cl cr
  obtain ⟨x₁,-⟩ := hc m (by omega) (by omega)
  exact (x₁.2 loss' (by exact_mod_cast cl.le) (by exact_mod_cast cr)).elim

/-- A deep row on the left stands as long as its member. -/
theorem Urgent.left_of_deep (kl : r.L ≤ k) (kr : k < r.R) (gs : g+130*j.s.high ≤ s) (sE : s ≤ E) (ET : E ≤ T)
    (stay : ∀ z ∈ Set.Icc s E, member j.A (Seventeen.baseAt j.A e.y k) z)
    (deep : 21 < depthAt j.A (Seventeen.baseAt j.A e.y k) s false) : ∀ z ∈ Set.Icc s E, e.toLeft r k z := by
  have hh := lane.h
  have ll := lane.l
  have thin : r.R ≤ r.L+21 := by
    have := r.middle (by omega) (by omega)
    unfold delta at this
    omega
  have back : g+((k+1-r.L:ℕ):Time)*(6*j.s.high) ≤ s := by
    refine le_trans ?_ gs
    rw [←mul_assoc]
    refine stride ?_ g
    have : ((k+1-r.L:ℕ):Time) ≤ 21 := by exact_mod_cast (show k+1-r.L ≤ 21 by omega)
    calc ((k+1-r.L:ℕ):Time)*6 ≤ 21*6 := mul_le_mul_of_nonneg_right this zero_le
      _ ≤ 130 := by norm_num
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨Ev,W⟩ := q.world55 f init big lane seen Td gd loyal
  obtain ⟨c,hc⟩ := q.awake_left_dates (r:=r) f init big Td gd lane lends (by omega) (k+1-r.L) k s (by omega) (by omega)
    back (sE.trans ET) (stay s ⟨le_rfl,sE⟩) (lt_of_le_of_lt (by omega) deep)
  let C : ℤ → ℝ := fun m => c (m-1).toNat
  have Cin (m : ℕ) : C ((m:ℤ)+1) = c m := by simp only [C]; congr 2; omega
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  have first := hc l (by omega) (by omega)
  have run := W.chain_left55 (x:=((l+1:ℕ):ℤ)) (s:=s) (E:=E) C (by omega) (by exact_mod_cast sE) (by exact_mod_cast ET)
    (fun m l r => ?_) (fun m l r => ?_) (fun u lo h' => ?_) (fun y t₁ w₁ l r d cl cr => ?_)
  · intro z hz
    exact (left_iff (by omega)).mp (run z (by exact_mod_cast hz.1) (by exact_mod_cast hz.2))
  · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = m'+1 := ⟨(m-1).toNat,by omega⟩
    rw [Cin]
    obtain ⟨x₁,x₂,x₃,-,-⟩ := hc m (by omega) (by omega)
    exact ⟨tie_iff.mpr x₁.1,by exact_mod_cast x₂,by exact_mod_cast x₃⟩
  · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = m'+1 := ⟨(m-1).toNat,by omega⟩
    have e₁ : ((m:ℤ)+1+1) = ((m+1:ℕ):ℤ)+1 := by omega
    rw [e₁,Cin,Cin]
    obtain ⟨y₁,y₂⟩ := (hc (m+1) (by omega) (by omega)).2.2.2.2 (by omega)
    rw [Nat.add_sub_cancel] at y₁ y₂
    have y₂' : (c (m+1):ℝ) ≤ c m+6*j.s.high := by exact_mod_cast y₂
    exact ⟨by exact_mod_cast y₁,by linarith⟩
  · push_cast at lo
    rw [Cin] at lo
    obtain ⟨x₁,x₂,x₃,x₄,-⟩ := first
    obtain ⟨u,rfl⟩ := real_date lo
    rcases le_total s u with su|us
    · exact mem_iff.mpr (stay u ⟨su,by exact_mod_cast h'⟩)
    by_contra gone
    have := W.back (y:=((l+1:ℕ):ℤ)) (by omega) (by omega) (show (g:ℝ) ≤ c l by exact_mod_cast x₂) lo
      (show (u:ℝ) ≤ s by exact_mod_cast us) (by exact_mod_cast sE.trans ET) (mem_iff.mpr x₁.1.2.1) gone
      (mem_iff.mpr (stay s ⟨le_rfl,sE⟩))
    have y₁ : (s:ℝ) ≤ c l+6*j.s.high := by exact_mod_cast x₄ rfl
    linarith
  obtain ⟨m,t₂,w₂,rfl,rfl,rfl,loss',gw⟩ := d
  rw [Cin] at cl cr
  obtain ⟨x₁,-⟩ := hc m (by omega) (by omega)
  exact (x₁.2 loss' (by exact_mod_cast cl.le) (by exact_mod_cast cr)).elim

/-- A band member away at o is tied through to one end as long as it lives. -/
theorem Urgent.newborn_tied (kl : r.L ≤ k) (kr : k < r.R) (go : g+133*j.s.high ≤ o) (oy : o ≤ s) (sE : s ≤ E)
    (ET : E+40*j.s.high ≤ T) (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) o)
    (stay : ∀ z ∈ Set.Icc s E, member j.A (Seventeen.baseAt j.A e.y k) z) :
    (∀ z ∈ Set.Icc s E, e.toRight r k z) ∨ ∀ z ∈ Set.Icc s E, e.toLeft r k z := by
  have ll := lane.l
  have hh := lane.h
  have on : k < j.s.Q := by omega
  have ET' : E ≤ T := le_self_add.trans ET
  have Ed := ET'.trans Td
  have low : v+45560*j.s.high ≤ g := (stride (by norm_num) v).trans (le_self_add.trans gd)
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
  have gu : g+132*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) ((go.trans oa.le).trans grant.short.le))
    ring
  have gu' : g ≤ u := le_self_add.trans gu
  have ua := grant.before.le
  have ud : u ≤ dusk55 j v := (ua.trans aE).trans Ed
  have meet := (grant.parent j.ground (j.protocol f)
    (tests_narrow (q.early_tests on ((sE.trans Ed).trans (dusk_room55 j v))) (low.trans gu') le_rfl)
    grant.before as).2
  have ga : g ≤ a := gu'.trans ua
  have da : dawn j v ≤ a := le_self_add.trans (gd.trans ga)
  have au : a+30*j.s.high ≤ T := (add_le_add_left aE _).trans ((stride (by norm_num) E).trans ET)
  -- the donor lives for thirty dwells more, and read a deep row at most three dwells before the birth
  have donor {m : ℕ} (on' : m < j.s.Q) (eq : near j.A (Seventeen.baseAt j.A e.y k) dir = Seventeen.baseAt j.A e.y m) :
      (∀ z, u ≤ z → z ≤ a+30*j.s.high → member j.A (Seventeen.baseAt j.A e.y m) z) ∧
      (r.L ≤ m ∧ m < r.R → ∃ s', g+130*j.s.high ≤ s' ∧ s' ≤ u ∧
        (∀ z, s' ≤ z → z ≤ u → member j.A (Seventeen.baseAt j.A e.y m) z) ∧
        21 < depthAt j.A (Seventeen.baseAt j.A e.y m) s' dir) := by
    rw [eq] at can wish
    have there : member j.A (Seventeen.baseAt j.A e.y m) u := (actor_kind _).symm.trans can.1
    have act : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) u)).kind.live := by
      rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) u)).kind = .member from there]; trivial
    refine ⟨?_,fun band => ?_⟩
    · intro z uz zs
      by_cases band : r.L ≤ m ∧ m < r.R
      · refine q.lives55 f init big lane seen Td gd loyal band.1 band.2 gu' uz (zs.trans au) ?_ there
          can.2.2.2.2.2.2.1
        refine zs.trans_lt ((add_lt_add_left grant.short _).trans_le (le_trans (le_of_eq ?_)
          (stride (show (31:Time) ≤ 42 by norm_num) u)))
        change u+j.s.high+30*j.s.high = _
        ring
      exact q.outer55 seen on' (by omega) ((le_self_add.trans gd).trans (gu'.trans uz)) ((zs.trans au).trans Td)
    obtain ⟨s',su,us,made⟩ := recent_input j.ground
      (Support.inspect (q.early_tests on' (ud.trans (dusk_room55 j v))) (low.trans gu') le_rfl) act (by
        refine le_trans ?_ (le_add_self.trans gu)
        exact le_mul_of_one_le_left zero_le (by norm_num))
    have rule : Control.Follows (j.readControl (Seventeen.baseAt j.A e.y m) s')
      (j.cell (j.A.h (Seventeen.baseAt j.A e.y m) u)).2 := j.physical (atTime j.A.h s') _ _ made
    have ann := wish_read rule (by
      intro no
      exact Kind.noConfusion ((show Kind.member = Kind.vac from there.symm.trans no))) wish
    have gs : g+130*j.s.high ≤ s' := by
      refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (gu.trans us.le))
      ring
    refine ⟨s',gs,su.le,fun z sz zu => ?_,?_⟩
    · by_contra no
      have := q.return_wait (k:=m) on' ((le_self_add.trans gd).trans (le_self_add.trans gs))
        (ud.trans (dusk_room55 j v)) ann.1.2.1 sz zu no there
      have : s'+88*j.s.high < s'+2*j.s.high := this.trans_lt us
      exact this.not_ge (stride (by norm_num) s')
    have := ann.2.1
    rw [Bool.not_not] at this
    exact this
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨Ev,W⟩ := q.world55 f init big lane seen Td gd loyal
  have fin : ((a+30*j.s.high:Time):ℝ) = a+30*j.s.high := by push_cast; ring
  have ga' : (g:ℝ) ≤ a := by exact_mod_cast ga
  -- from the first thirty dwells to the whole life
  have grow (Side : ℕ → Time → Prop) (Real : ℤ → ℝ → Prop) (iff : ∀ z : Time, Real k z ↔ Side k z)
      (firm : (∀ z, (a:ℝ) ≤ z → z ≤ a+3*j.s.high → Real k z) → a+3*j.s.high ≤ E →
        ∀ z, (a:ℝ) ≤ z → z ≤ E → Real k z)
      (start : ∀ z, a ≤ z → z ≤ a+30*j.s.high → z ≤ E → Side k z) : ∀ z ∈ Set.Icc s E, Side k z := by
    intro z hz
    by_cases short : a+3*j.s.high ≤ E
    · refine (iff z).mp (firm (fun y l h => ?_) short z (by exact_mod_cast as.trans hz.1) (by exact_mod_cast hz.2))
      obtain ⟨y,rfl⟩ := real_date l
      have h₃ : y ≤ a+3*j.s.high := by exact_mod_cast h
      exact (iff y).mpr (start y (by exact_mod_cast l) (h₃.trans (stride (by norm_num) a)) (h₃.trans short))
    exact start z (as.trans hz.1) ((hz.2.trans (not_le.mp short).le).trans (stride (by norm_num) a)) hz.2
  have own (u : ℝ) (l : (a:ℝ) ≤ u) (h' : u ≤ E) : e.Mem k u := by
    obtain ⟨u,rfl⟩ := real_date l
    exact mem_iff.mpr (here u ⟨by exact_mod_cast l,by exact_mod_cast h'⟩)
  cases dir
  · right
    obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    obtain ⟨old,row⟩ := donor (m:=n) (by omega) (prior_site j.A e.y n)
    refine grow (e.toLeft r) (Front.left e.Tie r.L) (fun z => left_iff (by omega)) (fun st sh => ?_) fun z az z₃ zE => ?_
    · exact W.firm_left (by omega) ga' (by exact_mod_cast ET') own st
    have tie : e.tied n z := ⟨old z (ua.trans az) z₃,here z ⟨az,zE⟩,
      q.link_stays55 f init big (by omega) da az (zE.trans Ed) (fun o ho => old o (ua.trans ho.1) (ho.2.trans z₃))
        (fun o ho => here o ⟨ho.1,ho.2.trans zE⟩) (joint_back.mpr meet)⟩
    intro m Lm mk
    rcases eq_or_lt_of_le (show m ≤ n by omega) with rfl|lt
    · exact tie
    obtain ⟨s',gs,su,mid,deep⟩ := row ⟨by omega,by omega⟩
    exact q.left_of_deep f init big lane seen lends Td gd loyal (k:=n) (s:=s') (E:=z) (by omega) (by omega) gs
      (su.trans (ua.trans az)) (zE.trans ET') (fun y hy => by
        rcases le_total y u with l|l
        · exact mid y hy.1 l
        exact old y l (hy.2.trans z₃)) deep z ⟨su.trans (ua.trans az),le_rfl⟩ m Lm lt
  left
  obtain ⟨old,row⟩ := donor (m:=k+1) (by omega) (forward_site j.A e.y k)
  refine grow (e.toRight r) (Front.right e.Tie r.R) (fun z => right_iff) (fun st sh => ?_) fun z az z₃ zE => ?_
  · exact W.firm_right (by omega) ga' (by exact_mod_cast ET') own st
  have tie : e.tied k z := ⟨here z ⟨az,zE⟩,old z (ua.trans az) z₃,
    q.link_stays55 f init big (by omega) da az (zE.trans Ed) (fun o ho => here o ⟨ho.1,ho.2.trans zE⟩)
      (fun o ho => old o (ua.trans ho.1) (ho.2.trans z₃)) (joint_contact.mpr meet)⟩
  intro m km mR
  rcases eq_or_lt_of_le km with rfl|lt
  · exact tie
  obtain ⟨s',gs,su,mid,deep⟩ := row ⟨by omega,by omega⟩
  exact q.right_of_deep f init big lane seen lends Td gd loyal (k:=k+1) (s:=s') (E:=z) (by omega) (by omega) gs
    (su.trans (ua.trans az)) (zE.trans ET') (fun y hy => by
      rcases le_total y u with l|l
      · exact mid y hy.1 l
      exact old y l (hy.2.trans z₃)) deep z ⟨su.trans (ua.trans az),le_rfl⟩ m lt mR

/-- A band member open on the left for 267 dwells has read a deep row on its right. -/
theorem Urgent.bare_deep (kl : r.L ≤ k) (kr : k < r.R) (gs : g+130*j.s.high ≤ s) (ET : s+271*j.s.high ≤ T)
    (stay : ∀ z ∈ Set.Icc s (s+271*j.s.high), member j.A (Seventeen.baseAt j.A e.y k) z)
    (bare : ∀ z ∈ Set.Icc s (s+267*j.s.high), ¬e.tied (k-1) z) :
    ∃ z ∈ Set.Icc s (s+267*j.s.high), ∀ y ∈ Set.Icc z (z+4*j.s.high), e.toRight r k y := by
  have ll := lane.l
  have hh := lane.h
  have on : k < j.s.Q := by omega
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
  have zT : z+4*j.s.high ≤ s+271*j.s.high := by
    refine (add_le_add_left zE _).trans ((le_of_eq ?_).trans (stride (show (270:Time) ≤ 271 by norm_num) s))
    ring
  have zd := ((le_self_add.trans zT).trans ET).trans Td
  have m : member j.A (Seventeen.baseAt j.A e.y k) z := stay z ⟨sz,le_self_add.trans zT⟩
  have live : (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).kind.live := by
    rw [show (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).kind = .member from m]; trivial
  have inner := q.bay_placed_inner f lane kl kr ((stride (by norm_num) v).trans (low.trans (gs'.trans sz)))
    (zd.trans (dusk_room55 j v)) (fun n o w y => seen n o w ⟨y.1,y.2.trans zd⟩) m false
  refine ⟨z,⟨sz,z₇⟩,q.right_of_deep f init big lane seen lends Td gd loyal kl kr (gs.trans sz) le_self_add
    (zT.trans ET) (fun y hy => stay y ⟨sz.trans hy.1,hy.2.trans zT⟩) ?_⟩
  by_contra! small
  refine no ⟨false,⟨live,fun h => ?_,?_⟩,.inl small⟩
  · have sib := paired_sibling h.1
    obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    have back := prior_site j.A e.y n
    have test₁ := q.early_tests (k:=n) (by omega) (zd.trans (dusk_room55 j v))
    have eq : near j.A (Seventeen.baseAt j.A e.y n) true = Seventeen.baseAt j.A e.y (n+1) := forward_site j.A e.y n
    have claim := actual_peer (j:=true) test₁ j.ground (j.protocol f).table (low.trans (gs'.trans sz)) le_rfl
      (q.old_young55 f init big (by omega) zd)
    rw [eq,Bool.not_true] at claim
    rw [back] at sib
    have meet : j.contact (Seventeen.baseAt j.A e.y (n+1)) false z := by
      unfold contact
      rw [back]
      exact sib
    have tie : e.tied n z := ⟨claim m inner sib,m,joint_back.mpr meet⟩
    exact bare z ⟨sz,z₇⟩ tie
  intro h
  change protectedNow (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩) false at h
  rcases h with ⟨_,tip⟩|⟨ext,_⟩|⟨⟨k,g⟩,_⟩|⟨g,_⟩
  · exact inner tip
  · rw [show (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).kind = .member from m] at ext
    simp [Kind.extension] at ext
  · exact Kind.noConfusion (m.symm.trans g)
  exact Kind.noConfusion (m.symm.trans g)
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.bare_deep
