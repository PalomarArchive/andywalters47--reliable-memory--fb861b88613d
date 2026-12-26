module

public import Mine.TracesAge
public import Gacs.Paper.S17.ScarBorder
public import Finish.RowOn
public import Finish.Young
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

/-! `calm`: no refill of a bay is ever under an order to retire at an age above U-2Q. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Fifteen
open scoped Classical ENNReal
noncomputable section
def Scan.later {s : Level} {S D : Type} {A : Scene s S D} {f : Gap15.Fields A} {I : Set ℤ}
    {a b T : Time} (S : Scan f I a T) (ab : a ≤ b) : Scan f I b T :=
  ⟨⟨⟨S.ground,S.short,fun y m w s z => S.survey y m w (ab.trans s) z⟩,
    fun y m => (S.margin y m).narrow (add_le_add_left ab _) le_rfl⟩,S.work,S.strict,S.germ,S.width,S.ratio,S.room⟩
end
end Gacs.Paper.Seventeen
namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m : ℕ} {a b c s t v w T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

theorem Urgent.early_tests (q : e.Urgent i v a b) (on : k < j.s.Q) (hi : t ≤ v+60000000*j.s.high) :
    FrontTests j.A (Seventeen.baseAt j.A e.y k) (v+45560*j.s.high) t := by
  have rows := span_rows (u:=v+39860*j.s.high) q.hit q.room le_self_add hi
  have ps : purged j.A (v+39860*j.s.high) = v+45560*j.s.high := by
    change v+39860*j.s.high+5700*j.s.high = _; ring
  have := rows k on
  rwa [ps] at this

theorem late_le {x y : ℕ} (xy : x ≤ y) : v+(x:Time)*j.s.high ≤ v+(y:Time)*j.s.high :=
  add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast xy) zero_le) _

/-- Two members of a column two dwells apart. -/
theorem Urgent.steady_row (q : e.Urgent i v a b) (on : k < j.s.Q) (hi : T ≤ v+60000000*j.s.high) :
    Steady j (Seventeen.baseAt j.A e.y k) (v+45563*j.s.high) T := by
  intro s hs t ht st ts ms mt
  have test := q.early_tests on hi
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have all := still_member (j:=j) (x:=Seventeen.baseAt j.A e.y k) (E:=v+45560*j.s.high) (α:=s) (β:=t)
    (by
      refine le_trans ?_ le_add_self
      exact le_mul_of_one_le_left zero_le (by norm_num))
    (by
      refine le_trans (le_of_eq ?_) ((add_le_add_right (mul_le_mul_of_nonneg_right
        (show (45561:Time) ≤ 45563 by norm_num) zero_le) v).trans hs.1)
      change v+45560*j.s.high+j.s.high = _
      ring)
    (fun w h => test.check (.inl rfl) h.1 (h.2.trans ht.2))
    (fun s w h => test.check (.inr ⟨s,rfl⟩) h.1 (h.2.trans ht.2)) ms st
    (ts.trans_lt (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _)) mt
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) s t :=
    ⟨j.ground,st,all,fun w h => test.check (.inl rfl) ((add_le_add_right (mul_le_mul_of_nonneg_right
      (show (45560:Time) ≤ 45563 by norm_num) zero_le) v).trans (hs.1.trans h.1)) (h.2.trans ht.2)⟩
  exact run_round run (n:=2) (by exact_mod_cast ts)

/-- The band and its two lips. -/
theorem Urgent.tame_row (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (wide : r.L < r.R) (kl : r.L ≤ k+1) (kr : k ≤ r.R)
    (hi : T ≤ v+60000000*j.s.high) (seen : e.planted r a T) :
    Tame j (Seventeen.baseAt j.A e.y k) (v+45563*j.s.high) T := by
  have ll := lane.l
  have hh := lane.h
  have on : k < j.s.Q := by omega
  have test := q.early_tests on hi
  refine ⟨fun w hw => test.check (.inl rfl) ((add_le_add_right (mul_le_mul_of_nonneg_right
      (show (45560:Time) ≤ 45563 by norm_num) zero_le) v).trans hw.1) hw.2,
    fun w hw no live => (Nat.le_add_right _ _).trans_lt (q.after_early f init big on
      ⟨(add_le_add_right (mul_le_mul_of_nonneg_right
        (show (45327:Time) ≤ 45563 by norm_num) zero_le) v).trans hw.1,hw.2.trans hi⟩ no live),?_⟩
  intro w hw mem
  have pos : (0:ℤ) < j.A.M.B := by exact_mod_cast j.A.M.width
  have rl := r.le
  obtain ⟨n,n₀,n₁,n₂,n₃⟩ : ∃ n, r.L ≤ n ∧ n < r.R ∧ k ≤ n+1 ∧ n ≤ k+1 := by
    by_cases h : r.L ≤ k
    · by_cases h' : k < r.R
      · exact ⟨k,h,h',by omega,by omega⟩
      exact ⟨r.R-1,by omega,by omega,by omega,by omega⟩
    exact ⟨r.L,le_rfl,by omega,by omega,by omega⟩
  have eq := near_donor_column (q.broad f lane.shoal hi seen)
    (x:=Seventeen.baseAt j.A e.y k) ⟨_,in_opening n₀ n₁,by
      unfold Seventeen.baseAt
      rw [abs_le]
      have : (k:ℤ)*j.A.M.B ≤ (n+1:ℤ)*j.A.M.B := mul_le_mul_of_nonneg_right (by exact_mod_cast n₂) pos.le
      have : (n:ℤ)*j.A.M.B ≤ (k+1:ℤ)*j.A.M.B := mul_le_mul_of_nonneg_right (by exact_mod_cast n₃) pos.le
      constructor <;> linarith⟩ (by
    refine le_trans (le_of_eq ?_) ((add_le_add_right (mul_le_mul_of_nonneg_right
      (show (5654:Time) ≤ 45563 by norm_num) zero_le) v).trans hw.1)
    ring) hw.2 mem
  have addr : (j.A.F (j.h (Seventeen.baseAt j.A e.y k) w)).addr.val = (k:ℤ) := by
    have : e.y+(k:ℤ)*j.A.M.B = e.y+(j.A.F (j.h (Seventeen.baseAt j.A e.y k) w)).addr.val*j.A.M.B := eq
    exact (mul_right_cancel₀ pos.ne' (by omega : (k:ℤ)*j.A.M.B = _*j.A.M.B)).symm
  have pl := (member_place (legal_spot j (Seventeen.baseAt j.A e.y k) w) mem).2.2
  change place (spot j (Seventeen.baseAt j.A e.y k) w) =
    (j.A.F (j.h (Seventeen.baseAt j.A e.y k) w)).addr.val at pl
  rw [pl,addr]
  omega

/-- A link stays on its pitch or goes to the next one. -/
theorem link_site {x y : ℤ} (l : link j.A ⟨x,s⟩ ⟨y,t⟩) : y = x ∨ y = x+j.A.M.B ∨ y = x-j.A.M.B := by
  rcases l with h|(h|h)|⟨_,_,r,h,_⟩
  · exact .inl h.1.symm
  · exact .inr (.inl h.2.1)
  · have : x = y+j.A.M.B := h.2.1
    exact .inr (.inr (by omega))
  change x = Ten.shift y r j.A.M.B at h
  unfold Ten.shift at h
  cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;> omega

theorem site_inj {l : ℕ} : Seventeen.baseAt j.A e.y k = Seventeen.baseAt j.A e.y l → k = l := by
  intro h
  have pos : (0:ℤ) < j.A.M.B := by exact_mod_cast j.A.M.width
  unfold Seventeen.baseAt at h
  exact_mod_cast mul_right_cancel₀ pos.ne' (by omega : (k:ℤ)*j.A.M.B = (l:ℤ)*j.A.M.B)

/-- The age of a band member is, up to 1126800 steps, the age of a lip member shortly before. -/
theorem Urgent.bay_age (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (kl : r.L ≤ k) (kr : k < r.R)
    (start : v+51200*j.s.high ≤ t) (hi : t ≤ v+60000000*j.s.high) (seen : e.planted r a t)
    (mem : member j.A (Seventeen.baseAt j.A e.y k) t) :
    ∃ base, base+4*j.s.Q < j.s.U ∧
      round j.s.U 1126800 base (spot j (Seventeen.baseAt j.A e.y k) t).age.on := by
  have ll := lane.l
  have hh := lane.h
  have wide := kl.trans_lt kr
  have size := r.middle (by omega) (by omega)
  unfold delta at size
  have posH : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have pos : (0:ℤ) < j.A.M.B := by exact_mod_cast j.A.M.width
  obtain ⟨D,hD⟩ := exists_add_of_le start
  let g : Time := v+45567*j.s.high+D
  have gt : t = g+((5633:ℕ):Time)*j.s.high := by unfold g; rw [hD]; push_cast; ring
  have g₀ : v+45567*j.s.high ≤ g := le_self_add
  have low : v+45563*j.s.high+j.s.high < g := by
    refine lt_of_lt_of_le ?_ g₀
    calc v+45563*j.s.high+j.s.high = v+45564*j.s.high := by ring
      _ < _ := add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) posH) _
  have twenty : v+20*j.s.high ≤ g :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (20:Time) ≤ 45567) zero_le) v).trans g₀
  let X := Seventeen.baseAt j.A e.y
  let lo := X r.L
  let up := X r.R
  have place_eq (m : ℕ) : X m = Nineteen.place j.s e.y m := rfl
  have B := (q.scanner f (l:=lo) (r:=up) (le_add_of_nonneg_right (by positivity)) (by
      have : (r.R:ℤ)*j.A.M.B ≤ (j.s.Q:ℤ)*j.A.M.B := mul_le_mul_of_nonneg_right (by exact_mod_cast r.inside) pos.le
      change e.y+(r.R:ℤ)*j.A.M.B ≤ e.y+(j.s.Q:ℤ)*j.A.M.B
      omega) (by
      have : (r.R:ℤ)*j.A.M.B ≤ ((r.L+21:ℕ):ℤ)*j.A.M.B := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r.R ≤ r.L+21)) pos.le
      change e.y+(r.R:ℤ)*j.A.M.B ≤ e.y+(r.L:ℤ)*j.A.M.B+((21:ℕ):ℤ)*j.A.M.B
      push_cast at this ⊢
      linarith)).later twenty
  have kin : X k ∈ Set.Ico lo up := by
    have h₁ : (r.L:ℤ)*j.A.M.B ≤ (k:ℤ)*j.A.M.B := mul_le_mul_of_nonneg_right (by exact_mod_cast kl) pos.le
    have h₂ : (k:ℤ)*j.A.M.B < (r.R:ℤ)*j.A.M.B := mul_lt_mul_of_pos_right (by exact_mod_cast kr) pos
    change e.y+(r.L:ℤ)*j.A.M.B ≤ e.y+(k:ℤ)*j.A.M.B ∧ e.y+(k:ℤ)*j.A.M.B < e.y+(r.R:ℤ)*j.A.M.B
    omega
  obtain ⟨y,yo,yg,_,path⟩ := B.source (actualPurge j) (x:=X k) (t:=t) (by
    rw [gt]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) hi (.inl mem) (by
      change (j.A.F (j.A.h (X k) t)).kind.live
      rw [show (j.A.F (j.A.h (X k) t)).kind = .member from mem]; trivial)
  -- the lips
  have early {z : Time} (h : v+20*j.s.high ≤ z) : a ≤ z :=
    (le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans le_self_add))).trans h
  have lipX {m : ℕ} (fl : flank (j:=j) r m) {z : Time} (zg : v+20*j.s.high ≤ z) (zt : z ≤ t) :
      member j.A (X m) z := (seen m fl z ⟨early zg,zt⟩).1
  have flankL : flank (j:=j) r (r.L-1) := ⟨by omega,by omega⟩
  have flankR : flank (j:=j) r r.R := ⟨by omega,by omega⟩
  have loL : lo-j.A.M.B = X (r.L-1) := by
    change e.y+(r.L:ℤ)*j.A.M.B-j.A.M.B = e.y+((r.L-1:ℕ):ℤ)*j.A.M.B
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have pin : pins j.A lo up (v+20*j.s.high) t := by
    rintro y (rfl|rfl) z hz
    · rw [loL]; exact lipX flankL hz.1.le hz.2
    exact lipX flankR hz.1.le hz.2
  have within {m : ℕ} (h : X m ∈ Set.Ico lo up) : r.L ≤ m ∧ m < r.R := by
    have h₁ : e.y+(r.L:ℤ)*j.A.M.B ≤ e.y+(m:ℤ)*j.A.M.B := h.1
    have h₂ : e.y+(m:ℤ)*j.A.M.B < e.y+(r.R:ℤ)*j.A.M.B := h.2
    constructor
    · exact_mod_cast le_of_mul_le_mul_right (by omega : (r.L:ℤ)*j.A.M.B ≤ (m:ℤ)*j.A.M.B) pos
    exact_mod_cast lt_of_mul_lt_mul_right (by omega : (m:ℤ)*j.A.M.B < (r.R:ℤ)*j.A.M.B) pos.le
  have beside {m : ℕ} (m0 : 0 < m) {x y : ℤ} {s u : Time} (l : link j.A ⟨x,s⟩ ⟨y,u⟩) (hx : x = X m) :
      ∃ n, y = X n ∧ n ≤ m+1 ∧ m ≤ n+1 := by
    rcases link_site l with h|h|h
    · exact ⟨m,h.trans hx,by omega,by omega⟩
    · refine ⟨m+1,?_,by omega,by omega⟩
      rw [h,hx]; change e.y+(m:ℤ)*j.A.M.B+j.A.M.B = e.y+((m+1:ℕ):ℤ)*j.A.M.B
      push_cast; ring
    refine ⟨m-1,?_,by omega,by omega⟩
    rw [h,hx]; change e.y+(m:ℤ)*j.A.M.B-j.A.M.B = e.y+((m-1:ℕ):ℤ)*j.A.M.B
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have tame {m : ℕ} (h₁ : r.L ≤ m+1) (h₂ : m ≤ r.R) := q.tame_row f init big lane wide h₁ h₂ hi seen
  let P : ℕ → Prop := fun n => n+4*j.s.Q < j.s.U
  let Good : Fifteen.Event → Prop := fun y => y.x ∈ Set.Ico lo up →
    ∃ m, y.x = X m ∧ r.L ≤ m ∧ m < r.R ∧ Slab X j P g r.L m y.t
  have one : ∀ y z : Fifteen.Event, link j.A y z → g ≤ y.t → z.t ≤ t → Good y → Good z := by
    rintro ⟨x,s⟩ ⟨y,u⟩ l gs ut good hz
    change g ≤ s at gs
    change u ≤ t at ut
    have su : s ≤ u := (Fifteen.displacement j.A _ _ l).1
    by_cases hy : x ∈ Set.Ico lo up
    · obtain ⟨m,eq,m₀,m₁,slab⟩ := good hy
      change x = X m at eq
      obtain ⟨n,eq',n₀,n₁⟩ := beside (by omega) l eq
      subst eq; subst eq'
      obtain ⟨w₀,w₁⟩ := within hz
      obtain ⟨held,z,z',sz,sz',rr⟩ := trail_step (low.trans_le gs) ut (tame (by omega) (by omega))
        (tame (by omega) (by omega)) slab.held l
      exact ⟨n,rfl,w₀,w₁,slab.next (q.steady_row (by omega) hi) low (su.trans ut) su n₁ n₀ m₀ (by omega) w₀
        (by omega) held sz sz' rr⟩
    have gu : v+20*j.s.high < s := by
      refine lt_of_lt_of_le ?_ gs
      refine lt_of_le_of_lt ?_ low
      refine le_trans ?_ le_self_add
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    obtain ⟨K,eq,K₀,K₁,fl⟩ : ∃ K, x = X K ∧ r.L ≤ K+1 ∧ K ≤ r.R ∧ flank (j:=j) r K := by
      rcases pin.identify j.ground gu (su.trans ut) hy hz l with h|h
      · exact ⟨r.L-1,h.trans loL,by omega,by omega,flankL⟩
      exact ⟨r.R,h,by omega,le_rfl,flankR⟩
    obtain ⟨n,eq',n₀,n₁⟩ := beside (by omega) l eq
    subst eq; subst eq'
    obtain ⟨w₀,w₁⟩ := within hz
    obtain ⟨held,z,z',sz,sz',rr⟩ := trail_step (low.trans_le gs) ut (tame K₀ K₁)
      (tame (by omega) (by omega)) (.inl (lipX fl gu.le (su.trans ut))) l
    have zl : v+20*j.s.high ≤ z := by
      have h₁ : v+45563*j.s.high ≤ z := (lt_of_add_lt_add_right ((low.trans_le gs).trans sz.2.1)).le
      exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans h₁
    have zt := sz.1.trans (su.trans ut)
    have young := q.long_young lane.cover fl (w:=z) ⟨early zl,zt.trans (hi.trans q.room.le)⟩ (zt.trans hi)
      (fun n o w y => seen n o w ⟨y.1,y.2.trans zt⟩)
    change (spot j (X K) z).age.on+4*j.s.Q < j.s.U at young
    exact ⟨n,rfl,w₀,w₁,Slab.enter w₀ (by omega) held (gs.trans su) young (on_lt (spot j (X K) z).age) sz' rr⟩
  have all : ∀ y ps z, Fifteen.path j.A y ps z → g ≤ y.t → z.t ≤ t → Good y → Good z := by
    intro y ps z c
    induction c with
    | nil => exact fun _ _ h => h
    | @step y w z ps l c ih =>
      intro gy zt good
      have yw := (Fifteen.displacement j.A _ _ l).1
      have wz := Fifteen.ordered j.A c
      exact ih (gy.trans yw) zt (one y w l gy (wz.trans zt) good)
  obtain ⟨ps,c⟩ := path
  obtain ⟨m,eq,m₀,m₁,slab⟩ := all y ps _ c yg le_rfl (fun h => (yo h).elim) kin
  have : k = m := site_inj eq
  subst this
  obtain ⟨base,hb,rr⟩ := slab.last (N:=5633) (q.steady_row (by omega) hi) low le_rfl m₀ (by omega) mem gt.le
  exact ⟨base,hb,rr⟩

/-- A newborn has the order and the age of its donor, which gives nothing when it is forged. -/
theorem born_unforged {x : ℤ} {dir : Bool} {u : Time} (f : funded j.s) (h : Ingress j.A x u t dir)
    (m : member j.A x t) :
    ¬((j.A.F (j.h x t)).doomed = true ∧ j.s.U-2*j.s.Q < (j.A.F (j.h x t)).age.val) := by
  have give := (h.issued m (j.protocol f).heal).2.2.1.2.2.2.2.2.1
  have site := donorSite h
  obtain ⟨caller,ex⟩ : ∃ caller, explains (Gap15.seen j.A x u) (atCell j.A ⟨x,t⟩) caller dir := by
    rcases h.2.1 with ⟨_,g⟩|⟨_,g⟩ <;> exact ⟨_,g⟩
  have eq := ex.2.2.2.2
  have pos : (Gap15.seen j.A x u).side dir = j.A.F (j.A.h (near j.A x dir) u) := congrArg j.A.F site
  have dd₀ := congrArg (fun c : Cell j.s => c.toHead.doomed) eq
  have dd : (j.A.F (j.h x t)).doomed = true → ((Gap15.seen j.A x u).side dir).doomed = true :=
    fun h => Fourteen.animate_marked _ _ (dd₀.symm.trans h)
  have aa₀ := congrArg (fun c : Cell j.s => c.toHead.age.val) eq
  have aa : (j.A.F (j.h x t)).age.val = ((Gap15.seen j.A x u).side dir).age.val := aa₀
  rw [pos] at dd aa
  rw [aa]
  exact fun h => give ⟨dd h.1,h.2⟩

/-- **A refill is never marked above age U-2Q** in the first sixty million dwells, on either clock. -/
theorem Refill.young (h : e.Refill v k a t w) (size : 100000000000 ≤ j.s.Q)
    (hw : w ≤ v+60000000*j.s.high) : h.unforged := by
  intro z hz bad
  obtain ⟨dir,u,born⟩ := h.born
  have va : v ≤ a := le_trans le_self_add h.after.le
  have short : z ≤ a+((60000000:ℕ):Time)*j.s.high := by
    rw [Nat.cast_ofNat]
    exact ((hz.2.trans h.act.before.le).trans hw).trans (add_le_add_left va _)
  exact refill_open born.born (h.run.until hz.1 hz.2) short size bad.1 bad.2

/-- `calm`, from nothing but the size. -/
theorem Urgent.calm_holds (q : e.Urgent i v c b) (_ : funded j.s) (_ : j.startBirth)
    (_ : 400000000 ≤ p.plan.R) (_ : e.Bay r) (_ : r.L ≤ k) (_ : k < r.R)
    (hw : w ≤ v+60000000*j.s.high) (_ : e.planted r c w) (h : e.Refill v k a t w) : h.unforged :=
  h.young q.core.size hw

/-- The facts about single refills that are still open. -/
structure OpenFacts (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (T : Finset Time) : Prop where
  thick : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ dusk j v → e.Refill v k a t w → ∀ side,
    ¬supportsAt (Control.cells (j.readControl (Seventeen.baseAt j.A e.y k) t)) side →
      ((j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.depth (!side)).val ≤ delta →
        e.nearRoot r v T (grace r k) w
  tips : ∀ {k a t w s}, r.L ≤ k → k < r.R → w ≤ dusk j v → ∀ (h : e.Refill v k a t w), h.openOn s →
    (∃ o ∈ Set.Icc a t,
      (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) o)).healing.val = healSpan) → e.nearRoot r v T 1172 w

theorem Urgent.facts_of (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (out : e.planted r c (dusk j v)) {T : Finset Time}
    (h : e.OpenFacts r v T) : e.RefillFacts r v T := by
  have budget : dusk j v ≤ v+60000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact ⟨fun kl kr hw g => q.calm_holds f init big lane kl kr (hw.trans budget)
      (fun n o x y => out n o x ⟨y.1,y.2.trans hw⟩) g,
    fun kl kr hw g => q.pair_holds f init big lane kl kr (hw.trans budget) g,h.thick,h.tips⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.bay_age
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.calm_holds
