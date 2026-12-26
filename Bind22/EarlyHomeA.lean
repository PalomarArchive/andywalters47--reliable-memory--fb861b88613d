module

public import Short22.EarlyRow
public import Mine.ShoreOver
public import Mine.TracesDepth
public import Bind22.WallBase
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

/-! A birth in the end band before dawn is a birth from our own colony. The donor of a member announces only with
stored depth over 21 on its far side, which is a row of 22 live letters of its colony read at most 44 dwells before.
In the 21 pitches next to the inner rim such a row of a foreign colony reaches the row outside the opening, or the
pitch of the opening just beyond those 21. `hosted_run_w` follows `SidePen.follow` of `Mine/NearSidePen.lean`. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Fifteen (atCell)
open Gap15 (near viewed Table)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {t c T : Time} {r : Bool} {n : ℕ} {o : ℤ} {I : Set ℤ}

/-- Stored depth over n on a live letter of colony o: n sites further there was a live letter of colony o, at most
2n dwells before. -/
theorem hosted_run_w (g : Ground A) (w : liveWatch A) (law : Table A) (width : A.M.B = s.B)
    (warm : A.M.P.upper ≤ c) (view : ∀ y ∈ I, ∀ u ∈ Set.Icc c T, viewed A y u)
    (loc : ∀ m : ℕ, m < n → x+(m:ℤ)*(sign r*A.M.B) ∈ I) (stop : t ≤ T)
    (enough : c+n*(2*A.M.P.upper) ≤ t) (wrong : hosted A o x t) (high : n < depthAt A x t r) :
    ∃ u ∈ Set.Icc c t, hosted A o (x+(n:ℤ)*(sign r*A.M.B)) u := by
  induction n generalizing x t with
  | zero => exact ⟨t,⟨by simpa using enough,le_rfl⟩,by simpa using wrong⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at enough
    have ct : c ≤ t := le_self_add.trans (le_self_add.trans enough)
    obtain ⟨v,before,early,write,next,kin,edge⟩ := watched g w
      (view x (by simpa using loc 0 (Nat.succ_pos n)) t ⟨ct,stop⟩) wrong.1 (warm.trans ct) high
    have due := le_of_add_le_add_right (enough.trans early.le)
    have hi := before.le.trans stop
    have bad : hosted A o x v :=
      ⟨kin.1,by unfold Twelve.colony;rw [index_kept law wrong.1 kin.1 write];exact wrong.2⟩
    have other := bad.pair width kin edge
    have eq (m : ℕ) : x+((↑(m+1:ℕ)):ℤ)*(sign r*A.M.B) = near A x r+(m:ℤ)*(sign r*A.M.B) := by
      cases r <;> simp [Gap15.near,Ten.shift,sign] <;> ring
    rw [eq]
    obtain ⟨u,hu,h⟩ := ih (fun m hm => by rw [←eq]; exact loc (m+1) (Nat.succ_lt_succ hm)) hi due other next
    exact ⟨u,⟨hu.1,hu.2.trans before.le⟩,h⟩
end
end Gacs.Paper.Seventeen

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x O : ℤ} {i m n k : ℕ}
  {a b s t u v w z T : Time} {r : Rims j.s} {dir : Bool}
namespace RecoveryWindow
variable {e : j.RecoveryWindow}
namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- Every site within 40 pitches of the row is observed from 20 dwells after the strike. -/
theorem row_view_w (zone : x ∈ Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B))
    (day : v+20*j.s.high ≤ t) (last : t ≤ v+60000000*j.s.high) : viewed j.A x t :=
  (near_area (by have := q.core.size; omega) q.hit q.room).viewAt
    (le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self) zone ⟨day,last⟩

/-- `hosted_run_w` from a pitch of the row, for at most 21 steps. -/
theorem row_run_w (f : funded j.s) (dir : Bool) (hn : n ≤ 21) (on : m < j.s.Q)
    (last : T ≤ v+60000000*j.s.high) (stop : t ≤ T) (enough : v+64*j.s.high ≤ t)
    (wrong : hosted j.A O (Seventeen.baseAt j.A e.y m) t)
    (high : n < depthAt j.A (Seventeen.baseAt j.A e.y m) t dir) :
    ∃ u ∈ Set.Icc (v+22*j.s.high) t,
      hosted j.A O (Seventeen.baseAt j.A e.y m+(n:ℤ)*(sign dir*(j.s.B:ℤ))) u := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have up : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have nn : ((n:ℕ):Time) ≤ 21 := by exact_mod_cast hn
  have time : v+22*j.s.high+(n:Time)*(2*j.s.high) ≤ t :=
    calc v+22*j.s.high+(n:Time)*(2*j.s.high) ≤ v+22*j.s.high+21*(2*j.s.high) :=
          add_le_add_right (mul_le_mul_of_nonneg_right nn zero_le) _
      _ = v+64*j.s.high := by ring
      _ ≤ t := enough
  refine hosted_run_w (I:=Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B)) (c:=v+22*j.s.high) (T:=T)
    j.ground (actualStrict j).watch (j.protocol f).table rfl ?_ ?_ ?_ stop time wrong high
  · exact le_trans (le_mul_of_one_le_left zero_le (by norm_num)) le_add_self
  · intro y hy u hu
    exact q.row_view_w hy ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hu.1)
      (hu.2.trans last)
  intro l hl
  have l₀ : (0:ℤ) ≤ (l:ℤ)*j.s.B := by positivity
  have l₁ : (l:ℤ)*j.s.B ≤ 21*(j.s.B:ℤ) := mul_le_mul_of_nonneg_right (by omega) pos.le
  have m₀ : (0:ℤ) ≤ (m:ℤ)*j.s.B := by positivity
  have m₁ : (m:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have top : ((j.s.Q:ℤ)+40)*j.s.B = (j.s.Q:ℤ)*j.s.B+40*j.s.B := by ring
  have turn : (l:ℤ)*(sign dir*(j.s.B:ℤ)) = sign dir*((l:ℤ)*j.s.B) := by ring
  change e.y-40*(j.s.B:ℤ) ≤ e.y+(m:ℤ)*j.s.B+(l:ℤ)*(sign dir*(j.s.B:ℤ)) ∧
    e.y+(m:ℤ)*j.s.B+(l:ℤ)*(sign dir*(j.s.B:ℤ)) ≤ e.y+((j.s.Q:ℤ)+40)*j.s.B
  rw [turn,top]
  cases dir <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- The donor of a birth on the row. It is a member of the colony of the newborn at the read, and at a read at most
two dwells earlier it stored depth over 21 on its far side. -/
theorem birth_donor_w (f : funded j.s) (on : k < j.s.Q) (early : v+26*j.s.high ≤ z)
    (last : z ≤ v+60000000*j.s.high) (grant : Restored j.A (Seventeen.baseAt j.A e.y k) dir u z t) :
    belonging j.A (Fifteen.baseAt j.A ⟨Seventeen.baseAt j.A e.y k,z⟩) (Seventeen.baseAt j.A e.y k) z ∧
    belonging j.A (Fifteen.baseAt j.A ⟨Seventeen.baseAt j.A e.y k,z⟩)
      (near j.A (Seventeen.baseAt j.A e.y k) dir) u ∧
    ∃ s, s < u ∧ u < s+2*j.s.high ∧
      hosted j.A (Fifteen.baseAt j.A ⟨Seventeen.baseAt j.A e.y k,z⟩) (near j.A (Seventeen.baseAt j.A e.y k) dir) s ∧
      21 < depthAt j.A (near j.A (Seventeen.baseAt j.A e.y k) dir) s dir := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have new : member j.A (Seventeen.baseAt j.A e.y k) z := grant.held z ⟨le_rfl,grant.ordered⟩
  obtain ⟨-,-,can,wish,-⟩ := grant.born.issued new (j.protocol f).heal
  obtain ⟨-,base,kind,-⟩ := grant.born.copy (j.protocol f).table rfl
  have here : member j.A (near j.A (Seventeen.baseAt j.A e.y k) dir) u := kind.trans new
  have gu : v+25*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) (early.trans grant.short.le))
    ring
  have ul : u ≤ v+60000000*j.s.high := grant.before.le.trans last
  have zone : near j.A (Seventeen.baseAt j.A e.y k) dir ∈
      Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B) := by
    have k₀ : (0:ℤ) ≤ (k:ℤ)*j.s.B := by positivity
    have k₁ : (k:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    have top : ((j.s.Q:ℤ)+40)*j.s.B = (j.s.Q:ℤ)*j.s.B+40*j.s.B := by ring
    have step : near j.A (Seventeen.baseAt j.A e.y k) dir =
        if dir then e.y+(k:ℤ)*j.s.B+j.s.B else e.y+(k:ℤ)*j.s.B-j.s.B := rfl
    rw [step,Set.mem_Icc,top]
    cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have big' {s t : Time} (st : s ≤ t) : v+s*j.s.high ≤ v+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have act : (j.A.F (j.A.h (near j.A (Seventeen.baseAt j.A e.y k) dir) u)).kind.live := by
    rw [show (j.A.F (j.A.h (near j.A (Seventeen.baseAt j.A e.y k) dir) u)).kind = .member from here]; trivial
  have view := q.row_view_w zone ((big' (by norm_num)).trans gu) ul
  obtain ⟨s,su,us,made⟩ := recent_input j.ground view act
    ((le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 25)).trans (le_add_self.trans gu))
  have rule : Control.Follows (j.readControl (near j.A (Seventeen.baseAt j.A e.y k) dir) s)
    (j.cell (j.A.h (near j.A (Seventeen.baseAt j.A e.y k) dir) u)).2 := j.physical (atTime j.A.h s) _ _ made
  have ann := wish_read rule (by
    intro no
    exact Kind.noConfusion ((show Kind.member = Kind.vac from here.symm.trans no))) wish
  have before : member j.A (near j.A (Seventeen.baseAt j.A e.y k) dir) s := ann.1.2.1
  have live : (atCell j.A ⟨near j.A (Seventeen.baseAt j.A e.y k) dir,s⟩).kind.live := by
    rw [show (atCell j.A ⟨near j.A (Seventeen.baseAt j.A e.y k) dir,s⟩).kind = .member from before]; trivial
  have own : belonging j.A (Fifteen.baseAt j.A ⟨Seventeen.baseAt j.A e.y k,z⟩)
      (near j.A (Seventeen.baseAt j.A e.y k) dir) u := ⟨base,here⟩
  have host := (q.near_named f ((big' (by norm_num)).trans gu) ul zone here).2 own
  refine ⟨⟨rfl,new⟩,own,s,su,us,⟨live,?_⟩,?_⟩
  · unfold Twelve.colony
    rw [index_kept (j.protocol f).table host.1 live made]
    exact host.2
  have := ann.2.1
  rw [Bool.not_not] at this
  exact this

/-- A birth in the end band from 70 dwells after the strike on comes from our own colony: the newborn and its
donor have base `e.y`, the newborn has the address of its pitch, and the row goes on toward the donor. `far` is the
first half of `stub_left_all` and `stub_right_all` (`far_of_rim_w` below). The two gates ask that no letter of
another colony stands at the one pitch of the opening next to the 21 pitches at the inner rim. -/
theorem early_home_w (f : funded j.s) (cover : e.nearClear r) (tip : r.L = 0 ∨ r.R = j.s.Q) (deep : 22 ≤ r.length)
    (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (far : ∀ O, O ≠ e.y → ∀ m, r.L ≤ m → m < r.R → (r.L = 0 → m+21 < r.R) → (r.R = j.s.Q → r.L+21 ≤ m) →
      ∀ w ∈ Set.Icc (v+22*j.s.high) T, ¬belonging j.A O (Seventeen.baseAt j.A e.y m) w)
    (gateL : r.L = 0 → ∀ w ∈ Set.Icc (v+22*j.s.high) T,
      ¬stray j.A e.y (Seventeen.baseAt j.A e.y (r.R-22)) w)
    (gateR : r.R = j.s.Q → ∀ w ∈ Set.Icc (v+22*j.s.high) T,
      ¬stray j.A e.y (Seventeen.baseAt j.A e.y (r.L+21)) w)
    (kl : r.L ≤ k) (kr : k < r.R) (early : v+70*j.s.high ≤ z) (tT : t ≤ T)
    (grant : Restored j.A (Seventeen.baseAt j.A e.y k) dir u z t) :
    belonging j.A e.y (Seventeen.baseAt j.A e.y k) z ∧
      (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).addr.val = (k:ℤ) ∧
      belonging j.A e.y (near j.A (Seventeen.baseAt j.A e.y k) dir) u ∧ Support.onward j.s k dir := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have ends := r.ends
  have inside := r.inside
  unfold delta at ends
  unfold Rims.length at deep
  have on : k < j.s.Q := kr.trans_le inside
  have zT : z ≤ T := grant.ordered.trans tT
  have zl : z ≤ v+60000000*j.s.high := zT.trans last
  have big' {s t : Time} (st : s ≤ t) : v+s*j.s.high ≤ v+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  obtain ⟨own,don,s,su,us,host,high⟩ := q.birth_donor_w f on ((big' (by norm_num)).trans early) zl grant
  obtain ⟨O,hO⟩ : ∃ O, O = Fifteen.baseAt j.A ⟨Seventeen.baseAt j.A e.y k,z⟩ := ⟨_,rfl⟩
  rw [←hO] at own don host
  by_cases same : O = e.y
  · rw [same] at own don
    have addr : (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).addr.val = (k:ℤ) := by
      have h₁ : e.y+(k:ℤ)*j.s.B-(atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).addr.val*(j.s.B:ℤ) = e.y := own.1
      have h₂ : (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).addr.val*(j.s.B:ℤ) = (k:ℤ)*j.s.B := by omega
      exact mul_right_cancel₀ pos.ne' h₂
    refine ⟨own,addr,don,?_⟩
    have up : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
    have inn : innerAddr j.s ((atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).addr.val+sign dir) :=
      grant.inward_w j.ground (j.protocol f) (first_tests q.hit q.room on zl)
        (lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) up) _) early) le_rfl
    rw [addr] at inn
    unfold innerAddr at inn
    cases dir <;> simp only [Support.onward,sign,Bool.false_eq_true,ite_false,ite_true] at inn ⊢ <;> omega
  exfalso
  have gu : v+69*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) (early.trans grant.short.le))
    ring
  have gs : v+67*j.s.high ≤ s := by
    refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (gu.trans us.le))
    ring
  have enough : v+64*j.s.high ≤ s := (big' (by norm_num)).trans gs
  have sT : s ≤ T := su.le.trans (grant.before.le.trans zT)
  have zdate : z ∈ Set.Icc (v+22*j.s.high) T := ⟨(big' (by norm_num)).trans early,zT⟩
  have off {y : ℤ} {w : Time} (h : hosted j.A O y w) : stray j.A e.y y w :=
    ⟨h.1,fun g => same (h.2.symm.trans g)⟩
  have body (l : ℕ) (hl : l < j.s.Q) :
      Seventeen.baseAt j.A e.y l ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B) := by
    have l₀ : (0:ℤ) ≤ (l:ℤ)*j.s.B := by positivity
    have l₁ : (l:ℤ)*j.s.B < (j.s.Q:ℤ)*j.s.B := mul_lt_mul_of_pos_right (by exact_mod_cast hl) pos
    change e.y ≤ e.y+(l:ℤ)*j.s.B ∧ e.y+(l:ℤ)*j.s.B < e.y+(j.s.Q:ℤ)*j.s.B
    omega
  rcases tip with atL|atR
  · by_cases farK : k+21 < r.R
    · exact far O same k kl kr (fun _ => farK) (fun atR => by omega) z zdate own
    cases dir
    · obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
      rw [prior_site] at host high
      obtain ⟨G,hG⟩ : ∃ G, G = r.R-22 := ⟨_,rfl⟩
      obtain ⟨n,rfl⟩ : ∃ n, l = G+n := ⟨l-G,by omega⟩
      obtain ⟨w,hw,h⟩ := q.row_run_w f false (n:=n) (by omega) (by omega) last sT enough host
        (lt_of_le_of_lt (by omega) high)
      have eq : Seventeen.baseAt j.A e.y (G+n)+(n:ℤ)*(sign false*(j.s.B:ℤ)) = Seventeen.baseAt j.A e.y G := by
        change e.y+((G+n:ℕ):ℤ)*(j.s.B:ℤ)+(n:ℤ)*(sign false*(j.s.B:ℤ)) = e.y+(G:ℤ)*(j.s.B:ℤ)
        simp only [sign,Bool.false_eq_true,ite_false]
        push_cast
        ring
      rw [eq,hG] at h
      exact gateL atL w ⟨hw.1,hw.2.trans sT⟩ (off h)
    rw [forward_site] at host high
    obtain ⟨n,hn⟩ : ∃ n, r.R = k+1+n := ⟨r.R-(k+1),by omega⟩
    obtain ⟨w,hw,h⟩ := q.row_run_w f true (n:=n) (by omega) (by omega) last sT enough host
      (lt_of_le_of_lt (by omega) high)
    have eq : Seventeen.baseAt j.A e.y (k+1)+(n:ℤ)*(sign true*(j.s.B:ℤ)) = Seventeen.baseAt j.A e.y r.R := by
      rw [hn]
      change e.y+((k+1:ℕ):ℤ)*(j.s.B:ℤ)+(n:ℤ)*(sign true*(j.s.B:ℤ)) = e.y+((k+1+n:ℕ):ℤ)*(j.s.B:ℤ)
      simp only [sign,ite_true]
      push_cast
      ring
    rw [eq] at h
    refine q.near_none f cover last seen (body r.R (by omega)) ?_ w ⟨hw.1,hw.2.trans sT⟩ (off h)
    intro g
    exact absurd g.2 (lt_irrefl _)
  by_cases farK : r.L+21 ≤ k
  · exact far O same k kl kr (fun atL => by omega) (fun _ => farK) z zdate own
  cases dir
  · obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
    rw [prior_site] at host high
    obtain ⟨G,hG⟩ : ∃ G, G+1 = r.L := ⟨r.L-1,by omega⟩
    obtain ⟨n,rfl⟩ : ∃ n, l = G+n := ⟨l-G,by omega⟩
    obtain ⟨w,hw,h⟩ := q.row_run_w f false (n:=n) (by omega) (by omega) last sT enough host
      (lt_of_le_of_lt (by omega) high)
    have eq : Seventeen.baseAt j.A e.y (G+n)+(n:ℤ)*(sign false*(j.s.B:ℤ)) = Seventeen.baseAt j.A e.y G := by
      change e.y+((G+n:ℕ):ℤ)*(j.s.B:ℤ)+(n:ℤ)*(sign false*(j.s.B:ℤ)) = e.y+(G:ℤ)*(j.s.B:ℤ)
      simp only [sign,Bool.false_eq_true,ite_false]
      push_cast
      ring
    rw [eq] at h
    refine q.near_none f cover last seen (body G (by omega)) ?_ w ⟨hw.1,hw.2.trans sT⟩ (off h)
    intro g
    have g₁ : e.y+(r.L:ℤ)*j.s.B ≤ e.y+(G:ℤ)*j.s.B := g.1
    have lt : (G:ℤ)*j.s.B < (r.L:ℤ)*j.s.B := mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : G < r.L)) pos
    omega
  rw [forward_site] at host high
  obtain ⟨n,hn⟩ : ∃ n, r.L+21 = k+1+n := ⟨r.L+21-(k+1),by omega⟩
  obtain ⟨w,hw,h⟩ := q.row_run_w f true (n:=n) (by omega) (by omega) last sT enough host
    (lt_of_le_of_lt (by omega) high)
  have eq : Seventeen.baseAt j.A e.y (k+1)+(n:ℤ)*(sign true*(j.s.B:ℤ)) =
      Seventeen.baseAt j.A e.y (r.L+21) := by
    rw [hn]
    change e.y+((k+1:ℕ):ℤ)*(j.s.B:ℤ)+(n:ℤ)*(sign true*(j.s.B:ℤ)) = e.y+((k+1+n:ℕ):ℤ)*(j.s.B:ℤ)
    simp only [sign,ite_true]
    push_cast
    ring
  rw [eq] at h
  exact gateR atR w ⟨hw.1,hw.2.trans sT⟩ (off h)

/-- The hypothesis `far` of `early_home_w`, from `stub_left_all` and `stub_right_all`. The rim is asked only of colonies
whose body meets our row. -/
theorem far_of_rim_w (f : funded j.s) (cover : e.nearClear r) (deep : 22 ≤ r.length) (snug : e.Snug r)
    (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (rimL : r.L = 0 → ∀ O, O ≠ e.y → e.y < O+(j.s.Q:ℤ)*j.s.B → O < e.y+(j.s.Q:ℤ)*j.s.B →
      ∀ x, e.y-j.s.B ≤ x → x < e.y → ∀ u ∈ Set.Icc (v+22*j.s.high) T, ¬belonging j.A O x u)
    (rimR : r.R = j.s.Q → ∀ O, O ≠ e.y → e.y < O+(j.s.Q:ℤ)*j.s.B → O < e.y+(j.s.Q:ℤ)*j.s.B →
      ∀ x, e.y+(j.s.Q:ℤ)*j.s.B ≤ x → x < e.y+(j.s.Q:ℤ)*j.s.B+j.s.B →
      ∀ u ∈ Set.Icc (v+22*j.s.high) T, ¬belonging j.A O x u)
    (diff : O ≠ e.y) (mr : m < r.R) (left : r.L = 0 → m+21 < r.R)
    (right : r.R = j.s.Q → r.L+21 ≤ m) (hw : w ∈ Set.Icc (v+22*j.s.high) T) :
    ¬belonging j.A O (Seventeen.baseAt j.A e.y m) w := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have ends := r.ends
  have inside := r.inside
  unfold delta at ends
  unfold Rims.length at deep
  have m₀ : (0:ℤ) ≤ (m:ℤ)*j.s.B := by positivity
  have m₁ : (m:ℤ)*j.s.B < (j.s.Q:ℤ)*j.s.B := mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : m < j.s.Q)) pos
  have site : Seventeen.baseAt j.A e.y m = e.y+(m:ℤ)*j.s.B := rfl
  rw [site]
  intro mem
  have body := near_hosted_body ((q.near_named (x:=e.y+(m:ℤ)*j.s.B) (t:=w) (O:=O) f hw.1 (hw.2.trans last)
    ⟨by omega,by rw [add_mul]; omega⟩ mem.2).2 mem)
  by_cases atL : r.L = 0
  · have lt : ((m:ℤ)+21)*j.s.B < (r.R:ℤ)*j.s.B :=
      mul_lt_mul_of_pos_right (by exact_mod_cast left atL) pos
    rw [add_mul] at lt
    exact (q.stub_left_all f cover atL (by omega) (snug.1 atL) diff last seen
      (rimL atL O diff (by omega) (by omega))).1 _ (by omega) (by omega) w hw mem
  have atR : r.R = j.s.Q := by
    by_contra no
    have := r.middle (by omega) (by omega)
    unfold delta at this
    omega
  have le : ((r.L:ℤ)+21)*j.s.B ≤ (m:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast right atR) pos.le
  rw [add_mul] at le
  exact (q.stub_right_all f cover atR (by omega) (snug.2 atR) diff last seen
    (rimR atR O diff (by omega) (by omega))).1 _ (by omega) (by omega) w hw mem
end Urgent
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
