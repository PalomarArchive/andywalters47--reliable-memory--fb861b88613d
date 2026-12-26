module

public import Race.Nought
public import Race.Numbers
public import Race.Goal

/-! §21.11. The growth field: the blocks one after the other, each with its climb and its finish, fit before the
end of the level, and the rule they follow is a legal plan. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
open Race.Dates (many)
open Lift21.Many (climb climbAt tries climbAt_inj)
variable {g : Goal}

namespace Spot

theorem lagPos (p : Spot g) : 0 < p.lagU := by unfold lagU; positivity

theorem Qone (g : Goal) (n : ℕ) : 1 ≤ ((installed g).lev n).Q :=
  Nat.pow_pos (n:=n+2) (lt_of_lt_of_le (by norm_num) (vast' g))

/-- The last date which the blocks may use. -/
def lastly (g : Goal) (n : ℕ) : ℕ :=
  SelfOrg.start (installed g).plan n + 9100*upper (installed g).plan.R n +
    ((installed g).lev n).plan.R*((installed g).lev n).next.P*((installed g).lev n).Q*upper (installed g).plan.R n +
    12288*((installed g).lev n).Q*upper (installed g).plan.R n

theorem lastly_small (n : ℕ) : SelfOrg.start (installed g).plan n + 9100*upper (installed g).plan.R n +
    12288*((installed g).lev n).Q*upper (installed g).plan.R n ≤
    ((installed g).lev n).plan.R*((installed g).lev n).next.P*((installed g).lev n).Q*upper (installed g).plan.R n := by
  have hR : 10^30 ≤ (installed g).plan.R := vast' g
  have hQ : 1 ≤ ((installed g).lev n).Q := Qone g n
  have hP : 1 ≤ ((installed g).lev n).next.P := by
    change 0 < (installed g).plan.a^(n+2)
    exact Nat.pow_pos (lt_of_lt_of_le (by norm_num) (installed g).plan.wide)
  have rise : SelfOrg.start (installed g).plan n ≤ 4528*upper (installed g).plan.R n := by
    have h := (SelfOrg.rise_bounds (installed g).plan n).2
    change C₂*SelfOrg.rise (installed g).plan n ≤ _
    have h' : SelfOrg.rise (installed g).plan n ≤ 2*upper (installed g).plan.R n := h
    have e : C₂ = 2264 := by decide +kernel
    rw [e]; omega
  change 10^30 ≤ ((installed g).lev n).plan.R at hR
  generalize ((installed g).lev n).plan.R = R at *
  generalize ((installed g).lev n).next.P = P at *
  generalize ((installed g).lev n).Q = Q at *
  generalize upper (installed g).plan.R n = H at *
  calc _ ≤ 13628*H+12288*Q*H := by omega
    _ ≤ (13628+12288)*Q*H := by
      rw [add_mul,add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hQ)) _
    _ ≤ R*Q*H := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_trans (by norm_num) hR))
    _ ≤ R*P*Q*H := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hP))

/-- The place of a target, for every history. -/
def spot (tr : Trial (installed g).base g.val) (n : ℕ) (x : ℤ) : Spot g where
  tr := tr
  n := n
  x := x
  stop := (lastly g n:ℕ)
  time := by
    have h := lastly_small (g:=g) n
    have u : ((installed g).lev n).plan.R*((installed g).lev n).next.P*((installed g).lev n).Q*upper (installed g).plan.R n ≤
        upper (installed g).plan.R (n+1) := by
      change (installed g).plan.R*P (installed g).plan.R (n+1)*Q (installed g).plan.R n*upper (installed g).plan.R n ≤
        upper (installed g).plan.R n*hiFactor (installed g).plan.R n
      rw [mul_comm]
      refine Nat.mul_le_mul_left _ ?_
      have r := (large_factors (installed g).plan.large n).2.2.1
      rw [Eleven.charge] at r
      refine le_trans ?_ ((Nat.le_mul_of_pos_left _ (by decide : 0 < 132)).trans r)
      refine Nat.mul_le_mul_right _ ?_
      exact le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (show 0 < 2*(installed g).plan.K+1 by omega))) (by omega)
    change ((lastly g n:ℕ):Time) ≤ (SelfOrg.start (installed g).plan n:Time)+2*(upper (installed g).plan.R (n+1):Time)
    unfold lastly
    exact_mod_cast (by omega)
  early := by
    have h := lastly_small (g:=g) n
    have k : lastly g n ≤ 2*(((installed g).lev n).plan.R*((installed g).lev n).next.P*((installed g).lev n).Q)*upper (installed g).plan.R n := by
      unfold lastly; rw [mul_assoc 2]; omega
    change ((lastly g n:ℕ):Time) ≤ 2*((((installed g).lev n).plan.R*((installed g).lev n).next.P*((installed g).lev n).Q:ℕ):Time)*((upper (installed g).plan.R n:ℕ):Time)
    exact_mod_cast k

variable (p : Spot g) {tr : Trial (installed g).base g.val} {n : ℕ} {x : ℤ}

/-- When the block i begins. -/
def opens (i : ℕ) : ℝ := ((SelfOrg.start (installed g).plan p.n+9100*p.hi:ℕ):ℝ)/p.beat + i*(351*p.lagU)

variable {p} {i j J C : ℕ}

theorem opens_next (i : ℕ) : p.ending (p.opens i) = p.opens (i+1) := by
  unfold ending opens; push_cast; ring

theorem opens_mono (h : i ≤ j) : p.opens i ≤ p.opens j := by
  have := lagPos p
  have : (i:ℝ) ≤ j := Nat.cast_le.mpr h
  unfold opens
  nlinarith

theorem opens_nonneg (i : ℕ) : 0 ≤ p.opens i := by
  have := lagPos p
  have := beat_pos (p:=p)
  unfold opens; positivity

theorem opens_fits (hJ : 25 ≤ J) (deep : J ≤ (spot tr n x).top) (C0 : 0 < C) (few : C ≤ 4^(J-24))
    (hi : i < rounds (installed g).plan n/2000000) : (spot tr n x).Fits J C ((spot tr n x).opens i) := by
  have U := beat_pos (p:=spot tr n x)
  have L := lagPos (spot tr n x)
  refine ⟨deep,hJ,C0,few,opens_nonneg i,?_,?_⟩
  · refine le_trans ?_ (clk_mono (opens_mono (Nat.zero_le i)))
    have e : (spot tr n x).opens 0 = ((SelfOrg.start (installed g).plan n+9100*(spot tr n x).hi:ℕ):ℝ)/(spot tr n x).beat := by
      unfold opens; rw [Nat.cast_zero,zero_mul,add_zero]; rfl
    rw [e,nat_clk]
    exact_mod_cast le_rfl
  · -- the length of a block
    have r1 : (4:ℕ)^(spot tr n x).top ≤ 4*(5*((installed g).lev n).Q) :=
      Life.rank_pow (Nat.mul_pos (by norm_num) (Qone g n))
    have r1 : (4:ℝ)^(spot tr n x).top ≤ 20*(((installed g).lev n).Q:ℝ) := by
      have : ((4^(spot tr n x).top:ℕ):ℝ) ≤ ((4*(5*((installed g).lev n).Q):ℕ):ℝ) := Nat.cast_le.mpr r1
      push_cast at this; linarith
    have r2 : 2000000*(i+1) ≤ ((installed g).lev n).next.P := by
      have h1 : 2000000*(i+1) ≤ rounds (installed g).plan n :=
        (Nat.mul_le_mul_left _ hi).trans (Nat.mul_div_le _ _)
      have h2 : rounds (installed g).plan n ≤ (installed g).plan.a^(n+2) := Nat.div_le_self _ _
      exact h1.trans h2
    have r2 : 2000000*((i:ℝ)+1) ≤ (((installed g).lev n).next.P:ℝ) := by exact_mod_cast r2
    have e : (spot tr n x).ending ((spot tr n x).opens i)*(spot tr n x).beat =
        ((SelfOrg.start (installed g).plan n+9100*upper (installed g).plan.R n:ℕ):ℝ)+
          (i+1)*(70200*4^(spot tr n x).top)*((((installed g).lev n).plan.R:ℝ)*upper (installed g).plan.R n) := by
      rw [opens_next]
      unfold opens
      rw [add_mul,div_mul_cancel₀ _ U.ne']
      have b : (spot tr n x).beat = (((installed g).lev n).plan.R:ℝ)*upper (installed g).plan.R n/8 := rfl
      rw [b]
      unfold lagU
      push_cast
      change ((SelfOrg.start (installed g).plan n:ℝ)+9100*upper (installed g).plan.R n)+_ = ((SelfOrg.start (installed g).plan n:ℝ)+9100*upper (installed g).plan.R n)+_
      ring
    rw [e]
    change _+12288*(((installed g).lev n).Q:ℝ)*(upper (installed g).plan.R n:ℝ) ≤ ((lastly g n:ℕ):ℝ)
    unfold lastly
    have H0 : (0:ℝ) ≤ (((installed g).lev n).plan.R:ℝ)*upper (installed g).plan.R n := by positivity
    have Q0 : (0:ℝ) ≤ ((installed g).lev n).Q := Nat.cast_nonneg _
    have i0 : (0:ℝ) ≤ (i:ℝ)+1 := by positivity
    have s1 : ((i:ℝ)+1)*(70200*4^(spot tr n x).top) ≤ (((installed g).lev n).next.P:ℝ)*((installed g).lev n).Q := by
      calc ((i:ℝ)+1)*(70200*4^(spot tr n x).top) ≤ ((i:ℝ)+1)*(1404000*((installed g).lev n).Q) :=
            mul_le_mul_of_nonneg_left (by linarith) i0
        _ = (1404000*((i:ℝ)+1))*((installed g).lev n).Q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) Q0
    have s2 := mul_le_mul_of_nonneg_right s1 H0
    push_cast
    linarith

/-- Which round of the block a round of the shape is. -/
def decode (K C : ℕ) (r : Fin ((K+1)*(C*(K+1))+1)) : Option (ℕ × ℕ) :=
  Fin.lastCases none (fun r => some (K-(finProdFinEquiv.symm r).1.val,(finProdFinEquiv.symm r).2.val)) r

theorem decode_last {K C : ℕ} : decode K C (Fin.last _) = none := by unfold decode; rw [Fin.lastCases_last]

theorem decode_climb {K C : ℕ} (j : Fin (K+1)) (a : Fin (C*(K+1))) : decode K C (climbAt K C j a) = some (K-j.val,a.val) := by
  unfold decode climbAt
  rw [Fin.lastCases_castSucc,Equiv.symm_apply_apply]

theorem decode_inj {K C : ℕ} {r s : Fin ((K+1)*(C*(K+1))+1)} (h : decode K C r = decode K C s) : r = s := by
  induction r using Fin.lastCases with
  | last =>
    induction s using Fin.lastCases with
    | last => rfl
    | cast s => simp [decode] at h
  | cast r =>
    induction s using Fin.lastCases with
    | last => simp [decode] at h
    | cast s =>
      simp only [decode,Fin.lastCases_castSucc,Option.some.injEq,Prod.mk.injEq] at h
      have e1 := (finProdFinEquiv.symm r).1.isLt
      have e2 := (finProdFinEquiv.symm s).1.isLt
      have : finProdFinEquiv.symm r = finProdFinEquiv.symm s := Prod.ext (Fin.ext (by omega)) (Fin.ext h.2)
      rw [finProdFinEquiv.symm.injective this]

variable {M F W : ℕ}

/-- The rule of all blocks. -/
def rule (seed : Seeded) (hJ : 25 ≤ J) (deep : J ≤ (spot tr n x).top) (C0 : 0 < C) (few : C ≤ 4^(J-24))
    (hM : 4*f₂ ≤ M) (hF : 4*J*f₂+50*f₁ ≤ F) :
    Lift21.Many.Rule (installed g).base n (zone (installed g).base.plan n x)
      (fun i : Fin (rounds (installed g).base.plan n/2000000) × Fin (climb ((spot tr n x).quick J) C M F).rounds =>
        (climb ((spot tr n x).quick J) C M F).coins i.2)
      (pending tr (installed g).orbit n x) where
  sites := sites (installed g).plan n x
  limit := (spot tr n x).stop
  nonzero := by
    change (1:Time) ≤ ((lastly g n:ℕ):Time)
    have : 0 < upper (installed g).plan.R n := (spot tr n x).hi_pos
    exact_mod_cast (by unfold lastly; omega : 1 ≤ lastly g n)
  wants := fun w i r => ∃ hw : w ∈ (spot tr n x).waits, (spot tr n x).plan J C ((spot tr n x).opens i.1.val) w hw (decode _ C i.2) r
  window := by
    rintro w - i ⟨b,y,t⟩ ⟨hw,h⟩
    have Fi := opens_fits (tr:=tr) (x:=x) hJ deep C0 few i.1.isLt
    obtain ⟨κ,l,rfl,_,h1,h2,_⟩ := plan_place Fi h
    have pos : 0 < (spot tr n x).hi := (spot tr n x).hi_pos
    constructor
    · change (1:Time) ≤ ((l:ℕ):Time)
      have : ((9100*(spot tr n x).hi:ℕ):Time) ≤ l := le_trans (by push_cast; exact le_add_self) (Fi.start.trans h1)
      have := Nat.cast_le.mp this
      exact_mod_cast (by omega : 1 ≤ l)
    · change ((l:ℕ):Time)+3*(((spot tr n x).hi:ℕ):Time) ≤ _
      refine le_trans ?_ (h2.trans Fi.endStop)
      exact_mod_cast (by omega : l+3*(spot tr n x).hi ≤ l+5*(spot tr n x).hi)
  inside := by
    rintro w - i ⟨b,y,t⟩ ⟨hw,h⟩
    have Fi := opens_fits (tr:=tr) (x:=x) hJ deep C0 few i.1.isLt
    obtain ⟨κ,l,rfl,_,_,_,h3⟩ := plan_place Fi h
    refine inner.fits ?_ b _
    have pos := big_pos (spot tr n x)
    change |y-x| ≤ 65*(big (installed g).plan n:ℤ) at h3
    change 0 < big (installed g).plan n at pos
    change x-120*(big (installed g).plan n:ℤ) ≤ y ∧ y ≤ x+120*(big (installed g).plan n:ℤ)
    rw [abs_le] at h3
    omega
  past := by
    rintro w - i r ⟨hw,h⟩ v hv eq
    exact ⟨hv,plan_past (opens_fits hJ deep C0 few i.1.isLt) seed h eq⟩
  apart := by
    rintro w - i j ne ⟨b,y,t⟩ ⟨b',y',t'⟩ ⟨hw,h⟩ ⟨_,h'⟩
    have Fi := opens_fits (tr:=tr) (x:=x) hJ deep C0 few i.1.isLt
    have Fj := opens_fits (tr:=tr) (x:=x) hJ deep C0 few j.1.isLt
    rcases lt_trichotomy i.1.val j.1.val with less|e|less
    · obtain ⟨κ,l,rfl,_,_,h2,_⟩ := plan_place Fi h
      obtain ⟨κ',l',rfl,_,h1,_,_⟩ := plan_place Fj h'
      rw [opens_next] at h2
      exact free_time (p:=spot tr n x) (h2.trans ((clk_mono (opens_mono less)).trans h1))
    · have e : i.1 = j.1 := Fin.ext e
      rw [←e] at h'
      refine plan_apart Fi (fun d => ne (Prod.ext e (decode_inj d))) h h'
    · obtain ⟨κ,l,rfl,_,h1,_,_⟩ := plan_place Fi h
      obtain ⟨κ',l',rfl,_,_,h2,_⟩ := plan_place Fj h'
      rw [opens_next] at h2
      exact (free_time (p:=spot tr n x) (h2.trans ((clk_mono (opens_mono less)).trans h1))).symm
  narrow := by
    rintro w - i r s ⟨hw,h⟩ ⟨_,h'⟩ ne
    exact plan_narrow (opens_fits hJ deep C0 few i.1.isLt) h h' ne
  single := by
    rintro w - i r s ⟨hw,h⟩ ⟨_,h'⟩ eq
    exact plan_single (opens_fits hJ deep C0 few i.1.isLt) h h' eq
  few := by
    rintro w hw ⟨i,r⟩
    have Fi := opens_fits (tr:=tr) (x:=x) hJ deep C0 few i.isLt
    change ∃ S : Finset Lift21.Request, S.card ≤ (climb ((spot tr n x).quick J) C M F).coins r ∧ _
    change Fin (((spot tr n x).quick J+1)*(C*((spot tr n x).quick J+1))+1) at r
    induction r using Fin.lastCases with
    | last =>
      obtain ⟨S,h1,h2⟩ := few_ends (hw:=hw) Fi seed
      refine ⟨S,h1.trans (hF.trans (le_of_eq ?_)),fun r ⟨_,h⟩ => h2 r (by rw [decode_last] at h; exact h)⟩
      simp only [Lift21.Many.climb,Fin.lastCases_last]
    | cast r =>
      obtain ⟨S,h1,h2⟩ := few_climb (hw:=hw) Fi seed ((spot tr n x).quick J-(finProdFinEquiv.symm r).1.val,(finProdFinEquiv.symm r).2.val)
      refine ⟨S,h1.trans (hM.trans (le_of_eq ?_)),fun r' ⟨_,h⟩ => h2 r' (by
        have e : decode ((spot tr n x).quick J) C r.castSucc = some ((spot tr n x).quick J-(finProdFinEquiv.symm r).1.val,(finProdFinEquiv.symm r).2.val) := by
          unfold decode; rw [Fin.lastCases_castSucc]
        rw [e] at h; exact h)⟩
      simp only [Lift21.Many.climb,Fin.lastCases_castSucc]

/-- §21.11. At every level and target the blocks are a legal plan which every history without an arrival spoils. -/
theorem blocked (seed : Seeded) (tr : Trial (installed g).base g.val) (n : ℕ) (x : ℤ) : Blocked tr (installed g).orbit n x := by
  obtain ⟨J,M,F,C,hJ,hJ',hM,hF,hC,few,M75,F75⟩ := numbers
  have deep := deepTop (spot tr n x) hJ'
  have C0 : 0 < C := by rw [←hC]; positivity
  refine Lift21.Many.blocked_of_rule tr (installed g).orbit n x g.property (lt_of_lt_of_le (by positivity) (Lift21.Many.spare_big (Nat.zero_le _)))
    (Assembly.receiver.enough g) (K:=(spot tr n x).quick J) hC.le (by norm_num : 0 < 2000000) (attempts F75) (coins_paid M75) (coins_paid F75)
    (rule seed hJ deep C0 few hM hF) fun w hw i => ?_
  by_contra! none
  have Fi := opens_fits (tr:=tr) (x:=x) hJ deep C0 few i.isLt
  refine no_block (hw:=hw) Fi seed (fun r h => ?_) fun ρ hρ => ?_
  · obtain ⟨r',m,ok⟩ := none {Fin.last _} (Finset.mem_insert_self _ _)
    obtain rfl := Finset.mem_singleton.mp m
    exact ok r ⟨hw,by rw [decode_last]; exact h⟩
  · have lt : (spot tr n x).quick J-ρ < (spot tr n x).quick J+1 := by omega
    obtain ⟨r',m,ok⟩ := none (tries _ C ⟨_,lt⟩) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp m
    have ha := (Finset.mem_filter.mp ha).2
    refine ⟨a.val,?_,fun r h => ok r ⟨hw,?_⟩⟩
    · unfold many
      rw [ite_eq_left (by omega),show 2*ρ/2 = ρ by omega]
      exact ha
    · rw [decode_climb]
      change (spot tr n x).plan J C _ w hw (some ((spot tr n x).quick J-((spot tr n x).quick J-ρ),a.val)) r
      rw [Nat.sub_sub_self hρ]
      exact h

end Spot
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase

namespace Gacs.Paper.Race
open Frontier Lift21

/-- The growth field, with no premise. -/
theorem blockGrowth : BlockGrowth := fun _ tr n x => Time19.Chase.Pressure.Spot.blocked seeded tr n x

/-- Theorem 3.1 from the color field alone. -/
theorem targetOfOrigin (origin : OriginTrace) : Gacs.Strong.Target := target' blockGrowth origin
end Gacs.Paper.Race
#print axioms Gacs.Paper.Race.blockGrowth
#print axioms Gacs.Paper.Race.targetOfOrigin
