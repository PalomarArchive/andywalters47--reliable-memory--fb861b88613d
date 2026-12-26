module

public import Race.Jobs

/-! §21.11. An attempt none of whose answers is bad leads from the chosen home to one with more digits. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
variable {g : Goal}

namespace Spot
variable {p : Spot g} {w : Sample (installed g).base} {hw : w ∈ p.waits} {o : ℤ} {J : Job}

/-- No answer of the attempt is bad. -/
def Clean (w : Sample (installed g).base) (hw : w ∈ p.waits) (o : ℤ) (J : Job) : Prop :=
  ∀ κ y l, p.toll w hw o J κ y l →
    ¬Lift21.reading p.n p.tr (installed g).orbit w (!decide (p.loud w hw o J κ y l),y,((l:ℕ):Time))

theorem delay6 (p : Spot g) : delay (installed g).plan p.n ≤ 6*p.hi := by exact_mod_cast delaySmall (installed g).plan p.n

/-- The other homes with as many digits toss 0. -/
theorem Clean.hush (F : Clean w hw o J) (seed : Seeded) (_t0 : 0 ≤ J.t) (begun : (SelfOrg.start (installed g).plan p.n:Time) ≤ p.clk J.t)
    (cap : p.clk (J.t+13602*4^J.ρ) ≤ p.stop) (L : Life (p.round w hw)) (eq : L.c = p.hero w hw o J)
    (near' : |(L.c:ℝ)-p.star w hw o J| ≤ 24008*4^J.ρ*p.body') (t₀ : Time) :
    Hush (p.round w hw) L.c J.ρ (p.clk (J.t+4^J.ρ)) t₀ (p.clk (J.t+13602*4^J.ρ)) := by
  refine ⟨fun M a lo a1 ok young rk ne near₂ σa old => ?_⟩
  have capA := a1.trans cap
  have p4 := four1 J.ρ
  rcases Nat.eq_zero_or_pos (M.tag a).start with zero|pos
  · exact M.bitFirst seed lo capA ok zero (by omega)
  obtain ⟨n,κ,n1,n2,_,n3,size,_,call,ans⟩ := M.rings seed lo capA ok pos young
  have na : (n:Time) ≤ a := le_self_add.trans n2
  have σn : p.clk (J.t+4^J.ρ) ≤ n := by
    by_cases b : (↑(M.b+1):Time) ≤ p.clk (J.t+4^J.ρ)
    · by_contra! no
      have := Run.agesTo seed M (u:=(n:Time)) (Nat.cast_le.mpr (by omega)) no.le (σa.trans capA) (ok.earlier σa)
      have := old b
      omega
    · exact (not_le.mp b).le.trans (Nat.cast_le.mpr (by omega))
  have six := delay6 p
  have toll : p.toll w hw o J κ M.c (n+delay (installed g).plan p.n) := by
    refine ⟨call,by rw [←rk]; exact size,σn.trans (Nat.cast_le.mpr (by omega)),?_,?_⟩
    · refine le_trans ?_ (n2.trans a1)
      exact_mod_cast (by omega : n+delay (installed g).plan p.n+5*p.hi ≤ n+80*p.hi)
    · have h1 : |(M.c:ℝ)-L.c| ≤ 91*4^J.ρ*p.body' := by exact_mod_cast near₂
      have := abs_sub_le (M.c:ℝ) L.c (p.star w hw o J)
      have b : (0:ℝ) ≤ 4^J.ρ*p.body' := by positivity
      linarith
  have no := F _ _ _ toll
  have quiet : ¬p.loud w hw o J κ M.c (n+delay (installed g).plan p.n) := fun h => ne (h.2.1.trans eq.symm)
  rw [decide_eq_false quiet] at no
  have b1 : (SelfOrg.start (installed g).plan p.n:Time) ≤ ((n+delay (installed g).plan p.n:ℕ):Time) :=
    (begun.trans (clk_mono (by linarith))).trans toll.lo
  have b2 : ((n+delay (installed g).plan p.n:ℕ):Time) ≤ byFinish (installed g).plan p.n :=
    (((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans toll.hi).trans cap).trans p.time
  exact (ans b1 b2 true).resolve_left no

/-- The chosen home tosses 1. -/
theorem Clean.one (F : Clean w hw o J) (seed : Seeded) (t0 : 0 ≤ J.t) (begun : (SelfOrg.start (installed g).plan p.n:Time) ≤ p.clk J.t)
    (cap : p.clk (J.t+13602*4^J.ρ) ≤ p.stop) (L : Life (p.round w hw)) (eq : L.c = p.hero w hw o J)
    (near' : |(L.c:ℝ)-p.star w hw o J| ≤ 24008*4^J.ρ*p.body')
    (lo : (↑(L.b+1):Time) ≤ p.clk (J.t+3201*4^J.ρ)) (rk : sizeRank (L.tag (p.clk (J.t+3201*4^J.ρ))).width = J.ρ) :
    ∀ u ∈ Set.Icc (p.clk (J.t+3202*4^J.ρ)) (p.clk (J.t+13602*4^J.ρ)), L.sound u → sizeRank (L.tag u).width = J.ρ →
      L.age (p.clk (J.t+3202*4^J.ρ)) ≤ (L.tag u).start → (L.tag u).start < L.age u → (face (p.round w hw) L.c L.m u).bit = true := by
  rintro u ⟨u0,u1⟩ ok rku old young
  have capU := u1.trans cap
  have p4 := four1 J.ρ
  have R := Rbig g
  have H := hiR (p:=p)
  have s₀σ : p.clk (J.t+3201*4^J.ρ) ≤ p.clk (J.t+3202*4^J.ρ) := clk_mono (by linarith)
  have capσ := u0.trans capU
  have okσ := ok.earlier u0
  have loσ := lo.trans s₀σ
  have wσ : (L.tag (p.clk (J.t+3202*4^J.ρ))).width < 4^J.ρ := by
    refine (L.width_mono seed loσ u0 capU ok).trans_lt ?_
    rw [←rku]; exact sizeRank_le.mp le_rfl
  -- a piece of time in which the age grows
  have piece (a : Time) (b1 : (↑(L.b+1):Time) ≤ a) (b2 : a ≤ p.clk (J.t+3202*4^J.ρ))
      (same : L.age (p.clk (J.t+3202*4^J.ρ)) ≤ L.age a) : p.clk (J.t+3201*4^J.ρ+4^J.ρ/2) < a := by
    have sl := L.slow seed b1 b2 capσ okσ
    by_contra! no
    have h1 : ((p.clk (J.t+3202*4^J.ρ):Time):ℝ) ≤ (p.clk (J.t+3201*4^J.ρ+4^J.ρ/2):Time) + (132*(2*4^J.ρ+4))*p.hi := by
      have h2 : (p.clk (J.t+3202*4^J.ρ):Time) ≤ p.clk (J.t+3201*4^J.ρ+4^J.ρ/2) + (132*(2*4^J.ρ+4):ℕ)*((p.hi:ℕ):Time) := by
        refine sl.trans (add_le_add no (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le))
        omega
      exact_mod_cast h2
    rw [clk_coe (by positivity),clk_coe (by positivity)] at h1
    unfold beat at h1
    have h3 : (10:ℝ)^30*(4^J.ρ*p.hi) ≤ (installed g).plan.R*(4^J.ρ*p.hi) := mul_le_mul_of_nonneg_right R (by positivity)
    have h4 : (1:ℝ)*p.hi ≤ 4^J.ρ*p.hi := mul_le_mul_of_nonneg_right p4 (by positivity)
    norm_num at h3
    linarith
  rcases Nat.eq_zero_or_pos (L.tag u).start with zero|pos
  · -- the home is too old for the first stage
    exfalso
    have := piece _ lo s₀σ (by omega)
    exact absurd this (not_lt.mpr (clk_mono (by linarith)))
  obtain ⟨n,κ,n1,n2,_,n3,size,wn,call,ans⟩ := L.rings seed (loσ.trans u0) capU ok pos young
  have nu : (n:Time) ≤ u := le_self_add.trans n2
  have lon : (↑(L.b+1):Time) ≤ n := Nat.cast_le.mpr (by omega)
  have late : p.clk (J.t+3201*4^J.ρ+4^J.ρ/2) ≤ n := by
    rcases le_total (p.clk (J.t+3202*4^J.ρ)) n with h|h
    · exact (clk_mono (by linarith)).trans h
    · exact (piece _ lon h (by rw [n3]; exact old)).le
  have early : p.clk (J.t+3201*4^J.ρ) ≤ n := (clk_mono (by linarith)).trans late
  have full : κ = J.ρ := by
    have := sizeRank_mono (L.width_mono seed lo early (nu.trans capU) (ok.earlier nu))
    omega
  have six := delay6 p
  have toll : p.toll w hw o J κ L.c (n+delay (installed g).plan p.n) := by
    refine ⟨call,.inl full,(clk_mono (by linarith)).trans (early.trans (Nat.cast_le.mpr (by omega))),?_,?_⟩
    · refine le_trans ?_ (n2.trans u1)
      exact_mod_cast (by omega : n+delay (installed g).plan p.n+5*p.hi ≤ n+80*p.hi)
    · have b : (0:ℝ) ≤ 4^J.ρ*p.body' := by positivity
      linarith
  have no := F _ _ _ toll
  have loud : p.loud w hw o J κ L.c (n+delay (installed g).plan p.n) := ⟨full,eq,late.trans (Nat.cast_le.mpr (by omega))⟩
  rw [decide_eq_true loud] at no
  have b1 : (SelfOrg.start (installed g).plan p.n:Time) ≤ ((n+delay (installed g).plan p.n:ℕ):Time) :=
    (begun.trans (clk_mono (by linarith))).trans toll.lo
  have b2 : ((n+delay (installed g).plan p.n:ℕ):Time) ≤ byFinish (installed g).plan p.n :=
    (((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans toll.hi).trans cap).trans p.time
  exact (ans b1 b2 false).resolve_left no

/-- §21.11. An attempt without a bad answer. -/
theorem Clean.works (F : Clean w hw o J) (seed : Seeded) {T₁ : ℝ} (capT : T₁*p.beat + 12288*(((installed g).lev p.n).Q:ℝ)*(p.hi:ℝ) ≤ (p.stop:ℝ))
    {K : ℕ} (low : 2*J.ρ ≤ K) (late : 8401*2^K ≤ J.t) (cap : J.t+13602*4^J.ρ ≤ T₁) (_β0 : 0 ≤ J.β)
    (begun : (SelfOrg.start (installed g).plan p.n:Time) ≤ p.clk J.t)
    (room : |(o:ℝ)-p.x| + (J.β+120040*2^K)*p.body' ≤ 62*(big (installed g).plan p.n:ℝ))
    (dyed : ∀ c : ℤ, |(c:ℝ)-o| ≤ (J.β+24008*2^K)*p.body' → ∀ i : Address (p.round w hw).j.s, Dyed (p.round w hw) (body (p.round w hw).j c i.val) p.stop)
    (found : ∃ c, p.sees w hw c (rank J.ρ) (p.clk J.t) ∧ |(c:ℝ)-o| ≤ J.β*p.body') :
    ∃ z, (ladder (p.round w hw)).home (2*J.ρ) z J.t ∧ |z-(o:ℝ)/p.body'| ≤ J.β ∧
      ((∃ k' y, 2*J.ρ < k' ∧ k' ≤ K ∧ (ladder (p.round w hw)).home k' y (J.t+13602*4^J.ρ) ∧ |y-z| ≤ 96032*2^k') ∨
        (ladder (p.round w hw)).tall K 96032 (armFar (p.round w hw)) z J.t (J.t+13602*4^J.ρ)) := by
  have spec : p.sees w hw (p.star w hw o J) (rank J.ρ) (p.clk J.t) ∧ |((p.star w hw o J:ℤ):ℝ)-o| ≤ J.β*p.body' := pickOr_spec found
  have sp : ((Race.Follow.spread 1200:ℕ):ℝ) = 24008 := by norm_num [Race.Follow.spread]
  have B0 : (0:ℝ) < p.body' := by exact_mod_cast p.body'_pos
  have K1 : (1:ℝ) ≤ 2^K := one_le_pow₀ (by norm_num)
  have p4 := four1 J.ρ
  have t0 : 0 ≤ J.t := (by positivity : (0:ℝ) ≤ 8401*2^K).trans late
  have U := beat_pos (p:=p)
  have capT' : p.clk T₁ ≤ p.stop := by
    rw [←NNReal.coe_le_coe,clk_coe (by linarith)]
    have : (0:ℝ) ≤ 12288*(((installed g).lev p.n).Q:ℝ)*(p.hi:ℝ) := by positivity
    linarith
  have capJ : p.clk (J.t+13602*4^J.ρ) ≤ p.stop := (clk_mono cap).trans capT'
  have home := spec.1.home seed ((clk_mono (by linarith)).trans capJ) t0
  have dist (a b : ℝ) (r : ℝ) : |a/p.body'-b/p.body'| ≤ r ↔ |a-b| ≤ r*p.body' := by
    rw [←sub_div,abs_div,abs_of_pos B0,div_le_iff₀ B0]
  have eqT : ∀ t, clockOf (p.round w hw) t = p.clk t := clockOf_eq
  refine ⟨_,home,(dist _ _ _).mpr spec.2,?_⟩
  have := attempt (e:=p.round w hw) seed (T₁:=T₁) (K:=K) (ρ:=J.ρ) (by
      rw [unit_eq]; exact capT) low home late cap (fun y hy => ?_) (fun L hL i => ?_) (fun P hP some => ?_)
  · rw [sp] at this
    norm_num at this ⊢
    exact this
  · rw [sp] at hy
    change |y*p.body'-(p.x:ℝ)| ≤ _
    refine le_trans ?_ room
    have h1 := abs_sub_le (y*p.body') (p.star w hw o J:ℝ) p.x
    have h2 := abs_sub_le (p.star w hw o J:ℝ) o p.x
    have h3 : |y*p.body'-(p.star w hw o J:ℝ)| ≤ (5*24008*2^K)*p.body' := by
      rw [←dist,mul_div_cancel_right₀ _ B0.ne']; exact hy
    have := spec.2
    linarith
  · rw [sp] at hL
    have h1 : |(L.c:ℝ)-(p.star w hw o J:ℝ)| ≤ (24008*2^K)*p.body' := (dist _ _ _).mp hL
    have h2 := abs_sub_le (L.c:ℝ) (p.star w hw o J:ℝ) o
    refine (dyed L.c ?_ i).sooner (by rw [eqT]; exact capJ)
    have := spec.2
    linarith
  · subst hP
    obtain ⟨L₀,h1,h2,h3,h4⟩ := some
    rw [eqT] at h1 h2 h3
    rw [sp,four_pow] at h4
    obtain ⟨⟨L,eq,lo,ok,rk⟩,near'⟩ : p.sees w hw (p.hero w hw o J) (rank J.ρ) (p.clk (J.t+3201*4^J.ρ)) ∧
        |((p.hero w hw o J:ℤ):ℝ)-p.star w hw o J| ≤ 24008*4^J.ρ*p.body' := 
      pickOr_spec (P:=fun c => p.sees w hw c (rank J.ρ) (p.clk (J.t+3201*4^J.ρ)) ∧ |(c:ℝ)-p.star w hw o J| ≤ 24008*4^J.ρ*p.body')
        ⟨L₀.c,⟨L₀,rfl,h1,h2,h3⟩,(dist _ _ _).mp h4⟩
    rw [←eq] at near'
    refine ⟨L,⟨?_,?_,?_,?_⟩,?_,?_⟩
    · rw [eqT]; exact lo
    · rw [eqT]; exact ok
    · rw [eqT]; exact rk
    · rw [sp,four_pow]; exact (dist _ _ _).mpr near'
    · rw [eqT,eqT,eqT]; exact F.hush seed t0 begun capJ L eq near' _
    · rw [eqT,eqT]
      exact F.one seed t0 begun capJ L eq near' lo rk
end Spot
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.Clean.works
