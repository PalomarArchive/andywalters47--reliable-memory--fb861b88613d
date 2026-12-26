module

public import Race.Answer

/-! §21.11. The requests of one attempt, from the past alone: a home to start from is chosen near a given place, then all calls
near it are wanted to be 0, and later those of one more chosen home 1. When none of the answers is bad the attempt
succeeds. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

/-- Some place with the property, or else a given one. -/
def pickOr (P : ℤ → Prop) (d : ℤ) : ℤ := if h : ∃ c, P c then h.choose else d

theorem pickOr_spec {P : ℤ → Prop} {d : ℤ} (h : ∃ c, P c) : P (pickOr P d) := by
  unfold pickOr; rw [dite_eq_left h]; exact h.choose_spec

theorem pickOr_or (P : ℤ → Prop) (d : ℤ) : P (pickOr P d) ∨ pickOr P d = d := by
  by_cases h : ∃ c, P c
  · exact .inl (pickOr_spec h)
  · exact .inr (by unfold pickOr; rw [dite_eq_right h])

namespace Pressure
open Control Trio
open Ten (Input)
variable {g : Goal}

/-- The sizes of one center do not become smaller. -/
theorem Life.width_mono {e : Round g} {L : Life e} (seed : Seeded) {a b : Time} (lo : (↑(L.b+1):Time) ≤ a) (ab : a ≤ b) (cap : b ≤ e.stop)
    (ok : L.sound b) : (L.tag a).width ≤ (L.tag b).width := by
  obtain ⟨_,_,f,_,book,_⟩ := L.view seed (lo.trans ab) cap ok
  have := centerMonotone (e:=L.round) seed cap ok book L.born.mid (L.core seed lo (ab.trans cap) (ok.earlier ab)) ab
  exact ((stampWidth _).trans_le this).trans_eq (stampWidth _).symm

namespace Spot
variable (p : Spot g)

/-- The unit of time of the climb. -/
def beat : ℝ := ((installed g).plan.R:ℝ)*(p.hi:ℝ)/8

/-- A date in units. -/
def clk (t : ℝ) : Time := Real.toNNReal (t*p.beat)

variable {p} {w v : Sample (installed g).base} {hw : w ∈ p.waits} {hv : v ∈ p.waits}

theorem Rbig (g : Goal) : (10:ℝ)^30 ≤ (installed g).plan.R := by exact_mod_cast vast' g

theorem hiR : (1:ℝ) ≤ p.hi := by exact_mod_cast p.hi_pos

theorem beat_pos : 0 < p.beat := by
  have := Rbig g
  have := hiR (p:=p)
  unfold beat; positivity

theorem unit_eq : unit (p.round w hw) = p.beat := by
  have : (((p.round w hw).j.s.high:Time):ℝ) = (p.hi:ℝ) := NNReal.coe_natCast _
  unfold unit beat
  rw [this]; rfl

theorem clockOf_eq (t : ℝ) : clockOf (p.round w hw) t = p.clk t := by unfold clockOf clk; rw [unit_eq]

theorem clk_coe {t : ℝ} (h : 0 ≤ t) : ((p.clk t:Time):ℝ) = t*p.beat := Real.coe_toNNReal _ (mul_nonneg h beat_pos.le)

theorem clk_mono {s t : ℝ} (h : s ≤ t) : p.clk s ≤ p.clk t :=
  Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right h beat_pos.le)

theorem clk_gap {t d : ℝ} (t0 : 0 ≤ t) (d0 : 0 ≤ d) (n : ℕ) (h : 8*(n:ℝ) ≤ d*(installed g).plan.R) :
    p.clk t + (n*p.hi:ℕ) ≤ p.clk (t+d) := by
  rw [←NNReal.coe_le_coe]
  push_cast
  rw [clk_coe t0,clk_coe (by positivity)]
  unfold beat
  have := mul_le_mul_of_nonneg_right h (by have := hiR (p:=p); linarith : (0:ℝ) ≤ p.hi)
  linarith

/-- One attempt: the number of digits, the date in units, and how far from the place o a home may be, in bodies. -/
structure Job where
  ρ : ℕ
  t : ℝ
  β : ℝ

variable (p)

/-- The home to start from. -/
def star (w : Sample (installed g).base) (hw : w ∈ p.waits) (o : ℤ) (J : Job) : ℤ :=
  pickOr (fun c => p.sees w hw c (rank J.ρ) (p.clk J.t) ∧ |(c:ℝ)-o| ≤ J.β*p.body') o

/-- The home which is to win. -/
def hero (w : Sample (installed g).base) (hw : w ∈ p.waits) (o : ℤ) (J : Job) : ℤ :=
  pickOr (fun c => p.sees w hw c (rank J.ρ) (p.clk (J.t+3201*4^J.ρ)) ∧ |(c:ℝ)-p.star w hw o J| ≤ 24008*4^J.ρ*p.body') (p.star w hw o J)

/-- The calls of an attempt. -/
structure toll (w : Sample (installed g).base) (hw : w ∈ p.waits) (o : ℤ) (J : Job) (κ : ℕ) (y : ℤ) (l : ℕ) : Prop where
  call : p.call w hw κ y l
  size : κ = J.ρ ∨ κ+1 = J.ρ
  lo : p.clk (J.t+4^J.ρ) ≤ l
  hi : ((l+5*p.hi:ℕ):Time) ≤ p.clk (J.t+13602*4^J.ρ)
  close : |(y:ℝ)-p.star w hw o J| ≤ 24100*4^J.ρ*p.body'

/-- Those which ought to be 1. -/
def loud (w : Sample (installed g).base) (hw : w ∈ p.waits) (o : ℤ) (J : Job) (κ : ℕ) (y : ℤ) (l : ℕ) : Prop :=
  κ = J.ρ ∧ y = p.hero w hw o J ∧ p.clk (J.t+3201*4^J.ρ+4^J.ρ/2) ≤ l

variable {p} {o : ℤ} {J : Job} {κ l : ℕ} {y : ℤ} {T s : Time}

theorem star_close (β0 : 0 ≤ J.β) : |(p.star w hw o J:ℝ)-o| ≤ J.β*p.body' := by
  rcases pickOr_or (fun c => p.sees w hw c (rank J.ρ) (p.clk J.t) ∧ |(c:ℝ)-o| ≤ J.β*p.body') o with h|h
  · exact h.2
  · change |((pickOr _ o:ℤ):ℝ)-o| ≤ _
    rw [h,sub_self,abs_zero]; positivity

theorem told' (seed : Seeded) (eq : agrees (sites (installed g).plan p.n p.x) T w v) (hs : s + (9100*p.hi:ℕ) ≤ T) {c : ℤ} {P : ℕ → Stamp → Prop} :
    p.sees w hw c P s ↔ p.sees v hv c P s := by
  refine told seed eq (le_trans ?_ hs)
  rw [high_cast]
  push_cast
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem star_past (seed : Seeded) (eq : agrees (sites (installed g).plan p.n p.x) T w v) (h : p.clk J.t + (9100*p.hi:ℕ) ≤ T) :
    p.star w hw o J = p.star v hv o J := by
  unfold star
  congr 1
  funext c
  rw [propext (told' (hw:=hw) (hv:=hv) seed eq h)]

theorem hero_past (seed : Seeded) (eq : agrees (sites (installed g).plan p.n p.x) T w v) (_t0 : 0 ≤ J.t)
    (h : p.clk (J.t+3201*4^J.ρ) + (9100*p.hi:ℕ) ≤ T) :
    p.hero w hw o J = p.hero v hv o J := by
  have s := star_past (hw:=hw) (hv:=hv) (o:=o) seed eq (le_trans (add_le_add_left (clk_mono (by have : (0:ℝ) < 4^J.ρ := by positivity
                                                                                                linarith)) _) h)
  unfold hero
  rw [s]
  congr 1
  funext c
  rw [propext (told' (hw:=hw) (hv:=hv) seed eq h)]

theorem four1 (ρ : ℕ) : (1:ℝ) ≤ 4^ρ := one_le_pow₀ (by norm_num)

theorem toll.past (seed : Seeded) (t0 : 0 ≤ J.t) (eq : agrees (sites (installed g).plan p.n p.x) l w v) (h : p.toll w hw o J κ y l) :
    p.toll v hv o J κ y l := by
  have R := Rbig g
  have := star_past (hw:=hw) (hv:=hv) (o:=o) (J:=J) seed eq ((clk_gap t0 (by positivity) 9100 (by
    have := mul_le_mul (four1 J.ρ) R (by positivity) (by positivity)
    norm_num at this ⊢; linarith)).trans h.lo)
  exact ⟨h.call.past seed eq le_rfl,h.size,h.lo,h.hi,by rw [←this]; exact h.close⟩

theorem loud.past (seed : Seeded) (t0 : 0 ≤ J.t) (eq : agrees (sites (installed g).plan p.n p.x) l w v) (h : p.loud w hw o J κ y l) :
    p.loud v hv o J κ y l := by
  have R := Rbig g
  have := hero_past (hw:=hw) (hv:=hv) (o:=o) (J:=J) seed eq t0 ((clk_gap (by positivity) (by positivity) 9100 (by
    have := mul_le_mul (four1 J.ρ) R (by positivity) (by positivity)
    norm_num at this ⊢; linarith)).trans h.2.2)
  exact ⟨h.1,h.2.1.trans this,h.2.2⟩

/-- A home which is seen whole is a home of the ladder. -/
theorem sees.home (seed : Seeded) {t : ℝ} {ρ : ℕ} {c : ℤ} (cap : p.clk t ≤ p.stop) (t0 : 0 ≤ t) (h : p.sees w hw c (rank ρ) (p.clk t)) :
    (ladder (p.round w hw)).home (2*ρ) ((c:ℝ)/p.body') t := by
  obtain ⟨L,rfl,lo,ok,rk⟩ := h
  obtain ⟨j,jL,j1,j2,size,_⟩ := L.runAt seed lo cap ok
  have U := beat_pos (p:=p)
  refine ⟨j,trivial,?_,?_,?_,?_,?_⟩
  · change 2*sizeRank j.size = _; rw [size]; exact congrArg _ rk
  · change (j.L.c:ℝ)/_ = _; rw [jL]; rfl
  · change (j.n:ℝ)/unit _ ≤ t
    rw [unit_eq,div_le_iff₀ U,←clk_coe t0]; exact_mod_cast j1
  · change t ≤ (j.stop:ℝ)/unit _
    rw [unit_eq,le_div_iff₀ U,←clk_coe t0]; exact_mod_cast j2.le
  · refine not_not.mpr ?_
    rw [clockOf_eq,jL]; exact ok

/-- A home of the ladder is seen, perhaps with more digits. -/
theorem home_sees (seed : Seeded) {t z : ℝ} {k : ℕ} (cap : p.clk t ≤ p.stop) (h : (ladder (p.round w hw)).home k z t) :
    ∃ (c : ℤ) (ρ : ℕ), k ≤ 2*ρ ∧ z = (c:ℝ)/p.body' ∧ p.sees w hw c (rank ρ) (p.clk t) := by
  obtain ⟨i,_,dig,rfl,si,ei,whole⟩ := h
  have ok := not_not.mp whole
  rw [clockOf_eq] at ok
  have nt : (i.n:Time) ≤ p.clk t := by
    rw [←clockOf_eq (hw:=hw),←clockOf_nat (p.round w hw) i.n]; exact clockOf_mono _ si
  have lo : (↑(i.L.b+1):Time) ≤ p.clk t := (Nat.cast_le.mpr i.lo).trans nt
  refine ⟨i.L.c,sizeRank (i.L.tag (p.clk t)).width,?_,rfl,i.L,rfl,lo,ok,rfl⟩
  rw [←dig]
  exact Nat.mul_le_mul_left 2 (sizeRank_mono (i.L.width_mono seed (Nat.cast_le.mpr i.lo) nt cap ok))

end Spot
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.home_sees
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.loud.past
