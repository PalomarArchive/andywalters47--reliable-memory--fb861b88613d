module

public import Cont.Dryzone

/-! **At most two hits in five periods.** The tests at the bases up to two bodies from x allow no upper mark in the zone
[x-4.1B',x+5.1B'), so each lower bad letter there lies in an island. Two bad letters closer than five bodies and five periods
lie in one island, so they are less than 15 dwells apart. The zone is shorter than ten bodies: of three separate hits, two
are within five bodies. So the first and the third hit are at least five periods apart, and one of the pauses between the hits
is long. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section
section any
variable {p : Design} {d : ℝ} {j : Stage p d} {x z y w : ℤ} {A t u v lo hi : Time}

/-- The upper tests at all bases up to two bodies from x, at all dates of two periods. -/
def tests2 (j : Stage p d) (x : ℤ) (A : Time) : Prop :=
  ∀ y, |y-x| ≤ 2*(j.s.next.B:ℤ) → ∀ b, A ≤ b → b ≤ A+2*j.s.next.high → guarded j.r j.h y b true

/-- A site of the zone. -/
def inZone (j : Stage p d) (x w : ℤ) : Prop := 10*x-36*(j.s.next.B:ℤ) ≤ 10*w ∧ 10*w < 10*x+46*(j.s.next.B:ℤ)

/-- A date with a bad letter in the zone. -/
def hitAt (j : Stage p d) (x : ℤ) (t : Time) : Prop := ∃ w, inZone j x w ∧ j.h w t ∈ j.L.L.bad

theorem tests2.pure (G : tests2 j x A) (h : inZone j x w) (l : A < t+2*j.s.next.high) (u : t ≤ A+5*j.s.next.high) :
    ¬marked j.s j.L j.h w t := by
  have B := wide_body j
  obtain ⟨y,y1,y2⟩ : ∃ y, |y-x| ≤ 2*(j.s.next.B:ℤ) ∧ w ∈ Ten.I j.s.next.B y true := by
    obtain ⟨h1,h2⟩ := h
    rcases lt_trichotomy w x with c|c|c
    · refine ⟨max w (x-2*j.s.next.B),abs_le.mpr (by omega),Ten.in_I.mpr ?_⟩
      simp only [ite_true]; omega
    · refine ⟨x,by simp,Ten.in_I.mpr ?_⟩
      simp only [ite_true]; omega
    · refine ⟨min w (x+2*j.s.next.B),abs_le.mpr (by omega),Ten.in_I.mpr ?_⟩
      simp only [ite_true]; omega
  obtain ⟨b,b1,b2,b3⟩ : ∃ b, A ≤ b ∧ b ≤ A+2*j.s.next.high ∧ Ten.active j.s.next.high b t := by
    rcases le_total t (A+3*j.s.next.high) with c|c
    · exact ⟨A,le_rfl,le_self_add,l,c⟩
    · refine ⟨A+2*j.s.next.high,le_self_add,le_rfl,?_,u.trans_eq (by ring)⟩
      have pos : 0 < j.s.next.high := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1
      refine lt_of_lt_of_le ?_ (add_le_add_left c _)
      rw [show A+3*j.s.next.high+2*j.s.next.high = A+2*j.s.next.high+3*j.s.next.high by ring]
      exact lt_add_of_pos_right _ (by positivity)
  intro m
  exact G y y1 b b1 b2 _ b3 ⟨w,y2,(marked_iff j.r j.h w t).mpr m⟩

/-- **Two bad letters of the zone closer than five bodies and five periods are one hit.** -/
theorem tests2.one (G : tests2 j x A) (h : inZone j x w) (l : A < t+2*j.s.next.high) (r : t ≤ A+5*j.s.next.high)
    (b : j.h w t ∈ j.L.L.bad) (b' : j.h z v ∈ j.L.L.bad) (n1 : w-z < 4*(j.s.next.B:ℤ)+2*(((j.s.next.B:ℤ)+4)/5))
    (n2 : z-w < 4*(j.s.next.B:ℤ)+2*(((j.s.next.B:ℤ)+4)/5))
    (m1 : t < v+5*j.s.next.high) (m2 : v < t+5*j.s.next.high) : v < t+15*j.s.high := by
  have D := (Ten.damage_iff j.L.L.bad j.h w t).mpr b
  have D' := (Ten.damage_iff j.L.L.bad j.h z v).mpr b'
  have no := G.pure h l r
  obtain ⟨W,isl,mem⟩ : ∃ W, Ten.Island (Eleven.size j.s.plan.large j.s.n) (Eleven.size j.s.plan.large (j.s.n+1)) (Ten.damage j.L.L.bad j.h) W ∧
      Ten.point w t ∈ W := by
    by_contra! none
    exact no (Ten.lift_boot ⟨D,fun W i m => none W i m⟩)
  have k1 : (t:ℝ) < v+5*j.s.next.high := by exact_mod_cast m1
  have k2 : (v:ℝ) < t+5*j.s.next.high := by exact_mod_cast m2
  have mem' := (Ten.far_iff ..).mp isl.2.2 _ mem _ D' (by
    refine ⟨⟨n1,n2⟩,?_⟩
    change (-(t:ℝ))-(-(v:ℝ)) < 5*(j.s.next.high:ℝ) ∧ (-(v:ℝ))-(-(t:ℝ)) < 5*(j.s.next.high:ℝ)
    constructor <;> linarith)
  have c := (Ten.close_bounds (Ten.island_close isl mem mem')).2
  change (-(t:ℝ))-(-(v:ℝ)) < 15*(j.s.high:ℝ) ∧ (-(v:ℝ))-(-(t:ℝ)) < 15*(j.s.high:ℝ) at c
  have : (v:ℝ) < t+15*j.s.high := by linarith [c.1]
  exact_mod_cast this

/-- **Three separate hits span five periods.** -/
theorem tests2.three (G : tests2 j x A) (a1 : A < t+2*j.s.next.high) (h1 : hitAt j x t) (h2 : hitAt j x u) (h3 : hitAt j x v)
    (tu : t+15*j.s.high ≤ u) (uv : u+15*j.s.high ≤ v) (last : v ≤ A+5*j.s.next.high) : t+5*j.s.next.high ≤ v := by
  by_contra! near
  obtain ⟨w₁,z₁,b₁⟩ := h1
  obtain ⟨w₂,z₂,b₂⟩ := h2
  obtain ⟨w₃,z₃,b₃⟩ := h3
  have tu' : t ≤ u := le_self_add.trans tu
  have uv' : u ≤ v := le_self_add.trans uv
  have pos : 0 < 5*j.s.next.high := by
    have : 0 < j.s.next.high := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1
    positivity
  have two {r s : Time} {a b : ℤ} (za : inZone j x a) (ba : j.h a r ∈ j.L.L.bad) (bb : j.h b s ∈ j.L.L.bad)
      (tr : t ≤ r) (rs : r+15*j.s.high ≤ s) (sv : s ≤ v) : 4*(j.s.next.B:ℤ)+2*(((j.s.next.B:ℤ)+4)/5) ≤ |a-b| := by
    by_contra! c
    rw [abs_lt] at c
    have rs' : r ≤ s := le_self_add.trans rs
    exact absurd (G.one za (a1.trans_le (add_le_add_left tr _)) ((rs'.trans sv).trans last) ba bb (by omega) (by omega)
      (lt_of_le_of_lt rs' (lt_add_of_pos_right _ pos)) (lt_of_le_of_lt sv (near.trans_le (add_le_add_left tr _)))) (not_lt.mpr rs)
  have k1 := two z₁ b₁ b₂ le_rfl tu uv'
  have k2 := two z₂ b₂ b₃ tu' uv le_rfl
  have k3 := two z₁ b₁ b₃ le_rfl (tu.trans uv') le_rfl
  have B := wide_body j
  unfold inZone at z₁ z₂ z₃
  rcases abs_cases (w₁-w₂) with ⟨e1,_⟩|⟨e1,_⟩ <;> rcases abs_cases (w₂-w₃) with ⟨e2,_⟩|⟨e2,_⟩ <;>
    rcases abs_cases (w₁-w₃) with ⟨e3,_⟩|⟨e3,_⟩ <;> omega

end any
end
end Gacs.Paper.SteadyBirth
