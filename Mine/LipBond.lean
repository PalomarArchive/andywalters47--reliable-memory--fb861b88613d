module

public import Mine.LipPass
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

/-! §17.2. Heights along a ray whose cells may be members or other live cells at the end of their work period.
A cell that is not a member counts as standing at the cut, at the height a member of its column has there. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Seventeen
open LipCount
open Fourteen hiding potential height
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {k : Bool} {C D D' M N : ℤ}

/-- The height v of the cell z of a column at distance D from the centre, in the lift b. -/
structure Rank (z : Cell s) (D M b v : ℤ) : Prop where
  lift : representsOn z b
  own : z.kind = .member → v = height z b
  cut : z.kind ≠ .member → ∃ K : ℤ, v = 2*(K*s.U+(Gacs.Paper.Frontier.Shift.back:ℤ))+D ∧ |b-(K*s.U+(Gacs.Paper.Frontier.Shift.back:ℤ))| ≤ M

/-- Two neighbouring cells: y is at most one behind x in the direction k and at most C ahead. -/
structure Bond (k : Bool) (C N : ℤ) (x y : Cell s) : Prop where
  both : x.kind = .member → y.kind = .member → Ahead k C x y
  left : x.kind = .member → y.kind ≠ .member → x.age.val = 0
  right : x.kind ≠ .member → y.kind = .member → y.age.val = 0
  near : ¬(x.kind = .member ∧ y.kind = .member) → ∀ a, representsOn x a → ∃ b, representsOn y b ∧ |a-b| ≤ N

/-- The lifts of the turn, stored age zero, in the present reading. -/
theorem zero_self {z : Cell s} (e : z.age.val = 0) (K : ℤ) : representsOn z (K*s.U+(Gacs.Paper.Frontier.Shift.back:ℤ)) := by
  unfold representsOn
  rw [Gacs.Paper.Frontier.on_mod,e,Nat.zero_add,ZMod.natCast_mod]
  push_cast
  simp

theorem zero_lift {z : Cell s} {b : ℤ} (h : representsOn z b) (e : z.age.val = 0) :
    ∃ K : ℤ, b = K*s.U+(Gacs.Paper.Frontier.Shift.back:ℤ) := by
  obtain ⟨m,h⟩ := lifts_differ (zero_self e 0) h
  exact ⟨m,by rw [h]; ring⟩

theorem same_turn {K K' U B : ℤ} (pos : 0 < U) (small : B < U) (h : |K*U-K'*U| ≤ B) : K = K' := by
  rw [←sub_mul,abs_mul,abs_of_pos pos] at h
  by_contra no
  have : 1 ≤ |K-K'| := Int.one_le_abs (sub_ne_zero.mpr no)
  nlinarith

theorem Rank.mono (h : Rank z D M b v) (l : M ≤ N) : Rank (s:=s) z D N b v :=
  ⟨h.lift,h.own,fun n => by obtain ⟨K,e,d⟩ := h.cut n; exact ⟨K,e,d.trans l⟩⟩

/-- One step of the height along a bond. -/
theorem Bond.carry {x y : Cell s} {b v : ℤ} (h : Bond k C N x y) (q : Rank x D M b v) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (dx : x.kind = .member → centerDist x = D) (dy : y.kind = .member → centerDist y = D')
    (side : |D-D'| ≤ 1) (hC : 1 ≤ C) (small : M+N < s.U) :
    ∃ b' v', Rank y D' (M+N) b' v' ∧ signed k v-1 ≤ signed k v' ∧ signed k v' ≤ signed k v+C := by
  have pos : (0:ℤ) < s.U := by have := stages s; omega
  have flat {K : ℤ} : signed k (2*(K*s.U+(Gacs.Paper.Frontier.Shift.back:ℤ))+D)-1 ≤ signed k (2*(K*s.U+(Gacs.Paper.Frontier.Shift.back:ℤ))+D') ∧
      signed k (2*(K*s.U+(Gacs.Paper.Frontier.Shift.back:ℤ))+D') ≤ signed k (2*(K*s.U+(Gacs.Paper.Frontier.Shift.back:ℤ))+D)+C := by
    rw [abs_le] at side
    cases k <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> omega
  by_cases mx : x.kind = .member
  · have own := q.own mx
    by_cases my : y.kind = .member
    · obtain ⟨c,hc,lo,hi⟩ := h.both mx my b q.lift
      unfold potential at lo hi
      rw [←own] at lo hi
      exact ⟨c,_,⟨hc,fun _ => rfl,fun n => absurd my n⟩,lo,hi⟩
    obtain ⟨K,rfl⟩ := zero_lift q.lift (h.left mx my)
    obtain ⟨c,hc,dist⟩ := h.near (fun g => my g.2) _ q.lift
    have e : v = 2*(K*s.U+(Gacs.Paper.Frontier.Shift.back:ℤ))+D := by rw [own]; unfold height; rw [dx mx]
    rw [e]
    exact ⟨c,_,⟨hc,fun g => absurd g my,fun _ => ⟨K,rfl,by rw [abs_sub_comm]; omega⟩⟩,flat⟩
  obtain ⟨K,rfl,dist⟩ := q.cut mx
  obtain ⟨c,hc,gap⟩ := h.near (fun g => mx g.1) b q.lift
  have total : |c-(K*s.U+(Gacs.Paper.Frontier.Shift.back:ℤ))| ≤ M+N := by
    rw [abs_le] at dist gap ⊢; constructor <;> omega
  by_cases my : y.kind = .member
  · obtain ⟨K',rfl⟩ := zero_lift hc (h.right mx my)
    obtain rfl := same_turn pos small (by rwa [add_sub_add_right_eq_sub] at total)
    refine ⟨_,_,⟨hc,fun _ => rfl,fun n => absurd my n⟩,?_⟩
    have e : height y (K'*s.U+(Gacs.Paper.Frontier.Shift.back:ℤ)) = 2*(K'*s.U+(Gacs.Paper.Frontier.Shift.back:ℤ))+D' := by unfold height; rw [dy my]
    rw [e]; exact flat
  exact ⟨c,_,⟨hc,fun g => absurd g my,fun _ => ⟨K,rfl,total⟩⟩,flat⟩

/-- Two ranks of one cell differ by whole turns. -/
theorem Rank.turns {z : Cell s} {b b' v v' : ℤ} (h : Rank z D M b v) (g : Rank z D N b' v') : ∃ m : ℤ, v' = v+2*(m*s.U) := by
  have pos : (0:ℤ) < s.U := by have := stages s; omega
  obtain ⟨m,e⟩ := lifts_differ h.lift g.lift
  by_cases mz : z.kind = .member
  · refine ⟨m,?_⟩
    rw [h.own mz,g.own mz,e]; unfold height; ring
  obtain ⟨K,rfl,d⟩ := h.cut mz
  obtain ⟨K',rfl,d'⟩ := g.cut mz
  exact ⟨K'-K,by ring⟩

theorem Bond.symm {x y : Cell s} (h : Bond k C N x y) : Bond (!k) C N y x := by
  refine ⟨fun a b => (h.both b a).symm,fun a b => h.right b a,fun a b => h.left b a,fun n a ha => ?_⟩
  obtain ⟨b,hb,d⟩ := h.near (fun g => n g.symm) x.age.on (lift_self x)
  obtain ⟨m,e⟩ := lifts_differ hb ha
  refine ⟨_,(lift_self x).shift m,?_⟩
  rw [abs_sub_comm] at d
  rw [e,show b+m*(s.U:ℤ)-(x.age.on+m*(s.U:ℤ)) = b-x.age.on by ring]
  exact d

theorem Bond.mono {x y : Cell s} {C' N' : ℤ} (h : Bond k C N x y) (c : C ≤ C') (n : N ≤ N') :
    Bond k C' N' x y :=
  ⟨fun a b => (h.both a b).mono c,h.left,h.right,fun g a ha => by
    obtain ⟨b,hb,d⟩ := h.near g a ha; exact ⟨b,hb,d.trans n⟩⟩

theorem Bond.same {x y z : Cell s} (h : Bond k C N x y) (age : z.age = x.age) (addr : z.addr = x.addr)
    (kind : z.kind = x.kind) : Bond k C N z y := by
  have lift {a : ℤ} (ha : representsOn z a) : representsOn x a := by unfold representsOn at *; rwa [←age]
  refine ⟨fun a b c hc => ?_,fun a b => ?_,fun a b => h.right (by rwa [←kind]) b,
    fun n c hc => h.near (by rwa [←kind]) c (lift hc)⟩
  · have := h.both (by rwa [←kind]) b c (lift hc)
    simpa only [potential,height,centerDist,addr] using this
  rw [age]; exact h.left (by rwa [←kind]) b

/-- Two cells at the cut in neighbouring columns. -/
theorem zero_ahead {x y : Cell s} (hx : x.age.val = 0) (hy : y.age.val = 0)
    (d : |centerDist x-centerDist y| ≤ 1) (hC : 1 ≤ C) : Ahead k C x y := by
  intro a ha
  obtain ⟨K,rfl⟩ := zero_lift ha hx
  refine ⟨K*s.U+(Gacs.Paper.Frontier.Shift.back:ℤ),zero_self hy K,?_⟩
  rw [abs_le] at d
  unfold potential height
  cases k <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> omega

variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {lo hi t σ τ b e : Time} {r : Bool}

/-- One step of a ray with all that is known about the kinds of its cells. -/
structure Rung (j : Stage p d) (x y : ℤ) (r k : Bool) (C : ℤ) (t σ b : Time) : Prop where
  seen : Seen j x t σ b
  live : (spot j x t).kind.live
  livey : (spot j y σ).kind.live
  bond : Bond k C 2 (spot j x t) (spot j y σ)
  pair : (spot j x σ).kind = .member → (spot j y σ).kind = .member → Matched (spot j x σ) (spot j y σ) r
  cutx : (spot j x σ).kind = .member → (spot j y σ).kind ≠ .member →
    (spot j x σ).age.val = 0 ∧ (spot j y σ).age.val = j.s.U-1
  near : ¬((spot j x σ).kind = .member ∧ (spot j y σ).kind = .member) →
    ∀ a, representsOn (spot j x σ) a → ∃ c, representsOn (spot j y σ) c ∧ |a-c| ≤ 1
  cuty : (spot j x σ).kind ≠ .member → (spot j y σ).kind = .member →
    (spot j x σ).age.val = j.s.U-1 ∧ (spot j y σ).age.val = 0
  start : (spot j x σ).kind.live
  keep : (spot j x σ).kind = .member → (spot j x t).kind = .member
  finish : (spot j x σ).kind ≠ .member → (spot j x t).kind = .member → (spot j x t).age.val = 0

/-- What the columns x and y do between a member state and a live state shortly after. -/
def Slow (j : Stage p d) (x : ℤ) (lo hi : Time) : Prop :=
  ∀ α β, lo ≤ α → α ≤ β → β < α+j.M.P.upper → β ≤ hi → (spot j x α).kind = .member →
    (spot j x β).kind.live → (spot j x β).kind = .member ∨ (spot j x β).age.val < j.s.U-1

theorem Rung.near_back (h : Rung j x y r k C t σ b)
    (n : ¬((spot j x σ).kind = .member ∧ (spot j y σ).kind = .member)) (a : ℤ)
    (ha : representsOn (spot j y σ) a) : ∃ c, representsOn (spot j x σ) c ∧ |a-c| ≤ 1 := by
  obtain ⟨c,hc,d⟩ := h.near n _ (lift_self _)
  obtain ⟨m,e⟩ := lifts_differ hc ha
  refine ⟨_,(lift_self _).shift m,?_⟩
  rw [abs_sub_comm] at d
  rw [e,show c+m*(j.s.U:ℤ)-((spot j x σ).age.on+m*(j.s.U:ℤ)) = c-(spot j x σ).age.on by ring]
  exact d

/-- The call of y starts while the call of x is out. -/
theorem under (P : Pair j x y r lo hi) (f : Rung j x y r k C t σ b) (g : Rung j y x (!r) (!k) D t' τ e)
    (sy : Slow j y lo hi) (warm : lo+j.M.P.upper ≤ σ) (στ : σ ≤ τ) (τb : τ < b) (thi : t ≤ hi)
    (dxy : (spot j x t).kind = .member → (spot j y t').kind = .member →
      |centerDist (spot j x t)-centerDist (spot j y t')| ≤ 1)
    (hC : 1 ≤ C) (hD : 1 ≤ D) : Bond k (C+D+6) 6 (spot j x t) (spot j y t') := by
  have q := f.seen
  have q' := g.seen
  have stand : spot j x τ = spot j x σ := spot_congr (q.call.still τ στ τb)
  have ex : spot j x t = spot j x b := spot_congr q.same
  have ey : spot j y t' = spot j y e := spot_congr q'.same
  have τhi : τ ≤ hi := τb.le.trans (q.le.trans thi)
  have lσ : lo ≤ σ := le_self_add.trans warm
  have quick : (spot j y σ).kind = .member → (spot j y τ).kind ≠ .member →
      (spot j y τ).age.val = j.s.U-1 → (spot j y τ).kind.live → False := by
    intro my ny old lv
    rcases sy σ τ lσ στ (τb.trans q.call.near) τhi my lv with h|h
    · exact ny h
    omega
  have gn := g.bond.near
  have gb := g.bond.symm
  rw [Bool.not_not,stand] at gb
  have back := f.near_back
  by_cases mx : (spot j x σ).kind = .member
  · have mxt := f.keep mx
    by_cases my : (spot j y σ).kind = .member
    · have myτ : (spot j y τ).kind = .member := by
        by_contra n
        exact quick my n (g.cuty n (by rw [stand]; exact mx)).1 g.start
      have myt := g.keep myτ
      refine ⟨fun _ _ => ?_,fun _ n => absurd myt n,fun n => absurd mxt n,fun n => absurd ⟨mxt,myt⟩ n⟩
      have one := f.bond.both mxt my
      have two := g.bond.both myt (by rw [stand]; exact mx)
      rw [ex] at one mxt ⊢
      rw [ey] at two myt ⊢
      exact over P q.call q'.call warm στ τb τhi mx mxt my myτ myt (f.pair mx my) (by omega) (by omega)
        one two
    have z₀ := (f.cutx mx my).1
    have z₁ := f.bond.left mxt my
    have addr : (spot j x t).addr = (spot j x σ).addr := by
      rw [ex] at mxt ⊢
      exact addr_call q.call.act mx mxt (spot_regular mx)
    exact (gb.same (Fin.ext (z₁.trans z₀.symm)) addr (mxt.trans mx.symm)).mono (by omega) (by norm_num)
  have reach (a c : ℤ) (hc : representsOn (spot j y σ) c) (l : |a-c| ≤ 2) :
      ∃ b, representsOn (spot j y t') b ∧ |a-b| ≤ 6 := by
    obtain ⟨c₁,h₁,d₁⟩ := back (fun h => mx h.1) c hc
    obtain ⟨c₂,h₂,d₂⟩ := gb.near (fun h => mx h.1) c₁ h₁
    refine ⟨c₂,h₂,?_⟩
    rw [abs_le] at l d₁ d₂ ⊢
    constructor <;> omega
  by_cases mxt : (spot j x t).kind = .member
  · have z₁ := f.finish mx mxt
    refine ⟨fun _ my => ?_,fun _ _ => z₁,fun n => absurd mxt n,fun _ a ha => ?_⟩
    · exact zero_ahead z₁ (gb.right mx my) (dxy mxt my) (by omega)
    by_cases my : (spot j y σ).kind = .member
    · obtain ⟨K,rfl⟩ := zero_lift ha z₁
      exact reach _ (K*j.s.U+(Gacs.Paper.Frontier.Shift.back:ℤ)) (zero_self (f.cuty mx my).2 K) (by simp)
    obtain ⟨c,hc,l⟩ := f.bond.near (fun h => my h.2) a ha
    exact reach a c hc l
  refine ⟨fun m => absurd m mxt,fun m => absurd m mxt,fun _ my => gb.right mx my,fun _ a ha => ?_⟩
  obtain ⟨c,hc,l⟩ := f.bond.near (fun h => mxt h.1) a ha
  exact reach a c hc l

/-- Two rays that pass between x and y, whatever the kinds of the cells on them. -/
theorem cross (P : Pair j x y r lo hi) (f : Rung j x y r k C t σ b) (g : Rung j y x (!r) (!k) D t' τ e)
    (sx : Slow j x lo hi) (sy : Slow j y lo hi) (warm : lo+j.M.P.upper ≤ σ)
    (warm' : lo+j.M.P.upper ≤ τ) (τt : τ ≤ t) (σs : σ ≤ t') (thi : t ≤ hi) (thi' : t' ≤ hi)
    (dxy : (spot j x t).kind = .member → (spot j y t').kind = .member →
      |centerDist (spot j x t)-centerDist (spot j y t')| ≤ 1)
    (hC : 1 ≤ C) (hD : 1 ≤ D) : Bond k (C+D+6) 6 (spot j x t) (spot j y t') := by
  rcases le_or_gt b τ with late|τb
  · have h := g.bond.symm
    rw [Bool.not_not,spot_congr ((f.seen.rest τ late τt).trans f.seen.same.symm)] at h
    exact h.mono (by omega) (by norm_num)
  rcases le_or_gt e σ with late|σe
  · have h := f.bond
    rw [spot_congr ((g.seen.rest σ late σs).trans g.seen.same.symm)] at h
    exact h.mono (by omega) (by norm_num)
  rcases le_total σ τ with στ|τσ
  · exact under P f g sy warm στ τb thi dxy hC hD
  have h := (under P.flip g (by simpa only [Bool.not_not] using f) sx warm' τσ σe thi'
    (fun a b => by rw [abs_sub_comm]; exact dxy b a) hD hC).symm
  rw [Bool.not_not] at h
  exact h.mono (by omega) le_rfl
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.cross
