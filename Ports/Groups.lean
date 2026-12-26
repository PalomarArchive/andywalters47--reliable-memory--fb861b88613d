module

public import Ports.Listen
public import Ports.Accepts
public import Ports.Refresh
public import Ports.Result

/-! CLAUDE_1, 24 December 2026. §§8.4, 17-20, 21.1. **Some group is accepted.** Among the 32 groups one lies away from the strike, is
sound for both sides from its first date to its last, meets no recheck of a neighbour's lanes, and lost no mail. All its samples
are equal, so it is accepted unless an earlier one was. The first accepted group is kept. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
open Cradle.Glass
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
variable {e : j.Task} {q : Six.Schedule (completed e).window} {b c i m n : ℕ} {d s t v₀ : Time} {k : Bool} {h : Fin 6}
variable {P T : ℕ → Time} {L H : ℕ → ℕ → Time}

/-- During group `b` a ready colony on side `k` rewrites a lane in recheck `h`. -/
def Rechecked (e : j.Task) (P T : ℕ → Time) (L : ℕ → ℕ → Time) (k : Bool) (h : Fin 6) (b : ℕ) : Prop :=
  ∃ o, Ten.nearSide j.s.next.B e.x k o ∧ (∀ t ∈ Set.Icc (P b) (T b), Thrust.Ready j o t) ∧
    ∃ i < j.s.Q, ∃ t ∈ Set.Icc (L b 0) (T b), Legal.ballot j.s h ≤ heightAt j o i t ∧ heightAt j o i t < Legal.leave j.s h

theorem Plan.order (p : Plan e q P T L H) (on : b < 32) : P b ≤ L b 0 ∧ L b 0 ≤ T b ∧ P b ≤ T b := by
  have x := p.inside on (show 0 < 16 by omega)
  have y : P b ≤ L b 0 := le_self_add.trans (p.settle on)
  exact ⟨y,x.2.1.trans x.2.2,y.trans (x.2.1.trans x.2.2)⟩

/-- A stretch away from the strike is not at risk. -/
theorem no_risk (hit : smudge j.s j.L j.h e.x e.a v₀) {a T : Time} (da : d+100000000*j.s.high ≤ a)
    (off : T+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d) : ¬risk (completed e).window a T := by
  rintro ⟨w,hw,up,lo⟩
  have x := abs_lt.mp (Twenty.brief j.r j.h (completed e).window.guarded hw hit)
  have x1 := x.1
  have x2 := x.2
  have pos : 0 < (j.s.high:ℝ) := NNReal.coe_pos.mpr (j.M.P.pos.trans_le j.M.P.ordered)
  rcases off with y|y
  · rify at y up; linarith only [x1,x2,y,up,pos]
  rify at y lo da; linarith only [x1,x2,y,lo,da,pos]

/-- **One recheck of one side meets at most one group of a clean stretch.** -/
theorem Plan.once (p : Plan e q P T L H) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : smudge j.s j.L j.h e.x e.a v₀) (bc : b < c) (hc : c < 32) (ed : e.u ≤ d) (dP : d+100000000*j.s.high ≤ P b)
    (off : T c+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d) (one : Rechecked e P T L k h b) (two : Rechecked e P T L k h c) : False := by
  obtain ⟨o,no,ro,i,oni,t,ht,ho⟩ := one
  obtain ⟨p',np,rp,l,onl,u,hu,hp⟩ := two
  have b32 : b < 32 := by omega
  obtain ⟨x1,x2,x3⟩ := p.order b32
  obtain ⟨y1,y2,y3⟩ := p.order hc
  have soon := p.soon hc init wide
  have far := p.apart bc hc
  have dP' : d+100000000*j.s.high ≤ P c := dP.trans (x3.trans (le_self_add.trans far.le))
  have row := (q.above.calm (le_trans (by decide) (Assembly.receiver.room g)) (p.pre c hc).lo.le (p.post c hc).hi.le
    (no_risk hit dP' off)).2 u ⟨y1.trans hu.1,hu.2⟩
  refine Thrust.turn_once (a:=P b) (b:=T b) (T:=T c) (x:=e.x) (side:=k) (d:=d) no np
    (Thrust.calm_of near hit k o d (T c) no ed (Thrust.soon_open init soon).2.le off)
    ((add_le_add_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:Time) ≤ 100000000 by norm_num) (zero_le (a:=j.s.high))) _).trans dP)
    ((p.settle b32).trans ht.1) ht.2 ?_ hu.2 ?_ ro (rp u ⟨y1.trans hu.1,hu.2⟩) row.cohort oni onl ho hp
  · have h1 := ht.2
    have h2 := y1.trans hu.1
    rify at far h1 h2 ⊢
    linarith only [far,h1,h2,NNReal.coe_nonneg (Thrust.arc j.s),NNReal.coe_nonneg j.s.high]
  have h1 := hu.2.trans soon.2
  have h2 : e.u ≤ P b := (p.pre b b32).lo.le
  rify at h1 h2 ⊢
  linarith only [h1,h2]

theorem util_banks : ∀ h : Fin 6, Legal.bank h = Slot.util → h = 4 ∨ h = 5 := by
  intro h eq
  fin_cases h <;> revert eq <;> decide

/-- **A good group.** -/
theorem Plan.good (p : Plan e q P T L H) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : smudge j.s j.L j.h e.x e.a v₀) (cap : captures j.r j.h e.x e.u) (lost : Finset ℕ) (few : lost.card ≤ 5) :
    ∃ b < 32, b ∉ lost ∧ (∀ k, Thrust.Sound e k P T b) ∧
      (∃ d, e.u ≤ d ∧ d+100000000*j.s.high ≤ P b ∧ (T b+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d)) ∧
      (∀ x, around e x → ∀ t ∈ Set.Icc (P b) (T b), guard j.M j.h x t true) ∧ ∀ k h, Legal.bank h = Slot.util → ¬Rechecked e P T L k h b := by
  obtain ⟨one,half,big,_⟩ := Thrust.arc_sizes j
  have pos : 0 < (j.s.high:ℝ) := NNReal.coe_pos.mpr (j.M.P.pos.trans_le j.M.P.ordered)
  let s := v₀-20*j.s.high
  let c := 1002*Thrust.arc j.s+40*j.s.high
  have sv : v₀ ≤ s+20*j.s.high := le_tsub_add
  -- the groups each recheck spoils, before and after the strike
  let F (w : Bool × Bool × Bool) : Finset ℕ := (Finset.range 32).filter fun b =>
    (if w.1 then T b < s else s+c < P b) ∧ Rechecked e P T L w.2.1 (if w.2.2 then 4 else 5) b
  have single (w) : (F w).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    have no (b c') (hb : b ∈ F w) (hc : c' ∈ F w) (lt : b < c') : False := by
      obtain ⟨b32,wb,rb⟩ := Finset.mem_filter.mp hb
      obtain ⟨c32,wc,rc⟩ := Finset.mem_filter.mp hc
      have b32 := Finset.mem_range.mp b32
      have c32 := Finset.mem_range.mp c32
      by_cases side : w.1 = true
      · rw [ite_eq_left side] at wb wc
        refine p.once init wide near hit lt c32 le_rfl ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans
          (p.warm b32)) (.inl (lt_tsub_iff_right.mp wc).le) rb rc
      rw [ite_eq_right side] at wb wc
      refine p.once init wide near hit lt c32 (d:=max e.u (v₀+20*j.s.high)) (le_max_left _ _) ?_ (.inr (le_max_right _ _)) rb rc
      rcases le_total e.u (v₀+20*j.s.high) with le|le
      · rw [max_eq_right le]
        have wb : s+(1002*Thrust.arc j.s+40*j.s.high) < P b := wb
        rify at wb sv one half big ⊢; linarith only [wb,sv,one,half,big]
      rw [max_eq_left le]
      exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (p.warm b32)
    intro b c' hb hc
    rcases lt_trichotomy b c' with lt|eq|lt
    · exact (no b c' hb hc lt).elim
    · exact eq
    exact (no c' b hc hb lt).elim
  let G := lost ∪ Finset.univ.biUnion F
  have size : G.card ≤ 13 := by
    have h1 := Finset.card_union_le lost (Finset.univ.biUnion F)
    have h2 : (Finset.univ.biUnion F).card ≤ ∑ w, (F w).card := Finset.card_biUnion_le
    have h3 : ∑ w, (F w).card ≤ ∑ _w : Bool × Bool × Bool, 1 := Finset.sum_le_sum fun w _ => single w
    have h4 : ∑ _w : Bool × Bool × Bool, 1 = 8 := by simp
    change (lost ∪ Finset.univ.biUnion F).card ≤ 13
    omega
  -- one half of the groups has at most six of them
  obtain ⟨c₀,half',six⟩ : ∃ c₀, c₀+16 ≤ 32 ∧ ((Finset.range 16).filter fun r => c₀+r ∈ G).card ≤ 6 := by
    by_contra! all
    have a := all 0 (by omega)
    have b := all 16 (by omega)
    have x : ((Finset.range 16).filter fun r => 0+r ∈ G).card ≤ (G.filter (· < 16)).card := by
      refine Finset.card_le_card fun r hr => ?_
      obtain ⟨r1,r2⟩ := Finset.mem_filter.mp hr
      rw [Nat.zero_add] at r2
      exact Finset.mem_filter.mpr ⟨r2,Finset.mem_range.mp r1⟩
    have y : ((Finset.range 16).filter fun r => 16+r ∈ G).card ≤ (G.filter (¬· < 16)).card := by
      refine Finset.card_le_card_of_injOn (16+·) (fun r hr => ?_) fun r _ l _ eq => Nat.add_left_cancel eq
      obtain ⟨r1,r2⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨r2,show ¬16+r < 16 by omega⟩
    have z := Finset.card_filter_add_card_filter_not (s:=G) (· < 16)
    omega
  obtain ⟨cal,first,apart⟩ := p.calendar half' init wide
  obtain ⟨r,hr,free,sound,away,quiet⟩ := Thrust.one_sound (s:=s) (c:=c) _ six init wide near hit cal first (by
      rcases le_total (20*j.s.high) v₀ with h|h
      · exact .inl (tsub_add_cancel_of_le h).le
      right
      have late := Thrust.capture_late cap
      change 100000000000*j.s.high ≤ e.u at late
      rify at h late one ⊢; linarith only [h,late,one]) (by
      change v₀+20*j.s.high+1002*Thrust.arc j.s ≤ s+(1002*Thrust.arc j.s+40*j.s.high)
      rify at sv ⊢; linarith only [sv]) apart
  have on : c₀+r < 32 := by omega
  have out : c₀+r ∉ G := fun bad => free (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,bad⟩)
  refine ⟨c₀+r,on,fun bad => out (Finset.mem_union_left _ bad),sound,?_,quiet,fun k h eq bad => out (Finset.mem_union_right _ ?_)⟩
  · rcases away with a|a
    · exact ⟨e.u,le_rfl,(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (p.warm on),.inl (lt_tsub_iff_right.mp a).le⟩
    refine ⟨max e.u (v₀+20*j.s.high),le_max_left _ _,?_,.inr (le_max_right _ _)⟩
    rcases le_total e.u (v₀+20*j.s.high) with le|le
    · rw [max_eq_right le]
      have wb : s+(1002*Thrust.arc j.s+40*j.s.high) < P (c₀+r) := a
      rify at wb sv one half big ⊢; linarith only [wb,sv,one,half,big]
    rw [max_eq_left le]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (p.warm on)
  have mem (w : Bool × Bool × Bool) (side : if w.1 then T (c₀+r) < s else s+c < P (c₀+r))
      (re : Rechecked e P T L w.2.1 (if w.2.2 then 4 else 5) (c₀+r)) : c₀+r ∈ Finset.univ.biUnion F :=
    Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr on,side,re⟩⟩
  rcases util_banks h eq with rfl|rfl <;> rcases away with a|a
  · exact mem (true,k,true) a bad
  · exact mem (false,k,true) a bad
  · exact mem (true,k,false) a bad
  exact mem (false,k,false) a bad

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Plan.good
