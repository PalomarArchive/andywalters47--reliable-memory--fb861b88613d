module

public import Mine.LipRung
public import Mine.LipCarry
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

/-! §17.2. A lane is a row of neighbouring columns between two protected ends. A ray enters it at one end and
runs to the other, along siblings and at most once across a tip. -/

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
variable {p : Design} {d : ℝ} {j : Stage p d} {c m : ℕ → ℤ} {n i : ℕ} {r k : Bool}
variable {a X E T t s σ b : Time} {e v v₀ C : ℤ}

def laneRim (n i : ℕ) := i = 0 ∨ i = 1 ∨ i+1 = n ∨ i = n

structure Lane (j : Stage p d) (c m : ℕ → ℤ) (n : ℕ) (r : Bool) (a X E T : Time) : Prop where
  long : 3 ≤ n
  short : n ≤ 24
  next : ∀ i < n, Gap15.near j.A (c i) r = c (i+1)
  back : ∀ i < n, Gap15.near j.A (c (i+1)) (!r) = c i
  room : ∀ i ≤ n, 0 ≤ m i ∧ m i < j.s.Q
  seat : ∀ i < n, m (i+1) = m i + sign r
  warm : a+2*j.M.P.upper ≤ X
  order : X ≤ E
  brief : E ≤ X+23*j.M.P.upper
  tests : ∀ i ≤ n, ∀ t ∈ Set.Icc E T, guard j.M j.h (c i) t true
  run : ∀ i, laneRim n i → ∀ t ∈ Set.Icc a T, (j.data (c i) t).kind = .member
  addr : ∀ i, laneRim n i → ∀ t ∈ Set.Icc a T, (spot j (c i) t).addr.val = m i
  first : ∀ t ∈ Set.Icc a T, siblings (spot j (c 0) t) (spot j (c 1) t) r
  last : ∀ t ∈ Set.Icc a T, siblings (spot j (c (n-1)) t) (spot j (c n) t) r

theorem Lane.flip (L : Lane j c m n r a X E T) :
    Lane j (fun i => c (n-i)) (fun i => m (n-i)) n (!r) a X E T := by
  have l := L.long
  have out {i : ℕ} (h : laneRim n i) : laneRim n (n-i) := by unfold laneRim at *; omega
  refine ⟨L.long,L.short,fun i h => ?_,fun i h => ?_,fun i h => L.room _ (by omega),fun i h => ?_,L.warm,
    L.order,L.brief,fun i h => L.tests _ (by omega),fun i h => L.run _ (out h),fun i h => L.addr _ (out h),
    fun t ht => ?_,fun t ht => ?_⟩
  · have := L.back (n-(i+1)) (by omega)
    rwa [show n-(i+1)+1 = n-i by omega] at this
  · have := L.next (n-(i+1)) (by omega)
    rw [Bool.not_not]
    rwa [show n-(i+1)+1 = n-i by omega] at this
  · have := L.seat (n-(i+1)) (by omega)
    rw [show n-(i+1)+1 = n-i by omega] at this
    rw [reverse_sign]
    change m (n-(i+1)) = m (n-i)+_
    omega
  · exact swap _ _ _ (L.last t ht)
  have := swap _ _ _ (L.first t ht)
  change siblings (spot j (c (n-(n-1))) t) (spot j (c (n-n)) t) _
  rwa [show n-(n-1) = 1 by omega,Nat.sub_self]

/-- What drives a ray on from its i-th column. e counts the ages spent at the tip. -/
inductive Drive (j : Stage p d) (c : ℕ → ℤ) (n : ℕ) (r k : Bool) (i : ℕ) (t : Time) (e : ℤ) : Prop
  | first (h : i = 0) (none : e = 0) (σ b : Time) (q : Seen j (c i) t σ b)
      (ok : Control.Gate.eligible (j.inputAt (c i) σ) (Control.slots (j.inputAt (c i) σ)))
      (mark : points (spot j (c i) σ).frozen r) (sgn : (j.data (c i) σ).raise = k) : Drive j c n r k i t e
  | carry (h : 1 ≤ i) (none : e = 0) (on : Carry j (c i) r k t) : Drive j c n r k i t e
  | deep (h : 1 ≤ i) (all : e = j.s.U) (live : (j.data (c i) t).kind.live)
      (far : n < ((j.data (c i) t).depth r).val+i+1) : Drive j c n r k i t e

theorem seen_place {x : ℤ} (q : Seen j x t σ b) (now : (j.data x t).kind.live)
    (old : (j.data x σ).kind.live) : place (spot j x t) = place (spot j x σ) := by
  have now : (j.data x b).kind.live := by unfold data at *; rwa [q.same] at now
  rw [spot_congr q.same]
  by_cases l : (j.data x σ).kind = .member
  · exact place_same (addr_call q.call.act l ((after_member q.call.act l).resolve_right (fun h => now.2 h.1))
      (spot_regular l))
  cases aged q.call.act old l now with
  | keep _ a => exact place_same a
  | grow _ a => exact place_same a
  | turn _ a => exact place_turned a

theorem pos_high (j : Stage p d) : 0 < j.M.P.upper := j.M.P.pos.trans_le j.M.P.ordered

namespace Lane
variable (L : Lane j c m n r a X E T)
include L

theorem startE : a+2*j.M.P.upper ≤ E := L.warm.trans L.order

theorem linked_next (h : Linked j (c i) r t σ) (hi : i < n) (tE : E ≤ t) (tT : t ≤ T)
    (at_ : place (spot j (c i) t) = m i) :
    ∃ b, Rung j (c i) (c (i+1)) r k 1 t σ b ∧ place (spot j (c (i+1)) σ) = m (i+1) := by
  obtain ⟨b,q⟩ := h.seen
  have here : place (spot j (c i) σ) = m i := by rw [←seen_place q h.live h.sib.1]; exact at_
  have next := L.room (i+1) hi
  rw [L.seat i hi] at next
  have inside : ¬endCell r (spot j (c i) σ).toHead := by
    change place (spot j (c i) σ) ≠ endAddr j.s r
    rw [here]
    cases r <;> simp [sign,endAddr] at next ⊢ <;> omega
  obtain ⟨b,R⟩ := h.rung k (L.next i hi) (L.tests i hi.le t ⟨tE,tT⟩) inside
  refine ⟨b,R,?_⟩
  have := (h.static inside).1
  rw [L.next i hi] at this
  rw [this,here,L.seat i hi]

theorem step (D : Drive j c n r k i t e) (hi : i < n) (e₀ : 0 ≤ e) (eU : e ≤ j.s.U) (low : E+j.M.P.upper ≤ t)
    (tT : t ≤ T) (at_ : place (spot j (c i) t) = m i) :
    ∃ σ b C e', Rung j (c i) (c (i+1)) r k C t σ b ∧ place (spot j (c (i+1)) σ) = m (i+1) ∧
      (i+1 < n → Drive j c n r k (i+1) σ e') ∧ 1 ≤ C ∧ C ≤ 1+e'-e ∧ 0 ≤ e' ∧ e' ≤ j.s.U := by
  have pos := pos_high j
  have tE : E ≤ t := le_self_add.trans low
  have warm := L.startE
  have two : j.M.P.upper ≤ E := by
    refine le_trans ?_ warm
    rw [two_mul]; exact le_self_add.trans le_add_self
  have inside {σ b : Time} {x : ℤ} (q : Seen j x t σ b) : σ ∈ Set.Icc a T := by
    refine ⟨?_,(q.call.lt.le.trans q.le).trans tT⟩
    have s := q.short
    rw [←NNReal.coe_lt_coe] at s
    rw [←NNReal.coe_le_coe] at low warm ⊢
    push_cast at s low warm ⊢
    linarith [j.M.P.upper.coe_nonneg]
  have long := L.long
  have sh := L.short
  by_cases zero : i = 0
  · subst zero
    have mem : (j.data (c 0) t).kind = .member :=
      L.run 0 (.inl rfl) t ⟨(le_self_add.trans warm).trans tE,tT⟩
    cases D with
    | carry h => omega
    | deep h => omega
    | first _ none σ b q ok mark sgn =>
      have inn := inside q
      have sib := L.first σ inn
      have sib' : siblings (spot j (c 0) σ) (spot j (Gap15.near j.A (c 0) r) σ) r := by
        rw [L.next 0 hi]; exact sib
      rcases trace_step q mem ok mark sgn with ⟨link,on⟩|⟨_,bad,_⟩
      · obtain ⟨b,R,pl⟩ := L.linked_next (k:=k) link hi tE tT at_
        rw [L.next 0 hi] at on
        exact ⟨σ,b,1,0,R,pl,fun _ => .carry (by omega) rfl on,le_rfl,by omega,le_rfl,by omega⟩
      exfalso
      refine no_tip sib' (seen_adjacent (L.tests 0 hi.le t ⟨tE,tT⟩) (q.call.lt.le.trans q.le) q.short
        sib'.1 sib'.2.1 sib'.2.2.2.1) bad
  have live : (j.data (c i) t).kind.live := by
    cases D with
    | first h => exact absurd h zero
    | carry _ _ on => rw [on.kind]; trivial
    | deep _ _ l => exact l
  obtain ⟨σ,b,q,_⟩ := seen_of two low (fun w hw => L.tests i hi.le w ⟨hw.1,hw.2.trans tT⟩) live
  by_cases final : i+1 = n
  · have sib := L.last σ (inside q)
    rw [show n-1 = i by omega,←final] at sib
    have link : Linked j (c i) r t σ := ⟨⟨b,q⟩,live,by rw [L.next i hi]; exact sib⟩
    obtain ⟨b,R,pl⟩ := L.linked_next (k:=k) link hi tE tT at_
    exact ⟨σ,b,1,e,R,pl,fun h => absurd final h.ne,le_rfl,by omega,e₀,eU⟩
  cases D with
  | first h => exact absurd h zero
  | carry _ none on =>
    rcases carry_step on q with ⟨link,on'⟩|⟨tip,_,deep⟩
    · obtain ⟨b,R,pl⟩ := L.linked_next (k:=k) link hi tE tT at_
      rw [L.next i hi] at on'
      exact ⟨σ,b,1,0,R,pl,fun _ => .carry (by omega) rfl on',le_rfl,by omega,le_rfl,by omega⟩
    obtain ⟨b,R⟩ := tip.rung (L.next i hi)
    have m₁ : (spot j (c i) σ).kind = .member := tip.pair.1.1
    have m₂ : (spot j (Gap15.near j.A (c i) r) σ).kind = .member := tip.pair.2.1
    have here : place (spot j (c i) σ) = m i := by
      rw [←seen_place q live (show (spot j (c i) σ).kind.live by rw [m₁]; trivial)]; exact at_
    have nx := tip.pair.next
    rw [←(member_place (legal_spot j _ σ) m₁).2.2,←(member_place (legal_spot j _ σ) m₂).2.2,here,
      L.next i hi] at nx
    rw [L.next i hi] at deep m₂
    have deep : 21 < ((j.data (c (i+1)) σ).depth r).val := deep
    refine ⟨σ,b,j.s.U+1,j.s.U,R,by rw [nx,L.seat i hi],fun _ => .deep (by omega) rfl ?_ (by omega),
      by omega,by omega,by omega,le_rfl⟩
    have : (j.data (c (i+1)) σ).kind = .member := m₂
    rw [this]; trivial
  | deep _ all _ far =>
    obtain ⟨link,more⟩ := ray_step (r:=r) (n:=n-2-i) q live (by omega)
    obtain ⟨b,R,pl⟩ := L.linked_next (k:=k) link hi tE tT at_
    have lv := link.sib.2.1
    rw [L.next i hi] at more lv
    exact ⟨σ,b,1,e,R,pl,fun _ => .deep (by omega) all lv (by omega),le_rfl,by omega,e₀,eU⟩

/-- The columns between the ends do not lose a member and show the last age within one dwell. -/
theorem slow (hi : i ≤ n) (Ea : a ≤ E) : Slow j (c i) (E+j.M.P.upper) T := by
  have warm := L.startE
  have two : j.M.P.upper ≤ E := by
    refine le_trans ?_ warm
    rw [two_mul]; exact le_self_add.trans le_add_self
  intro α β lo ab near bT here live
  have αE : E ≤ α := le_self_add.trans lo
  by_cases rim : i = 0 ∨ i = n
  · left
    exact L.run i (by unfold laneRim; omega) β ⟨Ea.trans (αE.trans ab),bT⟩
  refine no_quick two lo (fun w hw => L.tests i hi w ⟨hw.1,hw.2.trans bT⟩) (fun q w hw => ?_) here ab
    (near.trans_le (add_le_add_right ?_ α)) live
  swap
  · exact le_mul_of_one_le_left zero_le (by norm_num)
  have fwd : Gap15.near j.A (c i) r = c (i+1) := L.next i (by omega)
  have bwd : Gap15.near j.A (c i) (!r) = c (i-1) := by
    have := L.back (i-1) (by omega)
    rwa [show i-1+1 = i by omega] at this
  by_cases same : q = r
  · rw [same,fwd]; exact L.tests _ (by omega) w ⟨hw.1,hw.2.trans bT⟩
  have : q = !r := by cases q <;> cases r <;> simp_all
  rw [this,bwd]; exact L.tests _ (by omega) w ⟨hw.1,hw.2.trans bT⟩
end Lane
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.Lane.step
#print axioms Gacs.Paper.Frontier.Stage.Lane.slow
