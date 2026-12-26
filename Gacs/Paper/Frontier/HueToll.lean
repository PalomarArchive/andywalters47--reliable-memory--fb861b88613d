module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.HueWalk
public import Gacs.Paper.Frontier.HuePrice
public import Gacs.Paper.Frontier.HueGap
public import Gacs.Paper.Frontier.DuetNewPass
public import Gacs.Paper.Frontier.DuetNoRelapse
public import Gacs.Paper.Frontier.DuetStockEmpty
public import Gacs.Paper.Frontier.DuetGermFlip

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

/-! §17.2 with §21.4. The toll of one colony: a member of an outer pitch that is old enough to send a growth arm stands
at least 132*(growAt-compute)-154 lower dwells after the last empty interval of its body. No color, row or capture is assumed. -/
namespace Chain
namespace Seen

theorem sizes (s : Level) (f : Gap15.funded s) :
    s.compute+4*s.Q < Gap15.growAt s ∧ Gap15.growAt s+s.Q < s.U ∧
      20000000000*s.Q ≤ s.compute := by
  unfold Gap15.funded Gap15.shrinkAges Gap15.expandAges at f
  have k := s.plan.positive
  have q : 0 < s.Q := by have := reach_modulus s;omega
  have x : s.plan.R*s.next.P ≤ s.plan.K*s.plan.R*s.next.P := by
    rw [mul_assoc];exact Nat.le_mul_of_pos_left _ k
  unfold Gap15.growAt Gap15.stopAt Gap15.shrinkAges Gap15.expandAges Level.U Level.stop Level.growing
    Level.process Level.compute
  generalize s.plan.K*s.plan.R*s.next.P = a at *
  generalize s.plan.R*s.next.P = b at *
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (show 26400000000 ≤ b by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le x
  generalize s.Q = Q at *
  simp only [add_mul]
  generalize c*Q = u
  generalize d*Q = v
  omega

theorem dryEarlier (dry : Dry (g:=g) j o t) (ut : u ≤ t) : Dry (g:=g) j o u :=
  fun v h => dry v (h.trans ut)

/-- Clean ground gives the whole rim of the body, over any length of time. -/
theorem rimOfDry (dry : Dry (g:=g) j o t) (floor : 2*j.s.high ≤ a) (bt : b ≤ t) : j.rimClear o a b := by
  rintro x ⟨k,on,near⟩ v lo hi
  have av : a ≤ v := le_self_add.trans lo.le
  have area : Search j.s j.L j.h (pitch j o k) v v :=
    ⟨dry _ (hi.trans bt) k on,floor.trans av,le_self_add⟩
  have close : 25*|x-pitch j o k| ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1,Nat.cast_mul]
    have size : (25:ℤ) ≤ j.s.Q := by have := (stages j.s).1;omega
    exact mul_le_mul size near (abs_nonneg _) (by omega)
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  exact (j.see area close le_rfl le_rfl v le_rfl (lt_add_of_pos_right v pos)).2

theorem pitchesOfDry (dry : Dry (g:=g) j o t) (floor : 2*j.s.high ≤ a) (bt : b ≤ t) :
    j.pitchGuard o a b := by
  intro k on v d
  have area : Search j.s j.L j.h (pitch j o k) v v :=
    ⟨dry _ (d.2.trans bt) k on,floor.trans d.1,le_self_add⟩
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  exact (j.see area (x:=pitch j o k) (by simp) le_rfl le_rfl v le_rfl
    (lt_add_of_pos_right v pos)).2

/-- Let the full row run forward until the date t or its first cell near the cut. -/
theorem run (dry : Dry (g:=g) j o t) (floor : 2*j.s.high ≤ a) (at' : a ≤ t)
    (warm : ∀ z ∈ Set.Icc a (a+2*j.s.high), members j.r j.h o z)
    (low : j.belowAt o (j.s.Q/2) a) :
    ∃ b, a ≤ b ∧ b ≤ t ∧ j.RimStrip o a b (j.s.Q/2) ∧ (b = t ∨ ¬j.belowAt o (j.s.Q/2) b) := by
  have size := reach_modulus j.s
  have strip (b : Time) (bt : b ≤ t) (below : ∀ u ∈ Set.Ico a b, j.belowAt o (j.s.Q/2) u) :
      j.RimStrip o a b (j.s.Q/2) :=
    ⟨Sprout.funds j,by omega,rimOfDry dry floor bt,pitchesOfDry dry floor bt,
      fun z d soon => warm z ⟨d.1,soon.le⟩,below⟩
  by_cases all : ∀ u ∈ Set.Icc a t, j.belowAt o (j.s.Q/2) u
  · exact ⟨t,at',le_rfl,strip t le_rfl fun u h => all u ⟨h.1,h.2.le⟩,.inl rfl⟩
  push Not at all
  obtain ⟨u,d,bad⟩ := all
  let P := fun y : j.L.S => (j.r.state y).age.val+j.s.Q < j.s.U
  obtain ⟨b,ab,bu,_,no,seen⟩ := firstExit (P:=P) (x:=Nineteen.place j.s o (j.s.Q/2))
    j.ground.regular.right j.ground.regular.finite d.1 low bad
  exact ⟨b,ab.le,bu.trans d.2,strip b (bu.trans d.2) fun z h => seen z h.1 h.2,.inr no⟩

/-- The toll of one colony. -/
theorem toll (init : j.startBirth) (dry : Dry (g:=g) j o t) (owner : LastOwner (g:=g) j o x b t)
    (on : m < j.s.Q) (area : sector j.s o (pitch j o (edge j.s D m)) D)
    (here : belonging j.A o (pitch j o (edge j.s D m)) t)
    (old : Gap15.growAt j.s ≤ posAge j (pitch j o (edge j.s D m)) t) :
    b+((132*(Gap15.growAt j.s-j.s.compute)-154 : ℕ):Time)*j.s.low ≤ t := by
  obtain ⟨a,w,d,floor,ready,wb,ba,vote⟩ := newPass init dry owner
  have funds := Sprout.funds j
  obtain ⟨s₁,s₂,s₃⟩ := sizes j.s funds
  have size := reach_modulus j.s
  have big := stockWidth j
  have wide : 4000000000000*j.s.high ≤ (j.s.Q:Time)*j.s.high := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 4000000000000 ≤ j.s.Q by omega)) zero_le
  have nn := NNReal.coe_nonneg j.s.high
  let M := (j.s.Q:Time)*j.s.high
  have span : 10000000000*M ≤ (j.s.compute:Time)*j.s.low := by
    calc
      _ = 5000000000*(j.s.Q:Time)*(2*j.s.high) := by unfold M;ring
      _ ≤ 5000000000*(j.s.Q:Time)*(3*j.s.low) := mul_le_mul_of_nonneg_left
        (limits j.s).2.2.2.2 zero_le
      _ = ((15000000000*j.s.Q:ℕ):Time)*j.s.low := by push_cast;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le
  rw [mul_assoc] at wb ba
  change _ ≤ M at wide
  change w+1033*M = b at wb
  change b = a+1200*M at ba
  have young (v : Time) (wv : w ≤ v) (vt : v ≤ t) (soon : v < w+(j.s.compute:Time)*j.s.low)
      (z : ℤ) (mem : belonging j.A o z v) : posAge j z v < j.s.compute := by
    obtain ⟨i,site,rfl⟩ := Cradle.Splice.spot mem
    exact stockYoung dry floor ready wv vt vote soon site mem
  have bt : b ≤ t := owner.2.1
  have wb' : w ≤ b := le_self_add.trans wb.le
  have late : w+(j.s.compute:Time)*j.s.low ≤ t := by
    by_contra! soon
    have := young t (wb'.trans bt) le_rfl soon _ here
    omega
  let A := b+1200*M
  let E := A+900000000*M
  have bA : b ≤ A := le_self_add
  have AE : A ≤ E := le_self_add
  have before : E+4000000000*j.s.high < w+(j.s.compute:Time)*j.s.low := by
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    unfold E A
    rify at span wide wb pos ⊢
    linarith
  have Et : E+4000000000*j.s.high ≤ t := before.le.trans late
  have base : 4*j.s.high ≤ A := by
    unfold A
    rify at wide ⊢
    linarith [NNReal.coe_nonneg b]
  have spent : Spent (g:=g) j o A t := fun v h y home =>
    noRelapse dry here owner y v (by rw [mul_assoc];exact h.1) h.2 home
  have scan : Slices j.A o (pitch j o (edge j.s D m)) D A t :=
    surveyOfCoverage (coverage dry) base spent (edgeInside j.s on D) area
  obtain ⟨c,Ec,cE,mem⟩ := scan.earlier (j.slice_bound funds) here AE Et
  have ct : c ≤ t := cE.trans Et
  have soon : c < w+(j.s.compute:Time)*j.s.low := cE.trans_lt before
  have wA : w ≤ A := wb'.trans bA
  have youth (v : Time) (h : v ∈ Set.Icc A c) (z : ℤ) (q : belonging j.A o z v) :
      posAge j z v < j.s.compute :=
    young v (wA.trans h.1) (h.2.trans ct) (h.2.trans_lt soon) z q
  have F : Field (g:=g) j o A c :=
    ⟨coverage (dryEarlier dry ct),base,fun v h => spent v ⟨h.1,h.2.trans ct⟩,
      fun v h z q => Stage.paid_young (j:=j) (x:=z) (u:=v) q.2 (by
        have := youth v h z q
        change posAge j z v < j.s.U-1
        omega)⟩
  obtain ⟨v,Av,room,full⟩ := F.whole on area Ec.le mem (fun v h z q => by
    have := youth v h z q
    omega)
  have vfloor : A ≤ v := le_self_add.trans Av
  have fit : A+3000000000000*j.s.high ≤ c := by
    refine le_trans ?_ Ec.le
    exact add_le_add_right (by
      rify at wide ⊢
      linarith) _
  have tail : v+900000000001*j.s.high ≤ c := room.trans fit
  have vt : v ≤ t := (le_self_add.trans tail).trans ct
  have ages (z : Time) (h : z ∈ Set.Icc v (v+900000000001*j.s.high)) (k : ℕ) (ok : k < j.s.Q) :
      posAge j (pitch j o k) z < j.s.compute :=
    youth z ⟨vfloor.trans h.1,h.2.trans tail⟩ _ (Ridge.Sprout.stamped (full z h).cohort ok)
  have inside (n : ℕ) (hn : n ≤ 900000000001) : v+(n:Time)*j.s.high ≤ v+900000000001*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) zero_le) _
  have below (z : Time) (h : z ∈ Set.Icc v (v+900000000001*j.s.high)) :
      j.belowAt o (j.s.Q/2) z := by
    have h' : (stateRow j.r j.h o z (j.s.Q/2)).age.val < j.s.compute := ages z h _ (by omega)
    unfold Stage.belowAt
    omega
  obtain ⟨q,vq,qt,strip,stop⟩ := run dry
    ((mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans (base.trans vfloor)) vt
    (fun z h => full z ⟨h.1,h.2.trans (by simpa using inside 2 (by norm_num))⟩)
    (below v ⟨le_rfl,le_self_add⟩)
  have far : v+900000000001*j.s.high ≤ q := by
    rcases stop with rfl|no
    · exact tail.trans ct
    by_contra! early
    exact no (below q ⟨vq,early.le⟩)
  obtain ⟨k,ok,age⟩ : ∃ k < j.s.Q, Gap15.growAt j.s ≤ posAge j (pitch j o k) q := by
    rcases stop with rfl|no
    · exact ⟨_,edgeInside j.s on D,old⟩
    refine ⟨j.s.Q/2,by omega,?_⟩
    have no' : ¬(posAge j (pitch j o (j.s.Q/2)) q+j.s.Q < j.s.U) := no
    omega
  have startIn : v+2820*j.s.high ≤ v+900000000001*j.s.high := by
    simpa using inside 2820 (by norm_num)
  have price := strip.price ok (le_refl (v+2820*j.s.high)) (startIn.trans far) le_rfl
  have first := ages (v+2820*j.s.high) ⟨le_self_add,startIn⟩ k ok
  change v+2820*j.s.high+((132*(posAge j (pitch j o k) q-
    posAge j (pitch j o k) (v+2820*j.s.high))-154 : ℕ):Time)*j.s.low ≤ q at price
  refine (add_le_add (bA.trans (vfloor.trans le_self_add))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le)).trans (price.trans qt)
  omega

/-- Twice the toll is at least one full lower period of the next level. -/
theorem halfPeriod (s : Level) (f : Gap15.funded s) :
    s.next.low ≤ 2*(((132*(Gap15.growAt s-s.compute)-154 : ℕ):Time)*s.low) := by
  have base := Gacs.Paper.Twenty.early s (d:=0) (by omega)
  have x : s.plan.R*s.next.P ≤ s.plan.K*s.plan.R*s.next.P := by
    rw [mul_assoc];exact Nat.le_mul_of_pos_left _ s.plan.positive
  have size := reach_modulus s
  have half : s.U+13*s.Q ≤ 2*(Gap15.growAt s-s.compute) := by
    unfold Gap15.funded Gap15.shrinkAges Gap15.expandAges at f
    unfold Gap15.growAt Gap15.stopAt Gap15.shrinkAges Gap15.expandAges Level.U Level.stop Level.growing
      Level.process Level.compute
    generalize s.plan.K*s.plan.R*s.next.P = a at *
    generalize s.plan.R*s.next.P = b at *
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (show 26400000000 ≤ b by omega)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le x
    generalize s.Q = Q at *
    simp only [add_mul]
    generalize c*Q = u
    generalize d*Q = v
    omega
  have count : loFactor s.plan.R s.n ≤ 2*(132*(Gap15.growAt s-s.compute)-154) := by
    norm_num [_root_.Gacs.Paper.Twelve.p₁,_root_.Gacs.Paper.Twelve.p₀] at base
    omega
  change (↑(_root_.Gacs.Paper.Eleven.lower s.plan.R (s.n+1)):Time) ≤
    2*(_*(↑(_root_.Gacs.Paper.Eleven.lower s.plan.R s.n):Time))
  rw [_root_.Gacs.Paper.Eleven.lower,mul_comm (_root_.Gacs.Paper.Eleven.lower s.plan.R s.n),←mul_assoc,Nat.cast_mul]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  exact_mod_cast count

/-- The toll in the unit of the next level. -/
theorem halfToll (init : j.startBirth) (dry : Dry (g:=g) j o t) (owner : LastOwner (g:=g) j o x b t)
    (on : m < j.s.Q) (area : sector j.s o (pitch j o (edge j.s D m)) D)
    (here : belonging j.A o (pitch j o (edge j.s D m)) t)
    (old : Gap15.growAt j.s ≤ posAge j (pitch j o (edge j.s D m)) t) :
    2*b+j.s.next.low ≤ 2*t := by
  have h := toll init dry owner on area here old
  have k := halfPeriod j.s (Sprout.funds j)
  rify at h k ⊢
  linarith

#print axioms halfToll

end Seen
end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
