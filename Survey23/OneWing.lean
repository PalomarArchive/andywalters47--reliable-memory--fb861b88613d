module

public import Reach22.Walk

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
open Spine.Passage


namespace OneWing
/-- At the parent of the unlinked growth birth, a dry spent observation anywhere
in one sector should reach any other pitch in that sector without excluding retirement. -/
def Demand (j : MachineStage g) (o : ℤ) (l E : Time) (i k m : ℕ) (D : Bool) :=
    ∀ t, sector j.s o (pitch j o i) D → sector j.s o (pitch j o k) D →
    i ≤ k+m → k ≤ i+m → l+(m:Time)*(5000000000*j.s.high) ≤ t →
    t ≤ E → belonging j.A o (pitch j o i) t →
    ∃ v ∈ Set.Icc l E, belonging j.A o (pitch j o k) v

theorem peer (R : Spent (g:=g) j o a b)
    (atT : t ∈ Set.Icc a b) (act : belonging j.A o x t)
    (edge : ¬endCell D (atCell j.A ⟨x,t⟩).toHead) (hit : j.contact x D t) :
    belonging j.A o (near j.A x D) t := by
  have bond : siblings (atCell j.A ⟨x,t⟩) (atCell j.A ⟨near j.A x D,t⟩) D := hit
  have adj : Twelve.legal (atCell j.A ⟨x,t⟩).toHead := (j.data x t).core.property
  have peer : Twelve.legal (atCell j.A ⟨near j.A x D,t⟩).toHead := (j.data _ _).core.property
  have eq := (same_colony bond).mpr edge
  have pos : near j.A x D = neighborSite j.s x D := offsetPitch j x D
  have aligned : Twelve.colony (near j.A x D) (atCell j.A ⟨near j.A x D,t⟩).toHead = o := by
    refine Eq.trans ?_ (((Twelve.placed _ _ adj).1 act.2).trans act.1)
    have h := (adjacent_colony x _ _ _).mpr eq
    rw [←pos] at h
    exact h.symm
  have good := (crossing_peer act.2 adj peer edge bond).resolve_right (R _ atT _ aligned)
  exact ⟨((Twelve.placed _ _ peer).1 good).symm.trans aligned,good⟩
theorem meet (L : FrontTests j.A x a b) (R : Spent (g:=g) j o a b)
    (aw : a ≤ w) (space : w+3200500*j.s.high ≤ v) (done : v ≤ b)
    (inside : ∀ z ∈ Set.Icc w v, ¬endCell D (atCell j.A ⟨x,z⟩).toHead)
    (left : ∀ z ∈ Set.Icc w v, belonging j.A o x z) :
    ∃ c, w+100*j.s.high ≤ c ∧ c ≤ w+3200500*j.s.high ∧ joining (g:=g) j o x D c := by
  have slack : w+100*j.s.high+3200300*j.s.high ≤ w+3200500*j.s.high := by
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have run : MemberRun j.A x w v :=
    ⟨j.ground,le_self_add.trans space,fun z h => (left z h).2,fun _ h =>
      L.check (.inl rfl) (aw.trans h.1) (h.2.trans done)⟩
  obtain ⟨c,clock,met⟩ := Slow.contact_in (dir:=D)
    (L.narrow aw done) run le_self_add (slack.trans space)
    (fun z h => inside z ⟨le_self_add.trans h.1,h.2.trans (slack.trans space)⟩)
  have wc := le_self_add.trans clock.1
  have cv := clock.2.trans (slack.trans space)
  exact ⟨c,clock.1,clock.2.trans slack,
    peer R ⟨aw.trans wc,cv.trans done⟩ (left c ⟨wc,cv⟩) (inside c ⟨wc,cv⟩) met,met⟩
theorem findPeer (tests : RimTests j.A o x dir a b)
    (L : FrontTests j.A x a b) (R : Spent (g:=g) j o a b)
    (space : a+4000000000*j.s.high ≤ b) (final : belonging j.A o x b)
    (inner : ∀ z ∈ Set.Icc a b, belonging j.A o x z →
       ¬endCell D (atCell j.A ⟨x,z⟩).toHead) :
    ∃ c, a+200000000*j.s.high ≤ c ∧ c ≤ a+4000000000*j.s.high ∧
      joining (g:=g) j o x D c := by
  let l := a+200000000*j.s.high
  let r := l+3500000000*j.s.high
  let e := a+4000000000*j.s.high
  have last : r+3200500*j.s.high ≤ e := by
    unfold r l e
    rw [add_assoc,←add_mul,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have paid := visitFull tests (j.protocol (Sprout.funds j)) j.writes j.clearClock j.orders
    (3200500*j.s.high) final
  have pos := NNReal.coe_pos.mpr (j.M.P.pos.trans_le j.M.P.ordered)
  change 0 < (j.s.high:ℝ) at pos
  have bound : ENNReal.ofReal (3200000000*(j.s.high:ℝ) + 89*((3200500*j.s.high:Time):ℝ)) <
      volume (Set.Ioc (l:ℝ) (r:ℝ)) := by
    unfold r
    rw [Real.volume_Ioc,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,add_sub_cancel_left]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    push_cast
    linarith
  have ext : ¬ Set.Ioc (l:ℝ) (r:ℝ) ⊆ leads (3200500*j.s.high) (misses j.A o x a b) :=
    fun sub => bound.not_ge ((measure_mono sub).trans paid)
  obtain ⟨q,range,ok⟩ := Set.not_subset.mp ext
  have nq := (NNReal.coe_nonneg _).trans range.1.le
  have qv := Real.coe_toNNReal _ nq
  have lq : l < q.toNNReal := NNReal.coe_lt_coe.mp (by rw [qv];exact range.1)
  have qr : q.toNNReal ≤ r := NNReal.coe_le_coe.mp (by rw [qv];exact range.2)
  have right := (add_le_add_left qr (3200500*j.s.high)).trans last
  have seen : ∀ z ∈ Set.Icc q.toNNReal (q.toNNReal+3200500*j.s.high), belonging j.A o x z := by
    intro z h
    by_contra miss
    apply ok
    refine ⟨z,⟨⟨NNReal.coe_lt_coe.mpr ((le_self_add.trans_lt lq).trans_le h.1),
      NNReal.coe_le_coe.mpr (h.2.trans (right.trans space))⟩,by simpa using miss⟩,?_,?_⟩
    · simpa only [qv] using NNReal.coe_le_coe.mpr h.1
    simpa only [NNReal.coe_add,qv] using NNReal.coe_le_coe.mpr h.2
  have early : a ≤ q.toNNReal := le_self_add.trans lq.le
  obtain ⟨c,f,g₁,m⟩ := meet L R early le_rfl (right.trans space)
    (fun t h => inner t ⟨early.trans h.1,h.2.trans (right.trans space)⟩ (seen t h)) seen
  exact ⟨c,lq.le.trans (le_self_add.trans f),g₁.trans right,m⟩


open Cradle.Glass.Reach
variable {E : Time} {k : ℕ}
variable (area : Coverage (g:=g) j o a E) (floor : 4*j.s.high ≤ a)
  (old : Spent (g:=g) j o a E)
include area floor old
theorem step {l : Time} (start : a ≤ l)
    (side : sector j.s o (pitch j o i) D) (on : k < j.s.Q)
    (neighbor : k=i+1 ∨ i=k+1) (fee : l+5000000000*j.s.high ≤ t)
    (stop : t ≤ E) (home : belonging j.A o (pitch j o i) t) :
    ∃ v ∈ Set.Icc l t, belonging j.A o (pitch j o k) v := by
  obtain ⟨u,date⟩ := exists_add_of_le (le_add_self.trans fee)
  rw [add_comm] at date
  have au := le_of_add_le_add_right (fee.trans date.le)
  have ut : u ≤ t := le_self_add.trans date.ge
  have first := start.trans au
  have bound : t ≤ u+11000000000*j.s.high :=
    date.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have room : u+4000000000*j.s.high ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans date.ge
  have site := ((atSide j o D i).mp side).1
  obtain ⟨dir,eq,next⟩ := beside j o neighbor

  have L := sightTests area floor first ut stop i site
  have R : Spent (g:=g) j o u t := fun _ h => old _ ⟨first.trans h.1,h.2.trans stop⟩
  have tests := surveyOfCoverage area floor old site side first ut stop bound
  have inside (r) (_ : r ∈ Set.Icc u t) (here : belonging j.A o (pitch j o i) r) :
      ¬endCell dir (atCell j.A ⟨pitch j o i,r⟩).toHead := by
    unfold endCell
    rw [pitchIndex here]
    change (i:ℤ) ≠ Twelve.endAddr j.s dir
    cases dir <;> simp [Twelve.endAddr,sign] at next ⊢ <;> omega
  obtain ⟨v,lo,hi,mem,_⟩ := findPeer (D:=dir) tests L R room home inside
  rw [eq] at mem
  exact ⟨v,⟨au.trans (le_self_add.trans lo),hi.trans room⟩,mem⟩

/-- From one terminal member to every pitch on its wing.
The terminal date need not be a capture, nor any full row. -/
theorem wing : Demand (g:=g) j o a E i k m D := by
  intro t src dst left right space stop home
  induction m generalizing i t with
  | zero =>
    have same : i=k := by omega
    subst k
    exact ⟨t,⟨le_self_add.trans space,stop⟩,home⟩
  | succ m ih =>
    by_cases eq : i=k
    · subst k
      exact ⟨t,⟨le_self_add.trans space,stop⟩,home⟩
    obtain ⟨h,next,side,lt,gt⟩ := approach src dst left right eq
    have on := ((atSide j o D h).mp side).1
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at space
    obtain ⟨v,date,seen⟩ := step area floor old le_self_add src on next space stop home
    exact ih v side lt gt date.1 (date.2.trans stop) seen


end OneWing
end Spine
end FirstInk
end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
