module

public import Shoal23.Roll23
public import Gacs.Paper.S17.Skim
public import Gacs.Paper.S17.NextLeader
public import Gacs.Paper.S17Control

/-! §20.3. A bounded member has to take a real support on the long
side during the preceding Purge interval. A split across the work
period is impossible at these intermediate ages. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Shoal
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Fence Gap15 Seventeen.Locus WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical ENNReal Control
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New} {x y : ℤ}
local notation "H" => j.M.P.upper
local notation "B₀" => (j.M.B:ℤ)
variable {a t b u v w : Time} {l k n : ℕ} {r : Soundings.Row j e}

variable {d : Bool}

theorem depthLimit (thin : Thin r) (held : Held r x t) (late : r.z+68*H ≤ t) (b : Bool) :
    ((j.data x t).depth b).val ≤ delta := by
  by_contra! counted
  have time : r.z+24*H+((21:ℕ):Time)*(2*H) ≤ t := by
    norm_num
    rify at late ⊢;linarith only [late,NNReal.coe_nonneg H]
  have far := width thin (held.backing b 21 le_rfl counted time) held.inside
  rw [add_sub_cancel_left] at far
  cases b <;> simp [sign,abs_mul] at far

theorem samePhase {s : Level} {z y : Cell s}
    (kin : siblings z y d) (age : mid s l k (n-1900) z.age.val)
    (deep : 118000 ≤ n) :
    sameWork z y d ∧ mid s l k (n-2000) y.age.val := by
  unfold mid at age ⊢
  rcases kin.2.2.1 with q|q
  · refine ⟨q,?_⟩
    rcases q.1 with ⟨_,lo,hi⟩|⟨_,lo,hi⟩ <;> omega
  rcases q.2 with ⟨_,zero,_⟩|⟨_,_,top⟩ <;> omega

theorem hop (date : a+20*H = r.z) (thin : Thin r) (wall : Bounded r l k)
    (deep : 118000 ≤ n) (early : r.z+4000*H ≤ u) (eq : u+266*H = t)
    (stop : t ≤ r.z+10000*H) (last : t ≤ r.T) (age : hot r l k n x t)
    (ne : ¬endCell d (atCell j.A ⟨x,t⟩).toHead) :
    ∃ v ∈ Set.Icc u t, hot r l k (n-2000) (Gap15.near j.A x d) v ∧
      index (atCell j.A ⟨Gap15.near j.A x d,v⟩).toHead =
        index (atCell j.A ⟨x,t⟩).toHead + sign d := by
  have pos : 0 < H := Damage.positive j.s
  have lo : r.z+70*H ≤ u := by rify at early pos ⊢;linarith only [early,pos]
  have back (v) (i : u ≤ v) (h : v ≤ t) := suffix date wall (by omega)
    (lo.trans i) stop h last (eq.ge.trans (add_le_add_left i _)) age
  have checks : IntervalChecks j.M j.h x u t := by
    refine ⟨j.ground.tests,j.ground.regular.right,j.ground.regular.finite,
      fun v i h => (j.ground.letters _ (show (atCell j.A ⟨x,v⟩).kind.live by
        rw [(back v i h).1.1.2];trivial)).1,fun v i h => ?_⟩
    have warm := warmUp r
    refine checked age.1 ?_ (h.trans last) (.inr ?_)
    · rify at warm lo i pos ⊢;linarith only [warm,lo,i,pos]
    rify at lo i pos ⊢;linarith only [lo,i,pos]
  obtain ⟨v,i,h,off⟩ := (actualPurge j).interrupt checks eq.le
  obtain ⟨here,addr⟩ := back v i h
  have late : r.z+68*H ≤ v := by rify at lo i pos ⊢;linarith only [lo,i,pos]
  have held := wall x v _ late (h.trans stop) (h.trans last) (by omega) here
  have ix : index (atCell j.A ⟨x,v⟩).toHead = index (atCell j.A ⟨x,t⟩).toHead := by
    change (j.data x v).core.val.addr.val % (j.s.Q:ℤ) = (j.data x t).core.val.addr.val % (j.s.Q:ℤ)
    rw [addr]
  have edge : ¬endCell d (atCell j.A ⟨x,v⟩).toHead := by
    unfold endCell
    rw [ix]
    exact ne
  have member := here.1.2
  have grant : supportsAt (neighborsAt j.A x v) d := by
    by_contra miss
    apply off
    refine ⟨d,⟨show (atCell j.A ⟨x,v⟩).kind.live by rw [member];trivial,miss,?_⟩,
      .inl (depthLimit thin held late (!d))⟩
    change ¬protectedNow (atCell j.A ⟨x,v⟩) d
    simpa [protectedNow,Kind.extension,member] using edge
  obtain ⟨kin,_⟩ := Seventeen.Locus.contact grant
  obtain ⟨work,due⟩ := samePhase kin here.2 deep
  have peer := inside_peer (j.legal_read x v) (j.legal_read (Gap15.near j.A x d) v)
    member edge work kin.2.1
  have step := (Twelve.boundary d _ _ work.2.1).mpr edge
  refine ⟨v,⟨i,h⟩,⟨⟨?_,peer⟩,due⟩,step.trans (congrArg (· + sign d) ix)⟩
  have origin : x-(j.data x v).core.val.addr.val*j.s.B = r.o := here.1.1
  have move : (j.data (Ten.shift x d j.M.B) v).core.val.addr.val =
      (j.data x v).core.val.addr.val+sign d := work.2.1
  change Ten.shift x d j.s.B - (j.data (Ten.shift x d j.M.B) v).core.val.addr.val*j.s.B = r.o
  rw [move,add_mul]
  cases d <;> simp [Ten.shift,sign] <;> omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Shoal
