module

public import Gacs.Paper.Gap15.ClockDoomNext

/-! G · §16.4 → §20.2. Before the threatened centre is lost, all actual bonds and all late ages persist. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}

variable {home : ℤ} {c stop : Time}
namespace Walk
variable (r₀ : Walk j home a b c stop k)
include r₀

theorem extend (date : b < v) (hi : v ≤ stop)
    (held : ∀ w ∈ Set.Ico b v, intact j home w) : intact j home v := by
  have span := r₀.before.trans_lt date
  have seen (w : Time) (h : w ∈ Set.Ico a v) : Nineteen.cohort j.r j.h home w := by
    rcases le_total w b with l|l
    · exact (r₀.start.rows _ ⟨h.1,l⟩).cohort
    exact (held w ⟨l,h.2⟩).1.cohort
  have sur (i : ℕ) (g : i < j.s.Q) := r₀.keep g date hi held
  have run (i : ℕ) (g : i < j.s.Q) : MemberRun j.A (Nineteen.place j.s home i) a v := by
    refine ⟨j.ground,span.le,?_,fun w h => r₀.safe i g w ⟨h.1,h.2.trans hi⟩⟩
    rintro w ⟨l,r⟩
    rcases r.eq_or_lt with rfl|d
    · exact (sur _ g).1
    exact ((seen w ⟨l,d⟩).2 i g).2
  have lives (i : ℕ) (g : i < j.s.Q) : (stateRow j.r j.h home v i).kind.live := by
    have m : (stateRow j.r j.h home v i).kind = .member := (sur i g).1
    rw [m]; trivial
  have bond (i : ℕ) (g : i+1 < j.s.Q) :
      siblings (stateRow j.r j.h home v i) (stateRow j.r j.h home v (i+1)) true := by
    have link := j.glue_at (r:=true) r₀.start.fund (run i (Nat.lt_of_succ_lt g))
      (by rw [(j.pitch_next home i).1]; exact run _ g) (r₀.warm.trans date.le)
      (fun t y => by rw [(j.pitch_next home i).1]; exact (seen _ y).1.1.2 i g)
    rw [(j.pitch_next home i).1] at link
    exact link
  have indexAt (i : ℕ) (g : i < j.s.Q) :
      index (stateRow j.r j.h home v i).toHead = (i:ℤ) :=
    ((run i g).fixed (j.table r₀.start.fund)).trans ((seen _ ⟨le_rfl,span⟩).1.2 i g)
  have row : Nineteen.cohort j.r j.h home v :=
    ⟨⟨⟨lives,bond⟩,indexAt⟩,fun i g => ⟨(j.ground.letters _ (lives i g)).1,(sur _ g).1⟩⟩
  have paid := split_room j.s r₀.room
  refine ⟨FinishSpan.one_band paid row (.inl ?_),fun i g => (sur i g).2⟩
  intro i g
  have late : j.s.U-2*j.s.Q < (stateRow j.r j.h home v i).age.val := (sur i g).2.1
  change ¬(stateRow j.r j.h home v i).age.val < newRange j.s
  unfold newRange at *
  omega

theorem alive (v : Time) (h : v ∈ Set.Icc b stop) :
    intact j home v := by
  let P := fun c : Config ℤ j.L.S =>
    members j.r (fun z _ => c z) home 0 ∧
    ∀ i < j.s.Q, ripe (j.r.state (c (Nineteen.place j.s home i)))
  refine row_induction (g:=j.h) j.gridline P ?_ h
  intro u d old
  rcases d.1.eq_or_lt with rfl|l
  · exact r₀.base
  exact r₀.extend l d.2 old

/-- When the decoder already requires settled members at the end, there is
no deadline to prove and no demand on the far end of a growth arm. -/
theorem no_settlement (date : b ≤ stop) (low : settled j.r j.h home stop) : False := by
  have now := r₀.alive stop ⟨date,le_rfl⟩
  exact old_not_low (j:=j) (o:=home) (a:=stop) (now.2 _ (half_in _)).1
    (low _ le_rfl le_self_add).2

/-- Only an unfinished long wait needs the wide timing theorem. -/
theorem impossible (stopEq : stop = splitEnd j.s b)
    (date : EarlyStrip.margin j (nearEnd j.s a) = b)
    (dry : j.clearBand home a stop) : False := by
  subst stop
  have fs : j.FinishSpan home a b k :=
    ⟨r₀.room,r₀.start.expand (fun y h t l d =>
      dry y h t l (d.trans (add_le_add_left (FinishSpan.end_later _ _) _))),
      date,r₀.high,dry,fun v h => (r₀.alive v h).1.cohort⟩
  obtain ⟨u,v,bu,uv,ve,_,_,i,on,last⟩ := fs.first
  have hi := uv.le.trans (ve.trans (le_self_add.trans (FinishSpan.by_cut j.s b).2))
  exact r₀.early ⟨bu,hi⟩ (fun w g => r₀.alive w ⟨g.1,g.2.trans hi⟩) on last

end Walk
end Doom

end Stage

end
end Gacs.Paper.Frontier
