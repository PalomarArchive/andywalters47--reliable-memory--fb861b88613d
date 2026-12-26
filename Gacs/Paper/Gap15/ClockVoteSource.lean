module

public import Gacs.Paper.Gap15.ClockVoteBank

/-! G · §16.4 → §§19–20. A direct crossing uses the exact panel before the effective write. A later change has a physical donor. Both are kept distinct for interrupted histories. -/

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

namespace Ballot
variable {j} {i : ℕ} {d : Bool}

open Uniform.Live

structure Source (j : Stage p e) (panel : Panel j) (x : ℤ)
    (l m u v : Time) (d : Bool) : Prop where
  first : Election j panel x l m d
  order : m ≤ u
  second : Choice j x u v d

def decided (j : Stage p e) (panel : Panel j) (x : ℤ) (a b : Time) (d : Bool) :=
  ∃ l m u v, a < l ∧ v ≤ b ∧ Source j panel x l m u v d

variable {panel : Panel j}

theorem votes (law : readsFrom j panel) (r : MemberRun j.A x a b)
    (safe : ∀ t ∈ Set.Icc a b, ageAt j x t < j.s.U-1)
    (low : ageAt j x a+1 < j.s.process)
    (cut : selected j x a b d) : decided j panel x a b d := by
  obtain ⟨u,v,start,stop,choice⟩ := cut
  have ub := choice.call.before.le.trans stop
  have pass : MemberRun j.A x a u := ⟨j.ground,start.le,
    fun w h => r.live w ⟨h.1,h.2.trans ub⟩,fun w h => r.tests w ⟨h.1,h.2.trans ub⟩⟩
  have late : j.s.process < ageAt j x u+1 := choice.phase ▸ Nat.lt_succ_self _
  obtain ⟨l,m,lo,hi,called,phase,rise,feed,out⟩ := source pass
    (fun t h => safe _ ⟨h.1,h.2.trans ub⟩) 1
    (fun q => (j.cell q).2.result.doomed) (fun t => elect (panel (j.h x t)))
    (fun g _ on h => ballot_call law pass g on h) low late
  exact ⟨l,m,u,v,lo,stop,⟨called,phase,Nat.succ.inj rise,feed.trans choice.input,out.trans choice.input⟩,hi,choice⟩

def recorded (j : Stage p e) (panel : Panel j) (x : ℤ) (a b : Time) (d : Bool) :=
  decided j panel x a b d ∨ copied j x a b d

theorem record (law : readsFrom j panel) (r : MemberRun j.A x a b)
    (safe : ∀ t ∈ Set.Icc a b, ageAt j x t < j.s.U-1)
    (early : ∀ t ∈ Set.Ico a b, ageAt j x t+2 < j.s.U)
    (low : ageAt j x a+1 < j.s.process) (high : j.s.process < ageAt j x b) :
    recorded j panel x a b (bit j x b) := by
  rcases traverse r safe early (Nat.lt_trans (Nat.lt_succ_self _) low) high with pick|copy
  · exact Or.inl (votes law r safe low pick)
  exact Or.inr copy

theorem recorded.widen (h : recorded j panel x a b d) (early : t ≤ a) :
    recorded j panel x t b d := by
  rcases h with ⟨l,m,u,v,lo,hi,read⟩|⟨u,v,lo,hi,copy⟩
  · exact Or.inl ⟨l,m,u,v,early.trans_lt lo,hi,read⟩
  exact Or.inr ⟨u,v,early.trans_lt lo,hi,copy⟩

end Ballot
end Stage

end
end Gacs.Paper.Frontier
