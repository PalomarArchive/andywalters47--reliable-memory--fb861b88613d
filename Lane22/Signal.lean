module

public import Gacs.Paper.Frontier.Upper
public import Gacs.Paper.Uniform.Writer
public import Gacs.Paper.Control.FirstRead

@[expose] public section

namespace Gacs.Paper.Control
open Twelve Thirteen Fourteen
open Ten (Input)
open scoped Classical Control
noncomputable section
set_option maxRecDepth 2700
set_option maxHeartbeats 1200000
variable {s : Level} {i : Input (S s)} {d : D s}

private theorem receiver (j : Bool) (k : Kind) (live : k.live) :
    (receive i j k (germStart i)).kind ≠ Kind.latent := by
  unfold receive
  split
  · split
    · dsimp only; split
      · exact live.2
      exact (by decide : Kind.germ ≠ Kind.latent)
    exact (by decide : Kind.germ ≠ Kind.latent)
  exact (by decide : Kind.vac ≠ Kind.latent)

private theorem yielded (j : Bool) {e : Edit s} (h : e.kind = Kind.latent → e.death.dying = true)
    (a : (growYield i j e).kind = Kind.latent) : (growYield i j e).death.dying = true := by
  unfold growYield at a ⊢
  split
  · rename_i claim
    rw [ite_eq_left claim] at a
    split
    · rename_i near
      rw [ite_eq_left near] at a
      split
      · rename_i paid
        rw [ite_eq_left paid] at a
        exact h a
      · exact claim.1
    · rename_i far
      rw [ite_eq_right far] at a
      exact Kind.noConfusion (show Kind.vac = Kind.latent from a)
  · rename_i free
    rw [ite_eq_right free] at a
    exact h a

private theorem sleeping (latent : i.center.2.kind = Kind.latent)
    (nonvac : i.center.2.kind ≠ .vac) (h : (change i).kind = Kind.latent) :
    (change i).death.dying = true := by
  rw [change,ite_eq_right nonvac,ite_eq_left latent,dormant] at h ⊢
  have same (a : (prefer i).kind = Kind.latent) :
      (prefer i).death.dying = true := by
    unfold prefer at a ⊢
    split
    · rename_i q
      rw [dite_eq_left q,takeMember] at a
      rw [takeMember]
      split
      · rename_i free; rw [ite_eq_left free] at a; exact Kind.noConfusion (show Kind.germ = Kind.latent from a)
      rename_i paid
      rw [ite_eq_right paid] at a
      split
      · rename_i adj; rw [ite_eq_left adj] at a
        split
        · rename_i one; rw [ite_eq_left one] at a; exact Kind.noConfusion (show Kind.member = Kind.latent from a)
        exact Bool.eq_true_of_not_eq_false paid
      rename_i far;rw [ite_eq_right far] at a;exact Kind.noConfusion (show Kind.vac = Kind.latent from a)
    rename_i no
    rw [dite_eq_right no] at a
    split
    · rename_i q
      rw [dite_eq_left q,takeMember] at a
      rw [takeMember]
      split
      · rename_i free; rw [ite_eq_left free] at a; exact Kind.noConfusion (show Kind.germ = Kind.latent from a)
      rename_i paid
      rw [ite_eq_right paid] at a
      split
      · rename_i adj; rw [ite_eq_left adj] at a
        split
        · rename_i one; rw [ite_eq_left one] at a; exact Kind.noConfusion (show Kind.member = Kind.latent from a)
        exact Bool.eq_true_of_not_eq_false paid
      rename_i far;rw [ite_eq_right far] at a;exact Kind.noConfusion (show Kind.vac = Kind.latent from a)
    rename_i no'
    rw [dite_eq_right no'] at a
    refine yielded false (yielded true ?_) a
    intro a
    unfold plainOther at a ⊢
    split_ifs at a ⊢
    all_goals first
      | exact (receiver _ _ (by decide) a).elim
      | exact Kind.noConfusion (show Kind.germ = Kind.latent from a)
      | rename_i z;exact z.1
  split_ifs at h ⊢
  all_goals first
    | exact Kind.noConfusion (show Kind.germ = Kind.latent from h)
    | exact same h
    | exact Bool.eq_true_of_not_eq_false (by assumption)

private theorem planted (live : i.center.2.kind.live) (h : (change i).kind = Kind.latent) :
    (change i).death.dying = true := by
  rw [change,ite_eq_right live.1,ite_eq_right live.2,living] at h ⊢
  cases k : timerOut i with
  | none =>
    change i.center.2.death.dying = true
    apply Bool.eq_true_of_not_eq_false
    intro free
    unfold timerOut at k
    rw [(Fourteen.announce _ free).2] at k
    split at k <;> contradiction
  | some z =>
    rw [k] at h
    dsimp only at h ⊢
    by_cases e : ending i
    · rw [ite_eq_left e,finish] at h ⊢
      split
      · rfl
      rename_i alive
      rw [ite_eq_right alive] at h
      exact Kind.noConfusion (show Kind.member = Kind.latent from h)
    rw [ite_eq_right e] at h
    exact (live.2 h).elim

def retainVote (d : D s) : Bool :=
  d.death.dying || d.kind.strength.testBit 1 || d.kind.strength.testBit 2

private theorem upperBits (k : Kind) (live : k.live) (b : Bool) :
    (b || k.strength.testBit 1 || k.strength.testBit 2) = true := by
  cases k <;> first
    | exact (live.1 rfl).elim
    | exact (live.2 rfl).elim
    | cases b <;> decide
    | rename_i j;cases j <;> cases b <;> decide

theorem retain_iff (a : Follows i d) :
    retainVote d = true ↔ i.center.2.kind ≠ .vac ∧ d.kind ≠ .vac := by
  by_cases gone : d.kind = .vac
  · have off := a.kind.symm.trans gone
    obtain ⟨x,rfl⟩ := a.writes
    rw [update,commit,ite_eq_left off,put,ite_eq_left (show (blankData s).kind = .vac from rfl)]
    exact iff_of_false (by rw [retainVote,show (blankData s).kind = Kind.vac from rfl,show (blankData s).death.dying = false from rfl];decide) (fun p => p.2 rfl)
  by_cases fromVac : i.center.2.kind = .vac
  · have fr := a.canonical fromVac gone
    rw [retainVote,fr.1,fr.2.1]
    exact iff_of_false (by decide) (fun p => p.1 fromVac)
  refine iff_of_true ?_ ⟨fromVac,gone⟩
  by_cases latent : d.kind = Kind.latent
  · have mark : (change i).death.dying = true := by
      by_cases old : i.center.2.kind = Kind.latent
      · exact sleeping old fromVac (a.kind.symm.trans latent)
      exact planted ⟨fromVac,old⟩ (a.kind.symm.trans latent)
    obtain ⟨x,rfl⟩ := a.on gone
    rw [retainVote,put_death]
    simp only [show (assembled i (change i)).death.dying = true from mark,Bool.true_or]
  exact upperBits _ ⟨gone,latent⟩ _

open Frontier
theorem actual_lane (s : Level) (z : Upper.Sizes) (p : Nine.Rules) (f : Nine.Params)
    (x : Ten.Input (Upper.Raw s z)) :
    retainVote (Upper.rule z p f x).1 = true ↔
      x.center.2.1.kind ≠ .vac ∧ (Upper.rule z p f x).1.kind ≠ .vac := by
  rw [Upper.rule_head]
  exact retain_iff (with_result _ _)
end
end Gacs.Paper.Control

namespace Gacs.Paper.Uniform.Template.Writer
open Twelve Frontier
open scoped Classical
noncomputable section

/-- On every sample, including one with a malformed tape, the three
vote lanes together observe the complement of the writer reset. -/
theorem retain_updated (w : Writer) (x : Sample) :
    Control.retainVote (w.updated x) = true ↔
      x.data.center.2.1.kind ≠ .vac ∧ (w.updated x).kind ≠ .vac :=
  Control.retain_iff (Control.with_result x.old (w.vote x.blur))

theorem retire_updated (w : Writer) (x : Sample) :
    (!Control.retainVote (w.updated x)) =
      decide (x.data.center.2.1.kind = .vac ∨ (w.updated x).kind = .vac) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Bool.not_eq_true']
  simpa only [Bool.not_eq_true,ne_eq,not_and_or,not_not] using not_congr (w.retain_updated x)
end
end Gacs.Paper.Uniform.Template.Writer
