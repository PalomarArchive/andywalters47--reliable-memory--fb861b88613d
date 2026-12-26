module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandExit

/-! §20.4. On a voted retirement, the assigned run computes the precise blank word and no terminal reading survives. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Cycle
variable (goal : Goal) {j : Stage (Assembly.receiver.design goal) goal.val} (e : j.Task)
   (b : Stretch j e.x lo hi pivot) {arg : Ten.Input j.U.S}

theorem vacant_tr (l : Level) (a : Upper.Sizes) (P : Nine.Rules) (F : Nine.Params)
    (x : Ten.Input (Upper.Raw l a)) (h : (Upper.rule a P F x).1.kind = .vac) :
    (false,Upper.rule a P F x) = Upper.vacancy l.next (Upper.aux l a) := by
  simp only [Upper.rule,Upper.tr,Upper.write,Control.put_kind] at h ⊢
  rw [Control.put,ite_eq_left h,ite_eq_left h]
  rw [Control.update,Control.commit_kind] at h
  rw [Control.update,Control.commit,ite_eq_left h]
  rfl

variable (init : j.startBirth) (date : e.u ∈ Set.Icc lo hi)
  (data : Two j e.x lo hi arg) (clean : j.proper arg)
  (gone : (j.U.Tr arg).1.kind = .vac)
  (last : hi ≤ e.v) (paid : lo + (lead j.s:Time)*j.s.high ≤ hi)
  (dry : j.rimClear e.x lo e.v)
include b init date data clean gone last paid dry

theorem vacated :
    ∃ out : j.Output, out.input = arg ∧ out.output = j.U.L.vacancy.vac ∧
      Five Assembly.receiver goal e out := by
  let a := Ribbon.receiver305 goal
  have hit := Loading.Post.firstCut a j e (Assembly.receiver.room goal) init
  have bye : Doom.agreed j e.x hi :=
    fun _ on => (gate goal e b data clean on).trans (decide_eq_true (.inr gone))
  have hall := expiry j e b (Assembly.receiver.room goal) init date.2 last paid dry bye
  have zero : (false,j.U.Tr arg) = j.U.L.vacancy.vac :=
    vacant_tr _ _ _ _ arg gone
  have choice : ∃ r : Fin 3, Feeds j e.x lo hi r arg := by
    rcases data.1 0 1 (by decide) with h|h
    · exact ⟨0,h⟩
    exact ⟨1,h⟩
  obtain ⟨r,feed⟩ := choice
  let q := b.period r
  have dates := Loading.Post.enclosed a j e q hit date.2 last
  obtain ⟨boot,steps,time,action⟩ := work305 goal q e arg false dates feed clean
  exact ⟨⟨arg,(false,j.U.Tr arg),q.dates,q.stop⟩,rfl,zero,
    ⟨⟨arg,clean.1,rfl,boot⟩,steps,time,action,.inl ⟨zero,.inl hall⟩⟩⟩

theorem depart (home : arg.center = fromRow j.r j.h e.x e.u)
    (common : neighborhoodAt goal e arg) :
    ∃ out, Run Assembly.receiver goal e out ∧ out.input = arg ∧ out.output = j.U.L.vacancy.vac := by
  obtain ⟨out,same,none,proof⟩ := vacated goal e b init date data clean gone last paid dry
  subst arg
  exact ⟨out,composed Assembly.receiver goal e out init home clean.1 proof common,rfl,none⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
