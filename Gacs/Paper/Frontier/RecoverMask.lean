module

public import Gacs.Paper.Frontier.Circuit
public import Gacs.Paper.Frontier.RecoverFormat

/-! §§10,14,19. A common visible input fixes the whole commanded transition, including old work tracks. Raw setup texts may still differ. This permits comparing an erased latent receipt to an intended vacancy, even with different adjacency bits. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

open Gacs.Paper.Uniform Live
variable {s : Level} {a : Upper.Sizes}

section Ports
variable {S A : Type} {L : Ten.Alphabet S A} {x y : Ten.Input S}

theorem matchPorts (center : x.center = y.center)
    (h : ∀ j, (x.side j = y.side j ∧ x.adjacent j = y.adjacent j) ∨
      (¬Fourteen.seenLetter L (x.side j) ∧ ¬Fourteen.seenLetter L (y.side j))) :
    Fourteen.ports L x = Fourteen.ports L y := by
  rw [Fourteen.ports,Fourteen.ports,Ten.Input.mk.injEq]
  refine ⟨center,funext fun j => ?_,funext fun j => ?_⟩
  · rcases h j with ⟨e,_⟩|⟨l,r⟩
    · rw [e]
    rw [ite_eq_right l,ite_eq_right r]
  rcases h j with ⟨e,b⟩|⟨l,r⟩
  · rw [center,e,b]
  rw [ite_eq_right (fun k => l k.2),ite_eq_right (fun k => r k.2)]

end Ports

variable {P : Nine.Rules} {F : Nine.Params}
    {x y : Ten.Input (Upper.Raw s a)}

theorem sameWork (m : Upper.invisible s a P F)
    (l : Ten.clean (Upper.alphabet s.next (Upper.aux s a)) x)
    (r : Ten.clean (Upper.alphabet s.next (Upper.aux s a)) y)
    (e : Upper.sensed s a x = Upper.sensed s a y) :
    Upper.command s a P F x = Upper.command s a P F y ∧
    Upper.send s a P F x = Upper.send s a P F y ∧
    Upper.tr s a P F x = Upper.tr s a P F y := by
  have h := (m x l).symm.trans ((congrArg (Upper.command s a P F) e).trans (m y r))
  refine ⟨h,?_,congrArg (Upper.write s a P F) e⟩
  rw [Upper.send,Upper.send,h]
  let L := Upper.alphabet s.next (Upper.aux s a)
  let read := Twenty.bulk L (Upper.project s a)
  have row : read x = read y :=
    (Twenty.bulk_ports L (Upper.project s a) x).symm.trans
      ((congrArg read e).trans (Twenty.bulk_ports L (Upper.project s a) y))
  exact congrArg (Twenty.execute ((a.bus s).command (Upper.command s a P F y))) row

theorem erased_hidden (p : Twenty.Packets s a.packet) :
    ¬Fourteen.seenLetter (Upper.alphabet s.next (Upper.aux s a))
      (interpret s a (fun _ => false) p) := by
  rw [erased]
  exact fun h => h.2 rfl

theorem vacancy_hidden (u : Level) (k : ℕ) :
    ¬Fourteen.seenLetter (Upper.alphabet u k) (Upper.vacancy u k) :=
  fun h => h.1 rfl

end
end Gacs.Paper.Frontier.Ribbon

