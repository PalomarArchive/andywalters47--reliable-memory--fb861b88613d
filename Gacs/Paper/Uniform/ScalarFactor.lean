module

public import Gacs.Paper.Frontier.LetterRead

/-! §§19.3, 19.8 → 20. The scalar projection changes only packet width. It keeps the control, utility, Rand, both adjacency bits, packet and mailbox counts, and order width. No assumption on valid input bits. -/

@[expose] public section

namespace Gacs.Paper.Uniform.WidthZero
open Twelve Frontier Twenty
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
variable {s : Level} {a : Upper.Sizes}


def thin (a : Upper.Sizes) : Upper.Sizes := ⟨a.utility,0⟩

/-- No bits in a packet. The indices and the number of packets remain those of s. -/
def empty (s : Level) : Packets s 0 := fun _ j => Fin.elim0 j

theorem unique (x : Packets s 0) : x = empty s := by
  funext i j
  exact Fin.elim0 j

def keep (s : Level) (a : Upper.Sizes) (x : Word (Upper.aux s a)) :
    Word (Upper.aux s (thin a)) :=
  ((thin a).bus s).join ((a.bus s).utilityOfAux x) (empty s)

theorem leftPart (b : Bus s) (u : Word b.utility) (x : Packets s b.packet) :
    b.utilityOfAux (b.join u x) = u := by
  funext i
  rw [Bus.utilityOfAux,Bus.join,Fin.append_left]

theorem keep_utility (x : Word (Upper.aux s a)) :
    ((thin a).bus s).utilityOfAux (keep s a x) = (a.bus s).utilityOfAux x := by
  exact leftPart ((thin a).bus s) _ _

theorem keep_join (u : Word a.utility) (x : Packets s a.packet) :
    keep s a ((a.bus s).join u x) = ((thin a).bus s).join u (empty s) := by
  have e : (a.bus s).utilityOfAux ((a.bus s).join u x) = u := by
    exact leftPart (a.bus s) _ _
  rw [keep,e]

theorem keep_zero (s : Level) (a : Upper.Sizes) :
    keep s a (fun _ => false) = fun _ => false := by
  funext i
  exact congrFun (keep_utility (s:=s) (a:=a) (fun _ => false)) i

def output (s : Level) (a : Upper.Sizes) (v : Upper.Output s a) : Upper.Output s (thin a) :=
  (v.1,keep s a v.2)

def letter (s : Level) (a : Upper.Sizes) (v : Upper.Raw s a) : Upper.Raw s (thin a) :=
  (v.1,output s a v.2)

theorem vac (s : Level) (a : Upper.Sizes) :
    letter s a (Upper.vacancy s.next (Upper.aux s a)) =
      Upper.vacancy s.next (Upper.aux s (thin a)) :=
  Prod.ext rfl (Prod.ext rfl (keep_zero s a))

theorem clean (v : Upper.Raw s a) (e : v ∉ (Upper.alphabet s.next (Upper.aux s a)).bad) :
    letter s a v ∉ (Upper.alphabet s.next (Upper.aux s (thin a))).bad := by
  intro b
  have eq : Upper.dye false v = Upper.vacancy s.next (Upper.aux s a) := by_contradiction (fun n => e ⟨b.1,n⟩)
  exact b.2 ((congrArg (letter s a) eq).trans (vac s a))

def input (s : Level) (a : Upper.Sizes) (i : Ten.Input (Upper.Raw s a)) :
    Ten.Input (Upper.Raw s (thin a)) :=
  ⟨letter s a i.center,fun j => letter s a (i.side j),i.adjacent⟩

theorem masked (i : Ten.Input (Upper.Raw s a)) :
    input s a (Fourteen.ports (Upper.alphabet s.next (Upper.aux s a)) i) =
    Fourteen.ports (Upper.alphabet s.next (Upper.aux s (thin a))) (input s a i) := by
  unfold Fourteen.ports
  change Ten.Input.mk (letter s a i.center)
    (fun j => letter s a (if Fourteen.seenLetter (Upper.alphabet s.next (Upper.aux s a))
      (i.side j) then i.side j else Upper.vacancy _ _)) _ = _
  congr 1
  funext j
  rw [apply_ite (letter s a),vac]
  rfl


end
end Gacs.Paper.Uniform.WidthZero

