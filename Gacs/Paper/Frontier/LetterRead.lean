module

public import Gacs.Paper.Frontier.BirthShape
public import Gacs.Paper.Frontier.Channel
public import Gacs.Paper.Uniform.LivePortWord

/-! §§19.3, 19.5 → §§20–21. Recover physical upper letters from the
systematic control, utility, payload, mailbox and Rand fields. The
color and Rand laws hold even on invalid bit strings. An invalid
control has a fixed latent fallback. Only a vacancy with Rand false
can denote the unique clean vacancy. This is a mathematical reader,
separate from the uniform processor. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Strong (Word)
open scoped Classical
noncomputable section
set_option maxRecDepth 2200
namespace LetterRead
variable {s : Level} {a : Upper.Sizes}

abbrev HeadWord (s : Level) (a : Upper.Sizes) := Word (Binary.width s.next+a.utility+1)
variable (s a)

def draw (t : HeadWord s a) := t (Fin.natAdd (Binary.width s.next+a.utility) 0)
def ctl (t : HeadWord s a) : Word (Binary.width s.next) :=
  fun i => t (Fin.castAdd 1 (Fin.castAdd a.utility i))
def util (t : HeadWord s a) : Word a.utility :=
  fun i => t (Fin.castAdd 1 (Fin.natAdd (Binary.width s.next) i))

/-- Malformed headers denote the actual latent birth record with false color.
The homogeneous initial control remains idle. -/
def fallback (q : Level) : Occupied q :=
  ⟨Control.Natal.print q false,by change Kind.latent ≠ .vac;decide⟩

def fetch (t : HeadWord s a) : Control.D s.next :=
  if h : ∃ c, Binary.code c = ctl s a t then h.choose else (fallback s.next).val


section Choice
variable {l : Level} {k : ℕ}

def read (z : Control.D l) (b : Bool) : Option (Bool × Occupied l) :=
  if h : z.kind = .vac then
    if b then some (true,fallback l) else none
  else some (b,⟨z,h⟩)

def tint (q : Option (Bool × Occupied l)) :=
  match q with
  | none => (Control.blankData l).core.val.color
  | some (_,z) => z.val.core.val.color

def write (q : Option (Bool × Occupied l)) (x : Word k) : Option (Bool × Pad l k) :=
  q.map fun r => (r.1,r.2,x)

def unpacked (q : Option (Bool × Pad l k)) : Upper.Letter l k :=
  match q with
  | none => Upper.vacancy _ _
  | some (b,z,v) => (b,z.val,v)

theorem raw_hue (q : Option (Bool × Occupied l)) (x : Word k) :
    (unpacked (write q x)).2.1.core.val.color = tint q := by
  cases q <;> rfl

theorem raw_coin (z : Control.D l) (b : Bool) (x : Word k) :
    (unpacked (write (read z b) x)).1 = b := by
  by_cases g : z.kind = .vac
  · rw [read,dite_eq_left g]
    cases b <;> rfl
  rw [read,dite_eq_right g]
  rfl

theorem raw_clean (z : Upper.Letter l k) (h : z.2.1.kind = .vac → z = Upper.vacancy l k) :
    unpacked (write (read z.2.1 z.1) z.2.2) = z := by
  by_cases g : z.2.1.kind = .vac
  · have hz := h g
    rw [read,dite_eq_left g]
    subst z
    rfl
  rw [read,dite_eq_right g]
  rfl

end Choice


def base (t : HeadWord s a) := read (fetch s a t) (draw s a t)
def color (t : HeadWord s a) := tint (base s a t)

def combine (t : HeadWord s a) (x : Packets s a.packet) :
    Option (Bool × Pad s.next (Upper.aux s a)) :=
  write (base s a t) ((a.bus s).join (util s a t) x)

def raw (t : HeadWord s a) (x : Packets s a.packet) : Upper.Raw s a :=
  unpacked (combine s a t x)

theorem hue (t : HeadWord s a) (x : Packets s a.packet) :
    (raw s a t x).2.1.core.val.color = color s a t := by
  rw [raw,combine,color]
  exact raw_hue (l:=s.next) (k:=Upper.aux s a) (base s a t) ((a.bus s).join (util s a t) x)

theorem coin (t : HeadWord s a) (x : Packets s a.packet) :
    (raw s a t x).1 = draw s a t := by
  rw [raw,combine,base]
  exact raw_coin (l:=s.next) (k:=Upper.aux s a) (fetch s a t) (draw s a t) ((a.bus s).join (util s a t) x)



variable {s a}
theorem wide (z : Upper.Raw s a) :
    (a.bus s).join (util s a (Live.Desk.narrow z)) (Upper.project s a z.2).2 = z.2.2 := by
  have h : util s a (Live.Desk.narrow z) = (a.bus s).utilityOfAux z.2.2 := by
    funext i
    rw [util,Live.Desk.narrow,Fin.append_left]
    exact Fin.append_right _ _ i
  rw [h,← Bus.utilityOf_proj (a.bus s) (Binary.code z.2.1)]
  exact Bus.join_proj _ _ _

theorem control (z : Upper.Raw s a) : fetch s a (Live.Desk.narrow z) = z.2.1 := by
  have h : ctl s a (Live.Desk.narrow z) = Binary.code z.2.1 := by
    funext i
    rw [ctl,Live.Desk.narrow,Fin.append_left]
    exact Fin.append_left _ _ i
  have e : ∃ c, Binary.code c = ctl s a (Live.Desk.narrow z) := ⟨_,h.symm⟩
  rw [fetch,dite_eq_left e]
  exact Binary.injective s.next (e.choose_spec.trans h)

theorem restored (z : Upper.Raw s a)
    (clean : z.2.1.kind = .vac → z = Upper.vacancy _ _) :
    raw s a (Live.Desk.narrow z) (Upper.project s a z.2).2 = z := by
  have d : draw s a (Live.Desk.narrow z) = z.1 := by
    simp only [draw,Live.Desk.narrow,Fin.append_right]
  unfold raw combine base
  rw [control,d,wide]
  exact raw_clean z clean


end LetterRead
end
end Gacs.Paper.Frontier
