module

public import Gacs.Paper.Amplifier.Orbit
public import Gacs.Paper.Uniform.LiveProduct
public import Gacs.Paper.S15.Running

/-! Consumer F, §§19.1, 19.5. Utility and
each packet can have different symbol
sizes. Parallel copies of the same RS code count the
union of affected physical symbol positions. The four-pair acceptance test is
separate from correction of the four
symbol errors due to a damaged group
and its transported copy on p.196. -/

@[expose] public section

namespace Gacs.Paper.Nineteen

open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Strong (Word)
set_option synthInstance.maxSize 1024

structure Packet (s : Level) (S : Type) where
  length : ℕ
  degree : ℕ
  t : ℕ
  protects : 4 ≤ t
  room : length + 2*t + 1 ≤ 2 ^ RS.width degree
  lanes : ℕ
  occupied : 0 < lanes
  place : RS.Stripes.Place length t lanes
  read : Block S s.Q → Block (RS.Stripes.Row lanes degree) (length+2*t)

variable {s : Level} {S : Type} (p : Packet s S)

abbrev Packet.Symbol := RS.Stripes.Row p.lanes p.degree
abbrev Packet.Data := Block p.Symbol p.length
def Packet.code := RS.Stripes.code p.degree p.place p.room

def unpack (v : Block S s.Q) := p.code.decode (p.read v)

def acceptable (v : Block S s.Q) :=
  burst 2 4 (p.read v) (p.code.encode (unpack p v))

def close (v : Block S s.Q) (z : p.Data) :=
  burst 2 2 (p.read v) (p.code.encode z)

/-- A damaged group and a transported copy
are corrected, and the packet passes
the actual acceptance test. -/
theorem unpack_close {v : Block S s.Q} {z : p.Data} (h : close p v z) :
    unpack p v = z ∧ acceptable p v := by
  have b := burst_apart h
  have d : unpack p v = z := RS.Stripes.protects p.degree p.place p.room z (p.read v)
    (show apart p.t _ _ from le_trans b p.protects)
  refine ⟨d,?_⟩
  rw [acceptable,d]
  obtain ⟨l,g⟩ := h
  let c (i : Fin 4) : Fin 2 := ⟨i.val%2,by omega⟩
  refine ⟨l ∘ c,fun j k => ?_⟩
  obtain ⟨i,r⟩ := g j k
  let a : Fin 4 := ⟨i.val,by omega⟩
  have f : c a = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact ⟨a,by simpa only [Function.comp_apply,f] using r⟩

structure Tracks (s : Level) (S : Type) (A : Layer) where
  util : Packet s S
  pay : Fin s.next.P → Packet s S
  pack : util.Data → (∀ i, (pay i).Data) → A.S
  clean : ∀ x v, pack x v ∉ A.L.bad
  vacancy : A.L.vacancy.vac ∉ A.L.bad
  fault : A.S
  damaged : fault ∈ A.L.bad
  /-- The color of the cells which carry a word. -/
  hue : Block S s.Q → Bool
  /-- The same letter in another color. A vacancy has no color. -/
  paint : Bool → A.S → A.S
  painted_present : ∀ c z, A.L.present (paint c z) ↔ A.L.present z
  painted_clean : ∀ c {z}, z ∉ A.L.bad → paint c z ∉ A.L.bad
  painted_vacancy : ∀ c, paint c A.L.vacancy.vac = A.L.vacancy.vac
  painted_rand : ∀ c z, A.L.rand (paint c z) = A.L.rand z

variable {A : Layer} (r : Tracks s S A)

def accepted (v : Block S s.Q) :=
  acceptable r.util v ∧ ∀ i, acceptable (r.pay i) v

/-- The word itself. -/
def letter (v : Block S s.Q) :=
  if accepted r v then r.pack (unpack r.util v) (fun i => unpack (r.pay i) v)
  else A.L.vacancy.vac

/-- A failed error check can return
vacancy but cannot manufacture the
reserved upper damage marker. -/
theorem letter_clean (v : Block S s.Q) : letter r v ∉ A.L.bad := by
  rw [letter]
  split
  · exact r.clean _ _
  · exact r.vacancy

/-- The word in the color of the cells which carry it. -/
def content (v : Block S s.Q) := r.paint (r.hue v) (letter r v)

theorem content_clean (v : Block S s.Q) : content r v ∉ A.L.bad := r.painted_clean _ (letter_clean r v)

theorem content_present {v : Block S s.Q} : A.L.present (content r v) ↔ A.L.present (letter r v) := r.painted_present _ _

theorem letter_vacant {v : Block S s.Q} (b : ¬accepted r v) : letter r v = A.L.vacancy.vac := ite_eq_right b

theorem content_vacant {v : Block S s.Q} (b : ¬accepted r v) : content r v = A.L.vacancy.vac := by
  rw [content,letter_vacant r b,r.painted_vacancy]

/-- The utility and all actual track
packets reconstruct a single represented
state from their individually damaged
codewords. There is no independence
requirement between their errors. -/
theorem letter_close {v : Block S s.Q} {a : r.util.Data}
    {g : ∀ i, (r.pay i).Data} (h : close r.util v a) (e : ∀ i, close (r.pay i) v (g i)) :
    letter r v = r.pack a g := by
  have p := unpack_close _ h
  have k := fun i => unpack_close _ (e i)
  have b : accepted r v := ⟨p.2,fun i => (k i).2⟩
  rw [letter,ite_eq_left b,p.1,funext (fun i => (k i).1)]

theorem content_close {v : Block S s.Q} {a : r.util.Data}
    {g : ∀ i, (r.pay i).Data} (h : close r.util v a) (e : ∀ i, close (r.pay i) v (g i)) :
    content r v = r.paint (r.hue v) (r.pack a g) := by rw [content,letter_close r h e]

end
end Gacs.Paper.Nineteen
