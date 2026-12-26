module

public import Gacs.Paper.Uniform.Program
public import Gacs.Paper.Frontier.Circuit

/-! I → Upper.emit. Every scalar expression below is a single
piece of literal syntax shared by *all* levels and all old
triples. The nonconstant parameters are field boundaries,
binary shifts given by field widths, and scheduling data.
There is no transition table, argument-dependent parameter,
or callback into the controller. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Frontier Twelve
open Strong (Triple)
open scoped Classical
noncomputable section

/-- A sample can choose any level, any utility and packet sizes
and any triple, including hidden neighbors. -/
structure Sample where
  bottom : Level
  slots : Upper.Sizes
  data : Ten.Input (Upper.Raw bottom slots)

abbrev Sample.s (x : Sample) := x.bottom.next
abbrev Sample.q (x : Sample) := Upper.total x.bottom x.slots
def Sample.triple (x : Sample) : Triple x.q := Upper.triple x.bottom x.slots x.data
def Sample.old (x : Sample) := Upper.select x.data
def Sample.seen (x : Sample) := Control.masked x.old

/-- Right-aligned upper endpoints of the My-rules reader.
The last bit is the reply. The three equal preceding fields
hold the program length, prefix length, and old address. -/
def edge (s : Level) (a : Upper.Sizes) (k : ℕ) :=
  Binary.width s.next + (a.utility - (1 + k * (Binary.address s.next).width))

/-- The non-fixed part of the upper scalar area from §19.
The saturation is inactive once the simulated tape fits.
This is a bit count only, independent of any state or code. -/
def overhead (s : Level) :=
  1 + 5*(Binary.address s).width +
    (217 + 70*Nat.clog 2 s.U + 3*(Bus.mk (s := s) 0 0 0).orderBits)

def upperSlots (s : Level) := min s.Q (overhead s.next)

/-- Index 0 is reserved for the common startup code. Entries
1–4 and 6–8 delimit the raw D, utility, three port bits
and order tag. 5 is the number of payload packets and 22
the number of mail slots. 23–24 locate the upper encoded
record and head boundaries, saturated at colony length.
25–28 are the four endpoints of the My-rules registers. 9–17 are scalar level quantities. 18–21 are the left shifts
of the variable-width numeric formats, written as actual binary
data and charged in the description. 29–30 are the binary
shifts for the packet indices of the two successive levels.
31 gives the non-fixed part of the upper utility width.
32 is the number of command digits, saturated at the colony. -/
def more (s : Level) (a : Upper.Sizes) : Params :=
  let u := s.next
  let t := Binary.width u + a.utility
  let p := t + (a.bus s).portBits
  [Binary.width u,t,t+1,t+2,u.P,p,p+1,p+2,
   u.Q,u.U,u.plan.R,u.compute,u.process,u.growing,u.stop,Gap15.growAt u,Gap15.stopAt u,
   2^(Binary.address u).width,2^(Binary.number u.U).width,
   2^(Binary.number (5*u.Q+1)).width,
   2^(Binary.number (u.U+5*u.plan.R*u.Q)).width,Twenty.mailCount s,
   min u.Q (Binary.width u.next),min u.Q (Binary.head u.next).width,
   Template.edge s a 0,Template.edge s a 1,Template.edge s a 2,Template.edge s a 3,
   2^Bus.payloadBits s,2^Bus.payloadBits u,upperSlots u,
   min u.Q (Bus.mk (s := u) 0 0 0).orderBits].map digits

def settings (s : Level) (a : Upper.Sizes) := params (Upper.total s a) (more s a)
abbrev Sample.F (x : Sample) := settings x.bottom x.slots

/-- The expression and depth certificate are independent of
the sample. The mathematical value f only occurs in the proof. -/
structure Num (depth : ℕ) (f : Sample → ℕ) where
  term : Expr
  small : term.height ≤ depth
  names : ∀ x : Sample, term.uses (fun a => declared x.q x.F a.field) x.F
  correct : ∀ x : Sample, term.read x.F x.triple = f x

namespace Num
variable {d k : ℕ} {f g h : Sample → ℕ}

def lit (n : ℕ) : Num (d+1) (fun _ => n) :=
  ⟨.numeral n,by simp [Expr.height],fun _ => trivial,fun _ => rfl⟩

def named (j : ℕ) (h : ∀ x : Sample, x.F[j]? = some (digits (f x))) :
    Num (d+1) f where
  term := .name j
  small := by simp [Expr.height]
  names x := List.getElem?_eq_some_iff.mp (h x) |>.choose
  correct x := by simp [Expr.read,h x,digits_value]

def field (s : Source) (h : ∀ x : Sample, declared x.q x.F s.field) :
    Num (d+1) (fun x => asNat (source x.triple (operand x.F s))) :=
  ⟨.field s,by simp [Expr.height],h,fun _ => rfl⟩

def widen (a : Num d f) (h : d ≤ k := by decide) : Num k f :=
  ⟨a.term,a.small.trans h,a.names,a.correct⟩

def rename (a : Num d f) (e : ∀ x, f x = g x) : Num d g :=
  ⟨a.term,a.small,a.names,fun x => (a.correct x).trans (e x)⟩

def binary (i : ℕ) (hi : i ≤ 8) (a : Num d f) (b : Num d g) :
    Num (d+1) (fun x => Nine.arithmetic (f x) (g x) i) where
  term := .op i a.term b.term
  small := by rw [Expr.height]; exact max_le (b.small.trans (Nat.le_succ _)) (Nat.succ_le_succ a.small)
  names x := ⟨hi,a.names x,b.names x⟩
  correct x := by rw [Expr.read,a.correct,b.correct]

def add (a : Num d f) (b : Num d g) : Num (d+1) (fun x => f x + g x) :=
  binary 1 (by decide) a b
def sub (a : Num d f) (b : Num d g) : Num (d+1) (fun x => f x - g x) :=
  binary 2 (by decide) a b
def mul (a : Num d f) (b : Num d g) : Num (d+1) (fun x => f x * g x) :=
  binary 3 (by decide) a b
def div (a : Num d f) (b : Num d g) : Num (d+1) (fun x => f x / g x) :=
  binary 4 (by decide) a b
def mod (a : Num d f) (b : Num d g) : Num (d+1) (fun x => f x % g x) :=
  binary 5 (by decide) a b

def test (c : Num d h) (a : Num d f) (b : Num d g) :
    Num (d+2) (fun x => if h x = 0 then g x else f x) where
  term := .choose c.term a.term b.term
  small := by
    have u := c.small; have v := a.small; have w := b.small
    rw [Expr.height]; omega
  names x := ⟨c.names x,a.names x,b.names x⟩
  correct x := by rw [Expr.read,c.correct]; split <;> first | exact a.correct _ | exact b.correct _

end Num

/-- Named values and their actual positions are fixed together. -/
def sizeQ : Num 1 (fun x => x.s.Q) := Num.named 9 (fun _ => rfl)
def sizeU : Num 1 (fun x => x.s.U) := Num.named 10 (fun _ => rfl)
def ratio : Num 1 (fun x => x.s.plan.R) := Num.named 11 (fun _ => rfl)
def compute : Num 1 (fun x => x.s.compute) := Num.named 12 (fun _ => rfl)
def process : Num 1 (fun x => x.s.process) := Num.named 13 (fun _ => rfl)
def growing : Num 1 (fun x => x.s.growing) := Num.named 14 (fun _ => rfl)
def stop : Num 1 (fun x => x.s.stop) := Num.named 15 (fun _ => rfl)
def growAt : Num 1 (fun x => Gap15.growAt x.s) := Num.named 16 (fun _ => rfl)
def stopAt : Num 1 (fun x => Gap15.stopAt x.s) := Num.named 17 (fun _ => rfl)

end
end Gacs.Paper.Uniform.Template
