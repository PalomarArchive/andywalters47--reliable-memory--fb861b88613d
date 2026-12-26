module

public import Gacs.Paper.Frontier.Trail
public import Gacs.Paper.Frontier.Handover
public import Gacs.Paper.Frontier.Epoch
public import Gacs.Paper.Frontier.Receipt

/-! Open-leaf indices and raw data for the one global Frontier. Raw results have no proof fields. The antecedents are exactly the ones the verified consumers supply. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
abbrev Goal := {d : ℝ // 1 < d}

namespace Design
variable (p : Design) (n : ℕ)

/-- Tape allocation and tape cost. All packing, masks, commands and positions of
bulk data are fixed independently of the proof of execution. -/
structure Allocation where
  space : ℕ
  pos : ℕ
  time : ℕ

def frame (a : Allocation)
    (width : a.space+1 ≤ (p.lev n).Q) (budget : 3*a.time ≤ (p.lev n).compute) :
    Frame (p.lev n) (p.floor (n+1)) :=
  let l := p.lev n
  let z := p.slots n
  ⟨Upper.total l z,z.packet,p.args n,Upper.load l z,Upper.tone,Upper.project l z,Upper.separate l z,
    (z.bus l).command,a.space,a.pos,a.time,width,budget⟩

def slot (writes : ∀ b t, (p.wire n).random ((p.wire n).store b t) = b)
    (field : ∀ t v, (p.floor (n+1)).L.rand ((p.reader n).tracks.pack t v) =
       (p.wire n).random t) : RandSlot (p.reader n) :=
  ⟨(p.wire n).random,(p.wire n).store,writes,field⟩

/-- A present letter is displayed in the color of its paint. -/
theorem tint : Ink (p.reader n) := by
  refine ⟨p.color n,fun c z on => ?_⟩
  have h : ¬z.2.1.kind = .vac := on
  refine (p.color (n+1) _).trans ?_
  change (p.cell (n+1) (Upper.stain c z)).2.core.val.color = c
  rw [Upper.stain_live h]
  rfl

def assemble (frames : ∀ n, Frame (p.lev n) (p.floor (n+1)))
    (rand : ∀ n, RandSlot (p.reader n)) (ink : ∀ n, Ink (p.reader n)) :
    Hardware p.qread where
  program := p.program
  frame := frames
  flags := p.flags
  rand := rand
  ink := ink
  germ := p.germ
  coherent _ _ := rfl
  uniqueVac i := (p.wire i).standard

end Design

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- Antecedents below are supplied by the upper consumers.
No endpoint or history output is assumed in a query. -/
structure Closed where
  x : ℤ
  y : ℤ
  a : Time
  u : Time
  v : Time
  watched : Twenty.watch j.r j.h x y a u v
  first : switch (decoded j.r j.h) y u
  next : Seven.nextSwitch (decoded j.r j.h) y u v
  same : y = x
  event : Twenty.paired j.r j.h x a u v

/-- The paired query is automatically inside the original
space and time window. This retains the direct physical
observations used by the occupied trace. -/
def Closed.fromPair (x : ℤ) (a u v : Time) (g : Twenty.guarded j.r j.h x a false)
    (k : Twenty.paired j.r j.h x a u v) : j.Closed := by
  have pos := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1
  obtain ⟨lo,w⟩ := Twenty.first j.r j.h k
  have uv := k.2.2.1.1
  have high : v ≤ a+3*j.s.next.high := k.2.2.2.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have gap : a < u+2*j.s.next.high := lo.trans_lt (lt_add_of_pos_right _ (by positivity))
  exact ⟨x,x,a,u,v,⟨g,Ten.self_body _ _,⟨gap,uv.le.trans high⟩,
    ⟨gap.trans_le (add_le_add_left uv.le _),high⟩,k.2.1⟩,w,k.2.2.1,rfl,k⟩

/-- The first switch has an upper period of earlier clearance. -/
theorem Closed.recent {j : Stage p d} (e : j.Closed) : e.a < e.u + j.s.next.high :=
  (Twenty.first j.r j.h e.event).1.trans_lt (lt_add_of_pos_right _
    ((limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1))

structure Pending where
  x : ℤ
  y : ℤ
  a : Time
  u : Time
  v : Time
  watched : Twenty.wideWatch j.r j.h x y a u v
  order : u ≤ v
  holds : ∀ t, u ≤ t → t ≤ v → decoded j.r j.h y t = decoded j.r j.h y u

structure Task where
  x : ℤ
  a : Time
  u : Time
  v : Time
  openAt : Twenty.guarded j.r j.h x a false
  event : Twenty.paired j.r j.h x a u v
  before : prior j.r j.h x u

/-- An upper birth under a wide guard, with the word that was read. -/
structure Born where
  x : ℤ
  a : Time
  v : Time
  guard : Twenty.guarded j.r j.h x a true
  newAt : newborn j.r j.h x a v
  hit : found j.r j.h x v

/-- A first capture: the site read vacant just before it. Nothing is assumed about the captured word. -/
structure New where
  x : ℤ
  a : Time
  v : Time
  wideAt : j.flanked x a
  late : a+j.s.next.high < v
  soon : v ≤ a+2*j.s.next.high
  cap : captures j.r j.h x v
  old : leftValue (decoded j.r j.h) x v j.U.L.vacancy.vac

/-- The word on the row at the first capture. -/
abbrev New.read {j : Stage p d} (e : j.New) : j.U.S := content j.r.tracks (block j.s j.L j.h e.x e.v)

theorem New.openAt {j : Stage p d} (e : j.New) : Twenty.guarded j.r j.h e.x e.a false :=
  e.wideAt.side (by simp)

structure Stamp where
  i : Event
  last : Event
  path : List Event

structure Output where
  input : Ten.Input j.U.S
  output : j.U.S
  date : ℤ → ℕ →o Time
  readAt : ℕ

structure SourceRow where
  input : Ten.Input j.U.S
  control : j.r.tracks.util.Data
  pkts : ∀ i, (j.r.tracks.pay i).Data

end Stage

structure Sampling (p : Design) where
  sites : Finset ℤ
  when : Sample p.base → Time

structure Strategy (p : Design) (n : ℕ) where
  sites : Finset ℤ
  limit : Time
  ask : Sample p.base → Lift21.Slot (Lift21.rounds p.plan n) → Option Lift21.Request
  tag : Sample p.base → ℕ → Lift21.Visit → Prop

structure Rise (p : Design) (d : ℝ) where
  m : Trial p.base d
  n : ℕ
  x : ℤ
  w : Sample p.base
  localInput : Lift21.LocalInput m p.orbit n x w
  success : Lift21.arrived p.orbit w n x

structure Cut where
  lo : ℤ
  hi : ℤ

end
end Gacs.Paper.Frontier
