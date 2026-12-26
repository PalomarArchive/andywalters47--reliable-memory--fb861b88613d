module

public import Gacs.Paper.Uniform.LiveDrainLocal

/-! §18.1–3. Represent a lane exactly by the real stamps, including the adjacency change at the seam. These equalities use both origin and target, the physical age and the flag bit. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail.Drain
open Twelve
open scoped Classical
noncomputable section


def packet (s : Level) (k l : Bool) (a : Token) := mark s k l (fun _ => (a.time,a.bit)) a.home
def showAt (s : Level) (k l : Bool) (z : Option Token) := z.map (packet s k l)

def offset (s : Level) (l : Bool) (j : ℤ) := if l then (s.Q:ℤ)+j else j
def outLane (s : Level) (i : ℤ) := decide ((s.Q:ℤ) ≤ i+1)

structure ViewAt (s : Level) (k l : Bool) (u : Ten.Input Card) (f : Field)
    (j i : ℤ) (e : ℤ → Prop) (x : Lane) (w : ℤ → ℕ × Bool) : Prop where
  valid : Coherent s.Q x e
  bounds : within s j
  slot : i = offset s l j
  position : u.center.here.addr = place s k j
  member : u.center.here.member = true
  timer : l = false → (e i ↔ u.center.here.age < s.growing)
  posted : l = false → w i = ((issued u.center.here f).posted,(issued u.center.here f).flag)
  center : u.center.mail k l f = showAt s k l (x i)
  inbound : (incoming s u k l f).letter = showAt s k l (x (i-1))
  out : forward s u k l f = showAt s k (outLane s i) (x (i+1))
  seam : edge s u.center.here (u.side k).here k (u.adjacent k) =
    if j+1 = (s.Q:ℤ) then .touching else .same

variable {s : Level} {k l : Bool} {u : Ten.Input Card} {f : Field}
    {j i : ℤ} {e : ℤ → Prop} {x : Lane} {w : ℤ → ℕ × Bool} {a b : Token}

theorem Coherent.label (h : Coherent s.Q x e) (m : x i = some a) : within s a.home :=
  ⟨(h.span m).start,(h.span m).stop⟩

theorem packet_eq (h : within s a.home) (z : within s b.home) :
    (some (packet s k l b) == some (packet s k l a)) = decide (b = a) := by
  by_cases p : b = a
  · subst b; rw [decide_eq_true rfl];exact identical _
  rw [decide_eq_false p]
  by_cases q : b.home = a.home
  · have bad : b.time ≠ a.time ∨ b.bit ≠ a.bit := by
      by_contra! w
      apply p
      cases a;cases b; simp_all
    change instBEqStamp.beq (packet s k l b) (packet s k l a) = false
    rcases bad with e|e <;> simp [packet,mark,instBEqStamp.beq,e]
  exact distinct _ _ _ _ _ z h q

namespace ViewAt
variable (v : ViewAt s k l u f j i e x w)
include v

theorem span : 0 ≤ i ∧ i < 2*(s.Q:ℤ) := by
  have ⟨p,q⟩ := v.bounds
  rw [v.slot,offset];split <;> omega

theorem isLand : l = true ↔ (s.Q:ℤ) ≤ i := by
  have ⟨p,q⟩ := v.bounds
  rw [v.slot,offset];cases l <;> simp <;> omega

theorem crosses (a : Token) :
    stamped (edge s u.center.here (u.side k).here k (u.adjacent k)) (packet s k l a) =
    packet s k (outLane s i) a := by
  have ⟨p,q⟩ := v.bounds
  rw [v.seam,v.slot,offset,outLane]
  cases l <;> simp only [Bool.false_eq_true,↓reduceIte]
  · split
    · rw [decide_eq_true (by omega)];rfl
    rw [decide_eq_false (by omega)];rfl
  rw [decide_eq_true (by omega)]
  split <;> rfl

theorem acknowledged (m : x i = some a) :
    ack s u k l f (packet s k l a) = decide (x (i+1) = some a) := by
  rw [ack,v.crosses a,v.out]
  cases n : x (i+1) with
  | none => simp [showAt]
  | some b =>
    simp only [showAt,Option.map_some,Option.some.injEq]
    exact packet_eq (v.valid.label m) (v.valid.label n)
end ViewAt


end
end Gacs.Paper.Uniform.Live.Mail.Drain

