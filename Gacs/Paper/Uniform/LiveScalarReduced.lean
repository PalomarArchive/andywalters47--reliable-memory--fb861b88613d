module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveScalarMirror

/-! §19.11. Derive the actual four scalar Process writes from the real clock, raw memory and installed instruction. This projection says nothing about partial vote values between the encoder pulses, and it holds outside the protection window. Inside the window a call is one step of the protected arm (`armStep`); before it the Refresh jobs leave both boxes of Hold alone (`holdStep`). -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun
private theorem shared (s : Level) (i : Ten.Input Card) :
    Proc.spares (Gacs.Paper.Uniform.Live.Deck23.lanesOf s i {}) := by
  intro k g
  rcases g with rfl|rfl
  · exact Gacs.Paper.Uniform.Live.Deck23.spared s i Slot.hold false (by decide)
  have other (j l : Bool) (f : Field) : 54 ≠ track j l f := by
    cases j <;> cases l <;> cases f <;> decide
  change Mail.code (Gacs.Paper.Uniform.Live.Deck23.lanesOf s i {}) 54 false = Mail.idle
  simp only [Gacs.Paper.Uniform.Live.Deck23.lanesOf,List.foldl,Mail.changed,ite_eq_right (other _ _ _)]
  rfl


variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (mode : p.mode = .guarded) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program) (a : Wave.inside s.next i)
include h reads mode ok codec a

theorem step (lo : entry s.next i ≤ t) (hi : t < date s.next i s.next.growing)
    (out : ¬(Protection.begin (visitAt p s i) ≤ Wave.count s.next i t ∧
      Wave.count s.next i t < Protection.endAt (visitAt p s i))) :
    ∀ k, core k → Proc.word v d x i (t+1) k =
      Proc.effect (Proc.event (Proc.place p s.next i) (Proc.elapsed s.next i t)) (Proc.word v d x i t) k := by
  have st := stages s.next
  have k := sides _ _ a
  have q : s.next.Q ≤ s.next.compute := Fabric.available _
  have top : t < 132*(s.next.U+s.next.process) := by unfold date at hi;omega
  have b := (h.sound t top ((warmEntry _ _).trans ((Nat.sub_le _ _).trans lo))).clock
  have age : s.next.process ≤ Wave.count s.next i t ∧ Wave.count s.next i t < s.next.growing := by
    rw [entry_date] at lo
    unfold date at lo hi
    unfold Wave.count;omega
  let z := (d.site v x t i).blur
  have localAge : (current z).head.age = Wave.count s.next i t :=
    (Seed.located b root a).2.trans (Nat.mod_eq_of_lt (by omega))
  have va : Access.visit p z = visitAt p s i :=
    congrArg (fun r => (⟨s.next,r,p.setup⟩ : Visit)) (Seed.located b root a).1
  have early : Access.cut z = false := by
    change Access.cut (d.site v x t i).blur = _
    rw [Access.cut,decide_eq_false_iff_not]
    intro bad
    have last : (current z).head.age = s.next.U-1 := bad.1.1
    omega
  have k₀ : z.s.process ≤ (current z).head.age := by rw [localAge];exact age.1
  have k₁ : z.s.compute ≤ (current z).head.age := by rw [localAge];change s.next.compute ≤ _;omega
  have out' : ¬(Protection.begin (Access.visit p z) ≤ (current z).head.age ∧
      (current z).head.age < Protection.endAt (Access.visit p z)) := by
    rw [va,localAge];exact out
  intro j w
  have b₀ : Proc.word v d x i (t+1) j = (p.call z).effect.mail.narrow j :=
    (Seed.returned b x i reads.cost).narrow j (Proc.small (tested w)).1
  have task₀ : Access.job p z = workJob v y i (Proc.elapsed s.next i t) := h.job reads a lo hi
  have e := observed v y (Proc.elapsed s.next i t) a ok w
  rw [← task₀,← codec] at e
  rw [b₀,physical early k₀ out' e,mode,Proc.baseOps z k₁,task₀]
  exact Proc.stagesCorrect v y i _ (Access.adv z) z.s _ _ _ (shared _ _) j (tested w)

omit mode in
/-- One call of a clean member inside the protection window. -/
theorem armStep (lo : entry s.next i ≤ t) (hi : t < date s.next i s.next.growing)
    (on : Protection.begin (visitAt p s i) ≤ Wave.count s.next i t)
    (off : Wave.count s.next i t < Protection.endAt (visitAt p s i)) :
    Rails.stepped (visitAt p s i) (Frontier.Binary.width s.next.next + utility s.next.next)
      (Wave.count s.next i t - Protection.begin (visitAt p s i))
      (Proc.word v d x i t) (Proc.word v d x i (t+1)) := by
  have st := stages s.next
  have k := sides _ _ a
  have q : s.next.Q ≤ s.next.compute := Fabric.available _
  have top : t < 132*(s.next.U+s.next.process) := by unfold date at hi;omega
  have b := (h.sound t top ((warmEntry _ _).trans ((Nat.sub_le _ _).trans lo))).clock
  have age : s.next.process ≤ Wave.count s.next i t ∧ Wave.count s.next i t < s.next.growing := by
    rw [entry_date] at lo
    unfold date at lo hi
    unfold Wave.count;omega
  let z := (d.site v x t i).blur
  have localAge : (current z).head.age = Wave.count s.next i t :=
    (Seed.located b root a).2.trans (Nat.mod_eq_of_lt (by omega))
  have va : Access.visit p z = visitAt p s i :=
    congrArg (fun r => (⟨s.next,r,p.setup⟩ : Visit)) (Seed.located b root a).1
  have member : (current z).head.member = true := by
    change decide ((d.site v x t i).data.center.2.1.kind = .member) = true
    exact decide_eq_true (Seed.member b x i)
  have W := armed (p:=p) member (by rw [va,localAge];exact on) (by rw [va,localAge];exact off)
  rw [va,localAge,codec] at W
  have pitch : (visitAt p s i).addr.toNat < (visitAt p s i).s.Q := by
    change i.toNat < s.next.Q
    unfold Wave.inside at a
    omega
  have A := Rails.acts (Live.looks (Access.input z)) (Access.sees z) (visitAt p s i)
    (Frontier.Binary.width s.next.next + utility s.next.next) ok pitch
    (Wave.count s.next i t - Protection.begin (visitAt p s i))
  have rd : ∀ j, Rails.banked j → Proc.word v d x i (t+1) j =
      weave (Live.looks (Access.input z)) (Live.visible (Protection.branch
        (Frontier.Binary.width s.next.next + utility s.next.next) Syntax.program (visitAt p s i)
        (Wave.count s.next i t - Protection.begin (visitAt p s i))) (Access.sees z)) j := by
    intro j bj
    have b₀ : Proc.word v d x i (t+1) j = (p.call z).effect.mail.narrow j :=
      (Seed.returned b x i reads.cost).narrow j (by
        unfold Rails.banked at bj;unfold Ribbon.count;omega)
    exact b₀.trans (congrFun W j)
  exact ⟨fun q n hq hn hd j bj sd => (rd j bj).trans (A.1 q n hq hn hd j bj sd),
    fun a' j bj => (rd j bj).trans (A.2 a' j bj)⟩

omit ok in
/-- Before the window the Refresh job leaves both boxes of Hold alone. -/
theorem holdStep (c : Bool) (lo : entry s.next i ≤ t) (hi : t < date s.next i s.next.growing)
    (young : Wave.count s.next i t < Protection.begin (visitAt p s i)) :
    Proc.word v d x i (t+1) (Slot.box Slot.hold c) =
      Proc.word v d x i t (Slot.box Slot.hold c) := by
  have st := stages s.next
  have k := sides _ _ a
  have q : s.next.Q ≤ s.next.compute := Fabric.available _
  have top : t < 132*(s.next.U+s.next.process) := by unfold date at hi;omega
  have b := (h.sound t top ((warmEntry _ _).trans ((Nat.sub_le _ _).trans lo))).clock
  have age : s.next.process ≤ Wave.count s.next i t ∧ Wave.count s.next i t < s.next.growing := by
    rw [entry_date] at lo
    unfold date at lo hi
    unfold Wave.count;omega
  let z := (d.site v x t i).blur
  have localAge : (current z).head.age = Wave.count s.next i t :=
    (Seed.located b root a).2.trans (Nat.mod_eq_of_lt (by omega))
  have va : Access.visit p z = visitAt p s i :=
    congrArg (fun r => (⟨s.next,r,p.setup⟩ : Visit)) (Seed.located b root a).1
  have early : Access.cut z = false := by
    change Access.cut (d.site v x t i).blur = _
    rw [Access.cut,decide_eq_false_iff_not]
    intro bad
    have last : (current z).head.age = s.next.U-1 := bad.1.1
    omega
  have k₀ : z.s.process ≤ (current z).head.age := by rw [localAge];exact age.1
  have k₁ : z.s.compute ≤ (current z).head.age := by rw [localAge];change s.next.compute ≤ _;omega
  let j := Slot.box Slot.hold c
  have fit : j < Ribbon.count := by unfold j;cases c <;> decide
  have read : Proc.word v d x i (t+1) j = (p.call z).effect.mail.narrow j :=
    (Seed.returned b x i reads.cost).narrow j fit
  have task₀ : Access.job p z = workJob v y i (Proc.elapsed s.next i t) := h.job reads a lo hi
  have bg : Protection.begin (visitAt p s i) = s.next.process + (visitAt p s i).refreshCost := rfl
  have fresh : Proc.elapsed s.next i t < (visitAt p s i).refreshCost := by
    unfold Proc.elapsed;omega
  have jb : workJob v y i (Proc.elapsed s.next i t) =
      (visitAt p s i).repair (updateMode y) (Proc.elapsed s.next i t) := by
    change (if Proc.elapsed s.next i t < (visitAt p s i).refreshCost then _ else _) = _
    exact ite_eq_left fresh
  have out : ¬(Protection.begin (Access.visit p z) ≤ (current z).head.age ∧
      (current z).head.age < Protection.endAt (Access.visit p z)) := by
    rw [va,localAge];omega
  have e : Warp.sibling (selectedRow (Access.job p z) p.codec)
      (selectedRow (Access.job p z) wires) j := by
    rw [task₀,jb,codec]
    have reg := repairing (visitAt p s i) (updateMode y) (Proc.elapsed s.next i t)
    unfold selectedRow
    cases w : ((visitAt p s i).repair (updateMode y) (Proc.elapsed s.next i t)).pending with
    | none => exact ⟨rfl,rfl⟩
    | some u =>
      simp only [Option.map_some,Option.getD_some,(reg u w).1]
      exact ⟨rfl,rfl⟩
  change Proc.word v d x i (t+1) j = Proc.word v d x i t j
  rw [read,physical early k₀ out e,mode,Proc.baseOps z k₁,task₀,jb]
  exact Rails.repairStill (v:=visitAt p s i) (b:=c) (k:=Proc.elapsed s.next i t) (updateMode y)
    _ _ _ _ _ (Gacs.Paper.Uniform.Live.Deck23.spared _ _ Slot.hold c (by decide))



end
end Gacs.Paper.Uniform.Live.Parity.Scalar
