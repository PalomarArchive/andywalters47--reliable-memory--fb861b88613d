module

public import Gacs.Paper.Uniform.LiveHistory

/-! I → F. The actual receiving address, old Member guard
and incoming letter select every observed scalar. Neither
an age nor a content bit is an external parameter. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open scoped Classical
noncomputable section

def packet (md : Reading) (j : Bool) (f : Field) (x : Sample) :=
  addressed x.s md (pre x) (!j) f

def arrived (md : Reading) (j : Bool) (x : Sample) := arrival x.s md (pre x) j

variable (m : ℕ) (md : Reading) (j : Bool)

def got (f : Field) :
    Packet m 100 (fun x => (packet md j f x).map Prod.fst) := by
  let a := inFrom m (!j) true f (md == Reading.literal)
  let accepts := Flag.both (member m).widen (atSlot a.tag.target)
  exact (Packet.choose (Flag.yes accepts) a.widen Packet.absent).rename (by
    intro x
    simp only [packet,addressed]
    rcases a.exact x with e|e <;> rw [e]
    · simp only [Option.bind_some,Option.bind_eq_bind]
      have k : (pre x).center.here = (current x).head := rfl
      rw [k]
      split <;> rfl
    split <;> rfl)

def receivedAge : Live.Date m 100 (fun x => (arrived md j x).age) :=
  (Live.Date.fromAge (got m md j .age)).rename (by
    intro x
    change _ = (packet md j .age x).map (fun a => a.1.posted)
    simp [Function.comp_def])

def receivedAdj : Flag m 101 (fun x => (arrived md j x).adj) :=
  let c := got m md j .age
  (Flag.both c.seen c.tag.adj).change (by
    intro x _
    change _ = ((packet md j .age x).any (fun a => a.1.adj)).toNat
    have v := c.exact x
    dsimp only
    cases h : packet md j .age x with
    | none => rfl
    | some p =>
      simp only [h,Option.map_some,Option.some.injEq,reduceCtorEq,or_false] at v
      change p.1 = c.data x at v
      rw [← v]
      rfl)

def onFlag (f : Field) {c : Sample → Bool} (old : Flag m 100 c) :
    Flag m 102 (fun x => ((packet md j f x).map (fun u => u.1.flag)).getD (c x)) :=
  let a := got m md j f
  (a.test (fun _ t => t.flag) c a.tag.flag old).change (by simp [Function.comp_def])

def doom {c : Sample → Bool} (old : Flag m 100 c) :
    Flag m 102 (fun x => (arrived md j x).doomed.getD (c x)) :=
  onFlag m md j .doomed old

def newborn {c : Sample → Bool} (old : Flag m 100 c) :
    Flag m 102 (fun x => (arrived md j x).newborn.getD (c x)) := by
  cases md
  · exact old.widen
  exact onFlag m .guarded j .newborn old

end
end Gacs.Paper.Uniform.Live.Access
