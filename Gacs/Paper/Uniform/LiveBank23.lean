module

public import Gacs.Paper.Uniform.LiveView

@[expose] public section

/- #6717. Isolated B rule. Supplied taps are the sampled local inputs.
   Read the center and both neighbors before any scalar assignments. -/
namespace Gacs.Paper.Uniform.Live.Seal23
open Twelve

structure Pair where
  lo : Bool
  hi : Bool
  adj : Bool
  deriving BEq, Repr, Inhabited

abbrev Tap := Bool → Option Pair

def spacing (s : Level) := 256 * (s.plan.K + s.plan.R * s.next.P + 1) * s.Q

def localPair (m : Memory) (j : Bool) : Pair :=
  ⟨m.narrow (Slot.box (Slot.retrieved j) false),m.narrow (Slot.box (Slot.retrieved j) true),
    (m.latch.port j).adj⟩

def component (m : Memory) (r : ℕ) :=
  if r < 4 then m.narrow (4+r) else (m.latch.port (r == 5)).adj

def differs (m : Memory) :=
  [0,1,2,3,4,5].any fun r => m.narrow (10+r) != component m r

def receive (old : Memory) (reset listen : Bool) (tap : Tap) (j : Bool) : Pair :=
  let held := localPair old j
  if !old.latch.receiving then held
  else if reset then ⟨false,false,false⟩
  else if listen then (tap j).getD held
  else held

/-- The rule after the last comparison of a group: seven bands follow, and the decision is the majority of five stored echoes. Slots 10–15 serve as storage; they
are free from the last comparison of a group to the first of the next. `speak k` is the address of the `k`-th speaker. The first and last tenth of the row have no speaker,
since a strike elsewhere is not known to spare the cells at the ends of a row. -/
def speak (q : ℕ) (k : ℕ) : ℕ := k*(q/5)+q/10

def poll (q i : ℕ) (say : Bool) (v : Ten.Input View) (d : Bool) : Bool :=
  let inside := if d then decide (i+1 < q) else decide (0 < i)
  say || (inside && (v.side d).old.narrow (16+d.toNat))

def major5 (n : Thread) : Bool :=
  decide (3 ≤ (n 11).toNat+(n 12).toNat+(n 13).toNat+(n 14).toNat+(n 15).toNat)

/-- A single local choice for one previously computed issueWith result.
The two neighbor lanes and the commit predicate refer only to old bits. -/
def select (q step i age : ℕ) (v : Ten.Input View) (tap : Tap) (raw : Memory) : Memory :=
  let old := v.center.old
  let n := age / step
  let elapsed := age % step
  let sample := decide (0 < n ∧ n ≤ 512)
  let reset := sample && elapsed == 0
  let cutoff := sample && elapsed == 4096*q
  let first := n%16 == 1
  let listen := sample && decide (0 < elapsed ∧ elapsed < 4096*q)
  let lastSample := sample && n%16 == 0
  let start := 4096*q + q
  let past := elapsed - start
  let k := past / (12*q)
  let since := past % (12*q)
  let voting := lastSample && decide (start ≤ elapsed ∧ k < 7)
  let wave := voting && decide (since ≤ 10*q)
  let snap := voting && since == 6*q
  let say := if k < 2 then old.narrow 18 else i == speak q (k-2) && old.narrow 10
  let heard := old.narrow 16 || old.narrow 17
  let commit := lastSample && elapsed == start+84*q
  let active := if age < step then true else old.latch.receiving && (!commit || major5 old.narrow)
  let pair := receive old reset listen tap
  let latch : Latch := ⟨active, fun j => {old.latch.port j with adj := (pair j).adj}⟩
  let narrow : Thread := fun slot =>
    if 4 ≤ slot ∧ slot < 8 then
      let p := pair (decide (6 ≤ slot))
      if slot%2 == 0 then p.lo else p.hi
    else if 10 ≤ slot ∧ slot < 16 then
      if cutoff && first then component old (slot-10)
      else if snap && slot == 10 && k < 2 then (k == 1 && old.narrow 10) || heard
      else if snap && slot == 9+k && 2 ≤ k then heard
      else old.narrow slot
    else if slot == 16 || slot == 17 then
      if wave then poll q i say v (slot == 17) else old.narrow slot
    else if slot == 18 then
      if cutoff then !first && (old.narrow 18 || differs old) else old.narrow 18
    else raw.narrow slot
  {raw with latch, narrow}

/-- A guarded member call before Compute which does not cross. -/
def hot (s : Level) (cfg : Config) (h : Face) (crossing : Bool) : Bool :=
  cfg.mode == .guarded && h.member && !crossing && decide (h.age < s.compute)

/-- Only the latch and the narrow bits change, and only on a hot call. Every
other field of the reply is the raw one by definition. -/
def patch (q step : ℕ) (s : Level) (cfg : Config) (v : Ten.Input View)
    (tap : Tap) (crossing : Bool) (raw : Effect) : Effect :=
  let h := v.center.head
  let c := hot s cfg h crossing
  let z := select q step h.addr.toNat h.age v tap raw.mail
  {raw with mail := {raw.mail with
    latch := if c then z.latch else raw.mail.latch
    narrow := if c then z.narrow else raw.mail.narrow}}

theorem patch_mail (q step : ℕ) (s : Level) (cfg : Config) (v : Ten.Input View)
    (tap : Tap) (crossing : Bool) (raw : Effect) :
    (patch q step s cfg v tap crossing raw).mail =
      if hot s cfg v.center.head crossing then
        select q step v.center.head.addr.toNat v.center.head.age v tap raw.mail else raw.mail := by
  unfold patch; dsimp only; split <;> rfl

theorem patch_cold (q step : ℕ) (s : Level) (cfg : Config) (v : Ten.Input View)
    (tap : Tap) (crossing : Bool) (raw : Effect) (h : hot s cfg v.center.head crossing = false) :
    patch q step s cfg v tap crossing raw = raw := by
  unfold patch; dsimp only; rw [h]; rfl

def resetting (s : Level) (age : ℕ) : Bool :=
  decide (0 < age/spacing s ∧ age/spacing s ≤ 512) && age%spacing s == 0
def listening (s : Level) (age : ℕ) : Bool :=
  decide (0 < age/spacing s ∧ age/spacing s ≤ 512) &&
    decide (0 < age%spacing s ∧ age%spacing s < 4096*s.Q)

end Gacs.Paper.Uniform.Live.Seal23
