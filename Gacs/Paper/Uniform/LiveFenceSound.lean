module

public import Gacs.Paper.Uniform.LiveFence

/-! §§18.1–18.4. The index test needs only well-formed addresses. The
additional guarded sender-age comparison consumes exactly the old
age bound, independently proved on warm ordered active segments. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve

variable {s : Level} {p : Ten.Input Card} {k l : Bool} {f : Field}

def inRange (s : Level) (p : Ten.Input Card) :=
  (p.center.here.member = true → p.center.here.addr.toNat < s.Q) ∧
    (∀ k l f, keyed s (p.center.mail k l f)) ∧
    (∀ j k l f, keyed s ((p.side j).mail k l f))

theorem keyed_stamp {e : Edge} {z : Letter} (good : keyed s z) :
    keyed s (z.map (stamped e)) := by
  intro a h
  obtain ⟨b,r,rfl⟩ := Option.map_eq_some_iff.mp h
  have ok := good b r
  cases e <;> exact ok

theorem keyed_back (good : inRange s p) :
    keyed s (incoming s p k l f).letter := by
  unfold incoming
  dsimp only
  split
  · exact fun _ h => nomatch h
  exact keyed_stamp (good.2.2 _ _ _ _)

theorem keyed_move (localOK : keyed s (p.center.mail k l f))
    (incomingOK : keyed s (incoming s p k l f).letter) :
    keyed s ((move s .guarded p k l f).replace (p.center.mail k l f)) := by
  rw [move]
  split_ifs
  · exact fun _ h => nomatch h
  · cases seen : (incoming s p k l f).letter with
    | none => exact fun _ h => nomatch h
    | some a => rw [seen] at incomingOK; exact incomingOK
  exact localOK

theorem keyed_sent (memberOK : p.center.here.member = true → p.center.here.addr.toNat < s.Q)
    (localOK : keyed s (p.center.mail k l f))
    (incomingOK : keyed s (incoming s p k l f).letter) :
    keyed s (sent s .guarded p k l f) := by
  have kept := keyed_move localOK incomingOK
  cases l
  case true => exact kept
  change keyed s (((post s .guarded p k f).getD (move s .guarded p k false f)).replace
    (p.center.mail k false f))
  unfold post
  dsimp only
  split
  · exact kept
  next enabled =>
    have present : p.center.here.member = true := by
      simp only [Bool.or_eq_true] at enabled
      exact Bool.eq_true_of_not_eq_false (fun h => enabled (.inl (.inl (by simp [h]))))
    split
    · split
      · intro a h
        cases h
        exact ⟨rfl,memberOK present⟩
      exact kept
    split
    · exact fun _ h => nomatch h
    split
    · exact localOK
    exact kept

theorem sameSlot (memberOK : p.center.here.member = true → p.center.here.addr.toNat < s.Q)
    (localOK : keyed s (p.center.mail k l f))
    (incomingOK : keyed s (incoming s p k l f).letter)
    (time : needsAge f l p.center.here = true →
      ∀ z, sent s .guarded p k l f = some z → ageBound s p.center.here z) :
    fencedRack s .guarded p k l f = sent s .guarded p k l f :=
  by rw [fencedRack,fence_id (keyed_sent memberOK localOK incomingOK),ageSeal_id time]

theorem sameRack (good : inRange s p)
    (time : ∀ k l f, needsAge f l p.center.here = true →
      ∀ z, sent s .guarded p k l f = some z → ageBound s p.center.here z) : fencedRack s .guarded p = sent s .guarded p := by
  funext k l f
  exact sameSlot good.1 (good.2.1 _ _ _) (keyed_back good) (time k l f)

end Gacs.Paper.Uniform.Live
