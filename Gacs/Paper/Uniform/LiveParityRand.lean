module

public import Gacs.Paper.Uniform.LiveParityEndpoint

/-! §19.7. The extra random contribution is a genuine
separate codeword in work slot 15. It uses boxes 110 and 111,
above the check scratch registers and separate from the marked
result at 108 and 109. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

namespace Pulse
variable {N z src dst home : ℕ} {f : ℕ → Orders}

open Twelve Desk.Wave
variable {s : Level} {c start : ℕ} {X : Layout.Pass c}

theorem drawBounds (ok : Height.Scale s.plan r) :
    Header.Bounds s.Q (54*s.P) (Height.checks s) (Live.low drawSlot) (Live.high drawSlot)
      (Height.degree s r) := by
  refine ⟨(Height.width s ok).symm,Height.header s ok,Height.header_room s ok,?_⟩
  constructor
  all_goals simp only [Header.layout,Header.prepared,Live.high,Live.low,drawSlot,Slot.work,
    Slot.box,Bool.toNat_true,Bool.toNat_false,Shape.Safe,vacant,held,ready,
    Slot.boxes,left,result];omega

theorem draw (ok : Height.Scale s.plan r) :
    Paid s (Header.atLevel s drawSlot) (Live.low drawSlot) (fee s) := by
  have h := drawBounds (s:=s) ok
  have v := Height.few s
  refine ⟨⟨?_,show 0 < 1 by decide,?_,h.slots,?_,?_,?_⟩,rfl,room ok _ rfl rfl⟩
  · change 0 < 54*s.P;omega
  · change (Height.checks s+8)*(1*(54*s.P)) ≤ s.Q
    rw [one_mul]; exact h.fit
  all_goals simp only [Header.atLevel,Header.layout,Header.prepared,Live.high,Live.low,
    drawSlot,Slot.work,Slot.box,Bool.toNat_true,Bool.toNat_false,own];omega

theorem contribution (ok : Height.Scale s.plan r)
    (p : ∀ j, service s (Header.atLevel s drawSlot) (Live.low drawSlot) start (fee s) (X j)) :
    Header.read (Height.checks s) (Height.degree s r) (54*s.P) (Live.low drawSlot)
      (Live.high drawSlot) (start+fee s) (atAge s X) =
    (Stripes.code (Height.degree s r) (Header.identity (Height.checks s) c)
      (Height.header_room s ok)).encode
        (Header.raw (Height.checks s) (Height.degree s r) (54*s.P)
          (endAge s start) (atAge s X)) := by
  have b := drawBounds (s:=s) ok
  have o := draw ok
  have q : ∀ j, (Header.atLevel s drawSlot).Phase (Live.low drawSlot) (sliced s X start j) 0 :=
    fun j => phase o (p j)
  have m := Header.encoded b q
  rw [zero_add] at m
  refine Eq.trans ?_ (m.trans ?_)
  · funext g
    apply Stripes.equal
    intro j; funext k
    rw [Header.read,Header.read,Stripes.stripe_bundle,Stripes.stripe_bundle]
    have e := Header.inside (show g.val < Height.checks s+8 from g.isLt)
      (k.isLt.trans_eq b.size.symm) b.fit
    apply rest o (p j) e
    split;exact o.low;exact o.dst
  apply congrArg
  funext g
  apply Stripes.equal
  intro j;funext k
  rw [Header.raw,Header.raw,Stripes.stripe_bundle,Stripes.stripe_bundle]
  exact initial (k:=Header.prepared) (by unfold own Header.prepared;omega) j


end Pulse

end
end Gacs.Paper.Uniform.Live.Parity

