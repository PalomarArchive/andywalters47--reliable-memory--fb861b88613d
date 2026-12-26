module

public import Ports.Sent
public import Ports.Own

/-! CLAUDE_1, 24 December 2026. §§20.2–3, 21.1. **From the lanes of a neighbour to a truthful sample.** A sample whose
bits were each read off the neighbour's lanes, at any dates while it displays one letter, is truthful for every date at
which the receiver sees that letter. A blank sample is truthful whenever no readable neighbour is seen. The bits may
come from different dates; the relay between the two rows is the only thing not treated here. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open Cradle.Glass Duet Duet.Any Loading Live.Recover Gap15
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
  {q : Six.Schedule (completed e).window} {scar : Fin 2 → ℕ} {t d v₀ T : Time} {k : Bool} {z : Take} {w : j.U.S} {o y : ℤ}

/-- The two lanes of a sample for one side. -/
def Take.lanes (z : Take) (k : Bool) : Ribbon.Ink := fun i f =>
  if f = Slot.box Slot.util false then z.digit i k false else z.digit i k true

theorem Take.lanes_at (z : Take) (i : ℕ) (lane : Bool) : z.lanes k i (Slot.box Slot.util lane) = z.digit i k lane := by
  unfold Take.lanes
  cases lane
  · rw [ite_eq_left rfl]
  rw [ite_eq_right (by decide)]

/-- **A sample which spells a clean letter is truthful** for the dates at which the receiver sees that letter. -/
theorem Take.truthful.of_word (clean : Solid w)
    (bits : ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
      ∀ m : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)),
        z.digit (posAt j.s (Ribbon.receiver305 g).degree p m) k (laneAt j.s p) =
          Ribbon.canonical (Ribbon.receiver305 g).scale w p m)
    (shown : j.paints ((MailTime.momentInput g j e t).side k) w)
    (tags : ∀ i, Duet.Any.Column (completed e).window q i → z.tag i k = (MailTime.momentInput g j e t).adjacent k) :
    z.truthful e q scar k t := by
  have code : Spells g j scar w (z.lanes k) := by
    intro p away
    funext m
    rw [Duet.digit,z.lanes_at]
    exact bits p away m
  exact ⟨z.lanes k,code.conforms,fun p _ m => (z.lanes_at _ _).symm,.inl ⟨(congrArg (j.paints _) (code.read clean)).mpr shown,tags⟩⟩

/-- **A blank sample is truthful** when the receiver sees no readable neighbour. -/
theorem Take.truthful.blank (bits : ∀ i lane, z.digit i k lane = false)
    (none : ¬seenLetter j.U.L ((MailTime.momentInput g j e t).side k)) : z.truthful e q scar k t := by
  refine ⟨fun _ _ => false,⟨fun _ _ => false,?_⟩,fun p _ m => bits _ _,.inr ⟨?_,none⟩⟩
  · intro p _
    rw [Recover.blankEncode]
    funext m
    unfold Ribbon.wordAt
    split <;> rfl
  exact Ribbon.muted (Ribbon.receiver305 g).scale _ _

/-- What the last theorem on a visible neighbour asks at a date `t`, with quiet since `d`. -/
structure Airing (e : j.Task) (o : ℤ) (v₀ d t : Time) : Prop where
  soon : MailTime.soon g j e t
  start : e.u ≤ d
  off : t+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d
  early : e.u+12000000000*halfRead j.s ≤ t
  room : d+100*j.s.high+12000000000*halfRead j.s ≤ t
  cell : ∃ x, belonging j.A o x t ∧ Uniform.Live.safe j.s (some (j.data x t).core.val.age.val) = true

/-- **A relayed sample of a visible neighbour is truthful.** Every bit off the common mask was on the neighbour's lane at
some date of `S`, and the neighbour displayed the letter `w` all over `S`. -/
theorem Take.truthful.of_lanes (first : Thrust.FirstWord g j) (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : hitAt j.s j.L j.h e.x e.a false y v₀)
    (side : Ten.nearSide j.s.next.B e.x k o) (cov : Curtain.Broad j e.x v₀ scar o) {S : Set Time} (some : S.Nonempty)
    (air : ∀ t ∈ S, ∃ d, Airing e o v₀ d t) (letter : ∀ t ∈ S, ∃ f, currentWord j.r j.h o f t ∧ Thrust.wordOf j o f = w)
    (bits : ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
      ∀ m : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)), ∃ t ∈ S,
        z.digit (posAt j.s (Ribbon.receiver305 g).degree p m) k (laneAt j.s p) =
          Serving.plane j o t (posAt j.s (Ribbon.receiver305 g).degree p m) (Slot.box Slot.util (laneAt j.s p)))
    (shown : j.paints ((MailTime.momentInput g j e T).side k) w)
    (tags : ∀ i, Duet.Any.Column (completed e).window q i → z.tag i k = (MailTime.momentInput g j e T).adjacent k) :
    Solid w ∧ z.truthful e q scar k T := by
  have held : ∀ t ∈ S, Solid w ∧ Duet.Any.Holds g j scar o t w := by
    intro t ht
    obtain ⟨d,A⟩ := air t ht
    obtain ⟨x,here,gate⟩ := A.cell
    obtain ⟨f,cur,eq⟩ := letter t ht
    have h := Thrust.sent first init wide near hit side A.soon A.start A.off A.early A.room here gate cov cur
    rw [eq] at h
    exact h
  obtain ⟨t₀,h₀⟩ := some
  have clean := (held t₀ h₀).1
  refine ⟨clean,.of_word clean (fun p away m => ?_) shown tags⟩
  obtain ⟨t,ht,eq⟩ := bits p away m
  exact eq.trans ((held t ht).2 p away m)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Take.truthful.of_word
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Take.truthful.blank
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Take.truthful.of_lanes
