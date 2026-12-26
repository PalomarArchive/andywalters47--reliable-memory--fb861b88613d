module

public import Gacs.Paper.Uniform.LiveRoundWrite
public import Gacs.Paper.Uniform.LiveWeave

/-! I → F. Assemble the actual controller's literal writers.
The remaining syntax inputs are the running task (leg and
direct assignment) and the two codec programs for its issued
request. None may supply an answer to a data read. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Template
open scoped Classical
noncomputable section

variable (p : Plan) (x : Sample)

def pending := (job p x).pending
def codecRows := ((pending p x).map p.codec).getD {}
def wideOps := (codecRows p x).wide
def narrowOps := ((pending p x).map (fun n => scalarJob n (codecRows p x).narrow)).getD {}

theorem rawWoven :
    (Fit23.rawly p x).mail.narrow =
      Live.weave (looks (input x)) (visible
        (Protection.route (Frontier.Binary.width x.s.next + utility x.s.next) p.codec
          (visit p x) (current x).head (current x).old.votes.order
          (merge (mirror (endingOps p x)) (narrowOps p x))) (sees x)) := rfl

/-- The old bit formula, at every address which the receiver does not own and at
every address when the call is not a guarded member call before Compute. -/
theorem wovenBits (i : ℕ) (h : Fit23.hot p x = false ∨ Fit23.owned i = false) :
    (p.call x).effect.mail.narrow i =
      Live.weave (looks (input x)) (visible
        (Protection.route (Frontier.Binary.width x.s.next + utility x.s.next) p.codec
          (visit p x) (current x).head (current x).old.votes.order
          (merge (mirror (endingOps p x)) (narrowOps p x))) (sees x)) i := by
  rw [Fit23.after_call,Fit23.after_mail,← rawWoven]
  rcases h with h|h
  · rw [h]; rfl
  · split
    · exact Fit23.select_other x _ i h
    · rfl

theorem orders :
    (p.call x).effect.orders = visible (merge (endingOps p x) (wideOps p x)) (sees x) := by
  rw [reply]; rfl

variable {m : ℕ}

structure CodecTerms (p : Plan) (m : ℕ) where
  wide : Wiring m 208 (wideOps p)
  narrow : Wiring m 208 (narrowOps p)

def Arm (m : ℕ) :=
  ∀ {u v : Sample → Orders}, Wiring m 208 u → Wiring m 208 v →
    Wiring m 216 (fun t => Protection.route (Frontier.Binary.width t.s.next + utility t.s.next)
      p.codec (visit p t) (current t).head (current t).old.votes.order
      (merge (u t) (v t)))

def registers (arm : Arm p m) (run : Flight m 144 (selected p))
    (out : Wiring m 208 (endingOps p)) (code : CodecTerms p m) :
    RegisterOut m 246 (fun t => (p.call t).effect.mail) where
  fresh := (updated m p).widen
  latch := writeLatch m p
  rack := (rack m p).widen
  courier := (courier p run).widen
  command i := (command m p i).widen
  joined := (RoundCast.castTerm m 0).widen
  broadcast := (RoundCast.castTerm m 1).widen
  order := (RoundCast.writeTerm m).widen
  retained := (retained m p).widen
  drawn := (drawn m p).widen
  narrow i := (Fit23.narrowF p (Fit23.wholeTap m) (fun i => ((arm out.mirror code.narrow).weave i).change
    (by intro t _; dsimp only; rw [rawWoven])) i).change
    (by intro t _; dsimp only; rw [Fit23.after_call])

def written (arm : Arm p m) (run : Flight m 144 (selected p)) (op : Wiring m 180 (assigned p))
    (code : CodecTerms p m) : Literal p m :=
  let out := endWiring p run op
  let wire := (out.merge code.wide).visible
  let row := wire.rename (v := fun t => (p.call t).effect.orders)
    (fun t => (orders p t).symm)
  assembled p (registers p arm run out code) row.emitted (mode m).widen

end
end Gacs.Paper.Uniform.Live.Access
