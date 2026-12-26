module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveCodecChoice
public import Gacs.Paper.Uniform.LiveRibbonOps
public import Gacs.Paper.Uniform.LiveLocalRest

/-! §§19.1,19.7. At one actual physical call, read a local
packet or vote three copies. No answer is provided by the
symbolic request. All operands below are old packet data. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


theorem sourceBox (j : Box s) :
    Orders.source s (none,j.val) = some (none,j) := by
  change (Orders.small (n:=mailCount s) j.val >>= fun a => some (none,a)) = _
  rw [Orders.small,dite_eq_left j.isLt];rfl

theorem packetVote (w : Bus s) (u : Strong.Word w.count) (r : Ten.Input (Packets s w.packet))
    (o : Orders) (k l m n : Box s) (nil : o.put = none)
    (e : (o.move k.val,o.action k.val) =
      (none,Act.vote (none,l.val) (none,m.val) (none,n.val)))
    (a : r.center (mailAt m) = r.center (mailAt l))
    (b : r.center (mailAt n) = r.center (mailAt l)) :
    (expected w u o).sent r k = r.center (mailAt l) := by
  have f := Prod.mk.inj e
  have g : Orders.gate s (Act.vote (none,l.val) (none,m.val) (none,n.val)) =
      some (.vote (none,l) (none,m) (none,n)) := by
    simp only [Orders.gate,sourceBox]
    rfl
  rw [Command.sent,noOffer w u o k (by simp [without,nil])]
  simp only [expected,f.1,f.2,g]
  funext i
  simp only [show Orders.shift s none = none by rfl,Option.getD_some,LaneOp.run,Command.source,a,b]
  cases r.center (mailAt l) i <;> rfl

def point (v : Literal p m) (d : Seed s) (x i : ℤ) (t b : ℕ) :=
  oldWord v d x i t (.bank (low b)) 0

def atAge (v : Literal p m) (d : Seed s) (x i : ℤ) (n b : ℕ) :=
  point v d x i (date s.next i n) b

def lower (room : Slot.boxes ≤ mailCount s) (a : b < 30) : Box s :=
  ⟨low b,smallBox room (by unfold low Slot.box;change 2*b+0 < 60;omega)⟩

theorem observed (v : Literal p m) (d : Seed s) (x i : ℤ) (t : ℕ)
    (room : Slot.boxes ≤ mailCount s) (a : b < 30) :
    point v d x i t b = d.array v (x+i) t (mailAt (lower room a)) :=
  part_box _ (lower room a) 0

/-- For a direct decode the old and new instructions agree exactly.
Encode needs the endpoint lemmas and never uses this condition. -/
def Simple (p : Plan) (q : Task) :=
  ((q.pending.map p.codec).getD {}).wide = ((q.pending.map wires).getD {}).wide

theorem decode {u : Visit} {w : Bool} {a b : Track} (cd : Writing p s)
    (e : w = true) (t : ℕ) (z : Scope) : Simple p (u.work z w a b t) :=
  cd.agree (U:=⟨u.s,u.addr,t,z,w,a,b⟩) (.inl e)

theorem straight (cd : p.codec = wires) (q : Task) : Simple p q := by rw [Simple,cd]

theorem port {q : Task} (cd : Writing p s) (o : Orders) (k : ℕ) (b : Bool) (g : k < 40)
    {u : Act} (clear : Writing.late u ∨ Simple p q)
    (leg : Mail.code (Live.merge o ((q.pending.map wires).getD {}).wide) k b = (none,u)) :
    Mail.code (Live.merge o ((q.pending.map p.codec).getD {}).wide) k b = (none,u) := by
  rcases clear with f|e
  · cases hit : q.pending with
    | none => rw [hit] at leg;exact leg
    | some U => rw [hit] at leg;exact cd.atBase U _ _ g u f leg
  rw [e];exact leg

theorem shown {f : ℕ → Act} {y : Wave.Triple s}
    (job : installs (issuedAt v y i n) f) (cd : Writing p s) (d : Seed s) (x : ℤ) (t : ℕ) :
    let z := LocalCopy.outgoing v d x i t y n
    z.put = none ∧ z.get = none ∧ ∀ b, b < 30 →
      (Writing.late (f b) ∨ Simple p (issuedAt v y i n)) → Mail.code z b false = (none,f b) := by
  let o := Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {}
  have a := Gacs.Paper.Uniform.Live.Deck23.mailOnly s.next (d.port v x t i)
  have r := job.2 o a.1 a.2
  unfold LocalCopy.outgoing
  dsimp only
  rw [job.1,carrying_none]
  refine ⟨r.1,r.2.1,fun b w allowed => port cd _ _ _ (by omega) allowed (r.2.2 b ?_)⟩
  exact Gacs.Paper.Uniform.Live.Deck23.spared _ _ b false (by omega)

end
end Gacs.Paper.Uniform.Live.Systematic.Repair
