module

public import Gacs.Paper.Uniform.LiveTrack

/-! I → F. Post across a width change, with old
acknowledgment and the explicit sequence of within-source
indices. A hole in that sequence is never filled by an
unqualified downstream read. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Trip
open Template
open scoped Classical
noncomputable section
variable {m : ℕ} {c : Sample → Copy} (r : Trip m 144 c)
  {a b e : Sample → Letter} {i : Sample → Stamp} {j t : Sample → ℕ}

def make (u : Form m 154 j) (v : Form m 154 t) :
    Tag m 159 (fun x => (c x).make (j x) (t x)) :=
  let count := (u.sub r.src.start.widen).mul r.src.width.widen
  let put := (count.add v.widen).div r.dst.width.widen
  ⟨u.widen,r.dst.start.widen.add put,Form.const 0,Flag.bit false,Flag.bit false⟩

def incoming (v : Tag m 149 i) :
    Form m 151 (fun x => (c x).sourceIndex (i x)) :=
  (v.target.sub r.dst.start.widen).mod r.src.width.widen

def advance (u : Form m 151 j) :
    Form m 154 (fun x => if (c x).travel then j x-1 else j x+1) :=
  Form.choose (Flag.yes r.direction).widen (u.sub (Form.const 1)) (u.add (Form.const 1))

theorem attempt (s b l f : Bool) (a : Stamp) (z : Mutation) :
    (if s then z else if b then z else if l then Mutation.post a else if f then .clear else z) =
      (if s then none else if b then none else if l then some (.post a) else
        if f then some .clear else none).getD z := by
  cases s <;> cases b <;> cases l <;> cases f <;> rfl

theorem debut (s f : Bool) (a : Stamp) (z : Mutation) :
    (if s then z else if f then Mutation.post a else z) =
      (if s then none else if f then some (.post a) else none).getD z := by
  cases s <;> cases f <;> rfl

def dispatch (old : Packet m 149 a) (left : Packet m 149 b) (right : Packet m 149 e) :
    Action m 180 (fun x => ((c x).post (Boot.ordinal x) (a x) (e x)).getD
      ((c x).move (Boot.ordinal x) (a x) (b x) (e x))) := by
  let now := (Access.ordinal m).widen (e := 154)
  let v := r.step old left right
  let first := r.make now r.highEnd.widen
  let next := Packet.given (r.make r.next.widen r.lowEnd.widen)
  let ok := Flag.either (r.front false).widen ((right.widen (e := 159)).same next)
  let start := Action.choose (Flag.yes ok) (Action.post first.widen) v.widen
  let j := r.incoming old.tag
  let block := Flag.either (Flag.neg (old.tag.origin.same (Access.ordinal m).widen)).widen
    (Flag.neg (old.same right))
  let send := r.make now (r.advance j)
  let more := Flag.neg (j.same r.lowEnd.widen)
  let close := Action.choose (Flag.yes (r.front true)).widen Action.clear v
  let issue := Action.choose (Flag.yes more).widen (Action.post send.widen) close
  let again := Action.choose (Flag.yes block).widen v.widen issue
  let branch := Action.choose (Flag.yes old.seen).widen again start.widen
  exact (Action.choose (Flag.yes (Flag.neg r.starts)).widen v.widen branch).rename (by
    intro x
    rcases old.exact x with h|h <;> rw [h,Copy.post]
    · exact attempt _ _ _ _ _ _
    exact debut _ _ _ _)

end
end Gacs.Paper.Uniform.Live.Trip
