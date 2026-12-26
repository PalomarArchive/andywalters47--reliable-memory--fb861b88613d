module

public import Gacs.Paper.Uniform.LiveBounds

/-! I → F. A mail edit carries the scalar message, the
source slot and the three action tests together. The same
conditional chooses all five outputs. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live

open Template
open scoped Classical
noncomputable section

def Mutation.posted : Mutation → Bool
  | .post _ => true
  | _ => false

def Mutation.moved : Mutation → Bool
  | .move _ _ => true
  | _ => false

def Mutation.holds : Mutation → Bool
  | .keep => true
  | _ => false

def Mutation.source : Mutation → ℕ
  | .move _ m => m
  | _ => 0

structure Action (m d : ℕ) (v : Sample → Mutation) where
  posted : Flag m d (fun x => (v x).posted)
  moved : Flag m d (fun x => (v x).moved)
  holds : Flag m d (fun x => (v x).holds)
  source : Form m d (fun x => (v x).source)
  data : Packet m d (fun x => (v x).replace none)

namespace Action
variable {m d n : ℕ} {u v : Sample → Mutation}

def widen (a : Action m d u) (h : d ≤ n := by decide) : Action m n u :=
  ⟨a.posted.widen h,a.moved.widen h,a.holds.widen h,a.source.widen h,a.data.widen h⟩

def rename (a : Action m d u) (h : ∀ x, u x = v x) : Action m d v := (funext h) ▸ a

def clear : Action m (d+1) (fun _ => .clear) :=
  ⟨Flag.bit false,Flag.bit false,Flag.bit false,Form.const 0,Packet.absent⟩

def keep : Action m (d+1) (fun _ => .keep) :=
  ⟨Flag.bit false,Flag.bit false,Flag.bit true,Form.const 0,Packet.absent⟩

def post {z : Sample → Stamp} (b : Tag m (d+1) z) :
    Action m (d+1) (fun x => .post (z x)) :=
  ⟨Flag.bit true,Flag.bit false,Flag.bit false,Form.const 0,Packet.given b⟩

def move {z : Sample → Stamp} {t : Sample → ℕ}
    (b : Tag m (d+1) z) (k : Form m (d+1) t) :
    Action m (d+1) (fun x => .move (z x) (t x)) :=
  ⟨Flag.bit false,Flag.bit true,Flag.bit false,k,Packet.given b⟩

def choose {p : Sample → Prop} [DecidablePred p] (c : Test m d p)
    (a : Action m d u) (b : Action m d v) :
    Action m (d+2) (fun x => if p x then u x else v x) :=
  ⟨(Flag.choose (p := p) c a.posted b.posted).change
      (by intro x _; by_cases h : p x <;> simp [h]),
   (Flag.choose (p := p) c a.moved b.moved).change
      (by intro x _; by_cases h : p x <;> simp [h]),
   (Flag.choose (p := p) c a.holds b.holds).change
      (by intro x _; by_cases h : p x <;> simp [h]),
   (Form.choose (p := p) c a.source b.source).change
      (by intro x _; by_cases h : p x <;> simp [h]),
   (Packet.choose (p := p) c a.data b.data).rename
      (by intro x; by_cases h : p x <;> simp [h])⟩

def orClear {a : Sample → Letter} {f : Sample → ℕ}
    (msg : Packet m (d+1) a) (k : Form m (d+1) f) :
    Action m (d+3) (fun x => match a x with
      | some z => .move z (f x)
      | none => .clear) :=
  (choose (Flag.yes msg.seen) (move msg.tag k) clear).rename (by
    intro x
    rcases msg.exact x with q|q <;> rw [q] <;> rfl)

def finish {z : Sample → Letter} (a : Action m d u) (t : Packet m d z) :
    Packet m (d+2) (fun x => (u x).replace (z x)) :=
  (Packet.choose (Flag.yes a.holds) t a.data).rename
    (by intro x; cases u x <;> rfl)

end Action
end
end Gacs.Paper.Uniform.Live
