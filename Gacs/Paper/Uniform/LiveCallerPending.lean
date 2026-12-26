module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Uniform.LiveCallerPin
public import Gacs.Paper.Uniform.LiveFinalMask

/-! §19.11. Each of the three real Process windows issues the complement encoder for its full paid length on every non-Wipe order. The input slot and destination are those of the actual visit. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

namespace PulseIO
open Parity Parity.Pulse Parity.Pulse.BusRun Twenty
variable {w : Visit} {j : Fin 3} {k r t : ℕ}
open Last Systematic.ReadBack

def opening (s : Level) (l : Fin 3) := Last.span s l.val + afterRead ⟨s,0,305⟩

theorem times (s : Level) (j : Fin 3) :
    s.process ≤ opening s j ∧ opening s j + fee s < Caller.due s := by
  let w : Visit := ⟨s,0,305⟩
  have e : opening s j + fee s = Last.span s (j.val+1) := by
    change Last.base w + j.val*w.passCost + afterRead w + w.code =
      Last.base w + (j.val+1)*w.passCost
    rw [Nat.succ_mul, Nat.add_assoc _ (afterRead w),← ReadBack.priced,Nat.add_assoc]
  rw [e]
  exact ⟨(past s _).trans le_self_add,(Last.ordered j.isLt).trans_lt (Last.last s)⟩

theorem active (q : Ten.Input View) (d : Control.D s) (m : Memory)
    (center : q.center.head = face d m.fresh) (prior : q.center.old = m)
    (live : d.kind = .member) (alive : m.votes.order%4 ≠ 1) (bound : Caller.due s < s.growing)
    (l : Fin 3) (t aux : ℕ) (start : opening s l ≤ t) (end' : t < opening s l + fee s)
    (age : d.core.val.age.val = t) :
    selected s ⟨.guarded,305,aux⟩ q =
      {pending := some (request (Last.reads d) l (t-opening s l))} := by
  have e : selected s ⟨.guarded,305,aux⟩ q = Last.issued d m aux := by
    unfold selected;rw [center,prior];rfl
  have pay := (times s l).2
  let z := t-opening s l
  have len : z < (Last.reads d).code := by change z < fee s;unfold z;omega
  have abs : opening s l = s.process + (Last.reads d).refreshCost +
      l.val*(Last.reads d).passCost + afterRead (Last.reads d) := rfl
  have eq : d.core.val.age.val - s.process - (Last.reads d).refreshCost = Last.within (Last.reads d) l z := by
    unfold Last.within z;omega
  rw [e,Last.task live (by omega) alive _ (by omega),eq]
  erw [Last.replay (symbol s aux m.votes.order) l len]
  rfl

def ops (s : Level) (j : Fin 3) (i t : ℕ) :=
  let w : Visit := ⟨s,(i:ℤ),305⟩
  draw (w.comp false resultSlot (Slot.vote j.val) (t-opening s j))

/-- The encode ages lie inside the protection window, where the arm issues the same encode row. -/
theorem tick (q : Ten.Input View) (d : Control.D s) (m : Memory)
    (center : q.center.head = face d m.fresh) (prior : q.center.old = m)
    (live : d.kind = .member)
    (l : Fin 3) (t aux i : ℕ) (advance : Bool) (start : opening s l ≤ t)
    (end' : t < opening s l + fee s) (age : d.core.val.age.val = t)
    (addr : d.core.val.addr.val = (i:ℤ))
    {r : ℕ} (scale : Height.Scale s.plan r) (inside : i < s.Q)
    (ok : own k) (free : (ops s l i t).move k = none) :
    (issueWith Recover.Receiver.program s ⟨.guarded,305,aux⟩ q false advance).mail.narrow k =
      actBit (operand q) (m.narrow k) ((ops s l i t).action k) := by
  have employed : q.center.head.member = true := by rw [center];exact decide_eq_true live
  let v : Visit := ⟨s,(i:ℤ),305⟩
  have hd : q.center.head.addr = (i:ℤ) := by rw [center]; exact addr
  have ag : q.center.head.age = t := by rw [center]; exact age
  have op : opening s l = Protection.begin v + l.val*v.passCost + Protection.afterRead v := rfl
  have fe : fee s = v.code := rfl
  have pc : v.passCost = Protection.afterRead v + v.code := ReadBack.priced v
  have three := Nat.mul_le_mul_right v.passCost (show l.val+1 ≤ 3 by omega)
  rw [Nat.succ_mul] at three
  have en : Protection.endAt v = Protection.begin v + (3*v.passCost + v.gap) := rfl
  have on : Protection.begin v ≤ t := by omega
  have off : t < Protection.endAt v := by omega
  have row : (issueWith Recover.Receiver.program s ⟨.guarded,305,aux⟩ q false advance).mail.narrow =
      weave q (visible (Protection.branch (Frontier.Binary.width s.next + aux)
        Recover.Receiver.program ⟨s,q.center.head.addr,305⟩
        (q.center.head.age - Protection.begin ⟨s,q.center.head.addr,305⟩))
        (fun j => (q.side j).head.live)) := by
    rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ (by
      rw [ag]; exact le_trans (by have := stages s; omega) (le_trans (Nat.le_add_right s.process _) on))]
    dsimp only [rawIssue]
    rw [Protection.route,ite_eq_left (by
      rw [Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨employed,?_,?_⟩
      · rw [hd,ag]; exact on
      · rw [hd,ag]; exact off)]
  rw [hd,ag] at row
  have e : t - Protection.begin v =
      l.val*v.passCost + (Protection.afterRead v + (t - opening s l)) := by omega
  have z : t - opening s l < v.code := by omega
  have same : (Recover.Receiver.program ⟨v.s,v.addr,t-opening s l,.complement,false,
      whole resultSlot,whole (Slot.vote l.val)⟩).narrow = ops s l i t := rfl
  have put := (TailRails.encodeFree v scale
    (show v.addr.toNat < v.s.Q from (Int.toNat_natCast i).trans_lt inside) (t-opening s l) false l).1
  rw [same] at put
  rw [e,encodeAt _ _ v l.isLt z,same] at row
  rw [congrFun row k,armPin q _ ok put free,prior]

end PulseIO

end
end Gacs.Paper.Uniform.Live.Caller

