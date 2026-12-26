module

public import Gacs.Paper.Frontier.ReceiptFootprint

/-! §§10,18.1. On a dated physical contact between immediate members the address, tag and link bit all come from that same member, on the actual installed floor. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Post
open Caller
def peerBank (i : ℕ) (v : View) (m : Memory) :=
  v.head.addr = i ∧ v.old.rack = m.rack ∧ v.old.narrow = m.narrow

theorem cellPeer (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (d : Bool)
    (live : (P.cell n (q.side d)).2.kind = .member)
    (addr : (P.cell n (q.side d)).2.core.val.addr.val = i) :
    peerBank i ((Caller.Field.portsAt P n q).side d) (bank P n (q.side d)) := by
  cases n with
  | zero =>
    have e := footprint P q d live
    exact ⟨e.1.trans addr,e.2,(Caller.Field.bottomSide P q d live).2⟩
  | succ n =>
    have e := upperprint P q d live
    exact ⟨e.1.trans addr,e.2,(Caller.Field.upperSide P q d live).2⟩

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable {d l : Bool} {f : History}

theorem observe (b : Stretch j o lo hi pivot) (date : u ∈ Set.Icc lo hi) (remote : members j.r j.h x u)
    (on : i < j.s.Q) (ok : k < j.s.Q)
    (place : Gap15.near j.A (point j o i) d = point j x k) :
    peerBank k ((port j o i u).side d) (memory j x k u) := by
  have row := b.strip.rows u date
  have here : Seventeen.member j.A (point j o i) u := (row.2.2 i on).2
  have there : Seventeen.member j.A (Gap15.near j.A (point j o i) d) u := by
    rw [place]; exact (remote.2.2 k ok).2
  have q := j.raw_at here there (b.strip.safe _ on _ date)
  rw [place] at q
  have old : (portsAt j o i u).side d = j.h (point j x k) u := q
  unfold memory
  rw [← old]
  refine cellPeer a.frame j.n _ _ ?_ ?_
  · rw [old]; exact (remote.2.2 k ok).2
  rw [old]
  exact Caller.pitch a j remote ok

theorem fromBank {s : Level} {v : View} {m : Memory}
    (peer : peerBank k v m) (h : carries s f d l m) : carries s f d l v.old := by
  unfold carries
  rw [peer.2.1,peer.2.2]
  exact h

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

