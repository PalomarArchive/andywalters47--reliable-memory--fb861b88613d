module

public import Gacs.Paper.S17.FencePast

/-! §17.2. A wrong receipt off the opening requires an earlier wrong outer member or old actor in the same charged corridor. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed belonging loadAt)
open Locus
variable {j : Bool} {n m K : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}
namespace Fence
variable (w : Fence f I o K a c b)
include w

/-- A direct external issuer pays one unit of Healing.
An internal issuer instead pays for a depth walk to an outer
read. In both cases there is a strictly earlier real read. -/
theorem earlier (guard : cleanCuts A I o a b)
    (loc : chargedAt f I K x t) (out : x ∉ I) (start : c ≤ t)
    (end' : t ≤ b) (bad : stray A o x t) (old : durable (atCell A ⟨x,t⟩) 40000) :
    ∃ y v, c ≤ v ∧ v+s.low/4 ≤ t ∧ chargedAt f I K y v ∧ y ∉ I ∧
      stray A o y v ∧ durable (atCell A ⟨y,v⟩) 42 := by
  obtain ⟨u,v,j,late,h⟩ := w.received loc.inside out start end' bad old
  have col := (w.checked x loc.inside).short end'
  have price := (h.price col w.work w.clock).resolve_right
    ((end'.trans w.limit).trans_lt (add_lt_add (h.first.trans_le
      (le_self_add.trans h.read)) (beforeRelease s))).not_ge
  have pos := loc.payer price
  have bound : c+44*A.M.P.upper ≤ u := by
    rw [show c+45*A.M.P.upper = c+44*A.M.P.upper+A.M.P.upper by ring] at late
    exact le_of_add_le_add_right (late.le.trans h.early.le)
  have prior : c ≤ u := le_self_add.trans bound
  have cost := h.read.trans h.latest
  have stop : u ≤ b := le_self_add.trans (cost.trans end')
  obtain ⟨eq,mem⟩ := h.parent w.work.table col
  have m : (atCell A ⟨x,t⟩).kind = .member := (h.kept _ ⟨h.latest,le_rfl⟩).2
  have live : (atCell A ⟨near A x j,u⟩).kind.live := by rw [mem];trivial
  have inTime := w.warm.le.trans prior
  have tested := w.scans _ pos.inside _ ⟨le_self_add.trans inTime,stop⟩
  have head₀ := w.toScan.head_ok tested (le_add_self.trans inTime) live
  have head₁ := w.toScan.head_ok (w.scans _ loc.inside _ ⟨le_self_add.trans
    (w.warm.le.trans start),end'⟩) (le_add_self.trans (w.warm.le.trans start)) bad.1
  have wrong : stray A o (near A x j) u :=
    ⟨live,fun no => bad.2 (((placed x _ head₁).1 m).trans
      (eq.symm.trans (((placed _ _ head₀).1 mem).symm.trans no)))⟩
  by_cases inside : near A x j ∈ I
  · obtain ⟨_,_,_,wish,_⟩ := h.grant.issued (h.kept v ⟨le_rfl,h.latest⟩).2 w.work.heal
    obtain ⟨y,l,out',z,date,alien,aged⟩ := w.toScan.wish_out inside w.warm.le stop bound
      (fun y l i z e => w.scans _ (neighbor_charged f w.room' l i z).inside _
        ⟨le_self_add.trans (w.warm.le.trans e.1),e.2.trans stop⟩)
      guard wrong mem wish
    exact ⟨_,z,date.1,(add_le_add_left date.2 _).trans cost,
      neighbor_charged f w.room' l j z,out',alien,aged⟩
  exact ⟨_,u,prior,cost,pos,inside,wrong,.inl mem⟩

/-- Induction is over a physical time budget. It covers
arbitrary numbers of returns across the same opening. -/
theorem outer (guard : cleanCuts A I o a b)
    (loc : chargedAt f I K x t) (out : x ∉ I) (start : c ≤ t)
    (end' : t ≤ b) (bad : stray A o x t) (old : durable (atCell A ⟨x,t⟩) 40000) : False := by
  have period : t ≤ a+Gap15.attribSpan s := end'.trans
    (w.short'.trans (add_le_add_right (le_self_add.trans (inside_full s)) _))
  obtain ⟨k,time⟩ : ∃ k, Gap15.byTime s a t k := ⟨_,Gap15.within_J period⟩
  clear period
  induction k generalizing x t with
  | zero =>
    have empty : t ≤ a := by simpa [Gap15.byTime] using time
    exact (le_self_add.trans_lt w.warm).not_ge (start.trans empty)
  | succ k ih =>
    obtain ⟨y,v,h,r,m,n,o,q⟩ := w.earlier guard loc out start end' bad old
    unfold Gap15.byTime at time
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at time
    exact ih m n h (le_self_add.trans (r.trans end')) o (q.more (by decide))
      (le_of_add_le_add_right (r.trans time))
end Fence

end
end Gacs.Paper.Seventeen
