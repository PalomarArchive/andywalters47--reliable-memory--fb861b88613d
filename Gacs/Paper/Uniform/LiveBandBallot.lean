module

public import Gacs.Paper.Uniform.LiveBandLoad

/-! §19.11. An entire ballot window produces the parity bits of its three agreeing candidates. The old Pl-redun indices and all untargeted input pairs remain available. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


variable {A : ℕ} {w : Body s.next} {ok : Height.Scale s.plan r}
variable {g : TableAt} {q : Task}

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s) (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem tally (run : SpanAt v y n N g)
    (off : ∀ i t, t < N → g i t = q) (pos : 0 < N)
    (B : Ballot s q k a) (l : k < 30) (u : a+2 < 30) (fit : Repair.enough s.next A)
    (yes : ∀ j < 3, Coded v d x n A (a+j) ok w) :
    Coded v d x (n+N) A k ok w := by
  intro e
  refine chosen h reads md cd room run off pos B l u (e.inside ok fit) e.bit _ ?_
  intro j low high
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le low
  exact yes b (by omega) e

omit h reads md cd room in
theorem voting {u : Bool}
    (run : SpanAt v y n ((bench p s).cycle u) (one p s u a)) :
    SpanAt v y (n+voteAt (bench p s) u) s.next.Q (fun _ _ => Live.tally (votedSlot u) 19) := by
  apply run.piece
  · have b := tail (bench p s) u
    unfold shiftAt backAt at b
    exact (Nat.le_add_right _ _).trans b
  intro i t e
  exact atVote (visitAt p s i) u a t e

omit h reads md cd room in
theorem noVote {u : Bool} (k : ℕ) (f : k ≠ votedSlot u) :
    untouched s (Live.tally (votedSlot u) 19) k := by
  apply Bands.gate
  intro o e b w
  exact ⟨e,by simpa only [Mail.code,Orders.majority,Orders.act,Mail.equality,f,false_and,ite_false]
    using w⟩

omit h reads md cd room in
theorem sliceFree (s : Level) (w : Visit) (u : Bool) (j : ℕ)
    (e : k = Slot.redun ∨ ∃ l < j, k = Slot.check l) (size : j < 3) (t : ℕ) :
    untouched s (w.slice u j t) k := by
  have a : k < 22 ∧ k ≠ Slot.decoded ∧ k ≠ Slot.check j := by
    rcases e with eq|⟨l,u,eq⟩ <;> subst k <;>
      simp only [Slot.check,Slot.decoded,Slot.redun] <;> omega
  clear e
  unfold Visit.slice
  dsimp only
  split
  · exact Bands.idle _ _
  split
  · split
    · apply Bands.codec s w _ true _ _ _ (by omega)
      change k ≠ Slot.plUpdate _
      exact ((a.1.trans_le (by decide : 22 ≤ 25)).trans_le (Nat.le_add_right 25 _)).ne
    split
    · exact Bands.idle _ _
    exact Bands.codec s w _ false _ _ _ (by omega) a.2.2
  split
  · exact Bands.codec s w _ true _ _ _ (by omega) a.2.1
  exact Bands.codec s w _ false _ _ _ (by omega) a.2.2

theorem still {u : Bool}
    (run : SpanAt v y n ((bench p s).cycle u) (one p s u a)) :
    Stays v d x (n+60*s.next.Q) (n+backAt (bench p s) u) Slot.redun := by
  have step (l : ℕ) (e : l ≤ 3) :
      Stays v d x (n+60*s.next.Q) (votes (bench p s) n l u) Slot.redun := by
    induction l with
    | zero => rw [votes,Nat.zero_mul,Nat.add_zero];exact Bands.same _ _ _ _ _
    | succ l ih =>
      rw [votes,Nat.succ_mul l,← Nat.add_assoc]
      exact (ih (by omega)).next (holds h reads md cd room (by decide)
        (passAt run l e) (fun i t _ => sliceFree s (visitAt p s i) u l (.inl rfl) e t))
  have b := step 3 le_rfl
  rw [votes,Nat.add_assoc] at b
  rw [backAt,← Nat.add_assoc]
  exact b.next (holds h reads md cd room (by decide) (voting run)
    (fun _ _ _ => noVote _ (by cases u <;> decide)))


end
end Gacs.Paper.Uniform.Live.Parity.Bands

