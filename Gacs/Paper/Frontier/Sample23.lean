module

public import Gacs.Paper.Frontier.Serve23
public import Ports.Row

/-! CLAUDE_1, 24 December 2026. §§8, 18. **One sample at one cell.** A cell that stays open from before a slot until after its window holds, from the end
of the window to the next slot, a blank for a side on which its lane was dark at the last call, and otherwise a word that the sender at the other end
of a standing route showed at one date of the sample. Only this one cell and the route are looked at. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Sample23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Rack23 Rail23 Local23 Road23
set_option maxRecDepth 4600
set_option maxHeartbeats 800000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

/-- The registers at `x`. -/
def store (x : ℤ) (t : Time) : Memory := Caller.bank a.frame j.n (j.h x t)

/-- The dates of one slot at one open cell. `n` is the age of the slot. -/
structure Cell (x : ℤ) (n : ℕ) (L H : Time) (call : Time → Time → Prop) : Prop where
  slot : ∃ q, 0 < q ∧ q ≤ 512 ∧ n = q*Seal23.spacing j.s
  room : 4096*j.s.Q < Seal23.spacing j.s
  young : n+Seal23.spacing j.s ≤ j.s.compute
  order : L ≤ H
  first : ageAt j x L ≤ n
  last : n+4096*j.s.Q ≤ ageAt j x H ∧ ageAt j x H < n+Seal23.spacing j.s
  strand : Verdict.Strand (Set.Icc L H) (ageAt j x) (store a j x) call
  phys : ∀ u v, call u v → PhysicalRead j.A x u v
  role : ∀ t ∈ Set.Icc L H, (j.cell (j.h x t)).2.kind = .member
  listens : ∀ t ∈ Set.Icc L H, n < ageAt j x t → (store a j x t).latch.receiving = true

variable {a j} {x : ℤ} {n : ℕ} {L H u v : Time} {call : Time → Time → Prop}

theorem phase {s : Level} {q n k : ℕ} (h : n = q*Seal23.spacing s) (lo : n ≤ k) (hi : k < n+Seal23.spacing s) :
    k/Seal23.spacing s = q ∧ k%Seal23.spacing s = k-n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lo
  have p : 0 < Seal23.spacing s := by omega
  have r' : r < Seal23.spacing s := by omega
  subst h
  refine ⟨?_,?_⟩
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ p,Nat.div_eq_of_lt r',Nat.zero_add]
  · rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt r',Nat.add_sub_cancel]

namespace Cell
variable (c : Cell a j x n L H call)
include c

/-- In the window the cell is ready to take a word. -/
theorem open' (du : u ∈ Set.Icc L H) (lo : n < ageAt j x u) (hi : ageAt j x u < n+4096*j.s.Q) : Open a j x u := by
  obtain ⟨q,q0,q1,e⟩ := c.slot
  have r := c.room
  obtain ⟨d,m⟩ := phase (s:=j.s) e lo.le (by omega)
  refine ⟨by have := c.young; omega,c.listens u du lo,?_,?_⟩
  · unfold Seal23.resetting; rw [d,m]
    simp only [Bool.and_eq_false_iff,beq_eq_false_iff_ne]; right; omega
  · unfold Seal23.listening; rw [d,m]
    simp only [Bool.and_eq_true,decide_eq_true_eq]; omega

/-- After the window nothing moves. -/
theorem rests (h : call u v) (du : u ∈ Set.Icc L H) (dv : v ∈ Set.Icc L H) (lo : n+4096*j.s.Q ≤ ageAt j x u)
    (hi : ageAt j x u < n+Seal23.spacing j.s) (d : Bool) : Seal23.localPair (store a j x v) d = Seal23.localPair (store a j x u) d := by
  obtain ⟨q,q0,q1,e⟩ := c.slot
  obtain ⟨y,m⟩ := phase (s:=j.s) e (by omega) hi
  have r0 : 0 < j.s.Q := by have := (stages j.s).1; omega
  have live : (a.frame.cell j.n (j.h x v)).2.kind.live := by
    have k : (a.frame.cell j.n (j.h x v)).2.kind = .member := c.role v dv
    rw [k]; trivial
  have p := Own23.pairCall a j (c.phys u v h) live (c.role u du) (by have := c.young; omega) d
  have no : Seal23.resetting j.s (ageAt j x u) = false := by
    unfold Seal23.resetting; rw [y,m]
    simp only [Bool.and_eq_false_iff,beq_eq_false_iff_ne]; right; omega
  have off : Seal23.listening j.s (ageAt j x u) = false := by
    unfold Seal23.listening; rw [y,m]
    simp only [Bool.and_eq_false_iff,decide_eq_false_iff_not]; right; omega
  refine Eq.trans p ?_
  rw [no,off]
  unfold Seal23.receive
  simp only [Bool.false_eq_true,ite_false,ite_self]
  rfl

/-- What holds just after the last call of the window holds at the end. -/
theorem carry (P : Seal23.Pair → Prop) (d : Bool)
    (put : ∀ u ∈ Set.Icc L H, ∀ v ∈ Set.Icc L H, call u v → ageAt j x u+1 = n+4096*j.s.Q → n+4096*j.s.Q ≤ ageAt j x v →
      P (Seal23.localPair (store a j x v) d)) : P (Seal23.localPair (store a j x H) d) := by
  have r := c.room
  have q0 : 0 < j.s.Q := by have := (stages j.s).1; omega
  have top : H ∈ Set.Icc L H := ⟨c.order,le_rfl⟩
  have bot : L ∈ Set.Icc L H := ⟨le_rfl,c.order⟩
  refine c.strand.induct (fun k m => n+4096*j.s.Q ≤ k → k < n+Seal23.spacing j.s → P (Seal23.localPair m d)) L H bot top c.order
    (fun h => by have := c.first; omega) ?_ c.last.1 c.last.2
  intro u v du dv h m up ih lo hi
  have du' : u ∈ Set.Icc L H := du.resolve_right (fun z => by have := z L bot; have := c.first; omega)
  by_cases z : n+4096*j.s.Q ≤ ageAt j x u
  · rw [c.rests h du' dv z (by omega) d]
    exact ih z (by omega)
  exact put u du' v dv h (by omega) lo

/-- **Blank.** If the lane is dark at the last call of the window, the sample is blank. -/
theorem blank (d : Bool)
    (dark : ∀ u ∈ Set.Icc L H, ageAt j x u+1 = n+4096*j.s.Q →
      Deck23.heard (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)) d = false) :
    Seal23.localPair (store a j x H) d = ⟨false,false,false⟩ := by
  refine c.carry (fun p => p = ⟨false,false,false⟩) d fun u du v dv h e _ => ?_
  have q0 : 0 < j.s.Q := by have := (stages j.s).1; omega
  have o := c.open' du (by omega) (by omega)
  have live : (a.frame.cell j.n (j.h x v)).2.kind.live := by
    have k : (a.frame.cell j.n (j.h x v)).2.kind = .member := c.role v dv
    rw [k]; trivial
  exact Own23.hushCall a j (c.phys u v h) live (c.role u du) o.early d o.receiving o.steady o.open' (dark u du e)

/-- **A word.** The sender end of a standing route is safe throughout: the sample holds what the sender showed at one date, with the mark of the route. -/
theorem word {w : Way} (r : Route a j w L H) (short : w.n < 3*j.s.Q) (act : w.active = true)
    (ok : ∀ u ∈ Set.Icc L H, safe j.s (some (ageAt j (w.site (j.s.Q-1)) u)) = true) {m : ℕ} (hm : m < j.s.Q)
    (at' : w.site (Relay23.receiver (road a j w) m) = x) {l : Time} (dl : l ∈ Set.Icc L H) (after : n < ageAt j x l)
    (late : reach j L (Relay23.receiver (road a j w) m) ≤ l)
    (long : ∀ t ∈ Set.Icc L H, n+4096*j.s.Q ≤ ageAt j x t → Relay23.short (cards a j) l ≤ t) :
    ((store a j x H).latch.port (!w.k)).adj = w.touch ∧ ∃ s ∈ Set.Icc L H, ∀ b,
      (store a j x H).narrow (Slot.box (Slot.retrieved (!w.k)) b) =
        (store a j (w.site (if w.k then m else j.s.Q-1-m)) s).narrow (Slot.box Slot.util b) := by
  let Q : Seal23.Pair → Prop := fun p => p.adj = w.touch ∧ ∃ s ∈ Set.Icc L H,
    p.lo = (store a j (w.site (if w.k then m else j.s.Q-1-m)) s).narrow (Slot.box Slot.util false) ∧
    p.hi = (store a j (w.site (if w.k then m else j.s.Q-1-m)) s).narrow (Slot.box Slot.util true)
  have h : Q (Seal23.localPair (store a j x H) (!w.k)) := by
    refine c.carry Q (!w.k) fun u du v dv h e top => ?_
    have call := c.phys u v h
    have q0 : 0 < j.s.Q := by have := (stages j.s).1; omega
    have got := served r short act ok hm dl.1 late (v:=v) ⟨long v dv top,dv.2⟩ (fun s ls sv => by
      have ds : s ∈ Set.Icc L H := ⟨dl.1.trans ls,sv.le.trans dv.2⟩
      rw [at']
      refine c.open' ds (after.trans_le (c.strand.mono l dl s ds ls)) ?_
      rcases le_total s u with z|z
      · have := c.strand.mono s ds u du z; omega
      · have same : ageAt j x s = ageAt j x u := by
          have k : j.h x s = j.h x u := call.held s z sv
          unfold Ballot.ageAt; rw [k]
        omega) v ⟨long v dv top,le_rfl⟩
    obtain ⟨tag,body⟩ := got
    have ac : (road a j w).active = true := act
    rw [ite_eq_left ac] at body
    obtain ⟨s,ds,eq⟩ := body
    have mk : ((store a j (w.site (Relay23.receiver (road a j w) m)) v).latch.port (!w.k)).adj = (w.active && w.touch) := tag
    have e0 (b) : (store a j (w.site (Relay23.receiver (road a j w) m)) v).narrow (Slot.box (Slot.retrieved (!w.k)) b) =
      (store a j (w.site (if w.k then m else j.s.Q-1-m)) s).narrow (Slot.box Slot.util b) := eq false b
    rw [at',act,Bool.true_and] at mk
    rw [at'] at e0
    exact ⟨mk,s,⟨dl.1.trans ds.1,ds.2.trans dv.2⟩,e0 false,e0 true⟩
  obtain ⟨tag,s,ds,z,o⟩ := h
  exact ⟨tag,s,ds,fun b => by cases b; exacts [z,o]⟩

#print axioms blank
#print axioms word
end Cell
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Sample23
