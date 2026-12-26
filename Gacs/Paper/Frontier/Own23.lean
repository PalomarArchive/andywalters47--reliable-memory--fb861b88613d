module

public import Gacs.Paper.Frontier.Local23
public import Gacs.Paper.Frontier.Seen23
public import Gacs.Paper.Frontier.WorkBandHistory

/-! §18.3. The first owed premise of commonLatch. Every early call of a cell of the
task's own strip is the selector, read with its two neighbours' stored memories. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Own23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot
open WorkBand.Loading
set_option maxRecDepth 4600
set_option maxHeartbeats 400000

/-- The selector reads of a neighbour only its wave bit. -/
theorem sides (q step i age : ℕ) (v v' : Ten.Input View) (tap : Seal23.Tap) (raw : Memory)
    (c : v'.center.old = v.center.old)
    (w : ∀ say d, Seal23.poll q i say v' d = Seal23.poll q i say v d) :
    Seal23.select q step i age v' tap raw = Seal23.select q step i age v tap raw := by
  unfold Seal23.select
  simp only [c,w]

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v : Time} {pivot i k : ℕ}

/-- A cell of the strip sees its neighbour in the strip with that neighbour's stored thread. -/
theorem beside (b : Stretch j o lo hi pivot) (on : i < j.s.Q) (hk : k < j.s.Q) (dt : t ∈ Set.Icc lo hi)
    (d : Bool) (step : Gap15.near j.A (point j o i) d = point j o k) :
    ((Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j (point j o i) t)).side d).old.narrow =
      (Post.memory j o k t).narrow := by
  have here : (j.A.F (j.h (point j o i) t)).kind.live := by
    rw [show (j.A.F (j.h (point j o i) t)).kind = .member from (b.identified on dt).1]; trivial
  have there : (j.A.F (j.h (point j o k) t)).kind.live := by
    rw [show (j.A.F (j.h (point j o k) t)).kind = .member from (b.identified hk dt).1]; trivial
  have tc := Rail23.touches j (r:=d) here (step ▸ there) (b.strip.safe i on t dt)
  have side : (Caller.Field.readAt a j (point j o i) t).side d = j.h (point j o k) t := tc.2.trans (congrArg (j.h · t) step)
  have sh := Rail23.shown a.frame j.n (Caller.Field.readAt a j (point j o i) t) d (side ▸ there)
  exact sh.2.1.trans (congrArg (fun z => (Caller.bank a.frame j.n z).narrow) side)

/-- OWED 1 on the strip itself. -/
theorem localRule (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
    (dt : t ∈ Set.Icc lo hi) (dv : v ∈ Set.Icc lo hi)
    (call : PhysicalRead j.A (point j o i) t v) (young : heightAt j o i t < j.s.compute) :
    ∃ (view : Ten.Input View) (tap : Seal23.Tap) (raw : Memory),
      view.center.old = Post.memory j o i t ∧
      (0 < i → (view.side false).old = Post.memory j o (i-1) t) ∧
      (i+1 < j.s.Q → (view.side true).old = Post.memory j o (i+1) t) ∧
      Post.memory j o i v =
        Seal23.select j.s.Q (Seal23.spacing j.s) i (heightAt j o i t) view tap raw := by
  have idt := b.identified on dt
  have idv := b.identified on dv
  have live : (a.frame.cell j.n (j.h (point j o i) v)).2.kind.live := by
    have h : (a.frame.cell j.n (j.h (point j o i) v)).2.kind = .member := idv.1
    rw [h]; trivial
  obtain ⟨old,sel⟩ := Local23.selectStep a j call live idt.1 young
  let v₀ := Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j (point j o i) t)
  let nb (d : Bool) : Memory := if d then Post.memory j o (i+1) t else Post.memory j o (i-1) t
  let view : Ten.Input View := ⟨v₀.center,fun d => {v₀.side d with old := nb d},v₀.adjacent⟩
  have ad : (a.frame.cell j.n (j.h (point j o i) t)).2.core.val.addr.val.toNat = i := by
    have h : (a.frame.cell j.n (j.h (point j o i) t)).2.core.val.addr.val = (i:ℤ) := idt.2
    rw [h]; rfl
  rw [ad] at sel
  refine ⟨view,_,_,old,fun _ => rfl,fun _ => rfl,sel.trans (sides _ _ _ _ v₀ view _ _ rfl ?_).symm⟩
  intro say d
  unfold Seal23.poll
  dsimp only
  cases d with
  | false =>
    by_cases z : 0 < i
    · have e := beside a j b on (show i-1 < j.s.Q by omega) dt false (by
        unfold Gap15.near Ten.shift point Nineteen.place
        rw [show j.A.M.B = j.s.B from rfl]
        push_cast [Nat.cast_sub z]
        ring)
      exact congrArg (fun m : Thread => _ || (_ && m (16+false.toNat))) e.symm
    rw [decide_eq_false z]; rfl
  | true =>
    by_cases z : i+1 < j.s.Q
    · have e := beside a j b on z dt true (by
        unfold Gap15.near Ten.shift point Nineteen.place
        rw [show j.A.M.B = j.s.B from rfl]
        push_cast
        simp only [ite_true]
        ring)
      exact congrArg (fun m : Thread => _ || (_ && m (16+true.toNat))) e.symm
    rw [decide_eq_false (show ¬i+1 < (a.frame.lev j.n).Q from z)]; rfl

#print axioms localRule

/-- What the selector does to one side's stored pair. -/
theorem pair_of_select {s : Level} {addr age : ℕ} {v : Ten.Input View} {tap : Seal23.Tap} {m raw : Memory}
    (h : m = Seal23.select s.Q (Seal23.spacing s) addr age v tap raw) (d : Bool) :
    Seal23.localPair m d = Seal23.receive v.center.old (Seal23.resetting s age)
      (Seal23.listening s age) tap d := by
  subst h; cases d <;> rfl

/-- One early call of any member: its stored pair for side `d` afterwards, with the real tap. -/
theorem pairCall {x : ℤ} {u w : Time} (call : PhysicalRead j.A x u w)
    (live : (a.frame.cell j.n (j.h x w)).2.kind.live)
    (mem : (a.frame.cell j.n (j.h x u)).2.kind = .member)
    (young : ageAt j x u < j.s.compute) (d : Bool) :
    Seal23.localPair (Caller.bank a.frame j.n (j.h x w)) d =
      Seal23.receive (Caller.bank a.frame j.n (j.h x u)) (Seal23.resetting j.s (ageAt j x u))
        (Seal23.listening j.s (ageAt j x u))
        (Deck23.tap j.s (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u))
          (Deck23.heard (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)))) d := by
  obtain ⟨old,sel⟩ := Local23.selectStep a j call live mem young
  exact (pair_of_select sel d).trans (congrArg (fun m => Seal23.receive m _ _ _ d) old)

/-- A receiving member that listens and hears nothing on side `d` stores a blank there. -/
theorem hushCall {x : ℤ} {u w : Time} (call : PhysicalRead j.A x u w)
    (live : (a.frame.cell j.n (j.h x w)).2.kind.live)
    (mem : (a.frame.cell j.n (j.h x u)).2.kind = .member)
    (young : ageAt j x u < j.s.compute) (d : Bool)
    (rec : (Caller.bank a.frame j.n (j.h x u)).latch.receiving = true)
    (no : Seal23.resetting j.s (ageAt j x u) = false)
    (yes : Seal23.listening j.s (ageAt j x u) = true)
    (dark : Deck23.heard (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)) d = false) :
    Seal23.localPair (Caller.bank a.frame j.n (j.h x w)) d = ⟨false,false,false⟩ := by
  rw [pairCall a j call live mem young d,no,yes]
  unfold Seal23.receive Deck23.tap
  simp only [rec,dark,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,Option.getD_some]

/-- One early call of a strip cell: its stored pair for side `d` afterwards. -/
theorem pairStep (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
    (dt : t ∈ Set.Icc lo hi) (dv : v ∈ Set.Icc lo hi)
    (call : PhysicalRead j.A (point j o i) t v) (young : heightAt j o i t < j.s.compute) (d : Bool) :
    Seal23.localPair (Post.memory j o i v) d =
      Seal23.receive (Post.memory j o i t) (Seal23.resetting j.s (heightAt j o i t))
        (Seal23.listening j.s (heightAt j o i t))
        (Deck23.tap j.s (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j (point j o i) t))
          (Deck23.heard (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j (point j o i) t)))) d := by
  have idt := b.identified on dt
  have idv := b.identified on dv
  have live : (a.frame.cell j.n (j.h (point j o i) v)).2.kind.live := by
    have h : (a.frame.cell j.n (j.h (point j o i) v)).2.kind = .member := idv.1
    rw [h]; trivial
  obtain ⟨old,sel⟩ := Local23.selectStep a j call live idt.1 young
  exact (pair_of_select sel d).trans (congrArg (fun m => Seal23.receive m _ _ _ d) old)

/-- A receiving cell that listens and hears nothing stores a blank. -/
theorem hush (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
    (dt : t ∈ Set.Icc lo hi) (dv : v ∈ Set.Icc lo hi)
    (call : PhysicalRead j.A (point j o i) t v) (young : heightAt j o i t < j.s.compute) (d : Bool)
    (rec : (Post.memory j o i t).latch.receiving = true)
    (no : Seal23.resetting j.s (heightAt j o i t) = false)
    (yes : Seal23.listening j.s (heightAt j o i t) = true)
    (dark : Deck23.heard (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j (point j o i) t)) d = false) :
    Seal23.localPair (Post.memory j o i v) d = ⟨false,false,false⟩ := by
  rw [pairStep a j b on dt dv call young d,no,yes]
  unfold Seal23.receive Deck23.tap
  simp only [rec,dark,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,Option.getD_some]

/-- A receiving cell at a reset call stores a blank. -/
theorem cleared (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
    (dt : t ∈ Set.Icc lo hi) (dv : v ∈ Set.Icc lo hi)
    (call : PhysicalRead j.A (point j o i) t v) (young : heightAt j o i t < j.s.compute) (d : Bool)
    (rec : (Post.memory j o i t).latch.receiving = true)
    (yes : Seal23.resetting j.s (heightAt j o i t) = true) :
    Seal23.localPair (Post.memory j o i v) d = ⟨false,false,false⟩ := by
  rw [pairStep a j b on dt dv call young d,yes]
  unfold Seal23.receive
  simp only [rec,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]

/-- Outside reset and listening, and whenever the latch is closed, the pair is kept. -/
theorem kept (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
    (dt : t ∈ Set.Icc lo hi) (dv : v ∈ Set.Icc lo hi)
    (call : PhysicalRead j.A (point j o i) t v) (young : heightAt j o i t < j.s.compute) (d : Bool)
    (idle : (Post.memory j o i t).latch.receiving = false ∨
      (Seal23.resetting j.s (heightAt j o i t) = false ∧ Seal23.listening j.s (heightAt j o i t) = false)) :
    Seal23.localPair (Post.memory j o i v) d = Seal23.localPair (Post.memory j o i t) d := by
  rw [pairStep a j b on dt dv call young d]
  unfold Seal23.receive
  rcases idle with z|⟨x,y⟩
  · simp only [z,Bool.not_false,ite_true]
  simp only [x,y,Bool.false_eq_true,ite_false,ite_self]

#print axioms hush
#print axioms hushCall
#print axioms kept
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Own23
