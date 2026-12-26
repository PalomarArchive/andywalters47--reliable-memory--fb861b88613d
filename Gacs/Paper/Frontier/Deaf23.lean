module

public import Gacs.Paper.Frontier.Back23Law
public import Gacs.Paper.Frontier.Own23
public import Gacs.Paper.Uniform.LiveSlot23

/-! §18.3. The silent sample on the real task. A receiving strip cell that listens while no safe
end of the facing colony stood in the last 6QH stores a blank for that side: what it hears is
its own landing mark, and that mark is dark. No assumption on the mail, the path or the sender. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Back23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Stage Stage.Ballot
open WorkBand WorkBand.Cycle WorkBand.Cycle.MailTime
open WorkBand.Loading WorkBand.Loading.Post
open scoped Classical
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 1200000
variable {g : Gacs.Paper.Frontier.Goal} {K : ℕ}
    {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)} {δ : ℝ} {j : Stage a.design δ}
variable {x : ℤ} {t v lo hi : Time} {d : Bool} {i pivot : ℕ}

/-- What a listening cell hears from side `d` is its own stored landing mark for travel `!d`. -/
theorem heard_flag (live : (data j x t).kind.live) (d : Bool) :
    Deck23.heard (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x t)) d =
      flag j x t (!d) true :=
  congrArg (fun m : Memory => (m.rack (!d) true .age).any Live.Stamp.adj)
    (Rail23.itself a.frame j.n (Caller.Field.readAt a j x t) live).2

/-- §18.3. With no safe facing end in the last 6QH, a receiving strip cell that listens stores
a blank for that side. -/
theorem deaf {e : j.Task} (b : Stretch j e.x lo hi pivot) (on : i < j.s.Q)
    (dt : t ∈ Set.Icc lo hi) (dv : v ∈ Set.Icc lo hi)
    (call : PhysicalRead j.A (point j e.x i) t v) (young : heightAt j e.x i t < j.s.compute)
    (rec : (Post.memory j e.x i t).latch.receiving = true)
    (no : Seal23.resetting j.s (heightAt j e.x i t) = false)
    (yes : Seal23.listening j.s (heightAt j e.x i t) = true)
    (late : six j + j.M.P.upper < t)
    (guards : ∀ x, strip j.s e.x x → ∀ w, paid j t w → Fourteen.guard j.M j.h x w true)
    (none : ¬Found e t (!d)) :
    Seal23.localPair (Post.memory j e.x i v) d = ⟨false,false,false⟩ := by
  have id := b.identified on dt
  have role : (data j (point j e.x i) t).kind = .member := id.1
  have dark := silent (d:=!d) late guards on role id.2 none
  refine Own23.hush a j b on dt dv call young d rec no yes ?_
  rw [heard_flag (by rw [role]; decide) d]
  exact dark

/-- §18.3. The same at the call that fixes sample slot `q`: the last age of its window. -/
theorem deafLast {e : j.Task} {q : ℕ} (b : Stretch j e.x lo hi pivot) (on : i < j.s.Q)
    (dt : t ∈ Set.Icc lo hi) (dv : v ∈ Set.Icc lo hi)
    (call : PhysicalRead j.A (point j e.x i) t v) (young : heightAt j e.x i t < j.s.compute)
    (rec : (Post.memory j e.x i t).latch.receiving = true)
    (wide : 4096*j.s.Q ≤ Seal23.spacing j.s) (low : 0 < q) (high : q ≤ 512)
    (age : heightAt j e.x i t = q*Seal23.spacing j.s+4096*j.s.Q-1)
    (late : six j + j.M.P.upper < t)
    (guards : ∀ x, strip j.s e.x x → ∀ w, paid j t w → Fourteen.guard j.M j.h x w true)
    (none : ¬Found e t (!d)) :
    Seal23.localPair (Post.memory j e.x i v) d = ⟨false,false,false⟩ := by
  have hq : 0 < j.s.Q := by have := (stages j.s).1; omega
  have l := Seal23.last wide hq low high
  rw [← age] at l
  exact deaf b on dt dv call young rec l.2 l.1 late guards none

/-- A reset call of an open cell clears both sides, whatever is heard. -/
theorem resetFirst {e : j.Task} {q : ℕ} (b : Stretch j e.x lo hi pivot) (on : i < j.s.Q)
    (dt : t ∈ Set.Icc lo hi) (dv : v ∈ Set.Icc lo hi)
    (call : PhysicalRead j.A (point j e.x i) t v) (young : heightAt j e.x i t < j.s.compute)
    (rec : (Post.memory j e.x i t).latch.receiving = true)
    (pos : 0 < Seal23.spacing j.s) (low : 0 < q) (high : q ≤ 512)
    (age : heightAt j e.x i t = q*Seal23.spacing j.s) (d : Bool) :
    Seal23.localPair (Post.memory j e.x i v) d = ⟨false,false,false⟩ := by
  have l := Seal23.resets pos low high
  rw [← age] at l
  exact Own23.cleared a j b on dt dv call young d rec l

/-- Between the end of a window and the next slot the stored pair does not move. -/
theorem restKeeps {e : j.Task} {q r : ℕ} (b : Stretch j e.x lo hi pivot) (on : i < j.s.Q)
    (dt : t ∈ Set.Icc lo hi) (dv : v ∈ Set.Icc lo hi)
    (call : PhysicalRead j.A (point j e.x i) t v) (young : heightAt j e.x i t < j.s.compute)
    (r0 : 4096*j.s.Q ≤ r) (r1 : r < Seal23.spacing j.s)
    (age : heightAt j e.x i t = q*Seal23.spacing j.s+r) (d : Bool) :
    Seal23.localPair (Post.memory j e.x i v) d = Seal23.localPair (Post.memory j e.x i t) d := by
  have l := Seal23.rests (q:=q) r0 r1
  rw [← age] at l
  exact Own23.kept a j b on dt dv call young d (.inr ⟨l.2,l.1⟩)

#print axioms deaf
#print axioms deafLast
#print axioms resetFirst
#print axioms restKeeps
end
end Gacs.Paper.Frontier.Cradle.Glass.Back23
