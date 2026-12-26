module

public import Gacs.Paper.Frontier.Listen23
public import Gacs.Paper.Frontier.Light23
public import Gacs.Paper.Frontier.Own23

/-! §18. The positive sample on a real route. While the sending end is safe, the light
reaches every landing place, the landing place listens, and the relay delivers to it one
word its sender really showed. Nothing is asked of the receiver but its own calendar. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Road23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Rack23 Rail23 Local23
open Gacs.Paper.Uniform.Live.Desk.Wave.Line23
set_option maxRecDepth 4600
set_option maxHeartbeats 400000
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

/-- The cell's own side of a listening call: early, open, past its reset, in its window. -/
structure Open (x : ℤ) (u : Time) : Prop where
  early : ageAt j x u < j.s.compute
  receiving : (Caller.bank a.frame j.n (j.h x u)).latch.receiving = true
  steady : Seal23.resetting j.s (ageAt j x u) = false
  open' : Seal23.listening j.s (ageAt j x u) = true

variable {a j} {w : Way} {lo hi v : Time} (r : Route a j w lo hi) {m : ℕ}
include r

/-- A route stays a route on any shorter stretch of time. -/
theorem Route.sub {lo' hi' : Time} (l : lo ≤ lo') (h : hi' ≤ hi) : Route a j w lo' hi' where
  form := r.form
  path := r.path
  live := fun i on t d => r.live i on t ⟨l.trans d.1,d.2.trans h⟩
  tests := fun i on t d => r.tests i on t ⟨l.trans d.1,d.2.trans h⟩
  young := fun i on t d => r.young i on t ⟨l.trans d.1,d.2.trans h⟩
  address := fun i on t d => r.address i on t ⟨l.trans d.1,d.2.trans h⟩
  member := fun i on t d => r.member i on t ⟨l.trans d.1,d.2.trans h⟩
  ahead := fun i on t d => r.ahead i on t ⟨l.trans d.1,d.2.trans h⟩
  behind := fun i on t d => r.behind i on t ⟨l.trans d.1,d.2.trans h⟩
  crossed := fun act two i e t d => r.crossed act two i e t ⟨l.trans d.1,d.2.trans h⟩
  joined := fun i on ne t d => r.joined i on ne t ⟨l.trans d.1,d.2.trans h⟩
  quiet := fun act t d => r.quiet act t ⟨l.trans d.1,d.2.trans h⟩

/-- §18. A safe sending end serves the landing place of every address. -/
theorem served (short : w.n < 3*j.s.Q) (act : w.active = true)
    (ok : ∀ u ∈ Set.Icc lo hi, safe j.s (some (ageAt j (w.site (j.s.Q-1)) u)) = true)
    (hm : m < j.s.Q) {lo' : Time} (l : lo ≤ lo')
    (late : reach j lo (Relay23.receiver (road a j w) m) ≤ lo')
    (range : v ∈ Set.Icc (Relay23.short (cards a j) lo') hi)
    (ear : ∀ u, lo' ≤ u → u < v → Open a j (w.site (Relay23.receiver (road a j w) m)) u) :
    ∀ t ∈ Set.Icc (Relay23.short (cards a j) lo') v, Relay23.received (road a j w) lo' m t := by
  have q := r.form.bounds
  have fl := Way.flat r.form
  have o : Relay23.orient (road a j w) m < j.s.Q := by
    change (if w.k then m else j.s.Q-1-m) < j.s.Q; split <;> omega
  have ix : Relay23.receiver (road a j w) m = w.n-j.s.Q+Relay23.orient (road a j w) m := rfl
  refine delivered (r.sub l le_rfl) hm range (fun u lu uv => ?_)
  have e := ear u lu uv
  exact ⟨e.early,e.receiving,e.steady,e.open',
    hears r short act true ok (by omega) (by omega) (late.trans lu) (uv.le.trans range.2)⟩

/-- §18. A landing place that hears nothing on its lane stores a blank for that side. -/
theorem unheard {i : ℕ} {u t : Time} (on : i < w.n) (home : w.n-j.s.Q ≤ i)
    (call : PhysicalRead j.A (w.site i) u t) (du : u ∈ Set.Icc lo hi) (dt : t ∈ Set.Icc lo hi)
    (e : Open a j (w.site i) u)
    (dark : Deck23.heard (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j (w.site i) u)) (!w.k) = false) :
    Seal23.localPair (Caller.bank a.frame j.n (j.h (w.site i) t)) (!w.k) = ⟨false,false,false⟩ :=
  Own23.hushCall a j call (r.live i on t dt) ((r.member i on u du).mpr (.inr home)) e.early (!w.k)
    e.receiving e.steady e.open' dark

/-- §18. With no sender behind it, a listening landing place stores a blank. -/
theorem alone {i : ℕ} {u t : Time} (short : w.n < 3*j.s.Q) (act : w.active = false) (on : i < w.n)
    (call : PhysicalRead j.A (w.site i) u t)
    (low : lo+((i+1 : ℕ) : Time)*(2*j.A.M.P.upper) ≤ u) (dt : t ∈ Set.Icc lo hi)
    (e : Open a j (w.site i) u) :
    Seal23.localPair (Caller.bank a.frame j.n (j.h (w.site i) t)) (!w.k) = ⟨false,false,false⟩ := by
  have sh := r.form.shape
  rw [ite_eq_right (by rw [act]; decide)] at sh
  have uh : u ≤ hi := call.before.le.trans dt.2
  exact unheard r on (by omega) call ⟨le_self_add.trans low,uh⟩ dt e (deaf r short act on low uh)

/-- §18. While the sending end is not safe, a listening landing place stores a blank. -/
theorem unready {i : ℕ} {u t : Time} (short : w.n < 3*j.s.Q) (act : w.active = true)
    (bad : ∀ z ∈ Set.Icc lo hi, safe j.s (some (ageAt j (w.site (j.s.Q-1)) z)) = false)
    (on : i < w.n) (home : w.n-j.s.Q ≤ i)
    (call : PhysicalRead j.A (w.site i) u t) (low : reach j lo i ≤ u) (dt : t ∈ Set.Icc lo hi)
    (e : Open a j (w.site i) u) :
    Seal23.localPair (Caller.bank a.frame j.n (j.h (w.site i) t)) (!w.k) = ⟨false,false,false⟩ := by
  have fl := Way.flat r.form
  have uh : u ≤ hi := call.before.le.trans dt.2
  have lu : lo ≤ u := le_self_add.trans low
  exact unheard r on home call ⟨lu,uh⟩ dt e (hears r short act false bad (by omega) on low uh)

#print axioms served
#print axioms alone
#print axioms unready
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Road23
