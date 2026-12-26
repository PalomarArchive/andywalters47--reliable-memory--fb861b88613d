module

public import Tide23.Pin
public import Tide23.RawHop

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {a c t : Time} {o y : ℤ} {k i : ℕ} {d : Bool}


namespace Tide
variable {x n z : ℤ} {m : ℕ} {b u : Time}

theorem rewind_raw (qt : Quiet j.s j.L j.h x a t) (ready : 2*j.s.high ≤ a)
    (past : a+j.s.high < u) (now : u ≤ t) (span : t ≤ a+reachSpan j.s)
    (stock : Mature (atCell j.A ⟨x,t⟩) m) (limit : m ≤ lossJ j.s)
    (germ : (atCell j.A ⟨x,t⟩).kind = .germ) :
    let old := atCell j.A ⟨x,u⟩
    Mature old (m+15000000*j.s.Q) ∧ old.kind = .germ ∧
      old.addr.val = (atCell j.A ⟨x,t⟩).addr.val := by
  have law := j.table (Ridge.Sprout.funds j)
  have c := j.quiet_column qt ready
  have pp : a+j.A.M.P.upper < u := past
  have intact := c.old_unbroken law j.orders span stock limit
  obtain ⟨h⟩ := c.lifetime (z':=⟨x,t⟩) now
    (fun _ l => c.old_live intact (pp.trans_le l.1) l.2 law stock.live)
    pp le_rfl (j.quiet_see qt ready (le_self_add.trans past.le) now) span
  have high := h.older_role law stock
  have raw := raw_before law h germ
  refine ⟨⟨high.live,high.former,high.age.trans ?_⟩,raw.1,?_⟩
  · exact Nat.add_le_add_left (Nat.add_le_add_left h.charges _) _
  rw [raw.2]

def across (s : Level) (x n : ℤ) := x+n*(s.B:ℤ)

/-- Visit a requested raw address in either direction, proceeding only
while the next support is internal to the complete germ interval. -/
theorem walk (ready : 2*j.s.high ≤ a) (past : a+j.s.high < c)
    (wait : c+oldLag j.s i ≤ t) (tv : t ≤ e.v) (window : e.v ≤ a+reachSpan j.s)
    (bounds : -2*(j.s.Q:ℤ) ≤ z ∧ z < 3*(j.s.Q:ℤ)) (dist : |z-n| = (i:ℤ))
    (quiet : ∀ l ∈ Set.Icc (min n z) (max n z), Quiet j.s j.L j.h (across j.s x l) a t)
    (stock : Mature (atCell j.A ⟨across j.s x n,t⟩) m)
    (limit : m+802*i+15000000*j.s.Q ≤ lossJ j.s)
    (germ : (atCell j.A ⟨across j.s x n,t⟩).kind = .germ)
    (addr : (atCell j.A ⟨across j.s x n,t⟩).addr.val = n)
    (au : a+j.s.high < u) (uc : u ≤ c) :
    let old := atCell j.A ⟨across j.s x z,u⟩
    old.kind = .germ ∧ old.addr.val = z := by
  induction i generalizing n m t with
  | zero =>
    have same : n = z := by
      rw [Nat.cast_zero,abs_eq_zero] at dist
      omega
    subst n
    have qt := quiet z ⟨min_le_left ..,le_max_left ..⟩
    have through := uc.trans (le_self_add.trans wait)
    have q := rewind_raw qt ready au through (tv.trans window) stock (by omega) germ
    exact ⟨q.2.1,q.2.2.trans addr⟩
  | succ i ih =>
    let dir := decide (n < z)
    have step : (n + sign dir) ∈ Set.Icc (min n z) (max n z) ∧
        |z-(n+sign dir)| = (i:ℤ) ∧ n ≠ germEnd j.s dir := by
      by_cases go : n < z
      · simp only [dir,go,decide_true,sign,germEnd,ite_true,Set.mem_Icc,
          min_eq_left go.le,max_eq_right go.le]
        rw [abs_of_nonneg (by omega)] at dist
        rw [abs_of_nonneg (by omega)]
        omega
      simp only [dir,go,decide_false,sign,germEnd,Bool.false_eq_true,ite_false,Set.mem_Icc,
        min_eq_right (le_of_not_gt go),max_eq_left (le_of_not_gt go)]
      rw [abs_of_nonpos (by omega)] at dist
      rw [abs_of_nonpos (by omega)]
      omega
    obtain ⟨w,warm,eq⟩ := old_lag ((add_lt_add_left past _).trans_le wait)
    have qt := quiet n ⟨min_le_left ..,le_max_left ..⟩
    obtain ⟨v,range,older,germ',addr'⟩ := raw_hop qt ready
      (le_self_add.trans_lt warm) eq tv window stock (by omega) germ
      (d:=dir) (by rw [addr];exact step.2.2)
    have toward : Gap15.near j.A (across j.s x n) dir = across j.s x (n+sign dir) := by
      change Ten.shift _ dir j.s.B = _
      cases dir <;> simp [across,Ten.shift,sign] <;> ring
    rw [toward] at older germ' addr'
    rw [addr] at addr'
    have price : oldLag j.s (i+1) = oldLag j.s i+533*j.s.high := by simp [oldLag,add_mul]
    rw [price,←add_assoc] at wait
    have paid : c+oldLag j.s i ≤ w := le_of_add_le_add_right (wait.trans eq.ge)
    apply ih (paid.trans range.1) (range.2.trans tv) step.2.1 _ older (by omega) germ' addr'
    intro l hl
    have sub := step.1
    simp only [Set.mem_Icc] at hl sub
    exact (quiet l (Set.mem_Icc.mpr (by omega))).inside le_rfl range.2

/-- The common inner colony and precisely the two outer colonies
on the chosen side. -/
def lane (s : Level) (d : Bool) (i : ℤ) :=
  if d then 0 ≤ i ∧ i < 3*(s.Q:ℤ) else -2*(s.Q:ℤ) ≤ i ∧ i < (s.Q:ℤ)

def leftEdge (s : Level) (x : ℤ) (d : Bool) :=
  if d then x else x-2*(s.next.B:ℤ)

/-- First enlarge by five percent of the upper width on each side.
The five lower pitches required by Quiet are additional. -/
def band (s : Level) (x : ℤ) (d : Bool) (p : ℤ) :=
  20*leftEdge s x d-(s.next.B:ℤ) ≤ 20*p ∧
    20*p < 20*leftEdge s x d+61*(s.next.B:ℤ)

theorem lane_inside {s : Level} (l : lane s d z) : band s x d (across s x z) := by
  have B : 0 < (s.B:ℤ) := by exact_mod_cast (limits s).2.1
  unfold band leftEdge across
  rw [(limits s).1,Nat.cast_mul]
  cases d <;> simp only [lane,Bool.false_eq_true,ite_false,ite_true] at l ⊢
  · have lo := mul_le_mul_of_nonneg_right l.1 B.le
    rw [mul_assoc] at lo
    have hi := mul_lt_mul_of_pos_right l.2 B
    omega
  have lo := mul_nonneg l.1 B.le
  have hi := mul_lt_mul_of_pos_right l.2 B
  rw [mul_assoc] at hi
  omega

structure Epoch (j : MachineStage g) (e : j.New) (P w : Time) (k : ℕ) : Prop where
  early : 10*j.s.high ≤ P
  wait : w = P+4200*halfRead j.s
  before : w ≤ e.v
  span : e.v ≤ P+reachSpan j.s
  inside : k < j.s.Q
  quiet : Quiet j.s j.L j.h (across j.s e.x k) P w
  mature : Mature (atCell j.A ⟨across j.s e.x k,w⟩) (15000000*j.s.Q)
  germ : (atCell j.A ⟨across j.s e.x k,w⟩).kind = .germ
  addr : (atCell j.A ⟨across j.s e.x k,w⟩).addr.val = (k:ℤ)

structure Slab (j : MachineStage g) (e : j.New) (P s : Time) (d : Bool) : Prop where
  after : P ≤ s
  latest : s ≤ P+2100*halfRead j.s
  quiet : ∀ p, band j.s e.x d p → Quiet j.s j.L j.h p s (s+2000*halfRead j.s)

def Row (j : MachineStage g) (e : j.New) (a c : Time) (d : Bool) :=
  ∀ z, lane j.s d z → ∀ u ∈ Set.Icc a c,
    let old := atCell j.A ⟨across j.s e.x z,u⟩
    old.kind = .germ ∧ old.addr.val = z

variable {P w s : Time}

theorem large_half (j : MachineStage g) :
    100000000000*j.s.high ≤ halfRead j.s := by
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show 100000000000 ≤ j.s.Q by have := stockWidth j;omega)) zero_le

theorem high_pos (j : MachineStage g) : 0 < j.s.high :=
  (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1

/-- Pay the protected inner rewind, up to 3Q successive contacts,
and the full rewind at every attained pitch. -/
theorem Epoch.row (h : Epoch j e P w k) (sl : Slab j e P s d) :
    Row j e (s+100*halfRead j.s) (s+101*halfRead j.s) d := by
  have H := high_pos j
  have L := large_half j
  have p := h.early
  have r := sl.after
  have finish := sl.latest
  have date := h.wait
  have ready : 2*j.s.high ≤ P := by rify at H p ⊢;linarith only [H,p]
  have old : P+j.s.high < s+1900*halfRead j.s := by
    rify at H L r ⊢;linarith only [H,L,r]
  have now : s+1900*halfRead j.s ≤ w := by
    rify at H L date finish ⊢;linarith only [H,L,date,finish]
  have fee : 50000000*j.s.Q ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  obtain ⟨stock,germ,addr⟩ := rewind_raw h.quiet ready old now (h.before.trans h.span)
    h.mature (by omega) h.germ
  have idx := addr.trans h.addr
  intro z l u range
  have inner := h.inside
  have path : ∀ i ∈ Set.Icc (min (k:ℤ) z) (max (k:ℤ) z), lane j.s d i := by
    intro i m
    simp only [Set.mem_Icc] at m
    cases d <;> simp only [lane,Bool.false_eq_true,ite_false,ite_true] at l ⊢ <;> omega
  have bounds : -2*(j.s.Q:ℤ) ≤ z ∧ z < 3*(j.s.Q:ℤ) := by
    cases d <;> simp only [lane,Bool.false_eq_true,ite_false,ite_true] at l <;> omega
  let i := (z-(k:ℤ)).natAbs
  have dist : |z-(k:ℤ)| = (i:ℤ) := (Int.natCast_natAbs _).symm
  have steps : i ≤ 3*j.s.Q := by
    have l₀ : |z-(k:ℤ)| ≤ 3*(j.s.Q:ℤ) := by rw [abs_le]; omega
    omega
  have cost : oldLag j.s i ≤ 1599*halfRead j.s := by
    calc
      _ ≤ ((3*j.s.Q:ℕ):Time)*(533*j.s.high) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast steps) zero_le
      _ = _ := by unfold halfRead;push_cast;ring
  have cash : s+101*halfRead j.s+oldLag j.s i ≤ s+1900*halfRead j.s := by
    rify at H L cost ⊢;linarith only [H,L,cost]
  have past : s+j.s.high < s+100*halfRead j.s := by
    rify at H L ⊢;linarith only [H,L]
  exact walk (ready.trans r) (past.trans_le (by
    rify at H L ⊢;linarith only [H,L])) cash (now.trans h.before)
    (h.span.trans (add_le_add_left r _)) bounds dist
    (fun i m => (sl.quiet _ (lane_inside (path i m))).inside le_rfl (by
      rify at H L ⊢;linarith only [H,L])) stock (by omega) germ idx
    (past.trans_le range.1) range.2

end Tide
end
end Gacs.Paper.Frontier.Cradle.Glass
