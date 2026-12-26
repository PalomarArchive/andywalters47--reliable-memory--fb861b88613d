module

public import Gacs.Paper.Frontier.CradleSheet

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Launch
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Seventeen.Locus
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 3200
set_option maxHeartbeats 330000
variable {s : Level} {p : Design} {δ : ℝ} {j : Stage p δ} {x : ℤ} {u t : Time}

def tone (c : Cell s) := if c.kind = .germ then c.color else c.dominant

/-- Until a conversion to membership, the original controller keeps a germ's
physical color and an arm's dominance bit on every live call. -/
theorem stays {i : Ten.Input (Control.S s)} {d : Control.D s}
    (f : Control.Follows i d) (alive : i.center.2.kind.live) (after : d.kind.live)
    (nm : d.kind ≠ .member) :
    i.center.2.kind ≠ .member ∧ tone i.center.2.core.val = tone d.core.val := by
  rcases (f.survivor alive after).2 with ⟨_,go⟩|⟨_,_,cut⟩
  · have eq : d.core.val = (Control.writeCore i (Control.liveCore i)).val := by
      obtain ⟨z,h⟩ := f.on after.1
      rw [h,Control.put_core,go];rfl
    have same : d.kind = i.center.2.kind := congrArg (fun c => c.kind) eq
    refine ⟨fun g => nm (same.trans g),?_⟩
    unfold tone
    rw [eq]
    change (if i.center.2.kind = .germ then i.center.2.core.val.color else i.center.2.core.val.dominant) =
      if i.center.2.kind = .germ then i.center.2.core.val.color else Control.dominantStep i
    by_cases h : i.center.2.kind = .germ
    · rw [ite_eq_left h,ite_eq_left h]
    rw [ite_eq_right h,ite_eq_right h]
    have g : i.center.2.sprout.kind ≠ .germ := h
    have out : i.center.2.kind ≠ .member := fun e => nm (same.trans e)
    have skip : ¬Control.decision i := fun e => out e.2.2
    unfold Control.dominantStep; dsimp only
    rw [ite_eq_left g,ite_eq_right skip,ite_eq_right out];rfl
  · exact False.elim (nm (f.kind.trans (by rw [cut];rfl)))

/-- The ink for a nonmember writer is constant back through every live
switch in its actual holding interval. No temporal hypothesis on votes. -/
theorem held (h : Holding j.A x u t) (nm : (atCell j.A ⟨x,t⟩).kind ≠ .member) :
    tone (atCell j.A ⟨x,u⟩) = tone (atCell j.A ⟨x,t⟩) := by
  have same (k : ℕ) (hk : k ≤ h.n) (fresh : (j.A.F (h.letters k)).kind ≠ .member) :
      tone (j.A.F (h.letters 0)).toCell = tone (j.A.F (h.letters k)).toCell := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have q := h.move k hk
      obtain ⟨_,_,call⟩ := j.side q.1
      obtain ⟨before,stable⟩ := stays call q.2.1 q.2.2 fresh
      exact (ih (by omega) before).trans stable
  change tone (j.A.F (j.A.h x u)).toCell = tone (j.A.F (j.A.h x t)).toCell
  rw [←h.first,←h.last]
  exact same _ le_rfl (by rw [h.last]; exact nm)


open Cradle.Splice Gap15
variable {a b : Time} {y o : ℤ}
def Paint (r : Stage p δ) (y o : ℤ) (a u : Time) (d : Bool) :=
  Bank r.A y o a u ∧ ∀ v, a+r.s.high < v → v ≤ u → tone (atCell r.A ⟨y,v⟩) = d

/-- Test only the equality obligation inside one work period, never at a seam. -/
def Sync (r : Stage p δ) :=
  ∀ x y t b, let first := (atCell r.A ⟨x,t⟩)
             let next := (atCell r.A ⟨y,t⟩)
             siblings first next b → sameWork first next b →
             (∃ d, first.kind.extension d) → (∃ d, next.kind.extension d) →
             first.dominant = next.dominant

/-- The same-work link supplies the premise at both orientations. -/
theorem synced (r : Stage p δ) : Sync r := by
  intro x y t b a c _ w left right
  have arms {k : Kind} : (∃ d, k.extension d) → along k := by
    rintro ⟨d,z⟩
    cases d
    · exact Or.inl z
    exact Or.inr z
  exact (w.2.2.2.1.2 (arms left) (arms right)).2

theorem together (r : Stage p δ) (sync : Sync r) {m n : ℕ} {b : Bool}
    (u : Mature (atCell r.A ⟨x,t⟩) m) (v : Mature (atCell r.A ⟨y,t⟩) n)
    (link : siblings (atCell r.A ⟨x,t⟩) (atCell r.A ⟨y,t⟩) b)
    (mx : m ≤ lossJ r.s) (my : n ≤ lossJ r.s) (price : Gap15.funded r.s) :
    tone (atCell r.A ⟨x,t⟩) = tone (atCell r.A ⟨y,t⟩) := by
  have agreed := link.2.2.1.resolve_right (fun split => by
    have size := price.cover
    have ax : r.s.U-1 ≤ (atCell r.A ⟨x,t⟩).age.val+m := u.age
    have ay : r.s.U-1 ≤ (atCell r.A ⟨y,t⟩).age.val+n := v.age
    rcases split.crossing with h|h
    · have := h.2.1; omega
    have := h.2.1; omega)
  have germ := agreed.2.2.1
  by_cases a : (atCell r.A ⟨x,t⟩).kind = .germ
  · unfold tone
    rw [ite_eq_left a,ite_eq_left (germ.mp a)]
    exact link.2.2.2.1
  have c := mt germ.mpr a
  unfold tone
  rw [ite_eq_right a,ite_eq_right c]
  exact sync _ _ _ _ link agreed ((cases_live u.live a).resolve_left u.former)
    ((cases_live v.live c).resolve_left v.former)

/-- Any old writer already fixes the shade at every earlier point of the
strip under just the same-work port check. -/
theorem across :
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {a b t u : Time}
    {x y o : ℤ} {i m : ℕ} {j : Bool},
    Sync r → Table r.A → germOrders r.A → LastClock r.A → Purging r.A →
    Sight r.A y j i a b → b ≤ a+reachSpan r.s →
    Locus.Approach r.A o x y t j i →
    Mature (atCell r.A ⟨x,t⟩) m → m+1203*i+15000000*r.s.Q ≤ lossJ r.s →
    a+r.s.high < u → u+oldLag r.s i ≤ t → t ≤ b → Paint r y o a u (tone (atCell r.A ⟨x,t⟩)) := by
  intro p δ R a b t u x y o i m j sync law orders clock kill scan window route stock limit
    past wait before
  have sx : Nineteen.atLevel p.base R.n = R.s := rfl
  induction i generalizing m x t with
  | zero =>
    have eq : y = x := by simpa using route.reach
    subst x
    obtain ⟨c,seen⟩ := scan 0 le_rfl
    simp only [Nat.cast_zero,zero_mul,sub_zero] at c seen
    have live := rewind law orders c seen window route.base stock (by rw [sx]; omega) (u:=t) le_rfl before
    refine ⟨rewind law orders c seen window route.base stock (by rw [sx]; omega) (le_self_add.trans wait) before,?_⟩
    intro v l z
    obtain ⟨_,_,⟨h⟩⟩ := live v l (z.trans (le_self_add.trans wait))
    exact held h stock.former
  | succ i ih =>
    obtain ⟨c,seen⟩ := scan (i+1) le_rfl
    simp only [route.reach,add_sub_cancel_right] at c seen
    have col := c.short before
    obtain ⟨w,warm,eq⟩ := old_lag ((add_lt_add_left past _).trans_le wait)
    have earlier : a+R.A.M.P.upper < w := by rw [col.high]; exact le_self_add.trans_lt warm
    obtain ⟨v,r,pair,old,step⟩ := col.next_stock law orders clock kill (before.trans window)
      stock (by rw [sx]; omega) route.internal earlier eq
      (fun v g => seen v ⟨le_self_add.trans (earlier.le.trans g.1),g.2.trans before⟩)
    have price : oldLag R.s (i+1) = oldLag R.s i+533*R.s.high := by simp [oldLag,add_mul]
    rw [price,←add_assoc] at wait
    have paid : u+oldLag R.s i ≤ w := le_of_add_le_add_right (wait.trans eq.ge)
    have trace := rewind law orders c seen window route.base stock (by rw [sx]; omega) (u:=t) le_rfl before
    obtain ⟨_,_,⟨h⟩⟩ := trace v (le_self_add.trans_lt (warm.trans_le r.1)) r.2
    have cap : h.n ≤ 15000000*R.s.Q := h.charges
    have prev := h.older_role law stock
    have port := (contact pair).1
    have same := (together R sync prev old port (by omega) (by omega) law.budget).symm.trans
      (held h stock.former)
    rw [←same]
    exact ih (fun n h => scan n (Nat.le_succ_of_le h))
      (route.next col.width step) old (by omega) (paid.trans r.1) (r.2.trans before)


end
end Gacs.Paper.Frontier.Stage.Launch
