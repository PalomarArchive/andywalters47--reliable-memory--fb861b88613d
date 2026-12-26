module

public import Cont.Prior
public import Cont.Lone
public import Gacs.Paper.Control.FirstRead
public import Gacs.Paper.S17.Aperture
public import Gacs.Paper.S17.Pledge
public import Gacs.Paper.S17.NoRetry

/-! The local law of the candidate machine, as a hypothesis on a medium. The present stage gives the same record with the old
step; the changed one is not built. Below: the clocks of the raw request under this law. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section

/-- Weaker than a growth cell or a growth wish of direction k. Growth to the right is stronger than growth to the left. -/
def mild (k : Bool) (c : Kind) : Prop := c.strength < (Kind.growth k).strength

/-- A left arm cell whose clock is about to finish: by the candidate rule R5 it is not called off. -/
def shielded {s : Level} (d : Control.D s) : Prop := d.kind = .growth false ∧ s.U-1 ≤ d.core.val.age.val+12000*s.Q

/-- If a growth wish toward k would call this cell off, then its clock is not about to finish. -/
def yields {s : Level} (k : Bool) (d : Control.D s) : Prop := mild k d.kind → ¬shielded d

theorem yields_left {s : Level} (d : Control.D s) : yields false d := by
  intro w h
  unfold mild at w
  rw [h.1] at w
  exact lt_irrefl _ w

/-- The neighbour on side j shows that a growth sender on ITS side j has its request up at it: its growth timer runs. -/
def pressed' {s : Level} (d : Control.D s) (j : Bool) : Prop := d.growWait j true ≠ loaded _

/-- A wish c toward side j which is at least as strong as each arm claim from the far side which the neighbour d shows. -/
def loud {s : Level} (d : Control.D s) (j : Bool) (c : Kind) : Prop :=
  ∀ g, ¬c.strength < (Fourteen.ext g (!j)).strength ∨ ¬d.growWait j g ≠ loaded _

/-- A wish which no germ and no latent has. -/
def firm (c : Kind) : Prop := c ≠ .germ ∧ c ≠ .latent

/-- For a wish as strong as growth only the growth claims count. -/
theorem loud.grow {s : Level} {d : Control.D s} {j : Bool} {c : Kind} (w : ¬mild (!j) c ∨ ¬pressed' d j)
    (big : (Kind.growth false).strength ≤ c.strength) : loud d j c := by
  intro g
  cases g
  · left
    refine not_lt.mpr (le_trans ?_ big)
    cases j <;> decide
  · exact w

/-- The candidate request. The only change: a cell whose neighbour on side j is not adjacent and is under a growth claim from
the far side keeps its lock, unless its own fresh wish is at least as strong as this claim (the order of §14.1). No growth claim in sight, no change. -/
def request' {s : Level} (i : Input (Control.S s)) (j : Bool) : Request :=
  requestStep' (i.adjacent j) (decide ((i.side j).2.kind ≠ .vac)) (decide (loud (i.side j).2 j (wishStep i j) ∧ kin i j)) (i.center.2.req j)

def edit' {s : Level} (i : Input (Control.S s)) : Edit s := if i.center.2.kind = .latent then dormant' i else living i

/-- What one call at an occupied site writes. -/
structure Obeys {s : Level} (i : Input (Control.S s)) (d : Control.D s) : Prop where
  pure : Pure i
  kind : d.kind = if i.center.2.kind = .latent then (dormant' i).kind else (living i).kind
  death : d.kind ≠ .vac → d.death = if i.center.2.kind = .latent then (dormant' i).death else (living i).death
  grow : d.kind ≠ .vac → d.kind = .latent ∨ i.center.2.kind.live → d.growWait = growTick i
  wish : d.kind ≠ .vac → d.wish = wishStep i
  req : d.kind ≠ .vac → ∀ j, d.req j = request' i j
  -- A cell which was not live gets exactly the cell record of the selected edit.
  born : d.kind ≠ .vac → i.center.2.kind = .latent → d.repair.toCell = (dormant' i).core.val
  -- Without a growth claim at a dormant cell the call is an old call in all other fields.
  old : (i.center.2.kind = .latent → ∀ j, ¬claimed i j) → ∃ d₀, Follows i d₀ ∧ d.kind = d₀.kind ∧ d.death = d₀.death ∧
    d.core.val.age = d₀.core.val.age ∧ d.core.val.doomed = d₀.core.val.doomed
  -- All fields: the parallel assembly with the new request, apart from the two result bits.
  full : d.kind ≠ .vac → ∃ v, d = {put (assembled i (edit' i)) v with req := request' i}

/-- No cell which fits the sender stands on the base x. -/
def barren {S D : Type} (M : Rob S D) (h : History ℤ S) (x : ℤ) (k : Bool) (a t : Time) : Prop :=
  ∀ q, a ≤ q → q ≤ t → M.L.present (h x q) → ¬M.L.fits (h x q) (h (giver M x k) q)

structure Law (s : Level) {S D : Type} (M : Rob S D) where
  cell : S → Control.S s
  present : ∀ v, M.L.present v ↔ (cell v).2.kind ≠ .vac
  latent : ∀ v, v ∈ M.L.latent ↔ (cell v).2.kind = .latent
  vacant : cell M.L.vacancy.vac = vac s
  obey : ∀ w x v, M.L.present (w x) → Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B w x) v →
    Obeys (let u := ports M.L (Ten.neighborhood M.L M.B w x); ⟨cell u.center,fun j => cell (u.side j),u.adjacent⟩) (cell v).2
  fits : ∀ v w, M.L.present v → M.L.present w → (M.L.fits v w ↔ Control.fits (s.n = 0) (cell v) (cell w))
  /-- Above the bottom an occupied cell keeps its color. -/
  keeps : s.n ≠ 0 → ∀ (w : Config ℤ S) x v, M.L.present (w x) → M.L.present v →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B w x) v → (cell v).2.core.val.color = (cell (w x)).2.core.val.color

namespace Law
variable {s : Level} {S D : Type} {M : Rob S D} (z : Law s M) {h : History ℤ S} {x y : ℤ} {a b t : Time} {j : Bool}

def look (h : History ℤ S) (x : ℤ) (t : Time) : Input (Control.S s) :=
  let u := ports M.L (Ten.neighborhood M.L M.B (atTime h t) x)
  ⟨z.cell u.center,fun j => z.cell (u.side j),u.adjacent⟩

abbrev at' (h : History ℤ S) (x : ℤ) (t : Time) : Control.D s := (z.cell (h x t)).2

theorem live_iff (v : S) : (z.cell v).2.kind.live ↔ seenLetter M.L v := by
  unfold seenLetter Kind.live
  rw [z.present,z.latent]

theorem writes {v : S} (on : M.L.present (h x b)) (made : Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h b) x) v) :
    Obeys (z.look h x b) (z.cell v).2 := z.obey _ _ _ on made

/-- A cell in sight of the sender, on its grid or off it, reads exactly this sender on that side. -/
theorem sender_at {k : Bool} {q : Time} (legal : Regular M.L.vacancy M.B h) (p : y = x ∨ Seventeen.strip x M.B k y) (g : guard M h y q true)
    (on : M.L.present (h y q)) (see : seenLetter M.L (h (giver M x k) q)) :
    (z.look h y q).side (!k) = z.cell (h (giver M x k) q) ∧ ((z.look h y q).adjacent (!k) = true ↔ y = x ∧ M.L.fits (h y q) (h (giver M x k) q)) := by
  have n := bid_port legal p g on see
  exact ⟨congrArg z.cell n.1,n.2⟩

include z in
theorem fits_symm {v w : S} (a : M.L.present v) (b : M.L.present w) (f : M.L.fits v w) : M.L.fits w v :=
  (z.fits _ _ b a).mpr (((z.fits _ _ a b).mp f).imp (fun e => ⟨e.1,e.2.symm⟩) Eq.symm)

include z in
theorem fits_hue {v w : S} (a : M.L.present v) (b : M.L.present w) (e : (z.cell v).2.core.val.color = (z.cell w).2.core.val.color) : M.L.fits v w :=
  (z.fits _ _ a b).mpr (.inr e)

/-- A port which shows an adjacent cell shows a present cell one pitch away which fits. -/
theorem adjacent_fits (ad : (z.look h x b).adjacent j = true) :
    M.L.present (h x b) ∧ M.L.present (h (Ten.shift x j M.B) b) ∧ M.L.fits (h x b) (h (Ten.shift x j M.B) b) := by
  have ad' : (if M.L.present (Ten.neighborhood M.L M.B (atTime h b) x).center ∧
      seenLetter M.L ((Ten.neighborhood M.L M.B (atTime h b) x).side j)
      then (Ten.neighborhood M.L M.B (atTime h b) x).adjacent j else false) = true := ad
  split at ad'
  · rename_i c
    have a2 : (Ten.port M.L M.B (atTime h b) x j).2 = true := ad'
    by_cases e : ∃ r, Ten.neighbor M.L M.B (atTime h b) x j r
    · rw [Ten.port,dite_eq_left e] at a2
      obtain ⟨ch,ft⟩ := of_decide_eq_true a2
      have on := e.choose_spec.2.1
      rw [ch] at on ft
      exact ⟨c.1,on,ft⟩
    · rw [Ten.port,dite_eq_right e] at a2
      exact Bool.noConfusion a2
  · exact Bool.noConfusion ad'

/-- A cell which does not fit is not shown as adjacent. -/
theorem apart (n : M.L.present (h (Ten.shift x j M.B) b) → ¬M.L.fits (h (Ten.shift x j M.B) b) (h x b)) :
    (z.look h x b).adjacent j = false :=
  Bool.eq_false_iff.mpr fun ad =>
    have f := z.adjacent_fits ad
    n f.2.1 (z.fits_symm f.1 f.2.1 f.2.2)

/-- Above the bottom the color is constant while the site is occupied. -/
theorem hue_run (up : s.n ≠ 0) (r : IntervalChecks M h x a t) (l : a ≤ t) :
    (z.at' h x t).core.val.color = (z.at' h x a).core.val.color := by
  by_contra e
  obtain ⟨b,ab,bt,sw,ne,y⟩ := firstExit r.regular r.finite (x := x)
    (P := fun v => (z.cell v).2.core.val.color = (z.at' h x a).core.val.color) l rfl e
  obtain ⟨u,o,m,_⟩ := prior r.finite (zero_le.trans_lt ab) sw
  obtain ⟨w,y₁,y₂⟩ := exists_between (max_lt ab m.1)
  have aw := (le_max_left a u).trans y₁.le
  have hw := throughout r.regular m ((le_max_right _ _).trans y₁.le) y₂
  have old := r.occupied w aw (y₂.le.trans bt)
  have same := y w aw y₂
  rw [hw] at old same
  obtain ⟨i,_,_,_,hi,pr⟩ := observation r.passed r.regular r.finite o m old (r.checks b ab.le bt)
  have pay := z.keeps up (atTime h i) x _ (by change M.L.present (h x i); rw [hi]; exact old) (r.occupied b ab.le bt) pr
  change _ = (z.cell (h x i)).2.core.val.color at pay
  rw [hi] at pay
  exact ne (pay.trans same)

/-- The sender's far-side rival reads some live cell while a cell of the strip is in sight. -/
theorem rival_sees {k : Bool} {q : Time} {w : ℤ} (legal : Regular M.L.vacancy M.B h) (l : Seventeen.site x M.B k y) (g : Seventeen.site x M.B k w)
    (c : guard M h (Ten.shift w k M.B) q true) (on : M.L.present (h (Ten.shift w k M.B) q)) (e : seenLetter M.L (h y q)) :
    (z.look h (Ten.shift w k M.B) q).side (!k) = z.cell (h y q) := by
  have n : Ten.neighbor M.L M.B (atTime h q) (Ten.shift w k M.B) (!k) y := by
    refine ⟨on,e.1,?_,?_⟩
    · have width := M.width
      cases k <;> simp [Ten.shift,Ten.nearSide,Seventeen.site,Seventeen.strip] at l g ⊢ <;> omega
    intro b d m
    have pos := M.P.pos.trans_le M.P.ordered
    apply c q le_rfl le_self_add q ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
    refine ⟨b,Ten.in_I.mpr ?_,m⟩
    cases k <;> simp [Ten.straddles,Ten.shift,Seventeen.site,Seventeen.strip] at d l g ⊢ <;> omega
  simp [look,ports,Ten.neighborhood,Ten.port_of_neighbor M.L (legal.legal q) n,atTime,e]

theorem hard_step (on : M.L.present (h x b)) {v : S} (new : M.L.present v)
    (made : Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h b) x) v) (j : Bool) :
    hard ((z.at' h x b).req j) ≤ hard ((z.cell v).2.req j)+1 ∧ quick ((z.at' h x b).req j) ≤ quick ((z.cell v).2.req j)+1 := by
  have e := (z.writes on made).req ((z.present v).mp new) j
  rw [e]
  exact ⟨(bounds_same _ _ _ _).1,(bounds_same _ _ _ _).2.1⟩

/-- A cell with a loaded lock makes no request for 603 lower dwells. -/
theorem lock_pays (r : IntervalChecks M h x a t) (l : a ≤ t) (i : switch h x a) (e : ((z.at' h x t).req j).on = true)
    (delay : t < a+603*M.P.lower) : hard ((z.at' h x a).req j) ≠ 603 := by
  intro h₀
  have f := debt_bound r.passed r.regular r.finite (fun _ k y => r.checks _ k.le y) l i
    r.occupied (fun o => hard ((z.cell o).2.req j)) (by
      intro b k y _ u g d o
      exact (z.hard_step (r.occupied _ g.le (d.le.trans y)) (r.occupied _ k.le y) o j).1)
  have f₀ : hard ((z.cell (h x t)).2.req j) = 0 := by simp [hard,show ((z.cell (h x t)).2.req j).on = true from e]
  have h₁ : hard ((z.cell (h x a)).2.req j) = 603 := h₀
  exact delay.not_ge (by simpa [f₀,h₁] using f)

/-- A newborn makes no request for 16 lower dwells. -/
theorem birth_pays (r : IntervalChecks M h x a t) (l : a ≤ t) (i : switch h x a) (e : ((z.at' h x t).req j).on = true)
    (new : (z.at' h x a).req j = unloaded) : a+16*M.P.lower ≤ t := by
  have f := debt_bound r.passed r.regular r.finite (fun _ k y => r.checks _ k.le y) l i
    r.occupied (fun o => quick ((z.cell o).2.req j)) (by
      intro b k y _ u g d o
      exact (z.hard_step (r.occupied _ g.le (d.le.trans y)) (r.occupied _ k.le y) o j).2)
  have f₀ : quick ((z.cell (h x t)).2.req j) = 0 := by simp [quick,show ((z.cell (h x t)).2.req j).on = true from e]
  have h₁ : quick ((z.cell (h x a)).2.req j) = 16 := by
    rw [show (z.cell (h x a)).2.req j = unloaded from new]; decide
  simpa [f₀,h₁] using f

/-- **The sender's request.** After 612 periods beside an empty base with a steady strong wish, the request is up and carries no mark. -/
theorem announced (r : IntervalChecks M h x a t) (v : ∀ b, a ≤ b → b ≤ t → (z.look h x b).adjacent j = false)
    (wish : ∀ b, a ≤ b → b ≤ t → ∀ v, M.L.present v → Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h b) x) v →
      loud ((z.look h x b).side j).2 j ((z.cell v).2.wish j) ∧ firm ((z.cell v).2.wish j)) (d : a+612*M.P.upper ≤ t) : settled ((z.at' h x t).req j) := by
  have g : acts M h x a t (fun v => if M.L.present v then Seventeen.cost ((z.cell v).2.req j) else 0) := by
    intro b w l k made
    by_cases new : M.L.present w
    · have old := r.occupied b l k
      have o := z.writes old made
      have far : (z.look h x b).adjacent j = false := v b l k
      have ws : loud ((z.look h x b).side j).2 j (wishStep (z.look h x b) j) ∧ firm (wishStep (z.look h x b) j) := by
        have := wish b l k w new made
        rwa [o.wish ((z.present w).mp new)] at this
      have e : (z.cell w).2.req j = requestStep false (decide (((z.look h x b).side j).2.kind ≠ .vac)) ((z.at' h x b).req j) := by
        rw [o.req ((z.present w).mp new) j,request',decide_eq_true (And.intro ws.1 (kin_of _ _ ws.2)),far,offer_same]
        rfl
      dsimp only
      rw [ite_eq_left new,ite_eq_left old,e]
      exact service _ _
    left
    simp [new]
  have y := ready r (N := 611) (fun v => by
    split
    · exact (info _).1
    norm_num) g (by norm_num [tau]; exact d)
  have q := r.occupied t (le_self_add.trans d) le_rfl
  rw [ite_eq_left q] at y
  exact (info _).2.mp y

end Law
end
end Gacs.Paper.SteadyBirth
