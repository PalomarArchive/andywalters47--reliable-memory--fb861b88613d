module

public import Cont.Sides
public import Cont.Convert
public import Gacs.Paper.Gap15.ClockArmCall

/-! **A row during its conversion**, on the real history of a `Stage`.

`mixed`: every position k of the base z holds the old arm cell (growth toward D, address k + sign D * Q, age past the
growth window) or the converted member with address k (a `claim`). Nothing is said in it about links: by
`seam_contact` a claim and an arm cell beside it are in contact exactly while their ages are 0 and U-1 and their colors
agree, so the links at the seams are open most of the time.

`mixed_call`: one real call (the cell acts on its read at u, up to one upper period before its commit at w) keeps the
position mixed if the output is live, and a new claim comes from a Finish. `call_lives`: the output is live when the Die
timer does not run out and the cell is not doomed. `Watched.mixed_on`: on tested and guarded pitches a mixed row stays
mixed as long as no cell of it dies. `Watched.claim_on`: a claim stays a claim as long as its cell lives. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m : ℕ} {t u w : Time} {D dir : Bool}

/-- The old arm cell of position k: a growth cell toward D with the address k + sign D * Q, past the growth window. -/
def armAt (j : Stage p d) (z : ℤ) (D : Bool) (k : ℤ) (t : Time) : Prop :=
  (atCell j.A ⟨pt j z k,t⟩).kind = .growth D ∧ (atCell j.A ⟨pt j z k,t⟩).addr.val = k+sign D*j.s.Q ∧
    stopAt j.s < (atCell j.A ⟨pt j z k,t⟩).age.val

/-- The position holds the arm cell or the converted member. -/
def mixedAt (j : Stage p d) (z : ℤ) (D : Bool) (k : ℤ) (t : Time) : Prop := armAt j z D k t ∨ claim j z k t

/-- **A row during its conversion.** -/
def mixed (j : Stage p d) (z : ℤ) (D : Bool) (t : Time) : Prop := ∀ k : ℤ, 0 ≤ k → k < j.s.Q → mixedAt j z D k t

/-- The cell at this pitch is live. -/
def liveAt (j : Stage p d) (z k : ℤ) (t : Time) : Prop := (j.A.F (j.A.h (pt j z k) t)).kind.live

theorem armAt.not_claim (h : armAt j z D k t) : ¬claim j z k t := fun c =>
  Kind.noConfusion ((show (atCell j.A ⟨pt j z k,t⟩).kind = .member from c.1).symm.trans h.1)

/-- An arm cell is live. -/
theorem armAt.live (h : armAt j z D k t) : liveAt j z k t := by
  unfold liveAt
  rw [show (j.A.F (j.A.h (pt j z k) t)).kind = .growth D from h.1]
  exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩

theorem armAt_congr (e : j.A.h (pt j z k) t = j.A.h (pt j z k) u) : armAt j z D k t ↔ armAt j z D k u := by
  unfold armAt atCell
  rw [e]

theorem claim_congr (e : j.A.h (pt j z k) t = j.A.h (pt j z k) u) : claim j z k t ↔ claim j z k u := by
  unfold claim member Stage.markAt
  rw [e]

theorem mixedAt_congr (e : j.A.h (pt j z k) t = j.A.h (pt j z k) u) : mixedAt j z D k t ↔ mixedAt j z D k u := by
  unfold mixedAt
  rw [armAt_congr e,claim_congr e]

/-- **One real call at a mixed position.** If the output is live the position is mixed again; an arm cell which has
become a claim was read at the last age, with no member offer and no freeze. -/
theorem mixed_call (r : PhysicalRead j.A (pt j z k) u w) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (h : mixedAt j z D k u)
    (lv : liveAt j z k w) :
    mixedAt j z D k w ∧ (armAt j z D k u → claim j z k w →
      (atCell j.A ⟨pt j z k,u⟩).age.val = j.s.U-1 ∧ ending (j.readControl (pt j z k) u)) ∧
      (armAt j z D k u → armAt j z D k w →
        (atCell j.A ⟨pt j z k,u⟩).age.val ≤ (atCell j.A ⟨pt j z k,w⟩).age.val) := by
  have f : Follows (j.readControl (pt j z k) u) (j.cell (j.A.h (pt j z k) w)).2 :=
    j.physical (atTime j.A.h u) (pt j z k) _ r.called
  rcases h with h|h
  · have g : (j.readControl (pt j z k) u).center.2.kind = .growth D := h.1
    by_cases out : (j.cell (j.A.h (pt j z k) w)).2.kind = .member
    · have e : ending (j.readControl (pt j z k) u) := by
        by_contra ne
        obtain ⟨_,q⟩ := f.survivor (growth_live g) lv
        have head := f.head lv.1
        rcases q with ⟨_,eq⟩|⟨e,_⟩
        · rw [eq] at head
          have kk : (j.cell (j.A.h (pt j z k) w)).2.kind = (j.readControl (pt j z k) u).center.2.kind :=
            (congrArg Head.kind head :)
          rw [g] at kk
          exact Kind.noConfusion (kk.symm.trans out)
        · exact ne e
      obtain ⟨_,ad,_⟩ := f.converts g e lv
      have c : claim j z k w := by
        refine ⟨out,?_⟩
        have x : ((j.cell (j.A.h (pt j z k) w)).2.repair.addr.val:ℤ) =
            ((atCell j.A ⟨pt j z k,u⟩).addr.val:ℤ)%(j.s.Q:ℤ) := congrArg Subtype.val ad
        refine x.trans ?_
        rw [h.2.1,Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt k0 kQ
      exact ⟨.inr c,fun _ _ => ⟨e.1,e⟩,fun _ x => (x.not_claim c).elim⟩
    · obtain ⟨_,kk,ad⟩ := f.stays g lv out
      have age := (arm_forward f (growth_live g) lv out).2.2
      have ar : armAt j z D k w := by
        refine ⟨kk,?_,lt_of_lt_of_le h.2.2 age⟩
        have x : ((atCell j.A ⟨pt j z k,w⟩).addr.val:ℤ) = (atCell j.A ⟨pt j z k,u⟩).addr.val := congrArg Subtype.val ad
        exact x.trans h.2.1
      exact ⟨.inl ar,fun _ c => (ar.not_claim c).elim,fun _ _ => age⟩
  · have g : (j.readControl (pt j z k) u).center.2.kind = .member := h.1
    obtain ⟨kk,ix⟩ := f.keeps g lv
    have c : claim j z k w := by
      refine ⟨kk,?_⟩
      have a1 : ((j.markAt (pt j z k) w).addr.val:ℤ)%(j.s.Q:ℤ) = ((j.markAt (pt j z k) u).addr.val:ℤ)%(j.s.Q:ℤ) := ix
      have law : Twelve.legal (atCell j.A ⟨pt j z k,w⟩).toHead := Control.legal_actor (j.cell (j.A.h (pt j z k) w))
      have mem : (atCell j.A ⟨pt j z k,w⟩).kind = .member := kk
      simp only [Twelve.legal,mem] at law
      have inn : 0 ≤ ((j.markAt (pt j z k) w).addr.val:ℤ) ∧ ((j.markAt (pt j z k) w).addr.val:ℤ) < j.s.Q := law
      rw [Int.emod_eq_of_lt inn.1 inn.2,h.2,Int.emod_eq_of_lt k0 kQ] at a1
      exact a1
    exact ⟨.inr c,fun x _ => (x.not_claim h).elim,fun x _ => (x.not_claim h).elim⟩

/-- The pitches of the row are tested and guarded on the dates of the strip. -/
def Watched (j : Stage p d) (z : ℤ) (a N : ℕ) : Prop :=
  ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ∀ v : Time, date a 0 ≤ v+4*j.s.high → v ≤ date a N →
    tested j.A ⟨pt j z k,v⟩ ∧ guard j.A.M j.A.h (pt j z k) v true

namespace Watched
variable (W : Watched j z a N)
include W

/-- The read before a change saw the cell of the date before. -/
theorem follows (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n+1 ≤ N)
    (ch : j.A.h (pt j z k) (date a (n+1)) ≠ j.A.h (pt j z k) (date a n)) (live : liveAt j z k (date a (n+1))) :
    ∃ u, PhysicalRead j.A (pt j z k) u (date a (n+1)) ∧ j.A.h (pt j z k) u = j.A.h (pt j z k) (date a n) := by
  have g := j.ground
  have sw := next_date ch
  have pos : (0:Time) < date a (n+1) := by unfold date; exact_mod_cast Nat.succ_pos _
  obtain ⟨w,start,next,_⟩ := prior g.regular.finite pos sw
  have test := W k k0 kQ (date a (n+1)) ((date_le.mpr (Nat.zero_le _)).trans le_self_add) (date_le.mpr nN)
  have old : j.A.M.L.present (j.A.h (pt j z k) w) := by
    rcases Fifteen.prior_live j.A g test.1 live with ⟨q,_⟩|⟨r,hr,r₀⟩
    · exact (pos.ne' q).elim
    have pred₀ : leftValue j.A.h (pt j z k) (date a (n+1)) (j.A.h (pt j z k) w) :=
      ⟨w,next.1,fun _ l₀ d₀ => throughout g.regular.right next l₀.le d₀⟩
    rwa [left_unique pred₀ hr]
  obtain ⟨u,wu,lag,short,eq,call⟩ := observation g.tests g.regular.right g.regular.finite start next old test.2
  have ub := (lt_add_of_pos_right u (div_pos j.A.M.P.pos (by norm_num) : 0 < j.A.M.P.lower/4)).trans_le lag
  have r : PhysicalRead j.A (pt j z k) u (date a (n+1)) :=
    ⟨ub,short,call,fun _ d z => (throughout g.regular.right next (wu.le.trans d) z).trans eq.symm,
      fun _ p z q => z.not_ge (next.2.2 _ (wu.trans p) q)⟩
  refine ⟨u,r,?_⟩
  rcases le_total u (date a n) with q|q
  · exact (r.held _ q (date_lt.mpr (Nat.lt_succ_self n))).symm
  · obtain ⟨i,l,_,b,s⟩ := grid_of (j := j) q r.before.le
    have : i = n := by
      have := date_lt.mp (b.trans_lt r.before)
      omega
    rw [s,this]

/-- One date. -/
theorem mixed_step (nN : n+1 ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (h : mixedAt j z D k (date a n))
    (lv : liveAt j z k (date a (n+1))) :
    mixedAt j z D k (date a (n+1)) ∧ (armAt j z D k (date a n) → claim j z k (date a (n+1)) →
      (atCell j.A ⟨pt j z k,date a n⟩).age.val = j.s.U-1) ∧
      (armAt j z D k (date a n) → armAt j z D k (date a (n+1)) →
        (atCell j.A ⟨pt j z k,date a n⟩).age.val ≤ (atCell j.A ⟨pt j z k,date a (n+1)⟩).age.val) := by
  by_cases st : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
  · refine ⟨(mixedAt_congr st).mpr h,fun x c => (x.not_claim ((claim_congr st).mp c)).elim,fun _ _ => ?_⟩
    unfold atCell
    rw [st]
  · obtain ⟨u,r,same⟩ := W.follows k0 kQ nN st lv
    obtain ⟨x,y,v⟩ := mixed_call r k0 kQ ((mixedAt_congr same).mpr h) lv
    refine ⟨x,fun ar c => ?_,fun ar ar' => ?_⟩
    · have := (y ((armAt_congr same).mpr ar) c).1
      unfold atCell at this ⊢
      rwa [same] at this
    · have := v ((armAt_congr same).mpr ar) ar'
      unfold atCell at this ⊢
      rwa [same] at this

/-- The age of a standing arm cell does not go back. -/
theorem arm_ages (nm : n ≤ m) (mN : m ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (all : ∀ i, n ≤ i → i ≤ m → armAt j z D k (date a i)) :
    (atCell j.A ⟨pt j z k,date a n⟩).age.val ≤ (atCell j.A ⟨pt j z k,date a m⟩).age.val := by
  induction m, nm using Nat.le_induction with
  | base => exact le_rfl
  | succ m nm ih =>
    have x := all m nm (by omega)
    have y := all (m+1) (by omega) le_rfl
    exact (ih (by omega) fun i a b => all i a (by omega)).trans ((W.mixed_step (by omega) k0 kQ (.inl x) y.live).2.2 x y)

/-- **A mixed row stays mixed as long as none of its cells dies.** -/
theorem mixed_on (nm : n ≤ m) (mN : m ≤ N) (h : mixed j z D (date a n))
    (alive : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ∀ i, n < i → i ≤ m → liveAt j z k (date a i)) : mixed j z D (date a m) := by
  induction m, nm using Nat.le_induction with
  | base => exact h
  | succ m nm ih =>
    exact fun k k0 kQ => (W.mixed_step (by omega) k0 kQ (ih (by omega) (fun k k0 kQ i x y => alive k k0 kQ i x (by omega)) k k0 kQ)
      (alive k k0 kQ (m+1) (by omega) le_rfl)).1

/-- A claim stays a claim as long as its cell lives. -/
theorem claim_on (nm : n ≤ m) (mN : m ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (c : claim j z k (date a n))
    (alive : ∀ i, n < i → i ≤ m → liveAt j z k (date a i)) : claim j z k (date a m) := by
  induction m, nm using Nat.le_induction with
  | base => exact c
  | succ m nm ih =>
    have old := ih (by omega) fun i x y => alive i x (by omega)
    have lv := alive (m+1) (by omega) le_rfl
    by_cases st : j.A.h (pt j z k) (date a (m+1)) = j.A.h (pt j z k) (date a m)
    · exact (claim_congr st).mpr old
    · obtain ⟨u,r,same⟩ := W.follows k0 kQ (by omega) st lv
      have f : Follows (j.readControl (pt j z k) u) (j.cell (j.A.h (pt j z k) (date a (m+1)))).2 :=
        j.physical (atTime j.A.h u) (pt j z k) _ r.called
      have g : (j.readControl (pt j z k) u).center.2.kind = .member := ((claim_congr same).mpr old).1
      rcases (mixed_call (D := true) r k0 kQ (.inr ((claim_congr same).mpr old)) lv).1 with y|y
      · exact Kind.noConfusion
          ((show (atCell j.A ⟨pt j z k,date a (m+1)⟩).kind = .member from (f.keeps g lv).1).symm.trans y.1)
      · exact y

end Watched
end
end Gacs.Paper.SteadyBirth
