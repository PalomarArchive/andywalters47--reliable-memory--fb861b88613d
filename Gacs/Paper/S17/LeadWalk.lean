module

public import Gacs.Paper.S17.NextLeader
public import Gacs.Paper.S17.OldLeader
public import Gacs.Paper.S17.IndexLine
public import Gacs.Paper.S17.Sight

/-! G → §16.1. Continue a displaced old nonmember toward the disputed coordinate through actual Purge-interrupting tests. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- The exceptional link must see a real member at exactly
zero age and the older nonmember at the final age. Both have
the same current colony. -/
structure CutVisit (A : Scene s S D) (o y x : ℤ) (v : Time) (j : Bool) (i : ℕ) : Prop where
  here : Approach A o x y v j (i+1)
  there : Approach A o (Gap15.near A x j) y v j i
  old : (atCell A ⟨x,v⟩).kind ≠ .member
  member : (atCell A ⟨Gap15.near A x j,v⟩).kind = .member
  across : cutPair (atCell A ⟨Gap15.near A x j,v⟩) (atCell A ⟨x,v⟩)
  support : supportsAt (neighborsAt A x v) j

/-- At the terminal pitch old occupation is continuous up
to its observation. The only alternative is a visible younger
member at a cut one pitch nearer to the disputed position. -/
def Landed (A : Scene s S D) (a : Time) (o y : ℤ) (v : Time) (j : Bool) (i : ℕ) :=
  (∀ u, a+s.high < u → u ≤ v → (atCell A ⟨y,u⟩).kind.live ∧
    Twelve.colony y (atCell A ⟨y,u⟩).toHead = o) ∨
  ∃ n < i, ∃ z, CutVisit A o y z v j n

def lag (s : Level) (i : ℕ) : Time := (i:Time)*(266*s.high)

variable {j : Bool}

/-- Each prior site can require the whole 266-period service
interval. Include its oldest possible read without clipping to zero. -/
theorem one_lag (room : a+s.high+lag s (i+1) < t) :
    ∃ u, a+s.high+lag s i < u ∧ u+266*s.high = t := by
  unfold lag at room
  rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at room
  obtain ⟨u,h⟩ := exists_add_of_le (le_add_self.trans room.le : 266*s.high ≤ t)
  rw [add_comm] at h
  rw [h] at room
  exact ⟨u,lt_of_add_lt_add_right room,h.symm⟩

set_option maxRecDepth 4096 in
/-- The entire displaced arm is consumed, with no premise
about previous exposure, completion or the origin of a growth. -/
theorem Approach.walk (law : Table A) (orders : germOrders A) (kill : Purging A)
    (scan : ∀ z, 25*|z-y| ≤ (s.next.B:ℤ) → Column A z a b)
    (seen : ∀ z, 25*|z-y| ≤ (s.next.B:ℤ) → ∀ v ∈ Set.Icc a b, viewed A z v)
    (window : b ≤ a+reachSpan s)
    (route : Approach A o x y t j i)
    (cost : 25*i ≤ s.Q)
    (stock : Mature (atCell A ⟨x,t⟩) m)
    (limit : m+402*i ≤ lossJ s) (past : a+s.high+lag s i < t) (before : t ≤ b) :
    ∃ v ≤ t, t ≤ v+lag s i ∧ Landed A a o y v j i := by
  induction i generalizing m x t with
  | zero =>
    have eq : y = x := by simpa using route.reach
    subst x
    have c := (scan y (by simp)).short before
    have alive := c.old_unbroken law orders (before.trans window) stock (by omega)
    refine ⟨t,le_rfl,le_self_add,Or.inl ?_⟩
    intro u l k
    rw [←c.high] at l
    have p := c.preserved law alive l k le_rfl
      (show presentResidue A y t (residue A y t) from ⟨stock.live,rfl⟩)
    exact ⟨p.1,by unfold Twelve.colony; rw [p.2]; exact route.base⟩
  | succ i ih =>
    have dist := Frontier.inspect cost route.dist.le
    have c := (scan x dist).short before
    obtain ⟨u,slack,eq⟩ := one_lag past
    have u₀ : a+A.M.P.upper < u := by rw [c.high]; exact le_self_add.trans_lt slack
    have start : a ≤ u := le_self_add.trans u₀.le
    obtain ⟨v,k,pair,old,same,step⟩ :=
      c.emerged law orders kill (before.trans window) stock (by omega) route.internal u₀ eq
        (fun v g => seen x dist v ⟨start.trans g.1,g.2.trans before⟩)
    have late : t ≤ v+266*s.high := eq.ge.trans (add_le_add_left k.1 _)
    have price : lag s (i+1) = lag s i+266*s.high := by
      simp [lag,add_mul]
    rcases step with ⟨cut,mem,next⟩|⟨stock',next⟩
    · have angle : Approach A o x y v j (i+1) := by
        have e : residue A x v = residue A x t := same
        exact ⟨by rw [e]; exact route.base,route.reach,by rw [e]; exact route.inner⟩
      refine ⟨v,k.2,?_,Or.inr ⟨i,by omega,x,angle,route.next c.width next,
        old.former,mem,cut,pair⟩⟩
      rw [price]
      exact late.trans (add_le_add_right le_add_self _)
    obtain ⟨w,l,bound,close⟩ :=
      ih (route.next c.width next) (by omega) stock' (by omega) (slack.trans_le k.1) (k.2.trans before)
    refine ⟨w,l.trans k.2,?_,?_⟩
    · rw [price,← add_assoc]
      exact late.trans (add_le_add_left bound _)
    exact close.imp_right fun ⟨n,h,r⟩ => ⟨n,h.trans (Nat.lt_succ_self _),r⟩

end
end Gacs.Paper.Seventeen.Locus
