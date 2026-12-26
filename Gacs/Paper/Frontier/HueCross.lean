module

public import Gacs.Paper.Frontier.HueOwnTrace
public import Gacs.Paper.Frontier.HueFence

/-! §§14.13–15, 21.12. A cell off the grid never gets between two ropes of one grid whose ends stand in one full row. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
open Stage Cradle.Splice Ridge
open FirstHue (byStart)

/-- A trace which goes from one side of p to the other touches p. -/
theorem crosses {on : ℤ → Time → Prop} {B x z p : ℤ} {v T : Time} (pos : 0 < B) (X : Trace on B x v z T)
    (side : (x < p ∧ p ≤ z) ∨ (p < x ∧ z ≤ p)) : ∃ m c, T ≤ c ∧ c ≤ v ∧ on m c ∧ |m-p| < B := by
  induction X with
  | stay h held => omega
  | @step x y z v c T h held near rest ih =>
    by_cases a : |x-p| < B
    · exact ⟨x,v,rest.le.trans h,le_rfl,held v ⟨h,le_rfl⟩,a⟩
    by_cases b : |y-p| < B
    · exact ⟨y,c,rest.le,h,rest.head,b⟩
    rw [abs_lt] at a b
    have next : (y < p ∧ p ≤ z) ∨ (p < y ∧ z ≤ p) := by
      clear ih
      omega
    obtain ⟨m,d,Td,dc,on',cl⟩ := ih next
    exact ⟨m,d,Td,dc.trans h,on',cl⟩

variable {p : Design} {δ : ℝ} (r : Stage p δ) {o o' x y z w q : ℤ} {s v V : Time} {d d' : Bool}

/-- Two ropes of one grid end in one row. No cell off the grid stands between them. -/
theorem no_stranger (up : r.s.n ≠ 0) (late : r.M.P.upper ≤ s)
    (guard : ∀ y, |y-o| ≤ 7*((r.s.Q:ℤ)*r.s.B) → ∀ a ≤ V, Fourteen.guard r.M r.h y a true)
    (cover : ∀ q m c b, |q-o| ≤ 6*((r.s.Q:ℤ)*r.s.B) → b ≤ V → s ≤ c → c < b → r.present m c → |m-q| < r.s.B → m ≠ q →
      r.present q b → ¬Ten.isolatedBefore r.M.L r.M.B r.h q b)
    (grid : (r.s.B:ℤ) ∣ o'-o) (shift : |o'-o| ≤ (r.s.Q:ℤ)*r.s.B)
    (row : ∀ q, z < q → q < w → ∃ m, r.present m s ∧ |m-q| < r.s.B ∧ (r.s.B:ℤ) ∣ m-o)
    (vV : v ≤ V) (X : Trace (Rope r d o) r.s.B x v z s) (Y : Trace (Rope r d' o') r.s.B y v w s)
    (xq : x < q) (qy : q < y) (on : r.present q v) (off : ¬(r.s.B:ℤ) ∣ q-o) : False := by
  have B0 : 0 < (r.s.B:ℤ) := by exact_mod_cast (limits r.s).2.1
  have Q1 : (r.s.B:ℤ) ≤ (r.s.Q:ℤ)*r.s.B := by
    have : (1:ℤ) ≤ r.s.Q := by exact_mod_cast (show 1 ≤ r.s.Q by have := reach_modulus r.s; omega)
    nlinarith
  let lo := o-6*((r.s.Q:ℤ)*r.s.B)
  let hi := o+6*((r.s.Q:ℤ)*r.s.B)
  suffices ∀ n : ℕ, ∀ v x y q, v ≤ V → Trace (Rope r d o) r.s.B x v z s → Trace (Rope r d' o') r.s.B y v w s →
      x < q → q < y → r.present q v → ¬(r.s.B:ℤ) ∣ q-o → (births r lo hi s v).ncard ≤ n → False from
    this _ v x y q vV X Y xq qy on off le_rfl
  let S : ℤ → Time → Prop := fun q t => r.present q t ∧ ¬(r.s.B:ℤ) ∣ q-o
  have legal (t : Time) (a b : ℤ) (ha : r.present a t) (hb : r.present b t) (lt : a < b) : a+(r.s.B:ℤ) ≤ b :=
    r.ground.regular.legal t a b ha hb lt
  have gridY {m : ℤ} {t : Time} (h : Rope r d' o' m t) : (r.s.B:ℤ) ∣ m-o := by
    have := dvd_add h.1.2 grid
    rwa [sub_add_sub_cancel] at this
  have ord {e : Bool} {g : ℤ} {x z q : ℤ} {v s : Time} (G : ∀ m t, Rope r e g m t → (r.s.B:ℤ) ∣ m-o)
      (X : Trace (Rope r e g) r.s.B x v z s) (stand : ∀ t ∈ Set.Icc s v, S q t) : (x < q → z < q) ∧ (q < x → q < z) := by
    have P : Trace S r.s.B q v q s := .stay X.le stand
    refine ⟨fun h => X.order B0 ?_ (fun a t h k => k.2 (G a t h)) P h,fun h => P.order B0 ?_ (fun a t h k => h.2 (G a t k)) X h⟩
    all_goals
      intro t a b ha hb
      exact legal t a b (ha.elim (fun h => by first | exact h.1.1.1 | exact h.1) fun h => by first | exact h.1 | exact h.1.1.1)
        (hb.elim (fun h => by first | exact h.1.1.1 | exact h.1) fun h => by first | exact h.1 | exact h.1.1.1)
  have GX : ∀ m t, Rope r d o m t → (r.s.B:ℤ) ∣ m-o := fun m t h => h.1.2
  have GY : ∀ m t, Rope r d' o' m t → (r.s.B:ℤ) ∣ m-o := fun m t h => gridY h
  have finish {q : ℤ} (zq : z < q) (qw : q < w) (on : r.present q s) (off : ¬(r.s.B:ℤ) ∣ q-o) : False := by
    obtain ⟨m,pm,near,g⟩ := row q zq qw
    rw [abs_lt] at near
    rcases lt_trichotomy m q with h|h|h
    · have := legal s m q pm on h; omega
    · exact off (h ▸ g)
    · have := legal s q m on pm h; omega
  intro n
  induction n with
  | zero =>
    intro v x y q vV X Y xq qy on off few
    rcases life r (T:=s) on with all|⟨b,sb,bv,born,span⟩
    · have st : ∀ t ∈ Set.Icc s v, S q t := fun t h => ⟨all t h,off⟩
      exact finish ((ord GX X st).1 xq) ((ord GY Y st).2 qy) (all s ⟨le_rfl,X.le⟩) off
    obtain ⟨xb,X₁,X₂⟩ := X.cut sb.le bv
    obtain ⟨yb,Y₁,Y₂⟩ := Y.cut sb.le bv
    have st : ∀ t ∈ Set.Icc b v, S q t := fun t h => ⟨span t h.1 h.2,off⟩
    have a := (ord GX X₁ st).1 xq
    have c := (ord GY Y₁ st).2 qy
    have h₁ := abs_le.mp X₁.last.2
    have h₂ := abs_le.mp Y₁.last.2
    have h₃ := abs_le.mp shift
    have none := (Set.ncard_eq_zero (births_finite r)).mp (Nat.le_zero.mp few)
    exact absurd (show (q,b) ∈ births r lo hi s v from ⟨⟨by dsimp only [lo]; omega,by dsimp only [hi]; omega⟩,sb,bv,born⟩) (by rw [none]; simp)
  | succ n ih =>
    intro v x y q vV X Y xq qy on off few
    rcases life r (T:=s) on with all|⟨b,sb,bv,born,span⟩
    · have st : ∀ t ∈ Set.Icc s v, S q t := fun t h => ⟨all t h,off⟩
      exact finish ((ord GX X st).1 xq) ((ord GY Y st).2 qy) (all s ⟨le_rfl,X.le⟩) off
    obtain ⟨xb,X₁,X₂⟩ := X.cut sb.le bv
    obtain ⟨yb,Y₁,Y₂⟩ := Y.cut sb.le bv
    have st : ∀ t ∈ Set.Icc b v, S q t := fun t h => ⟨span t h.1 h.2,off⟩
    have a := (ord GX X₁ st).1 xq
    have c := (ord GY Y₁ st).2 qy
    have h₁ := abs_le.mp X₁.last.2
    have h₂ := abs_le.mp Y₁.last.2
    have h₃ := abs_le.mp shift
    have site : |q-o| ≤ 6*((r.s.Q:ℤ)*r.s.B) := by rw [abs_le]; omega
    have onb := span b le_rfl bv
    have bV := bv.trans vV
    -- something touched q before
    obtain ⟨m,e,se,eb,pm,near,g⟩ : ∃ m e, s ≤ e ∧ e ≤ b ∧ r.present m e ∧ |m-q| < r.s.B ∧ (r.s.B:ℤ) ∣ m-o := by
      by_cases l : z < q
      · by_cases k : q < w
        · obtain ⟨m,pm,near,g⟩ := row q l k
          exact ⟨m,s,le_rfl,sb.le,pm,near,g⟩
        obtain ⟨m,e,se,eb,h,near⟩ := crosses B0 Y₂ (p:=q) (.inr ⟨c,not_lt.mp k⟩)
        exact ⟨m,e,se,eb,h.1.1.1,near,GY _ _ h⟩
      obtain ⟨m,e,se,eb,h,near⟩ := crosses B0 X₂ (p:=q) (.inl ⟨a,not_lt.mp l⟩)
      exact ⟨m,e,se,eb,h.1.1.1,near,GX _ _ h⟩
    have ne : m ≠ q := fun h => off (h ▸ g)
    have before : e < b := by
      refine eb.lt_of_ne fun h => ?_
      subst h
      rw [abs_lt] at near
      rcases lt_or_gt_of_ne ne with l|l
      · have := legal e m q pm onb l; omega
      · have := legal e q m onb pm l; omega
    have open' := cover q m e b site bV se before pm near ne onb
    obtain ⟨k,f,fb,stand⟩ := birth_parent r up (late.trans_lt sb) (fun y hy a ab => guard y (by
      change |y-q| ≤ (r.s.B:ℤ) at hy
      have := abs_sub_le y q o; omega) a (ab.trans bV)) born open'
    have nextTo : Ten.shift q k r.M.B = q+(r.s.B:ℤ) ∨ Ten.shift q k r.M.B = q-(r.s.B:ℤ) := by
      change Ten.shift q k r.s.B = _ ∨ Ten.shift q k r.s.B = _
      cases k <;> simp [Ten.shift]
    generalize Ten.shift q k r.M.B = q' at stand nextTo
    have off' : ¬(r.s.B:ℤ) ∣ q'-o := fun h => off (by
      rcases nextTo with e|e
      · have := dvd_sub h (dvd_refl (r.s.B:ℤ)); rwa [show q'-o-(r.s.B:ℤ) = q-o by omega] at this
      · have := dvd_add h (dvd_refl (r.s.B:ℤ)); rwa [show q'-o+(r.s.B:ℤ) = q-o by omega] at this)
    obtain ⟨t,ht,tb⟩ := exists_between (max_lt fb sb)
    have ft := (le_max_left _ _).trans ht.le
    have ts := (le_max_right _ _).trans ht.le
    have a' : xb < q' := by
      have := legal b xb q X₂.head.1.1.1 onb a
      have : xb ≠ q' := fun h => off' (h ▸ GX _ _ X₂.head)
      omega
    have c' : q' < yb := by
      have := legal b q yb onb Y₂.head.1.1.1 c
      have : q' ≠ yb := fun h => off' (h ▸ GY _ _ Y₂.head)
      omega
    obtain ⟨xt,X₃,X₄⟩ := X₂.cut ts tb.le
    obtain ⟨yt,Y₃,Y₄⟩ := Y₂.cut ts tb.le
    have st' : ∀ e ∈ Set.Icc t b, S q' e := fun e h => ⟨(stand e ⟨ft.trans h.1,h.2⟩).1,off'⟩
    refine ih t xt yt q' (tb.le.trans bV) X₄ Y₄ ((ord GX X₃ st').1 a') ((ord GY Y₃ st').2 c') (st' t ⟨le_rfl,tb.le⟩).1 off' ?_
    have strict : births r lo hi s t ⊂ births r lo hi s v := by
      refine ⟨fun e he => ⟨he.1,he.2.1,he.2.2.1.trans (tb.le.trans bv),he.2.2.2⟩,fun all => ?_⟩
      exact (all (show (q,b) ∈ births r lo hi s v from ⟨⟨by dsimp only [lo]; omega,by dsimp only [hi]; omega⟩,sb,bv,born⟩)).2.2.1.not_gt tb
    have := Set.ncard_lt_ncard strict (births_finite r)
    omega

#print axioms no_stranger
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
