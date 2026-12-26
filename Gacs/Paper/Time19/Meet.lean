module

public import Gacs.Paper.Time19.Duel

/-! The first contact is determined by the observed strip. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

variable {p : Design} {n : ℕ} {x : ℤ} {w v : Sample p.base} {z y : Visit} {i j : ℕ}

variable {t : Time} {u a b : ℤ} {k : ℕ} {d : Duel p.plan n x}

theorem SeenThrough.cells (h : SeenThrough p n x w v t)
    (safe : inner p.plan n x u) {s : Time} (l : s + 6*H p.plan n ≤ t) :
    p.history n w u s = p.history n v u s :=
  h ⟨u,s⟩ safe l

namespace Pressure
variable {s : Strong.Word 1}
theorem lit.transfer (read : SeenThrough p n x w v t)
    (date : SelfOrg.start p.plan n + 6*H p.plan n ≤ t) (r : Bool)
    (h : lit p n w (baseSite p.plan n x r) s) :
    lit p n v (baseSite p.plan n x r) s := by
  intro y distance
  have observe : ∀ z, |z-y| < 3*(B p.plan.R n:ℤ) → ∀ a ≤ (SelfOrg.start p.plan n:Time),
      see (shown p.orbit) n w z a = see (shown p.orbit) n v z a := by
    intro z near a early
    rw [see_hist,see_hist]
    apply congrArg
    apply read ⟨z,a⟩ _ ((add_le_add_left early _).trans date)
    have gap := abs_lt.mp near
    have d := abs_le.mp distance
    have width : 23*B p.plan.R n ≤ B p.plan.R (n+1) := (Eleven.step p.plan.large n).bigW
    change x-120*big p.plan n ≤ z ∧ z ≤ x+120*big p.plan n
    unfold baseSite big at d
    unfold big
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at d <;> omega
  have narrow : ∀ z, SelfOrg.across p.plan n y z → |z-y| < 3*(B p.plan.R n:ℤ) := by
    intro z d
    unfold SelfOrg.across at d
    omega
  obtain ⟨⟨⟨z,d,close,present⟩,⟨u,a,b,here,past,prior⟩,color⟩,kind⟩ := h y distance
  refine ⟨⟨⟨z,d,close,?_⟩,⟨u,a,b,here,past,?_⟩,?_⟩,?_⟩
  · exact (observe _ close _ le_rfl).symm.trans present
  · exact (observe _ (narrow _ here) a past.1).symm.trans prior
  · intro z q d pos early paint
    exact color z q d pos early ((observe _ (narrow _ pos) _ early.1).trans paint)
  intro z d pos paint
  exact kind z d pos ((observe _ (narrow _ pos) _ le_rfl).trans paint)

theorem seenStation : SeenStation := by
  intro p n x w v t read date
  have iff : (∃ s, lit p n w (baseSite p.plan n x true) s) ↔
      ∃ s, lit p n v (baseSite p.plan n x true) s :=
    ⟨fun ⟨s,a⟩ => ⟨s,a.transfer read date true⟩,fun ⟨s,a⟩ => ⟨s,a.transfer read.flip date true⟩⟩
  unfold station
  apply congrArg
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  exact iff

theorem seenPick : SeenPick := by
  intro p n x w v t u read byThen y
  let c := station p n x w
  have width : 23*B p.plan.R n ≤ B p.plan.R (n+1) := (Eleven.step p.plan.large n).bigW
  have span : |c-x| ≤ 40*big p.plan n := by
    unfold c station baseSite big
    rw [abs_le]
    split <;> omega
  have same (m : ℕ) (early : (m:Time) ≤ u) (a : ℤ) :
      Anchor.link p n w c m a ↔ Anchor.link p n v c m a := by
    unfold Anchor.link
    apply and_congr_right
    intro loc
    have cost := (add_le_add_left early _).trans byThen
    have space : inner p.plan n x a ∧ inner p.plan n x (a+B p.plan.R n) := by
      rw [abs_le] at loc span
      unfold inner big at *
      omega
    unfold Anchor.here
    rw [read.cells space.1 cost,read.cells space.2 cost]
  have eq (a : ℤ) : Anchor.chosen p n w c u a ↔ Anchor.chosen p n v c u a := by
    unfold Anchor.chosen
    refine exists_congr fun k => and_congr_right fun kt => ?_
    have law (l : ℕ) (lk : l ≤ k) := same l ((Nat.cast_le.mpr lk).trans kt)
    exact ⟨fun h => h.transfer law,fun h => h.transfer fun l lk b => (law l lk b).symm⟩
  unfold Anchor.pick
  have ext : Anchor.chosen p n w c u = Anchor.chosen p n v c u := funext fun a => propext (eq a)
  unfold c at ext
  rw [ext]

end Pressure

def VisibleFace : Prop :=
  ∀ (p : Design) n x (w v : Sample p.base) (z : Visit) (k : ℕ) a b t,
    SeenThrough p n x w v t → inner p.plan n x z.site → z.date ≤ k →
    (k:Time) + 6*H p.plan n ≤ t → faceAt p n x w z k a b → faceAt p n x v z k a b

theorem visibleFace : VisibleFace := by
  intro p n x w v z k a b t h safe past l read
  rcases read with close|⟨m,space,left,right,between,germ,small⟩
  · exact Or.inl close
  refine Or.inr ⟨m,space,left,right,between,?_,?_⟩
  · rw [←h.cells space l]
    exact germ
  have seen := (add_le_add_left past (6*H p.plan n)).trans l
  rw [← h.sizeAt safe seen,← h.sizeAt (z:=⟨m,k⟩) space l]
  exact small

def VisibleEdge : Prop :=
  ∀ (p : Design) n x (w v : Sample p.base) (k : ℕ) (d : Duel p.plan n x) a b t,
    SeenThrough p n x w v t → inner p.plan n x a → (k:Time) + 6*H p.plan n ≤ t →
      measured p n w k (d.c false) a b → measured p n v k (d.c false) a b

theorem visibleEdge : VisibleEdge := by
  intro p n x w v k d a b t h safe l read
  unfold measured
  rw [←h.cells (d.centers false) l,←h.cells safe l]
  exact read

theorem visibleThird (h : SeenThrough p n x w v t) (l : (k:Time) + 6*H p.plan n ≤ t)
    (a b y : ℤ) : thirdAt p n x w k a b y ↔ thirdAt p n x v k a b y := by
  unfold thirdAt outsider
  apply and_congr_right
  intro e
  rw [h.cells e l]

theorem Contact.transfer (g : Contact p n x w z k d a b)
    (h : SeenThrough p n x w v t) (safe : inner p.plan n x z.site)
    (l : (k:Time) + 6*H p.plan n ≤ t) : Contact p n x v z k d a b := by
  have seen := (add_le_add_left g.first (6*H p.plan n)).trans l
  have era := h.cells safe seen
  have own := h.cells g.aSafe l
  have other := h.cells g.bSafe l
  refine ⟨g.first,g.started,g.aSafe,g.bSafe,?_,?_,?_,?_,visibleFace p n x w v z k a b t h safe g.first l g.distance,?_,visibleEdge p n x w v k d a b t h g.aSafe l g.counted,?_,?_,?_,?_,?_⟩
  · unfold centered
    rw [← era,← h.sizeAt safe seen]
    exact g.origin
  · have observed := Pressure.seenStation p n x w v t h
      ((add_le_add_left (Nat.cast_le.mpr g.started) _).trans l)
    unfold outsider
    rw [← own,← other,← observed,← h.sizeAt safe seen]
    exact g.localOne
  · unfold centered
    rw [← own]
    exact g.head
  · unfold centered
    rw [← other]
    exact g.rival
  · rw [← own]
    exact g.challenge
  · rw [← other]
    exact g.receiver
  · rw [← h.sizeAt safe seen,← h.sizeAt (z:=⟨b,k⟩) g.bSafe l]
    exact g.comparable
  · rw [g.singleton]
    unfold outsider
    rw [← own,← other]
    exact and_congr_right' (and_congr_right' (exists_congr (visibleThird h l a b)))
  · exact fun yes => (visibleThird h l a b _).mp (g.chosenThird yes)
  have observed := Pressure.seenStation p n x w v t h
    ((add_le_add_left (Nat.cast_le.mpr g.started) _).trans l)
  rw [←observed,←h.sizeAt safe seen,←Pressure.seenPick p n x w v t z.date h seen a]
  exact g.anchor

theorem meet.transfer (g : meet p n x w z k d) (h : SeenThrough p n x w v t)
    (safe : inner p.plan n x z.site) (l : (k:Time) + 6*H p.plan n ≤ t) :
    meet p n x v z k d := by
  obtain ⟨u,a,f⟩ := g
  exact ⟨u,a,f.transfer h safe l⟩

structure Match (p : Design) (n : ℕ) (x : ℤ) (w : Sample p.base) (i : ℕ)
    (z : Visit) (k : ℕ) (d : Duel p.plan n x) : Prop where
  tag : Tag p n x w i z
  facing : FirstHit (meet p n x w z) k d

theorem Match.transfer (m : Match p n x w i z k d) (h : SeenThrough p n x w v t)
    (l : (k:Time) + 6*H p.plan n ≤ t) : Match p n x v i z k d := by
  have time : z.date ≤ k := by obtain ⟨_,_,e⟩ := m.facing.now; exact e.first
  refine ⟨m.tag.transfer h ((add_le_add_left time _).trans l),m.facing.transfer ?_⟩
  intro s q d
  have past := (add_le_add_left (Nat.cast_le.mpr q) (6*H p.plan n)).trans l
  have safe := m.tag.near.inside
  exact ⟨fun a => meet.transfer a h safe past,fun a => meet.transfer a h.flip safe past⟩

theorem Match.unique {r : ℕ} {d' : Duel p.plan n x}
    (a : Match p n x w i z k d) (b : Match p n x w i y r d') :
    z = y ∧ k = r ∧ d = d' := by
  have e := a.tag.unique b.tag
  subst y
  exact ⟨rfl,a.facing.unique b.facing⟩

end
end Gacs.Paper.Frontier.Time19.Chase
