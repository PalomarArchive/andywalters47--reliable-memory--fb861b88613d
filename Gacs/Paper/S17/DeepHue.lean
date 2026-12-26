module

public import Gacs.Paper.S17.FenceSide
public import Gacs.Paper.S17.Turn

/-! A member which bids inward has more than 21 siblings behind it. The opening is at most 21 wide. So the chain
of siblings reaches the row outside, and the bidder has the color of the row. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (near viewed producedAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {a t b u : Time}
    {f : Gap15.Fields A} {p : Portal s A.M} {j c : Bool} {n : ℕ} {o : ℤ} {I : Set ℤ}

/-- A live cell keeps its color. -/
def fastHue (A : Scene s S D) :=
  ∀ x u t, producedAt A x u t → (atCell A ⟨x,u⟩).kind.live → (atCell A ⟨x,t⟩).kind.live →
    (atCell A ⟨x,t⟩).color = (atCell A ⟨x,u⟩).color

/-- Outside the opening the cells of the colony o have the color c. -/
def rimHue (A : Scene s S D) (I : Set ℤ) (o : ℤ) (c : Bool) (u b : Time) :=
  ∀ x ∉ I, ∀ v ∈ Set.Icc u b, (atCell A ⟨x,v⟩).kind.live →
    Twelve.colony x (atCell A ⟨x,v⟩).toHead = o → (atCell A ⟨x,v⟩).color = c

/-- A dormant cell which fits one cell fits every other cell of the same color. -/
def joins (A : Scene s S D) (p : Portal s A.M) :=
  ∀ v g h, A.M.L.present v → A.M.L.present g → A.M.L.present h → (p.repair v).kind = .latent →
    (A.F g).color = (A.F h).color → A.M.L.fits v g → A.M.L.fits v h

theorem shift_close (x : ℤ) (j : Bool) (B : ℕ) : |Ten.shift x j B-x| ≤ 2*(B:ℤ) := by
  cases j
  · rw [show Ten.shift x false B-x = -(B:ℤ) by simp [Ten.shift],abs_neg,abs_of_nonneg (by positivity)]
    omega
  rw [show Ten.shift x true B-x = (B:ℤ) by simp [Ten.shift],abs_of_nonneg (by positivity)]
  omega

theorem kin_colony (width : A.M.B = s.B)
    (kin : siblings (atCell A ⟨x,u⟩) (atCell A ⟨near A x j,u⟩) j)
    (e : ¬endCell j (atCell A ⟨x,u⟩).toHead) :
    Twelve.colony (near A x j) (atCell A ⟨near A x j,u⟩).toHead = Twelve.colony x (atCell A ⟨x,u⟩).toHead := by
  have off : index (atCell A ⟨near A x j,u⟩).toHead =
      index (atCell A ⟨x,u⟩).toHead + sign j := by
    rcases kin.2.2.1 with k|k
    · exact (Twelve.boundary j _ _ k.2.1).mpr e
    exact k.address
  unfold Twelve.colony
  rw [off,show near A x j = x+sign j*s.B by
    cases j <;> simp [Gap15.near,Ten.shift,sign,width,sub_eq_add_neg],
    add_mul,add_sub_add_right_eq_sub]

namespace Scan
variable (w : Scan f I a b) (keep : fastHue A) (rim : rimHue A I o c u b)
include w keep rim

theorem deep_tone (loc : x ∈ I) (start : a+A.M.P.upper ≤ u) (stop : t ≤ b)
    (enough : u+n*(2*A.M.P.upper) ≤ t) (live : (atCell A ⟨x,t⟩).kind.live)
    (own : Twelve.colony x (atCell A ⟨x,t⟩).toHead = o) (high : n < depthAt A x t j) :
    (atCell A ⟨x,t⟩).color = c ∨ x+(n:ℤ)*(sign j*A.M.B) ∈ I := by
  induction n generalizing x t with
  | zero => exact .inr (by simpa using loc)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at enough
    have begin₀ := start.trans (le_self_add.trans (le_self_add.trans enough))
    obtain ⟨v,before,early,write,next,kin,edge⟩ := watched w.ground w.strict.watch
      (w.surveyed loc begin₀ stop) live (le_add_self.trans begin₀) high
    have due := le_of_add_le_add_right (enough.trans early.le)
    have past : u ≤ v := le_self_add.trans due
    have broad : durable (atCell A ⟨x,t⟩) s.U := Or.inr (by omega)
    have idx := (w.retain live kin.1 broad write).1
    have old : Twelve.colony x (atCell A ⟨x,v⟩).toHead = o := by
      unfold Twelve.colony at own ⊢
      rw [idx]
      exact own
    have there := (kin_colony w.width kin edge).trans old
    have hue : (atCell A ⟨x,t⟩).color = (atCell A ⟨near A x j,v⟩).color :=
      (keep x v t write kin.1 live).trans kin.2.2.2.1
    by_cases inside : near A x j ∈ I
    · rcases ih inside (before.le.trans stop) due kin.2.1 there next with h|h
      · exact .inl (hue.trans h)
      right
      rw [show x+((↑(n+1:ℕ)):ℤ)*(sign j*A.M.B) =
          near A x j+(n:ℤ)*(sign j*A.M.B) by
            cases j <;> simp [Gap15.near,Ten.shift,sign] <;> ring]
      exact h
    exact .inl (hue.trans (rim _ inside v ⟨past,before.le.trans stop⟩ kin.2.1 there))

/-- A member which bids has the color of the row. -/
theorem bidder_tone (start : a+A.M.P.upper ≤ u) (stop : t ≤ b) (enough : u+44*A.M.P.upper ≤ t)
    (mem : (atCell A ⟨x,t⟩).kind = .member) (own : Twelve.colony x (atCell A ⟨x,t⟩).toHead = o)
    (send : (A.F (A.h x t)).wish (!j) = .member) : (atCell A ⟨x,t⟩).color = c := by
  have y : (atCell A ⟨x,t⟩).kind.live := by rw [mem]; trivial
  by_cases inside : x ∈ I
  swap
  · exact rim x inside t ⟨le_self_add.trans enough,stop⟩ y own
  have begin₀ : a+A.M.P.upper ≤ t := start.trans (le_self_add.trans enough)
  obtain ⟨v,before,early,read,_⟩ := reads_back w.ground (w.surveyed inside begin₀ stop) y
    (le_add_self.trans begin₀)
  obtain ⟨valid,measure⟩ := (priority _ _).mp (w.strict.write _ _ _ read mem send)
  have parent := valid.2.1
  change (f.repair (A.h x v)).toActor.kind = .member at parent
  rw [f.actor] at parent
  have prev : (atCell A ⟨x,v⟩).kind.live := by
    change (A.F (A.h x v)).kind.live
    rw [parent]; trivial
  have idx := (w.retain y prev (n:=0) (.inl mem) read).1
  have old : Twelve.colony x (atCell A ⟨x,v⟩).toHead = o := by
    unfold Twelve.colony at own ⊢
    rw [idx]
    exact own
  change delta < ((f.repair (A.h x v)).toActor.depth (!(!j))).val at measure
  rw [f.actor,Bool.not_not] at measure
  rw [show u+44*A.M.P.upper=u+42*A.M.P.upper+2*A.M.P.upper by ring] at enough
  have time : u+(delta:Time)*(2*A.M.P.upper) ≤ v := by
    norm_num [delta,←mul_assoc]
    exact le_of_add_le_add_right (enough.trans early.le)
  rw [keep x v t read prev y]
  refine (w.deep_tone keep rim inside start (before.le.trans stop) time prev old measure).resolve_right ?_
  intro hit
  have no := w.short _ hit x inside
  rw [add_sub_cancel_left] at no
  cases j <;> simp [sign,abs_mul] at no

end Scan

end
end Gacs.Paper.Seventeen
