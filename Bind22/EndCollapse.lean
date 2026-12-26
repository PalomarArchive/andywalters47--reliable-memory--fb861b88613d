module

public import Bind22.EndTies

/-! The ties of a band at a wall when the short row at the wall does not stand. The struck part and the first pitch of
that row make up a part [P,Q) of at most 21 pitches. The pitch Q beyond it is away. While it stays away the part settles as
if a member stood there. When it comes back, its donor Q-1 is itself a refill, so it is tied to the lip, and the whole part
is linked. Either way every member reaches an end for 65 dwells, and that is enough. Pure combinatorics of dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R P Q : ℤ} {h z₀ z₁ s E : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}

/-- If every member reaches an end for 65 dwells, all later stays are tied. -/
theorem ties_of_reach (W : World L R h z₀ z₁ M J D Ev) {c : ℝ} (K : Kids L R h c E M J) (low : z₀ ≤ c)
    (long : c+65*h ≤ E) (top : E ≤ z₁)
    (good : ∀ z, c ≤ z → z ≤ c+65*h → ∀ x, L ≤ x → x < R → M x z → right J R x z ∨ left J L x z) :
    Ties L R (c+17*h) E M J := by
  have pos := W.pos
  have U : World L R h c z₁ M J D Ev := W.later low
  have all := (U.later (s:=c+15*h) (by linarith)).whole (fun z a b => good z (by linarith) (by linarith))
    (fun {y t w} a b d p q => by
      obtain ⟨tw,wt,-,-⟩ := W.short d
      exact U.steady a b d (by linarith) (by linarith) (fun z p' q' => good z (by linarith) (by linarith) y a b
        (W.held d z (by linarith) q')))
  have K' : Kids L R h (c+15*h) E M J := by
    constructor
    intro n o z a b c d e f g
    exact K.born a b (by linarith) d e f g
  rw [show c+17*h = c+15*h+2*h by ring]
  intro n y z Ln nR sy yz zE stay
  refine W.ties (s:=c+15*h) (E:=E) K' (by linarith) top
    (fun z a b => (all z (by linarith) (b.trans top)).1)
    (fun {y t w} a b d p q => (all t (by linarith) (q.trans top)).2 y w a b d (by have := (W.short d).1; linarith)) Ln nR sy yz zE stay

/-- A part of a band is a band while its left neighbour stands and its right neighbour is away. -/
theorem World.part_gap (W : World L R h z₀ z₁ M J D Ev) (LP : L ≤ P) (QR : Q ≤ R) (low : z₀ ≤ s) (top : E ≤ z₁)
    (outL : L < P → ∀ z, s ≤ z → z ≤ E → M (P-1) z) (gap : ∀ z, s ≤ z → z ≤ E → ¬M Q z) :
    World P Q h s E M J (fun y t w => D y t w ∧ s < w ∧ w ≤ E) Ev where
  pos := W.pos
  cut := by
    intro m z z' a b c d e on off
    obtain ⟨y,t,w,hy,l,r,hD,i,k⟩ := W.cut (LP.trans a) (b.trans QR) (low.trans c) d (e.trans top) on off
    have away := (W.short hD).2.2.2
    refine ⟨y,t,w,hy,?_,?_,⟨hD,c.trans_lt i,k.trans e⟩,i,k⟩
    · by_contra! g
      obtain rfl : y = P-1 := by omega
      exact away (outL (by omega) w (c.trans i.le) (k.trans e))
    by_contra! g
    obtain rfl : m = Q := by omega
    exact gap z c (d.trans e) (W.ends on).2
  short := fun h => W.short h.1
  held := fun h => W.held h.1
  wide := fun h => W.wide h.1
  last := fun h => W.last h.1
  born := by
    intro x E' a b c d m no
    have pos := W.pos
    obtain ⟨g,gE,run,new,why⟩ := W.born (LP.trans a) (b.trans_le QR) (by linarith) (d.trans top) m no
    exact ⟨g,gE,run,new,why.imp (fun k => ⟨k.1,fun lt => k.2 (by omega)⟩) (fun k => ⟨k.1,fun lt => k.2 (by omega)⟩)⟩
  stop := fun h => h.2.2
  ends := fun h => W.ends h
  back := fun a b c d e f g => W.back (LP.trans a) (b.trans_le QR) (low.trans c) d e (f.trans top) g
  come := fun a b c d e f g => W.come (LP.trans a) (b.trans_le QR) (low.trans c) d (e.trans top) f g

/-- The ties of the band when the pitch Q next to the part is away at o. -/
theorem ties_of_gap {o : ℝ} (W : World L R h z₀ z₁ M J D Ev) (LP : L ≤ P) (PQ : P < Q) (QR : Q < R) (thin : Q ≤ P+21)
    (K : Kids L R h o E M J) (low : z₀ ≤ o) (long : o+25330*h ≤ E) (top : E ≤ z₁)
    (outL : L < P → ∀ z, o ≤ z → z ≤ o+25330*h → M (P-1) z)
    (linkL : ∀ z, o ≤ z → z ≤ o+25330*h → ∀ m, L ≤ m → m < P → J m z)
    /- the part settles while Q is away -/
    (G : (∀ z, o ≤ z → z ≤ o+25265*h → ¬M Q z) →
      Settled P Q h o (o+25265*h) M J (fun y t w => D y t w ∧ o < w ∧ w ≤ o+25265*h))
    /- what still stands beyond Q is linked to the wall until 65 dwells after the return of Q -/
    (tail : ∀ z, o ≤ z → z ≤ o+25330*h → (∀ u, o ≤ u → u+65*h < z → ¬M Q u) → ∀ x, Q < x → x < R → M x z → right J R x z)
    /- Q comes back from the left, and then the part and Q are linked for 65 dwells -/
    (giver : ∀ z, o ≤ z → z ≤ o+25265*h → M Q z → ∃ b, o ≤ b ∧ b ≤ z ∧ (∀ u, o ≤ u → u < b → ¬M Q u) ∧
      ∀ u, b ≤ u → u ≤ b+65*h → ∀ m, P ≤ m → m ≤ Q → J m u) : Ties L R (o+25282*h) E M J := by
  have pos := W.pos
  have kids {c : ℝ} (sc : o ≤ c) : Kids L R h c E M J :=
    ⟨fun a b c d e f g => K.born a b (sc.trans c) d e f g⟩
  rcases Classical.em (∃ z, o ≤ z ∧ z ≤ o+25265*h ∧ M Q z) with back|back
  · obtain ⟨z,oz,zo,m⟩ := back
    obtain ⟨b,ob,bz,none,row⟩ := giver z oz zo m
    have T : Ties L R (b+17*h) E M J := ties_of_reach W (c:=b) (E:=E) (kids ob) (by linarith) (by linarith) top
      (fun z p q x Lx xR m => by
        rcases le_or_gt x Q with g|g
        · right
          intro m' a c
          rcases lt_or_ge m' P with i|i
          · exact linkL z (by linarith) (by linarith) m' a i
          exact row z p q m' i (c.trans g)
        exact .inl (tail z (by linarith) (by linarith) (fun u i k => none u i (by linarith)) x g xR m))
    intro n y z a b c d e f
    exact T a b (by linarith) d e f
  push Not at back
  have V := W.part_gap (s:=o) (E:=o+25265*h) LP QR.le low (by linarith) (fun a z p q => outL a z p (by linarith)) back
  have T₀ : Ties P Q (o+25200*h) (o+25265*h) M J := (G back).ties V thin le_rfl le_rfl
  have T : Ties L R (o+25200*h+17*h) E M J := ties_of_reach W (c:=o+25200*h) (E:=E) (kids (by linarith)) (by linarith)
    (by linarith) top (fun z p q x Lx xR m => by
      rcases lt_trichotomy x Q with g|rfl|g
      · right
        intro m' a c
        rcases lt_or_ge m' P with i|i
        · exact linkL z (by linarith) (by linarith) m' a i
        have := (T₀ (i.trans c) g p le_rfl (by linarith) (fun u i k => by rwa [le_antisymm k i])).resolve_left fun k =>
          back z (by linarith) (by linarith) (W.ends (k z le_rfl le_rfl Q g le_rfl)).2
        exact this z le_rfl le_rfl m' i c
      · exact (back z (by linarith) (by linarith) m).elim
      exact .inl (tail z (by linarith) (by linarith) (fun u i k => back u i (by linarith)) x g xR m))
  intro n y z a b c d e f
  exact T a b (by linarith) d e f
end
end Gacs.Paper.Frontier.Front
