module

public import Gacs.Paper.S17.Aperture

/-! Lemma 14.7 in the two directions needed by 17.2.
A first obstruction can clear, a second may be born even at
that exact switch. The test after the second erasure works
for every later replacement and either side. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x y : ℤ} {a b t : Time} {j : Bool} {z : Issuer s M} {p : Portal s M}

namespace Aperture
variable {c : Bool} (w : Aperture z p h c x j a t)
include w

/-- A physical birth in the strip gives the fresh timer
and a real counter-bearing parent on the opposite side. -/
theorem actual (n : plain z c h x a t) (u : site x M.B j y) (q : a < b) (l : a+612*M.P.upper ≤ b)
    (k : b ≤ t) (m : Ten.birth M.L h y b) :
    Fresh p h y b t ∧ fathered z h y b j := by
  obtain ⟨e,c₀⟩ := w.arms y u b q k m
  refine ⟨⟨w.pass,w.legal.right,w.legal.finite,
    fun _ i f => w.blocker _ u _ (q.le.trans i) f,
    fun _ i f => w.service _ u _ (l.trans i) f,w.ratio,?_,e⟩,
    must_father w.legal u q (fun _ i f => (w.donor _ i (f.trans k)).1)
      (fun _ i f => w.tone _ i (f.trans k)) (fun e₀ => by
        have m₀ := m.1
        rw [e₀] at m₀ ⊢
        exact n _ q.le k m₀) c₀⟩
  obtain ⟨v,d,g⟩ := m.2
  exact Or.inr ⟨v,d,by intro y₀; exact g (y₀ ▸ m.1)⟩

/-- A fresh competing birth within a failed service interval
precludes any further failure lasting 403 upper periods after
that birth. No hypothesis fixes the later creator's location. -/
theorem finish (n : plain z c h x a t) (u : site x M.B j y)
    (l : a+612*M.P.upper ≤ b) (k : b+403*M.P.upper ≤ t) (m : Ten.birth M.L h y b) :
    False := by
  have ab : a < b := (lt_add_of_pos_right _ (by
    have := M.P.pos.trans_le M.P.ordered; positivity : 0 < 612*M.P.upper)).trans_le l
  obtain ⟨new,old⟩ := w.actual n u ab l (le_self_add.trans k) m
  have end₀ : b+398*M.P.upper+5*M.P.upper = b+403*M.P.upper := by ring
  obtain ⟨v,bv,d,off,onDuty⟩ :=
    w.release_born u l (le_self_add.trans (end₀.le.trans k)) m.1 new.onset
  have at₀ := (add_le_add_left d (5*M.P.upper)).trans_eq end₀
  obtain ⟨r,vr,rt,z₀,k₀,oc⟩ := w.attempt (l.trans bv.le) (at₀.trans k)
  obtain ⟨q,vq,qr,born⟩ := next_site w.legal u k₀ bv vr onDuty off oc
  have d₁ := qr.trans (rt.trans at₀)
  have qt := d₁.trans k
  obtain ⟨_,stop⟩ := w.actual n k₀ ((ab.trans bv).trans_le vq) ((l.trans bv.le).trans vq) qt born
  have lower₀ : b+4*M.P.upper < v := by
    by_contra! v₀
    exact off (shows_germ new (fun _ e => w.live _ (by simp [Kind.live,e])) bv.le (vq.trans qt) v₀).1
  exact no_retry (w.up n (ab.le.trans (le_self_add.trans k))) w.legal u k₀ w.keep
    (fun _ i f => w.tone _ (ab.le.trans i) (f.trans qt))
    (fun e₀ _ i f => by rw [e₀]; exact n _ (ab.le.trans i) (f.trans qt)) new old w.live w.bids
    (fun _ i f => (w.donor _ (ab.le.trans i) (f.trans qt)).1)
    (fun _ i f => w.weak _ u _ (ab.le.trans i) (f.trans qt)) onDuty vq (qr.trans rt)
    (fun _ i f => w.across _ k₀ _ (ab.le.trans i) (f.trans qt))
    (fun _ i f => w.unloaded _ k₀ _ (ab.trans i) (f.trans qt))
    (lower₀.trans_le vq) qt d₁ stop.1
end Aperture

/-- The 17.2 healing front has a target of the donor's color within
1424 upper periods. The aperture assumptions need only hold
on a prefix of vacancy. This includes two obstructions,
arbitrary malformed initial countdowns and all three retries. -/
theorem creation {c : Bool} (g : plain z c h x a t → Aperture z p h c x j a t)
    (l : a+1424*M.P.upper ≤ t) :
    ∃ b, a ≤ b ∧ b ≤ t ∧ M.L.present (h x b) ∧ fair z c (h x b) := by
  by_contra! n
  have w := g n
  have budget : a+612*M.P.upper+5*M.P.upper+399*M.P.upper+
      5*M.P.upper+403*M.P.upper ≤ t := by
    rw [show a+612*M.P.upper+5*M.P.upper+399*M.P.upper+
      5*M.P.upper+403*M.P.upper = a+1424*M.P.upper by ring]
    exact l
  obtain ⟨v,q,f,y,e,i⟩ := w.attempt le_rfl
    (le_self_add.trans (le_self_add.trans (le_self_add.trans budget)))
  have c := (add_le_add_left (add_le_add_left (add_le_add_left f
    (399*M.P.upper)) (5*M.P.upper)) (403*M.P.upper)).trans budget
  obtain ⟨b,l₀,m,k,onDuty⟩ :=
    w.release e q (le_self_add.trans (le_self_add.trans c)) i
  have d₀ := (add_le_add_left (add_le_add_left m (5*M.P.upper))
    (403*M.P.upper)).trans c
  obtain ⟨u,bu,r,z₀,y₀,e₀⟩ := w.attempt (q.trans l₀.le) (le_self_add.trans d₀)
  obtain ⟨d,bd,du,h₀⟩ := next_site w.legal e y₀ l₀ bu onDuty k e₀
  exact w.finish n y₀ ((q.trans l₀.le).trans bd)
    ((add_le_add_left (du.trans r) _).trans d₀) h₀

end
end Gacs.Paper.Seventeen
