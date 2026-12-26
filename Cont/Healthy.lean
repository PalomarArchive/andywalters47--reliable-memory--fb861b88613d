module

public import Cont.Landed

/-! **An arm with a steady root is healthy at every pitch**, however slow it is and whatever stands over its body. Each pitch short of the last one
either showed no growth wish up to t, or it leads the arm (`Leads'`) from some date on. No calm body is asked for, so nothing is said about the
time an arm needs; what is asked at each pitch is that the site is watched, that births there give dormant cells, that no growth cell stands there
at the start, and that the outer side of a dormant or young growth cell makes no member offer (`openTo`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {o x y : ℤ} {a b t v₀ : Time} {k : Bool}
  {N m R : ℕ} {A : ℤ}

/-- What is asked along the pitches of the arm. -/
structure Verge (z : Law s M) (h : History ℤ S) (o : ℤ) (k : Bool) (N : ℕ) (a t : Time) : Prop where
  pass : passed M h
  legal : Regular M.L.vacancy M.B h
  ratio : 2*M.P.upper ≤ 3*M.P.lower
  clear : ∀ m ≤ N+1, ∀ q, a ≤ q → q ≤ t → guard M h (pitchAt M o k m) q true
  new : ∀ m, 1 ≤ m → m ≤ N → ∀ q, a < q → q ≤ t → Ten.birth M.L h (pitchAt M o k m) q → (z.at' h (pitchAt M o k m) q).kind = .latent
  far : ∀ m, 1 ≤ m → m ≤ N → ∀ q, a ≤ q → q ≤ t → (z.at' h (pitchAt M o k m) q).kind = .latent ∨
    ((z.at' h (pitchAt M o k m) q).kind = .growth k ∧ (z.at' h (pitchAt M o k m) q).core.val.age.val ≤ stopAt s) →
      openTo z h (pitchAt M o k m) k q

/-- Pitch m showed no growth wish on [a,t]. -/
def voiceless (z : Law s M) (h : History ℤ S) (o : ℤ) (k : Bool) (a : Time) (m : ℕ) (t : Time) : Prop :=
  ∀ q, a ≤ q → q ≤ t → seenLetter M.L (h (pitchAt M o k m) q) →
    (Control.actor (z.cell (h (pitchAt M o k m) q))).wish k ≠ .growth k

/-- `Land'.heir` over a `Verge`. -/
theorem Verge.heir (f : Verge z h o k N a t) (G : Ground' z h o k A N R a t) (m1 : m+1 ≤ N) (mR : m+1 < R) (ab : a ≤ b)
    (L : Leads' z h o k A a m b t) {d v : Time} (bd : b < d) (Ld : Landed z h (pitchAt M o k (m+1)) k a d t)
    (ad : ∀ τ, d ≤ τ → τ ≤ t → (z.at' h (pitchAt M o k (m+1)) τ).core.val.addr.val = A+((m+1:ℕ):ℤ)*sign k)
    (dv : d < v) (sv : switch h (pitchAt M o k (m+1)) v)
    (const : ∀ τ, d ≤ τ → τ < v → h (pitchAt M o k (m+1)) τ = h (pitchAt M o k (m+1)) d) (vt : v ≤ t) :
    Leads' z h o k A a (m+1) v t := by
  have e := pitch_giver (M := M) (o := o) (k := k) m
  have sp := G.span.2 (m+1) (by omega) mR.le
  have sp2 := G.span.2 (m+2) (by omega) (by omega)
  have dt := dv.le.trans vt
  have ad0 := ad d le_rfl dt
  have tip : ¬endCell k (z.at' h (pitchAt M o k (m+1)) d).core.val.toHead := by
    unfold endCell index
    rw [ad0]; exact sp.2.2.1 mR
  have base : ¬endCell (!k) (z.at' h (pitchAt M o k (m+1)) d).core.val.toHead ∨
      (z.at' h (pitchAt M o k (m+1)) d).core.val.addr.val = endAddr s k + sign k := by
    rcases sp.2.2.2 with n|n
    · left; unfold endCell index; rw [ad0]; exact n
    · right; rw [ad0]; exact n
  obtain ⟨rd,ws⟩ := Ld.sends tip base dv sv
  have kd : ∀ q, d ≤ q → q ≤ t → (z.at' h (pitchAt M o k (m+1)) q).kind = .growth k :=
    fun q l u => (Ld.tie.link Ld.knot l u).2.1
  have ea : A+((m+1:ℕ):ℤ)*sign k + sign k = A+((m+2:ℕ):ℤ)*sign k := by push_cast; ring
  refine ⟨⟨rd,fun q l u => ws q (dv.le.trans l) u,fun q l u pr => ?_⟩,fun q l u e => ?_,⟨false,fun q l u e => ?_⟩,
    fun q l u => ad q (dv.le.trans l) u,fun q l u pr e => ?_,fun j jm q l u => ?_⟩
  · have e2 := pitch_giver (M := M) (o := o) (k := k) (m+1)
    have dq := dv.le.trans l
    refine z.fits_of f.legal (f.clear (m+1+1) (by omega) q ((ab.trans bd.le).trans dq) u) pr (by rw [e2]; exact kd q dq u) ?_ ?_
    · rw [e2,ad q dq u,ea]; exact sp2.1
    · rw [e2,ad q dq u,ea]; exact sp2.2.1
  · exact Kind.noConfusion ((kd q (dv.le.trans l) u).symm.trans e)
  · exact Kind.noConfusion ((kd q (dv.le.trans l) u).symm.trans e)
  · by_cases c : q < d
    · exact G.quiet (m+1) (by omega) m1 q l (u.le.trans vt) ((z.live_iff _).mpr pr) (Ld.before q l c) e
    · rw [const q (not_lt.mp c) u] at e
      exact Ld.wish (actor_growth e)
  · have dq := dv.le.trans l
    by_cases jm' : j < m
    · exact L.chain j jm' q (bd.le.trans dq) u
    · have je : j = m := by omega
      subst je
      have lk := Ld.tie.link Ld.knot dq u
      rw [e] at lk
      exact lk

/-- No growth cell comes to the pitch after a mute one. -/
theorem Verge.barren (f : Verge z h o k N a t) (G : Ground' z h o k A N R a t) (m1 : m+1 ≤ N) (no : voiceless z h o k a m t) :
    ∀ q, a ≤ q → q ≤ t → (z.at' h (pitchAt M o k (m+1)) q).kind ≠ .growth k := by
  intro q₁ aq q₁t g
  have e := pitch_giver (M := M) (o := o) (k := k) m
  obtain ⟨d,u,au,ud,lt,dq,sw,gd,before,onu,made⟩ := z.converted f.pass f.legal
    (fun τ l g => f.clear (m+1) (by omega) τ l (g.trans q₁t))
    (fun τ l g => f.new (m+1) (by omega) m1 τ l (g.trans q₁t)) (G.bare (m+1) (by omega) m1) aq g
  have ut := ud.le.trans (dq.trans q₁t)
  have o' := z.writes (h := h) (x := pitchAt M o k (m+1)) (b := u) onu made
  obtain ⟨lat,due,adj⟩ := o'.grown (before u au.le ud) gd
  obtain ⟨see,sees⟩ := z.adjacent_side h (pitchAt M o k (m+1)) u (!k) adj
  have sees' : (z.look h (pitchAt M o k (m+1)) u).side (!k) = z.cell (h (giver M (pitchAt M o k (m+1)) k) u) := sees
  have w := due.1.2.2.2.1
  rw [Bool.not_not] at w
  have w' : (Control.actor ((z.look h (pitchAt M o k (m+1)) u).side (!k))).wish k = .growth k := w
  rw [sees',e] at w'
  exact no u au.le ut (by have := see; change seenLetter M.L (h (giver M (pitchAt M o k (m+1)) k) u) at this; rwa [e] at this) w'

/-- **Each pitch short of the last one is mute, or it leads.** -/
theorem Verge.healthy (f : Verge z h o k N a t) (G : Ground' z h o k A N R a t) (av : a ≤ v₀) (vt : v₀ ≤ t) (root : Leads' z h o k A a 0 v₀ t) :
    ∀ m ≤ N, m < R → voiceless z h o k a m t ∨ ∃ b, v₀ ≤ b ∧ b ≤ t ∧ Leads' z h o k A a m b t := by
  intro m
  induction m with
  | zero => intro _ _; exact .inr ⟨v₀,le_rfl,vt,root⟩
  | succ m ih =>
    intro m1 mR
    have e := pitch_giver (M := M) (o := o) (k := k) m
    have rest : (∀ q, a ≤ q → q ≤ t → (z.at' h (pitchAt M o k (m+1)) q).kind ≠ .growth k) → voiceless z h o k a (m+1) t :=
      fun no q l u see => G.quiet (m+1) (by omega) m1 q l u ((z.live_iff _).mpr see) (no q l u)
    rcases ih (by omega) (by omega) with no|⟨b,vb,bt,L⟩
    · exact .inl (rest (f.barren G m1 no))
    by_cases some : ∀ q, a ≤ q → q ≤ t → (z.at' h (pitchAt M o k (m+1)) q).kind ≠ .growth k
    · exact .inl (rest some)
    push Not at some
    obtain ⟨q₁,aq,q₁t,g⟩ := some
    have ab := av.trans vb
    obtain ⟨d,bd,dq,Ld⟩ := z.landed (x := pitchAt M o k (m+1)) (b := b) (t := t) f.pass f.legal f.ratio ab
      (fun τ l g => f.clear (m+1) (by omega) τ l g) (by rw [e]; exact fun τ l g => f.clear m (by omega) τ l g)
      (fun τ l g => f.new (m+1) (by omega) m1 τ l g) (G.bare (m+1) (by omega) m1)
      (by rw [e]; exact fun τ l _ c => L.early τ l c) (by rw [e]; exact fun τ l g => L.ready τ l g)
      (fun τ l g on => L.fits τ l g on) (by rw [e]; exact L.still) (by rw [e]; exact L.body)
      (by rw [e]; intro τ l g; rw [L.addr τ l g]; exact G.span.out m)
      (fun τ l g => f.far (m+1) (by omega) m1 τ (ab.trans l) g) aq q₁t g
    have dt := dq.trans q₁t
    have ad : ∀ τ, d ≤ τ → τ ≤ t → (z.at' h (pitchAt M o k (m+1)) τ).core.val.addr.val = A+((m+1:ℕ):ℤ)*sign k := fun τ l g => by
      rw [Ld.addr l g,e,L.addr d bd.le dt]
      push_cast; ring
    by_cases sw : ∃ v, d < v ∧ v ≤ t ∧ switch h (pitchAt M o k (m+1)) v
    · obtain ⟨v',dv',vt',sv'⟩ := sw
      obtain ⟨v,dv,vv',sv,const⟩ := after f.legal.right f.legal.finite dv' sv'
      exact .inr ⟨v,(vb.trans bd.le).trans dv.le,vv'.trans vt',f.heir G m1 mR ab L bd Ld ad dv sv const (vv'.trans vt')⟩
    · push Not at sw
      refine .inl fun q l u see w => ?_
      by_cases c : q < d
      · exact G.quiet (m+1) (by omega) m1 q l u ((z.live_iff _).mpr see) (Ld.before q l c) w
      · have same : h (pitchAt M o k (m+1)) q = h (pitchAt M o k (m+1)) d := by
          by_contra ne
          obtain ⟨v,dv,vq,sv⟩ := change_between f.legal.right (not_lt.mp c) ne
          exact sw v dv (vq.trans u) sv
        rw [same] at w
        exact Ld.wish (actor_growth w)

end
end Gacs.Paper.SteadyBirth
