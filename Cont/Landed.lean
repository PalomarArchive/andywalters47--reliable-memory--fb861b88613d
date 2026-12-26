module

public import Cont.Weakland

/-! **Every arm cell of a steady root is linked.** The step of the arm (`Flank.reach'`) needs a calm body, so that the next pitch is filled in
time. Here nothing is asked of the body: *if* a growth cell stands at a pitch, then it was installed there by the leading cell behind it and
is linked since then (`Law.landed`). So along the arm each pitch either showed no growth cell and no growth wish up to now, or it leads from its
first own switch on (`Law.healthy`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {o x y : ℤ} {a b t v₀ q₁ : Time} {k : Bool}
  {N m R : ℕ} {A : ℤ}

/-- The outer side of a cell shows no wish which would hold off the arm. -/
def openTo (z : Law s M) (h : History ℤ S) (x : ℤ) (k : Bool) (q : Time) : Prop :=
  ((z.look h x q).side k).2.kind = .vac ∨ mild k ((Control.actor ((z.look h x q).side k)).wish (!k))

/-- **A growth cell beside a leading cell is linked to it since its installation.** -/
theorem Law.landed (z : Law s M) (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (ratio : 2*M.P.upper ≤ 3*M.P.lower) (ab : a ≤ b)
    (gx : ∀ τ, a ≤ τ → τ ≤ t → guard M h x τ true) (gu : ∀ τ, a ≤ τ → τ ≤ t → guard M h (giver M x k) τ true)
    (new : ∀ τ, a < τ → τ ≤ t → Ten.birth M.L h x τ → (z.at' h x τ).kind = .latent)
    (bare : ∀ τ, a ≤ τ → τ ≤ a+M.P.upper → (z.at' h x τ).kind ≠ .growth k)
    (early : ∀ τ, a ≤ τ → τ ≤ t → τ < b → seenLetter M.L (h (giver M x k) τ) →
      (Control.actor (z.cell (h (giver M x k) τ))).wish k ≠ .growth k)
    (sender : ∀ τ, b ≤ τ → τ ≤ t → Ready (z.cell (h (giver M x k) τ)) k)
    (room : ∀ τ, b ≤ τ → τ ≤ t → M.L.present (h x τ) → SteadyBirth.fits (z.look h x τ) k)
    (still : mellow z h (giver M x k) b t)
    (body : ∀ τ, b ≤ τ → τ ≤ t → (z.at' h (giver M x k) τ).kind ≠ .germ)
    (out : ∀ τ, b ≤ τ → τ ≤ t → if k then center s ≤ (z.at' h (giver M x k) τ).core.val.addr.val
      else (z.at' h (giver M x k) τ).core.val.addr.val ≤ center s)
    (far : ∀ τ, b ≤ τ → τ ≤ t → (z.at' h x τ).kind = .latent ∨ ((z.at' h x τ).kind = .growth k ∧ (z.at' h x τ).core.val.age.val ≤ stopAt s) →
      openTo z h x k τ)
    (aq : a ≤ q₁) (q₁t : q₁ ≤ t) (g : (z.at' h x q₁).kind = .growth k) :
    ∃ d, b < d ∧ d ≤ q₁ ∧ Landed z h x k a d t := by
  obtain ⟨d,u,au,ud,lt,dq,sw,gd,before,onu,made⟩ := z.converted pass legal (fun τ l g => gx τ l (g.trans q₁t))
    (fun τ l g => new τ l (g.trans q₁t)) bare aq g
  have dt := dq.trans q₁t
  have ut := ud.le.trans dt
  have nu := before u au.le ud
  have o := z.writes (h := h) (x := x) (b := u) onu made
  obtain ⟨lat,due,adj⟩ := o.grown nu gd
  have lat' : (z.at' h x u).kind = .latent := lat
  obtain ⟨see,sees⟩ := z.adjacent_side h x u (!k) adj
  have sees' : (z.look h x u).side (!k) = z.cell (h (giver M x k) u) := sees
  have w : (Control.actor ((z.look h x u).side (!k))).wish k = .growth k := by
    have e := due.1.2.2.2.1
    rw [Bool.not_not] at e
    exact e
  have bu : b ≤ u := by
    by_contra c
    refine early u au.le ut (not_le.mp c) see ?_
    rw [←sees']; exact w
  have pure := z.look_pure h x u
  have r := sender u bu ut
  have r' : Ready ((z.look h x u).side (!k)) k := by rw [sees']; exact r
  have wl : mild k (z.look h x u).center.2.kind := by
    rw [show (z.look h x u).center.2.kind = .latent from lat]
    unfold mild; cases k <;> decide
  have asked := r'.asks ((z.present _).mp onu) wl (fun _ c => by
    have c' : (z.at' h x u).kind = .growth false := c.1
    exact Kind.noConfusion (lat'.symm.trans c')) (far u bu ut (.inl lat'))
  have only := asked_only pure r' asked
  have seated : Seated (z.look h x u) (!k) := by
    refine ⟨asked,only.1,fun j g due => ?_,only.2,adj,room u bu ut onu⟩
    have q' := due.1
    have live : ((z.look h x u).side j).2.kind.live := by
      by_contra m
      have w := q'.2.2.2.1
      change ((z.look h x u).side j).2.repair.wish (!j) = _ at w
      rw [pure j m] at w
      cases g <;> exact Kind.noConfusion w
    have je : j = !k := by
      by_contra ne
      have E : j = k := by cases j <;> cases k <;> simp_all
      subst E
      have m := asked.2.2.1
      cases j
      · exact unique_arm (front _) live.1 r'.live.1 ⟨q'.2.2.1,m⟩
      · exact unique_arm (front _) r'.live.1 live.1 ⟨m,q'.2.2.1⟩
    refine ⟨je,?_⟩
    subst je
    have w := q'.2.2.2.1
    have w' := asked.2.2.2.1
    rw [w'] at w
    cases g
    · exact absurd (show Kind.growth (!!k) = Kind.channel (!!k) from w) (fun h => Kind.noConfusion h)
    · rfl
  have P : Post z h (giver M x k) k u d := ⟨pass,legal.right,legal.finite,
    fun τ l g => gu τ (au.le.trans l) (g.trans dt),fun τ l g => sender τ (bu.trans l) (g.trans dt),
    still.part bu dt⟩
  have kn := P.knot ratio ud.le lt sw onu made lat seated due sees' (body u bu ut) (out u bu ut)
  have bd := bu.trans_lt ud
  have calm' : ∀ τ, d ≤ τ → τ ≤ t → openTo z h x k τ → ∀ j, ¬Seventeen.offer (read (z.look h x τ)) j := by
    intro τ l g fr j of
    have bτ := bd.le.trans l
    have m : ((z.look h x τ).side j).2.kind = .member := of.1.1
    have wm : (Control.actor ((z.look h x τ).side j)).wish (!j) = .member := of.2.1
    by_cases on : M.L.present (h x τ)
    · by_cases jk : j = k
      · rw [jk] at m wm
        rcases fr with v|v
        · exact Kind.noConfusion (m.symm.trans v)
        · rw [wm] at v
          exact not_mild_member _ v
      · have E : j = !k := by cases j <;> cases k <;> simp_all
        rw [E] at wm
        have r := sender τ bτ g
        have e := (z.sender_at legal (.inl rfl) (gx τ (ab.trans bτ) g) on ((z.live_iff _).mp r.live)).1
        rw [e,Bool.not_not,r.wish] at wm
        exact Kind.noConfusion wm
    · rw [z.blind h x τ j on] at m
      exact Kind.noConfusion (show Kind.vac = .member from m)
  have far' : ∀ τ, d ≤ τ → τ ≤ t → openTo z h x k τ → k = true ∨ (Control.actor ((z.look h x τ).side k)).wish (!k) ≠ .growth (!k) := by
    intro τ l g fr
    by_cases kt : k = true
    · exact .inl kt
    right
    intro e
    rcases fr with v|v
    · have nl : ¬((z.look h x τ).side k).2.kind.live := fun c => c.1 v
      have e' : ((z.look h x τ).side k).2.repair.wish (!k) = .growth (!k) := e
      rw [z.look_pure h x τ k nl] at e'
      exact Kind.noConfusion e'
    · rw [e] at v
      have kf : k = false := by cases k <;> simp_all
      rw [kf] at v
      exact absurd v (by unfold mild; decide)
  have T : Tie z h x (giver M x k) k d t :=
    z.tie (x := x) (k := k) (q := d) (t := t) pass legal (fun τ l g => gx τ ((ab.trans bd.le).trans l) g)
      (fun τ l g => gu τ ((ab.trans bd.le).trans l) g) (fun τ l g => sender τ (bd.le.trans l) g)
      (still.part bd.le le_rfl) (fun τ l g e i => calm' τ l g (far τ (bd.le.trans l) g (.inr ⟨e,i⟩)))
      (fun τ l g e i => far' τ l g (far τ (bd.le.trans l) g (.inr ⟨e,i⟩)))
  refine ⟨d,bd,dq,kn,T,before,fun e => ?_⟩
  have nv : (z.cell (h x d)).2.kind ≠ .vac := fun e' => Kind.noConfusion (gd.symm.trans e')
  have e' : wishStep (z.look h x u) k = .growth k := by rw [←congrFun (o.wish nv) k]; exact e
  rcases grower e' with (c|c)|c <;> exact Kind.noConfusion (lat.symm.trans c)

end
end Gacs.Paper.SteadyBirth
