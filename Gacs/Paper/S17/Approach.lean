module

public import Gacs.Paper.S17.Creation

/-! Lemma 17.2(4–5) → §20. One active front from an arbitrary
held state. A vacancy seen at any point of the initial upper
dwell uses 14.7. Otherwise the last occupied switch pays for
the single undecided old read. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x : ℤ} {a b t : Time} {j : Bool} {z : Issuer s M} {p : Portal s M}

/-- No member at the target. -/
def dry (p : Portal s M) (h : History ℤ S) (x : ℤ) (a t : Time) :=
  ∀ u, a ≤ u → u ≤ t → (p.repair (h x u)).kind ≠ .member

/-- Only a dormant letter can be erased by a paid call. -/
theorem erased_latent (u : Ten.Input (Repair s)) (j : Bool) (z : Station)
    (q : offer u j) (m : z.kind = u.center.kind) (a : z.kind ≠ .vac) (b : z.kind ≠ .member)
    (k : (actualReply u j z).kind = .vac) : u.center.kind = .latent := by
  by_contra n
  have l : z.kind ≠ .latent := fun e => n (m.symm.trans e)
  have y := clear_weaker u j z.passive q (m ▸ (show z.kind.live from ⟨a,l⟩)) (m ▸ b)
  unfold actualReply at k
  rw [ite_eq_right l] at k
  unfold respond at k
  rw [y] at k
  cases w : Fourteen.next z.death <;> simp [w,← m,a] at k

/-- An occupied target which is served from a switch on, for as long as it stays occupied, becomes a member.
Offers are aligned in the sense of the receiver, so a neighbour of the other color does not count. -/
theorem kept_installation (q : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (d : ∀ v, a ≤ v → v ≤ t → guard M h x v true)
    (g : ∀ u, a ≤ u → u ≤ t → (∀ v, a ≤ v → v ≤ u → awaiting p (h x v)) → actionAt p h x u)
    (l : a+398*M.P.upper ≤ t) (e : switch h x a) (i : M.L.present (h x a))
    (k : ∀ u j, a ≤ u → u ≤ t → (∀ v, a ≤ v → v ≤ u → awaiting p (h x v)) →
      (p.repair (h x u)).kind = .latent → offer (localView p h x u) j → (localView p h x u).adjacent j = true) :
    ∃ b, a ≤ b ∧ b ≤ t ∧ (p.repair (h x b)).kind = .member := by
  by_contra! no
  by_cases all : ∀ v, a ≤ v → v ≤ t → M.L.present (h x v)
  · obtain ⟨v,b,o,y⟩ := arrives_from ⟨q,r,f,all,d⟩ (fun u h₀ h₁ _ _ => g u h₀ h₁ fun v h₂ h₃ =>
      ⟨all v h₂ (h₃.trans h₁),no v h₂ (h₃.trans h₁)⟩) e l
    exact no v b o y
  push Not at all
  obtain ⟨v,l₀,l₁,m⟩ := all
  obtain ⟨b,ab,bv,b₀,b₁,b₂⟩ := firstExit r f (P := fun o => M.L.present o) l₀ i m
  have bt := bv.trans l₁
  obtain ⟨c,hc,cb,atc⟩ := prior f (zero_le.trans_lt ab) b₀
  have ac := atc a ab e
  obtain ⟨u,cu,o,_,_,y⟩ := observation q r f hc cb (b₂ _ ac cb.1) (d b ab.le bt)
  have au := ac.trans_lt cu
  have ub := (lt_add_of_pos_right _ (by have := M.P.pos; positivity :
    0 < M.P.lower/4)).trans_le o
  have before : ∀ v, a ≤ v → v ≤ u → awaiting p (h x v) := fun v h₀ h₁ =>
    ⟨b₂ v h₀ (h₁.trans_lt ub),no v h₀ (h₁.trans (ub.le.trans bt))⟩
  obtain ⟨hi,hj⟩ := before u au.le le_rfl
  obtain ⟨j,o,z⟩ := g u au.le (ub.le.trans bt) before
  have h₀ : ¬((p.station (h x b)).kind ≠ .vac ∧ (p.station (h x b)).kind ≠ .member) :=
    fun n => b₁ ((p.visible _).mpr n.1)
  rw [z _ y] at h₀
  have out := exitKind (localView p h x u) j _ o (p.kind _) ((p.visible _).mp hi)
    (by rw [p.kind]; exact hj) h₀
  rcases out with ⟨now,_⟩|⟨gone,far⟩
  · rw [←z _ y,p.kind] at now
    exact no b ab.le bt now
  have lat := erased_latent (localView p h x u) j _ o (p.kind _) ((p.visible _).mp hi)
    (by rw [p.kind]; exact hj) gone
  exact Bool.noConfusion ((k u j au.le (ub.le.trans bt) before lat o).symm.trans far)

structure Approach (z : Issuer s M) (p : Portal s M) (h : History ℤ S) (c : Bool) (x : ℤ)
    (j : Bool) (a t : Time) : Prop where
  pass : passed M h
  legal : Regular M.L.vacancy M.B h
  keep : keeps z
  clear : ∀ q, a ≤ q → q ≤ t → guard M h x q true
  gap : dry p h x a t → ∀ q, a ≤ q → q ≤ a+M.P.upper →
    plain z c h x q (q+1424*M.P.upper) → Aperture z p h c x j q (q+1424*M.P.upper)
  give : dry p h x a t → ∀ u, a ≤ u → u ≤ t → awaiting p (h x u) → fair z c (h x u) → actionAt p h x u
  aligned : dry p h x a t → ∀ u d, a ≤ u → u ≤ t → awaiting p (h x u) → fair z c (h x u) →
    (p.repair (h x u)).kind = .latent → offer (localView p h x u) d → (localView p h x u).adjacent d = true

namespace Approach

variable {c : Bool} (r : Approach z p h c x j a t)
include r

/-- Either a cell of the donor's color persists through the
first upper period and has a switch, or a successful attempt
supplies the needed switch at the date where that color arrives. -/
theorem entrance (n : dry p h x a t) (l : a+1823*M.P.upper ≤ t) :
    ∃ v, a ≤ v ∧ v+398*M.P.upper ≤ t ∧ M.L.present (h x v) ∧ fair z c (h x v) ∧ switch h x v := by
  let b := a+M.P.upper
  have endTime : b+1424*M.P.upper+398*M.P.upper ≤ t := by
    rw [show b+1424*M.P.upper+398*M.P.upper = a+1823*M.P.upper by unfold b; ring]
    exact l
  have budget : ∀ v, v ≤ b+1424*M.P.upper → v+398*M.P.upper ≤ t :=
    fun _ i => (add_le_add_left i _).trans endTime
  by_cases g : ∀ v, a ≤ v → v ≤ b → M.L.present (h x v) ∧ fair z c (h x v)
  · have d := le_self_add.trans (budget b le_self_add)
    have i : up M h x b := fun v y p₀ => (g _ (le_of_add_le_add_right p₀) y).1
    have h₀ : observed M h x b := fun v y p₀ =>
      r.clear _ (le_of_add_le_add_right p₀.le) (y.trans d)
    obtain ⟨v,vb,bv,m⟩ := last_switch r.pass i h₀ le_add_self
    have av := le_of_add_le_add_right bv.le
    exact ⟨v,av,budget v (vb.trans le_self_add),(g _ av vb).1,(g _ av vb).2,m⟩
  push Not at g
  obtain ⟨u,h₀,h₁,e⟩ := g
  obtain ⟨w,q,i,f⟩ := creation (r.gap n u h₀ h₁) le_rfl
  obtain ⟨v,uv,vw,o,y,_⟩ := firstExit r.legal.right r.legal.finite
    (P := fun o => ¬(M.L.present o ∧ fair z c o)) q (fun k => e k.1 k.2) (not_not.mpr f)
  obtain ⟨y₀,y₁⟩ := not_not.mp y
  exact ⟨v,h₀.trans uv.le,budget v (vw.trans (i.trans (add_le_add_left h₁ _))),y₀,y₁,o⟩

/-- A donor eligible on the actual service reads wins an
occupied aligned target by 1823 upper periods, allowing two
obstructions, their replacements, and a full final
Die and passive interval. -/
theorem wins (l : a+1823*M.P.upper ≤ t) :
    ∃ v, a ≤ v ∧ v ≤ t ∧ (p.repair (h x v)).kind = .member := by
  by_contra! n
  obtain ⟨v,av,e,g,o,k⟩ := r.entrance n l
  have hold : ∀ u, v ≤ u → u ≤ t → (∀ i, v ≤ i → i ≤ u → awaiting p (h x i)) → fair z c (h x u) :=
    fun u i f y => fair_run r.keep ⟨r.pass,r.legal.right,r.legal.finite,fun b y₀ y₁ => (y b y₀ y₁).1,
      fun b y₀ y₁ => r.clear b (av.trans y₀) (y₁.trans f)⟩ i o
  obtain ⟨b,vb,bt,m⟩ := kept_installation r.pass r.legal.right r.legal.finite
    (fun _ l₀ => r.clear _ (av.trans l₀))
    (fun u l₀ f y => r.give n u (av.trans l₀) f (y u l₀ le_rfl) (hold u l₀ f y)) e k g
    (fun u d l₀ f y lat => r.aligned n u d (av.trans l₀) f (y u l₀ le_rfl) (hold u l₀ f y) lat)
  exact n b (av.trans vb) bt m

/-- If the old recipient was a nonmember, its first recovery
is a genuine switch. Occupancy of the predecessor is deferred
to the 10.16(d) birth check. -/
theorem first_member (l : a+1823*M.P.upper ≤ t)
    (e : (p.repair (h x a)).kind ≠ .member) :
    ∃ b, a < b ∧ b ≤ t ∧ switch h x b ∧ (p.repair (h x b)).kind = .member ∧
      ∀ u, a ≤ u → u < b → (p.repair (h x u)).kind ≠ .member := by
  obtain ⟨v,k,m,n⟩ := r.wins l
  obtain ⟨b,q,y,d,g,o⟩ := firstExit r.legal.right r.legal.finite
    (P := fun z => (p.repair z).kind ≠ .member) k e (not_not.mpr n)
  exact ⟨b,q,y.trans m,d,not_not.mp g,o⟩
end Approach

end
end Gacs.Paper.Seventeen
