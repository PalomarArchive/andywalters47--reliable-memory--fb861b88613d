module

public import Gacs.Paper.Gap15.LastMember

/-! G, §§15.12 and 15.16. Identify the actual 14.22 reset that must pay for any unexpected outward movement. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {x o : ℤ} {u v : Event} {a z : Time} {k : ℕ}

def loadAt (p : Fields A) (v : Event) := (p.repair (A.h v.x v.t)).healing.val
def anchor (p : Fields A) (v : Event) := v.x - (loadAt p v:ℤ)*s.B

/-- A discharge is a real live-member write on this chain.
Every test concerns the same input and actual output. -/
structure Release (p : Fields A) (u : Event) (z : Time) : Prop where
  kind : (atCell A u).kind = .member
  live : (atCell A ⟨u.x,z⟩).kind = .member
  lag : u.t+s.low/4 ≤ z
  sw : switch A.h u.x z
  act : producedAt A u.x u.t z
  latest : z < u.t+A.M.P.upper
  held : holdsUntil A u.x u.t z
  cost : 0 < loadAt p u
  paired : ¬anyExposed (p.input (Fields.nearby (A := A) u.x u.t))
  level : ¬Fourteen.higher (p.input (Fields.nearby (A := A) u.x u.t))
  empty : loadAt p ⟨u.x,z⟩ = 0

/-- The anchor is the farthest origin that pays for the
observed position. In either direction, a 14.20 call can
only preserve that coordinate or move it left. -/
theorem lateral (d : Protocol p) (w : A.M.B = s.B) {t : Time} {j : Bool}
    (y : u.x = near A v.x j) (out : A.h v.x v.t = A.h v.x t)
    (e : Ingress A v.x u.t t j) (m : (atCell A v).kind = .member) :
    anchor p v ≤ anchor p u := by
  have k : (atCell A ⟨v.x,t⟩).kind = .member := by
    change (A.F (A.h v.x t)).kind = .member
    rw [←out]; exact m
  have h := (e.issued k d.heal).2.2.2.2
  rw [←y,←out] at h
  have z : loadAt p v = loadAt p u+1 := h
  have l : v.x ≤ u.x + s.B := by
    unfold near at y
    rw [w] at y
    cases j <;> simp [Ten.shift] at y <;> omega
  unfold anchor
  rw [z,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  omega

/-- If the anchor increases across one older link, all
lateral explanations fail. The vertical rule must have
spent positive stored load by the last branch of 14.22. -/
theorem older.release (d : Protocol p) (w : A.M.B = s.B) (ctl : p.controls)
    (e : older A o a k u v) (m : (atCell A u).kind = .member)
    (inc : anchor p u < anchor p v) :
    ∃ t ≤ v.t, u.x = v.x ∧ Release p u t := by
  have m' := older.member d.table w (Relation.ReflTransGen.single e) m
  obtain ⟨_,_,t,l,q,sw,out,f⟩ := e
  rcases f with ⟨site,r,lag,held⟩|⟨j,site,g⟩
  · have y : (atCell A ⟨u.x,t⟩).kind = .member := by
      change (A.F (A.h u.x t)).kind = .member
      rw [site,←out]; exact m'
    rw [←site] at sw r out held
    have k₀ : (p.repair (A.h u.x u.t)).kind.live := by
      rw [p.actor]; exact (show (atCell A u).kind.live by rw [m]; trivial)
    have k₁ : (p.repair (A.h u.x t)).kind.live := by
      rw [p.actor]; exact (show (atCell A ⟨u.x,t⟩).kind.live by rw [y]; trivial)
    let i := p.input (Fields.nearby (A := A) u.x u.t)
    have changeVal : loadAt p ⟨u.x,t⟩ < loadAt p u := by
      unfold anchor at inc
      rw [← site] at inc
      have eq : loadAt p v = loadAt p ⟨u.x,t⟩ := by
        change (p.repair (A.h v.x v.t)).healing.val = _
        rw [←site,out]; rfl
      rw [eq] at inc
      exact_mod_cast (mul_lt_mul_iff_of_pos_right (show (0:ℤ) < s.B by
        exact_mod_cast (limits s).2.1)).mp (sub_lt_sub_iff_left _ |>.mp inc)
    have eq : (repairControl i (p.delay (A.h u.x u.t))).1.val = loadAt p ⟨u.x,t⟩ :=
      congrArg (fun z => z.1.val) (ctl _ _ r k₀ k₁)
    have exposed' : ¬anyExposed i := by
      intro h
      rw [(slow_mark _ _ h).1] at eq
      exact changeVal.ne eq.symm
    have tall : ¬Fourteen.higher i := by
      intro h
      rw [load_mark _ _ (.inr h)] at eq
      exact changeVal.ne eq.symm
    rw [clear_mark _ _ exposed' tall] at eq
    exact ⟨t,q,site,m,y,l,sw,r,lag,held,Nat.zero_lt_of_lt changeVal,exposed',tall,eq.symm⟩
  exact False.elim (inc.not_ge (lateral d w site out g m'))

end
end Gacs.Paper.Gap15
