module

public import Gacs.Paper.Gap15.Ancestry

/-! G → 15.16 and 15.12(4). Induction on actual elapsed quarters, preserving the offending ancestry in the exceptional case. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {G : OpenGap}
    {a b t : Time} {o x : ℤ} {k m : ℕ}

def internal (s : Level) (G : OpenGap) (o : ℤ) :=
  ∀ x, mesh s G x → ∃ i : ℕ, i < s.Q ∧ x = o + i*(s.B:ℤ)

/-- For an aligned point in the originating colony a matching
raw address is necessarily inner. -/
theorem internal.address (g : internal s G o) (l : mesh s G x)
    (h : baseAt A ⟨x,t⟩ = o) : innerAddr s (addrAt A ⟨x,t⟩) := by
  obtain ⟨i,u,j⟩ := g x l
  change x - addrAt A ⟨x,t⟩ * s.B = o at h
  have e : addrAt A ⟨x,t⟩ = (i:ℤ) := by
    apply mul_right_cancel₀ (show (s.B:ℤ) ≠ 0 by exact_mod_cast (limits s).2.1.ne')
    omega
  rw [e]; unfold innerAddr
  omega

namespace Sweep
variable (w : Sweep A G a b)

/-- Every aligned member or germ failing the germ and age test comes
from an actual older arrival through a chain in the cleared
region. No exclusion of such arrivals is assumed. -/
theorem trace (f : Table A) (g : tracked (atCell A ⟨x,t⟩).kind) (early : k ≤ stopAt s)
    (room : stopAt s+m < s.U-1) (d : byTime s a t m)
    (l : insideAfter w x t) (last : t ≤ b) (v : anomalous A o a k ⟨x,t⟩) :
    FromArrival w o k ⟨x,t⟩ := by
  induction m generalizing x t with
  | zero => exact False.elim (w.empty l.1 l.2 d v.1)
  | succ m ih =>
    obtain ⟨u,z,dead,lag,fz,sw,e,upper',hold,act⟩ := w.read_exact l.1 l.2 last v.1
    have ut := (le_self_add.trans lag).trans fz
    have dur := d.spend (lag.trans fz)
    have less : stopAt s+m < s.U-1 := by omega
    have next (y : ℤ) (good : tracked (atCell A ⟨y,u⟩).kind) (inside : insideAfter w y u) (from' : anomalous A o a k ⟨y,u⟩)
        (step : fact A ⟨y,u⟩ ⟨x,t⟩) : FromArrival w o k ⟨x,t⟩ := by
      obtain ⟨p,r,c,s₀⟩ := ih good less dur inside (ut.trans last) from'
      exact ⟨p,r,c,s₀.tail ⟨inside,l,last,from',v,step⟩⟩
    obtain ⟨h₀,h₁,h₂⟩ := same_letter e
    have live : (atCell A ⟨x,z⟩).kind.live := h₀ ▸ v.1
    have child : tracked (atCell A ⟨x,z⟩).kind := by rw [←h₀]; exact g
    by_cases y : (atCell A ⟨x,u⟩).kind.live
    · have q := w.stable_base f l.1 dead.le (ut.trans last) dur less act y live
      have z₀ : anomalous A o a k ⟨x,u⟩ := by
        refine ⟨y,q.trans (h₁.symm.trans v.2.1),fun h => v.2.2 ?_⟩
        have a₀ := h.step dur (by omega) lag f act y live
        exact a₀.same fz (congrArg (fun c : Cell s => c.kind) h₀.symm) h₂.symm
      have prev : tracked (atCell A ⟨x,u⟩).kind := by
        by_cases ge : (atCell A ⟨x,u⟩).kind = .germ
        · exact Or.inl ge
        rcases cases_live y ge with mem|extension'
        · exact Or.inr mem
        have bound := w.outside f l.1 dead.le (ut.trans last) dur y extension'
        rcases f.switch _ _ (Table.vertical act y live) with eq|fin
        · have eq' : (atCell A ⟨x,u⟩).kind = (atCell A ⟨x,z⟩).kind := eq.1
          rw [eq']
          exact child
        exact False.elim ((bound.trans_lt less).ne fin.1)
      exact next x prev ⟨l.1,dead.le⟩ z₀ ⟨z,lag,fz,sw,e,Or.inl ⟨rfl,act,upper',hold⟩⟩
    rcases f.inward act hold y live child with ⟨k₀,j₀⟩|⟨j,data⟩
    · have st := (w.stamp x l.1).1.trans l.2
      refine False.elim (v.2.2 ⟨?_,0,?_,?_⟩)
      · exact (congrArg (fun c : Cell s => c.kind) h₀).trans k₀
      · simpa using st
      · change (ageAt A ⟨x,t⟩).val ≤ k+0
        rw [h₂,j₀]; omega
    have prior := data.previous f w.width ut e v
    have old : tracked (atCell A ⟨near A x j,u⟩).kind := by
      rw [(data.copy f w.width).2.2.1]
      exact child
    by_cases j₀ : insideAfter w (near A x j) u
    · exact next _ old j₀ prior ⟨z,lag,fz,sw,e,Or.inr ⟨j,rfl,data⟩⟩
    exact ⟨⟨near A x j,u⟩,⟨x,t⟩,⟨j₀,l,dead,last,prior,v,z,j,lag,fz,sw,e,upper',rfl,data⟩,
      Relation.ReflTransGen.refl⟩

end Sweep

end
end Gacs.Paper.Gap15
