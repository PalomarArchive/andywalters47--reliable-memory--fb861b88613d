module

public import Gacs.Paper.S17.Install

/-! Lemma 14.7 → 17.2. A genuinely fresh second obstacle is
visible after the first upper dwell. It cannot disappear before
an already present creator has had time to see its adjacency. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob Input)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S} {x : ℤ}
    {a b t : Time} {p : Portal s M}

def unused (p : Portal s M) (z : S) :=
  (p.station z).kind = .latent ∧ (p.station z).death.dying = false

/-- The fresh unmarked target launches a germ. Under
continuous service every subsequent call on that germ spends
one of the 264 Die units before changing its kind. -/
theorem remains (u : Input (Repair s)) (j : Bool) (z : Station)
    (q : offer u j) (m : z.kind = u.center.kind)
    (k : z.kind = .germ) (l : 1 < left z.death) :
    (actualReply u j z).kind = .germ ∧
      left z.death = left (actualReply u j z).death+1 := by
  have g : u.center.kind = .germ := m.symm.trans k
  have i := clear_weaker u j z.passive q (by simp [g,Kind.live]) (by simp [g])
  cases w : Fourteen.next z.death with
  | none => exact (l.ne ((last _ (by decide : 0 < p₁)).1.mp w).symm).elim
  | some z₀ => simpa [actualReply,k,respond,i,w,g] using drops z.death (by decide) w

/-- The printed ratio, from the ratio of the deployed periods. -/
theorem coarse (k : 402*M.P.upper ≤ 403*M.P.lower) : 2*M.P.upper ≤ 3*M.P.lower := by
  simp only [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_ofNat] at k ⊢
  have := M.P.lower.coe_nonneg
  linarith

structure Fresh (p : Portal s M) (h : History ℤ S) (x : ℤ) (a t : Time) : Prop where
  pass : passed M h
  r : rightConstant h
  f : finiteSwitches h
  d : ∀ v, a ≤ v → v ≤ t → guard M h x v true
  g : pursuing p h x a t
  ratio : 402*M.P.upper ≤ 403*M.P.lower
  onset : switch h x a
  new : unused p (h x a)

variable (w : Fresh p h x a t)
include w

/-- Every occupied switch after the birth in a four-period
window has a germ output. No earlier death or further birth
in that window has been presupposed. -/
theorem stays_germ (v : Time) (l : a < v) (k : v ≤ t) (d : v ≤ a+4*M.P.upper)
    (e : switch h x v) : (p.station (h x v)).kind = .germ := by
  let G := fun b => (p.station (h x b)).kind = .germ ∧
    a+264*M.P.lower ≤ b+(left (p.station (h x b)).death:Time)*M.P.lower
  let A := {b | a < b ∧ b ≤ v ∧ switch h x b ∧ ¬G b}
  have F : A.Finite := (w.f x v).subset fun _ m => ⟨m.2.1,m.2.2.1⟩
  suffices G v from this.1
  by_contra m
  have Z : F.toFinset.Nonempty := ⟨v,F.mem_toFinset.mpr ⟨l,le_rfl,e,m⟩⟩
  let b := F.toFinset.min' Z
  have y₀ : b ∈ A := F.mem_toFinset.mp (Finset.min'_mem _ _)
  obtain ⟨ab,bv,sw,ng⟩ := y₀
  obtain ⟨c,g,cb,cn⟩ := prior w.f (zero_le.trans_lt ab) sw
  have ac := cn _ ab w.onset
  have old : c = a ∨ G c := by
    rcases ac.eq_or_lt with f|f
    · exact Or.inl f.symm
    right
    by_contra s₀
    exact cb.1.not_ge (Finset.min'_le _ _ (F.mem_toFinset.mpr
      ⟨f,cb.1.le.trans bv,g,s₀⟩))
  have y : (p.station (h x c)).kind ≠ .vac ∧ (p.station (h x c)).kind ≠ .member := by
    rcases old with rfl|h₀
    · simp [w.new.1]
    simp [h₀.1]
  have now := (p.visible _).mpr y.1
  have q := w.d b ab.le (bv.trans k)
  have lo := lower w.pass g cb now (own_guard _ q)
  obtain ⟨u,cu,cv,_,eq,h₁⟩ := observation w.pass w.r w.f g cb now q
  have ub := (lt_add_of_pos_right _ (by have := M.P.pos; positivity :
    0 < M.P.lower/4)).trans_le cv
  obtain ⟨j,o,z⟩ := w.g u (ac.trans cu.le) (ub.le.trans (bv.trans k))
    (by rwa [eq]) (by rw [eq]; exact y.2)
  apply ng
  simp only [G,z _ h₁,eq]
  rcases old with hj|hj
  · subst c
    simpa [actualReply,w.new.1,w.new.2,left,fresh,loaded,p₁,p₀] using
      add_le_add_left ab.le (264*M.P.lower)
  have hl : 1 < left (p.station (h x c)).death := by
    by_contra! n
    have l₀ : (left (p.station (h x c)).death:Time) ≤ 1 := by exact_mod_cast n
    have h₂ := hj.2.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_right l₀ zero_le) c).trans_eq (by rw [one_mul]))
    have h₃ : 4*M.P.upper ≤ 6*M.P.lower := by
      simpa only [← mul_assoc,show (2:Time)*2 = 4 by norm_num,
        show (2:Time)*3 = 6 by norm_num] using
        mul_le_mul_of_nonneg_left (coarse w.ratio) (show (0:Time) ≤ 2 by norm_num)
    have h₄ := le_of_add_le_add_left (h₂.trans (lo.trans (bv.trans
      (d.trans (add_le_add_right h₃ a)))))
    exact (mul_lt_mul_of_pos_right (by norm_num : (6:Time) < 264) M.P.pos).not_ge h₄
  obtain ⟨r,k₀⟩ := remains _ j (p.station (h x c)) o
    (by change _ = (p.repair (h x u)).kind; rw [eq,p.kind]) hj.1 hl
  refine ⟨r,hj.2.trans ?_⟩
  rw [k₀,Nat.cast_succ,add_mul,one_mul,add_comm (_*_),←add_assoc]
  exact add_le_add_left lo _

end
end Gacs.Paper.Seventeen
