module

public import Gacs.Paper.Gap15.ClockSweep

/-! G · §16.4 → §20.2. The inward side of a positive-age extension before the shrink interval is never exempt from Purge. Any support there is a true same-period neighbor closer to the center with an age at most one higher. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ}

def thin (o x : ℤ) (v : Time) (n : ℕ) :=
  resident j.r j.h o ⟨x,v⟩ ∧ (headAt j.r j.h ⟨x,v⟩).kind ≠ .member ∧
    (headAt j.r j.h ⟨x,v⟩).age.val ≤ n

def inward (o x : ℤ) (u v : Time) (n : ℕ) :=
  ∃ t ∈ Set.Icc u v, ∃ y, resident j.r j.h o ⟨y,t⟩ ∧
    radius j.r j.h ⟨y,t⟩+1 = radius j.r j.h ⟨x,v⟩ ∧
    (headAt j.r j.h ⟨y,t⟩).age.val ≤ n+1

theorem thin_parent (now : j.thin o x v n)
    (cap : n ≤ Gap15.stopAt j.s) :
    ∃ b g, (headAt j.r j.h ⟨x,v⟩).kind = Fourteen.ext g (!b) ∧
      ¬protectedNow (headAt j.r j.h ⟨x,v⟩) b := by
  obtain ⟨⟨live,ng,_⟩,outside,young⟩ := now
  have ex : ∃ b g, (headAt j.r j.h ⟨x,v⟩).kind = Fourteen.ext g (!b) := by
    cases k : (headAt j.r j.h ⟨x,v⟩).kind with
    | channel d => exact ⟨!d,false,by simp [Fourteen.ext]⟩
    | growth d => exact ⟨!d,true,by simp [Fourteen.ext]⟩
    | _ => simp [k,Kind.live] at live ng outside
  obtain ⟨b,g,ext⟩ := ex
  refine ⟨b,g,ext,?_⟩
  rintro (m|⟨r,_⟩|⟨_,lt,_⟩|m)
  · exact outside m.1
  · cases b <;> cases g <;> simp [Kind.extension,ext,Fourteen.ext] at r
  · exact lt.not_ge (young.trans cap)
  exact ng m.1

theorem inward_read (f : Gap15.funded j.s) (now : j.thin o x t n)
    (cap : n ≤ Gap15.stopAt j.s) (pos : j.armStart o t)
    (off : ¬purgeAt (neighborsAt j.A x t) (j.A.F (j.A.h x t)).depth) :
    ∃ y, resident j.r j.h o ⟨y,t⟩ ∧
      radius j.r j.h ⟨y,t⟩+1 = radius j.r j.h ⟨x,t⟩ ∧
      (headAt j.r j.h ⟨y,t⟩).age.val ≤ n+1 := by
  obtain ⟨b,g,kind,no⟩ := j.thin_parent now cap
  have touch : supportsAt (neighborsAt j.A x t) b := by
    by_contra h
    exact off ⟨b,⟨now.1.1,h,no⟩,.inr (.inl now.2.1)⟩
  let y := Gap15.near j.A x b
  have kin : siblings (headAt j.r j.h ⟨x,t⟩) (headAt j.r j.h ⟨y,t⟩) b :=
    (Locus.contact touch).1
  have early := now.2.2.trans cap
  have h := f.cover
  have young : (headAt j.r j.h ⟨x,t⟩).age.val < j.s.U-1 := by omega
  have positive : 0 < (headAt j.r j.h ⟨x,t⟩).age.val :=
    pos _ now.1.1 now.1.2.1 now.1.2.2 now.2.1
  have sib := kin.2.2.1.resolve_right (fun c => by
    rcases c.crossing with h|h
    · exact positive.ne' h.2.1
    exact young.ne h.2.2)
  refine ⟨y,⟨kin.2.1,mt sib.2.2.1.mpr now.1.2.1,?_⟩,
    parent_radius kind (j.legal_read x t) sib.2.1,?_⟩
  · change Ten.shift x b j.s.B = _
    rw [sib.2.1,add_mul,← add_assoc,← show x = _ from now.1.2.2]
    cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  have z := now.2.2
  rcases sib.1 with ⟨_,p⟩|⟨_,p⟩ <;> unfold Thirteen.layer at p <;> omega


end Stage

end
end Gacs.Paper.Frontier
