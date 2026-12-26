module

public import Gacs.Paper.S14.Arm

/-! Correct destination and sibling properties
for an offer emitted by the boundary-adjusted guard.
Age-based caller and actual update are checked here
for a common local observation. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

variable {s : Level} (u : Input (Actor s)) (j g : Bool)

/-- The farthest possible growth cell on either
side really is an endcell. -/
theorem last_growth (x : Head s) (a : x.addr.val =
    (if j then 2*(s.Q:ℤ)-1 else -(s.Q:ℤ))) : endCell j x := by
  have q := (stages s).1
  unfold endCell index
  rw [a]; cases j
  · simp [endAddr]
  · simp only [ite_true,endAddr]
    rw [show 2*(s.Q:ℤ)-1 = (s.Q:ℤ)-1+s.Q by omega,Int.add_emod,Int.emod_self,add_zero,
      Int.emod_emod,Int.emod_eq_of_lt (by omega) (by omega)]

/-- The offer stays on the indicated outer arm
and inside the p.115 bounds, including the shorter
channel interval. -/
theorem offered_addr (v : valid u.center.toCell)
    (o : offer u j g = some (ext g j)) :
    let m := u.center.addr.val+sign j
    usual s m ∧ arm s j m ∧ (g = false → -(s.Q:ℤ)+1 ≤ m ∧ m ≤ 2*s.Q-2) := by
  obtain ⟨_,w,t⟩ := ((offer_spec _ _ _).mp o).2
  have q := (stages s).1
  rcases w with ⟨k,l,_⟩|⟨b,_⟩
  · have h := v.1
    have b : u.center.addr.val ≠ (if j then 2*(s.Q:ℤ)-1 else -(s.Q:ℤ)) :=
      fun z => l (last_growth j _ z)
    rcases k with k|k <;> cases j <;> cases g <;>
      simp only [Twelve.legal,k,usual,arm,channelLimit,sign,Bool.false_eq_true,ite_false,ite_true,
        Bool.true_eq_false,false_implies,true_implies,and_true] at h t b ⊢ <;> omega
  · cases j <;>
      simp only [endAddr,sign,usual,arm,Bool.false_eq_true,ite_false,ite_true] at b ⊢ <;> omega

/-- The actual adjacent child address exists without
a clipping or wrap-around convention. -/
theorem next_addr (v : valid u.center.toCell)
    (o : offer u j g = some (ext g j)) :
    ∃ i : Address s, i.val = u.center.addr.val+sign j ∧
      (∀ x : Head s, x.addr = i → x.kind = ext g j → Twelve.legal x) := by
  obtain ⟨⟨l,r⟩,m,n⟩ := offered_addr u j g v o
  let i : Address s := ⟨u.center.addr.val+sign j,by rw [Set.mem_Ico]; omega⟩
  refine ⟨i,rfl,fun x k b => ?_⟩
  cases g
  · change x.kind = .channel j at b
    simp only [Twelve.legal,k,b]
    exact ⟨⟨l,r⟩,m,n rfl⟩
  · change x.kind = .growth j at b
    simp only [Twelve.legal,k,b]
    exact ⟨⟨l,r⟩,m⟩

/-- A simultaneous active offer implies the
membership and growth permissions needed to make the
new child a sibling. -/
theorem offered_compatible (o : offer u j g = some (ext g j)) :
    compatible u.center.toCell (!j) (ext g j) := by
  obtain ⟨a,w⟩ := (offer_spec _ _ _).mp o
  have l : u.center.kind.live := by
    have b : paired (basis u) (!j) := w.1.elim And.left And.right
    exact b.2.1
  have k : u.center.kind ≠ .germ := by
    rcases w.2.1 with ⟨h,_⟩|⟨_,h⟩
    · rcases h with h|h <;> simp [h]
    · simp [h]
  have compat : along (ext g j) → along u.center.kind → ext g j = u.center.kind := by
    intro _ side
    rcases w.2.1 with ⟨_,_,eq⟩|⟨_,m⟩
    · exact eq.symm
    exact (member_off_arm (m ▸ side)).elim
  refine ⟨?_,l,?_,?_,?_,compat⟩
  · cases g <;> simp [ext,Kind.live]
  · cases g <;> simp [ext,k]
  · cases g <;> simp [ext]
  cases g
  · simp [ext]
  · have gr := a.1
    simp [taking] at gr
    simp [ext,gr.2]

end
end Gacs.Paper.Fourteen
