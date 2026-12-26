module

public import Gacs.Paper.S17.Trace

/-! Lemma 17.2(1) → §20.2. Trace one Watch-depth update
to the actual supporting sibling, with the horizontal
cleanliness and both possible vertical links of 15.1. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell path horizontal)
open Gap15 (viewed producedAt near)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {u t : Time}
    {j : Bool} {n : ℕ}

/-- A sibling recorded on an actual read gives a horizontal
link in the needed direction. Its test covers the preceding
upper period even if this was a held read. -/
theorem from_peer (g : guard A.M A.h x t true) (l : u ≤ t) (c : t < u+2*A.M.P.upper)
    (q : siblings (atCell A ⟨x,u⟩) (atCell A ⟨near A x j,u⟩) j) :
    horizontal A ⟨near A x j,u⟩ ⟨x,u⟩ := by
  have d : ∀ i, x-A.M.B-A.M.B ≤ i → i < x+2*A.M.B →
      ∀ v : Time, u < v+A.M.P.upper → v ≤ u → A.h i v ∉ A.M.L.bad := by
    intro i f h v m b y
    apply g u l c.le v ⟨m.trans_le (by rw [two_mul,←add_assoc]; exact le_self_add),
      b.trans le_self_add⟩
    exact ⟨i,Ten.in_I.mpr (by simp; omega),y⟩
  cases j
  · left
    refine ⟨rfl,by simp [Gap15.near,Ten.shift],Or.inl (swap _ _ _ q),?_⟩
    intro i r
    simp [Gap15.near,Ten.shift] at r
    exact d i (by omega) (by omega)
  right
  refine ⟨rfl,rfl,Or.inl q,?_⟩
  intro i r
  simp at r
  exact d i (by omega) (by omega)

/-- The §17 scan only reads Watch registers from surviving live outputs. -/
def liveWatch (A : Scene s S D) :=
  ∀ (w : Config ℤ S) x z, Ten.produced A.M.L A.M.Tr (Ten.neighborhood A.M.L A.M.B w x) z →
    (A.F z).kind.live → ∀ j, Fourteen.Lent (view A.M.L A.F A.M.B w x) j ((A.F z).depth j) ∧
      (A.F z).dying.side j = (observeDeath (view A.M.L A.F A.M.B w x)).side j

def depthAt (A : Scene s S D) (x : ℤ) (t : Time) (j : Bool) :=
  ((A.F (A.h x t)).depth j).val

/-- Watch-depth at a surviving output demanded a genuine
interior sibling on the earlier read. Its stored depth in
the same direction is at least one less than the requested
threshold. Both links point forward to the output. -/
theorem depth_step (q : Ground A) (w : liveWatch A) (c : viewed A x t)
    (m : (atCell A ⟨x,t⟩).kind.live) (e : A.M.P.upper ≤ t)
    (l : n+1 < depthAt A x t j) :
    ∃ u, u < t ∧ t < u+2*A.M.P.upper ∧
      n < depthAt A (near A x j) u j ∧
      siblings (atCell A ⟨x,u⟩) (atCell A ⟨near A x j,u⟩) j ∧
      ¬endCell j (atCell A ⟨x,u⟩).toHead ∧
      ∃ ps, path A ⟨near A x j,u⟩ ps ⟨x,t⟩ := by
  obtain ⟨u,a,b,y,z⟩ := reads_back q c m e
  have act := (c _ le_rfl (lt_add_of_pos_right _ (A.M.P.pos.trans_le A.M.P.ordered))).2
  have cap := ((A.F (A.h x t)).depth j).property.2
  unfold depthAt at l
  have k := (w (atTime A.h u) x _ y m j).1
  have test := k.high (l.trans_le cap) l
  obtain ⟨⟨⟨adj,sib⟩,ne⟩,d⟩ := test
  change (view A.M.L A.F A.M.B (atTime A.h u) x).adjacent j at adj
  have eq := (location A.M.L A.F adj).2.2
  unfold basis at sib
  dsimp only at sib
  rw [eq] at sib d
  obtain ⟨ps,k₀⟩ := z sib.1
  exact ⟨u,a,b,d,sib,ne,_,.step (Or.inr (Or.inl (from_peer act a.le b sib))) k₀⟩

end
end Gacs.Paper.Seventeen
