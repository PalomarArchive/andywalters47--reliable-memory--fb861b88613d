module

public import Gacs.Paper.S17.CutPeer

/-! G →16.1. Recover the actual first exposed member in the direction of the disputed coordinate, even through live member-cut pairs. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

/-- A nonterminal member facing its own body has the
corresponding unwrapped origin and interior address. -/
theorem Approach.address (r : Approach A o x y t j i)
    (real : (atCell A ⟨x,t⟩).kind = .member)
    (law : Twelve.legal (atCell A ⟨x,t⟩).toHead) :
    belonging A o x t ∧ innerAddr s (addrAt A ⟨x,t⟩) := by
  have l := (placed x _ law).1 real
  exact ⟨⟨l.symm.trans r.base,real⟩,(inner_iff _ _).mp l⟩

/-- Inspect each intervening bond until the first broken one.
Ordinary membership and predecessor stock are the only possible
ways to continue. The latter is excluded by an earlier absence. -/
theorem Approach.first_open (k : Approach A o x y t j i)
    (w : A.M.B = s.B)
    (mem : (atCell A ⟨x,t⟩).kind = .member)
    (leg : ∀ z, |z-y| ≤ (i:ℤ)*s.B → (atCell A ⟨z,t⟩).kind.live →
      Twelve.legal (atCell A ⟨z,t⟩).toHead)
    (empty : ∀ z n, n ≤ i → Approach A o z y t j n →
      ¬Mature (atCell A ⟨z,t⟩) (15000000*s.Q)) :
    belonging A o y t ∨ ∃ z n, 0 < n ∧ n ≤ i ∧
      JoinedRun A o y z t j n x i ∧ Approach A o z y t j n ∧
      belonging A o z t ∧ innerAddr s (addrAt A ⟨z,t⟩) ∧ o ≤ z ∧
      ¬endCell j (atCell A ⟨z,t⟩).toHead ∧ ¬Gap15.joined A (faceSite A z j) t := by
  induction i generalizing x with
  | zero =>
    have l := leg _ k.dist.le (by rw [mem]; trivial)
    have eq : y = x := by simpa using k.reach
    exact Or.inl (eq.symm ▸ (k.address mem l).1)
  | succ i ih =>
    have l := leg _ k.dist.le (by rw [mem]; trivial)
    obtain ⟨here,inside⟩ := k.address mem l
    by_cases joint : Gap15.joined A (faceSite A x j) t
    · have link := joined_iff.mp joint
      have next := k.next w ((same_colony link).mpr k.internal)
      have short : (i:ℤ)*s.B ≤ ((i+1:ℕ):ℤ)*s.B := by gcongr; omega
      have good := leg _ (next.dist.le.trans short) link.2.1
      have follows := (crossing_peer mem l good k.internal link).resolve_right
        (empty _ _ (Nat.le_succ _) next)
      have go := ih next follows (fun z g => leg z (g.trans short))
        (fun z n q => empty z n (q.trans (Nat.le_succ _)))
      exact go.imp_right fun ⟨z,n,pos,low,p,d⟩ =>
        ⟨z,n,pos,low.trans (Nat.le_succ _),.move k here link p,d⟩
    have base : o ≤ x := by
      rw [←here.1]
      exact sub_le_self _ (mul_nonneg inside.1 (by simp))
    exact .inr ⟨x,_,Nat.succ_pos _,le_rfl,.last,k,here,inside,base,k.internal,joint⟩

end
end Gacs.Paper.Seventeen.Locus
