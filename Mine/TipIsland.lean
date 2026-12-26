module

public import Mine.Island

/-! The island lemmas again, now allowing the far side of the run to be the true end of the row. An end cell
never counts its outward neighbour toward depth, so a block of at most 21 pitches at a true end is as
short-lived as an island in the middle, whatever clock it carries. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a c u t : Time} {j : Bool} {n : ℕ}

/-- A broken link or a true end n pitches behind x bounds the depth stored at x by n+1. -/
theorem thin_of_stop (q : Ground A) (w : liveWatch A) (n : ℕ)
    (tests : ∀ m ≤ n, ∀ u, a+A.M.P.upper ≤ u → u ≤ t → viewed A (stepTo A x j m) u)
    (cut : ∀ u, a ≤ u → u ≤ t →
      siblings (atCell A ⟨stepTo A x j n,u⟩) (atCell A ⟨Gap15.near A (stepTo A x j n) j,u⟩) j →
        endCell j (atCell A ⟨stepTo A x j n,u⟩).toHead)
    (live : (atCell A ⟨x,t⟩).kind.live) (time : a+((n+1:ℕ):Time)*(2*A.M.P.upper) ≤ t) :
    depthAt A x t j ≤ n+1 := by
  induction n generalizing x t with
  | zero =>
    by_contra! deep
    have l : a+A.M.P.upper ≤ t := by
      refine le_trans ?_ time
      rw [two_mul]
      simp only [Nat.cast_one,Nat.zero_add,one_mul,←add_assoc]
      exact le_self_add
    obtain ⟨u,ut,near₀,_,sib,far,_⟩ := depth_step q w (tests 0 le_rfl t l le_rfl) live
      (le_add_self.trans l) deep
    refine far (cut u (le_of_add_le_add_right (time.trans ?_)) ut.le sib)
    simpa using near₀.le
  | succ n ih =>
    by_contra! deep
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at time
    have l : a+A.M.P.upper ≤ t := by
      refine le_trans ?_ time
      rw [two_mul,←add_assoc]
      exact (add_le_add_left le_self_add _).trans le_self_add
    obtain ⟨u,ut,near₀,more,sib,_⟩ := depth_step q w (tests 0 (Nat.zero_le _) t l le_rfl) live
      (le_add_self.trans l) deep
    have back : a+((n+1:ℕ):Time)*(2*A.M.P.upper) ≤ u :=
      le_of_add_le_add_right (time.trans near₀.le)
    have small := ih (x:=Gap15.near A x j) (t:=u)
      (fun m hm v av vu => tests (m+1) (by omega) v av (vu.trans ut.le))
      (fun v av vu => cut v av (vu.trans ut.le)) sib.2.1 back
    change n+1 < depthAt A (Gap15.near A x j) u j at more
    omega

/-- The open pitch of a short run ending at a cut or at the true end of the row cannot stay a member for 266 upper periods. -/
theorem stub_dies (p : Purging A) (q : Ground A) (w : liveWatch A) (size : n+1 ≤ delta)
    (checks : IntervalChecks A.M A.h x c t)
    (tests : ∀ m ≤ n, ∀ u, a+A.M.P.upper ≤ u → u ≤ t → viewed A (stepTo A x j m) u)
    (settle : a+((n+1:ℕ):Time)*(2*A.M.P.upper) ≤ c) (long : c+266*A.M.P.upper ≤ t)
    (cut : ∀ u, a ≤ u → u ≤ t →
      siblings (atCell A ⟨stepTo A x j n,u⟩) (atCell A ⟨Gap15.near A (stepTo A x j n) j,u⟩) j →
        endCell j (atCell A ⟨stepTo A x j n,u⟩).toHead)
    (face : ∀ u, c ≤ u → u ≤ t → ¬siblings (atCell A ⟨x,u⟩) (atCell A ⟨Gap15.near A x (!j),u⟩) (!j))
    (inner : ∀ u, c ≤ u → u ≤ t → ¬endCell (!j) (atCell A ⟨x,u⟩).toHead) :
    ∃ u, c ≤ u ∧ u ≤ t ∧ (atCell A ⟨x,u⟩).kind ≠ .member := by
  by_contra! all
  obtain ⟨i,ci,it,no⟩ := p.interrupt checks long
  have m : (atCell A ⟨x,i⟩).kind = .member := all i ci it
  have live : (atCell A ⟨x,i⟩).kind.live := by rw [m]; trivial
  refine no ⟨!j,⟨live,fun h => face i ci it (paired_sibling h.1),?_⟩,.inl ?_⟩
  · intro h
    change protectedNow (atCell A ⟨x,i⟩) (!j) at h
    rcases h with ⟨_,tip⟩|⟨ext,_⟩|⟨⟨k,g⟩,_⟩|⟨g,_⟩
    · exact inner i ci it tip
    · simp [m,Kind.extension] at ext
    · exact Kind.noConfusion (m.symm.trans g)
    exact Kind.noConfusion (m.symm.trans g)
  rw [Bool.not_not]
  exact (thin_of_stop q w n (fun k hk u au ui => tests k hk u au (ui.trans it))
    (fun u au ui => cut u au (ui.trans it)) live (settle.trans ci)).trans size

/-- The open pitch of a short end block has been cut off for less than 308 upper periods. -/
theorem stub_recent (p : Purging A) (q : Ground A) (w : liveWatch A) (size : n+1 ≤ delta)
    (checks : IntervalChecks A.M A.h x (a+42*A.M.P.upper) t)
    (tests : ∀ m ≤ n, ∀ u, a+A.M.P.upper ≤ u → u ≤ t → viewed A (stepTo A x j m) u)
    (cut : ∀ u, a ≤ u → u ≤ t →
      siblings (atCell A ⟨stepTo A x j n,u⟩) (atCell A ⟨Gap15.near A (stepTo A x j n) j,u⟩) j →
        endCell j (atCell A ⟨stepTo A x j n,u⟩).toHead)
    (face : ∀ u, a ≤ u → u ≤ t →
      ¬siblings (atCell A ⟨x,u⟩) (atCell A ⟨Gap15.near A x (!j),u⟩) (!j))
    (inner : ∀ u, a ≤ u → u ≤ t → ¬endCell (!j) (atCell A ⟨x,u⟩).toHead)
    (stay : ∀ u, a ≤ u → u ≤ t → (atCell A ⟨x,u⟩).kind = .member) :
    t < a+308*A.M.P.upper := by
  by_contra! long
  have ac : a ≤ a+42*A.M.P.upper := le_self_add
  obtain ⟨u,cu,ut,gone⟩ := stub_dies p q w size checks tests
    (add_le_add_right (by
      calc ((n+1:ℕ):Time)*(2*A.M.P.upper) ≤ ((21:ℕ):Time)*(2*A.M.P.upper) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast size) zero_le
        _ = 42*A.M.P.upper := by push_cast; ring) a)
    (le_trans (le_of_eq (by ring)) long) cut
    (fun u cu => face u (ac.trans cu)) (fun u cu => inner u (ac.trans cu))
  exact gone (stay u (ac.trans cu) ut)
end
end Gacs.Paper.Seventeen
#print axioms Gacs.Paper.Seventeen.stub_recent
#print axioms Gacs.Paper.Seventeen.stub_dies
