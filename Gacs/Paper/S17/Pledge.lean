module

public import Gacs.Paper.S17.Installed

/-! Lemma 17.2(4–5) uses one exposed donor against all
physical blockers, not an assumed successful sequence of bids.
The actual strength and field comparisons apply to its visible
neighbourhood and either face can win a genuine tie. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x y : ℤ} {b : Time} {j : Bool} {p : Portal s M}

/-- The consumer needs the receiving clause of the local table
for every qualifying winner, on the actual masked ports. -/
def accepts (z₀ : Issuer s M) (p : Portal s M) :=
  ∀ (w : Config ℤ S) y z, Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B w y) z →
    M.L.present (w y) → (p.repair (w y)).kind ≠ .member →
    let q := ports M.L (Ten.neighborhood M.L M.B w y)
    let r : Ten.Input (Repair s) :=
      ⟨p.repair (w y),fun i => p.repair (q.side i),q.adjacent⟩
    ∀ i, offer r i →
      (r.center.kind = .latent → r.adjacent i = true ∨
        ∃ k, r.adjacent k = false ∧ canGive (r.side k) k ∧
          settled (z₀.req (q.side k) (!k))) →
      p.station z = actualReply r i (p.station (w y))

def complete (p : Portal s M) (v : S) (d : Bool) :=
  seenLetter M.L v ∧ canGive (p.repair v) d ∧ (p.repair v).wish (!d) = .member

/-- Only a right-hand rival can displace a valid Member offer.
A letter on the losing side of a tie needs no additional guard. -/
def validRival (p : Portal s M) (h : History ℤ S) (x : ℤ) (j : Bool) (b : Time) :=
  let q := (localView p h x b).side j
  j = true → q.kind ≠ .vac → q.wish (!j) = .member → canGive q j

/-- The active donor is the unique physical observation both
at x and at every aligned or misaligned blocking base. -/
theorem bid_port (r : Regular M.L.vacancy M.B h) (k : y = x ∨ strip x M.B j y)
    (g : guard M h y b true) (m : M.L.present (h y b))
    (q : seenLetter M.L (h (giver M x j) b)) :
    let u := ports M.L (Ten.neighborhood M.L M.B (atTime h b) y)
    u.side (!j) = h (giver M x j) b ∧ (u.adjacent (!j) = true ↔ y = x ∧ M.L.fits (h y b) (h (giver M x j) b)) := by
  have n : Ten.neighbor M.L M.B (atTime h b) y (!j) (giver M x j) := by
    refine ⟨m,q.1,?_,?_⟩
    · have width := M.width
      cases j <;> simp [Ten.shift,Ten.nearSide,giver,strip] at k ⊢ <;> omega
    intro z e d
    have pos := M.P.pos.trans_le M.P.ordered
    apply g b le_rfl le_self_add b ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
    refine ⟨z,Ten.in_I.mpr ?_,d⟩
    cases j <;> simp [Ten.straddles,Ten.shift,giver,strip] at k e ⊢ <;> omega
  have e : giver M x j = Ten.shift y (!j) M.B ↔ y = x := by
    cases j <;> simp [giver,Ten.shift,eq_comm]
  simp [ports,Ten.neighborhood,Ten.port_of_neighbor M.L (r.legal b) n,atTime,q,m,e]

theorem bid_seen (r : Regular M.L.vacancy M.B h) (k : y = x ∨ strip x M.B j y)
    (g : guard M h y b true) (m : M.L.present (h y b))
    (q : seenLetter M.L (h (giver M x j) b)) :
    (localView p h y b).side (!j) = p.repair (h (giver M x j) b) ∧
    ((localView p h y b).adjacent (!j) = true ↔ y = x ∧ M.L.fits (h y b) (h (giver M x j) b)) :=
  ⟨congrArg p.repair (bid_port r k g m q).1,(bid_port r k g m q).2⟩

/-- Actual arbitration supplies a payable read. The rival
assumption concerns only a competing announced member, and
imposes no preference against that member. -/
theorem bid_paid {z₀ : Issuer s M} (r : Regular M.L.vacancy M.B h) (k : y = x ∨ strip x M.B j y)
    (g : guard M h y b true) (m : awaiting p (h y b))
    (q : complete p (h (giver M x j) b) (!j))
    (v : validRival p h y j b) (free : y = x → ¬barred (localView p h y b) (!j)) (act : accepts z₀ p)
    (auth : (p.repair (h y b)).kind = .latent →
      (∀ i, offer (localView p h y b) i → (localView p h y b).adjacent i = true) ∨
      ((localView p h y b).adjacent (!j) = false ∧ settled (z₀.req (h (giver M x j) b) j))) :
    actionAt p h y b := by
  obtain ⟨m₀,m₁⟩ := m
  obtain ⟨see,live,send⟩ := q
  have e := (bid_seen (p := p) r k g m₀ see).1
  have open' : ¬barred (localView p h y b) (!j) := by
    by_cases at₀ : y = x
    · exact free at₀
    exact fun h => at₀ ((bid_seen (p := p) r k g m₀ see).2.mp h.1).1
  have paid : ∃ i, offer (localView p h y b) i := by
    cases j
    · exact ⟨!false,wins_front (localView p h y b) (!false)
        (by rwa [e]) (by rwa [e]) m₁ (.inr (.inl rfl)) open'⟩
    exact at_least_one (localView p h y b) (!true)
      (by rwa [e]) (by rwa [e]) m₁ (by rw [Bool.not_not]; exact v rfl) open'
  obtain ⟨i,d⟩ := paid
  refine ⟨i,d,fun z o => act (atTime h b) y z o m₀ m₁ _ d ?_⟩
  intro lat
  rcases auth lat with u|⟨n,u⟩
  · exact Or.inl (u i d)
  obtain ⟨side,_⟩ := bid_port r k g m₀ see
  refine Or.inr ⟨!j,n,?_,?_⟩
  · change canGive ((localView p h y b).side (!j)) (!j)
    rwa [e]
  rw [side,Bool.not_not]
  exact u

/-- At x itself the donor is physically adjacent. The only
remaining competing receiver-side requirement is the opposite
member's adjacency if it also qualifies. -/
theorem bid_alignment (r : Regular M.L.vacancy M.B h)
    (g : guard M h x b true) (m : M.L.present (h x b))
    (q : complete p (h (giver M x j) b) (!j))
    (fit : M.L.fits (h x b) (h (giver M x j) b)) (idle : (p.repair (h x b)).kind ≠ .member)
    (free : ¬barred (localView p h x b) (!j))
    (v : j = true → offer (localView p h x b) j → (localView p h x b).adjacent j = true)
    (d : Bool) (o : offer (localView p h x b) d) :
    (localView p h x b).adjacent d = true := by
  by_cases e : d = j
  · subst e
    cases d
    · -- the donor on the right wins the tie
      have front := (bid_seen (p := p) r (Or.inl rfl) g m q.1).1
      exact (one_offer (localView p h x b) ⟨o,wins_front (localView p h x b) true
        (by rw [show (localView p h x b).side true = _ from front]; exact q.2.1)
        (by rw [show (localView p h x b).side true = _ from front]; exact q.2.2) idle (.inr (.inl rfl)) free⟩).elim
    exact v rfl o
  have h₀ : d = !j := by cases d <;> cases j <;> simp_all
  rw [h₀]
  exact (bid_seen (p := p) r (Or.inl rfl) g m q.1).2.mpr ⟨rfl,fit⟩

end
end Gacs.Paper.Seventeen
