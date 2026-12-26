module

public import Gacs.Paper.S17.FirstBid

/-! §17.2 → no_retry. Visibility at the replacement's first occupied read may fail late in the life of its blocker only during passive service. Price the adjacent member bid needed to prolong this interval. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob Input)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x y w : ℤ} {a b t u v : Time} {j : Bool} {z : Issuer s M} {p : Portal s M}

/-- A pursued nonmember cannot produce a new unmarked latent.
A live obstruction killed by Die keeps its announcement. -/
theorem marked_reply (i : Input (Repair s)) (j : Bool) (o : Station)
    (g : offer i j) (e : o.kind = i.center.kind) (n : o.kind ≠ .vac)
    (m : o.kind ≠ .member) (l : (actualReply i j o).kind = .latent) :
    (actualReply i j o).death.dying = true := by
  by_cases a : o.kind = .latent
  · simp only [actualReply,a,ite_true,passive_effect _ _ _ g (e.symm.trans a)] at l ⊢
    split_ifs at l ⊢; simp_all
  have w := clear_weaker i j o.passive g (e ▸ (show o.kind.live from ⟨n,a⟩)) (e ▸ m)
  simp only [actualReply,ite_eq_right a,respond,w] at l ⊢
  cases h : Fourteen.next o.death with
  | none => exact ((Fourteen.last o.death (by decide)).2.mp h).1
  | some v => simp [h,←e,a] at l

/-- Erasure or installation ends service. To leave the same
marked obstacle in place requires an actual adjacent member. -/
theorem terminal_reply (i : Input (Repair s)) (j : Bool) (o : Station)
    (g : offer i j) (e : o.kind = i.center.kind) (l : o.kind = .latent)
    (k : o.death.dying = true) (n : (actualReply i j o).kind ≠ .vac)
    (m : (actualReply i j o).kind ≠ .member) :
    i.adjacent j = true ∧ (actualReply i j o).kind = .latent ∧
      (actualReply i j o).death.dying = true := by
  simp only [actualReply,l,ite_true,k,Bool.true_eq_false,ite_false,
    passive_effect _ _ _ g (e.symm.trans l)] at n m ⊢
  split_ifs at n m ⊢ <;> simp_all

def terminal (p : Portal s M) (o : S) :=
  (p.station o).kind = .latent ∧ (p.station o).death.dying = true

variable (g : Fresh p h y a t) (run : IntervalChecks M h y a b)
    (weak : ∀ u, a ≤ u → u ≤ b → (p.repair (h y u)).kind ≠ .member)
include g run weak

/-- After the first two upper periods an invisible surviving
obstacle in the strip has entered marked passive service. -/
theorem terminal_of_hidden (live : ∀ o, (p.station o).kind.live → o ∉ M.L.latent)
    (k : b ≤ t) (d : a+2*M.P.upper ≤ u) (q : u ≤ b)
    (hidden : ¬seenLetter M.L (h y u)) : terminal p (h y u) := by
  have au : a+M.P.upper ≤ u := by rw [two_mul,←add_assoc] at d; exact le_self_add.trans d
  have l : (p.station (h y u)).kind = .latent := by
    by_contra z
    have o := run.occupied _ (le_self_add.trans au) q
    exact hidden ⟨o,live _ ⟨(p.visible _).mp o,z⟩⟩
  obtain ⟨v,m,w,c⟩ := last_read run.passed run.regular run.finite
    (show up M h y u from fun _ e i => run.occupied _ (le_of_add_le_add_right
      (au.trans i)) (e.trans q))
    (fun _ e i => run.checks _ (le_of_add_le_add_right (au.trans i.le)) (e.trans q))
    (le_add_self.trans au)
  have av := le_of_add_le_add_right (d.trans w.le)
  have vb := le_self_add.trans (m.trans q)
  have e := run.occupied _ av vb
  have non : (p.station (h y v)).kind ≠ .member := by rw [p.kind]; exact weak _ av vb
  obtain ⟨j,f,x₀⟩ := g.g _ av (vb.trans k) e non
  refine ⟨l,?_⟩
  rw [x₀ _ c] at l ⊢
  exact marked_reply _ _ _ f (p.kind _) ((p.visible _).mp e) non l

/-- One more occupied switch on a passive blocker requires
an adjacent member offer on the real read of this switch. -/
theorem terminal_step (k : b ≤ t) (d : a ≤ u) (q : u+M.P.upper ≤ b)
    (l : terminal p (h y u)) :
    ∃ i, u < i ∧ i ≤ u+M.P.upper ∧ switch h y i ∧ terminal p (h y i) ∧
      ∃ v, a < v ∧ v < i ∧ i < v+M.P.upper ∧ (switch h y u → u < v) ∧
      ∃ j, offer (localView p h y v) j ∧ (localView p h y v).adjacent j = true := by
  obtain ⟨i,ui,im,sw,v,av,vi,iv,after,eq,w⟩ := next_read run g.onset d q
  have ib := im.trans q
  have ai := d.trans ui.le
  have ov := run.occupied v av.le (vi.le.trans ib)
  obtain ⟨j,f,x₀⟩ := g.g _ av.le (vi.le.trans (ib.trans k)) ov
    (by rw [p.kind]; exact weak _ av.le (vi.le.trans ib))
  have ni := (p.visible _).mp (run.occupied i ai ib)
  have ne : (p.station (h y i)).kind ≠ .member := by rw [p.kind]; exact weak _ ai ib
  rw [x₀ _ w] at ni ne
  rw [←eq] at l
  obtain ⟨adj,m,z⟩ := terminal_reply _ _ _ f (p.kind _) l.1 l.2 ni ne
  exact ⟨i,ui,im,sw,by unfold terminal; rw [x₀ _ w]; exact ⟨m,z⟩,v,av,vi,iv,after,j,f,adj⟩

/-- A replacement born at r has made its first read by r+H.
If it saw a terminal blocker surviving through r+2H, an
adjacent offer was read strictly between r and r+2H. When the
first observation predates r, its commit is early enough to
use the following observation instead. -/
theorem needed_bid {r : Time} (k : b ≤ t) (d : a ≤ r) (l : r ≤ u)
    (q : u ≤ r+M.P.upper) (m : r+2*M.P.upper ≤ b) (z : terminal p (h y u)) :
    ∃ v, r < v ∧ v < r+2*M.P.upper ∧
      ∃ j, offer (localView p h y v) j ∧ (localView p h y v).adjacent j = true := by
  have bound : u+M.P.upper ≤ r+2*M.P.upper := by
    rw [two_mul,←add_assoc]; exact add_le_add_left q _
  obtain ⟨i,ui,ip,sw,st,v,_,vi,iv,_,o⟩ :=
    terminal_step g run weak k (d.trans l) (bound.trans m) z
  rcases lt_or_ge r v with low|low
  · exact ⟨v,low,vi.trans_le (ip.trans bound),o⟩
  have ib : i+M.P.upper ≤ r+2*M.P.upper := by
    rw [two_mul,←add_assoc]
    exact add_le_add_left (iv.le.trans (add_le_add_left low _)) _
  obtain ⟨i',_,i₀,_,_,v',_,vi',_,after,o'⟩ :=
    terminal_step g run weak k (d.trans (l.trans ui.le)) (ib.trans m) st
  have rv : r < v' := (l.trans_lt ui).trans (after sw)
  exact ⟨v',rv,vi'.trans_le (i₀.trans ib),o'⟩

end
end Gacs.Paper.Seventeen
