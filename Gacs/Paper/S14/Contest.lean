module

public import Gacs.Paper.S14.PassSize

/-! The germ comparison on p.137, CORRECTED. The printed clauses compare sizes by the strict
ratio 5/4 of (14.5) and let a finished far end win before size. That relation is not an order:
it admits chains of any length at one size, and rows that repeat for ever. Here sizes are
compared by the number of their digits in base 4, and only equal lengths are decided by the bit.
Direction j points from the challenger’s target a to the challenger b. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (j : Bool) (a b : Sprout s)

def gFit := fit j a.color b.color

def reached := (a.ends j).val = germEnd s j

/-- The number of digits of n in base 4, that is half the number of binary digits, rounded up. -/
def sizeRank (n : ℕ) := (Nat.clog 2 (n+1) + 1) / 2

theorem sizeRank_mono {m n : ℕ} (h : m ≤ n) : sizeRank m ≤ sizeRank n :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.succ_le_succ h)) 1)

theorem sizeRank_le {n k : ℕ} : sizeRank n ≤ k ↔ n < 4^k := by
  have e : (4:ℕ)^k = 2^(2*k) := by rw [pow_mul]; norm_num
  unfold sizeRank
  rw [e,←Nat.succ_le_iff,←Nat.clog_le_iff_le_pow one_lt_two]
  change _ ↔ Nat.clog 2 (n+1) ≤ _
  omega

/-- b has more digits in base 4 than a (`larger_iff`: some power of four separates them). A larger base keeps a home
which is cut again and again by longer ones near its place: the arms of all of them together stay below 11 colonies. -/
def larger := sizeRank a.size.val < sizeRank b.size.val

/-- Digits first, then the bit. The side j no longer matters; it stays as an argument for the callers. -/
def privileged (_j : Bool) (a b : Sprout s) :=
  larger a b ∨ (a.dominant = false ∧ b.dominant = true ∧ ¬larger b a)

/-- b has at least two digits more than a. Then a's recount does not protect it: whatever a
will count, at most twice its size, still has fewer digits than b. The printed rule (14.4) lets no germ
be taken while it recounts, and then a row of small germs in changing phases can hold up a large one. -/
def dwarfed (a b : Sprout s) :=
  0 < a.size.val ∧ sizeRank a.size.val + 1 < sizeRank b.size.val

theorem dwarfed.larger {a b : Sprout s} (h : dwarfed a b) : larger a b := by
  have := h.2
  unfold Fourteen.larger
  omega

/-- The age is not within `4096*size` of the count, which is made at one tenth of the stage. Away from that date all
cells of a home show the size and the bit of one and the same stage, so a contest there has a meaning. The printed rule
closes a germ from the end of its stage to one tenth of the next one. That protects the count, and here the count needs
no protection: a germ which was cut before its count is gone before it bids (`germWants`, `severed`). -/
def offCount (a : Sprout s) :=
  10*a.age.val + 40960*a.size.val ≤ 9*a.stageStart.val + a.stageEnd.val ∨
    9*a.stageStart.val + a.stageEnd.val + 40960*a.size.val ≤ 10*a.age.val

def gLess :=
  b.kind = .germ ∧ gGrowing b.toCell ∧
    (a.kind.strength < Kind.germ.strength ∨
      (a.kind = .germ ∧ (offCount a ∨ dwarfed a b) ∧ privileged j a b))

/-- Clause one excludes a challenger of any
other kind. Clause two excludes a target of colony
kind, and accepts every target of lower rank than
Germ if the challenger meets clause one. -/
theorem basic_contest :
    (gLess j a b → b.kind = .germ ∧ gGrowing b.toCell ∧
      a.kind.strength ≤ Kind.germ.strength) ∧
    (a.kind.strength < Kind.germ.strength →
      (gLess j a b ↔ b.kind = .germ ∧ gGrowing b.toCell)) := by
  constructor
  · rintro ⟨r,v,k|k⟩
    · exact ⟨r,v,k.le⟩
    · exact ⟨r,v,by rw [k.1]⟩
  · intro h
    simp [gLess,h]

/-- For two actual germs, the challenger is growing and the target is away from its count or much
smaller, and digits or the bit decide. -/
theorem between_germs (u : a.kind = .germ) (v : b.kind = .germ) :
    gLess j a b ↔ gGrowing b.toCell ∧ (offCount a ∨ dwarfed a b) ∧ privileged j a b := by
  simp [gLess,u,v]

/-- For a contest between germs whose sizes have equally many digits,
the challenger wins exactly by a strict advantage in the two random bits. -/
theorem by_bit (u : a.kind = .germ) (v : b.kind = .germ)
    (k : offCount a) (m : gGrowing b.toCell)
    (x : ¬larger a b) (y : ¬larger b a) :
    gLess j a b ↔ a.dominant = false ∧ b.dominant = true := by
  simp [between_germs _ _ _ u v,k,m,privileged,x,y]

/-- Opposite claims to win the same confrontation
are impossible, even outside a legal trajectory. -/
theorem no_mutual : ¬(gLess j a b ∧ gLess (!j) b a) := by
  rintro ⟨h,g⟩
  obtain ⟨_,_,ha⟩ := (between_germs j a b g.1 h.1).mp h
  obtain ⟨_,_,hb⟩ := (between_germs (!j) b a h.1 g.1).mp g
  rcases ha with p|⟨p,_,q⟩ <;> rcases hb with r|⟨r,t,v⟩
  · exact lt_asymm p r
  · exact v p
  · exact q r
  · exact Bool.noConfusion (p.symm.trans t)

/-- In Lemma 21.9 a successful germ comparison
implies one of its two germ cases. It supplies no
claim about the challenger's survival. -/
theorem alternatives (u : a.kind = .germ) (h : gLess j a b) :
    larger a b ∨ (b.dominant = true ∧ ¬larger b a ∧ a.dominant = false) := by
  obtain ⟨_,_,ha⟩ := (between_germs j a b u h.1).mp h
  exact ha.imp id fun z => ⟨z.2.1,z.2.2,z.1⟩

/-- A power of four separates two sizes with different numbers of digits. -/
theorem larger_iff : larger a b ↔ ∃ k, a.size.val < 4^k ∧ 4^k ≤ b.size.val := by
  unfold larger
  constructor
  · intro h
    refine ⟨sizeRank a.size.val,sizeRank_le.mp le_rfl,?_⟩
    by_contra no
    exact h.not_ge (sizeRank_le.mpr (not_le.mp no))
  · rintro ⟨k,l,r⟩
    refine (sizeRank_le.mpr l).trans_lt ?_
    by_contra no
    exact r.not_gt (sizeRank_le.mp (not_lt.mp no))

/-- Losing by size really means being smaller. -/
theorem larger.lt (h : larger a b) : a.size.val < b.size.val := by
  obtain ⟨k,l,r⟩ := (larger_iff a b).mp h
  exact l.trans_le r

/-- Four times the size always has more digits. -/
theorem larger_of_fourfold (p : 0 < a.size.val) (h : 4*a.size.val ≤ b.size.val) : larger a b := by
  refine (larger_iff a b).mpr ⟨Nat.log 4 a.size.val+1,Nat.lt_pow_succ_log_self (by norm_num) _,?_⟩
  rw [pow_succ]
  have := Nat.pow_log_le_self 4 p.ne'
  omega

/-- The comparison is transitive: digits first, then the bit. -/
theorem privileged.trans {i j k : Bool} {a b c : Sprout s} (h : privileged i a b) (g : privileged j b c) :
    privileged k a c := by
  unfold privileged larger at *
  rcases h with h|⟨h,h',l⟩ <;> rcases g with g|⟨g,g',m⟩
  · exact .inl (h.trans g)
  · exact .inl (h.trans_le (le_of_not_gt m))
  · exact .inl ((le_of_not_gt l).trans_lt g)
  · exact Bool.noConfusion (g.symm.trans h')

end
end Gacs.Paper.Fourteen
