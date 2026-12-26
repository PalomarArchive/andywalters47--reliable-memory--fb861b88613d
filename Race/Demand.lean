module

public import Race.Enough

/-! A legal plan from a rule. The rule says which observations a round wants; it need not say which of its
coins pays for which. If the rule only looks at the past of each observation, the coins may be handed
out in the order of the dates, and the plan so obtained is legal. -/

@[expose] public section

namespace Gacs.Paper.Lift21.Many
open MeasureTheory Eleven SelfOrg Nineteen
open scoped Classical ENNReal
noncomputable section
variable {ι : Type} {b : Bottom} {n : ℕ} {V : Seven.Region} {M : ι → ℕ} {H : Set (Sample b)}

/-- Earlier date, then smaller site. -/
def sooner (r s : Request) : Prop := toLex (r.2.2,r.2.1) < toLex (s.2.2,s.2.1)

theorem sooner.date {r s : Request} (h : sooner r s) : anchorTime r ≤ anchorTime s :=
  (Prod.Lex.toLex_lt_toLex.mp h).elim le_of_lt fun h => h.1.le

/-- What a rule has to satisfy. -/
structure Rule (b : Bottom) (n : ℕ) (V : Seven.Region) (M : ι → ℕ) (H : Set (Sample b)) where
  sites : Finset ℤ
  limit : Time
  nonzero : 1 ≤ limit
  wants : Sample b → ι → Request → Prop
  window : ∀ w ∈ H, ∀ i r, wants w i r → 1 ≤ anchorTime r ∧ anchorTime r+3*upper b.plan.R n ≤ limit
  inside : ∀ w ∈ H, ∀ i r, wants w i r → exposure b.plan n r ⊆ V
  past : ∀ w ∈ H, ∀ i r, wants w i r → ∀ v ∈ H, agrees sites (anchorTime r) w v → wants v i r
  apart : ∀ w ∈ H, ∀ i j, i ≠ j → ∀ r s, wants w i r → wants w j s →
    Disjoint (exposure b.plan n r) (exposure b.plan n s)
  narrow : ∀ w ∈ H, ∀ i r s, wants w i r → wants w i s → r ≠ s →
    Disjoint (atSite b.plan n r.2.1 r.2.2) (atSite b.plan n s.2.1 s.2.2)
  single : ∀ w ∈ H, ∀ i r s, wants w i r → wants w i s → r.2 = s.2 → r = s
  few : ∀ w ∈ H, ∀ i, ∃ S : Finset Request, S.card ≤ M i ∧ ∀ r, wants w i r → r ∈ S

variable (p : Rule b n V M H)

/-- The wanted observations of a round which come before r. -/
def Rule.before (w : Sample b) (i : ι) (r : Request) : Set Request := {s | p.wants w i s ∧ sooner s r}

variable {p} {w v : Sample b} {i : ι} {r s : Request}

theorem Rule.before_same (hw : w ∈ H) (hv : v ∈ H) (a : agrees p.sites (anchorTime r) w v) :
    p.before w i r = p.before v i r := by
  ext s
  exact ⟨fun h => ⟨p.past w hw i s h.1 v hv (a.cut h.2.date),h.2⟩,
    fun h => ⟨p.past v hv i s h.1 w hw (a.flip.cut h.2.date),h.2⟩⟩

theorem Rule.finite (hw : w ∈ H) (i : ι) : {r | p.wants w i r}.Finite := by
  obtain ⟨S,_,all⟩ := p.few w hw i
  exact S.finite_toSet.subset all

theorem Rule.order (hw : w ∈ H) (a : p.wants w i r) (d : p.wants w i s) (ne : r ≠ s) :
    sooner r s ∨ sooner s r := by
  by_contra no
  have eq : toLex (r.2.2,r.2.1) = toLex (s.2.2,s.2.1) :=
    le_antisymm (not_lt.mp fun h => no (.inr h)) (not_lt.mp fun h => no (.inl h))
  have e := Prod.mk.inj (toLex.injective eq)
  exact ne (p.single w hw i r s a d (Prod.ext e.2 e.1))

theorem Rule.rank_lt (hw : w ∈ H) (a : p.wants w i r) : (p.before w i r).ncard < M i := by
  obtain ⟨S,card,all⟩ := p.few w hw i
  have sub : p.before w i r ⊂ {r | p.wants w i r} := by
    refine ⟨fun s h => h.1,fun h => lt_irrefl _ (h a).2⟩
  refine (Set.ncard_lt_ncard sub (p.finite hw i)).trans_le ?_
  calc _ ≤ (S : Set Request).ncard := Set.ncard_le_ncard (fun r h => all r h) S.finite_toSet
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ _ := card

theorem Rule.rank_inj (hw : w ∈ H) (a : p.wants w i r) (d : p.wants w i s)
    (e : (p.before w i r).ncard = (p.before w i s).ncard) : r = s := by
  by_contra ne
  have key {r s : Request} (a : p.wants w i r) (h : sooner r s) :
      (p.before w i r).ncard < (p.before w i s).ncard := by
    apply Set.ncard_lt_ncard _ ((p.finite hw i).subset fun _ (h : _ ∈ p.before w i s) => h.1)
    exact ⟨fun q h' => ⟨h'.1,lt_trans h'.2 h⟩,fun h' => lt_irrefl _ (h' ⟨a,h⟩).2⟩
  rcases p.order hw a d ne with h|h
  · exact (key a h).ne e
  · exact (key d h).ne e.symm

/-- Coin j of round i pays for the wanted observation with j earlier ones. -/
def Rule.ask (p : Rule b n V M H) (w : Sample b) (i : Slot M) : Option Request :=
  if h : ∃ r, p.wants w i.1 r ∧ (p.before w i.1 r).ncard = i.2.val then some h.choose else none

theorem Rule.ask_iff (hw : w ∈ H) {i : Slot M} :
    p.ask w i = some r ↔ p.wants w i.1 r ∧ (p.before w i.1 r).ncard = i.2.val := by
  unfold Rule.ask
  constructor
  · intro h
    split at h
    · rename_i e
      exact Option.some.inj h ▸ e.choose_spec
    · exact absurd h (by simp)
  · intro h
    have e : ∃ r, p.wants w i.1 r ∧ (p.before w i.1 r).ncard = i.2.val := ⟨r,h⟩
    rw [dite_eq_left e]
    exact congrArg some (p.rank_inj hw e.choose_spec.1 h.1 (e.choose_spec.2.trans h.2.symm))

def Rule.plan (p : Rule b n V M H) : Schedule b n V M H where
  sites := p.sites
  limit := p.limit
  nonzero := p.nonzero
  ask := p.ask
  window w hw i r h := p.window w hw i.1 r ((p.ask_iff hw).mp h).1
  inside w hw i r h := p.inside w hw i.1 r ((p.ask_iff hw).mp h).1
  localChoice w hw i r h v hv a := by
    have k := (p.ask_iff hw).mp h
    refine (p.ask_iff hv).mpr ⟨p.past w hw i.1 r k.1 v hv a,?_⟩
    rw [← p.before_same hw hv a]; exact k.2
  apart w hw i j ne r s a d :=
    p.apart w hw i.1 j.1 ne r s ((p.ask_iff hw).mp a).1 ((p.ask_iff hw).mp d).1
  narrow w hw i j ne r s a d := by
    have a' := (p.ask_iff hw).mp a
    have d' := (p.ask_iff hw).mp d
    by_cases same : i.1 = j.1
    · obtain ⟨i,x⟩ := i
      obtain ⟨j,y⟩ := j
      obtain rfl : i = j := same
      refine p.narrow w hw i r s a'.1 d'.1 fun e => ne ?_
      subst e
      exact congrArg _ (Fin.ext (a'.2.symm.trans d'.2))
    · exact (p.apart w hw i.1 j.1 same r s a'.1 d'.1).mono (fun _ h => h.1) (fun _ h => h.1)

/-- Every wanted observation is paid for. -/
theorem Rule.paid (hw : w ∈ H) (a : p.wants w i r) : ∃ j, p.plan.ask w ⟨i,j⟩ = some r :=
  ⟨⟨_,p.rank_lt hw a⟩,(p.ask_iff hw).mpr ⟨a,rfl⟩⟩

end

section
open scoped Classical ENNReal
noncomputable section
variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ) (x : ℤ)

/-- Growth from a rule. In a clean history without an arrival every block must have a scale all of whose
rounds see a wanted letter, or a finish which sees one. -/
theorem blocked_of_rule {s : ℝ} (hc : 1 < c) (s0 : 0 < s) (h : s*rate c b.plan ≤ (b.plan.a:ℝ)^2)
    {K C M F W : ℕ} (cb : 4*(F+4)*4^M ≤ C) (W0 : 0 < W) (wb : 200*W*ticks ≤ s*edge F)
    (mb : 32*M ≤ s*(7/16)^M) (fb : 32*F ≤ s*(7/16)^F)
    (p : Rule b n (zone b.plan n x)
      (fun i : Fin (rounds b.plan n/W) × Fin (climb K C M F).rounds => (climb K C M F).coins i.2)
      (pending m u n x))
    (all : ∀ w ∈ pending m u n x, ∀ k, ∃ S ∈ (climb K C M F).ruin, ∀ r ∈ S,
      ∃ q, p.wants w (k,r) q ∧ reading n m u w q) :
    Blocked m u n x := by
  refine blocked_of_plan m u n x hc s0 h cb W0 wb mb fb p.plan fun w hw k => ?_
  obtain ⟨S,mem,bad⟩ := all w hw k
  refine ⟨S,mem,fun r hr => ?_⟩
  obtain ⟨q,want,read⟩ := bad r hr
  obtain ⟨j,e⟩ := p.paid hw want
  exact ⟨j,q,e,read⟩
end
end
end Gacs.Paper.Lift21.Many
#print axioms Gacs.Paper.Lift21.Many.blocked_of_rule
