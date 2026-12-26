module

public import Ports.Site
public import Ports.FiveEcho
public import Gacs.Paper.Frontier.WorkBandPorts

/-! CLAUDE_1, 23 December 2026. §§8.6, 19.4, 20.2. The closing decision in a real struck window. The physical row, the
strike and the repair are the machine's own. The one premise about the program is `law`: a call of a sound column in the
voting ages does what `Verdict.Obeys` says, which `FiveEcho.obeys` proves of the proposed rule. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {i k n A : ℕ} {t σ a b u v lo hi : Time} {M : j.L.S → Memory}

/-- On an undamaged date a cell reads the real states of its neighbours in the row. -/
theorem strip_read (strip : j.RimStrip e.y a b i) (date : t ∈ Set.Icc a b) (on : k < j.s.Q) {d : Bool}
    (ins : Verdict.inside j.s.Q k d) :
    (portsAt j e.y k t).side d = j.h (point j e.y (Verdict.beside k d)) t := by
  have row := strip.rows t date
  have ok : Verdict.beside k d < j.s.Q := by
    unfold Verdict.inside at ins; unfold Verdict.beside
    cases d
    · exact (Nat.sub_le k 1).trans_lt on
    exact ins
  have eq : Gap15.near j.A (point j e.y k) d = point j e.y (Verdict.beside k d) := by
    unfold Verdict.inside at ins; unfold Verdict.beside
    cases d
    · cases k with
      | zero => exact absurd ins (by simp)
      | succ k => exact (j.pitch_next e.y k).2
    exact (j.pitch_next e.y k).1
  have live : member j.A (Gap15.near j.A (point j e.y k) d) t := by rw [eq]; exact (row.2.2 _ ok).2
  have adj := (j.contact_at (row.2.2 _ on).2 live (strip.safe k on _ date)).1
    (((same_color row.1.1 on).trans (same_color row.1.1 ok).symm).trans
      (congrArg (fun x => (j.A.F (j.A.h x t)).color) eq.symm))
  change (Fourteen.ports j.M.L (portsAt j e.y k t)).adjacent d = true at adj
  have raw : (portsAt j e.y k t).adjacent d = true := by
    simp only [Fourteen.ports] at adj
    split at adj
    · exact adj
    contradiction
  have q := Gap15.contactSite (A:=j.A) (x:=point j e.y k) (t:=t) (j:=d) raw
  rwa [eq] at q

/-- `V k u d` is what the program of cell `k` sees of the bits of its neighbour `d` at date `u`. It is right if the neighbour is a member. -/
def Honest (e : j.RecoveryWindow) (M : j.L.S → Memory) (V : ℕ → Time → Bool → Thread) : Prop :=
  ∀ k u d, (j.A.F ((portsAt j e.y k u).side d)).kind = .member → V k u d = (M ((portsAt j e.y k u).side d)).narrow

/-- What the program has to do at each sound call. -/
def Site.Law (S : Site e σ i M lo hi) (V : ℕ → Time → Bool → Thread) (A : ℕ) : Prop :=
  ∀ k u v, S.call k u v → A ≤ heightAt j e.y k u → heightAt j e.y k u ≤ Verdict.gate j.s.Q A 7 →
    Verdict.Obeys j.s.Q A (fun l => FiveEcho.speak j.s.Q l) k (heightAt j e.y k u) (M (j.h (point j e.y k) u))
      (M (j.h (point j e.y k) v)) (fun d => {M ((portsAt j e.y k u).side d) with narrow := V k u d})

/-- **A real struck window is a model of the row theorem.** -/
def Site.struck (S : Site e σ i M lo hi) (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R)
    (cap : captures j.r j.h e.y e.u) (wide : 1000*(Curtain.radius+1000) ≤ j.s.Q) (lh : lo ≤ hi) (top : hi < σ)
    (warm : e.u+62000000*j.s.high ≤ lo) (opens : ∀ k < j.s.Q, heightAt j e.y k lo < A) {V : ℕ → Time → Bool → Thread} (fair : Honest e M V) (law : S.Law V A) :
    Verdict.Struck Time j.s.Q A :=
  have start : e.u ≤ lo := le_self_add.trans warm
  have cool : e.u+3000*j.s.high ≤ lo :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans warm
  have pin : j.pinTime e.u Twelve.reach ≤ lo := by
    rw [j.pin_cost]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans cool
  have size : 1000000 ≤ j.s.Q := (Nat.mul_le_mul_left 1000 (Nat.le_add_left 1000 _)).trans wide
  { age := fun k t => heightAt j e.y k t
    mem := fun k t => M (j.h (point j e.y k) t)
    sp := fun l => FiveEcho.speak j.s.Q l
    D := fun k => ¬Curtain.carries e k e.u σ
    lo := lo, b := S.b, c := S.c, hi := hi, a := S.a, w := S.w
    pos := lt_of_lt_of_le (by decide) size
    small := S.small
    order := ⟨S.order,lh⟩
    site := FiveEcho.speakers (le_trans (by decide) size)
    alone := fun k l hk hl => by
      have ins (m : Fin 5) : Stage.inside j.s (FiveEcho.speak j.s.Q m) Curtain.radius := by
        have := FiveEcho.speakers_inner (q:=j.s.Q) m
        unfold Stage.inside
        generalize Curtain.radius = R at *
        omega
      have f := z.close_failures room cap (ins k) (ins l) hk hl
      have g := z.close_failures room cap (ins l) (ins k) hl hk
      generalize Curtain.radius = R at *
      rcases lt_trichotomy k l with h|h|h
      · have := FiveEcho.speakers_apart (q:=j.s.Q) h; omega
      · exact h
      have := FiveEcho.speakers_apart (q:=j.s.Q) h; omega
    call := S.call
    own := fun k on ok => S.own pin top on (not_not.mp ok)
    first := fun k on => S.first cool on
    last := fun k on => S.last on
    view := fun k d u => {M ((portsAt j e.y k u).side d) with narrow := V k u d}
    sees := fun k on d ins u hu out => by
      have ok : Verdict.beside k d < j.s.Q := by
        unfold Verdict.inside at ins; unfold Verdict.beside
        cases d
        · exact (Nat.sub_le k 1).trans_lt on
        exact ins
      have both : (portsAt j e.y k u).side d = j.h (point j e.y (Verdict.beside k d)) u ∧
          member j.A (point j e.y (Verdict.beside k d)) u := by
        rcases out with h|h
        · exact ⟨strip_read (S.past u hu h) ⟨start.trans hu.1,le_rfl⟩ on ins,
            (((S.past u hu h).rows u ⟨start.trans hu.1,le_rfl⟩).2.2 _ ok).2⟩
        exact ⟨strip_read (S.next u hu h) ⟨(le_self_add.trans S.begun.2).trans h,le_rfl⟩ on ins,
          (((S.next u hu h).rows u ⟨(le_self_add.trans S.begun.2).trans h,le_rfl⟩).2.2 _ ok).2⟩
      dsimp only
      rw [fair k u d (by rw [both.1]; exact both.2),both.1]
    law := law
    near := fun k on t ht out => S.near start on ht out
    opens := opens
    before := S.before
    during := fun k on ok t ht => S.during k on (not_not.mp ok) t ht
    after := S.after
    heal := S.heal }

/-- **One decision in the real window.** Whenever and wherever the strike falls, all columns that live take the same
decision, and it is a refusal if one of them has noted a mismatch. -/
theorem Ascent.judged (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R) (cap : captures j.r j.h e.y e.u)
    (wide : 1000*(Curtain.radius+1000) ≤ j.s.Q) (S : Site e σ i M lo hi) (lh : lo ≤ hi) (top : hi < σ)
    (warm : e.u+62000000*j.s.high ≤ lo) (opens : ∀ k < j.s.Q, heightAt j e.y k lo < A) {V : ℕ → Time → Bool → Thread} (fair : Honest e M V) (law : S.Law V A) :
    ∃ no : Prop,
      (∀ k < j.s.Q, Curtain.carries e k e.u σ → ∀ u ∈ Set.Icc lo hi, ∀ v, S.call k u v →
        heightAt j e.y k u = Verdict.gate j.s.Q A 7 →
        ((M (j.h (point j e.y k) v)).latch.receiving = true ↔ (M (j.h (point j e.y k) u)).latch.receiving = true ∧ no)) ∧
      ((∃ y < j.s.Q, Curtain.carries e y e.u σ ∧ ∃ t ∈ Set.Icc lo hi, A ≤ heightAt j e.y y t ∧
        heightAt j e.y y t ≤ Verdict.gate j.s.Q A 7 ∧ (M (j.h (point j e.y y) t)).narrow 18 = true) → no) := by
  obtain ⟨no,all,veto⟩ := (S.struck z room cap wide lh top warm opens fair law).one_decision
  exact ⟨no,fun k on c => all k on (not_not.mpr c),fun ⟨y,hy,c,r⟩ => veto ⟨y,hy,not_not.mpr c,r⟩⟩

/-- The width the statements ask for is there in every machine of the construction. -/
theorem roomy {g : Goal} (j : Stage (Assembly.receiver.design g) g.val) : 1000*(Curtain.radius+1000) ≤ j.s.Q := by
  have large : 400000000 ≤ j.s.plan.R := (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  calc
    1000*(Curtain.radius+1000) ≤ 400000000^2 := by decide
    _ ≤ j.s.plan.R ^ 2 := Nat.pow_le_pow_left large _
    _ ≤ j.s.Q := Nat.pow_le_pow_right (by omega) (show 2 ≤ j.s.n+2 by omega)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Ascent.judged
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.roomy
