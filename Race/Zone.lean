module

public import Race.Lost

/-! §21.9. The three zones of the age at which a home falls, and what its cells show after. In the middle of a stage the
stage and the bit are kept. Past the count the size is kept too. Near the turn of a stage no cell which bids is left. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r : Bool} {a b t u v w T : Time}

/-- The frame of a fall: the reference date a before the loss at n+1, the record of the center then, its bit. -/
structure Frame (L : Life e) (n : ℕ) (a : Time) (v : ℕ) : Prop where
  lo : (↑(L.b+1):Time) ≤ a
  span : a + 4*e.j.s.high ≤ (↑(n+1):Time)
  tight : (↑(n+1):Time) ≤ a + 5*e.j.s.high
  cap : (↑(n+1):Time) ≤ e.stop
  whole : ∀ s : Time, s < (↑(n+1):Time) → L.sound s
  phase : Phase e.j.s.plan.R (L.age a) (L.tag a) v
  big : 10000000*(L.tag a).width ≤ L.age a

namespace Frame
variable {L : Life e} {n v : ℕ} (F : Frame L n a v)

def S (L : Life e) (a : Time) : ℕ := 3*(L.tag a).width

include F
theorem widths : 1 ≤ v ∧ v ≤ (L.tag a).width ∧ (L.tag a).width ≤ 2*v+1 := ⟨F.phase.pos,F.phase.lo,F.phase.hi⟩

/-- What is needed of every date shortly before the loss. -/
theorem view (seed : Seeded) (at' : a ≤ t) (tT : t < (↑(n+1):Time)) :
    (↑(L.b+1):Time) ≤ t ∧ t ≤ e.stop ∧ L.sound t ∧ (L.tag t).width ≤ 2*(L.tag a).width+1 ∧
      ∀ i, dist e.j i ≤ 7*S L a+1 → here e L.c i t → stands L.round L.c i t ∧ ageAt e L.c i t ≤ L.age t ∧
        L.age t ≤ ageAt e L.c i t + dist e.j i ∧ dist e.j i ≤ (L.tag t).width := by
  have capT := tT.le.trans F.cap
  have ok := F.whole t tT
  have lo := F.lo.trans at'
  obtain ⟨w1,w2,w3⟩ := F.widths
  obtain ⟨ages,few⟩ := L.few seed F.lo at' capT ok (tT.le.trans F.tight) F.phase
  have big := F.big
  refine ⟨lo,capT,ok,?_,fun i near' on => ?_⟩
  · rcases few with ⟨_,_,_,p,_⟩|⟨_,_,_,p,_⟩
    · have := p.hi; omega
    · omega
  · have old := L.long seed F.lo (at'.trans capT) (L.core seed F.lo (at'.trans capT) (ok.earlier at')).mark (by omega)
    have st := L.stand i on (le_trans (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by
      unfold S at near'
      exact_mod_cast (by omega : 4096*dist e.j i ≤ 65*L.age a)) zero_le) _) old) at')
    exact ⟨st,L.ages seed lo capT ok st⟩

/-- In the middle of a stage. -/
theorem staged (seed : Seeded) {N : ℕ} (open' : (L.tag a).start + S L a + 1 < L.age a) (closed : L.age a + 1 + N < (L.tag a).limit)
    (at' : a ≤ t) (tT : t < (↑(n+1):Time)) (i : Address e.j.s) (near' : dist e.j i ≤ 7*S L a+1) (on : here e L.c i t) :
    dist e.j i ≤ S L a ∧ Staged (L.tag a).start (L.tag a).limit v (face e L.c L.m a).bit N (L.age a - S L a) (L.age a + 1) 0
      (face e L.c i t) ∧ ((L.tag a).gate ≤ L.age a - S L a + 1 → (face e L.c i t).size = (L.tag a).width) := by
  obtain ⟨lo,capT,ok,wide,cells⟩ := F.view seed at' tT
  obtain ⟨st,below,above,far⟩ := cells i near' on
  obtain ⟨w1,w2,w3⟩ := F.widths
  obtain ⟨ages,few⟩ := L.few seed F.lo at' capT ok (tT.le.trans F.tight) F.phase
  have up := Run.agesTo seed L F.lo at' capT ok
  have inn : dist e.j i ≤ S L a := by unfold S; omega
  rcases few with ⟨less,s,f,p,w,bit⟩|⟨_,no,_⟩
  swap
  · omega
  have after : (L.tag t).start < ageAt e L.c i t := by omega
  obtain ⟨x,y,young,old⟩ := L.entered seed lo capT ok st p after
  have b := L.bit seed lo capT ok st (by omega)
  have gate : (L.tag t).gate = (L.tag a).gate := by unfold Stamp.gate; rw [s,f]
  refine ⟨inn,⟨⟨x.trans s,y.trans f,b.trans (bit (by omega)),?_,?_,Nat.zero_le _⟩,?_⟩,fun g' => ?_⟩
  · change _ ≤ ageAt e L.c i t; omega
  · change ageAt e L.c i t ≤ _; omega
  · by_cases h : ageAt e L.c i t + 1 < (L.tag t).gate
    · exact .inl (young h)
    · right
      rw [gate] at h
      exact not_lt.mp h
  · refine (old ?_).trans (w (by omega))
    rw [gate]; omega

/-- Near the turn of a stage. -/
theorem turning (seed : Seeded) {N : ℕ} (hN : N = 20000*S L a)
    (zone : L.age a ≤ (L.tag a).start + S L a + 1 ∨ (L.tag a).limit ≤ L.age a + 1 + N) :
    ∃ ω, 1 ≤ ω ∧ (L.tag a).width ≤ 2*ω+1 ∧ ω ≤ (L.tag a).width ∧
      ∀ t, a ≤ t → t < (↑(n+1):Time) → ∀ i, dist e.j i ≤ 7*S L a+1 → here e L.c i t →
      dist e.j i ≤ S L a ∧ Turning ω N (N+2*S L a+20) 0 (face e L.c i t) := by
  obtain ⟨w1,w2,w3⟩ := F.widths
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have wide : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v large
  have wideW : 400000000*(L.tag a).width ≤ e.j.s.plan.R*(L.tag a).width := Nat.mul_le_mul_right _ large
  have pspan := F.phase.span
  have before := F.phase.before
  have after := F.phase.after
  have big := F.big
  have hS : S L a = 3*(L.tag a).width := rfl
  -- one cell at one date, given the size ω with which its stage or the next one begins
  have cell (t : Time) (at' : a ≤ t) (tT : t < (↑(n+1):Time)) (i : Address e.j.s) (near' : dist e.j i ≤ 7*S L a+1)
      (on : here e L.c i t) (ω : ℕ) (p : Phase e.j.s.plan.R (L.age t) (L.tag t) ω) (ωS : ω ≤ S L a) (ω2 : (L.tag a).width ≤ 2*ω+1)
      (close : L.age t ≤ (L.tag t).start + S L a + 2) (old : 9000000*(L.tag a).width ≤ (L.tag t).start) :
      dist e.j i ≤ S L a ∧ Turning ω N (N+2*S L a+20) 0 (face e L.c i t) := by
    obtain ⟨lo,capT,ok,wide',cells⟩ := F.view seed at' tT
    obtain ⟨st,below,above,far⟩ := cells i near' on
    obtain ⟨g1,g2,g3⟩ := L.legal seed capT ok st
    have wideω : 400000000*ω ≤ e.j.s.plan.R*ω := Nat.mul_le_mul_right ω large
    have ωpos := p.pos
    have sp := p.span
    have pa := p.after
    have pb := p.before
    have inn : dist e.j i ≤ S L a := by omega
    have hage : ageAt e L.c i t = (face e L.c i t).age := rfl
    refine ⟨inn,?_⟩
    by_cases ent : (L.tag t).start < ageAt e L.c i t
    · obtain ⟨x,y,young,_⟩ := L.entered seed lo capT ok st p ent
      have z := young (by unfold Stamp.gate; omega)
      exact ⟨z,by omega,g2,g3,.inl ⟨by omega,by omega⟩⟩
    · obtain ⟨z,q⟩ := L.behind seed lo capT ok st p (not_lt.mp ent) (by omega) (by omega)
      refine ⟨z,by omega,g2,g3,?_⟩
      rcases q with ⟨eq,q|⟨q,q'⟩⟩|⟨less,q,w,len,more,w0⟩
      · exact .inr (eq.trans q.symm)
      · left; omega
      · left
        have : 400000000*w ≤ e.j.s.plan.R*w := Nat.mul_le_mul_right w large
        omega
  by_cases start : L.age a ≤ (L.tag a).start + S L a + 1
  · refine ⟨v,w1,w3,w2,fun t at' tT i near' on => ?_⟩
    obtain ⟨lo,capT,ok,_⟩ := F.view seed at' tT
    obtain ⟨ages,few⟩ := L.few seed F.lo at' capT ok (tT.le.trans F.tight) F.phase
    rcases few with ⟨less,s,f,p,_⟩|⟨_,no,_⟩
    · exact cell t at' tT i near' on v p (by omega) w3 (by omega) (by omega)
    · omega
  · have fin := zone.resolve_left start
    refine ⟨(L.tag a).width,by omega,by omega,le_rfl,fun t at' tT i near' on => ?_⟩
    obtain ⟨lo,capT,ok,wide',cells⟩ := F.view seed at' tT
    obtain ⟨ages,few⟩ := L.few seed F.lo at' capT ok (tT.le.trans F.tight) F.phase
    rcases few with ⟨less,s,f,p,w,_⟩|⟨_,lim,s,z,f,p⟩
    · obtain ⟨st,below,above,far⟩ := cells i near' on
      obtain ⟨g1,g2,g3⟩ := L.legal seed capT ok st
      have up := Run.agesTo seed L F.lo at' capT ok
      have gate : (L.tag a).gate ≤ L.age a - S L a := by unfold Stamp.gate; omega
      have gate' : (L.tag t).gate = (L.tag a).gate := by unfold Stamp.gate; rw [s,f]
      have hage : ageAt e L.c i t = (face e L.c i t).age := rfl
      have gs : (L.tag a).start ≤ (L.tag a).gate := Nat.le_add_right _ _
      obtain ⟨x,y,_,old⟩ := L.entered seed lo capT ok st p (by unfold Stamp.gate at gate; omega)
      have z := (old (by rw [gate']; omega)).trans (w (by omega))
      exact ⟨by omega,z,by omega,g2,g3,.inl ⟨by omega,by omega⟩⟩
    · exact cell t at' tT i near' on _ p (by omega) (by omega) (by omega) (by omega)

end Frame
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Frame.staged
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Frame.turning
