module

public import Gacs.Paper.Uniform.Flow

/-! I → F. Compile a finite control graph to the actual §9.1
cellular medium. Execution time includes initialization, the
two opposite passes per instruction and final output release.
The graph has no access to the simulated transition as an oracle. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Flow
open Nine
open Strong (Triple Word)
noncomputable section
variable {γ : Type} [Finite γ] (f : Flow γ) (blank : γ) (answer : γ → Bool)

def fixedAlphabet (α : Type) [Finite α] (a : α) : Store α := by
  classical
  letI := Fintype.ofFinite α
  exact dictionary Finset.univ.toList a (fun x => by simp)

/-- On exit, read one bit from each register column. Earlier
instructions can never release a provisional answer. -/
def release (readout : γ → Bool) : Op γ :=
  ⟨false,false,fun _ _ v => ⟨false,v,binaryLetter (readout v)⟩⟩

def execute : Sequencer (End f) γ where
  start := .inl f.start
  blank := blank
  op := Sum.elim f.op (fun _ => release answer)
  jump q b := Sum.elim (fun i => f.edge i b) Sum.inr q
  code := fixedAlphabet _ (blank,none)

abbrev device := (f.execute blank answer).run

variable {f} {m t n : ℕ} {p : Bits} {w v : ℕ → γ} {x y : End f}

def aligned (blank : γ) (answer : γ → Bool) (f : Flow γ) (m : ℕ) (p : Bits) (t : ℕ)
    (q : End f) (w : ℕ → γ) :=
  (f.execute blank answer).means m ((f.device blank answer).evaluate p (m+1) (2*t))
    q w (fun _ => .star)

/-- Simulate any prefix of an execution in the same Work positions. -/
theorem Path.transfer (a : f.Path m p x w n y v) (h : aligned blank answer f m p t x w) :
    aligned blank answer f m p (t+n) y v := by
  induction a generalizing t with
  | stay => simpa using h
  | @step q a b c r n e z _ ih =>
    rw [show t+(n+1)=t+1+n by omega]
    apply ih
    have u := (f.execute blank answer).one (u := Sum.inl q) (flag := c) h
      (w' := b) (b := fun _ => .star) z
    unfold aligned
    rw [show 2*(t+1) = 2*t+1+1 by omega]
    simp only [Scan.evaluate,Function.iterate_succ_apply']
    exact u

variable {blank answer}

/-- At the end of the last command plus the release, every
output site holds its computed bit. -/
theorem runs.output (h : f.runs m p (fun _ => blank) n v b)
    (answer : γ → Bool) (pos : 0 < m) (i : ℕ) (e : i < m) :
    Nine.output (f.device blank answer).machine (Nine.letters p) (m+1)
      (Scan.clock (m+1) (2*(n+1))) (1+(i:ℤ)) = binaryLetter (answer (v i)) := by
  have a : aligned blank answer f m p 0 (.inl f.start) (fun _ => blank) :=
    ⟨rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  have g := Path.transfer blank answer h a
  rw [zero_add] at g
  have u : streams m p ((f.execute blank answer).op (.inr b)) v v
      (fun i => binaryLetter (answer (v i))) false :=
    ⟨fun _ => false,rfl,rfl,fun _ _ => rfl⟩
  have k := (f.execute blank answer).one g u
  rw [show 2*(n+1)=2*n+1+1 by omega, (f.device blank answer).observed p
    (by omega : 2 ≤ m+1) _ _ (by unfold inner; omega),add_comm (1:ℤ)]
  simp only [Scan.evaluate,Function.iterate_succ_apply']
  exact (k.2.2 i e).2

/-- The graph's path length may depend on the input. A single
common budget still gives the exact Nine.computes statement. -/
theorem compiled (f : Flow γ) (blank : γ) (answer : γ → Bool)
    (interpr : Bits) (P : Rules) (F : Params) (q c m : ℕ)
    (sp : m+1 ≤ workSpace c (text P F).length q)
    (init : interpr.length + (text P F).length + 3*q ≤ m) (pos : 0 < m)
    (program : ∀ r : Triple q, ∃ n v b,
      f.runs m (interpr ++ formInput P F r) (fun _ => blank) n v b ∧
      (∀ i : Fin q, answer (v i.val) = runRules P F r i) ∧
      1+2*(n+1)*m ≤ workTime c (text P F).length q) :
    Nine.computes (f.device blank answer).machine interpr P F q c (m+1) 1 := by
  refine ⟨sp,fun r => ?_⟩
  obtain ⟨n,v,b,h,rules,t⟩ := program r
  apply appears_later (t := Scan.clock (m+1) (2*(n+1))) _ t
  refine ⟨by rw [input_length];omega,by decide,by omega,fun i => ?_⟩
  exact (h.output answer pos i.val (by omega)).trans (congrArg binaryLetter (rules i))

end
end Gacs.Paper.Uniform.Flow
