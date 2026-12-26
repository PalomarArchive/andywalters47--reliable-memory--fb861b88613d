module

public import Gacs.Paper.S17.ClockChoices

/-! 17.2 → edgeLog. Build both lifted clock logs from paired observations, local displacements, the actual control calls and the guards that remain on Finish. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} {x y z : Marked s} {r : Bool}
    {X Y : ℕ → Marked s} {n L i j k : ℕ} {u : ℤ}

/-- Observation of one changed age. The auxiliary choices
in the first two clauses are the actual tested inputs. -/
inductive CheckedWrite (X Y : ℕ → Marked s) (r : Bool) (j k L : ℕ) : Prop
  | sync (m : Bool → Depth) (p : Input (Marked s))
      (here : p.center = X j) (there : p.side r = Y j)
      (movesNow : moves p m) (age : (X (k+1)).age = adjust (X j).age (sign (X j).raise))
  | march (c : Counter p₁) (p : Input (Cell s))
      (here : p.center = (X j).toCell) (there : p.side r = (Y j).toCell)
      (adjacent : p.adjacent r) (due : (Thirteen.march p c).1 ≠ p.center)
      (age : (X (k+1)).age.val = (X j).age.val+1) (clear : recentlyFree (hadMark X) j L)
  | finish (last : (X j).age.val = s.U-1) (reset : (X (k+1)).age.val = 0)
      (color : (X (k+1)).color = (X j).color)
      (side : siblings (X j).toCell (Y j).toCell r → resetSide (X j).toCell (Y j).toCell)
      (clear : recentlyFree (hadMark X) j L)

/-- Interpret one finite change in the same signed height
coordinates as the Glue lemma. -/
theorem CheckedWrite.order (h : CheckedWrite X Y r j k L)
    (placed : Matched (X j).toCell (Y j).toCell r)
    (live : (X (k+1)).kind = .member) (e : (X (k+1)).addr = (X j).addr)
    (from₀ : j ≤ k) (hold : ∀ i, j ≤ i → i ≤ k → X i = X j) :
    Order X Y (unroll X u) r j k L := by
  have age : unroll X u (k+1) =
      unroll X u j + offset (X j).age (X (k+1)).age := by
    rw [unroll,unroll_hold from₀ hold,hold _ from₀ le_rfl]
  cases h with
  | sync m p l r b a =>
    refine .sync m p l r b ?_
    rw [age,a,Fifteen.adjusted]
    cases (X j).raise <;> rfl
  | march c p l r adj due a clear =>
    exact .advance p c l r adj due (by rw [age,one_step a]) clear
  | finish last reset color side clear =>
    refine .finish last reset color (by rw [age,(Fifteen.cut_offset last reset).1]) ?_ clear
    exact fun m => reset_link placed e live color reset (side m)

/-- An observed column over a finite ordered set of actual switches.
Only a change of age needs a write. The observation may persist over
up to L intervening calls of the other column. -/
structure CheckedColumn (X Y : ℕ → Marked s) (r : Bool) (L n : ℕ) : Prop where
  fixed : ∀ k, k < n → (X (k+1)).addr = (X k).addr
  call : ∀ k, k < n → (X (k+1)).age ≠ (X k).age → ∃ j, j ≤ k ∧ k ≤ j+L ∧
    (∀ i, j ≤ i → i ≤ k → X i = X j) ∧ CheckedWrite X Y r j k L

/-- The finite checked column supplies a complete measured writer
history for arbitrary integer representatives of the initial ages. -/
theorem CheckedColumn.readout {v : ℤ} (h : CheckedColumn X Y r L n)
    (m : ∀ i ≤ n, Matched (X i).toCell (Y i).toCell r)
    (p : represents (X 0).toCell u) (q : represents (Y 0).toCell v) :
    Heard X Y (unroll X u) (unroll Y v) r L n := by
  refine ⟨m,fun i _ => ⟨residue p i,residue q i⟩,?_⟩
  intro k kn w
  have moved : (X (k+1)).age ≠ (X k).age := by
    intro a
    apply w
    unfold levels height centerDist
    rw [h.fixed k kn,unroll,a,(offset_zero _ _).mpr rfl,add_zero]
  obtain ⟨j,b,l,same,t⟩ := h.call k kn moved
  have e := h.fixed k kn
  rw [same _ b le_rfl] at e
  refine ⟨j,b,l,fun i f g => ⟨same _ f g,unroll_hold f
    (fun w a z => same w a (z.trans g))⟩,e,?_⟩
  exact t.order (m _ (b.trans kn.le)) (m _ kn).this.1 e b same

/-- The two checked physical columns are all the numerical
writer data needed by the frontier. Initial siblings ensure
the short choice of both integer lifts. -/
theorem from_columns {S D : Type} {A : Fifteen.Scene s S D}
    {o : ℤ} {a t : Time} {w : S → Bool} {d : ℕ → Time}
    (start : d 0 = a) (stop : d n = t) (dates : Monotone d)
    (left : CheckedColumn (logAt A o w d i) (logAt A o w d (i+1)) true L n)
    (right : CheckedColumn (logAt A o w d (i+1)) (logAt A o w d i) false L n)
    (m : ∀ k ≤ n, Matched (row A o (d k) i) (row A o (d k) (i+1)) true)
    (first : joint A o a i) : edgeLog A w o a t i := by
  let x := row A o (d 0) i
  let y := row A o (d 0) (i+1)
  let f := (x.age.val:ℤ)
  have p : represents x f := by simp [represents,f]
  have q := project p y
  have rev (k : ℕ) (l : k ≤ n) :
      Matched (row A o (d k) (i+1)) (row A o (d k) i) false := by
    have z := m k l
    refine ⟨z.that,z.this,?_,z.fit.symm⟩
    rw [z.next]
    simp [sign]
  refine ⟨L,n,d,_,_,start,stop,dates,⟨left.readout m p q,right.readout rev q p⟩,?_⟩
  have j : siblings x y true := by unfold x y; rw [start]; exact first
  have z := abs_le.mp (Fifteen.sibling_offset j)
  have size := Fifteen.long_age s
  rw [unroll,unroll,abs_lt]
  omega

end
end Gacs.Paper.Seventeen
