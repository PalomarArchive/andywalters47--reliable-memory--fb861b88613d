module

public import Estuary23.SealVote23
public import Dry21.Result

/-! For the ordinary case keep the actual vote and bank alongside the physical print. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

/-- Without damage no column is lost. -/
theorem clearLetters {g : Goal} {j : MachineStage g} {o : ℤ} {b : Bool} {u v₀ h : Time}
    (row : Studio j o u v₀ b) (timing : Two (a:=Ribbon.receiver305 g) j o u v₀)
    (dry : Intact (a:=Ribbon.receiver305 g) j o v₀ h) (scar : Fin 2 → ℕ) :
    WorkBand.Cycle.Shelter.Duet.Letters (g:=g) j o h (inkAt j o v₀) scar := by
  intro f _ k i
  let a := Ribbon.receiver305 g
  have site : i < j.s.Q := Scalar.inside a.scale f k
  have mark := (row.live v₀ ⟨row.inside.le,le_rfl⟩ i site).1
  have path : Span (a:=a) j (Splice.pitch j o i) v₀ h :=
    ⟨dry.range,dry.held i site,dry.seen i site,fun t span =>
      (dry.whole row span site).early (span.2.trans_lt dry.soon)⟩
  exact (relay a j path mark.former (row.high i site) (Scalar.rail j.s f)).trans (dated a j row timing f k)

theorem ordinary_sealed {g : Goal} {j : MachineStage g} (init : j.startBirth) (e : j.New)
    (ordinary : Ordinary g j e.x e.v) : sealedRead (g:=g) j e := by
  let o := e.x
  let h := e.v
  have row : cohort j.r j.h o h := e.cap.1.2.2
  have c : ClearHistory j o h := ordinary.1
  have body : FreshBody j o h := ordinary.2
  let a := Ribbon.receiver305 g
  have funds := Gap15.affordable (s:=j.s)
    (Stage.Pending.room_of_width j.s a.margins.smallGap)
  have size := (stages j.s).1
  have mark : (j.data o h).kind = .member := by
    have old : (j.data (Nineteen.place j.s o 0) h).kind = .member :=
      (row.2 0 (show 0 < j.s.Q by omega)).2
    simpa only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero] using old
  have lag : 1200*(j.s.Q:Time)*j.s.high < h := by
    by_contra! small
    have early := c.tooSoon funds init le_rfl small (by rw [mark];decide)
    exact Kind.noConfusion (mark.symm.trans early.1)
  obtain ⟨v,w,win⟩ := dates j.s lag
  obtain ⟨d,done⟩ := win.writer (a:=a) c body funds row
  have wh := le_self_add.trans win.berth.le
  have past : v+j.s.high < w :=
    lt_of_le_of_lt (add_le_add_right (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 267)) _) win.back
  obtain ⟨u,record⟩ := c.record funds init wh past done
  have ok : Checkpoints j o u w := by
    intro start t opens paid ends
    have units : (1:Time) ≤ j.s.Q := by exact_mod_cast (show 1 ≤ j.s.Q by omega)
    apply c.strip (ends.trans wh) (record.floor.trans opens)
    rw [←paid]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      ((by norm_num : (268:Time) ≤ 10000000).trans
        (le_mul_of_one_le_right zero_le units)) zero_le) _
  intro scar _
  have code := clearLetters record (two a j record funds ok) (win.intact c body) scar
  have eq : e.read = _ := code.word
  refine ⟨?_,_,code⟩
  intro x b owner
  have near : b ≤ w+500050*halfRead j.s := by
    apply owner.2.1.trans
    change h ≤ _
    rw [← win.berth,mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  refine ⟨v,w,wh,near,win.back,?_⟩
  have survey := c.strip le_rfl win.floor win.scope
  intro i on
  obtain ⟨col,view⟩ := survey.site (l:=(i:ℤ)) (by unfold innerAddr;omega)
  exact ⟨(done i on).1.1,col.short wh,fun t ht => view t ⟨ht.1,ht.2.trans wh⟩,wh.trans win.scope⟩

theorem read_receipt (rest : RestrictedLateRest) (g : Goal) (j : MachineStage g)
    (init : j.startBirth) (seen : WorkBand.Cycle.MailTime.seen g j) (e : j.New) :
    sealedRead (g:=g) j e := by
  by_cases ordinary : Ordinary g j e.x e.v
  · exact ordinary_sealed init e ordinary
  exact rest g j init seen e ordinary (dry_exclusion g j init seen e)

end
end Gacs.Paper.Frontier.Cradle.Glass
