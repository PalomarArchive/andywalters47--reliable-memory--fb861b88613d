module

public import Gacs.Paper.Frontier.RelayOut

/-! §19.3. Read any output after the return wave. An interval
of at most a quarter of the row cannot meet two sources. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.RelayVote
open Twelve

theorem spread : SpreadGoal := by
  intro q x y τ big a i n v inside atN enough stop
  have mq : mid q = (q+1)/2 := rfl
  have lq : left q = q/4 := rfl
  have rq : right q = (3*q+3)/4 := rfl
  have t := a.output big inside atN (by unfold Passage.returned;split_ifs <;> omega) stop
  refine ⟨t,?_⟩
  intro b start len short clean
  obtain ⟨l,c,r,hl,hc,hr,w⟩ := t
  rw [w]
  by_cases hit : mid q < start ∨ start+len ≤ mid q
  · have u := clean _ _ _ hc hit
    by_cases ok : left q < start ∨ start+len ≤ left q
    · rw [u,clean _ _ _ hl ok]; cases b <;> simp [majority]
    rw [u,clean _ _ _ hr (by omega)]; cases b <;> simp [majority]
  rw [clean _ _ _ hl (by omega),clean _ _ _ hr (by omega)]
  cases b <;> simp [majority]

end Gacs.Paper.Uniform.Live.RelayVote
