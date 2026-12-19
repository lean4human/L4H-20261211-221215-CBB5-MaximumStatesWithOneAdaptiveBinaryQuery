import Target
import Attainment
import CandidateCounting
import MeasurementBasis
import SingletonStates

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset

theorem upperBQ (d n : ℕ) (hf : feasibleBQ d n) : n≤3*d/2 := by
  classical
  obtain ⟨hn,states,hInj,hStates,m,effects,candidates,hm,hPos,hSum,hCand⟩ := hf
  obtain ⟨B,hB,hCols⟩ := measurement_basisBQ effects hSum
  apply binary_candidate_count (fun l=>supportBQ B (states l))
  · intro l
    exact support_nonemptyBQ B (states l) hB (hStates l).2
  · intro i
    obtain ⟨z,j,he⟩ := hCols i
    have sub : (Finset.univ.filter (fun l=>i∈supportBQ B (states l))) ⊆ candidates z := by
      intro l hl
      by_contra hn
      have hz := (hCand z).2 l hn
      have eq := psd_trace_zero_mulBQ (states l) (effects z)
        ((positiveBQ_iff _).mp (hStates l).1) ((positiveBQ_iff _).mp (hPos z)) hz
      have col : (states l*B).col i=0 := by
        rw [Matrix.col_mul_eq_mulVec_col,he,←Matrix.col_mul_eq_mulVec_col,eq]
        rfl
      have notzero := (Finset.mem_filter.mp (show i∈supportBQ B (states l) from (Finset.mem_filter.mp hl).2)).2
      exact notzero col
    exact (Finset.card_le_card sub).trans (hCand z).1
  · intro a b z ha hb
    apply hInj
    exact singleton_states_eqBQ B (states a) (states b) hB
      (hStates a).1.1 (hStates b).1.1 (hStates a).2 (hStates b).2 z ha hb

theorem targetBQ_iff : wishpool_target_prop ↔
    ∀ d, 0<d → feasibleBQ d (3*d/2) ∧ ∀ n, feasibleBQ d n→n≤3*d/2 := by
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  apply targetBQ_iff.mpr
  intro d hd
  exact ⟨attainableBQ hd,fun n h=>upperBQ d n h⟩
