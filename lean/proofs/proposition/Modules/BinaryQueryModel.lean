import Target

open scoped BigOperators ComplexOrder
open Matrix Finset

abbrev MatBQ (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def positiveBQ {d : ℕ} (A : MatBQ d) : Prop :=
  A.IsHermitian ∧ ∀ v : Fin d→ℂ, 0≤(∑ i, star (v i)*∑ j, A i j*v j).re

def feasibleBQ (d n : ℕ) : Prop :=
  0<n ∧ ∃ states : Fin n→MatBQ d, Function.Injective states ∧
    (∀ l, positiveBQ (states l) ∧ (states l).trace=1) ∧
    ∃ (m : ℕ) (effects : Fin m→MatBQ d) (candidates : Fin m→Finset (Fin n)),
      0 < m ∧ (∀ z, positiveBQ (effects z)) ∧ (∑ z, effects z)=1 ∧
      ∀ z, (candidates z).card≤2 ∧ ∀ l, l∉candidates z→((states l)*(effects z)).trace.re=0

theorem positiveBQ_iff {d : ℕ} (A : MatBQ d) : positiveBQ A ↔ A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH,h⟩
    refine ⟨hH,?_⟩
    intro v
    have hre := h v
    have hreal : (star v ⬝ᵥ (A *ᵥ v)).im=0 := by
      have hstar : star (star v ⬝ᵥ (A *ᵥ v))=star v ⬝ᵥ (A *ᵥ v) := by
        exact hH.star_dotProduct_mulVec_comm v v
      have him := congrArg Complex.im hstar
      simp at him
      linarith
    exact Complex.nonneg_iff.mpr ⟨hre,hreal.symm⟩
  · rintro ⟨hH,h⟩
    exact ⟨hH,fun v=>(Complex.nonneg_iff.mp (h v)).1⟩
