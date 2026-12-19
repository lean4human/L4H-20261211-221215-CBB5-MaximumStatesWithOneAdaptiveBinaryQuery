import Orthogonality

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset

variable {d m : ℕ}

/-- The columns of all POVM effects span the full space because the
effects sum to the identity. -/
theorem effects_spanBQ (effects : Fin m→MatBQ d) (hsum : (∑ z, effects z)=1) :
    Submodule.span ℂ {v : Fin d→ℂ | ∃ z j, v=(effects z).col j}=⊤ := by
  classical
  let S := Submodule.span ℂ {v : Fin d→ℂ | ∃ z j, v=(effects z).col j}
  have hsingle (j : Fin d) : Pi.single j (1:ℂ)∈S := by
    have hmem : (∑ z : Fin m, (effects z).col j)∈S :=
      S.sum_mem (fun z _=>Submodule.subset_span ⟨z,j,rfl⟩)
    have eq : (∑ z : Fin m, (effects z).col j)=Pi.single j (1:ℂ) := by
      ext i
      have e := congrArg (fun A : MatBQ d=>A i j) hsum
      simpa [Matrix.col,Matrix.sum_apply,Matrix.one_apply,Pi.single_apply,eq_comm] using e
    rwa [eq] at hmem
  apply top_unique
  intro v _
  change v∈S
  have h : ∑ j : Fin d, v j • Pi.single j (1:ℂ)=v := by
    ext i
    simp [Pi.single_apply,Pi.smul_apply,eq_comm]
  rw [←h]
  exact S.sum_mem (fun j _=>S.smul_mem _ (hsingle j))

theorem measurement_basisBQ (effects : Fin m→MatBQ d) (hsum : (∑ z, effects z)=1) :
    ∃ B : MatBQ d, IsUnit B ∧ ∀ i, ∃ z j, B.col i=(effects z).col j := by
  classical
  let S : Set (Fin d→ℂ) := {v | ∃ z j, v=(effects z).col j}
  have htop : Submodule.span ℂ S=⊤ := effects_spanBQ effects hsum
  obtain ⟨f,hf,hs,hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  have hd : Module.finrank ℂ (Submodule.span ℂ S)=d := by rw [htop,finrank_top]; simp
  let g : Fin d→(Fin d→ℂ) := f ∘ (finCongr hd).symm
  have hg : LinearIndependent ℂ g := hlin.comp _ (finCongr hd).symm.injective
  let B : MatBQ d := Matrix.of (fun i j=>g j i)
  have hb : B.col=g := rfl
  refine ⟨B,Matrix.linearIndependent_col_iff_isUnit.mp (hb.symm ▸ hg),?_⟩
  intro i
  rw [hb]
  exact hf _
