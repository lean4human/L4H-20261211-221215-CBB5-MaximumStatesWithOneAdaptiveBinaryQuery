import Orthogonality

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset

variable {d : ℕ}

noncomputable def supportBQ (B A : MatBQ d) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter (fun i=>(A*B).col i≠0)

theorem support_nonemptyBQ (B A : MatBQ d) (hB : IsUnit B) (htr : A.trace=1) :
    0 < (supportBQ B A).card := by
  classical
  by_contra! hn
  have z : A*B=0 := by
    ext i j
    have hj : j∉supportBQ B A := by intro hj; have := Finset.card_pos.mpr ⟨j,hj⟩; omega
    have hcol : (A*B).col j=0 := by simpa [supportBQ] using hj
    exact congrFun hcol i
  have a0 : A=0 := hB.isRegular.2 (by simpa using z)
  simp [a0] at htr

theorem support_singleton_conjugateBQ (B A : MatBQ d) (hA : A.IsHermitian) (z : Fin d)
    (h : supportBQ B A={z}) :
    Bᴴ*A*B=(Bᴴ*A*B) z z • Matrix.single z z (1:ℂ) := by
  classical
  have hc : (Bᴴ*A*B).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hA.eq,Matrix.mul_assoc]
  have colzero (j : Fin d) (hj : j≠z) : (Bᴴ*A*B).col j=0 := by
    have hn : j∉supportBQ B A := by simp [h,hj]
    have eq : (A*B).col j=0 := by simpa [supportBQ] using hn
    rw [Matrix.mul_assoc,Matrix.col_mul_eq_mulVec_col,eq,Matrix.mulVec_zero]
  ext i j
  by_cases hj : j=z
  · subst j
    by_cases hi : i=z
    · subst i; simp
    · have hr : (Bᴴ*A*B) z i=0 := congrFun (colzero i hi) z
      have e := congrArg (fun M : MatBQ d=>M i z) hc.eq
      simp [Matrix.conjTranspose_apply,hr] at e
      simpa [Matrix.single_apply,Ne.symm hi] using e.symm
  · have e : (Bᴴ*A*B) i j=0 := congrFun (colzero j hj) i
    simp [Matrix.single_apply,Ne.symm hj,e]

theorem singleton_states_eqBQ (B A C : MatBQ d) (hB : IsUnit B)
    (hA : A.IsHermitian) (hC : C.IsHermitian) (ha : A.trace=1) (hc : C.trace=1)
    (z : Fin d) (hsA : supportBQ B A={z}) (hsC : supportBQ B C={z}) : A=C := by
  classical
  let a := (Bᴴ*A*B) z z
  let c := (Bᴴ*C*B) z z
  have ea := support_singleton_conjugateBQ B A hA z hsA
  have ec := support_singleton_conjugateBQ B C hC z hsC
  change Bᴴ*A*B=a • Matrix.single z z (1:ℂ) at ea
  change Bᴴ*C*B=c • Matrix.single z z (1:ℂ) at ec
  have cancel (X Y : MatBQ d) (h : Bᴴ*X*B=Bᴴ*Y*B) : X=Y := by
    have hB' : IsUnit Bᴴ := (Matrix.isUnit_conjTranspose (A:=B)).mpr hB
    exact hB'.isRegular.1 (hB.isRegular.2 h)
  have cross : c • A=a • C := by
    apply cancel
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,ea,ec,smul_smul,smul_smul,mul_comm c a]
  have e : c=a := by
    have ht := congrArg Matrix.trace cross
    simpa [Matrix.trace_smul,ha,hc] using ht
  have a_ne : a≠0 := by
    intro h
    have az : Bᴴ*A*B=0 := by simpa [h] using ea
    have : A=0 := cancel A 0 (by simpa using az)
    simp [this] at ha
  rw [e] at cross
  exact (smul_right_injective _ a_ne) cross
