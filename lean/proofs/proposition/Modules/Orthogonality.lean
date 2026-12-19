import BinaryQueryModel

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

variable {d : ℕ}

/-- Zero probability of a positive effect implies that the state annihilates
every column of that effect. -/
theorem psd_trace_zero_mulBQ (A B : MatBQ d) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (A*B).trace.re=0) : A*B=0 := by
  obtain ⟨P,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨Q,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  change ((Pᴴ*P)*(Qᴴ*Q)).trace.re=0 at h
  change (Pᴴ*P)*(Qᴴ*Q)=0
  let R := P*Qᴴ
  have eq : (Rᴴ*R).trace = ((Pᴴ*P)*(Qᴴ*Q)).trace := by
    unfold R
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rw [show (Q*Pᴴ)*(P*Qᴴ)=Q*((Pᴴ*P)*Qᴴ) by noncomm_ring]
    rw [Matrix.trace_mul_comm]
    congr 1
    noncomm_ring
  have hzero : (Rᴴ*R).trace=0 := by
    have hp := (Matrix.posSemidef_conjTranspose_mul_self R).trace_nonneg
    have hre : (Rᴴ*R).trace.re=0 := by rwa [eq]
    apply Complex.ext
    · simpa using hre
    · simpa using (Complex.nonneg_iff.mp hp).2.symm
  have rzero := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hzero
  change P*Qᴴ=0 at rzero
  rw [show (Pᴴ*P)*(Qᴴ*Q)=Pᴴ*((P*Qᴴ)*Q) by noncomm_ring,rzero,zero_mul,mul_zero]
