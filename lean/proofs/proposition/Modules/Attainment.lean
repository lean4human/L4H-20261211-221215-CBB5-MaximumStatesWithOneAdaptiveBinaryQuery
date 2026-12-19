import BinaryQueryModel

open scoped BigOperators ComplexOrder
open Matrix Finset

variable {d : ℕ}

noncomputable def weightBQ (l : Fin (d+d/2)) (i : Fin d) : ℂ :=
  if l.val<d then (if i.val=l.val then 1 else 0)
  else (if i.val/2=l.val-d then 1/2 else 0)

noncomputable def stateBQ (l : Fin (d+d/2)) : MatBQ d := Matrix.diagonal (weightBQ l)

theorem weight_positiveBQ (l : Fin (d+d/2)) (i : Fin d) : 0≤weightBQ l i := by
  unfold weightBQ
  split <;> split <;> apply Complex.nonneg_iff.mpr <;> norm_num

theorem state_positiveBQ (l : Fin (d+d/2)) : positiveBQ (stateBQ l) :=
  (positiveBQ_iff _).mpr (Matrix.PosSemidef.diagonal (fun i=>weight_positiveBQ l i))

theorem state_traceBQ (l : Fin (d+d/2)) : (stateBQ l).trace=1 := by
  classical
  rw [stateBQ,Matrix.trace_diagonal]
  unfold weightBQ
  by_cases h : l.val<d
  · let i : Fin d := ⟨l.val,h⟩
    simp only [if_pos h]
    have eq : (fun j : Fin d => if j.val=l.val then (1:ℂ) else 0)=
        fun j=>if j=i then 1 else 0 := by
      funext j
      congr 1
      apply propext
      change j.val=i.val ↔ j=i
      exact Fin.ext_iff.symm
    rw [eq]
    simp
  · let a : Fin d := ⟨2*(l.val-d),by have := l.isLt; omega⟩
    let b : Fin d := ⟨2*(l.val-d)+1,by have := l.isLt; omega⟩
    have hab : a≠b := by intro h; have e := congrArg Fin.val h; dsimp [a,b] at e; omega
    simp only [if_neg h]
    have eq : (fun i : Fin d=>if i.val/2=l.val-d then (1:ℂ)/2 else 0)=
        fun i=>if i∈({a,b}:Finset (Fin d)) then 1/2 else 0 := by
      funext i
      congr 1
      apply propext
      simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
      dsimp [a,b]
      omega
    rw [eq,←Finset.sum_filter]
    have eqF : (Finset.univ.filter (fun i : Fin d=>i∈({a,b}:Finset (Fin d))))={a,b} := by ext; simp
    rw [eqF]
    simp [hab]

theorem state_injectiveBQ : Function.Injective (stateBQ (d:=d)) := by
  classical
  intro l l' heq
  have eq (i : Fin d) : weightBQ l i=weightBQ l' i := by
    have h := congrArg (fun A : MatBQ d=>A i i) heq
    simpa [stateBQ] using h
  by_cases h : l.val<d <;> by_cases h' : l'.val<d
  · let i : Fin d := ⟨l.val,h⟩
    have e := eq i
    simp only [weightBQ,if_pos h,if_pos h',show i.val=l.val from rfl,if_true] at e
    by_contra hn
    have hn' : i.val≠l'.val := fun u=>hn (Fin.ext u)
    exact hn (Fin.ext (by simpa using e))
  · let i : Fin d := ⟨l.val,h⟩
    have e := eq i
    simp only [weightBQ,if_pos h,if_neg h',show i.val=l.val from rfl,if_true] at e
    split at e <;> norm_num at e
  · let i : Fin d := ⟨l'.val,h'⟩
    have e := eq i
    simp only [weightBQ,if_neg h,if_pos h',show i.val=l'.val from rfl,if_true] at e
    split at e <;> norm_num at e
  · let i : Fin d := ⟨2*(l.val-d),by have := l.isLt; omega⟩
    have e := eq i
    have hd : i.val/2=l.val-d := by dsimp [i]; omega
    simp only [weightBQ,if_neg h,if_neg h',hd,if_true] at e
    by_cases h'' : l.val-d=l'.val-d
    · exact Fin.ext (by omega)
    · simp [h''] at e

noncomputable def basisEffectBQ (z : Fin d) : MatBQ d :=
  Matrix.diagonal (fun i=>if i=z then 1 else 0)

theorem basisEffect_posBQ (z : Fin d) : positiveBQ (basisEffectBQ z) := by
  apply (positiveBQ_iff _).mpr
  apply Matrix.PosSemidef.diagonal
  intro i
  change 0 ≤ (if i=z then (1:ℂ) else 0)
  split <;> apply Complex.nonneg_iff.mpr <;> norm_num

theorem basisEffect_sumBQ : (∑ z : Fin d, basisEffectBQ z)=1 := by
  classical
  ext i j
  by_cases h : i=j
  · subst j; simp [basisEffectBQ,Matrix.sum_apply]
  · simp [basisEffectBQ,Matrix.sum_apply,Matrix.diagonal_apply_ne _ h,h]

noncomputable def labelsBQ (z : Fin d) : Finset (Fin (d+d/2)) :=
  Finset.univ.filter (fun l=>weightBQ l z≠0)

theorem labels_capBQ (z : Fin d) : (labelsBQ z).card≤2 := by
  classical
  let f (l : {l // l∈labelsBQ z}) : Fin 2 := if l.val.val<d then 0 else 1
  have hSupport (l : {l // l∈labelsBQ z}) :
      (l.val.val<d ∧ z.val=l.val.val) ∨ (¬l.val.val<d ∧ z.val/2=l.val.val-d) := by
    have h := (Finset.mem_filter.mp l.prop).2
    unfold weightBQ at h
    split at h
    · rename_i hbase
      left; refine ⟨hbase,?_⟩
      by_contra hn
      simp [hn] at h
    · rename_i hbase
      right; refine ⟨hbase,?_⟩
      by_contra hn
      simp [hn] at h
  have inj : Function.Injective f := by
    intro l l' h
    apply Subtype.ext
    apply Fin.ext
    rcases hSupport l with ⟨ha,ea⟩|⟨ha,ea⟩ <;>
      rcases hSupport l' with ⟨hb,eb⟩|⟨hb,eb⟩
    · omega
    · simp [f,ha,hb] at h
    · simp [f,ha,hb] at h
    · omega
  simpa using Fintype.card_le_of_injective f inj

theorem label_outside_traceBQ (z : Fin d) (l : Fin (d+d/2)) (h : l∉labelsBQ z) :
    ((stateBQ l)*(basisEffectBQ z)).trace.re=0 := by
  classical
  have hz : weightBQ l z=0 := by simpa [labelsBQ] using h
  rw [stateBQ,basisEffectBQ,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp [mul_ite,hz]

theorem attainableBQ (hd : 0<d) : feasibleBQ d (3*d/2) := by
  have eq : 3*d/2=d+d/2 := by omega
  rw [eq]
  exact ⟨by omega,stateBQ,state_injectiveBQ,fun l=>⟨state_positiveBQ l,state_traceBQ l⟩,
    d,basisEffectBQ,labelsBQ,hd,basisEffect_posBQ,basisEffect_sumBQ,
    fun z=>⟨labels_capBQ z,fun l h=>label_outside_traceBQ z l h⟩⟩
