import BinaryQueryModel

open Finset

/-- At most two labels per basis coordinate, and at most one singleton
label per coordinate, imply the 3d/2 bound. -/
theorem binary_candidate_count {d n : ℕ} (support : Fin n→Finset (Fin d))
    (hNonempty : ∀ l, 0<(support l).card)
    (hCap : ∀ z, (Finset.univ.filter (fun l=>z∈support l)).card≤2)
    (hUnique : ∀ a b : Fin n, ∀ z, support a={z} → support b={z} → a=b) :
    n≤3*d/2 := by
  classical
  let singletons := Finset.univ.filter (fun l=> (support l).card=1)
  have hSingleton : singletons.card≤d := by
    have hExist (a : {a // a∈singletons}) : ∃ z, support a.val={z} :=
      Finset.card_eq_one.mp (Finset.mem_filter.mp a.prop).2
    let f (a : {a // a∈singletons}) := Classical.choose (hExist a)
    have hf : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      exact hUnique a.val b.val (f a) (Classical.choose_spec (hExist a))
        (by simpa only [h] using Classical.choose_spec (hExist b))
    have h := Fintype.card_le_of_injective f hf
    simpa using h
  have total : (∑ l, (support l).card)≤2*d := by
    have eq : (∑ l, (support l).card)=
        ∑ z : Fin d, (Finset.univ.filter (fun l=>z∈support l)).card := by
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.sum_filter]
      simp
    rw [eq]
    exact (Finset.sum_le_sum fun z _=>hCap z).trans (by simp [Nat.mul_comm])
  have lower : 2*n≤(∑ l, (support l).card)+singletons.card := by
    have h (l : Fin n) : 2≤(support l).card+(if l∈singletons then 1 else 0) := by
      by_cases hl : l∈singletons
      · simp [singletons] at hl
        simp [hl,singletons]
      · have hn : (support l).card≠1 := by simpa [singletons] using hl
        simp only [if_neg hl,add_zero]
        have := hNonempty l
        omega
    have s := Finset.sum_le_sum (fun l (_ : l∈(Finset.univ : Finset (Fin n)))=>h l)
    rw [Finset.sum_add_distrib] at s
    have eq : (∑ l : Fin n, if l∈singletons then 1 else 0) = singletons.card := by
      rw [← Finset.sum_filter]
      simp
    rw [eq] at s
    simpa [Nat.mul_comm] using s
  omega
