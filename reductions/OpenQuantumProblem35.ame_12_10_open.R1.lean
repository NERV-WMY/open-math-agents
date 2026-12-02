import FormalConjectures.OpenQuantumProblems.«35»

/-! # A graph-phase reduction for twelve ten-level parties

The first step asks for binary amplitude families solving 25 weighted Gram identities per cut.
The second asks for the quinary realization of the prescribed phases by Weyl matrices.
The common branch coefficient is 1/5.
-/

open OpenQuantumProblem35
open scoped BigOperators

namespace OMA.R_OpenQuantumProblem35_ame_12_10_open_R1

/-- A symmetric five-level graph, two label columns and binary amplitudes satisfying the
prescribed twisted Gram sums for all balanced cuts. -/
def H1 : Prop :=
  ∃ (Γ : Matrix (Fin 12) (Fin 12) (ZMod 5)) (L : Matrix (Fin 12) (Fin 2) (ZMod 5))
    (B : (Fin 2 → ZMod 5) → Config 12 2 → ℂ),
    let A (π : Equiv.Perm (Fin 12)) (i : Fin 6) := π.symm (leftIndex (by decide : 6 ≤ 12) i)
    let D (π : Equiv.Perm (Fin 12)) (i : Fin 6) := π.symm (rightIndex (by decide : 6 ≤ 12) i)
    let C (π : Equiv.Perm (Fin 12)) := Γ.submatrix (A π) (D π)
    let K (π : Equiv.Perm (Fin 12)) :=
      (L.submatrix (A π) id).transpose * ((C π)⁻¹).transpose * L.submatrix (D π) id
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
    let phase (π : Equiv.Perm (Fin 12)) (h t : Fin 2 → ZMod 5) :=
      ω ^ (-dotProduct t ((K π).mulVec h)).val
    let cut {d : ℕ} (π : Equiv.Perm (Fin 12)) (b : Config 12 d → ℂ) :
        Matrix (Config 6 d) (Config 6 d) ℂ :=
      fun x z => b (permuteConfig π (combineFirst (n := 12) 6 (by decide) x z))
    Γ.IsSymm ∧ (∀ π, (C π).det ≠ 0) ∧
      ∀ π h, (∑ t : Fin 2 → ZMod 5, phase π h t •
          (cut π (B (h + t)) * (cut π (B t)).conjTranspose)) =
        if h = 0 then ((25 : ℂ) / 64) • (1 : Matrix (Config 6 2) (Config 6 2) ℂ) else 0

/-- On every graph with invertible cross blocks, realize the prescribed phases by quinary
branch Gram matrices. Each cut operator is a phase times a shift and a modulation. -/
def H2 : Prop :=
  ∀ (Γ : Matrix (Fin 12) (Fin 12) (ZMod 5)) (L : Matrix (Fin 12) (Fin 2) (ZMod 5)),
    let A (π : Equiv.Perm (Fin 12)) (i : Fin 6) := π.symm (leftIndex (by decide : 6 ≤ 12) i)
    let D (π : Equiv.Perm (Fin 12)) (i : Fin 6) := π.symm (rightIndex (by decide : 6 ≤ 12) i)
    let C (π : Equiv.Perm (Fin 12)) := Γ.submatrix (A π) (D π)
    let K (π : Equiv.Perm (Fin 12)) :=
      (L.submatrix (A π) id).transpose * ((C π)⁻¹).transpose * L.submatrix (D π) id
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
    let phase (π : Equiv.Perm (Fin 12)) (h t : Fin 2 → ZMod 5) :=
      ω ^ (-dotProduct t ((K π).mulVec h)).val
    let cut {d : ℕ} (π : Equiv.Perm (Fin 12)) (b : Config 12 d → ℂ) :
        Matrix (Config 6 d) (Config 6 d) ℂ :=
      fun x z => b (permuteConfig π (combineFirst (n := 12) 6 (by decide) x z))
    Γ.IsSymm → (∀ π, (C π).det ≠ 0) →
      ∃ (Q : (Fin 2 → ZMod 5) → Config 12 5 → ℂ)
        (W : Equiv.Perm (Fin 12) → (Fin 2 → ZMod 5) → Matrix (Config 6 5) (Config 6 5) ℂ),
        (∀ π h, ∃ (r : ZMod 5) (a v : Fin 6 → ZMod 5), ∀ x y : Config 6 5,
          let X : Fin 6 → ZMod 5 := fun k => ((x k).val : ZMod 5)
          let Y : Fin 6 → ZMod 5 := fun k => ((y k).val : ZMod 5)
          W π h x y = if X = Y + a then ω ^ (r + dotProduct v X).val else 0) ∧
        (∀ π, W π 0 = 1) ∧
        ∀ π h t, cut π (Q (h + t)) * (cut π (Q t)).conjTranspose =
          (phase π h t / 15625) • W π h

section Recombination

private theorem separated_gram {S I J : Type*} [Fintype S] [Fintype I] [Fintype J]
    (a c : S → I → ℂ) (b d : S → J → ℂ) :
    (∑ z : I × J, (∑ s, a s z.1 * b s z.2) * star (∑ t, c t z.1 * d t z.2)) =
      ∑ s, ∑ t, (∑ i, a s i * star (c t i)) * ∑ j, b s j * star (d t j) := by
  let f (z : I × J) (p : S × S) :=
    (a p.1 z.1 * star (c p.2 z.1)) * (b p.1 z.2 * star (d p.2 z.2))
  calc
    _ = ∑ z, ∑ p, f z p := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Fintype.sum_prod_type, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [f, star_mul]
      ring
    _ = ∑ p, ∑ z, f z p := Finset.sum_comm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [f, Finset.mul_sum]

private theorem scaled_product (a b : ℂ) :
    ((5 : ℂ)⁻¹ * a) * star ((5 : ℂ)⁻¹ * b) = (25 : ℂ)⁻¹ * (a * star b) := by
  simp only [star_mul, star_inv₀, star_ofNat]
  ring

private theorem normalized_of_mixed (ψ : StateVector 12 10)
    (h : HasMaximallyMixedFirstReduction 6 (by decide) ψ) : IsNormalized ψ := by
  classical
  let joinHalves {d : ℕ} (x z : (Config 6 d)) : Config 12 d :=
    combineFirst (n := 12) 6 (by decide) x z
  let halvesEquiv (d : ℕ) : (Config 6 d) × (Config 6 d) ≃ Config 12 d := {
    toFun p := joinHalves p.1 p.2
    invFun w := (fun i => w (leftIndex (n := 12) (by decide : 6 ≤ 12) i),
      fun i => w (rightIndex (n := 12) (by decide : 6 ≤ 12) i))
    left_inv p := by
      apply Prod.ext <;> funext i <;> simp [joinHalves]
    right_inv w := by
      funext i
      simp only [joinHalves, combineFirst]
      split
      · rfl
      · rename_i h
        apply congrArg w
        apply Fin.ext
        simp only [rightIndex]
        omega }
  have diag (x : (Config 6 10)) : (∑ z : (Config 6 10), ψ (joinHalves x z) * star (ψ (joinHalves x z))) =
      (1000000 : ℂ)⁻¹ := by
    have hx := congrFun (congrFun h x) x
    rw [maximallyMixed_apply, if_pos rfl, card_config] at hx
    change _ = (1000000 : ℂ)⁻¹ at hx
    exact hx
  have total : (∑ w : Config 12 10, ψ w * star (ψ w)) = 1 := by
    calc
      _ = ∑ p : (Config 6 10) × (Config 6 10), ψ (halvesEquiv 10 p) * star (ψ (halvesEquiv 10 p)) :=
        ((halvesEquiv 10).sum_comp fun w => ψ w * star (ψ w)).symm
      _ = ∑ x : (Config 6 10), ∑ z : (Config 6 10), ψ (joinHalves x z) * star (ψ (joinHalves x z)) :=
        Fintype.sum_prod_type _
      _ = 1 := by simp_rw [diag]; norm_num [card_config]
  apply (isNormalized_iff_norm_sq_eq_one ψ).2
  rw [EuclideanSpace.norm_sq_eq]
  simp only [RCLike.star_def, RCLike.mul_conj] at total
  apply Complex.ofReal_injective
  push_cast
  exact total

private theorem sum_by_displacement (f : (Fin 2 → ZMod 5) → (Fin 2 → ZMod 5) → ℂ) :
    (∑ s, ∑ t, f s t) = ∑ h, ∑ t, f (h + t) t := by
  calc
    _ = ∑ t, ∑ s, f s t := Finset.sum_comm
    _ = ∑ t, ∑ h, f (h + t) t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      exact (Equiv.sum_comp (Equiv.addRight t) (fun s => f s t)).symm
    _ = _ := Finset.sum_comm

private theorem recombine
    (B : (Fin 2 → ZMod 5) → Config 12 2 → ℂ) (Q : (Fin 2 → ZMod 5) → Config 12 5 → ℂ)
    (phase : Equiv.Perm (Fin 12) → (Fin 2 → ZMod 5) → (Fin 2 → ZMod 5) → ℂ)
    (W : Equiv.Perm (Fin 12) → (Fin 2 → ZMod 5) → Matrix (Config 6 5) (Config 6 5) ℂ) :
    let cut {d : ℕ} (π : Equiv.Perm (Fin 12)) (b : Config 12 d → ℂ) :
        Matrix (Config 6 d) (Config 6 d) ℂ :=
      fun x z => b (permuteConfig π (combineFirst (n := 12) 6 (by decide) x z))
    (∀ π h t, cut π (Q (h + t)) * (cut π (Q t)).conjTranspose = (phase π h t / 15625) • W π h) →
    (∀ π, W π 0 = 1) →
    (∀ π h, (∑ t, phase π h t • (cut π (B (h + t)) * (cut π (B t)).conjTranspose)) =
      if h = 0 then ((25 : ℂ) / 64) • (1 : Matrix (Config 6 2) (Config 6 2) ℂ) else 0) →
    ExistsAME 12 10 := by
  intro cut hQ hW hB
  let splitDigits (n : ℕ) : Config n 10 ≃ Config n 2 × Config n 5 :=
    (Equiv.piCongrRight fun _ : Fin n => (finProdFinEquiv (m := 2) (n := 5)).symm).trans
      (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) (fun _ => Fin 5))
  let joinHalves {d : ℕ} (x z : (Config 6 d)) : Config 12 d :=
    combineFirst (n := 12) 6 (by decide) x z
  have map_permuted_halves {d e : ℕ} (f : Fin d → Fin e)
      (π : (Equiv.Perm (Fin 12))) (x z : (Config 6 d)) :
      f ∘ permuteConfig π (joinHalves x z) =
        permuteConfig π (joinHalves (f ∘ x) (f ∘ z)) := by
    funext i
    simp only [Function.comp_apply, permuteConfig, joinHalves, combineFirst]
    split <;> rfl

  have split_permuted_halves (π : (Equiv.Perm (Fin 12))) (x z : (Config 6 10)) :
      splitDigits 12 (permuteConfig π (joinHalves x z)) =
        (permuteConfig π (joinHalves (splitDigits 6 x).1 (splitDigits 6 z).1),
         permuteConfig π (joinHalves (splitDigits 6 x).2 (splitDigits 6 z).2)) := by
    apply Prod.ext
    · exact map_permuted_halves (fun i => ((finProdFinEquiv (m := 2) (n := 5)).symm i).1) π x z
    · exact map_permuted_halves (fun i => ((finProdFinEquiv (m := 2) (n := 5)).symm i).2) π x z
  let ψ : StateVector 12 10 := mkStateVector fun x =>
    (5 : ℂ)⁻¹ * ∑ s, B s (splitDigits 12 x).1 * Q s (splitDigits 12 x).2
  let raw (π : Equiv.Perm (Fin 12)) (x z : Config 6 2 × Config 6 5) :=
    ∑ s, cut π (B s) x.1 z.1 * cut π (Q s) x.2 z.2
  let gram {d : ℕ} (a : (Fin 2 → ZMod 5) → Config 12 d → ℂ) (π : Equiv.Perm (Fin 12))
      (s t : Fin 2 → ZMod 5) := cut π (a s) * (cut π (a t)).conjTranspose
  change ∀ π h t, gram Q π (h + t) t = (phase π h t / 15625) • W π h at hQ
  change ∀ π h, (∑ t, phase π h t • gram B π (h + t) t) =
    if h = 0 then ((25 : ℂ) / 64) • (1 : Matrix (Config 6 2) (Config 6 2) ℂ) else 0 at hB
  let gramSum (π : Equiv.Perm (Fin 12)) (x y : Config 6 2 × Config 6 5) :=
    ∑ s, ∑ t, gram B π s t x.1 y.1 * gram Q π s t x.2 y.2
  have entry (π : Equiv.Perm (Fin 12)) (x z : Config 6 10) :
      permuteState π ψ (joinHalves x z) = (5 : ℂ)⁻¹ * raw π (splitDigits 6 x) (splitDigits 6 z) := by
    simp only [permuteState_apply, ψ, split_permuted_halves]
    rfl
  have reduced (π : Equiv.Perm (Fin 12)) (x y : Config 6 10) :
      reducedDensityFirst 6 (by decide) (permuteState π ψ) x y =
        (25 : ℂ)⁻¹ * gramSum π (splitDigits 6 x) (splitDigits 6 y) := by
    change (∑ z : Config 6 10, permuteState π ψ (joinHalves x z) *
      star (permuteState π ψ (joinHalves y z))) = _
    simp_rw [entry, scaled_product]
    rw [← Finset.mul_sum]
    apply congrArg ((25 : ℂ)⁻¹ * ·)
    let X := splitDigits 6 x
    let Y := splitDigits 6 y
    calc
      _ = ∑ z : Config 6 2 × Config 6 5, raw π X z * star (raw π Y z) :=
        (splitDigits 6).sum_comp (fun z => raw π X z * star (raw π Y z))
      _ = _ := by
        simpa only [raw, gramSum, gram, Matrix.mul_apply, Matrix.conjTranspose_apply]
          using separated_gram (fun s i => cut π (B s) X.1 i) (fun t i => cut π (B t) Y.1 i)
            (fun s j => cut π (Q s) X.2 j) (fun t j => cut π (Q t) Y.2 j)
  have balanced (π : Equiv.Perm (Fin 12)) (x y : Config 6 2 × Config 6 5) :
      gramSum π x y = if x = y then (40000 : ℂ)⁻¹ else 0 := by
    rcases x with ⟨i, u⟩
    rcases y with ⟨j, v⟩
    have binaryRow (h : (Fin 2 → ZMod 5)) :
        (∑ t : (Fin 2 → ZMod 5), phase π h t * gram B π (h + t) t i j) =
          if h = 0 then (25 / 64 : ℂ) * (1 : Matrix ((Config 6 2)) ((Config 6 2)) ℂ) i j else 0 := by
      have he := congrFun (congrFun (hB π h) i) j
      rw [Matrix.sum_apply] at he
      by_cases hh : h = 0
      · rw [if_pos hh] at he ⊢
        exact he
      · rw [if_neg hh] at he ⊢
        exact he
    have row (h : (Fin 2 → ZMod 5)) :
        (∑ t : (Fin 2 → ZMod 5), gram B π (h + t) t i j *
          gram Q π (h + t) t u v) =
        (if h = 0 then (25 / 64 : ℂ) * (1 : Matrix ((Config 6 2)) ((Config 6 2)) ℂ) i j else 0) *
          (W π h u v / 15625) := by
      calc
        _ = ∑ t : (Fin 2 → ZMod 5), (phase π h t * gram B π (h + t) t i j) *
            (W π h u v / 15625) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hQ, Matrix.smul_apply, smul_eq_mul]
          ring
        _ = _ := by rw [← Finset.sum_mul, binaryRow]
    change (∑ s, ∑ t, gram B π s t i j * gram Q π s t u v) =
      if (i, u) = (j, v) then (40000 : ℂ)⁻¹ else 0
    rw [sum_by_displacement, Finset.sum_eq_single (0 : (Fin 2 → ZMod 5))]
    · rw [row, if_pos rfl, hW]
      by_cases hij : i = j <;> by_cases huv : u = v <;> norm_num [Matrix.one_apply, hij, huv]
    · intro h _ hh
      rw [row, if_neg hh, zero_mul]
    · simp
  have mixed (π : Equiv.Perm (Fin 12)) :
      HasMaximallyMixedFirstReduction 6 (by decide) (permuteState π ψ) := by
    ext x y
    rw [reduced, balanced, maximallyMixed_apply, card_config]
    by_cases h : x = y
    · subst y
      norm_num
    · have hs := (splitDigits 6).injective.ne h
      simp [h, hs]
  refine ⟨ψ, normalized_of_mixed ψ ?_, mixed⟩
  simpa only [permuteState_refl] using mixed (Equiv.refl (Fin 12))

end Recombination

theorem main : H1 → H2 → type_of% @OpenQuantumProblem35.ame_12_10_open := by
  intro h₁ h₂
  obtain ⟨Γ, L, B, hΓ, hC, hB⟩ := h₁
  obtain ⟨Q, W, _, hW, hQ⟩ := h₂ Γ L hΓ hC
  exact recombine B Q _ W hQ hW hB

end OMA.R_OpenQuantumProblem35_ame_12_10_open_R1
