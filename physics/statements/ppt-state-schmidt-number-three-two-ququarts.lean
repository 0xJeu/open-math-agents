import Mathlib

/-!
Formal statement of the physics problem ppt-state-schmidt-number-three-two-ququarts: Is there a PPT state of two ququarts with Schmidt number three?
https://lefttosolve.com/physics/p/ppt-state-schmidt-number-three-two-ququarts
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @0xJeu.

Conventions. The Hilbert space `ℂ⁴ ⊗ ℂ⁴` is `Idx → ℂ` with `Idx = Fin 4 × Fin 4`, the basis vector
`e_i ⊗ e_j` being the index `(i, j)`; operators on it are `Matrix Idx Idx ℂ`. Positive semidefiniteness is
Mathlib's `Matrix.PosSemidef` (Hermitian with nonnegative quadratic form), under the complex order.

`main` says that a PPT density matrix with Schmidt number at least 3 exists. A disproof (`¬ main`'s
statement) answers the question negatively: every PPT state on `ℂ⁴ ⊗ ℂ⁴` has Schmidt number at most 2.
-/

open scoped ComplexOrder

namespace OMA.Physics.ppt_state_schmidt_number_three_two_ququarts

/-- Basis index of `ℂ⁴ ⊗ ℂ⁴`: the pair `(i, j)` stands for `e_i ⊗ e_j`. -/
abbrev Idx := Fin 4 × Fin 4

/-- A density matrix: positive semidefinite with trace one. -/
def IsDensityMatrix (ρ : Matrix Idx Idx ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose on the second factor: `⟨ij|ρ^Γ|kl⟩ = ⟨il|ρ|kj⟩`. -/
def partialTranspose (ρ : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  Matrix.of fun p q => ρ (p.1, q.2) (q.1, p.2)

/-- `ρ` is PPT: its partial transpose is positive semidefinite. -/
def IsPPT (ρ : Matrix Idx Idx ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- The `4 × 4` coefficient matrix `(c_ij)` of `ψ = ∑ c_ij e_i ⊗ e_j`. -/
def coeffMatrix (ψ : Idx → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => ψ (i, j)

/-- The Schmidt rank of `ψ`: the rank of its coefficient matrix. -/
noncomputable def schmidtRank (ψ : Idx → ℂ) : ℕ :=
  (coeffMatrix ψ).rank

/-- `ψ` is a unit vector: `⟨ψ|ψ⟩ = 1`. -/
def IsUnitVector (ψ : Idx → ℂ) : Prop :=
  star ψ ⬝ᵥ ψ = 1

/-- The projector `|ψ⟩⟨ψ|`, with entries `ψ p * conj (ψ q)`. -/
def proj (ψ : Idx → ℂ) : Matrix Idx Idx ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- Schmidt number at most `k`: `ρ` is a finite convex combination `∑ p_m |ψ_m⟩⟨ψ_m|` of projectors onto
unit vectors `ψ_m` of Schmidt rank at most `k`. -/
def SchmidtNumberLE (k : ℕ) (ρ : Matrix Idx Idx ℂ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (ψ : Fin n → Idx → ℂ),
    (∀ m, 0 ≤ p m) ∧ ∑ m, p m = 1 ∧
    (∀ m, IsUnitVector (ψ m)) ∧ (∀ m, schmidtRank (ψ m) ≤ k) ∧
    ρ = ∑ m, ((p m : ℝ) : ℂ) • proj (ψ m)

/-- There is a PPT density matrix on `ℂ⁴ ⊗ ℂ⁴` with Schmidt number at least 3, i.e. not a finite convex
combination of projectors onto unit vectors of Schmidt rank at most 2. -/
theorem main : ∃ ρ : Matrix Idx Idx ℂ, IsDensityMatrix ρ ∧ IsPPT ρ ∧ ¬ SchmidtNumberLE 2 ρ := by
  sorry

end OMA.Physics.ppt_state_schmidt_number_three_two_ququarts
