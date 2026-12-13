import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-! The discrete time-difference estimates in "Local Wilson energy
correlations at fixed physical separation". -/

open scoped BigOperators

namespace Wilson.Decay

/-- Negative of the covariance of two one-step differences when the
undifferenced covariance is the stationary scalar sequence `c`. -/
def secondDifference (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  c (j - 1) - 2 * c j + c (j + 1)

theorem sum_secondDifference (c : ℕ → ℝ) (h : ℕ) :
    ∑ j ∈ Finset.range h, secondDifference c (j+2) =
      c 1 - c 2 + c (h+2) - c (h+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ih]
    unfold secondDifference
    simp only [show h + 2 - 1 = h + 1 by omega]
    ring

/-- The consequence of stationarity and the triangle inequality in `L²`,
expressed with the three translated centered random variables. -/
theorem nextNearest_of_stationary {E : Type*} [SeminormedAddCommGroup E]
    (F₀ F₁ F₂ : E) (c₀ c₁ c₂ : ℝ)
    (h01 : ‖F₁ - F₀‖ ^ 2 = 2 * (c₀ - c₁))
    (h12 : ‖F₂ - F₁‖ ^ 2 = 2 * (c₀ - c₁))
    (h02 : ‖F₂ - F₀‖ ^ 2 = 2 * (c₀ - c₂)) :
    c₀ - c₂ ≤ 4 * (c₀ - c₁) := by
  have h : ‖F₂ - F₀‖ ≤ ‖F₂ - F₁‖ + ‖F₁ - F₀‖ := by
    calc
      ‖F₂ - F₀‖ = ‖(F₂ - F₁) + (F₁ - F₀)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hs : (‖F₂ - F₁‖ + ‖F₁ - F₀‖) ^ 2 ≤
      2 * (‖F₂ - F₁‖ ^ 2 + ‖F₁ - F₀‖ ^ 2) := by
    nlinarith [sq_nonneg (‖F₂ - F₁‖ - ‖F₁ - F₀‖)]
  rw [h02] at h'
  rw [h12, h01] at hs
  linarith

theorem mul_secondDifference_le {c : ℕ → ℝ} {h : ℕ}
    (hq : ∀ j < h, secondDifference c (h+1) ≤ secondDifference c (j+2))
    (hc : c (h+2) ≤ c (h+1)) :
    (h : ℝ) * secondDifference c (h+1) ≤ c 1 - c 2 := by
  have hsum :
      ∑ _j ∈ Finset.range h, secondDifference c (h+1) ≤
        ∑ j ∈ Finset.range h, secondDifference c (j+2) :=
    Finset.sum_le_sum fun j hj => hq j (Finset.mem_range.mp hj)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_secondDifference] at hsum
  linarith

/-- The discrete estimate on the normalized time-difference autocorrelation,
at `k=h+1` strictly before the even midpoint. `hspatial` is the matrix-entry
bound from transfer positivity for the second difference. -/
theorem normalized_timeDifference_le {c : ℕ → ℝ} {h : ℕ} {entry : ℝ}
    (hh : 0 < h) (hvar : c 1 < c 0)
    (hstat : c 0 - c 2 ≤ 4 * (c 0 - c 1))
    (hq : ∀ j < h, secondDifference c (h+1) ≤ secondDifference c (j+2))
    (hc : c (h+2) ≤ c (h+1))
    (hspatial : |entry| ≤ secondDifference c (h+1)) :
    |entry| / (2 * (c 0 - c 1)) ≤ 3 / (2 * (h : ℝ)) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hv : 0 < c 0 - c 1 := sub_pos.mpr hvar
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have habs := mul_le_mul_of_nonneg_left hspatial hh'.le
  have hq' := mul_secondDifference_le hq hc
  linarith

/-- The one-step transfer monomial identity leading to second-difference
positivity. Its exponents include the adjacent layers and allow zero
eigenvalues. -/
theorem spectral_secondDifference (N k : ℕ) (hk : 2 ≤ k) (hN : k + 2 ≤ N)
    (u v : ℝ) :
    u ^ (k-1-1) * v ^ (N-(k-1)-1) -
      2 * (u ^ (k-1) * v ^ (N-k-1)) +
      u ^ (k+1-1) * v ^ (N-(k+1)-1) =
    (u-v)^2 * u ^ (k-2) * v ^ (N-k-2) := by
  have h₁ : k - 1 - 1 = k - 2 := by omega
  have h₂ : k - 1 = (k - 2) + 1 := by omega
  have h₃ : k + 1 - 1 = (k - 2) + 2 := by omega
  have h₄ : N - (k - 1) - 1 = (N - k - 2) + 2 := by omega
  have h₅ : N - k - 1 = (N - k - 2) + 1 := by omega
  have h₆ : N - (k + 1) - 1 = N - k - 2 := by omega
  rw [h₁, h₃, h₄, h₅, h₆, h₂]
  simp only [pow_add, pow_one]
  ring

#print axioms nextNearest_of_stationary
#print axioms spectral_secondDifference
#print axioms normalized_timeDifference_le

end Wilson.Decay
