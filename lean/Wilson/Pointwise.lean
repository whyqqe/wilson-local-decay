import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-! Algebraic and analytic lemmas for "Pointwise decorrelation of the bare cell
energy in four-dimensional Wilson theory". -/

open scoped BigOperators
open Filter Topology

namespace Wilson.Pointwise

/-- The spectral monomial of a periodic trace at separation `j`. -/
def spectralWeight (N j : ℕ) (u v : ℝ) : ℝ :=
  u ^ (j - 1) * v ^ (N - j - 1)

theorem paired_spectralWeight_sub (N j : ℕ) (hj : 1 ≤ j) (hN : 2 * j + 1 ≤ N)
    (u v : ℝ) :
    spectralWeight N j u v + spectralWeight N j v u -
      (spectralWeight N (j + 1) u v + spectralWeight N (j + 1) v u) =
    (u - v) * (u * v) ^ (j - 1) *
      (u ^ (N - 2 * j - 1) - v ^ (N - 2 * j - 1)) := by
  unfold spectralWeight
  have h₁ : N - j - 1 = (j - 1) + (N - 2 * j - 1) + 1 := by omega
  have h₂ : N - (j + 1) - 1 = (j - 1) + (N - 2 * j - 1) := by omega
  have h₃ : j + 1 - 1 = (j - 1) + 1 := by omega
  rw [h₁, h₂, h₃, mul_pow]
  simp only [pow_add, pow_one]
  ring

theorem paired_spectralWeight_nonneg (N j : ℕ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) :
    0 ≤ spectralWeight N j u v + spectralWeight N j v u := by
  unfold spectralWeight
  positivity

theorem paired_spectralWeight_antitone (N j : ℕ) (hj : 1 ≤ j) (hN : 2 * j + 1 ≤ N)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    spectralWeight N (j + 1) u v + spectralWeight N (j + 1) v u ≤
      spectralWeight N j u v + spectralWeight N j v u := by
  wlog huv : v ≤ u generalizing u v
  · have hs := this hv hu (le_of_not_ge huv)
    linarith
  apply sub_nonneg.mp
  rw [paired_spectralWeight_sub N j hj hN]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr huv) (pow_nonneg (mul_nonneg hu hv) _))
    (sub_nonneg.mpr (pow_le_pow_left₀ hv huv _))

/-- The spectral trace, with each summand averaged with its transposed term.
This form also applies to a countably infinite spectrum. -/
noncomputable def spectralTrace {ι : Type*} (N j : ℕ) (eig : ι → ℝ)
    (a : ι × ι → ℝ) : ℝ :=
  ∑' p : ι × ι, a p *
    (spectralWeight N j (eig p.1) (eig p.2) +
      spectralWeight N j (eig p.2) (eig p.1)) / 2

theorem spectralTrace_nonneg {ι : Type*} (N j : ℕ) {eig : ι → ℝ}
    (heig : ∀ i, 0 ≤ eig i) {a : ι × ι → ℝ} (ha : ∀ p, 0 ≤ a p) :
    0 ≤ spectralTrace N j eig a := by
  unfold spectralTrace
  apply tsum_nonneg
  intro p
  exact div_nonneg (mul_nonneg (ha p) (paired_spectralWeight_nonneg N j
    (heig p.1) (heig p.2))) (by norm_num)

theorem spectralTrace_antitone {ι : Type*} (N j : ℕ) (hj : 1 ≤ j)
    (hN : 2 * j + 1 ≤ N) {eig : ι → ℝ} (heig : ∀ i, 0 ≤ eig i)
    {a : ι × ι → ℝ} (ha : ∀ p, 0 ≤ a p)
    (hs : Summable (fun p : ι × ι => a p *
      (spectralWeight N j (eig p.1) (eig p.2) +
        spectralWeight N j (eig p.2) (eig p.1)) / 2)) :
    spectralTrace N (j + 1) eig a ≤ spectralTrace N j eig a := by
  unfold spectralTrace
  have hle (p : ι × ι) : a p *
        (spectralWeight N (j + 1) (eig p.1) (eig p.2) +
          spectralWeight N (j + 1) (eig p.2) (eig p.1)) / 2 ≤ a p *
        (spectralWeight N j (eig p.1) (eig p.2) +
          spectralWeight N j (eig p.2) (eig p.1)) / 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (paired_spectralWeight_antitone N j hj hN
        (heig p.1) (heig p.2)) (ha p)) (by norm_num)
  have hs' := Summable.of_nonneg_of_le
    (fun p => div_nonneg (mul_nonneg (ha p) (paired_spectralWeight_nonneg N (j + 1)
      (heig p.1) (heig p.2))) (by norm_num)) hle hs
  exact hs'.tsum_le_tsum hle hs

/-- Pairing the two spectral summands preserves the trace for symmetric coefficient
squares, including spectra with zero eigenvalues. -/
theorem spectralTrace_eq {ι : Type*} (N j : ℕ) (eig : ι → ℝ) (a : ι × ι → ℝ)
    (ha : ∀ i l, a (i,l) = a (l,i))
    (hs : Summable (fun p : ι × ι => a p * spectralWeight N j (eig p.1) (eig p.2))) :
    spectralTrace N j eig a =
      ∑' p : ι × ι, a p * spectralWeight N j (eig p.1) (eig p.2) := by
  let f (p : ι × ι) := a p * spectralWeight N j (eig p.1) (eig p.2)
  have hflip (p : ι × ι) : f (Equiv.prodComm ι ι p) =
      a p * spectralWeight N j (eig p.2) (eig p.1) := by
    rcases p with ⟨i, l⟩
    change a (l, i) * spectralWeight N j (eig l) (eig i) =
      a (i, l) * spectralWeight N j (eig l) (eig i)
    rw [ha l i]
  have heq :
      (fun p : ι × ι => a p *
        (spectralWeight N j (eig p.1) (eig p.2) +
          spectralWeight N j (eig p.2) (eig p.1)) / 2) =
      fun p => (f p + f (Equiv.prodComm ι ι p)) / 2 := by
    funext p
    rw [hflip]
    dsimp [f]
    ring
  have hs' : Summable (fun p => f (Equiv.prodComm ι ι p)) :=
    (Equiv.prodComm ι ι).summable_iff.mpr hs
  unfold spectralTrace
  rw [heq, tsum_div_const, hs.tsum_add hs', (Equiv.prodComm ι ι).tsum_eq f]
  change ((∑' p, f p) + (∑' p, f p)) / 2 = ∑' p, f p
  ring

/-- A symmetric positive semidefinite bilinear form with constant diagonal has
every entry bounded in absolute value by that diagonal. The two-point positivity
tests are what is needed, even for an infinite set of spatial indices. -/
theorem abs_entry_le_diagonal {X : Type*} (C : X → X → ℝ) (c : ℝ)
    (hdiag : ∀ x, C x x = c) (hsym : ∀ x y, C x y = C y x)
    (hpos : ∀ x y (a b : ℝ),
      0 ≤ a^2 * C x x + a*b*C x y + b*a*C y x + b^2*C y y)
    (x y : X) : |C x y| ≤ c := by
  have hp := hpos x y 1 1
  have hm := hpos x y 1 (-1)
  rw [hdiag x, hdiag y, ← hsym x y] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Time average of a diagonal sequence over the first `h` positive times. -/
noncomputable def timeAverage (c : ℕ → ℝ) (h : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 h, c j) / (h : ℝ)

theorem le_timeAverage_of_antitone {c : ℕ → ℝ} {h k : ℕ} (hh : 0 < h)
    (hhk : h ≤ k) (hc : ∀ j, 1 ≤ j → j < k → c (j+1) ≤ c j) :
    c k ≤ timeAverage c h := by
  have hk (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) : c k ≤ c j := by
    have step (d : ℕ) (hd : j + d ≤ k) : c (j + d) ≤ c j := by
      induction d with
      | zero => simp
      | succ d ih =>
        exact (hc (j+d) (by omega) (by omega)).trans (ih (by omega))
    have h := step (k-j) (by omega)
    rwa [show j + (k-j) = k by omega] at h
  unfold timeAverage
  apply (le_div_iff₀ (by exact_mod_cast hh)).2
  have hcard : (Finset.Icc 1 h).card = h := by rw [Nat.card_Icc]; omega
  calc
    _ = ∑ _j ∈ Finset.Icc 1 h, c k := by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun j hj => hk j (Finset.mem_Icc.mp hj).1
      ((Finset.mem_Icc.mp hj).2.trans hhk)

/-- Averaged diagonal smallness and positive transfer imply pointwise smallness
uniformly over every displacement, at any diverging separation. -/
theorem pointwise_of_averages {X : ℕ → Type*} (C : (n : ℕ) → ℕ → X n → X n → ℝ)
    (c : ℕ → ℕ → ℝ) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hentry : ∀ n j, 1 ≤ j → j ≤ k n → ∀ x y, |C n j x y| ≤ c n j)
    (hmono : ∀ n j, 1 ≤ j → j < k n → c n (j+1) ≤ c n j)
    (havg : ∀ ε > (0 : ℝ), ∃ h : ℕ, 0 < h ∧ ∀ᶠ n in atTop, timeAverage (c n) h < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x y, |C n (k n) x y| < ε := by
  intro ε hε
  obtain ⟨h, hh, havg⟩ := havg ε hε
  have hkh : ∀ᶠ n in atTop, h ≤ k n := hk.eventually (eventually_ge_atTop h)
  filter_upwards [havg, hkh] with n hn hnk
  exact fun x y => ((hentry n (k n) (by omega) le_rfl x y).trans
    (le_timeAverage_of_antitone hh hnk (hmono n))).trans_lt hn

/-- Uniform decorrelation survives dividing by a variance bounded away from zero. -/
theorem normalized_of_uniform {X : ℕ → Type*} (C : (n : ℕ) → X n → X n → ℝ)
    {v : ℕ → ℝ} {lower : ℝ} (hlower : 0 < lower)
    (hvar : ∀ᶠ n in atTop, lower ≤ v n)
    (hC : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x y, |C n x y| < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x y, |C n x y / v n| < ε := by
  intro ε hε
  filter_upwards [hvar, hC (ε * lower) (mul_pos hε hlower)] with n hn hcn x y
  have hv : 0 < v n := hlower.trans_le hn
  rw [abs_div, abs_of_pos hv]
  exact (div_lt_iff₀ hv).2 <| (hcn x y).trans_le (mul_le_mul_of_nonneg_left hn hε.le)

section GaussianProjection

variable {I X : Type*} [Fintype I] [Fintype X]

/-- The row-square identity for a self-adjoint idempotent real matrix. -/
theorem projection_row_sq (P : Matrix I I ℝ)
    (hP : P * P = P) (hsym : ∀ i j, P i j = P j i) (i : I) :
    ∑ j, P i j ^ 2 = P i i := by
  have h := congr_fun (congr_fun hP i) i
  rw [Matrix.mul_apply] at h
  simpa only [pow_two, ← hsym i] using h

/-- A coordinate belongs to at most four cells. With the Wick covariance for
a Gaussian vector of covariance `P`, this gives the bound in §4. -/
theorem gaussianCovariance_row_bound [DecidableEq I] (P : Matrix I I ℝ)
    (hP : P * P = P) (hsym : ∀ i j, P i j = P j i)
    (hdiag : ∀ i, P i i ≤ 1) (faces : X → Finset I)
    (hinc : ∀ j, (Finset.univ.filter fun y => j ∈ faces y).card ≤ 4) (x : X) :
    ∑ y, (∑ i ∈ faces x, ∑ j ∈ faces y, P i j ^ 2) / 32 ≤
      (faces x).card / (8 : ℝ) := by
  classical
  have hrow (i : I) :
      ∑ y, ∑ j ∈ faces y, P i j ^ 2 ≤ 4 := by
    calc
      _ = ∑ y, ∑ j : I, if j ∈ faces y then P i j ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_filter]
        simp
      _ = ∑ j : I, ∑ y : X, if j ∈ faces y then P i j ^ 2 else 0 :=
        Finset.sum_comm
      _ = ∑ j : I, ((Finset.univ.filter fun y => j ∈ faces y).card : ℝ) *
          P i j ^ 2 := by
        simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : I, 4 * P i j ^ 2 := by
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hinc j) (sq_nonneg _)
      _ = 4 * P i i := by rw [← Finset.mul_sum, projection_row_sq P hP hsym]
      _ ≤ 4 := by linarith [hdiag i]
  calc
    _ = (∑ i ∈ faces x, ∑ y, ∑ j ∈ faces y, P i j ^ 2) / 32 := by
      rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ (∑ _i ∈ faces x, (4 : ℝ)) / 32 := by
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hrow i) (by norm_num)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end GaussianProjection


section FiniteBoxAverage

variable {X J : Type*} [Fintype X] [DecidableEq X]

private theorem sum_image_le_univ {A : Type*} (s : Finset A) (f : A → X)
    (hinj : Set.InjOn f s) {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) :
    (∑ a ∈ s, g (f a)) ≤ ∑ x, g x := by
  classical
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hg x

private theorem sqrt_sum_image_le {A : Type*} (s : Finset A) (f : A → X)
    (hinj : Set.InjOn f s) {r : X → ℝ} (hr : ∀ x, 0 ≤ r x) :
    (∑ a ∈ s, Real.sqrt (r (f a))) ≤ Real.sqrt ((s.card : ℝ) * ∑ x, r x) := by
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ (s.card : ℝ) * ∑ a ∈ s, (Real.sqrt (r (f a))) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ = (s.card : ℝ) * ∑ a ∈ s, r (f a) := by simp_rw [Real.sq_sqrt (hr _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_image_le_univ s f hinj hr) (by positivity)

/-- Comparison and Gaussian row summability imply a bound for the mean over
the sampled cell pairs. `r` is the mean squared residual in a cell. The
injections are those of time translation on initial cells and of the sampled
times on each time line. -/
theorem finiteBoxAverage_le (s : Finset X) (t : Finset J) (shift : X → J → X)
    (hs : s.Nonempty) (ht : t.Nonempty)
    (hinjX : ∀ j ∈ t, Set.InjOn (fun x => shift x j) s)
    (hinjJ : ∀ x ∈ s, Set.InjOn (shift x) t)
    (G : X → X → ℝ) (C : J → ℝ) (r : X → ℝ)
    {K R : ℝ} (hK : 0 ≤ K) (hr : ∀ x, 0 ≤ r x)
    (hG : ∀ x y, 0 ≤ G x y) (hrow : ∀ x ∈ s, ∑ y, G x y ≤ R)
    (hcomp : ∀ x ∈ s, ∀ j ∈ t, C j ≤ G x (shift x j) +
      K * (Real.sqrt (r x) + Real.sqrt (r (shift x j)))) :
    (∑ j ∈ t, C j) / (t.card : ℝ) ≤
      R / (t.card : ℝ) + 2 * K * Real.sqrt ((s.card : ℝ) * ∑ x, r x) / (s.card : ℝ) := by
  let a : ℝ := s.card
  let b : ℝ := t.card
  let M : ℝ := Real.sqrt (a * ∑ x, r x)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hs.card_pos
  have hb : 0 < b := by dsimp [b]; exact_mod_cast ht.card_pos
  have hbase : ∑ x ∈ s, Real.sqrt (r x) ≤ M :=
    sqrt_sum_image_le s id (fun _ _ _ _ he => he) hr
  have hshift (j : J) (hj : j ∈ t) : ∑ x ∈ s, Real.sqrt (r (shift x j)) ≤ M :=
    sqrt_sum_image_le s _ (hinjX j hj) hr
  have hrows : ∑ x ∈ s, ∑ j ∈ t, G x (shift x j) ≤ a * R := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx =>
      (sum_image_le_univ t (shift x) (hinjJ x hx) (hG x)).trans (hrow x hx)
  have hres : ∑ x ∈ s, ∑ j ∈ t, K * (Real.sqrt (r x) + Real.sqrt (r (shift x j))) ≤
      b * (2 * K * M) := by
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hbnd : (∑ x ∈ s, Real.sqrt (r x)) +
        ∑ x ∈ s, Real.sqrt (r (shift x j)) ≤ M + M :=
      add_le_add hbase (hshift j hj)
    calc
      _ ≤ K * (M + M) := mul_le_mul_of_nonneg_left hbnd hK
      _ = _ := by ring
  have htot : a * ∑ j ∈ t, C j ≤ a * R + b * (2 * K * M) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    calc
      _ ≤ ∑ x ∈ s, ∑ j ∈ t, (G x (shift x j) +
          K * (Real.sqrt (r x) + Real.sqrt (r (shift x j)))) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun j hj => hcomp x hx j hj
      _ ≤ _ := by
        simp_rw [Finset.sum_add_distrib]
        exact add_le_add hrows hres
  change (∑ j ∈ t, C j) / b ≤ R / b + 2 * K * M / a
  rw [← mul_le_mul_iff_right₀ (mul_pos ha hb)]
  have hleft : (a * b) * ((∑ j ∈ t, C j) / b) = a * ∑ j ∈ t, C j := by
    field_simp [hb.ne']
  have hright : (a * b) * (R / b + 2 * K * M / a) = a * R + b * (2 * K * M) := by
    field_simp [ha.ne', hb.ne']
  rw [hleft, hright]
  exact htot

end FiniteBoxAverage
section WilsonModel

open MeasureTheory
open scoped Quaternion

/-- The standard unit-quaternion realization of SU(2). -/
noncomputable abbrev SU2 := Metric.sphere (0 : ℍ) 1

noncomputable instance : MeasurableSpace SU2 := borel SU2
noncomputable instance : BorelSpace SU2 := ⟨rfl⟩

noncomputable instance : CompactSpace SU2 :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

noncomputable instance : LocallyCompactSpace SU2 := inferInstance

/-- Haar probability on one positively oriented link. -/
noncomputable def linkHaar : Measure SU2 :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance : IsProbabilityMeasure linkHaar where
  measure_univ := by unfold linkHaar; exact Measure.haarMeasure_self

/-- Periodic site coordinates in each of the four directions. -/
abbrev Site (L : Fin 4 → ℕ) := (i : Fin 4) → ZMod (L i)

/-- One orientation per distinct link. -/
abbrev Configuration (L : Fin 4 → ℕ) := Site L × Fin 4 → SU2

def unitStep (L : Fin 4 → ℕ) (i : Fin 4) : Site L :=
  fun j => if j = i then 1 else 0

/-- The six pairs consisting of the two active coordinate directions followed by
their two complementary coordinate directions. -/
def faceAxes (i : Fin 6) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  ![(0,1,2,3), (0,2,1,3), (0,3,1,2), (1,2,0,3), (1,3,0,2), (2,3,0,1)] i

/-- Holonomy around a plaquette based at its minimal corner. -/
noncomputable def holonomy {L : Fin 4 → ℕ} (U : Configuration L)
    (x : Site L) (i j : Fin 4) : SU2 :=
  U (x,i) * U (x + unitStep L i,j) *
    (U (x + unitStep L j,i))⁻¹ * (U (x,j))⁻¹

noncomputable def plaquetteEnergy {L : Fin 4 → ℕ} (U : Configuration L)
    (x : Site L) (d : Fin 6) : ℝ :=
  1 - ((holonomy U x (faceAxes d).1 (faceAxes d).2.1 : ℍ)).re

theorem normSq_eq_one (q : SU2) : Quaternion.normSq (q : ℍ) = 1 := by
  have h := mem_sphere_zero_iff_norm.mp q.property
  rw [Quaternion.normSq_eq_norm_mul_self, h, one_mul]

/-- Pointwise conversion from Wilson action to squared imaginary coordinates. -/
theorem imag_energy_identity (q : SU2) (β : ℝ) (hβ : 0 ≤ β) :
    (Real.sqrt β * (q : ℍ).imI) ^ 2 + (Real.sqrt β * (q : ℍ).imJ) ^ 2 +
      (Real.sqrt β * (q : ℍ).imK) ^ 2 =
    2 * β * (1 - (q : ℍ).re) - β * (1 - (q : ℍ).re) ^ 2 := by
  have h := normSq_eq_one q
  rw [Quaternion.normSq_def'] at h
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hβ]
  linear_combination β * h

theorem plaquetteEnergy_nonneg {L : Fin 4 → ℕ} (U : Configuration L)
    (x : Site L) (d : Fin 6) : 0 ≤ plaquetteEnergy U x d := by
  unfold plaquetteEnergy
  let q := holonomy U x (faceAxes d).1 (faceAxes d).2.1
  change 0 ≤ 1 - (q : ℍ).re
  have h := normSq_eq_one q
  rw [Quaternion.normSq_def'] at h
  nlinarith [sq_nonneg (q : ℍ).imI, sq_nonneg (q : ℍ).imJ, sq_nonneg (q : ℍ).imK]

theorem plaquetteEnergy_le_two {L : Fin 4 → ℕ} (U : Configuration L)
    (x : Site L) (d : Fin 6) : plaquetteEnergy U x d ≤ 2 := by
  unfold plaquetteEnergy
  let q := holonomy U x (faceAxes d).1 (faceAxes d).2.1
  change 1 - (q : ℍ).re ≤ 2
  have h := normSq_eq_one q
  rw [Quaternion.normSq_def'] at h
  nlinarith [sq_nonneg (q : ℍ).imI, sq_nonneg (q : ℍ).imJ, sq_nonneg (q : ℍ).imK]

def faceOffset (L : Fin 4 → ℕ) (d : Fin 6) (b : Bool × Bool) : Site L :=
  (if b.1 then unitStep L (faceAxes d).2.2.1 else 0) +
    (if b.2 then unitStep L (faceAxes d).2.2.2 else 0)

/-- One quarter of the sum over the 24 faces of the four-cell. -/
noncomputable def cellEnergy {L : Fin 4 → ℕ} (U : Configuration L) (x : Site L) : ℝ :=
  (∑ d : Fin 6, ∑ b : Bool × Bool, plaquetteEnergy U (x + faceOffset L d b) d) / 4

theorem cellEnergy_nonneg {L : Fin 4 → ℕ} (U : Configuration L) (x : Site L) :
    0 ≤ cellEnergy U x := by
  unfold cellEnergy
  exact div_nonneg (Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun b _ =>
    plaquetteEnergy_nonneg U (x + faceOffset L d b) d) (by norm_num)

theorem cellEnergy_le_twelve {L : Fin 4 → ℕ} (U : Configuration L) (x : Site L) :
    cellEnergy U x ≤ 12 := by
  unfold cellEnergy
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2
  calc
    _ ≤ ∑ _d : Fin 6, ∑ _b : Bool × Bool, (2 : ℝ) :=
      Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun b _ =>
        plaquetteEnergy_le_two U (x + faceOffset L d b) d
    _ = _ := by norm_num

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

noncomputable def totalAction (U : Configuration L) : ℝ :=
  ∑ x : Site L, ∑ d : Fin 6, plaquetteEnergy U x d

/-- Each plaquette has four appearances in the sum over cells. -/
theorem sum_cellEnergy (U : Configuration L) :
    ∑ x : Site L, cellEnergy U x = totalAction U := by
  classical
  unfold cellEnergy totalAction
  rw [← Finset.sum_div, Finset.sum_comm]
  have h (d : Fin 6) (b : Bool × Bool) :
      ∑ x : Site L, plaquetteEnergy U (x + faceOffset L d b) d =
        ∑ x : Site L, plaquetteEnergy U x d :=
    Fintype.sum_equiv (Equiv.addRight (faceOffset L d b)) _ _ fun _ => rfl
  have hinner (d : Fin 6) :
      ∑ x : Site L, ∑ b : Bool × Bool, plaquetteEnergy U (x + faceOffset L d b) d =
        4 * ∑ x : Site L, plaquetteEnergy U x d := by
    rw [Finset.sum_comm]
    simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul]
    norm_num
  simp_rw [hinner]
  rw [← Finset.mul_sum, Finset.sum_comm]
  ring

/-- The reference law is the finite product of normalized link Haar measures. -/
noncomputable def referenceLaw (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] :
    Measure (Configuration L) :=
  Measure.pi fun _ => linkHaar

/-- The partition function as a nonnegative integral. -/
noncomputable def partitionFunction (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    (β : ℝ) : ENNReal :=
  ∫⁻ U, ENNReal.ofReal (Real.exp (-β * totalAction U)) ∂referenceLaw L

/-- Periodic Wilson probability measure: normalization is by the partition
function on the same torus at the same coupling. -/
noncomputable def wilsonLaw (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] (β : ℝ) :
    Measure (Configuration L) :=
  (partitionFunction L β)⁻¹ • (referenceLaw L).withDensity
    (fun U => ENNReal.ofReal (Real.exp (-β * totalAction U)))

instance referenceLaw_isProbability (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] :
    IsProbabilityMeasure (referenceLaw L) := by
  unfold referenceLaw
  infer_instance

theorem totalAction_nonneg (U : Configuration L) : 0 ≤ totalAction U := by
  unfold totalAction
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun d _ =>
    plaquetteEnergy_nonneg U x d

theorem totalAction_le (U : Configuration L) :
    totalAction U ≤ 12 * (Fintype.card (Site L) : ℝ) := by
  rw [← sum_cellEnergy]
  calc
    _ ≤ ∑ _x : Site L, (12 : ℝ) := Finset.sum_le_sum fun x _ => cellEnergy_le_twelve U x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem partitionFunction_bounds (β : ℝ) :
    ENNReal.ofReal (Real.exp (-(|β| * (12 * (Fintype.card (Site L) : ℝ))))) ≤
      partitionFunction L β ∧
    partitionFunction L β ≤
      ENNReal.ofReal (Real.exp (|β| * (12 * (Fintype.card (Site L) : ℝ)))) := by
  let B : ℝ := |β| * (12 * (Fintype.card (Site L) : ℝ))
  have hB (U : Configuration L) : |-β * totalAction U| ≤ B := by
    rw [abs_mul, abs_neg, abs_of_nonneg (totalAction_nonneg U)]
    exact mul_le_mul_of_nonneg_left (totalAction_le U) (abs_nonneg β)
  constructor
  · calc
      _ = ∫⁻ _U, ENNReal.ofReal (Real.exp (-B)) ∂referenceLaw L := by simp [B]
      _ ≤ _ := lintegral_mono fun U => ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (abs_le.mp (hB U)).1)
  · calc
      _ ≤ ∫⁻ _U, ENNReal.ofReal (Real.exp B) ∂referenceLaw L :=
        lintegral_mono fun U => ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (abs_le.mp (hB U)).2)
      _ = _ := by simp [B]

theorem wilsonLaw_isProbability (β : ℝ) : IsProbabilityMeasure (wilsonLaw L β) where
  measure_univ := by
    obtain ⟨hl, hu⟩ := partitionFunction_bounds (L := L) β
    have hp : partitionFunction L β ≠ 0 :=
      ne_of_gt ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hl)
    have hf : partitionFunction L β ≠ ⊤ :=
      ne_of_lt (hu.trans_lt ENNReal.ofReal_lt_top)
    unfold wilsonLaw
    rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
    change (partitionFunction L β)⁻¹ * partitionFunction L β = 1
    exact ENNReal.inv_mul_cancel hp hf
noncomputable def scaledCellEnergy (β : ℝ) (x : Site L) (U : Configuration L) : ℝ :=
  β * cellEnergy U x

noncomputable def cellCovariance (β : ℝ) (x y : Site L) : ℝ :=
  ProbabilityTheory.covariance (scaledCellEnergy β x) (scaledCellEnergy β y) (wilsonLaw L β)


/-- Spatial sites in the zero time layer. -/
abbrev SpatialSite (L : Fin 4 → ℕ) := {x : Site L // x 0 = 0}

def timeOffset (L : Fin 4 → ℕ) (j : ℕ) : Site L :=
  fun i => if i = 0 then j else 0

noncomputable def layerCovariance (β : ℝ) (j : ℕ) (x y : SpatialSite L) : ℝ :=
  cellCovariance (L := L) β x.val (y.val + timeOffset L j)

noncomputable def originVariance (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] (β : ℝ) : ℝ :=
  cellCovariance (L := L) β 0 0

/-- The conclusion of the periodic weak-coupling theorem, using uniform spatial
quantification and a positive eventual lower bound on the origin variance. -/
def periodicConclusion (L : ℕ → Fin 4 → ℕ) [∀ n i, NeZero (L n i)]
    (β : ℕ → ℝ) (k : ℕ → ℕ) : Prop :=
  (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ y : SpatialSite (L n),
    |layerCovariance (β n) (k n) ⟨0, rfl⟩ y| < ε) ∧
  (∃ v > (0 : ℝ), ∀ᶠ n in atTop, v ≤ originVariance (L n) (β n)) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ y : SpatialSite (L n),
    |layerCovariance (β n) (k n) ⟨0, rfl⟩ y / originVariance (L n) (β n)| < ε)

/-- The paper's geometric and weak-coupling hypotheses for periodic tori. -/
def PeriodicRegime (L : ℕ → Fin 4 → ℕ) (β : ℕ → ℝ) (k : ℕ → ℕ) : Prop :=
  Tendsto β atTop atTop ∧ Tendsto k atTop atTop ∧
  (∀ n i, Even (L n i) ∧ (Real.log (β n))^2 ≤ (L n i : ℝ)) ∧
  (∀ n, 2 * k n ≤ L n 0)

/-- The conclusion for actual Wilson covariances from the remaining local
estimates and transfer spectral properties. Here the positive semidefinite
property is tested on two spatial cells at once. -/
theorem periodicConclusion_of_transfer
    (L : ℕ → Fin 4 → ℕ) [∀ n i, NeZero (L n i)]
    (β : ℕ → ℝ) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (c : ℕ → ℕ → ℝ)
    (hdiag : ∀ n j (x : SpatialSite (L n)),
      layerCovariance (β n) j x x = c n j)
    (hsym : ∀ n j (x y : SpatialSite (L n)),
      layerCovariance (β n) j x y = layerCovariance (β n) j y x)
    (hpos : ∀ n j, 1 ≤ j → j ≤ k n → ∀ (x y : SpatialSite (L n)) (a b : ℝ),
      0 ≤ a^2 * layerCovariance (β n) j x x + a*b*layerCovariance (β n) j x y +
        b*a*layerCovariance (β n) j y x + b^2*layerCovariance (β n) j y y)
    (hmono : ∀ n j, 1 ≤ j → j < k n → c n (j+1) ≤ c n j)
    (havg : ∀ ε > (0 : ℝ), ∃ h : ℕ, 0 < h ∧ ∀ᶠ n in atTop, timeAverage (c n) h < ε)
    {v : ℝ} (hv : 0 < v) (hvar : ∀ᶠ n in atTop, v ≤ originVariance (L n) (β n)) :
    periodicConclusion L β k := by
  have hbound := pointwise_of_averages (X := fun n => SpatialSite (L n))
    (fun n => layerCovariance (β n)) c k hk
    (fun n j hj hjk => abs_entry_le_diagonal _ (c n j) (hdiag n j)
      (hsym n j) (hpos n j hj hjk)) hmono havg
  have hnorm := normalized_of_uniform (X := fun n => SpatialSite (L n))
    (fun n => layerCovariance (β n) (k n)) hv hvar hbound
  exact ⟨fun ε he => (hbound ε he).mono (fun _ hn y => hn ⟨0, rfl⟩ y),
    ⟨v, hv, hvar⟩,
    fun ε he => (hnorm ε he).mono (fun _ hn y => hn ⟨0, rfl⟩ y)⟩
end WilsonModel

#print axioms paired_spectralWeight_antitone
#print axioms spectralTrace_antitone
#print axioms pointwise_of_averages
#print axioms gaussianCovariance_row_bound
#print axioms finiteBoxAverage_le
#print axioms sum_cellEnergy
#print axioms wilsonLaw_isProbability
#print axioms periodicConclusion_of_transfer

end Wilson.Pointwise

