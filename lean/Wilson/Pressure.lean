import Wilson.Pointwise
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic

/-! Pressure increments imply convergence of the scaled mean action. The
analytic part applies to bounded actions on probability spaces, allowing the
configuration space and the reference law to vary with the coupling. -/

open Filter Topology Set MeasureTheory ProbabilityTheory

namespace Wilson.Pressure

/-- At an interior point, the derivatives of convex functions converge when the
functions converge pointwise on a surrounding open interval and the limit is
differentiable at that point. Only the derivatives at that point are required. -/
theorem tendsto_deriv_of_convexOn {ι : Type*} {l : Filter ι}
    {P : ι → ℝ → ℝ} {Q : ℝ → ℝ} {d : ι → ℝ} {D a x : ℝ}
    (hax : a < x)
    (hconv : ∀ᶠ n in l, ConvexOn ℝ (Ioi a) (P n))
    (hder : ∀ᶠ n in l, HasDerivAt (P n) (d n) x)
    (hlim : ∀ y ∈ Ioi a, Tendsto (fun n => P n y) l (𝓝 (Q y)))
    (hQ : HasDerivAt Q D x) :
    Tendsto d l (𝓝 D) := by
  have hslope (y : ℝ) (hy : y ∈ Ioi a) :
      Tendsto (fun n => slope (P n) x y) l (𝓝 (slope Q x y)) := by
    simpa only [slope_def_field] using
      ((hlim y hy).sub (hlim x hax)).div_const (y - x)
  obtain ⟨hleft, hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hQ
  have hnear (s : Set ℝ) : ∀ᶠ y in 𝓝[s] x, y ∈ Ioi a :=
    (eventually_gt_nhds hax).filter_mono nhdsWithin_le_nhds
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have he : ∀ᶠ y in 𝓝[<] x, b < slope Q x y := (tendsto_order.mp hleft).1 b hb
    obtain ⟨y, hby, hya, hyx⟩ :=
      (he.and ((hnear (Iio x)).and eventually_mem_nhdsWithin)).exists
    have hy := (tendsto_order.mp (hslope y hya)).1 b hby
    filter_upwards [hy, hconv, hder] with n hn hcn hdn
    refine hn.trans_le ?_
    rw [slope_comm]
    exact hcn.slope_le_of_hasDerivAt hya hax hyx hdn
  · intro b hb
    have he : ∀ᶠ y in 𝓝[>] x, slope Q x y < b := (tendsto_order.mp hright).2 b hb
    obtain ⟨y, hby, hya, hxy⟩ :=
      (he.and ((hnear (Ioi x)).and eventually_mem_nhdsWithin)).exists
    have hy := (tendsto_order.mp (hslope y hya)).2 b hby
    filter_upwards [hy, hconv, hder] with n hn hcn hdn
    exact (hcn.le_slope_of_hasDerivAt hax hya hxy hdn).trans_lt hn

/-- Apply the convex secant bound to the asymptotic increment
`-9/2 * log s` at `s = 1`. The scaled mean has the sign opposite to the
derivative of normalized log pressure. -/
theorem tendsto_scaledMean_of_pressure_increment {ι : Type*} {l : Filter ι}
    (P : ι → ℝ → ℝ) (mean : ι → ℝ)
    (hconv : ∀ᶠ n in l, ConvexOn ℝ (Ioi 0) (P n))
    (hder : ∀ᶠ n in l, HasDerivAt (P n) (-mean n) 1)
    (hinc : ∀ s > (0 : ℝ),
      Tendsto (fun n => P n s - P n 1) l (𝓝 (-(9 / 2 : ℝ) * Real.log s))) :
    Tendsto mean l (𝓝 (9 / 2 : ℝ)) := by
  let Q : ℝ → ℝ := fun s => -(9 / 2 : ℝ) * Real.log s
  have hQ : HasDerivAt Q (-(9 / 2 : ℝ)) 1 := by
    simpa [Q] using (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul (-(9 / 2 : ℝ))
  have hconv' : ∀ᶠ n in l, ConvexOn ℝ (Ioi 0) (fun s => P n s - P n 1) := by
    filter_upwards [hconv] with n hn
    exact hn.sub (concaveOn_const (P n 1) (convex_Ioi 0))
  have hder' : ∀ᶠ n in l, HasDerivAt (fun s => P n s - P n 1) (-mean n) 1 := by
    filter_upwards [hder] with n hn
    exact hn.sub_const (P n 1)
  have h := tendsto_deriv_of_convexOn (a := 0) (x := 1) zero_lt_one hconv' hder'
    (fun s hs => hinc s hs) hQ
  simpa only [neg_neg] using h.neg

section BoundedAction

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every exponential moment exists for an essentially bounded real action. -/
theorem bounded_integrableExpSet (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) {B : ℝ} (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) :
    integrableExpSet X μ = univ := by
  apply eq_univ_of_forall
  intro t
  change Integrable (fun ω => Real.exp (t * X ω)) μ
  refine (integrable_const (Real.exp (|t| * B))).mono'
    (Real.continuous_exp.measurable.comp (measurable_const.mul hX)).aestronglyMeasurable ?_
  filter_upwards [hB] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |t * X ω| := le_abs_self _
    _ = |t| * |X ω| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hω (abs_nonneg _)

theorem convexOn_cgf_of_bounded (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) {B : ℝ} (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) :
    ConvexOn ℝ univ (cgf X μ) := by
  have hmem (s : ℝ) : s ∈ interior (integrableExpSet X μ) := by
    rw [bounded_integrableExpSet μ X hX hB, interior_univ]
    exact mem_univ _
  have hA (s : ℝ) : AnalyticAt ℝ (cgf X μ) s := analyticAt_cgf (hmem s)
  refine convexOn_univ_of_deriv2_nonneg (fun s => (hA s).differentiableAt)
    (fun s => (hA s).deriv.differentiableAt) ?_
  intro s
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_two_cgf_eq_integral (hmem s)]
  exact div_nonneg (integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    mgf_nonneg

/-- The normalized log partition function when `A` includes the base coupling. -/
noncomputable def logPressure (μ : Measure Ω) (A : Ω → ℝ) (V s : ℝ) : ℝ :=
  cgf (fun ω => -A ω) μ s / V

/-- Gibbs mean of the scaled action per site, written using the tilted integral. -/
noncomputable def tiltedMean (μ : Measure Ω) (A : Ω → ℝ) (V s : ℝ) : ℝ :=
  (∫ ω, A ω * Real.exp (s * -A ω) ∂μ) / mgf (fun ω => -A ω) μ s / V

theorem convexOn_logPressure (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → ℝ) (hA : Measurable A) {B V : ℝ} (hB : ∀ᵐ ω ∂μ, |A ω| ≤ B)
    (hV : 0 ≤ V) : ConvexOn ℝ (Ioi 0) (logPressure μ A V) := by
  have hneg : ∀ᵐ ω ∂μ, |-A ω| ≤ B := by simpa only [abs_neg] using hB
  have h := convexOn_cgf_of_bounded μ (fun ω => -A ω) hA.neg hneg
  have hh := (h.smul (inv_nonneg.mpr hV)).subset (subset_univ (Ioi (0 : ℝ))) (convex_Ioi 0)
  unfold logPressure
  simpa only [smul_eq_mul, div_eq_inv_mul] using hh

theorem hasDerivAt_logPressure (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → ℝ) (hA : Measurable A) {B : ℝ} (hB : ∀ᵐ ω ∂μ, |A ω| ≤ B) (V s : ℝ) :
    HasDerivAt (logPressure μ A V) (-tiltedMean μ A V s) s := by
  have hneg : ∀ᵐ ω ∂μ, |-A ω| ≤ B := by simpa only [abs_neg] using hB
  have hmem : s ∈ interior (integrableExpSet (fun ω => -A ω) μ) := by
    rw [bounded_integrableExpSet μ (fun ω => -A ω) hA.neg hneg, interior_univ]
    exact mem_univ _
  have h := (analyticAt_cgf hmem).differentiableAt.hasDerivAt.div_const V
  rw [deriv_cgf hmem] at h
  unfold logPressure
  simpa only [tiltedMean, neg_mul, integral_neg, neg_div] using h

/-- The partition mass used to normalize an exponentially tilted measure. -/
noncomputable def partitionMass (μ : Measure Ω) (A : Ω → ℝ) (s : ℝ) : ENNReal :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (s * -A ω)) ∂μ

/-- The Gibbs density at the multiplier `s` of the base-scaled action. -/
noncomputable def tiltedLaw (μ : Measure Ω) (A : Ω → ℝ) (s : ℝ) : Measure Ω :=
  (partitionMass μ A s)⁻¹ • μ.withDensity
    (fun ω => ENNReal.ofReal (Real.exp (s * -A ω)))

theorem partitionMass_toReal (μ : Measure Ω) (A : Ω → ℝ) (hA : Measurable A) (s : ℝ) :
    (partitionMass μ A s).toReal = mgf (fun ω => -A ω) μ s := by
  unfold partitionMass mgf
  symm
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos (s * -A ω)).le)
    (Real.continuous_exp.measurable.comp (measurable_const.mul hA.neg)).aestronglyMeasurable

theorem tiltedMean_eq_integral (μ : Measure Ω) (A : Ω → ℝ) (hA : Measurable A) (V s : ℝ) :
    tiltedMean μ A V s = (∫ ω, A ω ∂tiltedLaw μ A s) / V := by
  have hf : Measurable (fun ω => ENNReal.ofReal (Real.exp (s * -A ω))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul hA.neg))
  rw [tiltedMean, tiltedLaw, integral_smul_measure, ENNReal.toReal_inv, partitionMass_toReal μ A hA s]
  rw [integral_withDensity_eq_integral_toReal_smul hf
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, div_eq_inv_mul]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => mul_comm _ _
/-- The bounded-action pressure theorem with spaces and measures varying along
the filter. Its remaining asymptotic input is precisely the pressure increment. -/
theorem tendsto_tiltedMean_of_pressure_increment
    {ι : Type*} {l : Filter ι} {Ωs : ι → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (μ : (n : ι) → Measure (Ωs n)) [∀ n, IsFiniteMeasure (μ n)]
    (A : (n : ι) → Ωs n → ℝ) (V : ι → ℝ)
    (hA : ∀ n, Measurable (A n)) (hB : ∀ n, ∃ B : ℝ, ∀ᵐ ω ∂μ n, |A n ω| ≤ B)
    (hV : ∀ᶠ n in l, 0 ≤ V n)
    (hinc : ∀ s > (0 : ℝ),
      Tendsto (fun n => logPressure (μ n) (A n) (V n) s -
        logPressure (μ n) (A n) (V n) 1) l (𝓝 (-(9 / 2 : ℝ) * Real.log s))) :
    Tendsto (fun n => tiltedMean (μ n) (A n) (V n) 1) l (𝓝 (9 / 2 : ℝ)) := by
  apply tendsto_scaledMean_of_pressure_increment
    (fun n => logPressure (μ n) (A n) (V n)) _ ?_ ?_ hinc
  · filter_upwards [hV] with n hn
    obtain ⟨_, hb⟩ := hB n
    exact convexOn_logPressure (μ n) (A n) (hA n) hb hn
  · exact Filter.Eventually.of_forall fun n => by
      obtain ⟨_, hb⟩ := hB n
      exact hasDerivAt_logPressure (μ n) (A n) (hA n) hb (V n) 1

/-- The same limit expressed directly as an expectation under the normalized
Gibbs density. -/
theorem tendsto_gibbsMean_of_pressure_increment
    {ι : Type*} {l : Filter ι} {Ωs : ι → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (μ : (n : ι) → Measure (Ωs n)) [∀ n, IsFiniteMeasure (μ n)]
    (A : (n : ι) → Ωs n → ℝ) (V : ι → ℝ)
    (hA : ∀ n, Measurable (A n)) (hB : ∀ n, ∃ B : ℝ, ∀ᵐ ω ∂μ n, |A n ω| ≤ B)
    (hV : ∀ᶠ n in l, 0 ≤ V n)
    (hinc : ∀ s > (0 : ℝ),
      Tendsto (fun n => logPressure (μ n) (A n) (V n) s -
        logPressure (μ n) (A n) (V n) 1) l (𝓝 (-(9 / 2 : ℝ) * Real.log s))) :
    Tendsto (fun n => (∫ ω, A n ω ∂tiltedLaw (μ n) (A n) 1) / V n) l (𝓝 (9 / 2 : ℝ)) := by
  have heq : (fun n => tiltedMean (μ n) (A n) (V n) 1) =
      fun n => (∫ ω, A n ω ∂tiltedLaw (μ n) (A n) 1) / V n :=
    funext fun n => tiltedMean_eq_integral (μ n) (A n) (hA n) (V n) 1
  rw [← heq]
  exact tendsto_tiltedMean_of_pressure_increment μ A V hA hB hV hinc
end BoundedAction
section WilsonModel

open Wilson.Pointwise
open scoped Quaternion

set_option maxHeartbeats 1000000 in
theorem continuous_totalAction {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] :
    Continuous (totalAction (L := L)) := by
  have heval (e : Site L × Fin 4) : Continuous (fun U : Configuration L => U e) :=
    continuous_apply e
  have hhol (x : Site L) (i j : Fin 4) :
      Continuous (fun U : Configuration L => holonomy U x i j) :=
    (((heval (x, i)).mul (heval (x + unitStep L i, j))).mul
      (heval (x + unitStep L j, i)).inv).mul (heval (x, j)).inv
  have hplaq (x : Site L) (d : Fin 6) :
      Continuous (fun U => plaquetteEnergy U x d) := by
    unfold plaquetteEnergy
    exact continuous_const.sub (Quaternion.continuous_re.comp
      (continuous_subtype_val.comp (hhol x (faceAxes d).1 (faceAxes d).2.1)))
  unfold totalAction
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun d _ => hplaq x d

private theorem measurable_scaledAction {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] (β : ℝ) :
    Measurable (fun U : Configuration L => β * totalAction U) :=
  (continuous_const.mul continuous_totalAction).measurable

/-- The exponential mass and the Wilson partition function agree at (seta). -/
theorem partitionMass_eq_wilson {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] (β s : ℝ) :
    partitionMass (referenceLaw L) (fun U => β * totalAction U) s =
      partitionFunction L (s * β) := by
  have he (U : Configuration L) : s * -(β * totalAction U) = -(s * β) * totalAction U := by ring
  simp only [partitionMass, partitionFunction, he]

theorem tiltedLaw_eq_wilson {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] (β s : ℝ) :
    tiltedLaw (referenceLaw L) (fun U => β * totalAction U) s =
      wilsonLaw L (s * β) := by
  have he (U : Configuration L) : s * -(β * totalAction U) = -(s * β) * totalAction U := by ring
  simp only [tiltedLaw, partitionMass_eq_wilson, wilsonLaw, he]

theorem logPressure_eq_wilson {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] (β s : ℝ) :
    logPressure (referenceLaw L) (fun U => β * totalAction U) (Fintype.card (Site L)) s =
      Real.log (partitionFunction L (s * β)).toReal / (Fintype.card (Site L) : ℝ) := by
  rw [logPressure, cgf, ← partitionMass_toReal _ _ (measurable_scaledAction β) s,
    partitionMass_eq_wilson]

/-- Section 2 of the paper, after the free-box comparison: convergence of the
actual Wilson pressure increments implies that the expected scaled action per
site under the actual Wilson law converges to (9/2). -/
theorem tendsto_wilsonActionMean_of_pressure_increment {ι : Type*} {l : Filter ι}
    (L : ι → Fin 4 → ℕ) [∀ n i, NeZero (L n i)] (β : ι → ℝ)
    (hinc : ∀ s > (0 : ℝ),
      Tendsto (fun n =>
        (Real.log (partitionFunction (L n) (s * β n)).toReal -
          Real.log (partitionFunction (L n) (β n)).toReal) / (Fintype.card (Site (L n)) : ℝ))
        l (𝓝 (-(9 / 2 : ℝ) * Real.log s))) :
    Tendsto (fun n =>
      (∫ U, β n * totalAction U ∂wilsonLaw (L n) (β n)) / (Fintype.card (Site (L n)) : ℝ))
      l (𝓝 (9 / 2 : ℝ)) := by
  have hB (n : ι) : ∃ B : ℝ, ∀ᵐ U ∂referenceLaw (L n), |β n * totalAction U| ≤ B := by
    refine ⟨|β n| * (12 * (Fintype.card (Site (L n)) : ℝ)), ?_⟩
    exact Filter.Eventually.of_forall fun U => by
      rw [abs_mul, abs_of_nonneg (totalAction_nonneg U)]
      exact mul_le_mul_of_nonneg_left (totalAction_le U) (abs_nonneg _)
  have h := tendsto_gibbsMean_of_pressure_increment (Ωs := fun n => Configuration (L n))
    (fun n => referenceLaw (L n)) (fun n U => β n * totalAction U)
    (fun n => Fintype.card (Site (L n))) (fun n => measurable_scaledAction (β n)) hB
    (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _) (fun s hs => by
      simpa only [logPressure_eq_wilson, one_mul, ← sub_div] using hinc s hs)
  simpa only [tiltedLaw_eq_wilson, one_mul] using h

end WilsonModel
#print axioms tendsto_deriv_of_convexOn
#print axioms tendsto_scaledMean_of_pressure_increment
#print axioms convexOn_logPressure
#print axioms hasDerivAt_logPressure
#print axioms tendsto_tiltedMean_of_pressure_increment
#print axioms tendsto_gibbsMean_of_pressure_increment
#print axioms tendsto_wilsonActionMean_of_pressure_increment

end Wilson.Pressure
