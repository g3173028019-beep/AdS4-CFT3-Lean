import AdS4CFT3.ScalarRobinTime

/-! Reflection positivity of the mixed, non-scale-invariant two-point
kernel. Its positive spectral factor is an actual finite integral for
every finite family of insertions strictly to one side of the time plane. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real ComplexConjugate MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem slice_bound {E τ:ℝ}(hE:0<E)(hτ:0<τ): massiveTime E τ ≤ (1/(2*τ))*(1/E^2) := by
  have hl: (E*τ)*exp (-(E*τ))≤1:= (mul_exp_neg_le_exp_neg_one _).trans (exp_le_one_iff.mpr (by norm_num))
  unfold massiveTime;rw[abs_of_pos hτ,neg_mul];field_simp; nlinarith

/-- Absolute convergence at EACH strictly positive time, including zero
spatial momentum and including s≤1/2 (when the zero-time slice may diverge). -/
theorem timeIntegrand_slice {s f c q τ:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(hτ:0<τ):
   IntegrableOn (fun t=>timeIntegrand s f c q t τ) (Ioi 0) := by
  apply ((Stieltjes_nonneg hs ht hf hc hq).1.const_mul (1/(2*τ))).mono'
  · exact ((timeIntegrand_meas hs f c q).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht'
    have hr:0<density s f c t:=density_pos hs ht hc ht' _
    have hE:0<massEnergy q t:=sqrt_pos.mpr (add_pos_of_nonneg_of_pos hq ht')
    have hEsq:(massEnergy q t)^2=q+t:=sq_sqrt (add_pos_of_nonneg_of_pos hq ht').le
    have H:=mul_le_mul_of_nonneg_left (slice_bound hE hτ) hr.le
    unfold timeIntegrand;rw[Real.norm_of_nonneg (mul_nonneg hr.le (massiveTime_nonneg hE τ))]
    rw[hEsq] at H;calc
      _ ≤ _ := H
      _ = _ := by ring

def timeFeature {ι:Type*}[Fintype ι](τ:ι→ℝ)(a:ι→ℂ)(E:ℝ):ℂ:=∑i,a i*((exp (-E*τ i):ℝ):ℂ)
def reflectedGram {ι:Type*}[Fintype ι](s f c q:ℝ)(τ:ι→ℝ)(a:ι→ℂ):ℂ:=
  ∑i,∑j,conj (a i)*a j*(timeKernel s f c q (τ i+τ j):ℂ)

private theorem gram_point {ι:Type*}[Fintype ι](s f c q t:ℝ)(τ:ι→ℝ)(hτ:∀i,0<τ i)(a:ι→ℂ):
    (∑i,∑j,conj (a i)*a j*(timeIntegrand s f c q t (τ i+τ j):ℂ))=
    ((density s f c t/(2*massEnergy q t)*‖timeFeature τ a (massEnergy q t)‖^2:ℝ):ℂ) := by
  let E:=massEnergy q t
  have hfactor(i j:ι):exp (-E*(τ i+τ j))=exp (-E*τ i)*exp (-E*τ j):=by rw[mul_add,exp_add]
  rw[Complex.ofReal_mul,←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  rw[mul_comm (conj (timeFeature τ a (massEnergy q t))) (timeFeature τ a (massEnergy q t))]
  unfold timeFeature
  simp only[map_sum,Finset.sum_mul,Finset.mul_sum,map_mul,Complex.conj_ofReal]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
  unfold timeIntegrand massiveTime;rw[abs_of_pos (add_pos (hτ i) (hτ j))]
  rw[hfactor i j];unfold E;push_cast;ring

/-- Exact Hilbert-space Gram factorization and nonnegativity of the
two-point reflected quadratic form for arbitrary complex weights. -/
theorem reflection_positivity {ι:Type*}[Fintype ι]{s f c q:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)
    (τ:ι→ℝ)(hτ:∀i,0<τ i)(a:ι→ℂ):
    reflectedGram s f c q τ a =
      ((∫t in Ioi (0:ℝ),density s f c t/(2*massEnergy q t)*‖timeFeature τ a (massEnergy q t)‖^2:ℝ):ℂ) ∧
    0≤(reflectedGram s f c q τ a).re := by
  let Z:=fun (i j:ι)(t:ℝ)=>conj (a i)*a j*(timeIntegrand s f c q t (τ i+τ j):ℂ)
  have hI(i j:ι):IntegrableOn (Z i j) (Ioi 0):=(timeIntegrand_slice hs ht hf hc hq (add_pos (hτ i) (hτ j))).ofReal.const_mul _
  have he:reflectedGram s f c q τ a =
      ((∫t in Ioi (0:ℝ),density s f c t/(2*massEnergy q t)*‖timeFeature τ a (massEnergy q t)‖^2:ℝ):ℂ) := by
    calc
      _ = ∫t in Ioi (0:ℝ),∑i,∑j,Z i j t := by
        rw[integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j))]
        simp_rw[integral_finsetSum _ (fun j _=>hI _ j),Z,integral_const_mul,integral_complex_ofReal]
        rfl
      _ = _ := by rw[←integral_complex_ofReal];exact setIntegral_congr_fun measurableSet_Ioi (fun t _=>gram_point s f c q t τ hτ a)
  refine ⟨he,?_⟩;rw[he,Complex.ofReal_re]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht'
  exact mul_nonneg (div_nonneg (density_pos hs ht hc ht' f).le (mul_nonneg (by norm_num) (sqrt_nonneg _))) (sq_nonneg _)

#print axioms reflection_positivity
end
end AdS4CFT3.Scalar.RobinSpectral
