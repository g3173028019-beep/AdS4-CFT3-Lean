import AdS4CFT3.ThermalCuspStable

/-! The same real cusp for every fixed positive momentum cutoff and every
finite Matsubara cutoff retaining the zero mode. The analytic linear
response is removed modewise; the nonzero modes admit an explicit
quadratic bound rather than being set to zero by definition. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def finiteStable (s b δ:ℝ)(I:Finset ℤ):ℝ:=∑n∈I,stableMode s b δ n
lemma bare_gap_le {s:ℝ}(S:0<s)(U:s<1)(n:ℤ)(k:ℝ):staticGap s k≤thermalHess s (criticalRobin s) n k:=by
  have J:=(mode_euclid_strict S U k).antitoneOn (show (0:ℝ)≤0 from le_refl _) (abs_nonneg (n:ℝ)) (abs_nonneg (n:ℝ))
  exact sub_le_sub_left J _
lemma stable_hess_add (s δ k:ℝ)(n:ℤ):thermalHess s (criticalRobin s+δ) n k=thermalHess s (criticalRobin s) n k+δ:=by unfold thermalHess;ring
lemma stableInt_meas {s:ℝ}(S:0<s)(U:s<1)(δ:ℝ)(n:ℤ):Measurable (stableInt s δ n):=by
  have C:Continuous (fun k=>euclidRobin s k |(n:ℝ)|):=continuous_iff_continuousAt.mpr (fun k=>euclid_xi_cont S U k (abs_nonneg _))
  have M(q:ℝ):Measurable (thermalHess s q n):=(continuous_const.sub C).measurable
  exact plWeight_cont.measurable.mul ((Real.measurable_log.comp ((M _).div (M _))).sub (measurable_const.div (M _)))
lemma stableInt_envelope {s δ k:ℝ}(S:0<s)(U:s<1)(D:0≤δ)(n:ℤ)(X:0<k):
    ‖stableInt s δ n k‖≤plWeight k*(δ/thermalHess s (criticalRobin s) n k) ∧
    ‖stableInt s δ n k‖≤plWeight k*(δ/thermalHess s (criticalRobin s) n k)^2:=by
  let e:=thermalHess s (criticalRobin s) n k;have E:0<e:=(staticGap_pos S U X).trans_le (bare_gap_le S U n k)
  have Q:0≤δ/e:=div_nonneg D E.le
  have J:=cuspK_bounds Q (show (0:ℝ)<1 from zero_lt_one)
  simp only[cuspK,one_pow,div_one,one_mul,mul_one] at J
  rw[stableInt,stable_hess_add,show (thermalHess s (criticalRobin s) n k+δ)/thermalHess s (criticalRobin s) n k=1+δ/e by change (e+δ)/e=_;field_simp[E.ne'],norm_mul,Real.norm_eq_abs (plWeight k),abs_of_pos (plWeight_pos X),Real.norm_eq_abs]
  exact ⟨mul_le_mul_of_nonneg_left J.2.1 (plWeight_pos X).le,mul_le_mul_of_nonneg_left J.2.2 (plWeight_pos X).le⟩
lemma stableInt_integrable {s δ:ℝ}(S:0<s)(U:s<1)(D:0≤δ)(b:ℝ)(n:ℤ):
    IntegrableOn (stableInt s δ n) (Ioo (0:ℝ) b):=by
  obtain ⟨_,_,M,h,M0,H0,J⟩:=cusp_inputs S U b
  apply (integrableOn_const (C:=δ*(M*h)) (by simp [Real.volume_Ioo])).mono' (stableInt_meas S U δ n).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with k K
  have R:=J k K;have X:=staticGap_pos S U K.1
  have A:plWeight k*(δ/thermalHess s (criticalRobin s) n k)≤plWeight k*(δ/staticGap s k):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left D X (bare_gap_le S U n k)) (plWeight_pos K.1).le
  apply ((stableInt_envelope S U D n K.1).1.trans A).trans
  rw[show plWeight k*(δ/staticGap s k)=δ*(weightQuot k*gapInv s k) by unfold weightQuot gapInv;field_simp[K.1.ne',X.ne'] <;> ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ((le_abs_self _).trans R.1) R.2.2 R.2.1 M0) D
lemma massive_remainder {s b δ:ℝ}(S:0<s)(U:s<1)(B:0<b)(D:0≤δ){n:ℤ}(N:n≠0):
    ‖stableMode s b δ n‖≤1/(4*Real.pi)*(δ/(criticalRobin s-euclidRobin s 0 1))^2*indexVol b:=by
  let m:=criticalRobin s-euclidRobin s 0 1;have G:0<m:=excited_gap S U
  have Q:IntegrableOn (fun k=>(δ/m)^2*plWeight k) (Ioo (0:ℝ) b):=
    (plWeight_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _
  have L:‖∫k in Ioo (0:ℝ) b,stableInt s δ n k‖≤∫k in Ioo (0:ℝ) b,(δ/m)^2*plWeight k:=by
    apply norm_integral_le_of_norm_le Q
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with k K
    have E:m≤thermalHess s (criticalRobin s) n k:=sub_le_sub_left (mat_excited S U N K.1.le) _
    have Y:0≤δ/thermalHess s (criticalRobin s) n k:=div_nonneg D (G.le.trans E)
    have Z:δ/thermalHess s (criticalRobin s) n k≤δ/m:=div_le_div_of_nonneg_left D G E
    rw[mul_comm ((δ/m)^2)];exact (stableInt_envelope S U D n K.1).2.trans (mul_le_mul_of_nonneg_left ((sq_le_sq₀ Y (Y.trans Z)).mpr Z) (plWeight_pos K.1).le)
  rw[integral_const_mul,←vol_Ioo B.le] at L
  rw[stableMode,norm_mul,Real.norm_eq_abs (1/(4*Real.pi)),abs_of_pos (by positivity : 0<1/(4*Real.pi)),mul_assoc]
  exact mul_le_mul_of_nonneg_left L (by positivity)
lemma massive_germ {s b:ℝ}(S:0<s)(U:s<1)(B:0<b){n:ℤ}(N:n≠0):
    Tendsto (fun δ:ℝ=>stableMode s b δ n/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 0):=by
  let m:=criticalRobin s-euclidRobin s 0 1;have M:0<m:=excited_gap S U
  let C:=1/(4*Real.pi)*indexVol b/m^2
  have P:Tendsto (fun δ:ℝ=>C*Real.sqrt δ) (𝓝[>]0) (𝓝 0):=by
    simpa only[Real.sqrt_zero,mul_zero] using (Real.continuous_sqrt.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=0)).const_mul C
  apply squeeze_zero_norm' _ P
  filter_upwards [self_mem_nhdsWithin] with δ V;have D:0<δ:=V;let y:=Real.sqrt δ;have Y:0<y:=Real.sqrt_pos.mpr D;have E:y^2=δ:=Real.sq_sqrt D.le
  rw[norm_div,Real.norm_eq_abs (δ^(3/2:ℝ)),abs_of_pos (Real.rpow_pos_of_pos D _),←sqrt_cube D.le]
  apply (div_le_div_of_nonneg_right (massive_remainder S U B D.le N) (pow_nonneg Y.le 3)).trans_eq
  change 1/(4*Real.pi)*(δ/m)^2*indexVol b/y^3=C*y
  rw[←E];unfold C;field_simp[M.ne',Real.pi_ne_zero,Y.ne'] <;> ring
theorem finite_stable_cusp {s b:ℝ}(S:0<s)(U:s<1)(B:0<b)(I:Finset ℤ)(Z:0∈I):
    Tendsto (fun δ:ℝ=>finiteStable s b δ I/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 (-indexAmplitude s)):=by
  have H(n:ℤ):Tendsto (fun δ:ℝ=>stableMode s b δ n/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 (if n=0 then -indexAmplitude s else 0)):=by
    by_cases N:n=0
    · subst n;simpa using stable_zero_cusp S U B
    · simpa only[if_neg N] using massive_germ S U B N
  have J:=tendsto_finsetSum I (fun n _=>H n);simp only[Finset.sum_ite_eq',if_pos Z] at J
  apply J.congr;intro δ;dsimp only[finiteStable];rw[Finset.sum_div]
/-- Stable real cusp and unstable imaginary phase have opposite, equally
sized, independently evaluated leading coefficients. -/
theorem two_sided_thermal_cusp {s b ref:ℝ}(S:0<s)(U:s<1)(B:0<b)(I:Finset ℤ)(Z:0∈I)(R:criticalRobin s<ref):
    0 < indexAmplitude s ∧
    (∀δ≥0,∀n:ℤ,IntegrableOn (stableInt s δ n) (Ioo (0:ℝ) b)) ∧
    Tendsto (fun δ:ℝ=>finiteStable s b δ I/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 (-indexAmplitude s)) ∧
    Tendsto (fun δ:ℝ=>phaseTrace s (criticalRobin s-δ) ref/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 (indexAmplitude s)):=by
  have E:=thermal_index_onset S U R
  exact ⟨E.1,fun δ D n=>stableInt_integrable S U D b n,finite_stable_cusp S U B I Z,E.2⟩
#print axioms two_sided_thermal_cusp
end
end AdS4CFT3.Scalar.Thermal
