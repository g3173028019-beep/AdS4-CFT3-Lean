import AdS4CFT3.SphereAbelBridge

/-! Nontrivial cross-regulator equality: the conformal value of the full-window
Abel/edge-subtracted limit equals the independent spectral-zeta derivative. -/
namespace AdS4CFT3.Scalar.SphereFlow
open Real MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section

def oneCube (k:ℕ):ℝ:=1/((k:ℝ)+1)^3
theorem oneCube_pos (k:ℕ):0<oneCube k:=by unfold oneCube;positivity

theorem oneCube_summable:Summable oneCube:=by
  have H:=(Real.summable_one_div_nat_add_rpow 1 3).mpr (by norm_num)
  apply H.congr;intro n;simp[oneCube,abs_of_pos (show 0<(n:ℝ)+1 by positivity)]

theorem oneCube_zeta:(∑'k:ℕ,oneCube k)=(riemannZeta 3).re:=by
  have H:riemannZeta 3=((∑'n:ℕ,oneCube n:ℝ):ℂ):=by
    rw[zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1<(3:ℂ).re),Complex.ofReal_tsum]
    apply tsum_congr;intro k;norm_num[oneCube]
  rw[H,Complex.ofReal_re]

def dampedCube (g:ℕ→ℝ)(a:ℝ):ℝ:=∑'k:ℕ,a^(k+1)*g k

theorem dampedCube_sum (g:ℕ→ℝ)(hg:∀k:ℕ,|g k|≤oneCube k){a:ℝ}(ha:0≤a)(hA:a≤1):Summable (fun k:ℕ=>a^(k+1)*g k):=by
  apply oneCube_summable.of_norm_bounded;intro k
  change |a^(k+1)*g k|≤_;rw[abs_mul,abs_pow,abs_of_nonneg ha]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha hA)).trans (hg k)

theorem dampedCube_tendsto (g:ℕ→ℝ)(hg:∀k:ℕ,|g k|≤oneCube k):
    Tendsto (dampedCube g) (𝓝[<]1) (𝓝 (∑'k:ℕ,g k)):=by
  apply tendsto_tsum_of_dominated_convergence (f:=fun a:ℝ=>fun k:ℕ=>a^(k+1)*g k) oneCube_summable
  · intro k;simpa using (((continuousAt_id (x:=(1:ℝ))).pow (k+1)).mul_const (g k)).continuousWithinAt.tendsto (s:=Iio 1)
  · filter_upwards[nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Iio 1) (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)),self_mem_nhdsWithin] with a hp ha
    intro k;change |a^(k+1)*g k|≤_;rw[abs_mul,abs_pow,abs_of_pos (show 0<a from hp)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (show 0<a from hp).le (show a<1 from ha).le)).trans (hg k)

theorem half_abel_exact {a:ℝ}(ha:0≤a)(hA:a<1):
    abelIntegral a (1/2)=(1/(8*π^2))*dampedCube oneCube a:=by
  have H:=abel_modes_limit ha hA (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)
  have S:=(dampedCube_sum oneCube (fun k=>le_of_eq (abs_of_pos (oneCube_pos k))) ha hA.le).hasSum.mul_left (1/(8*π^2))
  apply tendsto_nhds_unique H
  convert S.tendsto_sum_nat using 1 <;> try rfl
  ext n;apply Finset.sum_congr rfl;intro k _
  rw[integrated_term_half];unfold oneCube;ring

theorem full_F_drop_conformal:fullFDrop (1/2)=sphereFDrop:=by
  have H:=abel_integral_limit (b:=1/2) (by norm_num) (by norm_num)
  have C:=((dampedCube_tendsto oneCube (fun k=>le_of_eq (abs_of_pos (oneCube_pos k)))).const_mul (1/(8*π^2)))
  have E:(fun a:ℝ=>abelIntegral a (1/2)) =ᶠ[𝓝[<]1] fun a=>1/(8*π^2)*dampedCube oneCube a:=by
    filter_upwards[nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Iio 1) (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)),self_mem_nhdsWithin] with a hp ha
    exact half_abel_exact (show 0<a from hp).le ha
  have J:=tendsto_nhds_unique (H.congr' E) C
  rw[J,sphereFDrop_exact,oneCube_zeta];ring

#print axioms full_F_drop_conformal
end
end AdS4CFT3.Scalar.SphereFlow
