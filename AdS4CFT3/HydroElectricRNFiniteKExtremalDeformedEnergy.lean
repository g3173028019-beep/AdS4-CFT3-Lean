import AdS4CFT3.HydroElectricRNFiniteKPhysicalRigidity
import AdS4CFT3.HydroElectricRNFiniteKAdSTwoThroat
/-!
# Strict axial S-deformed coercivity survives extremality

The earlier linear bound proportional to 3−a degenerates at
a=3. The exact quadratic root equation gives the stronger
K+c₀−c>0 for every K>0 and all 0≤a≤3, including extremal RN.
Together with the actual double-zero lapse this proves a genuine
positive static energy in the full extremal exterior.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter

theorem exact_gap {a K c:ℝ} (ha:0≤a) (A:a≤3) (K0:0<K)
    (rt:rootEq a K c):0<K+c0 a-c:=by
  by_contra! h
  have cge:c0 a+K≤c:=by linarith
  have cp:0<c0 a:=by unfold c0;linarith
  have c0p:0≤c:=by linarith
  have d:K≤c-c0 a:=by linarith
  have m:=mul_le_mul_of_nonneg_left d c0p
  have n:=mul_le_mul_of_nonneg_right cge K0.le
  have v:4*a≤c0 a:=by unfold c0;linarith
  have b:=mul_le_mul_of_nonneg_right v K0.le
  unfold rootEq at rt
  nlinarith only [m,n,b,rt,sq_pos_of_pos K0]

theorem robust_deformed_bound {a K c u:ℝ} (ha:0≤a) (A:a≤3) (K0:0<K)
    (rt:rootEq a K c) (U:u∈Icc 0 1):
    0<min K (K+c0 a-c) ∧ min K (K+c0 a-c)≤Vdef a K c u:=by
  have G:=exact_gap ha A K0 rt
  refine ⟨lt_min K0 G,?_⟩
  unfold Vdef
  by_cases h:c≤c0 a
  · exact (min_le_left _ _).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h) U.1])
  · have h':0≤c-c0 a:=sub_nonneg.mpr (le_of_not_ge h)
    exact (min_le_right _ _).trans (by nlinarith [mul_nonneg h' (sub_nonneg.mpr U.2)])

lemma extreme_f_pos {u:ℝ} (U:u∈Ico 0 1):0<f 3 u:=by
  rw [exact_extreme_factor]
  exact mul_pos (sq_pos_of_pos (sub_pos.mpr U.2)) (by positivity [U.1])

lemma static_density_pos {K c u:ℝ} {y v:ℂ} (K0:0<K) (rt:rootEq 3 K c)
    (U:u∈Ioo 0 1) (yn:y≠0):
    0<density 3 K c u 0 y v:=by
  have f0:=extreme_f_pos ⟨U.1.le,U.2⟩
  have V0:0<Vdef 3 K c u:=let h:=robust_deformed_bound (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨U.1.le,U.2.le⟩;h.1.trans_le h.2
  have Y0:0<normSq y:=lt_of_le_of_ne (normSq_nonneg _) (fun h=>yn (normSq_eq_zero.mp h.symm))
  unfold density
  simp only [normSq_zero,zero_div,add_zero]
  exact add_pos_of_nonneg_of_pos (mul_nonneg f0.le (normSq_nonneg _)) (mul_pos V0 Y0)

lemma static_density_nn {K c u:ℝ} {y v:ℂ} (K0:0<K) (rt:rootEq 3 K c)
    (U:u∈Ioo 0 1):0≤density 3 K c u 0 y v:=by
  have f0:=extreme_f_pos ⟨U.1.le,U.2⟩
  have V0:0<Vdef 3 K c u:=let h:=robust_deformed_bound (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨U.1.le,U.2.le⟩;h.1.trans_le h.2
  unfold density
  simp only [normSq_zero,zero_div,add_zero]
  exact add_nonneg (mul_nonneg f0.le (normSq_nonneg _)) (mul_nonneg V0.le (normSq_nonneg _))

theorem extreme_static_energyD {K c u:ℝ} {Y D P:ℝ→ℂ}
    (A:Wave 3 K c 0 Y D P) (U:u∈Ioo 0 1):
    HasDerivAt (zeroFlux 3 Y P) (density 3 K c u 0 (Y u) (D u)) u:=by
  have yd:=A.field u U
  apply (dotD yd ((A.equation u U).fun_sub ((dD U.1.ne').ofReal_comp.fun_mul yd))).congr_deriv
  have e:=effective_potential (a:=3) (K:=K) (c:=c) U.1.ne'
  rw [A.momentum u U]
  unfold density
  rw [←e]
  simp only [dot,shift,d,dd,Complex.zero_re,Complex.zero_im,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,pow_two]
  field_simp [U.1.ne',(extreme_f_pos ⟨U.1.le,U.2⟩).ne'] <;>ring

lemma extreme_static_monotone {K c:ℝ} {Y D P:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:Wave 3 K c 0 Y D P):
    MonotoneOn (zeroFlux 3 Y P) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · intro u U;exact (extreme_static_energyD A U).continuousAt.continuousWithinAt
  · intro u U;exact (extreme_static_energyD A (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U
    rw [(extreme_static_energyD A (interior_subset U)).deriv]
    exact static_density_nn K0 rt (interior_subset U)

theorem no_extreme_static_dirichlet {K c:ℝ} {Y D P:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:Wave 3 K c 0 Y D P)
    (left:Filter.Tendsto (zeroFlux 3 Y P) (𝓝[>](0:ℝ)) (𝓝 0))
    (right:Filter.Tendsto (zeroFlux 3 Y P) (𝓝[<](1:ℝ)) (𝓝 0)):
    ∀u∈Ioo 0 1,Y u=0:=by
  have z:=zero_from_endpoints (extreme_static_monotone K0 rt A) left right
  intro u U
  by_contra h
  have E:(zeroFlux 3 Y P)=ᶠ[𝓝 u](fun _:ℝ=>0):=by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X using z x X
  have D:=((hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq E).deriv
  rw [(extreme_static_energyD A U).deriv] at D
  exact (static_density_pos K0 rt U h).ne' D

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter
