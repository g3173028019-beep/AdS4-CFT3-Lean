import AdS4CFT3.ThermalHairPolarDynamicJointScalarFaceQuotient

/-! Actual joint physical normalized Robin scalar potential:
the exact UV inverse-radius square quotient and uniform speed
multiply the already verified joint true BF face bound. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter
open scoped Topology

set_option maxHeartbeats 300000 in
theorem joint_robin_scalar_UV_bound {X:Type*} {F:Filter X} {g l C:ℝ}
    {x:X → Coordinates} {r theta tau:X→ℝ}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0)
    (H:Tendsto x F (𝓝 (uvOrigin l))) (R:Tendsto r F atTop)
    (Th:Tendsto theta F (𝓝 0)) (C1:1≤C)
    (rho:∀ᶠ w in F,x w 5=(r w)⁻¹^2)
    (F0:∀ᶠ w in F,|x w 1-x w 0|≤C*x w 5)
    (M0:∀ᶠ w in F,|x w 6+9/4|≤C*x w 5)
    (Tau:∀ᶠ w in F,tau w=-(theta w)^2):
    ∃ K:ℝ,0≤K∧∀ᶠ w in F,
    ‖robinNormalizedScalar (fromCoordinates g l (x w)) (r w) (theta w) (tau w)‖≤K:=by
  let q:=fun w=>fromCoordinates g l (x w)
  obtain ⟨K,Kp,Z⟩:=joint_robin_scalar_UV_scaled_quotient_bound (X:=X) (F:=F) (g:=g) (l:=l) (C:=C) (x:=x) (r:=r) (theta:=theta) gn ln l2 H R Th C1 rho F0 M0
  have f:Tendsto (fun w=>(q w).F) F (𝓝 1):=(tendsto_pi_nhds.mp H) 1
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [Z,rho,Tau,R.eventually (eventually_gt_atTop (0:ℝ)),
    f.norm.eventually (Iio_mem_nhds (by norm_num:‖(1:ℝ)‖<2))] with w z rw tw rp fw
  have id:robinNormalizedScalar (q w) (r w) (theta w) (tau w)=(q w).F*(robinV22scaled (q w) (theta w)/x w 5):=by
    unfold robinNormalizedScalar
    rw [tw,robin_V22scale_uv,rw]
    field_simp [rp.ne'] <;> ring
  rw [id,norm_mul]
  exact mul_le_mul fw.le z (norm_nonneg _) (by norm_num)

#print axioms joint_robin_scalar_UV_bound
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
