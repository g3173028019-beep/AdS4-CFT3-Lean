import AdS4CFT3.ThermalHairPolarDynamicUVPhaseLimits
import AdS4CFT3.ThermalHairPolarDynamicActualBlocks
import AdS4CFT3.ThermalHairPolarDynamicFrequencyShift

/-!
# Physical Dirichlet BF boundary term in the coupled energy identity

For pure response data, the unshifted scalar energy need not vanish.
The shift Π_W ↦ Π_W + 3γ r s W is exactly the BF completion at infinity.
The counterterm cancels the leading normal momentum, including the
metric correction in W and the finite-hair frame mixing. The angular
gravitational shift tends to zero; the frequency drift-removing
off-diagonal shift has vanishing energy trace as well.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex ComplexConjugate
open scoped Topology

def bfGravShift (r d s Z lam:ℂ):ℂ:=
  -lam^2*(lam+2)/(r*ell r d s Z lam^2)

theorem uv_grav_shift_zero {d s Z p:ℝ→ℂ} (G:MetricInfinity d s Z p) {lam:ℂ} (ln:lam+2≠0):
    Tendsto (fun r:ℝ=>bfGravShift r (d r) (s r) (Z r) lam) atTop (𝓝 0):=by
  have H:=((inv_radius_limit.const_mul (-lam^2*(lam+2))).div ((uv_ell_limit G lam).pow 2) (pow_ne_zero 2 ln))
  apply (show Tendsto (fun r:ℝ=> -lam^2*(lam+2)*(r:ℂ)⁻¹/(ell r (d r) (s r) (Z r) lam)^2)
    atTop (𝓝 0) by simpa [Pi.div_def] using H).congr'
  filter_upwards with r
  dsimp [bfGravShift];simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem uv_frequency_shift_limits {d s Z p:ℝ→ℂ} (G:MetricInfinity d s Z p) {γ lam:ℂ} (ln:lam+2≠0):
    Tendsto (fun r:ℝ=>freqCross r (d r) (s r) (Z r) (p r) γ lam/(r:ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun r:ℝ=>freqDiagonal r (d r) (s r) (Z r) (p r) γ lam) atTop (𝓝 0):=by
  have T:=uv_total_limit G γ lam
  have H:=((G.scalarGradient.const_mul (4*γ)).div T ln)
  have J:=((((G.lapse.mul (G.scalarGradient.pow 2)).mul inv_radius_limit).const_mul (-4*γ*lam)).div
    (T.mul (uv_ell_limit G lam)) (mul_ne_zero ln ln))
  refine ⟨?_,?_⟩
  · apply (show Tendsto (fun r:ℝ=>4*γ*((r:ℂ)^2*p r)/total r (d r) (s r) (Z r) (p r) γ lam)
      atTop (𝓝 0) by simpa [Pi.div_def] using H).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ),T.eventually_ne ln] with r rn tn
    dsimp [freqCross];field_simp [Complex.ofReal_ne_zero.mpr rn,tn] <;> ring
  · apply (show Tendsto (fun r:ℝ=> -4*γ*lam*(d r*((r:ℂ)^2*p r)^2*(r:ℂ)⁻¹)/
        (total r (d r) (s r) (Z r) (p r) γ lam*ell r (d r) (s r) (Z r) lam))
      atTop (𝓝 0) by simpa [Pi.div_def] using J).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ),T.eventually_ne ln,(uv_ell_limit G lam).eventually_ne ln] with r rn tn en
    dsimp [freqDiagonal];field_simp [Complex.ofReal_ne_zero.mpr rn,tn,en] <;> ring

theorem uv_scalar_renormalized_pair {d s Z p b log weight:ℝ→ℂ} (G:MetricInfinity d s Z p)
    (L:BoundaryWeight log weight) {γ lam z h j β:ℂ} (ln:lam+2≠0)
    {w:ℝ→Cell} (M:MetricTrace z w 0 h j) (BF:BFPacket log weight s w 0 β)
    (sn:∀ᶠ r in atTop,s r≠0) (B:Tendsto (fun r:ℝ=>(r:ℂ)*b r) atTop (𝓝 0)):
    Tendsto (fun r:ℝ=>conj (read r (s r) (p r) z (w r)).scalar*
      (scalarMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam (read r (s r) (p r) z (w r))+
        3*γ*(r:ℂ)*s r*(read r (s r) (p r) z (w r)).scalar)) atTop (𝓝 0):=by
  let W:=fun r:ℝ=>(read r (s r) (p r) z (w r)).scalar
  let K:=fun r:ℝ=>formK r (d r) (s r) (Z r) (p r) γ lam
  let D:=fun r:ℝ=>formD r (d r) (s r) (Z r) (p r) (b r) γ lam
  obtain ⟨X,N,V⟩:=scalar_BF_sourcefree_limits L BF
  obtain ⟨W₀,W₁⟩:=uv_scalar_coordinate G L M BF
  obtain ⟨Q₀,Q₁,Q⟩:=uv_scalar_normal_scaled G L BF sn
  obtain ⟨ps,P,Zr⟩:=uv_scalar_speed_products G
  have C:Tendsto (fun r:ℝ=>(r:ℂ)*w r 2) atTop (𝓝 (-h/2)):=by simpa using M.size
  have K₀:=uv_formK_limit G γ lam ln
  have D₀:=uv_formD_scaled_limit G γ lam ln B
  have H:Tendsto (fun r:ℝ=>3*γ-(3/2)*K r) atTop (𝓝 0):=by
    convert (tendsto_const_nhds.sub (K₀.const_mul (3/2))) using 1
    ring
  have Wc: Tendsto (fun r:ℝ=>conj (weight r*W r)) atTop (𝓝 (conj β)):=
    Complex.continuous_conj.continuousAt.tendsto.comp W₀
  have wc: Tendsto (fun r:ℝ=>conj ((r:ℂ)*W r)) atTop (𝓝 0):=by
    simpa [Function.comp_def,W] using Complex.continuous_conj.continuousAt.tendsto.comp W₁
  have E:= (Wc.mul ((K₀.mul Q).add ((H.mul G.speed).mul X))).sub
    (wc.mul ((D₀.mul C).add ((C.mul ps).const_mul (3*γ))))
  apply (show Tendsto (fun r:ℝ=>conj (weight r*W r)*
      (K r*((w r 4+(3/2)*(r:ℂ)*s r*w r 3)/weight r)+
       (3*γ-(3/2)*K r)*(s r/(r:ℂ)^2)*(weight r*w r 3))-
      conj ((r:ℂ)*W r)*(D r/(r:ℂ)^2*((r:ℂ)*w r 2)+3*γ*((r:ℂ)*w r 2*(p r*s r))))
      atTop (𝓝 0) by simpa [K,D] using E).congr'
  filter_upwards [L.real,L.square,L.nonzero_weight,eventually_ne_atTop (0:ℝ)] with r real eq wn rn
  have r0:=Complex.ofReal_ne_zero.mpr rn
  rw [map_mul,map_mul,real,Complex.conj_ofReal]
  dsimp only [W,K,D,scalarMomentum,read]
  field_simp [r0,wn]
  ring_nf
  rw [eq]
  ring

theorem uv_renormalized_geometric_pair {d s Z p b log weight:ℝ→ℂ} (G:MetricInfinity d s Z p)
    (L:BoundaryWeight log weight) {γ lam z h j β:ℂ} (ln:lam+2≠0) (zn:z≠0)
    {w:ℝ→Cell} (M:MetricTrace z w 0 h j) (BF:BFPacket log weight s w 0 β)
    (sn:∀ᶠ r in atTop,s r≠0) (B:Tendsto (fun r:ℝ=>(r:ℂ)*b r) atTop (𝓝 0)):
    Tendsto (fun r:ℝ=>conj (read r (s r) (p r) z (w r)).grav*
      (gravMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam z (read r (s r) (p r) z (w r))+
        bfGravShift r (d r) (s r) (Z r) lam*(read r (s r) (p r) z (w r)).grav)) atTop (𝓝 0):=by
  have X:=uv_grav_coordinate G zn M
  have A:=uv_grav_momentum_zero (γ:=γ) G L ln M BF sn B
  have H: Tendsto (fun r:ℝ=>conj (read r (s r) (p r) z (w r)).grav) atTop (𝓝 (conj (-h/2-j/(2*z)))):=
    Complex.continuous_conj.continuousAt.tendsto.comp X
  simpa using H.mul (A.add ((uv_grav_shift_zero G ln).mul X))

#print axioms uv_scalar_renormalized_pair
#print axioms uv_renormalized_geometric_pair
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
