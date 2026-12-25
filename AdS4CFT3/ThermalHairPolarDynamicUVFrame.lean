import AdS4CFT3.ThermalHairPolarDynamicCanonicalForm
import AdS4CFT3.ThermalHairPolarFluxUVMetric

/-!
# Exact asymptotic kinetic/Darboux frame on compact AdS4 slices

Using the archived metric end rates, L tends to λ+2, T has the same
limit, and the finite-hair canonical coefficients have the correct
large-radius weights. The extra background force assumption r b→0
is the ordinary BF potential-gradient decay; no faster pointwise
expansion is assumed. In particular the apparently quartic r terms
in the scalar cross momentum cancel by the exact compact L identity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex
open scoped Topology

theorem inv_radius_limit : Tendsto (fun r:ℝ=>(r:ℂ)⁻¹) atTop (𝓝 0):=by
  simpa [Function.comp_def,Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))

theorem uv_ell_limit {d s Z p : ℝ→ℂ} (G : MetricInfinity d s Z p) (lam:ℂ):
    Tendsto (fun r:ℝ=>ell r (d r) (s r) (Z r) lam) atTop (𝓝 (lam+2)):=by
  have h:= (G.compactCurvature.const_mul 2).add (G.lapse.const_mul lam)
  apply (show Tendsto (fun r:ℝ=>2*((r:ℂ)^2*Z r/2-(r:ℂ)*s r)/(r:ℂ)+lam*d r)
      atTop (𝓝 (lam+2)) by convert h using 1 <;> first | (funext r;ring) | ring).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
  dsimp [ell];field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

theorem uv_scalar_speed_products {d s Z p : ℝ→ℂ} (G : MetricInfinity d s Z p):
    Tendsto (fun r:ℝ=>p r*s r) atTop (𝓝 0) ∧
    Tendsto (fun r:ℝ=>(r:ℂ)^2*p r^2*s r) atTop (𝓝 0) ∧
    Tendsto (fun r:ℝ=>Z r/r) atTop (𝓝 2):=by
  have a:=G.scalarGradient.mul G.speed
  have b:= (G.scalarGradient.pow 2).mul G.speed
  have h: Tendsto (fun r:ℝ=>((r:ℂ)^2*Z r/2-(r:ℂ)*s r)/(r:ℂ)) atTop (𝓝 1):=G.compactCurvature
  have c:=((h.const_mul 2).mul (inv_radius_limit.pow 2)).add (G.speed.const_mul 2)
  refine ⟨?_,?_,?_⟩
  · apply (show Tendsto (fun r:ℝ=>(r:ℂ)^2*p r*(s r/(r:ℂ)^2)) atTop (𝓝 0) by simpa using a).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
    field_simp [Complex.ofReal_ne_zero.mpr rn]
  · apply (show Tendsto (fun r:ℝ=>((r:ℂ)^2*p r)^2*(s r/(r:ℂ)^2)) atTop (𝓝 0) by simpa using b).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
    field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring
  · apply (show Tendsto (fun r:ℝ=>2*(((r:ℂ)^2*Z r/2-(r:ℂ)*s r)/(r:ℂ))*((r:ℂ)⁻¹)^2+2*(s r/(r:ℂ)^2))
        atTop (𝓝 2) by simpa using c).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
    field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

theorem uv_total_limit {d s Z p : ℝ→ℂ} (G : MetricInfinity d s Z p) (γ lam:ℂ):
    Tendsto (fun r:ℝ=>total r (d r) (s r) (Z r) (p r) γ lam) atTop (𝓝 (lam+2)):=by
  obtain ⟨a,b,c⟩:=uv_scalar_speed_products G
  have j: Tendsto (fun r:ℝ=>ell r (d r) (s r) (Z r) lam+2*γ*((r:ℂ)^2*p r^2*s r))
      atTop (𝓝 (lam+2)):=by simpa using (uv_ell_limit G lam).add (b.const_mul (2*γ))
  apply j.congr'
  filter_upwards with r;dsimp [total];ring

theorem uv_formK_limit {d s Z p : ℝ→ℂ} (G : MetricInfinity d s Z p) (γ lam:ℂ) (ln:lam+2≠0):
    Tendsto (fun r:ℝ=>formK r (d r) (s r) (Z r) (p r) γ lam) atTop (𝓝 (2*γ)):=by
  have h:=((uv_ell_limit G lam).const_mul (2*γ)).div (uv_total_limit G γ lam) ln
  have e:2*γ*(lam+2)/(lam+2)=2*γ:=by field_simp [ln]
  rw [e] at h;exact h

theorem formD_reorganized (r d s Z p b γ lam : ℂ):
    formD r d s Z p b γ lam =
      -2*γ*r^2*(p*ell r d s Z lam*(r*Z+2*s)-d*(lam+2)*p*s-b*d*r*ell r d s Z lam)/
        total r d s Z p γ lam:=by
  dsimp [formD,ell];ring

theorem uv_formD_scaled_limit {d s Z p b : ℝ→ℂ} (G : MetricInfinity d s Z p) (γ lam:ℂ)
    (ln:lam+2≠0) (B:Tendsto (fun r:ℝ=>(r:ℂ)*b r) atTop (𝓝 0)):
    Tendsto (fun r:ℝ=>formD r (d r) (s r) (Z r) (p r) (b r) γ lam/(r:ℂ)^2) atTop (𝓝 0):=by
  obtain ⟨ps,P,Zr⟩:=uv_scalar_speed_products G
  have L:=uv_ell_limit G lam;have T:=uv_total_limit G γ lam
  have Q:= ((G.scalarGradient.mul L).mul (Zr.add (G.speed.const_mul 2))).sub
    ((G.lapse.const_mul (lam+2)).mul ps)
  have H: Tendsto (fun r:ℝ=>(r:ℂ)^2*p r*ell r (d r) (s r) (Z r) lam*
      (Z r/r+2*(s r/(r:ℂ)^2))-((lam+2)*d r)*(p r*s r)-
      ((r:ℂ)*b r)*d r*ell r (d r) (s r) (Z r) lam) atTop (𝓝 0):=by
    simpa using Q.sub ((B.mul G.lapse).mul L)
  apply (show Tendsto (fun r:ℝ=> -2*γ*(_)/total r (d r) (s r) (Z r) (p r) γ lam) atTop (𝓝 0) by
    simpa [Pi.div_def] using (H.const_mul (-2*γ)).div T ln).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ),T.eventually_ne ln] with r rn tn
  rw [formD_reorganized]
  field_simp [Complex.ofReal_ne_zero.mpr rn,tn] <;> ring

theorem uv_formA_limit {d s Z p b : ℝ→ℂ} (G : MetricInfinity d s Z p) (γ lam:ℂ)
    (ln:lam+2≠0) (B:Tendsto (fun r:ℝ=>(r:ℂ)*b r) atTop (𝓝 0)):
    Tendsto (fun r:ℝ=>formA r (d r) (s r) (Z r) (p r) (b r) γ lam) atTop (𝓝 lam):=by
  obtain ⟨ps,P,Zr⟩:=uv_scalar_speed_products G
  have T:=uv_total_limit G γ lam
  have a:=(((G.scalarGradient.pow 2).mul Zr).const_mul (2*γ)).sub
    ((((B.mul G.lapse).mul G.scalarGradient)).const_mul (2*γ))
  have h:=((G.lapse.const_mul lam).mul (((a.add (G.lapse.const_mul lam)).add
     (G.lapse.const_mul 2)).add (P.const_mul (4*γ)))).div T ln
  have e:lam* (0^2*2*(2*γ)-0*1*0*(2*γ)+lam*1+2*1+4*γ*0)/(lam+2)=lam:=by
    field_simp [ln] <;> ring
  have h': Tendsto (fun r:ℝ=>lam*d r*(2*γ*((r:ℂ)^2*p r)^2*(Z r/r)-
      2*γ*((r:ℂ)*b r)*d r*((r:ℂ)^2*p r)+lam*d r+2*d r+4*γ*((r:ℂ)^2*p r^2*s r))/
      total r (d r) (s r) (Z r) (p r) γ lam) atTop (𝓝 lam):=by
    convert h using 1
    · funext r;dsimp only [Pi.div_def];ring
    · congr 1
      field_simp [ln] <;> ring
  apply h'.congr'
  filter_upwards [eventually_ne_atTop (0:ℝ),T.eventually_ne ln] with r rn tn
  dsimp [formA];field_simp [Complex.ofReal_ne_zero.mpr rn,tn] <;> ring

theorem uv_formB_scaled_limit {d s Z p b : ℝ→ℂ} (G : MetricInfinity d s Z p) (γ lam z:ℂ)
    (ln:lam+2≠0) (B:Tendsto (fun r:ℝ=>(r:ℂ)*b r) atTop (𝓝 0)):
    Tendsto (fun r:ℝ=>formB r (d r) (s r) (Z r) (p r) (b r) γ lam z/(r:ℂ)) atTop (𝓝 0):=by
  obtain ⟨ps,P,Zr⟩:=uv_scalar_speed_products G
  have T:=uv_total_limit G γ lam
  have a:= (Zr.mul G.lapse).mul G.scalarGradient
  have q:=(((a.const_mul lam).sub (((B.mul (G.lapse.pow 2))).const_mul lam)).add
      ((G.lapse.mul ps).const_mul (2*lam))).add (G.scalarGradient.const_mul (2*z^2))
  have h: Tendsto (fun r:ℝ=>2*γ*(lam*(Z r/r*d r*((r:ℂ)^2*p r))-
      lam*((r:ℂ)*b r*d r^2)+2*lam*(d r*(p r*s r))+2*z^2*((r:ℂ)^2*p r))/
      total r (d r) (s r) (Z r) (p r) γ lam) atTop (𝓝 0):=by
    simpa [Pi.div_def] using (q.const_mul (2*γ)).div T ln
  apply h.congr'
  filter_upwards [eventually_ne_atTop (0:ℝ),T.eventually_ne ln] with r rn tn
  dsimp [formB];field_simp [Complex.ofReal_ne_zero.mpr rn,tn] <;> ring

theorem uv_formC_scaled_limit {d s Z p : ℝ→ℂ} (G : MetricInfinity d s Z p) (γ lam:ℂ)
    (ln:lam+2≠0):
    Tendsto (fun r:ℝ=>(r:ℂ)^2*formC r (d r) (s r) (Z r) (p r) γ lam) atTop (𝓝 0):=by
  have T:=uv_total_limit G γ lam
  have h:=((G.lapse.mul G.scalarGradient).const_mul (2*γ*lam)).div T ln
  apply (show Tendsto (fun r:ℝ=>2*γ*lam*(d r*((r:ℂ)^2*p r))/
      total r (d r) (s r) (Z r) (p r) γ lam) atTop (𝓝 0) by simpa [Pi.div_def] using h).congr'
  filter_upwards [T.eventually_ne ln] with r tn
  dsimp [formC];field_simp [tn] <;> ring

#print axioms uv_total_limit
#print axioms uv_formD_scaled_limit
#print axioms uv_formA_limit
#print axioms uv_formB_scaled_limit
#print axioms uv_formC_scaled_limit
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
