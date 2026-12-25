import AdS4CFT3.ThermalHairPolarStaticBoundarySymplectic

/-!
# Exact static scalar/metric reciprocity in both BF quantizations

For true regular static perturbations, the boundary symplectic form is
(1+λ/2)(h m'−m h')+2γ(β α'−α β'). The logarithm and arbitrary common
BF scale do not enter this pairing. The expression follows from the
coupled static conservation law, not extrapolation from z≠0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Set Filter Complex
open scoped Topology

theorem uv_nondegenerate {d s Z p b : ℝ→ℂ} (G : Falloff d s Z p b) :
    ∀ᶠ r : ℝ in atTop,(r:ℂ)≠0 ∧ Z r≠0:=by
  filter_upwards [(eventually_ne_atTop (0:ℝ)).mono (fun _ h=>ofReal_ne_zero.mpr h),
    G.redshift.eventually_ne (by norm_num : (2:ℂ)≠0)] with r n q
  exact ⟨n,fun h=>q (by simp [h])⟩

theorem first_gravity_end {d s Z p b : ℝ→ℂ} (G : Falloff d s Z p b) {u v : ℝ→State} {m h n k : ℂ}
    (U : MetricUV u m h) (V : MetricUV v n k) (lam : ℂ) :
    Tendsto (fun r=>areaCoeff (d r) (s r) (Z r) lam*alt (u r).lapse (u r).area (v r).lapse (v r).area)
      atTop (𝓝 ((1+lam/2)*(h*n-m*k))) :=by
  have a:=((G.lapse.mul G.speed).mul_const (lam+2)).div G.redshift (by norm_num : (2:ℂ)≠0)
  have x:=(U.lapse.mul V.size).sub (U.size.mul V.lapse)
  apply (show Tendsto (fun r : ℝ=>d r*(s r/(r:ℂ)^2)*(lam+2)/(Z r/(r:ℂ))*
    (((r:ℂ)*(u r).lapse)*(v r).area-(u r).area*((r:ℂ)*(v r).lapse))) atTop
    (𝓝 ((1+lam/2)*(h*n-m*k))) by convert a.mul x using 1 <;> ring).congr'
  filter_upwards [uv_nondegenerate G] with r ⟨rn,zn⟩
  dsimp [areaCoeff,alt];field_simp [rn,zn] <;> ring

theorem mixed_matter_end {d s Z p b : ℝ→ℂ} (G : Falloff d s Z p b) {u v : ℝ→State} {m h n k : ℂ}
    (U : MetricUV u m h) (V : MetricUV v n k) (γ : ℂ) :
    Tendsto (fun r : ℝ=>metricMatterCoeff r (d r) (s r) (Z r) (p r) (b r) γ*
      alt (u r).lapse (u r).matter (v r).lapse (v r).matter) atTop (𝓝 0):=by
  have a:=(G.speed.const_mul (2*γ)).div G.redshift (by norm_num : (2:ℂ)≠0)
  have b':=(G.gradient.mul G.redshift).sub (G.lapse.mul G.force)
  have c':=(G.speed.mul G.gradient).const_mul 2
  have x:=(U.lapse.mul V.matter).sub (U.matter.mul V.lapse)
  apply (show Tendsto (fun r : ℝ=>2*γ*(s r/(r:ℂ)^2)/(Z r/(r:ℂ))*
    (((r:ℂ)^2*p r)*(Z r/(r:ℂ))-d r*((r:ℂ)*b r)+2*((s r/(r:ℂ)^2)*((r:ℂ)^2*p r)))*
    (((r:ℂ)*(u r).lapse)*((r:ℂ)*(v r).matter)-((r:ℂ)*(u r).matter)*((r:ℂ)*(v r).lapse)))
    atTop (𝓝 0) by simpa using (a.mul (b'.add c')).mul x).congr'
  filter_upwards [uv_nondegenerate G] with r ⟨rn,zn⟩
  dsimp [metricMatterCoeff,alt];field_simp [rn,zn] <;> ring

theorem mixed_normal_end {d s Z p b : ℝ→ℂ} (G : Falloff d s Z p b) {u v : ℝ→State} {m h n k : ℂ}
    (U : MetricUV u m h) (V : MetricUV v n k) (γ : ℂ) :
    Tendsto (fun r=>metricNormalCoeff (s r) (Z r) (p r) γ*
      alt (u r).lapse (u r).normal (v r).lapse (v r).normal) atTop (𝓝 0):=by
  have a:=((G.speed.mul G.gradient).const_mul (2*γ)).div G.redshift (by norm_num : (2:ℂ)≠0)
  have x:=(U.lapse.mul V.normal).sub (U.normal.mul V.lapse)
  apply (show Tendsto (fun r : ℝ=>2*γ*(s r/(r:ℂ)^2*((r:ℂ)^2*p r))/(Z r/(r:ℂ))*
    (((r:ℂ)*(u r).lapse)*((v r).normal/(r:ℂ)^2)-((u r).normal/(r:ℂ)^2)*((r:ℂ)*(v r).lapse)))
    atTop (𝓝 0) by simpa using a.mul x).congr'
  filter_upwards [uv_nondegenerate G] with r ⟨rn,zn⟩
  dsimp [metricNormalCoeff,alt];field_simp [rn,zn] <;> ring

def boundaryForm (γ lam m h a b n k c d : ℂ):=(1+lam/2)*(h*n-m*k)+2*γ*(b*c-a*d)

theorem uv_current_limit {d s Z p b L W : ℝ→ℂ} (G : Falloff d s Z p b) (S : LogScale L W)
    {γ lam : ℂ} {u v : ℝ→State} {m h a b₁ n k c d₁ : ℂ} (U : MetricUV u m h) (V : MetricUV v n k)
    (X : BFTrace L W s u a b₁) (Y : BFTrace L W s v c d₁) :
    Tendsto (formCurve d s Z p b γ lam u v) atTop (𝓝 (boundaryForm γ lam m h a b₁ n k c d₁)):=by
  have j:=(((first_gravity_end G U V lam).add (mixed_matter_end G U V γ)).add (mixed_normal_end G U V γ)).add
    ((scalar_pair_limit G S X Y).const_mul (2*γ))
  change Tendsto (fun r : ℝ=>physicalForm r (d r) (s r) (Z r) (p r) (b r) γ lam (u r) (v r)) atTop
    (𝓝 (boundaryForm γ lam m h a b₁ n k c d₁))
  simpa only [physicalForm,symplectic,boundaryForm,add_zero] using j

theorem actual_static_reciprocity {R : ℝ} {d s Z p b M : ℝ→ℂ} {γ lam : ℂ}
    (H : Exterior R d s Z p b M γ) {D K P B : ℂ} (T : Horizon R d s Z p b D K P B)
    {u v : ℝ→State} (U : Solution R d s Z p b M γ lam u) (V : Solution R d s Z p b M γ lam v)
    {C V₀ C' V' : ℂ} (U₀ : Tip R u C V₀) (V₀' : Tip R v C' V')
    {L W : ℝ→ℂ} (G : Falloff d s Z p b) (S : LogScale L W)
    {m h a b₁ n k c d₁ : ℂ} (Uend : MetricUV u m h) (Vend : MetricUV v n k)
    (X : BFTrace L W s u a b₁) (Y : BFTrace L W s v c d₁) :
    boundaryForm γ lam m h a b₁ n k c d₁=0 :=
  (actual_endpoint_equality H U V (horizon_current_zero H.positive T U₀ V₀' γ lam)
    (uv_current_limit G S Uend Vend X Y)).symm

theorem boundary_form_robin (γ lam κ m h a b n k c d : ℂ) :
    boundaryForm γ lam m h a b n k c d=(1+lam/2)*(h*n-m*k)+
      2*γ*(a*(κ*c-d)-(κ*a-b)*c):=by unfold boundaryForm;ring

theorem boundary_form_scale (γ lam t m h a b n k c d : ℂ):
    boundaryForm γ lam m h a (b+t*a) n k c (d+t*c)=boundaryForm γ lam m h a b n k c d:=by
  unfold boundaryForm;ring

#print axioms actual_static_reciprocity
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
