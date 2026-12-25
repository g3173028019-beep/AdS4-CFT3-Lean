import AdS4CFT3.ThermalHairPolarStaticHamiltonianCore
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Undivided static Einstein–KG current conservation on the exterior

The algebraic static symplectic identity becomes a statement about
ordinary differentiable radial fields, including actual derivatives of
all background coefficients. No frequency limit or asymptotic power
series is used. Exterior constancy and equality of independent endpoint
limits follow for any two such static solutions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Set Filter Complex
open scoped Topology

structure Geometry (r : ℝ) (d s Z p b M : ℝ→ℂ) (γ : ℂ) : Prop where
  lapse : HasDerivAt d (lapseJ r (d r) (p r) γ) r
  speed : HasDerivAt s (speedJ r (s r) (Z r) (p r) γ) r
  redshift : HasDerivAt Z (redshiftJ r (d r) (s r) (p r) γ) r
  profile : HasDerivAt p (profileJ r (d r) (s r) (Z r) (p r) (b r) γ) r
  potential : HasDerivAt b (M r*p r) r

structure Jets (r : ℝ) (w : ℝ→State) (v : State) : Prop where
  lapse : HasDerivAt (fun t=>(w t).lapse) v.lapse r
  area : HasDerivAt (fun t=>(w t).area) v.area r
  matter : HasDerivAt (fun t=>(w t).matter) v.matter r
  normal : HasDerivAt (fun t=>(w t).normal) v.normal r

def formCurve (d s Z p b : ℝ→ℂ) (γ lam : ℂ) (u v : ℝ→State) (r : ℝ) :=
  physicalForm r (d r) (s r) (Z r) (p r) (b r) γ lam (u r) (v r)

theorem coordinate_jet (r : ℝ) : HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by
  simpa using (hasDerivAt_id' r).ofReal_comp

theorem area_coefficient_jet {r : ℝ} {d s Z p b M : ℝ→ℂ} {γ : ℂ}
    (G : Geometry r d s Z p b M γ) (zn : Z r≠0) (lam : ℂ) :
    HasDerivAt (fun t=>areaCoeff (d t) (s t) (Z t) lam) (areaCoeffJ r (d r) (s r) (Z r) (p r) γ lam) r:=by
  apply (((G.lapse.fun_mul G.speed).mul_const (lam+2)).fun_div G.redshift zn).congr_deriv
  dsimp [areaCoeffJ];field_simp [zn] <;> ring

theorem normal_coefficient_jet {r : ℝ} {d s Z p b M : ℝ→ℂ} {γ : ℂ}
    (G : Geometry r d s Z p b M γ) (zn : Z r≠0) :
    HasDerivAt (fun t=>metricNormalCoeff (s t) (Z t) (p t) γ) (metricNormalCoeffJ r (d r) (s r) (Z r) (p r) (b r) γ) r:=by
  convert ((((G.speed.fun_mul G.profile).const_mul (2*γ))).fun_div G.redshift zn) using 1
  · funext t;dsimp [metricNormalCoeff];ring
  · dsimp [metricNormalCoeffJ];field_simp [zn] <;> ring

theorem matter_coefficient_jet {r : ℝ} {d s Z p b M : ℝ→ℂ} {γ : ℂ}
    (G : Geometry r d s Z p b M γ) (rn : (r:ℂ)≠0) (zn : Z r≠0) :
    HasDerivAt (fun t : ℝ=>metricMatterCoeff t (d t) (s t) (Z t) (p t) (b t) γ)
      (metricMatterCoeffJ r (d r) (s r) (Z r) (p r) (b r) (M r) γ) r:=by
  have x:=coordinate_jet r
  have t:=(((x.fun_pow 2).fun_mul G.speed).const_mul (2*γ)).fun_div G.redshift zn
  have v:=(G.profile.fun_mul G.redshift).fun_sub (G.lapse.fun_mul G.potential)
  have k:=((G.speed.fun_mul G.profile).const_mul 2).fun_div x rn
  have h:=t.fun_mul (v.fun_add k)
  convert h using 1
  · funext t;dsimp [metricMatterCoeff];ring
  · dsimp [metricMatterCoeffJ];field_simp [rn,zn] <;> ring

theorem alt_jet {r : ℝ} {a b c d : ℝ→ℂ} {a' b' c' d' : ℂ}
    (A : HasDerivAt a a' r) (B : HasDerivAt b b' r) (C : HasDerivAt c c' r) (D : HasDerivAt d d' r) :
    HasDerivAt (fun t=>alt (a t) (b t) (c t) (d t)) (alt a' b' (c r) (d r)+alt (a r) (b r) c' d') r:=by
  apply ((A.fun_mul D).fun_sub (B.fun_mul C)).congr_deriv;dsimp [alt];ring

theorem weighted_alt_jet {r : ℝ} {k a b c d : ℝ→ℂ} {k' a' b' c' d' : ℂ}
    (K : HasDerivAt k k' r) (A : HasDerivAt a a' r) (B : HasDerivAt b b' r)
    (C : HasDerivAt c c' r) (D : HasDerivAt d d' r) :
    HasDerivAt (fun t=>k t*alt (a t) (b t) (c t) (d t))
      (k'*alt (a r) (b r) (c r) (d r)+k r*alt a' b' (c r) (d r)+k r*alt (a r) (b r) c' d') r:=by
  apply (K.fun_mul (alt_jet A B C D)).congr_deriv;ring

theorem current_jet {r : ℝ} {d s Z p b M : ℝ→ℂ} {γ lam : ℂ} {u v : ℝ→State}
    (G : Geometry r d s Z p b M γ) (rn : (r:ℂ)≠0) (sn : s r≠0) (zn : Z r≠0)
    (U : Jets r u (evolution r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam (u r)))
    (V : Jets r v (evolution r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam (v r))) :
    HasDerivAt (formCurve d s Z p b γ lam u v) 0 r:=by
  have a:=weighted_alt_jet (area_coefficient_jet G zn lam) U.lapse U.area V.lapse V.area
  have c:=weighted_alt_jet (matter_coefficient_jet G rn zn) U.lapse U.matter V.lapse V.matter
  have k:=weighted_alt_jet (normal_coefficient_jet G zn) U.lapse U.normal V.lapse V.normal
  have t:=weighted_alt_jet (hasDerivAt_const r (2*γ)) U.matter U.normal V.matter V.normal
  apply (((a.fun_add c).fun_add k).fun_add t).congr_deriv
  have eq:=radial_symplectic_identity rn sn zn (d r) (p r) (b r) (M r) γ lam (u r) (v r)
  dsimp only [symplectic,physicalForm] at eq
  linear_combination (norm:=ring) eq

structure Exterior (R : ℝ) (d s Z p b M : ℝ→ℂ) (γ : ℂ) : Prop where
  positive : 0<R
  nondegenerate : ∀r,R<r → s r≠0 ∧ Z r≠0
  geometry : ∀r,R<r → Geometry r d s Z p b M γ

def Solution (R : ℝ) (d s Z p b M : ℝ→ℂ) (γ lam : ℂ) (u : ℝ→State) :=
  ∀r,R<r → Jets r u (evolution r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam (u r))

theorem conserved_current {R : ℝ} {d s Z p b M : ℝ→ℂ} {γ lam : ℂ} (H : Exterior R d s Z p b M γ)
    {u v : ℝ→State} (U : Solution R d s Z p b M γ lam u) (V : Solution R d s Z p b M γ lam v) :
    ∀r t : ℝ,R<r → R<t → formCurve d s Z p b γ lam u v r=formCurve d s Z p b γ lam u v t:=by
  have j(r : ℝ)(h : R<r):HasDerivAt (formCurve d s Z p b γ lam u v) 0 r:=
    current_jet (H.geometry r h) (ofReal_ne_zero.mpr (H.positive.trans h).ne')
      (H.nondegenerate r h).1 (H.nondegenerate r h).2 (U r h) (V r h)
  exact fun r t hr ht=>isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun a h=>(j a h).differentiableAt.differentiableWithinAt) (fun a h=>(j a h).deriv) hr ht

theorem actual_endpoint_equality {R : ℝ} {d s Z p b M : ℝ→ℂ} {γ lam : ℂ} (H : Exterior R d s Z p b M γ)
    {u v : ℝ→State} (U : Solution R d s Z p b M γ lam u) (V : Solution R d s Z p b M γ lam v)
    {A B : ℂ} (tip : Tendsto (formCurve d s Z p b γ lam u v) (𝓝[>]R) (𝓝 A))
    (boundary : Tendsto (formCurve d s Z p b γ lam u v) atTop (𝓝 B)) : A=B:=by
  let m:=formCurve d s Z p b γ lam u v (R+1)
  have h₁:formCurve d s Z p b γ lam u v=ᶠ[𝓝[>]R] (fun _=>m):=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi R) (a:=R)] with r h
    exact conserved_current H U V r (R+1) h (lt_add_one R)
  have h₂:formCurve d s Z p b γ lam u v=ᶠ[atTop] (fun _=>m):=(eventually_gt_atTop R).mono (fun r h=>
    conserved_current H U V r (R+1) h (lt_add_one R))
  exact (tendsto_nhds_unique tip (tendsto_const_nhds.congr' h₁.symm)).trans
    (tendsto_nhds_unique (tendsto_const_nhds.congr' h₂.symm) boundary)

#print axioms current_jet
#print axioms actual_endpoint_equality
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
