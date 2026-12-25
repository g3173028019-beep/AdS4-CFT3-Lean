import AdS4CFT3.DiskQESNonradialCorrectedEulerLimit

/-!
# Cubic geometric defect of a genuinely perturbed spatial current

For a family of rescaled gradients containing an O(ε) change
as well as O(ε²), subtract the entire actual linear current
divergence. The normalized cubic nonlinear remainder depends
only on the limiting gradient, its first spatial jets, and
the corresponding norm jet. This is the necessary geometry
when the bulk entropy Hessian generates an ε² shape term;
the affine-only ε+ε³ ansatz is no longer adequate.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES

theorem perturbed_spatial_current_cubic {A Q : ℝ→ℝ→ℝ} {aD qD : ℝ→ℝ}
    {x a0 A0 q0 k0 : ℝ}
    (HA : ∀eps:ℝ,HasDerivAt (A eps) (aD eps) x)
    (HQ : ∀eps:ℝ,HasDerivAt (Q eps) (qD eps) x)
    (N : ∀eps:ℝ,0≤Q eps x)
    (LA : Tendsto (fun eps:ℝ=>A eps x) (𝓝[≠] (0:ℝ)) (𝓝 A0))
    (La : Tendsto aD (𝓝[≠] (0:ℝ)) (𝓝 a0))
    (LQ : Tendsto (fun eps:ℝ=>Q eps x) (𝓝[≠] (0:ℝ)) (𝓝 q0))
    (LK : Tendsto qD (𝓝[≠] (0:ℝ)) (𝓝 k0)) :
    Tendsto (fun eps:ℝ=>(deriv (currentProfile eps (A eps) (Q eps)) x-eps*aD eps)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (-(a0*q0+A0*k0)/2)) := by
  let d:=fun eps:ℝ=>sqrt (1+eps^2*Q eps x)
  have L0 : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have L1 : Tendsto (fun eps:ℝ=>eps^2*Q eps x) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa using (L0.pow 2).mul LQ
  have D : Tendsto d (𝓝[≠] (0:ℝ)) (𝓝 1) := by
    have H:=continuous_sqrt.continuousAt.tendsto.comp (L1.const_add 1)
    simpa [d,Function.comp_def] using H
  have E1:Tendsto (fun eps=> -(aD eps)*Q eps x/(d eps*(1+d eps))) (𝓝[≠] (0:ℝ)) (𝓝 (-(a0*q0)/2)) := by
    have R:=(La.neg.mul LQ).div (D.mul (D.const_add 1)) (by norm_num)
    rw [show -a0*q0/(1*(1+1))= -(a0*q0)/2 by ring] at R
    exact R.congr (fun _=>rfl)
  have E2:Tendsto (fun eps=>A eps x*qD eps/(2*(d eps)^3)) (𝓝[≠] (0:ℝ)) (𝓝 (A0*k0/2)) := by
    have R:=(LA.mul LK).div ((D.pow 3).const_mul 2) (by norm_num)
    rw [show A0*k0/(2*(1:ℝ)^3)=A0*k0/2 by ring] at R
    exact R.congr (fun _=>rfl)
  have E:=E1.sub E2
  rw [show -(a0*q0)/2-A0*k0/2= -(a0*q0+A0*k0)/2 by ring] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with eps Z
  have O : eps≠0:=by simpa using Z
  have D0 : 0<d eps := sqrt_pos.mpr (by have H:=N eps; positivity)
  have D2 : (d eps)^2=1+eps^2*Q eps x:=sq_sqrt (by have H:=N eps; positivity)
  rw [(actual_current_spatial_derivative (HA eps) (HQ eps) (N eps) eps).deriv]
  change -(aD eps)*Q eps x/(d eps*(1+d eps))-A eps x*qD eps/(2*(d eps)^3)=
      (eps*aD eps/d eps-eps^3*A eps x*qD eps/(2*(d eps)^3)-eps*aD eps)/eps^3
  field_simp [O,D0.ne',(by positivity : 1+d eps≠0)]
  linear_combination 2*aD eps*(d eps)^2*D2

#print axioms perturbed_spatial_current_cubic
end AdS4CFT3.DiskQES
