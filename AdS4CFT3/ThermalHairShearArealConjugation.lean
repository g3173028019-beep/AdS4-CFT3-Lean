import AdS4CFT3.ThermalHairShearFourierDual
import AdS4CFT3.ThermalHairJostJacobiSystem

/-!
# Exact areal conjugation of the separated gravitational shear radial master

Writing Ψ=r²φ changes the odd-channel principal S/r² into the
already constructed Jost principal r²S. The effective scalar
potential is q²D−2rS′+2S. In particular neither the homogeneous
scalar Jacobi potential nor a hand-added longitudinal gradient term
is being used. This identity holds before imposing any boundary data.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter
open scoped Topology

def effective (q : ℝ) (D S : ℝ→ℝ) (r : ℝ) := q^2*D r-2*r*deriv S r+2*S r
def rescale (φ : ℝ→ℂ) (r : ℝ) := (r:ℂ)^2*φ r

variable {q R : ℝ} {D S : ℝ→ℝ} {φ : ℝ→ℂ} {z : ℂ}

lemma rescale_jet {r : ℝ} (diff : DifferentiableAt ℝ φ r) :
    HasDerivAt (rescale φ) (2*(r:ℂ)*φ r+(r:ℂ)^2*deriv φ r) r := by
  have d:HasDerivAt (fun x : ℝ=>(x:ℂ)) 1 r:=by simpa only [Complex.ofReal_one] using (hasDerivAt_id' r).ofReal_comp
  apply ((d.fun_pow 2).fun_mul diff.hasDerivAt).congr_deriv; ring

lemma rescale_flux {r : ℝ} (p : r≠0) (diff : DifferentiableAt ℝ φ r) :
    flux S (rescale φ) r=
      Jost.momentum (Jost.principal S) φ r/(r:ℂ)^2+
      2*(S r:ℂ)/(r:ℂ)*φ r := by
  rw [flux,Jost.momentum,(rescale_jet diff).deriv]
  unfold shearP Jost.momentum Jost.principal; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr p]; ring

theorem scalar_to_shear (Q : Jost.StaticWave R (z^2) S (effective q D S) φ)
    (R0 : 0<R) (S1 : ∀ r,R<r → DifferentiableAt ℝ S r) (sp : ∀ r,R<r → 0<S r) :
    Master R q z D S (rescale φ) := by
  refine ⟨fun r e=>(rescale_jet (Q.field r e)).differentiableAt,?_⟩
  intro r e
  have h:HasDerivAt (fun x : ℝ=>(x:ℂ)) 1 r:=by simpa only [Complex.ofReal_one] using (hasDerivAt_id' r).ofReal_comp
  have rn: (r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (R0.trans e).ne'
  have sn: (S r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sp r e).ne'
  have P:=(Q.kg r e).fun_div (h.fun_pow 2) (pow_ne_zero 2 rn)
  have T:=((((S1 r e).hasDerivAt.ofReal_comp.const_mul 2).fun_div h rn).fun_mul (Q.field r e).hasDerivAt)
  apply ((P.fun_add T).congr_of_eventuallyEq ?_).congr_deriv
  · unfold Jost.momentum Jost.principal Jost.density waveLoad timeWeight effective rescale
    push_cast; field_simp [rn,sn] <;> ring
  · filter_upwards [Ioi_mem_nhds e] with x p using rescale_flux (R0.trans p).ne' (Q.field x p)

lemma effective_horizon {D0 k : ℝ} (R0 : 0<R) (Dt : Tendsto D (𝓝[>]R) (𝓝 D0))
    (St : Tendsto S (𝓝[>]R) (𝓝 0)) (der : Tendsto (deriv S) (𝓝[>]R) (𝓝 k)) (q : ℝ) :
    Tendsto (effective q D S) (𝓝[>]R) (𝓝 (q^2*D0-2*R*k)) := by
  have t:Tendsto (fun x : ℝ=>x) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  change Tendsto (fun r : ℝ=>q^2*D r-2*r*deriv S r+2*S r) _ _
  simpa only [mul_zero,add_zero] using ((Dt.const_mul (q^2)).sub ((t.const_mul 2).mul der)).add (St.const_mul 2)

lemma effective_continuous (Dc : ContinuousOn D (Ioi R)) (Sc : ContinuousOn S (Ioi R))
    (K : ContinuousOn (deriv S) (Ioi R)) (q : ℝ) : ContinuousOn (effective q D S) (Ioi R) :=
  ((Dc.const_mul (q^2)).sub ((continuousOn_id.const_mul 2).mul K)).add (Sc.const_mul 2)

#print axioms scalar_to_shear
end AdS4CFT3.Scalar.Thermal.Shear
