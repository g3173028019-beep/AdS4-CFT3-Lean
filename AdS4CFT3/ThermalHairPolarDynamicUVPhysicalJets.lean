import AdS4CFT3.ThermalHairPolarDynamicUVFramePhysicalScale
import AdS4CFT3.ThermalHairPolarDynamicConstraintPropagation
import AdS4CFT3.ThermalHairPolarDynamicKineticEnergy

/-!
# The physical compactified radial jets and original background readout

The normalized coordinates are evaluated on the original
Einstein–Klein–Gordon background, not an independent dynamical
system. The physical radial derivative of each coordinate is its
compact jet divided by r. The only missing derivative is the
mass curvature, which is never differentiated by this reduction.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Complex

def physicalData (r d s Z p b M g l:ℝ):Data:=
  ⟨d,s/r^2,ellR r d s Z l,r^2*p,r*b,(r⁻¹)^2,g,l,M⟩

def physicalPath (d s Z p b M:ℝ→ℝ) (g l:ℝ) (r:ℝ):Data:=
  physicalData r (d r) (s r) (Z r) (p r) (b r) (M r) g l

theorem physical_readout (r d s Z p b M g l:ℝ) (rn:r≠0):
    let q:=physicalData r d s Z p b M g l
    originalS r q=(s:ℂ) ∧ originalZ r q=(Z:ℂ) ∧
      originalP r q=(p:ℂ) ∧ originalB r q=(b:ℂ):=by
  dsimp [physicalData,originalS,originalZ,originalP,originalB,E,ellR]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

structure CompactJets (q:ℝ→Data) (r:ℝ):Prop where
  lapse : HasDerivAt (fun t=>(q t).d) (dDot (q r)/r) r
  speed : HasDerivAt (fun t=>(q t).F) (FDot (q r)/r) r
  ell : HasDerivAt (fun t=>(q t).L) (LDot (q r)/r) r
  gradient : HasDerivAt (fun t=>(q t).P) (PDot (q r)/r) r
  force : HasDerivAt (fun t=>(q t).Q) (QDot (q r)/r) r
  rho : HasDerivAt (fun t=>(q t).rho) (rhoDot (q r)/r) r

def asComplex (f:ℝ→ℝ) (r:ℝ):ℂ:=f r

theorem actual_compact_jets {R:ℝ} {d s Z p b M:ℝ→ℝ} {g l:ℝ}
    (G:ConstraintGeometry R (asComplex d) (asComplex s) (asComplex Z)
      (asComplex p) (asComplex b) (asComplex M) g)
    {r:ℝ} (hr:R<r) (rn:r≠0) (sn:s r≠0):
    CompactJets (physicalPath d s Z p b M g l) r:=by
  let q:=physicalPath d s Z p b M g l
  have D:HasDerivAt d (d r*g*r*(p r)^2) r:=by
    simpa [asComplex,lapseJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.lapse r hr)
  have S:HasDerivAt s (Z r-g*r*(p r)^2*s r) r:=by
    simpa [asComplex,speedJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow,←Complex.ofReal_sub] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.speed r hr)
  have z:HasDerivAt Z (2*(d r+s r)/r^2-2*g*(p r)^2*s r) r:=by
    simpa [asComplex,redshiftJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow,
      ←Complex.ofReal_sub,←Complex.ofReal_add,←Complex.ofReal_div] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.redshift r hr)
  have P:HasDerivAt p (d r*b r/s r-2*p r/r-Z r*p r/s r+g*r*(p r)^3) r:=by
    simpa [asComplex,scalarGradientJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow,
      ←Complex.ofReal_sub,←Complex.ofReal_add,←Complex.ofReal_div] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.gradient r hr)
  have B:HasDerivAt b (M r*p r) r:=by
    simpa [asComplex,Function.comp_def,←Complex.ofReal_mul] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.force r hr)
  have I:=hasDerivAt_id' r
  constructor
  · apply D.congr_deriv
    dsimp [physicalPath,physicalData,dDot]
    field_simp [rn] <;> ring
  · apply (S.fun_div (I.fun_pow 2) (pow_ne_zero 2 rn)).congr_deriv
    dsimp [physicalPath,physicalData,FDot,E,ellR]
    field_simp [rn] <;> ring
  · apply (((I.fun_mul z).fun_sub (S.const_mul 2)).fun_add (D.const_mul l)).congr_deriv
    dsimp [physicalPath,physicalData,LDot,dDot,ellR]
    field_simp [rn] <;> ring
  · apply ((I.fun_pow 2).fun_mul P).congr_deriv
    dsimp [physicalPath,physicalData,PDot,E,ellR]
    field_simp [rn,sn] <;> ring
  · apply (I.fun_mul B).congr_deriv
    dsimp [physicalPath,physicalData,QDot]
    field_simp [rn] <;> ring
  · apply ((hasDerivAt_inv rn).fun_pow 2).congr_deriv
    dsimp [physicalPath,physicalData,rhoDot]
    ring

#print axioms actual_compact_jets
#print axioms physical_readout
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
