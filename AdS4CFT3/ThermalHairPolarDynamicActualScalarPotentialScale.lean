import AdS4CFT3.ThermalHairPolarDynamicUVPhysicalScalarScale
import AdS4CFT3.ThermalHairPolarDynamicUVShiftJets

/-!
# Actual scalar lower-right potential on the original background

The physical scalar reference coefficient differentiates the
true original Darboux frame functions coeffK and coeffD.
Use the derived compactified background jets to compute these
derivatives, then substitute the exact original raw scalar
configuration column and its normal/area velocities. This is
the missing original-name connection for the BF UV residue.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem actual_frame_compact_values {R:ℝ} {d s Z p b M:ℝ→ℝ} {g l:ℝ}
    (rp:0<R) (Tn:∀t>R,T (physicalPath d s Z p b M g l t)≠0)
    {r:ℝ} (hr:R<r):
    let q:=physicalPath d s Z p b M g l
    coeffK (asComplex d) (asComplex s) (asComplex Z) (asComplex p) g l r=(Kform (q r):ℂ) ∧
    coeffD (asComplex d) (asComplex s) (asComplex Z) (asComplex p) (asComplex b) g l r=
      (r:ℂ)^2*(Dhat (q r):ℂ):=by
  let q:=physicalPath d s Z p b M g l
  have rn: r≠0:=(rp.trans hr).ne'
  obtain ⟨S,Z',P,B⟩:=physical_readout r (d r) (s r) (Z r) (p r) (b r) (M r) g l rn
  have K:=original_formK r (q r) rn
  have D:=original_formD_scaled r (q r) rn rfl (Tn r hr)
  change originalS r (q r)=(s r:ℂ) at S
  change originalZ r (q r)=(Z r:ℂ) at Z'
  change originalP r (q r)=(p r:ℂ) at P
  change originalB r (q r)=(b r:ℂ) at B
  rw [S,Z',P] at K
  rw [S,Z',P,B] at D
  exact ⟨K,D⟩

theorem actual_compact_frame_derivatives {R:ℝ} {d s Z p b M:ℝ→ℝ} {g l:ℝ}
    (G:ConstraintGeometry R (asComplex d) (asComplex s) (asComplex Z)
      (asComplex p) (asComplex b) (asComplex M) g)
    (rp:0<R) (sp:∀t>R,s t≠0)
    (Tn:∀t>R,T (physicalPath d s Z p b M g l t)≠0)
    {r:ℝ} (hr:R<r):
    let q:=physicalPath d s Z p b M g l
    deriv (coeffK (asComplex d) (asComplex s) (asComplex Z) (asComplex p) g l) r=
      ((KformDot (q r)/r:ℝ):ℂ) ∧
    deriv (coeffD (asComplex d) (asComplex s) (asComplex Z) (asComplex p) (asComplex b) g l) r=
      ((r*(DhatDot (q r)+2*Dhat (q r)):ℝ):ℂ):=by
  let q:=physicalPath d s Z p b M g l
  have rn:r≠0:=(rp.trans hr).ne'
  have J:CompactJets q r:=actual_compact_jets G hr rn (sp r hr)
  have C:FixedCouplings q r:=physical_fixed_couplings d s Z p b M g l r
  have K:=compact_Kform_jet J C (Tn r hr)
  have D:=compact_Dhat_jet J C (Tn r hr)
  have DD:HasDerivAt (fun t=>t^2*Dhat (q t)) (r*(DhatDot (q r)+2*Dhat (q r))) r:=by
    apply (((hasDerivAt_id' r).fun_pow 2).fun_mul D).congr_deriv
    field_simp [rn] <;> ring
  have K':HasDerivAt (coeffK (asComplex d) (asComplex s) (asComplex Z) (asComplex p) g l)
      ((KformDot (q r)/r:ℝ):ℂ) r:=by
    apply K.ofReal_comp.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (actual_frame_compact_values rp Tn ht).1
  have D':HasDerivAt (coeffD (asComplex d) (asComplex s) (asComplex Z) (asComplex p)
      (asComplex b) g l) ((r*(DhatDot (q r)+2*Dhat (q r)):ℝ):ℂ) r:=by
    apply DD.ofReal_comp.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow] using (actual_frame_compact_values rp Tn ht).2
  exact ⟨K'.deriv,D'.deriv⟩

theorem actual_scalar_potential_compact_scale {R:ℝ} {d s Z p b M:ℝ→ℝ} {g l:ℝ}
    (G:ConstraintGeometry R (asComplex d) (asComplex s) (asComplex Z)
      (asComplex p) (asComplex b) (asComplex M) g)
    (rp:0<R) (sp:∀t>R,s t≠0)
    (Tn:∀t>R,T (physicalPath d s Z p b M g l t)≠0)
    {r:ℝ} (hr:R<r):
    scalarPotentialBase (asComplex d) (asComplex s) (asComplex Z) (asComplex p) (asComplex b)
      (asComplex M) g l r=(r:ℂ)^2*(baseV22scaled (physicalPath d s Z p b M g l r):ℂ):=by
  let q:=physicalPath d s Z p b M g l
  have rn:r≠0:=(rp.trans hr).ne'
  have fn:(q r).F≠0:=div_ne_zero (sp r hr) (pow_ne_zero 2 rn)
  obtain ⟨S,Z',P,B⟩:=physical_readout r (d r) (s r) (Z r) (p r) (b r) (M r) g l rn
  change originalS r (q r)=(s r:ℂ) at S
  change originalZ r (q r)=(Z r:ℂ) at Z'
  change originalP r (q r)=(p r:ℂ) at P
  change originalB r (q r)=(b r:ℂ) at B
  have U:=original_scalar_column_scaled r (q r) rn (Tn r hr) rfl
  have V:=scalar_original_velocities_scaled r (q r) rn fn (Tn r hr) rfl
  rw [S,Z',P,B] at U V
  obtain ⟨x,w,a,n⟩:=U
  obtain ⟨vA,vN⟩:=V
  obtain ⟨Kval,Dval⟩:=actual_frame_compact_values rp Tn hr
  obtain ⟨Kjet,Djet⟩:=actual_compact_frame_derivatives G rp sp Tn hr
  unfold scalarPotentialBase
  dsimp only [asComplex,scalarColumnQuad] at *
  dsimp only [q,physicalPath,physicalData] at a n vA vN
  rw [Kjet,Djet,Kval,Dval,a,n,vA,vN]
  unfold baseV22scaled
  dsimp only [q,physicalPath,physicalData]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

#print axioms actual_compact_frame_derivatives
#print axioms actual_scalar_potential_compact_scale
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
