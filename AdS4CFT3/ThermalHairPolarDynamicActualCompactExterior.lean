import AdS4CFT3.ThermalHairPolarDynamicPhysicalUVRates
import AdS4CFT3.ThermalHairPolarDynamicFiniteHairGlobalPotential

/-!
# Actual Einstein–KG compactification satisfies the global potential hypotheses

The tip data are the original nonextremal horizon values
D,k,p0,b0,M0. Their physical regularity equation kp0=Db0 is
exactly the compactified KG cancellation condition. The exterior
positive chart and actual radial jets give continuity and
nondegeneracy. The stronger UV rates are proved in the
companion quartic rate module rather than assumed ad hoc.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter
open scoped Topology

theorem physical_tip_coordinates {R g l D k p0 b0 m0:ℝ}
    {d s Z p b M:ℝ→ℝ}
    (rp:0<R) (gp:0<g) (lp:0<l)
    (Dp:0<D) (kp:0<k)
    (dh:Tendsto d (𝓝[>]R) (𝓝 D))
    (sh:Tendsto s (𝓝[>]R) (𝓝 0))
    (Zh:Tendsto Z (𝓝[>]R) (𝓝 k))
    (ph:Tendsto p (𝓝[>]R) (𝓝 p0))
    (bh:Tendsto b (𝓝[>]R) (𝓝 b0))
    (Mh:Tendsto M (𝓝[>]R) (𝓝 m0))
    (reg:k*p0=D*b0):
    ∃ x0:Coordinates,
      Tendsto (physicalCoordinates d s Z p b M g l) (𝓝[>]R) (𝓝 x0) ∧
      Tip.NondegenerateTip (fromCoordinates g l x0) ∧
      (fromCoordinates g l x0).F=0 ∧
      (fromCoordinates g l x0).d*(fromCoordinates g l x0).Q=
        (fromCoordinates g l x0).P*E (fromCoordinates g l x0)*(fromCoordinates g l x0).rho:=by
  let x0:Coordinates:=![D,0,R*k+l*D,R^2*p0,R*b0,(R⁻¹)^2,m0]
  let q0:=fromCoordinates g l x0
  have t:Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have S:Tendsto (fun r=>s r/r^2) (𝓝[>]R) (𝓝 0):=by
    have j:=sh.div (t.pow 2) (pow_ne_zero 2 rp.ne')
    convert j using 1 <;> first | rfl | norm_num | (funext r; rfl)
  have L:Tendsto (fun r=>ellR r (d r) (s r) (Z r) l) (𝓝[>]R) (𝓝 (R*k+l*D)):=by
    simpa [ellR] using ((t.mul Zh).sub (sh.const_mul 2)).add (dh.const_mul l)
  have P:Tendsto (fun r=>r^2*p r) (𝓝[>]R) (𝓝 (R^2*p0)):=(t.pow 2).mul ph
  have Q:Tendsto (fun r=>r*b r) (𝓝[>]R) (𝓝 (R*b0)):=t.mul bh
  have Rh:Tendsto (fun r:ℝ=>(r⁻¹)^2) (𝓝[>]R) (𝓝 ((R⁻¹)^2)):=(t.inv₀ rp.ne').pow 2
  have X:Tendsto (physicalCoordinates d s Z p b M g l) (𝓝[>]R) (𝓝 x0):=by
    apply tendsto_pi_nhds.mpr
    intro i;fin_cases i
    · exact dh
    · exact S
    · exact L
    · exact P
    · exact Q
    · exact Rh
    · exact Mh
  have Lpos:0<R*k+l*D:=add_pos (mul_pos rp kp) (mul_pos lp Dp)
  have Chart:Tip.NondegenerateTip q0:=by
    constructor
    · exact Dp.ne'
    · exact Lpos.ne'
    · exact gp.ne'
    · exact lp.ne'
    · exact (show 0<l+2 by linarith).ne'
    · change R*k+l*D+2*g*0*(R^2*p0)^2≠0
      simpa using Lpos.ne'
  refine ⟨x0,X,Chart,rfl,?_⟩
  change D*(R*b0)=R^2*p0*(R*k+l*D-D*l)*(R⁻¹)^2
  calc D*(R*b0)=R*(k*p0):=by rw [reg];ring
    _=R^2*p0*(R*k+l*D-D*l)*(R⁻¹)^2:=by field_simp [rp.ne'] <;> ring

theorem actual_coordinates_continuous {R g l:ℝ}
    {d s Z p b M:ℝ→ℝ}
    (G:ConstraintGeometry R (asComplex d) (asComplex s) (asComplex Z)
      (asComplex p) (asComplex b) (asComplex M) g)
    (rp:0<R) (sp:∀r>R,0<s r)
    (Mh:ContinuousOn M (Ioi R)):
    ContinuousOn (physicalCoordinates d s Z p b M g l) (Ioi R):=by
  let q:=physicalPath d s Z p b M g l
  have J (r:ℝ) (hr:R<r):CompactJets q r:=
    actual_compact_jets G hr (rp.trans hr).ne' (sp r hr).ne'
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact fun r hr=>(J r hr).lapse.continuousAt.continuousWithinAt
  · exact fun r hr=>(J r hr).speed.continuousAt.continuousWithinAt
  · exact fun r hr=>(J r hr).ell.continuousAt.continuousWithinAt
  · exact fun r hr=>(J r hr).gradient.continuousAt.continuousWithinAt
  · exact fun r hr=>(J r hr).force.continuousAt.continuousWithinAt
  · exact fun r hr=>(J r hr).rho.continuousAt.continuousWithinAt
  · exact Mh

theorem actual_exterior_compactification {R g l D k p0 b0 m0:ℝ}
    {d s Z p b M:ℝ→ℝ}
    (G:ConstraintGeometry R (asComplex d) (asComplex s) (asComplex Z)
      (asComplex p) (asComplex b) (asComplex M) g)
    (rp:0<R) (gp:0<g) (lp:0<l)
    (dp:∀r>R,0<d r) (sp:∀r>R,0<s r)
    (ep:∀r>R,0<ellR r (d r) (s r) (Z r) l)
    (MC:ContinuousOn M (Ioi R))
    (Dp:0<D) (kp:0<k)
    (dh:Tendsto d (𝓝[>]R) (𝓝 D))
    (sh:Tendsto s (𝓝[>]R) (𝓝 0))
    (Zh:Tendsto Z (𝓝[>]R) (𝓝 k))
    (ph:Tendsto p (𝓝[>]R) (𝓝 p0))
    (bh:Tendsto b (𝓝[>]R) (𝓝 b0))
    (Mh:Tendsto M (𝓝[>]R) (𝓝 m0))
    (reg:k*p0=D*b0)
    (U:PhysicalUVRates l (physicalCoordinates d s Z p b M g l)):
    FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l):=by
  let q:=physicalPath d s Z p b M g l
  let x:=physicalCoordinates d s Z p b M g l
  have cc:ContinuousOn x (Ioi R):=actual_coordinates_continuous G rp sp MC
  have N(r:ℝ)(hr:R<r):Nondegenerate (q r):=by
    have fp:0<(q r).F:=div_pos (sp r hr) (sq_pos_of_pos (rp.trans hr))
    have L:0<(q r).L:=ep r hr
    have H:0<T (q r):=by
      unfold T
      change 0<(q r).L+2*g*(q r).F*((q r).P)^2
      positivity
    exact ⟨(dp r hr).ne',fp.ne',L.ne',gp.ne',lp.ne',(show 0<l+2 by linarith).ne',H.ne'⟩
  have hcharts:∀r>R,Nondegenerate (fromCoordinates g l (x r)):=by
    intro r hr
    rw [physical_normalized_data]
    exact N r hr
  have hspeed:∀r>R,0<x r 1:=fun r hr=>div_pos (sp r hr) (sq_pos_of_pos (rp.trans hr))
  have hρ:∀r>R,x r 5=(r⁻¹)^2:=fun _ _=>rfl
  have eρ:∀ᶠ r in atTop,x r 5=(r⁻¹)^2:=Eventually.of_forall (fun r=>rfl)
  obtain ⟨F,M'⟩:=physical_transverse_bounds U eρ
  exact ⟨rp,cc,hcharts,hspeed,hρ,
    physical_tip_coordinates rp gp lp Dp kp dh sh Zh ph bh Mh reg,
    U.geometry,U.cubicP,U.cubicPQ,⟨2,by norm_num,F,M'⟩⟩

#print axioms physical_tip_coordinates
#print axioms actual_exterior_compactification
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
