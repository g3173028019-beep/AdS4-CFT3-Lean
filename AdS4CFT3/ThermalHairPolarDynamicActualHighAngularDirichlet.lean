import AdS4CFT3.ThermalHairPolarDynamicDrivenRobinPhysicalEnergy
import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularExterior

/-!
# High compact harmonic Dirichlet stability using the same true Robin counterterm

The log source vanishes for a homogeneous Dirichlet
perturbation. Its exact shifted physical BF boundary
energy consequently vanishes for every counterterm κ,
irrespective of its normalizable β. Thus the established
positive high-angular S-deformed potential excludes
all such true growing Dirichlet perturbations as well.
No formal Robin β=κα is imposed on these modes.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex
open scoped Topology
variable {R g l:ℝ} {d s Z p b M:ℝ→ℝ}
theorem actual_real_dirichlet_no_growth_of_positive_potential
    (G:PhysicalJets (lam:=(l:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (gp:0<g) (lp:0<l)
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (dn:∀r>R,d r≠0) (en:∀r>R,ell r (d r) (s r) (Z r) l≠0)
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (bgP:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 3)) atTop (𝓝 0))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 4)) atTop (𝓝 0))
    {μ κ a:ℝ} (mp:0<μ) (ra:R<a) (cut:∀r≥a,0<robinEll μ κ r)
    (V:∀r>R,let A:=robinReference (physicalPath d s Z p b M g l r) r (robinTheta μ κ a r) (robinTau μ κ a r)
      0<A.v11 ∧ 0<A.v11*A.v22-A.v12^2)
    {z:ℝ} (zp:0<z) {w:ℝ→Cell}
    (W:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g l z w)
    (ir:∀i,Tendsto (fun r=>reducedCanonicalCurve (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) g l z w r i) (𝓝[>]R) (𝓝 0))
    (MT:∃h j:ℂ,MetricTrace z w 0 h j)
    (BF:∃β:ℂ,BFPacket (dynBFLog μ) dynBFWeight (realLift s) w 0 β):
    ∀r>R,w r=0:=by
  let x:=physicalCoordinates d s Z p b M g l
  let q:=physicalPath d s Z p b M g l
  let u:=actualReducedPhase d s Z p b g l z w
  have xe:(fun t=>fromCoordinates g l (x t))=q:=by funext t;exact physical_normalized_data d s Z p b M g l t
  have xr(t:ℝ):fromCoordinates g l (x t)=q t:=congrFun xe t
  have J(r:ℝ)(hr:R<r):CompactJets (fun t=>fromCoordinates g l (x t)) r:=by
    rw [xe]
    exact actual_compact_jets B hr (G.background.radius.trans hr).ne'
      (Complex.ofReal_ne_zero.mp (G.background.positiveSpeed r hr))
  have zn:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr zp.ne'
  have l2:l+2≠0:=(show 0<l+2 by linarith).ne'
  have P:=actual_compact_pencil_path G B S W gp.ne' lp.ne' l2 zn dn en
  have P':PencilPath R (fun r=>compactReference (fromCoordinates g l (x r)) r)
    (fun r=>compactWeight (fromCoordinates g l (x r)) r) ((z^2:ℝ):ℂ) u:=by
    simpa only [xr,Complex.ofReal_pow,q,u] using P
  obtain ⟨h,j,MT⟩:=MT
  obtain ⟨β,BF⟩:=BF
  have UV0:=actual_driven_robin_UV_original_phase G gp lp H U bgP bgQ zn (κ:=κ) (a:=a) mp MT BF
  have UV : Tendsto (fun r=>pairEnergy (fullShift
      (runningRobinShift q (robinTheta μ κ a) r) (u r))) atTop (𝓝 0):=by
    simpa only [u,q,map_zero,zero_mul,Complex.zero_re,mul_zero] using UV0
  have Z:=Angular.real_robin_no_growth_of_positive_potential gp lp H J ra mp cut
    (fun r hr=>by simpa only [physical_normalized_data] using V r hr)
    zp P' (ir 0) (ir 1) (ir 2) (ir 3)
    (by simpa only [physical_normalized_data] using UV)
  exact original_mode_zero_of_canonical_zero G gp lp dn zn W Z


#print axioms actual_real_dirichlet_no_growth_of_positive_potential
namespace Angular

theorem actual_high_angular_Dirichlet_no_real_growth
    {R g l μ κ a:ℝ} {d s Z p b M:ℝ→ℝ}
    (gp:0<g) (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (dp:∀r>R,0<d r) (ra:R<a) (mp:0<μ) (cut:∀r≥a,0<robinEll μ κ r)
    {h0:ℝ} (Strong:Tendsto (fun r=>Tip.forceRatio (physicalBackground d s Z p b M g r))
      (𝓝[>]R) (𝓝 h0))
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (bgP:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 3)) atTop (𝓝 0))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 4)) atTop (𝓝 0)):
    ∃ L:ℝ,0<L ∧ ∀lam>L,
      ∀(G:PhysicalJets (lam:=(lam:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
      (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g)
      (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
      (Hlam:FiniteHairExterior R g lam (physicalCoordinates d s Z p b M g lam))
      (en:∀r>R,ell r (d r) (s r) (Z r) lam≠0),
      ∀z:ℝ,0<z→∀w:ℝ→Cell,
      OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g lam z w →
      (∀i,Tendsto (fun r=>reducedCanonicalCurve (realLift d) (realLift s) (realLift Z)
        (realLift p) (realLift b) g lam z w r i) (𝓝[>]R) (𝓝 0)) →
      (∃h j:ℂ,MetricTrace z w 0 h j) →
      (∃β:ℂ,BFPacket (dynBFLog μ) dynBFWeight (realLift s) w 0 β) →
      ∀r>R,w r=0:=by
  obtain ⟨L,Lp,V⟩:=actual_high_angular_Robin_exterior gp H dp ra mp cut Strong
  refine ⟨L,Lp,?_⟩
  intro lam hl G B S Hl en z zp w W ir MT BF
  have lp:=Lp.trans hl
  have pL:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g lam r 3)) atTop (𝓝 0):=by
    apply bgP.congr'
    filter_upwards with r
    rfl
  have qL:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g lam r 4)) atTop (𝓝 0):=by
    apply bgQ.congr'
    filter_upwards with r
    rfl
  exact UVScale.actual_real_dirichlet_no_growth_of_positive_potential G B S gp lp Hl
    (fun r hr=>(dp r hr).ne') en U pL qL mp ra cut (V lam hl) zp W ir MT BF


#print axioms actual_high_angular_Dirichlet_no_real_growth
end Angular
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
