import AdS4CFT3.ThermalHairPolarDynamicActualCompactReference
import AdS4CFT3.ThermalHairPolarDynamicGrowthOriginalEnds
import AdS4CFT3.ThermalHairPolarDynamicActualCompactExterior
import AdS4CFT3.ThermalHairPolarDynamicActualRealGrowthBound
import AdS4CFT3.ThermalHairPolarDynamicActualBFWeight

/-!
# Original OnShell real growth bound after the nonlinear finite-hair S-shift

The compactified reference is the original physical zero-frequency
reference, so the affine pencil parameter is exactly z² rather
than z²−1. The old physical Dirichlet endpoint calculation is
reused unchanged through the proven correction-energy limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology
variable {R:ℝ} {d s Z p b M:ℝ→ℝ} {g l:ℝ}

theorem actual_compact_pencil_path
    (G:PhysicalJets (lam:=(l:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    {z:ℂ} {w:ℝ→Cell} (W:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift b) (realLift M) g l z w)
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0) (zn:z≠0)
    (dn:∀r>R,d r≠0) (en:∀r>R,ell r (d r) (s r) (Z r) l≠0):
    PencilPath R
      (fun r=>compactReference (physicalPath d s Z p b M g l r) r)
      (fun r=>compactWeight (physicalPath d s Z p b M g l r) r)
      (z^2) (actualReducedPhase d s Z p b g l z w):=by
  have P:=actual_reduced_pencil_path G B S W gn ln l2 zn dn en
  have E(r:ℝ)(hr:R<r):
      spectralVelocity (compactReference (physicalPath d s Z p b M g l r) r)
        (compactWeight (physicalPath d s Z p b M g l r) r) (z^2)
        (actualReducedPhase d s Z p b g l z w r)=
      spectralVelocity (referenceBlocks d s Z p b M g l r)
        (physicalSpectralWeight d s Z p g l r) (z^2-1)
        (actualReducedPhase d s Z p b g l z w r):=by
    have sn:=Complex.ofReal_ne_zero.mp (G.background.positiveSpeed r hr)
    have en':ellR r (d r) (s r) (Z r) l≠0:=by
      have e:=en r hr
      have cast:ell r (d r) (s r) (Z r) l=(ellR r (d r) (s r) (Z r) l:ℂ):=by
        dsimp [ell,ellR];push_cast;rfl
      rw [cast] at e;exact Complex.ofReal_ne_zero.mp e
    rw [actual_compact_reference_eq G B S gn ln l2 dn en hr,
      actual_compact_weight_eq d s Z p b M g l r (G.background.radius.trans hr).ne' sn en']
    exact spectral_velocity_zero_recenter _ _ z _
  constructor
  · intro r hr;rw [E r hr];exact P.xpos r hr
  · intro r hr;rw [E r hr];exact P.ypos r hr
  · intro r hr;rw [E r hr];exact P.ppos r hr
  · intro r hr;rw [E r hr];exact P.qpos r hr

theorem original_diagonal_shift_eq (r:ℝ) (rn:r≠0):
    originalDiagonalShift (physicalPath d s Z p b M g l) r=physicalBFShift d s Z g l r:=by
  dsimp [originalDiagonalShift,physicalPath,physicalData,physicalBFShift,bHat]
  congr 1 <;> field_simp [rn] <;> ring

theorem actual_real_growth_finite_bound
    (G:PhysicalJets (lam:=(l:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (gp:0<g) (lp:0<l)
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (dn:∀r>R,d r≠0) (en:∀r>R,ell r (d r) (s r) (Z r) l≠0)
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (force:Tendsto (fun r:ℝ=>(r:ℂ)*(b r:ℂ)) atTop (𝓝 0))
    {μ:ℝ} (mp:0<μ):
    ∃ C:ℝ,0≤C ∧ ∀z:ℝ,0<z → C<z^2 → ∀w:ℝ→Cell,
      OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b)
        (realLift M) g l z w →
      (∀i,Tendsto (fun r=>reducedCanonicalCurve (realLift d) (realLift s) (realLift Z)
        (realLift p) (realLift b) g l z w r i) (𝓝[>]R) (𝓝 0)) →
      (∃h j:ℂ,MetricTrace z w 0 h j) →
      (∃β:ℂ,BFPacket (dynBFLog μ) dynBFWeight (realLift s) w 0 β) →
      ∀r>R,w r=0:=by
  let x:=physicalCoordinates d s Z p b M g l
  let q:=physicalPath d s Z p b M g l
  have xeq:(fun t=>fromCoordinates g l (x t))=q:=by funext t;exact physical_normalized_data d s Z p b M g l t
  have J(r:ℝ)(hr:R<r):CompactJets (fun t=>fromCoordinates g l (x t)) r:=by
    rw [xeq]
    exact actual_compact_jets B hr (G.background.radius.trans hr).ne'
      (Complex.ofReal_ne_zero.mp (G.background.positiveSpeed r hr))
  obtain ⟨C,hc,F⟩:=finite_hair_real_growth_from_original_ends gp lp H J
  refine ⟨C,hc,?_⟩
  intro z zp hz w W ir MT BF
  obtain ⟨h,j,MT⟩:=MT
  obtain ⟨β,BF⟩:=BF
  let u:=actualReducedPhase d s Z p b g l z w
  have zn:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr zp.ne'
  have l2:l+2≠0:=(show 0<l+2 by linarith).ne'
  have l2c:(l:ℂ)+2≠0:=by exact_mod_cast l2
  have P:=actual_compact_pencil_path G B S W gp.ne' lp.ne' l2 zn dn en
  have p':PencilPath R (fun r=>compactReference (fromCoordinates g l (x r)) r)
      (fun r=>compactWeight (fromCoordinates g l (x r)) r) ((z^2:ℝ):ℂ) u:=by
    have xr(t:ℝ):fromCoordinates g l (x t)=q t:=congrFun xeq t
    simpa only [xr,Complex.ofReal_pow,u,q] using P
  have L:=actual_BF_boundary_weight mp
  have X:Tendsto (fun r=>(u r).x) atTop (𝓝 (-h/2-j/(2*z))):=
    uv_grav_coordinate U zn MT
  have Y:Tendsto (bfResponseWeight (fun r=>(u r).y)) atTop (𝓝 β):=by
    apply ((uv_scalar_coordinate U L MT BF).1).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    rw [dynBFWeight_rpow r rp.le]
    rfl
  have snU:∀ᶠ r in atTop,(s r:ℂ)≠0:=(eventually_gt_atTop R).mono fun r hr=>G.background.positiveSpeed r hr
  have tnU:∀ᶠ r:ℝ in atTop,total r (d r) (s r) (Z r) (p r) g l≠0:=
    (eventually_gt_atTop R).mono fun r hr=>G.chartTotal r hr
  have enU:∀ᶠ r:ℝ in atTop,ell r (d r) (s r) (Z r) l≠0:=
    (eventually_gt_atTop R).mono fun r hr=>en r hr
  have old:Tendsto (fun r=>pairEnergy
      (fullShift (originalDiagonalShift (fun t=>fromCoordinates g l (x t)) r) (u r))) atTop (𝓝 0):=by
    rw [xeq]
    apply (physical_BF_real_UV_zero (R:=R) U L l2c zn MT BF snU force tnU enU).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    rw [original_diagonal_shift_eq r rp.ne']
    rfl
  have Z0:=F z hz u p' (ir 0) (ir 1) (ir 2) (ir 3) ⟨_,X⟩ ⟨_,Y⟩ old
  intro r hr
  obtain ⟨x0,y0,p0,q0⟩:=Z0 r hr
  let phase:=reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p)
    (realLift b) g l z w r
  have e:phase=0:=by
    funext i;fin_cases i
    · exact x0
    · exact y0
    · exact p0
    · exact q0
  let v:=reducedCurve (realLift d) (realLift s) (realLift Z) (realLift p) l z w r
  have dt:=determinant_nonzero (b:=(b r:ℂ)) (Complex.ofReal_ne_zero.mpr (dn r hr))
    (Complex.ofReal_ne_zero.mpr gp.ne') (Complex.ofReal_ne_zero.mpr lp.ne') l2c (G.chartTotal r hr)
  have a:decode r (d r) (s r) (Z r) (p r) (b r) g l 0 phase=v:=decode_encode _ _ _ _ _ _ _ _ _ dt v
  rw [e] at a
  have zero:v=⟨0,0,0,0⟩:=by rw [←a];dsimp [decode];simp
  have restoreEq:=reduced_curve_restore G W zn hr
  change reducedPhysical r (d r) (s r) (Z r) (p r) (b r) g l z v=w r at restoreEq
  rw [zero] at restoreEq
  rw [←restoreEq]
  funext i;fin_cases i <;> dsimp [reducedPhysical,liftQuadFrequency,restore,lapseRead,pack] <;> simp

#print axioms actual_real_growth_finite_bound
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
