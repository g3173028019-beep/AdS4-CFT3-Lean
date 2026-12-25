import AdS4CFT3.ThermalHairHomogeneousOpticalScalarFlux
import AdS4CFT3.ThermalHairHomogeneousCommonBFTransfer

/-!
# Actual homogeneous two-row optical initial-data uniqueness

The genuine real-speed two-row scalar master is a first-order
linear system on every compact exterior slab, including both
directions of radial transport. A quadratic norm integrating
factor proves zero initial data force zero field and momentum.
This is used to extend the near-horizon one-dimensional regular
advanced uniqueness statement through possible field nodes.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem real_optical_initial_zero_on_slab
    {R a b q:ℝ} (Ra:R<a) (hq:q∈Icc a b)
    {s U:ℝ→ℝ} {z:ℂ} {ψ η:ℝ→ℂ}
    (H:RealOpticalMasterRows R z s U ψ η)
    {C:ℝ} (Cp:0≤C) (speed:∀r∈Icc a b,s r≠0)
    (cap:∀r∈Icc a b,‖(s r:ℂ)⁻¹‖≤C∧‖(z^2+(U r:ℂ))/(s r:ℂ)‖≤C)
    (zero:ψ q=0∧η q=0):
    ∀r∈Icc a b,ψ r=0∧η r=0:=by
  let E:=fun r=>Complex.normSq (ψ r)+Complex.normSq (η r)
  let j:=fun r=>2*((conj (ψ r)*(η r/(s r:ℂ))).re+
    (conj (η r)*((z^2+(U r:ℂ))/(s r:ℂ)*ψ r)).re)
  have EJ(r:ℝ)(hr:R<r):HasDerivAt E (j r) r:=by
    apply ((homogeneous_normSq_jet (H.field r hr)).add (homogeneous_normSq_jet (H.normal r hr))).congr_deriv
    unfold j
    ring
  have Ep(r:ℝ):0≤E r:=add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have bounds(r:ℝ)(hr:r∈Icc a b):j r≤4*C*E r∧-j r≤4*C*E r:=by
    let dx:=η r/(s r:ℂ)
    let dy:=(z^2+(U r:ℂ))/(s r:ℂ)*ψ r
    have X:‖dx‖≤C*(‖ψ r‖+‖η r‖):=by
      rw [show dx=(s r:ℂ)⁻¹*η r by dsimp [dx];ring,norm_mul]
      exact (mul_le_mul_of_nonneg_right (cap r hr).1 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (ψ r)]) Cp)
    have Y:‖dy‖≤C*(‖ψ r‖+‖η r‖):=by
      unfold dy
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (cap r hr).2 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (η r)]) Cp)
    have upper:=pair_norm_sq_upper C Cp (ψ r) (η r) dx dy X Y
    have lower:=pair_norm_sq_upper C Cp (ψ r) (η r) (-dx) (-dy)
      (by simpa only [norm_neg] using X) (by simpa only [norm_neg] using Y)
    refine ⟨upper,?_⟩
    unfold j E
    rw [mul_neg,mul_neg,Complex.neg_re,Complex.neg_re] at lower
    dsimp [dx,dy] at lower
    linarith
  let L:=fun r=>E r*Real.exp (-4*C*r)
  let G:=fun r=>E r*Real.exp (4*C*r)
  have LJ(r:ℝ)(hr:R<r):HasDerivAt L (Real.exp (-4*C*r)*(j r-4*C*E r)) r:=by
    apply ((EJ r hr).fun_mul (((hasDerivAt_id' r).const_mul (-4*C)).exp)).congr_deriv
    ring
  have GJ(r:ℝ)(hr:R<r):HasDerivAt G (Real.exp (4*C*r)*(j r+4*C*E r)) r:=by
    apply ((EJ r hr).fun_mul (((hasDerivAt_id' r).const_mul (4*C)).exp)).congr_deriv
    ring
  have Lanti:AntitoneOn L (Icc a b):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun r hr=>(LJ r (Ra.trans_le hr.1)).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Icc] at hr
      exact (LJ r (Ra.trans hr.1)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(LJ r (Ra.trans hr.1)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (bounds r ⟨hr.1.le,hr.2.le⟩).1)
  have Gmono:MonotoneOn G (Icc a b):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun r hr=>(GJ r (Ra.trans_le hr.1)).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Icc] at hr
      exact (GJ r (Ra.trans hr.1)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(GJ r (Ra.trans hr.1)).deriv]
      exact mul_nonneg (Real.exp_nonneg _) (by linarith [(bounds r ⟨hr.1.le,hr.2.le⟩).2])
  have e:E q=0:=by simp [E,zero.1,zero.2]
  intro r hr
  have er:E r=0:=by
    rcases le_total q r with qr|rq
    · have h:=Lanti hq hr qr
      have h0:L q=0:=by simp [L,e]
      rw [h0] at h
      exact le_antisymm (nonpos_of_mul_nonpos_left h (Real.exp_pos _)) (Ep r)
    · have h:=Gmono hr hq rq
      have h0:G q=0:=by simp [G,e]
      rw [h0] at h
      exact le_antisymm (nonpos_of_mul_nonpos_left h (Real.exp_pos _)) (Ep r)
  unfold E at er
  exact ⟨Complex.normSq_eq_zero.mp (by nlinarith [Complex.normSq_nonneg (ψ r),Complex.normSq_nonneg (η r)]),
    Complex.normSq_eq_zero.mp (by nlinarith [Complex.normSq_nonneg (ψ r),Complex.normSq_nonneg (η r)])⟩

theorem real_optical_zero_initial_unique
    {R q:ℝ} (hq:R<q) {s U:ℝ→ℝ} {z:ℂ} {ψ η:ℝ→ℂ}
    (H:RealOpticalMasterRows R z s U ψ η)
    (sp:∀r>R,0<s r) (sc:ContinuousOn s (Ioi R)) (Uc:ContinuousOn U (Ioi R))
    (zero:ψ q=0∧η q=0):
    ∀r>R,ψ r=0∧η r=0:=by
  intro r hr
  let a:=min q r
  let b:=max q r
  have Ra:R<a:=lt_min hq hr
  have ab:a≤b:=(min_le_left _ _).trans (le_max_left _ _)
  have qr:q∈Icc a b:=⟨min_le_left _ _,le_max_left _ _⟩
  have rr:r∈Icc a b:=⟨min_le_right _ _,le_max_right _ _⟩
  have sn:∀r∈Icc a b,(s r:ℂ)≠0:=fun x hx=>Complex.ofReal_ne_zero.mpr (sp x (Ra.trans_le hx.1)).ne'
  have sub:Icc a b⊆Ioi R:=fun x hx=>Ra.trans_le hx.1
  have A:ContinuousOn (fun t:ℝ=>(s t:ℂ)⁻¹) (Icc a b):=
    ((Complex.continuous_ofReal.comp_continuousOn sc).mono sub).inv₀ sn
  have V:ContinuousOn (fun t:ℝ=>(z^2+(U t:ℂ))/(s t:ℂ)) (Icc a b):=
    (continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn Uc).mono sub)).div ((Complex.continuous_ofReal.comp_continuousOn sc).mono sub) sn
  obtain ⟨c,Hc⟩:=isCompact_Icc.bddAbove_image A.norm
  obtain ⟨d,Hd⟩:=isCompact_Icc.bddAbove_image V.norm
  let C:=max (max c d) 0
  have Cp:0≤C:=le_max_right _ _
  have cap(t:ℝ)(ht:t∈Icc a b):‖(s t:ℂ)⁻¹‖≤C∧‖(z^2+(U t:ℂ))/(s t:ℂ)‖≤C:=
    ⟨(Hc (mem_image_of_mem _ ht)).trans ((le_max_left c d).trans (le_max_left _ _)),
      (Hd (mem_image_of_mem _ ht)).trans ((le_max_right c d).trans (le_max_left _ _))⟩
  exact real_optical_initial_zero_on_slab Ra qr H Cp (fun t ht=>Complex.ofReal_ne_zero.mp (sn t ht))
    cap zero r rr

theorem actual_homogeneous_potential_continuous {P:PhysicalWeylProblem} (B:WeylBackground P):
    ContinuousOn (actualHomogeneousPotential P) (Ioi P.R):=by
  have Cs:ContinuousOn P.s (Ioi P.R):=by
    intro r hr
    have J:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.geom.speed r hr)
    exact J.continuousAt.continuousWithinAt
  have Q:ContinuousOn (fun r=>compactHomogeneousRatio (fromCoordinates P.g P.lam
      (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r))) (Ioi P.R):=
    (compact_homogeneous_ratio_continuous P.g P.lam).comp_continuousOn B.exterior.continuous
  apply (Cs.mul Q).congr
  intro r hr
  change actualHomogeneousPotential P r=P.s r*compactHomogeneousRatio (fromCoordinates P.g P.lam
      (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r))
  rw [physical_normalized_data]
  rfl

#print axioms real_optical_zero_initial_unique
#print axioms actual_homogeneous_potential_continuous
end AdS4CFT3.Scalar.Thermal.Homogeneous
