import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularAnnulus
import AdS4CFT3.ThermalHairPolarDynamicActualRobinGrowthBound

/-!
# Glue the two joint end estimates to actual interior positivity

The high-angular limit must be uniform across all radii.
The UV and IR are open radial ends, not compact annuli.
Given the two genuinely joint endpoint assertions, the
product filter yields fixed threshold rectangles, which
combine with the verified actual compact-annulus theorem.
The resulting positive true S-deformed matrix excludes
pure-real growth in the whole exterior.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set Complex
open scoped Topology

theorem actual_high_angular_all_radius
    {R g l:ℝ} {d s Z p b M:ℝ→ℝ} (gp:0<g)
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (dp:∀r>R,0<d r)
    {theta tau:ℝ→ℝ} (TC:ContinuousOn theta (Ioi R)) (DC:ContinuousOn tau (Ioi R))
    (UV:∀ᶠ v:ℝ×ℝ in atTop ×ˢ 𝓝[>] (0:ℝ),
      AngularPositive (physicalBackground d s Z p b M g v.1) v.2 (theta v.1) (tau v.1))
    (IR:∀ᶠ v:ℝ×ℝ in 𝓝[>] R ×ˢ 𝓝[>] (0:ℝ),
      AngularPositive (physicalBackground d s Z p b M g v.1) v.2 (theta v.1) (tau v.1)):
    ∃ L:ℝ,0<L ∧ ∀lam>L,∀r>R,
      let A:=robinReference (physicalPath d s Z p b M g lam r) r (theta r) (tau r)
      0<A.v11 ∧ 0<A.v11*A.v22-A.v12^2:=by
  obtain ⟨u,hu,v,hv,hUV⟩:=Filter.mem_prod_iff.mp UV
  obtain ⟨i,hi,j,hj,hIR⟩:=Filter.mem_prod_iff.mp IR
  obtain ⟨bR,hb⟩:=eventually_atTop.mp hu
  obtain ⟨a,ra,ha⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hi
  obtain ⟨epsU,Upos,heu⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hv
  obtain ⟨epsI,Ipos,hei⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hj
  obtain ⟨L0,L0p,Lann⟩:=actual_annulus_angle_cutoff gp H dp ra (le_max_left a bR) TC DC
  let L:=max L0 (max epsU⁻¹ epsI⁻¹)
  have Lp:0<L:=L0p.trans_le (le_max_left _ _)
  refine ⟨L,Lp,?_⟩
  intro lam hl r hr
  have lp:=Lp.trans hl
  have lpI:epsI⁻¹<lam:=(le_max_right epsU⁻¹ epsI⁻¹).trans_lt ((le_max_right L0 _).trans_lt hl)
  have lpU:epsU⁻¹<lam:=(le_max_left epsU⁻¹ epsI⁻¹).trans_lt ((le_max_right L0 _).trans_lt hl)
  have ni:0<lam⁻¹:=inv_pos.mpr lp
  have nu:lam⁻¹<epsU:=(inv_lt_comm₀ lp Upos).mpr lpU
  have nh:lam⁻¹<epsI:=(inv_lt_comm₀ lp Ipos).mpr lpI
  have V:(∀r>R,AngularPositive (physicalBackground d s Z p b M g r) lam⁻¹ (theta r) (tau r) →
      let A:=robinReference (physicalPath d s Z p b M g lam r) r (theta r) (tau r)
      0<A.v11 ∧ 0<A.v11*A.v22-A.v12^2):=by
    intro t ht h
    have F0:0<(physicalBackground d s Z p b M g t).F:=H.speed t ht
    have exact':=angular_physical_matrix_positive (physicalBackground d s Z p b M g t)
      lam⁻¹ t (theta t) (tau t) ni (H.radius.trans ht) (dp t ht) F0 gp rfl h
    rw [physical_angular_path,inv_inv] at exact'
    exact exact'
  by_cases tr:r<a
  · apply V r hr
    have h:(r,lam⁻¹)∈i×ˢj:=⟨ha ⟨hr,tr⟩,hei ⟨ni,nh⟩⟩
    exact hIR h
  · by_cases br:max a bR≤r
    · apply V r hr
      have h:(r,lam⁻¹)∈u×ˢv:=⟨hb r ((le_max_right a bR).trans br),heu ⟨ni,nu⟩⟩
      exact hUV h
    · exact Lann lam ((le_max_left L0 _).trans_lt hl) r ⟨le_of_not_gt tr,le_of_not_ge br⟩

theorem positive_matrix_comparison (A:RealBlocks) (G:0<A.v11)
    (D:0<A.v11*A.v22-A.v12^2) (X W:ℂ):
    0≤potentialEnergy A X W:=by
  have S:0<A.v22-A.v12^2/A.v11:=by
    apply sub_pos.mpr
    apply (div_lt_iff₀ G).mpr
    linarith [D,mul_comm A.v11 A.v22]
  exact (real_quadratic_strict G S X W).1

theorem real_robin_no_growth_of_positive_potential {R g lam μ κ a:ℝ}
    {x:ℝ → Coordinates} (gp:0<g) (lp:0<lam) (H:FiniteHairExterior R g lam x)
    (J:∀r>R,CompactJets (fun t=>fromCoordinates g lam (x t)) r)
    (ra:R<a) (mp:0<μ) (cut:∀r≥a,0<robinEll μ κ r)
    (V:∀r>R,let A:=robinReference (fromCoordinates g lam (x r)) r (robinTheta μ κ a r) (robinTau μ κ a r)
      0<A.v11 ∧ 0<A.v11*A.v22-A.v12^2)
    {z:ℝ} (zp:0<z) {u:ℝ→Canonical}
    (P:PencilPath R (fun r=>compactReference (fromCoordinates g lam (x r)) r)
      (fun r=>compactWeight (fromCoordinates g lam (x r)) r) ((z^2:ℝ):ℂ) u)
    (X:Tendsto (fun r=>(u r).x) (𝓝[>]R) (𝓝 0))
    (W:Tendsto (fun r=>(u r).y) (𝓝[>]R) (𝓝 0))
    (N:Tendsto (fun r=>(u r).p) (𝓝[>]R) (𝓝 0))
    (Q:Tendsto (fun r=>(u r).q) (𝓝[>]R) (𝓝 0))
    (UV:Tendsto (fun r=>pairEnergy (fullShift
      (runningRobinShift (fun t=>fromCoordinates g lam (x t)) (robinTheta μ κ a) r) (u r))) atTop (𝓝 0)):
    ∀r>R,(u r).x=0∧(u r).y=0∧(u r).p=0∧(u r).q=0:=by
  let q:=fun t=>fromCoordinates g lam (x t)
  let A:=fun r=>compactReference (q r) r
  let K:=fun r=>compactWeight (q r) r
  let theta:=robinTheta μ κ a
  let tau:=robinTau μ κ a
  let S:=runningRobinShift q theta
  have fixed(r:ℝ):FixedCouplings q r:=by constructor <;> intro t <;> rfl
  have Wp(r:ℝ)(hr:R<r):0<(K r).a∧0<(K r).b-(K r).c^2/(K r).a:=by
    obtain ⟨a,b⟩:=compact_weight_schur (q r) r (H.radius.trans hr).ne'
      (H.chart r hr).lapse (H.chart r hr).ell (H.speed r hr) gp lp (H.rho r hr)
    refine ⟨a,?_⟩
    change 0<(compactWeight (q r) r).b-(compactWeight (q r) r).c^2/(compactWeight (q r) r).a
    rw [b]
    have rho:0≤(q r).rho:=by rw [show (q r).rho=(r⁻¹)^2 from H.rho r hr];positivity
    have F0:0<(q r).F:=H.speed r hr
    have g0:0<(q r).gamma:=gp
    have l0:0<(q r).lam:=lp
    positivity
  have Kp(r:ℝ)(hr:R<r):0<(A r).k11∧0<(A r).k22-(A r).k12^2/(A r).k11:=by
    obtain ⟨a,b⟩:=compact_kinetic_schur (q r) r (H.radius.trans hr).ne'
      (H.chart r hr).lapse (H.chart r hr).ell (H.speed r hr) gp lp (H.rho r hr)
    refine ⟨a,?_⟩
    change 0<(compactReference (q r) r).k22-(compactReference (q r) r).k12^2/(compactReference (q r) r).k11
    rw [b]
    have rg:0<(q r).gamma:=gp
    have rf:0<(q r).F:=H.speed r hr
    have rp:0<r:=H.radius.trans hr
    positivity
  have sm:=running_robin_shift_smooth H mp cut J
  have E(r:ℝ)(hr:R<r):shiftDerivative S r=robinPointShiftJet (q r) r (theta r) (tau r):=
    running_robin_shift_jet (J r hr) (fixed r) (actual_cutoff_theta_derivative H.radius mp cut hr)
      (H.radius.trans hr).ne' (H.chart r hr).ell (H.chart r hr).total
  have B(r:ℝ)(hr:R<r)(X W:ℂ):
    potentialEnergy (fullShiftBlocks (A r) (S r) (shiftDerivative S r)) X W≥
      -(0:ℝ)*weightEnergy (K r) X W:=by
    rw [E r hr,neg_zero,zero_mul]
    exact positive_matrix_comparison _ (V r hr).1 (V r hr).2 X W
  have IR:=real_robin_ingoing_energy_zero (μ:=μ) (κ:=κ) H ra X W N Q
  exact high_growth_exclusion P (sq_pos_of_pos zp) sm Wp Kp B IR UV

#print axioms actual_high_angular_all_radius
#print axioms real_robin_no_growth_of_positive_potential
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
