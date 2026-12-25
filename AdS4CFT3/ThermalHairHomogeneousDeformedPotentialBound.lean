import AdS4CFT3.ThermalHairHomogeneousActualCompactPotential

/-!
# Uniform finite lower bound of the true homogeneous BF-deformed potential

The exact homogeneous S-deformed potential is bounded at infinity
because its critical r² term cancels. The original physical transverse
estimates control r²(F-d) and r²(M+9/4); the remaining compact
backreaction expression is a polynomial in the true UV coordinates.
At the nonextremal tip S vanishes and every compact coefficient is
finite. On the intervening compact radial interval continuity gives
a finite global lower bound. No positive potential or full stability
assumption is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def compactHomogeneousRemainder (q:Data):ℝ:=
  (3/2)*E q-(3/2)*q.gamma*q.F*q.P^2+2*q.gamma*compactBackreactionSlope q

theorem compact_homogeneous_remainder_continuous (g l:ℝ):
    Continuous (fun x:Coordinates=>compactHomogeneousRemainder (fromCoordinates g l x)):=by
  unfold compactHomogeneousRemainder compactBackreactionSlope E fromCoordinates
  fun_prop

theorem compact_homogeneous_deformed_ratio_continuous (g l:ℝ):
    Continuous (fun x:Coordinates=>compactHomogeneousDeformedRatio (fromCoordinates g l x)):=by
  unfold compactHomogeneousDeformedRatio compactBackreactionSlope E fromCoordinates
  fun_prop

theorem actual_deformed_homogeneous_tip (P:PhysicalWeylProblem)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (B:WeylBackground P):
    Tendsto (actualHomogeneousDeformedPotential P) (𝓝[>]P.R) (𝓝 0):=by
  obtain ⟨x,L,_,_,_⟩:=B.exterior.tip
  obtain ⟨sl,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have ratio:=((compact_homogeneous_deformed_ratio_continuous P.g P.lam).tendsto x).comp L
  have E:Tendsto (fun r=>P.s r*compactHomogeneousDeformedRatio
      (fromCoordinates P.g P.lam (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r)))
      (𝓝[>]P.R) (𝓝 0):=by simpa only [Function.comp_def,zero_mul] using sl.mul ratio
  apply E.congr'
  filter_upwards with r
  rw [physical_normalized_data]
  rfl

theorem actual_deformed_homogeneous_UV_identity (P:PhysicalWeylProblem) {r:ℝ} (rn:r≠0):
    let q:=physicalPath P.d P.s P.Z P.p P.b P.M P.g P.lam r
    actualHomogeneousDeformedPotential P r=
      q.F*((9/4)*(r^2*(q.F-q.d))+q.d*(r^2*(q.mass+9/4))+compactHomogeneousRemainder q):=by
  unfold actualHomogeneousDeformedPotential compactHomogeneousDeformedRatio compactHomogeneousRemainder
    physicalPath physicalData
  field_simp [rn] <;> ring

theorem actual_deformed_homogeneous_UV_bound (P:PhysicalWeylProblem) (B:WeylBackground P):
    ∃C:ℝ,0≤C∧∀ᶠ r in atTop,‖actualHomogeneousDeformedPotential P r‖≤C:=by
  let x:=physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam
  let q:=physicalPath P.d P.s P.Z P.p P.b P.M P.g P.lam
  have d0:Tendsto (fun r=>(q r).d) atTop (𝓝 1):=by
    simpa [q,physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 0
  have f0:Tendsto (fun r=>(q r).F) atTop (𝓝 1):=by
    simpa [q,physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  have rem0:=((compact_homogeneous_remainder_continuous P.g P.lam).tendsto
      (uvOrigin P.lam)).comp B.exterior.uv
  have rem:Tendsto (fun r=>compactHomogeneousRemainder (q r)) atTop
      (𝓝 (compactHomogeneousRemainder (fromCoordinates P.g P.lam (uvOrigin P.lam)))):=by
    apply rem0.congr'
    filter_upwards with r
    change compactHomogeneousRemainder (fromCoordinates P.g P.lam (x r))=compactHomogeneousRemainder (q r)
    rw [physical_normalized_data]
  obtain ⟨D,dp,Db⟩:=finite_endpoint_bound d0
  obtain ⟨F,fp,Fb⟩:=finite_endpoint_bound f0
  obtain ⟨U,up,Ub⟩:=finite_endpoint_bound rem
  obtain ⟨M,mp,FF,MM⟩:=B.exterior.transverse
  have m0:0≤M:=zero_le_one.trans mp
  let C:=F*((9/4)*M+D*M+U)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [Db,Fb,Ub,FF,MM,eventually_gt_atTop P.R] with r db fb ub ff mm rr
  have rn: r≠0:=(B.geom.radius.trans rr).ne'
  have rho:(q r).rho=(r⁻¹)^2:=rfl
  change |(q r).F-(q r).d|≤M*(q r).rho at ff
  change |(q r).mass+9/4|≤M*(q r).rho at mm
  have xBound:‖r^2*((q r).F-(q r).d)‖≤M:=by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg r)]
    calc
      r^2*|(q r).F-(q r).d| ≤ r^2*(M*(q r).rho):=mul_le_mul_of_nonneg_left ff (sq_nonneg r)
      _ = M:=by rw [rho];field_simp [rn] <;> ring
  have mBound:‖r^2*((q r).mass+9/4)‖≤M:=by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg r)]
    calc
      r^2*|(q r).mass+9/4| ≤ r^2*(M*(q r).rho):=mul_le_mul_of_nonneg_left mm (sq_nonneg r)
      _ = M:=by rw [rho];field_simp [rn] <;> ring
  rw [actual_deformed_homogeneous_UV_identity P rn]
  change ‖(q r).F*((9/4)*(r^2*((q r).F-(q r).d))+
    (q r).d*(r^2*((q r).mass+9/4))+compactHomogeneousRemainder (q r))‖≤C
  let f:ℝ:=(9/4)*(r^2*((q r).F-(q r).d))
  let m:ℝ:=(q r).d*(r^2*((q r).mass+9/4))
  let c:ℝ:=compactHomogeneousRemainder (q r)
  have fe:‖f‖≤(9/4)*M:=by
    rw [show f=(9/4)*(r^2*((q r).F-(q r).d)) from rfl,norm_mul]
    norm_num only [Real.norm_of_nonneg (show 0≤(9/4:ℝ) by norm_num)]
    exact mul_le_mul_of_nonneg_left xBound (by norm_num)
  have me:‖m‖≤D*M:=by
    rw [show m=(q r).d*(r^2*((q r).mass+9/4)) from rfl,norm_mul]
    exact mul_le_mul db mBound (norm_nonneg _) dp
  have sum:‖f+m+c‖≤(9/4)*M+D*M+U:=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add fe me)) ub)
  change ‖(q r).F*(f+m+c)‖≤C
  rw [norm_mul]
  exact mul_le_mul fb sum (norm_nonneg _) fp

theorem actual_homogeneous_deformed_global_bound (P:PhysicalWeylProblem)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (B:WeylBackground P):
    ∃C:ℝ,0≤C∧∀r>P.R,‖actualHomogeneousDeformedPotential P r‖≤C:=by
  have SC:ContinuousOn P.s (Ioi P.R):=fun r hr=>(T.speedCont r hr).continuousWithinAt
  have RC:ContinuousOn (fun r=>compactHomogeneousDeformedRatio
      (fromCoordinates P.g P.lam (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r))) (Ioi P.R):=
    (compact_homogeneous_deformed_ratio_continuous P.g P.lam).comp_continuousOn B.exterior.continuous
  have CC:ContinuousOn (actualHomogeneousDeformedPotential P) (Ioi P.R):=by
    apply (SC.mul RC).congr
    intro r hr
    change actualHomogeneousDeformedPotential P r=P.s r*compactHomogeneousDeformedRatio
      (fromCoordinates P.g P.lam (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r))
    rw [physical_normalized_data]
    rfl
  exact radial_global_bound CC (actual_deformed_homogeneous_tip P T B)
    (actual_deformed_homogeneous_UV_bound P B)

#print axioms actual_homogeneous_deformed_global_bound
end AdS4CFT3.Scalar.Thermal.Homogeneous
