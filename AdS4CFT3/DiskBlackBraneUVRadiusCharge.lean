import AdS4CFT3.DiskBlackBraneDepthRadius
import AdS4CFT3.DiskBlackBraneOnShellFirstLaw

/-!
# Boundary-shape extraction of the thermal entanglement response

At the same proper holographic depth ζ=z/R the vacuum radius is
√(1−ζ²). The physical thermal radius differs by P_UV ζ³/3+o(ζ³).
Thus the finite, temperature-dependent response in the disk first
law can be read straight off the embedding in the unperturbed UV
radial gauge. In particular positive-mass surfaces are genuinely
narrower than the vacuum surface near the boundary.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem radius_uv_square_response {m : ℝ} (hm : 0≤m) :
    Tendsto (fun ζ=>(radiusAtDepth m ζ^2-1+ζ^2)/ζ^3) (𝓝[>] (0:ℝ))
      (𝓝 (2*boundaryMomentum m (physicalDisk m).1 (physicalDisk m).2/3)) := by
  let u := (physicalDisk m).1
  let P := boundaryMomentum m u (physicalDisk m).2
  let e := physicalCutParameter m
  have T := physicalCutParameter_limit hm
  have S := physical_disk_regular hm
  have U := (uv_height S).comp T
  have A : Tendsto (fun ζ=>exp (-u (e ζ))) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def,neg_zero,exp_zero] using ((continuous_exp.tendsto (-(0:ℝ))).comp U.neg)
  have C := (fixed_perimeter_cubic S hm).comp T
  have L := ((A.add (A.pow 2)).neg).mul C
  have val : -((1:ℝ)+1^2)*(-P/3)=2*P/3 := by ring
  change Tendsto _ _ (𝓝 (-((1:ℝ)+1^2)*(-P/3))) at L
  rw [val] at L; apply L.congr'
  have cap : 0<diskHeight m 1 := mul_pos (exp_pos _) zero_lt_one
  filter_upwards [Ioo_mem_nhdsGT cap] with ζ h
  obtain ⟨I,E⟩ := physicalCutParameter_spec hm (Ioo_subset_Ioc_self h)
  change exp (u (e ζ))*e ζ=ζ at E
  have ss : (sqrt (ang (e ζ)))^2=ang (e ζ) := sq_sqrt (by
    unfold ang; exact sub_nonneg.mpr (pow_le_one₀ I.1.le I.2))
  change -(exp (-u (e ζ))+exp (-u (e ζ))^2)*((exp (-u (e ζ))-1)/(e ζ)^3)=_
  have shape : radiusAtDepth m ζ=exp (u (e ζ))*sqrt (ang (e ζ)) := by
    simp only [radiusAtDepth,cylinderRadius,one_mul,u,e]
  rw [shape,mul_pow,ss,exp_neg]
  have D : ang (e ζ)=1-(e ζ)^2 := rfl
  rw [D]
  let v := exp (u (e ζ)); let t := e ζ
  change -(v⁻¹+(v⁻¹)^2)*((v⁻¹-1)/t^3)=(v^2*(1-t^2)-1+ζ^2)/ζ^3
  change v*t=ζ at E
  nth_rw 1 [←E]; nth_rw 1 [←E]
  field_simp [show v≠0 from (exp_pos _).ne',show t≠0 from I.1.ne'] <;> ring

theorem radius_uv_limit {m : ℝ} (hm : 0≤m) : Tendsto (radiusAtDepth m) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have S := physical_disk_regular hm
  have C := (cylinderRadius_cont (R:=1) S) 0 (show (0:ℝ)∈Icc 0 1 by norm_num)
  have E := (C.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)).tendsto
  have H := E.comp (physicalCutParameter_limit hm)
  have Q : cylinderRadius 1 (physicalDisk m).1 0=1 := by simp [cylinderRadius,ang,S.anchored]
  rw [Q] at H; exact H

theorem radius_uv_charge {m : ℝ} (hm : 0≤m) :
    Tendsto (fun ζ=>(radiusAtDepth m ζ-sqrt (1-ζ^2))/ζ^3) (𝓝[>] (0:ℝ))
      (𝓝 (boundaryMomentum m (physicalDisk m).1 (physicalDisk m).2/3)) := by
  have V : Tendsto (fun ζ:ℝ=>sqrt (1-ζ^2)) (𝓝[>] 0) (𝓝 1) := by simpa using ((uv_id.pow 2).const_sub 1).sqrt
  have L := (radius_uv_square_response hm).div ((radius_uv_limit hm).add V) (by norm_num : (1:ℝ)+1≠0)
  convert L.congr' ?_ using 1
  · congr 1; ring
  have cap : 0<diskHeight m 1 := mul_pos (exp_pos _) zero_lt_one
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,Ioo_mem_nhdsGT cap] with ζ i h
  have Z : 0≤1-ζ^2 := sub_nonneg.mpr (pow_le_one₀ i.1.le i.2.le)
  have sq := sq_sqrt Z
  have den := add_pos_of_pos_of_nonneg (radiusAtDepth_positive hm h) (sqrt_nonneg (1-ζ^2))
  change ((radiusAtDepth m ζ^2-1+ζ^2)/ζ^3)/(radiusAtDepth m ζ+sqrt (1-ζ^2))=(radiusAtDepth m ζ-sqrt (1-ζ^2))/ζ^3
  field_simp [den.ne',i.1.ne']; nlinarith only [sq]

#print axioms radius_uv_charge
end AdS4CFT3.DiskThermal.BlackBrane
