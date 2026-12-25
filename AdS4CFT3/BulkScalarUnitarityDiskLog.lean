import AdS4CFT3.BulkScalarUnitarityPlane

/-!
# Full disk coefficient of the unitarity-edge logarithm

The coefficient of −log ε is the integral, over the open boundary
disk, of H² times all four squared normalized time/spatial jets plus
the squared scalar trace. A dominated-convergence theorem on the
actual common UV plane includes its collapsing fibers. It identifies
precisely when the logarithm is absent and, for an excited boundary
trace, proves genuine divergence to +infinity. No assertion of a
universal finite part is made for the unrestricted disk.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.ScalarPacket.UnitarityEdge
open BulkBallGravity

def boundaryDisk (a b R : ℝ) := {q:Plane | 0<capHeight a b R q}
def diskCoefficient (U : CauchyData) (L R a b : ℝ) :=
  normalization L R*∫q in boundaryDisk a b R,coefficient U (capHeight a b R q) q

theorem open_boundary (a b R : ℝ) : IsOpen (boundaryDisk a b R) :=
  isOpen_lt (continuous_const (y:=(0:ℝ))) (height_cont a b R)

theorem boundary_inside {R : ℝ} (rp : 0<R) (a b : ℝ) : boundaryDisk a b R⊆span a b R := by
  intro q h; exact inside_square rp (p:=(q,capHeight a b R q/2))
    ⟨half_pos h,half_lt_self h⟩

theorem bracket_regular (U : CauchyData) (C : ContDiff ℝ 2 U.amp) (V : ContDiff ℝ 1 U.vel) (H : ℝ) (q : Plane) :
    DifferentiableAt ℝ (bracket U (1/2) H q) 0 := by
  let line : ℝ→Point := fun z=>(q,z)
  have L : ContDiff ℝ 1 line := contDiff_const.prodMk contDiff_id
  have J : ContDiff ℝ 1 (fun x:Point×Point=>(fderiv ℝ U.amp x.1) x.2) := C.contDiff_fderiv_apply (m:=1) (by norm_num)
  have grad (v:Point) : ContDiff ℝ 1 (fun z:ℝ=>U.direction v (q,z)) := by
    change ContDiff ℝ 1 ((fun x:Point×Point=>(fderiv ℝ U.amp x.1) x.2) ∘ (fun z:ℝ=>(line z,v)))
    exact J.comp (L.prodMk contDiff_const)
  have k:=((((V.comp L).pow 2).add ((grad eX).pow 2)).add ((grad eY).pow 2)).add ((grad eZ).pow 2)
  have A:=U.ampC.comp L
  have S : ContDiff ℝ 1 (bracket U (1/2) H q) :=
    ((contDiff_const.sub (contDiff_id.pow 2)).mul k).add (contDiff_const.mul (A.pow 2))
  exact S.differentiable one_ne_zero 0

theorem disk_logarithm (U : CauchyData) {L R : ℝ} (lp : 0<L) (rp : 0<R) (a b : ℝ)
    (D : ∀q∈boundaryDisk a b R,DifferentiableAt ℝ (bracket U (1/2) (capHeight a b R q) q) 0) :
    Tendsto (fun ε=>finiteHamiltonian U L R (1/2) a b ε/logDepth ε) (𝓝[>] 0)
      (𝓝 (diskCoefficient U L R a b)) := by
  let S:=span a b R; let B:=boundaryDisk a b R; let h:=capHeight a b R
  let c:=fun q:Plane=>coefficient U (h q) q
  let f:=fun ε (q:Plane)=>logRatio U (h q) q ε
  have ms : MeasurableSet S := measurableSet_Icc
  have mb : MeasurableSet B := (open_boundary a b R).measurableSet
  obtain ⟨K,k0,bound⟩:=bracket_bound U (1/2) a b rp.le
  have base : Tendsto (fun ε=>∫q in S,f ε q) (𝓝[>] 0) (𝓝 (∫q in S,B.indicator c q)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>K*(1+|log R|))
    · filter_upwards [self_mem_nhdsWithin] with ε (ep:0<ε)
      exact ((cutoff_ray_cont U (1/2) a b R ep).div_const (logDepth ε)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,depth_grows.eventually_ge_atTop 1] with ε (ep:0<ε) ee
      filter_upwards [ae_restrict_mem ms] with q hq
      have N:=unitarity_ratio_bound U (height_nonnegative a b R q) (max_height rp.le a b q) ep ee k0 q (bound q hq)
      change ‖logRatio U (h q) q ε‖≤_; rw [Real.norm_of_nonneg N.1]; exact N.2
    · exact integrableOn_const (show IsCompact S from isCompact_Icc).measure_lt_top.ne
    · apply ae_of_all; intro q
      by_cases yes : q∈B
      · rw [indicator_of_mem yes]; exact ray_anomaly U yes q (D q yes)
      · have eq : h q=0 := le_antisymm (le_of_not_gt yes) (height_nonnegative a b R q)
        rw [indicator_of_notMem yes]
        apply tendsto_const_nhds.congr; intro ε
        change 0=logRatio U (h q) q ε
        rw [eq,ratio_empty]
  rw [setIntegral_indicator mb,inter_eq_right.mpr (boundary_inside rp a b)] at base
  apply (base.const_mul (normalization L R)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε (ep:0<ε)
  change normalization L R*(∫q in S,squareRay U (1/2) (h q) ε q/logDepth ε)=finiteHamiltonian U L R (1/2) a b ε/logDepth ε
  rw [unitarity_finite_plane U lp rp ep a b,integral_div]; ring

theorem coefficient_zero_iff (U : CauchyData) {L R : ℝ} (lp : 0<L) (rp : 0<R) (a b : ℝ) :
    diskCoefficient U L R a b=0 ↔ ∀q∈boundaryDisk a b R,U.amp (q,0)=0 ∧ U.vel (q,0)=0 ∧
      U.direction eX (q,0)=0 ∧ U.direction eY (q,0)=0 ∧ U.direction eZ (q,0)=0 := by
  let B:=boundaryDisk a b R
  let c:=fun q:Plane=>coefficient U (capHeight a b R q) q
  have C : Continuous c := bracket_cont U (1/2) (height_cont a b R) continuous_id continuous_const
  have I : IntegrableOn c B := (C.continuousOn.integrableOn_compact
    (show IsCompact (span a b R) from isCompact_Icc)).mono_set (boundary_inside rp a b)
  have P (q:Plane) : 0≤c q := positive_ray_bracket U (by norm_num : 0≤(1/2:ℝ)) q le_rfl (height_nonnegative a b R q)
  constructor
  · intro zero
    have N : (∫q in B,c q)=0 := (mul_eq_zero.mp zero).resolve_left (norm_pos lp rp).ne'
    have J:= (integral_eq_zero_iff_of_nonneg P I).mp N
    have K:=Measure.eqOn_open_of_ae_eq J (open_boundary a b R) C.continuousOn continuousOn_const
    intro q hq; exact (null_boundary_iff U hq q).mp (K hq)
  · intro H
    have J : (∫q in B,c q)=(∫_ in B,(0:ℝ)) := setIntegral_congr_fun (open_boundary a b R).measurableSet
      (fun q hq=>(null_boundary_iff U hq q).mpr (H q hq))
    change normalization L R*(∫q in B,c q)=0
    simp [J]

theorem positive_trace_diverges (U : CauchyData) (C : ContDiff ℝ 2 U.amp) (V : ContDiff ℝ 1 U.vel)
    {L R : ℝ} (lp : 0<L) (rp : 0<R) (a b : ℝ) (positive : 0<diskCoefficient U L R a b) :
    Tendsto (finiteHamiltonian U L R (1/2) a b) (𝓝[>] 0) atTop := by
  have J:=disk_logarithm U lp rp a b (fun q _=>bracket_regular U C V (capHeight a b R q) q)
  have Q:=J.pos_mul_atTop positive depth_grows
  apply Q.congr'; filter_upwards [depth_grows.eventually_gt_atTop 0] with ε e
  exact div_mul_cancel₀ _ e.ne'

#print axioms disk_logarithm
#print axioms coefficient_zero_iff
end AdS4CFT3.ScalarPacket.UnitarityEdge
