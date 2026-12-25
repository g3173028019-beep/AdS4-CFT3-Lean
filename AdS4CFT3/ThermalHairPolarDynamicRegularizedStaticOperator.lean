import AdS4CFT3.ThermalHairPolarDynamicRegularizedStaticFrequency
import AdS4CFT3.ThermalHairPolarDynamicOriginalVelocityCLM

/-!
# Holomorphic regularized coefficient operator on an ordinary physical slab

The preceding exact affine q=z² velocity is promoted to
a bounded complex linear operator on the true original
five-slot space, continuously in the ordinary radial
variable. As a function taking values in the Banach space
of continuous slab coefficient maps, the velocity is
holomorphic including z=0. This is precisely the local
analytic finite transfer input (not yet a normalized
Frobenius seed or actual asymptotic source extension).
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex UVScale
open scoped Topology

def regularVelocityLinear (r d s Z p b M γ l q:ℂ):Cell→ₗ[ℂ]Cell where
  toFun:=regularVelocity r d s Z p b M γ l q
  map_add' u v:=by funext i;fin_cases i <;> dsimp [regularVelocity,regularOffSlope,pack] <;> ring
  map_smul' a u:=by funext i;fin_cases i <;> dsimp [regularVelocity,regularOffSlope,pack] <;> ring

def regularVelocityCLM (r d s Z p b M γ l q:ℂ):Cell→L[ℂ]Cell:=
  ∑ i:Fin 5,cellColumnCLM i (regularVelocity r d s Z p b M γ l q (Pi.single i 1))

theorem regularVelocityCLM_apply (r d s Z p b M γ l q:ℂ) (u:Cell):
    regularVelocityCLM r d s Z p b M γ l q u=regularVelocity r d s Z p b M γ l q u:=by
  let L:=regularVelocityLinear r d s Z p b M γ l q
  have E:(∑i:Fin 5,u i•Pi.single i (1:ℂ):Cell)=u:=by funext j;simp [Pi.single_apply]
  change (ContinuousLinearMap.apply ℂ Cell u)
    (∑i:Fin 5,cellColumnCLM i (L (Pi.single i 1)))=L u
  rw [map_sum]
  change (∑i:Fin 5,u i•L (Pi.single i 1))=L u
  simpa only [map_sum,map_smul] using congrArg L E

theorem regular_velocity_column_continuous {R g l:ℝ} {d s Z p b M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (q:ℂ) (w:Cell):
    ContinuousOn (fun r:ℝ=>regularVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) g l q w) (Ioi R):=by
  obtain ⟨D,S,Z0,P,B,M0⟩:=physical_continuous_coefficients H
  intro r hr
  apply ContinuousAt.continuousWithinAt
  have r0:ContinuousAt (fun t:ℝ=>(t:ℂ)) r:=Complex.continuous_ofReal.continuousAt
  have d0:ContinuousAt (fun t:ℝ=>(d t:ℂ)) r:=
    Complex.continuous_ofReal.continuousAt.comp (D.continuousAt (Ioi_mem_nhds hr))
  have s0:ContinuousAt (fun t:ℝ=>(s t:ℂ)) r:=
    Complex.continuous_ofReal.continuousAt.comp (S.continuousAt (Ioi_mem_nhds hr))
  have z0:ContinuousAt (fun t:ℝ=>(Z t:ℂ)) r:=
    Complex.continuous_ofReal.continuousAt.comp (Z0.continuousAt (Ioi_mem_nhds hr))
  have p0:ContinuousAt (fun t:ℝ=>(p t:ℂ)) r:=
    Complex.continuous_ofReal.continuousAt.comp (P.continuousAt (Ioi_mem_nhds hr))
  have b0:ContinuousAt (fun t:ℝ=>(b t:ℂ)) r:=
    Complex.continuous_ofReal.continuousAt.comp (B.continuousAt (Ioi_mem_nhds hr))
  have m0:ContinuousAt (fun t:ℝ=>(M t:ℂ)) r:=
    Complex.continuous_ofReal.continuousAt.comp (M0.continuousAt (Ioi_mem_nhds hr))
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (H.radius.trans hr).ne'
  have sn:(s r:ℂ)≠0:=by
    apply Complex.ofReal_ne_zero.mpr
    have f:=H.speed r hr
    change 0<s r/r^2 at f
    exact ((div_pos_iff_of_pos_right (sq_pos_of_pos (H.radius.trans hr))).mp f).ne'
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> dsimp [regularVelocity,regularOffSlope,pack] <;>
    fun_prop (disch:=first | assumption | positivity)

theorem regular_velocity_operator_continuous {R g l:ℝ} {d s Z p b M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l)) (q:ℂ):
    ContinuousOn (fun r:ℝ=>regularVelocityCLM r (d r) (s r) (Z r) (p r) (b r) (M r) g l q) (Ioi R):=by
  unfold regularVelocityCLM
  apply continuousOn_finsetSum
  intro i _
  exact (cellColumnCLM i).continuous.comp_continuousOn (regular_velocity_column_continuous H q (Pi.single i 1))

theorem regular_velocity_CLM_affine (r d s Z p b M γ l q:ℂ):
    regularVelocityCLM r d s Z p b M γ l q =
      regularVelocityCLM r d s Z p b M γ l 0 +
      q•(regularVelocityCLM r d s Z p b M γ l 1-regularVelocityCLM r d s Z p b M γ l 0):=by
  ext u i
  change regularVelocityCLM r d s Z p b M γ l q u i =
    (regularVelocityCLM r d s Z p b M γ l 0 u +
      q•(regularVelocityCLM r d s Z p b M γ l 1 u-regularVelocityCLM r d s Z p b M γ l 0 u)) i
  simp only [regularVelocityCLM_apply]
  rw [regular_velocity_affine r d s Z p b M γ l q u,regular_velocity_affine r d s Z p b M γ l 1 u]
  simp only [zero_smul,one_smul,add_zero,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

def ordinarySlabCoefficient {R g l a b:ℝ} {d s Z p b₀ M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b₀ M g l)) (ra:R<a) (q:ℂ):
    C(Icc a b,Cell→L[ℂ]Cell):=
  ⟨fun r=>regularVelocityCLM r (d r) (s r) (Z r) (p r) (b₀ r) (M r) g l q,
    (regular_velocity_operator_continuous H q).comp_continuous (continuous_subtype_val)
      (fun r=>ra.trans_le r.2.1)⟩

theorem ordinary_slab_coefficient_entire {R g l a b:ℝ} {d s Z p b₀ M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b₀ M g l)) (ra:R<a):
    AnalyticOnNhd ℂ (fun z:ℂ=>ordinarySlabCoefficient (b:=b) H ra (z^2)) univ:=by
  have E:(fun z:ℂ=>ordinarySlabCoefficient (b:=b) H ra (z^2))=
    (fun z:ℂ=>ordinarySlabCoefficient (b:=b) H ra 0+
      z^2•(ordinarySlabCoefficient (b:=b) H ra 1-ordinarySlabCoefficient (b:=b) H ra 0)):=by
    funext z
    apply ContinuousMap.ext
    intro r
    exact regular_velocity_CLM_affine _ _ _ _ _ _ _ _ _ _
  rw [E]
  intro z _
  have q:AnalyticAt ℂ (fun z:ℂ=>z^2) z:=analyticAt_id.pow 2
  have h:AnalyticAt ℂ (fun _ :ℂ=>ordinarySlabCoefficient (b:=b) H ra 1-
      ordinarySlabCoefficient (b:=b) H ra 0) z:=analyticAt_const
  exact analyticAt_const.add (q.smul h)

#print axioms ordinary_slab_coefficient_entire
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
