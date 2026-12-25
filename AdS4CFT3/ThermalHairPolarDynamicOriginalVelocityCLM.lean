import AdS4CFT3.ThermalHairPolarDynamicPhysicalModeLinearity
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Actual original exterior IVP uniqueness on the open radial interval

The original five-field velocity is a continuous linear
operator on each compact ordinary radial interval of
the actual compact background. This turns equality at
one physical exterior radius into equality throughout
the exterior without placing an artificial Lipschitz
bound at the singular horizon.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex
open scoped Topology

theorem physical_continuous_coefficients {R g l:ℝ} {d s Z p b M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l)):
    ContinuousOn d (Ioi R) ∧ ContinuousOn s (Ioi R) ∧ ContinuousOn Z (Ioi R) ∧
      ContinuousOn p (Ioi R) ∧ ContinuousOn b (Ioi R) ∧ ContinuousOn M (Ioi R):=by
  have D:ContinuousOn d (Ioi R):=(continuous_apply 0).comp_continuousOn H.continuous
  have F:ContinuousOn (fun r=>s r/r^2) (Ioi R):=(continuous_apply 1).comp_continuousOn H.continuous
  have L:ContinuousOn (fun r=>ellR r (d r) (s r) (Z r) l) (Ioi R):=
    (continuous_apply 2).comp_continuousOn H.continuous
  have P:ContinuousOn (fun r=>r^2*p r) (Ioi R):=(continuous_apply 3).comp_continuousOn H.continuous
  have Q:ContinuousOn (fun r=>r*b r) (Ioi R):=(continuous_apply 4).comp_continuousOn H.continuous
  have M0:ContinuousOn M (Ioi R):=(continuous_apply 6).comp_continuousOn H.continuous
  have S:ContinuousOn s (Ioi R):=by
    apply ((continuousOn_id.pow 2).mul F).congr
    intro r hr
    change s r=r^2*(s r/r^2)
    have rn:0<r:=H.radius.trans hr
    field_simp [rn.ne']
  have Z0:ContinuousOn Z (Ioi R):=by
    apply (((L.add (S.const_mul 2)).sub (D.const_mul l)).div continuousOn_id
      (fun r hr=>(H.radius.trans hr).ne')).congr
    intro r hr
    change Z r=(ellR r (d r) (s r) (Z r) l+2*s r-l*d r)/r
    unfold ellR
    field_simp [(H.radius.trans hr).ne'] <;> ring
  have p0:ContinuousOn p (Ioi R):=by
    apply (P.div (continuousOn_id.pow 2) (fun r hr=>pow_ne_zero _ (H.radius.trans hr).ne')).congr
    intro r hr;change p r=r^2*p r/r^2
    field_simp [(H.radius.trans hr).ne']
  have b0:ContinuousOn b (Ioi R):=by
    apply (Q.div continuousOn_id (fun r hr=>(H.radius.trans hr).ne')).congr
    intro r hr;change b r=r*b r/r
    field_simp [(H.radius.trans hr).ne']
  exact ⟨D,S,Z0,p0,b0,M0⟩

def physicalVelocityLinear (r d s Z p b M g l z:ℂ):Cell→ₗ[ℂ]Cell where
  toFun:=velocity r d s Z p b M g l z
  map_add' x y:=by
    have h : ∀u v:Cell,cellCombine 1 1 u v=u+v:=by intro u v;funext i;simp [cellCombine]
    simpa only [h] using physical_velocity_linear r d s Z p b M g l z 1 1 x y
  map_smul' a x:=by
    have h : ∀u v:Cell,cellCombine a 0 u v=a•u:=by intro u v;funext i;simp [cellCombine,Pi.smul_apply,smul_eq_mul]
    simpa only [RingHom.id_apply,h] using physical_velocity_linear r d s Z p b M g l z a 0 x x

def cellColumnCLM (i:Fin 5):Cell→L[ℂ](Cell→L[ℂ]Cell):=
  StrongDual.smulRightL ℂ Cell Cell (ContinuousLinearMap.proj i)

def physicalVelocityCLM (r d s Z p b M g l z:ℂ):Cell→L[ℂ]Cell:=
  ∑i:Fin 5,cellColumnCLM i (velocity r d s Z p b M g l z (Pi.single i 1))

theorem physicalVelocityCLM_apply (r d s Z p b M g l z:ℂ) (w:Cell):
    physicalVelocityCLM r d s Z p b M g l z w=velocity r d s Z p b M g l z w:=by
  let L:=physicalVelocityLinear r d s Z p b M g l z
  have E:(∑i:Fin 5,w i•Pi.single i (1:ℂ):Cell)=w:=by funext j;simp [Pi.single_apply]
  change (ContinuousLinearMap.apply ℂ Cell w)
    (∑i:Fin 5,cellColumnCLM i (L (Pi.single i 1)))=L w
  rw [map_sum]
  change (∑i:Fin 5,w i•L (Pi.single i 1))=L w
  simpa only [map_sum,map_smul] using congrArg L E

theorem physical_velocity_column_continuous {R g l:ℝ} {d s Z p b M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    {z:ℂ} (zn:z≠0) (w:Cell):
    ContinuousOn (fun r:ℝ=>velocity r (d r) (s r) (Z r) (p r) (b r) (M r) g l z w) (Ioi R):=by
  obtain ⟨D,S,Z0,P,B,M0⟩:=physical_continuous_coefficients H
  intro r hr
  apply ContinuousAt.continuousWithinAt
  have r0:ContinuousAt (fun t:ℝ=>(t:ℂ)) r:=Complex.continuous_ofReal.continuousAt
  have d0:ContinuousAt (fun t:ℝ=>(d t:ℂ)) r:=
    Complex.continuous_ofReal.continuousAt.comp (D.continuousAt (Ioi_mem_nhds hr))
  have s0:ContinuousAt (fun t:ℝ=>(s t:ℂ)) r:=
    Complex.continuous_ofReal.continuousAt.comp (S.continuousAt (Ioi_mem_nhds hr))
  have Z1:ContinuousAt (fun t:ℝ=>(Z t:ℂ)) r:=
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
  fin_cases i <;> dsimp [velocity,offSlope,pack] <;>
    fun_prop (disch:=first | assumption | positivity)

theorem physical_velocity_operator_continuous {R g l:ℝ} {d s Z p b M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l)) {z:ℂ} (zn:z≠0):
    ContinuousOn (fun r:ℝ=>physicalVelocityCLM r (d r) (s r) (Z r) (p r) (b r) (M r) g l z) (Ioi R):=by
  unfold physicalVelocityCLM
  apply continuousOn_finsetSum
  intro i _
  exact (cellColumnCLM i).continuous.comp_continuousOn (physical_velocity_column_continuous H zn (Pi.single i 1))

#print axioms physical_velocity_operator_continuous
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

