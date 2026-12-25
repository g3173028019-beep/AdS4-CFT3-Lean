import AdS4CFT3.ThermalHairPolarIngoingProjection

/-!
# Explicit local coordinates for the transported Einstein hyperplane

This proves that the four regular chart amplitudes determine an actual
admissible five-vector at every interior point with nonzero Schur
determinant. Conversely applying the chart to any state in the Einstein
kernel recovers its true velocity. The small-hair EKG coupling, not a
putative master identity, is the only material input in the velocity map.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Hamilton

def regularB (r d s Z p V γ lam z : ℂ) (q : Quad) (X : ℂ) :=
  transverseSlope r d s Z p V γ lam z (staticState r s z (q 0) (q 1) (q 2) (q 3) X)-z*q 0/s

theorem exact_constraint_in_chart {r s Z : ℂ} (rn : r≠0) (sn : s≠0) (en : Z≠0)
    (d p V γ lam z h X : ℂ) (q : Quad) :
    contracted (covector r d s Z p V γ lam z) (unproject r s z h X q)=
      h*Z*r^2*shift r d s Z p γ lam z (q 0) (q 1) (q 2) X (regularB r d s Z p V γ lam z q X) := by
  dsimp [contracted,covector,unproject,staticState,regularB,transverseSlope,shift,xCoef,xDrive,row0,row1,row2,row3,row4]
  field_simp [rn,sn,en];ring

theorem kernel_recovers_coordinates {r s Z h : ℂ} (rn : r≠0) (sn : s≠0) (en : Z≠0) (hn : h≠0)
    (d p V γ lam z : ℂ) (det : determinant r d s Z p γ lam z≠0) (w : Vec)
    (zero : contracted (covector r d s Z p V γ lam z) w=0) :
    let q:=project r s z h w;let X:=pullMetric s h w
    X=solvedX r d s Z p V γ lam z (q 0) (q 1) (q 2) (q 3) ∧
    regularB r d s Z p V γ lam z q X=solvedB r d s Z p V γ lam z (q 0) (q 1) (q 2) (q 3) := by
  let q:=project r s z h w;let X:=pullMetric s h w;let b:=regularB r d s Z p V γ lam z q X
  have rebuilt:unproject r s z h X q=w:=chart_rebuild rn sn hn z w
  have E:=exact_constraint_in_chart rn sn en d p V γ lam z h X q
  rw [rebuilt,zero] at E
  have sh:shift r d s Z p γ lam z (q 0) (q 1) (q 2) X b=0:=
    (mul_eq_zero.mp E.symm).resolve_left (mul_ne_zero (mul_ne_zero hn en) (pow_ne_zero 2 rn))
  have ang:b+z*q 0/s=transverseSlope r d s Z p V γ lam z (staticState r s z (q 0) (q 1) (q 2) (q 3) X):=by
    dsimp [b,regularB];ring
  exact (chart_iff det ..).mp ((physical_chart_equations rn sn en ..).mp ⟨ang,sh⟩)

theorem lift_admissible {r s Z : ℂ} (rn : r≠0) (sn : s≠0) (en : Z≠0)
    (d p V γ lam z h : ℂ) (det : determinant r d s Z p γ lam z≠0) (q : Quad) :
    let X:=solvedX r d s Z p V γ lam z (q 0) (q 1) (q 2) (q 3)
    contracted (covector r d s Z p V γ lam z) (unproject r s z h X q)=0 := by
  let X:=solvedX r d s Z p V γ lam z (q 0) (q 1) (q 2) (q 3)
  let b:=solvedB r d s Z p V γ lam z (q 0) (q 1) (q 2) (q 3)
  have S:=(chart_iff det V (q 0) (q 1) (q 2) (q 3) X b).mpr ⟨rfl,rfl⟩
  obtain ⟨wave,constraint⟩:=(physical_chart_equations rn sn en ..).mpr S
  have B:regularB r d s Z p V γ lam z q X=b:=by unfold regularB;rw [←wave];ring
  change contracted _ (unproject _ _ _ _ X q)=0
  rw [exact_constraint_in_chart rn sn en,B,constraint,mul_zero]

theorem velocity_on_kernel {r s Z h : ℂ} (rn : r≠0) (sn : s≠0) (en : Z≠0) (hn : h≠0)
    (d p V U mix γ lam z : ℂ) (det : determinant r d s Z p γ lam z≠0) (w : Vec)
    (zero : contracted (covector r d s Z p V γ lam z) w=0) (coupling : s*mix=r^2*(p*Z-d*V)) :
    projectTangent r s (dSpeed r s Z p γ) z h w (vectorField r d s Z p V U γ lam z w)=
      chartDynamics r d s Z p V U mix γ lam z (project r s z h w) := by
  let q:=project r s z h w;let X:=pullMetric s h w;let b:=regularB r d s Z p V γ lam z q X
  obtain ⟨mx,mb⟩:=kernel_recovers_coordinates rn sn en hn d p V γ lam z det w zero
  have ang:b+z*q 0/s=transverseSlope r d s Z p V γ lam z (staticState r s z (q 0) (q 1) (q 2) (q 3) X):=by
    dsimp [b,regularB];ring
  have D:=projected_tangent rn sn en hn d p V U mix γ lam z q X b coupling ang mx mb
  change projectTangent _ _ _ _ _ (unproject _ _ _ _ X q) (vectorField _ _ _ _ _ _ _ _ _ _ (unproject _ _ _ _ X q))=_ at D
  rw [show unproject r s z h X q=w from chart_rebuild rn sn hn z w] at D
  exact D

#print axioms velocity_on_kernel
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
