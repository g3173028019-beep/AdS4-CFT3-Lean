import AdS4CFT3.HydroElectricRNRadialJetUniqueness

/-!
# Identifying analytically controlled EF approximants with explicit brane data

The low-order boundary polynomial previously obtained by local differentiation
is certified against the independent radial hierarchy. The comparison is a
uniform fifth-power error on the whole exterior and disk, not just equality
of a formal power series at the conformal boundary.
-/
noncomputable section
set_option maxHeartbeats 570000
set_option backward.isDefEq.respectTransparency false
open Polynomial Complex Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Radial.Hierarchy

def explicitG (F V : P) :=
  lift (c₁ V)+τ*(lift (c₂ F V)+τ*(lift (c₃ F V)+τ*lift (c₄ F V)))

theorem lift_radial_deriv (p q : P) : lift (p*q).derivative=(lift p*lift q).derivative := by
  unfold lift; rw [←Polynomial.map_mul,Polynomial.derivative_map]

theorem lift_half (p : P) : lift (Polynomial.C (1/2:ℂ)*p)=h*lift p := by simp [lift,h]

theorem four_wkb_equations (F V : P) :
    let f:=lift F; let A:=lift (c₁ V); let B:=lift (c₂ F V); let C:=lift (c₃ F V); let D:=lift (c₄ F V)
    2*A= -lift V ∧ 2*B=(f*A).derivative ∧ 2*C=(f*B).derivative+f*A^2 ∧ 2*D=(f*C).derivative+2*f*A*B := by
  dsimp only; refine ⟨?_,?_,?_,?_⟩
  · have h₁:lift (c₁ V)= -(h*lift V) := by
      unfold c₁; rw [show (-1/2:ℂ)= -(1/2) by ring,map_neg,neg_mul]; simp [lift,h]
    rw [h₁]; linear_combination (norm:=ring) -(lift V)*two_half
  · change 2*lift (Polynomial.C (1/2:ℂ)*(F*c₁ V).derivative)=_
    rw [lift_half,←mul_assoc,two_half,one_mul,lift_radial_deriv]
  · change 2*lift (Polynomial.C (1/2:ℂ)*((F*c₂ F V).derivative+F*(c₁ V)^2))=_
    rw [lift_half,←mul_assoc,two_half,one_mul]
    change Polynomial.map Polynomial.C (_+_)=_; rw [Polynomial.map_add]; change lift (F*c₂ F V).derivative+_= _
    rw [lift_radial_deriv]; simp [lift]
  · change 2*lift (Polynomial.C (1/2:ℂ)*((F*c₃ F V).derivative+2*F*c₁ V*c₂ F V))=_
    rw [lift_half,←mul_assoc,two_half,one_mul]
    change Polynomial.map Polynomial.C (_+_)=_; rw [Polynomial.map_add]; change lift (F*c₃ F V).derivative+_= _
    rw [lift_radial_deriv]; simp [lift]

theorem scaled_horner_derivative (F A B C D : Hierarchy.B) :
    (F*(A+τ*(B+τ*(C+τ*D)))).derivative=(F*A).derivative+
      τ*((F*B).derivative+τ*((F*C).derivative+τ*(F*D).derivative)) := by
  rw [show F*(A+τ*(B+τ*(C+τ*D)))=F*A+τ*(F*B+τ*(F*C+τ*(F*D))) by ring]
  simp only [map_add,τ,Polynomial.derivative_C_mul]

/-- No branch equation or spectral assumption is needed for this defect. -/
theorem explicit_defect_four (F V : P) : τ^4∣operator (lift F) (lift V) (explicitG F V) := by
  let f:=lift F; let A:=lift (c₁ V); let b:=lift (c₂ F V); let c:=lift (c₃ F V); let d:=lift (c₄ F V)
  obtain ⟨p,q,r,s⟩:=four_wkb_equations F V
  refine ⟨-(f*d).derivative-f*(2*A*c+b^2+τ*(2*A*d+2*b*c+τ*(2*b*d+c^2+τ*(2*c*d+τ*d^2)))),?_⟩
  change 2*(A+τ*(b+τ*(c+τ*d)))-f*(τ*(A+τ*(b+τ*(c+τ*d))))^2+lift V-τ*(f*(A+τ*(b+τ*(c+τ*d)))).derivative=_
  rw [scaled_horner_derivative]
  change 2*A= -lift V at p; change 2*b=(f*A).derivative at q; change 2*c=(f*b).derivative+f*A^2 at r
  change 2*d=(f*c).derivative+2*f*A*b at s
  linear_combination (norm:=ring) p+τ*q+τ^2*r+τ^3*s

theorem explicit_read (F V : P) (t : ℂ) (x : ℝ) : t*read (explicitG F V) t x=quotient F V t x := by
  simp [explicitG,quotient,pack,read,slice,τ,lift,val,Polynomial.map_map,evaluation_on_coefficients]

/-- The fifth hierarchy iterate and the explicit logarithmic current
agree through fourth order. The constant controls all radial positions. -/
theorem fifth_matches_explicit (F V : P) :
    ∃C≥0,∀t:ℂ,‖t‖≤1 → ∀x∈Icc (0:ℝ) 1,
      ‖t*read (pair (lift F) (lift V) 5).1 t x-quotient F V t x‖≤C*‖t‖^5 := by
  have hi:τ^5∣operator (lift F) (lift V) (pair (lift F) (lift V) 5).1 := ⟨_,exact_defect ..⟩
  obtain ⟨C,c,H⟩:=congruence_bound (jet_unique (dvd_sub ((pow_dvd_pow τ (by decide : 4≤5)).trans hi) (explicit_defect_four F V)))
  refine ⟨C,c,?_⟩; intro t ht x hx
  rw [←explicit_read,←mul_sub,norm_mul]; apply (mul_le_mul_of_nonneg_left (H t ht x hx) (norm_nonneg t)).trans_eq; ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Radial.Hierarchy
