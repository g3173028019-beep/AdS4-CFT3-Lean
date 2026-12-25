import AdS4CFT3.ThermalHairShearWarpedRicci

/-!
# Warped Einstein–scalar source in the compact TT moduli channel

For h_ij=2r²H T_ij, h_ab=h_ai=δφ=0. The tensor deformation is
trace-free and Codazzi on the unit hyperbolic surface. This file computes
its Levi-Civita connection variation directly in the product normal
frame. In particular changing from covariant to mixed matter components
cancels the apparent background pressure times h_ij; the radial scalar
has no independent TT anisotropic stress.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open AxialGeometry

structure TensorJet where
  T : V2
  dT : I→I→I→ℝ
  H : ℝ
  dH : V1

def metricTT (r : ℝ) (e : TensorJet) : C→C→ℝ
  | .inr i,.inr j=>2*r^2*e.H*e.T i j
  | _,_=>0

def partialTT (r : ℝ) (dr : V1) (e : TensorJet) : C→C→C→ℝ
  | .inl a,.inr i,.inr j=>(4*r*dr a*e.H+2*r^2*e.dH a)*e.T i j
  | .inr k,.inr i,.inr j=>2*r^2*e.H*e.dT k i j
  | _,_,_=>0

def gammaTT (r : ℝ) (dr : V1) (e : TensorJet) (p a b : C) :=
  inv r p/2*koszul (partialTT r dr e) p a b-
    inv r p*∑ l:C,metricTT r e p l*gamma r dr l a b

def raisedProfile (r : ℝ) (dr : V1) (e : TensorJet) (a : I) :=
  -signO a*(r^2*e.dH a+2*r*dr a*e.H)

def blocksTT (r : ℝ) (dr : V1) (e : TensorJet) : C→C→C→ℝ
  | .inl a,.inr i,.inr j=>raisedProfile r dr e a*e.T i j
  | .inr i,.inl a,.inr j=>e.dH a*e.T i j
  | .inr i,.inr j,.inl a=>e.dH a*e.T i j
  | .inr i,.inr j,.inr k=>e.H*(e.dT j k i+e.dT k j i-e.dT i j k)
  | _,_,_=>0

theorem actual_connection {r : ℝ} (hr : r≠0) (dr : V1) (e : TensorJet)
    (s : ∀ i j,e.T i j=e.T j i) (p a b : C) :
    gammaTT r dr e p a b=blocksTT r dr e p a b := by
  cases p with
  | inl p =>
    cases a <;> cases b <;> simp [gammaTT,inv,koszul,partialTT,metricTT,warp_gamma_eq dr hr,warpGamma,
      Fintype.sum_sum_type,blocksTT,raisedProfile] <;> ring
  | inr p =>
    cases a with
    | inl a =>
      cases b with
      | inl b=>simp [gammaTT,inv,koszul,partialTT,metricTT,warp_gamma_eq dr hr,warpGamma,Fintype.sum_sum_type,blocksTT]
      | inr j=>
        fin_cases j <;> simp [gammaTT,inv,koszul,partialTT,metricTT,warp_gamma_eq dr hr,warpGamma,
          Fintype.sum_sum_type,Fin.sum_univ_two,blocksTT,delta] <;>
          first | rw [s 0 p] | rw [s 1 p] | skip
        all_goals field_simp <;> ring
    | inr i =>
      cases b with
      | inl b=>
        fin_cases i <;> simp [gammaTT,inv,koszul,partialTT,metricTT,warp_gamma_eq dr hr,warpGamma,
          Fintype.sum_sum_type,Fin.sum_univ_two,blocksTT,delta] <;>
          first | rw [s 0 p] | rw [s 1 p] | skip
        all_goals field_simp <;> ring
      | inr j=>simp [gammaTT,inv,koszul,partialTT,metricTT,warp_gamma_eq dr hr,warpGamma,
          Fintype.sum_sum_type,blocksTT] <;> field_simp <;> ring

/-- Covariant stress varies by P δg_ij, but mixed-index stress does
not: raising the index varies by the inverse-metric counterterm. -/
theorem no_tensor_pressure {r : ℝ} (hr : r≠0) (pressure H T : ℝ) :
    (r^2)⁻¹*(pressure*(2*r^2*H*T))-
      (r^2)⁻¹*(2*r^2*H*T)*(r^2)⁻¹*(pressure*r^2)=0 := by
  field_simp; ring

theorem radial_scalar_inert (e : TensorJet) (p : V1) (a i : I) :
    2*p a*(0:ℝ)=0 ∧ metricTT 1 e (.inl a) (.inr i)=0 := by simp [metricTT]

end AdS4CFT3.Scalar.Thermal.TensorModuli
