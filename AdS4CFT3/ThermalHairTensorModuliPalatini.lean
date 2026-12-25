import AdS4CFT3.ThermalHairTensorModuliGeometry

/-!
# All warped Palatini projections of a genuine TT deformation

The weighted scalar pressure is removed only after differentiating the
metric. Both the 2r gradient term of the radial wave and the cancellation
of the angular curvature against the background come from the *same*
four-dimensional connection calculation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open AxialGeometry
variable {r : ℝ} {dr : V1} {e : TensorJet}

structure TransverseJet (e : TensorJet) : Prop where
  sym : ∀ i j,e.T i j=e.T j i
  symD : ∀ k i j,e.dT k i j=e.dT k j i
  traceless : e.T 0 0+e.T 1 1=0
  tracelessD : ∀ k,e.dT k 0 0+e.dT k 1 1=0
  solenoidal : ∀ i,e.dT 0 0 i+e.dT 1 1 i=0

/-- Trace δΓᵖ_mp=0 in both sectors; this is a tensorial identity and
hence its full covariant derivative in the second Palatini term is zero. -/
theorem palatini_trace (t : TransverseJet e) (m : C) :
    ∑ p:C,blocksTT r dr e p m p=0 := by
  cases m with
  | inl a =>
    simp [Fintype.sum_sum_type,Fin.sum_univ_two,blocksTT]
    linear_combination e.dH a*t.traceless
  | inr i =>
    simp [Fintype.sum_sum_type,Fin.sum_univ_two,blocksTT]
    linear_combination e.H*t.tracelessD i

def corrTT (r : ℝ) (dr : V1) (e : TensorJet) :=
  divergenceCorrection (gamma r dr) (gammaTT r dr e)

theorem warped_correction (hr : r≠0) (t : TransverseJet e) (a b : C) :
    corrTT r dr e a b=divergenceCorrection (warpGamma r dr) (blocksTT r dr e) a b := by
  have a:gammaTT r dr e=blocksTT r dr e:=
    funext fun u=>funext fun v=>funext (actual_connection hr dr e t.sym u v)
  have b:gamma r dr=warpGamma r dr:=
    funext fun u=>funext fun v=>funext (warp_gamma_eq dr hr u v)
  rw [corrTT,a,b]

theorem orbit_correction_zero (hr : r≠0) (t : TransverseJet e) (a b : I) :
    corrTT r dr e (.inl a) (.inl b)=0 := by
  rw [warped_correction hr t]
  simp [divergenceCorrection,Fintype.sum_sum_type,Fin.sum_univ_two,blocksTT,warpGamma,delta]
  linear_combination (norm:=field_simp [hr] <;> ring)
    -(dr a*e.dH b+dr b*e.dH a)/r*t.traceless

theorem mixed_correction_zero (hr : r≠0) (t : TransverseJet e) (a i : I) :
    corrTT r dr e (.inl a) (.inr i)=0 := by
  rw [warped_correction hr t]
  fin_cases i <;>
    simp [divergenceCorrection,Fintype.sum_sum_type,Fin.sum_univ_two,blocksTT,warpGamma,delta]
  · rw [t.symD 1 0 1]
    linear_combination (norm:=field_simp [hr] <;> ring) -(dr a/r)*e.H*t.tracelessD 0
  · rw [t.symD 0 1 0]
    linear_combination (norm:=field_simp [hr] <;> ring) -(dr a/r)*e.H*t.tracelessD 1

theorem angular_correction (hr : r≠0) (t : TransverseJet e) (i j : I) :
    corrTT r dr e (.inr i) (.inr j)=2*r*innerO dr e.dH*e.T i j := by
  rw [warped_correction hr t]
  fin_cases i <;> fin_cases j <;>
    simp [divergenceCorrection,Fintype.sum_sum_type,Fin.sum_univ_two,blocksTT,warpGamma,
      raisedProfile,delta,innerO] <;>
    first | rw [t.sym 1 0] | skip
  all_goals field_simp [hr] <;> ring

/-- The derivative of the two raised orbit coefficients of δΓ. The
second derivatives are covariant orbit Hessians at the chosen point. -/
def divProfile (r : ℝ) (dr : V1) (Ddr : V2) (e : TensorJet) (Dh : V2) :=
  ∑ a:I,-signO a*(r^2*Dh a a+4*r*dr a*e.dH a+
    2*(dr a^2+r*Ddr a a)*e.H)

def boxO (du : V2) := ∑ a:I,signO a*du a a

def backgroundAngular (K r : ℝ) (dr : V1) (Ddr : V2) :=
  K-r*boxO Ddr-innerO dr dr

def radialTensorLoad (r : ℝ) (dr : V1) (e : TensorJet) (Dh : V2) :=
  r^2*boxO Dh+2*r*innerO dr e.dH

/-- δR_ai includes the angular divergence of δΓ^j_ai, not a
postulated absence of scalar/vector mixing. -/
theorem mixed_ricci_zero (hr : r≠0) (t : TransverseJet e) (a i : I) :
    e.dH a*(∑ j:I,e.dT j j i)+corrTT r dr e (.inl a) (.inr i)=0 := by
  rw [mixed_correction_zero hr t,Fin.sum_univ_two,t.solenoidal];ring

/-- `intrinsic` is the intrinsic surface linearised Ricci at
δγ=2T. It is calculated in the actual horocyclic chart separately. -/
def fiberVariation (r : ℝ) (dr : V1) (Ddr : V2) (e : TensorJet) (Dh intr : V2) (i j : I) :=
  divProfile r dr Ddr e Dh*e.T i j + e.H*intr i j +
    corrTT r dr e (.inr i) (.inr j)

theorem warped_tensor_projection (hr : r≠0) (t : TransverseJet e)
    (K : ℝ) (Ddr Dh intr : V2) (i j : I) :
    fiberVariation r dr Ddr e Dh intr i j-2*backgroundAngular K r dr Ddr*e.H*e.T i j =
      -(radialTensorLoad r dr e Dh)*e.T i j+e.H*(intr i j-2*K*e.T i j) := by
  rw [fiberVariation,angular_correction hr t]
  simp [divProfile,boxO,backgroundAngular,radialTensorLoad,innerO,Fin.sum_univ_two]
  ring

theorem massless_projection (hr : r≠0) (t : TransverseJet e) (Ddr Dh intr : V2)
    (hyperbolic : ∀ i j,intr i j= -2*e.T i j) (i j : I) :
    fiberVariation r dr Ddr e Dh intr i j-
     2*backgroundAngular (-1) r dr Ddr*e.H*e.T i j =
      -(radialTensorLoad r dr e Dh)*e.T i j := by
  rw [warped_tensor_projection hr t,hyperbolic];ring

#print axioms warped_tensor_projection
end AdS4CFT3.Scalar.Thermal.TensorModuli
