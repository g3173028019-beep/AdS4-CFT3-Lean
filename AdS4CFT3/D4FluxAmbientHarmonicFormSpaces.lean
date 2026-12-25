import AdS4CFT3.D4FluxAmbientTangentialHarmonicFormLift
import AdS4CFT3.D4FluxAmbientDualRadialOscillator

/-! # Genuine joint closed/coclosed kernels inside harmonic polynomial forms

For a harmonic homogeneous form, both d and δ preserve harmonicity
at the shifted degrees; dδ lands in the joint closed/coclosed
middle of the form complex. On such a joint kernel the radial
insertion and radial exterior multiplication are harmonic lifts
with explicit nonzero Cartan weights. These are exact operator
statements in the ambient polynomial calculus, preparing the
finite-dimensional form Fischer decomposition. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientHarmonicFormSpaces
open D4FluxAmbientFormOscillator D4FluxAmbientFormGradeShift
open D4FluxAmbientTangentialHarmonicFormLift
open D4FluxAmbientDualRadialOscillator
variable {V:Type*} [AddCommGroup V] [Module ℂ V] (A:Ops V)

def harmonic (n p:ℂ):Submodule ℂ V:=homogeneous A n p ⊓ LinearMap.ker (lap A)
theorem harmonic_mem (n p:ℂ) (T:V):T∈harmonic A n p↔
    (euler A T=n • T∧degree A T=p • T)∧lap A T=0:=by
  simp [harmonic,homogeneous_mem,LinearMap.mem_ker]
theorem closed_harmonic {n p:ℂ} {T:V} (h:T∈closedCoclosed A n p):T∈harmonic A n p:=
  (harmonic_mem A _ _ _).mpr ⟨((closed_mem A _ _ _).mp h).1.1,lap_of_closed A h⟩
theorem derivative_harmonic {n p:ℂ} {T:V} (h:T∈harmonic A n p):
    exterior A T∈harmonic A (n-1) (p+1):=by
  have H:=(harmonic_mem A _ _ _).mp h
  apply (harmonic_mem A _ _ _).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [euler_exterior,H.1.1,map_smul,sub_smul,one_smul]
  · rw [degree_exterior,H.1.2,map_smul,add_smul,one_smul]
  · rw [lap_exterior,H.2,map_zero]
theorem contraction_harmonic {n p:ℂ} {T:V} (h:T∈harmonic A n p):
    codiff A T∈harmonic A (n-1) (p-1):=by
  have H:=(harmonic_mem A _ _ _).mp h
  apply (harmonic_mem A _ _ _).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [euler_codiff,H.1.1,map_smul,sub_smul,one_smul]
  · rw [degree_codiff,H.1.2,map_smul,sub_smul,one_smul]
  · rw [lap_codiff,H.2,map_zero]
theorem dc_closed {n p:ℂ} {T:V} (h:T∈harmonic A n p):
    exterior A (codiff A T)∈closedCoclosed A (n-2) p:=by
  have H:=derivative_harmonic A (contraction_harmonic A h)
  have G:exterior A (codiff A T)∈harmonic A (n-2) p:=by
    convert H using 2 <;>ring
  apply (closed_mem A _ _ _).mpr
  refine ⟨⟨((harmonic_mem A _ _ _).mp G).1,d_squared A _⟩,?_⟩
  have Q:=d_c_lap A (codiff A T)
  rw [c_squared,map_zero,zero_add,lap_codiff,((harmonic_mem A _ _ _).mp h).2,map_zero] at Q
  exact Q
theorem derivative_joint_of_dc_zero {n p:ℂ} {T:V} (h:T∈harmonic A n p)
    (hc:exterior A (codiff A T)=0):
    exterior A T∈closedCoclosed A (n-1) (p+1):=by
  have H:=derivative_harmonic A h
  apply (closed_mem A _ _ _).mpr
  refine ⟨⟨((harmonic_mem A _ _ _).mp H).1,d_squared A _⟩,?_⟩
  have Q:=d_c_lap A T
  rw [hc,zero_add,((harmonic_mem A _ _ _).mp h).2] at Q
  exact Q
theorem contraction_joint_of_dc_zero {n p:ℂ} {T:V} (h:T∈harmonic A n p)
    (hc:exterior A (codiff A T)=0):
    codiff A T∈closedCoclosed A (n-1) (p-1):=by
  have H:=contraction_harmonic A h
  exact (closed_mem A _ _ _).mpr ⟨⟨((harmonic_mem A _ _ _).mp H).1,hc⟩,c_squared A _⟩

theorem joint_radial_harmonic {n p:ℂ} {T:V} (h:T∈closedCoclosed A n p):
    radial A T∈harmonic A (n+1) (p-1):=by
  have H:=(closed_mem A _ _ _).mp h
  apply (harmonic_mem A _ _ _).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [euler_radial,H.1.1.1,map_smul,add_smul,one_smul]
  · rw [degree_radial,H.1.1.2,map_smul,sub_smul,one_smul]
  · rw [lap_radial,lap_of_closed A h,H.2,map_zero,smul_zero,add_zero]
theorem joint_wedge_harmonic {n p:ℂ} {T:V} (h:T∈closedCoclosed A n p):
    wedgeRadial A T∈harmonic A (n+1) (p+1):=by
  have H:=(closed_mem A _ _ _).mp h
  apply (harmonic_mem A _ _ _).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [euler_wedge_radial,H.1.1.1,map_smul,add_smul,one_smul]
  · rw [degree_wedge_radial,H.1.1.2,map_smul,add_smul,one_smul]
  · rw [lap_wedge_radial,lap_of_closed A h,H.1.2,map_zero,smul_zero,add_zero]
theorem joint_d_radial {n p:ℂ} {T:V} (h:T∈closedCoclosed A n p):
    exterior A (radial A T)=(n+p) • T:=by
  have H:=(closed_mem A _ _ _).mp h
  have Q:=cartan A T
  rw [H.1.2,map_zero,add_zero,H.1.1.1,H.1.1.2,←add_smul] at Q
  exact Q
theorem joint_c_radial {n p:ℂ} {T:V} (h:T∈closedCoclosed A n p):
    codiff A (radial A T)=0:=by
  have Q:=c_radial A T
  rw [((closed_mem A _ _ _).mp h).2,map_zero,add_zero] at Q
  exact Q
theorem joint_d_wedge {n p:ℂ} {T:V} (h:T∈closedCoclosed A n p):
    exterior A (wedgeRadial A T)=0:=by
  have Q:=d_wedge_radial A T
  rw [((closed_mem A _ _ _).mp h).1.2,map_zero,add_zero] at Q
  exact Q
theorem joint_c_wedge {n p:ℂ} {T:V} (h:T∈closedCoclosed A n p):
    codiff A (wedgeRadial A T)=(n+8-p) • T:=by
  have H:=(closed_mem A _ _ _).mp h
  have Q:=dual_cartan A T
  rw [H.2,map_zero,add_zero,H.1.1.1,H.1.1.2,←add_smul,←sub_smul] at Q
  exact Q
end D4FluxAmbientHarmonicFormSpaces
#print axioms AdS4CFT3.D4FluxAmbientHarmonicFormSpaces.dc_closed
#print axioms AdS4CFT3.D4FluxAmbientHarmonicFormSpaces.joint_c_wedge
