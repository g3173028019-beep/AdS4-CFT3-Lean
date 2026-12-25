import AdS4CFT3.D4FluxAmbientHarmonicFormSpaces

/-! # Mixed harmonic radial lift for the dδ image

For a closed/coclosed homogeneous form T of coefficient degree m
and grade p, the product (x∧)ι_x T is not generally harmonic.
Subtract the unique appropriate scalar radial-square correction
a r²T, a=(m+p)/(2(m+4)). The actual Laplacian vanishes and
dδ returns the same original T multiplied by the explicit
nonzero Cartan coefficient. This is the fourth summand in the
true polynomial form Fischer decomposition. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientMixedHarmonicLift
open D4FluxAmbientFormOscillator D4FluxAmbientFormGradeShift
open D4FluxAmbientTangentialHarmonicFormLift
open D4FluxAmbientDualRadialOscillator
open D4FluxAmbientHarmonicFormSpaces
variable {V:Type*} [AddCommGroup V] [Module ℂ V] (A:Ops V)

def correction (m p:ℂ):ℂ:=(m+p)/(2*(m+4))
def mixedScale (m p:ℂ):ℂ:=(m+p)*(m+10-p-2*correction m p)
def mixed (m p:ℂ):End V:=(wedgeRadial A).comp (radial A)-correction m p • radiusSquare A
theorem mixed_apply (m p:ℂ) (T:V):
    mixed A m p T=wedgeRadial A (radial A T)-correction m p • radiusSquare A T:=rfl

theorem mixed_number {m p:ℂ} {T:V} (h:T∈closedCoclosed A m p):
    degree A (mixed A m p T)=p • mixed A m p T:=by
  have H:=(closed_mem A _ _ _).mp h
  simp only [mixed_apply,map_sub,map_smul,degree_wedge_radial,degree_radial,H.1.1.2,degree_radiusSquare]
  module
theorem mixed_euler {m p:ℂ} {T:V} (h:T∈closedCoclosed A m p):
    euler A (mixed A m p T)=(m+2) • mixed A m p T:=by
  have H:=(closed_mem A _ _ _).mp h
  simp only [mixed_apply,map_sub,map_smul,euler_wedge_radial,euler_radial,H.1.1.1,euler_radiusSquare,map_add]
  module
theorem radius_lap_of_joint {m p:ℂ} {T:V} (h:T∈closedCoclosed A m p):
    lap A (radiusSquare A T)=(4*(m+4)) • T:=by
  have H:=(closed_mem A _ _ _).mp h
  rw [lap_radiusSquare,lap_of_closed A h,map_zero,zero_add,H.1.1.1,smul_smul,←add_smul]
  congr 1
  ring
theorem wedge_radial_lap_of_joint {m p:ℂ} {T:V} (h:T∈closedCoclosed A m p):
    lap A (wedgeRadial A (radial A T))=(2*(m+p)) • T:=by
  have H:=joint_radial_harmonic A h
  rw [lap_wedge_radial,((harmonic_mem A _ _ _).mp H).2,map_zero,zero_add,joint_d_radial A h,smul_smul]
theorem mixed_harmonic {m p:ℂ} {T:V} (h:T∈closedCoclosed A m p) (hm:m+4≠0):
    mixed A m p T∈harmonic A (m+2) p:=by
  apply (harmonic_mem A _ _ _).mpr
  refine ⟨⟨mixed_euler A h,mixed_number A h⟩,?_⟩
  rw [mixed_apply,map_sub,map_smul,wedge_radial_lap_of_joint A h,radius_lap_of_joint A h,smul_smul]
  have E:correction m p*(4*(m+4))=2*(m+p):=by unfold correction;field_simp;ring
  rw [E,sub_self]
theorem c_wedge_radial_joint {m p:ℂ} {T:V} (h:T∈closedCoclosed A m p):
    codiff A (wedgeRadial A (radial A T))=(m+10-p) • radial A T:=by
  have E:=joint_radial_harmonic A h
  have H:=(harmonic_mem A _ _ _).mp E
  have Q:=dual_cartan A (radial A T)
  rw [joint_c_radial A h,map_zero,add_zero,H.1.1,H.1.2,←add_smul,←sub_smul] at Q
  rw [show m+1+8-(p-1)=m+10-p by ring] at Q
  exact Q
theorem dc_wedge_radial_joint {m p:ℂ} {T:V} (h:T∈closedCoclosed A m p):
    exterior A (codiff A (wedgeRadial A (radial A T)))=((m+10-p)*(m+p)) • T:=by
  rw [c_wedge_radial_joint A h,map_smul,joint_d_radial A h,smul_smul]
theorem dc_radius_joint {m p:ℂ} {T:V} (h:T∈closedCoclosed A m p):
    exterior A (codiff A (radiusSquare A T))=(2*(m+p)) • T:=by
  rw [c_radiusSquare,((closed_mem A _ _ _).mp h).2,map_zero,zero_add,map_smul,
    joint_d_radial A h,smul_smul]
theorem dc_mixed {m p:ℂ} {T:V} (h:T∈closedCoclosed A m p):
    exterior A (codiff A (mixed A m p T))=mixedScale m p • T:=by
  rw [mixed_apply,map_sub,map_smul,map_sub,map_smul,dc_wedge_radial_joint A h,dc_radius_joint A h,
    smul_smul,←sub_smul]
  congr 1
  unfold mixedScale
  ring

theorem mixedScale_nonzero (m p:ℕ) (hp:1≤p) (hp':p≤7):
    mixedScale (m:ℂ) (p:ℂ)≠0:=by
  unfold mixedScale correction
  have mp:0 < (m:ℝ)+p:=by positivity
  have mn:(m:ℂ)+p≠0:=by exact_mod_cast (ne_of_gt mp)
  apply mul_ne_zero mn
  intro E
  have H:((m:ℂ)+10-p)*((m:ℂ)+4)-((m:ℂ)+p)=0:=by
    have hm:((m:ℂ)+4)≠0:=by exact_mod_cast (show m+4≠0 by omega)
    field_simp at E
    simpa using E
  have R:=congrArg Complex.re H
  simp at R
  have hpm:(1:ℝ)≤p:=by exact_mod_cast hp
  have hpmax:(p:ℝ)≤7:=by exact_mod_cast hp'
  have H0:0≤(m:ℝ):=Nat.cast_nonneg _
  have H1:0≤13-(p:ℝ):=by linarith
  nlinarith [sq_nonneg (m:ℝ),mul_nonneg H1 H0]
end D4FluxAmbientMixedHarmonicLift
#print axioms AdS4CFT3.D4FluxAmbientMixedHarmonicLift.mixed_harmonic
#print axioms AdS4CFT3.D4FluxAmbientMixedHarmonicLift.dc_mixed
#print axioms AdS4CFT3.D4FluxAmbientMixedHarmonicLift.mixedScale_nonzero
