import AdS4CFT3.HydroElectricRNFiniteKMasterBasis
import AdS4CFT3.HydroElectricRNFiniteKCanonicalSpectrum
/-!
# Exact source-free mixed radial mode from one genuine positive master
For c=c₊ and signed m=n k, the eigenvector of the coupled
shear-Maxwell potential is (1,m/c). The original mixed
system, including actual derivative relations, is recovered
directly for all complex frequencies; no causal hypothesis
or independent negative-master excitation is introduced.
At a vanishing master source both mixed UV sources vanish.
The canonical response has nonzero shear component, and
has nonzero photon component whenever m≠0.
-/
noncomputable section
set_option maxHeartbeats 140000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def shearEigenRatio (a K m:ℝ):ℂ:=(m:ℂ)/(rootP a K:ℂ)
def shearEigenPhoton (a K m:ℝ) (Y:ℝ→ℂ):ℝ→ℂ:=
  fun u=>shearEigenRatio a K m*Y u

lemma shear_eigen_ratio_rows {a K m:ℝ} (ha:0≤a) (K0:0≤K) (M:m^2=4*a*K):
    (rootP a K:ℂ)-(c0 a:ℂ)=(m:ℂ)*shearEigenRatio a K m∧
    (rootP a K:ℂ)*shearEigenRatio a K m=(m:ℂ):=by
  have P:0<rootP a K:=lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha K0).2.1
  have p0:(rootP a K:ℂ)≠0:=ofReal_ne_zero.mpr P.ne'
  have E:rootEq a K (rootP a K):=(roots ha K0).1
  have E':(rootP a K:ℂ)^2-(c0 a:ℂ)*(rootP a K:ℂ)=(m:ℂ)^2:=by
    exact_mod_cast (by unfold rootEq at E;linarith : rootP a K^2-c0 a*rootP a K=m^2)
  unfold shearEigenRatio
  constructor
  · field_simp [p0]
    linear_combination E'
  · field_simp [p0]

theorem actual_positive_master_mixed_eigenmode {a K m:ℝ} (ha:0≤a) (K0:0≤K)
    (M:m^2=4*a*K) {s:ℂ} {Y D:ℝ→ℂ} (A:RegularEF a K (rootP a K) s Y D):
    MixedEF a K m s Y D (shearEigenPhoton a K m Y) (shearEigenPhoton a K m D):=by
  let t:=shearEigenRatio a K m
  obtain ⟨L,R⟩:=shear_eigen_ratio_rows ha K0 M
  refine ⟨A.fieldC,A.slopeC,A.fieldC.const_mul t,A.slopeC.const_mul t,?_⟩
  intro u U
  obtain ⟨Z,YD,DZ,E⟩:=A.equation u U
  refine ⟨Z,t*Z,YD,YD.const_mul t,DZ,DZ.const_mul t,?_,?_⟩
  · change (f a u:ℂ)*Z+((fp a u:ℂ)-2*s)*D u-(mixY a K u:ℂ)*Y u+
      ((m*u:ℝ):ℂ)*(t*Y u)=0
    unfold mixY V
    unfold V at E
    push_cast at E ⊢
    linear_combination (norm:=ring) E-(u:ℂ)*Y u*L
  · change (f a u:ℂ)*(t*Z)+((fp a u:ℂ)-2*s)*(t*D u)-(mixA a K u:ℂ)*(t*Y u)+
      ((m*u:ℝ):ℂ)*Y u=0
    unfold mixA V
    unfold V at E
    push_cast at E ⊢
    linear_combination (norm:=ring) t*E-(u:ℂ)*Y u*R

lemma shear_eigen_photon_canonical (a K m:ℝ) (s:ℂ) (Y D:ℝ→ℂ):
    canonical s (shearEigenPhoton a K m Y) (shearEigenPhoton a K m D)=
      shearEigenRatio a K m*canonical s Y D:=by
  unfold canonical shearEigenPhoton
  ring

theorem actual_positive_master_mixed_normalizable {a K m:ℝ} (ha:0≤a) (K0:0≤K)
    (M:m^2=4*a*K) {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF a K (rootP a K) s Y D) (H:Y 1=1) (U:Y 0=0) (C:canonical s Y D≠0):
    ∃P Q:ℝ→ℂ,MixedEF a K m s Y D P Q∧Y 1=1∧Y 0=0∧P 0=0∧
      canonical s Y D≠0∧(m≠0→canonical s P Q≠0):=by
  refine ⟨_,_,actual_positive_master_mixed_eigenmode ha K0 M A,H,U,?_,C,?_⟩
  · simp [shearEigenPhoton,U]
  · intro m0
    rw [shear_eigen_photon_canonical]
    apply mul_ne_zero _ C
    unfold shearEigenRatio
    have p:0<rootP a K:=lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha K0).2.1
    exact div_ne_zero (ofReal_ne_zero.mpr m0) (ofReal_ne_zero.mpr p.ne')

end AdS4CFT3.Planar.Hydro.FiniteKStability
