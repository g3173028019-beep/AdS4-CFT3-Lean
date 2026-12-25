import AdS4CFT3.HydroElectricRNFiniteKIRDimensions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!
# Explicit extremal AdS₂ axial static powers and integral-dimension loci

The actual extremal throat equation has the two independent static
powers R^(δ−1) and R^(−δ), with the IR dimension from the charged
axial eigenpotential. Both physical first-order radial derivatives
are established, including the genuine canonical momentum. For
the exact finite-temperature integral-dimension tower we also
give the physical real-K locus in each of the two RN branches.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def staticP (p R:ℝ):ℝ:=R^p
def staticMomentum (p R:ℝ):ℝ:=6*p*R^(p+1)

lemma static_wave_derivatives {R:ℝ} (H:0<R) (p:ℝ):
    HasDerivAt (staticP p) (staticMomentum p R/F2 0 R) R ∧
      HasDerivAt (staticMomentum p) (6*p*(p+1)*staticP p R) R:=by
  constructor
  · apply (Real.hasDerivAt_rpow_const (p:=p) (x:=R) (Or.inl H.ne')).congr_deriv
    unfold staticMomentum F2
    rw [Real.rpow_sub H,Real.rpow_add H,Real.rpow_one]
    field_simp [H.ne'] <;>ring
  · apply ((Real.hasDerivAt_rpow_const (p:=p+1) (x:=R) (Or.inl H.ne')).const_mul (6*p)).congr_deriv
    unfold staticP
    rw [add_sub_cancel_right];ring

def pNormalP (K:ℝ):ℝ:= -dimP K
def pSourceP (K:ℝ):ℝ:=dimP K-1
def pNormalM (K:ℝ):ℝ:= -dimM K
def pSourceM (K:ℝ):ℝ:=dimM K-1

theorem static_indicial_roots {K:ℝ} (hK:0≤K):
    pNormalP K*(pNormalP K+1)=massP K ∧ pSourceP K*(pSourceP K+1)=massP K ∧
    pNormalM K*(pNormalM K+1)=massM K ∧ pSourceM K*(pSourceM K+1)=massM K ∧
    pNormalP K<pSourceP K ∧ pNormalM K<pSourceM K:=by
  obtain ⟨P,M,p,m⟩:=dimensions_real hK
  unfold pNormalP pSourceP pNormalM pSourceM
  refine ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith,by linarith,by linarith⟩

theorem static_power_solution {R:ℝ} (H:0<R) {p m:ℝ} (mass:p*(p+1)=m):
    HasDerivAt (staticP p) (staticMomentum p R/F2 0 R) R ∧
      HasDerivAt (staticMomentum p) (6*m*staticP p R) R:=by
  obtain ⟨d,e⟩:=static_wave_derivatives H p
  have h:6*p*(p+1)*staticP p R=6*m*staticP p R:=by rw [mul_assoc 6,mass]
  exact ⟨d,e.congr_deriv h⟩

theorem source_normal_distinct {K R:ℝ} (hK:0≤K) (H:(1:ℝ)<R):
    staticP (pNormalP K) R<staticP (pSourceP K) R ∧
      staticP (pNormalM K) R<staticP (pSourceM K) R:=by
  obtain ⟨_,_,_,_,a,b⟩:=static_indicial_roots hK
  exact ⟨Real.rpow_lt_rpow_of_exponent_lt H a,Real.rpow_lt_rpow_of_exponent_lt H b⟩

def integerMass (l:ℕ):ℝ:=(l:ℝ)*((l:ℝ)+1)
def radiusP (l:ℕ):ℝ:=1+Real.sqrt (2*integerMass l)
def radiusM (l:ℕ):ℝ:=Real.sqrt (2*integerMass l)-1
def integerKplus (l:ℕ):ℝ:=3*((radiusP l)^2-1)
def integerKminus (l:ℕ):ℝ:=3*((radiusM l)^2-1)

lemma radiusP_ge (l:ℕ):1≤radiusP l:=by unfold radiusP;linarith [Real.sqrt_nonneg (2*integerMass l)]
lemma radiusM_ge {l:ℕ} (L:1≤l):1≤radiusM l:=by
  have h:(1:ℝ)≤(l:ℝ):=by exact_mod_cast L
  have p:4≤2*integerMass l:=by unfold integerMass;nlinarith
  have q:2≤Real.sqrt (2*integerMass l):=by
    calc (2:ℝ)=Real.sqrt 4:=by norm_num
      _≤_:=Real.sqrt_le_sqrt p
  unfold radiusM;linarith

theorem integer_shear (l:ℕ):
    0 ≤ integerKplus l ∧ massP (integerKplus l)=integerMass l ∧
      dimP (integerKplus l)=(l:ℝ)+1:=by
  have rp:=radiusP_ge l
  have K0:0 ≤ integerKplus l:=by unfold integerKplus;nlinarith
  have e:t (integerKplus l)=radiusP l:=by
    unfold t integerKplus
    rw [show 1+3*(radiusP l^2-1)/3=radiusP l^2 by ring,Real.sqrt_sq (by linarith)]
  have rhs:massP (integerKplus l)=integerMass l:=by
    rw [(effective_masses K0).1,e]
    unfold radiusP
    rw [add_sub_cancel_left,Real.sq_sqrt (by unfold integerMass;positivity)]
    ring
  have q:= (dimensions_real K0).2.2.1
  rw [rhs] at q
  have z:1≤dimP (integerKplus l):=(dimensions_real K0).1
  have h:0≤(l:ℝ):=by positivity
  unfold integerMass at q
  have fact:(dimP (integerKplus l)-((l:ℝ)+1))*(dimP (integerKplus l)+(l:ℝ))=0:=by nlinarith
  exact ⟨K0,rhs,sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (by linarith))⟩

theorem integer_photon {l:ℕ} (L:1≤l):
    0 ≤ integerKminus l ∧ massM (integerKminus l)=integerMass l ∧
      dimM (integerKminus l)=(l:ℝ)+1:=by
  have rp:=radiusM_ge L
  have K0:0 ≤ integerKminus l:=by unfold integerKminus;nlinarith
  have e:t (integerKminus l)=radiusM l:=by
    unfold t integerKminus
    rw [show 1+3*(radiusM l^2-1)/3=radiusM l^2 by ring,Real.sqrt_sq (by linarith)]
  have rhs:massM (integerKminus l)=integerMass l:=by
    rw [(effective_masses K0).2,e]
    unfold radiusM
    rw [sub_add_cancel,Real.sq_sqrt (by unfold integerMass;positivity)]
    ring
  have q:= (dimensions_real K0).2.2.2
  rw [rhs] at q
  have z:2≤dimM (integerKminus l):=(dimensions_real K0).2.1
  have h:0≤(l:ℝ):=by positivity
  unfold integerMass at q
  have fact:(dimM (integerKminus l)-((l:ℝ)+1))*(dimM (integerKminus l)+(l:ℝ))=0:=by nlinarith
  exact ⟨K0,rhs,sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (by linarith))⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability
