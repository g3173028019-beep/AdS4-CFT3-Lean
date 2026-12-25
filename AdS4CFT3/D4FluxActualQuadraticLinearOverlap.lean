import AdS4CFT3.D4FluxActualHaarFourthMomentTensor

/-! # Actual scalar quadrupole insertion in degree-one angular modes

An arbitrary complex ambient quadratic coefficient matrix A
gives the actual continuous scalar function Q_A = Σ A_jk x_j x_k.
The genuine Haar matrix between true degree-one coordinate modes
is computed by the exact fourth tensor, not by a guessed group
theory coupling:
  <x_i,Q_A x_l> = Area/80 (A_il + A_li + δ_il tr A).
For symmetric traceless A this is Area/40 A_il. This is an
internal angular overlap only, not yet a full supergravity
vertex or normalized interacting SCFT OPE coefficient.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualQuadraticLinearOverlap
open D4FluxActualHaarFourthEvenMoments (integralPoly_apply eval_X real_X)
open D4FluxActualHaarFourthMomentTensor (moment4 delta exact_fourth_tensor)
open D4FluxActualRealScalarSpinOverlap (real_pair)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxRealSpherePolynomialDensity (coord evalPoly)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxActualHaarAmbientGradientEnergy (pairing_sum_right pairing_smul_right)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

abbrev Mat:=Axis→Axis→ℂ
abbrev Vec:=Axis→ℂ
def trace (A:Mat):ℂ:=∑i:Axis,A i i
def quad (A:Mat):C(Sphere,ℂ):=
  ∑j:Axis,∑k:Axis,A j k • (coord j*coord k)
def linear (v:Vec):C(Sphere,ℂ):=∑i:Axis,v i • coord i

theorem basis_fourth (i j k l:Axis):
    pair (coord i) (coord j*coord k*coord l)=moment4 i j k l:=by
  rw [←eval_X i,←eval_X j,←eval_X k,←eval_X l,←map_mul,←map_mul,
    real_pair (X i) _ (real_X i)]
  unfold moment4
  rw [integralPoly_apply,map_one]
  apply congrArg (pair (1:C(Sphere,ℂ)))
  apply congrArg evalPoly
  ring

theorem basis_sum (A:Mat) (i l:Axis):
    pair (coord i) (quad A*coord l)=∑j:Axis,∑k:Axis,A j k*moment4 i j k l:=by
  unfold quad
  simp only [Finset.sum_mul,smul_mul_assoc,pairing_sum_right,pairing_smul_right,basis_fourth]

theorem delta_symm (i j:Axis):delta i j=delta j i:=by
  by_cases h:i=j
  · subst j;rfl
  · simp [delta,h,Ne.symm h]
theorem delta_contract (i:Axis) (f:Axis→ℂ):(∑j:Axis,delta i j*f j)=f i:=by
  rw [Finset.sum_eq_single i]
  · simp [delta]
  · intro j _ h;simp [delta,Ne.symm h]
  · simp
theorem delta_contract_right (i:Axis) (f:Axis→ℂ):(∑j:Axis,f j*delta j i)=f i:=by
  simpa only [mul_comm,delta_symm] using delta_contract i f

theorem first_contraction (A:Mat) (i l:Axis):
    (∑j:Axis,∑k:Axis,A j k*(delta i j*delta k l))=A i l:=by
  calc
    _=∑j:Axis,delta i j*(∑k:Axis,A j k*delta k l):=by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _=A i l:=by simp only [delta_contract_right,delta_contract]

theorem second_contraction (A:Mat) (i l:Axis):
    (∑j:Axis,∑k:Axis,A j k*(delta i k*delta j l))=A l i:=by
  calc
    _=∑j:Axis,delta l j*(∑k:Axis,delta i k*A j k):=by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [delta_symm l j]
      ring
    _=A l i:=by simp only [delta_contract]

theorem third_contraction (A:Mat) (i l:Axis):
    (∑j:Axis,∑k:Axis,A j k*(delta i l*delta j k))=delta i l*trace A:=by
  calc
    _=delta i l*(∑j:Axis,∑k:Axis,delta j k*A j k):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _=_:=by simp only [delta_contract,trace]

theorem exact_basis_coupling (A:Mat) (i l:Axis):
    pair (coord i) (quad A*coord l)=area/80*(A i l+A l i+delta i l*trace A):=by
  rw [basis_sum]
  simp_rw [exact_fourth_tensor]
  calc
    _=area/80*((∑j:Axis,∑k:Axis,A j k*(delta i j*delta k l))+
        (∑j:Axis,∑k:Axis,A j k*(delta i k*delta j l))+
        (∑j:Axis,∑k:Axis,A j k*(delta i l*delta j k))):=by
      rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _=_:=by rw [first_contraction,second_contraction,third_contraction]

def symmetric (A:Mat):Prop:=∀i j,A i j=A j i
def tracefree (A:Mat):Prop:=trace A=0

theorem tracefree_coupling (A:Mat) (hs:symmetric A) (ht:tracefree A) (i l:Axis):
    pair (coord i) (quad A*coord l)=area/40*A i l:=by
  rw [exact_basis_coupling,ht,hs l i]
  ring

end D4FluxActualQuadraticLinearOverlap
#print axioms AdS4CFT3.D4FluxActualQuadraticLinearOverlap.tracefree_coupling
