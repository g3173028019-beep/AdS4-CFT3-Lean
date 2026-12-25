import AdS4CFT3.D4MixedFlavorCovariance
import AdS4CFT3.D4VacuumEnhancedVelocity

/-! # All occupied central stacks, without a chosen flavor axis

An explicit complex flavor shear sends an arbitrary nonzero stack vector to
the unit axis, including stacks with a zero first component. The inverse
works on arbitrary noncommuting finite-color fields. Consequently the
quadratic polarized three-bracket obstruction cuts out precisely the true
velocity cone on *every* occupied central stack. At an empty stack the
corresponding necessary and sufficient test is instead the raw cubic cone. -/
noncomputable section
namespace AdS4CFT3.D4MixedCentralFlavorCone
open Matrix
open D4MixedFlavorCovariance (F Flavor mix)
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumMatterVariation (Field tangent)
open D4VacuumFlatDirectionOrders (central)
open D4VacuumTangentCone (IsVelocity)
open D4VacuumEnhancedCommutators (axis)
open ABJM (ColorMatrix normalizedPotential)
def forward (a:V) (p:F):Flavor:=fun i j=>
  if i=0 then (if j=p then (a p)⁻¹ else 0) else
    (if j=Equiv.swap 0 p i then 1 else 0) - (if j=p then a (Equiv.swap 0 p i)/a p else 0)
def backward (a:V) (p:F):Flavor:=fun j k=>
  (if j=p then 0 else (if k=Equiv.swap 0 p j then 1 else 0))+
  (if k=0 then a j else 0)
theorem forward_pivot {n:ℕ} (a:V) (p:F) (Y:Field n) :
    mix (forward a p) Y 0=(a p)⁻¹ • Y p := by simp [mix,forward,ite_smul]
theorem forward_rest {n:ℕ} (a:V) (p:F) (Y:Field n) {i:F} (ne:i≠0) :
    mix (forward a p) Y i=Y (Equiv.swap 0 p i) - (a (Equiv.swap 0 p i)/a p) • Y p := by
  simp [mix,forward,ne,sub_smul,Finset.sum_sub_distrib,ite_smul]
theorem backward_pivot {n:ℕ} (a:V) (p:F) (Y:Field n) :
    mix (backward a p) Y p=a p • Y 0 := by simp [mix,backward,ite_smul]
theorem backward_rest {n:ℕ} (a:V) (p:F) (Y:Field n) {j:F} (ne:j≠p) :
    mix (backward a p) Y j=Y (Equiv.swap 0 p j)+a j • Y 0 := by
  simp [mix,backward,ne,add_smul,Finset.sum_add_distrib,ite_smul]
theorem inverse {n:ℕ} (a:V) {p:F} (ha:a p≠0) (Y:Field n) :
    mix (backward a p) (mix (forward a p) Y)=Y := by
  funext j;by_cases e:j=p
  · subst j;rw [backward_pivot,forward_pivot,smul_smul,mul_inv_cancel₀ ha,one_smul]
  · have nz:Equiv.swap 0 p j≠0:=by
      intro z;apply e;simpa using congrArg (Equiv.swap 0 p) z
    rw [backward_rest _ _ _ e,forward_pivot,forward_rest _ _ _ nz]
    simp only [Equiv.swap_apply_self,smul_smul,div_eq_mul_inv,sub_add_cancel]
theorem central_entry {n:ℕ} (a:V) (i:F):central (n:=n) a i=a i • (1:ColorMatrix n) := by
  ext p q;by_cases e:p=q
  · subst q;simp [central,D4VacuumColorBlocks.diagonalField]
  · simp [central,D4VacuumColorBlocks.diagonalField,Matrix.diagonal_apply_ne _ e,Matrix.one_apply_ne e]
theorem normalized {n:ℕ} (a:V) {p:F} (ha:a p≠0) :
    mix (forward a p) (central (n:=n) a)=axis n := by
  funext i;by_cases e:i=0
  · subst i;rw [forward_pivot,central_entry,smul_smul,inv_mul_cancel₀ ha,one_smul];simp [axis]
  · rw [forward_rest _ _ _ e,central_entry,central_entry,smul_smul,div_mul_cancel₀ _ ha,sub_self]
    simp [axis,e]
theorem occupied {n:ℕ} {a:V} (ha:a≠0) (Z:Field n) :
    IsVelocity (central a) Z ↔ tangent Z (central a)=0 := by
  constructor
  · exact D4VacuumTangentCone.at_flat (D4VacuumFlatDirectionOrders.central_vac a)
      (D4VacuumFlatDirectionOrders.central_flat a)
  · intro h
    obtain ⟨p,hp⟩:=D4CollectiveCSDiagonalVacua.nonzero_slot ha
    have t:tangent (mix (forward a p) Z) (axis n)=0:=by
      rw [← normalized a hp,D4MixedFlavorCovariance.tangent_map,h,D4MixedFlavorCovariance.indices_zero]
    have u: IsVelocity (mix (forward a p) (central a)) (mix (forward a p) Z):=by
      rw [normalized a hp,←D4VacuumEnhancedVelocity.quartic_iff_curve,D4VacuumFlatDirectionOrders.quartic_zero]
      exact t
    simpa only [inverse a hp] using D4MixedFlavorCovariance.preserves_curve (backward a p) u
theorem zero_central (n:ℕ) : central (n:=n) (0:V)=0 := by
  funext i;simp [central_entry]
theorem classification {n:ℕ} (a:V) (Z:Field n) :
    IsVelocity (central a) Z ↔ if a=0 then normalizedPotential Z=0 else tangent Z (central a)=0 := by
  by_cases h:a=0
  · subst a;rw [zero_central,if_pos rfl];exact D4VacuumTangentCone.at_origin Z
  · rw [if_neg h];exact occupied h Z

end AdS4CFT3.D4MixedCentralFlavorCone
#print axioms AdS4CFT3.D4MixedCentralFlavorCone.classification
#print axioms AdS4CFT3.D4MixedCentralFlavorCone.occupied
