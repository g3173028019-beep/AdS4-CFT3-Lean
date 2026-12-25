import AdS4CFT3.D4FluxActualRaritaHaarProjectionNorm

/-! # Exact physical norm split of the first scalar × Killing spinor

For the actual Cartesian scalar coordinate x_i and a
fixed output chiral Fock polarization η, the ordinary
two-term Fischer angular split with lower Γ_iη/8 has
physical same-output-chirality linear field coefficients
  v_j = Γ_j Γ_i η / 8,
  u_j = δ_ij η - v_j.
Here the first gamma reverses chirality and the normal
multiplication reverses it back, exactly the actual
ordinary positive spherical branch convention.

The actual gamma maps are unitary between the Fock
chiral arrays. Hence the lower normal partner has
one eighth of the total squared coefficient norm, upper
has seven eighths, and the two are orthogonal. The real
Haar coordinate Gram then supplies the exact same ratio
in actual spherical L². These are concrete ordinary
angular coupling norms, not claims about an interacting
SCFT OPE coefficient or all external kinetic factors.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCoordinateSpinHaarNorm
open D4FluxActualRaritaProjectionHermitian
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualRaritaHaarProjectionNorm (linearField linear_field_pair)
open D4FluxEightCliffordChiralRealization (S Ket gamma)
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

theorem p_unitary (c:Bool) (i:Axis) (u:S):
    spinPair ((gamma (!c)).p i u) ((gamma (!c)).p i u)=spinPair u u:=by
  rw [chiral_adjoint,(gamma (!c)).m_square]
theorem m_unitary (c:Bool) (i:Axis) (u:S):
    spinPair ((gamma (!c)).m i u) ((gamma (!c)).m i u)=spinPair u u:=by
  have E:=p_unitary c i ((gamma (!c)).m i u)
  rw [(gamma (!c)).p_square] at E
  exact E.symm

theorem spin_smul_right (r:ℂ) (u v:S):spinPair u (r • v)=r*spinPair u v:=by
  simp only [spinPair,Pi.smul_apply,inner_smul_right,Finset.mul_sum]

def whole (i:Axis) (η:S):Axis→S:=insert i η
def normalPart (c:Bool) (i:Axis) (η:S):Axis→S:=
  fun j=>(1/8:ℂ) • (gamma (!c)).m j ((gamma (!c)).p i η)
def monoPart (c:Bool) (i:Axis) (η:S):Axis→S:=whole i η-normalPart c i η

theorem normal_self (c:Bool) (i:Axis) (η:S):
    arrayPair (normalPart c i η) (normalPart c i η)=(1/8:ℂ)*spinPair η η:=by
  unfold arrayPair normalPart
  simp only [spin_smul_left,spin_smul_right,m_unitary,p_unitary]
  norm_num [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
  ring
theorem whole_self (i:Axis) (η:S):arrayPair (whole i η) (whole i η)=spinPair η η:=by
  rw [whole,insert_left]
  simp [whole,D4FluxActualRaritaProjectionHermitian.insert]
theorem mixed_left (c:Bool) (i:Axis) (η:S):
    arrayPair (whole i η) (normalPart c i η)=(1/8:ℂ)*spinPair η η:=by
  rw [whole,insert_left]
  unfold normalPart
  rw [(gamma (!c)).m_square,spin_smul_right]
theorem mixed_right (c:Bool) (i:Axis) (η:S):
    arrayPair (normalPart c i η) (whole i η)=(1/8:ℂ)*spinPair η η:=by
  rw [whole,insert_right]
  unfold normalPart
  rw [(gamma (!c)).m_square,spin_smul_left]
  norm_num

theorem two_parts_orthogonal (c:Bool) (i:Axis) (η:S):
    arrayPair (monoPart c i η) (normalPart c i η)=0:=by
  rw [monoPart,array_sub_left,mixed_left,normal_self,sub_self]
theorem mono_self (c:Bool) (i:Axis) (η:S):
    arrayPair (monoPart c i η) (monoPart c i η)=(7/8:ℂ)*spinPair η η:=by
  calc
    _=arrayPair (monoPart c i η) (whole i η)-arrayPair (monoPart c i η) (normalPart c i η):=
      array_sub_right _ _ _
    _=_:=by
      rw [two_parts_orthogonal,sub_zero,monoPart,array_sub_left,whole_self,mixed_right]
      ring

def physicalField (v:Axis→S) (s:Ket):C(Sphere,ℂ):=
  linearField (fun j=>v j s)
def physicalPair (v w:Axis→S):ℂ:=∑s:Ket,pair (physicalField v s) (physicalField w s)
theorem exact_physical_pair (v w:Axis→S):physicalPair v w=(area/8)*arrayPair v w:=by
  unfold physicalPair physicalField arrayPair spinPair
  simp only [linear_field_pair,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem actual_physical_norm_split (c:Bool) (i:Axis) (η:S):
    physicalPair (normalPart c i η) (normalPart c i η)=
      (1/8:ℂ)*physicalPair (whole i η) (whole i η)∧
    physicalPair (monoPart c i η) (monoPart c i η)=
      (7/8:ℂ)*physicalPair (whole i η) (whole i η)∧
    physicalPair (monoPart c i η) (normalPart c i η)=0:=by
  simp only [exact_physical_pair,whole_self,normal_self,mono_self,two_parts_orthogonal,mul_zero]
  constructor
  · ring
  · exact ⟨by ring,trivial⟩

end D4FluxActualCoordinateSpinHaarNorm
#print axioms AdS4CFT3.D4FluxActualCoordinateSpinHaarNorm.actual_physical_norm_split
