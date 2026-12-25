import AdS4CFT3.D4FluxActualHaarHarmonicOrthogonality
import AdS4CFT3.D4FluxActualHaarExteriorAdjoint
import AdS4CFT3.D4FluxActualTangentThreeCurlConverse
import AdS4CFT3.D4FluxAmbientMixedHarmonicLift

/-! # True orthogonality of both curl helicities in a common scalar-degree layer

The actual grade-four Hodge operation is a signed permutation of
the oriented coframe basis and is unitary in the genuine Haar
angular form Hilbert space. Opposite ambient Hodge eigenspaces
are orthogonal. Radial contraction of true middle kernels has
Haar pairing exactly one half of their original pairing:
XR−r²/2 is the middle-grade harmonic degree-two-higher
correction, orthogonal to the original coefficient layer.
This transfers orthogonality to the two actual signed curl
eigenspaces of every spherical three-form harmonic layer. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarSignedThreeFormOrthogonality
open D4FluxAmbientFormOscillator (radial wedgeRadial degree)
open D4FluxActualAmbientExteriorForms (Form actual right_tmul)
open D4FluxActualAmbientHodgeStar (S exbasis hodge hodgeA complement comp_card complement_complement hodge_basis sign sign_pair)
open D4FluxActualAmbientFormEvaluation (coeff coeff_tmul)
open D4FluxActualHaarFormHilbertRestriction (Grade H coordinates restrict restrict_coordinate restrict_radius)
open D4FluxActualHaarHarmonicOrthogonality (layer different_degree)
open D4FluxActualHaarExteriorAdjoint (normal_adjoint)
open D4FluxActualClosedMiddleFormSplit (middle signed eps signed_mem)
open D4FluxActualTangentThreeCurlConverse (radial_tangent)
open D4FluxAmbientHarmonicFormSpaces (closed_harmonic harmonic_mem)
open D4FluxAmbientMixedHarmonicLift (mixed correction mixed_harmonic mixed_apply)
open D4FluxAmbientTangentialHarmonicFormLift (closed_mem tangent_mem)
open D4FluxAmbientDualRadialOscillator (radiusSquare)
open scoped TensorProduct InnerProductSpace

theorem hodge_repr (s:S) (a:D4FluxActualAmbientExteriorForms.A):
    exbasis.repr (hodgeA a) s=sign (complement s)*exbasis.repr a (complement s):=by
  have E:(exbasis.coord s).comp hodgeA=sign (complement s) • exbasis.coord (complement s):=by
    apply exbasis.ext
    intro t
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,hodge_basis,map_smul,Module.Basis.coord_apply,
      Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
    by_cases H:complement t=s
    · have T:t=complement s:=by rw [←H,complement_complement]
      subst t; simp [complement_complement]
    · have T:t≠complement s:=fun E=>H (by rw [E,complement_complement])
      simp [Ne.symm H,Ne.symm T]
  exact DFunLike.congr_fun E a
theorem hodge_coeff (s:S) (T:Form):
    coeff s (hodge T)=sign (complement s) • coeff (complement s) T:=by
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [hodge,right_tmul,coeff_tmul,hodge_repr,smul_smul]
  | add u v hu hv=>simp [map_add,hu,hv,smul_add]

def complementGrade:Grade 4≃Grade 4 where
  toFun s:=⟨complement s.1,by change (complement s.1).card=4;have E:=comp_card s.1;have H:s.1.card=4:=s.2;omega⟩
  invFun s:=⟨complement s.1,by change (complement s.1).card=4;have E:=comp_card s.1;have H:s.1.card=4:=s.2;omega⟩
  left_inv s:=Subtype.ext (complement_complement _)
  right_inv s:=Subtype.ext (complement_complement _)
theorem sign_unit (s:S):star (sign s)*sign s=1:=by
  unfold sign
  change (starRingEnd ℂ) ((-1:ℂ)^D4FluxActualAmbientHodgeStar.crossing s)*_=_
  rw [map_pow,show (starRingEnd ℂ) (-1:ℂ)=(-1:ℂ) by simp,←mul_pow]
  norm_num
theorem hodge_coordinate (T:Form) (s:Grade 4):
    coordinates 4 (restrict 4 (hodge T)) s=
      sign (complement s.1) • coordinates 4 (restrict 4 T) (complementGrade s):=by
  rw [restrict_coordinate,restrict_coordinate]
  change D4FluxRealSphereAngularMeasure.embed
      (D4FluxRealSpherePolynomialDensity.evalPoly (coeff s.1 (hodge T)))=
    sign (complement s.1) • D4FluxRealSphereAngularMeasure.embed
      (D4FluxRealSpherePolynomialDensity.evalPoly (coeff (complement s.1) T))
  rw [hodge_coeff,map_smul,map_smul]
theorem coordinate_pair (T U:Form) (s:Grade 4):
    inner ℂ (coordinates 4 (restrict 4 (hodge T)) s) (coordinates 4 (restrict 4 (hodge U)) s)=
      inner ℂ (coordinates 4 (restrict 4 T) (complementGrade s))
        (coordinates 4 (restrict 4 U) (complementGrade s)):=by
  rw [hodge_coordinate,hodge_coordinate,inner_smul_left,inner_smul_right]
  change star (sign (complement s.1))*(sign (complement s.1)*_)=_
  rw [←mul_assoc,sign_unit,one_mul]
theorem hodge_pair (T U:Form):
    inner ℂ (restrict 4 (hodge T)) (restrict 4 (hodge U))=
      inner ℂ (restrict 4 T) (restrict 4 U):=by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  change (∑s:Grade 4,inner ℂ (coordinates 4 (restrict 4 (hodge T)) s) (coordinates 4 (restrict 4 (hodge U)) s))=
    ∑s:Grade 4,inner ℂ (coordinates 4 (restrict 4 T) s) (coordinates 4 (restrict 4 U) s)
  simp only [coordinate_pair]
  exact Fintype.sum_equiv complementGrade _ _ (fun _=>rfl)
theorem opposite_middle {n:ℕ} {T U:Form} (hT:T∈signed n false) (hU:U∈signed n true):
    inner ℂ (restrict 4 T) (restrict 4 U)=0:=by
  have E:=hodge_pair T U
  rw [((signed_mem _ _ _).mp hT).2,((signed_mem _ _ _).mp hU).2,map_smul,map_smul,
    inner_smul_left,inner_smul_right] at E
  norm_num [eps] at E
  linear_combination E / (-2:ℂ)

theorem middle_mixed_half (n:ℕ):correction (n:ℂ) 4=(1/2:ℂ):=by
  have H:(n:ℂ)+4≠0:=by exact_mod_cast (show n+4≠0 by omega)
  unfold correction
  field_simp
theorem radial_pair {n:ℕ} {T U:Form} (hT:T∈middle n) (hU:U∈middle n):
    inner ℂ (restrict 3 (radial actual T)) (restrict 3 (radial actual U))=
      (1/2:ℂ)*inner ℂ (restrict 4 T) (restrict 4 U):=by
  have ht:=((tangent_mem actual _ _ _).mp (radial_tangent hT)).1.1.2
  have hu:=((closed_mem actual _ _ _).mp hU).1.1.2
  have A:=normal_adjoint 3 ht hu
  change inner ℂ (restrict 4 (wedgeRadial actual (radial actual T))) (restrict 4 U)=
    inner ℂ (restrict 3 (radial actual T)) (restrict 3 (radial actual U)) at A
  have hn:(n:ℂ)+4≠0:=by exact_mod_cast (show n+4≠0 by omega)
  have M:mixed actual (n:ℂ) 4 T∈D4FluxAmbientHarmonicFormSpaces.harmonic actual ((n+2:ℕ):ℂ) 4:=by
    push_cast
    exact mixed_harmonic actual hT hn
  have E:restrict 4 (wedgeRadial actual (radial actual T))=
      restrict 4 (mixed actual (n:ℂ) 4 T)+(1/2:ℂ) • restrict 4 T:=by
    rw [mixed_apply,middle_mixed_half,map_sub,map_smul,restrict_radius,sub_add_cancel]
  have K:inner ℂ (restrict 4 (mixed actual (n:ℂ) 4 T)) (restrict 4 U)=0:=
    different_degree (p:=4) (n:=n+2) (m:=n) (by omega) ⟨_,M,rfl⟩
      ⟨U,closed_harmonic actual hU,rfl⟩
  rw [E,inner_add_left,inner_smul_left,K,zero_add] at A
  have E2:(starRingEnd ℂ) (1/2:ℂ)=1/2:=by rw [map_div₀,map_one,map_ofNat]
  rw [E2] at A
  exact A.symm
theorem opposite_curl {n:ℕ} {T U:Form} (hT:T∈signed n false) (hU:U∈signed n true):
    inner ℂ (restrict 3 (radial actual T)) (restrict 3 (radial actual U))=0:=by
  rw [radial_pair ((signed_mem _ _ _).mp hT).1 ((signed_mem _ _ _).mp hU).1,
    opposite_middle hT hU,mul_zero]
end D4FluxActualHaarSignedThreeFormOrthogonality
#print axioms AdS4CFT3.D4FluxActualHaarSignedThreeFormOrthogonality.radial_pair
#print axioms AdS4CFT3.D4FluxActualHaarSignedThreeFormOrthogonality.opposite_curl
