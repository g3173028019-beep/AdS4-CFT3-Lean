import AdS4CFT3.D4FluxActualQuadraticLinearHarmonics

/-! # Genuine degree-one scalar harmonic compression by a quadrupole

On the actual finite Haar layer of all degree-one scalar
harmonics, compression of multiplication by symmetric
tracefree Q_A is exactly A/5 on the real ambient coordinate
coefficient vector. This is an actual orthogonal projection
statement in the true angular Hilbert space, not a formal
matrix element identification. The matrix elements retain
the actual angular measure; their quotient by the genuine
coordinate norm gives the factor 1/5.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualQuadraticLinearProjection
open D4FluxActualQuadraticLinearOverlap (Vec Mat linear quad symmetric tracefree tracefree_coupling)
open D4FluxActualQuadraticLinearHarmonics (linPoly eval_lin lin_harmonic every_linear_harmonic)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxActualHaarCoordinateGram (area exact_gram)
open D4FluxActualHaarAmbientGradientEnergy (pairing_sum_right pairing_smul_right pairing_smul_left pairing_sub_right)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxRealSpherePolynomialDensity (coord evalPoly)
open D4FluxRealSphereAngularMeasure (HilbScalar embed)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxChiralRaritaTwoFormRank (Axis)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

def matrixAct (A:Mat) (v:Vec) (i:Axis):ℂ:=∑j:Axis,A i j*v j
def compressed (A:Mat) (v:Vec) (i:Axis):ℂ:=matrixAct A v i/5

theorem basis_linear (v:Vec) (i:Axis):pair (coord i) (linear v)=area/8*v i:=by
  unfold linear
  rw [pairing_sum_right]
  simp_rw [pairing_smul_right,exact_gram]
  rw [Finset.sum_eq_single i]
  · simp
    ring
  · intro j _ h;simp [Ne.symm h]
  · simp

theorem basis_insertion (A:Mat) (hs:symmetric A) (ht:tracefree A) (v:Vec) (i:Axis):
    pair (coord i) (quad A*linear v)=area/40*matrixAct A v i:=by
  unfold linear matrixAct
  rw [Finset.mul_sum]
  simp only [mul_smul_comm,pairing_sum_right,pairing_smul_right,tracefree_coupling A hs ht]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem basis_residual (A:Mat) (hs:symmetric A) (ht:tracefree A) (v:Vec) (i:Axis):
    pair (coord i) (quad A*linear v-linear (compressed A v))=0:=by
  rw [pairing_sub_right,basis_insertion A hs ht,basis_linear]
  unfold compressed
  ring

theorem pairing_sum_left {ι:Type*} [Fintype ι] (u:ι→C(Sphere,ℂ)) (w:C(Sphere,ℂ)):
    pair (∑i,u i) w=∑i,pair (u i) w:=by
  unfold pair
  rw [map_sum,sum_inner]

theorem linear_residual (A:Mat) (hs:symmetric A) (ht:tracefree A) (v u:Vec):
    pair (linear u) (quad A*linear v-linear (compressed A v))=0:=by
  rw [show linear u=∑i:Axis,u i • coord i from rfl,pairing_sum_left]
  simp only [pairing_smul_left,basis_residual A hs ht,mul_zero,Finset.sum_const_zero]

def linearHaar:Vec→ₗ[ℂ]HilbScalar where
  toFun v:=embed (linear v)
  map_add' u v:=by
    rw [←map_add]
    congr 1
    simp only [linear,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a v:=by
    rw [←map_smul]
    congr 1
    simp only [linear,Pi.smul_apply,Finset.smul_sum,smul_smul,RingHom.id_apply,smul_eq_mul]

def linearLayer:Submodule ℂ HilbScalar:=LinearMap.range linearHaar
instance linearLayerFinite:FiniteDimensional ℂ linearLayer:=by
  unfold linearLayer
  infer_instance
instance linearLayerComplete:CompleteSpace linearLayer:=FiniteDimensional.complete ℂ _

theorem physical_linear_layer (v:HilbScalar):
    v∈linearLayer↔∃f:P,scalarHarmonic 1 f∧embed (evalPoly f)=v:=by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨linPoly u,lin_harmonic u,by rw [eval_lin];rfl⟩
  · rintro ⟨f,H,E⟩
    obtain ⟨u,rfl⟩:=every_linear_harmonic f H
    exact ⟨u,by rw [←E,eval_lin];rfl⟩

theorem genuine_projection (A:Mat) (hs:symmetric A) (ht:tracefree A) (v:Vec):
    linearLayer.starProjection (embed (quad A*linear v))=
      embed (linear (compressed A v)):=by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨compressed A v,rfl⟩
  · intro w hw
    obtain ⟨u,rfl⟩:=hw
    rw [inner_eq_zero_symm,←map_sub]
    exact linear_residual A hs ht v u

end D4FluxActualQuadraticLinearProjection
#print axioms AdS4CFT3.D4FluxActualQuadraticLinearProjection.genuine_projection
