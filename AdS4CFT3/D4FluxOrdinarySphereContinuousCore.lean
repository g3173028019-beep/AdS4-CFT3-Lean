import AdS4CFT3.D4FluxRealSpherePolynomialDensity
import AdS4CFT3.D4FluxActualOrdinarySphereModes
import AdS4CFT3.D4FluxRaritaMonogenicPrimitive

/-! # Actual continuous ordinary spinor core and normal multiplication

The finite Fock coefficient space consists of continuous fields,
evaluated on the actual compact real sphere. Evaluation of each
spinor polynomial gives a continuous field with a dense range.
The normal Clifford acting pointwise is a genuine linear operator
on these continuous coordinate maps, squares to one, and intertwines
the polynomial slash operator. The two actual eigenbranch families
are thereby exchanged under normal multiplication; their linear
span is stable under this operation. -/
noncomputable section
namespace AdS4CFT3.D4FluxOrdinarySphereContinuousCore
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify complex_unit)
open D4FluxRealSpherePolynomialDensity (coord evalPoly eval_apply dense_eval)
open D4FluxRaritaPolynomialFieldJets (Spin G G_full evaluate)
open D4FluxRaritaWeylCliffordAlgebra (Axis D slash)
open D4FluxRaritaPolynomialGrades (mono)
open D4FluxAmbientSphereCliffordSplit (normal normal_apply normal_square)
open D4FluxEightCliffordChiralRealization (Ket phase roots flip)
open MvPolynomial

abbrev Fun:=Bool→Ket→C(Sphere,ℂ)
def evF:F→ₗ[ℂ] Fun where
  toFun f c b:=evalPoly (f c b)
  map_add' f g:=by funext c b;exact map_add _ _ _
  map_smul' r f:=by funext c b;exact map_smul evalPoly r (f c b)
theorem evF_apply (f:F) (n:Sphere) (c:Bool) (b:Ket):
    evF f c b n=evaluate (complexify n.1) f c b:=eval_apply _ _
theorem dense_evF:DenseRange evF:=by
  exact DenseRange.piMap (fun _ :Bool=>DenseRange.piMap (fun _ :Ket=>dense_eval))

def N:Fun→ₗ[ℂ] Fun where
  toFun f c b:=∑i:Axis,(roots (phase c i b)) • (coord i*f (!c) (flip i b))
  map_add' f g:=by
    funext c b
    simp only [Pi.add_apply,mul_add,smul_add,Finset.sum_add_distrib]
  map_smul' r f:=by
    funext c b
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl;intro i _
    ext n
    simp only [ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul]
    ring
theorem N_at (f:Fun) (n:Sphere):
    (fun c b=>N f c b n)=normal G (complexify n.1) (fun c b=>f c b n):=by
  funext c b
  simp only [N,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,ContinuousMap.mul_apply,normal_apply,Finset.sum_apply,
    Pi.smul_apply,D4FluxRaritaPolynomialFieldJets.G,D4FluxEightCliffordChiralRealization.G,coord,
    smul_eq_mul]
  apply Finset.sum_congr rfl;intro i _
  change roots (phase c i b)*(complexify n.1 i*(f (!c) (flip i b)) n)=
    complexify n.1 i*(roots (phase c i b)*(f (!c) (flip i b)) n)
  ring
theorem N_square (f:Fun):N (N f)=f:=by
  funext c b;ext n
  have E:=N_at (N f) n
  have A:=N_at f n
  have Z:=E.trans (congrArg (normal G (complexify n.1)) A)
  rw [normal_square G G_full _ (complex_unit n)] at Z
  exact congrFun (congrFun Z c) b
theorem N_eval (f:F):N (evF f)=evF (slash actual f):=by
  funext c b;ext n
  have H:=N_at (evF f) n
  simp only [evF_apply] at H ⊢
  have E:=D4FluxActualOrdinarySphereModes.slash_eval (complexify n.1) f
  exact congrFun (congrFun (H.trans E.symm) c) b

def generators:Set Fun:={w|∃(p:ℕ)(f:F),mono actual (p:ℂ) f∧
    (w=evF f ∨w=N (evF f))}
def core:Submodule ℂ Fun:=Submodule.span ℂ generators
theorem negative_mem (p:ℕ) (f:F) (h:mono actual (p:ℂ) f):evF f∈core:=
  Submodule.subset_span ⟨p,f,h,Or.inl rfl⟩
theorem positive_mem (p:ℕ) (f:F) (h:mono actual (p:ℂ) f):N (evF f)∈core:=
  Submodule.subset_span ⟨p,f,h,Or.inr rfl⟩
theorem N_closed {f:Fun} (h:f∈core):N f∈core:=by
  have E:core≤core.comap N:=by
    apply Submodule.span_le.mpr
    rintro w ⟨p,f,hf,rfl|rfl⟩
    · exact positive_mem p f hf
    · change N (N (evF f))∈core
      rw [N_square];exact negative_mem p f hf
  exact E h
theorem ev_powX (f:F) (r:ℕ) (h:evF f∈core):
    evF (D4FluxRaritaMonogenicPrimitive.powX actual r f)∈core:=by
  induction r with
  | zero=>exact h
  | succ r IH=>rw [D4FluxRaritaMonogenicPrimitive.powX,←N_eval];exact N_closed IH
end AdS4CFT3.D4FluxOrdinarySphereContinuousCore
#print axioms AdS4CFT3.D4FluxOrdinarySphereContinuousCore.dense_evF
#print axioms AdS4CFT3.D4FluxOrdinarySphereContinuousCore.N_closed
