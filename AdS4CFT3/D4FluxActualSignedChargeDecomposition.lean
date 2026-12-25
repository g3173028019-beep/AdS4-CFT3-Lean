import AdS4CFT3.D4FluxActualFormCircleCharacter
import AdS4CFT3.D4FluxActualChargedFischerSplit

/-! # Exact simultaneous signed middle-kernel and Hopf eigenspaces

The Hodge star intertwines Hopf charge on the *actual* exterior
grade four. We restrict its comparison with the charge projector
to that grade, using genuine null basis expansion rather than
silently assuming a global commutator on unrelated grades.
All degree, grade, closed and coclosed constraints survive the
projection. Thus each signed physical polynomial curl layer
splits into its actual integer charges, and its finite cyclic
twisted or ordinary deck subspace consists of precisely the
charges with the corresponding residue modulo k. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSignedChargeDecomposition
open D4FluxAmbientFormOscillator (Axis End euler degree exterior codiff radial)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (S hodge)
open D4FluxAmbientTangentialHarmonicFormLift (closed_mem)
open D4FluxActualClosedMiddleFormSplit (middle signed signed_mem eps star_middle)
open D4FluxActualNullCoframeTransform (weight nullTensorBasis)
open D4FluxActualNullFormBasisCharge (tensorWeight polynomialWeight exteriorWeight null_basis_charge)
open D4FluxActualNullFormGradedShell (Index coeff_euler coeff_number null_degree_basis)
open D4FluxActualFormHopfGenerator (charge charge_mem charge_hodge)
open D4FluxActualFormChargeProjection (project project_basis project_coeff project_charge project_same project_other
  project_euler project_degree project_d project_c charged_support)
open D4FluxActualFormCircleCharacter (circle angle phase actual_deck_character circle_charged)
open D4FluxActualChargedHarmonicRank (charged charged_mem charged_finite)
open D4FluxActualFormHomogeneousShellRank (closed_finite)
open D4FluxActualClosedMiddleFormSplit (project_signed project_sum)
abbrev signedCharge (n:ℕ) (h:Bool) (q:ℤ):Submodule ℂ Form:=charged (signed n h) q
theorem grade_support {p:ℕ} {T:Form} (h:degree actual T=(p:ℂ) • T) {i:Index}
    (hn:nullTensorBasis.repr T i≠0):i.2.card=p:=by
  have E:=congrArg (fun x:Form=>nullTensorBasis.repr x i) h
  change nullTensorBasis.repr (degree actual T) i=nullTensorBasis.repr ((p:ℂ) • T) i at E
  rw [coeff_number,map_smul,Finsupp.smul_apply,smul_eq_mul] at E
  exact_mod_cast (mul_right_cancel₀ hn E)
theorem euler_support {n:ℕ} {T:Form} (h:euler actual T=(n:ℂ) • T) {i:Index}
    (hn:nullTensorBasis.repr T i≠0):i.1.degree=n:=by
  have E:=congrArg (fun x:Form=>nullTensorBasis.repr x i) h
  change nullTensorBasis.repr (euler actual T) i=nullTensorBasis.repr ((n:ℂ) • T) i at E
  rw [coeff_euler,map_smul,Finsupp.smul_apply,smul_eq_mul] at E
  exact_mod_cast (mul_right_cancel₀ hn E)
theorem basis_expansion (T:Form):∑i∈(nullTensorBasis.repr T).support,
    nullTensorBasis.repr T i • nullTensorBasis i=T:=
  nullTensorBasis.linearCombination_repr T
theorem project_hodge (q:ℤ) {T:Form} (h:degree actual T=(4:ℂ) • T):
    project q (hodge T)=hodge (project q T):=by
  rw [←basis_expansion T]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  have H:i.2.card=4:=grade_support h (Finsupp.mem_support_iff.mp hi)
  have R:=charge_hodge (null_basis_charge i.1 i.2) (by rw [null_degree_basis,H];norm_num)
  by_cases E:tensorWeight i.1 i.2=q
  · rw [project_basis,if_pos E,project_same (E ▸ R)]
  · rw [project_basis,if_neg E,map_zero,project_other R E]
theorem signed_project (n:ℕ) (h:Bool) (q:ℤ) {T:Form} (H:T∈signed n h):
    project q T∈signedCharge n h q:=by
  refine ⟨(signed_mem _ _ _).mpr ⟨?_,?_⟩,project_charge q T⟩
  have R:=(closed_mem actual _ _ _).mp ((signed_mem _ _ _).mp H).1
  · apply (closed_mem actual _ _ _).mpr
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · rw [←project_euler,R.1.1.1,map_smul]
    · rw [←project_degree,R.1.1.2,map_smul]
    · rw [←project_d,R.1.2,map_zero]
    · rw [←project_c,R.2,map_zero]
  · have hd:=((closed_mem actual _ _ _).mp ((signed_mem _ _ _).mp H).1).1.1.2
    rw [←project_hodge q hd,((signed_mem _ _ _).mp H).2,map_smul]
def grade_charge_split (n:ℕ) (q:ℤ):
    charged (middle n) q≃ₗ[ℂ] (signedCharge n false q×signedCharge n true q) where
  toFun T:=(
    ⟨D4FluxActualClosedMiddleFormSplit.project false T.1,⟨project_signed T.2.1 false,
      D4FluxActualFormHopfGenerator.charge_project T.2.1 T.2.2 false⟩⟩,
    ⟨D4FluxActualClosedMiddleFormSplit.project true T.1,⟨project_signed T.2.1 true,
      D4FluxActualFormHopfGenerator.charge_project T.2.1 T.2.2 true⟩⟩)
  invFun uv:=⟨uv.1.1+uv.2.1,⟨(middle n).add_mem ((signed_mem _ _ _).mp uv.1.2.1).1
      ((signed_mem _ _ _).mp uv.2.2.1).1,(charge q).add_mem uv.1.2.2 uv.2.2.2⟩⟩
  left_inv T:=Subtype.ext (project_sum T.1)
  right_inv uv:=by
    rcases uv with ⟨u,v⟩
    apply Prod.ext <;>apply Subtype.ext
    · change D4FluxActualClosedMiddleFormSplit.project false (u.1+v.1)=u.1
      rw [map_add,D4FluxActualClosedMiddleFormSplit.project_same u.2.1,
        show D4FluxActualClosedMiddleFormSplit.project false v.1=0 from
          D4FluxActualClosedMiddleFormSplit.project_other (n:=n) (heavy:=true) v.2.1,add_zero]
    · change D4FluxActualClosedMiddleFormSplit.project true (u.1+v.1)=v.1
      rw [map_add,D4FluxActualClosedMiddleFormSplit.project_same v.2.1,
        show D4FluxActualClosedMiddleFormSplit.project true u.1=0 from
          D4FluxActualClosedMiddleFormSplit.project_other (n:=n) (heavy:=false) u.2.1,zero_add]
  map_add' T U:=Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _))
  map_smul' r T:=Prod.ext (Subtype.ext (map_smul _ _ _)) (Subtype.ext (map_smul _ _ _))

theorem weight_abs (i:Axis):|weight i|=1:=by
  unfold weight
  split_ifs <;>norm_num
theorem polynomial_bound (e:Axis→₀ℕ):|polynomialWeight e|≤(e.degree:ℤ):=by
  unfold polynomialWeight
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have E:∑i∈e.support,|(e i:ℤ)*weight i|=(e.degree:ℤ):=by
    simp only [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),weight_abs,mul_one]
    rw [Finsupp.degree_apply]
    exact_mod_cast (rfl:∑i∈e.support,e i=∑i∈e.support,e i)
  rw [E]
theorem exterior_bound (s:S):|exteriorWeight s|≤(s.card:ℤ):=by
  unfold exteriorWeight
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp [weight_abs]
theorem tensor_bound (i:Index):|tensorWeight i.1 i.2|≤(i.1.degree:ℤ)+(i.2.card:ℤ):=
  (abs_add_le ..).trans (add_le_add (polynomial_bound _) (exterior_bound _))
theorem signed_weight_bound {n:ℕ} {h:Bool} {T:Form} (H:T∈signed n h) {i:Index}
    (hn:nullTensorBasis.repr T i≠0):|tensorWeight i.1 i.2|≤(n:ℤ)+4:=by
  have E:=(closed_mem actual _ _ _).mp ((signed_mem _ _ _).mp H).1
  have A:=euler_support E.1.1.1 hn
  have B:=grade_support (p:=4) E.1.1.2 hn
  have P:=tensor_bound i
  rw [A,B] at P
  exact_mod_cast P

def chargeWindow (n:ℕ):Finset ℤ:=Finset.Icc (-((n:ℤ)+4)) ((n:ℤ)+4)
def residues (n k:ℕ) (m:ℤ):Finset ℤ:=(chargeWindow n).filter (fun q=>(k:ℤ)∣q-m)
def deckLayer (n:ℕ) (h:Bool) (k:ℕ) (m:ℤ):Submodule ℂ Form:=
  signed n h⊓LinearMap.ker (circle (angle k)-phase m (angle k) • LinearMap.id)
theorem deck_mem (n:ℕ) (h:Bool) (k:ℕ) (m:ℤ) (T:Form):
    T∈deckLayer n h k m↔T∈signed n h∧circle (angle k) T=phase m (angle k) • T:=by
  simp [deckLayer,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]
theorem deck_project (n:ℕ) (h:Bool) (k:ℕ) (m:ℤ) {q:ℤ} (hQ:q∈residues n k m)
    {T:Form} (H:T∈signedCharge n h q) (hk:0 < k):T∈deckLayer n h k m:=by
  apply (deck_mem _ _ _ _ _).mpr
  refine ⟨H.1,?_⟩
  rw [circle_charged _ H.2,(D4FluxActualFormCircleCharacter.deck_phase_iff hk q m).mpr
    (Finset.mem_filter.mp hQ).2]
theorem deck_sum {n k:ℕ} (hk:0 < k) {h:Bool} {m:ℤ} {T:Form} (H:T∈deckLayer n h k m):
    ∑q∈residues n k m,project q T=T:=by
  apply nullTensorBasis.repr.injective
  ext i
  change nullTensorBasis.coord i (∑q∈residues n k m,project q T)=nullTensorBasis.coord i T
  rw [map_sum]
  change (∑q∈residues n k m,nullTensorBasis.repr (project q T) i)=nullTensorBasis.repr T i
  have E:(∑q∈residues n k m,nullTensorBasis.repr (project q T) i)=
      ∑q∈residues n k m,if tensorWeight i.1 i.2=q then nullTensorBasis.repr T i else 0:=by
    apply Finset.sum_congr rfl
    intro q _
    exact project_coeff q T i
  rw [E]
  by_cases hn:nullTensorBasis.repr T i=0
  · simp [hn]
  · have F: tensorWeight i.1 i.2∈residues n k m:=by
      apply Finset.mem_filter.mpr
      refine ⟨?_,?_⟩
      · exact Finset.mem_Icc.mpr (abs_le.mp (signed_weight_bound H.1 hn))
      · exact ((actual_deck_character hk m T).mp ((deck_mem _ _ _ _ _).mp H).2) i hn
    rw [Finset.sum_eq_single_of_mem _ F]
    · simp
    · intro a ha ne
      simp [Ne.symm ne]
end D4FluxActualSignedChargeDecomposition
#print axioms AdS4CFT3.D4FluxActualSignedChargeDecomposition.signed_project
#print axioms AdS4CFT3.D4FluxActualSignedChargeDecomposition.grade_charge_split
#print axioms AdS4CFT3.D4FluxActualSignedChargeDecomposition.deck_sum
