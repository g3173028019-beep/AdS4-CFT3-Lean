import AdS4CFT3.D4FluxAmbientNullFourFormWave

/-! # Nonzero genuine curl modes at every integer level and both helicities

Take ζ=e⁰+i e¹ and two real triple wedges U=e²e³e⁴ and
V=e⁵e⁶e⁷. The actual ambient Hodge star sends ζU to i ζV.
Hence the two forms ζ(U±iV) are nonzero ± eigenforms. Both
exterior multiplication by ζ and contraction with its bilinear
dual annihilate them. Multiplying by z₁^n therefore gives an
actual nonzero closed-coclosed ambient polynomial form for every
n≥0, whose radial contraction restricts to a genuine spherical
curl eigenfield of signed frequency ±(n+4). -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientExplicitNullHelicitySeeds
open D4FluxActualAmbientExteriorForms (A Cov zeroQ cov basis wA wA_apply cA)
open D4FluxActualAmbientHodgeStar (S exbasis cobasis complement hodgeA hodge_basis sign crossing fourForms hodge_four_closed hodge_four_square)
open D4FluxAmbientConstantFormModes (word)
open D4FluxAmbientMiddleFormHelicity (repr repr_basis)
open D4FluxAmbientNullFourFormWave (nullW nullC wave wave_nonzero wave_closed wave_helicity)
open D4FluxActualSphericalThreeFormCurl (field coneThree helicity frequency actual_curl field_nonzero angularCurl)
open D4FluxAmbientFormOscillator (Axis)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)

theorem word_sort (s:S):exbasis s=word s.sort:=by
  have H:exbasis s=ExteriorAlgebra.ιMulti_family ℂ s.card cobasis (Set.powersetCard.prodEquiv.symm s).2:=ExteriorAlgebra.basis_apply cobasis s
  rw [H]
  simp only [ExteriorAlgebra.ιMulti_family,ExteriorAlgebra.ιMulti_apply]
  let f:=Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.prodEquiv.symm s).2
  have E:List.ofFn f=s.sort:=by
    rw [List.ofFn_eq_map]
    exact Finset.listMap_orderEmbOfFin_finRange _ _
  unfold word
  rw [←E,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  change ExteriorAlgebra.ι ℂ (cobasis (f i))=cov (f i)
  rw [show cobasis (f i)=basis (f i) by simp [cobasis,basis,Pi.basisFun_apply]]
  rfl

def S0:S:={0,2,3,4}
def S1:S:={1,2,3,4}
def S2:S:={0,5,6,7}
def S3:S:={1,5,6,7}
def zetaVec:Cov:=basis 0+Complex.I • basis 1
def zeta:A:=cov 0+Complex.I • cov 1
def U:A:=word [2,3,4]
def V:A:=word [5,6,7]
def first:A:=zeta*U
def second:A:=zeta*V

theorem first_basis:first=exbasis S0+Complex.I • exbasis S1:=by
  rw [word_sort,word_sort,show S0.sort (· ≤ ·)=[0,2,3,4] by
    simpa [S0] using (show ([0,2,3,4]:List Axis).SortedLT by decide).sort_toFinset,show S1.sort (· ≤ ·)=[1,2,3,4] by
    simpa [S1] using (show ([1,2,3,4]:List Axis).SortedLT by decide).sort_toFinset]
  simp [first,zeta,U,word,add_mul,smul_mul_assoc]
theorem second_basis:second=exbasis S2+Complex.I • exbasis S3:=by
  rw [word_sort,word_sort,show S2.sort (· ≤ ·)=[0,5,6,7] by
    simpa [S2] using (show ([0,5,6,7]:List Axis).SortedLT by decide).sort_toFinset,show S3.sort (· ≤ ·)=[1,5,6,7] by
    simpa [S3] using (show ([1,5,6,7]:List Axis).SortedLT by decide).sort_toFinset]
  simp [second,zeta,V,word,add_mul,smul_mul_assoc]
theorem first_four:first∈fourForms:=by
  rw [first_basis]
  exact fourForms.add_mem (Submodule.subset_span ⟨S0,by decide,rfl⟩)
    (fourForms.smul_mem _ (Submodule.subset_span ⟨S1,by decide,rfl⟩))
theorem hodge_first:hodgeA first=Complex.I • second:=by
  rw [first_basis,second_basis,map_add,map_smul,hodge_basis,hodge_basis,sign,sign]
  rw [show complement S0=S3 by decide,show complement S1=S2 by decide,
    show crossing S0=3 by decide,show crossing S1=4 by decide]
  norm_num
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  abel

theorem zeta_ι:zeta=CliffordAlgebra.ι zeroQ zetaVec:=by
  rw [zetaVec,map_add,map_smul];rfl
theorem zeta_square:zeta*zeta=0:=by rw [zeta_ι,CliffordAlgebra.ι_sq_scalar];rw [show zeroQ zetaVec=0 from rfl,map_zero]
theorem W_product (a:A):nullW (zeta*a)=0:=by
  rw [nullW,wA_apply,wA_apply]
  have E:cov 0*(zeta*a)+Complex.I • (cov 1*(zeta*a))=zeta*(zeta*a):=by
    calc
      _=(cov 0+Complex.I • cov 1)*(zeta*a):=by rw [add_mul,smul_mul_assoc]
      _=_:=rfl
  rw [E,←mul_assoc,zeta_square,zero_mul]

def zetaDual:Module.Dual ℂ Cov:=LinearMap.proj 0+Complex.I • LinearMap.proj 1
theorem nullC_eq (a:A):nullC a=CliffordAlgebra.contractLeft (Q:=zeroQ) zetaDual a:=by
  rw [zetaDual,map_add,map_smul]
  rfl
theorem null_pair:zetaDual zetaVec=0:=by
  simp [zetaDual,zetaVec,basis,Complex.I_sq]
theorem other_pair (i:Axis) (h0:i≠0) (h1:i≠1):zetaDual (basis i)=0:=by
  simp [zetaDual,basis,h0,h1,Ne.symm h0,Ne.symm h1]
theorem contract_word (l:List Axis) (h:∀i∈l,i≠0∧i≠1):
    CliffordAlgebra.contractLeft (Q:=zeroQ) zetaDual (word l)=0:=by
  induction l with
  | nil=>simp [word,CliffordAlgebra.contractLeft_one]
  | cons i l IH=>
    have H:=h i (List.mem_cons_self)
    have Ht:∀j∈l,j≠0∧j≠1:=fun j hj=>h j (List.mem_cons_of_mem _ hj)
    change CliffordAlgebra.contractLeft (Q:=zeroQ) zetaDual
      (CliffordAlgebra.ι zeroQ (basis i)*word l)=0
    rw [CliffordAlgebra.contractLeft_ι_mul,other_pair i H.1 H.2,IH Ht,zero_smul,mul_zero,sub_zero]
theorem C_product (l:List Axis) (h:∀i∈l,i≠0∧i≠1):nullC (zeta*word l)=0:=by
  rw [nullC_eq,zeta_ι,CliffordAlgebra.contractLeft_ι_mul,null_pair,contract_word l h,zero_smul,mul_zero,sub_zero]

def seed (heavy:Bool):A:=first+helicity heavy • hodgeA first
theorem seed_four (heavy:Bool):seed heavy∈fourForms:=
  fourForms.add_mem first_four (fourForms.smul_mem _ (hodge_four_closed first_four))
theorem seed_star (heavy:Bool):hodgeA (seed heavy)=helicity heavy • seed heavy:=by
  rw [seed,map_add,map_smul,hodge_four_square first_four,smul_add,smul_smul,
    show helicity heavy*helicity heavy=1 by cases heavy <;>norm_num [helicity],one_smul,add_comm]
theorem seed_W (heavy:Bool):nullW (seed heavy)=0:=by
  have H:∀x y:A,∀r:ℂ,nullW (x+r • y)=nullW x+r • nullW y:=by
    intro x y r
    simp only [nullW,map_add,map_smul,smul_add]
    rw [smul_comm Complex.I r (wA 1 y)]
    abel
  rw [seed,hodge_first,smul_smul,H,first,second,W_product,W_product,smul_zero,add_zero]
theorem seed_C (heavy:Bool):nullC (seed heavy)=0:=by
  have H:∀x y:A,∀r:ℂ,nullC (x+r • y)=nullC x+r • nullC y:=by
    intro x y r;rw [nullC_eq,nullC_eq,nullC_eq,map_add,map_smul]
  rw [seed,hodge_first,smul_smul,H,first,second,U,V,C_product,C_product,smul_zero,add_zero]
  all_goals intro i hi; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi; rcases hi with rfl|rfl|rfl <;>decide
theorem seed_ne (heavy:Bool):seed heavy≠0:=by
  intro h
  have E:=congrArg (fun a:A=>repr a S0) h
  change repr (seed heavy) S0=repr 0 S0 at E
  rw [seed,hodge_first,first_basis,second_basis,smul_smul,smul_add] at E
  simp only [D4FluxAmbientMiddleFormHelicity.repr,map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,map_zero,Finsupp.zero_apply] at E
  change repr (exbasis S0) S0+Complex.I*repr (exbasis S1) S0+
    (helicity heavy*Complex.I*repr (exbasis S2) S0+
      (helicity heavy*Complex.I)*(Complex.I*repr (exbasis S3) S0))=0 at E
  rw [repr_basis,repr_basis,repr_basis,repr_basis,if_pos rfl,if_neg (by decide : S1≠S0),
    if_neg (by decide : S2≠S0),if_neg (by decide : S3≠S0)] at E
  simp at E

theorem genuine_all_levels (n:ℕ) (heavy:Bool):
    ∃T:D4FluxActualAmbientExteriorForms.Form,
      field (coneThree T)≠0 ∧ ∀x:Sphere,
        angularCurl (coneThree T) x=frequency n heavy • field (coneThree T) x:=by
  let T:=wave n (seed heavy)
  have H:=wave_closed n (seed heavy) (seed_four heavy) (seed_W heavy) (seed_C heavy)
  exact ⟨T,field_nonzero H (wave_nonzero n (seed_ne heavy)),
    fun x=>actual_curl H heavy (wave_helicity n _ heavy (seed_star heavy)) x⟩
end D4FluxAmbientExplicitNullHelicitySeeds
#print axioms AdS4CFT3.D4FluxAmbientExplicitNullHelicitySeeds.genuine_all_levels
