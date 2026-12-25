import AdS4CFT3.MonogenicCauchy
/-! Exact multiplicity of the two polynomial spinor branches on the
ordinary S⁷. The ambient Dirac is constructively onto the opposite
Weyl shell; rank–nullity subtracts traces without double counting. -/
noncomputable section
namespace AdS4CFT3.MonogenicMultiplicity
open HopfClifford SevenSpinPolynomials SpinorFischerSplit LensSpinorSections MonogenicCauchy MvPolynomial
abbrev W:=SevenSpinPolynomials.Field
def shell (d:ℕ) (b:Bool):Submodule ℂ W where
  carrier:={F|Hom d F∧Chiral b F}
  zero_mem':=⟨fun _=>isHomogeneous_zero _ _ _,fun _ _=>rfl⟩
  add_mem':=by rintro F G ⟨h,c⟩ ⟨g,k⟩;exact ⟨fun s=>(h s).add (g s),fun s hs=>by simp [c s hs,k s hs]⟩
  smul_mem':=by rintro z F ⟨h,c⟩;exact ⟨hom_smul h z,chiral_smul c z⟩
abbrev Weyl (b:Bool):={s:State // bit s=b}

def data (d:ℕ) (b:Bool) (f:Weyl b→Deg d→ℂ) (e:Ex) (s:State):ℂ:=
  if he:e.degree=d then if hs:bit s=b then f ⟨s,hs⟩ ⟨e,he⟩ else 0 else 0
def tabulate (d:ℕ) (b:Bool) (f:Weyl b→Deg d→ℂ):shell d b:=
  ⟨build d (data d b f),build_hom _ _,fun s hs=>by
    change (∑e:Deg d,monomial e.val (data d b f e.val s))=0
    simp [data,hs]⟩

def coefficients (d:ℕ) (b:Bool):shell d b≃ₗ[ℂ](Weyl b→Deg d→ℂ) where
  toFun F:=fun s e=>coeffV F.val e.val s.val
  invFun:=tabulate d b
  left_inv:=by
    intro F;apply Subtype.ext;funext s;ext e
    by_cases he:e.degree=d
    · have h:=congrFun (build_coeff d (data d b (fun s e=>coeffV F.val e.val s.val)) e he) s
      by_cases hs:bit s=b
      · simpa [tabulate,data,he,hs,coeffV] using h
      · change (build d _ s).coeff e=(F.val s).coeff e
        rw [F.property.2 s hs];simpa [data,he,hs,coeffV] using h
    · exact ((build_hom d _ s).coeff_eq_zero he).trans ((F.property.1 s).coeff_eq_zero he).symm
  right_inv:=by
    intro f;funext s e
    change coeffV (build d (data d b f)) e.val s.val=_
    rw [build_coeff _ _ _ e.property];simp [data,e.property,s.property]
  map_add':=by intro x y;funext s e;change (x.val s.val+y.val s.val).coeff e.val=_;simp [coeffV]
  map_smul':=by intro z x;funext s e;change (z • x.val s.val).coeff e.val=_;simp [coeffV]

instance (d:ℕ) (b:Bool):Module.Finite ℂ (shell d b):=Module.Finite.equiv (coefficients d b).symm
theorem deg_card (d:ℕ):Fintype.card (Deg d)=(d+7).choose 7:=by
  let b:Sym Axis d≃Deg d:=Sym.equivNatSum _ _
  rw [←Fintype.card_congr b,Sym.card_sym_eq_choose,show Fintype.card Axis=8 by decide,show 8+d-1=d+7 by omega]
  simpa using (Nat.choose_symm (n:=d+7) (k:=d) (by omega)).symm
theorem shell_dimension (d:ℕ) (b:Bool):Module.finrank ℂ (shell d b)=8*(d+7).choose 7:=by
  rw [(coefficients d b).finrank_eq,Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card,deg_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [show Fintype.card (Weyl b)=8 by cases b <;> decide];norm_num

def D:W→ₗ[ℂ]W where
  toFun:=dirac
  map_add' F G:=by funext s;simp [dirac,cliff,diff,Finset.sum_apply,mul_add,Finset.sum_add_distrib]
  map_smul':=dirac_smul
def cut (d:ℕ) (b:Bool):shell d b→ₗ[ℂ]W:=D.comp (shell d b).subtype
def modes (d:ℕ) (b:Bool):Submodule ℂ (shell d b):=LinearMap.ker (cut d b)

theorem exact_range (d:ℕ) (b:Bool):LinearMap.range (cut (d+1) b)=shell d (!b):=by
  apply le_antisymm
  · rintro _ ⟨F,rfl⟩;exact ⟨hom_dirac F.property.1,chiral_dirac F.property.2⟩
  · intro G hg;let F:=solve d (fun _=>0) G
    have hf:Chiral b F:=by
      have e:=solve_chiral (!b) d (fun _=>0) G hg.2 (fun _ _ _=>rfl)
      simpa only [Bool.not_not] using e
    exact ⟨⟨F,build_hom _ _,hf⟩,right_inverse d _ G hg.1⟩

theorem bottom (b:Bool):LinearMap.range (cut 0 b)=⊥:=by
  apply le_antisymm _ bot_le;rintro _ ⟨F,rfl⟩;apply (Submodule.mem_bot ℂ).mpr
  funext s;change (∑ i:Axis,cliff i (diff i F.val) s)=0
  apply Finset.sum_eq_zero;intro i _
  have h (a:State):F.val a=C ((F.val a).coeff 0):=totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous Axis).mpr (F.property.1 a))
  change MvPolynomial.C _ * pderiv i (F.val (toggle i.1 s))=0
  rw [h (toggle i.1 s),pderiv_C,mul_zero]

theorem multiplicity (d:ℕ) (b:Bool):Module.finrank ℂ (modes d b)=8*(d+6).choose 6:=by
  change Module.finrank ℂ (LinearMap.ker (cut d b))=_
  have e:=(cut d b).finrank_range_add_finrank_ker
  cases d with
  | zero=>rw [bottom,finrank_bot,zero_add,shell_dimension] at e;simpa using e
  | succ d=>
    rw [exact_range,shell_dimension,shell_dimension] at e
    have add:(d+1+7).choose 7=(d+7).choose 6+(d+7).choose 7:=by
      rw [show d+1+7=(d+7)+1 by omega,Nat.choose_succ_succ]
    rw [add,Nat.mul_add] at e;rw [show d+1+6=d+7 by omega];omega

end AdS4CFT3.MonogenicMultiplicity
#print axioms AdS4CFT3.MonogenicMultiplicity.multiplicity

