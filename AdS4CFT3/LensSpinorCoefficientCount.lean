import AdS4CFT3.SpinorChargedPrimitive
/-! Dimension of each charged chiral polynomial Dirac shell as the
number of its explicitly permitted oscillator/monomial coefficients.
Rank–nullity is exact after lens projection. -/
noncomputable section
namespace AdS4CFT3.LensSpinorCoefficientCount
open ABJM MvPolynomial HopfClifford LensSpinorSections SevenSpinPolynomials SpinorFischerSplit
open SpinorWeightCoordinates SpinorChargedPrimitive MonogenicMultiplicity
abbrev Exp:=MixedIndex→₀ℕ
abbrev Deg (d:ℕ):={e:Exp // e.degree=d}
instance (d:ℕ):Fintype (Deg d):=Fintype.ofEquiv (Sym MixedIndex d) (Sym.equivNatSum _ _)
abbrev Index (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool):={x:Weyl b×Deg d // (k:ℤ)∣charge x.2.val-(t+weight x.1.val)}

def create (d:ℕ) (f:Exp→ℂ):MixedPolynomial:=∑e:Deg d,monomial e.val (f e.val)
theorem hom_create (d:ℕ) (f:Exp→ℂ):(create d f).IsHomogeneous d:=by
  apply IsHomogeneous.sum;intro i _;exact isHomogeneous_monomial _ i.property
theorem create_coeff (d:ℕ) (f:Exp→ℂ) (e:Exp) (h:e.degree=d):(create d f).coeff e=f e:=by
  classical
  rw [create,coeff_sum,Finset.sum_eq_single (⟨e,h⟩:Deg d)]
  · simp
  · intro j _ hj;rw [coeff_monomial,if_neg];intro eq;apply hj;apply Subtype.ext;simpa [eq_comm] using eq
  · simp

def entry {k:ℕ} {t:ℤ} {d:ℕ} {b:Bool} (f:Index k t d b→ℂ) (s:State) (e:Exp):ℂ:=
  if hs:bit s=b then if hd:e.degree=d then if hq:(k:ℤ)∣charge e-(t+weight s) then f ⟨(⟨s,hs⟩,⟨e,hd⟩),hq⟩ else 0 else 0 else 0
def recover {k:ℕ} {t:ℤ} {d:ℕ} {b:Bool} (f:Index k t d b→ℂ):W:=fun s=>dict (create d (entry f s))
theorem recovered {k:ℕ} [NeZero k] {t:ℤ} {d:ℕ} {b:Bool} (f:Index k t d b→ℂ):recover f∈allowedShell k t d b:=by
  refine ⟨⟨fun s=>dict_hom (hom_create d _),?_⟩,?_⟩
  · intro s hs;simp [recover,create,entry,hs]
  · apply (deck_iff _ _ _).mpr;intro s;rw [recover,dict.symm_apply_apply];apply (SpinorWeightCoordinates.support_iff _ _ _).mpr
    intro e ne;by_cases hd:e.degree=d
    · rw [create_coeff d _ e hd] at ne;by_contra hq;simp [entry,hq] at ne
    · exact False.elim (ne ((hom_create _ _).coeff_eq_zero hd))

def read {k:ℕ} {t:ℤ} {d:ℕ} {b:Bool} (F:allowedShell k t d b) (x:Index k t d b):ℂ:=
  (dict.symm (F.val x.val.1.val)).coeff x.val.2.val
def coefficientEquiv (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ) (b:Bool):allowedShell k t d b≃ₗ[ℂ](Index k t d b→ℂ) where
  toFun:=read
  invFun f:=⟨recover f,recovered f⟩
  left_inv:=by
    intro F;apply Subtype.ext;funext s;apply dict.symm.injective
    change dict.symm (dict (create d (entry (read F) s)))=dict.symm (F.val s);rw [dict.symm_apply_apply]
    ext e
    have basic:=(inv_hom (F.property.1.1 s))
    by_cases hd:e.degree=d
    · rw [create_coeff _ _ _ hd];by_cases hs:bit s=b
      · by_cases ra:(k:ℤ)∣charge e-(t+weight s)
        · simp [entry,hs,hd,ra,read]
        · have hq:=(SpinorWeightCoordinates.support_iff _ _ _).mp ((deck_iff _ _ _).mp F.property.2 s) e
          have z:(dict.symm (F.val s)).coeff e=0:=by by_contra ne;exact ra (hq ne)
          simp [entry,hs,hd,ra,z]
      · rw [F.property.1.2 s hs,map_zero];simp [entry,hs]
    · exact ((hom_create _ _).coeff_eq_zero hd).trans (basic.coeff_eq_zero hd).symm
  right_inv:=by
    intro f;funext x
    change (dict.symm (dict (create d (entry f x.val.1.val)))).coeff x.val.2.val=_
    rw [dict.symm_apply_apply,create_coeff _ _ _ x.val.2.property];simp [entry,x.val.1.property,x.val.2.property,x.property]
  map_add':=by intro x y;funext u;simp [read]
  map_smul':=by intro z x;funext u;simp [read]

instance (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ) (b:Bool):Module.Finite ℂ (allowedShell k t d b):=Module.Finite.equiv (coefficientEquiv k t d b).symm
theorem num_shell (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ) (b:Bool):Module.finrank ℂ (allowedShell k t d b)=Fintype.card (Index k t d b):=by
  rw [(coefficientEquiv k t d b).finrank_eq,Module.finrank_fintype_fun_eq_card]

theorem positive (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ) (b:Bool):
    Module.finrank ℂ (SpinorChargedPrimitive.modes k t (d+1) b)=Fintype.card (Index k t (d+1) b)-Fintype.card (Index k t d (!b)):=by
  have e:=(restricted k t (d+1) b).finrank_range_add_finrank_ker
  rw [dirac_onto,num_shell,num_shell] at e
  change Module.finrank ℂ (LinearMap.ker (restricted k t (d+1) b))=_;omega

theorem ground (k:ℕ) [NeZero k] (t:ℤ) (b:Bool):
    Module.finrank ℂ (SpinorChargedPrimitive.modes k t 0 b)=Fintype.card (Index k t 0 b):=by
  have hz:LinearMap.range (restricted k t 0 b)=⊥:=by
    apply le_antisymm _ bot_le;rintro _ ⟨F,rfl⟩
    have e:cut 0 b ⟨F.val,F.property.1⟩∈LinearMap.range (cut 0 b):=LinearMap.mem_range_self _ _
    rw [bottom] at e;exact e
  have e:=(restricted k t 0 b).finrank_range_add_finrank_ker;rw [hz,finrank_bot,zero_add,num_shell] at e;exact e

end AdS4CFT3.LensSpinorCoefficientCount
#print axioms AdS4CFT3.LensSpinorCoefficientCount.positive

