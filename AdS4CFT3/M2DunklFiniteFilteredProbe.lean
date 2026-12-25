import AdS4CFT3.M2DunklFinitePrincipalProduct
/-! # Normalized principal readout on the physical probe filtration
The 1/m! normalization removes the multiplicity of the m ordered
cuts. Then leading measurement of a product is the product of leading
measurements, without commuting its factors. This applies to linear
combinations exhibiting cancellations, not just individual currents.
It is a filtered-symbol theorem, not yet a full-rank PBW isomorphism. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite
variable {A:Type*}[Ring A][Algebra ℂ A]

def cutFiltered (p T:A)(m:ℕ):Prop:=rightCuts p T (m+1)=0
def cutSymbol (p T:A)(m:ℕ):A:=(m.factorial:ℂ)⁻¹ • rightCuts p T m

theorem cut_filtered_product (p U V:A)(m n:ℕ)(u:cutFiltered p U m)(v:cutFiltered p V n):
    cutFiltered p (U*V) (m+n):=by
  change bracket (rightCuts p (U*V) (m+n)) p=0
  rw [top_product_rule p m n U V u v,bracket_smul_left,rcut_product]
  change _ • (_*rightCuts p V (n+1)+rightCuts p U (m+1)*_)=0
  rw [show rightCuts p V (n+1)=0 from v,show rightCuts p U (m+1)=0 from u,
    mul_zero,zero_mul,add_zero,smul_zero]

theorem product_cut_symbol (p U V:A)(m n:ℕ)(u:cutFiltered p U m)(v:cutFiltered p V n):
    cutSymbol p (U*V) (m+n)=cutSymbol p U m*cutSymbol p V n:=by
  rw [cutSymbol,top_product_rule p m n U V u v,smul_smul,cutSymbol,cutSymbol,
    smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  have e:=congrArg (fun z:ℕ=>(z:ℂ)) (Nat.choose_mul_factorial_mul_factorial (show m≤m+n by omega))
  rw [Nat.add_sub_cancel_left] at e;push_cast at e
  have hm:(m.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero m
  have hn:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have ht:((m+n).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (m+n)
  field_simp;linear_combination e

theorem linear_cut_symbol (p U V:A)(z:ℂ)(m:ℕ):
    cutSymbol p (U+z • V) m=cutSymbol p U m+z • cutSymbol p V m:=by
  simp only [cutSymbol,rcut_add,rcut_scale,smul_add];rw [smul_comm _ z]

theorem discarded_shorter (p T:A)(m:ℕ)(u:cutFiltered p T m):cutSymbol p T (m+1)=0:=by
  rw [cutSymbol,show rightCuts p T (m+1)=0 from u,smul_zero]

#print axioms product_cut_symbol
end AdS4CFT3.M2DunklFinite
