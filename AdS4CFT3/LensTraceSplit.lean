import AdS4CFT3.LensUnitary

/-! The central U(1) and its complementary traceless classical geometric
sector, identified as actual (not formal dimension labels) matrix and
tangent-field Lie algebras. -/
noncomputable section
namespace AdS4CFT3.LensTraceSplit
open HopfClifford SphereSpinConnection LensUnitary HopfFlavor InternalKillingBracket Orthosymplectic Matrix
open scoped ComplexConjugate

def toC (x : Vec) (i : Slot) : ℂ := ⟨x (i,false),x (i,true)⟩
theorem toC_injective : Function.Injective toC := by
  intro x y h;funext ⟨i,b⟩;cases b
  · exact congrArg Complex.re (congrFun h i)
  · exact congrArg Complex.im (congrFun h i)

theorem toC_add (x y : Vec) : toC (x+y)=toC x+toC y := rfl
theorem toC_sub (x y : Vec) : toC (x-y)=toC x-toC y := rfl
theorem toC_smul (t : ℝ) (x : Vec) : toC (t • x)=(t:ℂ) • toC x := by
  funext i;apply Complex.ext <;> simp [toC,Pi.smul_apply,Complex.mul_re,Complex.mul_im]
theorem toC_hopf (x : Vec) : toC (hopf x)=Complex.I • toC x := by
  funext i;apply Complex.ext <;> simp [toC,hopf,Pi.smul_apply,Complex.mul_re,Complex.mul_im]
theorem toC_realify (Z : CMat) (x : Vec) : toC (realify Z x)=Z *ᵥ toC x := by
  funext i;apply Complex.ext <;> simp [toC,realify,Matrix.mulVec,dotProduct,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im]
  apply Finset.sum_congr rfl;intro j _;ring

def embed : CMat→ₗ[ℝ]Map where
  toFun := realify
  map_add' Z T := by
    apply LinearMap.ext;intro x;apply toC_injective
    simp only [LinearMap.add_apply,toC_add,toC_realify,Matrix.add_mulVec]
  map_smul' t Z := by
    apply LinearMap.ext;intro x;apply toC_injective
    simp only [LinearMap.smul_apply,toC_smul,toC_realify,Matrix.smul_mulVec,RingHom.id_apply,Complex.coe_smul]

theorem preserves_product (Z T : CMat) : realify (Z*T)=realify Z*realify T := by
  apply LinearMap.ext;intro x;apply toC_injective
  change toC (realify (Z*T) x)=toC (realify Z (realify T x))
  rw [toC_realify,toC_realify,toC_realify,Matrix.mulVec_mulVec]

theorem preserves_commutator (Z T : CMat) :
    realify (Z*T-T*Z)=realify Z*realify T-realify T*realify Z := by
  change embed _=_;rw [map_sub];exact congrArg₂ (·-·) (preserves_product Z T) (preserves_product T Z)

def center (t : ℝ) : CMat := ((t:ℂ)*Complex.I) • (1:CMat)

theorem center_field (t : ℝ) : realify (center t)=t • hopf := by
  apply LinearMap.ext;intro x;apply toC_injective
  simp only [center,toC_realify,LinearMap.smul_apply,toC_smul,toC_hopf,Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul]

theorem center_trace (t : ℝ) : (center t).trace=4*(t:ℂ)*Complex.I := by
  simp [center,Matrix.trace_smul,smul_eq_mul];ring

theorem center_skew (t : ℝ) : (center t).conjTranspose= -center t := by
  ext i j;by_cases he : i=j <;> simp [center,Matrix.conjTranspose_apply,Matrix.one_apply,he,Ne.symm,smul_eq_mul]

private theorem trace_re (Z : CMat) (h : Z.conjTranspose= -Z) : Z.trace.re=0 := by
  have d (i : Slot) : (Z i i).re=0 := by
    have e:=congrArg Complex.re (congrFun (congrFun h i) i)
    simp only [Matrix.conjTranspose_apply,Matrix.neg_apply,Complex.neg_re,Complex.star_def,Complex.conj_re] at e;linarith
  simp [Matrix.trace,Complex.re_sum,d]

def scalar (A : Map) := traceHopf A/4

theorem central_split {k : ℕ} (hk : 2<k) (A : Map) (hA : Skew A ∧ Deck k A) :
    ∃! z : CMat × ℝ,z.1.conjTranspose= -z.1 ∧ z.1.trace=0 ∧ A=realify z.1+z.2 • hopf := by
  obtain ⟨Z,⟨hs,hz⟩,_⟩:=(centralizer hk A).mp hA
  let t:=scalar A
  have tr : Z.trace=4*(t:ℂ)*Complex.I := by
    have he : traceHopf A=Z.trace.im := hz ▸ trace_realify Z
    apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero]
    · simp [trace_re Z hs]
    · simp [t,scalar,he];ring
  refine ⟨(Z-center t,t),⟨?_,?_,?_⟩,?_⟩
  · simp only [Matrix.conjTranspose_sub,hs,center_skew];abel
  · simp only [Matrix.trace_sub,center_trace,tr,sub_self]
  · change A=embed (Z-center t)+t • hopf
    rw [map_sub];change A=realify Z-realify (center t)+t • hopf
    rw [center_field,hz];abel
  · rintro ⟨Y,u⟩ ⟨_,hy,he⟩
    have e:=congrArg traceHopf he
    simp only [map_add,map_smul,trace_realify,hy,Complex.zero_im,zero_add,detects,smul_eq_mul] at e
    have hu : u=t := by dsimp [t,scalar];linarith
    apply Prod.ext
    · apply realify_injective
      change realify Y=embed (Z-center t)
      rw [map_sub];change realify Y=realify Z-realify (center t)
      rw [center_field,hz,←hu,he];abel
    · exact hu

theorem traceless_current {k : ℕ} (hk : 2<k) (Q P : Odd (Label k 0)) :
    (coeff (physical Q P)).trace=0 := by
  let A:=physical Q P
  have hs : Skew A:=is_Killing Q P
  have hc : ComplexLinear A:= (deck_iff hk A).mp (InternalKillingBracket.descends Q P)
  have he:=realify_coeff A hc
  have hZ: (coeff A).conjTranspose= -(coeff A):=(skew_hermitian _).mp (he.symm ▸ hs)
  apply Complex.ext
  · exact trace_re (coeff A) hZ
  · rw [←trace_realify,he];exact kills_all hk Q P

end AdS4CFT3.LensTraceSplit
#print axioms AdS4CFT3.LensTraceSplit.central_split
#print axioms AdS4CFT3.LensTraceSplit.traceless_current
