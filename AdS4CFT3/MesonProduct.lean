import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import AdS4CFT3.ABJM
import AdS4CFT3.LensFischer

/-! # Pointwise product of two neutral ABJM meson harmonics
This is the classical internal harmonic-function algebra, not a quantum OPE.
The coefficients are derived from the four-complex-variable trace operator. -/
namespace AdS4CFT3.MesonProduct
noncomputable section
open ABJM Gravity MvPolynomial
open scoped BigOperators
theorem flavor_add (A B : ColorMatrix 4) : flavorPoly (A+B) = flavorPoly A + flavorPoly B :=
  congrArg Subtype.val (map_add flavorMap A B)
theorem flavor_sub (A B : ColorMatrix 4) : flavorPoly (A-B) = flavorPoly A - flavorPoly B :=
  congrArg Subtype.val (map_sub flavorMap A B)
theorem flavor_smul (z : ℂ) (A : ColorMatrix 4) : flavorPoly (z • A) = z • flavorPoly A :=
  congrArg Subtype.val (map_smul flavorMap z A)

theorem flavor_one : flavorPoly (1 : ColorMatrix 4) = mixedRadius := by
  classical
  simp [flavorPoly,mixedRadius,Matrix.one_apply,ite_smul]

theorem d_hol (A : ColorMatrix 4) (i : Fin 4) :
    pderiv (.inl i) (flavorPoly A) = ∑ j, C (A i j) * X (.inr j) := by
  classical
  simp [flavorPoly, pderiv_X, Pi.single_apply, smul_eq_C_mul, mul_ite]

theorem d_anti (A : ColorMatrix 4) (i : Fin 4) :
    pderiv (.inr i) (flavorPoly A) = ∑ j, C (A j i) * X (.inl j) := by
  classical
  simp [flavorPoly, pderiv_X, Pi.single_apply, smul_eq_C_mul, mul_ite]

def cross (p q : MixedPolynomial) : MixedPolynomial :=
  ∑ i : Fin 4, pderiv (.inr i) p * pderiv (.inl i) q

theorem trace_leibniz (p q : MixedPolynomial) :
    mixedTrace (p*q) = mixedTrace p*q + p*mixedTrace q + cross p q + cross q p := by
  rw [mixedTrace_apply,mixedTrace_apply,mixedTrace_apply,cross,cross,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  simp only [pderiv_mul,map_add];ring

theorem cross_flavor (A B : ColorMatrix 4) :
    cross (flavorPoly A) (flavorPoly B) = flavorPoly (A*B) := by
  unfold cross
  simp_rw [d_anti,d_hol]
  let term (i j l : Fin 4) : MixedPolynomial :=
    (C (A j i) * C (B i l)) * (X (.inl j) * X (.inr l))
  calc
    _ = ∑ i, ∑ j, ∑ l, term i j l := by
      apply Finset.sum_congr rfl;intro i _
      rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro j _
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro l _;unfold term;ring
    _ = ∑ j, ∑ l, ∑ i, term i j l := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro j _;exact Finset.sum_comm
    _ = _ := by simp only [term,flavorPoly,smul_eq_C_mul,Matrix.mul_apply,map_sum,map_mul,
          Finset.sum_mul]

theorem trace_flavor_product {A B : ColorMatrix 4} (ha : Matrix.trace A=0)
    (hb : Matrix.trace B=0) :
    mixedTrace (flavorPoly A * flavorPoly B) = flavorPoly (A*B+B*A) := by
  rw [trace_leibniz,flavor_trace_contraction,flavor_trace_contraction,ha,hb,map_zero,
    zero_mul,mul_zero,zero_add,zero_add,cross_flavor,cross_flavor,flavor_add]

/-- Trace of the quartic product over the internal sphere for traceless
inputs; the polynomial proof below does not assume a moment formula. -/
def singlet (A B : ColorMatrix 4) : ℂ := Matrix.trace (A*B)/20
/-- The nontrivial projected adjoint structure constant. -/
def adjoint (A B : ColorMatrix 4) : ColorMatrix 4 :=
  (1/6:ℂ) • adjointProjection (A*B+B*A)

def topHarmonic (A B : ColorMatrix 4) : MixedPolynomial :=
  flavorPoly A * flavorPoly B - mixedRadius * flavorPoly (adjoint A B) -
    singlet A B • mixedRadius^2

theorem adjoint_traceless (A B : ColorMatrix 4) : Matrix.trace (adjoint A B)=0 := by
  simp [adjoint,Matrix.trace_smul,adjointProjection_traceless]

theorem radius_trace : mixedTrace mixedRadius = 4 := by
  rw [← flavor_one,flavor_trace_contraction]
  norm_num [Matrix.trace]; exact _root_.map_ofNat (C : ℂ →+* MixedPolynomial) 4

theorem radius_square_trace : mixedTrace (mixedRadius^2) = (10:ℂ) • mixedRadius := by
  rw [sq,biform_fischer_commutator mixedRadius_mem,radius_trace]
  norm_num [smul_eq_C_mul, _root_.map_ofNat (C : ℂ →+* MixedPolynomial) 10] <;> ring

theorem radius_adjoint_trace (A B : ColorMatrix 4) :
    mixedTrace (mixedRadius*flavorPoly (adjoint A B)) = (6:ℂ) • flavorPoly (adjoint A B) := by
  rw [biform_fischer_commutator (flavorPoly_biform _),flavor_trace_contraction,
    adjoint_traceless,map_zero,mul_zero,zero_add]
  norm_num [smul_eq_C_mul, _root_.map_ofNat (C : ℂ →+* MixedPolynomial) 6]

theorem trace_projection_coefficients (A B : ColorMatrix 4) :
    (6:ℂ) • flavorPoly (adjoint A B) + (10*singlet A B) • mixedRadius =
      flavorPoly (A*B+B*A) := by
  have ht : 10*singlet A B = Matrix.trace (A*B+B*A)/4 := by
    rw [singlet,Matrix.trace_add,Matrix.trace_mul_comm B A];ring
  rw [adjoint,flavor_smul,smul_smul,show (6:ℂ)*(1/6)=1 by norm_num,one_smul,
    adjointProjection,flavor_sub,flavor_smul,flavor_one,ht,sub_add_cancel]

theorem topHarmonic_tracefree {A B : ColorMatrix 4} (ha : Matrix.trace A=0) (hb : Matrix.trace B=0) :
    mixedTrace (topHarmonic A B)=0 := by
  rw [topHarmonic,map_sub,map_sub,map_smul,trace_flavor_product ha hb,radius_adjoint_trace,
    radius_square_trace,smul_smul,mul_comm (singlet A B) 10,← trace_projection_coefficients]
  abel

theorem topHarmonic_bidegree (A B : ColorMatrix 4) : topHarmonic A B ∈ biSpace 2 2 := by
  have hp : flavorPoly A * flavorPoly B ∈ biSpace 2 2 :=
    (show (flavorPoly A).IsWeightedHomogeneous biWeight (1,1) from flavorPoly_biform A).mul
      (show (flavorPoly B).IsWeightedHomogeneous biWeight (1,1) from flavorPoly_biform B)
  have hr : mixedRadius^2 ∈ biSpace 2 2 := by
    rw [sq];exact mixed_raise_mem mixedRadius_mem
  exact (biSpace 2 2).sub_mem ((biSpace 2 2).sub_mem hp (mixed_raise_mem (flavorPoly_biform _)))
    ((biSpace 2 2).smul_mem _ hr)

/-- All projections produced here are neutral, hence no dependence on a
choice of lift for any quotient level. -/
def neutralMode (k d : ℕ) (p : MixedPolynomial) (h : p∈biSpace d d)
    (hz : mixedTrace p=0) : invariantBiforms k d d :=
  ⟨⟨⟨p,h⟩,hz⟩,by
    intro g x
    change mixedEval ((g:Circle) • x) p = mixedEval x p
    simpa using mixed_hopf_transform h g.val x⟩

def mesonMode (k : ℕ) (A : ColorMatrix 4) (h : Matrix.trace A=0) :
    invariantBiforms k 1 1 := neutralMode k 1 (flavorPoly A) (flavorPoly_biform A)
      (by rw [flavor_trace_contraction,h,map_zero])

def quarticMode (k : ℕ) (A B : ColorMatrix 4) (ha : Matrix.trace A=0) (hb : Matrix.trace B=0) :
    invariantBiforms k 2 2 := neutralMode k 2 (topHarmonic A B)
      (topHarmonic_bidegree _ _) (topHarmonic_tracefree ha hb)

theorem neutral_quartic_dimension (k : ℕ) [NeZero k] :
    Module.finrank ℂ (LinearMap.range (mixedLensRestriction k 2 2)) = 84 := by
  rw [mixed_lens_harmonic_count];norm_num [Nat.choose]

/-- An actual equality of functions on the physical lens, with the single
constant and adjoint coefficients fixed. The last summand belongs to the
trace-free (2,2) space; there is no assumption about a quantum operator OPE. -/
theorem meson_product (k : ℕ) (A B : ColorMatrix 4) (ha : Matrix.trace A=0) (hb : Matrix.trace B=0)
    (x : Lens k) :
    mixedLensRestriction k 1 1 (mesonMode k A ha) x * mixedLensRestriction k 1 1 (mesonMode k B hb) x =
      singlet A B + mixedLensRestriction k 1 1 (mesonMode k (adjoint A B) (adjoint_traceless _ _)) x +
        mixedLensRestriction k 2 2 (quarticMode k A B ha hb) x := by
  induction x using Quotient.inductionOn with | _ s =>
  let z := fun i : Fin 4 => s.val i
  change mixedEval z (flavorPoly A) * mixedEval z (flavorPoly B) =
    singlet A B + mixedEval z (flavorPoly (adjoint A B)) + mixedEval z (topHarmonic A B)
  have hr : mixedEval z mixedRadius = 1 :=
    (SpherePolynomialDensity.spherePoly_apply _ s).symm.trans
      (congrArg (fun f => (f : C(SevenSphere,ℂ)) s) LensFischer.sphere_radius_one)
  change eval _ mixedRadius = 1 at hr
  simp only [mixedEval,topHarmonic,map_sub,map_mul,map_pow,smul_eq_C_mul,eval_C,hr,one_mul,one_pow,mul_one]
  ring


end
end AdS4CFT3.MesonProduct
#print axioms AdS4CFT3.MesonProduct.topHarmonic_tracefree
#print axioms AdS4CFT3.MesonProduct.meson_product
#print axioms AdS4CFT3.MesonProduct.neutral_quartic_dimension

namespace AdS4CFT3.MesonProduct
noncomputable section
open ABJM Gravity MvPolynomial
open scoped BigOperators
/-- The entire pointwise image of multiplication of two traceless
moment-map polarizations; coefficients may be complex. -/
abbrev Flavor := LinearMap.ker (Matrix.traceLinearMap (Fin 4) ℂ ℂ)
def generated : Submodule ℂ MixedPolynomial :=
  Submodule.span ℂ (Set.range fun u : Flavor × Flavor => flavorPoly u.1.val * flavorPoly u.2.val)

theorem gen_mem (A B : ColorMatrix 4) (ha : Matrix.trace A=0) (hb : Matrix.trace B=0) :
    flavorPoly A * flavorPoly B ∈ generated :=
  Submodule.subset_span ⟨(⟨A,ha⟩,⟨B,hb⟩),rfl⟩

def entry (i j : Fin 4) : MixedPolynomial := X (.inl i) * X (.inr j)
theorem entry_single (i j : Fin 4) : flavorPoly (Matrix.single i j 1) = entry i j := by
  classical
  simp [flavorPoly,entry,Matrix.single,ite_smul,ite_and]

theorem off_off {i j l m : Fin 4} (hij : i ≠ j) (hlm : l ≠ m) :
    entry i j * entry l m ∈ generated := by
  rw [← entry_single, ← entry_single l m]
  exact gen_mem _ _ (by simp [hij]) (by simp [hlm])

theorem diagDiff_off (i j : Fin 4) {l m : Fin 4} (hlm : l ≠ m) :
    (entry i i-entry j j)*entry l m ∈ generated := by
  have ht : Matrix.trace (Matrix.single i i (1:ℂ) - Matrix.single j j 1) = 0 := by simp
  simpa only [flavor_sub,entry_single] using gen_mem _ (Matrix.single l m (1:ℂ)) ht
    (by simp [hlm])

theorem diag_off (i : Fin 4) {l m : Fin 4} (hlm : l ≠ m) : entry i i * entry l m ∈ generated := by
  obtain ⟨t,htl,htm⟩ := (by decide : ∀ l m : Fin 4, ∃ t : Fin 4, t≠l ∧ t≠m) l m
  have h := generated.add_mem (diagDiff_off i t hlm) (off_off htl.symm htm)
  convert h using 1
  unfold entry;ring

theorem diag_distinct {i j : Fin 4} (h : i≠j) : entry i i * entry j j ∈ generated := by
  convert off_off h h.symm using 1
  unfold entry;ring

theorem diag_pair_squares {i j : Fin 4} (h : i≠j) :
    entry i i^2 + entry j j^2 ∈ generated := by
  have ht : Matrix.trace (Matrix.single i i (1:ℂ) - Matrix.single j j 1) = 0 := by simp
  have hs := gen_mem _ _ ht ht
  simp only [flavor_sub,entry_single] at hs
  convert generated.add_mem hs (generated.smul_mem (2:ℂ) (diag_distinct h)) using 1
  rw [smul_eq_C_mul, _root_.map_ofNat (C : ℂ →+* MixedPolynomial) 2];ring

theorem diag_square (i : Fin 4) : entry i i^2 ∈ generated := by
  obtain ⟨j,l,hij,hil,hjl⟩ := (by decide : ∀ i : Fin 4, ∃ j l : Fin 4, i≠j ∧ i≠l ∧ j≠l) i
  have hs : (2:ℂ) • (entry i i^2) ∈ generated := by
    convert generated.sub_mem (generated.add_mem (diag_pair_squares hij)
      (diag_pair_squares hil)) (diag_pair_squares hjl) using 1
    rw [smul_eq_C_mul, _root_.map_ofNat (C : ℂ →+* MixedPolynomial) 2];ring
  have ht := generated.smul_mem (1/2:ℂ) hs
  norm_num [smul_smul] at ht
  exact ht

theorem entry_product (i j l m : Fin 4) : entry i j * entry l m ∈ generated := by
  by_cases h : i=j
  · subst j;by_cases h' : l=m
    · subst m;by_cases h'' : i=l
      · subst l;simpa only [sq] using diag_square i
      · exact diag_distinct h''
    · exact diag_off i h'
  · by_cases h' : l=m
    · subst m;rw [mul_comm];exact diag_off l h
    · exact off_off h h'

theorem exponent_two (u : Fin 4 →₀ ℕ) (h : u.degree=2) :
    ∃ i j : Fin 4, u = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hc : (Finsupp.toMultiset u).card=2 := (Finsupp.card_toMultiset u).trans h
  obtain ⟨i,j,hij⟩ := Multiset.card_eq_two.mp hc
  refine ⟨i,j,Multiset.toFinsupp.symm.injective ?_⟩
  change Finsupp.toMultiset u = Finsupp.toMultiset _
  simp [hij,Finsupp.toMultiset_add,Finsupp.toMultiset_single]

theorem bi22_factor (e : MixedIndex →₀ ℕ) (h : Finsupp.weight biWeight e=(2,2)) :
    ∃ i j l m : Fin 4, (MvPolynomial.monomial e (1:ℂ)) = entry i j * entry l m := by
  rw [biWeight_eq] at h
  obtain ⟨i,l,hi⟩ := exponent_two _ (congrArg Prod.fst h)
  obtain ⟨j,m,hj⟩ := exponent_two _ (congrArg Prod.snd h)
  refine ⟨i,j,l,m,?_⟩
  unfold entry X
  simp only [monomial_mul_monomial,one_mul]
  apply congrArg (fun t : MixedIndex →₀ ℕ => MvPolynomial.monomial t (1:ℂ))
  apply Finsupp.ext;intro z;cases z with
  | inl t =>
    have ht := DFunLike.congr_fun hi t
    simpa [splitExponent,Finsupp.single_apply] using ht
  | inr t =>
    have ht := DFunLike.congr_fun hj t
    simpa [splitExponent,Finsupp.single_apply] using ht

/-- No extra 20-dimensional summand: actual products of neutral traceless
mesons span exactly the 100-dimensional (2,2) *raw* polynomial space. -/
theorem generated_eq_bi22 : generated = biSpace 2 2 := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨⟨A,B⟩,rfl⟩
    exact (show (flavorPoly A.val).IsWeightedHomogeneous biWeight (1,1) from
      flavorPoly_biform A.val).mul (show (flavorPoly B.val).IsWeightedHomogeneous biWeight (1,1)
      from flavorPoly_biform B.val)
  · intro p hp
    rw [p.as_sum]
    apply generated.sum_mem;intro e he
    obtain ⟨i,j,l,m,hef⟩ := bi22_factor e (hp (MvPolynomial.mem_support_iff.mp he))
    have hs := generated.smul_mem (p.coeff e) (entry_product i j l m)
    rw [← hef,MvPolynomial.smul_monomial] at hs
    simpa using hs

theorem generated_dimension : Module.finrank ℂ generated = 100 := by
  rw [generated_eq_bi22,biform_dimension];norm_num [Nat.choose]

theorem traceless_dimension : Module.finrank ℂ Flavor = 15 := by
  let L := Matrix.traceLinearMap (Fin 4) ℂ ℂ
  have hs : Function.Surjective L := fun c => ⟨Matrix.single 0 0 c,Matrix.trace_single_eq_same (0:Fin 4) c⟩
  have h := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,Module.finrank_matrix] at h
  change 1 + Module.finrank ℂ Flavor = _ at h
  norm_num at h
  omega

def flavorBasis : Module.Basis (Fin 15) ℂ Flavor := Module.finBasisOfFinrankEq ℂ Flavor traceless_dimension

def basisProduct : Sym2 (Fin 15) → MixedPolynomial :=
  Sym2.lift ⟨fun i j => flavorPoly (flavorBasis i).val * flavorPoly (flavorBasis j).val,
    fun _ _ => mul_comm _ _⟩

/-- Linearized ordinary product on every unordered pair of the 15 independent
adjoint polarizations. Its domain has no antisymmetric redundancy. -/
def mesonMultiply : (Sym2 (Fin 15) →₀ ℂ) →ₗ[ℂ] MixedPolynomial :=
  Finsupp.linearCombination ℂ basisProduct

theorem basisProduct_mem (i j : Fin 15) :
    flavorPoly (flavorBasis i).val * flavorPoly (flavorBasis j).val ∈
      LinearMap.range mesonMultiply := by
  refine ⟨Finsupp.single (s(i,j)) 1,?_⟩
  rw [mesonMultiply,Finsupp.linearCombination_single,one_smul]
  rfl

theorem flavor_basis_expand (A : Flavor) :
    flavorPoly A.val = ∑ i, flavorBasis.repr A i • flavorPoly (flavorBasis i).val := by
  let L : Flavor →ₗ[ℂ] MixedPolynomial :=
    ((biSpace 1 1).subtype.comp flavorMap).comp (Matrix.traceLinearMap (Fin 4) ℂ ℂ).ker.subtype
  change L A = ∑ i, flavorBasis.repr A i • L (flavorBasis i)
  simpa only [map_sum,map_smul] using (congrArg L (flavorBasis.sum_repr A)).symm

theorem multiplication_range : LinearMap.range mesonMultiply = generated := by
  apply le_antisymm
  · unfold mesonMultiply;rw [Finsupp.range_linearCombination];apply Submodule.span_le.mpr
    rintro p ⟨η,rfl⟩
    induction η using Sym2.inductionOn with | _ i j =>
    exact gen_mem _ _ (flavorBasis i).property (flavorBasis j).property
  · apply Submodule.span_le.mpr
    rintro p ⟨⟨A,B⟩,rfl⟩
    change flavorPoly A.val * flavorPoly B.val ∈ LinearMap.range mesonMultiply
    rw [flavor_basis_expand A,flavor_basis_expand B, Finset.sum_mul]
    apply (LinearMap.range mesonMultiply).sum_mem;intro i _
    rw [Finset.mul_sum];apply (LinearMap.range mesonMultiply).sum_mem;intro j _
    rw [smul_mul_assoc,mul_smul_comm]
    exact (LinearMap.range mesonMultiply).smul_mem _ ((LinearMap.range mesonMultiply).smul_mem _
      (basisProduct_mem i j))

/-- Exactly 20 independent quadratic relations remain after forming the
120 unordered products, not the 105 automatic antisymmetry relations of an
ordered tensor product. The image is all 100 bidegree-(2,2) functions. -/
theorem twenty_quadratic_relations :
    Module.finrank ℂ (LinearMap.range mesonMultiply)=100 ∧ Module.finrank ℂ mesonMultiply.ker=20 := by
  have hd : Module.finrank ℂ (Sym2 (Fin 15) →₀ ℂ) = 120 := by
    rw [Module.finrank_finsupp_self,Sym2.card,Fintype.card_fin];decide
  have hs := LinearMap.finrank_range_add_finrank_ker mesonMultiply
  constructor
  · rw [multiplication_range,generated_dimension]
  · rw [multiplication_range,generated_dimension,hd] at hs;omega

local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))

/-- Descent without imposing harmonicity: untraced bidegree (d,d)
polynomials are phase neutral and are still determined by the unit sphere. -/
def rawRestriction (k d : ℕ) : biSpace d d →ₗ[ℂ] (Lens k → ℂ) where
  toFun p := Quotient.lift (fun s : SevenSphere => mixedEval (fun i => s.val i) p.val) (by
    rintro s t ⟨g,h⟩;rw [← h]
    change mixedEval ((g.val : Circle) • (fun i => t.val i)) p.val = _
    simpa using mixed_hopf_transform p.property g.val (fun i => t.val i))
  map_add' := by
    intro p q;funext x;induction x using Quotient.inductionOn with | _ s =>
    change MvPolynomial.eval _ (p.val+q.val) = _;rw [map_add];rfl
  map_smul' := by
    intro c p;funext x;induction x using Quotient.inductionOn with | _ s =>
    change MvPolynomial.aeval _ (c • p.val) = _;rw [map_smul];rfl

theorem rawRestriction_injective (k d : ℕ) : Function.Injective (rawRestriction k d) := by
  intro p q hp;apply Subtype.ext;apply mixedEval_injective;funext x
  obtain ⟨r,s,hs⟩ := transverse_ray (WithLp.toLp 2 x)
  have hx : x = r • (fun j => s.val j) := congrArg (fun v : Transverse => fun j => v j) hs
  have he := congrFun hp (Quotient.mk _ s)
  change mixedEval (fun i => s.val i) p.val = mixedEval (fun i => s.val i) q.val at he
  change mixedEval x p.val = mixedEval x q.val
  rw [hx,mixedEval_smul p.property,mixedEval_smul q.property,he]

def mesonPolynomial : (Sym2 (Fin 15) →₀ ℂ) →ₗ[ℂ] biSpace 2 2 :=
  mesonMultiply.codRestrict _ fun u => by
    rw [← generated_eq_bi22,← multiplication_range]
    exact ⟨u,rfl⟩

def lensMultiply (k : ℕ) : (Sym2 (Fin 15) →₀ ℂ) →ₗ[ℂ] (Lens k → ℂ) :=
  (rawRestriction k 2).comp mesonPolynomial

theorem lensMultiply_basis (k : ℕ) (i j : Fin 15) (x : Lens k) :
    lensMultiply k (Finsupp.single (s(i,j)) 1) x =
    mixedLensRestriction k 1 1 (mesonMode k (flavorBasis i).val (flavorBasis i).property) x *
    mixedLensRestriction k 1 1 (mesonMode k (flavorBasis j).val (flavorBasis j).property) x := by
  induction x using Quotient.inductionOn with | _ s =>
  change mixedEval (fun u => s.val u) (mesonMultiply (Finsupp.single (s(i,j)) 1)) =
    mixedEval _ (flavorPoly (flavorBasis i).val) * mixedEval _ (flavorPoly (flavorBasis j).val)
  rw [mesonMultiply,Finsupp.linearCombination_single,one_smul]
  change MvPolynomial.eval _ (flavorPoly _ * flavorPoly _) = _
  rw [map_mul];rfl

theorem lensMultiply_ker (k : ℕ) : (lensMultiply k).ker = mesonMultiply.ker := by
  ext u
  change rawRestriction k 2 (mesonPolynomial u) = 0 ↔ mesonMultiply u = 0
  rw [← map_zero (rawRestriction k 2),(rawRestriction_injective k 2).eq_iff]
  exact Subtype.ext_iff

/-- The 20 relations are neither imposed by the untraced ambient model nor
lost downstairs: they are exactly the kernel of pointwise multiplication
of the 15 genuine neutral lens harmonics. -/
theorem lens_twenty_relations (k : ℕ) :
    Module.finrank ℂ (lensMultiply k).range=100 ∧ Module.finrank ℂ (lensMultiply k).ker=20 := by
  have hK := twenty_quadratic_relations.2
  have h := LinearMap.finrank_range_add_finrank_ker (lensMultiply k)
  rw [lensMultiply_ker, hK,Module.finrank_finsupp_self,Sym2.card,Fintype.card_fin] at h
  norm_num [Nat.choose] at h
  exact ⟨by omega,by rw [lensMultiply_ker,hK]⟩


end
end AdS4CFT3.MesonProduct
#print axioms AdS4CFT3.MesonProduct.lensMultiply_basis
#print axioms AdS4CFT3.MesonProduct.lens_twenty_relations

namespace AdS4CFT3.MesonProduct
noncomputable section
open ABJM Gravity MvPolynomial
open scoped BigOperators
abbrev Vector := Fin 15 → ℂ
abbrev Coeff := Sym2 (Fin 15) →₀ ℂ

def feature (x : C4) (i : Fin 15) : ℂ := mixedEval x (flavorPoly (flavorBasis i).val)
def featureMap : Flavor →ₗ[ℂ] (C4 → ℂ) where
  toFun A x := mixedEval x (flavorPoly A.val)
  map_add' A B := by funext x;change mixedEval _ (flavorPoly (A.val+B.val)) = _;rw [flavor_add];exact map_add (MvPolynomial.eval _) _ _
  map_smul' c A := by funext x;change mixedEval _ (flavorPoly (c • A.val)) = _;rw [flavor_smul];exact map_smul (MvPolynomial.aeval _) _ _

theorem featureMap_injective : Function.Injective featureMap := by
  intro A B h;apply Subtype.ext;apply flavorMap_bijective.injective;apply Subtype.ext
  exact mixedEval_injective h

theorem feature_separates (c : Vector) (h : ∀ x : C4, ∑ i, c i * feature x i=0) (i : Fin 15) :
    c i=0 := by
  have hi := flavorBasis.linearIndependent.map_injOn featureMap featureMap_injective.injOn
  apply (Fintype.linearIndependent_iff.mp hi) c _ i
  funext x
  simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_def,feature,featureMap] using h x

theorem feature_zero : feature 0=0 := by
  funext i;simp [feature,flavorPoly_eval]

/-- An unordered pair has two ordered representatives unless it is diagonal. -/
def symmetricCoeff (q : Coeff) (i j : Fin 15) : ℂ :=
  q s(i,j)/(if i=j then 1 else 2)

theorem symmetricCoeff_comm (q : Coeff) (i j : Fin 15) :
    symmetricCoeff q i j = symmetricCoeff q j i := by
  unfold symmetricCoeff
  rw [Sym2.eq_swap (a:=i) (b:=j)]
  by_cases h : i=j <;> simp [h,Ne.symm]

def polarized (q : Coeff) (v w : Vector) : ℂ := ∑ i, (∑ j, symmetricCoeff q i j * w j) * v i

theorem polarized_comm (q : Coeff) (v w : Vector) : polarized q v w = polarized q w v := by
  simp only [polarized,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  rw [symmetricCoeff_comm q j i];ring

theorem polarized_add_right (q : Coeff) (v w t : Vector) :
    polarized q v (w+t) = polarized q v w + polarized q v t := by
  simp only [polarized,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_mul]

theorem polarized_sum (q : Coeff) (v w : Vector) :
    polarized q (v+w) (v+w) = polarized q v v + polarized q w w + 2*polarized q v w := by
  rw [polarized_add_right,polarized_comm q (v+w) v,polarized_comm q (v+w) w,
    polarized_add_right,polarized_add_right,polarized_comm q w v]
  ring

/-- A genuinely new fact at rank two: although the one-point feature cone has
20 quadratic relations, the sum of two independent branes has none. -/
theorem two_branes_separate (q : Coeff)
    (h : ∀ x y : C4, polarized q (feature x+feature y) (feature x+feature y)=0) : q=0 := by
  have hz (x : C4) : polarized q (feature x) (feature x)=0 := by
    simpa only [feature_zero,add_zero] using h x 0
  have hc (x y : C4) : polarized q (feature x) (feature y)=0 := by
    have hg := h x y
    rw [polarized_sum,hz,hz,zero_add,zero_add] at hg
    exact (mul_eq_zero.mp hg).resolve_left (by norm_num)
  have hr (y : C4) (i : Fin 15) : (∑ j, symmetricCoeff q i j * feature y j)=0 :=
    feature_separates _ (fun x => hc x y) i
  have hq (i j : Fin 15) : symmetricCoeff q i j=0 := feature_separates _ (fun y => hr y i) j
  ext η
  induction η using Sym2.inductionOn with | _ i j =>
  have hh := hq i j
  unfold symmetricCoeff at hh
  by_cases hij : i=j <;> simpa [hij] using hh

/-- Descended one-brane polarization in the original ABJM cone moduli,
not just its unit-radius link. -/
def orbFeature (k : ℕ) (i : Fin 15) : Orbifold k → ℂ :=
  Quotient.lift (fun x => feature x i) (by
    rintro x y ⟨g,hg⟩;rw [← hg]
    change mixedEval ((g.val:Circle) • y) (flavorPoly (flavorBasis i).val) = mixedEval y (flavorPoly (flavorBasis i).val)
    simpa only [Int.natCast_one,sub_self,zpow_zero,one_mul] using
      mixed_hopf_transform (flavorPoly_biform (flavorBasis i).val) g.val y)

def configurationFeature (k n : ℕ) (X : Sym (Orbifold k) n) (i : Fin 15) : ℂ :=
  finiteOneBodyTrace (Orbifold k) n (orbFeature k i) X

theorem configurationFeature_diag {n : ℕ} (k : ℕ) (x : Fin n → C4) (i : Fin 15) :
    configurationFeature k n (diagonalSpectrum k x) i = ∑ r, feature (x r) i := by
  change ((Finset.univ.val.map (fun r => (Quotient.mk _ (x r) : Orbifold k))).map _).sum = _
  rw [Multiset.map_map];rfl

theorem configurationFeature_color_trace {n : ℕ} (k : ℕ) (x : Fin n → C4) (i : Fin 15) :
    configurationFeature k n (diagonalSpectrum k x) i =
      flavoredMeson (flavorBasis i).val (fun a => Matrix.diagonal (fun r => x r a)) := by
  rw [configurationFeature_diag,flavoredMeson_diagonal];rfl

theorem polarized_coeff_add (q r : Coeff) (x y : Vector) :
    polarized (q+r) x y = polarized q x y + polarized r x y := by
  simp [polarized,symmetricCoeff,add_div,add_mul,Finset.sum_add_distrib]

theorem polarized_coeff_smul (c : ℂ) (q : Coeff) (x y : Vector) :
    polarized (c • q) x y = c * polarized q x y := by
  simp [polarized,symmetricCoeff,div_eq_mul_inv,mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;rw [← Finset.mul_sum,mul_assoc]

def configurationMultiply (k n : ℕ) : Coeff →ₗ[ℂ] (Sym (Orbifold k) n → ℂ) where
  toFun q X := polarized q (configurationFeature k n X) (configurationFeature k n X)
  map_add' q r := by funext X;exact polarized_coeff_add _ _ _ _
  map_smul' c q := by funext X;exact polarized_coeff_smul _ _ _ _

theorem single_coeff (i j l m : Fin 15) :
    symmetricCoeff (Finsupp.single s(i,j) 1) l m =
      ((if l=i then (if m=j then 1 else 0) else 0) +
        (if l=j then (if m=i then 1 else 0) else 0))/2 := by
  rw [symmetricCoeff,Finsupp.single_apply]
  simp only [Sym2.eq_iff]
  by_cases h : l=i ∧ m=j
  · obtain ⟨rfl,rfl⟩ := h;by_cases hj : l=m <;> simp [hj,Ne.symm]
  · by_cases g : l=j ∧ m=i
    · obtain ⟨rfl,rfl⟩ := g;have hj : l≠m := by aesop
      simp [hj,hj.symm]
    · simp only [h,g,or_self,ite_false,zero_div]
      have h₁ : (if l=i then (if m=j then (1:ℂ) else 0) else 0)=0 := by
        by_cases hl : l=i <;> simp_all
      have h₂ : (if l=j then (if m=i then (1:ℂ) else 0) else 0)=0 := by
        by_cases hl : l=j <;> simp_all
      rw [h₁,h₂];norm_num

theorem polarized_single (i j : Fin 15) (v : Vector) :
    polarized (Finsupp.single s(i,j) 1) v v = v i * v j := by
  let F (a b l m : Fin 15) := if l=a then (if m=b then v m * v l else 0) else 0
  have hF (a b : Fin 15) : (∑ l,∑ m,F a b l m)=v b * v a := by
    rw [Finset.sum_eq_single a]
    · simp [F]
    · intro l _ hl;simp [F,hl]
    · simp
  have he (l m : Fin 15) : ((symmetricCoeff (Finsupp.single s(i,j) 1) l m * v m) * v l) =
      (F i j l m + F j i l m) * ((2:ℂ)⁻¹) := by
    simp only [single_coeff,div_eq_mul_inv,F,add_mul,ite_mul,zero_mul,one_mul]
    split_ifs <;>ring
  unfold polarized
  simp_rw [Finset.sum_mul,he]
  simp_rw [← Finset.sum_mul,Finset.sum_add_distrib]
  rw [hF,hF];ring

theorem configurationMultiply_basis (k n : ℕ) (i j : Fin 15) (X : Sym (Orbifold k) n) :
    configurationMultiply k n (Finsupp.single s(i,j) 1) X =
      configurationFeature k n X i * configurationFeature k n X j := polarized_single _ _ _

/-- On all classical symmetric-product vacua with two or more branes,
all 120 products of the independent one-body meson traces are independent.
Two occupied branes suffice; the others may coincide at the origin. -/
theorem configurationMultiply_injective (k n : ℕ) (hn : 2≤n) :
    Function.Injective (configurationMultiply k n) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro q h
  apply two_branes_separate q
  intro x y
  let z : Fin (m+2) → C4 := Fin.cons x (Fin.cons y (fun _ => 0))
  have hz : configurationFeature k (m+2) (diagonalSpectrum k z) = feature x + feature y := by
    funext i;rw [configurationFeature_diag]
    simp [z,Fin.sum_univ_succ,feature_zero]
  have hg := congrFun h (diagonalSpectrum k z)
  change polarized q (configurationFeature k _ _) (configurationFeature k _ _) = 0 at hg
  simpa only [hz] using hg

theorem configurationQuadratic_dimension (k n : ℕ) (hn : 2≤n) :
    Module.finrank ℂ (configurationMultiply k n).range=120 := by
  rw [LinearMap.finrank_range_of_inj (configurationMultiply_injective k n hn),
    Module.finrank_finsupp_self,Sym2.card,Fintype.card_fin];decide

theorem one_configuration_eval (k : ℕ) (q : Coeff) (z : C4) :
    configurationMultiply k 1 q (diagonalSpectrum k (fun _ : Fin 1 => z)) =
      mixedEval z (mesonMultiply q) := by
  let X := diagonalSpectrum k (fun _ : Fin 1 => z)
  let E : MixedPolynomial →ₐ[ℂ] ℂ := MvPolynomial.aeval (Sum.elim z (fun i => star (z i)))
  change configurationMultiply k 1 q X = E (mesonMultiply q)
  induction q using Finsupp.induction_linear with
  | zero => simp
  | add q r hq hr => simp only [map_add,Pi.add_apply,hq,hr]
  | single u c =>
    induction u using Sym2.inductionOn with | _ i j =>
    rw [← Finsupp.smul_single_one, map_smul,Pi.smul_apply,map_smul,map_smul,
      configurationMultiply_basis]
    have he (i : Fin 15) : configurationFeature k 1 X i = feature z i := by
      rw [show X=diagonalSpectrum k (fun _ : Fin 1 => z) from rfl,configurationFeature_diag]
      simp
    rw [he,he,mesonMultiply,Finsupp.linearCombination_single,one_smul]
    change c • (feature z i * feature z j) = c • E (flavorPoly _ * flavorPoly _)
    rw [map_mul];rfl

theorem one_configuration_ker (k : ℕ) : (configurationMultiply k 1).ker=mesonMultiply.ker := by
  ext q;constructor
  · intro h;change mesonMultiply q = 0
    apply mixedEval_injective;funext z
    have hv := congrFun (show configurationMultiply k 1 q=0 from h)
      (diagonalSpectrum k (fun _ : Fin 1 => z))
    rw [one_configuration_eval] at hv
    simpa [mixedEval] using hv
  · intro h;change configurationMultiply k 1 q=0;funext X
    obtain ⟨x,rfl⟩ := diagonalSpectrum_surjective 1 k X
    have he : x = fun _ : Fin 1 => x 0 := funext fun i => congrArg x (Subsingleton.elim _ _)
    rw [he,one_configuration_eval,show mesonMultiply q=0 from h]
    simp [mixedEval]

/-- A single theorem comparing the same color-trace observables on
the actual one-brane and multi-brane symmetric-product vacuum spaces. -/
theorem finite_rank_transition (k n : ℕ) (hn : 0<n) :
    Module.finrank ℂ (configurationMultiply k n).range = (if n=1 then 100 else 120) ∧
    Module.finrank ℂ (configurationMultiply k n).ker = (if n=1 then 20 else 0) := by
  by_cases h : n=1
  · subst n; simp only [ite_true]
    have he := LinearMap.finrank_range_add_finrank_ker (configurationMultiply k 1)
    rw [one_configuration_ker,twenty_quadratic_relations.2,Module.finrank_finsupp_self,
      Sym2.card,Fintype.card_fin] at he
    norm_num [Nat.choose] at he
    exact ⟨by omega,by rw [one_configuration_ker,twenty_quadratic_relations.2]⟩
  · have h₂ : 2≤n := by omega
    simp [h,configurationQuadratic_dimension k n h₂,
      LinearMap.ker_eq_bot.mpr (configurationMultiply_injective k n h₂)]


end
end AdS4CFT3.MesonProduct
#print axioms AdS4CFT3.MesonProduct.configurationFeature_color_trace
#print axioms AdS4CFT3.MesonProduct.configurationMultiply_basis
#print axioms AdS4CFT3.MesonProduct.finite_rank_transition
