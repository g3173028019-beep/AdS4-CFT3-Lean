import AdS4CFT3.M2CubicPrimitive
import AdS4CFT3.GaussianWickDeterminant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Combinatorics.Enumerative.Partition.Basic
/-! # Finite-rank exclusion for the polarized protected matrix trace sector
The positive microscopic two-site Gram detects a relation precisely when the
ordinary matrix polynomial is zero. We derive Newton's triangular relations
from the exact finite matrix determinant, then use the fundamental theorem of
symmetric functions on diagonal matrices to prove independence. -/
namespace AdS4CFT3.M2TraceExclusion
noncomputable section
open M2MatrixWard M2CubicPrimitive MvPolynomial Finset
open scoped BigOperators
variable {N:ℕ}
abbrev T (n:ℕ):=MvPolynomial (Fin n) ℝ
section Minors
variable {R S:Type*} [CommRing R] [CommRing S]
def minor (A:Mat N R) (k:ℕ):R:=∑s∈(univ:Finset (Fin N)).powersetCard k,
  ((-A).submatrix (Subtype.val:s→Fin N) (Subtype.val:s→Fin N)).det
lemma minor_zero (A:Mat N R):minor A 0=1:=by simp [minor]
lemma minor_large (A:Mat N R) {k:ℕ} (h:N<k):minor A k=0:=by
  unfold minor;rw [Finset.powersetCard_eq_empty.mpr (by simpa using h),sum_empty]
lemma map_minor (f:R→+*S) (A:Mat N R) (k:ℕ):f (minor A k)=minor (A.map f) k:=by
  simp only [minor,map_sum,RingHom.map_det];apply sum_congr rfl;intro s _
  congr 1;ext i j;simp
lemma map_tracePower (f:R→+*S) (A:Mat N R) (k:ℕ):
    f (A^k).trace=((A.map f)^k).trace:=by
  rw [AddMonoidHom.map_trace];congr 1;exact Matrix.map_pow ..
lemma diag_minor (x:Fin N→R) (k:ℕ):minor (-(Matrix.diagonal x)) k=
    ∑s∈(univ:Finset (Fin N)).powersetCard k,∏i∈s,x i:=by
  simp only [minor,neg_neg];apply sum_congr rfl;intro s _
  rw [Matrix.submatrix_diagonal _ _ Subtype.val_injective,Matrix.det_diagonal]
  exact Finset.prod_coe_sort s x
end Minors
open GaussianWickDeterminant in
lemma pencil_coeff (A:Mat N ℝ) (k:ℕ):
    PowerSeries.coeff k (pencil A).det=minor A k:=by
  have he:(pencil A).det=((A.charpolyRev:Polynomial ℝ):PowerSeries ℝ):=by
    rw [Matrix.charpolyRev,←show ∀q:Polynomial ℝ,(Polynomial.coeToPowerSeries.ringHom (R:=ℝ)) q=(q:PowerSeries ℝ) from fun _=>rfl, RingHom.map_det]
    congr 1;apply Matrix.ext;intro i j;by_cases h:i=j <;> simp [pencil,GaussianWickDeterminant.liftM,Xx,Cx,Matrix.one_apply,h,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul] <;> exact mul_comm _ _
  rw [he,Polynomial.coeff_coe,Matrix.charpolyRev]
  have h:(1-(Polynomial.X:Polynomial ℝ) • A.map Polynomial.C)=
      1+(Polynomial.X:Polynomial ℝ) • (-A).map (Polynomial.C:ℝ→+*Polynomial ℝ):=by
    rw [Matrix.map_neg Polynomial.C (map_neg _) A,smul_neg,sub_eq_add_neg]
  rw [h,Matrix.coeff_det_one_add_X_smul_eq_sum_minors];rfl
open GaussianWickDeterminant in
lemma real_newton (A:Mat N ℝ) (k:ℕ):(A^(k+1)).trace=
    -((k+1:ℕ):ℝ)*minor A (k+1)-
      ∑i∈range k,(A^(i+1)).trace*minor A (k-i):=by
  have h:=congrArg (PowerSeries.coeff k) (pencil_ode A)
  rw [PowerSeries.coeff_derivative,neg_mul, map_neg,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ] at h
  have htr (i:ℕ):PowerSeries.coeff i (matrixRes A).trace=(A^(i+1)).trace:=by
    simp [Matrix.trace,Matrix.diag,matrixRes]
  simp_rw [pencil_coeff,htr] at h
  rw [Nat.sub_self,minor_zero,mul_one] at h
  push_cast;linear_combination h
def p (n k:ℕ):P n:=((generic n)^k).trace
def d (n k:ℕ):P n:=minor (generic n) k
lemma newton (n k:ℕ):p n (k+1)=
    -((k+1:ℕ):P n)*d n (k+1)-∑i∈range k,p n (i+1)*d n (k-i):=by
  apply MvPolynomial.funext;intro v
  simp only [p,d,map_sub,map_neg,map_mul,map_sum,map_natCast,map_tracePower,map_minor]
  exact real_newton _ _
def detAlg (n:ℕ):T n→ₐ[ℝ]P n:=aeval fun i:Fin n=>d n (i.val+1)
def trAlg (n:ℕ):T n→ₐ[ℝ]P n:=aeval fun i:Fin n=>p n (i.val+1)
def negDiag (n:ℕ):P n→ₐ[ℝ]T n:=aeval fun a:Color n=>(-(Matrix.diagonal (fun i:Fin n=>(X i:T n)))) a.1 a.2
lemma negDiag_d (n k:ℕ):negDiag n (d n k)=esymm (Fin n) ℝ k:=by
  change (negDiag n).toRingHom (minor (generic n) k)=_
  rw [map_minor]
  have he:(generic n).map (negDiag n).toRingHom= -(Matrix.diagonal (fun i:Fin n=>(X i:T n))):=by
    apply Matrix.ext;intro i j;simp [generic,negDiag]
  rw [he,diag_minor];rfl
theorem det_independent (n:ℕ):Function.Injective (detAlg n):=by
  have hc:(negDiag n).comp (detAlg n)=aeval (fun i:Fin n=>esymm (Fin n) ℝ (i.val+1)):=by
    ext i;simp [detAlg,negDiag_d]
  intro a b h
  apply esymmAlgHom_fin_injective (R:=ℝ) (le_refl n)
  apply Subtype.ext
  rw [esymmAlgHom_apply,esymmAlgHom_apply,←hc,AlgHom.comp_apply,AlgHom.comp_apply,h]
lemma d_mem (n k:ℕ):d n k∈(detAlg n).range:=by
  cases k with
  | zero=>change minor _ 0∈_;rw [minor_zero];exact Subalgebra.one_mem _
  | succ k=>by_cases h:k<n
            · exact ⟨X ⟨k,h⟩,by simp [detAlg]⟩
            · change minor _ _∈_;rw [minor_large _ (by omega)];exact Subalgebra.zero_mem _
lemma p_mem (n k:ℕ):p n (k+1)∈(detAlg n).range:=by
  induction k using Nat.strong_induction_on with
  | ind k ih=>
    rw [newton]
    apply Subalgebra.sub_mem
    · exact Subalgebra.mul_mem _ (Subalgebra.neg_mem _ (Subalgebra.natCast_mem _ _)) (d_mem ..)
    · exact Subalgebra.sum_mem _ fun i hi=>Subalgebra.mul_mem _ (ih i (mem_range.mp hi)) (d_mem ..)
lemma low_trace {n k:ℕ} (hk:k<n):p n (k+1)∈(trAlg n).range:=
  ⟨X ⟨k,hk⟩,by simp [trAlg]⟩
lemma low_det (n k:ℕ) (hk:k≤n):d n k∈(trAlg n).range:=by
  induction k using Nat.strong_induction_on with
  | ind k ih=>
    cases k with
    | zero=>change minor _ 0∈_;rw [minor_zero];exact Subalgebra.one_mem _
    | succ k=>
      let c:ℝ:=((k+1:ℕ):ℝ)⁻¹
      have hc:(C c:P n)*((k+1:ℕ):P n)=1:=by
        calc
          _=C (c*((k+1:ℕ):ℝ)):=by simp only [map_mul,map_natCast]
          _=C 1:=congrArg C (inv_mul_cancel₀ (show ((k+1:ℕ):ℝ)≠0 by positivity))
          _=1:=map_one _
      have he:-p n (k+1)-∑i∈range k,p n (i+1)*d n (k-i)=((k+1:ℕ):P n)*d n (k+1):=by
        rw [newton];ring
      rw [show d n (k+1)=(C c)*(-p n (k+1)-∑i∈range k,p n (i+1)*d n (k-i)) by
        rw [he,←mul_assoc,hc,one_mul]]
      apply Subalgebra.mul_mem _ ((trAlg n).range.algebraMap_mem c)
      apply Subalgebra.sub_mem _ (Subalgebra.neg_mem _ (low_trace (by omega)))
      apply Subalgebra.sum_mem _;intro i hi
      have hi':i<k:=mem_range.mp hi
      exact Subalgebra.mul_mem _ (low_trace (by omega)) (ih (k-i) (by omega) (by omega))
lemma full_det (n k:ℕ):d n k∈(trAlg n).range:=by
  by_cases h:k≤n
  · exact low_det n k h
  · change minor _ _∈_;rw [minor_large _ (by omega)];exact Subalgebra.zero_mem _
/- A surjective algebra endomorphism of a finite polynomial ring is injective:
the ascending ideals ker(fⁿ) stabilize. No dimension or genericity premise. -/
section Hopf
variable {R:Type*} [CommRing R] [IsNoetherianRing R]
def iter (f:R→+*R):ℕ→R→+*R
  | 0=>RingHom.id R
  | n+1=>f.comp (iter f n)
lemma hopf (f:R→+*R) (hs:Function.Surjective f):Function.Injective f:=by
  let K:ℕ→o Submodule R R:=⟨fun i=>(iter f i).ker,monotone_nat_of_le_succ (by
    intro i x hx;change f (iter f i x)=0;change iter f i x=0 at hx;rw [hx,map_zero])⟩
  obtain ⟨k,hk⟩:=monotone_stabilizes_iff_noetherian.mpr (inferInstance:IsNoetherian R R) K
  have su (j:ℕ):Function.Surjective (iter f j):=by
    induction j with
    | zero=>exact Function.surjective_id
    | succ j hj=>exact hs.comp hj
  apply (injective_iff_map_eq_zero f).2;intro x hx
  obtain ⟨u,rfl⟩:=su k x
  have hu:u∈K (k+1):=hx
  rw [←hk (k+1) (by omega)] at hu
  exact hu
end Hopf
lemma generated {n:ℕ} {R:Type*} [CommRing R] [Algebra ℝ R] (g:T n→ₐ[ℝ]R)
    (K:Subalgebra ℝ R) (h:∀i,g (X i)∈K):g.range≤K:=by
  rintro v ⟨f,rfl⟩
  induction f using MvPolynomial.induction_on with
  | C c=>simpa using K.algebraMap_mem c
  | add a b ha hb=>rw [map_add];exact K.add_mem ha hb
  | mul_X f i hf=>rw [map_mul];exact K.mul_mem hf (h i)
def changeVars (n:ℕ):T n→ₐ[ℝ]T n:=aeval fun i:Fin n=>(p_mem n i.val).choose
lemma commutes (n:ℕ):(detAlg n).comp (changeVars n)=trAlg n:=by
  apply MvPolynomial.algHom_ext;intro i
  simpa [changeVars,trAlg] using (p_mem n i.val).choose_spec
lemma det_le (n:ℕ):(detAlg n).range≤(trAlg n).range:=by
  apply generated;intro i;simpa only [detAlg,aeval_X] using full_det n (i.val+1)
lemma change_surj (n:ℕ):Function.Surjective (changeVars n):=by
  intro x
  obtain ⟨y,hy⟩:=det_le n (show detAlg n x∈(detAlg n).range from ⟨x,rfl⟩)
  exact ⟨y,det_independent n (((DFunLike.congr_fun (commutes n) y)).trans hy)⟩
/-- The actual first N single traces are free generators, at all finite ranks. -/
theorem trace_independent (n:ℕ):Function.Injective (trAlg n):=by
  rw [←commutes]
  exact (det_independent n).comp (hopf (changeVars n).toRingHom (change_surj n))
theorem trace_cutoff (n k:ℕ):p n (k+1)∈(trAlg n).range:=det_le n (p_mem n k)
theorem all_traces (n:ℕ):Algebra.adjoin ℝ (Set.range (fun k=>p n (k+1)))=(trAlg n).range:=by
  apply le_antisymm
  · apply Algebra.adjoin_le;rintro _ ⟨k,rfl⟩;exact trace_cutoff ..
  · apply generated;intro i;simp only [trAlg,aeval_X]
    exact Algebra.subset_adjoin ⟨i.val,rfl⟩
def traceEquiv (n:ℕ):T n≃ₐ[ℝ](trAlg n).range:=AlgEquiv.ofInjective _ (trace_independent n)
/-- Testing within the gauge-trace sector already detects every relation. -/
theorem microscopic_free (n:ℕ) (a b:T n):
    (∀q:T n,paired (trAlg n (a-b)) (trAlg n q)=0) ↔ a=b:=by
  constructor
  · intro h
    by_contra hab
    exact (integrated_positive (show trAlg n (a-b)≠0 from fun hz=>hab
      (sub_eq_zero.mp (trace_independent n (hz.trans (map_zero _).symm))))).ne' (h (a-b))
  · rintro rfl q;simp [paired,pairedBC]
def kill (i:Fin N):T N→ₐ[ℝ]T N:=aeval fun j=>if j=i then 0 else X j
lemma kill_idem (i:Fin N):(kill i).comp (kill i)=kill i:=by
  apply MvPolynomial.algHom_ext;intro j;by_cases h:j=i <;> simp [kill,h]
/-- No trace of degree 1,...,N can be constructed from the other generators:
this rules out *all* multitrace decompositions, not just low-degree examples. -/
theorem single_primitive (i:Fin N):
    p N (i.val+1)∉((trAlg N).comp (kill i)).range:=by
  rintro ⟨q,h⟩
  have he:kill i q=X i:=trace_independent _ (h.trans (by simp [trAlg]))
  have hh:=DFunLike.congr_fun (kill_idem i) q
  change kill i (kill i q)=kill i q at hh
  rw [he] at hh
  exact X_ne_zero (R:=ℝ) i (by simpa [kill] using hh.symm)
def w (i:Fin N):ℕ:=i.val+1
abbrev Labels (n k:ℕ):={e:Fin n→₀ℕ // Finsupp.weight w e=k}
abbrev Parts (n k:ℕ):={q:Nat.Partition k // ∀a∈q.parts,a≤n}
lemma weight_sum (e:Fin N→₀ℕ):((Finsupp.toMultiset e).map w).sum=Finsupp.weight w e:=by
  induction e using Finsupp.induction_linear with
  | zero=>simp
  | add a b ha hb=>simp [ha,hb]
  | single i n=>
    simp [Finsupp.weight_single,Multiset.map_nsmul]
    induction n with
    | zero=>simp
    | succ n ih=>simp [succ_nsmul,ih,Nat.succ_mul]
def partsOf (n k:ℕ) (e:Labels n k):Parts n k:=
  ⟨⟨(Finsupp.toMultiset e.val).map w,by
      intro a ha;obtain ⟨i,_,rfl⟩:=Multiset.mem_map.mp ha;exact Nat.succ_pos _,
    (weight_sum _).trans e.property⟩,by
    intro a ha;obtain ⟨i,_,rfl⟩:=Multiset.mem_map.mp ha;exact i.isLt⟩
lemma parts_inj (n k:ℕ):Function.Injective (partsOf n k):=by
  intro x y h
  have e:=congrArg (fun q:Parts n k=>q.val.parts) h
  have hwi:Function.Injective (w:Fin n→ℕ):=fun a b h=>Fin.ext (Nat.succ.inj h)
  have he:=Multiset.map_injective hwi e
  apply Subtype.ext
  simpa using congrArg Multiset.toFinsupp he
lemma parts_surj (n k:ℕ):Function.Surjective (partsOf n k):=by
  intro q
  let ix:{a:ℕ // a∈q.val.parts}→Fin n:=fun a=>⟨a.val-1,by
    have hp:=q.val.parts_pos a.property;have hn:=q.property a.val a.property;omega⟩
  let m:=q.val.parts.attach.map ix
  have he:m.map w=q.val.parts:=by
    rw [show m=q.val.parts.attach.map ix from rfl,Multiset.map_map]
    have hi:w ∘ ix=Subtype.val:=by
      funext a;change a.val-1+1=a.val;have h:=q.val.parts_pos a.property;omega
    rw [hi,Multiset.attach_map_val]
  refine ⟨⟨m.toFinsupp,?_⟩,?_⟩
  · rw [←weight_sum,Multiset.toFinsupp_toMultiset,he,q.val.parts_sum]
  · apply Subtype.ext;apply Nat.Partition.ext
    simpa only [partsOf,Multiset.toFinsupp_toMultiset] using he
def partitionEquiv (n k:ℕ):Labels n k≃Parts n k:=Equiv.ofBijective _ ⟨parts_inj n k,parts_surj n k⟩
def grade (n k:ℕ):Submodule ℝ (P n):=
  (weightedHomogeneousSubmodule ℝ w k).map (trAlg n).toLinearMap
def gradeEquiv (n k:ℕ):weightedHomogeneousSubmodule ℝ (w:Fin n→ℕ) k≃ₗ[ℝ]grade n k:=
  Submodule.equivMapOfInjective _ (trace_independent n) _
def gradeBasis (n k:ℕ):Module.Basis (Labels n k) ℝ (grade n k):=by
  apply Module.Basis.map _ (gradeEquiv n k)
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact MvPolynomial.basisRestrictSupport ℝ {e:Fin n→₀ℕ | Finsupp.weight (w:Fin n→ℕ) e=k}
/-- Exact finite-N multitrace multiplicity: partitions of physical scalar degree
with every part at most N. No linear relation is lost to a microscopic null state. -/
theorem physical_hilbert (n k:ℕ):Module.finrank ℝ (grade n k)=Nat.card (Parts n k):=by
  rw [Module.finrank_eq_nat_card_basis (gradeBasis n k)]
  exact Nat.card_congr (partitionEquiv n k)
lemma raw_hom (n k:ℕ) (i j:Fin n):((generic n^k) i j).IsHomogeneous k:=by
  induction k generalizing i j with
  | zero=>rw [pow_zero,Matrix.one_apply];split_ifs
          · exact isHomogeneous_one _ ℝ
          · exact isHomogeneous_zero _ ℝ _
  | succ k ih=>rw [pow_succ,Matrix.mul_apply];apply IsHomogeneous.sum;intro l _
               exact (ih i l).mul (isHomogeneous_X ℝ (l,j))
lemma p_hom (n k:ℕ):(p n k).IsHomogeneous k:=by
  apply IsHomogeneous.sum;intro i _;exact raw_hom _ _ i i
lemma mono_hom (n:ℕ) (e:Fin n→₀ℕ) (c:ℝ):
    (trAlg n (monomial e c)).IsHomogeneous (Finsupp.weight w e):=by
  rw [trAlg,aeval_monomial]
  apply IsHomogeneous.C_mul
  change (∏i∈e.support,(p n (i.val+1))^(e i)).IsHomogeneous _
  have hh:=IsHomogeneous.prod e.support (fun i=>(p n (i.val+1))^(e i))
    (fun i=>w i*(e i)) (fun i _=>(p_hom n (i.val+1)).pow _)
  simpa [Finsupp.weight_apply,Finsupp.sum,mul_comm,smul_eq_mul] using hh
lemma carries_grade (n k:ℕ) {f:T n} (h:f.IsWeightedHomogeneous w k):
    (trAlg n f).IsHomogeneous k:=by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero=>rw [map_zero];exact isHomogeneous_zero _ _ _
  | add a b _ _ ha hb=>rw [map_add];exact ha.add hb
  | monomial e c eh=>exact eh ▸ mono_hom n e c
lemma component (n k:ℕ) (f:T n):
    homogeneousComponent k (trAlg n f)=trAlg n (weightedHomogeneousComponent w k f):=by
  rw [f.as_sum,map_sum,map_sum,map_sum,map_sum];apply sum_congr rfl;intro e _
  rw [homogeneousComponent_of_mem (mono_hom n e (f.coeff e)),
    weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w e (f.coeff e) rfl)]
  split_ifs <;> simp
/-- No hidden field-degree assumption: this is the intersection of the actual
homogeneous matrix polynomials with the entire trace-generated algebra. -/
theorem intrinsic_grade (n k:ℕ) (f:P n):
    f∈grade n k ↔ f∈(trAlg n).range ∧ f.IsHomogeneous k:=by
  constructor
  · rintro ⟨p,hp,rfl⟩;exact ⟨⟨p,rfl⟩,carries_grade n k hp⟩
  · rintro ⟨⟨p,rfl⟩,hp⟩
    refine ⟨weightedHomogeneousComponent w k p,?_,?_⟩
    · exact weightedHomogeneousComponent_mem _ _ _
    · exact (component n k p).symm.trans (homogeneousComponent_eq_self hp)
/-- Every nonzero counted class is an actual non-null spin-k/2 highest weight,
not merely a label assigned to a formal polynomial variable. -/
theorem physical_multiplet {n k:ℕ} (z:Config n) {f:P n} (hf:f∈grade n k) (hn:f≠0):
    W z f≠0 ∧ br (cartan z) (W z f)=(k:ℝ) • W z f ∧
    br (current z (1,0)) (W z f)=0:=by
  have hh:=((intrinsic_grade n k f).mp hf).2
  refine ⟨operator_nonzero z hn,?_⟩
  unfold W;rw [map_sum,map_sum,Finset.smul_sum]
  constructor
  · apply sum_congr rfl;intro e he
    have deg:e.degree=k:=by by_contra h;exact mem_support_iff.mp he (hh.coeff_eq_zero h)
    rw [map_smul,(words_grade z (spine e)).1,spine_len,deg];exact smul_comm _ _ _
  · apply sum_eq_zero;intro e _;rw [map_smul,(words_grade z (spine e)).2,smul_zero]
lemma stable_count {n k:ℕ} (h:k≤n):Module.finrank ℝ (grade n k)=Nat.card (Nat.Partition k):=by
  rw [physical_hilbert];apply Nat.card_congr
  exact {toFun:=Subtype.val,invFun:=fun q=>⟨q,fun _ ha=>(Nat.Partition.le_of_mem_parts ha).trans h⟩,
         left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
lemma weight_bound (e:Fin N→₀ℕ):Finsupp.weight w e≤e.degree*N:=by
  rw [Finsupp.weight_eq_sum,Finsupp.degree_eq_sum,Finset.sum_mul]
  exact sum_le_sum fun i _=>Nat.mul_le_mul_left _ (show w i≤N from i.isLt)
/-- Above the rank every genuine single trace reduces *only* to products of at
least two of the low traces. The homogeneous expansion is unique. -/
theorem multitrace_exclusion {n k:ℕ} (hk:n<k):
    ∃! q:T n,trAlg n q=p n k ∧ q.IsWeightedHomogeneous w k ∧
      ∀e∈q.support,2≤e.degree:=by
  have hk':0<k:=by omega
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk'.ne'
  obtain ⟨q,hq,he⟩:=((intrinsic_grade n (j+1) _).mpr ⟨trace_cutoff n j,p_hom ..⟩)
  refine ⟨q,⟨he,hq,?_⟩,fun t ht=>trace_independent n (ht.1.trans he.symm)⟩
  intro e hes
  have ew:Finsupp.weight w e=j+1:=hq (mem_support_iff.mp hes)
  have hb:=weight_bound e
  by_contra hl
  have ll:e.degree*n≤1*n:=Nat.mul_le_mul_right _ (by omega)
  omega
lemma swap_p (n k:ℕ):rename Prod.swap (p n k)=p n k:=by
  change (rename Prod.swap: P n→ₐ[ℝ]P n).toRingHom (((generic n)^k).trace)=_
  rw [map_tracePower]
  have he:(generic n).map (rename Prod.swap:P n→ₐ[ℝ]P n).toRingHom=(generic n).transpose:=by
    apply Matrix.ext;intro i j;simp [generic]
  rw [he,←Matrix.transpose_pow,Matrix.trace_transpose];rfl
theorem trace_transpose (n:ℕ) {f:P n} (hf:f∈(trAlg n).range):rename Prod.swap f=f:=by
  obtain ⟨q,rfl⟩:=hf
  have h:(rename Prod.swap).comp (trAlg n)=trAlg n:=by
    apply MvPolynomial.algHom_ext;intro i;simp [trAlg,swap_p]
  exact DFunLike.congr_fun h q
def atMat {R:Type*} [CommRing R] [Algebra ℝ R] (A:Mat N R):P N→ₐ[ℝ]R:=
  aeval fun c:Color N=>A c.1 c.2
lemma at_p {R:Type*} [CommRing R] [Algebra ℝ R] (A:Mat N R) (k:ℕ):
    atMat A (p N k)=(A^k).trace:=by
  change (atMat A).toRingHom (((generic N)^k).trace)=_;rw [map_tracePower]
  congr 2;apply Matrix.ext;intro i j;simp [generic,atMat]
lemma conj_pow {R:Type*} [CommRing R] (A:Mat N R) (g:(Mat N R)ˣ) (k:ℕ):
    ((g:Mat N R)*A*(↑g⁻¹:Mat N R))^k=(g:Mat N R)*A^k*(↑g⁻¹:Mat N R):=by
  induction k with
  | zero=>simp
  | succ k ih=>rw [pow_succ,ih,pow_succ];simp [mul_assoc]
theorem gauge_invariant {R:Type*} [CommRing R] [Algebra ℝ R] (A:Mat N R) (g:(Mat N R)ˣ)
    {f:P N} (hf:f∈(trAlg N).range):
    atMat ((g:Mat N R)*A*(↑g⁻¹:Mat N R)) f=atMat A f:=by
  obtain ⟨q,rfl⟩:=hf
  have h:(atMat ((g:Mat N R)*A*(↑g⁻¹:Mat N R))).comp (trAlg N)=(atMat A).comp (trAlg N):=by
    apply MvPolynomial.algHom_ext;intro i;simp only [AlgHom.comp_apply,trAlg,aeval_X,at_p,conj_pow,Matrix.trace_units_conj]
  exact DFunLike.congr_fun h q
theorem literal_trace (z:Config N) (k:ℕ):
    W z (p N k)=(((siteMatrix z)^k).trace:singleSite z):=by
  rw [W_lift];change ((siteEval z (p N k):singleSite z):Op N)=_
  apply congrArg (fun v:singleSite z=>(v:Op N))
  unfold p;rw [AddMonoidHom.map_trace]
  change (((generic N^k).map (siteEval z).toRingHom)).trace=_
  rw [Matrix.map_pow];congr 2;apply Matrix.ext;intro i j;simp [generic,siteEval,siteMatrix]
#print axioms multitrace_exclusion
#print axioms microscopic_free
#print axioms physical_hilbert
#print axioms physical_multiplet
#print axioms literal_trace
end
end AdS4CFT3.M2TraceExclusion

