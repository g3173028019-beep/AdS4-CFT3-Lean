import AdS4CFT3.S3EigenfunctionSynthesis
/-! # Polynomial eigensections for the genuine round-sphere differential operators
The spectral diagonalizations here are transported through the differential
intertwiner, rather than interpreted as eigenfunctions by definition. -/
noncomputable section
namespace AdS4CFT3.OneLoop.S3Synthesis
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.Angular AdS4CFT3.OneLoop.MatrixModes
open AdS4CFT3.OneLoop.S3Skew Matrix Complex MvPolynomial
def polyOrb (t:ℂ) (r s:ℕ) : MP :=
  let x:Fin 4→MP:=fun i=>MvPolynomial.X i
  let a:=pauli (MvPolynomial.C I) x
  (a 0+MvPolynomial.C t*a 2)^r*(a 1+MvPolynomial.C t*a 3)^s
private theorem orb_value (t:ℂ) (r s:ℕ) (q:H) : ambient (polyOrb t r s) q=mode 1 t r s q := by
  have af (z w:ℂ) : aCL z w q=z*((q.re:ℂ)-I*q.imK)+w*(-I*q.imI+q.imJ):=rfl
  have bf (z w:ℂ) : bCL z w q=z*(-I*q.imI-q.imJ)+w*((q.re:ℂ)+I*q.imK):=rfl
  simp [ambient,polyOrb,pauli,coordinate,mode,af,bf]
def pyPoly {l:ℕ} (m r:Fin (l+1)) : MP :=
  ∑i:Fin (l+1),MvPolynomial.C (weight l m.val i)*polyOrb (node i) r.val (l-r.val)
theorem py_value {l:ℕ} (m r:Fin (l+1)) : ambient (pyPoly m r)=physicalY m r := by
  funext q;unfold pyPoly physicalY weighted
  change eval _ (∑i:Fin (l+1),_) = _
  simp only [map_sum,map_mul,eval_C];change (∑i:Fin (l+1),weight l m.val i*ambient (polyOrb (node i) r.val (l-r.val)) q)=_
  simp only [orb_value];rfl
def polyF {n l:ℕ} (B:Fin n→Fin n→ℂ) (m:Fin (l+1)) (v:Ix n l→ℂ) (k:Fin n):MP :=
  ∑b:Ix n l,MvPolynomial.C (v b*B b.1 k)*pyPoly m b.2
theorem polyF_value {n l:ℕ} (B:Fin n→Fin n→ℂ) (m:Fin (l+1)) (v:Ix n l→ℂ) :
    (fun k=>ambient (polyF B m v k))=field B m v := by
  funext k q;unfold polyF field column
  change eval _ (∑b:Ix n l,_) = _
  simp only [map_sum,map_mul,eval_C];change (∑b:Ix n l,v b*B b.1 k*ambient (pyPoly m b.2) q)=_
  simp only [py_value,mul_assoc]
/-- Round-polynomial section with specified eigenvalue for the actual ambient
real Fréchet differential operator, tested on the unit sphere. -/
def atFrequency {n:ℕ} (T:Op n) (a:ℝ) : Set (CFld n) :=
  {u | ∃p:Fin n→MP, u=(fun k=>restr (p k)) ∧
    ∀q:S3,∀k,T (fun j=>ambient (p j)) q.val k=(a:ℂ)*u k q}
def eigenSpan {n:ℕ} (T:Op n) (S:Set ℝ) : Submodule ℂ (CFld n) :=
  Submodule.span ℂ {u | ∃ a∈S,u∈atFrequency T a}
def synth {n l:ℕ} (B:Fin n→Fin n→ℂ) (m:Fin (l+1)) : (Ix n l→ℂ)→ₗ[ℂ]CFld n where
  toFun:=continuousField B m
  map_add' v w:=by funext k;ext q;simp [continuousField,add_mul,Finset.sum_add_distrib]
  map_smul' a v:=by funext k;simp [continuousField,Finset.smul_sum,smul_smul,mul_assoc]
theorem synthesized_eigen {n l:ℕ} {T:Op n} {B:Fin n→Fin n→ℂ} {A:Matrix (Ix n l) (Ix n l) ℂ}
    (hT:opLinear T) (hA:columnLaw T B A) (m:Fin (l+1)) {v:Ix n l→ℂ} {a:ℝ}
    (hv:A*ᵥv=(a:ℂ) • v) : synth B m v∈atFrequency T a := by
  refine ⟨polyF B m v,?_,?_⟩
  · funext k;ext q
    change continuousField B m v k q=restr (polyF B m v k) q
    rw [restriction,←field_restrict]
    exact (congrFun (congrFun (polyF_value B m v) k) q.val).symm
  · intro q k
    rw [polyF_value,field_intertwines hT hA m v (mem_sphere_zero_iff_norm.mp q.property),hv,field_restrict]
    exact congrArg (fun f:CFld n=>f k q) ((synth B m).map_smul (a:ℂ) v)
theorem eigenbasis_range {n l:ℕ} (T:Op n) (B:Fin n→Fin n→ℂ) (A:Matrix (Ix n l) (Ix n l) ℂ)
    (hT:opLinear T) (hA:columnLaw T B A) (S:Set ℝ)
    (U:(Matrix (Ix n l) (Ix n l) ℂ)ˣ) (e:Ix n l→ℝ)
    (hU:A=U.val*diagonal (fun i=>(e i:ℂ))*U.inv) (hm:∀i,e i∈S)
    (m:Fin (l+1)) (v:Ix n l→ℂ) : synth B m v∈eigenSpan T S := by
  have hAU:A*U.val=U.val*diagonal (fun i=>(e i:ℂ)):=by rw [hU];simp [mul_assoc]
  have hcol (i:Ix n l) : A*ᵥ(U.val.col i)=(e i:ℂ) • U.val.col i:=by
    funext j
    have hh:=congrArg (fun M:Matrix _ _ ℂ=>M j i) hAU
    change (A*U.val) j i=(U.val*diagonal (fun i=>(e i:ℂ))) j i at hh
    rw [Matrix.mul_diagonal,Matrix.mul_apply] at hh
    simpa only [mulVec,dotProduct,col,transpose_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using hh
  have good (i:Ix n l) : synth B m (U.val.col i)∈eigenSpan T S:=
    Submodule.subset_span ⟨e i,hm i,synthesized_eigen hT hA m (hcol i)⟩
  let x:=U.inv*ᵥv
  have sumcol : (∑i,x i • U.val.col i)=v := by
    calc
      _ = U.val*ᵥx := by funext j;simp [mulVec,dotProduct,col,sum_apply,mul_comm]
      _ = _ := by simp [x,mulVec_mulVec]
  rw [←sumcol,map_sum]
  exact (eigenSpan T S).sum_mem (fun i _=>by rw [map_smul];exact (eigenSpan T S).smul_mem _ (good i))
def diracFreq : Set ℝ := {a|∃l:ℕ,(a:ℂ)∈dSpectrum l}
def curlFreq : Set ℝ := {a|∃l:ℕ,(a:ℂ)∈cSpectrum l}
theorem dirac_synthesis_mem {l:ℕ} (m:Fin (l+1)) (v:Ix 2 l→ℂ) :
    synth stdB m v∈eigenSpan DO diracFreq := by
  obtain ⟨U,e,h,hm⟩:=dirac_full_block l
  apply eigenbasis_range DO stdB _ dirac_linear (dirac_column l) _ U e h _ m v
  intro i;refine ⟨l,?_⟩;rw [←hm];apply Multiset.mem_map.mpr;exact ⟨i,by simp,rfl⟩
theorem curl_synthesis_mem {l:ℕ} (m:Fin (l+1)) (v:Ix 3 l→ℂ) :
    synth vectorBasis m v∈eigenSpan CO curlFreq := by
  obtain ⟨U,e,h,hm⟩:=curl_full_block l
  apply eigenbasis_range CO vectorBasis _ curl_linear (curl_column l) _ U e h _ m v
  intro i;refine ⟨l,?_⟩;rw [←hm];apply Multiset.mem_map.mpr;exact ⟨i,by simp,rfl⟩
#print axioms dirac_synthesis_mem
#print axioms curl_synthesis_mem
end AdS4CFT3.OneLoop.S3Synthesis
