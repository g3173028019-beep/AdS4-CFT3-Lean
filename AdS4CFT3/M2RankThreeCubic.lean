import AdS4CFT3.M2FiniteCenter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! # Rank-three interacting cubic two-point function
Computes the localized Fischer norm from the actual 21 monomials of the
centered adjoint trace. Coordinates at the second end are reversed in color.
The signed one-dimensional tensor convention is not a positive Gram. -/
namespace AdS4CFT3.M2RankThreeCubic
noncomputable section
open M2MatrixWard M2CubicPrimitive M2FiniteCenter MvPolynomial AddMonoidAlgebra Finset
open scoped BigOperators
abbrev Shape:=Color 3×Color 3×Color 3
abbrev Term:=Shape×ℤ
def labels:List Term:=[
  (((0,0),(0,0),(0,0)),2),
  (((0,0),(0,0),(1,1)),(-3)),
  (((0,0),(0,0),(2,2)),(-3)),
  (((0,0),(0,1),(1,0)),9),
  (((0,0),(0,2),(2,0)),9),
  (((0,0),(1,1),(1,1)),(-3)),
  (((0,0),(1,1),(2,2)),12),
  (((0,0),(1,2),(2,1)),(-18)),
  (((0,0),(2,2),(2,2)),(-3)),
  (((0,1),(1,0),(1,1)),9),
  (((0,1),(1,0),(2,2)),(-18)),
  (((0,1),(1,2),(2,0)),27),
  (((0,2),(1,0),(2,1)),27),
  (((0,2),(1,1),(2,0)),(-18)),
  (((0,2),(2,0),(2,2)),9),
  (((1,1),(1,1),(1,1)),2),
  (((1,1),(1,1),(2,2)),(-3)),
  (((1,1),(1,2),(2,1)),9),
  (((1,1),(2,2),(2,2)),(-3)),
  (((1,2),(2,1),(2,2)),9),
  (((2,2),(2,2),(2,2)),2)]
def occ (s:Shape):Index 3:=Finsupp.single s.1 1+Finsupp.single s.2.1 1+Finsupp.single s.2.2 1
def coeffT (t:Term):ℝ:=t.2/9
def polyT (t:Term):P 3:=C (coeffT t)*X t.1.1*X t.1.2.1*X t.1.2.2
def poly (l:List Term):P 3:=(l.map polyT).sum
lemma term_mono (t:Term):polyT t=monomial (occ t.1) (coeffT t):=by
  simp [polyT,occ,X,C_mul_monomial,monomial_mul_monomial]
set_option maxHeartbeats 1200000 in
lemma literal:primitive 3=poly labels:=by
  change rel 3 3=_
  rw [rel_raw];apply MvPolynomial.funext;intro v
  norm_num [poly,labels,polyT,coeffT,scalar,M2TraceExclusion.p,generic,Matrix.trace,Matrix.diag,
    Finset.sum_range_succ,Fin.sum_univ_succ,pow_succ,Matrix.mul_apply,Matrix.one_apply,algebraMap_eq] <;> ring
def num (c:Color 3):ℕ:=3*c.1.val+c.2.val
def signature (s:Shape):ℕ:=4^(num s.1)+4^(num s.2.1)+4^(num s.2.2)
lemma occ_key {s t:Shape} (h:occ s=occ t):signature s=signature t:=by
  let L:Index 3→ₗ[ℕ]ℕ:=Finsupp.linearCombination ℕ (fun c:Color 3=>4^(num c))
  have h':=congrArg L h;simpa [L,occ,signature] using h'
lemma unique_occ:labels.Pairwise (fun s t=>occ s.1≠occ t.1):=by
  have h:labels.Pairwise (fun s t=>signature s.1≠signature t.1):=by decide +kernel
  exact h.imp (fun {_ _} hn he=>hn (occ_key he))
lemma term_coeff (e:Index 3) (t:Term):(polyT t).coeff e=if occ t.1=e then coeffT t else 0:=by
  rw [term_mono,coeff_monomial];simp only [eq_comm]
lemma zero_off (l:List Term) (e:Index 3) (h:∀t∈l,occ t.1≠e):(poly l).coeff e=0:=by
  induction l with
  | nil=>simp [poly]
  | cons t l ih=>
    change (polyT t+poly l).coeff e=0
    rw [coeff_add,Finsupp.add_apply,term_coeff,if_neg (h _ (by simp)),zero_add];exact ih (fun a ha=>h a (by simp [ha]))
lemma read_coef (l:List Term) (h:l.Pairwise (fun s t=>occ s.1≠occ t.1)) (t:Term) (ht:t∈l):
    (poly l).coeff (occ t.1)=coeffT t:=by
  induction l with
  | nil=>simp at ht
  | cons a l ih=>
    obtain ⟨ha,hl⟩:=List.pairwise_cons.mp h
    rcases List.mem_cons.mp ht with rfl|ht
    · change (polyT t+poly l).coeff (occ t.1)=_
      rw [coeff_add,Finsupp.add_apply,term_coeff,if_pos rfl,zero_off l _ (fun b hb=>(ha b hb).symm),add_zero]
    · change (polyT a+poly l).coeff (occ t.1)=_
      rw [coeff_add,Finsupp.add_apply,term_coeff,if_neg (ha t ht),zero_add,ih hl ht]
def score (z:Config 3) (g:P 3):P 3→ₗ[ℝ]ℝ:=
  (Finsupp.linearCombination ℝ (fun e:Index 3=>g.coeff e*mass z e)).comp (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap
lemma score_eq (z:Config 3) (f g:P 3):ev z (pairedBC f g)=score z g f:=by
  rw [fischer];simp [score,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,mul_assoc];rfl
lemma score_term (z:Config 3) (g:P 3) (t:Term):
    score z g (polyT t)=coeffT t*(g.coeff (occ t.1)*mass z (occ t.1)):=by
  rw [term_mono];change Finsupp.linearCombination ℝ (fun e:Index 3=>g.coeff e*mass z e) (Finsupp.single (occ t.1) (coeffT t))=_
  simp [smul_eq_mul]
def k (z:Config 3) (c:Color 3):ℝ:=K z (up c)
lemma mass_three (z:Config 3) (s:Shape):mass z (occ s)=
    k z s.1*k z s.2.1*k z s.2.2*
      ((if s.1=s.2.1 then 1 else 0)+1)*
      ((if s.1=s.2.2 then 1 else 0)+(if s.2.1=s.2.2 then 1 else 0)+1):=by
  have hh:mass z (Finsupp.single s.1 1)=k z s.1:=by simpa [k,mass_zero] using mass_step z (0:Index 3) s.1
  unfold occ;rw [mass_step,mass_step,hh]
  by_cases h:s.1=s.2.1 <;> by_cases j:s.1=s.2.2 <;> by_cases l:s.2.1=s.2.2 <;>
    simp_all [k,Finsupp.single_apply,eq_comm] <;>ring
lemma kd (z:Config 3) (i:Fin 3):k z (i,i)=1:=by simp [k,K,up,field,M2RankTwoMoments.H]
def pairK (z:Config 3) (i j:Fin 3):ℝ:=k z (i,j)*k z (j,i)
def triK (z:Config 3) (i j l:Fin 3):ℝ:=k z (i,j)*k z (j,l)*k z (l,i)
theorem fixed_cycles (z:Config 3):ev z (pairedBC (primitive 3) (primitive 3))=
    4+6*(pairK z 0 1+pairK z 0 2+pairK z 1 2)+9*(triK z 0 1 2+triK z 0 2 1):=by
  rw [score_eq,literal];change score z (poly labels) (labels.map polyT).sum=_
  rw [map_list_sum,List.map_map]
  have h: (labels.map ((score z (poly labels)) ∘ polyT))=
      labels.map (fun t=>coeffT t*(coeffT t*mass z (occ t.1))):=by
    apply List.map_congr_left;intro t ht
    rw [Function.comp_apply,score_term,read_coef labels unique_occ t ht]
  rw [h];simp only [mass_three]
  norm_num [labels,coeffT,pairK,triK,kd] <;>ring
open Real
def arg (z:Config 3) (i j:Fin 3):ℝ:=Real.pi*(z i-z j)
def sechG (z:Config 3) (i j:Fin 3):ℝ:=(Real.cosh (arg z i j))⁻¹
lemma sech_swap (z:Config 3) (i j:Fin 3):sechG z j i=sechG z i j:=by
  have h:arg z j i= -arg z i j:=by unfold arg;ring
  simp [sechG,h]
lemma cand (z:Config 3) (i j:Fin 3):k z (i,j)=Real.exp (arg z i j)*sechG z i j:=by
  change 1+Real.tanh (arg z i j)=_
  rw [sechG,Real.tanh_eq_sinh_div_cosh];field_simp [ne_of_gt (Real.cosh_pos (arg z i j))]
  rw [Real.cosh_eq,Real.sinh_eq];ring
lemma pair_sech (z:Config 3) (i j:Fin 3):pairK z i j=(sechG z i j)^2:=by
  rw [pairK,cand,cand,sech_swap z i j]
  have h:arg z i j+arg z j i=0:=by unfold arg;ring
  have he:=congrArg Real.exp h;rw [Real.exp_add,Real.exp_zero] at he
  linear_combination (sechG z i j)^2*he
lemma tri_sech (z:Config 3) (i j l:Fin 3):triK z i j l=sechG z i j*sechG z j l*sechG z l i:=by
  simp only [triK,cand]
  have h:arg z i j+arg z j l+arg z l i=0:=by unfold arg;ring
  have he:=congrArg Real.exp h;rw [Real.exp_add,Real.exp_add,Real.exp_zero] at he
  linear_combination (sechG z i j*sechG z j l*sechG z l i)*he
def radial (z:Config 3):ℝ:=4+6*((sechG z 0 1)^2+(sechG z 0 2)^2+(sechG z 1 2)^2)+
  18*sechG z 0 1*sechG z 0 2*sechG z 1 2
theorem fixed_radial (z:Config 3):ev z (pairedBC (primitive 3) (primitive 3))=radial z:=by
  rw [fixed_cycles];simp only [radial,pair_sech,tri_sech]
  rw [sech_swap z 0 2,sech_swap z 1 2,sech_swap z 0 1];ring
theorem exact_average:paired (primitive 3) (primitive 3)=
    (∫x:Config 3,QuantumGas.minor 1 x*radial (coord x))/den 3:=by
  change (∫x:Config 3,QuantumGas.minor 1 x*ev (coord x) (pairedBC (primitive 3) (primitive 3)))/_=_
  simp_rw [fixed_radial]
lemma radial_bounds (z:Config 3):4<radial z ∧ radial z≤40:=by
  have pos (i j:Fin 3):0<sechG z i j:=inv_pos.mpr (Real.cosh_pos _)
  have le (i j:Fin 3):sechG z i j≤1:=(inv_le_one₀ (Real.cosh_pos _)).mpr (Real.one_le_cosh _)
  have h (i j:Fin 3):(sechG z i j)^2≤1:=pow_le_one₀ (pos i j).le (le i j)
  have h3:sechG z 0 1*sechG z 0 2*sechG z 1 2≤1:=
    mul_le_one₀ (mul_le_one₀ (le 0 1) (pos 0 2).le (le 0 2)) (pos 1 2).le (le 1 2)
  unfold radial
  constructor
  · have hp:=mul_pos (mul_pos (pos 0 1) (pos 0 2)) (pos 1 2)
    nlinarith [sq_nonneg (sechG z 0 1),sq_nonneg (sechG z 0 2),sq_nonneg (sechG z 1 2)]
  · linarith [h 0 1,h 0 2,h 1 2]
#print axioms literal
#print axioms fixed_radial
#print axioms exact_average
end
end AdS4CFT3.M2RankThreeCubic

