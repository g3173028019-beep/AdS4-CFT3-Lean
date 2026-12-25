import AdS4CFT3.MellinMixedKKAtomicSaturation
/-!
# The three admissible optical Gaussian nodes and their positive weights

The cubic follows from the six-charge moments; the three physical
nodes need no floating-point root solver or assumed quartic formula.
The intermediate-value theorem isolates each root in a disjoint
rational interval. A single exact quadrature integrates 1,u,u² and
then the cubic relation upgrades it to degree five.
-/
namespace AdS4CFT3.MellinMixedKKGaussianNodes
open Set Finset Real
open MellinMixedKKSixMomentHermite (gauss moments signed_gauss)
open MellinMixedKKAtomicSaturation (Rule)
noncomputable section

structure Roots where
  a:ℝ
  b:ℝ
  c:ℝ
  ar:gauss a=0
  br:gauss b=0
  cr:gauss c=0
  abox:a∈Icc (528/1000:ℝ) (529/1000)
  bbox:b∈Icc (718/1000:ℝ) (719/1000)
  cbox:c∈Icc (934/1000:ℝ) (935/1000)

theorem isolated:Nonempty Roots:=by
  have cont:Continuous gauss:=by unfold gauss;fun_prop
  obtain ⟨a,A,ea⟩:=intermediate_value_Icc (show (528/1000:ℝ)≤529/1000 by norm_num) cont.continuousOn
    (show 0∈Icc (gauss (528/1000)) (gauss (529/1000)) by constructor <;> norm_num [gauss])
  obtain ⟨b,B,eb⟩:=intermediate_value_Icc' (show (718/1000:ℝ)≤719/1000 by norm_num) cont.continuousOn
    (show 0∈Icc (gauss (719/1000)) (gauss (718/1000)) by constructor <;> norm_num [gauss])
  obtain ⟨c,C,ec⟩:=intermediate_value_Icc (show (934/1000:ℝ)≤935/1000 by norm_num) cont.continuousOn
    (show 0∈Icc (gauss (934/1000)) (gauss (935/1000)) by constructor <;> norm_num [gauss])
  exact ⟨⟨a,b,c,ea,eb,ec,A,B,C⟩⟩

def coeff (b c:ℝ):ℝ:=7/15-2*(b+c)/3+b*c
def quadrature (a b c:ℝ):ℝ:=coeff b c/((a-b)*(a-c))

namespace Roots
variable (r:Roots)
def nodes:Fin 3→ℝ:=![r.a,r.b,r.c]
def weights:Fin 3→ℝ:=![quadrature r.a r.b r.c,quadrature r.b r.a r.c,quadrature r.c r.a r.b]
def moment (j:ℕ):ℝ:=∑i,r.weights i*r.nodes i^j

theorem order:r.a<r.b ∧ r.b<r.c:=⟨by linarith [r.abox.2,r.bbox.1],by linarith [r.bbox.2,r.cbox.1]⟩

theorem supported (i:Fin 3):r.nodes i∈Icc (1/2:ℝ) 1 :=by
  have A:=r.abox;have B:=r.bbox;have C:=r.cbox
  fin_cases i <;> simp [nodes] <;> constructor <;> linarith [A.1,A.2,B.1,B.2,C.1,C.2]

theorem signs:0<coeff r.b r.c ∧ coeff r.a r.c<0 ∧ 0<coeff r.a r.b :=by
  obtain ⟨al,ah⟩:=r.abox;obtain ⟨bl,bh⟩:=r.bbox;obtain ⟨cl,ch⟩:=r.cbox
  have A:=mul_le_mul bl cl (by norm_num : (0:ℝ)≤934/1000) (by linarith:0≤r.b)
  have B:=mul_le_mul ah ch (by linarith:0≤r.c) (by norm_num : (0:ℝ)≤529/1000)
  have C:=mul_le_mul al bl (by norm_num : (0:ℝ)≤718/1000) (by linarith:0≤r.a)
  unfold coeff;constructor
  · nlinarith only [A,bh,ch]
  · constructor
    · nlinarith only [B,al,cl]
    · nlinarith only [C,ah,bh]

theorem positive (i:Fin 3):0<r.weights i:=by
  obtain ⟨ab,bc⟩:=r.order
  have ac:=ab.trans bc
  obtain ⟨A,B,C⟩:=r.signs
  fin_cases i
  · exact div_pos A (mul_pos_of_neg_of_neg (sub_neg.mpr ab) (sub_neg.mpr ac))
  · exact div_pos_of_neg_of_neg B (mul_neg_of_pos_of_neg (sub_pos.mpr ab) (sub_neg.mpr bc))
  · exact div_pos C (mul_pos (sub_pos.mpr ac) (sub_pos.mpr bc))

theorem low:r.moment 0=1 ∧ r.moment 1=2/3 ∧ r.moment 2=7/15 :=by
  obtain ⟨ab,bc⟩:=r.order;have ac:=ab.trans bc
  have e:=sub_ne_zero.mpr ab.ne;have f:=sub_ne_zero.mpr bc.ne;have g:=sub_ne_zero.mpr ac.ne
  have e':=sub_ne_zero.mpr ab.ne';have f':=sub_ne_zero.mpr bc.ne';have g':=sub_ne_zero.mpr ac.ne'
  constructor
  all_goals try constructor
  all_goals norm_num [moment,nodes,weights,Fin.sum_univ_succ,quadrature,coeff]
  all_goals field_simp [e,f,g,e',f',g'] <;> ring

theorem node_root (i:Fin 3):gauss (r.nodes i)=0:=by
  fin_cases i <;> first | exact r.ar | exact r.br | exact r.cr

theorem recurrence (j:ℕ):231*r.moment (j+3)=504*r.moment (j+2)-357*r.moment (j+1)+82*r.moment j :=by
  unfold moment
  simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  have R:=r.node_root i
  unfold gauss at R
  simp only [pow_add,pow_one]
  linear_combination r.weights i*(r.nodes i)^j*R

theorem exact_six (j:ℕ) (small:j≤5):r.moment j=moments j :=by
  obtain ⟨z,a,b⟩:=r.low
  have u:=r.recurrence 0;have v:=r.recurrence 1;have w:=r.recurrence 2
  norm_num at u v w
  rcases j with _|_|_|_|_|_|j
  all_goals first | assumption | omega | (norm_num [moments];linarith only [u,v,w,z,a,b])

def rule:Rule 3:=⟨r.nodes,r.weights,r.positive,r.supported,r.exact_six⟩

theorem extremal {x:ℝ} (hx:0<x) (hu:x≤1):
    MellinMixedKKSixMomentAngularEnvelope.signal r.nodes r.rule.law x=MellinMixedKKSixMomentHermite.lower x :=
  r.rule.lower_law (fun i=>by rw [signed_gauss,show r.rule.node i=r.nodes i by rfl,r.node_root];norm_num) hx hu
end Roots

#print axioms isolated
#print axioms Roots.extremal
end
end AdS4CFT3.MellinMixedKKGaussianNodes
