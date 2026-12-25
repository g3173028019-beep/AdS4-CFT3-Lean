import AdS4CFT3.M2OddGapFourier
/-! # Every oriented finite-rank three-brane gap triangle, including temporal signs -/
namespace AdS4CFT3.M2OrderedGapMoments
noncomputable section
open Real MeasureTheory M2RankThreeFourier M2RankThreeMeasure M2RankThreeMixed M2RankThreeIntegral
open M2QuinticTransform M2RationalJets M2GapFourierAll M2OddGapFourier M2ThreeGapMoments
open scoped BigOperators
abbrev Mode:=Bool×ℕ
def legM (d:Mode):ℝ→ℝ:=if d.1 then oddLeg d.2 else leg d.2
def signM (d:Mode):ℝ:=if d.1 then -1 else 1
@[fun_prop] lemma contM (d:Mode):Continuous (legM d):=by unfold legM oddLeg;split <;>fun_prop
lemma intM (d:Mode):Integrable (legM d):=by
  unfold legM;split
  · apply (lint d.2).norm.mono' ((tanh_cont.mul (lcont d.2)).aestronglyMeasurable)
    exact .of_forall fun x=>by change ‖Real.tanh x*leg d.2 x‖≤‖leg d.2 x‖;rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (bounded_tanh _)
  · exact lint _
lemma boundM (d:Mode) (x:ℝ):‖legM d x‖≤1:=by
  unfold legM;split
  · rw [oddLeg,norm_mul];exact mul_le_one₀ (bounded_tanh _) (norm_nonneg _) (lbound _ _)
  · exact lbound _ _
lemma reflectM (d:Mode) (x:ℝ):legM d (-x)=signM d*legM d x:=by
  rcases d with ⟨b,n⟩;cases b <;>simp [legM,signM,oddLeg,leven,Real.tanh_neg]
def tuple (a b c:Mode) (p:ℝ×ℝ):ℝ:=legM a p.1*legM b p.2*legM c (p.1+p.2)
def val (a b c:Mode):ℝ:=Tri (legM a) (legM b) (legM c)
lemma continuous_tuple (a b c:Mode):Continuous (tuple a b c):=by unfold tuple;fun_prop
lemma swapM (a b c:Mode):val a b c=val b a c:=by
  let F:=tuple b a c
  have hm:MeasurePreserving (Prod.swap:ℝ×ℝ→ℝ×ℝ) ((volume:Measure ℝ).prod volume) ((volume:Measure ℝ).prod volume):=Measure.measurePreserving_swap
  have hh:=integral_map (μ:=(volume:Measure ℝ).prod volume) hm.measurable.aemeasurable (continuous_tuple b a c).aestronglyMeasurable
  rw [hm.map_eq] at hh
  calc _=∫p:ℝ×ℝ,F p.swap:=by unfold val Tri;apply integral_congr_ae;exact .of_forall fun p=>by dsimp [F,tuple];rw [add_comm p.2];ring
       _=_:=hh.symm
lemma rotateM (a b c:Mode):signM b*val b c a=val a b c:=by
  let F:=tuple a b c
  have hm:=measurePreserving_add_prod_neg_right (volume:Measure ℝ) volume
  have hh:=integral_map (μ:=(volume:Measure ℝ).prod volume) hm.measurable.aemeasurable (continuous_tuple a b c).aestronglyMeasurable
  rw [hm.map_eq] at hh
  calc _=∫p:ℝ×ℝ,F (p.1+p.2,-p.1):=by
        unfold val Tri;rw [←integral_const_mul];apply integral_congr_ae;exact .of_forall fun p=>by
          dsimp [F,tuple];rw [reflectM,show p.1+p.2+-p.1=p.2 by ring];ring
       _=_:=hh.symm
lemma odd_zero (a b c:Mode) (hs:signM a*signM b*signM c= -1):val a b c=0:=by
  let F:=tuple a b c
  have hh:=integral_neg_eq_self F (volume:Measure (ℝ×ℝ))
  have eq (p:ℝ×ℝ):F (-p)= -F p:=by
    change legM a (-p.1)*legM b (-p.2)*legM c (-p.1+-p.2)=_
    rw [←neg_add,reflectM,reflectM,reflectM]
    change _= -(legM a _*legM b _*legM c _)
    calc _=(signM a*signM b*signM c)*(legM a p.1*legM b p.2*legM c (p.1+p.2)):=by ring
         _=_:=by rw [hs];ring
  simp_rw [eq] at hh;rw [integral_neg] at hh
  change -(val a b c)=val a b c at hh;linarith
def plusP (a:CP):RP:=Polynomial.C (1/2)*(a.1+a.2)
def minusP (a:CP):RP:=Polynomial.C (1/2)*(a.1-a.2)
def num (a:CP) (q:ℝ):ℝ:=pe q a.1*Cc q+pe q a.2*Ss q
lemma expandP (a:CP) (q:ℝ):num a q=pe q (plusP a)*E q+pe q (minusP a)*(E q)⁻¹:=by
  unfold num;rw [ce,se];simp [plusP,minusP];ring
def raw (s:ℚ) (a b c:CP):List Atom:=
    atoms (-3) (Polynomial.C s*(minusP a*minusP b*minusP c))++
    atoms (-1) (Polynomial.C s*(plusP a*minusP b*minusP c+minusP a*plusP b*minusP c+minusP a*minusP b*plusP c))++
    atoms 1 (Polynomial.C s*(plusP a*plusP b*minusP c+plusP a*minusP b*plusP c+minusP a*plusP b*plusP c))++
    atoms 3 (Polynomial.C s*(plusP a*plusP b*plusP c))
lemma safeP (s:ℚ) (a b c:CP):∀x∈raw s a b c,admissible x:=by
  intro x hx;unfold raw at hx;simp only [List.mem_append] at hx
  rcases hx with ((h|h)|h)|h <;>unfold admissible <;>rw [k_only h] <;>decide
lemma productP (s:ℚ) (a b c:CP) (q:ℝ):eval 3 (raw s a b c) q=(Dd q)⁻¹^3*(s*num a q*num b q*num c q):=by
  simp only [raw,eval_join,evaluation,map_add,map_mul,expandP,pc]
  have hq:E q≠0:=exp_ne_zero _
  norm_num <;>field_simp [hq] <;>ring
def paired (i j k:ℕ):Triple:=(2:ℚ) • spectral (raw (-1) (oddP i) (oddP j) (legP k))
theorem two_odd (i j k:ℕ):val (true,i) (true,j) (false,k)=realize (paired i j k):=by
  change Tri (oddLeg i) (oddLeg j) (leg k)=_
  apply rational_master (intM (true,i)) (intM (true,j)) (lint k) (lcont k) (leven k) (leg_integrable k) (safeP _ _ _ _)
  intro q;change F (oddLeg i) q*F (oddLeg j) q*F (leg k) q=_;rw [odd_transform,odd_transform,M2GapFourierAll.transform,productP]
  change ((rr q*num (oddP i) q:ℝ):ℂ)*Complex.I*(((rr q*num (oddP j) q:ℝ):ℂ)*Complex.I)*((rr q*num (legP k) q:ℝ):ℂ)=_
  rw [show ∀u v w:ℂ,u*Complex.I*(v*Complex.I)*w= -(u*v*w) by
    intro u v w;linear_combination u*v*w*Complex.I_sq]
  rw [←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_neg]
  apply congrArg Complex.ofReal;unfold rr amp;norm_num;ring
/-- Orientation matters for two odd factors: flipping a gap changes one sign. -/
def oriented :Mode→Mode→Mode→Triple
| (false,i),(false,j),(false,k)=>certificate i j k
| (true,i),(true,j),(false,k)=>paired i j k
| (false,i),(true,j),(true,k)=> -(paired j k i)
| (true,i),(false,j),(true,k)=> -(paired i k j)
| _,_,_=>0
theorem all_triangles (a b c:Mode):val a b c=realize (oriented a b c):=by
  rcases a with ⟨a,i⟩;rcases b with ⟨b,j⟩;rcases c with ⟨c,k⟩
  cases a <;>cases b <;>cases c
  · exact all_moments _ _ _
  · rw [odd_zero (hs:=by norm_num [signM])];simp [oriented]
  · rw [odd_zero (hs:=by norm_num [signM])];simp [oriented]
  · rw [←rotateM,oriented,map_neg,two_odd];simp [signM]
  · rw [odd_zero (hs:=by norm_num [signM])];simp [oriented]
  · rw [swapM,←rotateM,oriented,map_neg,two_odd];simp [signM]
  · exact two_odd _ _ _
  · rw [odd_zero (hs:=by norm_num [signM])];simp [oriented]
#print axioms odd_zero
#print axioms all_triangles
end
end AdS4CFT3.M2OrderedGapMoments
