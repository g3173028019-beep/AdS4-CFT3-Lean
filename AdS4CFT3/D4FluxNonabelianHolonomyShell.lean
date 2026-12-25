import AdS4CFT3.D4FluxNonabelianOrdinaryIndexShell

/-! # The complete coefficient as a 2N-angle Haar integral

For two arbitrary finite GNO vectors, integrate the full ordinary
one-loop coefficient against its two-node Chern–Simons phase.
The residual Weyl divisor counts the equal-flux permutations at
each independent node. The result is an exact finite signed sum
over oscillator occupations satisfying *all* local Cartan Gauss
laws. In particular, nonmatching total magnetic charges vanish
at any energy, including when the vectors have degeneracies.
Equal total flux does not assert equal flux multisets. -/
noncomputable section
namespace AdS4CFT3.D4FluxNonabelianHolonomyShell
open MeasureTheory
open D4FluxIndexHaarProjection (Weight Holonomy character char_add edge atom probability finite_terms)
open D4FluxAnyRankResidualWeylIntegral (Color Root root)
open D4FluxNonabelianOrdinaryIndexShell
def stabilizer {n:ℕ} (m:Flux n):ℕ:=
  ∏b∈Finset.univ.image m,(Finset.univ.filter (fun i=>m i=b)).card.factorial
def division {n:ℕ} (m t:Flux n):ℂ:=((stabilizer m:ℂ)*stabilizer t)⁻¹
def gaugeWeight {n d:ℕ} (k:ℕ) (m t:Flux n) (v:Fock n d):Weight (Color n):=singletPhase k m t+colorCharge v
def projected {n:ℕ} (d k:ℕ) (m t:Flux n) (r s:ℂ):ℂ:=division m t*
   ∫x,character (singletPhase k m t) x*(loop d m t r s x).coeff d ∂probability (Color n)
theorem coefficient_gauss {n:ℕ} (d k:ℕ) (m t:Flux n) (r s:ℂ):
    projected d k m t r s=division m t*
      ∑v∈shell d m t,if gaugeWeight k m t v=0 then amplitude r s v else 0 := by
  classical
  have integrand (x:Holonomy (Color n)):
      character (singletPhase k m t) x*(loop d m t r s x).coeff d=
      ∑v∈shell d m t,amplitude r s v*character (gaugeWeight k m t v) x:=by
    rw [coefficient,Finset.mul_sum];apply Finset.sum_congr rfl;intro v _
    rw [gaugeWeight,char_add];ring
  unfold projected;simp_rw [integrand];rw [finite_terms]
theorem edge_sum {n:ℕ} (i j:Color n) (q:ℤ): (∑c,edge i j q c)=0 := by
  classical
  simp [edge,atom,Pi.single_apply,Finset.sum_add_distrib]
theorem zero_center {n d:ℕ} (a:Modes n d):(∑c,gauge a c)=0 := by
  cases a with
  | inl a=>exact edge_sum _ _ _
  | inr a=>exact edge_sum _ _ _
theorem matter_center {n d:ℕ} (v:Fock n d): (∑c,colorCharge v c)=0 := by
  classical
  simp only [colorCharge,Finset.sum_apply,Pi.smul_apply,nsmul_eq_mul]
  rw [Finset.sum_comm];apply Finset.sum_eq_zero;intro a _
  change (∑c,((v a).val:ℤ)*gauge a c)=0
  rw [←Finset.mul_sum,zero_center,mul_zero]
theorem center {n d:ℕ} (k:ℕ) (m t:Flux n) (v:Fock n d):
    (∑c,gaugeWeight k m t v c)=(k:ℤ)*((∑i,m i)-(∑i,t i)) := by
  simp only [gaugeWeight,Pi.add_apply,Finset.sum_add_distrib,matter_center,add_zero]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [singletPhase,←Finset.mul_sum];ring
theorem mismatch {n:ℕ} (d k:ℕ) [NeZero k] (m t:Flux n) (r s:ℂ)
    (M:(∑i,m i)≠(∑i,t i)):projected d k m t r s=0 := by
  classical
  rw [coefficient_gauss];have z (v:Fock n d):gaugeWeight k m t v≠0:=by
    intro e
    have C:=center k m t v;rw [e] at C;simp only [Pi.zero_apply,Finset.sum_const_zero] at C
    exact (mul_ne_zero (by exact_mod_cast NeZero.ne k) (sub_ne_zero.mpr M)) C.symm
  simp [z]
end AdS4CFT3.D4FluxNonabelianHolonomyShell
#print axioms AdS4CFT3.D4FluxNonabelianHolonomyShell.coefficient_gauss
#print axioms AdS4CFT3.D4FluxNonabelianHolonomyShell.mismatch
