import AdS4CFT3.LensDiracImageKernel
/-! The full analytic eta of every Hopf lens Dirac operator, all
characters t, with the actual eigenspace-rank Dirichlet series.
The image formula is finite and the identity image is absent. -/
noncomputable section
namespace AdS4CFT3.LensEtaImages
open Gravity LensReynolds LensDiracCharacter LensDiracSupertrace LensDiracMolien LensDiracImageKernel LensDiracBasis LensDiracSpectrum
open scoped BigOperators
local instance (k:ℕ) [NeZero k]:Fintype (HopfGroup k):=hopfFinite k

def eta (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (s:ℂ):ℂ:=(R:ℂ)^s*SignedMellinContinuation.eta (data k t) s
def image (k:ℕ) [NeZero k] (t:ℤ):ℂ:=𝔼 g:HopfGroup k,if (g.val:ℂ)=1 then 0 else (g.val:ℂ)^(2-t)/(1-(g.val:ℂ))^4

theorem one_value (g:Circle) (t:ℤ):numerator g t*denom g 1=if (g:ℂ)=1 then 0 else -((g:ℂ)^(2-t)/(1-(g:ℂ))^4):=by
  by_cases e:(g:ℂ)=1
  · simp [e,numerator,denom]
  · rw [if_neg e];have hn:(g:ℂ)≠0:=Circle.coe_ne_zero _
    have hz:1-(g:ℂ)≠0:=sub_ne_zero.mpr (Ne.symm e)
    have h₁:1-(g:ℂ)⁻¹= -(1-(g:ℂ))/(g:ℂ):=by field_simp;ring
    have h₂:(g:ℂ)^(2-t)=(g:ℂ)^(-t-2)*(g:ℂ)^4:=by
      rw [←zpow_natCast (g:ℂ) 4,←zpow_add₀ hn];congr 1;ring
    simp only [numerator,denom,mul_one,h₁,h₂];field_simp [hz,hn] <;> ring

theorem at_zero (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ):eta k t R 0= -2*image k t:=by
  rw [eta,Complex.cpow_zero,one_mul,SignedMellinContinuation.zero]
  change kernel k t 0=_;simp only [kernel,tail,x,neg_zero,mul_zero,Real.exp_zero,Complex.ofReal_one,one_mul]
  rw [images,image];simp_rw [one_value];rw [Finset.mul_expect,Finset.mul_expect];apply Finset.expect_congr rfl
  intro g _;split_ifs <;> ring

theorem analytic (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (hR:0<R) {s:ℂ} (hs:-1<s.re):DifferentiableAt ℂ (eta k t R) s:=by
  have h:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
  exact (differentiableAt_id.const_cpow (Or.inl h)).mul (SignedMellinContinuation.regular (data k t) hs)

def actual (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (d:ℕ):ℂ:=
 (Module.finrank ℂ (eigenSpace k t R (frequency R (d,false))):ℂ)-Module.finrank ℂ (eigenSpace k t R (frequency R (d,true)))

theorem dirichlet (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (hR:0<R) {s:ℂ} (hs:7<s.re):HasSum
    (fun d:ℕ=>actual k t R d*((R:ℂ)/(RPSevenMellinSum.mass d:ℂ))^s) (eta k t R s):=by
  have h:=(SignedMellinContinuation.dirichlet (data k t) hs).mul_left ((R:ℂ)^s)
  convert h using 1
  · funext d;rw [actual,multiplicity k t R hR.ne',multiplicity k t R hR.ne',show (R:ℂ)/(RPSevenMellinSum.mass d:ℂ)=(R:ℂ)*(1/(RPSevenMellinSum.mass d:ℂ)) by ring,Complex.ofReal_mul_cpow hR.le]
    change _=(R:ℂ)^s*(imbalance k t d*(1/(RPSevenMellinSum.mass d:ℂ))^s);unfold imbalance;ring
  · rfl

end AdS4CFT3.LensEtaImages
#print axioms AdS4CFT3.LensEtaImages.dirichlet
#print axioms AdS4CFT3.LensEtaImages.at_zero
