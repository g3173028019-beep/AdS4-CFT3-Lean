import AdS4CFT3.TwistedABJMReciprocalFlavorSpectrum
import Mathlib.Analysis.Calculus.ImplicitContDiff
/-! # Genuine Bethe branches leaving the exactly soluble reciprocal-pair torus
Deform the *third* and *fourth* chiral fugacities by opposite complex
masses, leaving their product and the two original CS sources fixed.
For every regular occupied Weyl configuration the linearized equation
in logarithmic holonomies is the identity in the coordinates below.
The analytic IFT therefore yields a locally unique true solution, not
a formal guess for roots. This does not exclude roots arriving from a
pole or infinity, or give a neighborhood uniform in N or k. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex Filter
abbrev PairedLogSpace (N:ℕ):=Fin N⊕Fin N→ℂ
def deformPair (a b θ:ℂ):Flavors:=![a,b,a⁻¹*Complex.exp θ,b⁻¹*Complex.exp (-θ)]

theorem balanced_pair_at_zero (a b:ℂ):deformPair a b 0=reciprocalFlavor a b:=by
  funext i;fin_cases i <;>simp [deformPair,reciprocalFlavor]
theorem balanced_path_not_changing_quartet {a b:ℂ}(na:a≠0)(nb:b≠0)(θ:ℂ):
    (∏i:Fin 4,deformPair a b θ i)=1:=by
  rw [Fin.prod_univ_four]
  change a*b*(a⁻¹*Complex.exp θ)*(b⁻¹*Complex.exp (-θ))=1
  rw [Complex.exp_neg];field_simp [na,nb,Complex.exp_ne_zero] <;>ring

variable {N:ℕ}
def shiftedLower (k:ℕ)(x:Fin N→ℂ)(v:PairedLogSpace N)(i:Fin N):ℂ:=x i*Complex.exp (v (.inl i)/(k:ℂ))
def shiftedUpper (k:ℕ)(y:Fin N→ℂ)(v:PairedLogSpace N)(j:Fin N):ℂ:=y j*Complex.exp (v (.inr j)/(k:ℂ))
def movedPairRatio (k:ℕ)(x y:Fin N→ℂ)(v:PairedLogSpace N)(i j:Fin N):ℂ:=
  shiftedUpper k y v j/shiftedLower k x v i
def pairContinuationSystem (k:ℕ)(a b:ℂ)(x y:Fin N→ℂ)(p:Prod ℂ (PairedLogSpace N)):PairedLogSpace N:=fun q=>
  Complex.exp (p.2 q)*match q with
  | .inl i=>∏j:Fin N,matter (deformPair a b p.1) (movedPairRatio k x y p.2 i j)
  | .inr j=>∏i:Fin N,matter (deformPair a b p.1) (movedPairRatio k x y p.2 i j)

theorem no_zero_logarithmic_coordinates {k:ℕ}{x y:Fin N→ℂ}(nx:∀i,x i≠0)(ny:∀j,y j≠0)(v:PairedLogSpace N):
    (∀i,shiftedLower k x v i≠0)∧(∀j,shiftedUpper k y v j≠0):=
  ⟨fun i=>mul_ne_zero (nx i) (Complex.exp_ne_zero _),fun j=>mul_ne_zero (ny j) (Complex.exp_ne_zero _)⟩

theorem scaled_log_recovers_cs {k:ℕ}(hk:0<k)(c t:ℂ):
    (c*Complex.exp (t/(k:ℂ)))^k=c^k*Complex.exp t:=by
  rw [mul_pow,←Complex.exp_nat_mul];congr 2;field_simp [show (k:ℂ)≠0 from by exact_mod_cast hk.ne']

theorem actual_deformed_Bethe_equations {k:ℕ}(hk:0<k)(a b τ:ℂ)(x y:Fin N→ℂ)
    (X:∀i,(x i)^k=1)(Y:∀j,τ*(y j)^k=1)(θ:ℂ)(v:PairedLogSpace N):
    solutions k τ (deformPair a b θ) (shiftedLower k x v) (shiftedUpper k y v) ↔
      pairContinuationSystem k a b x y (θ,v)=fun _=>1:=by
  have low(i):lowRow k (deformPair a b θ) (shiftedLower k x v) (shiftedUpper k y v) i=
      pairContinuationSystem k a b x y (θ,v) (.inl i):=by
    simp only [lowRow,pairContinuationSystem,movedPairRatio,shiftedLower,scaled_log_recovers_cs hk,X,one_mul]
  have high(j):highRow k τ (deformPair a b θ) (shiftedLower k x v) (shiftedUpper k y v) j=
      pairContinuationSystem k a b x y (θ,v) (.inr j):=by
    unfold highRow pairContinuationSystem movedPairRatio shiftedUpper
    rw [scaled_log_recovers_cs hk];linear_combination
      Complex.exp (v (.inr j))*(∏i:Fin N,matter (deformPair a b θ) (y j*Complex.exp (v (.inr j)/(k:ℂ))/shiftedLower k x v i))*(Y j)
  constructor
  · intro H;funext q;rcases q with i|j
    · rw [←low];exact H.1 i
    · rw [←high];exact H.2 j
  · intro E;exact ⟨fun i=>(low i).trans (congrFun E (.inl i)),fun j=>(high j).trans (congrFun E (.inr j))⟩

theorem rational_system_near_occupied (k:ℕ)(a b:ℂ)(x y:Fin N→ℂ)(nx:∀i,x i≠0)
    (R:∀i j,regular (reciprocalFlavor a b) (y j/x i)):
    ContDiffAt ℂ ω (pairContinuationSystem k a b x y) (0,0):=by
  let O:Prod ℂ (PairedLogSpace N):=(0,0)
  have ratio(i j:Fin N):ContDiffAt ℂ ω (fun p:Prod ℂ (PairedLogSpace N)=>movedPairRatio k x y p.2 i j) O:=by
    unfold movedPairRatio shiftedUpper shiftedLower;fun_prop (disch:=exact mul_ne_zero (nx i) (Complex.exp_ne_zero _))
  have den(i j:Fin N):denominator (deformPair a b O.1) (movedPairRatio k x y O.2 i j)≠0:=by
    simpa only [O,Pi.zero_apply,movedPairRatio,shiftedLower,shiftedUpper,zero_div,Complex.exp_zero,mul_one,
      balanced_pair_at_zero] using (R i j).2
  have edge(i j:Fin N):ContDiffAt ℂ ω (fun p:Prod ℂ (PairedLogSpace N)=>
      matter (deformPair a b p.1) (movedPairRatio k x y p.2 i j)) O:=by
    let r:=fun p:Prod ℂ (PairedLogSpace N)=>movedPairRatio k x y p.2 i j
    have c:ContDiffAt ℂ ω r O:=ratio i j
    change ContDiffAt ℂ ω (fun p:Prod ℂ (PairedLogSpace N)=>(a*b)*
      (((1-(a⁻¹*Complex.exp p.1)*r p)*(1-(b⁻¹*Complex.exp (-p.1))*r p))/((a-r p)*(b-r p)))) O
    apply ContDiffAt.mul contDiffAt_const
    apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · exact den i j
  apply contDiffAt_pi.mpr;intro q
  rcases q with i|j
  · exact ContDiffAt.mul (by fun_prop) (contDiffAt_prod (fun j _=>edge i j))
  · exact ContDiffAt.mul (by fun_prop) (contDiffAt_prod (fun i _=>edge i j))

private theorem paired_moved_ratio_continuous (k:ℕ)(x y:Fin N→ℂ)(i j:Fin N)(nx:x i≠0):
    Continuous (fun v:PairedLogSpace N=>movedPairRatio k x y v i j):=by
  have L:Continuous (fun v:PairedLogSpace N=>shiftedLower k x v i):=by unfold shiftedLower;fun_prop
  have U:Continuous (fun v:PairedLogSpace N=>shiftedUpper k y v j):=by unfold shiftedUpper;fun_prop
  have nz(v:PairedLogSpace N):shiftedLower k x v i≠0:=mul_ne_zero nx (Complex.exp_ne_zero _)
  exact U.div L nz

theorem undeformed_product_system (k:ℕ)(a b:ℂ)(x y:Fin N→ℂ)(na:a≠0)(nb:b≠0)(nx:∀i,x i≠0)
    (R:∀i j,regular (reciprocalFlavor a b) (y j/x i)):
    (fun v:PairedLogSpace N=>pairContinuationSystem k a b x y (0,v))=ᶠ[𝓝 0]
      (fun v=>fun q=>Complex.exp (v q)):=by
  have cont(i j:Fin N):Continuous (fun v:PairedLogSpace N=>movedPairRatio k x y v i j):=
    paired_moved_ratio_continuous k x y i j (nx i)
  have c0(i j:Fin N):movedPairRatio k x y 0 i j=y j/x i:=by
    simp [movedPairRatio,shiftedLower,shiftedUpper]
  have safe(i j:Fin N):∀ᶠv:PairedLogSpace N in 𝓝 0,regular (reciprocalFlavor a b) (movedPairRatio k x y v i j):=by
    obtain ⟨A,B⟩:=(reciprocal_regular_iff a b na nb _).mp (R i j)
    have h:=(cont i j).continuousAt (x:=0);rw [←c0 i j] at A B
    filter_upwards [h.eventually_ne A,h.eventually_ne B] with v va vb
    exact (reciprocal_regular_iff a b na nb _).mpr ⟨va,vb⟩
  have all:∀ᶠv:PairedLogSpace N in 𝓝 0,∀i j:Fin N,regular (reciprocalFlavor a b) (movedPairRatio k x y v i j):=
    eventually_all.mpr (fun i=>eventually_all.mpr (safe i))
  filter_upwards [all] with v h
  have force(i j):matter (deformPair a b 0) (movedPairRatio k x y v i j)=1:=by
    rw [balanced_pair_at_zero];exact no_force_reciprocal a b na nb (h i j)
  funext q;cases q <;>simp [pairContinuationSystem,force]

theorem physical_log_vertical_is_identity (k:ℕ)(a b:ℂ)(x y:Fin N→ℂ)(na:a≠0)(nb:b≠0)(nx:∀i,x i≠0)
    (R:∀i j,regular (reciprocalFlavor a b) (y j/x i)):
    fderiv ℂ (fun v:PairedLogSpace N=>pairContinuationSystem k a b x y (0,v)) 0=
      ContinuousLinearMap.id ℂ (PairedLogSpace N):=by
  rw [(undeformed_product_system k a b x y na nb nx R).fderiv_eq]
  apply HasFDerivAt.fderiv
  apply hasFDerivAt_pi'';intro q
  simpa only [Pi.zero_apply,Complex.exp_zero,one_smul,ContinuousLinearMap.comp_id] using
    (hasFDerivAt_apply (𝕜:=ℂ) q (0:PairedLogSpace N)).cexp

#print axioms rational_system_near_occupied
#print axioms physical_log_vertical_is_identity
end AdS4CFT3.Twisted.CyclicSector
