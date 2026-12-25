import AdS4CFT3.DiskQESAngularMixedResponseDispatch
import AdS4CFT3.DiskQESAngularFiniteCubicEuler

/-!
# Actual sourced Jacobi PDE of finite mixtures of normalized outputs

Every individual output, including zero and exceptional dipole,
has its own genuine C² sourced response. Summing those responses
does not drop any angular derivative or radial current: their
finite graph has all true interior jets, and the full Jacobi PDE
is exactly the sum of their Fourier source terms. This provides
the linear correcting graph for the actual mixed cubic Euler
source, once the ordered-triple channels are assembled.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
variable {ι : Type*}

theorem finite_graph_jets (s : Finset ι) (n : ι→ℝ) (u : ι→ℝ→ℝ)
    (U : ∀i∈s,radialC2 (u i)):InteriorGraphJets (finiteGraph s n u) := by
  constructor
  · intro t T φ
    have D (i : ι) (I : i∈s):HasDerivAt (fun x=>u i x*cos (n i*φ))
      (deriv (u i) t*cos (n i*φ)) t:=(((U i I) t T).1.hasDerivAt).mul_const _
    exact (HasDerivAt.fun_sum D).differentiableAt
  · intro t T φ
    have D (i : ι) (I : i∈s):HasDerivAt (fun φ=>u i t*cos (n i*φ))
      (-(n i*u i t*sin (n i*φ))) φ:=by
      apply (((hasDerivAt_id' φ).const_mul (n i)).cos.const_mul (u i t)).congr_deriv;ring
    exact (HasDerivAt.fun_sum D).differentiableAt
  · intro t T φ
    have D:DifferentiableAt ℝ (fun t=>∑i∈s,deriv (u i) t*cos (n i*φ)) t:=
      DifferentiableAt.fun_sum (fun i I=>((U i I) t T).2.mul_const _)
    apply D.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact finite_graph_radial s n u U X φ
  · intro t T φ
    have D:DifferentiableAt ℝ (fun t=>∑i∈s,n i*u i t*sin (n i*φ)) t:=
      DifferentiableAt.fun_sum (fun i I=>(((U i I) t T).1.const_mul (n i)).mul_const _)
    apply D.neg.congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>finite_graph_angular s n u x φ
  · intro t T φ
    have D:DifferentiableAt ℝ (fun φ=>∑i∈s,deriv (u i) t*cos (n i*φ)) φ:=
      DifferentiableAt.fun_sum (fun i I=>by fun_prop)
    apply D.congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>finite_graph_radial s n u U T x
  · intro t T φ
    have D:DifferentiableAt ℝ (fun φ=>∑i∈s,n i*u i t*sin (n i*φ)) φ:=
      DifferentiableAt.fun_sum (fun i I=>by fun_prop)
    apply D.neg.congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>finite_graph_angular s n u t x

theorem finite_response_neg {q : ℕ} {f u : ℝ→ℝ} (S : MixedModeResponse q f u):
    MixedModeResponse q (fun x=> -f x) (fun x=> -u x) := by
  refine ⟨radial_C2_neg S.jets,?_⟩
  intro t T
  have D:= (S.equation t T).neg
  apply (D.congr_deriv ?_).congr_of_eventuallyEq
  · exact Eventually.of_forall fun x=>by
      change radialWeight x*deriv (fun y=> -u y) x= -(radialWeight x*deriv u x)
      rw [show deriv (fun y=> -u y) x= -deriv u x from deriv.neg];ring
  · ring

theorem finite_response_jacobi (s : Finset ι) (q : ι→ℕ) (f u : ι→ℝ→ℝ)
    (S : ∀i∈s,MixedModeResponse (q i) (f i) (u i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    jacobiPDE (finiteGraph s (fun i=>(q i:ℝ)) u) t φ=∑i∈s,f i t*cos ((q i:ℝ)*φ) := by
  let n:=fun i=>(q i:ℝ)
  have U:∀i∈s,radialC2 (u i):=fun i I=>(S i I).jets
  have D (i:ι) (I:i∈s):HasDerivAt (fun x=>radialWeight x*deriv (u i) x*cos (n i*φ))
      ((n i^2*angularWeight t*u i t+f i t)*cos (n i*φ)) t:=
    ((S i I).equation t T).mul_const _
  have A:=HasDerivAt.fun_sum D
  have R:HasDerivAt (fun x=>radialWeight x*deriv (fun y=>finiteGraph s n u y φ) x)
      (∑i∈s,(n i^2*angularWeight t*u i t+f i t)*cos (n i*φ)) t:=by
    apply A.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    change radialWeight x*graphRadial (finiteGraph s n u) x φ=_
    rw [finite_graph_radial s n u U X φ];unfold finiteRadialJet
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i I;ring
  have E:(fun x=>deriv (finiteGraph s n u t) x)=
      fun x=> -(∑i∈s,n i*u i t*sin (n i*x)):=funext (finite_graph_angular s n u t)
  have H (i:ι) (I:i∈s):HasDerivAt (fun φ=>n i*u i t*sin (n i*φ))
      ((n i)^2*u i t*cos (n i*φ)) φ:=by
    apply (((hasDerivAt_id' φ).const_mul (n i)).sin.const_mul (n i*u i t)).congr_deriv;ring
  change jacobiPDE (finiteGraph s n u) t φ=_
  unfold jacobiPDE
  have L:deriv (fun x=> -(∑i∈s,n i*u i t*sin (n i*x))) φ= -(∑i∈s,(n i)^2*u i t*cos (n i*φ)):=by
    exact ((HasDerivAt.fun_sum H).neg).deriv
  rw [R.deriv,E,L,mul_neg,Finset.mul_sum,←sub_eq_add_neg,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro i I;ring

#print axioms finite_graph_jets
#print axioms finite_response_neg
#print axioms finite_response_jacobi
end AdS4CFT3.DiskQES.Angular
