import AdS4CFT3.D4FluxActualTensorVectorDecomposition

/-! # Harmonic tracefree symmetric lift of an actual vector

The harmonic top part of x_i v_j+x_j v_i is taken coefficientwise.
Subtracting one eighth of its true trace gives a harmonic
symmetric tracefree tensor. Its divergence is computed in the
Cartesian polynomial ring; this is the differential right-inverse
construction, not a prescribed representation-theoretic block. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorHarmonicLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualScalarHarmonicTop
open D4FluxActualTensorVectorHarmonic
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open MvPolynomial

def identity (f:P):Field:=fun ij=>if ij.1=ij.2 then f else 0
theorem identity_sym (f:P):symmetric (identity f):=by
  intro i j
  simp [identity,eq_comm]
theorem identity_h {n:ℕ} {f:P} (hf:scalarHarmonic n f):
    tensorHarmonic n (identity f):=by
  rintro ⟨i,j⟩
  by_cases H:i=j
  · simpa [identity,H] using hf
  · simpa [identity,H] using h_zero n
theorem identity_trace (f:P):traceField (identity f)=(8:ℂ) • f:=by
  simp only [traceField,identity,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [←Nat.cast_smul_eq_nsmul ℂ]
  norm_num
theorem identity_div (f:P) (j:Axis):divergence (identity f) j=pderiv j f:=by
  unfold divergence
  rw [Finset.sum_eq_single j]
  · simp [identity]
  · intro i _ h
    simp [identity,h]
  · simp
def ST (n:ℕ) (T:Field):Prop:=tensorHarmonic n T∧symmetric T∧traceField T=0
def rawLift (n:ℕ) (v:VecField):Field:=fun ij=>top n ij.1 (v ij.2)+top n ij.2 (v ij.1)
theorem rawLift_h {n:ℕ} {v:VecField} (hv:vH n v):
    tensorHarmonic (n+1) (rawLift n v):=by
  rintro ⟨i,j⟩
  exact h_add (top_harmonic (hv j) i) (top_harmonic (hv i) j)
theorem rawLift_sym (n:ℕ) (v:VecField):symmetric (rawLift n v):=fun i j=>add_comm _ _
theorem rawLift_trace (n:ℕ) (v:VecField):
    traceField (rawLift n v)=(2:ℂ) • (vN v-coeffTop n • (r2*vD v)):=by
  simp only [traceField,rawLift,top,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.smul_sum,←Finset.mul_sum,vN,vD,two_smul]
theorem trace_h {n:ℕ} {T:Field} (h:tensorHarmonic n T):scalarHarmonic n (traceField T):=
  h_sum _ _ (fun i _=>h (i,i))
theorem trace_smul (a:ℂ) (T:Field):traceField (a • T)=a • traceField T:=by
  simp only [traceField,Pi.smul_apply,←Finset.smul_sum]
theorem trace_sub (T S:Field):traceField (T-S)=traceField T-traceField S:=by
  simp only [traceField,Pi.sub_apply,Finset.sum_sub_distrib]
def traceFree (T:Field):Field:=T-(1/8:ℂ) • identity (traceField T)
theorem traceFree_ST {n:ℕ} {T:Field} (h:tensorHarmonic n T) (hs:symmetric T):
    ST n (traceFree T):=by
  refine ⟨fun i=>h_sub (h i) (h_smul _ (identity_h (trace_h h) i)),?_,?_⟩
  · intro i j
    change T (i,j)-(1/8:ℂ) • identity (traceField T) (i,j)=_
    rw [hs i j,identity_sym _ i j]
    rfl
  · rw [traceFree,trace_sub,trace_smul,identity_trace,smul_smul]
    norm_num
def liftTF (n:ℕ) (v:VecField):Field:=traceFree (rawLift n v)
theorem liftTF_ST {n:ℕ} {v:VecField} (hv:vH n v):ST (n+1) (liftTF n v):=
  traceFree_ST (rawLift_h hv) (rawLift_sym n v)

end AdS4CFT3.D4FluxActualTensorHarmonicLift
#print axioms AdS4CFT3.D4FluxActualTensorHarmonicLift.liftTF_ST
