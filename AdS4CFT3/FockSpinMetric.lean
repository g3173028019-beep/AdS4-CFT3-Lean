import AdS4CFT3.KillingSuperalgebra

/-! Hermiticity for the *concrete* eight Fock gamma matrices, and
unitarity of either deck lift in the true real internal spin pairing. -/
noncomputable section
namespace AdS4CFT3.FockSpinMetric
open HopfClifford HopfSpinCover KillingSuperalgebra SphereSpinConnection
open scoped ComplexConjugate

def h (u v : Spinor) : ℝ := ∑ s : State, inner ℝ (u s) (v s)
def hc (u v : Spinor) : ℂ := ∑ s : State, conj (u s)*v s

theorem h_eq (u v : Spinor) : h u v=(hc u v).re := by
  unfold h hc;rw [Complex.re_sum];apply Finset.sum_congr rfl;intro s _
  rw [real_inner_eq_re_inner ℂ];simp [RCLike.inner_apply,mul_comm]

theorem h_comm (u v : Spinor) : h u v=h v u := by
  unfold h;apply Finset.sum_congr rfl;intro s _;exact real_inner_comm _ _

theorem hadd (u v w : Spinor) : h u (v+w)=h u v+h u w := by
  simp [h,inner_add_right,Finset.sum_add_distrib]

theorem hsmul (u v : Spinor) (r : ℝ) : h u (r • v)=r*h u v := by
  simp only [h,Pi.smul_apply,real_inner_smul_right,Finset.mul_sum]

theorem hsum {ι : Type*} (u : Spinor) (s : Finset ι) (v : ι → Spinor) :
    h u (∑ i∈s,v i)=∑ i∈s,h u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h]
  | insert a s ha hs => simp [ha,hadd,hs]

private theorem gamma_phase : ∀ (a : Axis) (s : State), oscSign a (toggle a.1 s) =
    (if a.2 then -1 else 1)*oscSign a s := by decide

private def flip (j : Slot) : State ≃ State where
  toFun := toggle j
  invFun := toggle j
  left_inv := toggle_involution j
  right_inv := toggle_involution j

theorem gamma_hermitian (a : Axis) (u v : Spinor) : hc (gamma a u) v = hc u (gamma a v) := by
  unfold hc
  rw [←(flip a.1).sum_comp (fun s => conj ((gamma a u) s)*v s)]
  apply Finset.sum_congr rfl;intro s _
  change conj (phase a*(oscSign a (toggle a.1 s):ℂ)*u (toggle a.1 (toggle a.1 s)))*v (toggle a.1 s) =
    conj (u s)*(phase a*(oscSign a s:ℂ)*v (toggle a.1 s))
  rw [toggle_involution,gamma_phase];rcases a with ⟨j,b⟩;cases b <;> simp [phase,map_mul] <;> ring

theorem gamma_symmetric (a : Axis) (u v : Spinor) : h (gamma a u) v=h u (gamma a v) := by
  rw [h_eq,h_eq,gamma_hermitian]

theorem slash_apply (x : Vec) (v : Spinor) : slash x v=∑ i,x i • gamma i v := by
  simp only [slash,LinearMap.sum_apply,LinearMap.smul_apply,Complex.coe_smul]

theorem slash_symmetric (x : Vec) (u v : Spinor) : h (slash x u) v=h u (slash x v) := by
  rw [h_comm,slash_apply,hsum,slash_apply,hsum];apply Finset.sum_congr rfl;intro i _
  rw [hsmul,hsmul,h_comm v,gamma_symmetric]

theorem clifford_skew (n x : Vec) (hnt : dot n x=0) (u v : Spinor) : h u (intrinsic n x v)= - h v (intrinsic n x u) := by
  change h u (slash n (slash x v)) = -h v (slash n (slash x u))
  rw [←slash_symmetric,←slash_symmetric,h_comm]
  have hh := LinearMap.congr_fun (slash_normal_anti n x hnt) u
  change slash n (slash x u) = -(slash x (slash n u)) at hh
  rw [hh];simp only [h,Pi.neg_apply,inner_neg_right,Finset.sum_neg_distrib,neg_neg]

private theorem phase_unit (g : Circle) (q : ℤ) : conj ((g:ℂ)^q)*((g:ℂ)^q)=1 := by
  rw [←Circle.coe_zpow,←Circle.coe_inv_eq_conj,Circle.coe_inv,inv_mul_cancel₀ (Circle.coe_ne_zero _)]

theorem twist_unitary (q : ℤ) (g : Circle) (u v : Spinor) : h (twisted q g u) (twisted q g v)=h u v := by
  rw [h_eq,h_eq];congr 1;unfold hc;apply Finset.sum_congr rfl;intro s _
  change conj ((g:ℂ)^q*((g:ℂ)^weight s*u s))*((g:ℂ)^q*((g:ℂ)^weight s*v s))=_
  have e (w : Spinor) : (g:ℂ)^q*((g:ℂ)^weight s*w s)=(g:ℂ)^(q+weight s)*w s := by rw [zpow_add₀ (Circle.coe_ne_zero g),mul_assoc]
  rw [e u,e v,map_mul]
  calc _ = (conj ((g:ℂ)^(q+weight s))*(g:ℂ)^(q+weight s))*(conj (u s)*v s) := by ring
       _ = _ := by rw [phase_unit,one_mul]

end AdS4CFT3.FockSpinMetric
#print axioms AdS4CFT3.FockSpinMetric.clifford_skew
