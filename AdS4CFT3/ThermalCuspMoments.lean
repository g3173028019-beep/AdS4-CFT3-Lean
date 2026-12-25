import AdS4CFT3.ThermalCuspOuter
import AdS4CFT3.ThermalLogCounterterm

/-! All orders of the multi-subtracted thermal Gaussian determinant.
The physical low-momentum Matsubara zero mode is excised only from the
higher Taylor subtractions, not from the observable. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def momentExponent (s:ℝ)(m:ℕ):ℝ:=2*s*((m:ℝ)+1)/3
def barePolyInt (s δ:ℝ)(m:ℕ)(n:ℤ)(k:ℝ):ℝ:=
  plWeight k*logTail m (δ/thermalHess s (criticalRobin s) n k)
def polyOuter (s b δ:ℝ)(m:ℕ)(n:ℤ)(k:ℝ):ℝ:=
  if n≠0 ∨ b≤k then barePolyInt s δ m n k else 0
lemma polyOuter_meas {s:ℝ}(S:0<s)(U:s<1)(b δ:ℝ)(m:ℕ)(n:ℤ):Measurable (polyOuter s b δ m n):=by
  have C:Continuous (fun k=>euclidRobin s k |(n:ℝ)|):=continuous_iff_continuousAt.mpr (fun k=>euclid_xi_cont S U k (abs_nonneg _))
  have T:Measurable (thermalHess s (criticalRobin s) n):=(continuous_const.sub C).measurable
  have M:Measurable (barePolyInt s δ m n):=plWeight_cont.measurable.mul ((logTail_meas m).comp (measurable_const.div T))
  unfold polyOuter;by_cases N:n=0
  · subst n;simp only[ne_eq,not_true_eq_false,false_or];exact Measurable.ite (measurableSet_Ici (a:=b)) M (measurable_const (a:=(0:ℝ)))
  · have E:(fun k:ℝ=>if n≠0∨b≤k then barePolyInt s δ m n k else 0)=barePolyInt s δ m n:=funext (fun k=>if_pos (Or.inl N))
    rw[E];exact M

/-- The power 2s(m+1) of the true (Gamma-ratio) critical Hessian is
distributed among the Matsubara and H² momentum ultraviolet variables. -/
theorem moment_separable {s b:ℝ}(S:0<s)(U:s<1)(B:0<b)(m:ℕ):
    ∃A:ℝ,0<A ∧ ∀δ≥0,∀(n:ℤ)(k:ℝ),0<k→
    ‖polyOuter s b δ m n k‖≤(δ^(m+1)*A*matDecay (momentExponent s m) n)*spaceDecay (momentExponent s m) k:=by
  obtain ⟨C,CP,H⟩:=uniform_hessian S U B
  let N:=m+1;let p:=momentExponent s m;have P:0<p:=by unfold p momentExponent;positivity
  let A:=C^N/(2*Real.pi);have AP:0<A:=div_pos (pow_pos CP _) (mul_pos two_pos Real.pi_pos)
  refine ⟨A,AP,?_⟩;intro δ D n k K
  by_cases O:n≠0∨b≤k
  · rw[polyOuter,if_pos O];let g:=|(n:ℝ)|;let z:=1+g+k;let x:=1+g;let y:=1+k;let e:=thermalHess s (criticalRobin s) n k
    have G:0≤g:=abs_nonneg _;have X:0<x:=by unfold x;linarith
    have Y:0<y:=by unfold y;linarith
    have Z:0<z:=by unfold z;linarith
    have E:0<e:=(extGap_pos S U B).trans_le (extGap_le S U B K.le n O)
    have V:x^p*y^(2*p)≤C^N*e^N:=by
      calc x^p*y^(2*p)≤z^p*z^(2*p):=mul_le_mul (Real.rpow_le_rpow X.le (by unfold x z;linarith) P.le)
              (Real.rpow_le_rpow Y.le (by unfold y z;linarith) (by linarith)) (Real.rpow_nonneg Y.le _) (Real.rpow_nonneg Z.le _)
           _=(z^(2*s))^N:=by rw[←Real.rpow_add Z,←Real.rpow_mul_natCast Z.le];congr 1;unfold p momentExponent N;push_cast;ring
           _≤_:=by rw[←mul_pow];exact pow_le_pow_left₀ (Real.rpow_nonneg Z.le _) (H n k K.le O) N
    have W:plWeight k≤y/(2*Real.pi):=(plWeight_bound K.le (le_refl _)).trans (div_le_div_of_nonneg_right (by unfold y;linarith) (by positivity))
    have A0:0<x^p*y^(2*p):=mul_pos (Real.rpow_pos_of_pos X _) (Real.rpow_pos_of_pos Y _)
    have R:1/e^N≤C^N/(x^p*y^(2*p)):=by apply (div_le_div_iff₀ (pow_pos E _) A0).mpr;simpa only[one_mul] using V
    calc ‖barePolyInt s δ m n k‖=plWeight k*‖logTail m (δ/e)‖:=by rw[barePolyInt,norm_mul,Real.norm_eq_abs (plWeight k),abs_of_pos (plWeight_pos K)]
         _≤plWeight k*(δ/e)^N:=mul_le_mul_of_nonneg_left (logTail_bound m (div_nonneg D E.le)) (plWeight_pos K).le
         _≤(δ^N*y/(2*Real.pi))*(1/e^N):=by
           rw[show δ^N*y/(2*Real.pi)*(1/e^N)=(y/(2*Real.pi))*(δ/e)^N by rw[div_pow];ring]
           exact mul_le_mul_of_nonneg_right W (pow_nonneg (div_nonneg D E.le) _)
         _≤(δ^N*y/(2*Real.pi))*(C^N/(x^p*y^(2*p))):=mul_le_mul_of_nonneg_left R (by positivity)
         _=_:=by change _=(δ^N*A*x^(-p))*y^(1-2*p);rw[Real.rpow_neg X.le,Real.rpow_sub Y,Real.rpow_one];unfold A;ring
  · rw[polyOuter,if_neg O,norm_zero];exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg D _) AP.le) (matDecay_pos _ _).le) (spaceDecay_pos _ K.le).le

/-- Absolute convergence before cancellations, with a uniform remainder
bound O(δ^(m+1)) and neither a momentum nor a Matsubara cutoff. -/
theorem moment_absolute {s b:ℝ}{m:ℕ}(S:0<s)(U:s<1)(B:0<b)(P:1<momentExponent s m):
    ∃C:ℝ,0≤C ∧ ∀δ≥0,(∀n:ℤ,IntegrableOn (polyOuter s b δ m n) (Ioi (0:ℝ))) ∧
      Summable (fun n:ℤ=>∫k in Ioi (0:ℝ),‖polyOuter s b δ m n k‖) ∧
      (∑'n:ℤ,∫k in Ioi (0:ℝ),‖polyOuter s b δ m n k‖)≤δ^(m+1)*C:=by
  obtain ⟨A,AP,H⟩:=moment_separable S U B m
  let p:=momentExponent s m;let w:=∫k in Ioi (0:ℝ),spaceDecay p k;let N:=∑' n:ℤ,matDecay p n
  have WP:0≤w:=setIntegral_nonneg measurableSet_Ioi (fun k K=>(spaceDecay_pos p (show 0<k from K).le).le)
  have NP:0≤N:=tsum_nonneg (fun n=>(matDecay_pos p n).le)
  refine ⟨A*N*w,mul_nonneg (mul_nonneg AP.le NP) WP,?_⟩;intro δ D
  have J(n:ℤ):IntegrableOn (fun k=>(δ^(m+1)*A*matDecay p n)*spaceDecay p k) (Ioi (0:ℝ)):=(spaceDecay_int P).const_mul _
  have L(n:ℤ):∀ᵐ k∂volume.restrict (Ioi (0:ℝ)),‖polyOuter s b δ m n k‖≤(δ^(m+1)*A*matDecay p n)*spaceDecay p k:=ae_restrict_mem measurableSet_Ioi |>.mono (H δ D n)
  have F(n:ℤ):IntegrableOn (polyOuter s b δ m n) (Ioi (0:ℝ)):=(J n).mono' (polyOuter_meas S U b δ m n).aestronglyMeasurable (L n)
  have Q(n:ℤ):(∫k in Ioi (0:ℝ),‖polyOuter s b δ m n k‖)≤(δ^(m+1)*A*w)*matDecay p n:=by
    have V:=integral_mono_ae (F n).norm (J n) (L n);rw[integral_const_mul] at V
    change _≤(δ^(m+1)*A*matDecay p n)*w at V;convert V using 1;ring
  have M:Summable (fun n:ℤ=>(δ^(m+1)*A*w)*matDecay p n):=(matDecay_sum P).mul_left _
  have Y:=M.of_nonneg_of_le (fun n=>integral_nonneg (fun k=>norm_nonneg (polyOuter s b δ m n k))) Q
  refine ⟨F,Y,?_⟩;apply (Y.tsum_le_tsum Q M).trans_eq;rw[tsum_mul_left];change _=δ^(m+1)*(A*N*w);unfold N;ring
#print axioms moment_absolute
end
end AdS4CFT3.Scalar.Thermal
