import AdS4CFT3.ThermalCuspUV

/-! Absolute control on the complement of the single critical patch,
separated into a summable integer-frequency factor and an integrable
radial H² momentum factor. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def uvExponent (s:ℝ):ℝ:=4*s/3
def outsideInt (s b δ:ℝ)(n:ℤ)(k:ℝ):ℝ:=if n≠0∨b≤k then stableInt s δ n k else 0
def outsideMode (s b δ:ℝ)(n:ℤ):ℝ:=∫k in Ioi (0:ℝ),outsideInt s b δ n k
lemma outsideInt_meas {s:ℝ}(S:0<s)(U:s<1)(b δ:ℝ)(n:ℤ):Measurable (outsideInt s b δ n):=by
  unfold outsideInt;by_cases N:n=0
  · subst n;simp only[ne_eq,not_true_eq_false,false_or];exact Measurable.ite (measurableSet_Ici (a:=b)) (stableInt_meas S U δ 0) (measurable_const (a:=(0:ℝ)))
  · have E:(fun k:ℝ=>if n≠0∨b≤k then stableInt s δ n k else 0)=stableInt s δ n:=funext (fun k=>if_pos (Or.inl N))
    rw[E];exact stableInt_meas S U δ n
lemma matDecay_pos (p:ℝ)(n:ℤ):0<matDecay p n:=Real.rpow_pos_of_pos (by positivity) _
lemma spaceDecay_pos (p:ℝ){k:ℝ}(K:0≤k):0<spaceDecay p k:=Real.rpow_pos_of_pos (by linarith : 0<1+k) _
theorem outer_separable {s b:ℝ}(S:0<s)(U:s<1)(B:0<b):
    ∃A:ℝ,0<A ∧ ∀(δ:ℝ),0≤δ→∀(n:ℤ)(k:ℝ),0<k→
    ‖outsideInt s b δ n k‖≤(δ^2*A*matDecay (uvExponent s) n)*spaceDecay (uvExponent s) k:=by
  obtain ⟨C,CP,H⟩:=uniform_hessian S U B
  let p:=uvExponent s;have P:0<p:=by unfold p uvExponent;positivity
  let A:=C^2/(2*Real.pi);have AP:0<A:=div_pos (sq_pos_of_pos CP) (mul_pos two_pos Real.pi_pos)
  refine ⟨A,AP,?_⟩;intro δ D n k K
  by_cases O:n≠0∨b≤k
  · rw[outsideInt,if_pos O];let g:=|(n:ℝ)|;let z:=1+g+k;let x:=1+g;let y:=1+k;let e:=thermalHess s (criticalRobin s) n k
    have G:0≤g:=abs_nonneg _;have X:0<x:=by unfold x;linarith
    have Y:0<y:=by unfold y;linarith
    have Z:0<z:=by unfold z;linarith
    have E:0<e:=(extGap_pos S U B).trans_le (extGap_le S U B K.le n O)
    have V:x^p*y^(2*p)≤C^2*e^2:=by
      calc x^p*y^(2*p)≤z^p*z^(2*p):=mul_le_mul (Real.rpow_le_rpow X.le (by unfold x z;linarith) P.le)
              (Real.rpow_le_rpow Y.le (by unfold y z;linarith) (by linarith)) (Real.rpow_nonneg Y.le _) (Real.rpow_nonneg Z.le _)
           _=(z^(2*s))^2:=by rw[←Real.rpow_add Z,←Real.rpow_mul_natCast Z.le];congr 1;unfold p uvExponent;push_cast;ring
           _≤_:=by rw[←mul_pow];exact (sq_le_sq₀ (Real.rpow_nonneg Z.le _) (mul_nonneg CP.le E.le)).mpr (H n k K.le O)
    have W:plWeight k≤y/(2*Real.pi):=(plWeight_bound K.le (le_refl _)).trans (div_le_div_of_nonneg_right (by unfold y;linarith) (by positivity))
    have A0:0<x^p*y^(2*p):=mul_pos (Real.rpow_pos_of_pos X _) (Real.rpow_pos_of_pos Y _)
    have R:1/e^2≤C^2/(x^p*y^(2*p)):=by apply (div_le_div_iff₀ (sq_pos_of_pos E) A0).mpr;simpa only[one_mul] using V
    calc ‖stableInt s δ n k‖≤plWeight k*(δ/e)^2:=(stableInt_envelope S U D n K).2
         _≤(δ^2*y/(2*Real.pi))*(1/e^2):=by rw[show δ^2*y/(2*Real.pi)*(1/e^2)=(y/(2*Real.pi))*(δ/e)^2 by ring];exact mul_le_mul_of_nonneg_right W (sq_nonneg _)
         _≤(δ^2*y/(2*Real.pi))*(C^2/(x^p*y^(2*p))):=mul_le_mul_of_nonneg_left R (by positivity)
         _=_:=by change _=(δ^2*A*x^(-p))*y^(1-2*p);rw[Real.rpow_neg X.le,Real.rpow_sub Y,Real.rpow_one];unfold A;ring
  · rw[outsideInt,if_neg O,norm_zero];exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) AP.le) (matDecay_pos _ _).le) (spaceDecay_pos _ K.le).le

/-- Every exterior mode integral exists, and the sum of their norms is
bounded by a fixed multiple of δ² uniformly on the stable half-axis. -/
theorem outer_absolute {s b:ℝ}(S:0<s)(U:s<1)(B:0<b)(P:1<uvExponent s):
    ∃C:ℝ,0≤C ∧ ∀δ≥0,(∀n:ℤ,IntegrableOn (outsideInt s b δ n) (Ioi (0:ℝ))) ∧
      Summable (fun n:ℤ=>‖outsideMode s b δ n‖) ∧ (∑' n:ℤ,‖outsideMode s b δ n‖)≤δ^2*C:=by
  obtain ⟨A,AP,H⟩:=outer_separable S U B
  let p:=uvExponent s;let w:=∫k in Ioi (0:ℝ),spaceDecay p k;let N:=∑' n:ℤ,matDecay p n
  have WP:0≤w:=setIntegral_nonneg measurableSet_Ioi (fun k K=>(spaceDecay_pos p (show 0<k from K).le).le)
  have NP:0≤N:=tsum_nonneg (fun n=>(matDecay_pos p n).le)
  refine ⟨A*N*w,mul_nonneg (mul_nonneg AP.le NP) WP,?_⟩;intro δ D
  have J(n:ℤ):IntegrableOn (fun k=>(δ^2*A*matDecay p n)*spaceDecay p k) (Ioi (0:ℝ)):=(spaceDecay_int P).const_mul _
  have L(n:ℤ):∀ᵐ k∂volume.restrict (Ioi (0:ℝ)),‖outsideInt s b δ n k‖≤(δ^2*A*matDecay p n)*spaceDecay p k:=ae_restrict_mem measurableSet_Ioi |>.mono (H δ D n)
  have F(n:ℤ):IntegrableOn (outsideInt s b δ n) (Ioi (0:ℝ)):=(J n).mono' (outsideInt_meas S U b δ n).aestronglyMeasurable (L n)
  have Q(n:ℤ):‖outsideMode s b δ n‖≤(δ^2*A*w)*matDecay p n:=by
    have V:=norm_integral_le_of_norm_le (J n) (L n);rw[integral_const_mul] at V
    change ‖outsideMode s b δ n‖≤(δ^2*A*matDecay p n)*w at V;convert V using 1;ring
  have M:Summable (fun n:ℤ=>(δ^2*A*w)*matDecay p n):=(matDecay_sum P).mul_left _
  have Y:Summable (fun n:ℤ=>‖outsideMode s b δ n‖):=M.of_nonneg_of_le (fun _=>norm_nonneg _) Q
  refine ⟨F,Y,?_⟩;apply (Y.tsum_le_tsum Q M).trans_eq;rw[tsum_mul_left];change _=δ^2*(A*N*w);unfold N;ring
#print axioms outer_absolute
end
end AdS4CFT3.Scalar.Thermal
