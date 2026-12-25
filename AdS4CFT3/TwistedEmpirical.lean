import AdS4CFT3.TwistedNonuniform
/-! # The local continuum Bethe kernel from a nonuniform finite particle cloud
X is the inverse cumulative eigenvalue distribution, q its quantile. The
local density is 1/D for D=X'(q). We assume only pointwise geometric and
regularity bounds on finite displacements; no saddle functional or pair
integral is an input. A common lower derivative bound provides summable
mode control. We do not assert that exact Bethe roots obey this sampling. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Finset Filter Set
open scoped Topology
structure QuantileAt (X:ℝ→ℝ)(t U D c K:ℝ):Prop where
  lower:∀u∈Icc 0 U,c*u≤X (t+u)-X t
  quadratic:∀u∈Icc 0 U,|X (t+u)-X t-D*u|≤K*u^2
def separation (X:ℝ→ℝ)(t ε h:ℝ)(j:ℕ):ℝ:=(X (t+ε*sample h j)-X t)/ε
def sampled (A:ℕ→ℝ→ℝ)(n:ℕ)(t ε h:ℝ)(j:ℕ):ℝ:=A n (t+ε*sample h j)
def quantileMode (X:ℝ→ℝ)(A:ℕ→ℝ→ℝ)(t ε h:ℝ)(m n:ℕ):ℝ:=
  movingMode h m (sampled A n t ε h) (separation X t ε h) n
def empiricalKernel (p:ℕ)(X:ℝ→ℝ)(A:ℕ→ℝ→ℝ)(t ε h:ℝ)(m:ℕ):ℝ:=
  ∑'n:ℕ,quantileMode X A t ε h m n/(n:ℝ)^p
theorem displ {ε h U:ℝ}{j m:ℕ}(he:0<ε)(hh:0<h)(hj:j<m)(hm:ε*h*(m:ℝ)≤U):
    ε*sample h j∈Icc 0 U:=by
  have hj':(j:ℝ)+1≤m:=by exact_mod_cast Nat.succ_le_of_lt hj
  constructor
  · unfold sample;positivity
  · unfold sample;rw [←mul_assoc];exact (mul_le_mul_of_nonneg_left hj' (mul_pos he hh).le).trans hm
theorem lowPlace {ε h U D c K t:ℝ}{j m:ℕ}{X:ℝ→ℝ}(he:0<ε)(hh:0<h)
    (hj:j<m)(hm:ε*h*(m:ℝ)≤U)(H:QuantileAt X t U D c K):
    c*sample h j≤separation X t ε h j ∧
    |separation X t ε h j-D*sample h j|≤K*ε*(sample h j)^2:=by
  have hs:=displ he hh hj hm;unfold separation
  constructor
  · apply (le_div_iff₀ he).2;convert H.lower _ hs using 1;ring
  · rw [show (X (t+ε*sample h j)-X t)/ε-D*sample h j=
        (X (t+ε*sample h j)-X t-D*(ε*sample h j))/ε by field_simp <;>ring,abs_div,abs_of_pos he,
        div_le_iff₀ he]
    convert H.quadratic _ hs using 1;ring
theorem quantile_mode_limit {X:ℝ→ℝ}{A:ℕ→ℝ→ℝ}{t U D c K:ℝ}(H:QuantileAt X t U D c K)
    (hc:0<c)(hd:c≤D)(hK:0≤K){n:ℕ}(hn:0<n){L:ℝ}(hL:0≤L)
    (lip:∀u∈Icc 0 U,|A n (t+u)-A n t|≤L*u)
    {ε h:ℕ→ℝ}{m:ℕ→ℕ}(he:Tendsto ε atTop (𝓝[>] 0))(hh:Tendsto h atTop (𝓝[>] 0))
    (hm:Tendsto (fun N=>h N*(m N:ℝ)) atTop atTop)
    (window:∀ᶠ N in atTop,ε N*h N*(m N:ℝ)≤U):
    Tendsto (fun N=>quantileMode X A t (ε N) (h N) (m N) n) atTop (𝓝 (A n t/((n:ℝ)*D))):=by
  have hnr:0<(n:ℝ):=by exact_mod_cast hn
  let C:=driftMajor n c L |A n t| K
  have hzero:Tendsto (fun N=>ε N*C) atTop (𝓝 0):=by
    simpa using (tendsto_nhdsWithin_iff.1 he).1.mul_const C
  have ht:Tendsto (fun N=>quantileMode X A t (ε N) (h N) (m N) n-A n t*meshMass (n*D) (h N) (m N))
      atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ hzero
    filter_upwards [(tendsto_nhdsWithin_iff.1 he).2,(tendsto_nhdsWithin_iff.1 hh).2,window] with N hε hh' hw
    unfold quantileMode;rw [Real.norm_eq_abs]
    apply moving_mode_error hh' (le_of_lt hε) hnr hc hd hL hK
    · intro j hj;exact (lowPlace hε hh' hj hw H).1
    · intro j hj;exact (lowPlace hε hh' hj hw H).2
    · intro j hj;unfold sampled
      rw [mul_assoc];exact lip _ (displ hε hh' hj hw)
  have hmain:= (mesh_limit (mul_pos hnr (hc.trans_le hd)) hh hm).const_mul (A n t)
  have combined:=ht.add hmain
  simpa only [zero_add,mul_one_div,sub_add_cancel] using combined
theorem moving_bounded {h b c M:ℝ}(hh:0<h)(hb:0<b)(hc:0<c)(hM:0≤M)
    (A Y:ℕ→ℝ)(m:ℕ)(ha:∀j<m,|A j|≤M)(hY:∀j<m,c*sample h j≤Y j):
    |movingMode h m A Y b|≤M/(b*c):=by
  rw [movingMode,abs_mul,abs_of_pos hh]
  calc
    _≤h*∑j∈range m,|A j*Real.exp (-b*Y j)|:=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh.le
    _≤h*∑j∈range m,M*Real.exp (-(b*c)*sample h j):=by
      apply mul_le_mul_of_nonneg_left _ hh.le;apply Finset.sum_le_sum;intro j hj
      rw [abs_mul,abs_of_pos (Real.exp_pos _)];apply mul_le_mul (ha _ (mem_range.mp hj)) _ (Real.exp_pos _).le hM
      apply Real.exp_le_exp.mpr;rw [neg_mul,neg_mul];apply neg_le_neg;rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hY _ (mem_range.mp hj)) hb.le
    _=M*meshMass (b*c) h m:=by
      rw [mesh_as_exponentials,←Finset.mul_sum]
      have eq (i:ℕ): -(b*c)*sample h i= -(b*c)*h*(i+1):=by unfold sample;ring
      simp_rw [eq];ring
    _≤ _:=by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (mesh_bounds (mul_pos hb hc) hh m).2 hM
theorem empirical_kernel_limit {p:ℕ}(hp:0<p){X:ℝ→ℝ}{A:ℕ→ℝ→ℝ}{t U D c K M:ℝ}
    (H:QuantileAt X t U D c K)(hc:0<c)(hd:c≤D)(hK:0≤K)(hM:0≤M)
    (hb:∀n u,u∈Icc 0 U→|A n (t+u)|≤M)
    (hLip:∀n,∃L:ℝ,0≤L ∧ ∀u∈Icc 0 U,|A n (t+u)-A n t|≤L*u)
    {ε h:ℕ→ℝ}{m:ℕ→ℕ}(he:Tendsto ε atTop (𝓝[>] 0))(hh:Tendsto h atTop (𝓝[>] 0))
    (hm:Tendsto (fun N=>h N*(m N:ℝ)) atTop atTop)
    (window:∀ᶠ N in atTop,ε N*h N*(m N:ℝ)≤U):
    Tendsto (fun N=>empiricalKernel p X A t (ε N) (h N) (m N)) atTop
      (𝓝 ((1/D)*(∑'n:ℕ,A n t/(n:ℝ)^(p+1)))):=by
  unfold empiricalKernel;rw [←tsum_mul_left]
  have hs:Summable (fun n:ℕ=>(M/c)/(n:ℝ)^(p+1)):=by
    simpa only [div_eq_mul_inv,one_mul] using
      (Real.summable_one_div_nat_pow.mpr (show 1<p+1 by omega)).mul_left (M/c)
  apply tendsto_tsum_of_dominated_convergence hs
  · intro n;by_cases hn:n=0
    · simp [hn,zero_pow hp.ne']
    · obtain ⟨L,hL,hl⟩:=hLip n
      have hz:=(quantile_mode_limit H hc hd hK (Nat.pos_of_ne_zero hn) hL hl he hh hm window).div_const ((n:ℝ)^p)
      convert hz using 1;rw [pow_succ];ring
  · filter_upwards [(tendsto_nhdsWithin_iff.1 he).2,(tendsto_nhdsWithin_iff.1 hh).2,window] with N hε hh' hw
    intro n;by_cases hn:n=0
    · simp [hn,zero_pow hp.ne']
    · have hn':0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (pow_nonneg hn'.le _)]
      calc
        _≤(M/(n*c))/(n:ℝ)^p:=by
          apply div_le_div_of_nonneg_right _ (pow_nonneg hn'.le _)
          apply moving_bounded hh' hn' hc hM
          · intro j hj;exact hb _ _ (displ hε hh' hj hw)
          · intro j hj;exact (lowPlace hε hh' hj hw H).1
        _= _:=by rw [pow_succ];ring
#print axioms empirical_kernel_limit
end AdS4CFT3.Twisted

