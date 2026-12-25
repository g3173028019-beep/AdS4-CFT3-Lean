import AdS4CFT3.TwistedVacuumPhaseTransport
import AdS4CFT3.TwistedVacuumChiralWinding
import AdS4CFT3.TwistedHandleBasel
/-! # Actual finite-rank mode transport and genuine genus-three handle entropy
The vector and four-chiral Fourier coefficients are derived on the
selected exact k=1 ABJM vacuum. Except for the elementary n=0 totalized
term, they are the damped flat microscopic Laplace moment and the
exactly vanishing macroscopic chiral winding. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Real Finset
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
theorem cut_mode_frozen {N:ℕ}(w:Point N)(ψ:ℝ→ℝ){a:ℝ}(ap:0<a)(δ:ℝ)(n:ℕ):
    cutMode w (fun i _=>ψ (radialX w i)) a δ n=
    cutLap w (fun x=>cos ((n:ℝ)*ψ x)) ((n:ℝ)*a) (δ/a)/(n:ℝ):=by
  let s:=fun i j:Fin N=>|rpart w i-rpart w j|
  let F:=fun i j:Fin N=>cos ((n:ℝ)*ψ (radialX w i))*(if δ/a≤s i j then exp (-((n:ℝ)*a)*s i j) else 0)
  have pt(i j:Fin N):(if δ≤a*s i j then harmonicTerm (ψ (radialX w i)) (a*s i j) n else 0)=F i j/(n:ℝ):=by
    have iff':δ/a≤s i j ↔ δ≤a*s i j:=by rw [div_le_iff₀ ap,mul_comm]
    unfold F;by_cases h:δ≤a*s i j
    · rw [if_pos h,if_pos (iff'.mpr h),harmonicTerm,show (n:ℝ)*(-(a*s i j))= -((n:ℝ)*a)*s i j by ring];ring
    · simp only [if_neg h,if_neg (fun z=>h (iff'.mp z)),mul_zero,zero_div]
  change (∑i,∑j,if δ≤a*s i j then harmonicTerm (ψ (radialX w i)) (a*s i j) n else 0)/scaleV N=((∑i,∑j,F i j)/scaleV N)/(n:ℝ)
  simp_rw [pt,←Finset.sum_div];ring
theorem mode_transport_error {N:ℕ}(w:Point N)(θ:Fin N→Fin N→ℝ)(ψ:ℝ→ℝ){k a δ:ℝ}(kp:0≤k)(aa:1≤a)
    (band:∀i j,|θ i j-ψ (radialX w i)|≤k*phCost w i j){n:ℕ}(np:0<n):
    |cutMode w θ a δ n-cutMode w (fun i _=>ψ (radialX w i)) a δ n|≤k*phTransport w:=by
  let s:=fun i j:Fin N=>|rpart w i-rpart w j|
  let F:=fun i j:Fin N=>if δ≤a*s i j then harmonicTerm (θ i j) (a*s i j) n else 0
  let G:=fun i j:Fin N=>if δ≤a*s i j then harmonicTerm (ψ (radialX w i)) (a*s i j) n else 0
  have nr:0<(n:ℝ):=by exact_mod_cast np
  have n1:1≤(n:ℝ):=by exact_mod_cast np
  have K(i j:Fin N):0≤phCost w i j:=by unfold phCost phaseErr macroDrift;positivity
  have p(i j:Fin N):|F i j-G i j|≤k*(phCost w i j*exp (-s i j)):=by
    by_cases h:δ≤a*s i j
    · have co:=Real.abs_cos_sub_cos_le ((n:ℝ)*θ i j) ((n:ℝ)*ψ (radialX w i))
      rw [←mul_sub,abs_mul,abs_of_pos nr] at co
      have cs:=co.trans (mul_le_mul_of_nonneg_left (band i j) nr.le)
      have xe:exp ((n:ℝ)*(-(a*s i j)))≤exp (-s i j):=by apply exp_le_exp.mpr;have hh:=mul_le_mul n1 aa (by norm_num : 0≤(1:ℝ)) nr.le;nlinarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg (rpart w i-rpart w j))]
      dsimp [F,G];rw [if_pos h,if_pos h];unfold harmonicTerm
      rw [←sub_mul,←sub_div,abs_mul,abs_div,abs_of_pos nr,abs_of_pos (exp_pos _)]
      have q:|cos ((n:ℝ)*θ i j)-cos ((n:ℝ)*ψ (radialX w i))|/(n:ℝ)≤k*phCost w i j:=(div_le_iff₀ nr).mpr (by linarith only [cs])
      apply (mul_le_mul q xe (exp_pos _).le (mul_nonneg kp (K i j))).trans_eq;ring
    · simp [F,G,h,mul_nonneg kp (mul_nonneg (K i j) (exp_pos _).le)]
  have total:|(∑i,∑j,F i j)-(∑i,∑j,G i j)|≤k*(∑i,∑j,phCost w i j*exp (-s i j)):=by
    rw [←sum_sub_distrib,Finset.mul_sum];apply (abs_sum_le_sum_abs _ _).trans;apply sum_le_sum;intro i _
    rw [←sum_sub_distrib,Finset.mul_sum];exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _=>p i j))
  change |(∑i,∑j,F i j)/scaleV N-(∑i,∑j,G i j)/scaleV N|≤k*((∑i,∑j,phCost w i j*exp (-s i j))/scaleV N)
  rw [←sub_div,abs_div,abs_of_nonneg (by unfold scaleV;positivity : 0≤scaleV N),←mul_div_assoc];exact div_le_div_of_nonneg_right total (by unfold scaleV;positivity)
theorem transfer_physical_mode (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(θ:∀N,Fin N→Fin N→ℝ)(ψ:ℝ→ℝ){k a δ:ℝ}(kp:0≤k)(aa:1≤a)
    (band:∀N i j,|θ N i j-ψ (radialX (w N) i)|≤k*phCost (w N) i j){n:ℕ}(np:0<n){v:ℝ}
    (lim:Tendsto (fun N=>cutLap (w N) (fun x=>cos ((n:ℝ)*ψ x)) ((n:ℝ)*a) (δ/a)/(n:ℝ)) atTop (𝓝 v)):
    Tendsto (fun N=>cutMode (w N) (θ N) a δ n) atTop (𝓝 v):=by
  have ap:0<a:=by linarith
  have cl:Tendsto (fun N=>cutMode (w N) (fun i _=>ψ (radialX (w N) i)) a δ n) atTop (𝓝 v):=by simpa only [cut_mode_frozen _ _ ap] using lim
  have e:=fun N=>mode_transport_error (w N) (θ N) ψ (δ:=δ) kp aa (band N) np
  have z:Tendsto (fun N=>|cutMode (w N) (θ N) a δ n-cutMode (w N) (fun i _=>ψ (radialX (w N) i)) a δ n|) atTop (𝓝 0):=by
    apply squeeze_zero (fun N=>abs_nonneg _) e;simpa using (actual_phase_transport w S).const_mul k
  have z0:Tendsto (fun N=>cutMode (w N) (θ N) a δ n-cutMode (w N) (fun i _=>ψ (radialX (w N) i)) a δ n) atTop (𝓝 0):=(tendsto_zero_iff_abs_tendsto_zero _).2 z
  have t:=z0.add cl;simpa only [sub_add_cancel,zero_add] using t
theorem genuine_vector_mode (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)){δ:ℝ}(hd:0<δ)(n:ℕ):
    Tendsto (fun N=>cutMode (w N) (vectorAngle (w N)) 1 δ n) atTop (𝓝 (vectorModeLimit δ n)):=by
  cases n with
  |zero=>simpa [cutMode,harmonicTerm,vectorModeLimit] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  |succ n=>
    let m:=n+1;have mp:0<m:=Nat.succ_pos _
    have mr:0<(m:ℝ):=by exact_mod_cast mp
    let ψ:=fun _:ℝ=>(0:ℝ)
    apply transfer_physical_mode w S (fun N=>vectorAngle (w N)) ψ (k:=1) (by norm_num) le_rfl (fun N i j=>by simpa [ψ] using (angular_replacement (w N) i j).1) mp
    have h:=(cutoff_laplace_limit w S (fun _=>(1:ℝ)) continuous_const (fun _=>⟨zero_le_one,le_rfl⟩) mr hd).div_const (m:ℝ)
    have e:(2*rho0/(m:ℝ)*exp (-(m:ℝ)*δ))/(m:ℝ)=vectorModeLimit δ m:=by unfold vectorModeLimit;ring
    simp only [uniform_one,mul_one] at h;rw [e] at h
    simpa only [ψ,mul_zero,cos_zero,mul_one,div_one] using h
theorem genuine_chiral_mode (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)){δ:ℝ}(hd:0<δ)(n:ℕ):
    Tendsto (fun N=>cutMode (w N) (chiralAngle (w N)) 2 δ n) atTop (𝓝 0):=by
  cases n with
  |zero=>simpa [cutMode,harmonicTerm] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  |succ n=>
    let m:=n+1;have mp:0<m:=Nat.succ_pos _
    have mr:0<(m:ℝ):=by exact_mod_cast mp
    let ψ:=fun x=>Real.pi+4*b x
    apply transfer_physical_mode w S (fun N=>chiralAngle (w N)) ψ (k:=2) (by norm_num) (by norm_num) (fun N i j=>(angular_replacement (w N) i j).2) mp
    change Tendsto (fun N=>cutLap (w N) (macroCos m) ((m:ℝ)*2) (δ/2)/(m:ℝ)) atTop (𝓝 0)
    simpa only [zero_div] using (true_chiral_test w S mp (a:=(m:ℝ)*2) (by positivity) (d:=δ/2) (by positivity)).div_const (m:ℝ)
#print axioms genuine_vector_mode
#print axioms genuine_chiral_mode
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

