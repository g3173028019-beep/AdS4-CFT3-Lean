import AdS4CFT3.TwistedGeneralLevelHarmonic
import AdS4CFT3.TwistedActualHandleModes
/-! General-level actual fixed harmonic mode limits; the continuum chiral
winding is exactly zero while every vector mode has the flat density. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Real Finset MeasureTheory Set
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
theorem level_signed_cut_laplace (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))(f:ℝ→ℝ)(fc:Continuous f)(fb:∀x,|f x|≤1){a d:ℝ}(ap:0<a)(dp:0<d):
    Tendsto (fun N=>levelCutLap K (w N) f a d) atTop (𝓝 ((2*rho0*uniformAverage f/a)*exp (-a*d))):=by
  let g:=fun x=>(f x+1)/2
  have gc:Continuous g:=(fc.add_const 1).div_const 2
  have gb(x:ℝ):g x∈Set.Icc 0 1:=by have h:=abs_le.mp (fb x);dsimp [g];constructor <;>linarith [h.1,h.2]
  have Uc:uniformAverage f=2*uniformAverage g-1:=by
    have e(t:ℝ):f (quantileMap t)=2*g (quantileMap t)-1:=by dsimp [g];ring
    rw [←uniform_one];unfold uniformAverage;simp_rw [e]
    rw [integral_sub ((average_integrable g gc).const_mul 2) (average_integrable (fun _=>1) continuous_const),integral_const_mul]
  have eq(N:ℕ):levelCutLap K (w N) f a d=2*levelCutLap K (w N) g a d-levelCutLap K (w N) (fun _=>1) a d:=by
    let ν:=levelPositionForm K (w N) (fun s=>if d≤s then exp (-a*s) else 0)
    have ef:f=(2:ℝ) • g-(fun _:ℝ=>1):=by funext x;change f x=2*((f x+1)/2)-1;ring
    change ν f=2*ν g-ν (fun _=>1);rw [ef,map_sub,map_smul];rfl
  have L:=((level_cutoff_laplace_limit K kp w S g gc gb ap dp).const_mul 2).sub (level_cutoff_laplace_limit K kp w S (fun _=>1) continuous_const (fun _=>⟨zero_le_one,le_rfl⟩) ap dp)
  rw [uniform_one] at L
  have e:2*(2*rho0*uniformAverage g/a*exp (-a*d))-(2*rho0*1/a*exp (-a*d))=(2*rho0*uniformAverage f/a)*exp (-a*d):=by rw [Uc];ring
  rw [e] at L;simpa only [eq] using L
theorem level_true_chiral_test (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N)){n:ℕ}(np:0<n){a d:ℝ}(ap:0<a)(dp:0<d):
    Tendsto (fun N=>levelCutLap K (w N) (macroCos n) a d) atTop (𝓝 0):=by
  simpa [macroCos_average np] using level_signed_cut_laplace K kp w S (macroCos n) (macroCos_cont n) (fun x=>abs_cos_le_one _) ap dp
theorem level_cut_mode_frozen {N:ℕ}(K:ℕ)(w:Point N)(ψ:ℝ→ℝ){a:ℝ}(ap:0<a)(δ:ℝ)(n:ℕ):
    levelCutMode K w (fun i _=>ψ (levelRadialX K w i)) a δ n=
    levelCutLap K w (fun x=>cos ((n:ℝ)*ψ x)) ((n:ℝ)*a) (δ/a)/(n:ℝ):=by
  let s:=fun i j:Fin N=>|rpart w i-rpart w j|
  let F:=fun i j:Fin N=>cos ((n:ℝ)*ψ (levelRadialX K w i))*(if δ/a≤s i j then exp (-((n:ℝ)*a)*s i j) else 0)
  have pt(i j:Fin N):(if δ≤a*s i j then harmonicTerm (ψ (levelRadialX K w i)) (a*s i j) n else 0)=F i j/(n:ℝ):=by
    have iff':δ/a≤s i j ↔ δ≤a*s i j:=by rw [div_le_iff₀ ap,mul_comm]
    unfold F;by_cases h:δ≤a*s i j
    · rw [if_pos h,if_pos (iff'.mpr h),harmonicTerm,show (n:ℝ)*(-(a*s i j))= -((n:ℝ)*a)*s i j by ring];ring
    · simp only [if_neg h,if_neg (fun z=>h (iff'.mp z)),mul_zero,zero_div]
  change (∑i,∑j,if δ≤a*s i j then harmonicTerm (ψ (levelRadialX K w i)) (a*s i j) n else 0)/levelScaleV K N=((∑i,∑j,F i j)/levelScaleV K N)/(n:ℝ)
  simp_rw [pt,←Finset.sum_div];ring
theorem level_mode_transport_error {N:ℕ}(K:ℕ)(w:Point N)(θ:Fin N→Fin N→ℝ)(ψ:ℝ→ℝ){k a δ:ℝ}(kp:0≤k)(aa:1≤a)
    (band:∀i j,|θ i j-ψ (levelRadialX K w i)|≤k*levelPhCost K w i j){n:ℕ}(np:0<n):
    |levelCutMode K w θ a δ n-levelCutMode K w (fun i _=>ψ (levelRadialX K w i)) a δ n|≤k*levelPhTransport K w:=by
  let s:=fun i j:Fin N=>|rpart w i-rpart w j|
  let F:=fun i j:Fin N=>if δ≤a*s i j then harmonicTerm (θ i j) (a*s i j) n else 0
  let G:=fun i j:Fin N=>if δ≤a*s i j then harmonicTerm (ψ (levelRadialX K w i)) (a*s i j) n else 0
  have nr:0<(n:ℝ):=by exact_mod_cast np
  have n1:1≤(n:ℝ):=by exact_mod_cast np
  have K0(i j:Fin N):0≤levelPhCost K w i j:=by unfold levelPhCost levelPhaseErr levelMacroDrift;positivity
  have p(i j:Fin N):|F i j-G i j|≤k*(levelPhCost K w i j*exp (-s i j)):=by
    by_cases h:δ≤a*s i j
    · have co:=Real.abs_cos_sub_cos_le ((n:ℝ)*θ i j) ((n:ℝ)*ψ (levelRadialX K w i))
      rw [←mul_sub,abs_mul,abs_of_pos nr] at co
      have cs:=co.trans (mul_le_mul_of_nonneg_left (band i j) nr.le)
      have xe:exp ((n:ℝ)*(-(a*s i j)))≤exp (-s i j):=by apply exp_le_exp.mpr;have hh:=mul_le_mul n1 aa (by norm_num : 0≤(1:ℝ)) nr.le;nlinarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg (rpart w i-rpart w j))]
      dsimp [F,G];rw [if_pos h,if_pos h];unfold harmonicTerm
      rw [←sub_mul,←sub_div,abs_mul,abs_div,abs_of_pos nr,abs_of_pos (exp_pos _)]
      have q:|cos ((n:ℝ)*θ i j)-cos ((n:ℝ)*ψ (levelRadialX K w i))|/(n:ℝ)≤k*levelPhCost K w i j:=(div_le_iff₀ nr).mpr (by linarith only [cs])
      apply (mul_le_mul q xe (exp_pos _).le (mul_nonneg kp (K0 i j))).trans_eq;ring
    · simp [F,G,h,mul_nonneg kp (mul_nonneg (K0 i j) (exp_pos _).le)]
  have total:|(∑i,∑j,F i j)-(∑i,∑j,G i j)|≤k*(∑i,∑j,levelPhCost K w i j*exp (-s i j)):=by
    rw [←sum_sub_distrib,Finset.mul_sum];apply (abs_sum_le_sum_abs _ _).trans;apply sum_le_sum;intro i _
    rw [←sum_sub_distrib,Finset.mul_sum];exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _=>p i j))
  change |(∑i,∑j,F i j)/levelScaleV K N-(∑i,∑j,G i j)/levelScaleV K N|≤k*((∑i,∑j,levelPhCost K w i j*exp (-s i j))/levelScaleV K N)
  rw [←sub_div,abs_div,abs_of_nonneg (by unfold levelScaleV levelWidth;positivity : 0≤levelScaleV K N),←mul_div_assoc];exact div_le_div_of_nonneg_right total (by unfold levelScaleV levelWidth;positivity)
theorem level_transfer_physical_mode (K:ℕ)(kp0:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp0) (w N))(θ:∀N,Fin N→Fin N→ℝ)(ψ:ℝ→ℝ){k a δ:ℝ}(kp:0≤k)(aa:1≤a)
    (band:∀N i j,|θ N i j-ψ (levelRadialX K (w N) i)|≤k*levelPhCost K (w N) i j){n:ℕ}(np:0<n){v:ℝ}
    (lim:Tendsto (fun N=>levelCutLap K (w N) (fun x=>cos ((n:ℝ)*ψ x)) ((n:ℝ)*a) (δ/a)/(n:ℝ)) atTop (𝓝 v)):
    Tendsto (fun N=>levelCutMode K (w N) (θ N) a δ n) atTop (𝓝 v):=by
  have ap:0<a:=by linarith
  have cl:Tendsto (fun N=>levelCutMode K (w N) (fun i _=>ψ (levelRadialX K (w N) i)) a δ n) atTop (𝓝 v):=by simpa only [level_cut_mode_frozen K _ _ ap] using lim
  have e:=fun N=>level_mode_transport_error K (w N) (θ N) ψ (δ:=δ) kp aa (band N) np
  have z:Tendsto (fun N=>|levelCutMode K (w N) (θ N) a δ n-levelCutMode K (w N) (fun i _=>ψ (levelRadialX K (w N) i)) a δ n|) atTop (𝓝 0):=by
    apply squeeze_zero (fun N=>abs_nonneg _) e;simpa using (level_actual_phase_transport K kp0 w S).const_mul k
  have z0:Tendsto (fun N=>levelCutMode K (w N) (θ N) a δ n-levelCutMode K (w N) (fun i _=>ψ (levelRadialX K (w N) i)) a δ n) atTop (𝓝 0):=(tendsto_zero_iff_abs_tendsto_zero _).2 z
  have t:=z0.add cl;simpa only [sub_add_cancel,zero_add] using t
theorem level_genuine_vector_mode (K:ℕ)(kp0:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp0) (w N)){δ:ℝ}(hd:0<δ)(n:ℕ):
    Tendsto (fun N=>levelCutMode K (w N) (vectorAngle (w N)) 1 δ n) atTop (𝓝 (vectorModeLimit δ n)):=by
  cases n with
  |zero=>simpa [levelCutMode,harmonicTerm,vectorModeLimit] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  |succ n=>
    let m:=n+1;have mp:0<m:=Nat.succ_pos _
    have mr:0<(m:ℝ):=by exact_mod_cast mp
    let ψ:=fun _:ℝ=>(0:ℝ)
    apply level_transfer_physical_mode K kp0 w S (fun N=>vectorAngle (w N)) ψ (k:=1) (by norm_num) le_rfl (fun N i j=>by simpa [ψ] using (level_angular_replacement K (w N) i j).1) mp
    have h:=(level_cutoff_laplace_limit K kp0 w S (fun _=>(1:ℝ)) continuous_const (fun _=>⟨zero_le_one,le_rfl⟩) mr hd).div_const (m:ℝ)
    have e:(2*rho0/(m:ℝ)*exp (-(m:ℝ)*δ))/(m:ℝ)=vectorModeLimit δ m:=by unfold vectorModeLimit;ring
    simp only [uniform_one,mul_one] at h;rw [e] at h
    simpa only [ψ,mul_zero,cos_zero,mul_one,div_one] using h
theorem level_genuine_chiral_mode (K:ℕ)(kp0:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp0) (w N)){δ:ℝ}(hd:0<δ)(n:ℕ):
    Tendsto (fun N=>levelCutMode K (w N) (chiralAngle (w N)) 2 δ n) atTop (𝓝 0):=by
  cases n with
  |zero=>simpa [levelCutMode,harmonicTerm] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  |succ n=>
    let m:=n+1;have mp:0<m:=Nat.succ_pos _
    have mr:0<(m:ℝ):=by exact_mod_cast mp
    let ψ:=fun x=>Real.pi+4*b x
    apply level_transfer_physical_mode K kp0 w S (fun N=>chiralAngle (w N)) ψ (k:=2) (by norm_num) (by norm_num) (fun N i j=>(level_angular_replacement K (w N) i j).2) mp
    change Tendsto (fun N=>levelCutLap K (w N) (macroCos m) ((m:ℝ)*2) (δ/2)/(m:ℝ)) atTop (𝓝 0)
    simpa only [zero_div] using (level_true_chiral_test K kp0 w S mp (a:=(m:ℝ)*2) (by positivity) (d:=δ/2) (by positivity)).div_const (m:ℝ)

#print axioms level_genuine_vector_mode
#print axioms level_genuine_chiral_mode
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
