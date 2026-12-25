import AdS4CFT3.TwistedVacuumLaplaceLaw
/-! # Exact continuum chiral winding and signed damped pair tests
At every nonzero integer Fourier mode the equal-flavor chiral test winds
around the full unit circle, exactly once for n=1. This is proved for the
continuous macroscopic angle selected from the genuine saddle. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Set Finset MeasureTheory
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
theorem signed_cut_laplace (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(f:ℝ→ℝ)(fc:Continuous f)(fb:∀x,|f x|≤1){a d:ℝ}(ap:0<a)(dp:0<d):
    Tendsto (fun N=>cutLap (w N) f a d) atTop (𝓝 ((2*rho0*uniformAverage f/a)*exp (-a*d))):=by
  let g:=fun x=>(f x+1)/2
  have gc:Continuous g:=(fc.add_const 1).div_const 2
  have gb(x:ℝ):g x∈Set.Icc 0 1:=by have h:=abs_le.mp (fb x);dsimp [g];constructor <;>linarith [h.1,h.2]
  have Uc:uniformAverage f=2*uniformAverage g-1:=by
    have e(t:ℝ):f (quantileMap t)=2*g (quantileMap t)-1:=by dsimp [g];ring
    rw [←uniform_one];unfold uniformAverage;simp_rw [e]
    rw [integral_sub ((average_integrable g gc).const_mul 2) (average_integrable (fun _=>1) continuous_const),integral_const_mul]
  have eq(N:ℕ):cutLap (w N) f a d=2*cutLap (w N) g a d-cutLap (w N) (fun _=>1) a d:=by
    let ν:=positionForm (w N) (fun s=>if d≤s then exp (-a*s) else 0)
    have ef:f=(2:ℝ) • g-(fun _:ℝ=>1):=by funext x;change f x=2*((f x+1)/2)-1;ring
    change ν f=2*ν g-ν (fun _=>1);rw [ef,map_sub,map_smul];rfl
  have L:=((cutoff_laplace_limit w S g gc gb ap dp).const_mul 2).sub (cutoff_laplace_limit w S (fun _=>1) continuous_const (fun _=>⟨zero_le_one,le_rfl⟩) ap dp)
  rw [uniform_one] at L
  have e:2*(2*rho0*uniformAverage g/a*exp (-a*d))-(2*rho0*1/a*exp (-a*d))=(2*rho0*uniformAverage f/a)*exp (-a*d):=by rw [Uc];ring
  rw [e] at L;simpa only [eq] using L
def macroCos (n:ℕ)(x:ℝ):ℝ:=cos ((n:ℝ)*(Real.pi+4*b x))
theorem macroCos_cont (n:ℕ):Continuous (macroCos n):=by unfold macroCos b;fun_prop
theorem winding_identity {t:ℝ}(ht:t∈Set.Icc 0 1):Real.pi+4*b (quantileMap t)=(2*Real.pi)*t:=by
  have xin:quantileMap t∈Set.Icc (-Λ) Λ:=by unfold quantileMap;constructor <;>nlinarith [mul_nonneg L_pos.le ht.1,mul_nonneg L_pos.le (sub_nonneg.mpr ht.2)]
  rw [b_inside xin.1 xin.2,show quantileMap t/(2*sqrt 2)=lineSlope*quantileMap t by unfold lineSlope;ring]
  unfold quantileMap;linear_combination (8*t-4)*edge_angle
theorem macroCos_average {n:ℕ}(np:0<n):uniformAverage (macroCos n)=0:=by
  let A:=(n:ℝ)*(2*Real.pi)
  have ap:0<A:=by dsimp [A];positivity
  have eq:(∫t in Set.Ico (0:ℝ) 1,macroCos n (quantileMap t))=∫t in Set.Ico (0:ℝ) 1,cos (A*t):=by
    apply setIntegral_congr_fun measurableSet_Ico;intro t ht;change cos ((n:ℝ)*(Real.pi+4*b (quantileMap t)))=cos (A*t);rw [winding_identity ⟨ht.1,ht.2.le⟩];dsimp [A];congr 1;ring
  have de(t:ℝ):HasDerivAt (fun t=>sin (A*t)/A) (cos (A*t)) t:=by
    convert (((hasDerivAt_id' t).const_mul A).sin).div_const A using 1;field_simp [ap.ne']
  have s:sin A=0:=by dsimp [A];simpa using Real.sin_nat_mul_two_pi_sub (0:ℝ) n
  unfold uniformAverage;rw [eq,integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>de t) ((by fun_prop : Continuous (fun t:ℝ=>cos (A*t))).intervalIntegrable ..)];simp [s]
theorem true_chiral_test (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)){n:ℕ}(np:0<n){a d:ℝ}(ap:0<a)(dp:0<d):
    Tendsto (fun N=>cutLap (w N) (macroCos n) a d) atTop (𝓝 0):=by
  simpa [macroCos_average np] using signed_cut_laplace w S (macroCos n) (macroCos_cont n) (fun x=>abs_cos_le_one _) ap dp
#print axioms true_chiral_test
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

