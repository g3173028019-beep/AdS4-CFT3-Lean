import AdS4CFT3.ProjectiveLandauWaves
/-! Local magnetic Laplace--Beltrami operator in the genuine toric FS metric.
The determinant density is constant; the radial inverse is 4 Ang and the
angular inverse is Rad. Differentiating the true covariant flux yields
the closed second-order expression, including weight-dependent centrifugal
terms and the classical 6N ground eigenvalue for CP³. -/
noncomputable section
namespace AdS4CFT3.ProjectiveLandauOperator
open ProjectiveLandauWaves ToricGram ProjectiveKKMetric Complex Filter
open scoped BigOperators Topology
def current {n:ℕ} (f:Fun n) (i:Fin n):Fun n:=fun t p=>∑j,((4*Ang t i j:ℝ):ℂ)*dt f j t p
def radial {n:ℕ} (f:Fun n) (t p:Vec n):ℂ:=∑i,dt (current f i) i t p
def angular {n:ℕ} (q:ℝ) (f:Fun n) (t p:Vec n):ℂ:=∑i,∑j,(Rad t i j:ℂ)*cov q (cov q f j) i t p
def lap {n:ℕ} (q:ℝ) (f:Fun n) (t p:Vec n):ℂ:=radial f t p+angular q f t p
def D {n:ℕ} (u:ℝ) (d:Vec n):ℝ:=u+∑i,d i
theorem C {n:ℕ} (u:ℝ) (d m t p:Vec n) (H:Regular t) (i:Fin n):
    current (wave u d m) i t p=((4*(d i-D u d*t i):ℝ):ℂ)*wave u d m t p:=by
  have l:=radial_flux t d u (fun j=>(H.1 j).ne') H.2.ne' i
  unfold D;rw [←l]
  simp only [current,dt,fun j=>(wave_radial u d m t p H j).deriv,Matrix.mulVec,dotProduct,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro j _;ring
theorem flux_prime {n:ℕ} (u:ℝ) (d m t p:Vec n) (H:Regular t) (i:Fin n):
    dt (current (wave u d m) i) i t p=((4*(logGradient t d u i*(d i-D u d*t i)-D u d):ℝ):ℂ)*wave u d m t p:=by
  have V:HasDerivAt (fun s=>4*(d i-D u d*(move t i s i))) (-4*D u d) 0:=by
    simpa using ((hasDerivAt_const (0:ℝ) (d i)).fun_sub ((line t i i).const_mul (D u d))).const_mul 4
  have E: (fun s=>current (wave u d m) i (move t i s) p) =ᶠ[𝓝 0] (fun s=>((4*(d i-D u d*(move t i s i)):ℝ):ℂ)*wave u d m (move t i s) p):=
    (regular_near H i).mono (fun s hs=>C u d m _ p hs i)
  have A:=V.ofReal_comp.fun_mul (wave_radial u d m t p H i)
  rw [dt,(A.congr_of_eventuallyEq E).deriv];simp only [move_zero,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_neg];push_cast;ring
def rVal {n:ℕ} (u:ℝ) (d t:Vec n):ℝ:=(∑i,(d i)^2/t i)+u^2/head t-D u d*(D u d+n)
theorem rTrace {n:ℕ} (u:ℝ) (d m t p:Vec n) (H:Regular t):radial (wave u d m) t p=((4*rVal u d t:ℝ):ℂ)*wave u d m t p:=by
  have L:(∑i,(logGradient t d u i*(d i-D u d*t i)-D u d))=rVal u d t:=radial_divergence t d u (fun j=>(H.1 j).ne') H.2.ne'
  rw [←L];simp only [radial,fun i=>flux_prime u d m t p H i,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
theorem aTrace {n:ℕ} (u q:ℝ) (d m t p:Vec n):angular q (wave u d m) t p=
    (-(dotProduct (shifted t m q) ((Rad t).mulVec (shifted t m q))):ℝ)*wave u d m t p:=by
  simp only [angular,wave_cov2,Matrix.mulVec,dotProduct,Complex.ofReal_neg,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,←Finset.sum_neg_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
def aVal {n:ℕ} (q:ℝ) (m t:Vec n):ℝ:=(∑i,(m i)^2/t i)+(q-∑i,m i)^2/head t-q^2
theorem magnetic_wave {n:ℕ} (u q:ℝ) (d m t p:Vec n) (H:Regular t):
    lap q (wave u d m) t p=((4*rVal u d t-aVal q m t:ℝ):ℂ)*wave u d m t p:=by
  have A:dotProduct (shifted t m q) ((Rad t).mulVec (shifted t m q))=aVal q m t:=by unfold aVal;linear_combination dual_square t m q (fun j=>(H.1 j).ne') H.2.ne'
  rw [lap,rTrace u d m t p H,aTrace,A];push_cast;ring
theorem hol_value {n:ℕ} (a₀:ℝ) (a t:Vec n):
    4*rVal (a₀/2) (fun i=>a i/2) t-aVal (D a₀ a) a t= -2*n*D a₀ a:=by
  have d:D (a₀/2) (fun i=>a i/2)=D a₀ a/2:=by simp only [D,←Finset.sum_div];ring
  have S:(∑i,(a i/2)^2/t i)=(∑i,(a i)^2/t i)/4:=by rw [Finset.sum_div];apply Finset.sum_congr rfl;intro i _;ring
  have E:D a₀ a-(∑i,a i)=a₀:=by simp [D]
  simp only [rVal,aVal,d,S,E];ring
theorem holomorphic_mode (a₀:ℝ) (a t p:Vec 3) (H:Regular t):
    lap (D a₀ a) (wave (a₀/2) (fun i=>a i/2) a) t p=
      (-6:ℂ)*(D a₀ a:ℂ)*wave (a₀/2) (fun i=>a i/2) a t p:=by
  rw [magnetic_wave _ _ _ _ _ _ H,hol_value];push_cast;ring
end AdS4CFT3.ProjectiveLandauOperator
#print axioms AdS4CFT3.ProjectiveLandauOperator.magnetic_wave
#print axioms AdS4CFT3.ProjectiveLandauOperator.holomorphic_mode
