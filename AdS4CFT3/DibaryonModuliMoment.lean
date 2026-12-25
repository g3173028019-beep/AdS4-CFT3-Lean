import AdS4CFT3.DibaryonAngularAverage
/-! Fubini–Study fiber integral of the full complex Hermitian product
of independent normal deformations of the wrapped hyperplane. -/
noncomputable section
set_option maxHeartbeats 850000
namespace AdS4CFT3.DibaryonModuliMoment
open DibaryonAngularAverage ToricGram ToricLift ToricVolume RankOneBF MeasureTheory Set Complex
open scoped BigOperators ComplexConjugate
def m (x y:ℝ):Fin 3→ℝ:=![1-x-y,x,y]
def h (x:ℝ):Fin 3→ℝ:=![(1-x)^2/2,x*(1-x),(1-x)^2/2]
theorem mom (x y:ℝ):moments ![x,y]=m x y:=by funext i;fin_cases i <;> simp [moments,m,head,Fin.sum_univ_two] <;> ring
theorem positive {x y:ℝ} (hx:x∈Ioo (0:ℝ) 1) (hy:y∈Ioo (0:ℝ) (1-x)) (i:Fin 3):0<m x y i:=by
  fin_cases i;change 0<1-x-y;linarith [hy.2];exact hx.1;exact hy.1
theorem mt (x:ℝ) (i:Fin 3):Continuous (fun y=>m x y i):=by fin_cases i <;> simp [m] <;> fun_prop
theorem ht (i:Fin 3):Continuous (fun x=>h x i):=by fin_cases i <;> simp [h] <;> fun_prop
theorem inte {V:Type*} [NormedAddCommGroup V] {F:ℝ→V} (c:Continuous F) (x y:ℝ):IntegrableOn F (Ioo x y) volume:=
  (c.continuousOn.integrableOn_Icc (a:=x) (b:=y)).mono_set Ioo_subset_Icc_self
theorem radial (x:ℝ) (hx:x∈Ioo (0:ℝ) 1) (i:Fin 3):(∫y in Ioo (0:ℝ) (1-x),m x y i)=h x i:=by
  have X:0≤1-x:=by linarith [hx.2]
  fin_cases i
  · change (∫y in Ioo (0:ℝ) (1-x),1-x-y)=(1-x)^2/2
    convert slice (1-x) X 1 using 1 <;> norm_num
  · change (∫_:ℝ in Ioo (0:ℝ) (1-x),x)=x*(1-x);rw [flat _ X];ring
  · change (∫y in Ioo (0:ℝ) (1-x),y)=(1-x)^2/2
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le X,_root_.integral_id];ring
theorem radial2 (i:Fin 3):(∫x in Ioo (0:ℝ) 1,h x i)=1/6:=by
  have A:=slice 1 (by norm_num) 1;have B:=slice 1 (by norm_num) 2
  norm_num at A B
  have sqr:(∫x in Ioo (0:ℝ) 1,(1-x)^2/2)=1/6:=by rw [integral_div,B];ring
  fin_cases i
  · exact sqr
  · change (∫x in Ioo (0:ℝ) 1,x*(1-x))=1/6
    rw [show (fun x:ℝ=>x*(1-x))=(fun x=>(1-x)-(1-x)^2) by funext x;ring,integral_sub (inte (by fun_prop) _ _) (inte (by fun_prop) _ _),A,B];ring
  · exact sqr
theorem radius2 {x y:ℝ} (hx:x∈Ioo (0:ℝ) 1) (hy:y∈Ioo (0:ℝ) (1-x)) (i:Fin 3):((roots ![x,y] i:ℂ))^2=(m x y i:ℂ):=by
  change ((Real.sqrt (moments ![x,y] i):ℝ):ℂ)^2=_
  rw [mom];exact_mod_cast Real.sq_sqrt (positive hx hy i).le
def form (u v:Fin 3→ℂ):ℂ:=
    ((2*Real.pi)^2:ℝ)*∫x in Ioo (0:ℝ) 1,∫y in Ioo (0:ℝ) (1-x),
      (jac ![x,y]:ℂ)*avg (fun s t=>conj (test u (sampled (roots ![x,y]) s t))*test v (sampled (roots ![x,y]) s t))
theorem moment (u v:Fin 3→ℂ):form u v=(Real.pi^2/6:ℝ)*∑i,conj (u i)*v i:=by
  let c:=fun i=>conj (u i)*v i
  have cut (x:ℝ) (hx:x∈Ioo (0:ℝ) 1):
      (∫y in Ioo (0:ℝ) (1-x),(jac ![x,y]:ℂ)*avg (fun s t=>conj (test u (sampled (roots ![x,y]) s t))*test v (sampled (roots ![x,y]) s t)))=
        (1/4:ℂ)*∑i,c i*(h x i:ℂ):=by
    have P (y:ℝ) (hy:y∈Ioo (0:ℝ) (1-x)):
      (jac ![x,y]:ℂ)*avg (fun s t=>conj (test u (sampled (roots ![x,y]) s t))*test v (sampled (roots ![x,y]) s t))=
        (1/4:ℂ)*∑i,c i*(m x y i:ℂ):=by
      rw [simplex_2 hx.1 hy.1 (by linarith [hy.2]),pairing];simp only [radius2 hx hy,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat];rfl
    rw [setIntegral_congr_fun measurableSet_Ioo P,integral_const_mul,integral_finsetSum Finset.univ (f:=fun i y=>c i*(m x y i:ℂ)) (fun i _=>inte (continuous_const.mul (Complex.continuous_ofReal.comp (mt x i))) 0 (1-x))]
    congr 1;apply Finset.sum_congr rfl;intro i _;rw [integral_const_mul,integral_complex_ofReal,radial x hx]
  rw [form,setIntegral_congr_fun measurableSet_Ioo cut,integral_const_mul,integral_finsetSum Finset.univ (f:=fun i x=>c i*(h x i:ℂ)) (fun i _=>inte (continuous_const.mul (Complex.continuous_ofReal.comp (ht i))) 0 1)]
  simp_rw [integral_const_mul,integral_complex_ofReal,radial2];rw [←Finset.sum_mul];push_cast;dsimp only [c];ring
end AdS4CFT3.DibaryonModuliMoment
#print axioms AdS4CFT3.DibaryonModuliMoment.moment
