import AdS4CFT3.DibaryonFlavor
/-! Actual Hopf angle on the toric sphere metric and its dual. On a
fixed circle-charge sector the magnetic covariant momenta are m-q t.
The completed square is derived from the FS inverse metric, with no
postulated horizontal operator or Landau eigenvalue. -/
noncomputable section
namespace AdS4CFT3.ProjectiveKKMetric
open ToricGram ToricLift HopfMetric Complex
open scoped ComplexConjugate BigOperators
def position {n:ℕ} (ψ:ℝ) (t p:Vec n):E n:=expz ψ • z t p
def velocity {n:ℕ} (ψ c:ℝ) (t p a b:Vec n):E n:=expz ψ • (dz t p a b+((c:ℂ)*I) • z t p)
theorem direction {n:ℕ} (ψ c:ℝ) (t p a b:Vec n) (ht:∀i,0<t i) (h0:0<head t):
    HasDerivAt (fun h:ℝ=>position (ψ+h*c) (fun i=>t i+h*a i) (fun i=>p i+h*b i)) (velocity ψ c t p a b) 0:=by
  have A:HasDerivAt (fun h:ℝ=>ψ+h*c) c 0:=by simpa using ((hasDerivAt_id (0:ℝ)).mul_const c).const_add ψ
  have C:HasDerivAt (fun h:ℝ=>expz (ψ+h*c)) ((c:ℂ)*(I*expz ψ)) 0:=by
    have D:HasDerivAt (fun h:ℝ=>expz (ψ+h*c)) (c • (I*expz (ψ+0*c))) 0:=(expz_deriv _).scomp 0 A
    simpa only [Complex.real_smul,zero_mul,add_zero] using D
  convert C.fun_smul (ToricLift.direction t p a b ht h0) using 1
  · rfl
  · simp only [velocity,zero_mul,add_zero,smul_add,smul_smul];ring_nf
theorem line_element {n:ℕ} (ψ c:ℝ) (t p a b:Vec n) (ht:∀i,0<t i) (h0:0<head t):
    ‖velocity ψ c t p a b‖^2=dotProduct a ((Rad t).mulVec a)/4+dotProduct b ((Ang t).mulVec b)+(c+∑i,t i*b i)^2:=by
  let v:=dz t p a b;let u:=z t p
  have N:‖u‖=1:=sphere t p (fun i=>(ht i).le) h0.le
  have H:inner ℂ u v=((∑i,t i*b i:ℝ):ℂ)*I:=inner_value t p a b ht h0
  have Y:inner ℂ v u=conj (((∑i,t i*b i:ℝ):ℂ)*I):=by rw [←H,inner_conj_symm]
  have R:(inner ℂ v (((c:ℂ)*I) • u)).re=c*(∑i,t i*b i):=by rw [inner_smul_right,Y];simp [Complex.mul_re,Complex.mul_im]
  have L:=ToricLift.metric t p a b ht h0
  change ‖v‖^2-‖inner ℂ u v‖^2=_ at L
  rw [H,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs] at L
  change ‖expz ψ • (v+((c:ℂ)*I) • u)‖^2=_
  rw [norm_smul,ew,one_mul,@norm_add_sq ℂ _ _ _ _,show RCLike.re (inner ℂ v (((c:ℂ)*I) • u))=c*∑i,t i*b i from R,norm_smul,norm_mul,Complex.norm_I,N,mul_one,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linear_combination L
def shifted {n:ℕ} (t m:Vec n) (q:ℝ):Vec n:=fun i=>m i-q*t i
theorem dual_square {n:ℕ} (t m:Vec n) (q:ℝ) (ht:∀i,t i≠0) (h0:head t≠0):
    dotProduct (shifted t m q) ((Rad t).mulVec (shifted t m q))+q^2=
      (∑i,(m i)^2/t i)+(q-∑i,m i)^2/head t:=by
  have split (i): (m i-q*t i)^2/t i=(m i)^2/t i-(2*q)*m i+q^2*t i:=by field_simp [ht i];ring
  rw [radial_form];simp only [shifted,split,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  unfold head at h0 ⊢;field_simp [h0];ring
def logGradient {n:ℕ} (t d:Vec n) (d₀:ℝ):Vec n:=fun i=>d i/t i-d₀/head t
theorem radial_flux {n:ℕ} (t d:Vec n) (d₀:ℝ) (ht:∀i,t i≠0) (h0:head t≠0) (i:Fin n):
    (Ang t).mulVec (logGradient t d d₀) i=d i-(d₀+∑j,d j)*t i:=by
  have S:(∑j,t j*logGradient t d d₀ j)=(∑j,d j)-(∑j,t j)*(d₀/head t):=by
    simp only [logGradient,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul];congr 1;apply Finset.sum_congr rfl;intro j _;field_simp [ht j]
  change (∑j,((if i=j then t i else 0)-t i*t j)*logGradient t d d₀ j)=_
  simp only [sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,mul_assoc,←Finset.mul_sum]
  rw [S];unfold logGradient
  unfold head at h0 ⊢;field_simp [ht i,h0];ring
theorem radial_divergence {n:ℕ} (t d:Vec n) (d₀:ℝ) (ht:∀i,t i≠0) (h0:head t≠0):
    let D:=d₀+∑i,d i
    (∑i,((logGradient t d d₀ i)*(d i-D*t i)-D))=
      (∑i,(d i)^2/t i)+d₀^2/head t-D*(D+n):=by
  let D:=d₀+∑i,d i
  have term (i):logGradient t d d₀ i*(d i-D*t i)-D=(d i)^2/t i-(D+d₀/head t)*d i+(d₀*D/head t)*t i-D:=by unfold logGradient;field_simp [ht i,h0];ring
  dsimp only;change (∑i,(logGradient t d d₀ i*(d i-D*t i)-D))=_
  simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold D head at *;field_simp [h0];ring
end AdS4CFT3.ProjectiveKKMetric
#print axioms AdS4CFT3.ProjectiveKKMetric.direction
#print axioms AdS4CFT3.ProjectiveKKMetric.line_element
#print axioms AdS4CFT3.ProjectiveKKMetric.dual_square
#print axioms AdS4CFT3.ProjectiveKKMetric.radial_divergence
