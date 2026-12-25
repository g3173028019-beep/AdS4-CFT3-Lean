import AdS4CFT3.TwistedFlavorQuadraticGridLaw
/-! # Total variation of the microscopic reference across angular cells
The squared empirical histogram is a measure on the cells. To test it
by variable angular disk coefficients one must control the sum of the
absolute cell defects, not just the absolute total error.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate

def histTV {M:ℕ} (δ sc:ℝ) (ν v:Fin M→ℝ) := ∑j,|ν j^2/(δ+sc)-δ*v j^2|

theorem quadratic_total_variation {M:ℕ} {δ sc:ℝ} (dp:0<δ) (sp:0≤sc) (ν v:Fin M→ℝ) :
    histTV δ sc ν v≤(∑j:Fin M,(ν j^2/δ-ν j^2/(δ+sc)))+
      sqDensityLoss δ ν v+2*sqrt (sqDensityLoss δ ν v*tagSquare δ v) := by
  let f:=fun j=>(ν j-δ*v j)^2/δ
  let g:=fun j=>δ*v j^2
  let b:=fun j=>|(ν j-δ*v j)*v j|
  have one(j:Fin M):(b j)^2≤f j*g j:=by
    dsimp [b,f,g];rw [sq_abs];apply le_of_eq;field_simp
  have cs:=sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f:=f) (g:=g)
    (fun _ _=>div_nonneg (sq_nonneg _) dp.le) (fun _ _=>mul_nonneg dp.le (sq_nonneg _)) (fun j _=>one j)
  have root:(∑j,b j)≤sqrt (sqDensityLoss δ ν v*tagSquare δ v):=by
    exact (le_abs_self _).trans (sqrt_sq_eq_abs _ ▸ sqrt_le_sqrt cs)
  have row(j:Fin M):|ν j^2/(δ+sc)-δ*v j^2|≤(ν j^2/δ-ν j^2/(δ+sc))+f j+2*b j:=by
    have tilt:=div_le_div_of_nonneg_left (sq_nonneg (ν j)) dp (le_add_of_nonneg_right sp)
    have id:ν j^2/δ-δ*v j^2=f j+2*((ν j-δ*v j)*v j):=by dsimp [f];field_simp [dp.ne'] <;>ring
    have r:=abs_sub_le (ν j^2/(δ+sc)) (ν j^2/δ) (δ*v j^2)
    rw [abs_of_nonpos (sub_nonpos.mpr tilt),id] at r
    have a:=abs_add_le (f j) (2*((ν j-δ*v j)*v j))
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) dp.le),abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))] at a
    dsimp [b];linarith only [r,a]
  have sum:=sum_le_sum (s:=univ) (fun j _=>row j)
  simp only [sum_add_distrib,←mul_sum] at sum
  change _≤_+(∑j,f j)+2*sqrt _
  change histTV δ sc ν v≤_ at sum
  linarith only [sum,root]

theorem total_variation_test {M:ℕ} {δ sc B:ℝ} (ν v g:Fin M→ℝ) (bd:∀j,|g j|≤B) :
    |(∑j,g j*(ν j^2/(δ+sc)))-(∑j,δ*(g j*v j^2))|≤B*histTV δ sc ν v := by
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold histTV;rw [mul_sum];apply sum_le_sum;intro j _
  rw [show g j*(ν j^2/(δ+sc))-δ*(g j*v j^2)=g j*(ν j^2/(δ+sc)-δ*v j^2) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right (bd j) (abs_nonneg _)
#print axioms quadratic_total_variation
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
