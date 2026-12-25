import AdS4CFT3.BulkBallHemisphereFrame
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Spherical Piola transform of the Cartesian half-ball flux

This pulls the three smooth Cartesian fluxes back to the *rectangular*
spherical chart (r,θ,φ), including its degenerate faces. The identity
is for the actual derivatives of a differentiable vector field, not
a spatial symmetry assumption. It is valid before integrating.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.BulkBallGravity

def eastD (φ : ℝ) : Three := ![-cos φ,-sin φ,0]
def coordTrace (M : Three→L[ℝ]Three) := ∑i:Fin 3, M (Pi.single i 1) i

theorem resolution_trace (M : Three→L[ℝ]Three) (θ φ : ℝ) :
    flatDot (rad θ φ) (M (rad θ φ))+flatDot (mer θ φ) (M (mer θ φ))+
    flatDot (az φ) (M (az φ))=coordTrace M := by
  have E (v:Three) : v=∑j:Fin 3,v j • (Pi.single j (1:ℝ) : Three) := by
    ext i; simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite]
  have EI (v:Three) (i:Fin 3) : M v i=∑j:Fin 3, v j*M (Pi.single j 1) i := by
    conv_lhs => rw [E v]
    simp [map_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have Pair (v : Three) : flatDot v (M v)=∑i:Fin 3,∑j:Fin 3, v i*(v j*M (Pi.single j 1) i) := by
    unfold flatDot; apply Finset.sum_congr rfl; intro i _; rw [EI v i,Finset.mul_sum]
  rw [Pair,Pair,Pair]; unfold coordTrace
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  calc ∑j:Fin 3, (rad θ φ i*(rad θ φ j*M (Pi.single j 1) i)+
       mer θ φ i*(mer θ φ j*M (Pi.single j 1) i)+az φ i*(az φ j*M (Pi.single j 1) i))=
      ∑j:Fin 3,(if i=j then (1:ℝ) else 0)*M (Pi.single j 1) i := by
        apply Finset.sum_congr rfl; intro j _
        rw [←projector θ φ i j]; ring
    _ = _ := by simp [ite_mul]

theorem frame_cancellation (θ φ : ℝ) (V : Three) :
    sin θ*flatDot (rad θ φ) V+cos θ*flatDot (mer θ φ) V+flatDot (eastD φ) V=0 := by
  have T:=sin_sq_add_cos_sq θ
  simp [flatDot,rad,mer,eastD,Fin.sum_univ_succ]
  linear_combination (cos φ*V 0+sin φ*V 1)*T

theorem Jrad (a b r θ φ : ℝ) : HasDerivAt (fun s=>location a b s θ φ) (rad θ φ) r := by
  apply hasDerivAt_pi.mpr; intro i; fin_cases i <;> simp [location] <;>
    first | simpa using (hasDerivAt_id' r).mul_const (rad θ φ 0) |
      simpa using (hasDerivAt_id' r).mul_const (rad θ φ 1) | simpa using (hasDerivAt_id' r).mul_const (rad θ φ 2)

theorem Jtheta (a b r θ φ : ℝ) : HasDerivAt (fun s=>location a b r s φ) (r • mer θ φ) θ := by
  apply hasDerivAt_pi.mpr; intro i; fin_cases i <;> simp [location,rad,mer,Pi.smul_apply,smul_eq_mul] <;>
    first | apply (((hasDerivAt_sin θ).mul_const (cos φ)).const_mul r).congr_deriv |
      apply (((hasDerivAt_sin θ).mul_const (sin φ)).const_mul r).congr_deriv |
      apply ((hasDerivAt_cos θ).const_mul r).congr_deriv
  all_goals ring

theorem Jphi (a b r θ φ : ℝ) : HasDerivAt (fun s=>location a b r θ s) ((r*sin θ) • az φ) φ := by
  apply hasDerivAt_pi.mpr; intro i; fin_cases i <;> simp [location,rad,az,Pi.smul_apply,smul_eq_mul] <;>
    first | apply (((hasDerivAt_cos φ).const_mul (sin θ)).const_mul r).congr_deriv |
      apply (((hasDerivAt_sin φ).const_mul (sin θ)).const_mul r).congr_deriv |
      exact hasDerivAt_const (φ:ℝ) (r*cos θ)
  all_goals ring

theorem mer_d (θ φ : ℝ) : HasDerivAt (fun s=>mer s φ) (-(rad θ φ)) θ := by
  apply hasDerivAt_pi.mpr; intro i; fin_cases i <;> simp [mer,rad,Pi.neg_apply] <;>
    first | simpa using (hasDerivAt_cos θ).mul_const (cos φ) |
      simpa using (hasDerivAt_cos θ).mul_const (sin φ) | exact (hasDerivAt_sin θ).neg

theorem az_d (φ : ℝ) : HasDerivAt az (eastD φ) φ := by
  apply hasDerivAt_pi.mpr; intro i; fin_cases i <;> simp [az,eastD] <;>
    first | exact (hasDerivAt_sin φ).neg | exact hasDerivAt_cos φ | exact hasDerivAt_const (φ:ℝ) (0:ℝ)

theorem dot_d {u v : ℝ→Three} {U V : Three} {s : ℝ} (A : HasDerivAt u U s) (B : HasDerivAt v V s) :
    HasDerivAt (fun t=>flatDot (u t) (v t)) (flatDot U (v s)+flatDot (u s) V) s := by
  apply (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(hasDerivAt_pi.mp A i).fun_mul (hasDerivAt_pi.mp B i))).congr_deriv
  simp [flatDot,Finset.sum_add_distrib]

def radialCurrent (F : Three→Three) (a b r θ φ : ℝ) := r^2*sin θ*flatDot (rad θ φ) (F (location a b r θ φ))
def polarCurrent (F : Three→Three) (a b r θ φ : ℝ) := r*sin θ*flatDot (mer θ φ) (F (location a b r θ φ))
def azimuthCurrent (F : Three→Three) (a b r θ φ : ℝ) := r*flatDot (az φ) (F (location a b r θ φ))
def chartCurrent (F : Three→Three) (a b : ℝ) (u : Three) : Three :=
  ![radialCurrent F a b (u 0) (u 1) (u 2),polarCurrent F a b (u 0) (u 1) (u 2),azimuthCurrent F a b (u 0) (u 1) (u 2)]

theorem dot_zero_left (v : Three) : flatDot 0 v=0 := by simp [flatDot]
theorem dot_smul_right (h : ℝ) (u v : Three) : flatDot u (h•v)=h*flatDot u v := by
  simp only [flatDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intros; ring
theorem dot_neg_left (u v : Three) : flatDot (-u) v= -flatDot u v := by simp [flatDot,Finset.sum_neg_distrib]

theorem chart_piola {F : Three→Three} (a b r θ φ : ℝ) {M : Three→L[ℝ]Three}
    (H : HasFDerivAt F M (location a b r θ φ)) :
    deriv (fun s=>radialCurrent F a b s θ φ) r+deriv (fun s=>polarCurrent F a b r s φ) θ+
    deriv (fun s=>azimuthCurrent F a b r θ s) φ=r^2*sin θ*coordTrace M := by
  have W:=H.comp_hasDerivAt r (Jrad a b r θ φ)
  have U:=H.comp_hasDerivAt θ (Jtheta a b r θ φ)
  have V:=H.comp_hasDerivAt φ (Jphi a b r θ φ)
  have D:=((((hasDerivAt_id' r).fun_pow 2).mul_const (sin θ)).fun_mul
    (dot_d (hasDerivAt_const r (rad θ φ)) W)).deriv
  have E:=(((hasDerivAt_sin θ).const_mul r).fun_mul (dot_d (mer_d θ φ) U)).deriv
  have K:=((dot_d (az_d φ) V).const_mul r).deriv
  change deriv _ r+deriv _ θ+deriv _ φ=_
  unfold radialCurrent polarCurrent azimuthCurrent
  simp only [Function.comp_apply] at D E K
  rw [D,E,K]
  simp only [Function.comp_apply,dot_zero_left,zero_add,map_smul,dot_smul_right,dot_neg_left]
  linear_combination r*(frame_cancellation θ φ (F (location a b r θ φ)))+
    r^2*sin θ*(resolution_trace M θ φ)

#print axioms chart_piola
end AdS4CFT3.BulkBallGravity
