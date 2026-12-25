import AdS4CFT3.MellinEvenKKMackQ
import AdS4CFT3.MellinEvenKKElastic
/-! # Quantitative scalar descendant and tree contact kinematics

All nine coefficients of g_{Δ+2a+2,j+2c−2} in the Y₁₁ superblock are
the explicit standard N=8 superblock prescription, CLPY 1406.4814 (C.31).
The CGP 1209.4355 (31),(118),(166) normalization combines their
2^(−J) lightcone coefficient with the CLPY lightcone normalization.
The four physical Γ-functions at a block pole cancel the external
Mellin measure except for the angular Barnes kernel, established here.
No OPE data, eigenvalues or low-spin numbers are inputs. -/
namespace AdS4CFT3.MellinEvenKKDescendantKinematics
open Finset Polynomial MellinEvenKKMackQ MellinEvenKKOPE MellinEvenKKMack
open MellinEvenKKNewton MellinEvenKKPolyBarnes
noncomputable section
def block (D j:ℕ)(a c:Fin 3):ℚ:=
  let d:ℚ:=D;let j:ℚ:=j;let u:=d-j;let w:=d+j
  match a,c with
  | 0,0 => 32*(j-1)*j*(u+1)*(u-1)/((2*j-1)*(2*j+1)*(u+2)*u)
  | 0,1 => 64*j*(j+1)*(u-1)*w/(3*(2*j-1)*(2*j+3)*u*(w+1))
  | 0,2 => 32*(j+1)*(j+2)*w*(w+2)/((2*j+1)*(2*j+3)*(w+1)*(w+3))
  | 1,0 => 256*(d+2)*(d+3)*(j-1)*j*(u+3)*(u+1)*(u-1)*w/(3*(2*d+3)*(2*d+7)*(4*j*j-1)*(u+4)*(u+2)*u*(w+1))
  | 1,1 => 512*(d+2)*(d+3)*j*(j+1)*(u+1)*(u-1)*w*(w+2)/(9*(2*d+3)*(2*d+7)*(2*j-1)*(2*j+3)*(u+2)*u*(w+1)*(w+3))
  | 1,2 => 256*(d+2)*(d+3)*(j+1)*(j+2)*(u-1)*w*(w+2)*(w+4)/(3*(2*d+3)*(2*d+7)*(2*j+1)*(2*j+3)*u*(w+1)*(w+3)*(w+5))
  | 2,0 => 512*(d+3)^2*(d+4)^2*(j-1)*j*(u+5)*(u+3)*(u+1)*(u-1)*w*(w+2)/((2*d+5)*(2*d+7)^2*(2*d+9)*(2*j-1)*(2*j+1)*(u+6)*(u+4)*(u+2)*u*(w+1)*(w+3))
  | 2,1 => 1024*(d+3)^2*(d+4)^2*j*(j+1)*(u+3)*(u+1)*(u-1)*w*(w+2)*(w+4)/(3*(2*d+5)*(2*d+7)^2*(2*d+9)*(2*j-1)*(2*j+3)*(u+4)*(u+2)*u*(w+1)*(w+3)*(w+5))
  | 2,2 => 512*(d+3)^2*(d+4)^2*(j+1)*(j+2)*(u+1)*(u-1)*w*(w+2)*(w+4)*(w+6)/((2*d+5)*(2*d+7)^2*(2*d+9)*(2*j+1)*(2*j+3)*(u+2)*u*(w+1)*(w+3)*(w+5)*(w+7))
def nrm (D J:ℕ):ℚ:=MellinTwistFourOPE.hf J/(4^D*J.factorial)
def mag (D J lev:ℕ):ℚ:=2^J*nrm D J*(D+J-1).factorial*r (D-1) J/
  (4^J*((D+J)/2-1).factorial^4*lev.factorial*r ((D:ℚ)-1/2) lev)
def wq (t m j:ℕ)(a c:Fin 3):ℚ:=block (2*t+2+j) j a c*mag (dim t j a) (spin j c) (m-t-gap a c)/2
def phys : Weights:=fun t m j a c=>(wq t m j a c:ℂ)
def theta (D J lev:ℕ):ℚ:=(D:ℚ)-J+2*lev
def rowEval (t m j:ℕ)(v:ℚ):ℚ:=∑a:Fin 3,∑c:Fin 3,
    if 2≤j+2*c.val ∧ t+gap a c≤m then
      let D:=dim t j a;let J:=spin j c;let n:=m-t-gap a c
      wq t m j a c*value (3/2) (3/2-(D:ℚ)) (theta D J n) v J else 0
theorem residue_value (t m j:ℕ)(v:ℚ):(residue phys t m j).eval (v:ℂ)=(rowEval t m j v:ℂ):=by
  simp only [residue,rowEval,eval_finsetSum,Rat.cast_sum]
  apply sum_congr rfl;intro a _;apply sum_congr rfl;intro c _
  split_ifs <;>simp only [eval_zero,Rat.cast_zero,eval_mul,eval_C,phys,Rat.cast_mul]
  rw [evaluates];unfold descendant theta;push_cast;rfl
def sub (t m j J:ℕ):ℚ:=numeric m (J+2) (fun r=>rowEval t m j (-(((m:ℚ)+1)/2)-r))
theorem sub_actual (t m j J:ℕ)(hj:j≤2):projection m (J+2) (residue phys t m j)=(sub t m j J:ℂ):=by
  apply formula _ _ _ ((bound ..).trans (by omega))
  intro k hk;rw [←residue_value];congr 1;unfold MellinEvenKKBarnes.d;push_cast;rfl
def lead (m j:ℕ):ℚ:=nrm (2*m+j+4) (j+2)*block (2*m+2+j) j 0 2/2
theorem lead_real (m j:ℕ):(lead m j:ℝ)=leadWeight m j:=by
  unfold leadWeight;dsimp only
  rw [show (j:ℝ)+5/2=(((j+2:ℕ):ℝ)+1/2) by push_cast;ring,MellinTwistFourOPE.halfG]
  unfold lead nrm block
  push_cast;have hn:=Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hn] <;>ring
def q0 (s:ℚ):ℚ:=-4*(9009*s^7-90090*s^6-776664*s^5+11493664*s^4-39224192*s^3+97650176*s^2-108709888*s+51118080)/81
def q2 (s:ℚ):ℚ:=256*(3003*s^5+10395*s^4-404166*s^3-275744*s^2-1173376*s-72320)/27
def q4 (s:ℚ):ℚ:=-7168*(143*s^3+2486*s^2+5680*s+5152)/3
def elastic (s v:ℚ):ℚ:=q0 s+q2 s*v^2+q4 s*v^4
theorem elastic_val (s v:ℚ):(elastic s v:ℂ)=(MellinEvenKKElastic.pol s).eval (v:ℂ):=by
  simp only [MellinEvenKKElastic.pol,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  unfold elastic q0 q2 q4 MellinEvenKKElastic.q₀ MellinEvenKKElastic.q₂ MellinEvenKKElastic.q₄
  push_cast;rfl
def raw (m j:ℕ):ℚ:=-1/(m.factorial:ℚ)^2*numeric m (j+2) (fun r=>elastic (2*m+2) (-(((m:ℚ)+1)/2)-r))
theorem raw_actual (m i:ℕ):MellinEvenKKElastic.logAt m i=(raw m (2*i):ℂ):=by
  unfold raw MellinEvenKKElastic.logAt
  have H:projection m (2*i+2) (MellinEvenKKElastic.pol (MellinEvenKKWard.p m))= _ :=
    formula _ _ _ (MellinEvenKKElastic.deg _) (fun r=>elastic (2*m+2) (-(((m:ℚ)+1)/2)-r)) (by
      intro k hk;rw [elastic_val];unfold MellinEvenKKWard.p MellinEvenKKBarnes.d;push_cast;rfl)
  rw [H];simp only [MellinEvenKKPole.weight,zero_le,if_true,pow_zero,Nat.sub_zero,mul_one]
  push_cast;ring
#print axioms sub_actual
#print axioms raw_actual
end
end AdS4CFT3.MellinEvenKKDescendantKinematics
