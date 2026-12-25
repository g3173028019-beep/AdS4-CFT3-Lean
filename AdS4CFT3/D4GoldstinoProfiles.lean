import AdS4CFT3.D4FermionModes
import Mathlib.Analysis.Calculus.Deriv.Star
/-! Explicit lowest charged spinor profiles on S⁵→CP². At every unit
vector z, the positive g(z)=z†a and v(z)=z×a, and their opposite
branch, reconstruct the entire corresponding fibre from arbitrary a∈ℂ³.
We differentiate the actual polynomials along horizontal real curves;
both the horizontal covector and the nontrivial charged line vary. -/
noncomputable section
namespace AdS4CFT3.D4GoldstinoProfiles
abbrev Z:=Fin 3→ℂ
def dot (a b:Z):ℂ:=∑i,a i*b i
def bar (a:Z):Z:=fun i=>star (a i)
def cross (a b:Z):Z:=![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
def normed (z:Z):Prop:=dot (bar z) z=1
def horiz (z u:Z):Prop:=dot (bar z) u=0
def proj (z v:Z):Z:=v-dot z v • bar z
def plus (z a:Z):Z × ℂ :=(cross z a,dot (bar z) a)
def minus (z b:Z):ℂ × Z :=(-dot z b,proj z b)
theorem dot_comm (a b:Z):dot a b=dot b a:=by simp [dot,mul_comm]
theorem dot_add (a b c:Z):dot a (b+c)=dot a b+dot a c:=by simp [dot,mul_add,Finset.sum_add_distrib]
theorem dot_sub (a b c:Z):dot a (b-c)=dot a b-dot a c:=by simp [dot,mul_sub,Finset.sum_sub_distrib]
theorem dot_smul (a b:Z) (c:ℂ):dot a (c • b)=c*dot a b:=by simp [dot,Finset.mul_sum,smul_eq_mul,mul_left_comm]
theorem cyclic (a b c:Z):dot a (cross b c)=dot (cross a b) c:=by simp [dot,cross,Fin.sum_univ_three];ring
theorem double (a b c:Z):cross a (cross b c)=dot a c • b-dot a b • c:=by
 funext i;fin_cases i <;> simp [cross,dot,Fin.sum_univ_three,smul_eq_mul] <;> ring
theorem cross_self (a b:Z):dot a (cross a b)=0:=by simp [dot,cross,Fin.sum_univ_three];ring
theorem cross_smul (a b:Z) (c:ℂ):cross a (c • b)=c • cross a b:=by
 funext i;fin_cases i <;> simp [cross,smul_eq_mul] <;> ring
theorem cross_sub (a b c:Z):cross a (b-c)=cross a b-cross a c:=by
 funext i;fin_cases i <;> simp [cross] <;> ring
theorem bar_cross (a b:Z):bar (cross a b)=cross (bar a) (bar b):=by
 funext i;fin_cases i <;> simp [bar,cross,star_mul,mul_comm]
theorem dot_bar (a b:Z):dot (bar a) (bar b)=star (dot a b):=by simp [bar,dot,star_sum,star_mul,mul_comm]
theorem anti (a b:Z):cross a b= -cross b a:=by funext i;fin_cases i <;> simp [cross] <;> ring
theorem projected (z v:Z) (hz:normed z):dot z (proj z v)=0:=by
 unfold proj;rw [dot_sub,dot_smul,dot_comm z (bar z),show dot (bar z) z=1 from hz];ring
theorem plus_inv (z a:Z) (hz:normed z):
 (plus z a).2 • z-cross (bar z) (plus z a).1=a:=by
 change dot (bar z) a • z-cross (bar z) (cross z a)=_;rw [double,hz,one_smul];abel
theorem plus_onto (z v:Z) (g:ℂ) (hz:normed z) (h:dot z v=0):
 plus z (g • z-cross (bar z) v)=(v,g):=by
 apply Prod.ext
 · change cross z (g • z-cross (bar z) v)=v
   rw [cross_sub,cross_smul,double,h,dot_comm z (bar z),hz,zero_smul,one_smul]
   have C:cross z z=0:=by funext i;fin_cases i <;> simp [cross,mul_comm]
   rw [C];simp
 · change dot (bar z) (g • z-cross (bar z) v)=g
   rw [dot_sub,dot_smul,hz,cross_self];ring
theorem minus_inv (z b:Z): (minus z b).2-(minus z b).1 • bar z=b:=by
 change b-dot z b • bar z-(-dot z b) • bar z=b;module
theorem minus_onto (z v:Z) (f:ℂ) (hz:normed z) (h:dot z v=0):
 minus z (v-f • bar z)=(f,v):=by
 apply Prod.ext
 · change -dot z (v-f • bar z)=f;rw [dot_sub,dot_smul,h,dot_comm z (bar z),hz];ring
 · change v-f • bar z-dot z (v-f • bar z) • bar z=v
   rw [dot_sub,dot_smul,h,dot_comm z (bar z),hz];module
/-- Horizontal Chern derivatives of the two components, with all
metric projections performed. -/
theorem plus_jet (z u a:Z) (hz:normed z) (hu:horiz z u):
 proj z (cross u a)= -(plus z a).2 • cross z u ∧
 dot (bar u) a=dot (bar (cross z u)) (plus z a).1:=by
 have U:dot u (bar z)=0:=by rw [dot_comm];exact hu
 have V:dot (bar u) z=0:=by
  have E:=congrArg star (show dot (bar z) u=0 from hu)
  rw [←dot_bar] at E
  simpa [bar,dot,mul_comm] using E
 have e:=plus_inv z a hz
 constructor
 · conv_lhs=>rw [←e]
   rw [cross_sub,cross_smul,double,U,zero_smul,sub_zero,anti u z]
   unfold proj
   rw [dot_sub,dot_smul,dot_smul,dot_comm z (bar z),hz]
   have c:dot z (-cross z u)=0:=by change (∑i,z i*(-cross z u i))=0;simp [cross,Fin.sum_univ_three];ring
   rw [c];module
 · conv_lhs=>rw [←e]
   rw [dot_sub,dot_smul,V,cyclic,bar_cross,anti (bar u) (bar z)]
   change _-dot (-cross (bar z) (bar u)) _=_
   simp [dot,Fin.sum_univ_three] <;> ring
theorem minus_jet (z u b:Z) (hz:normed z) (hu:horiz z u):
 -dot u b= -dot u (minus z b).2 ∧
 proj z (-(dot u b) • bar z-(dot z b) • bar u)=(minus z b).1 • bar u:=by
 have U:dot u (bar z)=0:=by rw [dot_comm];exact hu
 have V:dot z (bar u)=0:=by
  have E:=congrArg star (show dot (bar z) u=0 from hu);rw [←dot_bar] at E
  simpa [bar,dot] using E
 constructor
 · change -dot u b= -dot u (b-dot z b • bar z);rw [dot_sub,dot_smul,U];ring
 · unfold proj;rw [dot_sub,dot_smul,dot_smul,dot_comm z (bar z),hz,V];change _= -(dot z b) • bar u;module
theorem point_deriv {z:ℝ→Z} {t:ℝ} {u:Z} (d:∀i,HasDerivAt (fun s=>z s i) (u i) t) (a:Z):
 (∀i,HasDerivAt (fun s=> (plus (z s) a).1 i) (cross u a i) t) ∧
 HasDerivAt (fun s=> (plus (z s) a).2) (dot (bar u) a) t ∧
 HasDerivAt (fun s=> (minus (z s) a).1) (-dot u a) t ∧
 (∀i,HasDerivAt (fun s=> (minus (z s) a).2 i)
         (-(dot u a)*star (z t i)-(dot (z t) a)*star (u i)) t):=by
 have D:HasDerivAt (fun s=>dot (z s) a) (dot u a) t:=by
  simp only [dot,Fin.sum_univ_three];exact (((d 0).mul_const _).add ((d 1).mul_const _)).add ((d 2).mul_const _)
 refine ⟨?_,?_,D.neg,?_⟩
 · intro i;fin_cases i <;> simp only [plus,cross,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
   all_goals exact ((d _).mul_const _).sub ((d _).mul_const _)
 · simp only [plus,dot,bar,Fin.sum_univ_three];exact (((d 0).star.mul_const _).add ((d 1).star.mul_const _)).add ((d 2).star.mul_const _)
 · intro i
   convert (hasDerivAt_const t (a i)).sub (D.mul (d i).star) using 1
   · rfl
   · simp [minus,proj,bar,smul_eq_mul];ring
end AdS4CFT3.D4GoldstinoProfiles
#print axioms AdS4CFT3.D4GoldstinoProfiles.plus_jet
#print axioms AdS4CFT3.D4GoldstinoProfiles.point_deriv
