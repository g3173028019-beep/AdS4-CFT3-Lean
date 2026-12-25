import AdS4CFT3.D4GoldstinoProfiles
/-! A unitary, correctly oriented adapted frame exists at every point of
the Hopf sphere, not only on the distinguished affine chart. Complex
cross products are covectors; the conjugate is essential in the third
column of an SU(3) frame. -/
noncomputable section
namespace AdS4CFT3.D4GoldstinoAdapted
open D4GoldstinoProfiles
theorem barbar (z:Z):bar (bar z)=z:=by funext i;simp [bar]
theorem bar_smul (c:ℂ) (z:Z):bar (c • z)=star c • bar z:=by funext i;simp [bar,smul_eq_mul,star_mul,mul_comm]
theorem dual (z v:Z):dot (bar v) z=star (dot (bar z) v):=by rw [←dot_bar,barbar,dot_comm]
theorem lagrange (a b c d:Z):dot (cross a b) (cross c d)=dot a c*dot b d-dot a d*dot b c:=by
 simp [dot,cross,Fin.sum_univ_three];ring
structure Frame where
 z:Z
 u:Z
 v:Z
 normZ:normed z
 normU:normed u
 normV:normed v
 zu:horiz z u
 zv:horiz z v
 uv:horiz u v
 orient:cross z u=bar v
theorem fromPair (z u:Z) (hz:normed z) (hu:normed u) (h:horiz z u):∃f:Frame,f.z=z ∧ f.u=u:=by
 let v:=bar (cross z u)
 have zv:horiz z v:=by
  change dot (bar z) (bar (cross z u))=0;rw [dot_bar,cross_self];simp
 have uv:horiz u v:=by
  change dot (bar u) (bar (cross z u))=0;rw [dot_bar,anti z u];simp [dot,cross,Fin.sum_univ_three];ring
 have nv:normed v:=by
  change dot (bar (bar (cross z u))) (bar (cross z u))=1
  rw [barbar,bar_cross,lagrange,dot_comm z (bar z),dot_comm u (bar u),hz,hu]
  rw [dot_comm u (bar z),h];ring
 exact ⟨⟨z,u,v,hz,hu,nv,h,zv,uv,(barbar _).symm⟩,rfl,rfl⟩
def hh (z:Z):Z:=![ -star (z 1),star (z 0),0]
def len (z:Z):ℝ:=Complex.normSq (z 0)+Complex.normSq (z 1)
theorem hh_orth (z:Z):horiz z (hh z):=by simp [horiz,bar,dot,hh,Fin.sum_univ_three];ring
theorem hh_len (z:Z):dot (bar (hh z)) (hh z)=(len z:ℂ):=by
 simp [bar,hh,dot,len,Fin.sum_univ_three,Complex.normSq_apply,Complex.star_def]
 apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
theorem adapted (z:Z) (hz:normed z):∃f:Frame,f.z=z:=by
 by_cases h:len z=0
 · have A:0≤Complex.normSq (z 0):=Complex.normSq_nonneg _
   have B:0≤Complex.normSq (z 1):=Complex.normSq_nonneg _
   change Complex.normSq (z 0)+Complex.normSq (z 1)=0 at h
   have hz0:z 0=0:=Complex.normSq_eq_zero.mp (by linarith)
   let e:Z:=![1,0,0]
   obtain ⟨f,fz,_⟩:=fromPair z e hz (by norm_num [normed,e,bar,dot,Fin.sum_univ_three]) (by simp [horiz,e,bar,dot,Fin.sum_univ_three,hz0])
   exact ⟨f,fz⟩
 · have hp:0<len z:=lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Ne.symm h)
   let c:ℂ:=(Real.sqrt (len z):ℂ)⁻¹
   have cr:star c=c:=by simp [c,Complex.star_def]
   have n:normed (c • hh z):=by
    change dot (bar (c • hh z)) (c • hh z)=1
    rw [bar_smul,cr,dot_smul,dot_comm,dot_smul,dot_comm,hh_len]
    have S:((Real.sqrt (len z):ℂ))^2=(len z:ℂ):=by exact_mod_cast Real.sq_sqrt (le_of_lt hp)
    have q:(Real.sqrt (len z):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
    rw [←S];dsimp [c];field_simp [q]
   obtain ⟨f,fz,_⟩:=fromPair z _ hz n (by change dot (bar z) (c • hh z)=0;rw [dot_smul,hh_orth,mul_zero])
   exact ⟨f,fz⟩
theorem other (f:Frame):cross f.z f.v= -bar f.u:=by
 have e:f.v=bar (cross f.z f.u):=by rw [f.orient,barbar]
 rw [e,bar_cross,double,dot_comm f.z (bar f.u),dual f.z f.u,f.zu,star_zero,dot_comm f.z (bar f.z),f.normZ,zero_smul,one_smul,zero_sub]
def dir (f:Frame):Fin 4→Z:=![f.u,Complex.I • f.u,f.v,Complex.I • f.v]
theorem tangent (f:Frame) (i:Fin 4):horiz f.z (dir f i):=by
 fin_cases i
 · exact f.zu
 · change dot (bar f.z) (Complex.I • f.u)=0;rw [dot_smul,f.zu,mul_zero]
 · exact f.zv
 · change dot (bar f.z) (Complex.I • f.v)=0;rw [dot_smul,f.zv,mul_zero]
end AdS4CFT3.D4GoldstinoAdapted
#print axioms AdS4CFT3.D4GoldstinoAdapted.adapted
