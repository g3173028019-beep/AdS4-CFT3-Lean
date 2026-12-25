import AdS4CFT3.D4GoldstinoBand
import AdS4CFT3.D4GoldstinoAdapted
import AdS4CFT3.D4GoldstinoCliffordMatch
/-! Direct restriction test for the charged bottom spinors over the whole
wrapped CP². The left side is obtained from the *individual* spacetime
gravitino RR flux matrices. The right side differentiates their explicit
angular profiles in an oriented Fubini--Study normal frame. The temporal
equation and the dilatino/κ conditions are separately verified; the
comparison does not equate six modes merely by matching dimensions. -/
noncomputable section
namespace AdS4CFT3.D4GoldstinoMatch
open D4GoldstinoProfiles D4GoldstinoAdapted D4GoldstinoConnection D4GoldstinoCliffordMatch
def P (f:Frame) (v:Z) (g:ℂ):Triple:=(dot f.u v,dot f.v v,g)
def N (f:Frame) (g:ℂ) (v:Z):Triple:=(g,dot f.u v,dot f.v v)
theorem dleft (a b:Z) (c:ℂ):dot (c • a) b=c*dot a b:=by rw [dot_comm,dot_smul,dot_comm]
theorem negR (a b:Z):dot a (-b)= -dot a b:=by simp [dot,Finset.sum_neg_distrib]
theorem negL (a b:Z):dot (-a) b= -dot a b:=by rw [dot_comm,negR,dot_comm]
theorem bar_neg (a:Z):bar (-a)= -bar a:=by funext i;simp [bar]
theorem fp (f:Frame):dot f.u (bar f.u)=1 ∧ dot f.v (bar f.v)=1 ∧ dot f.u (bar f.v)=0 ∧ dot f.v (bar f.u)=0:=by
 refine ⟨(dot_comm _ _).trans f.normU,(dot_comm _ _).trans f.normV,?_,(dot_comm _ _).trans f.uv⟩
 rw [dot_comm,dual f.u f.v,f.uv,star_zero]
theorem high_geometry (f:Frame) (a:Z) (i:Fin 4):
 highJet (P f (plus f.z a).1 (plus f.z a).2) i=
 P f (proj f.z (cross (dir f i) a)) (dot (bar (dir f i)) a):=by
 rw [(plus_jet _ _ _ f.normZ (tangent f i)).1,(plus_jet _ _ _ f.normZ (tangent f i)).2]
 rcases fp f with ⟨u,v,uv,vu⟩
 fin_cases i <;> simp [P,highJet,dir,cross_smul,f.orient,other,bar_smul,barbar,bar_neg,dot_smul,dleft,negL,negR,u,v,uv,vu,Complex.star_def,Complex.conj_I,mul_comm,mul_assoc]
theorem low_geometry (f:Frame) (a:Z) (i:Fin 4):
 lowJet (N f (minus f.z a).1 (minus f.z a).2) i=
 N f (-dot (dir f i) a) (proj f.z (-(dot (dir f i) a) • bar f.z-(dot f.z a) • bar (dir f i))):=by
 rw [(minus_jet _ _ _ f.normZ (tangent f i)).2,(minus_jet _ _ _ f.normZ (tangent f i)).1]
 rcases fp f with ⟨u,v,uv,vu⟩
 fin_cases i <;> simp [N,lowJet,dir,bar_smul,dot_smul,dleft,negR,negL,u,v,uv,vu,Complex.star_def,Complex.conj_I,mul_comm,mul_assoc]
theorem spatial (f:Frame) (k:ℂ) (hk:k^2=1) (ext:Bool) (a:Z) (i:Fin 4):
 (transport i (high k ext (P f (plus f.z a).1 (plus f.z a).2))=
  high k ext (P f (proj f.z (cross (dir f i) a)) (dot (bar (dir f i)) a))) ∧
 (transport i (low k ext (N f (minus f.z a).1 (minus f.z a).2))=
  low k ext (N f (-dot (dir f i) a) (proj f.z (-(dot (dir f i) a) • bar f.z-(dot f.z a) • bar (dir f i))))) := by
 exact ⟨(high_matrix k hk _ _ i).trans (congrArg (high k ext) (high_geometry f a i)),
        (low_matrix k hk _ _ i).trans (congrArg (low k ext) (low_geometry f a i))⟩
end AdS4CFT3.D4GoldstinoMatch
#print axioms AdS4CFT3.D4GoldstinoMatch.spatial
