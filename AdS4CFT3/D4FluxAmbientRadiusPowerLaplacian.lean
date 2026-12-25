import AdS4CFT3.D4FluxAmbientDualRadialOscillator

/-! # All-order radial-square polynomial powers under the actual Laplacian

Repeated scalar radius multiplication preserves exterior grade,
raises the actual Euler degree by two each time, and its Laplacian
commutator is the universal dimension-eight coefficient
4(j+1)(m+j+4) on a homogeneous coefficient-degree m form.
This exact identity provides a constructive proof of Laplacian
surjectivity on finite homogeneous polynomial shells. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientRadiusPowerLaplacian
open D4FluxAmbientFormOscillator D4FluxAmbientFormGradeShift D4FluxAmbientDualRadialOscillator
variable {V:Type*} [AddCommGroup V] [Module ℂ V] (A:Ops V)

def radiusPower:ℕ→End V
  | 0=>LinearMap.id
  | j+1=>(radiusSquare A).comp (radiusPower j)
theorem radius_zero (T:V):radiusPower A 0 T=T:=rfl
theorem radius_succ (j:ℕ) (T:V):radiusPower A (j+1) T=radiusSquare A (radiusPower A j T):=rfl
theorem radius_commute (j:ℕ) (T:V):
    radiusPower A j (radiusSquare A T)=radiusSquare A (radiusPower A j T):=by
  induction j with
  | zero=>rfl
  | succ j IH=>rw [radius_succ,IH,radius_succ]
theorem radius_grade (j:ℕ) (T:V):degree A (radiusPower A j T)=radiusPower A j (degree A T):=by
  induction j with
  | zero=>rfl
  | succ j IH=>rw [radius_succ,degree_radiusSquare,IH,radius_succ]
theorem radius_euler {m:ℂ} {T:V} (h:euler A T=m • T) (j:ℕ):
    euler A (radiusPower A j T)=(m+2*(j:ℂ)) • radiusPower A j T:=by
  induction j with
  | zero=>simpa [radius_zero] using h
  | succ j IH=>
    rw [radius_succ,euler_radiusSquare,IH,map_smul,←add_smul,Nat.cast_succ]
    congr 1
    ring
theorem lap_euler (T:V):euler A (lap A T)=lap A (euler A T)-(2:ℂ) • lap A T:=by
  simp only [lap,compose_apply,map_sum,euler_p,map_sub,Finset.sum_sub_distrib,two_smul]
  abel
theorem lap_grade (T:V):degree A (lap A T)=lap A (degree A T):=by
  simp only [lap,compose_apply,map_sum,degree_p]

theorem lap_radiusPower {m:ℂ} {T:V} (h:euler A T=m • T) (j:ℕ):
    lap A (radiusPower A (j+1) T)=radiusPower A (j+1) (lap A T)+
      (4*((j:ℂ)+1)*(m+(j:ℂ)+4)) • radiusPower A j T:=by
  induction j with
  | zero=>
    simp only [radius_succ,radius_zero,Nat.cast_zero,zero_add,add_zero]
    rw [lap_radiusSquare,h,smul_smul]
    module
  | succ j IH=>
    rw [radius_succ,lap_radiusSquare,IH,map_add,map_smul,radius_euler A h,smul_smul]
    rw [←radius_succ,←radius_succ]
    push_cast
    module
end D4FluxAmbientRadiusPowerLaplacian
#print axioms AdS4CFT3.D4FluxAmbientRadiusPowerLaplacian.lap_radiusPower
#print axioms AdS4CFT3.D4FluxAmbientRadiusPowerLaplacian.radius_euler
