import AdS4CFT3.GeometricDiracModes
/-! # Intertwining of the independent Dirac matrix with the genuine S³ differential operator -/
noncomputable section
namespace AdS4CFT3.OneLoop.Frame
open AdS4CFT3.OneLoop.Angular
def orbital {l : ℕ} (x y : ℂ) (r : Fin (l+1)) (q : H) := mode x y r (l-r.val) q
/-- A nearest-neighbor lowering sum including the bottom state. -/
theorem lowerSum {l:ℕ} (x y c:ℂ) (r : Fin (l+1)) (q:H) :
    (∑z : Fin (l+1),(if z.val+1=r.val then c*(r.val:ℂ) else 0)*orbital x y z q)=
      c*(r.val:ℂ)*mode x y (r.val-1) (l-r.val+1) q := by
  by_cases hz : r.val=0
  · simp [hz]
  · let t : Fin (l+1):=⟨r.val-1,by have:=r.isLt;omega⟩
    have hiff (z : Fin (l+1)) : z.val+1=r.val ↔ z=t := by
      rw [Fin.ext_iff];change z.val+1 = r.val ↔ z.val=r.val-1;omega
    simp only [hiff,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,orbital]
    have h : l-(r.val-1)=l-r.val+1 := by have:=r.isLt;omega
    change c*(r.val:ℂ)*mode x y (r.val-1) (l-(r.val-1)) q=_
    rw [h]
theorem raiseSum {l:ℕ} (x y c:ℂ) (r : Fin (l+1)) (q:H) :
    (∑z : Fin (l+1),(if z.val=r.val+1 then c*((l:ℂ)-r.val) else 0)*orbital x y z q)=
      c*((l-r.val:ℕ):ℂ)*mode x y (r.val+1) (l-r.val-1) q := by
  have hr : r.val≤l := by have:=r.isLt;omega
  rw [Nat.cast_sub hr]
  by_cases hz : r.val=l
  · simp [hz]
  · let t : Fin (l+1):=⟨r.val+1,by omega⟩
    have hiff (z : Fin (l+1)) : z.val=r.val+1 ↔ z=t := by rw [Fin.ext_iff]
    simp only [hiff,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,orbital]
    have h : l-(r.val+1)=l-r.val-1 := by omega
    change c*((l:ℂ)-r.val)*mode x y (r.val+1) (l-(r.val+1)) q=_
    rw [h]
def spinOrb {l : ℕ} (x y:ℂ) (b:Raw l) : SpinField :=
  if b.1=0 then up (orbital x y b.2) else down (orbital x y b.2)
/-- Each matrix column exactly synthesizes the *geometric* Dirac derivative of
the corresponding mode. All matrix entries come from the independently
defined product representation whose full characteristic polynomial was proved. -/
theorem dirac_intertwines {l : ℕ} (x y : ℂ) (b : Raw l) {q : H} (hq : ‖q‖=1) :
    geometricDirac (spinOrb x y b) q =
      (fun a => ∑z : Fin (l+1),diracMatrix l (a,z) b*orbital x y z q) := by
  rcases b with ⟨b,r⟩
  have hs : r.val≤l := by have:=r.isLt;omega
  fin_cases b
  · change geometricDirac (up (mode x y r (l-r.val))) q=_
    rw [dirac_on_up_mode _ _ _ _ hq]
    funext a;fin_cases a
    · simp [diracMatrix,productSpinOrbit,orbital,ite_mul,magnetic,Nat.cast_sub hs]
      push_cast;ring_nf;simp
    · symm;exact raiseSum x y 2 r q
  · change geometricDirac (down (mode x y r (l-r.val))) q=_
    rw [dirac_on_down_mode _ _ _ _ hq]
    funext a;fin_cases a
    · symm;exact lowerSum x y 2 r q
    · simp [diracMatrix,productSpinOrbit,orbital,ite_mul,magnetic,Nat.cast_sub hs]
      push_cast;ring_nf;simp
#print axioms dirac_intertwines
end AdS4CFT3.OneLoop.Frame
