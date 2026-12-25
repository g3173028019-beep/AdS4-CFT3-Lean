import AdS4CFT3.TwistedABJMPhysicalRootChart
import AdS4CFT3.TwistedABJMActivePhysicalPersistence
/-! # True local original Cartan branches over chemical parameters
An active regular symmetric coefficient branch can be lifted to a
local smooth ordered Cartan branch using the inverse characteristic
chart. Every root realization of an active quotient point is active
physical, not only a chosen representative. The phase parameters
of interest are balanced; no claim of physical vacua away from
that subspace is used. -/
noncomputable section
open scoped Classical Matrix Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix
variable {N:ℕ}

theorem regular_original_permutation {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y){z w:CoeffPoint N}
    (V:OriginalRegularVacuum k τ Y z)(E:WeylEquivalent z w):
    OriginalRegularVacuum k τ Y w:=by
  obtain ⟨ex,ey,X,Z⟩:=E
  have wx:lowerTuple w=lowerTuple z∘ex.symm:=by
    funext i
    have C:=congrFun X (ex.symm i)
    simpa using C.symm
  have wy:upperTuple w=upperTuple z∘ey.symm:=by
    funext j
    have C:=congrFun Z (ey.symm j)
    simpa using C.symm
  have R:configurationRegular Y (lowerTuple w) (upperTuple w):=by
    rw [wx,wy]
    exact ⟨fun i=>V.2.2.1.1 (ex.symm i),fun j=>V.2.2.1.2.1 (ey.symm j),
      fun i j=>V.2.2.1.2.2 (ex.symm i) (ey.symm j)⟩
  have CQ:quotientRows k τ Y (coefficientMap w)=0:=by
    rw [←coefficientMap_permutation_invariant ⟨ex,ey,X,Z⟩]
    exact true_vacuum_zero_quotient_rows ny B z V.1 V.2.1 V.2.2.1 V.2.2.2
  exact ⟨wx ▸ V.1.comp ex.symm.injective,wy ▸ V.2.1.comp ey.symm.injective,
    R,zero_quotient_recovers_original ny B w R CQ⟩

theorem active_quotient_every_root_active {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y){z:CoeffPoint N}
    (A:ActiveQuotientVacuum k τ Y (coefficientMap z)):
    ActiveOriginalVacuum k τ Y z:=by
  obtain ⟨w,E⟩:=activeQuotient_realized ny B (⟨coefficientMap z,A⟩:ActiveQuotientPoint N k τ Y)
  have P:WeylEquivalent w.val z:=(coefficientMap_equal_iff_Weyl w.property.1.1 w.property.1.2.1).mp E
  have V:=regular_original_permutation ny B w.property.1 P
  exact ⟨V,(actual_handle_nonzero_iff_quotient_det ny B V).mpr A.2⟩

theorem active_original_continuous_branch {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint N)
    (V:ActiveOriginalVacuum k τ Y z):
    ∃G:Flavors→CoeffPoint N,
      G Y=z∧ContDiffAt ℂ 2 G Y∧
      (∀ᶠy in 𝓝 Y,balanced y→ActiveOriginalVacuum k τ y (G y))∧
      (∀ᶠp:JointParam N in 𝓝 (Y,coefficientMap z),
        quotientRows k τ p.1 p.2=0↔coefficientMap (G p.1)=p.2):=by
  have A:=activeOriginal_to_quotient ny B (⟨z,V⟩:ActiveOriginalPoint N k τ Y)
  obtain ⟨F,E,Fs,Fa,Fu⟩:=actual_active_quotient_branch_persistence ny (coefficientMap z) A
  obtain ⟨R,R0,Rs,RR,_⟩:=local_physical_root_chart V.1.1 V.1.2.1
  let G:=R∘F
  have Ft:Tendsto F (𝓝 Y) (𝓝 (coefficientMap z)):=by simpa only [E] using Fs.continuousAt.tendsto
  have eq:∀ᶠy in 𝓝 Y,coefficientMap (G y)=F y:=Ft.eventually RR
  have nonzero:∀ᶠy in 𝓝 Y,∀a,y a≠0:=by
    apply eventually_all.mpr
    intro a;exact (continuous_apply a).continuousAt.eventually_ne (ny a)
  have Rs':ContDiffAt ℂ 2 R (F Y):=by rw [E];exact Rs
  refine ⟨G,by simp [G,E,R0],Rs'.comp Y Fs,?_,?_⟩
  · filter_upwards [Fa,eq,nonzero] with y H C Ny By
    exact active_quotient_every_root_active Ny By (by rw [C];exact H.1)
  · have EQ:∀ᶠp:JointParam N in 𝓝 (Y,coefficientMap z),coefficientMap (G p.1)=F p.1:=
      ((continuous_fst : Continuous (Prod.fst : JointParam N→Flavors)).continuousAt (x:=(Y,coefficientMap z))).tendsto.eventually eq
    filter_upwards [Fu,EQ] with p H Q
    simpa only [Q] using H

#print axioms active_original_continuous_branch
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
