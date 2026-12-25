import AdS4CFT3.TwistedABJMMirrorInverseStarBranch
import AdS4CFT3.TwistedABJMStarMultipleCollidingVacua
/-! # V and inverse-V singular sectors cannot represent the same Weyl orbit
At the limiting reciprocal surface a direct V touches *every* lower
root, whereas its inverse has a spectator lower root with no incident
matter collision. This distinction is invariant under each independent
Weyl permutation. Continuity of the actual finite sets of holonomy
families then separates all direct/inverse orbits on a common punctured
neighborhood. No comparison of asymptotic pressure is implied. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter

def everyLowerTouchesPole {J:Type*}(a b:ℂ)(x y:J→ℂ):Prop:=
  ∀i,∃j,y j=a*x i∨y j=b*x i
def lowerPoleSpectator {J:Type*}(a b:ℂ)(x y:J→ℂ):Prop:=
  ∃i,∀j,y j≠a*x i∧y j≠b*x i

theorem lower_incidence_Weyl_invariant {J:Type*}(a b:ℂ)(x y:J→ℂ)(σ ρ:Equiv.Perm J):
    everyLowerTouchesPole a b (x∘σ) (y∘ρ)↔everyLowerTouchesPole a b x y:=by
  constructor
  · intro H i
    obtain ⟨j,E⟩:=H (σ.symm i)
    exact ⟨ρ j,by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using E⟩
  · intro H i
    obtain ⟨j,E⟩:=H (σ i)
    exact ⟨ρ.symm j,by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using E⟩

theorem direct_V_limit_every_lower_touches {k:ℕ}(D:CollisionData k):
    everyLowerTouchesPole D.a D.b ![D.y₀/D.a,D.y₀/D.b] ![D.y₀,D.z₀]:=by
  intro i;fin_cases i
  · refine ⟨0,Or.inl ?_⟩
    change D.y₀=D.a*(D.y₀/D.a)
    field_simp [D.na]
  · refine ⟨0,Or.inr ?_⟩
    change D.y₀=D.b*(D.y₀/D.b)
    field_simp [D.nb]

theorem inverse_V_limit_has_lower_spectator {k:ℕ}(D:CollisionData k){s:ℂ}(ns:s≠0):
    lowerPoleSpectator D.a⁻¹ D.b⁻¹ ![s*D.y₀,s*D.z₀] ![s*(D.y₀/D.a),s*(D.y₀/D.b)]:=by
  have noA:D.z₀≠D.a*(D.y₀/D.a) :=by
    intro E;apply D.specAa
    rw [E]
    field_simp [D.na,D.ny]
  have noB:D.z₀≠D.b*(D.y₀/D.b) :=by
    intro E;apply D.specBb
    rw [E]
    field_simp [D.nb,D.ny]
  have crossA:D.z₀≠D.b*(D.y₀/D.a):=by
    intro E;apply D.specAb
    rw [E];field_simp [D.na,D.ny]
  have crossB:D.z₀≠D.a*(D.y₀/D.b):=by
    intro E;apply D.specBa
    rw [E];field_simp [D.nb,D.ny]
  have mirrorNo {c u v:ℂ}(nc:c≠0)(H:v≠c*u):s*u≠c⁻¹*(s*v):=by
    intro E
    apply H
    apply mul_left_cancel₀ ns
    have Q:=congrArg (fun z:ℂ=>c*z) E
    rw [←mul_assoc c c⁻¹ (s*v),mul_inv_cancel₀ nc,one_mul] at Q
    linear_combination -Q
  refine ⟨1,?_⟩
  intro j;fin_cases j
  · exact ⟨mirrorNo D.na noA,mirrorNo D.nb crossA⟩
  · exact ⟨mirrorNo D.na crossB,mirrorNo D.nb noB⟩

theorem V_inverse_limit_not_Weyl {J:Type*}(a b:ℂ)(x y u v:J→ℂ)
    (H:everyLowerTouchesPole a b x y)(K:lowerPoleSpectator a b u v):
    ∀σ ρ:Equiv.Perm J,(u,v)≠(x∘σ,y∘ρ):=by
  intro σ ρ E
  have L:=congrArg Prod.fst E
  have U:=congrArg Prod.snd E
  change u=x∘σ at L
  change v=y∘ρ at U
  have all:everyLowerTouchesPole a b u v:=by
    rw [L,U,lower_incidence_Weyl_invariant a b x y σ ρ]
    exact H
  obtain ⟨i,none⟩:=K
  obtain ⟨j,e⟩:=all i
  exact e.elim (none j).1 (none j).2

theorem cross_V_inverse_orbits_eventually_distinct {J K L:Type*}
    [Fintype J][Fintype K][Fintype L][DecidableEq J]
    (a b:ℂ)(x y:K→ℂ→J→ℂ)(u v:L→ℂ→J→ℂ)
    (cx:∀p,ContinuousAt (x p) 0)(cy:∀p,ContinuousAt (y p) 0)
    (cu:∀q,ContinuousAt (u q) 0)(cv:∀q,ContinuousAt (v q) 0)
    (H:∀p,everyLowerTouchesPole a b (x p 0) (y p 0))
    (K':∀q,lowerPoleSpectator a b (u q 0) (v q 0)):
    ∀ᶠt:ℂ in 𝓝 0,∀p q,¬∃σ ρ:Equiv.Perm J,u q t=x p t∘σ ∧ v q t=y p t∘ρ:=by
  have sep(p:K)(q:L)(σ ρ:Equiv.Perm J):
      ∀ᶠt:ℂ in 𝓝 0,(u q t,v q t)≠(x p t∘σ,y p t∘ρ):=by
    have U:ContinuousAt (fun t=>(u q t,v q t)) 0:=(cu q).prodMk (cv q)
    have X:ContinuousAt (fun t=>x p t∘σ) 0:=continuousAt_pi.mpr
      (fun i=>(continuous_apply (σ i)).continuousAt.comp (cx p))
    have Y:ContinuousAt (fun t=>y p t∘ρ) 0:=continuousAt_pi.mpr
      (fun i=>(continuous_apply (ρ i)).continuousAt.comp (cy p))
    have V:=X.prodMk Y
    have E:=V_inverse_limit_not_Weyl a b (x p 0) (y p 0) (u q 0) (v q 0) (H p) (K' q) σ ρ
    have T:=((U.sub V)).eventually_ne (sub_ne_zero.mpr E)
    filter_upwards [T] with t Ht
    exact fun e=>Ht (sub_eq_zero.mpr e)
  filter_upwards [eventually_all.mpr (fun p=>eventually_all.mpr (fun q=>
    eventually_all.mpr (fun σ=>eventually_all.mpr (sep p q σ))))] with t E
  intro p q H
  obtain ⟨σ,ρ,e,f⟩:=H
  exact E p q σ ρ (Prod.ext e f)

#print axioms cross_V_inverse_orbits_eventually_distinct
end AdS4CFT3.Twisted.CyclicSector.Star

