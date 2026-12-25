import AdS4CFT3.TwistedABJMStarGenericHandleLimit
/-! # A full k×k family of distinct singular competitors at rank two
For a fixed admissible V seed, all kz rotated upper seed holonomies
have the same prescribed kth powers. Their lower and upper fundamental
Wilson sums distinguish the seed pairs (provided a+b≠0). These
gauge-invariant sums remain distinct on a common small punctured mass
neighborhood. Hence the genuine competing sector has at least k²
distinct Weyl orbits, not just a formal isolated fixture. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
namespace CollisionData
variable {k:ℕ}(D:CollisionData k){ω:ℂ}

def rotatedY (ω:ℂ)(i:Fin k):ℂ:=D.y₀*ω^i.val
def rotatedZ (ω:ℂ)(j:Fin k):ℂ:=D.z₀*ω^j.val

include D in
theorem root_of_unity_nonzero (w:IsPrimitiveRoot ω k):ω≠0:=by
  intro e;have eq:=w.pow_eq_one;rw [e,zero_pow D.pos.ne'] at eq;exact zero_ne_one eq

theorem rotatedY_power (w:IsPrimitiveRoot ω k)(i:Fin k):D.rotatedY ω i^k=D.τ*(D.a*D.b)^k:=by
  unfold rotatedY;rw [mul_pow,←pow_mul,Nat.mul_comm i.val k,pow_mul,w.pow_eq_one,one_pow,mul_one,D.yPower]
theorem rotatedZ_power (w:IsPrimitiveRoot ω k)(j:Fin k):D.τ*D.rotatedZ ω j^k=1:=by
  unfold rotatedZ;rw [mul_pow,←pow_mul,Nat.mul_comm j.val k,pow_mul,w.pow_eq_one,one_pow,mul_one,D.zPower]

theorem rotate_seed_data (w:IsPrimitiveRoot ω k)
    (A:D.τ*D.b^k≠1)(B:D.τ*D.a^k≠1)
    (C:D.τ^2*(D.a*D.b)^k≠1)(X:D.τ^2*D.a^(2*k)≠1)(Y:D.τ^2*D.b^(2*k)≠1)
    (i j:Fin k):
    ∃d:CollisionData k,d.a=D.a ∧ d.b=D.b ∧ d.τ=D.τ ∧
      d.y₀=D.rotatedY ω i ∧ d.z₀=D.rotatedZ ω j:=by
  let y:=D.rotatedY ω i;let z:=D.rotatedZ ω j
  have ny:y≠0:=mul_ne_zero D.ny (pow_ne_zero _ (D.root_of_unity_nonzero w))
  have nz:z≠0:=mul_ne_zero D.nz (pow_ne_zero _ (D.root_of_unity_nonzero w))
  have Yp:=D.rotatedY_power w i
  have Zp:=D.rotatedZ_power w j
  obtain ⟨NA,NB⟩:=normal_seed_nonzero D.na D.nb ny Yp A B
  obtain ⟨SAa,SAb,SBa,SBb⟩:=spectator_separation_from_holonomies D.na D.nb D.nt ny Yp Zp C X Y
  exact ⟨⟨D.a,D.b,D.τ,y,z,D.pos,D.na,D.nb,D.nt,ny,nz,D.distinct,Yp,Zp,NA,NB,SAa,SAb,SBa,SBb⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem distinct_rotated_seed_moments (w:IsPrimitiveRoot ω k)(nz:D.a+D.b≠0):
    Function.Injective (fun P:Fin k × Fin k=>
      (D.rotatedY ω P.1/D.a+D.rotatedY ω P.1/D.b,D.rotatedY ω P.1+D.rotatedZ ω P.2)):=by
  intro P Q eq
  have scale: (D.a⁻¹+D.b⁻¹)≠0:=by
    intro e;apply nz;have c:=congrArg (fun z:ℂ=>z*(D.a*D.b)) e
    field_simp [D.na,D.nb] at c;linear_combination c
  have l:=congrArg Prod.fst eq
  have y:D.rotatedY ω P.1=D.rotatedY ω Q.1:=by
    apply mul_right_cancel₀ scale
    calc
      _=D.rotatedY ω P.1/D.a+D.rotatedY ω P.1/D.b:=by ring
      _=D.rotatedY ω Q.1/D.a+D.rotatedY ω Q.1/D.b:=l
      _=_:=by ring
  have z:D.rotatedZ ω P.2=D.rotatedZ ω Q.2:=by
    have r:D.rotatedY ω P.1+D.rotatedZ ω P.2=D.rotatedY ω Q.1+D.rotatedZ ω Q.2:=congrArg Prod.snd eq
    rw [y] at r;exact add_left_cancel r
  apply Prod.ext
  · apply Fin.ext;exact w.pow_inj P.1.isLt Q.1.isLt (mul_left_cancel₀ D.ny y)
  · apply Fin.ext;exact w.pow_inj P.2.isLt Q.2.isLt (mul_left_cancel₀ D.nz z)

def WilsonPair (L U:Fin 2→ℂ):ℂ × ℂ:=(∑i:Fin 2,L i,∑j:Fin 2,U j)

theorem distinct_limit_Wilson_pairs_give_actual_distinct_orbits (L U L' U':Fin 2→ℂ)
    (h:WilsonPair L U≠WilsonPair L' U'):
    ¬∃σ ρ:Equiv.Perm (Fin 2),L'=L∘σ ∧ U'=U∘ρ:=by
  rintro ⟨σ,ρ,hL,hU⟩
  apply h;rw [hL,hU];unfold WilsonPair
  exact Prod.ext (Equiv.sum_comp σ L).symm (Equiv.sum_comp ρ U).symm

theorem all_rotated_collision_pairs_continue (w:IsPrimitiveRoot ω k)(nz:D.a+D.b≠0)
    (A:D.τ*D.b^k≠1)(B:D.τ*D.a^k≠1)
    (C:D.τ^2*(D.a*D.b)^k≠1)(X:D.τ^2*D.a^(2*k)≠1)(Y:D.τ^2*D.b^(2*k)≠1):
    ∃L U:(Fin k × Fin k)→ℂ→Fin 2→ℂ,
      (∀P,AnalyticAt ℂ (L P) 0 ∧ AnalyticAt ℂ (U P) 0) ∧
      (∀P,L P 0=![D.rotatedY ω P.1/D.a,D.rotatedY ω P.1/D.b] ∧ U P 0=![D.rotatedY ω P.1,D.rotatedZ ω P.2]) ∧
      ∀ᶠt:ℂ in 𝓝[≠] (0:ℂ),
        (Function.Injective (fun P=>WilsonPair (L P t) (U P t))) ∧
        ∀P,solutions k D.τ (pairedMass D.a D.b t) (L P t) (U P t) ∧
        configurationRegular (pairedMass D.a D.b t) (L P t) (U P t) ∧
        Function.Injective (L P t) ∧ Function.Injective (U P t):=by
  have seeds(P:Fin k × Fin k):∃L U:ℂ→Fin 2→ℂ,
      AnalyticAt ℂ L 0 ∧ AnalyticAt ℂ U 0 ∧
      L 0=![D.rotatedY ω P.1/D.a,D.rotatedY ω P.1/D.b] ∧ U 0=![D.rotatedY ω P.1,D.rotatedZ ω P.2] ∧
      ∀ᶠt:ℂ in 𝓝[≠](0:ℂ),solutions k D.τ (pairedMass D.a D.b t) (L t) (U t) ∧
        configurationRegular (pairedMass D.a D.b t) (L t) (U t) ∧ Function.Injective (L t) ∧ Function.Injective (U t):=by
    obtain ⟨d,da,db,dt,dy,dz⟩:=D.rotate_seed_data w A B C X Y P.1 P.2
    obtain ⟨L,U,la,ua,lb,ub,h⟩:=d.rank_two_singular_vacuum_exists
    exact ⟨L,U,la,ua,by simpa only [da,db,dy] using lb,by simpa only [dy,dz] using ub,
      by simpa only [da,db,dt] using h⟩
  choose L U LA UA LB UB H using seeds
  let M(P:Fin k × Fin k)(t:ℂ):ℂ × ℂ:=WilsonPair (L P t) (U P t)
  have M0(P:Fin k × Fin k):M P 0=(D.rotatedY ω P.1/D.a+D.rotatedY ω P.1/D.b,
      D.rotatedY ω P.1+D.rotatedZ ω P.2):=by
    change WilsonPair (L P 0) (U P 0)=_;rw [LB,UB];simp [WilsonPair,Fin.sum_univ_two]
  have mc(P:Fin k × Fin k):ContinuousAt (M P) 0:=by
    have l(i:Fin 2):ContinuousAt (fun t=>L P t i) 0:=(continuous_apply i).continuousAt.comp (LA P).continuousAt
    have u(i:Fin 2):ContinuousAt (fun t=>U P t i) 0:=(continuous_apply i).continuousAt.comp (UA P).continuousAt
    unfold M WilsonPair
    simp only [Fin.sum_univ_two]
    exact ((l 0).add (l 1)).prodMk ((u 0).add (u 1))
  have pair(P Q:Fin k × Fin k):∀ᶠt in 𝓝 (0:ℂ),M P t=M Q t→P=Q:=by
    by_cases h:P=Q
    · exact .of_forall (fun _ _=>h)
    · have base:M P 0≠M Q 0:=by
        intro e;apply h;apply D.distinct_rotated_seed_moments w nz
        exact (M0 P).symm.trans (e.trans (M0 Q))
      have E:=((mc P).sub (mc Q)).eventually_ne (sub_ne_zero.mpr base)
      filter_upwards [E] with t et;exact fun eq=>False.elim (et (sub_eq_zero.mpr eq))
  have distinct:∀ᶠt:ℂ in 𝓝 0,Function.Injective (fun P=>M P t):=by
    filter_upwards [eventually_all.mpr (fun P=>eventually_all.mpr (pair P))] with t E
    exact fun ⦃P Q⦄=>E P Q
  refine ⟨L,U,fun P=>⟨LA P,UA P⟩,fun P=>⟨LB P,UB P⟩,?_⟩
  filter_upwards [distinct.filter_mono nhdsWithin_le_nhds,eventually_all.mpr H] with t A B
  exact ⟨A,B⟩

#print axioms all_rotated_collision_pairs_continue
end CollisionData
end AdS4CFT3.Twisted.CyclicSector.Star

