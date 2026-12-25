import AdS4CFT3.TwistedABJMPhysicalClusterBalance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! # Finite-rank radial escape: equal gauge-node ranks are necessary
A regular family which has a nonzero finite normalized shape in an
isolated radial cluster cannot run to zero or infinity with unequal
numbers of eigenvalues from the two original nodes. The power which
must vanish or diverge is k(|L|−|U|), independently of the rates of
the possibly singular *internal* matter factors. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector
open Filter Finset Complex
variable {ι:Type*}{F:Filter ι}[NeBot F]

theorem two_scale_zero_balance {s A B:ι→ℂ}{a b:ℂ}{m n:ℕ}
    (hs:Tendsto s F (𝓝 0))(sn:∀ᶠt in F,s t≠0)
    (hA:Tendsto A F (𝓝 a))(hB:Tendsto B F (𝓝 b))(na:a≠0)(nb:b≠0)
    (E:∀ᶠt in F,s t^m*A t=s t^n*B t):m=n:=by
  rcases lt_trichotomy m n with lt|eq|gt
  · let d:=n-m
    have dpos:0<d:=Nat.sub_pos_of_lt lt
    have nd:n=m+d:=by dsimp [d];omega
    have eq: A=ᶠ[F](fun t=>s t^d*B t):=by
      filter_upwards [E,sn] with t e nz
      apply mul_left_cancel₀ (pow_ne_zero m nz)
      simpa only [←mul_assoc,←pow_add,←nd] using e
    have lim:Tendsto A F (𝓝 (0:ℂ)):=by
      have p:=(hs.pow d).mul hB
      rw [zero_pow dpos.ne',zero_mul] at p
      exact p.congr' eq.symm
    exact False.elim (na (tendsto_nhds_unique hA lim))
  · exact eq
  · let d:=m-n
    have dpos:0<d:=Nat.sub_pos_of_lt gt
    have md:m=n+d:=by dsimp [d];omega
    have eq: B=ᶠ[F](fun t=>s t^d*A t):=by
      filter_upwards [E,sn] with t e nz
      apply mul_left_cancel₀ (pow_ne_zero n nz)
      simpa only [←mul_assoc,←pow_add,←md] using e.symm
    have lim:Tendsto B F (𝓝 (0:ℂ)):=by
      have p:=(hs.pow d).mul hA
      rw [zero_pow dpos.ne',zero_mul] at p
      exact p.congr' eq.symm
    exact False.elim (nb (tendsto_nhds_unique hB lim))

theorem two_scale_infinity_balance {s A B:ι→ℂ}{a b:ℂ}{m n:ℕ}
    (hs:Tendsto (fun t=> (s t)⁻¹) F (𝓝 0))(sn:∀ᶠt in F,s t≠0)
    (hA:Tendsto A F (𝓝 a))(hB:Tendsto B F (𝓝 b))(na:a≠0)(nb:b≠0)
    (E:∀ᶠt in F,s t^m*A t=s t^n*B t):m=n:=by
  have Ei:∀ᶠt in F,((s t)⁻¹)^n*A t=((s t)⁻¹)^m*B t:=by
    filter_upwards [E,sn] with t e nz
    have cancel (r q:ℕ):((s t)⁻¹)^(r+q)*(s t)^r=((s t)⁻¹)^q:=by
      rw [pow_add]
      calc
        _=(((s t)⁻¹)^r*(s t)^r)*((s t)⁻¹)^q:=by ring
        _=_:=by rw [←mul_pow,inv_mul_cancel₀ nz,one_pow,one_mul]
    calc
      _=((s t)⁻¹)^(m+n)*(s t^m*A t):=by rw [←mul_assoc,cancel m n]
      _=((s t)⁻¹)^(m+n)*(s t^n*B t):=by rw [e]
      _=_:=by rw [←mul_assoc,add_comm m n,cancel n m]
  exact (two_scale_zero_balance hs (sn.mono (fun _ h=>inv_ne_zero h)) hA hB na nb Ei).symm

theorem two_scale_equal_exponent_determinant {s A B:ι→ℂ}{a b:ℂ}{m:ℕ}
    (sn:∀ᶠt in F,s t≠0)(hA:Tendsto A F (𝓝 a))(hB:Tendsto B F (𝓝 b))
    (E:∀ᶠt in F,s t^m*A t=s t^m*B t):a=b:=by
  have eq:A=ᶠ[F]B:=by
    filter_upwards [sn,E] with t s e
    exact mul_left_cancel₀ (pow_ne_zero _ s) e
  exact tendsto_nhds_unique hA (hB.congr' eq.symm)

variable {J:Type*}[Fintype J][DecidableEq J]
def normalizedLowerBlock (Y:ι→Flavors)(x y X:ι→J→ℂ)(L U:Finset J)(k:ℕ)(t:ι):ℂ:=
    (∏i∈L,(X t i)^k)*outsideLower (Y t) (x t) (y t) L U
def normalizedUpperBlock (Y:ι→Flavors)(x y Z:ι→J→ℂ)(L U:Finset J)(k:ℕ)(τ:ℂ)(t:ι):ℂ:=
    τ^U.card*(∏j∈U,(Z t j)^k)*outsideUpper (Y t) (x t) (y t) L U

theorem physical_escape_equal_node_ranks (k:ℕ)(hk:0<k)(τ:ℂ)(Y:ι→Flavors)
    (x y X Z:ι→J→ℂ)(s:ι→ℂ)(L U:Finset J)
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (scale:∀ᶠt in F,(∀i∈L,x t i=s t*X t i) ∧ (∀j∈U,y t j=s t*Z t j))
    (sn:∀ᶠt in F,s t≠0)
    (radial:Tendsto s F (𝓝 0) ∨ Tendsto (fun t=>(s t)⁻¹) F (𝓝 0))
    {a b:ℂ}(na:a≠0)(nb:b≠0)
    (hL:Tendsto (normalizedLowerBlock Y x y X L U k) F (𝓝 a))
    (hU:Tendsto (normalizedUpperBlock Y x y Z L U k τ) F (𝓝 b)):
    L.card=U.card ∧ a=b:=by
  have E:∀ᶠt in F,s t^(k*L.card)*normalizedLowerBlock Y x y X L U k t=
      s t^(k*U.card)*normalizedUpperBlock Y x y Z L U k τ t:=by
    filter_upwards [S,scale] with t sol sc
    exact cluster_exact_common_scale sol L U sc.1 sc.2
  have rank:k*L.card=k*U.card:=radial.elim
    (fun h=>two_scale_zero_balance h sn hL hU na nb E)
    (fun h=>two_scale_infinity_balance h sn hL hU na nb E)
  have count:=Nat.eq_of_mul_eq_mul_left hk rank
  refine ⟨count,two_scale_equal_exponent_determinant (m:=k*U.card) sn hL hU ?_⟩
  simpa only [rank] using E

#print axioms physical_escape_equal_node_ranks
end AdS4CFT3.Twisted.CyclicSector

