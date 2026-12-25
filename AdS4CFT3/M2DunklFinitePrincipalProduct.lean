import AdS4CFT3.M2DunklFinitePrincipalSymbol
/-! # Principal order composes under finite products of protected currents
At total differential order m+n, every surviving cut must use precisely
m cuts on the first insertion and n on the second. This statement
does not swap the physical factors even when their leading pieces
turn out to be ordinary multiplications. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite
variable {A:Type*}[Ring A][Algebra ℂ A]{N:ℕ}

theorem cuts_first (p T:A)(n:ℕ):rightCuts p T (n+1)=rightCuts p (bracket T p) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>change bracket (rightCuts p T (n+1)) p=bracket (rightCuts p (bracket T p) n) p;rw [ih]

theorem rcut_static_right (p U V:A)(zeroB:bracket V p=0)(r:ℕ):
    rightCuts p (U*V) r=rightCuts p U r*V:=by
  induction r with
  | zero=>rfl
  | succ r ih=>rw [rightCuts,ih,rcut_product,zeroB,mul_zero,zero_add];rfl

theorem top_product_rule (p:A)(m n:ℕ)(U V:A)
    (mu:rightCuts p U (m+1)=0)(nu:rightCuts p V (n+1)=0):
    rightCuts p (U*V) (m+n)=((m+n).choose m:ℂ) • (rightCuts p U m*rightCuts p V n):=by
  induction m generalizing n U V with
  | zero=>
    change bracket U p=0 at mu
    rw [Nat.zero_add,rcut_static _ _ _ mu,Nat.choose_zero_right,Nat.cast_one,one_smul];rfl
  | succ m outer=>
    induction n generalizing U V with
    | zero=>
      change bracket V p=0 at nu
      rw [Nat.add_zero,rcut_static_right _ _ _ nu,Nat.choose_self,Nat.cast_one,one_smul];rfl
    | succ n inner=>
      have hU:rightCuts p (bracket U p) (m+1)=0:=by rw [←cuts_first];exact mu
      have hV:rightCuts p (bracket V p) (n+1)=0:=by rw [←cuts_first];exact nu
      rw [Nat.add_succ,cuts_first,rcut_product,rcut_add,inner U (bracket V p) mu hV,
        show m+1+n=m+(n+1) by omega,outer (n+1) (bracket U p) V hU nu,←cuts_first,←cuts_first]
      rw [Nat.choose_succ_succ,Nat.cast_add,add_smul]
      abel

/-- Concrete product of two exact mixed currents, at their total order. -/
theorem two_true_trace_symbols (c:ℂ)(a b u v:ℕ)(S F:Wave N)(s:S.IsSymmetric):
    rightCuts (positionMultiplier S) (mixedTrace N c a b*mixedTrace N c u v) (a+u) F=
      ((a+u).choose a:ℂ) • ((a.factorial:ℂ) • ((∑i:Fin N,(MvPolynomial.pderiv i S)^a*
        (MvPolynomial.X i)^b)*((u.factorial:ℂ) • ((∑i:Fin N,(MvPolynomial.pderiv i S)^u*
          (MvPolynomial.X i)^v)*F)))):=by
  rw [top_product_rule _ a u _ _ (strictly_higher_vanishes c a b S s) (strictly_higher_vanishes c u v S s),
    LinearMap.smul_apply,Module.End.mul_apply,measured_symbol_on_wave c a b S _ s,measured_symbol_on_wave c u v S F s]

#print axioms two_true_trace_symbols
end AdS4CFT3.M2DunklFinite
