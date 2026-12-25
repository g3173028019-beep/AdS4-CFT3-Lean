import AdS4CFT3.M2FIRankTwoOrderedWick
/-! # General-rank ordered ABJM trace networks before the Cartan integral
The exponential holonomy factors in each charged adjoint propagator
are kept. They cancel on each individual *compatible* pairing of
closed matrix traces, for arbitrarily many insertion sites and every
coloring, before any angle specialization or Weyl averaging. Thus the
topological covariance retains only the ordered tanh contacts. There
is no such claim for an open charged line. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset M2FIRankTwo.Ordered
variable {N n r:ℕ}
abbrev Coloring (N n:ℕ):=Fin n→Fin N

theorem sum_unordered_edges {A:Type*}[AddCommMonoid A](m:Sewing n)(f:Fin n→A):
    ∑i∈leaders m,(f i+f (m.val i))=∑i,f i:=by
  let L:=leaders m
  change (∑i∈L,(f i+f (m.val i)))=_
  have part(g:Fin n→A):(∑i∈L,g i)=∑i:Fin n,if i∈L then g i else 0:=by simp
  rw [sum_add_distrib,part,part]
  have other:(∑i:Fin n,if i∈L then f (m.val i) else 0)=∑i:Fin n,if i∉L then f i else 0:=by
    calc _=∑i:Fin n,(fun j=>if j∉L then f j else 0) (m.val i):=by
           apply sum_congr rfl;intro i _;dsimp only
           by_cases e:i∈L
           · exact (if_pos e).trans (if_pos ((exactly_one_end m i).1.mp e)).symm
           · have b:¬m.val i∉L:=fun k=>e ((exactly_one_end m i).1.mpr k)
             exact (if_neg e).trans (if_neg b).symm
         _=_:=Equiv.sum_comp m.val (fun j:Fin n=>if j∉L then f j else 0)
  rw [other,←sum_add_distrib];apply sum_congr rfl;intro i _;by_cases h:i∈L <;>simp [h]

def validColors (S:TraceNetwork r n)(m:Sewing n)(u:Coloring N n):Prop:=
  ∀i,u i=u (S.loop (m.val i)) ∧ u (S.loop i)=u (m.val i)
def charge (x:Fin N→ℝ)(S:TraceNetwork r n)(u:Coloring N n)(i:Fin n):ℝ:=x (u i)-x (u (S.loop i))

theorem charge_reverses (x:Fin N→ℝ)(S:TraceNetwork r n)(m:Sewing n)(u:Coloring N n)
    (ok:validColors S m u)(i:Fin n):charge x S u (m.val i)= -charge x S u i:=by
  unfold charge;rw [←(ok i).1,←(ok i).2];ring

theorem charge_closes (x:Fin N→ℝ)(φ:Fin r→ℝ)(S:TraceNetwork r n)(u:Coloring N n):
    ∑i:Fin n,charge x S u i*φ (S.site i)=0:=by
  simp only [charge,sub_mul,sum_sub_distrib,sub_eq_zero]
  have e:=Equiv.sum_comp S.loop (fun i:Fin n=>x (u i)*φ (S.site i))
  simp only [S.localCycle] at e
  exact e.symm

theorem pair_endpoint_exponents (x:Fin N→ℝ)(φ:Fin r→ℝ)(S:TraceNetwork r n)(m:Sewing n)
    (u:Coloring N n)(ok:validColors S m u):
    ∑i∈leaders m,charge x S u i*(φ (S.site i)-φ (S.site (m.val i)))=0:=by
  calc _=∑i∈leaders m,(charge x S u i*φ (S.site i)+charge x S u (m.val i)*φ (S.site (m.val i))):=by
         apply sum_congr rfl;intro i _;rw [charge_reverses _ _ m _ ok];ring
       _=∑i:Fin n,charge x S u i*φ (S.site i):=sum_unordered_edges m _
       _=0:=charge_closes _ _ _ _

def thermalTransport (x:Fin N→ℝ)(φ:Fin r→ℝ)(S:TraceNetwork r n)(u:Coloring N n)(i j:Fin n):ℝ:=
  Real.exp (-(charge x S u i*(φ (S.site i)-φ (S.site j))))

theorem transport_cancels (x:Fin N→ℝ)(φ:Fin r→ℝ)(S:TraceNetwork r n)(m:Sewing n)
    (u:Coloring N n)(ok:validColors S m u):
    ∏i∈leaders m,thermalTransport x φ S u i (m.val i)=1:=by
  unfold thermalTransport;rw [←Real.exp_sum,sum_neg_distrib,pair_endpoint_exponents _ _ _ _ _ ok,neg_zero,Real.exp_zero]

/-- In half-radius variables x the directional contact is
1+tanh((xₐ−x_b)/2). Both time order and the color orientation reverse
on reversing a covariance; the flavor bracket and unit jump are kept. -/
def forward (x:Fin N→ℝ)(a b:Fin N):ℝ:=1+Real.tanh ((x a-x b)/2)
def kernel (x:Fin N→ℝ)(y:Fin r→Spinor)(s t:Fin r)(a b:Fin N):ℂ:=
  if s < t then flavor (y s) (y t)/2*(forward x a b:ℂ)
  else if t < s then flavor (y t) (y s)/2*(forward x b a:ℂ) else 0

theorem neutral_contact (x:Fin N→ℝ)(a:Fin N):forward x a a=1:=by simp [forward]

def chargedGraph (x:Fin N→ℝ)(φ:Fin r→ℝ)(S:TraceNetwork r n)(y:Fin r→Spinor)
    (m:Sewing n)(u:Coloring N n):ℂ:=
  ∏i∈leaders m,(thermalTransport x φ S u i (m.val i):ℂ)*
    kernel x y (S.site i) (S.site (m.val i)) (u i) (u (S.loop i))

def topologicalGraph (x:Fin N→ℝ)(S:TraceNetwork r n)(y:Fin r→Spinor)
    (m:Sewing n)(u:Coloring N n):ℂ:=
  ∏i∈leaders m,kernel x y (S.site i) (S.site (m.val i)) (u i) (u (S.loop i))

theorem every_graph_ordered (x:Fin N→ℝ)(φ:Fin r→ℝ)(S:TraceNetwork r n)(y:Fin r→Spinor)
    (m:Sewing n)(u:Coloring N n)(ok:validColors S m u):
    chargedGraph x φ S y m u=topologicalGraph x S y m u:=by
  rw [chargedGraph,prod_mul_distrib,←Complex.ofReal_prod,transport_cancels x φ S m u ok,Complex.ofReal_one,one_mul];rfl

def fullCharged (x:Fin N→ℝ)(φ:Fin r→ℝ)(S:TraceNetwork r n)(y:Fin r→Spinor):ℂ:=
  ∑m:Sewing n,∑u:Coloring N n,if validColors S m u then chargedGraph x φ S y m u else 0
def fullOrdered (x:Fin N→ℝ)(S:TraceNetwork r n)(y:Fin r→Spinor):ℂ:=
  ∑m:Sewing n,∑u:Coloring N n,if validColors S m u then topologicalGraph x S y m u else 0

theorem all_closed_transport_drops (x:Fin N→ℝ)(φ:Fin r→ℝ)(S:TraceNetwork r n)(y:Fin r→Spinor):
    fullCharged x φ S y=fullOrdered x S y:=by
  unfold fullCharged fullOrdered;apply sum_congr rfl;intro m _;apply sum_congr rfl;intro u _
  by_cases ok:validColors S m u
  · simp [ok,every_graph_ordered _ _ _ _ _ _ ok]
  · simp [ok]

#print axioms transport_cancels
#print axioms all_closed_transport_drops
end AdS4CFT3.M2AllRankOrdered
