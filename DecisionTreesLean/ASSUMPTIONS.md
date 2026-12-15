# Finite theorem and its inputs

这份清单便于对照英文论文审读。所有前提均为 Lean 定理的显式参数。图的存在性、从有限域构造编码和渐近用时分析留在定理之外。引理 8 的计划、引理 10 的种子、引理 12 的原问题解和引理 14 的精确树均在工程内证明。

## 1. Mathematical statement

Fix a [scheme](DT/Model.lean#L40) with $m_0$ objects, $\ell$ positions per object and $R$ symbols per position. Set $P=m_0\ell$ and $D=4P$. The number of edges in the first graph is $m$. Each Boolean predicate depends only on its declared scope. Each original variable is read from a designated edge and a bit accessor. This permits several variables on one edge.

[DT.theorem7](DT/Finite.lean#L29) takes the six inputs listed below. It produces a register code and a [finite reduction](DT/Reduction.lean#L69) on the specified bit type. For the resulting DNF with term count $M$, width at most $W=T\ell R(B+w)$ and input dimension $n$, it proves

$$
3PR^4\le 4n,\quad n\le 4PR^4,\quad
8M\le 2^{(w+33)T\ell},\quad
(W+3)R^{11}\le 4P,\quad
8\,|\{x:f(x)=1\}|\le 2^n.
$$

If the constraint system has a solution, there is an exact tree with at most $2^D$ leaves. For every tree $t$ with at most $2^{Dj}$ leaves and
$2^{W+3}|\{x:t(x)\ne f(x)\}|\le 2^n$, the theorem gives an actual covering zero path and a satisfying assignment via its seed decoder. The path length counts distinct queried bits.

[DT.theorem7_search](DT/Search.lean#L142) places the decoder outside the quantifier over approximating trees. It considers at most one marker set per leaf and checks a shortlist of at most $K$ assignments using a single valid cover. A returned assignment satisfies every original predicate, even for a tree outside the promise. The search is specified using finite sets and classical choice. The development does not bound the bit complexity of evaluating arbitrary input maps or extracting the chosen encoders.

## 2. External inputs

| Parameter | Finite data and hypotheses |
|---|---|
| [Codebook](DT/Reduction.lean#L18) | For every Boolean input, a first table agreeing on all bit reads and every 60-subset interpolation. For every first table, a second table of valid, mutually consistent object words storing all designated vectors. These operations apply independently of predicate satisfaction. |
| [Inputs](DT/Finite.lean#L15) | List recovery, the finite connection property, the arity bound, first-graph small-set expansion, and the batch and union budgets. |
| [Geometry](DT/Geometry.lean#L40) | A symmetric loopless neighbor relation on the objects, a maximum degree, distance outside an exceptional set, small-set sparsity, and integer sample and deletion budgets. |
| [GraphTest](DT/GraphTest.lean#L32) | A bipartition, symmetric multiplicities supported across it, one-sided mutual-information mixing for arbitrary reports on a fixed alphabet, and the constants for the reveal argument. |
| [Layout](DT/Layout.lean#L20) | A bounded-degree connection graph, exactly $T>0$ objects and connectivity for each forbidden pattern, three copies per object, a bucket for each copy, a capacity bound, and an injective bucket choice per pattern. |
| [Parameters](DT/Concrete.lean#L15) | Explicit scalar bounds on lengths, bucket counts, sample size of the local tests and the register payload. |

The [two finite tests](DT/Instance.lean#L247) with one constant constraint show that these inputs can coexist for both truth values. The test has zero data bits and an empty first graph. It does not establish the existence of the graph families for unbounded arities or input sizes.

## 3. Inputs in detail

### First graph and local certificates

The first graph has named edges, two distinct endpoints per edge and exactly 100 incidences per vertex. Multiplicities are allowed. Given an erasure budget $u$, every set $A$ with $41|A|\le 2u$ must span at most $5|A|/4$ edges. [Erasure.lean](DT/Erasure.lean) proves that this suffices for every erasure set of size at most $u$. Every vertex with fewer than 60 known edges consumes at least 41 erased incidences.

[Scheme.ListBound](DT/Lists.lean) requires that fewer than $H$ words match ordinary symbol lists of size at most $L$ on at least half the positions. For an object with at most $L\ell/8$ selected markers, at most $\ell/8$ positions can turn into wildcards. Any word matching on at least $3\ell/4$ positions therefore qualifies under the ordinary-list bound. The proof checks the integer inequalities even when these fractions are not integral.

[Scheme.Connector](DT/Lists.lean) is the usable conclusion required from the graph in Lemma 11. For every light set $A$ with
$(m_0-|A|)(L\ell+1)\le 8(5Pj)$, it gives an available subset losing at most the prescribed total number of objects. Every available set of size at most the window extends to a tested subset of $A$. Local legality is hereditary by retaining the same closed partial table. The table may already contain extra visible values, but it must satisfy every fully visible predicate.

For arity $a$, allowable batch cost $b_*$, seed cap $s_*$ and candidate cap $K$, the two numeric requirements are

$$
60120^{21}m^{20}a\le b_*^{21},\qquad s_*+Kb_*\le\mathrm{window}.
$$

[Decode.lean](DT/Decode.lean) and [Recovery.lean](DT/Recovery.lean) build the lists, supports and candidate assignments. The proof also allows an empty predicate scope.

### Sampling, pruning and information mixing

Use $r=1/\sigma$ and $q=\Delta/(16r)$ in the paper's integral regime. The code defines $\Delta=16rq$. Write $b$ for the sampled defect budget, $e$ for the distance exception budget, $\lambda$ for the loss bound before sampling, and $u$ for the total missing-object budget. Distinct valid words at any nonexceptional object must disagree on at least $4rq$ neighbors. Parallel edges may be bundled into a tuple for a single neighbor, with repeated-neighbor objects counted among the exceptions.

Every vertex set $A$ of size at most $\kappa$ satisfies
$4\sum_{x\in A}|N(x)\cap A|\le q|A|$. The sum counts both directions. The integer conditions used in the proof are

$$
\begin{aligned}
2b&\le\kappa,\qquad 2m_0\le r s_*,\\
4\left(q(e+16\lambda)+16m_0 H^2\right)&\le qrb,\\
\lambda+rb+32rb&\le u .
\end{aligned}
$$

The [sampling proof](DT/Sampling.lean) enumerates colourings mathematically and uses a second moment. A pair with at least $3rq$ distinguishing neighbors has probability at most $16/q$ of retaining fewer than $2q$. Deleting defects costs at most twice the sampled defect count. The remaining seed separates words at each seed vertex on at least $q$ internal contacts.

For a nonempty finite posterior $A$ and reports $F_x,F_y$, let
$J_{xy}=|A| I(F_x;F_y)$ with information in nats. The implementation defines this value by a difference of finite sums of surprises. With sides $L_0,R_0$ of size $m'$ and multiplicities $\mu_{xy}$, the graph input is

$$
m' \sum_{x\in L_0,y\in R_0}\mu_{xy} J_{xy}
\le
\Delta \sum_{x\in L_0,y\in R_0} J_{xy} + \eta |A|.
$$

It is required for any labeling with $H+1$ symbols and $2\le |A|\le K$. This is the upper direction of the graph-mixing condition in Lemma 9. A normalized error of $\delta$ bits corresponds to $\eta=\delta\log(2)(m')^2\Delta$ for the regular graph. [GraphTest.lean](DT/GraphTest.lean) handles both directions of the graph and the constant report outside the seed. The information-drop constant $c>0$ and the positive number of rounds $t$ obey

$$
4\log H\le tc,\qquad 4H^t\le K,\qquad
\Delta s_*^2 c+2\eta\le m'(\kappa+1)q/2 .
$$

The theorem does not assume any bound on the number of consistent seed assignments. [Entropy.lean](DT/Entropy.lean), [SeedDistance.lean](DT/SeedDistance.lean), [Reveal.lean](DT/Reveal.lean) and [Seed.lean](DT/Seed.lean) prove that bound.

### Registers, term counts and exact tree

There are $G$ buckets with at most $B$ players per bucket and $w$ bits per register. A player is an object copy paired with one alphabet symbol. The neighbor graph has at most 32 neighbors per object. Each admissible list is encoded by a token from a set of size $Q=(R+1)^L+1$. The following are sufficient finite inequalities. They leave slack in the choice of the register encoding.

$$
\begin{aligned}
&0<\ell,\quad 2L<R,\quad 3\le Pj,\quad 4^{32}(\ell+1)^2 Q\le 2^{w-1},\\
&6(36(w+1)+1)\le R,\quad GR^2\le 6m_0,\quad B\le R^3,\\
&TR^{16}\le m_0,\qquad 8m_0\le 2^{T\ell}.
\end{aligned}
$$

[Packing.lean](DT/Packing.lean) proves fixed-width encodability with a dedicated flag. [Counting.lean](DT/Counting.lean) charges a single root name and at most $2^{32} Q^\ell$ labels per subsequently described object, including the root's label. The graph of mutual pointers gives disjoint fully matching candidates. [Protocol.lean](DT/Protocol.lean) compiles the bounded exploration into a binary tree. [Scalars.lean](DT/Scalars.lean) verifies the leaf estimate

$$
2^{3P}
\left(2^{\ell Rw}(B+1)^\ell\right)^{36G}
(W+1)^{\lfloor G/T\rfloor}
\le 2^{4P}.
$$

These results establish the finite witness transformation for supplied inputs. They leave the general construction of the input resources, the asymptotic schedule, and the uniform machine-time analysis to separate arguments. No computational hardness hypothesis is used by the finite theorem.
