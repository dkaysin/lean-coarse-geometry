/-
Copyright (c) 2026 Dmitry Kaysin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Kaysin
-/
module

import Architect
import Coarse.Combinatorics.Quiver.ConjDiagram
import Coarse.Combinatorics.Quiver.SchreierGraph.Character
import Coarse.Combinatorics.Quiver.SchreierGraph.Ends
import Coarse.Combinatorics.SimpleGraph.Ends.AlmostConst
import Coarse.Combinatorics.SimpleGraph.Realization
import Coarse.Geometry.Group.CayleyGraphMetric
import Coarse.Geometry.Group.CayleySimpleGraph
import Coarse.Geometry.Group.Hyperbolic
import Coarse.Geometry.Group.HyperbolicGenerators
import Coarse.Geometry.Group.SvarcMilnor.Corollaries
import Coarse.Geometry.Group.SvarcMilnor.Int
import Coarse.Geometry.Group.SvarcMilnorCoarse
import Coarse.Geometry.Group.WithWordMetric
import Mathlib.Geometry.Group.WordMetric
import Coarse.Geometry.Group.WordMetricBounds
import Coarse.GroupTheory.GroupAction.Flux
import Coarse.GroupTheory.Houghton
import Coarse.GroupTheory.PermWreathProduct
import Coarse.RepresentationTheory.GroupAlgebraDerivation
import Coarse.RepresentationTheory.Homological.GroupCohomology.OfMulAction
import Coarse.Topology.Bornology.MetricallyProperSMul
import Coarse.Topology.CoarseSpace.Algebra.CoarselyBoundedMod
import Coarse.Topology.CoarseSpace.CoarseEquiv.Defs
import Coarse.Topology.CoarseSpace.Connected
import Coarse.Topology.CoarseSpace.Metric.QuasiIsometry
import Coarse.Topology.CoarseSpace.Metric.SvarcMilnor
import Coarse.Topology.CoarseSpace.TranslationAlgebra
import Coarse.Topology.MetricSpace.BoundedGeometry
import Coarse.Topology.MetricSpace.HyperbolicInvariance
import Coarse.Topology.MetricSpace.QuasiGeodesic
import Coarse.Topology.MetricSpace.QuasiGeodesicStability
import Coarse.Topology.MetricSpace.QuasiHyperbolic
import Coarse.Topology.MetricSpace.QuasiIsometry

/-!
# Blueprint tags

The blueprint nodes of all chapters, one section per chapter, in the order of
`blueprint/src/content.tex`; in a section the tags are in the order of the chapter.

## Implementation notes

All tags are in one module because LeanArchitect extracts each module in an environment made of
that module and its imports, and writes `\uses` only for nodes tagged there; tags spread over
several modules lose the edges between them.
-/

/-! ## Quasi-isometries

Blueprint nodes of the chapter `quasi_isometry.tex`, for
`Coarse/Topology/MetricSpace/{CoarseLipschitz, CoarseAntilipschitz,
FiniteDistance, QuasiIsometry}.lean`.
-/

attribute [blueprint "Metric.CoarseLipschitzWith"
  (title := /-- Coarse Lipschitz map -/)
  (statement := /-- A map $f \colon X \to Y$ is \emph{$(L, C)$-coarse Lipschitz} if
    $d(f x, f y) \le L\,d(x, y) + C$ for all $x, y$ (Dru\c{t}u--Kapovich, Def.~8.5). -/)]
  Metric.CoarseLipschitzWith

attribute [blueprint "Metric.CoarseAntilipschitzWith"
  (title := /-- Coarse antilipschitz map -/)
  (statement := /-- A map $f \colon X \to Y$ is \emph{$(L, C)$-coarse antilipschitz} if
    $d(x, y) \le L\,d(f x, f y) + C$ for all $x, y$. -/)]
  Metric.CoarseAntilipschitzWith

attribute [blueprint "Metric.HasFiniteDist"
  (title := /-- Maps at finite distance -/)
  (statement := /-- Maps $f, g \colon W \to Y$ have \emph{finite distance} if there is $c$ with
    $d(f x, g x) \le c$ for all $x$ (L\"oh, Def.~5.1.6). -/)]
  Metric.HasFiniteDist

attribute [blueprint "Metric.IsQuasiIsometricEmbeddingWith"
  (title := /-- Quasi-isometric embedding -/)
  (statement := /-- A map $f$ is a \emph{$(c, b)$-quasi-isometric embedding} if it is
    $(c, b)$-coarse Lipschitz and $(c, c b)$-coarse antilipschitz; for $c > 0$ this says
    $c^{-1} d(x, y) - b \le d(f x, f y) \le c\,d(x, y) + b$, as in L\"oh, Def.~5.1.6, where
    $c, b > 0$. It is a \emph{quasi-isometric embedding} if it is a $(c, b)$-quasi-isometric
    embedding for some $c, b$. A map that is $(L_1, C_1)$-coarse Lipschitz and
    $(L_2, C_2)$-coarse antilipschitz is a
    $(\max\{L_1, L_2, 1\}, \max\{C_1, C_2\})$-quasi-isometric embedding: increase the constants
    of both bounds to $c = \max\{L_1, L_2, 1\}$ and $b = \max\{C_1, C_2\}$; the additive constant
    $C_2$ of the lower bound is at most $c b$ since $c \ge 1$. -/)]
  Metric.IsQuasiIsometricEmbeddingWith Metric.IsQuasiIsometricEmbedding

attribute [blueprint "Metric.IsQuasiIsometricEmbedding.comp" (latexEnv := "lemma")
  (title := /-- Composition of quasi-isometric embeddings, L\"oh Prop.~5.1.11 (4) -/)
  (statement := /-- The composition of two quasi-isometric embeddings is a quasi-isometric
    embedding. -/)
  (proof := /-- Let $g$ be a $(c_2, b_2)$- and $f$ a $(c_1, b_1)$-quasi-isometric embedding. The
    upper bounds compose to $d(gfx, gfy) \le c_2 c_1\, d(x, y) + c_2 b_1 + b_2$, and the lower
    bounds to $d(x, y) \le c_1 c_2\, d(gfx, gfy) + c_1 c_2 b_2 + c_1 b_1$. A map with both
    bounds, for possibly different constants, is a quasi-isometric embedding (the last remark of
    Definition~\ref{Metric.IsQuasiIsometricEmbeddingWith}). -/)]
  Metric.IsQuasiIsometricEmbedding.comp

attribute [blueprint "Metric.IsQuasiIsometry"
  (title := /-- Quasi-isometry -/)
  (statement := /-- A \emph{quasi-isometry} is a quasi-isometric embedding $f$ with a
    quasi-inverse: a quasi-isometric embedding $g$ in the other direction such that $g \circ f$
    and $f \circ g$ have finite distance from the identity. Two spaces are
    \emph{quasi-isometric} if there is a quasi-isometry between them (L\"oh, Def.~5.1.6). -/)]
  Metric.IsQuasiIsometry Metric.QuasiIsometric

attribute [blueprint "Metric.QuasiDenseRange"
  (title := /-- Quasi-dense range -/)
  (statement := /-- A map $f \colon W \to Y$ has \emph{quasi-dense range} if there is $c$ such
    that every $y \in Y$ satisfies $d(f x, y) \le c$ for some $x$ (L\"oh, Prop.~5.1.10). -/)]
  Metric.QuasiDenseRange

attribute [blueprint "Metric.isQuasiIsometry_iff_quasiDenseRange"
  (title := /-- L\"oh, Prop.~5.1.10 -/)
  (statement := /-- A map is a quasi-isometry if and only if it is a quasi-isometric embedding
    with quasi-dense range. -/)
  (proof := /-- As in L\"oh. If $g$ is a quasi-inverse, $f \circ g$ has finite distance from the
    identity, so $f$ has quasi-dense range. Conversely, choose $g(y)$ with $d(f g y, y) \le c$.
    Then $f \circ g$ has some distance $D$ from the identity. So $d(f g y, f g y')$ and $d(y, y')$
    differ by at most $2D$, and the two bounds of $f$, applied to $g y$ and $g y'$, make $g$ a
    quasi-isometric embedding. If $f$ is a $(c, b)$-quasi-isometric embedding, its lower bound
    gives $d(g f x, x) \le c\,d(f g f x, f x) + c b \le c D + c b$, so $g \circ f$ has finite
    distance from the identity. -/)]
  Metric.isQuasiIsometry_iff_quasiDenseRange

attribute [blueprint "Metric.isQuasiIsometry_of_bilipschitz" (latexEnv := "lemma")
  (title := /-- Bilipschitz maps -/)
  (statement := /-- A surjective map that is Lipschitz and antilipschitz (for possibly different
    constants) is a quasi-isometry. -/)
  (proof := /-- The two bounds are coarse bounds with additive constant $0$, so the map is a
    quasi-isometric embedding (the last remark of
    Definition~\ref{Metric.IsQuasiIsometricEmbeddingWith}); it is surjective, so its
    range is quasi-dense, and Theorem~\ref{Metric.isQuasiIsometry_iff_quasiDenseRange}
    concludes. -/)]
  Metric.isQuasiIsometry_of_bilipschitz

attribute [blueprint "Metric.CoarseLipschitzWith.isQuasiIsometry" (latexEnv := "lemma")
  (title := /-- Coarse Lipschitz quasi-inverse, cf.\ Dru\c{t}u--Kapovich, Def.~8.10 -/)
  (statement := /-- If $f \colon X \to Y$ and $g \colon Y \to X$ are coarse Lipschitz and $g \circ
    f$ and $f \circ g$ have finite distance from the identity, then $f$ is a quasi-isometry. -/)
  (proof := /-- If $g$ is $(L, C)$-coarse Lipschitz and $d(g f x, x) \le D$, then $d(x, y) \le d(g f
    x, g f y) + 2D \le L\,d(f x, f y) + C + 2D$, so $f$ is coarse antilipschitz, hence a
    quasi-isometric embedding (the last remark of
    Definition~\ref{Metric.IsQuasiIsometricEmbeddingWith}). Since $f \circ g$ has
    finite distance from the identity, $f$ has quasi-dense range, and
    Theorem~\ref{Metric.isQuasiIsometry_iff_quasiDenseRange} concludes. Dru\c{t}u--Kapovich take
    this as the definition of a quasi-isometry. -/)]
  Metric.CoarseLipschitzWith.isQuasiIsometry

attribute [blueprint "Metric.IsQuasiIsometry.comp" (latexEnv := "lemma")
  (title := /-- L\"oh, Prop.~5.1.11 (5), cf.\ Rem.~5.1.12 -/)
  (statement := /-- The composition of two quasi-isometries is a quasi-isometry. Hence being
    quasi-isometric is an equivalence relation on pseudometric spaces. -/)
  (proof := /-- Let $f \colon X \to Y$ and $g \colon Y \to Z$ have quasi-inverses $f'$ and $g'$. The
    composite $g \circ f$ is a quasi-isometric embedding
    (Lemma~\ref{Metric.IsQuasiIsometricEmbedding.comp}). The same argument makes
    $f' \circ g'$ a quasi-isometric embedding, and it
    is a quasi-inverse of $g \circ f$. Finite distance is preserved by precomposition with any map
    (with the same constant) and by postcomposition with an $(L, C)$-coarse Lipschitz map (distance
    $D$ becomes $L D + C$; L\"oh, Prop.~5.1.11 (3)). So $f' g' g f$ is at finite distance from $f'
    f$, hence, by the triangle inequality, from the identity; and symmetrically for $g f f' g'$.

    \emph{Equivalence relation.} Reflexivity: the identity is $1$-Lipschitz and $1$-antilipschitz,
    hence a $(1, 0)$-quasi-isometric embedding, and it is its own quasi-inverse, with both
    composites equal to the identity (a special case of L\"oh, Ex.~5.1.7). Symmetry is immediate
    from the definition (the quasi-inverse is a quasi-isometry). Transitivity is the first
    statement. L\"oh does not state this; it follows from her Remark 5.1.12, where
    quasi-isometries are the isomorphisms of the category of metric spaces and quasi-isometric
    embeddings up to finite distance. -/)]
  Metric.IsQuasiIsometry.comp Metric.QuasiIsometric.refl Metric.QuasiIsometric.symm
  Metric.QuasiIsometric.trans

/-! ## Geodesic, quasi-geodesic and coarsely geodesic spaces

Blueprint nodes of the chapter `geodesic_spaces.tex`, for
`Coarse/Topology/MetricSpace/{Geodesic, CoarselyGeodesic, QuasiGeodesic}.lean`,
`Coarse/Combinatorics/SimpleGraph/Metric.lean` and
`Coarse/Analysis/Normed/Module/CoarselyGeodesic.lean`.
-/

attribute [blueprint "Metric.IsGeodesic"
  (title := /-- Geodesic space, L\"oh Def.~5.3.1, Bridson--Haefliger Def.~I.1.3 -/)
  (statement := /-- Let $X$ be a pseudometric space. A \emph{geodesic} from $x$ to $x'$ is an
    isometric map $\gamma \colon [t, t'] \to X$, for some $t \le t'$, with $\gamma(t) = x$ and
    $\gamma(t') = x'$ (then $t' - t = d(x, x')$); its image is a \emph{geodesic segment} from $x$
    to $x'$. The space $X$ is \emph{geodesic} if any two points are joined by a geodesic. In Lean,
    $\gamma$ is a map $\R \to X$ of which only the values on $[t, t']$ matter. -/)]
  Metric.IsGeodesic Metric.IsGeodesicSegment Metric.IsGeodesicSpace

attribute [blueprint "Metric.ripsGraph"
  (title := /-- Rips graph -/)
  (statement := /-- The \emph{Rips graph} of a pseudometric space $X$ at scale $r$ is the simple
    graph on $X$ in which distinct points $x, y$ are adjacent if $d(x, y) \le r$ (cf.\ Cornulier--de
    la Harpe, Def.~3.B.5, where the graph is on the largest Hausdorff quotient of $X$). Its walks
    are the $r$-chains, and the length of a walk is its number of steps. -/)]
  Metric.ripsGraph

attribute [blueprint "Metric.IsCoarselyConnectedSpaceWith"
  (title := /-- Coarsely connected space -/)
  (statement := /-- A pseudometric space $X$ is \emph{$r$-coarsely connected} if it is nonempty and
    any two points are joined by an $r$-chain, i.e.\ its Rips graph at scale $r$ is connected
    (Cornulier--de la Harpe, Def.~3.B.1 (a)). It is \emph{coarsely connected} if it is
    $r$-coarsely connected for some $r$. -/)]
  Metric.IsCoarselyConnectedSpaceWith Metric.IsCoarselyConnectedSpace

attribute [blueprint "Metric.IsCoarselyGeodesicSpaceWith"
  (title := /-- Coarsely geodesic space -/)
  (statement := /-- A pseudometric space $X$ is \emph{$(r, L, C)$-coarsely geodesic} if any two
    points $x, x'$ are joined by an $r$-chain with at most $L\,d(x, x') + C$ steps
    (Cornulier--de la Harpe, Def.~3.B.1 (c), ``large-scale geodesic''), and \emph{coarsely
    geodesic} if it is $(r, L, C)$-coarsely geodesic for some $r, L, C$. Unlike a geodesic or a
    quasi-geodesic, a part of such a chain need not be one: only the total number of steps is
    bounded. -/)]
  Metric.IsCoarselyGeodesicSpaceWith Metric.IsCoarselyGeodesicSpace

attribute [blueprint "SimpleGraph.Walk.dist_le_mul_length" (latexEnv := "lemma")
  (title := /-- Maps along walks -/)
  (statement := /-- If a map $\varphi$ from the vertices of a graph to a pseudometric space moves
    adjacent vertices by at most $K$, then $d(\varphi(u), \varphi(v)) \le K n$ for every walk of
    length $n$ from $u$ to $v$. More generally, $d(\varphi(x_i), \varphi(x_j)) \le K (j - i)$ for
    the vertices $x_i, x_j$ at positions $i \le j$ of a walk. For vertices $u, v$ joined by a
    walk, it follows that $d(\varphi(u), \varphi(v)) \le K\,d_\Gamma(u, v)$ for the graph distance
    $d_\Gamma$ (the chain principle). -/)
  (proof := /-- Induction on the walk, with the triangle inequality at each step. For positions
    $i \le j$, apply this to the subwalk from $x_i$ to $x_j$. For the graph distance, apply it to
    a shortest walk. -/)]
  SimpleGraph.Walk.dist_le_mul_length
  SimpleGraph.Walk.dist_getVert_le_mul SimpleGraph.Reachable.dist_le_mul_dist

attribute [blueprint "Metric.IsCoarselyGeodesicSpaceWith.coarseLipschitzWith" (latexEnv := "lemma")
  (title := /-- Bounded steps, cf.\ Dru\c{t}u--Kapovich, Lem.~8.8 -/)
  (statement := /-- On an $(r, L, C)$-coarsely geodesic space, a map that moves points at distance
    at most $r$ by at most $A$ is $(A L, A C)$-coarse Lipschitz. -/)
  (proof := /-- Join $x$ to $y$ by an $r$-chain with $n \le L\,d(x, y) + C$ steps. Each step moves
    by at most $A$, so $d(f x, f y) \le A n \le A L\,d(x, y) + A C$ by
    Lemma~\ref{SimpleGraph.Walk.dist_le_mul_length}. Dru\c{t}u--Kapovich prove it
    for geodesic spaces, cutting a geodesic into steps of length $r$. -/)]
  Metric.IsCoarselyGeodesicSpaceWith.coarseLipschitzWith

attribute [blueprint "NormedSpace.isCoarselyGeodesicSpaceWith" (latexEnv := "lemma")
  (statement := /-- A real normed space is $(r, 1/r, 1)$-coarsely geodesic for every $r > 0$. -/)
  (proof := /-- Take the points $x + \frac{k}{m}(y - x)$ for $k = 0, \dots, m$ and $m = \max(\lceil
    \|x - y\| / r \rceil, 1)$: consecutive points are at distance $\|x - y\| / m \le r$, and
    $m \le \|x - y\| / r + 1$. With repeated points dropped, they form an $r$-chain with at most
    $m$ steps. -/)]
  NormedSpace.isCoarselyGeodesicSpaceWith

attribute [blueprint "Metric.IsQuasiGeodesicWith"
  (title := /-- Quasi-geodesic, Bridson--Haefliger Def.~I.8.22, L\"oh Def.~5.3.4 -/)
  (statement := /-- Let $X$ be a pseudometric space, $c, b \ge 0$ and $t \le t'$. A map $\gamma
    \colon [t, t'] \to X$ is a \emph{$(c, b)$-quasi-geodesic} from $x$ to $x'$ if it is a
    $(c, b)$-quasi-isometric embedding
    (Definition~\ref{Metric.IsQuasiIsometricEmbeddingWith}) with $\gamma(t) = x$ and
    $\gamma(t') = x'$. It need not be continuous. In Lean, $\gamma$ is a map $\R \to X$ satisfying
    the two bounds for parameters in $[t, t']$. Its image is a \emph{$(c, b)$-quasi-geodesic
    segment} from $x$ to $x'$. A pseudometric space is a \emph{$(c, b)$-quasi-geodesic space} if
    any two of its points are joined by a $(c, b)$-quasi-geodesic, and a \emph{quasi-geodesic
    space} if it is a $(c, b)$-quasi-geodesic space for some $c, b$ (L\"oh, Def.~5.3.4). -/)]
  Metric.IsQuasiGeodesicWith Metric.IsQuasiGeodesicSegmentWith Metric.IsQuasiGeodesicSpaceWith
  Metric.IsQuasiGeodesicSpace

attribute [blueprint "Metric.IsQuasiGeodesicWith.exists_ripsGraph_walk_length_le"
  (latexEnv := "lemma")
  (title := /-- Chains from quasi-geodesics -/)
  (statement := /-- Let $\gamma$ be a $(c, b)$-quasi-geodesic from $x$ to $x'$, and let
    $\delta > 0$ with $c \delta + b \le r$. Then there is an $r$-chain from $x$ to $x'$ with at
    most $(c / \delta)\,d(x, x') + c b / \delta + 1$ steps. -/)
  (proof := /-- Let $\gamma$ be defined on $[t, t']$ and $n = \lceil (t' - t) / \delta \rceil$, so
    that $n < (t' - t) / \delta + 1$. The points $\gamma(\min\{t + k \delta, t'\})$,
    $k = 0, \dots, n$, run from $\gamma(t) = x$ to $\gamma(t') = x'$ with parameters at most
    $\delta$ apart, so by the upper bound of $\gamma$ they are consecutively at distance at most
    $c \delta + b \le r$: with repeated points dropped (the Rips graph has no loops), they form
    an $r$-chain with at most $n$ steps. The lower bound of $\gamma$ at $t$ and $t'$ gives
    $t' - t \le c\,d(x, x') + c b$, so $n \le (c / \delta)\,d(x, x') + c b / \delta + 1$. -/)]
  Metric.IsQuasiGeodesicWith.exists_ripsGraph_walk_length_le

attribute [blueprint "Metric.IsGeodesicSpace.isCoarselyGeodesicSpaceWith" (latexEnv := "lemma")
  (title := /-- Geodesic spaces are coarsely geodesic -/)
  (statement := /-- A geodesic pseudometric space is $(r, 1/r, 1)$-coarsely geodesic for every
    $r > 0$. -/)
  (proof := /-- A geodesic from $x$ to $x'$ is a $(1, 0)$-quasi-geodesic, an isometric map
    being $1$-Lipschitz and $1$-antilipschitz, and
    Lemma~\ref{Metric.IsQuasiGeodesicWith.exists_ripsGraph_walk_length_le} with $\delta = r$
    gives an $r$-chain from $x$ to $x'$ with at most $d(x, x') / r + 1$ steps. -/)]
  Metric.IsGeodesicSpace.isCoarselyGeodesicSpaceWith

attribute [blueprint "Metric.isCoarselyGeodesicSpace_iff_isQuasiGeodesicSpace"
  (title := /-- Coarsely geodesic and quasi-geodesic spaces -/)
  (statement := /-- A pseudometric space is coarsely geodesic if and only if it is a quasi-geodesic
    space. -/)
  (proof := /-- \emph{Quasi-geodesics give chains.} A $(c, b)$-quasi-geodesic from $x$ to $x'$
    gives a $(c + b)$-chain from $x$ to $x'$ with at most $c\,d(x, x') + c b + 1$ steps, by
    Lemma~\ref{Metric.IsQuasiGeodesicWith.exists_ripsGraph_walk_length_le} with $\delta = 1$.

    \emph{Chains give quasi-geodesics.} Let $d_r$ be the distance of the Rips graph at scale $r$.
    Take a walk $x = x_0, \dots, x_n = x'$ in it of length $n = d_r(x, x')$; it is shortest, so for
    $i, j \le n$, $|i - j| = d_r(x_i, x_j)$: a subwalk of a shortest walk is a shortest walk
    (Mathlib's \texttt{SimpleGraph.length\_eq\_dist\_of\_subwalk}). Hence
    $d(x_i, x_j) \le r\,|i - j|$ by Lemma~\ref{SimpleGraph.Walk.dist_le_mul_length}, and
    $|i - j| \le L\,d(x_i, x_j) + C$ by the hypothesis. Let $\gamma(s) = x_{\lfloor s \rfloor}$ on
    $[0, n]$, a step function. For $s, s' \in [0, n]$, $|\lfloor s \rfloor - \lfloor s' \rfloor|$
    and $|s - s'|$ differ by at most $1$, since $\lfloor s \rfloor - \lfloor s' \rfloor$ and
    $s - s'$ differ by less than $1$. So on $[0, n]$,
    $d(\gamma s, \gamma s') \le r\,|s - s'| + r$ and
    $|s - s'| \le L\,d(\gamma s, \gamma s') + C + 1$. So the restriction of $\gamma$ to $[0, n]$
    is $(r, r)$-coarse Lipschitz and $(L, C + 1)$-coarse antilipschitz, with constants that do
    not depend on $x$ and $x'$, hence a $(c, b)$-quasi-isometric embedding for $c, b$ that do not
    depend on them either (the last remark of
    Definition~\ref{Metric.IsQuasiIsometricEmbeddingWith}).

    The equivalence follows from the two parts. -/)]
  Metric.isCoarselyGeodesicSpace_iff_isQuasiGeodesicSpace
  Metric.IsQuasiGeodesicSpaceWith.isCoarselyGeodesicSpace
  Metric.IsCoarselyGeodesicSpaceWith.isQuasiGeodesicSpace

/-! ## Graphs as metric spaces

Blueprint nodes of the chapter `graph_metrics.tex`, for
`Coarse/Combinatorics/SimpleGraph/{WithDist, Realization}.lean`.
-/

attribute [blueprint "SimpleGraph.WithDist" (title := /-- The graph metric -/)
  (statement := /-- Let $\Gamma$ be a graph in which any two vertices are joined by a walk
    (\emph{preconnected}, in Mathlib's terms). The graph distance $d_\Gamma(u, v)$, the least
    length of a walk from $u$ to $v$, is a metric on its vertices. In Lean the metric lives on a
    copy \texttt{G.WithDist} of the vertex set, as the word metric lives on
    \texttt{P.WithWordMetric}. The graph metric is $(1, 1, 0)$-coarsely geodesic, and an
    isomorphism of graphs is an isometry of their graph metrics. If $\Gamma$ is also locally
    finite, its balls are finite. -/)
  (proof := /-- The graph distance is symmetric, vanishes exactly on the diagonal of a preconnected
    graph, and satisfies the triangle inequality by concatenating walks. A shortest walk from $u$
    to $v$ is a $1$-chain with $d_\Gamma(u, v)$ steps, and an isomorphism maps walks to walks of
    the same length. A ball of radius $r + 1$ lies in the union of the ball of radius $r$ with the
    neighbourhoods of its vertices, which is finite by induction. -/)]
  SimpleGraph.WithDist SimpleGraph.WithDist.instMetricSpace
  SimpleGraph.WithDist.isCoarselyGeodesicSpaceWith SimpleGraph.Iso.isometry_withDist
  SimpleGraph.Preconnected.finite_setOf_dist_le

attribute [blueprint "SimpleGraph.Realization"
  (title := /-- Geometric realisation, cf.\ Bridson--Haefliger Def.~I.1.9 -/)
  (statement := /-- Let $\Gamma$ be a simple graph with vertex set $V$ and graph distance
    $d_\Gamma$. Its \emph{geometric realisation} $|\Gamma|$ is obtained from a copy of $[0, 1]$
    for each edge by gluing the endpoints of the copy for the edge $\{u, u'\}$ to the vertices $u$
    and $u'$. A point of $|\Gamma|$ is a vertex, or the point at parameter $s \in (0, 1)$ on the
    edge from $u$ to $u'$, which is the point at parameter $1 - s$ on the edge from $u'$ to $u$.
    Each vertex $v$ is a point of $|\Gamma|$, which defines the \emph{vertex map}
    $V \to |\Gamma|$. The distance from a point $p$ to a vertex $v$ is $d_\Gamma(u, v)$ if $p$ is
    the vertex $u$, and
    \[ d(p, v) = \min\{s + d_\Gamma(u, v),\ 1 - s + d_\Gamma(u', v)\} \]
    if $p$ is at parameter $s$ on the edge from $u$ to $u'$. The distance from $p$ to the point
    $q$ at parameter $t$ on the edge from $v$ to $v'$ is the difference of the parameters of $p$
    and $q$, read from the same endpoint, if $p$ lies inside the same edge, and
    $\min\{d(p, v) + t,\ d(p, v') + 1 - t\}$ otherwise. If $\Gamma$ is preconnected, this
    distance is a metric. -/)
  (proof := /-- The formula does not depend on the endpoint from which a parameter is read:
    exchanging the endpoints of an edge exchanges the two terms of each minimum. It is
    symmetric, since both sides expand to the least of the four numbers
    $d(p, a) + d_\Gamma(a, b) + d(b, q)$ over the endpoints $a$ of the edge of $p$ and $b$ of
    the edge of $q$. It vanishes only on the diagonal: each of these numbers is positive, and two
    points of one edge at distance $0$ have the same parameter. For the triangle inequality, each
    number in the formula is the length of a path made of a piece of an edge, a walk in $\Gamma$
    and a piece of an edge, and the distance is the least such length. A path from $p$ to $q$
    followed by a path from $q$ to $r$ is a path from $p$ to $r$; if it meets a vertex, cutting
    it at its first and last vertex shows that it is at least one of the numbers of the formula
    for $p$ and $r$, and otherwise the three points lie inside one edge and the inequality is that
    of $\mathbb{R}$. -/)]
  SimpleGraph.Realization SimpleGraph.Realization.vertex SimpleGraph.Realization.instMetricSpace

attribute [blueprint "SimpleGraph.Realization.dist_vertex"
  (latexEnv := "lemma")
  (title := /-- Vertices of the realisation -/)
  (statement := /-- The vertex map of a graph $\Gamma$ preserves distances: the distance in
    $|\Gamma|$ between two vertices is their graph distance. If $\Gamma$ is preconnected, every
    point of $|\Gamma|$ is within $\frac12$ of a vertex; in particular the vertex map has
    quasi-dense range. -/)
  (proof := /-- The first statement holds by definition. A point at parameter $s$ on the edge
    from $u$ to $u'$ is at distance $\min\{s, 1 - s\} \le \frac12$ from $u$ or $u'$. -/)]
  SimpleGraph.Realization.dist_vertex SimpleGraph.Realization.quasiDenseRange_vertex

attribute [blueprint "SimpleGraph.Realization.isGeodesicSpace"
  (latexEnv := "lemma")
  (title := /-- The realisation is geodesic, cf.\ Bridson--Haefliger I.1.9 -/)
  (statement := /-- The geometric realisation of a preconnected graph is a geodesic space. -/)
  (proof := /-- If $p, q$ lie inside one edge, the segment of the edge between them is a
    geodesic. Otherwise take endpoints $a, b$ attaining the minimum in the formula for $d(p, q)$
    and a walk $a = w_0, \dots, w_n = b$ with $n = d_\Gamma(a, b)$. Run from $p$ to $a$ along its
    edge, then along the edges $w_i w_{i+1}$ at unit speed, then from $b$ to $q$. This map
    $\gamma$ is defined on $[0, d(p, q)]$, $1$-Lipschitz on each piece and hence everywhere, and
    joins $p$ to $q$. A $1$-Lipschitz map $\gamma \colon [0, \ell] \to X$ with
    $d(\gamma(0), \gamma(\ell)) = \ell$ is isometric: for $s \le t$,
    $d(\gamma(s), \gamma(t)) \ge \ell - d(\gamma(0), \gamma(s)) - d(\gamma(t), \gamma(\ell)) \ge
    \ell - s - (\ell - t) = t - s$. -/)]
  SimpleGraph.Realization.isGeodesicSpace

/-! ## Word metrics and Cayley graphs

Blueprint nodes of the chapter `word_metric.tex`, for
Mathlib's `Mathlib/GroupTheory/Generators.lean` and
`Mathlib/Geometry/Group/WordMetric.lean`, and
`Coarse/Geometry/Group/{CayleySimpleGraph, CayleyGraphMetric, WithWordMetric,
WordMetricBounds}.lean`.
-/

attribute [blueprint "Group.Generators"
  (title := /-- Generating family -/)
  (statement := /-- A \emph{generating family} of a group $G$ indexed by $\iota$ is a map
    $\iota \to G$ whose range generates $G$. -/)]
  Group.Generators

attribute [blueprint "Group.Generators.wordLength"
  (title := /-- Word length -/)
  (statement := /-- The \emph{word length} $|g|_P$ of $g$ is the least length of a word in the
    generators and their inverses whose product is $g$. -/)]
  Group.Generators.wordLength

attribute [blueprint "Group.Generators.groupNorm"
  (title := /-- Word metric -/)
  (statement := /-- The word length is a group norm; the \emph{word metric} is
    $d_P(g, h) = |g^{-1} h|_P$ (L\"oh, Def.~5.2.3). -/)]
  Group.Generators.groupNorm Group.Generators.normedGroup

attribute [blueprint "Group.Generators.WithWordMetric"
  (title := /-- Group with a word metric -/)
  (statement := /-- $(G, d_P)$ is a copy of $G$ carrying the word metric of $P$. The copies for
    different generating families are different spaces, and the identity of $G$ is the map
    $\mathrm{congr}_{P,Q} \colon (G, d_P) \to (G, d_Q)$. -/)]
  Group.Generators.WithWordMetric Group.Generators.WithWordMetric.congr

attribute [blueprint "Group.Generators.cayleySimpleGraph"
  (title := /-- Cayley graph -/)
  (statement := /-- The \emph{Cayley graph} of $P$ has vertex set $G$, with $g$ and $h$
    adjacent when $g \ne h$ and $g^{-1} h$ is a generator or the inverse of one. -/)]
  Group.Generators.cayleySimpleGraph

attribute [blueprint "Group.Generators.dist_cayleySimpleGraph"
  (statement := /-- The graph distance in the Cayley graph is the word metric:
    $d(g, h) = |g^{-1} h|_P$. -/)]
  Group.Generators.dist_cayleySimpleGraph

attribute [blueprint "Group.Generators.isometry_toWithDist_cayleySimpleGraph"
  (latexEnv := "lemma")
  (title := /-- The Cayley graph metric is the word metric -/)
  (statement := /-- The Cayley graph of a generating family $P$ is connected, and the identity of
    the group is an isometry from the word metric of $P$ to the graph metric of the Cayley
    graph. -/)
  (proof := /-- The Cayley graph of a generating set is connected (Mathlib's
    \texttt{SimpleGraph.connected\_mulCayley\_iff}). The distances agree by
    Theorem~\ref{Group.Generators.dist_cayleySimpleGraph}. -/)]
  Group.Generators.isometry_toWithDist_cayleySimpleGraph
  Group.Generators.connected_cayleySimpleGraph

attribute [blueprint "Group.Generators.dist_le_mul_wordLength" (latexEnv := "lemma")
  (title := /-- cf.\ Bridson--Haefliger, Lem.~I.8.18 -/)
  (statement := /-- Let $\varphi \colon G \to X$ satisfy $d(\varphi(g), \varphi(g P_i)) \le K$ for
    all $g \in G$ and all $i$. Then $d(\varphi(g), \varphi(h)) \le K\,|g^{-1} h|_P$ for all
    $g, h$: $\varphi$ is $K$-Lipschitz for the word metric of $P$. -/)
  (proof := /-- Adjacent vertices of the Cayley graph differ by right multiplication by a
    generator, in one direction or the other, so $\varphi$ moves them by at most $K$. By
    Lemma~\ref{SimpleGraph.Walk.dist_le_mul_length}, $\varphi$ then moves the endpoints of a walk
    by at most $K$ times its length. A geodesic word for $g^{-1} h$ gives a walk from $g$ to $h$ of
    length at most $|g^{-1} h|_P$. -/)]
  Group.Generators.dist_le_mul_wordLength

attribute [blueprint "Group.Generators.finite_setOf_wordLength_le" (latexEnv := "lemma")
  (title := /-- Finite balls -/)
  (statement := /-- If $\iota$ is finite, then $\{g \mid |g|_P \le n\}$ is finite for every $n$. -/)
  (proof := /-- It is the image of the finite set of words of length at most $n$. -/)]
  Group.Generators.finite_setOf_wordLength_le

attribute [blueprint "Group.Generators.isCoarselyGeodesicSpaceWith" (latexEnv := "lemma")
  (statement := /-- A group with the word metric of a generating family, $(G, d_P)$, is
    $(1, 1, 0)$-coarsely geodesic. -/)
  (proof := /-- Adjacent vertices of the Cayley graph differ by a generator or its inverse, so they
    are at distance at most $1$: the Cayley graph maps into the Rips graph of $(G, d_P)$ at scale
    $1$. A geodesic word for $g^{-1} h$ gives a walk in the Cayley graph from $g$ to $h$ with at
    most $|g^{-1} h|_P = d(g, h)$ steps. -/)]
  Group.Generators.isCoarselyGeodesicSpaceWith

/-! ## The Švarc–Milnor lemma

Blueprint nodes of the chapter `svarc_milnor.tex`, for
`Coarse/Topology/Bornology/MetricallyProperSMul.lean` and
`Coarse/Geometry/Group/{WithWordMetric, WordMetricBounds, SvarcMilnor, SvarcMilnor/Corollaries,
SvarcMilnor/Int}.lean`: the hypotheses on the action, the lemma and its corollaries.
-/

attribute [blueprint "IsCoboundedSMul"
  (title := /-- Cobounded action -/)
  (statement := /-- The action is \emph{cobounded} if some bounded set $s \subseteq X$ satisfies
    $\bigcup_{g \in G} g s = X$. -/)]
  IsCoboundedSMul

attribute [blueprint "IsMetricallyProperSMul"
  (title := /-- Metrically proper action -/)
  (statement := /-- An action of $G$ on a space $X$ with a bornology is \emph{metrically proper}
    if for every bounded set $B \subseteq X$ the set $\{g \in G \mid g B \cap B \ne \emptyset\}$
    is finite. -/)]
  IsMetricallyProperSMul

attribute [blueprint "isMetricallyProperSMul_of_properlyDiscontinuousSMul" (latexEnv := "lemma")
  (title := /-- Proper and cocompact actions -/)
  (statement := /-- A properly discontinuous action on a proper metric space is metrically
    proper. If $G$ acts isometrically on a pseudometric space $X$ and the orbit space $X/G$, with
    the quotient topology, is compact, then the action is cobounded. -/)
  (proof := /-- \emph{Metrically proper.} A bounded set lies in its closure, which is compact since
    the space is proper; apply the finiteness in the definition of a properly discontinuous
    action.

    \emph{Cobounded.} If $X$ is empty, the empty set is bounded and covers $X$. Otherwise fix
    $x_0 \in X$. The distance to the orbit $G x_0$ is a continuous function on $X$, constant on
    orbits, so it induces a continuous function on the compact space $X/G$, which is bounded, say
    by $\rho$. So every point is within $\rho + 1$ of a point $g x_0$, that is, lies in
    $g\,\bar B(x_0, \rho + 1)$. (This is \texttt{exists\_smul\_closedBall\_eq\_univ} in the copied
    coarse-space library.) -/)]
  isMetricallyProperSMul_of_properlyDiscontinuousSMul isCoboundedSMul_of_compactSpace_quotient

attribute [blueprint "IsMetricallyProperSMul.subgroup" (latexEnv := "lemma")
  (title := /-- Restriction to subgroups -/)
  (statement := /-- The restriction of a metrically proper action to a subgroup is metrically
    proper. If $G$ acts isometrically and coboundedly and $H \le G$ has finite index, then $H$
    acts coboundedly. -/)
  (proof := /-- \emph{Metrically proper.} Subsets of finite sets are finite.

    \emph{Cobounded.} If $s$ works for $G$ and $g_1, \dots, g_k$ represent the left cosets
    $g_j H$, then $\bigcup_j g_j^{-1} s$ is bounded, since the action is isometric, and works for
    $H$: for $x \in g s$, write $g^{-1} = g_j h$ with $h \in H$; then $h x \in g_j^{-1} s$, so
    $x \in h^{-1} g_j^{-1} s$. -/)]
  IsMetricallyProperSMul.subgroup IsCoboundedSMul.of_finiteIndex

attribute [blueprint "Group.Generators.WithWordMetric.isMetricallyProperSMul" (latexEnv := "lemma")
  (title := /-- A group acts on itself with a word metric -/)
  (statement := /-- $G$ acts isometrically on $(G, d_P)$ by left multiplication, and coboundedly.
    If $P$ is finite, the action is metrically proper. -/)
  (proof := /-- \emph{Isometric}: $(g x)^{-1} (g y) = x^{-1} y$. \emph{Cobounded}: the translates
    of $\{1\}$ cover $G$. \emph{Metrically proper}: a bounded set $s$ lies in a ball around $1$,
    which is finite by Lemma~\ref{Group.Generators.finite_setOf_wordLength_le}; if $g a = b$ with
    $a, b \in s$, then $g = b a^{-1}$, so $\{g \mid g s \cap s \ne \emptyset\}$ lies in the finite
    set $s s^{-1}$. -/)]
  Group.Generators.WithWordMetric.isMetricallyProperSMul
  Group.Generators.WithWordMetric.instMulAction
  Group.Generators.WithWordMetric.instIsIsometricSMul
  Group.Generators.WithWordMetric.isCoboundedSMul

attribute [blueprint "Group.fg_of_isCoboundedSMul"
  (title := /-- \v{S}varc--Milnor lemma, finite generation -/)
  (statement := /-- A group acting isometrically, metrically properly and coboundedly on a coarsely
    connected pseudometric space is finitely generated. -/)
  (proof := /-- Let $X$ be $r$-coarsely connected, and choose for each $y \in X$ some $\psi(y) \in
    G$ with $y \in \psi(y) s$.

    \emph{One step.} If $d(y, y') \le r$, then $\psi(y)^{-1} \psi(y') \in S$: the point
    $\psi(y)^{-1} y'$ lies in $\psi(y)^{-1} \psi(y') s \subseteq \psi(y)^{-1} \psi(y') B$, and
    within $r$ of $\psi(y)^{-1} y \in s$, so also in $B$. Similarly, an element $t$ that maps a
    point of $s$ into $s$ lies in $S$.

    \emph{$S$ generates $G$.} Let $H$ be the subgroup generated by $S$. By the first step the coset
    $\psi(y) H$ does not change along an $r$-chain (in Lean, induct on the walk in the Rips graph),
    so $\psi(x_0) H = \psi(g x_0) H$ for every $g$. Both $\psi(x_0)$ and $\psi(g x_0)^{-1} g$ map a
    point of $s$ into $s$ (the points $\psi(x_0)^{-1} x_0$ and $x_0$), so they lie in $S$. Hence $g
    = \psi(x_0) \cdot \psi(x_0)^{-1} \psi(g x_0) \cdot \psi(g x_0)^{-1} g \in H$.

    \emph{$S$ is finite}, since $B$ is bounded and the action is metrically proper. So $S$ is a
    finite generating set, and $G$ is finitely generated.

    \emph{Comparison with the references.} L\"oh (Prop.~5.4.1) and Dru\c{t}u--Kapovich
    (Thm.~8.37) write $g$ as the product of the steps $\psi(y_i)^{-1} \psi(y_{i+1})$ along a chain
    from $x_0$ to $g x_0$. Here the chain only shows that $\psi$ is constant modulo $H$. Like L\"oh,
    and unlike Dru\c{t}u--Kapovich, who take steps shorter than the gap between $B$ and the
    translates $g B$ with $g \notin S$, the proof thickens $B$ by the step size $r$. -/)]
  Group.fg_of_isCoboundedSMul

attribute [blueprint "Group.Generators.isQuasiIsometry_smul_const"
  (title := /-- \v{S}varc--Milnor lemma, quasi-isometry -/)
  (statement := /-- Under the same hypotheses, with $X$ coarsely geodesic, every orbit map $g
    \mapsto g x_0$ is a quasi-isometry from $G$ with the word metric of any finite generating
    family. The bound on the number of steps cannot be dropped: $\Z$ acting by translations on $(\R,
    \sqrt{d})$ satisfies every other hypothesis. -/)
  (proof := /-- Let $X$ be $(r, L, C)$-coarsely geodesic, let $P$ be the generating family and
    $|\cdot|_P$ its word length, and let $\psi$ be as in the proof of
    Theorem~\ref{Group.fg_of_isCoboundedSMul}. $S$ is finite, so its elements have word length at
    most some $K$; let $D = \max_i d(x_0, p_i x_0)$ over the generators $p_i$ of $P$.

    \emph{The orbit map $f(g) = g x_0$ is $D$-Lipschitz} by
    Lemma~\ref{Group.Generators.dist_le_mul_wordLength}: right multiplication by $p_i$ moves $g
    x_0$ by $d(x_0, p_i x_0) \le D$.

    \emph{$\psi$ is coarse Lipschitz} into $(G, d_P)$: by the first step of the proof of
    Theorem~\ref{Group.fg_of_isCoboundedSMul}, $|\psi(y)^{-1} \psi(y')|_P \le K$ when $d(y, y') \le
    r$, so $\psi$ is $(K L, K C)$-coarse Lipschitz by
    Lemma~\ref{Metric.IsCoarselyGeodesicSpaceWith.coarseLipschitzWith}.

    \emph{$\psi$ is a quasi-inverse of $f$.} $\psi(g x_0)^{-1} g \in S$, so $d(\psi(f(g)), g) \le
    K$; and $y$ and $\psi(y) x_0$ both lie in $\psi(y) s$, so $d(f(\psi(y)), y) \le \diam s$.
    Lemma~\ref{Metric.CoarseLipschitzWith.isQuasiIsometry} concludes.

    \emph{Comparison with the references.} L\"oh (Prop.~5.4.1) and Dru\c{t}u--Kapovich
    (Thm.~8.37) prove the lower bound $|g^{-1} h|_S \lesssim d(g x_0, h x_0)$ by writing $g^{-1} h$
    as the product of the steps along a chain, for the word metric $d_S$; a finite family $P$ then
    needs the change of generators
    (Corollary~\ref{Group.Generators.WithWordMetric.isQuasiIsometry_congr}).
    Here the lower bound is the coarse Lipschitz bound of the quasi-inverse $\psi$, as in
    Dru\c{t}u--Kapovich, Lem.~8.29 (for uniformly proper maps), and $d_P$ is used directly, with no
    change of generators. -/)]
  Group.Generators.isQuasiIsometry_smul_const

attribute [blueprint "Group.fg_of_properlyDiscontinuousSMul" (latexEnv := "corollary")
  (title := /-- \v{S}varc--Milnor lemma, topological form, L\"oh Cor.~5.4.2 -/)
  (statement := /-- Let a group $G$ act isometrically, properly discontinuously and cocompactly on
    a proper geodesic pseudometric space $X$. If $X$ is nonempty, then $G$ is finitely generated.
    Every orbit map $g \mapsto g x_0$ is a quasi-isometry from $G$ with the word metric of any
    finite generating family. -/)
  (proof := /-- The action is metrically proper and cobounded
    (Lemma~\ref{isMetricallyProperSMul_of_properlyDiscontinuousSMul}), and the space is coarsely
    geodesic (Lemma~\ref{Metric.IsGeodesicSpace.isCoarselyGeodesicSpaceWith}), hence coarsely
    connected if it is nonempty. Apply Theorems~\ref{Group.fg_of_isCoboundedSMul}
    and~\ref{Group.Generators.isQuasiIsometry_smul_const}. -/)]
  Group.fg_of_properlyDiscontinuousSMul
  Group.Generators.isQuasiIsometry_smul_const_of_properlyDiscontinuousSMul

attribute [blueprint "Group.Generators.WithWordMetric.isQuasiIsometry_congr"
  (latexEnv := "corollary")
  (title := /-- Change of generators, L\"oh Prop.~5.2.5 -/)
  (statement := /-- For finite generating families $P$ and $Q$ of $G$, the identity
    $\mathrm{congr}_{P,Q} \colon (G, d_P) \to (G, d_Q)$ is a quasi-isometry (it is even
    bilipschitz). -/)
  (proof := /-- As in L\"oh. Let $K$ bound the $Q$-lengths $|P_i|_Q$ of the generators of $P$,
    which are finitely many. The identity map $G \to (G, d_Q)$ moves $g$ and $g P_i$ apart by
    $d_Q(g, g P_i) = |P_i|_Q \le K$, so $|g|_Q \le K\,|g|_P$ by
    Lemma~\ref{Group.Generators.dist_le_mul_wordLength} at $1$ and $g$ (L\"oh's argument: write
    $g$ as a product of $|g|_P$ generators and inverses, and bound each factor's $Q$-length by
    $K$). So $\mathrm{congr}_{P,Q}$ is $K$-Lipschitz. By symmetry so is its inverse: it is a
    bijection that is Lipschitz with a Lipschitz inverse, hence antilipschitz, and
    Lemma~\ref{Metric.isQuasiIsometry_of_bilipschitz} concludes. -/)]
  Group.Generators.WithWordMetric.isQuasiIsometry_congr

attribute [blueprint "Subgroup.isQuasiIsometry_subtype" (latexEnv := "corollary")
  (title := /-- Finite-index subgroups -/)
  (statement := /-- If $G$ is finitely generated and $H \le G$ has finite index, then the inclusion
    $H \to G$ is a quasi-isometry for any finite generating families of $H$ and $G$. -/)
  (proof := /-- $H$ acts on $(G, d_P)$ by left multiplication, isometrically, metrically properly
    (by restriction of the action of $G$,
    Lemma~\ref{Group.Generators.WithWordMetric.isMetricallyProperSMul}) and coboundedly (by finite
    index, Lemma~\ref{IsMetricallyProperSMul.subgroup}). Apply
    Theorem~\ref{Group.Generators.isQuasiIsometry_smul_const} with $x_0 = 1$, whose orbit map is
    the inclusion. -/)]
  Subgroup.isQuasiIsometry_subtype

attribute [blueprint "QuotientGroup.isQuasiIsometry_mk" (latexEnv := "corollary")
  (title := /-- Quotients by finite normal subgroups, L\"oh Cor.~5.4.7 -/)
  (statement := /-- Let $N$ be a finite normal subgroup of $G$, and $P$, $Q$ finite generating
    families of $G$ and $G/N$. Then the quotient map $(G, d_P) \to (G/N, d_Q)$ is a
    quasi-isometry. -/)
  (proof := /-- $G$ acts on $(G/N, d_Q)$ through the quotient map, $g \cdot x = (gN)x$,
    isometrically (Lemma~\ref{Group.Generators.WithWordMetric.isMetricallyProperSMul}, for $G/N$
    acting on itself). The action is metrically proper: for a bounded $B$, the elements $g$ with $g
    B \cap B \ne \emptyset$ are the preimage under the quotient map of the finite set of $h \in
    G/N$ with $h B \cap B \ne \emptyset$ (by the same lemma), and this preimage is finite since
    the fibres of the quotient map are cosets of the finite group $N$. The action is cobounded, with
    the set $\{1\}$, since the quotient map is surjective. The word metric of $Q$ is coarsely
    geodesic (Lemma~\ref{Group.Generators.isCoarselyGeodesicSpaceWith}). Apply
    Theorem~\ref{Group.Generators.isQuasiIsometry_smul_const} with $x_0 = 1$, whose orbit map is
    the quotient map. L\"oh's statement also says that $G/N$ is finitely generated if and only if
    $G$ is; that part is not stated here. -/)]
  QuotientGroup.isQuasiIsometry_mk

attribute [blueprint "Int.quasiIsometric_pi_euclideanSpace" (latexEnv := "corollary")
  (title := /-- $\Z^n$ and $\R^n$, L\"oh Ex.~5.2.8 -/)
  (statement := /-- $\Z^n$ with the word metric of any finite generating family (for instance the
    standard basis) is quasi-isometric to $\R^n$. -/)
  (proof := /-- $\Z^n$ acts on $\R^n$ by translations, isometrically. The action is metrically
    proper: if $v + a = b$ with $a, b$ in a bounded set $B$, then every coordinate of $v$ is at most
    $\|v\| = d(a, b) \le \diam B$ in absolute value, which leaves finitely many $v$. It is
    cobounded: the translates of the unit cube $[0, 1]^n$, which is compact, hence bounded, cover
    $\R^n$, since $x = \lfloor x \rfloor + \{x\}$ coordinatewise. $\R^n$ is coarsely geodesic
    (Lemma~\ref{NormedSpace.isCoarselyGeodesicSpaceWith}).
    Theorem~\ref{Group.Generators.isQuasiIsometry_smul_const}, in its form for additive groups,
    makes the orbit map of $0$ a quasi-isometry. L\"oh argues directly instead: the inclusion
    $\Z^n \to \R^n$ is a quasi-isometric embedding with quasi-dense image, hence a quasi-isometry
    (Theorem~\ref{Metric.isQuasiIsometry_iff_quasiDenseRange}). Going through
    Theorem~\ref{Group.Generators.isQuasiIsometry_smul_const} tests the main theorem. -/)]
  Int.quasiIsometric_pi_euclideanSpace

/-! ## Hyperbolic spaces

Blueprint nodes of the chapter `hyperbolic.tex`, for
`Coarse/Topology/MetricSpace/{Hyperbolic, SlimTriangles, QuasiHyperbolic,
QuasiGeodesicStability, HyperbolicInvariance}.lean`.
-/

attribute [blueprint "Metric.IsHyperbolicWith"
  (title := /-- Hyperbolic space -/)
  (statement := /-- A pseudometric space is \emph{$\delta$-hyperbolic} if it satisfies Gromov's
    four-point condition with constant $\delta$, and \emph{hyperbolic} if it is
    $\delta$-hyperbolic for some $\delta$. This is $(\delta)$-hyperbolicity in the sense of
    Bridson--Haefliger, Definition III.H.1.20. -/)]
  Metric.IsHyperbolicWith Metric.IsHyperbolic

attribute [blueprint "Metric.IsHyperbolicWith.of_isometry_of_quasiDenseRange"
  (latexEnv := "lemma")
  (title := /-- Four-point condition from a quasi-dense subspace -/)
  (statement := /-- Let $f \colon X \to Y$ be an isometric map of pseudometric spaces such that
    every point of $Y$ is within $C$ of a point of $f(X)$. If $X$ satisfies the four-point condition
    with constant $\delta$, then $Y$ satisfies it with constant $\delta + 6C$. -/)
  (proof := /-- Given $w, x, y, z \in Y$, choose $w', x', y', z' \in X$ whose images are within $C$
    of them. Each distance between two of the four points changes by at most $2C$ when they are
    replaced by the images, so each Gromov product, half a sum of three distances, changes by at
    most $3C$. The four-point condition for $w', x', y', z'$ in $X$, transported by the isometry,
    gives $(x \cdot z)_w \ge (fx' \cdot fz')_{fw'} - 3C \ge \min\{(fx' \cdot fy')_{fw'}, (fy' \cdot
    fz')_{fw'}\} - \delta - 3C \ge \min\{(x \cdot y)_w, (y \cdot z)_w\} - \delta - 6C$. -/)
  (proofUses := [])]
  Metric.IsHyperbolicWith.of_isometry_of_quasiDenseRange

attribute [blueprint "Metric.HasSlimTrianglesWith"
  (title := /-- Slim triangles, L\"oh Def.~7.2.1, Bridson--Haefliger Def.~III.H.1.1 -/)
  (statement := /-- A \emph{geodesic triangle} with vertices $x, y, z$ in a pseudometric space $X$
    consists of geodesic segments from $x$ to $y$, from $y$ to $z$ and from $z$ to $x$, its sides.
    It is \emph{$\delta$-slim} if every point of each side is within distance $\delta$ of a point of
    one of the other two sides. The space $X$ has \emph{$\delta$-slim triangles} if every geodesic
    triangle in $X$ is $\delta$-slim. -/)]
  Metric.HasSlimTrianglesWith

attribute [blueprint "Metric.HasSlimTrianglesWith.infDist_le_gromovProduct_add"
  (latexEnv := "lemma")
  (title := /-- cf.\ Dru\c{t}u--Kapovich Lem.~11.22 -/)
  (statement := /-- Let $X$ be a geodesic pseudometric space with $\delta$-slim triangles, $S$ a
    geodesic segment from $x$ to $y$ and $p \in X$. The distance from $p$ to $S$ is at most
    $(x \cdot y)_p + 2\delta$. -/)
  (proof := /-- Let $\gamma$ be a geodesic with image $S$. Choose geodesics from $y$ to $p$ and from
    $p$ to $x$; with $\gamma$ they form a $\delta$-slim triangle. The parameters $t$ for which
    $\gamma(t)$ is within $\delta$ of the side from $p$ to $x$, respectively from $y$ to $p$, form
    two closed sets covering the interval of $\gamma$ and containing its left, respectively right,
    endpoint; since the interval is connected, some $z = \gamma(t)$ is within $\delta$ of a point
    $a$ of the first side and a point $b$ of the second. Then $d(p, z) \le d(p, a) + \delta = d(p,
    x) - d(a, x) + \delta \le d(p, x) - d(x, z) + 2\delta$, and likewise $d(p, z) \le d(p, y) - d(y,
    z) + 2\delta$. Adding, with $d(x, z) + d(z, y) = d(x, y)$, gives $d(p, z) \le (x \cdot y)_p +
    2\delta$, which bounds the distance from $p$ to $S$. -/)]
  Metric.HasSlimTrianglesWith.infDist_le_gromovProduct_add

attribute [blueprint "Metric.HasSlimTrianglesWith.isHyperbolicWith" (latexEnv := "lemma")
  (title := /-- Slim triangles give the four-point condition, cf.\ Bridson--Haefliger
    Prop.~III.H.1.22 -/)
  (statement := /-- If $X$ has $\delta$-slim triangles and is geodesic, then $X$ satisfies the
    four-point condition with constant $3\delta$. -/)
  (proof := /-- For a geodesic segment $S$ from $x$ to $y$ and a point $w$: (a) $(x \cdot y)_w \le
    d(w, p)$ for every $p \in S$, by the triangle inequality; (b) the distance from $w$ to $S$ is
    at most $(x \cdot y)_w + 2\delta$
    (Lemma~\ref{Metric.HasSlimTrianglesWith.infDist_le_gromovProduct_add}). Given $w, x, y, z$,
    choose a geodesic triangle with vertices $x, y, z$ and a point $p$ of its side from $x$ to $z$
    nearest to $w$, which exists as the side is compact; by (b), $d(w, p) \le (x \cdot z)_w +
    2\delta$. It is within $\delta$ of a point $q$ on another side, say from $x$ to $y$, and (a)
    gives $(x \cdot y)_w \le d(w, q) \le (x \cdot z)_w + 3\delta$. So
    $\min\{(x \cdot y)_w, (y \cdot z)_w\} - 3\delta \le (x \cdot z)_w$. -/)]
  Metric.HasSlimTrianglesWith.isHyperbolicWith

attribute [blueprint "Metric.IsHyperbolicWith.hasSlimTrianglesWith" (latexEnv := "lemma")
  (title := /-- The four-point condition gives slim triangles, cf.\ Bridson--Haefliger
    Prop.~III.H.1.22 -/)
  (statement := /-- If $X$ satisfies the four-point condition with constant $\delta$, then it has
    $3\delta$-slim triangles. -/)
  (proof := /-- Let $p$ lie on the side from $x$ to $y$ of a triangle $x, y, z$. As $(x \cdot y)_p =
    0$, the four-point condition at $p$ gives $(x \cdot z)_p \le \delta$ or
    $(z \cdot y)_p \le \delta$. In the first case let $q$ be the point of the side from $z$ to $x$
    with $d(x, q) = (p \cdot z)_x$; then $d(q, z) = (p \cdot x)_z$, as the two Gromov products add
    up to $d(x, z)$. Since $q$ lies between $x$ and $z$, $(z \cdot q)_x = d(x, q)$ and
    $(x \cdot q)_z = d(z, q)$. The four-point condition at $x$ for $p, z, q$ gives
    $(p \cdot z)_x - \delta \le (p \cdot q)_x$, and at $z$ for $p, x, q$ it gives
    $(p \cdot x)_z - \delta \le (p \cdot q)_z$. Adding the two,
    $d(x, z) - 2\delta \le \frac12\bigl(d(x, p) + d(z, p) + d(x, z)\bigr) - d(p, q)$, that is,
    $d(p, q) \le (x \cdot z)_p + 2\delta \le 3\delta$. In the second case the same argument gives
    a point of the side from $y$ to $z$. In Lean the bound
    $d(p, q) \le (x \cdot y)_p + 2\delta$ for a point $q$ of a geodesic segment from $x$ to $y$
    is the helper \texttt{Metric.IsHyperbolicWith.exists\_dist\_le\_gromovProduct\_add}. -/)]
  Metric.IsHyperbolicWith.hasSlimTrianglesWith

attribute [blueprint "Metric.isHyperbolic_iff_exists_hasSlimTrianglesWith"
  (title := /-- L\"oh Ex.~7.E.10, Bridson--Haefliger Prop.~III.H.1.22 -/)
  (statement := /-- A geodesic pseudometric space is hyperbolic if and only if it has $\delta$-slim
    triangles for some $\delta$. -/)
  (proof := /-- ``If'' is Lemma~\ref{Metric.HasSlimTrianglesWith.isHyperbolicWith}, ``only if'' is
    Lemma~\ref{Metric.IsHyperbolicWith.hasSlimTrianglesWith}. L\"oh leaves the theorem as an
    exercise and suggests going through thin triangles (Exercise 7.E.9); Bridson--Haefliger go
    through the insize. -/)]
  Metric.isHyperbolic_iff_exists_hasSlimTrianglesWith

attribute [blueprint "Metric.HasSlimQuasiGeodesicTrianglesWith"
  (title := /-- Slim quasi-geodesic triangles, L\"oh Def.~7.2.5 -/)
  (statement := /-- Let $c, b \ge 0$. A \emph{$(c, b)$-quasi-geodesic triangle} with vertices $x, y,
    z$ in a pseudometric space $X$ consists of $(c, b)$-quasi-geodesic segments from $x$ to $y$,
    from $y$ to $z$ and from $z$ to $x$, its sides. It is \emph{$\delta$-slim} if every point of
    each side is within distance $\delta$ of a point of one of the other two sides. The space $X$
    has \emph{$\delta$-slim $(c, b)$-quasi-geodesic triangles} if every $(c, b)$-quasi-geodesic
    triangle in $X$ is $\delta$-slim. -/)]
  Metric.HasSlimQuasiGeodesicTrianglesWith

attribute [blueprint "Metric.IsQuasiHyperbolic"
  (title := /-- Quasi-hyperbolic space, cf.\ L\"oh Def.~7.2.6 -/)
  (statement := /-- A pseudometric space $X$ is \emph{quasi-hyperbolic} if it is coarsely geodesic
    (Definition~\ref{Metric.IsCoarselyGeodesicSpaceWith}) and for all $c, b \ge 0$ there is $\delta$
    such that $X$ has $\delta$-slim $(c, b)$-quasi-geodesic triangles
    (Definition~\ref{Metric.HasSlimQuasiGeodesicTrianglesWith}). -/)]
  Metric.IsQuasiHyperbolic

attribute [blueprint "Metric.IsQuasiIsometricEmbedding.isQuasiHyperbolic"
  (latexEnv := "lemma")
  (title := /-- Invariance of quasi-hyperbolicity, L\"oh Prop.~7.2.9 -/)
  (statement := /-- Let $f \colon X \to Y$ be a quasi-isometric embedding of pseudometric spaces. If
    $X$ is coarsely geodesic and $Y$ is quasi-hyperbolic, then $X$ is quasi-hyperbolic. -/)
  (proof := /-- Let $f$ be a $(c_0, b_0)$-quasi-isometric embedding and $c, b \ge 0$. A
    $(c, b)$-quasi-geodesic on $[t, t']$ is a map whose restriction to $[t, t']$ is a
    $(c, b)$-quasi-isometric embedding. Composed with $f$, its two bounds compose as in
    Lemma~\ref{Metric.IsQuasiIsometricEmbedding.comp}, with constants that depend only on
    $c_0, b_0, c, b$. So there are $c', b'$, the same for all $(c, b)$-quasi-geodesics, such that
    the composite is a $(c', b')$-quasi-geodesic (the last remark of
    Definition~\ref{Metric.IsQuasiIsometricEmbeddingWith}), and the image under $f$
    of a $(c, b)$-quasi-geodesic triangle of $X$ is a $(c', b')$-quasi-geodesic triangle of $Y$;
    take $\delta$ for $c', b'$ in $Y$. For a point $p$ of one side there is then a point $q$ of
    another side with $d(f p, f q) \le \delta$, and the lower bound of $f$ gives
    $d(p, q) \le c_0 \delta + c_0 b_0$. So the $(c, b)$-quasi-geodesic triangles of $X$ are
    $c_0(\delta + b_0)$-slim. -/)]
  Metric.IsQuasiIsometricEmbedding.isQuasiHyperbolic

attribute [blueprint "Metric.HasSlimTrianglesWith.exists_hausdorffDist_le"
  (title := /-- Stability of quasi-geodesics, cf.\ Bridson--Haefliger Thm.~III.H.1.7, L\"oh
    Thm.~7.2.11 -/)
  (statement := /-- Let $X$ be a geodesic pseudometric space with $\delta$-slim triangles, and
    $c, b \ge 0$. There is $R$ such that for every $(c, b)$-quasi-geodesic $\gamma$ and every
    geodesic segment $S$ from $x$ to $y$ in $X$, the Hausdorff distance between the image of
    $\gamma$ and $S$ is at most $R$. -/)
  (proof := /-- The proof is Bridson--Haefliger's, with chains of points in place of rectifiable
    paths (design decision D27). Put $r = c + b$.

    \emph{Chains.} If $x_0, \dots, x_n$ satisfy $d(x_i, x_{i+1}) \le r$ and $n \le 2^k$, then every
    point of a geodesic segment from $x_0$ to $x_n$ is within $k\delta + r$ of some $x_i$.
    Induction on $k$: for $n \le 1$ every point $p$ of the segment has $d(p, x_0) \le d(x_0, x_n)
    \le r$. Otherwise let $m = \lfloor n/2 \rfloor$, so that both halves of the chain have at most
    $2^{k-1}$ steps. Geodesic segments from $x_0$ to $x_m$ and from $x_m$ to $x_n$ form a geodesic
    triangle with the given one, so every point of the given segment is within $\delta$ of a point
    of one of the other two, which by induction is within $(k-1)\delta + r$ of a point of the
    corresponding half. This is Bridson--Haefliger's Proposition III.H.1.6 for chains.

    \emph{Sampling.} Let $\gamma$ be defined on $[t, t']$ and $a \le a'$ in $[t, t']$. The points
    $\gamma(\min\{a + i, a'\})$, $i = 0, \dots, \lceil a' - a \rceil$, form a chain from
    $\gamma(a)$ to $\gamma(a')$ with steps at most $r$, by the upper bound of $\gamma$. So if
    $\lceil |a' - a| \rceil \le 2^k$, every point of a geodesic segment from $\gamma(a)$ to
    $\gamma(a')$ is within $k\delta + r$ of a point of $\gamma$.

    \emph{The geodesic is near $\gamma$.} Let $\gamma'$ be a geodesic on $[u, u']$ with image $S$.
    The distance from $\gamma'(s)$ to the image of $\gamma$ is continuous in $s$; let $D$ be its
    maximum, attained at $p = \gamma'(s_0)$. Let $y = \gamma'(\max\{s_0 - (2D + 1), u\})$ and $z =
    \gamma'(\min\{s_0 + (2D + 1), u'\})$. Choose points $y' = \gamma(a)$ and $z' = \gamma(a')$
    within $D + 1$ of $y$ and $z$, with $y' = y$ if $y = \gamma'(u)$ and $z' = z$ if $z =
    \gamma'(u')$. A point within $d(y, y')$ of $y$ is at distance at least $D$ from $p$: if $y' =
    y$ it is at distance $0$ from $y$, which lies on $\gamma$; otherwise $d(p, y) = 2D + 1$ and
    $d(y, y') < D + 1$. The same holds at $z$. Choose geodesic segments $[y, y']$, $[y', z']$,
    $[z', z]$ and $[z, y']$. By slimness of the triangle $y, z, y'$, the point $p$ is within
    $\delta$ of a point of $[y, y']$ or of a point $q$ of $[z, y']$; by slimness of the triangle
    $z, y', z'$, the point $q$ is within $\delta$ of a point of $[y', z']$ or of $[z', z]$. The
    points of $[y, y']$ and of $[z', z]$ are at distance at least $D$ from $p$, so in those cases
    $D \le 2\delta$. In the remaining case $p$ is within $2\delta$ of a point of $[y', z']$, which
    by the sampling step is within $k\delta + r$ of a point of $\gamma$, for the least $k$ with
    $\lceil |a' - a| \rceil \le 2^k$; so $D \le (k + 2)\delta + r$. If $k \ge 1$, then
    $2^{k-1} < |a' - a| + 1 \le c\,d(y', z') + cb + 1 \le c(6D + 4) + cb + 1$, by the lower bound
    of $\gamma$ and $d(y', z') \le (D + 1) + (4D + 2) + (D + 1)$. An exponential outgrows a linear
    function (through $m^2 \le 2 \cdot 2^m$), so the two inequalities bound $D$ by a constant
    $D_0$ depending only on $\delta$, $c$ and $b$. Bridson--Haefliger apply their Proposition
    III.H.1.6 to the path from $y$ to $y'$, along the quasi-geodesic to $z'$ and on to $z$; the
    two triangles replace its first and last piece.

    \emph{$\gamma$ is near the geodesic.} Let $D_1 = D_0 + 1$, so that every point of $S$ is
    within $D_1$ of a point of $\gamma$. Fix $m \in [t, t']$. The sets of $s \in [u, u']$ with
    $\gamma'(s)$ at distance at most $D_1$ from $\gamma([t, m])$, respectively from
    $\gamma([m, t'])$, are closed, cover $[u, u']$, and contain $u$, respectively $u'$. As
    $[u, u']$ is connected, some $\gamma'(s)$ is within $D_1 + 1$ of $\gamma(a_1)$ and of
    $\gamma(a_2)$ with $a_1 \le m \le a_2$. Then $m - a_1 \le a_2 - a_1 \le c(2D_1 + 2) + cb$ by
    the lower bound of $\gamma$, so $d(\gamma(m), \gamma'(s)) \le D_1 + 1 + c(c(2D_1 + 2) + cb) +
    b$ by its upper bound. This is the bound $R$. Both images are nonempty, and each lies within
    $R$ of the other, so their Hausdorff distance is at most $R$. -/)]
  Metric.HasSlimTrianglesWith.exists_hausdorffDist_le

attribute [blueprint "Metric.isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith"
  (title := /-- Hyperbolicity and quasi-hyperbolicity, L\"oh Thm.~7.2.10 -/)
  (statement := /-- A geodesic pseudometric space is quasi-hyperbolic if and only if it has
    $\delta$-slim triangles for some $\delta$. -/)
  (proof := /-- ``Only if'': a geodesic triangle is a $(1, 0)$-quasi-geodesic triangle, so take
    $\delta$ for $c = 1$, $b = 0$. ``If'': a geodesic space is coarsely geodesic
    (Lemma~\ref{Metric.IsGeodesicSpace.isCoarselyGeodesicSpaceWith}). Let the triangles be
    $\delta$-slim, $c, b \ge 0$, and $R$ as in
    Theorem~\ref{Metric.HasSlimTrianglesWith.exists_hausdorffDist_le}. Given a $(c,
    b)$-quasi-geodesic triangle, choose geodesics between its vertices; they form a $\delta$-slim
    geodesic triangle. A point of one quasi-geodesic side is within $R + 1$ of a point of the
    geodesic side with the same endpoints, which is within $\delta$ of a point of another geodesic
    side, which is within $R + 1$ of a point of the corresponding quasi-geodesic side. So the
    quasi-geodesic triangle is $(2R + \delta + 2)$-slim. The Hausdorff distance gives these points
    because both sides are nonempty and bounded: a geodesic segment is compact, and a $(c,
    b)$-quasi-geodesic on $[t, t']$ stays within $c(t' - t) + b$ of its start. -/)]
  Metric.isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith

attribute [blueprint "Metric.IsQuasiIsometricEmbedding.exists_hasSlimTrianglesWith"
  (latexEnv := "corollary")
  (title := /-- Hyperbolicity and quasi-isometric embeddings, Bridson--Haefliger Thm.~III.H.1.9,
    L\"oh Cor.~7.2.13 -/)
  (statement := /-- Let $X$ and $Y$ be geodesic pseudometric spaces and $f \colon X \to Y$ a
    quasi-isometric embedding. If $Y$ has $\delta$-slim triangles for some $\delta$, then $X$ has
    $\delta'$-slim triangles for some $\delta'$. -/)
  (proof := /-- $Y$ is quasi-hyperbolic
    (Theorem~\ref{Metric.isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith}), $X$ is coarsely
    geodesic (Lemma~\ref{Metric.IsGeodesicSpace.isCoarselyGeodesicSpaceWith}), so $X$ is
    quasi-hyperbolic (Lemma~\ref{Metric.IsQuasiIsometricEmbedding.isQuasiHyperbolic}) and has slim
    triangles (Theorem~\ref{Metric.isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith} again). -/)]
  Metric.IsQuasiIsometricEmbedding.exists_hasSlimTrianglesWith

/-! ## Hyperbolic groups

Blueprint nodes of the chapter `hyperbolic_groups.tex`, for
`Coarse/Geometry/Group/{Hyperbolic, HyperbolicGenerators}.lean`.
-/

attribute [blueprint "Group.Generators.IsHyperbolicWith"
  (title := /-- Hyperbolic group -/)
  (statement := /-- A group is \emph{hyperbolic} if it is hyperbolic for the word metric of some
    finite generating family. -/)]
  Group.Generators.IsHyperbolicWith Group.IsHyperbolic

attribute [blueprint "Group.Generators.isQuasiHyperbolic_iff"
  (title := /-- Four-point condition and quasi-hyperbolicity for word metrics -/)
  (statement := /-- Let $P$ be a finite generating family of a group $G$. The word metric of $P$ is
    quasi-hyperbolic if and only if it satisfies the four-point condition with some constant
    $\delta$. -/)
  (proof := /-- The Cayley graph of $P$ is connected, as $P$ generates $G$; write $|P|$ for its
    geometric realisation (Definition~\ref{SimpleGraph.Realization}) and $\iota \colon (G, d_P) \to
    |P|$ for the vertex map. By Lemma~\ref{SimpleGraph.Realization.dist_vertex} and
    Theorem~\ref{Group.Generators.dist_cayleySimpleGraph}, $\iota$ is isometric and every point of
    $|P|$ is within $\frac12$ of its image, so it is a quasi-isometry
    (Theorem~\ref{Metric.isQuasiIsometry_iff_quasiDenseRange}); $|P|$ is geodesic
    (Lemma~\ref{SimpleGraph.Realization.isGeodesicSpace}) and $(G, d_P)$ is coarsely geodesic
    (Lemma~\ref{Group.Generators.isCoarselyGeodesicSpaceWith}).

    ``If'': by Lemma~\ref{Metric.IsHyperbolicWith.of_isometry_of_quasiDenseRange}, $|P|$ satisfies
    the four-point condition with constant $\delta + 3$, so it has slim triangles
    (Lemma~\ref{Metric.IsHyperbolicWith.hasSlimTrianglesWith}) and is quasi-hyperbolic
    (Theorem~\ref{Metric.isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith}); then so is $(G, d_P)$,
    through $\iota$ (Lemma~\ref{Metric.IsQuasiIsometricEmbedding.isQuasiHyperbolic}).

    ``Only if'': a quasi-inverse of $\iota$ is a quasi-isometric embedding $|P| \to (G, d_P)$, and
    $|P|$ is coarsely geodesic, so $|P|$ is quasi-hyperbolic
    (Lemma~\ref{Metric.IsQuasiIsometricEmbedding.isQuasiHyperbolic}), has slim triangles
    (Theorem~\ref{Metric.isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith}) and satisfies the
    four-point condition (Lemma~\ref{Metric.HasSlimTrianglesWith.isHyperbolicWith}). It passes to
    the isometric image of $(G, d_P)$ with the same constant (restriction to a subspace,
    \texttt{Metric.IsHyperbolicWith.of\_isometry}). -/)
  (proofUses := ["SimpleGraph.Realization", "SimpleGraph.Realization.dist_vertex",
    "SimpleGraph.Realization.isGeodesicSpace", "Group.Generators.dist_cayleySimpleGraph",
    "Metric.isQuasiIsometry_iff_quasiDenseRange", "Group.Generators.isCoarselyGeodesicSpaceWith",
    "Metric.IsGeodesicSpace.isCoarselyGeodesicSpaceWith",
    "Metric.IsHyperbolicWith.of_isometry_of_quasiDenseRange",
    "Metric.IsHyperbolicWith.hasSlimTrianglesWith", "Metric.HasSlimTrianglesWith.isHyperbolicWith",
    "Metric.isQuasiHyperbolic_iff_exists_hasSlimTrianglesWith",
    "Metric.IsQuasiIsometricEmbedding.isQuasiHyperbolic"])]
  Group.Generators.isQuasiHyperbolic_iff

attribute [blueprint "Group.Generators.isHyperbolic_iff_isQuasiHyperbolic"
  (title := /-- Hyperbolic groups, cf.\ L\"oh Def.~7.3.1 -/)
  (statement := /-- Let $P$ be a finite generating family of a group $G$. Then $G$ is hyperbolic if
    and only if the word metric of $P$ is quasi-hyperbolic. -/)
  (proof := /-- ``Only if'': some finite generating family $Q$ has a word metric satisfying the
    four-point condition, which is then quasi-hyperbolic
    (Theorem~\ref{Group.Generators.isQuasiHyperbolic_iff}). The identity $(G, d_P) \to (G, d_Q)$ is
    a quasi-isometry (Corollary~\ref{Group.Generators.WithWordMetric.isQuasiIsometry_congr}) and
    $(G, d_P)$ is coarsely geodesic (Lemma~\ref{Group.Generators.isCoarselyGeodesicSpaceWith}), so
    $(G, d_P)$ is quasi-hyperbolic (Lemma~\ref{Metric.IsQuasiIsometricEmbedding.isQuasiHyperbolic}).
    ``If'': by Theorem~\ref{Group.Generators.isQuasiHyperbolic_iff} the word metric of $P$ satisfies
    the four-point condition, so $G$ is hyperbolic
    (\texttt{Group.Generators.IsHyperbolicWith.isHyperbolic}). -/)
  (proofUses := ["Group.Generators.isQuasiHyperbolic_iff",
    "Group.Generators.WithWordMetric.isQuasiIsometry_congr",
    "Metric.IsQuasiIsometricEmbedding.isQuasiHyperbolic",
    "Group.Generators.isCoarselyGeodesicSpaceWith"])]
  Group.Generators.isHyperbolic_iff_isQuasiHyperbolic

attribute [blueprint "Group.Generators.isHyperbolic_iff"
  (title := /-- Independence of the generating family -/)
  (statement := /-- For a finite generating family $P$ of $G$, $G$ is hyperbolic if and only if it
    is $\delta$-hyperbolic for the word metric of $P$ for some $\delta$: whether $G$ is hyperbolic
    does not depend on the family. -/)
  (proof := /-- By Theorem~\ref{Group.Generators.isHyperbolic_iff_isQuasiHyperbolic}, $G$ is
    hyperbolic if and only if the word metric of $P$ is quasi-hyperbolic, and by
    Theorem~\ref{Group.Generators.isQuasiHyperbolic_iff} this holds if and only if that word metric
    satisfies the four-point condition with some constant. -/)
  (proofUses := ["Group.Generators.isHyperbolic_iff_isQuasiHyperbolic",
    "Group.Generators.isQuasiHyperbolic_iff"])]
  Group.Generators.isHyperbolic_iff

/-! ## The Gromov boundary

Blueprint nodes of the chapter `gromov_boundary.tex`. None is formalized yet.
-/

/-! ## Schreier graphs and ends

Blueprint nodes of the chapter `schreier_graphs.tex`, for
`Coarse/Combinatorics/SimpleGraph/Ends/{NumEnds, AlmostConst}.lean` and
`Coarse/Combinatorics/Quiver/{SchreierGraph, SchreierGraph/Metric, SchreierGraph/Ends,
OrbitDiagram, ConjDiagram}.lean`.
-/

attribute [blueprint "Quiver.SchreierGraph.toSimpleGraph"
  (title := /-- The simple graph of a Schreier graph -/)
  (statement := /-- Let a group $M$ act on a set $V$ and let $\iota \colon S \to M$. The
    \emph{Schreier graph} of $\iota$ (Mathlib's \texttt{Quiver.SchreierGraph}) has the vertex set
    $V$ and an arrow labelled $s$ from $x$ to $\iota(s) \cdot x$ for each $x \in V$ and $s \in S$.
    Its \emph{simple graph} joins two distinct vertices when an arrow joins them in either
    direction; labels, orientation, multiple arrows and loops are forgotten. If $S$ is finite,
    every vertex has finitely many neighbours. If the action is transitive, $V$ is nonempty and
    $\iota(S)$ generates $M$, the simple graph is connected. -/)
  (proof := /-- The neighbours of $x$ are among the points $\iota(s) \cdot x$ and
    $\iota(s)^{-1} \cdot x$, $s \in S$. For connectedness, Mathlib's \texttt{reachable\_iff} says
    that $x$ and $y$ are joined by a path in the symmetrification of the quiver if and only if
    $g \cdot x = y$ for some $g$ in the subgroup generated by $\iota(S)$, which is $M$; and such a
    $g$ exists by transitivity. A path in the symmetrification gives a walk in the simple graph,
    and conversely: arrows between distinct vertices are edges, and loops are dropped. -/)]
  Quiver.SchreierGraph.toSimpleGraph Quiver.SchreierGraph.finite_neighborSet
  Quiver.SchreierGraph.reachable_toSimpleGraph_iff Quiver.SchreierGraph.connected_toSimpleGraph

attribute [blueprint "Quiver.SchreierGraph.mulCayleyIso" (latexEnv := "lemma")
  (title := /-- Cayley graphs are Schreier graphs -/)
  (statement := /-- Let $G$ be a group and $\iota \colon S \to G$. The identity of $G$ is an
    isomorphism from the Cayley graph of $\iota(S)$ (Mathlib's \texttt{SimpleGraph.mulCayley},
    with $g$ adjacent to $g s$) onto the simple graph of the Schreier graph of $\iota$ for the
    action of $G$ on itself by right multiplication, written as a left action of the opposite
    group. -/)
  (proof := /-- Right multiplication by $\iota(s)$ is the action of the opposite of $\iota(s)$,
    so both graphs join distinct $g$ and $h$ exactly when $h = g\,\iota(s)$ or $g = h\,\iota(s)$
    for some $s$. -/)]
  Quiver.SchreierGraph.mulCayleyIso

attribute [blueprint "Quiver.OrbitDiagram"
  (title := /-- Orbit diagram -/)
  (statement := /-- Let a group $M$ act on a set $V$, let $\iota \colon S \to M$ and $u \in V$. The
    \emph{orbit diagram} of $u$ is the Schreier graph of $\iota$ for the action of $M$ on the
    orbit of $u$: its vertices are the points $b$ of the orbit, with an arrow labelled $s$ from
    $b$ to $\iota(s) \cdot b$. Each arrow is a morphism $(b, \iota(s))$ of the action groupoid. -/)]
  Quiver.OrbitDiagram

attribute [blueprint "Quiver.orbitDiagramIso" (latexEnv := "theorem")
  (title := /-- Orbit diagrams are coset graphs -/)
  (statement := /-- The map $g \cdot u \mapsto g \operatorname{Stab}(u)$ is an isomorphism from the
    simple graph of the orbit diagram of $u$ onto the simple graph of the Schreier graph of
    $\iota$ acting on the cosets $M / \operatorname{Stab}(u)$. -/)
  (proof := /-- By the orbit--stabiliser theorem (Mathlib's
    \texttt{MulAction.orbitEquivQuotientStabilizer}) the map is a bijection from the orbit onto
    the cosets of the stabiliser. It is equivariant: it takes $h \cdot (g \cdot u)$ to
    $h g \operatorname{Stab}(u)$. An equivariant bijection takes the arrow labelled $s$ from $x$ to
    $\iota(s) \cdot x$ to the arrow labelled $s$ from its image to $\iota(s) \cdot$ its image,
    and its inverse does the same; so it is an isomorphism of the simple graphs of the Schreier
    graphs. -/)]
  Quiver.orbitDiagramIso Quiver.SchreierGraph.isoOfEquiv

attribute [blueprint "Quiver.ConjDiagram"
  (title := /-- Conjugacy diagram, cf.\ Naianzin--Arutyunov Def.~1.1 -/)
  (statement := /-- Let $G$ be a group, $\iota \colon S \to G$ and $u \in G$. The
    \emph{conjugacy diagram} of $u$ is the orbit diagram of $u$
    (Definition~\ref{Quiver.OrbitDiagram}) for the conjugation action of $G$ on itself: its
    vertices are the conjugacy class of $u$, with an arrow labelled $s$ from $x$ to
    $\iota(s)\, x\, \iota(s)^{-1}$. The stabiliser of $u$ is its centraliser $C_G(u)$
    (\texttt{ConjAct.stabilizer\_eq\_centralizer}), so by Theorem~\ref{Quiver.orbitDiagramIso}
    the conjugacy diagram is the Schreier graph of the cosets $G / C_G(u)$, by
    $g u g^{-1} \mapsto g\, C_G(u)$: Naianzin and Arutyunov's Proposition 1.4. They conjugate on
    the right, $x \mapsto s^{-1} x s$, with right cosets; with left conventions the arrows are
    reversed and the simple graph is the same. -/)]
  Quiver.ConjDiagram

attribute [blueprint "SimpleGraph.numEnds"
  (title := /-- Number of ends, cf.\ Dru\c{t}u--Kapovich Def.~9.3 -/)
  (statement := /-- The \emph{number of ends} of a simple graph is the supremum, over finite sets
    $K$ of vertices, of the number of infinite components of the complement of $K$, in
    $\N \cup \{\infty\}$. This is Dru\c{t}u and Kapovich's number of ends of a space, for graphs:
    finite sets of vertices replace compact sets, and infinite components unbounded ones. -/)]
  SimpleGraph.numEnds

attribute [blueprint "SimpleGraph.numEnds_eq_card_end"
  (title := /-- The number of ends counts the ends, cf.\ Dru\c{t}u--Kapovich Ex.~9.16,
    Geoghegan Prop.~13.4.8 -/)
  (statement := /-- For a preconnected locally finite graph, the number of ends is the number of
    Mathlib's ends, the compatible choices of an infinite component of the complement of each
    finite set. -/)
  (proof := /-- For a finite set $K$, the complement of $K$ has finitely many components
    (\texttt{SimpleGraph.componentCompl\_finite}), and an end chooses one of its infinite
    components. The infinite components of the complements form an inverse system of finite sets
    with surjective maps, as an infinite component of the complement of $K$ contains an infinite
    component of the complement of any larger finite set. By K\H{o}nig's lemma, in Mathlib's
    form for Mittag-Leffler inverse systems (the infinite components are the eventual ranges,
    \texttt{infinite\_iff\_in\_eventualRange}), each infinite component of the complement of $K$
    is chosen by some end, so there are at least as many ends as such components. Conversely,
    $n$ distinct ends choose distinct components for some finite set $K$, the union of finitely
    many sets that separate them in pairs; so the complement of $K$ has at least $n$ infinite
    components. -/)]
  SimpleGraph.numEnds_eq_card_end

attribute [blueprint "SimpleGraph.numEnds_eq_of_isQuasiIsometry"
  (title := /-- Invariance of the number of ends, cf.\ Dru\c{t}u--Kapovich Lem.~9.5 -/)
  (statement := /-- Preconnected locally finite graphs whose graph metrics are quasi-isometric have
    the same number of ends. In particular, isomorphic preconnected locally finite graphs have
    the same number of ends. -/)
  (proof := /-- Let $f \colon \Gamma \to \Lambda$ be a quasi-isometry with quasi-inverse $g$. On
    vertices, $f$ and $g$ move adjacent vertices at most $C$ apart, and $g \circ f$ and $f \circ g$
    are within $A$ of the identities. By symmetry it suffices to show that the number of ends of
    $\Lambda$ is at least that of $\Gamma$. Let $K$ be a finite set of vertices of $\Gamma$, $L$
    the vertices of $\Lambda$ within a radius $R$ of $f(K)$, and $K_1$ those of $\Gamma$ within $R$
    of $g(L)$, for $R$ large in terms of $C$ and $A$; both are finite, the graphs being locally
    finite. Then $f$ maps each component of the complement of $K_1$ into one component of the
    complement of $L$, and $g$ maps each component of the complement of $L$ into one component of
    the complement of $K$: a walk of length at most $C$ between the images of adjacent vertices
    stays far from the removed set. The composite sends a component of the complement of $K_1$
    to the component of the complement of $K$ containing it, as $g(f(x))$ is joined to $x$ by a
    walk of length at most $A$ that avoids $K$. Each infinite component of the complement of $K$
    contains an infinite component of the complement of $K_1$, whose image under $f$ is infinite,
    since the fibres of $f$ lie in balls of radius $A$ about the points of $g(\Lambda)$. This gives
    an injection from the infinite components of the complement of $K$ into those of the
    complement of $L$. This is the argument of Dru\c{t}u and Kapovich's Lemma 9.5 for graphs. -/)]
  SimpleGraph.numEnds_eq_of_isQuasiIsometry SimpleGraph.Iso.numEnds_eq

attribute [blueprint "Quiver.SchreierGraph.isQuasiIsometry_congr" (latexEnv := "lemma")
  (title := /-- Change of generators for Schreier graphs -/)
  (statement := /-- Let $M$ act on $V$, and let $\iota \colon S \to M$ and $\kappa \colon T \to M$
    be finite families, each of which lies in the subgroup generated by the other, with
    preconnected Schreier graphs. The identity of $V$ is a quasi-isometry from the graph metric of
    the Schreier graph of $\iota$ to that of $\kappa$. -/)
  (proof := /-- In a preconnected Schreier graph, each element of the subgroup generated by the
    labels moves every vertex by a bounded distance, by induction on the generated subgroup and
    the triangle inequality. Each $\iota(s)$ lies in the group generated by $\kappa$, and $S$ is
    finite, so the vertices of an edge for $\iota$ are at distance at most some $A$ for $\kappa$,
    and conversely with some $B$. By the chain principle
    (Lemma~\ref{SimpleGraph.Walk.dist_le_mul_length}) the identity is Lipschitz in both
    directions. -/)]
  Quiver.SchreierGraph.isQuasiIsometry_congr

attribute [blueprint "Quiver.SchreierGraph.numEnds_quotient_eq"
  (title := /-- Ends of a pair of groups, cf.\ Geoghegan \S13.5 -/)
  (statement := /-- Let $H$ be a subgroup of a group $G$, and $\iota \colon S \to G$ and
    $\kappa \colon T \to G$ finite generating families. The simple graphs of the Schreier graphs
    of $\iota$ and of $\kappa$ acting on $G / H$ have the same number of ends. -/)
  (proof := /-- Both graphs are connected and locally finite
    (Definition~\ref{Quiver.SchreierGraph.toSimpleGraph}), since $G$ acts transitively on
    $G / H$. Their graph metrics are quasi-isometric through the identity of $G / H$
    (Lemma~\ref{Quiver.SchreierGraph.isQuasiIsometry_congr}), so they have the same number of ends
    (Theorem~\ref{SimpleGraph.numEnds_eq_of_isQuasiIsometry}). Geoghegan defines the number of
    ends of the pair $(G, H)$ as that of the coset graph and obtains its independence from the
    generators through the cohomology of the end; this proof is combinatorial. -/)]
  Quiver.SchreierGraph.numEnds_quotient_eq

attribute [blueprint "SimpleGraph.almostConst"
  (title := /-- Almost constant functions -/)
  (statement := /-- Let $k$ be a field. A function $f \colon V \to k$ on the vertices of a graph
    is \emph{almost constant} if $f(x) \ne f(y)$ for only finitely many edges $\{x, y\}$. The
    almost constant functions form a subspace of $k^V$. The finitely supported functions, a
    subspace of it, are the range of Mathlib's \texttt{Finsupp.lcoeFun}. -/)]
  SimpleGraph.almostConst

attribute [blueprint "SimpleGraph.finrank_almostConst_quotient"
  (title := /-- Almost constant functions count the ends, cf.\ Geoghegan Prop.~13.4.11 -/)
  (statement := /-- Let $\Gamma$ be a connected locally finite graph with $n$ ends, $n \in \N$. The
    almost constant functions modulo the finitely supported functions form a space of dimension
    $n$ over $k$. -/)
  (proof := /-- As $n$ is finite, the supremum defining the number of ends is attained at a finite
    set $K_0$: its complement has $n$ infinite components $C_1, \dots, C_n$, and no finite set has
    more. The map sending $c \in k^n$ to the function equal to $c_i$ on $C_i$ and $0$ elsewhere
    lands in the almost constant functions, since it changes only across edges at $K_0$, of which
    there are finitely many. Followed by the quotient map, it is injective, as a finitely
    supported function cannot be a nonzero constant on an infinite $C_i$. It is onto: let $f$ be
    almost constant and $L \supseteq K_0$ the union of $K_0$ with the endpoints of the edges across
    which $f$ changes, so that $f$ is constant on each component of the complement of $L$. Each
    $C_i$ contains an infinite component of the complement of $L$, and exactly one, since no
    finite set has more than $n$ infinite components. So $f$ equals a constant $c_i$ on $C_i$
    outside $L$ and finitely many finite components, and $f$ differs from the image of $c$ by a
    finitely supported function. Hence the quotient is isomorphic to $k^n$. The quotient is
    Geoghegan's cohomology of the end in degree $0$, $H^0_e(\Gamma; k)$ (\S12.2), and the
    statement is his Proposition 13.4.11 for a field. -/)]
  SimpleGraph.finrank_almostConst_quotient

/-! ## Characters of group actions

Blueprint nodes of the chapter `group_action_characters.tex`, for
`Coarse/GroupTheory/GroupAction/{Character, Flux}.lean`,
`Coarse/RepresentationTheory/Homological/GroupCohomology/OfMulAction.lean` and
`Coarse/Combinatorics/Quiver/SchreierGraph/Character.lean`.
-/

attribute [blueprint "MulAction.characters"
  (title := /-- Characters of an action, Naianzin--Arutyunov Def.~2.4, Houghton \S2 -/)
  (statement := /-- The \emph{characters} of the action are the functions
    $\chi \colon G \to X \to k$ with
    \[ \chi(g_2 g_1, x) = \chi(g_1, x) + \chi(g_2, g_1 \cdot x)
       \qquad\text{for all } g_1, g_2 \in G,\ x \in X. \]
    They form a submodule of the functions $G \to X \to k$. A character is \emph{locally
    finite} if for each $g \in G$ the function $\chi(g, \cdot)$ has finite support. The locally
    finite characters form a submodule. -/)]
  MulAction.characters MulAction.locallyFiniteCharacters

attribute [blueprint "MulAction.coboundary"
  (title := /-- Coboundaries and potentials, cf.\ Naianzin--Arutyunov after Def.~2.6 -/)
  (statement := /-- The \emph{coboundary} of a function $f \colon X \to k$ is the function
    \[ (\delta f)(g, x) = f(g \cdot x) - f(x), \]
    and $\delta$ is a linear map from the functions on $X$ to the functions
    $G \to X \to k$. A function $f$ with $\delta f = \chi$ is a \emph{potential} of $\chi$.
    The \emph{finite coboundaries} are the coboundaries of the finitely supported functions, and
    the \emph{locally finite coboundaries} are the locally finite characters that are
    coboundaries. -/)]
  MulAction.coboundary MulAction.finiteCoboundaries MulAction.locallyFiniteCoboundaries

attribute [blueprint "MulAction.loopRestriction"
  (title := /-- Restriction to loops and admissible homomorphisms, Naianzin--Arutyunov Def.~2.9
    and Prop.~2.11 -/)
  (statement := /-- Let $u \in X$. The \emph{restriction to the loops at $u$} is the linear
    map from the characters to $\operatorname{Hom}(G_u, k)$ that takes $\chi$ to
    $h \mapsto \chi(h, u)$. It takes values in homomorphisms: for $h_1, h_2 \in G_u$ the identity
    of a character at $x = u$ reads $\chi(h_2 h_1, u) = \chi(h_1, u) + \chi(h_2, u)$. The
    \emph{admissible} homomorphisms at $u$ are the restrictions to the loops at $u$ of the locally
    finite characters. They form a submodule of $\operatorname{Hom}(G_u, k)$. -/)]
  MulAction.loopRestriction MulAction.admissible

attribute [blueprint "MulAction.mem_range_coboundary_iff" (latexEnv := "lemma")
  (title := /-- Characters with a potential, cf.\ Naianzin--Arutyunov after Def.~2.6 and
    Prop.~2.11 -/)
  (statement := /-- A character is a coboundary if and only if its restriction to the loops at
    every point is zero. If the action is transitive, then for every point $u$ the kernel of the
    restriction to the loops at $u$ is the set of characters that are coboundaries. -/)
  (proof := /-- If $\chi = \delta f$ and $h \in G_u$, then
    $\chi(h, u) = f(h \cdot u) - f(u) = 0$.

    Conversely, let the restrictions of $\chi$ to loops vanish at every point. Choose a point
    $u_i$ in each orbit and put $f(y \cdot u_i) = \chi(y, u_i)$ for $y \in G$. This is well
    defined: if $y \cdot u_i = y' \cdot u_i$, then $y' = y h$ with $h \in G_{u_i}$, and
    $\chi(y h, u_i) = \chi(h, u_i) + \chi(y, h \cdot u_i) = \chi(y, u_i)$. For $x = y \cdot u_i$,
    \[ (\delta f)(g, x) = \chi(g y, u_i) - \chi(y, u_i) = \chi(g, y \cdot u_i) = \chi(g, x). \]

    The restrictions to loops at two points of one orbit vanish together: for $h \in G_u$ and
    $y \in G$, the two ways of writing $y h = (y h y^{-1})\, y$ give
    $\chi(h, u) + \chi(y, u) = \chi(y, u) + \chi(y h y^{-1}, y \cdot u)$, so
    $\chi(y h y^{-1}, y \cdot u) = \chi(h, u)$, and $G_{y \cdot u} = y\, G_u\, y^{-1}$. For a
    transitive action this gives the second statement. -/)]
  MulAction.mem_range_coboundary_iff MulAction.ker_loopRestriction

attribute [blueprint "MulAction.quotientEquivAdmissible"
  (latexEnv := "theorem")
  (title := /-- The exact sequence, Houghton Thm.~1, Naianzin--Arutyunov Prop.~2.10 -/)
  (statement := /-- Let the action be transitive and let $u \in X$. The restriction to the
    loops at $u$ induces a linear equivalence from the locally finite characters modulo the
    locally finite coboundaries onto the admissible homomorphisms at $u$. So, with $L$ the locally
    finite characters, $P$ the locally finite coboundaries and $B$ the finite coboundaries, the
    sequence
    \[ 0 \to P/B \to L/B \to \{\text{admissible homomorphisms at } u\} \to 0 \]
    is exact. -/)
  (proof := /-- The image of $L$ under the restriction to the loops at $u$ is the space of
    admissible homomorphisms, by definition. Its kernel on $L$ is the set of locally finite
    characters that are coboundaries, by Lemma~\ref{MulAction.mem_range_coboundary_iff}, that is,
    $P$. The equivalence is the first isomorphism theorem. The sequence follows since
    $B \le P \le L$. -/)]
  MulAction.quotientEquivAdmissible MulAction.ker_loopRestriction_comp_inclusion

attribute [blueprint "MulAction.locallyFiniteCharactersEquivCocycles"
  (latexEnv := "theorem")
  (title := /-- Locally finite characters are cocycles, Houghton \S2, Naianzin--Arutyunov
    Rem.~2.15 -/)
  (statement := /-- The map that takes a locally finite character $\chi$ to the function
    \[ c_\chi(g) = \sum_{x \in X} \chi(g, x)\,(g \cdot x) \]
    from $G$ to $k[X]$ is linear and injective, and its image is the space of $1$-cocycles of
    $G$ in $k[X]$. So it is a linear equivalence from the locally finite characters onto the
    $1$-cocycles. It takes the finite coboundaries onto the $1$-coboundaries. -/)
  (proof := /-- The sum is finite because $\chi$ is locally finite, and $\chi(g, x)$ is the
    coefficient of $g \cdot x$ in $c_\chi(g)$. So $\chi \mapsto c_\chi$ is injective, and every
    function $c \colon G \to k[X]$ is $c_\chi$ for the function $\chi$ with $\chi(g, x)$ the
    coefficient of $g \cdot x$ in $c(g)$, which has finite support in $x$ for each $g$. Compare
    the coefficients of $g_2 g_1 \cdot x$ in $c(g_2 g_1) = g_2 \cdot c(g_1) + c(g_2)$: on the left
    it is $\chi(g_2 g_1, x)$; in $g_2 \cdot c(g_1)$ it is the coefficient of $g_1 \cdot x$ in
    $c(g_1)$, which is $\chi(g_1, x)$; in $c(g_2)$ it is $\chi(g_2, g_1 \cdot x)$. So $c_\chi$ is
    a cocycle if and only if $\chi$ is a character.

    For a finitely supported $f$ and $a = \sum_x f(x)\, x$,
    \[ c_{\delta f}(g) = \sum_x f(g \cdot x)\,(g \cdot x) - \sum_x f(x)\,(g \cdot x)
       = a - g \cdot a, \]
    so the finite coboundaries go onto the $1$-coboundaries. -/)]
  MulAction.locallyFiniteCharactersEquivCocycles MulAction.cochain MulAction.cochain_injective
  MulAction.range_cochain MulAction.map_finiteCoboundaries

attribute [blueprint "MulAction.heightFunctions"
  (title := /-- Height functions -/)
  (statement := /-- Let $u \in X$. A \emph{height function} at $u$ is a function
    $F \colon G \to k$ with $F(1) = 0$ for which there is a function $\kappa \colon G_u \to k$
    with
    \[ F(x h) = F(x) + \kappa(h) \qquad\text{for all } x \in G,\ h \in G_u. \]
    The height functions at $u$ form a submodule of the functions on $G$. The \emph{height
    function} of a character $\chi$ at $u$ is $F_\chi(x) = \chi(x, u)$. It is a height function,
    with $\kappa(h) = \chi(h, u)$: the identity of a character with $g_1 = g_2 = 1$ gives
    $\chi(1, u) = 0$, and with $g_1 = h \in G_u$, $g_2 = x$ it gives
    $F_\chi(x h) = \chi(h, u) + \chi(x, u)$. The map $\chi \mapsto F_\chi$ is linear. -/)]
  MulAction.heightFunctions MulAction.heightFunction

attribute [blueprint "MulAction.charactersEquivHeightFunctions"
  (latexEnv := "theorem")
  (title := /-- Characters of a transitive action as functions on the group -/)
  (statement := /-- Let the action be transitive and let $u \in X$. The map that takes a
    character $\chi$ to its height function $F_\chi(x) = \chi(x, u)$ is bijective, so it is a
    linear equivalence from the characters onto the height functions at $u$. The function $\kappa$
    of $F_\chi$ is the restriction of $\chi$ to the loops at $u$, and
    $\chi(g, x \cdot u) = F_\chi(g x) - F_\chi(x)$. A character $\chi$ is locally finite if and
    only if for each $g \in G$ the set of points $x \cdot u$ with $F_\chi(g x) \ne F_\chi(x)$ is
    finite, that is, $F_\chi(g x) \ne F_\chi(x)$ only for $x$ in finitely many cosets
    $x G_u$. -/)
  (proof := /-- The identity of a character with $g_1 = x$, $g_2 = g$ at the point $u$ gives
    $\chi(g, x \cdot u) = F_\chi(g x) - F_\chi(x)$, so $\chi$ is determined by $F_\chi$, every
    point being $x \cdot u$ for some $x \in G$.

    Conversely let $F$ be a height function with $\kappa$. Put
    $\chi(g, x \cdot u) = F(g x) - F(x)$. This does not depend on $x$: for $h \in G_u$,
    $F(g x h) - F(x h) = F(g x) + \kappa(h) - F(x) - \kappa(h)$. It is a character:
    $\chi(g_2 g_1, x \cdot u) = \bigl(F(g_1 x) - F(x)\bigr) + \bigl(F(g_2 g_1 x) - F(g_1 x)\bigr)$.
    And $F_\chi(x) = F(x) - F(1) = F(x)$.

    Every point is $x \cdot u$ for some $x \in G$, so by the first identity the support of
    $\chi(g, \cdot)$ is the set of points $x \cdot u$ with $F_\chi(g x) \ne F_\chi(x)$. -/)]
  MulAction.charactersEquivHeightFunctions MulAction.heightFunction_bijective
  MulAction.mem_locallyFiniteCharacters_iff_heightFunction

attribute [blueprint "MulAction.flux"
  (title := /-- Partial translations and the flux -/)
  (statement := /-- A set $U \subseteq G \times X$ is a \emph{partial translation} if its
    pairs have finitely many first components and the maps $(g, x) \mapsto x$ and
    $(g, x) \mapsto g \cdot x$ are injective on $U$. It is a \emph{translation} if moreover both
    maps take $U$ onto $X$. The \emph{flux} of a function $\chi$ on $G \times X$ with
    values in a commutative monoid through a set $U$ is
    \[ \Phi_\chi(U) = \sum_{(g, x) \in U} \chi(g, x), \]
    the sum being zero if infinitely many terms are nonzero. For a locally finite character and a
    partial translation finitely many terms are nonzero. -/)]
  MulAction.flux MulAction.IsPartialTranslation MulAction.IsTranslation

attribute [blueprint "MulAction.flux_coboundary_eq_zero" (latexEnv := "lemma")
  (title := /-- The flux of a finite coboundary through a partial translation with the same
    sources and targets -/)
  (statement := /-- Let $f$ be finitely supported, and let $U$ be a partial translation such that
    the set of the sources of its pairs is the set of their targets. Then
    $\Phi_{\delta f}(U) = 0$. This holds for a translation, and for the pairs $(g, x)$ with $x$
    in one orbit of the powers of $g$. -/)
  (proof := /-- Let $A$ be the set of sources, which is the set of targets. Each point $x \in A$
    is the source of exactly one pair $(g_x, x)$ of $U$, and $\sigma(x) = g_x \cdot x$ is a
    bijection of $A$. So $\Phi_{\delta f}(U) = \sum_{x \in A} \bigl(f(\sigma(x)) - f(x)\bigr)$,
    where the terms vanish outside the finite set $A \cap (S \cup \sigma^{-1}(S))$, $S$ the
    support of $f$. Both $\sum_{x \in A} f(\sigma(x))$ and $\sum_{x \in A} f(x)$ are finite
    sums, and they are equal because $\sigma$ is a bijection of $A$. -/)]
  MulAction.flux_coboundary_eq_zero

attribute [blueprint "MulAction.coboundary_mem_locallyFiniteCharacters_iff"
  (latexEnv := "lemma")
  (title := /-- Locally finite coboundaries and almost constant functions, cf.\
    Naianzin--Arutyunov after Def.~2.6 -/)
  (statement := /-- Let $k$ be a field and let $\iota$ be a finite family that generates $G$. For
    a function $f$ on $X$, the coboundary $\delta f$ is locally finite if and only if $f$ is
    almost constant on the Schreier graph of $\iota$
    (Definition~\ref{SimpleGraph.almostConst}). -/)
  (proof := /-- The function $f$ is almost constant if and only if for each $s$ the set of $x$
    with $f(\iota(s) \cdot x) \ne f(x)$ is finite: there are finitely many $s$, and each edge is
    given by some $s$ and one of its ends. That set is the support of
    $(\delta f)(\iota(s), \cdot)$. So if $\delta f$ is locally finite, $f$ is almost constant.
    Conversely, if $(\delta f)(\iota(s), \cdot)$ has finite support for each $s$, then
    $(\delta f)(g, \cdot)$ has finite support for every $g$ in the subgroup generated by $\iota$,
    which is $G$: the support of $\chi(g_2 g_1, \cdot)$ lies in the union of the support of
    $\chi(g_1, \cdot)$ and the preimage under $g_1$ of the support of $\chi(g_2, \cdot)$, and the
    support of $\chi(g^{-1}, \cdot)$ is the image under $g$ of the support of
    $\chi(g, \cdot)$. -/)]
  MulAction.coboundary_mem_locallyFiniteCharacters_iff

attribute [blueprint "MulAction.finrank_locallyFiniteCoboundaries_quotient"
  (latexEnv := "theorem")
  (title := /-- Dimension of the locally finite coboundaries modulo the finite ones,
    Naianzin--Arutyunov Thm.~2.7, Houghton Thm.~1 -/)
  (statement := /-- Let $k$ be a field, let $\iota$ be a finite family that generates $G$, let the
    action be transitive and $X$ infinite, and let the Schreier graph of $\iota$ have $n$
    ends, $n$ a natural number. Then the locally finite coboundaries modulo the finite
    coboundaries form a space of dimension $n - 1$. -/)
  (proof := /-- The graph is connected, because the action is transitive and $\iota$ generates
    $G$, and locally finite, because the family is finite. Let $A$ be the almost constant
    functions and $F$ the finitely supported functions; $F \le A$. By
    Lemma~\ref{MulAction.coboundary_mem_locallyFiniteCharacters_iff}, $\delta$ takes $A$ onto the
    locally finite coboundaries. Its kernel is the constants, since the action is transitive. A
    function $f \in A$ has $\delta f$ a finite coboundary if and only if $f$ is the sum of a
    finitely supported function and a constant. So $\delta$ induces a linear equivalence of
    $A / (F + k \cdot 1)$ with the locally finite coboundaries modulo the finite ones.

    The space $A / F$ has dimension $n$
    (Theorem~\ref{SimpleGraph.finrank_almostConst_quotient}). The constant function $1$ is not
    finitely supported, as $X$ is infinite, so its image spans a line in $A / F$, and
    $A / (F + k \cdot 1)$ is the quotient of $A / F$ by this line. Its dimension is $n - 1$. -/)]
  MulAction.finrank_locallyFiniteCoboundaries_quotient

/-! ## Derivations of group algebras

Blueprint nodes of the chapter `group_algebra_derivations.tex`, for
`Coarse/RingTheory/Derivation/Associative.lean` and
`Coarse/RepresentationTheory/GroupAlgebraDerivation.lean`.
-/

attribute [blueprint "AlgDerivation"
  (title := /-- Derivations, inner and outer derivations -/)
  (statement := /-- Let $R$ be a commutative ring and $A$ an $R$-algebra, not necessarily
    commutative. A \emph{derivation} of $A$ is an $R$-linear map $D \colon A \to A$ with
    \[ D(ab) = D(a)\,b + a\,D(b) \qquad\text{for all } a, b \in A. \]
    With pointwise sums and scalar multiples the derivations form an $R$-module. The \emph{inner
    derivation} of $c \in A$ is the map $a \mapsto ca - ac$, which is a derivation, and $c \mapsto
    (a \mapsto ca - ac)$ is linear. The inner derivations form a submodule of the derivations, and
    the \emph{outer derivations} of $A$ are the quotient of the derivations by the inner
    derivations. -/)]
  AlgDerivation AlgDerivation.ad AlgDerivation.innerDerivations
  AlgDerivation.OuterDerivations

attribute [blueprint "MonoidAlgebra.derivationsEquivLocallyFiniteCharacters"
  (latexEnv := "theorem")
  (title := /-- Derivations are locally finite characters, cf.\ Arutyunov--Mishchenko Thm.~3 -/)
  (statement := /-- For a derivation $D$ of $k[G]$ and $g, x \in G$ let $\chi_D(g, x)$ be the
    coefficient of $x$ in $g^{-1} D(g)$. Then $\chi_D$ is a locally finite character of the
    conjugation action, and $D \mapsto \chi_D$ is a linear equivalence from the derivations of
    $k[G]$ onto the locally finite characters. The inner derivation of $c = \sum_x f(x)\,x$ has the
    character $\delta f$, so the equivalence takes the inner derivations onto the finite
    coboundaries. -/)
  (proof := /-- The function $\chi_D(g, \cdot)$ has finite support, as $g^{-1} D(g)$ lies in $k[G]$.
    For $g_1, g_2 \in G$,
    \[ (g_2 g_1)^{-1} D(g_2 g_1) = g_1^{-1}\bigl(g_2^{-1} D(g_2)\bigr) g_1 + g_1^{-1} D(g_1). \]
    The coefficient of $x$ in the first term is the coefficient of $g_1 x g_1^{-1}$ in $g_2^{-1}
    D(g_2)$, which is $\chi_D(g_2, g_1 \cdot x)$, and in the second it is $\chi_D(g_1, x)$. So
    $\chi_D$ is a character. The map $D \mapsto \chi_D$ is linear, and it is injective because the
    elements of $G$ span $k[G]$ and $D(g) = g \sum_x \chi_D(g, x)\,x$.

    Conversely, let $\chi$ be a locally finite character and let $D$ be the linear map with $D(g) =
    g \sum_x \chi(g, x)\,x$ for $g \in G$. The identity of a character gives
    \[ D(g_2 g_1) = g_2 g_1 \sum_x \chi(g_1, x)\,x + g_2 g_1 \sum_x \chi(g_2, g_1 x g_1^{-1})\,x
       = g_2\,D(g_1) + D(g_2)\,g_1, \]
    where the second sum is rewritten with $y = g_1 x g_1^{-1}$. Both sides of the identity of a
    derivation are bilinear in $(a, b)$, so $D$ is a derivation, and $\chi_D = \chi$.

    For $c = \sum_x f(x)\,x$ and $D(a) = ca - ac$, the element $g^{-1} D(g) = g^{-1} c g - c$ has
    the coefficient $f(g x g^{-1}) - f(x) = (\delta f)(g, x)$ at $x$. -/)]
  MonoidAlgebra.derivationsEquivLocallyFiniteCharacters
  MonoidAlgebra.derivationCharacter MonoidAlgebra.derivationCharacter_injective
  MonoidAlgebra.range_derivationCharacter MonoidAlgebra.map_innerDerivations

attribute [blueprint "MonoidAlgebra.quasiInnerDerivations"
  (title := /-- Quasi-inner derivations, Naianzin--Arutyunov Def.~2.6 -/)
  (statement := /-- A derivation $D$ of $k[G]$ is \emph{quasi-inner} if its character $\chi_D$ has a
    potential, that is, if $\chi_D$ is a locally finite coboundary. The quasi-inner derivations form
    a submodule of the derivations that contains the inner derivations. -/)
  (proof := /-- The character of the inner derivation of $c = \sum_x f(x)\,x$ is the coboundary
    $\delta f$ (Theorem~\ref{MonoidAlgebra.derivationsEquivLocallyFiniteCharacters}). -/)]
  MonoidAlgebra.quasiInnerDerivations
  MonoidAlgebra.innerDerivations_le_quasiInnerDerivations

attribute [blueprint "MonoidAlgebra.outerDerivationsEquivH1"
  (latexEnv := "theorem")
  (title := /-- Outer derivations are first cohomology, Naianzin--Arutyunov Rem.~2.15 -/)
  (statement := /-- The map $D \mapsto \bigl(g \mapsto D(g)\,g^{-1}\bigr)$ is a linear equivalence
    from the derivations of $k[G]$ onto the $1$-cocycles of $G$ in the permutation module $k[G]$ of
    the conjugation action, and it takes the inner derivations onto the $1$-coboundaries. So it
    induces a linear equivalence from the outer derivations of $k[G]$ onto $H^1(G, k[G])$, the first
    cohomology of the conjugation representation. -/)
  (proof := /-- It is the composite of the equivalences of
    Theorem~\ref{MonoidAlgebra.derivationsEquivLocallyFiniteCharacters} and of
    Theorem~\ref{MulAction.locallyFiniteCharactersEquivCocycles} for the conjugation action: the
    cocycle of $\chi_D$ is
    \[ c_{\chi_D}(g) = \sum_x \chi_D(g, x)\,g x g^{-1} = g\bigl(g^{-1} D(g)\bigr) g^{-1}
       = D(g)\,g^{-1}. \]
    The first takes the inner derivations onto the finite coboundaries and the second takes these
    onto the $1$-coboundaries. -/)]
  MonoidAlgebra.outerDerivationsEquivH1

attribute [blueprint "MonoidAlgebra.classDerivations"
  (title := /-- Derivations of a conjugacy class, Naianzin--Arutyunov \S2 -/)
  (statement := /-- Let $u \in G$ and let $[u]$ be its conjugacy class. The derivations of the class
    are the derivations $D$ of $k[G]$ whose character vanishes outside $[u]$: $\chi_D(g, x) = 0$ for
    all $g \in G$ and $x \notin [u]$. Equivalently, $g^{-1} D(g)$ lies in the span of $[u]$ for
    every $g$. The inner derivations of the class are the inner derivations of the elements of the
    span of $[u]$. The quasi-inner derivations of the class are the derivations of the class that
    are quasi-inner. These are three submodules of the derivations, with
    \[ \operatorname{Inn}_{[u]} \subseteq \operatorname{QInn}_{[u]} \subseteq
       \operatorname{Der}_{[u]}. \] -/)
  (proof := /-- The inner derivation of $c = \sum_{x \in [u]} f(x)\,x$ has the character $\delta f$
    (Theorem~\ref{MonoidAlgebra.derivationsEquivLocallyFiniteCharacters}), which vanishes outside
    $[u]$ and has a potential. -/)]
  MonoidAlgebra.classDerivations MonoidAlgebra.classInnerDerivations
  MonoidAlgebra.classQuasiInnerDerivations
  MonoidAlgebra.classInnerDerivations_le_classQuasiInnerDerivations

attribute [blueprint "MonoidAlgebra.classDerivationsEquivLocallyFiniteCharacters"
  (latexEnv := "theorem")
  (title := /-- The derivations of a class as characters of the class -/)
  (statement := /-- Let $u \in G$, and let $G$ act on $[u]$ by conjugation. The map that takes a
    derivation $D$ of the class to the restriction of $\chi_D$ to $G \times [u]$ is a linear
    equivalence from the derivations of the class onto the locally finite characters of the action
    on $[u]$. It takes the inner derivations of the class onto the finite coboundaries, and the
    quasi-inner derivations of the class onto the locally finite coboundaries. In particular
    $\operatorname{Der}_{[u]} / \operatorname{Inn}_{[u]}$ is linearly equivalent to $H^1(G,
    k[[u]])$, the first cohomology of the permutation module of the class. -/)
  (proof := /-- The class $[u]$ is invariant under conjugation. So if $\chi$ is a character of the
    conjugation action on $G$, then its restriction to $G \times [u]$ is a character of the action
    on $[u]$: in the identity $\chi(g_2 g_1, x) = \chi(g_1, x) + \chi(g_2, g_1 \cdot x)$ with $x \in
    [u]$ all points lie in $[u]$. Conversely, the extension by zero of a character of the action on
    $[u]$ is a character on $G$: for $x \notin [u]$ the point $g_1 \cdot x$ is not in $[u]$ either,
    and all three terms vanish. Both maps keep local finiteness, and they are inverse to each other
    on the characters that vanish outside $G \times [u]$. Composing with
    Theorem~\ref{MonoidAlgebra.derivationsEquivLocallyFiniteCharacters} gives the linear
    equivalence.

    For $c = \sum_{x \in [u]} f(x)\,x$ with $f$ finitely supported on $[u]$, the inner derivation of
    $c$ has the character $\delta \tilde f$, where $\tilde f$ is the extension of $f$ by zero, and
    its restriction is $\delta f$. Every finite coboundary of the action on $[u]$ arises so. If
    $\chi_D = \delta F$ for a function $F$ on $G$, then the restriction of $\chi_D$ is the
    coboundary of the restriction of $F$. Conversely, if the restriction is $\delta f$ for a
    function $f$ on $[u]$, then $\chi_D = \delta \tilde f$: at $x \notin [u]$ both sides vanish.

    The last statement follows from Theorem~\ref{MulAction.locallyFiniteCharactersEquivCocycles} for
    the action on $[u]$. -/)]
  MonoidAlgebra.classDerivationsEquivLocallyFiniteCharacters
  MonoidAlgebra.classCharacter MonoidAlgebra.classCharacter_injective
  MonoidAlgebra.range_classCharacter MonoidAlgebra.map_classInnerDerivations
  MonoidAlgebra.map_classQuasiInnerDerivations MonoidAlgebra.classDerivationsQuotientEquivH1

attribute [blueprint "MonoidAlgebra.classDerivationsQuotientEquivAdmissible"
  (latexEnv := "theorem")
  (title := /-- Outer derivations of a class and admissible homomorphisms, Naianzin--Arutyunov
    Prop.~2.10 -/)
  (statement := /-- Let $u \in G$. The map that takes a derivation $D$ of the class of $u$ to the
    homomorphism $z \mapsto \chi_D(z, u)$ on $C_G(u)$ induces a linear equivalence from
    $\operatorname{Der}_{[u]} / \operatorname{QInn}_{[u]}$ onto the admissible homomorphisms at $u$
    of the action of $G$ on $[u]$. So the sequence
    \[ 0 \to \operatorname{QInn}_{[u]} / \operatorname{Inn}_{[u]}
       \to \operatorname{Der}_{[u]} / \operatorname{Inn}_{[u]}
       \to \{\text{admissible homomorphisms at } u\} \to 0 \]
    is exact. -/)
  (proof := /-- By Theorem~\ref{MonoidAlgebra.classDerivationsEquivLocallyFiniteCharacters}, the
    quotient $\operatorname{Der}_{[u]} / \operatorname{QInn}_{[u]}$ is the space of locally finite
    characters of the action on $[u]$ modulo the locally finite coboundaries, and the map of the
    statement is the restriction to the loops at $u$, whose stabiliser is $C_G(u)$. The action on
    $[u]$ is transitive, so Theorem~\ref{MulAction.quotientEquivAdmissible} gives the equivalence.
    The sequence is exact because $\operatorname{Inn}_{[u]} \subseteq \operatorname{QInn}_{[u]}
    \subseteq \operatorname{Der}_{[u]}$. -/)]
  MonoidAlgebra.classDerivationsQuotientEquivAdmissible

attribute [blueprint "MonoidAlgebra.finrank_classQuasiInnerDerivations_quotient"
  (latexEnv := "theorem")
  (title := /-- Quasi-inner derivations of a class and ends, Naianzin--Arutyunov Thm.~2.7 -/)
  (statement := /-- Let $\iota$ be a finite family that generates $G$, and let $u \in G$ have an
    infinite conjugacy class whose conjugacy diagram for $\iota$ has $n$ ends, $n$ a natural number.
    Then $\operatorname{QInn}_{[u]} / \operatorname{Inn}_{[u]}$ has dimension $n - 1$. -/)
  (proof := /-- By Theorem~\ref{MonoidAlgebra.classDerivationsEquivLocallyFiniteCharacters}, the
    quotient is linearly equivalent to the locally finite coboundaries of the action on $[u]$ modulo
    the finite coboundaries. The action is transitive, $[u]$ is infinite, $\iota$ generates the
    group that acts, and the Schreier graph of $\iota$ for the action on $[u]$ is the conjugacy
    diagram of $u$. So Theorem~\ref{MulAction.finrank_locallyFiniteCoboundaries_quotient} gives the
    dimension $n - 1$. -/)]
  MonoidAlgebra.finrank_classQuasiInnerDerivations_quotient

attribute [blueprint "MonoidAlgebra.outerDerivationsEquivDirectSum"
  (latexEnv := "theorem")
  (title := /-- Splitting over conjugacy classes, cf.\ Naianzin--Arutyunov before Cor.~2.16 -/)
  (statement := /-- Let $G$ be finitely generated. The outer derivations of $k[G]$ are linearly
    equivalent to the direct sum, over the conjugacy classes, of the spaces
    $\operatorname{Der}_{[u]} / \operatorname{Inn}_{[u]}$, through the maps induced by the
    inclusions of the derivations of the classes. -/)
  (proof := /-- Let $S$ be a finite generating set. For a locally finite character $\chi$, the
    support of $\chi(g_2 g_1, \cdot)$ lies in the union of the support of $\chi(g_1, \cdot)$ and the
    preimage under $g_1$ of the support of $\chi(g_2, \cdot)$, and the support of $\chi(g^{-1},
    \cdot)$ is the image under $g$ of the support of $\chi(g, \cdot)$. Classes are invariant, so the
    classes that meet the support of some $\chi(g, \cdot)$ are among the finitely many classes that
    meet the supports of the $\chi(s, \cdot)$, $s \in S$. Hence the character of a derivation
    vanishes outside finitely many classes. Its restrictions to these classes are characters, and
    their extensions by zero are the characters of derivations of the classes, by the proof of
    Theorem~\ref{MonoidAlgebra.classDerivationsEquivLocallyFiniteCharacters}. So every derivation is
    a finite sum of derivations of classes, in one way, and the derivations are the direct sum of
    the derivations of the classes. An element $c$ of $k[G]$ is the finite sum of its parts in the
    spans of the classes, so the inner derivations are the direct sum of the inner derivations of
    the classes. Taking quotients gives the equivalence. -/)]
  MonoidAlgebra.outerDerivationsEquivDirectSum
  MonoidAlgebra.directSumToOuterDerivations MonoidAlgebra.directSumToOuterDerivations_bijective

/-! ## Houghton groups and permutational wreath products

Blueprint nodes of the chapter `houghton.tex`, for
`Coarse/GroupTheory/{Houghton, PermWreathProduct}.lean`.
-/

attribute [blueprint "HoughtonGroup"
  (title := /-- Houghton group, cf.\ Dru\c{t}u--Kapovich Ex.~18.57 -/)
  (statement := /-- The \emph{Houghton group} $H_n$ on $n$ rays is the group of permutations
    $\sigma$ of $X_n = \{0, \dots, n - 1\} \times \N$ for which there are integers $t_0, \dots,
    t_{n-1}$ with $\sigma(i, m) = (i, m + t_i)$ for all but finitely many $(i, m)$. The $t_i$ are
    unique, since each ray is infinite. -/)
  (proof := /-- If $\sigma$ and $\tau$ translate the rays by $t$ and $s$ outside finite sets, then
    $\sigma \tau$ translates them by $t + s$ outside a finite set, since $\tau$ is injective and so
    takes only finitely many points into the exceptional set of $\sigma$; and $\sigma^{-1}$
    translates them by $-t$. Two vectors of translations agree on the infinitely many points of a
    ray outside both exceptional sets. -/)]
  HoughtonGroup

attribute [blueprint "HoughtonGroup.mem_iff_raysEquiv" (latexEnv := "proposition")
  (title := /-- Rays numbered from $1$, cf.\ Naianzin--Arutyunov Def.~1.5 -/)
  (statement := /-- Let $X'_n = \{1, \dots, n\} \times \{1, 2, \dots\}$. Naianzin and Arutyunov
    define the Houghton group $\mathcal{G}_n$ as the group of all bijections $\sigma$ of $X'_n$ for
    which there are a finite set $K \subseteq X'_n$ and integers $t_1(\sigma), \dots,
    t_n(\sigma)$ with $\sigma(i, m) = (i, m + t_i(\sigma))$ for all $(i, m) \notin K$. The bijection
    $(i, m) \mapsto (i + 1, m + 1)$ from $X_n$ onto $X'_n$ conjugates $H_n$ onto
    $\mathcal{G}_n$. -/)
  (proof := /-- The bijection maps each ray onto a ray and adds $1$ to the position on it, so a
    permutation translates the ray $i$ by $t$ outside a finite set if and only if its conjugate
    translates the ray $i + 1$ by $t$ outside the image of that set. -/)
  (proofUses := ["HoughtonGroup"])]
  HoughtonGroup.mem_iff_raysEquiv HoughtonGroup.raysEquiv

attribute [blueprint "HoughtonGroup.rayShift"
  (title := /-- Houghton's generators, cf.\ Houghton \S3 -/)
  (statement := /-- For rays $j \ne k$, let $g_{jk}$ be the permutation of $X_n$ that moves the
    points of the ray $j$ one step towards the origin, the origin $(j, 0)$ to $(k, 0)$, and the
    points of the ray $k$ one step away from the origin, fixing the other rays. It lies in $H_n$:
    outside $(j, 0)$ it translates the ray $j$ by $-1$, the ray $k$ by $1$ and the other rays by
    $0$. -/)
  (proofUses := ["HoughtonGroup"])]
  HoughtonGroup.rayShift HoughtonGroup.rayShift_mem

attribute [blueprint "HoughtonGroup.shift"
  (title := /-- The shifts, cf.\ Dru\c{t}u--Kapovich Ex.~18.57 -/)
  (statement := /-- The map $\sigma \mapsto (t_0, \dots, t_{n-1})$ is a homomorphism
    $H_n \to \Z^n$, the \emph{shifts}. Its kernel is the group of finitary permutations of $X_n$,
    those that fix all but finitely many points, and its image is the lattice of vectors with sum
    $0$. So $1 \to \mathrm{FSym}(X_n) \to H_n \to \Z^{n-1} \to 1$ is exact. -/)
  (proof := /-- The shifts are additive by Definition~\ref{HoughtonGroup}. A permutation with
    shifts $0$ fixes all but finitely many points, and a finitary permutation has shifts $0$ by
    uniqueness. For the image, let $N$ be larger than every point of the exceptional set of
    $\sigma$ and every $|t_i|$, and $F$ the $nN$ points $(i, m)$ with $m < N$. Then $\sigma$ maps
    the complement of $F$ onto the points $(i, m)$ with $m \ge N + t_i$, so $\sigma(F)$, which has
    $nN$ points, consists of the $\sum_i (N + t_i)$ points with $m < N + t_i$, and
    $\sum_i t_i = 0$. Conversely, the permutation $g_{jk}$ of
    Definition~\ref{HoughtonGroup.rayShift} has shifts $e_k - e_j$, and these vectors generate the
    lattice of vectors with sum $0$. -/)
  (proofUses := ["HoughtonGroup", "HoughtonGroup.rayShift"])]
  HoughtonGroup.shift HoughtonGroup.mem_ker_shift_iff HoughtonGroup.mem_range_shift_iff
  HoughtonGroup.sum_shift

attribute [blueprint "HoughtonGroup.closure_rayShift" (latexEnv := "theorem")
  (title := /-- Houghton's generators generate, cf.\ Houghton \S3 -/)
  (statement := /-- If $n \ge 3$, then for each ray $j$ the permutations $g_{jk}$, $k \ne j$, of
    Definition~\ref{HoughtonGroup.rayShift} generate $H_n$. This is Houghton's definition of the
    group, for $j$ the first ray. -/)
  (proof := /-- Let $C$ be the subgroup they generate. For distinct $k, l \ne j$, the commutator
    $g_{jk} g_{jl} g_{jk}^{-1} g_{jl}^{-1}$ is the transposition of $(k, 0)$ and $(l, 0)$, by a
    direct computation on the rays $j$, $k$ and $l$. Its conjugates by the powers of $g_{jk}$, which
    fix the ray $l$, are the transpositions of $(l, 0)$ with every point of the rays $j$ and $k$,
    and likewise with the roles of the rays exchanged. So the transpositions in $C$ form a connected
    graph on $X_n$, and generate the finitary permutations (Mathlib's
    \texttt{mem\_closure\_isSwap}). Thus $C$ contains the kernel of the shifts, and its image under
    the shifts contains the vectors $e_k - e_j$, which generate the image
    (Definition~\ref{HoughtonGroup.shift}). Hence $C = H_n$. -/)
  (proofUses := ["HoughtonGroup.shift", "HoughtonGroup.rayShift"])]
  HoughtonGroup.closure_rayShift

attribute [blueprint "HoughtonGroup.fg" (latexEnv := "corollary")
  (title := /-- Finite generation, cf.\ Dru\c{t}u--Kapovich Ex.~18.57 -/)
  (statement := /-- If $n \ge 2$, then $H_n$ is finitely generated. -/)
  (proof := /-- For rays $j \ne k$, the permutations $g_{jr}$, $r \ne j$, and the transposition
    of $(j, 0)$ and $(k, 0)$ generate $H_n$, by the argument of
    Theorem~\ref{HoughtonGroup.closure_rayShift} with this transposition in place of the
    commutator. Conjugating it by the powers of $g_{jk}$ and of its inverse gives the
    transpositions of neighbouring points on the rays $j$ and $k$, and by the powers of $g_{jr}$
    the transpositions of $(k, 0)$ with the points of the ray $r$. -/)
  (proofUses := ["HoughtonGroup.closure_rayShift"])]
  HoughtonGroup.fg HoughtonGroup.gens HoughtonGroup.closure_range_gens

attribute [blueprint "HoughtonGroup.numEnds_toSimpleGraph" (latexEnv := "theorem")
  (title := /-- The rays have $n$ ends -/)
  (statement := /-- Let $n \ge 2$. For every finite generating family of $H_n$, the simple graph of
    the Schreier graph of $H_n$ acting on $X_n$ has $n$ ends. -/)
  (proof := /-- For the generators of Corollary~\ref{HoughtonGroup.fg}, the simple graph is the
    union of the $n$ rays, each a path, joined at $(j, 0)$: every edge between two rays has
    $(j, 0)$ as an endpoint. Removing a finite set inside $\{(i, m) : m < N\}$ leaves the tail of
    each ray beyond $N$ in one component, and each infinite component contains such a tail, so
    there are at most $n$ infinite components. Removing $(j, 0)$ leaves exactly $n$, one per
    ray. So the graph has $n$ ends. The action is
    transitive, since $H_n$ contains the finitary permutations, so the Schreier graphs of any two
    finite generating families are connected and have quasi-isometric graph metrics
    (Lemma~\ref{Quiver.SchreierGraph.isQuasiIsometry_congr}), hence the same number of ends
    (Theorem~\ref{SimpleGraph.numEnds_eq_of_isQuasiIsometry}). -/)
  (proofUses := ["HoughtonGroup.fg", "Quiver.SchreierGraph.isQuasiIsometry_congr",
    "SimpleGraph.numEnds_eq_of_isQuasiIsometry"])]
  HoughtonGroup.numEnds_toSimpleGraph HoughtonGroup.numEnds_gens

attribute [blueprint "PermWreathProduct"
  (title := /-- Permutational wreath product, cf.\ Dru\c{t}u--Kapovich Def.~5.32 -/)
  (statement := /-- Let $A$ be an abelian group and $Q$ a group acting on a set $X$. The
    \emph{restricted permutational wreath product} $A \wr_X Q$ is the semidirect product
    $A^{(X)} \rtimes Q$ of the finitely supported functions $f \colon X \to A$ by $Q$, acting by
    $(q f)(x) = f(q^{-1} x)$. Dru\c{t}u and Kapovich define it for $Q$ acting on itself. -/)]
  PermWreathProduct PermWreathProduct.action

attribute [blueprint "PermWreathProduct.closure_eq_top" (latexEnv := "proposition")
  (title := /-- Generators of a permutational wreath product -/)
  (statement := /-- If $Q$ acts transitively on $X$, $T$ generates $Q$, $B$ generates $A$ and
    $x_0 \in X$, then $A \wr_X Q$ is generated by $T$ and the functions $a \delta_{x_0}$,
    $a \in B$, supported at $x_0$. -/)
  (proof := /-- The subgroup they generate contains $Q$ and the functions $a \delta_{x_0}$ for all
    $a \in A$. Conjugating $a \delta_{x_0}$ by $q \in Q$ gives $a \delta_{q x_0}$, so by
    transitivity it contains every $a \delta_x$. These generate the finitely supported functions,
    and with $Q$ they generate the semidirect product. -/)
  (proofUses := ["PermWreathProduct"])]
  PermWreathProduct.closure_eq_top

/-! ## Coarse spaces

Blueprint nodes of the chapter `coarse_spaces.tex`, for
`Coarse/Topology/CoarseSpace/{Defs, Basic, CoarseEquiv/Defs, Connected, Metric/Basic,
Metric/QuasiIsometry, Metric/SvarcMilnor, Algebra/UniformlyControlledSMul}.lean` and
`Coarse/Geometry/Group/SvarcMilnorCoarse.lean`.
-/

attribute [blueprint "CoarseSpace"
  (title := /-- Coarse space, Roe Def.~2.3 -/)
  (statement := /-- A \emph{coarse structure} on $X$ is a family of \emph{controlled} subsets of
    $X \times X$ that contains the diagonal and is closed under subsets, finite unions,
    inverses and composition. It is encoded by the filter of complements of controlled
    sets. -/)]
  CoarseSpace

attribute [blueprint "IsCoarselyClose"
  (title := /-- Coarsely close maps, Roe Def.~2.14 -/)
  (statement := /-- Maps $f, g \colon W \to X$ are \emph{coarsely close} if
    $\{(f w, g w)\}$ is controlled. -/)]
  IsCoarselyClose

attribute [blueprint "IsCoarseMap"
  (title := /-- Coarse map, Roe Def.~2.21 -/)
  (statement := /-- A map is \emph{coarse} if it maps controlled sets to controlled sets and
    preimages of coarsely bounded sets are coarsely bounded. -/)]
  IsCoarseMap

attribute [blueprint "CoarseEquiv"
  (title := /-- Coarse equivalence, cf.\ Roe Def.~2.21 -/)
  (statement := /-- A \emph{coarse equivalence} is a pair of controlled maps in opposite
    directions whose composites are coarsely close to the identities. -/)]
  CoarseEquiv

attribute [blueprint "PseudoEMetricSpace.toCoarseSpace"
  (title := /-- Metric coarse structure, Roe Ex.~2.5 -/)
  (statement := /-- In a pseudo-(e)metric space, a set of pairs is controlled if the distance
    is bounded on it. -/)]
  PseudoEMetricSpace.toCoarseSpace

attribute [blueprint "Metric.isControlled_iff" (latexEnv := "lemma")
  (title := /-- Controlled sets of a pseudometric space -/)
  (statement := /-- In a pseudometric space, a set of pairs is controlled for the metric coarse
    structure if and only if the distance is bounded on it. -/)]
  Metric.isControlled_iff

attribute [blueprint "Metric.IsQuasiIsometricEmbedding.isCoarseMap" (latexEnv := "lemma")
  (title := /-- Coarse Lipschitz maps are controlled, quasi-isometric embeddings are coarse -/)
  (statement := /-- A coarse Lipschitz map of pseudometric spaces is a controlled map for the
    metric coarse structures: it maps controlled sets to controlled sets. A quasi-isometric
    embedding is a coarse map. -/)
  (proof := /-- If the distance is at most $r$ on a set of pairs, then it is at most $L r + C$ on
    its image under an $(L, C)$-coarse Lipschitz map (Lemma~\ref{Metric.isControlled_iff}). So a
    quasi-isometric embedding is controlled, by its upper bound. It is coarsely proper by its
    lower bound: coarsely bounded sets are the bounded sets, and if $d(f x, f y) \le r$ on a set,
    then $d(x, y) \le L r + C$ on its preimage under an $(L, C)$-coarse antilipschitz map. -/)]
  Metric.IsQuasiIsometricEmbedding.isCoarseMap Metric.CoarseLipschitzWith.isControlledMap

attribute [blueprint "Metric.IsQuasiIsometry.exists_coarseEquiv"
  (title := /-- Quasi-isometries are coarse equivalences -/)
  (statement := /-- A quasi-isometry of pseudometric spaces is the map of a coarse equivalence of
    their metric coarse structures. -/)
  (proof := /-- A quasi-isometry $f$ and a quasi-inverse $g$ are controlled
    (Lemma~\ref{Metric.IsQuasiIsometricEmbedding.isCoarseMap}). Their composites have finite
    distance from the identities, which says that they are coarsely close to them: two maps
    into a pseudometric space are coarsely close if and only if they have finite distance, both
    meaning that the distance is bounded on the set of pairs $(f w, g w)$
    (Lemma~\ref{Metric.isControlled_iff}). -/)]
  Metric.IsQuasiIsometry.exists_coarseEquiv

attribute [blueprint "CoarseSpace.IsConnectedSpace"
  (title := /-- Connected coarse structure, Roe Def.~2.11 -/)
  (statement := /-- A coarse structure on $X$ is \emph{connected} if every point of $X \times X$
    lies in a controlled set. Equivalently, the complement of every finite subset of $X \times X$
    is cocontrolled. -/)]
  CoarseSpace.IsConnectedSpace

attribute [blueprint "CoarseSpace.IsCoarselyBounded.union_of_isConnectedSpace"
  (latexEnv := "lemma")
  (title := /-- Bounded sets, Roe Prop.~2.19 -/)
  (statement := /-- Let $X$ be a coarse space. If $B \subseteq X$ is bounded and $E$ is controlled,
    then the image $E[B] = \{y : (b, y) \in E \text{ for some } b \in B\}$ of $B$ under $E$ is
    bounded. If $X$ is connected, the union of two bounded sets is bounded. -/)
  (proof := /-- The set $E[B] \times E[B]$ lies in $E^{-1} \circ (B \times B) \circ E$, which is
    controlled. For the union, let $s$ and $t$ be bounded. If one of them is empty, there is
    nothing to prove. Otherwise take $a \in s$ and $b \in t$. In a connected coarse space every
    finite subset of $X \times X$ is controlled, so the set $\{a, b\}$ is bounded. Two bounded
    sets with a common point have a bounded union, so $s \cup \{a, b\}$, $t \cup \{a, b\}$ and
    then their union, which contains $s \cup t$, are bounded. -/)]
  CoarseSpace.IsCoarselyBounded.union_of_isConnectedSpace
  CoarseSpace.IsControlled.isCoarselyBounded_image

attribute [blueprint "UniformlyControlledSMul"
  (title := /-- Uniformly controlled action -/)
  (statement := /-- An action of a group $H$ on a coarse space $X$ is \emph{uniformly controlled}
    if for every controlled set $E$ the union $\bigcup_{h \in H} (h \times h)(E)$ of its
    translates is controlled. -/)]
  UniformlyControlledSMul

attribute [blueprint "mulOrbitMetricCoarseEquiv"
  (title := /-- Coarse \v{S}varc--Milnor lemma -/)
  (statement := /-- A group with a proper left-invariant metric, acting isometrically, properly
    discontinuously and cocompactly on a proper metric space, is coarsely equivalent to it via
    an orbit map. -/)]
  mulOrbitMetricCoarseEquiv

attribute [blueprint "Group.Generators.exists_coarseEquiv_smul_const" (latexEnv := "corollary")
  (title := /-- \v{S}varc--Milnor lemma, coarse form -/)
  (statement := /-- For a group acting isometrically, metrically properly and coboundedly on a
    coarsely geodesic pseudometric space, the orbit map $g \mapsto g \cdot x_0$ from the word
    metric of a finite generating family is the map of a coarse equivalence for the metric coarse
    structures. -/)
  (proof := /-- The orbit map is a quasi-isometry
    (Theorem~\ref{Group.Generators.isQuasiIsometry_smul_const}), hence the map of a coarse
    equivalence (Lemma~\ref{Metric.IsQuasiIsometry.exists_coarseEquiv}). -/)]
  Group.Generators.exists_coarseEquiv_smul_const

/-! ## Uniformly discrete spaces and bounded geometry

Blueprint nodes of the chapter `bounded_geometry.tex`, for
`Coarse/Topology/MetricSpace/BoundedGeometry.lean` and
`Coarse/Geometry/Group/WordMetricBounds.lean`. The nodes on coarse spaces are not formalized
yet.
-/

attribute [blueprint "DiscreteUniformity"
  (title := /-- Uniformly discrete space, Nowak--Yu Def.~1.2.6, Cornulier--de la Harpe
    Def.~3.C.1 -/)
  (statement := /-- A pseudometric space $X$ is \emph{uniformly discrete} if there is
    $\varepsilon > 0$ with $d(x, y) \ge \varepsilon$ for all $x \ne y$. In Lean this is Mathlib's
    class \texttt{DiscreteUniformity X}, which says that the diagonal is an entourage of the
    uniformity; for a pseudometric space the two agree, since the sets
    $\{(x, y) \mid d(x, y) < \varepsilon\}$, $\varepsilon > 0$, form a basis of the
    uniformity. -/)]
  DiscreteUniformity Metric.discreteUniformity_iff

attribute [blueprint "Metric.HasBoundedGeometry"
  (title := /-- Bounded geometry, cf.\ Nowak--Yu Def.~1.2.6, Cornulier--de la Harpe
    Def.~3.D.1 -/)
  (statement := /-- A pseudometric space $X$ has \emph{bounded geometry} if for every $r$ there is
    $K \in \N$ such that every closed ball of radius $r$ in $X$ has at most $K$ points. -/)]
  Metric.HasBoundedGeometry

attribute [blueprint "Group.Generators.WithWordMetric.hasBoundedGeometry" (latexEnv := "lemma")
  (title := /-- Word metrics, Nowak--Yu after Def.~1.2.6 -/)
  (statement := /-- A group with the word metric of a generating family is uniformly discrete. If
    the family is finite, the word metric has bounded geometry. -/)
  (proof := /-- Distances are word lengths, which are natural numbers, and only the identity has
    length $0$; so distinct elements are at distance at least $1$. Left multiplication by $g$ is an
    isometry taking the closed ball of radius $r$ about $1$ onto the one about $g$, so all closed
    balls of radius $r$ have as many points as $\{g \mid |g|_P \le \lfloor r \rfloor\}$, which is
    finite for a finite family (Lemma~\ref{Group.Generators.finite_setOf_wordLength_le}). -/)]
  Group.Generators.WithWordMetric.discreteUniformity
  Group.Generators.WithWordMetric.hasBoundedGeometry

attribute [blueprint "Metric.CoarseLipschitzWith.exists_lipschitzWith" (latexEnv := "lemma")
  (title := /-- Coarse bounds on uniformly discrete spaces, cf.\ Nowak--Yu after Def.~1.3.3,
    L\"oh Prop.~5.2.9 -/)
  (statement := /-- Let $f \colon X \to Y$ be a map of pseudometric spaces.
    \begin{enumerate}
      \item If $X$ is uniformly discrete and $f$ is coarse Lipschitz, then $f$ is Lipschitz.
      \item If $Y$ is uniformly discrete and $f$ is injective and coarse antilipschitz, then $f$
            is antilipschitz.
    \end{enumerate}
    In particular an injective quasi-isometric embedding between uniformly discrete spaces is a
    bilipschitz embedding. -/)
  (proof := /-- Let $\varepsilon > 0$ bound the distances between distinct points from below
    (Definition~\ref{DiscreteUniformity}). (1) If $d(f x, f y) \le L\,d(x, y) + C$, then for
    $x \ne y$, $C \le (C/\varepsilon)\,d(x, y)$, so $d(f x, f y) \le (L + C/\varepsilon)\,d(x, y)$;
    for $x = y$ both sides are $0$. (2) If $d(x, y) \le K\,d(f x, f y) + C$, then for $x \ne y$,
    $f x \ne f y$, so $C \le (C/\varepsilon)\,d(f x, f y)$, and
    $d(x, y) \le (K + C/\varepsilon)\,d(f x, f y)$. -/)]
  Metric.CoarseLipschitzWith.exists_lipschitzWith
  Metric.CoarseAntilipschitzWith.exists_antilipschitzWith

/-! ## Coarse spaces with a group action

Blueprint nodes of the chapter `coarse_actions.tex`, for
`Coarse/Topology/CoarseSpace/Algebra/CoarselyBoundedMod.lean`.
The other nodes of the chapter are not formalized yet.
-/

attribute [blueprint "CoarseSpace.IsCoarselyBoundedMod"
  (title := /-- Sets bounded modulo a group -/)
  (statement := /-- Let $H$ act on a coarse space $X$. A subset of $X$ is \emph{bounded modulo}
    $H$ if it lies in $H \cdot B = \bigcup_{h \in H} h \cdot B$ for a bounded set
    $B \subseteq X$. -/)]
  CoarseSpace.IsCoarselyBoundedMod

/-! ## Translation algebras

Blueprint nodes of the chapter `translation_algebras.tex`, for
`Coarse/Algebra/MonoidAlgebra/Entry.lean` and
`Coarse/Topology/CoarseSpace/TranslationAlgebra.lean`.
-/

attribute [blueprint "Module.End.entrySupport"
  (title := /-- Entries and support of an endomorphism, Roe \S 4.1 -/)
  (statement := /-- Let $T$ be an endomorphism of $k[X]$. Its \emph{entry} at $(x, y)$ is the
    coefficient $T_{xy}$ of $e_x$ in $T e_y$. Its \emph{support} is the set of pairs $(x, y) \in X
    \times X$ with $T_{xy} \ne 0$. -/)]
  Module.End.entrySupport Module.End.entry

attribute [blueprint "Module.End.ofColumns"
  (title := /-- Endomorphism with given columns -/)
  (statement := /-- Let $(g_y)_{y \in X}$ be a family of elements of $k[X]$. The endomorphism of
    $k[X]$ with columns $g$ sends $e_y$ to $g_y$ for every $y$. Its entry at $(x, y)$ is the
    coefficient of $e_x$ in $g_y$. -/)]
  Module.End.ofColumns

attribute [blueprint "Module.End.entrySupport_mul_subset" (latexEnv := "lemma")
  (title := /-- Supports of sums and products, Roe Lemma~4.1 -/)
  (statement := /-- Let $S$ and $T$ be endomorphisms of $k[X]$. The support of $S + T$ lies in the
    union of the supports of $S$ and $T$. The support of $ST$ lies in the composition of the
    supports: if $(ST)_{xz} \ne 0$, there is $y$ with $S_{xy} \ne 0$ and $T_{yz} \ne 0$. -/)
  (proof := /-- The entry of $S + T$ at $(x, y)$ is $S_{xy} + T_{xy}$. For the product, an
    endomorphism is given by its entries: the coefficient of $e_x$ in $S v$ is
    $\sum_y S_{xy} v_y$ for every $v \in k[X]$, by linearity in $v$, as it holds for the basis
    vectors. With $v = T e_z$, whose coefficients are the $T_{yz}$, this gives
    $(ST)_{xz} = \sum_y S_{xy} T_{yz}$, a finite sum. If it is nonzero, one of the terms is. -/)]
  Module.End.entrySupport_mul_subset Module.End.entrySupport_add_subset

attribute [blueprint "MonoidAlgebra.diagonal"
  (title := /-- Diagonal endomorphism -/)
  (statement := /-- The \emph{diagonal endomorphism} $\operatorname{diag} F$ of a function
    $F \colon X \to k$ is the endomorphism of $k[X]$ with $e_x \mapsto F(x)\, e_x$. The map
    $F \mapsto \operatorname{diag} F$ is a homomorphism of $k$-algebras from the functions on $X$,
    with pointwise operations, to the endomorphisms of $k[X]$. -/)]
  MonoidAlgebra.diagonal

attribute [blueprint "Module.End.entry_lie_diagonal" (latexEnv := "lemma")
  (title := /-- Commutator with a diagonal endomorphism -/)
  (statement := /-- For a function $F \colon X \to k$ and an endomorphism $T$ of $k[X]$, the
    commutator $[\operatorname{diag} F, T] = \operatorname{diag} F \cdot T - T \cdot
    \operatorname{diag} F$ has the entry $(F(x) - F(y))\, T_{xy}$ at $(x, y)$. In particular its
    support lies in the support of $T$. -/)
  (proof := /-- The coefficient of $e_x$ in $\operatorname{diag} F\,(T e_y)$ is $F(x)\, T_{xy}$, and
    $T (\operatorname{diag} F\, e_y) = F(y)\, T e_y$ has the coefficient $F(y)\, T_{xy}$. -/)]
  Module.End.entry_lie_diagonal Module.End.entrySupport_lie_diagonal_subset

attribute [blueprint "CoarseSpace.translationAlgebra"
  (title := /-- Translation algebra, Roe Def.~4.2 -/)
  (statement := /-- Let $X$ be a coarse space. The \emph{translation algebra} of $X$ over $k$ is the
    subalgebra of the endomorphisms of $k[X]$ whose support is controlled. -/)]
  CoarseSpace.translationAlgebra

attribute [blueprint "Metric.mem_translationAlgebra_iff" (latexEnv := "lemma")
  (title := /-- Finite propagation -/)
  (statement := /-- Let $X$ be a pseudometric space with its metric coarse structure. An
    endomorphism $T$ of $k[X]$ lies in the translation algebra if and only if there is $r$ such that
    $T_{xy} = 0$ whenever $d(x, y) > r$. -/)
  (proof := /-- A set of pairs is controlled if and only if the distance is bounded on it
    (Lemma~\ref{Metric.isControlled_iff}). The distance is at most $r$ on the support of $T$ exactly
    when $T_{xy} = 0$ for $d(x, y) > r$. -/)]
  Metric.mem_translationAlgebra_iff

attribute [blueprint "CoarseSpace.invariantTranslationAlgebra"
  (title := /-- Invariant translation algebra -/)
  (statement := /-- Let a group $H$ act on a coarse space $X$, and for $h \in H$ let $\rho_h$ be
    the endomorphism of $k[X]$ with $e_x \mapsto e_{h \cdot x}$, the permutation representation of
    $H$ on $k[X]$. The \emph{invariant translation algebra} is the subalgebra of the translation
    algebra of the endomorphisms that commute with $\rho_h$ for every $h \in H$. -/)]
  CoarseSpace.invariantTranslationAlgebra

attribute [blueprint "CoarseSpace.mem_invariantTranslationAlgebra_iff"
  (latexEnv := "lemma")
  (title := /-- Invariance on entries -/)
  (statement := /-- Let a group $H$ act on $X$. An endomorphism $T$ of $k[X]$ commutes with
    $\rho_h$ if and only if $T_{h \cdot x,\, h \cdot y} = T_{xy}$ for all $x, y \in X$. Hence, for
    a coarse space $X$, the endomorphism $T$ lies in the invariant translation algebra if and only
    if its support is controlled and its entries are invariant under $H$. -/)
  (proof := /-- The map $\rho_h$ permutes the basis, so the coefficient of $e_{h \cdot x}$ in
    $\rho_h T e_y$ is $T_{xy}$, and its coefficient in $T \rho_h e_y = T e_{h \cdot y}$ is
    $T_{h \cdot x,\, h \cdot y}$. Every point of $X$ is of the form $h \cdot x$, so the two
    endomorphisms are equal if and only if these coefficients agree for all $x$ and $y$. -/)]
  CoarseSpace.mem_invariantTranslationAlgebra_iff Module.End.commute_ofMulAction_iff

attribute [blueprint "CoarseSpace.orbitLocal"
  (title := /-- Endomorphisms supported near one orbit -/)
  (statement := /-- Let a group $H$ act on a connected coarse space $X$. The elements $T$ of the
    invariant translation algebra whose nonzero columns are bounded modulo $H$
    (Definition~\ref{CoarseSpace.IsCoarselyBoundedMod}), that is, such that there is a bounded
    set $B$ with $T_{xy} = 0$ unless $y \in H \cdot B$, form a submodule of the endomorphisms of
    $k[X]$. They are the endomorphisms \emph{supported near one orbit}. -/)]
  CoarseSpace.orbitLocal

attribute [blueprint "CoarseSpace.mul_mem_orbitLocal_left"
  (latexEnv := "lemma")
  (title := /-- Absorption -/)
  (statement := /-- Let a group $H$ act on a connected coarse space $X$, let $T$ be in the invariant
    translation algebra and let $J$ be supported near one orbit
    (Definition~\ref{CoarseSpace.orbitLocal}). Then $TJ$ and $JT$ are supported near one orbit. -/)
  (proof := /-- Both products lie in the invariant translation algebra. A nonzero column of $TJ$
    is a nonzero column of $J$: if $(TJ)_{xz} \ne 0$, there is $y$ with $J_{yz} \ne 0$
    (Lemma~\ref{Module.End.entrySupport_mul_subset}). If $(JT)_{xz} \ne 0$, there is $y$ with
    $J_{xy} \ne 0$ and $T_{yz} \ne 0$, so $z$ lies in the image of the nonzero columns of $J$
    under the support $E$ of $T$. The set $E$ is controlled, and $H$ preserves it because the
    entries of $T$ are invariant (Lemma~\ref{CoarseSpace.mem_invariantTranslationAlgebra_iff}). So
    this image is bounded modulo $H$: for $s \subseteq H \cdot B$ it lies in $H \cdot E[B]$, and
    $E[B]$ is bounded (Lemma~\ref{CoarseSpace.IsCoarselyBounded.union_of_isConnectedSpace}). -/)]
  CoarseSpace.mul_mem_orbitLocal_left CoarseSpace.mul_mem_orbitLocal_right

attribute [blueprint "CoarseSpace.lie_diagonal_mem_invariantTranslationAlgebra"
  (latexEnv := "lemma")
  (title := /-- Commutators with diagonal endomorphisms stay invariant -/)
  (statement := /-- Let a group $H$ act on a coarse space $X$, and let $F \colon X \to k$ be a
    function such that for every $h \in H$ the difference $F(h \cdot x) - F(x)$ does not depend on
    $x$. If $T$ lies in the invariant translation algebra, so does $[\operatorname{diag} F, T]$. -/)
  (proof := /-- The support of the commutator lies in that of $T$
    (Lemma~\ref{Module.End.entry_lie_diagonal}), so it is controlled. Let $F(h \cdot x) = F(x) + c$
    for all $x$. The entry of the commutator at $(h \cdot x, h \cdot y)$ is $(F(h \cdot x) -
    F(h \cdot y))\, T_{h \cdot x,\, h \cdot y} = (F(x) - F(y))\, T_{xy}$, its entry at $(x, y)$:
    the constant $c$ cancels, and the entries of $T$ are invariant
    (Lemma~\ref{CoarseSpace.mem_invariantTranslationAlgebra_iff}). -/)]
  CoarseSpace.lie_diagonal_mem_invariantTranslationAlgebra

attribute [blueprint "CoarseSpace.centralizer_invariantTranslationAlgebra"
  (title := /-- Commutant of the invariant translation algebra -/)
  (statement := /-- Let a group $H$ act freely on a connected coarse space $X$ by a uniformly
    controlled action. The centralizer of the invariant translation algebra in the endomorphisms
    of $k[X]$ is the image of the group algebra $k[H]$ under the permutation representation: an
    endomorphism $C$ commutes with every element of the invariant translation algebra if and only
    if $C = \sum_{h} c_h\, \rho_h$ for a finitely supported function $c \colon H \to k$. -/)
  (proof := /-- Every $\rho_h$ commutes with the invariant translation algebra, by its
    definition, and so does the image of every element of $k[H]$. Conversely, let $C$ commute
    with it. If $X$ is empty, $C = 0$. Otherwise fix $x_0 \in X$.

    For $x \in X$ let $U_x$ be the endomorphism with $e_{h \cdot x_0} \mapsto e_{h \cdot x}$ for
    $h \in H$ and $e_y \mapsto 0$ for $y$ outside the orbit of $x_0$
    (Definition~\ref{Module.End.ofColumns}). It is well defined because the action is free. Its
    entries are invariant under $H$, and its support is the set of the pairs
    $(h \cdot x, h \cdot x_0)$. The singleton $\{(x, x_0)\}$ is controlled because $X$ is
    connected, and the union of its translates is controlled because the action is uniformly
    controlled. So $U_x$ lies in the invariant translation algebra
    (Lemma~\ref{CoarseSpace.mem_invariantTranslationAlgebra_iff}), and $U_x e_{x_0} = e_x$.

    The vector $C e_{x_0} = C U_{x_0} e_{x_0} = U_{x_0} C e_{x_0}$ lies in the image of $U_{x_0}$,
    so it is a combination of the $e_{h \cdot x_0}$. The points $h \cdot x_0$ are distinct, so
    $C e_{x_0} = \sum_h c_h\, e_{h \cdot x_0}$ for a unique finitely supported $c$. Put
    $a = \sum_h c_h\, h \in k[H]$; then $\rho(a) e_{x_0} = C e_{x_0}$. For every $x$, as both $C$
    and $\rho(a)$ commute with $U_x$,
    $C e_x = C U_x e_{x_0} = U_x C e_{x_0} = U_x \rho(a) e_{x_0} = \rho(a) U_x e_{x_0}
    = \rho(a) e_x$. -/)]
  CoarseSpace.centralizer_invariantTranslationAlgebra
  CoarseSpace.asAlgebraHom_ofMulAction_mem_centralizer

attribute [blueprint "MonoidAlgebra.lmul_mem_invariantTranslationAlgebra"
  (latexEnv := "lemma")
  (title := /-- The group algebra in the invariant translation algebra -/)
  (statement := /-- Let $G$ be a group. Left multiplication by an element of the group algebra
    $k[G]$ is an endomorphism of the free module $k[G]$; this gives an injective homomorphism of
    algebras from $k[G]$ to the endomorphisms, which is in Mathlib. Let $G$ carry a coarse
    structure in which the map $x \mapsto gx$ is close to the identity for every $g \in G$, and
    let a subgroup $K$ act on $G$ by right multiplication. Then left multiplication by every
    element of $k[G]$ lies in the invariant translation algebra of this action. -/)
  (proof := /-- Left multiplication by $g \in G$ sends $e_y$ to $e_{gy}$, so its entry is $1$ at
    the pairs $(gy, y)$ and $0$ elsewhere. This set of pairs is controlled because
    $x \mapsto gx$ is close to the identity. The entries are invariant under right
    multiplication by $u \in K$: $x u = g (y u)$ if and only if $x = g y$. So left multiplication
    by $g$ lies in the invariant translation algebra
    (Lemma~\ref{CoarseSpace.mem_invariantTranslationAlgebra_iff}). That is a subalgebra, and
    $k[G]$ is spanned by the elements of $G$, so it contains left multiplication by every element
    of $k[G]$. -/)]
  MonoidAlgebra.lmul_mem_invariantTranslationAlgebra
