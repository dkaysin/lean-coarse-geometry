# Attribution

Code copied from other repositories into this one, and where it came from. There is one entry per
source: a repository, a folder in one, or a pull request. A whole repository or folder is recorded
at folder level, not file by file. Code that only uses another library, or was written after
reading it, is not listed.

## Format

```markdown
### Short name of the source

- **Source**: <https://github.com/owner/repo>, `path/to/folder/`, commit `abc1234`
- **Licence**: Apache 2.0
- **Original authors**: Jane Doe, John Smith
- **Copied**: `path/to/folder/` to `Coarse/Path/To/Folder/`
- **Changes**: ported to the module system; `Foo.bar` renamed `Foo.baz`
```

## Entries

### GeometricGroupTheoryLean

- **Source**: <https://github.com/koly777/GeometricGroupTheoryLean>, commit `1c61b0a`
- **Licence**: Apache 2.0, as stated in the header of every Lean file (the repository has no
  LICENSE file)
- **Original authors**: Saif Ghobash
- **Copied**: the whole repository's Lean code: `CoarseSpace/` to `Coarse/Topology/CoarseSpace/`,
  `ForMathlib/` to `Coarse/` (with `Data/Rel.lean` at `Basic/Rel.lean`, as in current Mathlib)
- **Changes**: ported from Mathlib `v4.26.0` to the pinned revision and to the module system;
  names moved out of the root namespace (`Coarse` is `IsCoarseMap`, `IsClose` is
  `IsCoarselyClose`, the set predicates are in `CoarseSpace`), API lemmas renamed or made public,
  Mathlib style applied; `Topology/MetricSpace/IsometricSMul.lean` also holds our instance
  `Subgroup.isIsometricSMul`
- **Not copied**: `Coarse/Topology/CoarseSpace/Metric/QuasiIsometry.lean`, which relates the
  library to quasi-isometries, is this project's own, and so is
  `Coarse/Geometry/Group/SvarcMilnorCoarse.lean`
- **Known differences from `CONVENTIONS.md`**, kept as copied (recorded 2026-11-30): `CoarseEquiv`
  has a `CoeFun` instance only, not `FunLike`/`EquivLike` (§7); the metric instance of
  `UniformlyControlledSMul` is in `Algebra/UniformlyControlledSMul.lean`, which therefore imports
  `Metric/Basic.lean`; `Metric/SvarcMilnor.lean` holds the non-metric `mulOrbitCoarseEquiv` next
  to its metric specialisation

### mathlib4 #44958

- **Source**: <https://github.com/leanprover-community/mathlib4/pull/44958>, commit `885510a`
- **Licence**: Apache 2.0
- **Original authors**: Dmitry Kaysin
- **Copied**: the code the PR adds to `Mathlib/Combinatorics/SimpleGraph/Cayley.lean`, to
  `Coarse/Combinatorics/SimpleGraph/Cayley.lean`
- **Changes**: in a file of its own, with the PR's import changes applied there; `open scoped
  Pointwise` for `s⁻¹`, which Mathlib scoped after the commit copied (#45154)

### mathlib4 #45132

- **Source**: <https://github.com/leanprover-community/mathlib4/pull/45132>, commit `9812fde`
  (stacked on #44853, whose `Mathlib/Geometry/Group/CayleySimpleGraph.lean` it includes)
- **Licence**: Apache 2.0
- **Original authors**: Dmitry Kaysin
- **Copied**: `Mathlib/Geometry/Group/CayleySimpleGraph.lean` and
  `Mathlib/Geometry/Group/ReducedWord.lean` to the same paths under `Coarse/`; the section
  "Non-backtracking walks" of `Mathlib/Combinatorics/SimpleGraph/Paths.lean` to
  `Coarse/Combinatorics/SimpleGraph/Paths.lean`; `List.IsChain.imp_of_isChain` to
  `Coarse/Data/List/Chain.lean`
- **Changes**: imports point to the copies; the two extracts are in files of their own

### mathlib4 #43723

- **Source**: <https://github.com/leanprover-community/mathlib4/pull/43723>, commit `e0bdbe1`
- **Licence**: Apache 2.0
- **Original authors**: Hang Lu Su, Katerina Hristova
- **Copied**: `Mathlib/Topology/MetricSpace/Hyperbolic.lean`, to the same path under `Coarse/`
- **Changes**: a local `attribute [grind =] Bornology.isBounded_univ` replaces the PR's edit to
  `Mathlib/Topology/Bornology/Basic.lean`; `isometry_subtypeVal` replaces the deprecated
  `isometry_subtype_coe`. Our section on slim triangles, added at the end of the copy until
  2026-11-30, is now `Coarse/Topology/MetricSpace/SlimTriangles.lean`

### mathlib4 #44339

- **Source**: <https://github.com/leanprover-community/mathlib4/pull/44339>, commit `1ef250d`
  (stacked on #43723)
- **Licence**: Apache 2.0
- **Original authors**: Hang Lu Su, Katerina Hristova
- **Copied**: `Mathlib/Geometry/Group/Hyperbolic.lean`, to the same path under `Coarse/`
- **Changes**: imports point to the copies; the PR's other edits to Mathlib files are not copied

### mathlib4 #42005

- **Source**: <https://github.com/leanprover-community/mathlib4/pull/42005>, commit `f11990d`
- **Licence**: Apache 2.0
- **Original authors**: Hang Lu Su, Justus Springer
- **Copied**: `Mathlib/Geometry/Group/DehnFunction.lean`, to the same path under `Coarse/`
- **Changes**: `Set.ne_empty_iff_nonempty` replaces the deprecated `Set.nonempty_iff_ne_empty`
