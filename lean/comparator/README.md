# Comparing the standalone statements

Use Lean 4.37.1 with the dependency revisions in the manifest. Run the build in the parent directory of this file's folder, where `lakefile.toml` and `comparator.json` reside. Use a system with the sandbox support required by Lake Comparator.

```sh
lake build RegistrySolution
lake --no-cache comparator
```

A successful comparison ends with `Your solution is okay!` and exit status zero. For the broader set of independent checkers bundled with this toolchain, run

```sh
lake --no-cache comparator --paranoid
```

[RegistryChallenge.lean](../RegistryChallenge.lean) imports Mathlib and defines the objects used in the comparison. It deliberately leaves sixteen proof bodies open. [RegistrySolution.lean](../RegistrySolution.lean) imports the library containing proofs with the same declaration names. The [configuration](../comparator.json) lists the comparison targets and permits only the three standard axioms. See the [claim map](../CLAIM_MAP.tsv) for a row-by-row distinction between the compared targets and additional library theorems.

The comparison checks the formal types and their dependencies. It cannot establish that a statement represents the prose of the paper, or prove an outside theorem appearing as a hypothesis. Independent checkers such as NanoDa check the exported proofs. Repeating a run with a different NanoDa release still uses the same implementation.

## Checking the export with limited parallelism

For the extended check on Lean 4.37.1, use a configuration with four workers for each of con-leche and con-ron. The following command uses jq and the binaries in the pinned toolchain. Run it from the directory containing `comparator.json`.

```sh
bin="$(lean --print-prefix)/bin"
export PATH="$bin:$PATH"
jq --arg paths "PATH=$bin:/usr/bin:/bin" '
  del(.enable_nanoda) | .external_kernels = {
    "leanchecker-paranoid": ["env", $paths, "leanchecker-paranoid", "--from-export"],
    "lean4lean": ["env", $paths, "lean4lean", "--import"],
    "nanoda": ["nanoda_bin"],
    "con-leche": ["con-leche", "--jobs=4"],
    "con-ron": ["con-ron", "--jobs=4"]
  }' comparator.json > .lake/comparison-bounded.json
lake --no-cache comparator --config=.lake/comparison-bounded.json
```

The bundled nanoda is version 0.4.31. For a second run with the standalone nanoda 0.4.32, add a distinct entry in `external_kernels` whose value is a one-element array containing the absolute path to that version of `nanoda_bin`. Each checker should report acceptance of the solution. These checks cover the selected declarations and the proof dependencies reached by the export.

Copyright (C) Dave Goel 2026–now. All rights reserved. See the [repository license](../../LICENSE).
