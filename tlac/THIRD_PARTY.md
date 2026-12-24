# Third-party material

## TitaniumLEAN (tlean)

https://github.com/miolini/tlean, commit `371a7ef8d956967a31ac412d313c006f75abedce`, Copyright 2026
TitaniumLEAN Contributors, Apache License 2.0 (`LICENSES/Apache-2.0.txt`).

* `Tlac/Audit.lean` is adapted from `specs/lean/Titanium/Audit.lean`; the file header lists the changes.
* Adopted as practice, without copying text or code: separating proved from tested claims, rejecting
  vacuous checks, and requiring mutants to be caught.

Its code generator was studied and not reused. It lowers TitaniumLEAN's own hand-modelled kernel
functions to MLIR; the `.tla` files are model-checked separately and enter the generated code only as
SHA-256 provenance comments, so there is no TLA+ translation in it to build on.

## Example specifications

`examples/microwave` and `examples/oven` are unmodified copies from
https://github.com/EricSpencer00/tla-microwave and https://github.com/EricSpencer00/tla-walk-in-oven,
Copyright Eric Spencer, MIT License.
