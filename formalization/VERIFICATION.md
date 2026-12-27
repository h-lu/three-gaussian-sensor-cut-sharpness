# Verification record

The original three statements passed independent AI-assisted semantic review against the exact published 43-page manuscript (paper commit `311b076306ad1cca72585e61ca03b5ca3a4ea901`, PDF SHA-256 `5ebc6f978676ce57f5da843bbdea61fd6538af53bb128348908197643a76d342`). The proof package was independently materialized and its source hashes were checked against the verified delivery. The published proof source files are unchanged from that package.

Local verification produced the following facts:

| Check | Result |
| --- | --- |
| Complete proof target declarations | 3 of 3; all theorem types structurally equal to their respective frozen Challenge types |
| Solution source files | 214 (19,352 lines) |
| Fresh Solution-side checked modules | 216, including Statement and Foundations |
| Common compiled declaration comparisons | 109 |
| Other shared declaration checks in exports | 34,320 |
| Foundational representation interfaces | 10 proved |
| Proof declaration dependencies | Only `propext`, `Quot.sound`, `Classical.choice` |
| Direct Lean, local Con-Ron (verified mode), and NanoDa proof-export replays | All exited 0 on the same Solution export |

The local Con-Ron binary accepted 59,176 declarations. Its binary SHA-256 is `4e5616d94374cae37324dad2594f6230c2bb2297240249fc78ff508f3bc5acef`. The separate official workflow uses the verifier assigned by its pinned trusted profile.

The exact locally checked export SHA-256 values were:

- Challenge: `ccaec9a8436659f43e6de079d27ef9e59702f2ae8252238dc803aa71a97735b1`
- Solution: `41ced31ab51738e95c1df9f5136d1b971cee61ebd75c89ee6065f874f9ccb064`

These are recorded local verification results. For the separate protected official mechanical verification and its current status, use [the actual GitHub Actions workflow](https://github.com/h-lu/three-gaussian-sensor-cut-sharpness/actions/workflows/lean.yml). Source integrity is tracked in [SHA256SUMS](SHA256SUMS) and [PROOF-SOURCES.sha256](PROOF-SOURCES.sha256).
