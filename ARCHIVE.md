# Verify and cite version 1.3.0

The [versioned archive](https://doi.org/10.5281/zenodo.25164508) and [GitHub release](https://github.com/zapabob/photon-reset-certificates/releases/tag/v1.3.0) use the same four files. Cite the preprint using [BibTeX](CITATION.bib) or [CFF](CITATION.cff). Text, figures and data use CC BY 4.0. Original programs and proof sources use MIT. Third-party materials retain their terms.

## Verify

From a clean [checkout of the release tag](https://github.com/zapabob/photon-reset-certificates/tree/v1.3.0) or the extracted evidence archive, point the verifier to a separate directory containing just the four downloads. The checker compares all 217 evidence members, the paper and four TeX source files. The release manifest binds 216 files and is itself the final evidence member. The archive index is kept outside the manifest so its external hashes do not refer to themselves.

~~~sh
python -I -B verify_release.py /path/to/downloads
python -I -B reproduce.py
python -I -B extensions/verify_extensions.py --manifest
python -I -B extensions/scan/oracle.py
python -I -B extensions/stop-controls/check.py
~~~

The final command reproduces a failed device gate from public aggregates. See [replication details](README.md) for both proof kernels, exact row checks and limitations.

| Asset | SHA-256 |
| --- | --- |
| `Minimum_Reset_Certificates.pdf` | `e2656562faf2d77c6897c9790f5c99a4f1ba743990b9f1a71411dd2fd230e11f` |
| `Minimum_Reset_Evidence.zip` | `a29590f042211f5423b92ed19d8f05dc70ab254af72298ef3cf21255e8f08ae5` |
| `Minimum_Reset_TeX.zip` | `afd522a63e552252ebe31342802e9d12f13485ac65d6d6ecca6e899ac5bac6c3` |
| `SHA256SUMS.txt` | `38c8dab8afc287bd233dde87c7d81a223053d703ccfb7293aa58e8b1fcae5baf` |

## Earlier version

[Version 1.2.0](https://doi.org/10.5281/zenodo.25150207) has a different archive layout. Use its own [tag and verifier](https://github.com/zapabob/photon-reset-certificates/tree/v1.2.0) when reproducing it.
