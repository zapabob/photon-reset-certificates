# Verify and cite version 1.2.0

The [Zenodo record](https://doi.org/10.5281/zenodo.25150207) and the [GitHub release](https://github.com/zapabob/photon-reset-certificates/releases/tag/v1.2.0) distribute the same four files. Cite this version with [BibTeX](CITATION.bib) or [CFF](CITATION.cff). The author licenses text, figures and data under CC BY 4.0 and original proof and program sources under MIT. Third-party materials retain their own terms.

## Verify the files

Download the four assets from either record into an empty directory. Use the [archived source](https://github.com/zapabob/photon-reset-certificates/tree/8b8fe16021883257a8e029aefc31a8565969b4dc) to compare the PDF, source files and proof artifacts byte for byte. Run these commands in the root of that checkout, with the absolute directory containing the four downloads as the last argument of the first command.

```sh
python -I -B verify_release.py /path/to/downloads
python -I -B reproduce.py --quick
```

The first command checks the archive contents, including all 125 members of the evidence ZIP. The second checks the stored results and runs the short replication checks. The [full instructions](README.md) explain how to rebuild the proofs and run the larger enumerations.

| Asset | SHA-256 |
|---|---|
| `Minimum_Reset_Certificates.pdf` | `a24c7df48625e5d63b54b3fa26d02e18335bfcbfef22d724719e68d32d6f7d83` |
| `Minimum_Reset_Evidence.zip` | `f76eb145a6707816e8bf44db72909c3d16e00da72fbdd08a9a592005983cfa64` |
| `Minimum_Reset_TeX.zip` | `a5b360769bd695a2d04918bf56032165e70b88e956027f2ae90c858d9014d72d` |
| `SHA256SUMS.txt` | `16e0886b71192b126fcbcf01d6978de2ac49cbd658a186b2c7c0428572199a2d` |

This lookup page and the BibTeX file were added to the default branch after publication. The release tag and its evidence manifest remain fixed.
