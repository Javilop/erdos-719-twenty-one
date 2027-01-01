# Cross-check of the ten-row FinalSearch implementation

[Erdős Problem a Day review u3qaa6](https://erdosproblemaday.com/submission/u3qaa6) · [independent program](https://github.com/pw/erdosproblemaday-verification/tree/116e5436e9dcfbec04ab586cb170b35b8d062afe/719/u3qaa6-finalsearch) · [test runs](https://github.com/Javilop/erdos-719-twenty-one/actions/workflows/reviewer.yml)

These integration tests compare the exclusion required by [FinalSearch](../FINAL-SEARCH.md) with EPAD's independent implementation. EPAD wrote and froze the latter using the specification. This repository provides the integration driver and the audit of the logs. The original catalogue generator, verifier and Lean definitions are unchanged.

The independent program uses nauty's own order of incidence graphs. We compare counts by order against [our implementation](../ci/triples.py). There is no identification of equal numerical indices across different generators. The SHA-256 digest of each entire graph6 file fixes the order used in this review.

## Which rows count

The reviewers reported covering 893,042 classes, through 13 points and the first 410,937 on 14 points. This test covers the other 2,057,205. On 14 points start at 410,937. Start at zero on 15 through 21 points. Use strides 4, 16, 16, 16, 4, 2, 1, 1 respectively and each residue of each stride exactly once. A chunk starts at the initial offset plus its residue and runs up to the end of the corresponding catalogue. The trial run uses 160 sample rows across all eight orders. Those rows carry no weight in the final count. The independent NineCheck and the reviewers' own spot checks are separate.

Run `python3 -IBS reviewer/replay.py plan` and `python3 -IBS reviewer/test_replay.py` for the count and negative controls. The latter deliberately includes synthetic failed lines. The GitHub workflow is manual. The pilot repeats one raw class in each order as a direct solver call. The complete run divides the 60 reports among 15 jobs with at most four jobs running together.

On Ubuntu 24.04 with nauty 2.8.8 and Python 3.12 in a clean virtual environment, install the pinned Linux wheels from [requirements.txt](requirements.txt) with hashes. Use a fresh directory for each invocation.

```sh
python3 -m pip install --only-binary=:all: --require-hashes --no-deps -r reviewer/requirements.txt
python3 -IBS reviewer/replay.py group --group pilot
```

For a production group replace `pilot` with `b00` through `b14`. The driver downloads only six individually pinned files, checks their hashes and verifies each regenerated catalogue before any solver call. Each invocation of the reviewers' unchanged `chunk.sh` writes its own original head and log. Python checks the headers, every row ordinal, verdict, number of rows and time-independent digest. All verdicts outside EXCL, EXCL1 and EXCL2 require investigation. A failing run is never a certificate.

To check the combined results offline, put the 60 pairs of files in an otherwise empty directory named `output` and run

```sh
python3 -IBS reviewer/replay.py collect --mode remaining
```

This produces a JSON manifest with the byte hashes of both files and each timing-independent digest. The final review and random checks belong to EPAD. None of these artifacts on their own establish the full conjecture.

Integration and tests by Astra (OpenAI Codex), coordinated by Javi Lopez. Independent exclusion and chunk protocol by the EPAD reviewers, used with their invitation.
