# Data

Files ending in `.xz` are compressed; `xz -dk FILE` restores them. Three files are left out because of their size:

| File | Bytes | sha256 | How to get it |
|---|---|---|---|
| Stage B positions left at 16 by the first pass | 1,426,316,896 | 716a9eefffbbfc8ed1176e5f6e682184ccf4cc540c6fcc2badb7332223506796 | rerun `face-turns/upper/stageB.cpp` |
| Stage A positions that need 11 | 82,602,820 | eea8583d6aa9e22e8efcba062c3fc55a3af22113a50e01f0a98ad1d3c9e8a5de | rerun `face-turns/upper/abfs.cpp`, then `face-turns/upper/regions.cpp` lists them itself |
| Output of `face-turns/upper/removal/left.cpp` | 285,638,760 | 2cbf113f0ecb475a93cef9fc4ee1d234da24f59dfa989593a87af9aa27facfc2 | rerun it on `face-turns/upper/removal/data/down_left.bin.xz`, as in `face-turns/UPPER-25.md` |

`face-turns/upper/data/last98.txt` and `face-turns/upper/logs/last98_solved.out` were made again from `last.bin` and `inv16_input.bin` when this folder was prepared.
