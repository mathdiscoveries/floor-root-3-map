# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact-integer verifier for the floor-sqrt(3) halving map (Draft 4). | Sections 1, 3, 4, 7 | 2 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner hero figure at 1:1 print scale (6.5in x 1.62in, 300 DPI). | not named in the text | 1 s |
| `paper/figures/make_orbits_and_contrast.py` | Generate body figure comparing sqrt(2) vs sqrt(3) orbits and the slow orbit of 31. | not named in the text | 1 s |
| `paper/figures/make_structural_bounds.py` | Generate structural bounds figure for Theorem 3 (block histogram + 1793 window escape). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

A folder that the paper names is here inside `paper/`: `data/` is `paper/data/`.

These files belong to the edition 2026-12-17-v5 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `7666c44cf9483068bdb3952bf26c64e25ba45ab870f7775a23646b501abab39a`; of this copy: `c859937abc13d05f04d2ff60f9ac59adb7ea9d70183118250233f9a2e167158c`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
