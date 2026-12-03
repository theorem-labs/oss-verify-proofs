(* SPDX-License-Identifier: MIT *)
(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Composition/Aura2ZeroedDefs.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
(* Layer D (composition), definitions only.  ZERO12V-SKEL4 SCRATCH (runs/zero12v-skel4, job zero12v-skel4, B109 link 4,
   2026-11-27; PLAYBOOK rule 9: built in a scratch root, unreviewed, not a checked result).
   ZERO12VZeroedDefs: the start-state conditions of the C_zeroed entry walks (A2Zeroed_first / A2Zeroed_later, four
   branches: the first harness dimension check of CF_CHECK that fails), written over THIS root's class data
   (ZERO12VClassData.CF_CHECK, TBPCS) and DecCanon.dimg_prod, in the form of CLJR's CljrVerdicts.zeroed_cases (the jobs'
   own text, which names the generator copy Certgen.CljrClassData; their equality with this root's data is checked by
   computation in runs/zero12v-skel4, scripts/zchk).  Kept free of proofs so that the native binding checks of
   runs/zero12v-skel4 can extract exactly these definitions. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0e YP09 YP0l YP06.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData.ZERO12VClassData OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.
Import ListNotations. Open Scope Z_scope.

Definition z12_flipcond (c : acond) : acond := mkAC (neg_bc (ac_c c)) (ac_a c) (ac_b c).
Definition z12_zeroed_cases : list (list acond) := map (fun i =>
  let cs := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData.ZERO12VClassData.CF_CHECK in
  firstn i cs ++ map z12_flipcond (firstn 1 (skipn i cs)) ++
  [mkAC BC_GE OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData.ZERO12VClassData.TBPCS (SLit 0);
   mkAC BC_LTU (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_prod (SLit 0) (SLit 0)) (SLit (2^28))])
  (seq 0 4).
Definition z12_zero_conds (i : nat) : list acond := nth i z12_zeroed_cases [].
(* the length range of the zeroed entry walks (one range: START0 of A2Zeroed_first / _later) *)
Definition z12_zw_lo : Z := 1025.
Definition z12_zw_hi : Z := 268435455.
