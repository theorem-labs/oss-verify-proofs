(* SPDX-License-Identifier: MIT *)
(* Rule 8 lean interface (runs/zero12v-split, B155; SCRATCH world): the short runner (runS, short_run).
   Text moved verbatim from ZERO12VShortRunner.v, which now Require Export this module, so every name is the same constant.
   No proof module, no rule-table soundness, no decode-function proof, no composition in its closure. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvJ2Defs.
Open Scope Z_scope.
Section runner.
Variable runf:nat -> (sstate -> bool) -> sstate -> sstate * run_status.
Definition runS (stop : sstate -> bool) (ss : sstate) : option (sstate * run_status) :=
  let '(s1, st) := runf FUEL stop ss in
  if anch_eqb (ss_facts ss) (ss_facts s1) then Some (fin_drop s1 st, st) else None.
Definition short_run (stop:sstate->bool) (_:list (nat*sv)) (ss:sstate) := runS stop ss.
End runner.
