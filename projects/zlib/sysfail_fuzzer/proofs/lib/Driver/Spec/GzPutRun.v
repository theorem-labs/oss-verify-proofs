(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS GzWriteRun GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

Definition gzfwrite_inc (size nitems : Z) : Z :=
  if negb (size =? 0) && (GzPut_m.SIZE_T_MOD <=? size * nitems) then 0 else size * nitems.

Definition gzfwrite_run_stmt : Prop :=
  forall g a src size nitems,
    (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    0 <= size < 2^64 -> 0 <= nitems < 2^64 ->
    (size = 0 \/ 2^64 <= size * nitems \/ size * nitems < 2^31) ->
    (0 < size * nitems < 2^31 -> size * nitems <= zlen src /\ byte_list src) ->
    GzRunS.gz_runS 8 8 ZHooksD.G0 (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems) (gz_blks g)
      (fun r kept => (gz_mode g = GZ_WRITE -> GzWriteRun.wrel g r kept)
                     /\ (gz_mode g <> GZ_WRITE -> r = (0, g) /\ Permutation (gz_blks g) kept)
                     /\ 0 <= fst r <= nitems
                     /\ (gz_posbound g -> gz_u32 (gz_have g) ->
                         gz_pos g + gz_skip g + gz_have g + gzfwrite_inc size nitems <= GZ_OFF_MAX ->
                         gz_posbound (snd r))).

Definition gzputc_run_stmt : Prop :=
  forall g a c,
    (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzRunS.gz_runS 16 16 ZHooksD.G0 (fun hk => GzPut_m.gzputc_m hk g a c) (gz_blks g)
      (fun r kept => (gz_mode g = GZ_WRITE -> GzWriteRun.wrel g r kept)
                     /\ (gz_mode g <> GZ_WRITE -> r = (-1, g) /\ Permutation (gz_blks g) kept)
                     /\ (fst r = -1 \/ 0 <= fst r < 256)
                     /\ (gz_posbound g -> gz_u32 (gz_have g) -> gz_pos g + gz_skip g + gz_have g + 1 <= GZ_OFF_MAX ->
                         gz_posbound (snd r))).

Definition gzputs_run_stmt : Prop :=
  forall g a str,
    (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) -> byte_list str ->
    GzRunS.gz_runS 8 8 ZHooksD.G0 (fun hk => GzPut_m.gzputs_m hk g a str) (gz_blks g)
      (fun r kept => (gz_mode g = GZ_WRITE -> GzWriteRun.wrel g r kept)
                     /\ (gz_mode g <> GZ_WRITE -> r = (-1, g) /\ Permutation (gz_blks g) kept)
                     /\ (fst r = -1 \/ 0 <= fst r <= zlen str)
                     /\ (gz_posbound g -> gz_u32 (gz_have g) -> gz_pos g + gz_skip g + gz_have g + zlen str <= GZ_OFF_MAX ->
                         gz_posbound (snd r))).

Definition gzfwrite_total_stmt : Prop :=
  forall g a src size nitems,
    (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    0 <= size < 2^64 -> 0 <= nitems < 2^64 ->
    (size = 0 \/ 2^64 <= size * nitems \/ size * nitems < 2^31) ->
    (0 < size * nitems < 2^31 -> size * nitems <= zlen src /\ byte_list src) ->
    GzRunS.gz_totalS ZHooksD.G0 (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems).

Definition gzputc_total_stmt : Prop :=
  forall g a c,
    (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzRunS.gz_totalS ZHooksD.G0 (fun hk => GzPut_m.gzputc_m hk g a c).

Definition gzputs_total_stmt : Prop :=
  forall g a str,
    (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) -> byte_list str ->
    GzRunS.gz_totalS ZHooksD.G0 (fun hk => GzPut_m.gzputs_m hk g a str).
