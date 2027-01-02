(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunS GzWriteRun GzPut_m GzFlushM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

Definition gzwrite_run_h_stmt : Prop :=
  forall g a src len, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) -> 0 <= len < 2^32 ->
    (len < 2^31 -> len <= zlen src /\ byte_list src) ->
    GzRunS.gz_runS 8 8 ZHooksD.G0
      (fun hk => gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len) (gz_blks g)
      (fun r _ => gz_have (snd r) = gz_have g).

Definition gzfwrite_run_h_stmt : Prop :=
  forall g a src size nitems, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    0 <= size < 2^64 -> 0 <= nitems < 2^64 ->
    (size = 0 \/ 2^64 <= size * nitems \/ size * nitems < 2^31) ->
    (0 < size * nitems < 2^31 -> size * nitems <= zlen src /\ byte_list src) ->
    GzRunS.gz_runS 8 8 ZHooksD.G0 (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems) (gz_blks g)
      (fun r _ => gz_have (snd r) = gz_have g).

Definition gzputc_run_h_stmt : Prop :=
  forall g a c, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzRunS.gz_runS 16 16 ZHooksD.G0 (fun hk => GzPut_m.gzputc_m hk g a c) (gz_blks g)
      (fun r _ => gz_have (snd r) = gz_have g).

Definition gzputs_run_h_stmt : Prop :=
  forall g a str, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) -> byte_list str ->
    GzRunS.gz_runS 8 8 ZHooksD.G0 (fun hk => GzPut_m.gzputs_m hk g a str) (gz_blks g)
      (fun r _ => gz_have (snd r) = gz_have g).

 
Definition gzflush_m_h_stmt : Prop :=
  forall (G : Type) (hk : ZHooksS.gzhooks G) g flush s r g' s',
    GzFlushM.gzflush_m hk g flush s = Prog.MRet ((r, g'), s') -> gz_have g' = gz_have g.
