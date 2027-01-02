(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzWriteRun GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

 
Definition big_req (e : ZHooksD.zev) : bool :=
  match e with ZHooksD.ZA _ r => Malloc.MMAP_THRESHOLD <=? r | _ => false end.
Definition gz_nbig (es : list ZHooksD.zev) : nat := length (filter big_req es).

 
Definition gz_bigok (g : gzst) (es : list ZHooksD.zev) : Prop :=
  (gz_nbig es <= if (gz_size g =? 0)%Z then 2 else 0)%nat.

 
Definition gz_big_run {A : Type} (g : gzst) (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) : Prop :=
  forall garb gh a gh', ZHooksS.gs_log gh = [] -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
    gz_bigok g (ZHooksS.gs_log gh').

 
Definition gz_init_big_stmt : Prop :=
  forall g, GzWriteRun.gz_wokw g -> gz_size g = 0 ->
    gz_big_run g (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g).

Definition gz_comp_big_stmt : Prop :=
  forall g flush, GzWriteRun.gz_wokw g -> 0 <= flush <= 5 ->
    gz_big_run g (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush).

Definition gz_zero_big_stmt : Prop :=
  forall g, GzWriteRun.gz_wokw g -> 0 < gz_skip g ->
    gz_big_run g (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g).

Definition gz_write_big_stmt : Prop :=
  forall g a src len, GzWriteRun.gz_wokw g -> 0 < len < 2^31 -> len <= zlen src -> byte_list src ->
    gz_big_run g (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).

Definition gzwrite_big_stmt : Prop :=
  forall g a src len, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) -> 0 <= len < 2^32 ->
    (len < 2^31 -> len <= zlen src /\ byte_list src) ->
    gz_big_run g (fun hk => gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).

 
Definition gzfwrite_big_stmt : Prop :=
  forall g a src size nitems,
    (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    0 <= size < 2^64 -> 0 <= nitems < 2^64 ->
    (size = 0 \/ 2^64 <= size * nitems \/ size * nitems < 2^31) ->
    (0 < size * nitems < 2^31 -> size * nitems <= zlen src /\ byte_list src) ->
    gz_big_run g (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems).

Definition gzputc_big_stmt : Prop :=
  forall g a c, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    gz_big_run g (fun hk => GzPut_m.gzputc_m hk g a c).

Definition gzputs_big_stmt : Prop :=
  forall g a str, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) -> byte_list str ->
    gz_big_run g (fun hk => GzPut_m.gzputs_m hk g a str).
