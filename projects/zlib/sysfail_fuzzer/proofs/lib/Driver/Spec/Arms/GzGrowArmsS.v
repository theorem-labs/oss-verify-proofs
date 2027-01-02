(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzGrowS.
Open Scope Z_scope.



Definition gz_write_arm_cap_stmt : Prop :=
  forall len, (0 <= len <= 32768 \/ 2 ^ 31 <= len) -> gzwrite_bound len <= GzBoundS.GZ_STEP.
Definition gz_fwrite_arm_cap_stmt : Prop :=
  forall size nitems, 0 <= size -> 0 <= nitems -> (size * nitems <= 32768 \/ 2 ^ 64 <= size * nitems) ->
    gzfwrite_bound size nitems <= GzBoundS.GZ_STEP.
Definition gz_puts_arm_cap_stmt : Prop :=
  forall (str : list Z), (length str <= 4096)%nat -> Z.of_nat (length str) <= GzBoundS.GZ_STEP.
Definition gz_printf_arm_cap_stmt : Prop :=
  forall fmt a (str : list Z) w, 0 <= a < 2 ^ 32 -> (length str <= 255)%nat -> 0 <= w <= 40000 ->
    gzprintf_bound (GzPrintfArmS.pf_fmt fmt) (GzPrintfArmS.pf_args fmt a str w) <= GzBoundS.GZ_STEP.
Definition gz_direct_arm_cap_stmt : Prop := GZ_B2 <= GzBoundS.GZ_STEP.

 
Definition gz_read_arm_cap_stmt : Prop :=
  forall len, 0 <= len <= 32768 -> len + GZ_B2 <= GzBoundS.GZ_STEP.
Definition gz_getc_arm_cap_stmt : Prop := 1 + GZ_B2 <= GzBoundS.GZ_STEP.
Definition gz_fread_arm_cap_stmt : Prop :=
  forall size nitems, 0 <= size -> 0 <= nitems -> (size = 0 \/ size * nitems <= 32768 \/ 2 ^ 64 <= size * nitems) ->
    gzfread_bound size nitems <= GzBoundS.GZ_STEP.


Definition gz_seek_arm_cap_stmt : Prop :=
  forall g offset whence mag, 0 <= mag < 65536 ->
    (Z.abs offset <= 16 * mag \/ GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkRefuse) ->
    gzseek_bound g offset whence <= GzBoundS.GZ_STEP.
