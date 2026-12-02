(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith NArith List String.
From Corelib Require PrimString.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Src_zlib_gzio_fuzzer_repro.
Import ListNotations.
Import PrimString.PStringNotations.

Definition roseg_none : Segment :=
  {| seg_base := 0%N; seg_size := 0%N; seg_perms := EmptyString; seg_bytes := [];
  seg_kind := LinuxProcessSemantics.LinuxProcessSem.MemImageType.SegLoader
|}.

Definition roseg0 : Segment := nth 0 Src_zlib_gzio_fuzzer_repro.M.loaded_segments roseg_none.
Definition roseg1 : Segment := nth 1 Src_zlib_gzio_fuzzer_repro.M.loaded_segments roseg_none.
Definition roseg2 : Segment := nth 2 Src_zlib_gzio_fuzzer_repro.M.loaded_segments roseg_none.
Definition roseg3 : Segment := nth 3 Src_zlib_gzio_fuzzer_repro.M.loaded_segments roseg_none.

(** The image's segment list, by position. *)
Lemma rosegs_eq : Src_zlib_gzio_fuzzer_repro.M.loaded_segments = [roseg0; roseg1; roseg2; roseg3].
Proof. reflexivity. Qed.

(** Each segment's one hex chunk, by position. *)
Definition robytes (s : Segment) : PrimString.string :=
  match seg_bytes s with c :: _ => c | [] => ""%pstring end.
Definition robytes0 : PrimString.string := robytes roseg0.
Definition robytes1 : PrimString.string := robytes roseg1.
Definition robytes2 : PrimString.string := robytes roseg2.
Definition robytes3 : PrimString.string := robytes roseg3.

Lemma roseg0_bytes : seg_bytes roseg0 = [robytes0]. Proof. reflexivity. Qed.
Lemma roseg1_bytes : seg_bytes roseg1 = [robytes1]. Proof. reflexivity. Qed.
Lemma roseg2_bytes : seg_bytes roseg2 = [robytes2]. Proof. reflexivity. Qed.
Lemma roseg3_bytes : seg_bytes roseg3 = [robytes3]. Proof. reflexivity. Qed.

(** The records, field by field: a proof that unfolded a snapshot constant to its record rewrites with these. *)
Lemma roseg0_rec : roseg0 =
  {| seg_base := 0x10000%N; seg_size := 0x6000%N; seg_perms := "r--"%string; seg_bytes := [robytes0];
  seg_kind := LinuxProcessSemantics.LinuxProcessSem.MemImageType.SegLoader
|}.
Proof. reflexivity. Qed.
Lemma roseg1_rec : roseg1 =
  {| seg_base := 0x16000%N; seg_size := 0x17000%N; seg_perms := "r-x"%string; seg_bytes := [robytes1];
  seg_kind := LinuxProcessSemantics.LinuxProcessSem.MemImageType.SegLoader
|}.
Proof. reflexivity. Qed.
Lemma roseg2_rec : roseg2 =
  {| seg_base := 0x2d000%N; seg_size := 0x1000%N; seg_perms := "rw-"%string; seg_bytes := [robytes2];
  seg_kind := LinuxProcessSemantics.LinuxProcessSem.MemImageType.SegLoader
|}.
Proof. reflexivity. Qed.
Lemma roseg3_rec : roseg3 =
  {| seg_base := 0x2e000%N; seg_size := 0x32000%N; seg_perms := "rw-"%string; seg_bytes := [robytes3];
  seg_kind := LinuxProcessSemantics.LinuxProcessSem.MemImageType.SegLoader
|}.
Proof. reflexivity. Qed.

(** The whole list as records: [rewrite rosegs_rec] where a proof unfolded the snapshot's list constant. *)
Lemma rosegs_rec : Src_zlib_gzio_fuzzer_repro.M.loaded_segments =
  [ {| seg_base := 0x10000%N; seg_size := 0x6000%N; seg_perms := "r--"%string; seg_bytes := [robytes0];
  seg_kind := LinuxProcessSemantics.LinuxProcessSem.MemImageType.SegLoader
|};
    {| seg_base := 0x16000%N; seg_size := 0x17000%N; seg_perms := "r-x"%string; seg_bytes := [robytes1];
  seg_kind := LinuxProcessSemantics.LinuxProcessSem.MemImageType.SegLoader
|};
    {| seg_base := 0x2d000%N; seg_size := 0x1000%N; seg_perms := "rw-"%string; seg_bytes := [robytes2];
  seg_kind := LinuxProcessSemantics.LinuxProcessSem.MemImageType.SegLoader
|};
    {| seg_base := 0x2e000%N; seg_size := 0x32000%N; seg_perms := "rw-"%string; seg_bytes := [robytes3];
  seg_kind := LinuxProcessSemantics.LinuxProcessSem.MemImageType.SegLoader
|} ].
Proof. reflexivity. Qed.
