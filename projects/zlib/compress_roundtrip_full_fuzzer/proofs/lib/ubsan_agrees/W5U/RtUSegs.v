(** * W5U.RtUSegs — the round trip's UBSan image's four LOAD segments by POSITION (       ,           ; the UBSan U
      carry: the twin of               , which names gzio_fuzzer's UBSan image)

    Why: the carried MallocU/RMallocRep (from the 1.3.1 compress UBSan tree) names its image's segments by position
    as Lib/ImageUSegs.useg0 .. useg3.  In live, Lib/ImageUSegs is gzio_fuzzer's UBSan image (r--         + 0x6000),
    not the round trip's (r--         + 0x5000), so the replayed records check against the wrong image.  This file
    gives the same names over the round trip's UBSan image [Tgt_compress_roundtrip_full_fuzzer_ubsan] (the issued
    ProcessOversight namespace), every fact by conversion.

    The values (mat-u98b's ProcessOversight         ): r--         + 0x5000, r-x         +        , rw-         +
    0x1000, rw-         +         (image end        ).  NEW. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List String.
From Corelib Require PrimString.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.World Require Tgt_compress_roundtrip_full_fuzzer_ubsan.
Import ListNotations.
Import PrimString.PStringNotations.

(** The round trip's UBSan image's segment list, as the statements name it. *)
Definition uosegs : list Segment := Tgt_compress_roundtrip_full_fuzzer_ubsan.M.loaded_segments.

Definition useg_none : Segment :=
  {| seg_base := 0%N; seg_size := 0%N; seg_perms := EmptyString; seg_bytes := []; seg_kind := SegLoader |}.

Definition useg0 : Segment := nth 0 uosegs useg_none.
Definition useg1 : Segment := nth 1 uosegs useg_none.
Definition useg2 : Segment := nth 2 uosegs useg_none.
Definition useg3 : Segment := nth 3 uosegs useg_none.

(** The image's segment list, by position. *)
Lemma uosegs_eq : uosegs = [useg0; useg1; useg2; useg3].
Proof. reflexivity. Qed.

Lemma loaded_segments_eq : Tgt_compress_roundtrip_full_fuzzer_ubsan.M.loaded_segments = [useg0; useg1; useg2; useg3].
Proof. reflexivity. Qed.

(** Each segment's one hex chunk, by position. *)
Definition ubytes (s : Segment) : PrimString.string :=
  match seg_bytes s with c :: _ => c | [] => ""%pstring end.
Definition ubytes0 : PrimString.string := ubytes useg0.
Definition ubytes1 : PrimString.string := ubytes useg1.
Definition ubytes2 : PrimString.string := ubytes useg2.
Definition ubytes3 : PrimString.string := ubytes useg3.

Lemma useg0_bytes : seg_bytes useg0 = [ubytes0]. Proof. reflexivity. Qed.
Lemma useg1_bytes : seg_bytes useg1 = [ubytes1]. Proof. reflexivity. Qed.
Lemma useg2_bytes : seg_bytes useg2 = [ubytes2]. Proof. reflexivity. Qed.
Lemma useg3_bytes : seg_bytes useg3 = [ubytes3]. Proof. reflexivity. Qed.

Lemma useg0_base : seg_base useg0 = 0x10000%N.  Proof. reflexivity. Qed.
Lemma useg0_size : seg_size useg0 = 0x5000%N.   Proof. reflexivity. Qed.
Lemma useg1_base : seg_base useg1 = (symaddr (Symbols.Ubsan.Sec.s_text / 4096 * 4096)%Z)%N.  Proof. reflexivity. Qed.
Lemma useg1_size : seg_size useg1 = (symaddr ((Symbols.Ubsan.Sec.s_init_array / 4096 * 4096) - (Symbols.Ubsan.Sec.s_text / 4096 * 4096))%Z)%N.  Proof. reflexivity. Qed.
Lemma useg2_base : seg_base useg2 = (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z)%N.  Proof. reflexivity. Qed.
Lemma useg2_size : seg_size useg2 = 0x1000%N.   Proof. reflexivity. Qed.
Lemma useg3_base : seg_base useg3 = (symaddr (Symbols.Ubsan.Sec.s_data / 4096 * 4096)%Z)%N.  Proof. reflexivity. Qed.
Lemma useg3_size : seg_size useg3 = (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss + 4095) / 4096 * 4096) - (Symbols.Ubsan.Sec.s_data / 4096 * 4096))%Z)%N.  Proof. reflexivity. Qed.

Lemma useg0_perms : seg_perms useg0 = "r--"%string. Proof. reflexivity. Qed.
Lemma useg1_perms : seg_perms useg1 = "r-x"%string. Proof. reflexivity. Qed.
Lemma useg2_perms : seg_perms useg2 = "rw-"%string. Proof. reflexivity. Qed.
Lemma useg3_perms : seg_perms useg3 = "rw-"%string. Proof. reflexivity. Qed.

(** The records, field by field. *)
Lemma useg0_rec : useg0 =
  {| seg_base := 0x10000%N; seg_size := 0x5000%N; seg_perms := "r--"%string; seg_bytes := [ubytes0]; seg_kind := SegLoader |}.
Proof. reflexivity. Qed.
Lemma useg1_rec : useg1 =
  {| seg_base := (symaddr (Symbols.Ubsan.Sec.s_text / 4096 * 4096)%Z)%N; seg_size := (symaddr ((Symbols.Ubsan.Sec.s_init_array / 4096 * 4096) - (Symbols.Ubsan.Sec.s_text / 4096 * 4096))%Z)%N; seg_perms := "r-x"%string; seg_bytes := [ubytes1]; seg_kind := SegLoader |}.
Proof. reflexivity. Qed.
Lemma useg2_rec : useg2 =
  {| seg_base := (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z)%N; seg_size := 0x1000%N; seg_perms := "rw-"%string; seg_bytes := [ubytes2]; seg_kind := SegLoader |}.
Proof. reflexivity. Qed.
Lemma useg3_rec : useg3 =
  {| seg_base := (symaddr (Symbols.Ubsan.Sec.s_data / 4096 * 4096)%Z)%N; seg_size := (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss + 4095) / 4096 * 4096) - (Symbols.Ubsan.Sec.s_data / 4096 * 4096))%Z)%N; seg_perms := "rw-"%string; seg_bytes := [ubytes3]; seg_kind := SegLoader |}.
Proof. reflexivity. Qed.

(** The image's start and end. *)
Definition u_img_lo : Z := 0x10000.
Definition u_img_hi : Z := 0x40000.
