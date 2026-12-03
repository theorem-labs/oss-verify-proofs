(** * ZL2C.RtROSegs — rt292's (the round-trip harness's original image's) four LOAD segments by POSITION
      (            ,           ; the shared crc32 walk,          )

    ImgOS.ReproOSegs (gzio's) for [SrcO_zlib_compress_roundtrip_full_fuzzer_repro]: every fact by conversion over its
    [loaded_segments], so a proof that names [rtseg0] .. [rtseg3] and [rtbytes0] .. [rtbytes3] builds in every world
    where that module is the original          or an alias of it.  The values (the pinned         ): r--         +
    0x5000, r-x         +        , rw-         + 0x1000, rw-         +        . NEW. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List String.
From Corelib Require PrimString.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.World Require SrcO_zlib_compress_roundtrip_full_fuzzer_repro.
Import ListNotations.
Import PrimString.PStringNotations.

Definition rtseg_none : Segment :=
  {| seg_base := 0%N; seg_size := 0%N; seg_perms := EmptyString; seg_bytes := []; seg_kind := SegLoader |}.

Definition rtseg0 : Segment := nth 0 SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments rtseg_none.
Definition rtseg1 : Segment := nth 1 SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments rtseg_none.
Definition rtseg2 : Segment := nth 2 SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments rtseg_none.
Definition rtseg3 : Segment := nth 3 SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments rtseg_none.

Lemma rtsegs_eq : SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments = [rtseg0; rtseg1; rtseg2; rtseg3].
Proof. reflexivity. Qed.

Definition rtbytes (s : Segment) : PrimString.string :=
  match seg_bytes s with c :: _ => c | [] => ""%pstring end.
Definition rtbytes0 : PrimString.string := rtbytes rtseg0.
Definition rtbytes1 : PrimString.string := rtbytes rtseg1.
Definition rtbytes2 : PrimString.string := rtbytes rtseg2.
Definition rtbytes3 : PrimString.string := rtbytes rtseg3.

Lemma rtseg0_bytes : seg_bytes rtseg0 = [rtbytes0]. Proof. reflexivity. Qed.
Lemma rtseg1_bytes : seg_bytes rtseg1 = [rtbytes1]. Proof. reflexivity. Qed.
Lemma rtseg2_bytes : seg_bytes rtseg2 = [rtbytes2]. Proof. reflexivity. Qed.
Lemma rtseg3_bytes : seg_bytes rtseg3 = [rtbytes3]. Proof. reflexivity. Qed.

Lemma rtseg0_rec : rtseg0 =
  {| seg_base := 0x10000%N; seg_size := 0x5000%N; seg_perms := "r--"%string; seg_bytes := [rtbytes0]; seg_kind := SegLoader |}.
Proof. reflexivity. Qed.
Lemma rtseg1_rec : rtseg1 =
  {| seg_base := (symaddr (Symbols.Plain.Sec.s_text / 4096 * 4096)%Z)%N; seg_size := (symaddr (Symbols.Plain.Sec.s_text / 4096 * 4096)%Z)%N; seg_perms := "r-x"%string; seg_bytes := [rtbytes1]; seg_kind := SegLoader |}.
Proof. reflexivity. Qed.
Lemma rtseg2_rec : rtseg2 =
  {| seg_base := (symaddr (Symbols.Plain.Sec.s_init_array / 4096 * 4096)%Z)%N; seg_size := 0x1000%N; seg_perms := "rw-"%string; seg_bytes := [rtbytes2]; seg_kind := SegLoader |}.
Proof. reflexivity. Qed.
Lemma rtseg3_rec : rtseg3 =
  {| seg_base := (symaddr (Symbols.Plain.Sec.s_data / 4096 * 4096)%Z)%N; seg_size := (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss + 4095) / 4096 * 4096) - (Symbols.Plain.Sec.s_data / 4096 * 4096))%Z)%N; seg_perms := "rw-"%string; seg_bytes := [rtbytes3]; seg_kind := SegLoader |}.
Proof. reflexivity. Qed.

Lemma rtsegs_rec : SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments =
  [ {| seg_base := 0x10000%N; seg_size := 0x5000%N; seg_perms := "r--"%string; seg_bytes := [rtbytes0]; seg_kind := SegLoader |};
    {| seg_base := (symaddr (Symbols.Plain.Sec.s_text / 4096 * 4096)%Z)%N; seg_size := (symaddr (Symbols.Plain.Sec.s_text / 4096 * 4096)%Z)%N; seg_perms := "r-x"%string; seg_bytes := [rtbytes1]; seg_kind := SegLoader |};
    {| seg_base := (symaddr (Symbols.Plain.Sec.s_init_array / 4096 * 4096)%Z)%N; seg_size := 0x1000%N; seg_perms := "rw-"%string; seg_bytes := [rtbytes2]; seg_kind := SegLoader |};
    {| seg_base := (symaddr (Symbols.Plain.Sec.s_data / 4096 * 4096)%Z)%N; seg_size := (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss + 4095) / 4096 * 4096) - (Symbols.Plain.Sec.s_data / 4096 * 4096))%Z)%N; seg_perms := "rw-"%string; seg_bytes := [rtbytes3]; seg_kind := SegLoader |} ].
Proof. reflexivity. Qed.
