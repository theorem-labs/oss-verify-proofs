(* SPDX-License-Identifier: MIT *)
(** Params: the per-format record of the canon and ffgb3 sets for zero12v: pix_fmt FMT, codec_id CODEC.
    The lemma pf_ok below checks the record's own arithmetic conditions (pf_okb). *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
Open Scope Z_scope.
Notation FMT := (47) (only parsing).
Notation CODEC := (198) (only parsing).
Notation WAK := (4) (only parsing).
Notation STEP := (2) (only parsing).
Notation CS := (1) (only parsing).
Notation VS := (0) (only parsing).
Notation PIXDESC := (CA_pixdesc_yuv422p16 + (FMT - 47) * 112) (only parsing).
Notation AL_JT := (CA_align_jt47 + (FMT - 47) * 4) (only parsing).
Definition pf : GbFmt.pixfmt := GbFmt.PF FMT (2 ^ WAK) 32 STEP STEP CS VS.
Lemma pf_ok : GbFmt.pf_okb pf = true. Proof. vm_compute. reflexivity. Qed.
