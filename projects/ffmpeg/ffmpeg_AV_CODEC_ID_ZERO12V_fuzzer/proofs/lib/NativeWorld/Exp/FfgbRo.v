(* SPDX-License-Identifier: MIT *)
(** Image ranges needed by ff_get_buffer and its callees. The GOT slots
    contain ff_sd_global_map and av_buffer_default_free in this binary. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vHarness AllocationSites.
From Stdlib Require Import ZArith List.
Import ListNotations.
Open Scope Z_scope.
Definition FFGB_DESC47 : Z := CA_export_av_pix_fmt_descriptors_p1490.
Definition FFGB_ALJT47 : Z := CA_align_jt47.
Definition FFGB_DECODER : Z := CA_export_ff_zero12v_decoder.
Definition FFGB_RO : list (Z * Z) :=
  [(FFGB_DESC47, 112); (FFGB_DECODER, 192);
   (CA_ff_sd_global_map_got, 8); (CA_buffer_default_free_got, 8)].
(* entry points of ff_get_buffer's callees (symbol fact): the codec-side premise statements name them through these *)
Definition FFGB_CHECK_SIZE2 : Z := CA_export_av_image_check_size2.    (* av_image_check_size2 *)
Definition FFGB_FRAME_PROPS : Z := CA_export_ff_decode_frame_props.    (* ff_decode_frame_props *)
Definition FFGB_COUNT_PLANES : Z := CA_export_av_pix_fmt_count_planes.   (* av_pix_fmt_count_planes *)
Definition FFGB_RS_UNREF : Z := CA_export_av_refstruct_unref.       (* av_refstruct_unref *)
Definition FFGB_RS_ALLOC : Z := CA_export_av_refstruct_alloc_ext_c.       (* av_refstruct_alloc_ext_c *)
Definition FFGB_FRAME_UNREF : Z := CA_export_av_frame_unref.    (* av_frame_unref *)
(* the two av_log format strings of ff_get_buffer's EINVAL exit (.rodata) *)
Definition FFGB_FMT_INVALID : Z := CA_ffgb_fmt_invalid.    (* "video_get_buffer: image parameters invalid\n" *)
Definition FFGB_FMT_FAILED : Z := CA_ffgb_fmt_failed.     (* "get_buffer() failed\n" *)
