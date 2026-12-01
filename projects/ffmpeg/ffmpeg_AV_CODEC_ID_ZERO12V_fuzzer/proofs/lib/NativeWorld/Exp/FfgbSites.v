(* SPDX-License-Identifier: MIT *)
(** Code addresses of the ZERO12V plain ELF used by the codec-side proofs of av_image_check_size2's refusal
    (Codec/GetBuffer/FgbCsNeg) and av_frame_unref on a defaulted frame (Codec/GetBuffer/FgbUnref): callee entries,
    return addresses and format-string addresses (symbol facts and engine-run facts of this binary). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vHarness.
From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* av_image_check_size2: the return addresses of its two av_log calls and their format strings (.rodata) *)
Definition CS_RA_INVALID : Z := CA_export_av_image_check_size2_p98.     (* after av_log(.., "Picture size %ux%u is invalid\n", ..) *)
Definition CS_FMT_INVALID : Z := CA_cs_fmt_invalid.
Definition CS_RA_MAXPIX : Z := CA_export_av_image_check_size2_pf0.      (* after av_log(.., "Picture size %ux%u exceeds ..", ..) *)
Definition CS_FMT_MAXPIX : Z := CA_cs_fmt_maxpix.

(* av_frame_unref's callees on a frame without references (their code is run with the caller) *)
Definition FU_SIDE_DATA_FREE : Z := CA_export_av_frame_side_data_free.  (* av_frame_side_data_free *)
Definition FU_BUFFER_UNREF : Z := CA_export_av_buffer_unref.    (* av_buffer_unref *)
Definition FU_FREEP : Z := CA_export_av_freep.           (* av_freep *)
Definition FU_AV_FREE : Z := CA_export_av_free.         (* av_free *)
Definition FU_FREE : Z := CA_export_free.           (* free *)
Definition FU_LIBC_FREE : Z := CA_export___libc_free.      (* __libc_free *)
Definition FU_DICT_FREE : Z := CA_export_av_dict_free.       (* av_dict_free *)
Definition FU_RS_UNREF : Z := CA_export_av_refstruct_unref.        (* av_refstruct_unref *)
Definition FU_CHL_UNINIT : Z := CA_export_av_channel_layout_uninit.      (* av_channel_layout_uninit *)
Definition FU_RA_MEMSET : Z := CA_export_av_frame_unref_pc4.       (* av_frame_unref's return address after get_frame_defaults' memset *)
Definition FU_RET : Z := CA_export_av_frame_unref_p12c.             (* av_frame_unref's ret *)

(* ff_decode_frame_props (FfgbRo.FFGB_FRAME_PROPS) and the callees run with it (Codec/GetBuffer/FgbProps) *)
Definition FP_FROM_PKT : Z := CA_export_ff_decode_frame_props_from_pkt.        (* ff_decode_frame_props_from_pkt *)
Definition FP_SD_MAP : Z := CA_export_side_data_map.          (* side_data_map *)
Definition FP_CHECK_SAR : Z := CA_export_av_image_check_sar.       (* av_image_check_sar *)
Definition FP_SD_GET : Z := CA_export_av_frame_side_data_get_c.          (* av_frame_side_data_get_c *)
Definition FP_PKT_SD_GET : Z := CA_export_av_packet_get_side_data.      (* av_packet_get_side_data *)
Definition FP_RET : Z := CA_export_ff_decode_frame_props_p18c.             (* ff_decode_frame_props's ret *)
Definition SD_GLOBAL_MAP : Z := CA_export_ff_sd_global_map.      (* ff_sd_global_map, 13 entries of 8 bytes (.rodata) *)

(* ff_get_buffer's success path (Codec/GetBuffer/FgbS): av_pix_fmt_desc_get, called by the inlined
   validate_avframe_allocation, run with the caller (10 instructions) *)
Definition FFGB_DESC_GET : Z := CA_export_av_pix_fmt_desc_get.      (* av_pix_fmt_desc_get *)
