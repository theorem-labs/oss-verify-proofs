(* SPDX-License-Identifier: MIT *)
(* Promoted 2026-11-17 from experiments/harness-structures/exp3-zero12v-callrule (Experiment/TBase.v).  Change on
   promotion: rsu_hdr_ok also requires the FrameDecodeData hooks post_process (f+48) and hwaccel_priv_free (f+64) to
   be NULL, which the rule's post assumes.  Computation only: constants, symbolic-memory helpers and the av_refstruct_unref contract rule (E1).
   The call rule for ZERO12V's decode callback decode_frame (0x94ec8), reached by jalr a4 at 0x95a44 in
   ff_decode_receive_frame_internal (ra 0x95a48).  SUCCESS OUTCOME of the contract (outcome 3): the decoder returns
   avpkt->size, sets *got_frame = 1, and the AVFrame now references ten fresh blocks:
     for each plane i in 0..2 (YUV422P16): a data block d_i of size s_i (contents unconstrained, no region), its
     AVBuffer b_i (48 bytes: data d_i, size s_i, refcount 1, free = av_buffer_default_free, opaque 0, flags 0) and
     its AVBufferRef r_i (24 bytes: buffer b_i, data d_i, size s_i);
     one refstruct block f (72 bytes: RefCount {refcount 1, opaque 0, free_cb decode_data_free, free av_free} then a
     zeroed FrameDecodeData); frame->private_ref = f + 32.
   Frame fields after the call: the whole 424-byte AVFrame is HAVOCKED except the fields listed in FRAME_POST below
   (data[], linesize[], extended_data, width, height, format, buf[], extended_buf, nb_extended_buf, side_data,
   nb_side_data, metadata, opaque_ref, hw_frames_ctx, private_ref, ch_layout).
   Other footprint: avctx->sw_pix_fmt := avctx->pix_fmt (47), the alloc_pixels global (havocked), the callee's stack
   (TDEC_STK bytes below sp), caller-saved registers.  Ghost heap: the ten blocks are prepended to gs.
   The fields NOT listed are havocked: what the post-call walk then fails to load is exactly the list of post facts
   the harness consumes (reported in RESULT.md).  This rule's soundness (srule2L_ok R_tdec) is an explicit
   hypothesis: it would follow from the scontract S_y216_success (stated in RESULT.md) and a multi-allocation site
   lemma that does not exist yet. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvJCDefs.
Import ListNotations.
Open Scope Z_scope.

Definition TDEC_PC : Z := CA_export_avcodec_find_encoder_p8.
Definition TDEC_STK : Z := 4096.
Definition AV_BUFFER_DEFAULT_FREE : Z := CA_export_av_buffer_default_free.
Definition DECODE_DATA_FREE : Z := CA_export_decode_data_free.
Definition AV_FREE : Z := CA_export_av_free.
Definition ALLOC_PIXELS : Z := CA_export_alloc_pixels.
Definition CSNA : list reg := [1;5;6;7;11;12;13;14;15;16;17;28;29;30;31]%bv.

Definition sv_ptr (v : sv) : option (option nat * Z) :=
  match v with SOff b o => Some (Some b, o) | SLit a => Some (None, a) | _ => None end.
(* an exact value chunk at o, or a zero chunk covering [o, o + 8) *)
Definition is_val (o : Z) (c : chunk) : bool :=
  ((c_off c =? o) && match c_val c with CVal w _ => (4 <=? w)%N && (w <=? 8)%N | _ => false end) ||
  match c_val c with CZero l => (c_off c <=? o) && (o + 8 <=? c_off c + l) | _ => false end.
Definition val_of (c : chunk) : sv := match c_val c with CVal _ v => v | _ => SLit 0 end.
Fixpoint val_at (rs : smem) (b : option nat) (o : Z) : option sv :=
  match rs with
  | [] => None
  | r :: t => if obase_eqb (r_base r) b then
                match List.find (is_val o) (r_chunks r) with Some c => Some (val_of c) | None => val_at t b o end
              else val_at t b o
  end.
(* cut every chunk overlapping [o, o + n) in the regions with base b (havoc) *)
Definition havoc (rs : smem) (b : option nat) (o n : Z) : smem :=
  map (fun r => if obase_eqb (r_base r) b then
                  YP09.mkRegion (r_base r) (r_lo r) (r_hi r) (r_wlo r) (r_whi r) (YP09.cut_chunks (r_chunks r) o n)
                else r) rs.
Fixpoint stores (rs : smem) (b : option nat) (l : list (Z * msize * sv)) : option smem :=
  match l with
  | [] => Some rs
  | (o, sz, v) :: t => match sstore rs b o sz v with Some rs' => stores rs' b t | None => None end
  end.

(* ---------- av_refstruct_unref (structure E1): the contract for the frame's FrameDecodeData reference ---------- *)
(* av_refstruct_unref(objp) at 0x9c608, a0 = objp.  If *objp is NULL: nothing.  If *objp = f + 32 where f is a live
   ghost block of 72 bytes whose RefCount header holds refcount 1, free_cb = decode_data_free, free = av_free and
   whose FrameDecodeData has NULL hooks: *objp := NULL, decode_data_free does nothing (hwaccel_priv_free NULL), the
   block is freed (ghost entry and region removed).  Footprint: the 8 bytes at objp, the block, the callee's stack. *)
Definition RSU_PC : Z := CA_export_av_refstruct_unref.
Definition RSU_STK : Z := 256.
Fixpoint gs_size (gs : list (nat * sv)) (a : nat) : option sv :=
  match gs with [] => None | (b, s) :: t => if Nat.eqb a b then Some s else gs_size t a end.
Definition rsu_hdr_ok (rs : smem) (f : nat) : bool :=
  match val_at rs (Some f) 0, val_at rs (Some f) 16, val_at rs (Some f) 24, val_at rs (Some f) 48, val_at rs (Some f) 64 with
  | Some (SLit 1), Some (SLit z1), Some (SLit z2), Some (SLit 0), Some (SLit 0) => (z1 =? DECODE_DATA_FREE) && (z2 =? AV_FREE)
  | _, _, _, _, _ => false
  end.
Definition rsu_post (ss : sstate) (ra : Z) (k : nat) : option (sstate * option nat) :=
  match sv_ptr (sr_get (ss_regs ss) 10), sp_of (sr_get (ss_regs ss) 2) with
  | Some (bo, oo), Some sp =>
    match val_at (ss_mem ss) bo oo with
    | Some (SLit 0) =>
      Some (mkSST ra (sr_sets (ss_regs ss) (junk_upd k CSNA)) (ss_fregs ss) (map snd (precall DKEEP sp RSU_STK (ss_mem ss))) None (ss_facts ss), None)
    | Some (SOff f 32) =>
        if rsu_hdr_ok (ss_mem ss) f then
          let m0 := List.filter (fun r => negb (obase_eqb (r_base r) (Some f))) (map snd (precall DKEEP sp RSU_STK (ss_mem ss))) in
          match sstore m0 bo oo SZ8 (SLit 0) with
          | Some m1 => Some (mkSST ra (sr_sets (ss_regs ss) (junk_upd k CSNA)) (ss_fregs ss) m1 None (ss_facts ss), Some f)
          | None => None end
        else None
    | _ => None end
  | _, _ => None
  end.
Definition rsu_check (ss : sstate) (gs : list (nat * sv)) (ra : Z) (k : nat) : bool :=
  (ss_pc ss =? RSU_PC) &&
  match rsu_post ss ra k with
  | Some (_, None) => true
  | Some (_, Some f) => match gs_size gs f with Some (SLit 72) => true | _ => false end
  | None => false end.
Definition R_rsu : srule2 :=
  MkRule2 RSU_PC rsu_check
    (fun ss ra k => match rsu_post ss ra k with Some (s, _) => s | None => ss end)
    (fun ss k gs => match rsu_post ss 0 k with Some (_, Some f) => List.filter (fun p => negb (Nat.eqb (fst p) f)) gs | _ => gs end)
    (fun k => (k + KSTEP)%nat) (fun _ => None).
Definition RULES_PROBE : list (list srule2) := [[R_rsu]].

End NativeWorldImage.
