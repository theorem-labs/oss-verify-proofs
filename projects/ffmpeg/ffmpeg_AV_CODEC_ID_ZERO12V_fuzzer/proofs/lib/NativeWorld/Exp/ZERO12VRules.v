(* SPDX-License-Identifier: MIT *)
(* Promoted 2026-11-17 from experiments/harness-structures/exp3-zero12v-callrule (Experiment/TDecDefs.v; RESULT.md
   section 8 describes the rules).  The comment below is the experiment's first-round text; the current rules are
   DEC_OUTCOMES (five outcomes of decode_frame), R_rsu2, R_mvref, R_crop, collected in RULES.  Computation only.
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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRulesBase.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvJCDefs ZERO12VRulesBase.
Import ListNotations.
Open Scope Z_scope.

(* the new atoms, from k + KSTEP; the counter after the call is k + 2 KSTEP *)
Definition aD (k : nat) (i : nat) : nat := (k + KSTEP + i)%nat.            (* data blocks, i = 0..2 *)
Definition aS (k : nat) (i : nat) : nat := (k + KSTEP + 3 + i)%nat.        (* their sizes *)
Definition aL (k : nat) (i : nat) : nat := (k + KSTEP + 6 + i)%nat.        (* linesizes *)
Definition aB (k : nat) (i : nat) : nat := (k + KSTEP + 9 + i)%nat.        (* AVBuffer blocks *)
Definition aR (k : nat) (i : nat) : nat := (k + KSTEP + 12 + i)%nat.       (* AVBufferRef blocks *)
Definition aF (k : nat) : nat := (k + KSTEP + 15)%nat.                     (* the refstruct block *)
Definition P (n : nat) : sv := SOff n 0.

Definition aX (k : nat) (i : nat) : nat := (k + KSTEP + 16 + i)%nat.       (* fresh field values, i = 0..11 *)
(* SUCCESS, packet not DISCARD: frame->flags is unchanged (ff_decode_frame_props_from_pkt only ORs in DISCARD);
   the DISCARD sub-outcome (flags | 4) is a separate outcome.
   W: the AVFrame fields the success path writes (ff_get_buffer, ff_decode_frame_props(_from_pkt), fill_frame_props,
   fuzz_get_buffer2, ff_attach_decode_data, the decoder): (offset, length).  All other fields are unchanged. *)
(* exp8: the short path through av_log needs about 8336 bytes of stack; 8448 covers every outcome *)
Definition TDEC_STK2 : Z := 8448.
Definition FRAME_W : list (Z * Z) :=
  [(0, 64); (64, 32); (96, 8); (104, 4); (108, 4); (116, 4); (124, 8); (136, 8); (168, 8); (184, 64);
   (280, 4); (284, 4); (288, 4); (292, 4); (296, 4); (376, 8); (408, 8); (416, 4)].
(* the success post's frame fields.  Values marked (gb) come from ff_get_buffer's post: data/linesize/buf/
   extended_data from fuzz_get_buffer2, private_ref from ff_attach_decode_data, width/height/format/colour/alpha/sar
   from ff_get_buffer + fill_frame_props (= the context's values, the frame being unreferenced at entry), pts and
   duration from ff_decode_frame_props_from_pkt (= avci->last_pkt_props's); opaque (pkt->opaque under COPY_OPAQUE)
   is the only fresh value. *)
Definition FRAME_POST (k : nat) (frame : sv) (w h : sv) (cprops : list (Z * msize * sv)) : list (Z * msize * sv) :=
  [(0, SZ8, P (aD k 0)); (8, SZ8, P (aD k 1)); (16, SZ8, P (aD k 2)); (24, SZ8, SLit 0); (32, SZ8, SLit 0);
   (40, SZ8, SLit 0); (48, SZ8, SLit 0); (56, SZ8, SLit 0);
   (64, SZ4, P (aL k 0)); (68, SZ4, P (aL k 1)); (72, SZ4, P (aL k 2)); (76, SZ4, SLit 0); (80, SZ4, SLit 0);
   (84, SZ4, SLit 0); (88, SZ4, SLit 0); (92, SZ4, SLit 0);
   (96, SZ8, frame); (104, SZ4, P (aX k 3)); (108, SZ4, P (aX k 4)); (116, SZ4, SLit 47); (168, SZ8, P (aX k 2));
   (184, SZ8, P (aR k 0)); (192, SZ8, P (aR k 1)); (200, SZ8, P (aR k 2)); (208, SZ8, SLit 0); (216, SZ8, SLit 0);
   (224, SZ8, SLit 0); (232, SZ8, SLit 0); (240, SZ8, SLit 0);
   (376, SZ8, SOff (aF k) 32)] ++ cprops.
Fixpoint havocs (rs : smem) (b : option nat) (base : Z) (l : list (Z * Z)) : smem :=
  match l with [] => rs | (o, n) :: t => havocs (havoc rs b (base + o) n) b base t end.
Definition buf_regions (k : nat) : smem :=
  flat_map (fun i =>
    [YP09.mkRegion (Some (aB k i)) 0 48 0 48
       [mkChunk 0 (CVal 8 (P (aD k i))); mkChunk 8 (CVal 8 (P (aS k i))); mkChunk 16 (CVal 4 (SLit 1));
        mkChunk 20 (CVal 4 (SLit 0)); mkChunk 24 (CVal 8 (SLit AV_BUFFER_DEFAULT_FREE)); mkChunk 32 (CVal 8 (SLit 0));
        mkChunk 40 (CVal 4 (SLit 0)); mkChunk 44 (CVal 4 (SLit 0))];
     YP09.mkRegion (Some (aR k i)) 0 24 0 24
       [mkChunk 0 (CVal 8 (P (aB k i))); mkChunk 8 (CVal 8 (P (aD k i))); mkChunk 16 (CVal 8 (P (aS k i)))]])
    [0; 1; 2]%nat ++
  [YP09.mkRegion (Some (aF k)) 0 72 0 72
     [mkChunk 0 (CVal 8 (SLit 1)); mkChunk 8 (CVal 8 (SLit 0)); mkChunk 16 (CVal 8 (SLit DECODE_DATA_FREE));
      mkChunk 24 (CVal 8 (SLit AV_FREE)); mkChunk 32 (CZero 40)]].
Definition new_gs (k : nat) : list (nat * sv) :=
  [(aF k, SLit 72)] ++
  flat_map (fun i => [(aR k i, SLit 24); (aB k i, SLit 48); (aD k i, P (aS k i))]) [0; 1; 2]%nat.
Definition blkF : afact := mkAF 4096 CEIL_MAX 4.
Definition new_atoms (k : nat) : list (nat * afact) :=
  flat_map (fun i => [(aD k i, blkF); (aB k i, blkF); (aR k i, blkF);
                      (aS k i, mkAF 1 (2 ^ 31) 0); (aL k i, mkAF 1 (2 ^ 31) 0)]) [0; 1; 2]%nat ++ [(aF k, blkF)] ++
  [(aX k 3, mkAF 1 (2 ^ 31 - 1) 0); (aX k 4, mkAF 1 (2 ^ 31 - 1) 0)] ++
  map (fun i => (aX k i, mkAF 0 (2 ^ 64 - 1) 0)) [0; 1; 2; 5; 6; 7; 8; 9; 10]%nat.

(* a value of n bytes at o: an exact value chunk of at least n bytes, or a zero chunk covering [o, o + n) *)
Definition is_valn (o n : Z) (c : chunk) : bool :=
  ((c_off c =? o) && match c_val c with CVal w _ => (n <=? Z.of_N w) && (w <=? 8)%N | _ => false end) ||
  match c_val c with CZero l => (c_off c <=? o) && (o + n <=? c_off c + l) | _ => false end.
Fixpoint val_atn (rs : smem) (b : option nat) (o n : Z) : option sv :=
  match rs with
  | [] => None
  | r :: t => if obase_eqb (r_base r) b then
                match List.find (is_valn o n) (r_chunks r) with Some c => Some (val_of c) | None => val_atn t b o n end
              else val_atn t b o n
  end.
Definition msz (z : msize) : Z := match z with SZ1 => 1 | SZ2 => 2 | SZ4 => 4 | SZ8 => 8 end.
Definition lookups (rs : smem) (l : list (option nat * Z * Z * msize)) : option (list (Z * msize * sv)) :=
  fold_right (fun x acc => let '(b, o, fo, z) := x in
    match val_atn rs b o (msz z), acc with Some v, Some t => Some ((fo, z, v) :: t) | _, _ => None end) (Some []) l.
(* disc = false: the packet is not DISCARD, frame->flags unchanged; disc = true: flags | AV_FRAME_FLAG_DISCARD *)
Definition tdec_post (disc : bool) (ss : sstate) (ra : Z) (k : nat) : option (sstate * list (nat * sv)) :=
  match sv_ptr (sr_get (ss_regs ss) 10), sv_ptr (sr_get (ss_regs ss) 11), sv_ptr (sr_get (ss_regs ss) 12),
        sv_ptr (sr_get (ss_regs ss) 13), sp_of (sr_get (ss_regs ss) 2) with
  | Some (bc, oc), Some (bF, oF), Some (bg, og), Some (bp, op), Some sp =>
    match val_at (ss_mem ss) bp (op + 32), val_at (ss_mem ss) bc (oc + 112), val_at (ss_mem ss) bc (oc + 116),
          val_at (ss_mem ss) bc (oc + 40), val_at (ss_mem ss) bF (oF + 276) with
    | Some sz, Some w, Some h, Some avci, Some fl =>
      match sv_ptr avci with
      | Some (bi, oi) =>
        match val_at (ss_mem ss) bi (oi + 56) with
        | Some lpp =>
          match sv_ptr lpp with
          | Some (bl, ol) =>
            match lookups (ss_mem ss)
                    [(bc, oc + 156, 280, SZ4); (bc, oc + 144, 284, SZ4); (bc, oc + 148, 288, SZ4); (bc, oc + 152, 292, SZ4);
                     (bc, oc + 160, 296, SZ4); (bc, oc + 860, 416, SZ4); (bc, oc + 128, 124, SZ8);
                     (bl, ol + 8, 136, SZ8); (bl, ol + 64, 408, SZ8)] with
            | Some cprops =>
              let flv := if disc then match fl with SLit z => SLit (Z.lor z 4) | _ => SAlu Instr.ALU_OR fl (SLit 4) end else fl in
              let m0 := map snd (precall DKEEP sp TDEC_STK2 (ss_mem ss)) in
              let m1 := havocs (havoc m0 None ALLOC_PIXELS 8) bF oF (FRAME_W ++ [(276, 4)]) in
              match sstore m1 bg og SZ4 (SLit 1) with
              | Some m2 =>
                match stores m2 bF (map (fun x => let '(o, z, v) := x in (oF + o, z, v))
                                   (FRAME_POST k (sr_get (ss_regs ss) 11) w h ((276, SZ4, flv) :: cprops))) with
                | Some m3 =>
                  match sstore m3 bc (oc + 140) SZ4 (SLit 47) with
                  | Some m4 =>
                    let G := ss_facts ss in
                    let G' := mkFacts (new_atoms k ++ f_atoms G) (f_conds G) (f_alias G) in
                    let a0 := s_ext2 G true 32 sz in
                    Some (mkSST ra (sr_sets (ss_regs ss) ((10%bv, a0) :: junk_upd k CSNA)) (ss_fregs ss) (m4 ++ buf_regions k) None G',
                          new_gs k)
                  | None => None end
                | None => None end
              | None => None end
            | None => None end
          | None => None end
        | None => None end
      | None => None end
    | _, _, _, _, _ => None end
  | _, _, _, _, _ => None
  end.
(* ---------- the y216_pre adapter (exp8 bridge point 5) ----------
   The clauses of Exp7.Y216Spec.y216_pre that are about where the arguments live, checked on the symbolic call state:
   avctx (a0), the frame (a1) and the packet (a3) point into live ghost blocks (in_blk; the cells lie in user blocks,
   not allocator metadata), the packet's data pointer (pkt + 24) points into a live ghost block, these four blocks are
   pairwise distinct (the disjointness clauses), and got_frame (a2) is a stack cell (above the allocator ceiling).
   st_init_done is part of InvL.  NOT checked, because the harness state does not give it: y216_pre's
   0 <= width, height <= 16384 (the fuzzer sets them from the input; avcodec_open2 only bounds w*h); exp7's contract
   must drop or weaken that clause (README, P2f_decode). *)
Definition in_gs (b : nat) (gs : list (nat * sv)) : bool := existsb (fun p => Nat.eqb (fst p) b) gs.
Definition y216_adapter_ok (ss : sstate) (gs : list (nat * sv)) : bool :=
  match sv_ptr (sr_get (ss_regs ss) 10), sv_ptr (sr_get (ss_regs ss) 11), sv_ptr (sr_get (ss_regs ss) 12),
        sv_ptr (sr_get (ss_regs ss) 13) with
  | Some (Some c, _), Some (Some f, _), Some (Some 0%nat, _), Some (Some p, op) =>
    in_gs c gs && in_gs f gs && in_gs p gs &&
    negb (Nat.eqb c f) && negb (Nat.eqb c p) && negb (Nat.eqb f p) &&
    match val_atn (ss_mem ss) (Some p) (op + 24) 8 with
    | Some (SOff d _) => in_gs d gs && negb (Nat.eqb d c) && negb (Nat.eqb d f) && negb (Nat.eqb d p)
    | _ => false end
  | _, _, _, _ => false
  end.

Definition R_tdec (disc : bool) : srule2 :=
  MkRule2 TDEC_PC (fun ss gs ra k => (ss_pc ss =? TDEC_PC) && y216_adapter_ok ss gs && match tdec_post disc ss ra k with Some _ => true | None => false end)
    (fun ss ra k => match tdec_post disc ss ra k with Some (s, _) => s | None => ss end)
    (fun ss k gs => match tdec_post disc ss 0 k with Some (_, g) => g ++ gs | None => gs end)
    (fun k => (k + 2 * KSTEP)%nat) (fun _ => None).

(* ---------- the FAILURE outcomes (1: short packet, AVERROR(EINVAL); 2: ff_get_buffer failure, negative) ---------- *)
(* a0 is a negative int (sign-extended: [2^64 - 2^31, 2^64 - 1]); *got_frame stays 0; no block is allocated or left;
   the frame is havocked except that it holds the unreferenced defaults the post-call code reads; alloc_pixels and
   avctx->sw_pix_fmt havocked; caller-saved registers and the callee's stack havocked. *)
(* failure: the frame is the pre-call frame (outcome 1) or the unreferenced defaults (outcome 2, after
   ff_get_buffer's av_frame_unref); they differ only in pict_type and flags, which decode_simple_internal set before
   the call: those two are havocked, everything else is unchanged *)
(* failure outcomes: ret is the literal r; frame untouched (outcome 1, short packet) or back to the unreferenced
   defaults (outcome 2: pict_type = 0 (AV_PICTURE_TYPE_NONE), flags = 0, everything else already default) *)
(* the 4-byte cell at o holds 0 (a CVal chunk of SLit 0 starting there, or a zero chunk covering it) *)
Definition val_at4z (rs : smem) (b : option nat) (o : Z) : bool :=
  existsb (fun r => obase_eqb (r_base r) b &&
    existsb (fun c => match c_val c with
                      | CVal w (SLit 0) => (c_off c =? o) && (4 <=? w)%N
                      | CZero l => (c_off c <=? o) && (o + 4 <=? c_off c + l)
                      | _ => false end) (r_chunks r)) rs.
Definition tfail_post (r : Z) (reset : bool) (ss : sstate) (ra : Z) (k : nat) : option sstate :=
  match sv_ptr (sr_get (ss_regs ss) 10), sv_ptr (sr_get (ss_regs ss) 11), sv_ptr (sr_get (ss_regs ss) 12),
        sp_of (sr_get (ss_regs ss) 2) with
  | Some (bc, oc), Some (bF, oF), Some (bg, og), Some sp =>
      let m0 := map snd (precall DKEEP sp TDEC_STK2 (ss_mem ss)) in
      (* outcome 1 (short packet) touches neither alloc_pixels nor avctx->sw_pix_fmt; outcome 2 may have changed both *)
      let m1 := if reset then havoc (havoc m0 None ALLOC_PIXELS 8) bc (oc + 140) 4 else m0 in
      let fr := if reset then [(oF + 120, SZ4, SLit 0); (oF + 276, SZ4, SLit 0)] else [] in
      (* *got_frame is not written on the failure paths: it must already be 0 (decode_simple_internal zeroes it) *)
      match val_at4z (ss_mem ss) bg og with
      | true =>
        match stores m1 bF fr with
        | Some m3 => Some (mkSST ra (sr_sets (ss_regs ss) ((10%bv, SLit r) :: junk_upd k CSNA)) (ss_fregs ss) m3 None (ss_facts ss))
        | None => None end
      | false => None end
  | _, _, _, _ => None
  end.
Definition R_tfail (r : Z) (reset : bool) : srule2 :=
  MkRule2 TDEC_PC (fun ss gs ra k => (ss_pc ss =? TDEC_PC) && y216_adapter_ok ss gs && match tfail_post r reset ss ra k with Some _ => true | None => false end)
    (fun ss ra k => match tfail_post r reset ss ra k with Some s => s | None => ss end)
    (fun ss k gs => gs) (fun k => (k + 2 * KSTEP)%nat) (fun _ => None).

(* the decode contract's five outcomes, one table entry *)
Definition DEC_OUTCOMES : list srule2 :=
  [R_tfail (-22) false; R_tfail (-22) true; R_tfail (-12) true; R_tdec false; R_tdec true].

(* R_rsu with a NULL field also recognised when its 8 bytes are two zero chunks of 4 (as get_frame_defaults leaves them) *)
Definition zero_at (rs : smem) (b : option nat) (o n : Z) : bool :=
  existsb (fun r => obase_eqb (r_base r) b && existsb (fun c => match c_val c with
     | CZero l => (c_off c <=? o) && (o + n <=? c_off c + l) | CVal w (SLit 0) => (c_off c =? o) && (Z.of_N w =? n) | _ => false end) (r_chunks r)) rs.
Definition zero8 (rs : smem) (b : option nat) (o : Z) : bool := zero_at rs b o 8 || (zero_at rs b o 4 && zero_at rs b (o + 4) 4).
Definition rsu_post2 (ss : sstate) (ra : Z) (k : nat) : option (sstate * option nat) :=
  match sv_ptr (sr_get (ss_regs ss) 10), sp_of (sr_get (ss_regs ss) 2) with
  | Some (bo, oo), Some sp =>
    match (if zero8 (ss_mem ss) bo oo then Some (SLit 0) else val_at (ss_mem ss) bo oo) with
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
Definition rsu_check2 (ss : sstate) (gs : list (nat * sv)) (ra : Z) (k : nat) : bool :=
  (ss_pc ss =? RSU_PC) &&
  match rsu_post2 ss ra k with
  | Some (_, None) => true
  | Some (_, Some f) => match gs_size gs f with Some (SLit 72) => true | _ => false end
  | None => false end.
Definition R_rsu2 : srule2 :=
  MkRule2 RSU_PC rsu_check2
    (fun ss ra k => match rsu_post2 ss ra k with Some (s, _) => s | None => ss end)
    (fun ss k gs => match rsu_post2 ss 0 k with Some (_, Some f) => List.filter (fun p => negb (Nat.eqb (fst p) f)) gs | _ => gs end)
    (fun k => (k + KSTEP)%nat) (fun _ => None).

(* ---------- av_frame_move_ref (structure E1) ---------- *)
(* av_frame_move_ref(dst, src) at 0x9a970: *dst = *src (424 bytes); if src->extended_data == src->data then
   dst->extended_data = dst->data; src := get_frame_defaults.  Footprint: the two AVFrame structs, the callee's stack.
   Symbolically: the chunks lying inside src's 424 bytes are copied, shifted, into dst (bytes src does not describe stay
   undescribed in dst); src becomes zeroes plus the defaults get_frame_defaults stores. *)
Definition MVREF_PC : Z := CA_export_av_frame_move_ref.
Definition in_struct (o : Z) (c : chunk) : bool := (o <=? c_off c) && (c_off c + c_len c <=? o + 424).
Definition covers (b : option nat) (o : Z) (r : YP09.region) : bool :=
  obase_eqb (r_base r) b && (r_wlo r <=? o) && (o + 424 <=? r_whi r).
Definition NOPTS : Z := -9223372036854775808.
Definition FRAME_DEFAULTS (self : sv) : list (Z * msize * sv) :=
  [(96, SZ8, self); (116, SZ4, SLit (-1)); (124, SZ4, SLit 0); (128, SZ4, SLit 1); (304, SZ8, SLit NOPTS);
   (136, SZ8, SLit NOPTS); (144, SZ8, SLit NOPTS); (152, SZ8, SLit (2 ^ 32)); (276, SZ4, SLit 0);
   (280, SZ8, SLit (2 ^ 33)); (288, SZ8, SLit (2 ^ 33 + 2)); (296, SZ4, SLit 0); (408, SZ8, SLit 0); (416, SZ4, SLit 0)].
Definition mv_post (ss : sstate) (ra : Z) (k : nat) : option sstate :=
  match sv_ptr (sr_get (ss_regs ss) 10), sv_ptr (sr_get (ss_regs ss) 11), sp_of (sr_get (ss_regs ss) 2) with
  | Some (Some bd, od), Some (Some bs, os), Some sp =>
    if Nat.eqb bd bs then None else
    let m0 := map snd (precall DKEEP sp 512 (ss_mem ss)) in
    match List.find (covers (Some bs) os) m0, List.find (covers (Some bd) od) m0 with
    | Some rsrc, Some _ =>
      let moved := map (fun c => mkChunk (c_off c - os + od) (c_val c)) (List.filter (in_struct os) (r_chunks rsrc)) in
      let selfext := match val_at (ss_mem ss) (Some bs) (os + 96) with Some (SOff b o) => Nat.eqb b bs && (o =? os) | _ => false end in
      let m1 := map (fun r => if covers (Some bd) od r then
                                YP09.mkRegion (r_base r) (r_lo r) (r_hi r) (r_wlo r) (r_whi r) (moved ++ YP09.cut_chunks (r_chunks r) od 424)
                              else if covers (Some bs) os r then
                                YP09.mkRegion (r_base r) (r_lo r) (r_hi r) (r_wlo r) (r_whi r) (mkChunk os (CZero 424) :: YP09.cut_chunks (r_chunks r) os 424)
                              else r) m0 in
      let m2 := if selfext then match sstore m1 (Some bd) (od + 96) SZ8 (SOff bd od) with Some m => Some m | None => None end else Some m1 in
      match m2 with
      | Some m2' =>
        match stores m2' (Some bs) (map (fun x => let '(o, z, v) := x in (os + o, z, v)) (FRAME_DEFAULTS (SOff bs os))) with
        | Some m3 => Some (mkSST ra (sr_sets (ss_regs ss) (junk_upd k CSNA)) (ss_fregs ss) m3 None (ss_facts ss))
        | None => None end
      | None => None end
    | _, _ => None end
  | _, _, _ => None
  end.
Definition R_mvref : srule2 :=
  MkRule2 MVREF_PC (fun ss gs ra k => (ss_pc ss =? MVREF_PC) && match mv_post ss ra k with Some _ => true | None => false end)
    (fun ss ra k => match mv_post ss ra k with Some s => s | None => ss end)
    (fun ss k gs => gs) (fun k => (k + KSTEP)%nat) (fun _ => None).

(* ---------- av_frame_apply_cropping (structure E1) ---------- *)
(* av_frame_apply_cropping(frame, flags) at 0x9aab0 with all four crop fields 0 and width, height >= 1: returns 0,
   frame unchanged (offsets are 0, the data pointers move by 0, width/height lose 0, crops stay 0). *)
Definition CROP_PC : Z := CA_export_av_frame_apply_cropping.
Fixpoint atom_lo (l : list (nat * afact)) (a : nat) : Z :=
  match l with [] => 0 | (b, f) :: t => if Nat.eqb a b then af_lo f else atom_lo t a end.
Definition pos_val (G : facts) (v : sv) : bool :=
  match v with SLit z => (1 <=? z) && (z <? 2 ^ 31) | SOff a 0 => 1 <=? atom_lo (f_atoms G) a | _ => false end.
Definition crop_post (ss : sstate) (ra : Z) (k : nat) : option sstate :=
  match sv_ptr (sr_get (ss_regs ss) 10), sp_of (sr_get (ss_regs ss) 2) with
  | Some (bF, oF), Some sp =>
    if zero8 (ss_mem ss) bF (oF + 344) && zero8 (ss_mem ss) bF (oF + 352) && zero8 (ss_mem ss) bF (oF + 360) &&
       zero8 (ss_mem ss) bF (oF + 368) &&
       match val_atn (ss_mem ss) bF (oF + 104) 4, val_atn (ss_mem ss) bF (oF + 108) 4 with
       | Some w, Some h => pos_val (ss_facts ss) w && pos_val (ss_facts ss) h | _, _ => false end
    then Some (mkSST ra (sr_sets (ss_regs ss) ((10%bv, SLit 0) :: junk_upd k CSNA)) (ss_fregs ss)
                     (map snd (precall DKEEP sp 512 (ss_mem ss))) None (ss_facts ss))
    else None
  | _, _ => None
  end.
Definition R_crop : srule2 :=
  MkRule2 CROP_PC (fun ss gs ra k => (ss_pc ss =? CROP_PC) && match crop_post ss ra k with Some _ => true | None => false end)
    (fun ss ra k => match crop_post ss ra k with Some s => s | None => ss end)
    (fun ss k gs => gs) (fun k => (k + KSTEP)%nat) (fun _ => None).
Definition RULES : list (list srule2) := [DEC_OUTCOMES; [R_rsu2]; [R_mvref]; [R_crop]].

End NativeWorldImage.
