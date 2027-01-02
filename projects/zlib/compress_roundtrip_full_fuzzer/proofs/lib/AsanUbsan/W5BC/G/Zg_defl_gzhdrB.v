(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_defl_gzhdrB.v md5                                  *)
(*              (       , RT-both carry share): W5B/BOBB/Zg_defl_gzhdrB.v from live:BOBB/Zg_defl_gzhdrB.v, source md5                                  *)
(** * B.Zg_defl_gzhdrB: deflate()'s gzip header (GZIP_STATE, gzhead = Z_NULL) on gzio's patched both image, part 1
    (H-both B2, pc-deflate; the model is GzWA/WA_GzHdr's, the walk the both image's code: each put_byte with its
    UBSan pointer checks, here in the inverted polarity [bgeu / bnez .., +8; j trap])

    [defl_gzhdr1GB]: from the status chain (ZA_DEFL_CHAIN, status 57) through strm->adler = crc32(0, Z_NULL, 0) and
    the header's first eight bytes 1f 8b 08 00 00 00 00 00 to the XFL code (       , [DKGZ2B]).  Zg_defl_gzhdr2B has
    the rest. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_blocksA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.BOBGzCrcB.CrcB_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.GzCrcA.CrcB_wrap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
Local Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Local Ltac pbs ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.
(** the inverted UBSan check after the [snez / seqz / xor] of a put_byte: [bnez .., +8] is taken *)
Local Ltac gXT := rewrite xor_guard by lia; gT.

(** ** The model (GzW.DeflGzHdr's, as GzWA/WA_GzHdr restates it) *)

(** the XFL header byte *)
Definition gz_xfl (s : deflate_state) : Z :=
  if ds_level s =? 9 then 2
  else if (Z_HUFFMAN_ONLY <=? ds_strategy s) || (ds_level s <? 2) then 4 else 0.

Definition gzhdr_chain (s : deflate_state) : deflate_state :=
  let s := set_strm s (cset_adler (ds_strm s) crc32_init) in
  let s := put_byte s 31 in
  let s := put_byte s 139 in
  let s := put_byte s 8 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s (gz_xfl s) in
  let s := put_byte s OS_CODE in
  set_status s BUSY_STATE.

(** the same, flat: four field updates *)
Definition gzhdr_pb (s : deflate_state) : arr :=
  arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (ds_pending_buf s)
    (ds_pending s) (wrap8 31))
    (ds_pending s + 1) (wrap8 139))
    (ds_pending s + 1 + 1) (wrap8 8))
    (ds_pending s + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (gz_xfl s)))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 OS_CODE).

Definition gzhdr_st (s : deflate_state) : deflate_state :=
  set_status (set_pending (set_pending_buf (set_strm s (cset_adler (ds_strm s) crc32_init)) (gzhdr_pb s))
                          (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1))
             BUSY_STATE.

Lemma gzhdr_chain_st : forall s, gzhdr_chain s = gzhdr_st s.
Proof. intros s. destruct s. reflexivity. Qed.

Lemma gzip_header_eq : forall s,
  deflate_gzip_header s =
  (let s5 := flush_pending (gzhdr_st s) in
   if negb (ds_pending s5 =? 0) then (set_last_flush s5 (-1), Some Z_OK) else (s5, None)).
Proof.
  intros s. rewrite <- gzhdr_chain_st.
  unfold deflate_gzip_header, gzhdr_chain, gz_xfl. cbv zeta. reflexivity.
Qed.

(** The machine arm is walked in two halves, split before XFL (       ): [gzh8_st] is the state after adler = 0 and
    the first eight bytes; [gzhdr2_st] adds XFL, OS_CODE and BUSY_STATE to any state. *)
Definition gzh8_pb (s : deflate_state) : arr :=
  arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (ds_pending_buf s)
    (ds_pending s) (wrap8 31))
    (ds_pending s + 1) (wrap8 139))
    (ds_pending s + 1 + 1) (wrap8 8))
    (ds_pending s + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0).

Definition gzh8_st (s : deflate_state) : deflate_state :=
  set_pending (set_pending_buf (set_strm s (cset_adler (ds_strm s) crc32_init)) (gzh8_pb s))
              (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1).

Definition gzhdr2_st (s : deflate_state) : deflate_state :=
  set_status (set_pending (set_pending_buf s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (gz_xfl s)))
                                                       (ds_pending s + 1) (wrap8 OS_CODE)))
                          (ds_pending s + 1 + 1))
             BUSY_STATE.

Lemma gzhdr2_gzh8 : forall s, gzhdr2_st (gzh8_st s) = gzhdr_st s.
Proof. intros s. destruct s. reflexivity. Qed.

(** ** The machine arm *)

Definition ZB_GZH_XFL : Z := 0x8b4a4.

Section GZHDRGB.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

(** the XFL code (       ): a0 = &s->pending_buf, a5 its shadow; s0 = &s->pending, s3 = s, s5 = the shadow base;
    the frame's slot 128 holds &s->gzhead (junk to the rest of the arm) *)
Definition DKGZ2B (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y9 y11 y12 y13 y14 y16 y17 y18 y20 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m' : mem),
    DI Σ c X (spF L flush j0 j128) m' ->
    evt bosegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_As L + 16)) y11 y12 y13 y14
                         (wz (gsh (dl_As L + 16))) y16 y17 y18 (wz (dl_As L)) y20 (wz SHB) y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZB_GZH_XFL) fc None m' (seg_rom bosegs)).

Lemma defl_gzhdr1GB : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_status X = 57 -> ds_gzhead X = 0 -> 0 <= ds_pending X -> ds_pending X + 8 <= 4 * lbG ->
  DKGZ2B Σ c Q (gzh8_st X) ->
  DKC RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X EST GZH RP0 RP8 K2. unfold DKC, DKG. intros x20 x22 F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. pose proof (lag_zb _ _ _ _ _ LAY) as SEPzb.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPsb. pose proof (lag_Sb _ _ _ _ _ LAY) as SEPSb. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS.
  unfold apart, sh_apart in SEPSs, SEPzs, SEPzb, SEPsb, SEPSb, SEPzS.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof ST as ST0. open_DSTAGs ST. clear GA0 || idtac. open_pendGs Gpend. pose proof (lnag_pend _ LENS) as Lpend.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (unbox _ ROOM) as RM0.
  rewrite EST.
  unfold ZA_DEFL_CHAIN.
  zhide.
  (* status = 57: crc32(0L, Z_NULL, 0) *)
  zstep. zstep. zs. zstep. closed_br.
  zstep. zstep. zstep. zstep. zstep.
  call (W5B.GzCrcA.CrcB_wrap.crc32_null_specA RT AF Σ lo).
  1: assumption.
  1: (apply AM; assumption).
  1: (first [assumption| lia]).
  1: (rewrite EU256; assumption).
  1: (rewrite EU256; unfold W5B.BOBGzCrcB.CrcB_kit.ZB_CRC32Z_STACK; lia).
  1: (rewrite EU256; unfold USTACK_TOP in *; lia).
  1: reflexivity.
  name_mem m1.
  (*                      *) zstep.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                                       *) slT.
  (*                     *) zs.
  (*                      *) zstep.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                                       *) slT.
  (*                       *) zs.
  (*                      *) zstep.
  (*                                       *) slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                          *) gT.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                       *) gXT.
  (*                                       *) gT.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                                       *) slT.
  (*                  *) zstep.
  (*                     *) pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 31) ltac:(vm_compute; reflexivity).
  (*                      *) zstep.
  (*                                       *) slT.
  (*                       *) zs.
  (*                      *) zstep.
  (*                                       *) slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                          *) gT.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                       *) gXT.
  (*                                       *) gT.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                                       *) slT.
  (*                   *) zstep.
  (*                     *) pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 139) ltac:(vm_compute; reflexivity).
  (*                      *) zstep.
  (*                                       *) slT.
  (*                       *) zs.
  (*                      *) zstep.
  (*                                       *) slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                          *) gT.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                       *) gXT.
  (*                                       *) gT.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                                       *) slT.
  (*                 *) zstep.
  (*                     *) pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 8) ltac:(vm_compute; reflexivity).
  (*                       *) zs.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                                       *) slT.
  (* gzhead == Z_NULL *) rewrite GZH in GA.
  (*                     *) zs.
  (*                                       *) zstep. closed_br.
  (*                      *) zstep.
  (*                                       *) slT.
  (*                       *) zs.
  (*                      *) zstep.
  (*                                       *) slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                          *) gT.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                       *) gXT.
  (*                                       *) gT.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                                       *) slT.
  (*                       *) pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  (*                      *) zstep.
  (*                                       *) slT.
  (*                       *) zs.
  (*                      *) zstep.
  (*                                       *) slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                          *) gT.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                       *) gXT.
  (*                                       *) gT.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                                       *) slT.
  (*                       *) pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  (*                      *) zstep.
  (*                                       *) slT.
  (*                       *) zs.
  (*                      *) zstep.
  (*                                       *) slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                          *) gT.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                       *) gXT.
  (*                                       *) gT.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                                       *) slT.
  (*                       *) pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  (*                      *) zstep.
  (*                                       *) slT.
  (*                       *) zs.
  (*                      *) zstep.
  (*                                       *) slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                          *) gT.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                       *) gXT.
  (*                                       *) gT.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                                       *) slT.
  (*                       *) pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  (*                      *) zstep.
  (*                                       *) slT.
  (*                       *) zs.
  (*                      *) zstep.
  (*                                       *) slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                          *) gT.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                       *) gXT.
  (*                                       *) gT.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                                       *) slT.
  (*                       *) pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  name_mem mC.
  (* the state is gzh8_st X, at the XFL code *)
  unfold DKGZ2B in K2. eapply K2 with (j0 := j0) (j128 := le8 (wz (dl_As L + 56))).
  tr_groupsAGs MUf.
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mC _ _ DI0 MU WM); [assumption| | assumption| | | |].
  all: try (rewrite EU256 in POST; exact POST).
  - split; [exists zp1, zp2, zp3, zresv; unfold gzh8_st, zs_call_cells, zs_priv_cells, crc32_init; cbn [app msg_ptr
    di_zcalloc di_zcfree haG];
            unfold ZG_ZALLOC, ZG_ZFREE; dsred; close_cells ZS|].
    unfold gzh8_st, gzh8_pb. dsred.
    constructor; [exn_5; unfold dsA_cells; dsred; rewrite ?GZH; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc
                 | exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY| assumption| assumption].
  - unfold gzh8_st. dsred.
    replace (dout bosegs mC L rest0 (cset_adler (ds_strm X) crc32_init)) with (dout bosegs mC L rest0 (ds_strm X)) by reflexivity.
    apply (dout_agree bosegs m mC L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mC _ _ MUf); [lia| lia| cbn [disjoint_from]; slia].
  - unfold gzh8_st. dsred. exact ROOM.
  - unfold spF, deflA_saved. cbn [app].
    apply (rw_cells_C8_to_CB8 mC _ [CB 56 j0; C8 (wz (gsh (dl_S L + 32))); C8 (wz (dl_S L + 32)); C8 (wz (gsh (dl_As L + 76))); C8 (wz (dl_As L + 76)); C8 (wz (dl_As L + 8)); C8 (wz (gsh (dl_As L + 8)));
                                     C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz flush)]). cbn [app]. exact FR.
Qed.
End GZHDRGB.
Arguments DKGZ2B : clear implicits. Arguments DKGZ2B {ALLOC}.
