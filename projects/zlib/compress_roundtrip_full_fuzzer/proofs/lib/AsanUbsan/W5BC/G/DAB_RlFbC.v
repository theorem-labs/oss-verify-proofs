(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_RlFbC.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_RlFbC.v from live:BOBGzDAB/DAB_RlFbC.v, source md5                                  *)
(** * GzDAB.DAB_RlFbC: deflate_rle's tail FLUSH_BLOCK(s, 1) on gzio's both image (gzio 2b, B rle arm)

            ..         (Z_FINISH), as [B.Zg_fastA_fbC] for deflate_fast:
    - [rfcB_w1]: &block_start (sp+56; s4 = its shadow), the buffer and length as the loop's FLUSH_BLOCK, last = 1, on
      to _tr_flush_block (back at        );
    - [rfcB_w2]: block_start = strstart, s1 = the shadow of s, strm, on to flush_pending (back at        );
    - [rfcB_w3]: strm's UBSan checks, the shadow of avail_out, then the 1.4 answer: finish_started (2) when
      avail_out == 0 and (pending != 0 or wrap != 0), finish_done (3) otherwise, to the epilogue;
    - [rleB_fbC]: composed, from         ([DAB_RlKit2.RKU]) to [RKAret] with that code on [flush_block_only X 1].
            1.4 (B,           ): the 1.4 FLUSH_BLOCK(s, 1) tail (        ..        ) replaces 1.3.1's `seqz / xor 3`
    (        /        ), as the ASan 1.4 DAA_RlFbC1.rfbC_wx / DAA_RlFbC2.rleA_fbC: pending (s+40) and wrap (s+48) each
    behind its shadow check; wrap's range (-2 .. 2) is a NEW premise, as DAB_Iface's deflate_rle_cpsB states it. *)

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
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit
  ubsan_halts.W5U.U.Z_slow_model ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow2 ubsan_halts.Z.RefDeflSlow3
  ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeW ubsan_halts.Z.RefDeflSafeLF ubsan_halts.Z.RefDeflSafeFB
  ubsan_halts.Z.LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_lmatchA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_lmatchA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_flushpendA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_kit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_fbA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_fastA_kit3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlKit2.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac pick_inside :=
  lazymatch goal with
  | |- _ \/ _ => first [ left; pick_inside | right; pick_inside ]
  | |- _ /\ _ => split; lia
  | |- False => fail
  end.
Local Ltac footprint_after_store_with segs m a bs n Hn Ha Hl ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU; [ | cbn [inside]; pick_inside ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write_n segs m loq hiq a bs n Hn Ha Hl) in STq
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.

(**         1.4 (B): the 1.4 tail reads pending after flush_pending; it stays in [0, 2^31) (as
    W5AR.A.ZAr_modelG.fbo_avail_outG for avail_out) *)
Lemma fbo_pending_rlB : forall X last, flush_ok X last -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  0 <= ds_pending (flush_block_only X last) < 2^31.
Proof.
  intros X last F RA.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.flush_ok_fboG X last
    (ds_lit_bufsize X) F eq_refl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & RP & _).
  destruct (ubsan_halts.W5U.U.Z_slow_model.tfb_keep X last) as (_ & _ & _ & EAO). pose proof
    (ubsan_halts.W5U.U.Z_slow_model.fbo3_strm X last) as ES.
  rewrite ubsan_halts.W5U.U.Z_slow_model.fbo_eq.
  assert (EL : fp_len (ubsan_halts.W5U.U.Z_slow_model.fbo3 X last) = if cs_avail_out (ds_strm X) <? ds_pending
    (ubsan_halts.W5U.U.Z_slow_model.fbo3 X last) then cs_avail_out (ds_strm X) else ds_pending
    (ubsan_halts.W5U.U.Z_slow_model.fbo3 X last)).
  { unfold fp_len. rewrite ES, EAO, wrap32_id by lia. reflexivity. }
  destruct (fp_len (ubsan_halts.W5U.U.Z_slow_model.fbo3 X last) =? 0); [lia|].
  unfold fp_tail. cbv zeta.
  destruct (_ - _ =? 0); dsred; rewrite ?EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending
    (ubsan_halts.W5U.U.Z_slow_model.fbo3 X last))); lia.
Qed.

Local Ltac rbrF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Local Ltac rbrT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
Local Ltac closed_brC := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.

Section FC.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVR L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Lemma C_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma C_INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRR, FRMR, rleB_slots, slowA_saved, wnot in FRL; cbn [app] in FRL.

(** a tail FLUSH_BLOCK's registers: s1 and s4 as the walk left them *)
Definition rtcRR (x1 x5 x6 x7 x9 v a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -208)) gp tp x5 x6 x7 (wz s) x9 v a1 a2 a3 a4 a5 a6 a7
      (wz SHB) (wz (s + 96)) x20 (wz (s + 160)) (wz (s + 180)) (wz (s + 5900))
      (wz (s + 5888)) x25 x26 (wz (Z.shiftr (s + 172) 3 + SHB)) x28 x29 x30 x31.

Lemma rfcB_w1 : forall (mb : mem) (X : deflate_state) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv ->
  flush_ok X 1 -> ds_lit_bufsize X = lbG -> ds_w_size X = wsG ->
  evt bosegs (fun ms => exists (y14 y25 : word),
      ms = MS (rtcRR (wz RB_FBC_RA) x5 x6 x7 (wz (dl_As L + 172)) (wz (dl_As L)) (wz (bufvA L X)) (wz (fb_len X)) (wz 1) y14 x15 x16 x17
                     (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) y25 x26 x28 x29 x30 x31) F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom bosegs))
    (MS (rleRT L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz RB_FBC) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W FOK LBS WSX. winv_intro W. unfold rleRT, rtcRR, RB_FBC, RB_FBC_RA, ZA_TR_FLUSH_BLOCK in *.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.fbo_buf_okG X 1 wsG FOK WSX
    ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.flush_ok_fboG X 1 lbG FOK
    LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & _).
  rewrite WSX in Rss, Rla.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof C_INs as INs. pose proof C_INw as INw.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
  open_DSTAGs ST. open_A GA.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.

  zstep. ck3. sl. zs.
  zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia; try (change 18446744073709551615 with (Z.ones 64) in KS; rewrite Z.land_ones in KS by lia).
  - assert (NEG : ds_block_start X < 0) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
    zstep. zstep. sl.
    zs. rewrite ?Z.mod_small by lia.
    try replace (Z.land (ds_strstart X) 4294967295) with (ds_strstart X) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
    zstep. zstep. zstep.
    first [rewrite (sub_guardB (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia]. gF.
    zstep. zstep. zstep.
    apply evt_done. exn_2. unfold bufvA. rewrite (EBN NEG), ELEN.
    first [ replace (wz (ds_strstart X + - Z.land (ds_block_start X) 18446744073709551615)) with (wz (ds_strstart X - ds_block_start X))
              by (apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia)
          | replace (ds_strstart X + - ds_block_start X) with (ds_strstart X - ds_block_start X) by lia ].
    reflexivity.
  - assert (POS : 0 <= ds_block_start X) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
    open_winGs Gwin.
    zstep. zstep. sl. zs. zstep. zstep. rewrite ?Z.mod_small by lia.
    replace (Z.land (ds_block_start X) 4294967295) with (ds_block_start X)
      by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
    zstep. gF. zstep. zstep. zstep. gX.
    zstep. zstep. if_true.
    zs. rewrite ?Z.mod_small by lia.
    try replace (Z.land (ds_strstart X) 4294967295) with (ds_strstart X) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
    zstep. zstep. zstep.
    first [rewrite (sub_guardB_pos (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guardB (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guard_pos (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia]. gF.
    zstep. zstep. zstep.
    apply evt_done. exn_2. unfold bufvA. rewrite (EBP POS), ELEN.
    replace (ds_strstart X + - ds_block_start X) with (ds_strstart X - ds_block_start X) by lia.
    reflexivity.
Qed.

Lemma rfcB_w2 : forall (mb : mem) (X1 : deflate_state) (t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x25 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb X1 m zp1 zp2 zp3 zresv ->
  0 <= ds_strstart X1 <= 65536 ->
  evt bosegs (fun ms => exists (m' : mem),
      ms = MS (rtcRR (wz RB_FPC_RA) t0 t1 t2 (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7
                     (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) x25 x26 t3 t4 t5 t6)
              F (wz ZA_FLUSH_PENDING) fc None m' (seg_rom bosegs)
      /\ WI mb (set_block_start X1 (ds_strstart X1)) m' zp1 zp2 zp3 zresv)
    (MS (rtcRR (wz RB_FBC_RA) t0 t1 t2 (wz (dl_As L + 172)) v a1 a2 a3 a4 a5 a6 a7 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) x25 x26 t3 t4 t5 t6)
        F (wz RB_FBC_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W Rss. winv_intro W. unfold rtcRR, RB_FBC_RA, RB_FPC_RA, ZA_FLUSH_PENDING in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof C_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUs.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart in QSs.
  open_DSTAGs ST. open_A GA.
  zstep. sl. zstep. sl. zs. zstep. zs. zstep. zstep. sl. zs.
  zstep.
  tr_groupsAGs MUs. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUs BZS BOUT ROOM ZS2 OUT2.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [unfold FRR, FRMR, rleB_slots, slowA_saved, wnot; cbn [app]; exact FRL|]. split.
  - constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
  - dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
Qed.

Lemma rfcB_w3 : forall (mb : mem) (Xf : deflate_state) (t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x25 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb Xf m zp1 zp2 zp3 zresv ->
  0 <= cs_avail_out (ds_strm Xf) < 2^31 ->
  0 <= ds_pending Xf < 2^31 -> - 2 <= ds_wrap Xf <= 2 ->
  evt bosegs (fun ms => exists (y11 y12 : word),
      ms = MS (rtcRR (wz RB_FPC_RA) t0 t1 t2 (wz (Z.shiftr (dl_As L) 3 + SHB))
                     (wz (bs_code (if cs_avail_out (ds_strm Xf) =? 0
                                   then (if negb (ds_pending Xf =? 0) || negb (ds_wrap Xf =? 0) then finish_started else finish_done)
                                   else finish_done)))
                     y11 y12 a3 a4 a5 a6 a7 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) x25 x26 t3 t4 t5 t6)
              F (wz RB_EPI) fc None m (seg_rom bosegs))
    (MS (rtcRR (wz RB_FPC_RA) t0 t1 t2 (wz (Z.shiftr (dl_As L) 3 + SHB)) v a1 a2 a3 a4 a5 a6 a7 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) x25 x26 t3 t4 t5 t6)
        F (wz RB_FPC_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W Rao RPY RWY. winv_intro W. unfold rtcRR, RB_FPC_RA, RB_EPI in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof C_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart in QSs.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
  open_DSTAGs ST. open_A GA.
  (* the shadow of &strm, strm, its UBSan checks, &avail_out's shadow, avail_out *)
  zstep. sl. zs.
  gF. zstep. al8 (dl_S L). gF. zstep. ck3. sl.
  zs.
  destruct (Z.eq_dec (cs_avail_out (ds_strm Xf)) 0) as [A0|A0].
  - (*                 taken;                     ; the shadow (lbu); ld a1,0(a0) (pending); li a0,2; bnez a1,EPI *)
    replace (cs_avail_out (ds_strm Xf) =? 0) with true by (symmetry; apply Z.eqb_eq; exact A0).
    zstep. rbrT.
    zstep. ck3. sl. zs. zstep.
    destruct (Z.eq_dec (ds_pending Xf) 0) as [P0|P0].
    + (* pending = 0:                     ; the shadow (lb); lw a1,0(a1) (wrap); bnez a1,EPI;          ; li a0,3; j EPI *)
      replace (ds_pending Xf =? 0) with true by (symmetry; apply Z.eqb_eq; exact P0).
      zstep. rbrF.
      zstep. ck3. zstep. closed_brC. zs.
      assert (HW : ds_wrap Xf = -2 \/ ds_wrap Xf = -1 \/ ds_wrap Xf = 0 \/ ds_wrap Xf = 1 \/ ds_wrap Xf = 2) by lia.
      destruct HW as [EW|[EW|[EW|[EW|EW]]]]; rewrite EW; zstep; closed_brC.
      1,2,4,5: apply evt_done; do 2 eexists; reflexivity.
      zstep. zstep. zstep. apply evt_done. do 2 eexists. reflexivity.
    + replace (ds_pending Xf =? 0) with false by (symmetry; apply Z.eqb_neq; exact P0).
      zstep. rbrT. apply evt_done. do 2 eexists. reflexivity.
  - (*                 not taken: li a0,3; j EPI *)
    replace (cs_avail_out (ds_strm Xf) =? 0) with false by (symmetry; apply Z.eqb_neq; exact A0).
    zstep. rbrF. zstep. zstep. apply evt_done. do 2 eexists. reflexivity.
Qed.
End FC.

Section FCG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZB_HR_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma rleB_fbC : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  flush_ok X 1 -> fb_entry X 1 -> ds_lit_bufsize X = lbG -> ds_w_size X = wsG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  - 2 <= ds_wrap X <= 2 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 1))) <= length rest0)%nat ->
  ZA_TRFB_COST <= rt_credit RT Σc ->
  (forall Σ', RKAret RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me T Σ' (k + ZA_TRFB_COST)
                (bs_code (if cs_avail_out (ds_strm (flush_block_only X 1)) =? 0
                          then (if negb (ds_pending (flush_block_only X 1) =? 0) || negb (ds_wrap (flush_block_only X 1) =? 0)
                                then finish_started else finish_done)
                          else finish_done))
                (flush_block_only X 1)) ->
  RKU RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me T Σc k RB_FBC X.
Proof using AF AL BEL FDO FLP GR INO IO LAY LO LOS MST ONO SPH TRFBLK. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X FOK FE LBS WSX RAO WRP ROOMF CRED KRET. unfold RKU. intros x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  (*         1.4 (B): FLUSH_BLOCK(s, 1) keeps wrap (as the ASan DAA_RlFbC2.rleA_fbC) *)
  assert (WRF : ds_wrap (flush_block_only X 1) = ds_wrap X).
  { destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeLF.PF_fields _ _
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_slow_frame.PF_fbo X 1))
      as (_ & (_ & _ & _ & _ & _ & _ & _ & EW) & _). exact EW. }
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof LO as G_LO'. unfold ZB_HR_STACK, RT_STACK in G_LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (deg_live _ _ _ _ _ _ _ _ _ ENV) as LV. pose proof (deg_low _ _ _ _ _ _ _ _ _ ENV) as LOW. pose proof (deg_top _ _ _ _ _ _ _ _ _ ENV) as TOP. unfold USTACK_TOP in TOP.
  pose proof (RINVB_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me SPH ONO _ _ _ _ _ _ _ _ SINV) as AM.
  pose proof (WINVR_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me _ _ _ _ _ _ _ _ SINV) as W0.
  assert (EU : bv_unsigned (wz (sp_ + -208)) = sp_ + -208) by (apply unsigned_lit; lia).

  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.fbo_buf_okG X 1 wsG FOK WSX
    ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.flush_ok_fboG X 1 lbG FOK
    LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & _).
  destruct (@fbo2_facts wsG hsG lbG X 1 FOK LBS RAO) as (FP2 & LB2 & RAO2 & ES2 & E1 & EO).
  rewrite WSX in Rss, Rla.
  set (X1 := ubsan_halts.W5U.U.Z_slow_model.fbo1 X 1) in *. set (X2 := ubsan_halts.W5U.U.Z_slow_model.fbo2 X 1) in *.
  assert (EX2 : X2 = set_block_start X1 (ds_strstart X1)) by reflexivity.
  assert (EXF : flush_block_only X 1 = flush_pending X2) by apply fbo_fp.

  pose proof (rfcB_w1 RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
                m X x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 FOK LBS WSX) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (y14 & y25 & ->) & Hc1'). clear Hc1.
  unfold rtcRR in Hc1'.

  apply (TRFBLK Σc PMc (wz RB_FBC_RA) (wz (sp_ + -208)) gp (wz TP_A) x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 172))
           (wz (dl_As L)) (wz (bufvA L X)) (wz (fb_len X)) (wz 1) y14 x15 x16 x17
           (wz SHB) (wz (dl_As L + 96)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (dl_As L + 160)) (wz (dl_As L + 180)) (wz (dl_As L + 5900))
           (wz (dl_As L + 5888)) y25 x26 (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x28
           x29 x30 x31 F fc m L wsG hsG lbG X (fb_buf X) (fb_len X) 1 lo FDO MST eq_refl eq_refl).
  - unfold bufvA. destruct (fb_buf X); reflexivity.
  - reflexivity.
  - reflexivity.
  - split; [exists zp1, zp2, zp3, zresv; exact ZS| exact ST].
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_TRFB_STACK, RT_STACK. lia.
  - exact CRED.
  - exact BI.
  - exact FBS.
  - exact FE.
  - exact BOK.
  - unfold fb_len. apply wrap64_range.
  - lia.
  - exact Hc1'.
  - intros c2 (Σ' & Hc2 & SAME'). clear Hc1'.
    destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m1 & RST & RA & PRESc & DREP1) & Hc2'). clear Hc2.
    destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F1 & fc1 & ->).
    rewrite EU in RA, PRESc. unfold RB_FBC_RA in Hc2'. rewrite (ret_pc_even 0x90c2c) in Hc2' by lia.
    change (tr_flush_block X (fb_buf X) (fb_len X) 1) with X1 in DREP1.
    destruct DREP1 as [(zq1 & zq2 & zq3 & zqv & ZS1) ST1].
    pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold apart, sh_apart in SEPos, SEPob, SEPoS, SEPzo.
    pose proof (RINVB_call (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      j0 me LOS SPH LAY BEL IO INO ONO Σc Σ' k ZA_TRFB_COST X X1 m m1
                  _ _ _ _ _ _ _ _ _ SINV RA SAME' PRESc
                  ltac:(intros x Hx; unfold slow_W in Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & _);
                        refine (conj _ (conj H2 (conj H3 (conj H7 I)))); clear - GRw GRh GRl GRwa GRha GRla H1; lia)
                  ltac:(intros x Hx; cbn [outside]; clear - GRw GRh GRl GRwa GRha GRla Hx G_LO' Bs Bb BS; repeat split; lia)
                  ltac:(intros x Hx; cbn [outside]; clear - GRw GRh GRl GRwa GRha GRla Hx NO0 G_LO' SEPos SEPob SEPoS; repeat split; lia)
                  ST1 ZS1 EO) as SINV1.
    pose proof RA as (ART1 & MI1 & WM1 & STK1).
    pose proof (RINVB_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me SPH ONO _ _ _ _ _ _ _ _ SINV1) as AM1.
    pose proof (WINVR_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me _ _ _ _ _ _ _ _ SINV1) as W1.
    pose proof SAME' as (EL' & EF' & ESP' & EX' & ECR'). pose proof SAME as (EL & EF & _ & _ & _).
    assert (LV' : forall cc, In cc (dchunksAG L wsG hsG lbG) -> In cc (rt_live RT Σ')) by (intros cc Hcc; rewrite EL'; exact (LV cc Hcc)).
    assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by exact (deg_low _ _ _ _ _ _ _ _ _ (proj1 (proj2 SINV1))).

    pose proof (rfcB_w2 (ALLOC := ALLOC) RT AF Σ' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
      s10 s11 j0 G_LO LOS SPH LAY BEL IO LV' LOW'
                  m1 X1 t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 y25 x26 t3 t4 t5 t6 F1 fc1 m1 zq1 zq2 zq3 zqv AM1 W1 ltac:(lia)) as W.
    unfold rtcRR in W.
    walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
    destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & (m2 & -> & W2) & Hc3'). clear Hc3.
    rewrite <- EX2 in W2.
    pose proof (RINVB_of_WINVR RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV1 W2) as SINV2.
    pose proof SINV2 as (SAME2 & ENV2 & PRES2 & WMe2 & FR2 & ST2 & ZS2 & OUT2 & ROOM2 & DIN2).

    apply (FLP Σ' PMc (wz RB_FPC_RA) (wz (sp_ + -208)) gp (wz TP_A) t0 t1 t2 (wz (dl_As L)) (wz (Z.shiftr (dl_As L) 3 + SHB))
             (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7
             (wz SHB) (wz (dl_As L + 96)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (dl_As L + 160)) (wz (dl_As L + 180)) (wz (dl_As L + 5900))
             (wz (dl_As L + 5888)) y25 x26 (wz (Z.shiftr (dl_As L + 172) 3 + SHB))
             t3 t4 t5 t6 F1 fc1 m2 L wsG hsG lbG X2 rest0 (zlength inp) lo FDO MST eq_refl eq_refl).
    + split; [exn_4; exact ZS2| exact ST2].
    + exact OUT2.
    + rewrite EU. exact ENV2.
    + rewrite EU. unfold ZA_FP_STACK, RT_STACK. lia.
    + unfold ZA_FP_COST. pose proof (deg_art _ _ _ _ _ _ _ _ _ ENV2) as ART2. lia.
    + rewrite EU. unfold dlay_belowAG in *. lia.
    + first [exact IO| eapply dio_sepAG_lower; [| exact IO]; first [rewrite EU; lia| lia]].
    + destruct ONO as [E0|IC]; [left; exact E0| right; rewrite EL', EL; exact IC].
    + exact FP2.
    + exact LB2.
    + exact RAO2.
    + rewrite <- EXF. exact ROOMF.
    + exact Hc3'.
    + intros c4 (Σ'' & Hc4 & SAME''). clear Hc3'.
      destruct (ASTA_unpack RT Σ'' _ _ c4 Hc4) as (ms4 & (v' & m3 & RST' & RA' & PRES' & DREP3 & DOUT3) & Hc4'). clear Hc4.
      destruct RST' as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & ->).
      rewrite EU in RA', PRES'. unfold RB_FPC_RA in Hc4'. rewrite (ret_pc_even 0x90c5c) in Hc4' by lia.
      rewrite <- EXF in DREP3, DOUT3.
      destruct DREP3 as [(zr1 & zr2 & zr3 & zrv & ZS3) ST3].
      pose proof (RINVB_callo (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
        s11 j0 me LOS SPH LAY BEL IO INO Σ' Σ'' (k + ZA_TRFB_COST) ZA_FP_COST X2 (flush_block_only X 1) m2 m3
                    _ _ _ _ _ _ _ _ _ SINV2 RA' SAME'' PRES'
                    ltac:(intros x Hx; unfold slow_W in Hx; unfold fp_W; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & H8 & _);
                          refine (conj _ (conj H2 (conj H3 (conj H7 (conj H8 I))))); clear - GRw GRh GRl GRwa GRha GRla H1; lia)
                    ltac:(intros x Hx; unfold fp_W; cbn [outside]; clear - GRw GRh GRl GRwa GRha GRla Hx G_LO' Bs Bb BS NO0 SEPos SEPob SEPoS BEL; unfold dlay_belowAG in *; repeat split; lia)
                    ST3 ZS3 DOUT3 ROOMF) as SINV3.
      replace (k + ZA_TRFB_COST + ZA_FP_COST) with (k + ZA_TRFB_COST) in SINV3 by (unfold ZA_FP_COST; lia).
      pose proof (RINVB_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me SPH ONO _ _ _ _ _ _ _ _ SINV3) as AM3.
      pose proof (WINVR_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me _ _ _ _ _ _ _ _ SINV3) as W3.
      pose proof SAME'' as (EL'' & EF'' & _ & _ & _).
      assert (LV'' : forall cc, In cc (dchunksAG L wsG hsG lbG) -> In cc (rt_live RT Σ'')) by (intros cc Hcc; rewrite EL'', EL'; exact (LV cc Hcc)).
      assert (LOW'' : rt_sp0 RT Σ'' - STACK_WIN <= lo) by exact (deg_low _ _ _ _ _ _ _ _ _ (proj1 (proj2 SINV3))).
      assert (RAOF : 0 <= cs_avail_out (ds_strm (flush_block_only X 1)) < 2^31).
      { pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.fbo_avail_outG X 1
        FOK RAO). lia. }
      assert (RPF : 0 <= ds_pending (flush_block_only X 1) < 2^31) by exact (fbo_pending_rlB X 1 FOK RAO).
      assert (WRF1 : - 2 <= ds_wrap (flush_block_only X 1) <= 2) by (rewrite WRF; exact WRP).

      pose proof (rfcB_w3 RT AF Σ'' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV'' LOW''
                    m3 (flush_block_only X 1) u0 u1 u2 v' b1 b2 b3 b4 b5 b6 b7 y25 x26 u3 u4 u5 u6 F2 fc2 m3 zr1 zr2 zr3 zrv AM3 W3 RAOF RPF WRF1) as W.
      unfold rtcRR in W.
      walk_cps W c4 Hc4' Σ'' MST. intros c5 Hc5. clear Hc4'.
      destruct (ASTA_unpack RT Σ'' _ _ c5 Hc5) as (ms5 & (y11 & y12 & ->) & Hc5'); clear Hc5.
      eapply (KRET Σ''); [exact SINV3| exact Hc5'].
Qed.
End FCG.
