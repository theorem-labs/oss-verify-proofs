(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_bdalignB.v md5                                  *)
(*              (       , RT-both carry share): W5B/BOBB/Zg_bdalignB.v from live:BOBB/Zg_bdalignB.v, source md5                                  *)
(** * B.Zg_bdalignB: deflate()'s Z_PARTIAL_FLUSH block_done arm on gzio's patched both image (gzio B2, the flush arms)

    From [W5BC.G.Zg_defl_blocksA.DKTAG_B] (the _tr_align call at        ) to flush_pending's call at        
    ([W5BC.G.Zg_defl_blocksA.DKFP3G]) on [tr_align X1]: [W5BC.G.Zg_tralignB.tr_align_stmtB], then         ..        .
    The B twin of [GzDAA.DAA_BdAlign.defl_taG]. *)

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
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.TrSmallModel ubsan_halts.Z.DeflateSafe.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_pendA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZG_dinit_kit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_tralignB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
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

Lemma ta_strmB : forall s, ds_strm (tr_align s) = ds_strm s.
Proof.
  intros s. unfold tr_align, send_code.
  rewrite (k_bi_flush _ _ _ keeps_strm eq_refl), !(k_send_bits _ _ _ keeps_strm eq_refl). reflexivity.
Qed.

Section BDALIGN.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HTA : tr_align_stmtB RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

Lemma defl_taGB : forall Σ c (Q : machine_state -> Prop) (X1 : deflate_state),
  BINV (4 * lbG) X1 -> ds_pending (tr_align X1) <= (4 * lbG) ->
  DKFP3G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (tr_align X1) ->
  DKTAG_B RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X1.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X1 BI ROOMT KFP. unfold DKTAG_B. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. pose proof (lag_zb _ _ _ _ _ LAY) as SEPzb.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPsb. pose proof (lag_Sb _ _ _ _ _ LAY) as SEPSb. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs, SEPzb, SEPsb, SEPSb.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X1 _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf2.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (unbox _ ROOM) as RM0.
  unfold spF, deflA_saved in FR. cbn [app] in FR. unfold ZB_TR_ALIGN_D.
  zhide.
  call (HTA Σ L wsG hsG lbG X1 lo).
  1:{ exact ST. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOWf. } 1:{ exact LVf. }
  1:{ rewrite EU256. assumption. } 1:{ rewrite EU256. unfold ZB_TRALIGN_STACK. lia. } 1:{ rewrite EU256. unfold USTACK_TOP. lia. }
  1:{ exact BI. } 1:{ exact ROOMT. } 1:{ reflexivity. }
  rewrite EU256 in PC. lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mC end.
  pose proof (ta_strmB X1) as ES1.
  assert (DI2 : DI Σ c (tr_align X1) (spF L flush j0 j128) mC).
  { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X1 _ m mC _ _ DI0 MU WM); [assumption| exact PC| assumption| | | |].
    - split; [exists zp1, zp2, zp3, zresv; rewrite ES1; exact ZS| exact POST].
    - unfold dout. rewrite ES1. apply (dout_agree bosegs m mC L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mC _ _ MUf2); [lia| lia| cbn [disjoint_from]; slia].
    - rewrite ES1. exact ROOM.
    - unfold spF, deflA_saved. cbn [app]. exact FR. }
  (*               (strm);                  ;                  ;                           *)
  zstep. zstep. zstep. zstep.
  unfold DKFP3G in KFP. eapply KFP. exact DI2.
Qed.
End BDALIGN.
