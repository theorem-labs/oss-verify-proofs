(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_defl_pendA.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_defl_pendA.v from live:BOBB/Zg_defl_pendA.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 1a53c89055edb55772a1470210780e38 *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.SendModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateSafe.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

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

Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_flushpend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac pg := match goal with |- ?g => idtac g end.
(** A branch fact [K] of the rank test (deflate.c's RANK(flush) <= RANK(old_flush)), for each last flush and each flush.
  *)
Local Ltac rank_cases d flush RLF HFL K :=
  revert K; revert RLF HFL; generalize (ds_last_flush d) flush; clear; intros lf fl RLF HFL;
  assert (L8 : lf = -2 \/ lf = -1 \/ lf = 0 \/ lf = 1 \/ lf = 2 \/ lf = 3 \/ lf = 4 \/ lf = 5) by lia;
  assert (F6 : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4 \/ fl = 5) by lia;
  clear RLF HFL; destruct L8 as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; destruct F6 as [->|[->|[->|[->|[->| ->]]]]];
  vm_compute; intros K; first [discriminate K | exact (K eq_refl) | reflexivity | intros K2; discriminate K2].

Section PENDG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

Definition DKP1G (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X1 : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y9 y12 y13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31 : word) (j0 j88 j128 : list byte) (m1 : mem),
    DI Σ c X1 (spP L flush j0 j88 j128) m1 ->
    evt bosegs Q (MS (mkR (wz 0x8a85c) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_S L)) (wz flush) y12 y13 y14 y15 y16 y17 y18
                         (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_FLUSH_PENDING) fc None m1 (seg_rom bosegs)).

Lemma defl_pendG : forall Σ c (Q : machine_state -> Prop) (d : deflate_state),
  0 <= cs_avail_out (ds_strm d) < 2^31 -> 0 <= cs_avail_in (ds_strm d) < 2^31 -> - 2 <= ds_last_flush d <= 5 ->
  0 <= ds_pending d <= 4 * lbG ->

  (cs_avail_out (ds_strm d) = 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz (-5)) (fst (err_return d Z_BUF_ERROR))) ->

  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> rank_err d flush ->
   DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz (-5)) (fst (err_return (set_last_flush d flush) Z_BUF_ERROR))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> ~ rank_err d flush -> DKB RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (set_last_flush d flush)) ->

  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> DKP1G Σ c Q (set_last_flush d flush)) ->
  DK1 RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q d.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q d RAO RAI RLF RP KBUF KRK KB0 KP.
  unfold DK1. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c d _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212)] m) as MUf1.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA. clear LAY0 || idtac.
  pose proof (unbox _ ROOM) as RM0.
  unfold spE, deflA_saved in FR. cbn [app] in FR. unfold ZA_DEFL_P1.
  zhide.

  zstep. ck3. slT. zs.
  zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  -
    eapply (defl_buferrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q d 0x8a8a4 F fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              [CB 104 j0; C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz flush); CB 16 j128]); [left; reflexivity| exact DI0| reflexivity| exact (KBUF ltac:(lia))].
  -
    zstep. zstep. zstep. zstep. zstep. zstep. slT.
    zs. zs.
    zstep. zstep. zstep. zstep. zstep. slT.
    zs. name_mem mB.
    tr_groupsAGs MUf1.
    remember (set_last_flush d flush) as s1 eqn:Es1.
    assert (ESS : ds_strm s1 = ds_strm d) by (rewrite Es1; reflexivity).
    assert (ST1 : DSTAGs haG bosegs mB L s1 wsG hsG lbG).
    { rewrite Es1. constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY| assumption| assumption]. }
    assert (DOUT1 : dout bosegs mB L rest0 (ds_strm s1)).
    { rewrite ESS. apply (dout_agree bosegs m mB L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mB _ _ MUf1); [lia| lia| cbn [disjoint_from]; slia]. }
    assert (DI1 : DI Σ c s1 (spP L flush (firstn 72 (firstn 80 j0)) (skipn 88 j0) (firstn 8 j128)) mB).
    { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c d _ m mB _ _ DI0 MU WM); [assumption| exact STK| assumption| | exact DOUT1| rewrite ESS; exact ROOM|].
      - split; [exists zp1, zp2, zp3, zresv; rewrite ESS; exact ZS| exact ST1].
      - unfold spP, deflA_saved. cbn [app]. exact FR. }
    zstep. if_cases KPD; zify_cond KPD; rewrite ?unsigned_lit in KPD by lia.
    +
      assert (P0 : ds_pending d = 0) by lia.
      specialize (KRK ltac:(lia) P0). specialize (KB0 ltac:(lia) P0). clear KP KBUF.
      assert (C_DISP : forall (a10 a13 a14 : word), ~ rank_err d flush ->
        evt bosegs Q (MS (mkR y1 (wz (sp + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 a10 (wz flush) (wz (dl_S L)) a13 a14 y15 y16 y17 y18
                         (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_DEFL_DISP) fc None mB (seg_rom bosegs))).
      { intros a10 a13 a14 NR. specialize (KB0 NR). unfold DKB in KB0. eapply KB0. exact DI1. }
      zstep. if_cases KAI; zify_cond KAI; rewrite ?unsigned_lit in KAI by lia.
      *
        (* the overflow tests of RANK(old_flush): never taken *)
        do 2 zstep. zstep. if_cases KO; [|exfalso; rank_cases d flush RLF HFL KO]. clear KO.
        do 6 zstep. zstep. if_cases KO; [|exfalso; rank_cases d flush RLF HFL KO]. clear KO.
        zstep. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
        -- apply C_DISP. unfold rank_err, Z_FINISH. lia.
        -- do 7 zstep. zstep. if_cases KR.
           ++ assert (RK : RANK (ds_last_flush d) < RANK flush) by (rank_cases d flush RLF HFL KR).
              apply C_DISP. unfold rank_err. lia.
           ++ assert (RK : RANK flush <= RANK (ds_last_flush d)) by (rank_cases d flush RLF HFL KR).
              eapply (defl_buferrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q s1 _ F fc _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ _
                        _ _ _ _ _ _ _
                        [CB 72 (firstn 72 (firstn 80 j0)); C8 (wz (gsh (dl_As L + 76))); C8 (wz (dl_As L + 76));
                          CB 16 (skipn 88 j0);
                         C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz flush); CB 8 (firstn 8 j128);
                           C8 (wz (gsh (dl_As L + 40)))]);
                [right; right; reflexivity| exact DI1| reflexivity| apply KRK; unfold rank_err, Z_FINISH; lia].
      * apply C_DISP. unfold rank_err. lia.
    +
      zstep. zstep.
      specialize (KP ltac:(lia) ltac:(lia)). unfold DKP1G in KP. eapply KP. exact DI1.
Qed.

Lemma defl_lfG : forall Σ c (Q : machine_state -> Prop) (X : deflate_state) F (fc : fcsr0)
    (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (spc rest : list cell) (m : mem),
  DI Σ c X spc m -> cells_size spc = 152%nat ->
  rw_cells bosegs m (bv_unsigned (r_sp r) + -176) (C8 (wz (dl_As L + 76)) :: rest) ->
  DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) (set_last_flush X (-1)) ->
  evt bosegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21
                   y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (wz ZA_DEFL_LF) fc None m (seg_rom bosegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros DI0 SZ FR80 HK.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf1.
  pose proof DR as [ZS ST]. pose proof ST as ST0. open_DSTAGs ST. open_A GA. clear LAY0 || idtac.
  pose proof (unbox _ ROOM) as RM0.
  clear FR. unfold ZA_DEFL_LF. zhide.
  zstep. zstep. zstep. zs. name_mem mB.
  tr_groupsAGs MUf1.
  eapply HK; [| exact SZ].
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mB _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
  - split; [destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS); exists zp1, zp2, zp3, zresv; exact ZS|].
    constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
               | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY| assumption| assumption].
  - apply (dout_agree bosegs m mB L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mB _ _ MUf1); [lia| lia| cbn [disjoint_from]; slia].
  - exact ROOM.
  - destruct DI0 as (_ & _ & _ & FR & _). apply (rw_cells_agree bosegs m mB _ _ FR). pose proof (rw_cells_bound bosegs m _ _ FR) as B. rewrite cells_size_app, SZ in B |- *.
    change (cells_size (deflA_saved r)) with 104%nat in B |- *.
    apply (agree_iv_of_munch _ m mB _ _ MUf1); [lia| lia| cbn [disjoint_from]; lia].
Qed.

Lemma defl_pend2G : forall Σ c (Q : machine_state -> Prop) (X' : deflate_state) F (fc : fcsr0)
    (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31 : word) (j0 j88 j128 : list byte) (m : mem),
  DI Σ c X' (spP L flush j0 j88 j128) m -> 0 <= cs_avail_out (ds_strm X') < 2^31 ->
  (cs_avail_out (ds_strm X') <> 0 -> DKB RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X') ->
  (cs_avail_out (ds_strm X') = 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) (set_last_flush X' (-1))) ->
  evt bosegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18
                   (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
               F (wz 0x8a85c) fc None m (seg_rom bosegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros DI0 RAO KB KLF.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. unfold apart, sh_apart in SEPSs, SEPzS.
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X' _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (rw_cells_app_r' m _ [CB 72 j0; C8 (wz (gsh (dl_As L + 76)))] _ FR) as FR80. cbn [cells_size csize Nat.add app Z.of_nat Pos.of_succ_nat Pos.succ] in FR80.
  replace (bv_unsigned (r_sp r) + -256 + 80) with (sp + -176) in FR80 by lia.
  pose proof FR as FR0. unfold spP, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. slT. zs. zstep. zstep.
  zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  - specialize (KB ltac:(lia)). unfold DKB in KB. eapply KB. exact DI0.
  -
    zstep. zstep. sl. zstep.
    eapply (defl_lfG Σ c Q X'); [exact DI0| reflexivity| exact FR80| exact (KLF ltac:(lia))].
Qed.
End PENDG.
Arguments DKP1G : clear implicits. Arguments DKP1G {ALLOC}.
