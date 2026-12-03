(* W5BD clone (                       ): W5BR/BI/Zg_infl_a_match2A.v md5                                  with W5BR -> W5BD (whole identifiers) *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BD twin (       ,           ;           s1 (a)):                   RENAME from                             md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                           md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.BI.Zg_infl_a_match2A.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5b-carry P4 (          ): W5B/B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.BI.Zg_infl_a_match2A.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.BI.Zg_infl_a_match2A.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_a_match.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateOkb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_MATCH1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_MATCH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_a_matchA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_matchA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation bsegs := RtImageB.rtb_psegs.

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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.
Local Notation mc_obn := RefInflateA_MATCH1.mc_obn.
Local Notation mc_src := RefInflateA_MATCH1.mc_src.
Local Notation from_ok := Zg_infl_a_match.from_ok.
Local Notation mtw := Zg_infl_a_match.mtw.

Section A_MATCH2G.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Local Ltac fin_T HMEM HA :=
  apply evt_done; eexists; split; [eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]|];
  unfold MTT; hred; cbn [mt_baseA]; repeat split; try reflexivity; ireg.

Lemma matchG_core : match_coreG RT.
Proof.
  intros X [s c r] Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HH XO HS HW HT HP HM.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst. hred. cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & _ & Hlen1 & Hoff).
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF.
  (* [N4a]         P4: r9b's matchA hunks (the both lineage moved these lemmas here): the window is iwsz s *)
  assert (Pwb' : is_wbits s = ix_wb X) by exact Pwb. pose proof (xo_wb _ XO) as XWB0.
  destruct (match_win_facts s HCORE ltac:(lia)) as (Hws & Hwh & Hwn & _). pose proof (iwsz_range s ltac:(lia)) as HWR.
  assert (HWIN : 1 <= is_whave s -> is_wsize s = (iwsz s) /\ is_window_blk s <> None /\ arr_len (is_window s) = (iwsz s)).
  { intros H1. destruct HCORE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & _).
    assert (NE : is_wsize s <> 0) by (intros E; destruct (C6 E); lia).
    pose proof (C3 NE) as EWS. rewrite (shl32_1_pow (is_wbits s)) in EWS by lia. change (2 ^ is_wbits s) with (iwsz s) in EWS.
    split; [exact EWS|]. split; [intros EN; exact (NE (C1 EN))|].
    destruct (C2 ltac:(intros EN; exact (NE (C1 EN)))) as [LW _]. rewrite (shl32_1_pow (is_wbits s)) in LW by lia. exact LW. }
  assert (Csane : is_sane s = 1) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&H&_); exact H).
  assert (Clen : 0 <= is_length s < 2^32) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&_&H); exact H).
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold MATCH; lia).
  assert (HAV : ir_left r < 2^31 /\ ir_put r < 2^31 /\ ir_out r < 2^32) by (rewrite Pout in Rpl; lia).
  assert (EOL : ir_out r - ir_left r = ir_put r) by lia.
  pose proof (xo_ni _ XO) as (_ & LIN0 & _).
  apply (id : _ -> hide _) in HWIN. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in Pwin. apply (id : _ -> hide _) in POW.
  clear RH HCORE HWB Pfl Pgz PNP PHW Rin.
  rewrite (RefInflateA_MATCH1.arm_MATCH_eq s c r Csane).
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.

  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (bv_swrap32_range (is_length s)) as RSL. pose proof (sx32_wz_u (is_length s)) as ESL. set (sl := bv_swrap 32 (is_length s)) in *.
  zhide.
  unfold PC_MATCH.
  zs. zs. br_cases K.
  2:{
      assert (Kl : ir_left r = 0) by lia.
      replace (ir_left r =? 0) with true by (symmetry; apply Z.eqb_eq; exact Kl).
      zs. zs.
      zs. zs. zs. zs. zs. if_true.
      unfold hide in Pwin.
      apply evt_done. split; [| exact HP].
      cbn [IPOST]. eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)].
      ma_close_imeml RT AF m c. }
  replace (ir_left r =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  unfold RefInflateA_MATCH1.mt_plan. rewrite EOL. rewrite (wrap32_id (ir_put r)) by lia.

  zs. zs. zs. zs. zs. zs. if_false.
  zs. zs. zs. zs.
  zs. rewrite ?Z.add_0_r.
  zs. br_cases K2.
  -
    rewrite EOL in K2. apply (proj1 (sx32u_le_small (is_offset s) (ir_put r) ltac:(lia) ltac:(lia))) in K2.
    replace (ir_put r <? is_offset s) with false by (symmetry; apply Z.ltb_ge; lia). cbv beta iota zeta.
    set (n := RefInflateA_MATCH1.mt_clamp r (is_length s)) in *.
    assert (RN : 0 < n <= ir_left r /\ n <= is_length s) by (subst n; unfold RefInflateA_MATCH1.mt_clamp; destruct (Z.ltb_spec (ir_left r) (is_length s)); lia).
    rewrite (RefInflateA_MATCH1.match_copy_eq (is_window s) (ic_outbuf c) (ir_put r) (FOut (ir_put r - is_offset s)) n) by (cbn; lia). cbv beta iota zeta.
    rewrite !wrap32_id by lia.
    eapply (evt_mono bsegs (fun ms' => IPOST RT X Σ (Zg_infl_a_match.mt_res s c r (FOut (ir_put r - is_offset s)) n) ms' /\ PATG X (wof (Zg_infl_a_match.mt_res s c r (FOut (ir_put r - is_offset s)) n))));
      [| intros ms' H'; exact H'].
    eapply (evt_cut bsegs (fun ms1 => exists q', ILOOPh RT X (mkW s c r) Σ PC_MATCH_Tg q' ms1 /\ MTT X r (FOut (ir_put r - is_offset s)) n q')).
    2:{ intros ms1 (q' & HJ & HQ').
        exact (mtG_after RT AF X s c r _ n Σ q' ms1 HJ HQ' XO HS HP HM HWF Rp (proj1 RN) (proj2 RN) (proj2 Clen) Rpl ltac:(lia) ltac:(cbn; lia) I). }
    pose proof (xo_no _ XO) as XNO.

    zs. zs. br_true.
    zs. zs. zs. zs. zs. rewrite xor_guard_sub by lia. zs. first [br_true | if_true].
    zs. zs.

    zs. zs. zs. zs. if_false. zs. zs. rewrite ESL. fold sl.
    zs. zs. zs.
    zs. br_cases K5.
    +
      assert (En : n = ir_left r).
      { subst n. unfold RefInflateA_MATCH1.mt_clamp. destruct (Z.ltb_spec (ir_left r) (is_length s)) as [H|H]; [reflexivity|].
        destruct (Z.eq_dec (is_length s) (ir_left r)) as [E|NE]; [exact E|]. exfalso.
        assert (H2 : is_length s < ir_left r) by lia.
        apply (proj2 (Zg_infl_a_match.sx32u_lt_small' (is_length s) (ir_left r) ltac:(lia) ltac:(lia))) in H2. fold sl in H2. lia. }
      zs. zs. zs. zs. zs. if_false. rewrite En. fin_T HMEM HA.
    +
      apply (proj1 (Zg_infl_a_match.sx32u_lt_small' (is_length s) (ir_left r) ltac:(lia) ltac:(lia))) in K5.
      assert (En : n = is_length s) by (subst n; unfold RefInflateA_MATCH1.mt_clamp; rewrite (proj2 (Z.ltb_ge _ _)) by lia; reflexivity).
      assert (Esl : sl = is_length s) by (subst sl; apply bv_swrap32_id; lia).
      zs. zs. zs. zs. if_true. rewrite En. rewrite Esl. fin_T HMEM HA.
  -
    rewrite EOL in K2 |- *.
    assert (K2' : ir_put r < is_offset s).
    { destruct (Z.le_gt_cases (is_offset s) (ir_put r)) as [H|H]; [| exact H]. exfalso.
      apply (proj2 (sx32u_le_small (is_offset s) (ir_put r) ltac:(lia) ltac:(lia))) in H. lia. }
    replace (ir_put r <? is_offset s) with true by (symmetry; apply Z.ltb_lt; lia).
    set (cw := is_offset s - ir_put r) in *.
    rewrite (wrap32_id cw) by lia.

    zs. zs. zs. zs. if_false. zs. zs. rewrite ?EOL. fold cw.
    (*                     1.4 B hoists the sane slot's load (ld a0,80(s1) at        ) above the bgeu at        
       (1.3.1 loaded it after the branch, at        , on the fall-through path only): one more step here, one fewer there *)
    zs. zs. br_cases K3.
    2:{
        assert (Kf : is_whave s < cw).
        { destruct (Z.le_gt_cases cw (is_whave s)) as [H|H]; [| exact H]. exfalso.
          apply (proj2 (sx32u_le_small cw (is_whave s) ltac:(lia) ltac:(lia))) in H. lia. }
        replace (is_whave s <? cw) with true by (symmetry; apply Z.ltb_lt; exact Kf). cbv beta iota.
        zs. zs. zs. zs. if_false.
        zs. rewrite Csane. zs. br_false.
        zs. zs. zs. zs. zs. if_true.
        zs. zs. pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
        zs. zs. zs. if_true.
        zs. pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs.
        unfold hide in Pwin.
        apply evt_done. split.
        - cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; [| exact (AM _ MU WM)].
          clear HMEM. ma_close_imem RT AF m c.
        - cbn [wof]. unfold hide in Pisr. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity..| exact Pisr| bk_keep]. }

    assert (Kok : cw <= is_whave s) by (apply (proj1 (sx32u_le_small cw (is_whave s) ltac:(lia) ltac:(lia))); exact K3).
    replace (is_whave s <? cw) with false by (symmetry; apply Z.ltb_ge; exact Kok).
    rewrite (bv_swrap32_id cw) by lia.
    unfold hide in HWIN. destruct (HWIN ltac:(lia)) as (EWS & NWB & LW).
    assert (HASW : ix_hasw X = true) by (unfold hide in Pwin; apply Pwin; exact NWB).
    assert (FWo : match FWin 0 with FWin _ => is_window_blk s <> None /\ arr_len (is_window s) = (iwsz s) | FOut _ => True end) by (split; assumption).   (* [N4a] *)
    assert (EWA : win_addr (ix_L X) (is_window_blk s) = il_Aw (ix_L X)) by (destruct (is_window_blk s); [reflexivity| contradiction]).
    rewrite EWA in GA. pose proof (xo_win' _ XO HASW) as XWin.
    pose proof (ix_win_live RT X Σ XO HS HASW) as INW.   (* [N4a]         P4: the window is iwsz s = 2 ^ ix_wb X *)
    replace (2 ^ ix_wb X) with (iwsz s) in INW, XWin by (unfold iwsz; rewrite Pwb'; reflexivity).

    zs. zs. zs. zs. zs. if_false. zs.
    zs. zs. zs. zs.

    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt ?sg _ (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
        assert (REST2 : forall (cwx idx : Z) (y10 y11 : word), 0 < cwx <= iwsz s -> 0 <= idx -> idx + Z.min (is_length s) cwx <= iwsz s ->   (* [N4a] was 32768 *)
          evt sg (fun ms1 => exists q', ILOOPh RT X (mkW s c r) Σ PC_MATCH_Tg q' ms1 /\ MTT X r (FWin idx) (RefInflateA_MATCH1.mt_clamp r (Zg_infl_a_match.lminw s cwx)) q')
            (MS (mkR x1 x2 x3 x4 x5 x6 (wz (ir_have r)) x8 x9 y10 y11 (wz (il_Aw (ix_L X))) (wz cwx) (wz (il_Aw (ix_L X) + idx)) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (wz (ir_bits r)) x29 x30 x31) F (wz PC_MATCH_W) fc rv mm ro)) end).
    { intros cwx idx y10 y11 Rcw Ridx Ridx2.
      assert (RLM : 0 < Zg_infl_a_match.lminw s cwx <= cwx /\ Zg_infl_a_match.lminw s cwx <= is_length s)
        by (unfold Zg_infl_a_match.lminw; destruct (Z.ltb_spec (is_length s) cwx); lia).
      unfold PC_MATCH_W.

      zs. zs. zs. zs. if_false. zs. zs. rewrite ESL. fold sl.
      zs. br_cases K5.
      *
        apply (proj1 (sx32u_lt_small (is_length s) cwx ltac:(lia) ltac:(lia))) in K5.
        replace (Zg_infl_a_match.lminw s cwx) with cwx in * by (unfold Zg_infl_a_match.lminw; rewrite (proj2 (Z.ltb_ge _ _)) by lia; reflexivity).
        zs. zs. br_cases K6.
        --
           replace (RefInflateA_MATCH1.mt_clamp r cwx) with cwx by (unfold RefInflateA_MATCH1.mt_clamp; rewrite (proj2 (Z.ltb_ge _ _)) by lia; reflexivity).
           zs. zs. zs. zs. if_true. fin_T HMEM HA.
        --
           replace (RefInflateA_MATCH1.mt_clamp r cwx) with (ir_left r) by (unfold RefInflateA_MATCH1.mt_clamp; destruct (Z.ltb_spec (ir_left r) cwx); lia).
           zs. zs. zs. zs. zs. if_false. fin_T HMEM HA.
      * assert (K5' : is_length s <= cwx).
        { destruct (Z.le_gt_cases (is_length s) cwx) as [H|H]; [exact H|]. exfalso.
          apply (proj2 (sx32u_lt_small (is_length s) cwx ltac:(lia) ltac:(lia))) in H. fold sl in H. lia. }
        assert (Esl : sl = is_length s) by (subst sl; apply bv_swrap32_id; lia).
        replace (Zg_infl_a_match.lminw s cwx) with (is_length s) in * by (unfold Zg_infl_a_match.lminw; destruct (Z.ltb_spec (is_length s) cwx); lia).
        rewrite Esl.
        zs. zs. zs. br_cases K6.
        --
           replace (RefInflateA_MATCH1.mt_clamp r (is_length s)) with (is_length s) by (unfold RefInflateA_MATCH1.mt_clamp; rewrite (proj2 (Z.ltb_ge _ _)) by lia; reflexivity).
           zs. zs. zs. zs. if_true. fin_T HMEM HA.
        --
           replace (RefInflateA_MATCH1.mt_clamp r (is_length s)) with (ir_left r) by (unfold RefInflateA_MATCH1.mt_clamp; destruct (Z.ltb_spec (ir_left r) (is_length s)); lia).
           zs. zs. zs. zs. zs. zs. if_false. fin_T HMEM HA. }
    zs. br_cases K4.
    +
      replace (is_wnext s <? cw) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst snd].
      change (if is_length s <? cw then is_length s else cw) with (Zg_infl_a_match.lminw s cw).
      set (n := RefInflateA_MATCH1.mt_clamp r (Zg_infl_a_match.lminw s cw)) in *.
      assert (RN : 0 < n <= ir_left r /\ n <= is_length s /\ n <= cw)
        by (subst n; unfold RefInflateA_MATCH1.mt_clamp, Zg_infl_a_match.lminw; destruct (Z.ltb_spec (is_length s) cw); [destruct (Z.ltb_spec (ir_left r) (is_length s))| destruct (Z.ltb_spec (ir_left r) cw)]; lia).
      rewrite (RefInflateA_MATCH1.match_copy_eq (is_window s) (ic_outbuf c) (ir_put r) (FWin (is_wnext s - cw)) n) by (cbn; lia). cbv beta iota zeta.
      rewrite !wrap32_id by lia.
      eapply (evt_mono bsegs (fun ms' => IPOST RT X Σ (Zg_infl_a_match.mt_res s c r (FWin (is_wnext s - cw)) n) ms' /\ PATG X (wof (Zg_infl_a_match.mt_res s c r (FWin (is_wnext s - cw)) n))));
        [| intros ms' H'; exact H'].
      eapply evt_cut.
      { zs. zs. if_true. zs.
        zs. zs. zs. rewrite land_u32_small by lia. zs.
        zs. br_true. zs. zs. zs. rewrite xor_guard by lia.
        zs. first [br_true | if_true]. zs. zs.
        apply (REST2 cw (is_wnext s - cw)); [lia| lia| lia]. }
      intros ms1 (q' & HJ & HQ'). fold n in HQ'.
      exact (mtG_after RT AF X s c r _ n Σ q' ms1 HJ HQ' XO HS HP HM HWF Rp (proj1 RN) (proj1 (proj2 RN)) (proj2 Clen) Rpl ltac:(lia)
               ltac:(cbn; split; [lia| split; [rewrite LW; lia| unfold hide in POW; exact POW]]) FWo).
    +
      replace (is_wnext s <? cw) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd].
      rewrite (wrap32_id (cw - is_wnext s)) by lia.
      change (if is_length s <? cw - is_wnext s then is_length s else cw - is_wnext s) with (Zg_infl_a_match.lminw s (cw - is_wnext s)).
      set (n := RefInflateA_MATCH1.mt_clamp r (Zg_infl_a_match.lminw s (cw - is_wnext s))) in *.
      assert (RN : 0 < n <= ir_left r /\ n <= is_length s /\ n <= cw - is_wnext s)
        by (subst n; unfold RefInflateA_MATCH1.mt_clamp, Zg_infl_a_match.lminw; destruct (Z.ltb_spec (is_length s) (cw - is_wnext s)); [destruct (Z.ltb_spec (ir_left r) (is_length s))| destruct (Z.ltb_spec (ir_left r) (cw - is_wnext s))]; lia).
      rewrite (RefInflateA_MATCH1.match_copy_eq (is_window s) (ic_outbuf c) (ir_put r) (FWin (is_wsize s - (cw - is_wnext s))) n) by (cbn; lia). cbv beta iota zeta.
      rewrite !wrap32_id by lia.
      eapply (evt_mono bsegs (fun ms' => IPOST RT X Σ (Zg_infl_a_match.mt_res s c r (FWin (is_wsize s - (cw - is_wnext s))) n) ms'
                                       /\ PATG X (wof (Zg_infl_a_match.mt_res s c r (FWin (is_wsize s - (cw - is_wnext s))) n))));
        [| intros ms' H'; exact H'].
      eapply evt_cut.
      { zs. zs. if_true. zs. zs. zs. zs. zs. zs. zs. if_false.
        zs. zs. zs. zs. zs. rewrite land_u32_small by lia. zs.
        zs. br_true. zs. zs. zs. rewrite xor_guard by lia.
        zs. first [br_true | if_true].
        replace (is_wsize s - (cw - is_wnext s) + il_Aw (ix_L X)) with (il_Aw (ix_L X) + (is_wsize s - (cw - is_wnext s))) by lia.
        apply (REST2 (cw - is_wnext s) (is_wsize s - (cw - is_wnext s))); [lia| lia| lia]. }
      intros ms1 (q' & HJ & HQ'). fold n in HQ'.
      exact (mtG_after RT AF X s c r _ n Σ q' ms1 HJ HQ' XO HS HP HM HWF Rp (proj1 RN) (proj1 (proj2 RN)) (proj2 Clen) Rpl ltac:(lia)
               ltac:(cbn; split; [lia| split; [rewrite LW; lia| unfold hide in POW; exact POW]]) FWo).
Qed.

Lemma arm_MATCH_okG : forall flush, arm_stmtg RT flush MATCH PC_MATCH (arm_MATCH ivar_ref).
Proof.
  intros flush X w Σ x11 x12 ms _ HL XO HS HW HT HP HM.
  destruct (ILOOPh_of_ILOOP RT X w Σ _ _ _ _ _ _ ms HL) as (q & HK & _ & _ & _ & _ & _ & HH).
  exact (matchG_core X w Σ q ms HK HH XO HS HW HT HP HM).
Qed.
End A_MATCH2G.
