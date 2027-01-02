(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** Two lemmas of inflate's leave path with the transfer of the model invariant stated.
    [epilogueA_cpsT] is [epilogueA_cps] whose post also says that every model invariant of the start state holds at the
    end state; proof: [epilogueA_cps] at the transfer-ghost signature.
    [leaveA_call_cpsT] is [leaveA_call_cps] for a state that already has its window (a new last premise), over the
    updatewindow contract with the transfer; its post also gives the transfer from the start state to the end state.
    NEW, beside the originals, which are unchanged. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_leave2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefUpdWin1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_lvkitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_leaveA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_leaveA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_updwA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_pureA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_linvA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
#[local] Existing Instance default_allocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Lemma uw_open_agree_a1 : forall T rtop (m m' : mem) ras f q0,
  uw_open T rtop m f q0 ras -> 0 <= f -> T <= 2^64 -> rtop <= T ->
  (forall a, f <= a < T -> m' (wa a) = m (wa a)) -> uw_open T rtop m' f q0 ras.
Proof.
  intros T rtop m m' ras. induction ras as [|r ras IH]; intros f q0 UO Hf HT HR AG; cbn [uw_open] in *.
  - destruct UO as [STOP | (H16 & SK)]; [left; exact STOP|]. right. split; [exact H16|].
    apply (stk_agree_nw asegs m m' _ _ SK). intros x Hx. cbv beta in Hx.
    pose proof (AG (bv_unsigned x) ltac:(lia)) as E. unfold wa in E. rewrite Z_to_bv_bv_unsigned in E. exact E.
  - destruct UO as (H1 & H2 & H3 & q1 & R & CE & UO). split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
    exists q1. split; [exact R|]. split.
    + apply (rw_cells_agree asegs m m' _ _ CE). intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply AG. lia.
    + apply (IH q0 q1 UO); [lia| exact HT| exact HR|]. intros a Ha. apply AG. lia.
Qed.
Lemma stack_top_of_le_a1 : forall sp0, sp0 <= USTACK_TOP -> stack_top_of sp0 <= USTACK_TOP.
Proof. intros sp0 H. unfold stack_top_of, USTACK_TOP in *. Z.div_mod_to_equations. lia. Qed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AD.AI.Zg_infl_leaveA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_rtT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AD.AI.Zg_updwA3T.

Section LV2CT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable PMc : Model -> Prop.
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Local Ltac walk_cps W c Hc Σ := to_cps RT AF W c Hc Σ MST.
Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.
Hypothesis UPDWT : updatewindow_cpsGT RT.

Local Notation IFINA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AD.AI.Zg_infl_leaveA2.IFINA
  RT).

Local Ltac ghost_ex H :=
  lazymatch type of H with
  | ex _ => let x := fresh "x" in destruct H as [x H]; ghost_ex H
  | _ => idtac
  end.

Lemma epilogueA_cpsT : forall X L' K rc w Σ ms,
  ix_ok X -> rt_frames RT Σ = ix_frames X -> rt_sp0 RT Σ = ix_sp0 X ->
  (forall x, K x -> CP X x) -> (forall e, In e (ix_live X) -> In e (rt_live RT Σ)) ->
  (forall e, In e (ichunks L' (w_s w)) -> In e (rt_live RT Σ)) -> il_S L' = il_S (ix_L X) -> 0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)) ->
  IRETT RT X L' K rc w Σ ms ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ2, (forall mo, ARTM RT Σ mo -> ARTM RT Σ2 mo) /\ ASTA RT Σ2 PMc (IFINA X L' K rc w Σ2) cf
        /\ rt_frames RT Σ2 = ix_cfr X /\ rt_live RT Σ2 = rt_live RT Σ /\ rt_sp0 RT Σ2 = rt_sp0 RT Σ /\ rt_vsh RT Σ2 = rt_vsh RT Σ /\ rt_credit RT Σ2 = rt_credit RT Σ).
Proof using AF PMc MST.
  intros X L' K rc w Σ ms XO FRS SP0 KCP LVI CHL ES PR HR T cf Hcf Hk.
  assert (HRT : IRETT (RTT RT Σ) X L' K rc w Σ ms).
  { unfold IRETT in HR. ghost_ex HR. destruct HR as (E & HM & HA).
    unfold IRETT. do 24 eexists. split; [exact E| split; [exact HM| exact (ART_T_refl RT Σ _ HA)]]. }
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AD.AI.Zg_infl_leaveA2.epilogueA_cps (RTT RT
    Σ) (art_facts_T RT Σ AF) PMc MST X L' K rc w Σ ms XO FRS SP0 KCP LVI CHL ES PR
           HRT T cf Hcf).
  intros c (Σ2 & Hc2 & FR2 & LV2 & SP2 & VS2 & CR2).
  destruct (ASTA_unpack (RTT RT Σ) Σ2 _ _ c Hc2) as (ms2 & HF & Hc2'). clear Hc2.
  destruct HF as (m' & HR' & HM' & HA' & TR).
  apply Hk. exists Σ2. split; [exact TR|].
  split; [| exact (conj FR2 (conj LV2 (conj SP2 (conj VS2 CR2))))].
  eapply ASTA_conseq; [exact Hc2'|]. intros ms0 <-. exists m'. exact (conj HR' (conj HM' HA')).
Qed.

Lemma leaveA_call_cpsT : forall X w Σ x11 x12 ms0,
  ix_ok X -> IΣ RT X Σ -> ix_tp X = wz TP_A ->
  updw_chw (ix_m0 X) (stack_top_of (ix_sp0 X)) ZA_UPDW_RA (ix_ra X) (ix_s0 X) (ix_sp X) ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> mcost (iwsz (w_s w)) <= rt_credit RT Σ ->
  (is_window_blk (w_s w) <> None -> ix_hasw X = true) -> (ix_hasw X = true -> is_window_blk (w_s w) <> None) ->
  8 <= is_wbits (w_s w) <= 15 -> (is_window_blk (w_s w) <> None -> is_wbits (w_s w) = ix_wb X) ->
  (is_wsize (w_s w) <> 0 -> is_wsize (w_s w) = iwsz (w_s w)) -> 0 <= uw_wnext0 (w_s w) < iwsz (w_s w) -> 0 <= uw_whave0 (w_s w) <= iwsz (w_s w) ->
  0 <= ir_out (w_r w) - ir_left (w_r w) < 2^31 -> ir_out (w_r w) - ir_left (w_r w) <= ir_put (w_r w) -> ic_next_out (w_c w) = ir_put (w_r w) ->
  0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)) -> Z.of_nat (length (ix_rest0 X)) < 2^31 ->
  ILVA RT X w Σ PC_LV_CALL x11 x12 ms0 ->
  is_window_blk (w_s w) <> None ->
  cps asegs (ASTA RT Σ PMc (eq ms0))
    (fun cf => exists Σ1 Aw sw ow,
        (forall mo, ARTM RT Σ mo -> ARTM RT Σ1 mo) /\ ASTA RT Σ1 PMc (ILTA RT X (il_setw (ix_L X) Aw) (CPW X Aw (iwsz (w_s w)))
                           (mkW (updw_core sw (ic_outbuf (w_c w)) (ir_put (w_r w)) (ir_out (w_r w) - ir_left (w_r w))) (w_c w) (w_r w)) Σ1) cf
        /\ match is_window_blk (w_s w) with
           | Some _ => Aw = il_Aw (ix_L X) /\ sw = w_s w /\ ow = []
           | None => (exists junk, Z.of_nat (length junk) = iwsz (w_s w) /\ sw = s_fresh (w_s w) 6%N junk) /\ ow = [(Aw, iwsz (w_s w))]
           end
        /\ rt_live RT Σ1 = ow ++ rt_live RT Σ /\ rt_frames RT Σ1 = rt_frames RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ /\ rt_vsh RT Σ1 = rt_vsh RT Σ
        /\ rt_credit RT Σ - match is_window_blk (w_s w) with Some _ => 0 | None => mcost (iwsz (w_s w)) end <= rt_credit RT Σ1).
Proof using AF PMc FDO MST UPDWT.
  intros X [s c r] Σ x11 x12 ms0 XO HS ETP UCH LVM CRED Pwin PHW Hwb Pwbw Hws Hwn Hwh RO ROP ENO PR RR1 HL HSOME. cbn [w_s w_c w_r] in *.
  assert (EWS : is_window_blk s <> None -> iwsz s = 2 ^ ix_wb X) by (intros NE; unfold iwsz; rewrite (Pwbw NE); reflexivity).
  intros T cf Hcf Hk.
  pose proof (leaveA_callpre (ALLOC := default_allocator) RT X (mkW s c r) Σ x11 x12 ms0 HL XO ENO ltac:(cbn [w_s w_c
    w_r]; lia)) as W. walk_cps W cf Hcf Σ. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & HC & Hc1'). clear Hc1.
  destruct HC as (x5 & x6 & x22 & x13 & x14 & x15 & x16 & x17 & x31 & x28 & x7 & F & fc & m & -> & HM & HA). cbn [w_s w_c w_r] in *.
  pose proof HM as ((r0 & retw & v488 & v504 & j0 & j112 & j512 & j520 & Ei & Eo & Ep & FRM) & [SAV1 (jg & SAV2)] & (HDR & (hb & HB) & SHF) & STK & IR & ZSH & IN & OUT & MI & CPA & WM0).
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_fr _ XO) as (F0 & F32 & FLO & FSEG & FAs & _). pose proof (xo_lay _ XO) as (S0 & S8 & SLO & STOP & _ & SSH & _).
  pose proof (shad_range (ix_Fr X) ltac:(clear - F0 FLO XSt; ul)) as SRF. pose proof (shad_range (il_S (ix_L X)) ltac:(clear - S0 SLO XSt; ul)) as SRS. unfold SHB, K_HIGH_SHADOW_hi in SRF, SRS.
  pose proof (xo_state _ XO) as (As0 & As16 & AsLO & INs). pose proof (xo_no _ XO) as XNo. pose proof (xo_ni _ XO) as XNi.
  destruct (xo_sf _ XO) as (INf & G1 & G2). pose proof HS as (LV & FRS & SP0).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart, sh_apart in FAs, SSH.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; clear - XSt; ul).

  rewrite ETP in Hc1'. eapply (cps_realizes asegs _ _ T cf1).
  { apply (UPDWT Σ PMc (wz PC_LV_BACK) (wz (ix_spb X)) (ix_gp X) (wz TP_A) x5 x6 x7 (ix_sp X) (wz (ix_spb X))
             (wz (il_S (ix_L X))) (wz (il_NO (ix_L X) + ir_put r)) (wz (ir_out r - ir_left r)) x13 x14 x15 x16 x17
             (wz (il_S (ix_L X))) (wz (ir_left r)) (wz (ir_out r - ir_left r)) (wz SHB) x22 (wz (ir_ret r))
             (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (wz (il_NI (ix_L X) + ir_next r)) (wz (ir_have r)) x28 (wz (ir_left r)) (wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)) x31 F fc m
             (ix_L X) s c (ic_outbuf c) (ir_put r) (ir_out r - ir_left r) (il_NO (ix_L X) + ir_put r) (ix_lo X) FDO MST eq_refl eq_refl eq_refl eq_refl IR);
      rewrite ?EUB.
    -   constructor; rewrite ?EUB.
      + exact HA. + exact MI. + exact STK. + rewrite SP0; clear - XSt; lia. + clear - XSt; ul. + clear - XSt; Z.div_mod_to_equations; lia. + rewrite SP0; clear - XSt; lia.
      + intros e He. rewrite LV. unfold ichunks in He. apply in_app_or in He. destruct He as [He|[He|[]]].
        * destruct (is_window_blk s) eqn:EW; [| destruct He]. destruct He as [<-|[]]. rewrite (EWS ltac:(congruence)). exact (proj1 (proj2 (proj2 (proj2 (xo_win _ XO (Pwin ltac:(discriminate))))))).
        * rewrite <- He. exact INs.
      + exists (ix_sf X), (ix_sk X). rewrite FRS. unfold ix_frames. split; [right; exact INf| split; [exact G1| exact G2]].
      + exact ZSH.
      + rewrite FRS. pose proof (xo_frames _ XO) as XF. clear - XF. unfold FRAMES_MAX in *. lia.
    - unfold ZA_UPDW_STACK, al_updw_stack, default_allocator. clear - XSt. lia.
    - exact LVM.
    - exact CRED.
    -

      destruct UCH as [(ras0 & INT & CH0) | (ras0 & INT & UO0)].
      { left.
      exists (bv_unsigned (ix_ra X) :: ras0). split; [exact INT|]. split; [discriminate|].
      cbn [uw_chain]. rewrite EUB. pose proof CH0 as CH. split; [clear - XSt; lia|]. split; [clear - XSt; Z.div_mod_to_equations; lia|]. split; [clear - XSt; ul|].
      exists (bv_unsigned (ix_s0 X)). split; [pose proof (bv_unsigned_in_range _ (ix_s0 X)); unfold bv_modulus in *; cbn in *; lia|]. split.
      + unfold isaved_cells, isaved_regs in SAV1.
        change ([C8 (ix_s11 X); C8 (ix_s10 X); C8 (ix_s9 X); C8 (ix_s8 X); C8 (ix_s7 X); C8 (ix_s6 X); C8 (ix_s5 X); C8 (ix_s4 X); C8 (ix_s3 X); C8 (ix_s2 X); C8 (ix_s1 X); C8 (ix_s0 X); C8 (ix_ra X)])
          with ([C8 (ix_s11 X); C8 (ix_s10 X); C8 (ix_s9 X); C8 (ix_s8 X); C8 (ix_s7 X); C8 (ix_s6 X); C8 (ix_s5 X); C8 (ix_s4 X); C8 (ix_s3 X); C8 (ix_s2 X); C8 (ix_s1 X)] ++ [C8 (ix_s0 X); C8 (ix_ra X)]) in SAV1.
        apply (proj1 (rw_cells_app m _ _ _)) in SAV1. destruct SAV1 as [_ SAVr]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SAVr.
        rewrite !Z_to_bv_bv_unsigned. replace (bv_unsigned (ix_sp X) + -16) with (bv_unsigned (ix_sp X) + -104 + 88) by (clear; lia). exact SAVr.
      + apply (uw_chain_agree USTACK_TOP (ix_m0 X) m ras0 _ _ CH); [clear - XSt; ul| clear; ul|]. intros a Ha. apply CPA. unfold wa. rewrite unsigned_lit by (clear - Ha XSt; ul).
        split; [left; exact Ha|]. unfold ix_W. cbn [outside]. clear - Ha XSt SLO AsLO XNo. repeat split; lia.
      }
      { right. rewrite SP0. exists (bv_unsigned (ix_ra X) :: ras0).
        split; [rewrite unsigned_lit by (unfold al_site, default_allocator, ZA_UPDW_RA; lia); exact INT|].
        cbn [uw_open]. rewrite EUB. split; [clear - XSt; lia|]. split; [clear - XSt; Z.div_mod_to_equations; lia|]. split; [clear - XSt; ul|].
      exists (bv_unsigned (ix_s0 X)). split; [pose proof (bv_unsigned_in_range _ (ix_s0 X)); unfold bv_modulus in *; cbn in *; lia|]. split.
      + unfold isaved_cells, isaved_regs in SAV1.
        change ([C8 (ix_s11 X); C8 (ix_s10 X); C8 (ix_s9 X); C8 (ix_s8 X); C8 (ix_s7 X); C8 (ix_s6 X); C8 (ix_s5 X); C8 (ix_s4 X); C8 (ix_s3 X); C8 (ix_s2 X); C8 (ix_s1 X); C8 (ix_s0 X); C8 (ix_ra X)])
          with ([C8 (ix_s11 X); C8 (ix_s10 X); C8 (ix_s9 X); C8 (ix_s8 X); C8 (ix_s7 X); C8 (ix_s6 X); C8 (ix_s5 X); C8 (ix_s4 X); C8 (ix_s3 X); C8 (ix_s2 X); C8 (ix_s1 X)] ++ [C8 (ix_s0 X); C8 (ix_ra X)]) in SAV1.
        apply (proj1 (rw_cells_app m _ _ _)) in SAV1. destruct SAV1 as [_ SAVr]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SAVr.
        rewrite !Z_to_bv_bv_unsigned. replace (bv_unsigned (ix_sp X) + -16) with (bv_unsigned (ix_sp X) + -104 + 88) by (clear; lia). exact SAVr.
      + apply (uw_open_agree_a1 USTACK_TOP _ (ix_m0 X) m ras0 _ _ UO0); [clear - XSt; ul| clear; ul| |].
        * apply stack_top_of_le_a1. rewrite <- SP0. exact (proj2 (af_sp0_range RT AF Σ m HA)).
        * intros a Ha. apply CPA. unfold wa. rewrite unsigned_lit by (clear - Ha XSt; ul).
          split; [left; exact Ha|]. unfold ix_W. cbn [outside]. clear - Ha XSt SLO AsLO XNo. repeat split; lia. }
    - exact Hwb. - clear - RO; lia. - exact Hws. - exact Hwn. - exact Hwh.
    -
      replace (il_NO (ix_L X) + ir_put r - (ir_out r - ir_left r)) with (il_NO (ix_L X) + (ir_put r - (ir_out r - ir_left r))) by (clear; lia).
      pose proof OUT as OUTs; unfold iout in OUTs.
      exact (iout_slice_bytesA _ (ix_L X) (ix_rest0 X) c (ir_put r) (ir_put r - (ir_out r - ir_left r)) (ir_out r - ir_left r) OUTs ltac:(clear - RO ROP; lia) ltac:(clear - RO; lia) ltac:(clear - RO; lia) ltac:(clear - PR; lia)).
    - destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & QAs & QAw). exists q, l. split; [| clear - Q1 Q2 PR RO ROP; lia].
      destruct INq as [INq | OFq].
      2:{
          right. pose proof OFq as ((fq & kq & INfq & FQ1 & FQ2) & _ & _ & _).
          split; [exists fq, kq; split; [rewrite FRS; right; exact INfq| lia]| exact (ofrm_acc RT AF X Σ m m XO HS HA CPA q l OFq)]. }
      left. rewrite LV. split; [exact INq|].
      unfold ichunks. intros Hin. apply in_app_or in Hin. destruct Hin as [Hin|[Hin|[]]].
      + destruct (is_window_blk s) eqn:EW; [| destruct Hin]. destruct Hin as [E|[]]. injection E as E22 E2.
        specialize (QAw (Pwin ltac:(discriminate))). unfold
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in QAw.
        assert (EI : iwsz s = 2 ^ ix_wb X) by exact (EWS ltac:(congruence)). rewrite EI in *.
        assert (WP : 0 < 2 ^ ix_wb X) by (apply Z.pow_pos_nonneg; [lia| pose proof (xo_wb _ XO); lia]).
        clear - QAw E22 E2 WP. lia.
      + injection Hin as E22 E2. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in QAs. clear - QAs E22
        E2 Q1 Q2 PR RO ROP. lia.
    - exact HSOME. }
  { exact Hc1'. }
  clear Hc1'. intros cf2 (Σ1 & Aw & sw & TRU & Hc2 & HWIN & FRS1 & SP1 & VS1 & CR1).
  destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m' & RS & (ART' & MI' & WM' & STK') & PRES & IR2) & Hc2'). clear Hc2.
  rewrite EUB in STK', PRES.
  destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
  destruct (xo_nich _ XO) as (pi & ki & INpi & PI1 & PI2 & PIAs & PIAw). destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & QAs & QAw).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in PIAs, PIAw, QAs, QAw.

  assert (AWF : exists ow, rt_live RT Σ1 = ow ++ rt_live RT Σ /\ In (Aw, (iwsz s)) (rt_live RT Σ1)
      /\ match is_window_blk s with Some _ => Aw = il_Aw (ix_L X) /\ sw = s /\ ow = [] | None => (exists junk, Z.of_nat (length junk) = (iwsz s) /\ sw = s_fresh s 6%N junk) /\ ow = [(Aw, (iwsz s))] end
      /\ (il_As (ix_L X) + ZI_SIZE <= Aw \/ Aw + (iwsz s) <= il_As (ix_L X))
      /\ (pi + ki <= Aw \/ Aw + (iwsz s) <= pi) /\ (q + l <= Aw \/ Aw + (iwsz s) <= q)).
  { destruct (is_window_blk s) eqn:EW.
    - destruct HWIN as (-> & -> & LV1). exists []. cbn [app]. pose proof (Pwin ltac:(discriminate)) as HASW. rewrite (EWS ltac:(congruence)).
      pose proof (xo_win _ XO HASW) as (W0 & _ & WLO & INw & _). pose proof (xo_sw _ XO HASW) as SW. unfold
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in SW.
      split; [exact LV1|]. split; [rewrite LV1, LV; exact INw|]. split; [repeat split; reflexivity|]. split; [clear - SW; lia|]. split; [apply PIAw; exact HASW| apply QAw; exact HASW].
    - destruct HWIN as (HJ & LV1). exists [(Aw, (iwsz s))]. cbn [app]. split; [exact LV1|]. split; [rewrite LV1; left; reflexivity|]. split; [split; [exact HJ| reflexivity]|].
      pose proof (fun p2 n2 H => af_live_disj RT AF Σ1 m' Aw (iwsz s) p2 n2 [] (rt_live RT Σ) ART' LV1 H) as D. cbn [app] in D. rewrite LV in D.
      split; [pose proof (D _ _ INs) as D1; clear - D1; lia|]. split; [pose proof (D _ _ INpi) as D1; clear - D1; lia|].
      destruct INq as [INq | ((fq & kq & INfq & FQ1 & FQ2) & _ & _)]; [pose proof (D _ _ INq) as D1; clear - D1; lia|].
      assert (INfq1 : In (fq, kq) (rt_frames RT Σ1)) by (rewrite FRS1, FRS; right; exact INfq).
      pose proof (proj2 (proj2 (proj2 (af_frames_range RT AF Σ1 m' fq kq ART' INfq1))) Aw (iwsz s) ltac:(rewrite LV1; left; reflexivity)) as D1.
      pose proof (fs_size_nonneg kq). clear - D1 FQ1 FQ2. lia. }
  destruct AWF as (ow & LV1 & INw1 & HWIN' & AWs & AWi & AWo). clear HWIN.
  assert (INF1 : In (ix_Fr X, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1, FRS; left; reflexivity).
  assert (INf1 : In (ix_sf X, ix_sk X) (rt_frames RT Σ1)) by (rewrite FRS1, FRS; right; exact INf).
  pose proof (af_live_range RT AF Σ1 m' Aw (iwsz s) ART' INw1) as (AW0 & AWTOP & _). rewrite SP1, SP0 in AWTOP.
  pose proof (proj2 (proj2 (proj2 (af_frames_range RT AF Σ1 m' _ _ ART' INF1))) Aw (iwsz s) INw1) as AWF. change (fs_size 0) with 64 in AWF.
  pose proof (proj1 (af_fshadow_apart RT AF Σ1 m' _ _ ART' INF1) Aw (iwsz s) INw1) as AWFS. change (fs_size 0) with 64 in AWFS.
  rewrite (shad_add (ix_Fr X) 64) in AWFS by (clear - F32; Z.div_mod_to_equations; lia). change (64 / 8) with 8 in AWFS.
  pose proof (proj2 (proj2 (proj2 (af_frames_range RT AF Σ1 m' _ _ ART' INf1))) Aw (iwsz s) INw1) as AWSF. pose proof (fs_size_nonneg (ix_sk X)) as FSN.
  pose proof (proj1 (af_fshadow_apart RT AF Σ1 m' _ _ ART' INf1) Aw (iwsz s) INw1) as AWSS.
  pose proof (shad_mono (ix_sf X) (il_S (ix_L X)) G1) as SM1. pose proof (shad_mono (il_S (ix_L X) + 8 * 14) (ix_sf X + fs_size (ix_sk X)) ltac:(clear - G2; lia)) as SM2.
  rewrite (shad_add8 (il_S (ix_L X)) 14 S8) in SM2.
  pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FSS & FSA & FSL & FL).

  assert (AGC : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (ix_spb X) x /\ ~ (il_As (ix_L X) <= x < il_As (ix_L X) + ZI_SIZE) /\ ~ (Aw <= x < Aw + (iwsz s))) -> agree_on P m m').
  { intros P HP. apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros x Hx. destruct (HP x Hx) as (A1 & A2 & A3). split; [exact A1|]. unfold updw_W. cbn [outside]. split; [exact A2| split; [exact A3| exact I]]. }
  rewrite LV, FRS in AGC. unfold ix_frames in AGC.
  assert (FRM' : rw_cells asegs m' (ix_spb X) (islots (ix_L X) (ix_flush X) (ix_Fr X) r0 retw v488 v504 j0 j112 j512 j520)).
  { apply (D_kit.rw_cells_agree asegs m m' _ _ FRM); [| exact WM']. apply AGC.
    intros x Hx. unfold iframe_cells, islots in Hx. cbn [cells_size csize Nat.add] in Hx. clear - Hx XSt AsLO AWTOP. split; [left; ul| lia]. }
  assert (SAV' : isaved X m').
  { split; [| exists jg]; [apply (D_kit.rw_cells_agree asegs m m' _ _ SAV1); [| exact WM']| apply (D_kit.rw_cells_agree asegs m m' _ _ SAV2); [| exact WM']]; apply AGC; intros x Hx.
    - unfold isaved_cells, isaved_regs in Hx. cbn [cells_size csize Nat.add] in Hx. clear - Hx XSt AsLO AWTOP. split; [left; ul| lia].
    - cbn [cells_size csize Nat.add] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by (clear - XSt; lia). clear - Hx XSt AsLO AWTOP. split; [left; ul| lia]. }
  assert (FAK' : ifake X m').
  { split; [| split; [exists hb|]];
    [apply (D_kit.rw_cells_agree asegs m m' _ _ HDR); [| exact WM']| apply (D_kit.rw_cells_agree asegs m m' _ _ HB); [| exact WM']| apply (D_kit.rw_cells_agree asegs m m' _ _ SHF); [| exact WM']];
    apply AGC; intros x Hx; cbn [cells_size csize Nat.add] in Hx.
    - clear - Hx FAs AWF. split; [right; right; right; left; exists (ix_Fr X), 0%nat; split; [left; reflexivity| change (fs_size 0) with 64; lia]| lia].
    - clear - Hx FAs AWF. split; [right; right; right; left; exists (ix_Fr X), 0%nat; split; [left; reflexivity| change (fs_size 0) with 64; lia]| lia].
    - unfold ifake_sh in Hx. cbn [cells_size csize Nat.add] in Hx.
      assert (E64 : shad (ix_Fr X + fs_size 0) = shad (ix_Fr X) + 8).
      { change (fs_size 0) with 64. rewrite (shad_add (ix_Fr X) 64) by (clear - F32; Z.div_mod_to_equations; lia). reflexivity. }
      clear - Hx FSA AWFS E64. split; [right; right; right; right; exists (ix_Fr X), 0%nat; split; [left; reflexivity| rewrite E64; lia]| lia]. }
  assert (ZSH' : zsh asegs m' (il_S (ix_L X)) 14).
  { apply (zsh_agree asegs m m' _ _ ZSH). intros a Ha. change (Z.of_nat 14) with 14 in Ha.
    assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha SRS; rewrite unsigned_lit by lia; reflexivity).
    apply (AGC (fun x => shad (il_S (ix_L X)) <= x < shad (il_S (ix_L X)) + 14)); [| rewrite Ea; exact Ha]. intros x Hx. clear - Hx SM1 SM2 G1 G2 FSN INf SSH AWSS.
    split; [right; right; right; right; exists (ix_sf X), (ix_sk X); split; [right; exact INf| lia]| lia]. }
  assert (IN' : iin m' X).
  { unfold iin in *. apply (bytes_at_agree asegs m m' _ _ IN). rewrite av8_length, Z2Nat.id by (clear - XNi; lia). intros a Ha.
    assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha XNi XSt; rewrite unsigned_lit by ul; reflexivity).
    apply (AGC (fun x => il_NI (ix_L X) <= x < il_NI (ix_L X) + arr_len (ix_input X))); [| rewrite Ea; exact Ha]. intros x Hx. clear - Hx INpi PI1 PI2 PIAs AWi. split; [right; right; left; exists pi, ki; split; [exact INpi| lia]| lia]. }
  assert (OUT' : iout m' (ix_L X) (ix_rest0 X) c (ir_put r)).
  { unfold iout in *. apply (u8arr_agree asegs m m' _ _ OUT). rewrite Z_infl_defs.iout_bytes_length by exact PR. intros a Ha.
    assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha XNo XSt; rewrite unsigned_lit by ul; reflexivity).
    apply (AGC (fun x => il_NO (ix_L X) <= x < il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)))); [| rewrite Ea; exact Ha]. intros x Hx. clear - Hx INq Q1 Q2 QAs AWo.
    split; [destruct INq as [INq | ((fq & kq & INfq & FQ1 & FQ2) & _ & _)];
              [right; right; left; exists q, l; split; [exact INq| lia]| right; right; right; left; exists fq, kq; split; [right; exact INfq| lia]]| lia]. }
  assert (CPA' : agree_on (CPW X Aw (iwsz s)) (ix_m0 X) m').
  { apply (agree_trans _ _ m m'); [eapply agree_sub; [exact CPA| intros x [Hx _]; exact Hx]|].
    apply AGC. intros x [[HC HO] NW]. split; [| split; [| exact NW]].
    - eapply (aclient_mono _ _ _ _ _ _ x HC); [intros e He; exact He| intros e He; right; exact He| clear - XSt; lia].
    - unfold ix_W in HO. cbn [outside] in HO. exact (proj1 (proj2 HO)). }
  assert (HM' : IMEMT X (il_setw (ix_L X) Aw) (CPW X Aw (iwsz s)) (mkW (updw_core sw (ic_outbuf c) (ir_put r) (ir_out r - ir_left r)) c r) m').
  { unfold IMEMT. cbn [w_s w_c w_r il_S il_setw Z_updwin.il_setw].
    split; [exists r0, retw, v488, v504, j0, j112, j512, j520; split; [exact Ei| split; [exact Eo| split; [exact Ep| exact FRM']]]|]. split; [exact SAV'|]. split; [exact FAK'|]. split; [exact STK'|]. split; [exact IR2|].
    split; [exact ZSH'|]. split; [exact IN'|]. split; [exact OUT'|]. split; [exact MI'|]. split; [exact CPA'| exact (wmono_trans asegs _ m m' WM0 WM')]. }
  pose proof (leaveA_back RT X (il_setw (ix_L X) Aw) (CPW X Aw (iwsz s)) (mkW (updw_core sw (ic_outbuf c) (ir_put r) (ir_out r - ir_left r)) c r) Σ1
                t0' t1' t2' x22 a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m' XO HM' ART') as W2.
  cbn [w_r] in W2. rewrite ETP in W2. walk_cps W2 cf2 Hc2' Σ1. intros cf3 Hc3. apply Hk.
  exists Σ1, Aw, sw, ow. split; [exact TRU|]. split; [exact Hc3|]. split; [exact HWIN'|]. split; [exact LV1|]. split; [exact FRS1|]. split; [exact SP1| split; [exact VS1| exact CR1]].
Qed.
End LV2CT.
