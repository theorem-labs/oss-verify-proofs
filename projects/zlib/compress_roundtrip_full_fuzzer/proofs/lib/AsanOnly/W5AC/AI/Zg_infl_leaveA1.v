(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_leaveA1.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_leaveA1.v, source md5
  , mover md5                                  *)
(* reloc-w5rta 1deae4760bd9a82bd9971f42b4a7f6bc *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_leave2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_lvkitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_leaveA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).   (* [N6a] *)
Local Notation wz := (Z_to_bv 64).
Notation lv_condv := Z_infl_leave2.lv_condv.

Ltac sb_fix := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store
  end.
Ltac ls := lstep; try sb_fix.

Section LEAVE1.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma leaveA_dt : forall X w Σ ms,
  ILVJ RT X w Σ ms -> ix_ok X -> IΣ RT X Σ ->
  0 <= is_bits (w_s w) < 64 -> 0 <= is_last (w_s w) <= 1 -> 16180 <= is_mode (w_s w) <= 16211 -> 0 <= is_wsize (w_s w) <= 32768 ->
  (is_window_blk (w_s w) <> None -> ix_hasw X = true) ->
  (is_window_blk (w_s w) <> None -> is_wbits (w_s w) = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (ILVA RT X w Σ PC_LV_WIN (wz (is_wsize (w_s w))) (wz (is_mode (w_s w)))) ms.
Proof using AF.   (* [                  ] for -vos; the section variables its callers pass *)
  intros X [s c r] Σ ms HL XO HS RBt RLs RMd RWs Pwin Pwbw PR. cbn [w_s w_c w_r] in *.
  destruct HL as (x22 & x5 & x6 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x19 & x31 & x28 & x7 & F & fc & m & -> & HMEM & HA0).
  pose proof HMEM as ((r0 & retw & v488 & v504 & j0 & j112 & j512 & j520 & Ei & Eo & Ep & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *. rewrite Ei, Eo, Ep in FRM.
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as XAs. pose proof (xo_lay _ XO) as XLay. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart, sh_apart in XLay.
  pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl [(il_S (ix_L X), il_S (ix_L X) + 112)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch [(il_S (ix_L X), il_S (ix_L X) + 112)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' [(il_S (ix_L X), il_S (ix_L X) + 112)] (ix_lo X) HA0); [rewrite SP0; lia| exact MU'| exact WM'|].
    destruct (xo_sf _ XO) as (INf & F1 & F2).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists (ix_sf X), (ix_sk X). rewrite FRS. unfold ix_frames. split; [right; exact INf| lia]. }
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_LV_J.

  zs. zs. zs. if_false.   (* [                  ] the 1.4 join                                    ; bnez *)
  zs. zs. zs. zs. zs. zs. zs. if_false.
  zs. zs. zs. if_false.

  zs. zs. zs. zs. zs. zs. if_false.

  zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
  zs. zs. zs. zs. zs.

  zs. zs. zs. if_false. zs.
  apply evt_done. eapply ILVA_intro; ired; try reflexivity; try exact (AM _ MU WM).
  lv_close_imeml m c.
Qed.

Lemma leaveA_decide : forall X w Σ ms,
  ILVA RT X w Σ PC_LV_WIN (wz (is_wsize (w_s w))) (wz (is_mode (w_s w))) ms -> ix_ok X ->
  16180 <= is_mode (w_s w) <= 16211 -> 0 <= is_wsize (w_s w) <= 32768 -> 0 <= ir_out (w_r w) - ir_left (w_r w) < 2^31 ->
  0 <= ir_left (w_r w) < 2^31 -> 0 <= ir_out (w_r w) < 2^31 -> 0 <= ix_flush X <= 6 ->
  evt asegs (fun ms' => exists x11 x12,
      ILVA RT X w Σ (if lv_condv (ix_flush X) (is_mode (w_s w)) (is_wsize (w_s w)) (ir_out (w_r w) - ir_left (w_r w)) then PC_LV_CALL else PC_LV_TAIL) x11 x12 ms') ms.
Proof using.   (* [                  ] for -vos; the section variables its callers pass *)
  intros X [s c r] Σ ms HL XO RM RW RO RL ROUT RF. cbn [w_s w_c w_r] in *.
  destruct HL as (x22 & x5 & x6 & x13 & x14 & x15 & x16 & x17 & x19 & x31 & x28 & x7 & F & fc & m & -> & HMEM & HA0).
  pose proof HMEM as ((r0 & retw & v488 & v504 & j0 & j112 & j512 & j520 & Ei & Eo & Ep & FRM) & _).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *. rewrite Ei, Eo, Ep in FRM.
  pose proof (xo_stack _ XO) as XSt.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  unfold Z_infl_leave2.lv_condv, BAD, CHECK, Z_FINISH, PC_LV_WIN, PC_LV_CALL, PC_LV_TAIL.
  zs. br_cases K.
  -
    replace (is_wsize s =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb orb].
    zs. zs. br_cases K1.
    +
      replace (ir_out r - ir_left r =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb andb].
      apply evt_done. do 2 eexists. eapply ILVA_intro; try reflexivity; [exact HMEM| exact HA0].
    + replace (ir_out r - ir_left r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb andb].
      zs. zs. zs. br_cases K2.
      *
        replace (is_mode s <? 16209) with false by (symmetry; apply Z.ltb_ge; lia). cbn [andb].
        apply evt_done. do 2 eexists. eapply ILVA_intro; try reflexivity; [exact HMEM| exact HA0].
      * replace (is_mode s <? 16209) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
        zs. zs. zs. br_cases K3.
        --
           replace (ix_flush X =? 4) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb]. rewrite orb_true_r.
           apply evt_done. do 2 eexists. eapply ILVA_intro; try reflexivity; [exact HMEM| exact HA0].
        -- replace (ix_flush X =? 4) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb]. rewrite orb_false_r.
           zs. zs. zs. br_cases K4.
           ++ replace (is_mode s <? 16206) with true by (symmetry; apply Z.ltb_lt; lia).
              apply evt_done. do 2 eexists. eapply ILVA_intro; try reflexivity; [exact HMEM| exact HA0].
           ++ replace (is_mode s <? 16206) with false by (symmetry; apply Z.ltb_ge; lia).
              apply evt_done. do 2 eexists. eapply ILVA_intro; try reflexivity; [exact HMEM| exact HA0].
  - replace (is_wsize s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb].
    apply evt_done. do 2 eexists. eapply ILVA_intro; try reflexivity; [exact HMEM| exact HA0].
Qed.

Lemma leaveA_callpre : forall X w Σ x11 x12 ms,
  ILVA RT X w Σ PC_LV_CALL x11 x12 ms -> ix_ok X -> ic_next_out (w_c w) = ir_put (w_r w) -> 0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (ILVC RT X w Σ) ms.
Proof using.   (* [                  ] for -vos; the section variables its callers pass *)
  intros X [s c r] Σ x11 x12 ms HL XO ENO RP. cbn [w_s w_c w_r] in *.
  destruct HL as (x22 & x5 & x6 & x13 & x14 & x15 & x16 & x17 & x19 & x31 & x28 & x7 & F & fc & m & -> & HMEM & HA0).
  pose proof HMEM as ((r0 & retw & v488 & v504 & j0 & j112 & j512 & j520 & Ei & Eo & Ep & FRM) & _ & _ & _ & [ZS _] & ZSH & _).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *. rewrite Ei, Eo, Ep in FRM.
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_lay _ XO) as (S0 & S8 & SLO & _). pose proof (xo_no _ XO) as XNo.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS. rewrite ENO in ZS.
  unfold PC_LV_CALL.
  zs. zs. zs. if_true. zs. zs. zs. zs. zs.
  apply evt_done. eapply ILVC_intro; try reflexivity; [exact HMEM| exact HA0].
Qed.

Lemma leaveA_back : forall X L' K w Σ (t0 t1 t2 s6 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0) (m : mem),   (* [                  ] s6, the 1.4 map *)
  ix_ok X -> IMEMT X L' K w m -> ART RT Σ m ->
  evt asegs (ILTA RT X L' K w Σ)
    (MS (mkR (wz PC_LV_BACK) (wz (ix_spb X)) (ix_gp X) (ix_tp X) t0 t1 t2 (ix_sp X) (wz (ix_spb X)) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (il_S (ix_L X))) (wz (ir_left (w_r w))) (wz (ir_out (w_r w) - ir_left (w_r w))) (wz SHB) s6 (wz (ir_ret (w_r w))) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (wz (il_NI (ix_L X) + ir_next (w_r w))) (wz (ir_have (w_r w))) t3 t4 t5 t6) F (ret_pc (wz PC_LV_BACK)) fc None m (seg_rom asegs)).
Proof using.   (* [                  ] for -vos; the section variables its callers pass *)
  intros until m. intros XO HMEM HA0.
  pose proof HMEM as ((r0 & retw & v488 & v504 & j0 & j112 & j512 & j520 & Ei & Eo & Ep & FRM) & _).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Ei, Eo, Ep in FRM.
  pose proof (xo_stack _ XO) as XSt.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  unfold PC_LV_BACK. rewrite (ret_pc_even 0xa3f80) by lia.
  zs. zs. zs. zs. zs. zs. br_true.
  apply evt_done. eapply ILTA_intro; try reflexivity; [exact HMEM| exact HA0].
Qed.

Lemma ILTA_of_ILVA : forall X w Σ x11 x12 ms, ILVA RT X w Σ PC_LV_TAIL x11 x12 ms -> ILTA RT X (ix_L X) (CP X) w Σ ms.
Proof using.   (* [                  ] for -vos; the section variables its callers pass *)
  intros X w Σ x11 x12 ms (x22 & x5 & x6 & x13 & x14 & x15 & x16 & x17 & x19 & x31 & x28 & x7 & F & fc & m & -> & HMEM & HA0).
  eapply ILTA_intro; try reflexivity; [exact HMEM| exact HA0].
Qed.

(* pc-inflate            (route W, F): g-residue W6/P/Z_infl_leave.bufrule_clang6 verbatim (W5P Z_infl_pure2
   bufrule_clang at every flush 0..6, the flush case split on f < 4 / f >= 4) *)
Lemma bufrule_clang6A : forall f i h o l rt,
  0 <= f <= 6 -> 0 <= i < 2 ^ 32 -> 0 <= h < 2 ^ 32 -> 0 <= o < 2 ^ 32 -> 0 <= l < 2 ^ 32 -> - 2 ^ 31 <= rt < 2 ^ 31 ->
  Z.land (Z.lor (Z.b2z (Z.land (f + -4) 18446744073709551615 <? 1)) (Z.b2z (Z.lor (Z.lxor i h) (Z.lxor o l) <? 1)))
         (Z.b2z (Z.land rt 18446744073709551615 <? 1))
  = Z.b2z ((((wrap32 (i - h) =? 0) && (wrap32 (o - l) =? 0)) || (f =? 4)) && (rt =? 0))%bool.
Proof using.   (* [                  ] for -vos; the section variables its callers pass *)
  intros f i h o l rt Hf Hi Hh Ho Hl Hr.
  rewrite lor_lxor_lt1 by lia.
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  assert (E22 : ((f + -4) mod 2 ^ 64 <? 1) = (f =? 4)).
  { destruct (Z.eqb_spec f 4) as [->|NE]; [reflexivity|]. apply Z.ltb_ge.
    destruct (Z_lt_le_dec f 4) as [L|L].
    - replace ((f + -4) mod 2 ^ 64) with (f + -4 + 2 ^ 64); [lia|]. symmetry. rewrite <- (Z.mod_add _ 1) by lia. apply Z.mod_small. lia.
    - rewrite Z.mod_small by lia. lia. }
  assert (E2 : (rt mod 2 ^ 64 <? 1) = (rt =? 0)).
  { destruct (Z.eqb_spec rt 0) as [->|NE]; [reflexivity|]. apply Z.ltb_ge.
    destruct (Z_lt_le_dec rt 0) as [L|L].
    - replace (rt mod 2 ^ 64) with (rt + 2 ^ 64); [lia|]. symmetry. rewrite <- (Z.mod_add _ 1) by lia. apply Z.mod_small. lia.
    - rewrite Z.mod_small by lia. lia. }
  assert (E3 : (wrap32 (i - h) =? 0) = (i =? h)).
  { rewrite wrap32_mod. destruct (Z.eqb_spec i h) as [->|NE]; [rewrite Z.sub_diag; reflexivity|]. apply Z.eqb_neq.
    destruct (Z_lt_le_dec i h) as [L|L].
    - replace ((i - h) mod 2 ^ 32) with (i - h + 2 ^ 32); [lia|]. symmetry. rewrite <- (Z.mod_add _ 1) by lia. apply Z.mod_small. lia.
    - rewrite Z.mod_small by lia. lia. }
  assert (E4 : (wrap32 (o - l) =? 0) = (o =? l)).
  { rewrite wrap32_mod. destruct (Z.eqb_spec o l) as [->|NE]; [rewrite Z.sub_diag; reflexivity|]. apply Z.eqb_neq.
    destruct (Z_lt_le_dec o l) as [L|L].
    - replace ((o - l) mod 2 ^ 32) with (o - l + 2 ^ 32); [lia|]. symmetry. rewrite <- (Z.mod_add _ 1) by lia. apply Z.mod_small. lia.
    - rewrite Z.mod_small by lia. lia. }
  rewrite E22, E2, E3, E4.
  destruct (f =? 4); destruct ((i =? h) && (o =? l))%bool; destruct (rt =? 0); reflexivity.
Qed.

Lemma leaveA_tail : forall X L' K w Σ ms,
  ILTA RT X L' K w Σ ms -> ix_ok X ->
  0 <= ix_flush X <= 6 -> 0 <= ir_in (w_r w) < 2^32 -> 0 <= ir_have (w_r w) < 2^32 -> 0 <= ir_out (w_r w) < 2^32 -> 0 <= ir_left (w_r w) < 2^32 ->
  - 2^31 <= ir_ret (w_r w) < 2^31 ->
  evt asegs (IRETT RT X L' K (ret_model (ix_flush X) (wrap32 (ir_in (w_r w) - ir_have (w_r w))) (wrap32 (ir_out (w_r w) - ir_left (w_r w))) (w_r w)) w Σ) ms.
Proof using.   (* [                  ] for -vos; the section variables its callers pass *)
  intros X L' K [s c r] Σ ms HL XO RF RI RH RO RL RR. cbn [w_s w_c w_r] in *.
  destruct HL as (x22 & x5 & x6 & x1 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x26 & x30 & x31 & x28 & x7 & F & fc & m & -> & HMEM & HA0).
  pose proof HMEM as ((r0 & retw & v488 & v504 & j0 & j112 & j512 & j520 & Ei & Eo & Ep & FRM) & _).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in FRM. cbn [w_s w_c w_r] in Ei, Eo, Ep. rewrite Ei, Eo, Ep in FRM.
  pose proof (xo_stack _ XO) as XSt.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  cbn [w_s w_c w_r]. unfold PC_LV_TAIL. do 12 zs.   (* [                  ] from the 1.4 tail join                        first *)
  rewrite bufrule_clang6A by lia.
  unfold ret_model. change Z_FINISH with 4. change Z_OK with 0.
  destruct ((((wrap32 (ir_in r - ir_have r) =? 0) && (wrap32 (ir_out r - ir_left r) =? 0)) || (ix_flush X =? 4)) && (ir_ret r =? 0))%bool; cbn [Z.b2z].
  - zs. br_false. zs. apply evt_done. eapply IRETT_intro; try reflexivity; [exact HMEM| exact HA0].
  - zs. br_true. apply evt_done. eapply IRETT_intro; try reflexivity; [exact HMEM| exact HA0].
Qed.
End LEAVE1.

Definition PC_EPI_1B : Z := 0xa4054.
Definition PC_EPI_2 : Z := 0xa4080.

Definition ifake_shF : list cell :=
  [C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11))].

Section Epi.
Variables (X : ictx).

Definition ILE (pc : word) (x22 x5 x6 x1 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x30 x27 x20 x23 x31 x28 x29 x7 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR x1 (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
          (wz SHB) x22 x23 (wz (shad (ix_Fr X))) (wz (ix_Fr X)) x26 x27 x28 x29 x30 x31)
     F pc fc None m (seg_rom asegs).
Hypothesis XO : ix_ok X.

Lemma epiA_1a : forall (h0 h22 h2 : word) (x22 x5 x6 x1 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x30 x27 x20 x23 x31 x28 x29 x7 : word) F (fc : fcsr0) (m : mem),
  rw_cells asegs m (shad (ix_Fr X)) ifake_sh -> rw_cells asegs m (ix_Fr X) [C8 h0; C8 h22; C8 h2] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (x11' : word),
      ms = ILE (wz PC_EPI_1B) x22 x5 x6 x1 (wz (ix_Fr X)) x11' x12 x13 x14 x15 x16 x17 x18 x19 x26 x30 x27 x20 x23 x31 x28 x29 x7 F fc m'
      /\ munch [(shad (ix_Fr X), shad (ix_Fr X) + 8); (ix_Fr X, ix_Fr X + 8)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (shad (ix_Fr X)) ifake_shF /\ rw_cells asegs m' (ix_Fr X) [C8 (wz 1172321806); C8 h22; C8 h2])
    (ILE (wz PC_EPILOGUE) x22 x5 x6 x1 (wz (ix_Fr X)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x30 x27 x20 x23 x31 x28 x29 x7 F fc m).
Proof using XO.
  intros until m. intros SHF HDR MI. unfold ILE, ifake_sh, ifake_shF in *.
  pose proof (xo_fr _ XO) as (F0 & F32 & FLO & FSEG & _). pose proof (xo_stack _ XO) as XSt.
  pose proof (shad_range (ix_Fr X) ltac:(lia)) as SRF. unfold SHB, K_HIGH_SHADOW_hi in SRF.
  unfold shad, SHB in *.
  assert (SEPH : ix_Fr X + 64 <= ix_Fr X / 8 + 2147450880 \/ ix_Fr X / 8 + 2147450880 + 8 <= ix_Fr X) by (clear - F0 FSEG; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(ix_Fr X / 8 + 2147450880, ix_Fr X / 8 + 2147450880 + 8); (ix_Fr X, ix_Fr X + 8)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (EUF : bv_unsigned (wz (ix_Fr X)) = ix_Fr X) by (apply unsigned_lit; lia).
  zhide. unfold PC_EPILOGUE, PC_EPI_1B.
  lstep. ls. lstep. lstep. lstep. lstep. if_false. lstep.
  ls. ls. ls. ls. ls. ls. ls. ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [replace (ix_Fr X / 8 + 2147450880 + 8) with (ix_Fr X / 8 + 2147450888) in MU by lia; exact MU|]. split; [exact WM|]. split; [assumption|]. split; assumption.
Qed.

Lemma epiA_1b : forall (fl : Z) (x : byte) (x22 x5 x6 x1 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x30 x27 x20 x23 x31 x28 x29 x7 : word) F (fc : fcsr0) (m : mem),
  0 < fl < 2^47 -> ro_cells asegs m (ix_Fr X + 56) [C8 (wz fl)] -> rw_cells asegs m fl [C1 x] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem),
      ms = ILE (wz PC_EPI_2) x22 x5 x6 x1 (wz fl) x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x30 x27 x20 x23 x31 x28 x29 x7 F fc m'
      /\ munch [(fl, fl + 1)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ rw_cells asegs m' fl [C1 (Z_to_bv 8 0)])
    (ILE (wz PC_EPI_1B) x22 x5 x6 x1 (wz (ix_Fr X)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x30 x27 x20 x23 x31 x28 x29 x7 F fc m).
Proof using XO.
  intros until m. intros FL0 FLP FLC MI. unfold ILE in *.
  pose proof (xo_fr _ XO) as (F0 & F32 & FLO & FSEG & _). pose proof (xo_stack _ XO) as XSt.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EUF : bv_unsigned (wz (ix_Fr X)) = ix_Fr X) by (apply unsigned_lit; lia).
  assert (EFL : bv_unsigned (wz fl) = fl) by (apply unsigned_lit; lia).
  zhide. unfold PC_EPI_1B, PC_EPI_2.
  lstep. ls. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| assumption].
Qed.

Lemma epiA_2 : forall (x22 x5 x6 x1 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x30 x27 x20 x23 x31 x28 x29 x7 : word) F (fc : fcsr0) (m : mem),
  rw_cells asegs m (bv_unsigned (ix_sp X) + -104) (isaved_cells X) -> mem_inv asegs m ->
  evt asegs (fun ms => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      ms = MS (mkR (ix_ra X) (ix_sp X) (ix_gp X) (ix_tp X) t0 t1 t2 (ix_s0 X) (ix_s1 X) x23 a1 a2 a3 a4 a5 a6 a7 (ix_s2 X) (ix_s3 X) (ix_s4 X) (ix_s5 X) (ix_s6 X) (ix_s7 X) (ix_s8 X) (ix_s9 X) (ix_s10 X) (ix_s11 X) t3 t4 t5 t6)
              F (ret_pc (ix_ra X)) fc None m (seg_rom asegs))
    (ILE (wz PC_EPI_2) x22 x5 x6 x1 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x30 x27 x20 x23 x31 x28 x29 x7 F fc m).
Proof using XO.
  intros until m. intros SAV MI. unfold ILE, isaved_cells, isaved_regs in *.
  pose proof (xo_stack _ XO) as XSt.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  zhide. unfold PC_EPI_2.
  lstep. lstep. do 13 lstep. lstep. lstep.
  apply evt_done. do 14 eexists. reflexivity.
Qed.
End Epi.
