(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralNoteAU LiteralDataAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnp6a.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameOcc4SAU TrampSysStmtSAU D_TAIL_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA ArmFrameSAU ArmFrameEntSA NoteKitA A_keepWA PenvKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_tr_HEAD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DispatchSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require op_name_siteSAU FileCapSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require FileCapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad DslPrimD.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Lemma arm_frame_vnoteSAU : forall (l : list Z) (d : DS), zlength l <= 239 -> 0 <= zlength l -> d_pc d <= d_fe d ->
  arm_frame d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.vnote_dA true l d).
Proof.
  intros l d HL HL0 HPC. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.vnote_dA.
  destruct (d_terse d) eqn:ET; [| destruct (262144 <? d_out_written d + zlength l) eqn:EW];
    (constructor; cbn; try reflexivity; try (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia); try lia).
  all: try (exists []; reflexivity).
  all: try (apply Z.ltb_ge in EW; lia).
  all: try (exists [l]; reflexivity).
  all: unfold ARM_TICKS_MAX; lia.
Qed.

Section DHeadSAU.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameOcc4SAU.stack_malloc_occ4 AHEAPa.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.

  Lemma G_FSIZE_SAU : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (s : SysState.sysS)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m s -> mem_inv psegsAUS m ->
    bv_and ra (bv_not (Z_to_bv 64 1)) = ra ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (forall y1 : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (SysState.sysm_file_size s)) y1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR ra fc None m (seg_rom psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_tramp_sysm_file_size) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros SC MI EV RIMG K.
    pose proof SC as SC0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells in SC.
    destruct SC as (C0 & C1 & C2 & C3 & C4 & WF).
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app psegsAUS _ _
                         [C8 (Z_to_bv 64 (SysState.s_size s))] _) C1) as [HSZ _].
    match type of HSZ with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 8)) in HSZ by reflexivity end.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    assert (A0 : Z.land (Z.land (bv_unsigned (Z_to_bv 8 (SysState.b2z (SysState.s_absent s))) + -1) 18446744073709551615)
                        (Z.land (SysState.s_size s) 18446744073709551615) = SysState.sysm_file_size s).
    { destruct WF as (_ & _ & _ & _ & _ & _ & _ & _ & SZ). unfold SysState.sysm_file_size.
      change 18446744073709551615 with (Z.ones 64).
      destruct (SysState.s_absent s); cbn [SysState.b2z].
      - change (bv_unsigned (Z_to_bv 8 1)) with 1. replace (1 + -1) with 0 by lia.
        rewrite !Z.land_0_l. reflexivity.
      - change (bv_unsigned (Z_to_bv 8 0)) with 0. replace (0 + -1) with (-1) by lia.
        rewrite Z.land_m1_l, Z.land_comm, !Z.land_ones by lia.
        rewrite (Z.mod_small (SysState.s_size s)) by lia. rewrite (Z.mod_small (SysState.s_size s)) by lia. reflexivity. }
    rewrite A0.
    unfold ret_pc. rewrite EV. apply K.
  Qed.

  Lemma D_HEAD_UAU : forall k, (k < 59)%N ->
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA)
           (gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      dsl_call_preA RESV librep hp AI exit_kitA F RNG k d s gp tp fc m ->
      ((k < 28)%N \/ SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG
        (fun ms' => exists (FB : Z) (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s6' s7' s8' s9' t3' t4' t5' t6' : word)
                           (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (lo mid : list byte),
           ms' = MS (arm_regsSAU F FB (wz 2) ra' gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7'
                                s6' s7' s8' s9' (wz SHB) (wz (V_A F)) t3' t4' t5' t6')
                    FR' (wz (SAU_ARM_ENTRY k)) fc' None m' (seg_rom psegsAUS)
           /\ frm0 fc'
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
                (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC)
           /\ MemInvA librep hp AI (arm_ctxA F FB) RNG d s m' /\ dfk_tailA F FB m'
           /\ dframeA F FB lo mid (dsl_savesA (wz SAU_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) m' /\ dfkA FB m'
           /\ presFA AI F (fun _ => False) m m')
        (dsl_entry_msA F k gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).
  Proof.
    intros k Hk F RNG d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m PRE CAP.
    destruct PRE as (_ & AOK & ESP & FPA & (c & MC) & DI & ROOM & NB & ARV & (fr & FRM) & EGP & ETP & FC0 & EK & GZR & STOP).
    destruct MC as (LA & LBL & errv & MO).
    change (MemInvAo librep hp AI F RNG d s m c LA LBL errv) in MO.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & ERRV & SYS & SB & GZ).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & ATP & FAKE & FKA & VFK & SMF4 & U2 & U1 & VR & VIM
                       & VAB & SMF0 & SMF3 & AT).
    pose proof FPA as (RSTK & RSTKSH & RIMG & RIMGSH & RFK & RV & RVSH & RFR & RFRSH).
    pose proof RT as (SHB0 & UAR0 & UGOT & _ & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    subst tp.
    unfold dsl_entry_msA.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut; [| intros ms' HX; exact HX].
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_tr_HEAD.SAU_tr_HEAD AI HSM4 _ RNG (ac_L F) (psa_m s)
              (LBa F LA LBL) m (ac_sp F) (V_A F) (ac_sp F - ARM_STACK_A)).
    - exact A32.
    - lia.
    - exact STOP.
    - unfold ARM_STACK_A. lia.
    - unfold ARM_STACK_A. lia.
    - unfold ARM_STACK_A. lia.
    - replace ((ac_sp F - 224)%Z) with (ac_s1 F) by (unfold SAU_DS_FRAME in ESP; lia). exact FRM.
    - exact MI.
    - exact (proj2 (stk_split psegsAUS m (ac_lo F) (ac_sp F - ARM_STACK_A) (ac_sp F) STK ltac:(unfold ARM_STACK_A; lia))).
    - exact UAR0.
    - exact SHB0.
    - exact UGOT.
    - replace ((ac_sp F - (ac_sp F - ARM_STACK_A))%Z) with ARM_STACK_A by lia. exact SZS0.
    - replace ((ac_sp F - (ac_sp F - ARM_STACK_A))%Z) with ARM_STACK_A by lia. exact SW0.
    - exact HP.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.lb_ablk_LBa AI _ _ _ F LA LBL m HP FKA).
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.sm_free_LBa. exact SMF4.
    - exact FAKE.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RSTK| unfold ARM_STACK_A; lia| lia].
    - exact RIMG.
    - exact RFK.
    - intros m' FB lo' mid hj y1 y5 y6 y7 y10 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31
        AGO FKK GRO MI' ST' UAR' SHB' UGOT' SZ' SW' FBP FB64 FBK FBL FBH HA' FRM' HDR LOC FLG SHP.
       
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
        as (_ & _ & _ & _ & _ & _ & LF1 & LF2).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in LF1.
      assert (OUTF : forall a, 0 <= a ->
                (a < AddrAUS.img_hi \/ (ac_sp F <= a < 2^47) \/ (SHB <= a < SHB + AddrAUS.img_hi / 8)
                 \/ (shadow_of (ac_sp F) <= a < shadow_of (2^47))) ->
                ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out (ac_L F) ++ stk_out (ac_sp F) 4320) a).
      { intros a A0 HA0. pose proof FAKE as FK.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out stk_out app
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
        clear - A0 HA0 FK LF1 LF2 AL AH ALO LOS SPAB AB47 A32.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
        unfold shadow_of, nshz, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
        Z.div_mod_to_equations. lia. }
      assert (KCa : forall a, 0 <= a < 2^64 ->
                ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out (ac_L F) ++ stk_out (ac_sp F) 4320) a ->
                m' (Mem.wa a) = m (Mem.wa a)).
      { intros a Ha N. apply AGO. rewrite Mem.wa_unsigned by lia. exact N. }
      assert (KCb : forall a, 0 <= a < 2^64 ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block (LBa F LA LBL) a ->
                m' (Mem.wa a) = m (Mem.wa a)).
      { intros a Ha B. exact (FKK a Ha (or_introl B)). }
      assert (KCc : forall a', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake (LBa F LA LBL) a' ->
                0 <= shadow_of a' < 2^64 -> m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))).
      { intros a' IF Ha. exact (FKK (shadow_of a') Ha (or_intror (ex_intro _ a' (conj IF eq_refl)))). }
      assert (KCd : forall p A n a',
                In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n) (LBa F LA LBL) ->
                A <= a' < A + n -> m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))).
      { intros p A n a' IN Hr.
        exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a'
                        HP IN HA' (or_intror IN) Hr)). }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.wmono_grow psegsAUS m m' GRO) as WMO.
      assert (SHM : forall a', 0 <= a' < 2^64 -> 0 <= shadow_of a' < 2^64 /\ shadow_of a' = a' / 8 + SHB).
      { intros a' A0. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
        split; [| reflexivity]. Z.div_mod_to_equations. lia. }
      enough (HMO' : MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m' c LA LBL errv).
      pose proof HMO' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & _ & _ & SYS' & _ & _).
      match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ ?P _ =>
        enough (POSTm : forall ra' y0 y1 : word,
          P (MS (mkR ra' (wz (ac_sp F - 224)) gp (wz RATP_A) y5 y6 y7 (wz (ac_sp F)) (wz (ac_sp F - 224)) y0 y1 y12 (wz 28)
                     y14 y15 y16 y17 (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) s6 s7 s8 s9 (wz SHB) (wz (V_A F))
                     y28 y29 y30 y31)
                FR (wz (SAU_ARM_ENTRY k)) fc None m' (seg_rom psegsAUS))) end.
      { destruct (N.lt_ge_cases k 28) as [Hlt|Hge].
        - zstep. brF_t Br. clear Br.
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D_TAIL_SAU.D_TAIL_SAU k Hk); [exact MI'| exact RIMG|].
          intros y0 y1'. apply POSTm.
        - zstep. brF_f Br. clear Br.
          zstep.
          assert (HSZ : SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
            by (destruct CAP as [Hc|Hc]; [lia| exact Hc]).
          unfold SysState.FILE_MAX in HSZ.
          assert (SZB : 0 <= SysState.sysm_file_size (zt_sys (d_t d)) < 2 ^ 64).
          { pose proof SYS' as SC. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells in SC.
            destruct SC as (_ & _ & _ & _ & _ & SW). destruct SW as (_ & _ & _ & _ & _ & _ & _ & _ & SZ).
            unfold SysState.sysm_file_size. destruct (SysState.s_absent _); lia. }
          eapply (G_FSIZE_SAU _ RNG (zt_sys (d_t d))); [exact SYS'| exact MI'| apply bv_eq; vm_compute; reflexivity| exact RIMG|].
          intros y1'.
          zstep. zstep. zstep. brF_t Br. clear Br.
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D_TAIL_SAU.D_TAIL_SAU k Hk); [exact MI'| exact RIMG|].
          intros y0 y2'. apply POSTm. }
       
      { intros ra' z0 z1.
        exists FB, ra', y5, y6, y7, z0, z1, y12, (wz 28), y14, y15, y16, y17, s6, s7, s8, s9, y28, y29, y30, y31, FR, fc, m', lo',
          mid.
        split. { unfold arm_regsSAU. replace (ac_s1 F) with (ac_sp F - 224) by (unfold SAU_DS_FRAME in ESP; lia). reflexivity. }
        split; [exact FC0|].
        split; [exact FBK|].
        split; [exists c, LA, LBL, errv; exact HMO'|].
        split; [unfold dfk_tailA; exact FLG|].
        split. { unfold dframeA. replace (ac_s1 F) with (ac_sp F - 224) by (unfold SAU_DS_FRAME in ESP; lia). exact FRM'. }
        split; [split; [exact HDR| split; [exists hj; exact LOC| exact SHP]]|].
        intros a Ha C. split; [| intros W; exact (WMO (Mem.wa a) W)].
        unfold aclientA in C.
        destruct C as [[C _]|[(b & Hb & C)|[(b & Hb & C & _)|[(C & _)|(a' & [C|(b & Hb & C)] & _ & ->)]]]].
        - apply KCa; [exact Ha|]. apply OUTF; [lia| right; left; lia].
        - apply KCb; [exact Ha|]. exists (to_ablock b). split; [apply In_LBa_l; apply in_or_app; left; exact Hb|].
          destruct b as [[p A] n]. unfold ab3_addr, ab3_size in C. cbn in C |- *. lia.
        - apply KCb; [exact Ha|]. exists b. split; [apply In_LBa_fk; exact Hb| exact C].
        - destruct C as (iv & IN & Hr).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
          apply KCa; [exact Ha|]. apply OUTF; [lia| left; lia].
        - pose proof (SHM a' ltac:(lia)) as (S1 & E1). pose proof (SHM (ac_sp F) ltac:(lia)) as (_ & E2).
          pose proof (SHM (2^47) ltac:(lia)) as (_ & E3).
          apply KCa; [exact Ha|]. apply OUTF; [lia|]. right; right; right. rewrite E1, E2, E3.
          clear - C. Z.div_mod_to_equations. lia.
        - destruct b as [kind A n]. pose proof (FKA _ Hb) as BK. cbn in C, BK.
          destruct kind as [p|cls].
          + apply (KCd p A n a'); [apply In_LBa_fk; exact Hb| exact C].
          + apply KCc; [exists cls, A, n; split; [apply In_LBa_fk; exact Hb| exact C]|].
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
            pose proof (SHM a' ltac:(lia)) as (S1 & _). exact S1. }
       
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.minv_keepA librep hp AI LR_FRAME GS_FRAME
                 F (arm_ctxA F FB) RNG d s m c LA LBL errv m').
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.fk_onlyA, arm_ctxA, push_fkA. cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L].
          repeat split; reflexivity.
        - exact (actx_okA_site F AOK).
        - exact MO.
        - destruct VFK as (cf & INF & VSZ).
          assert (FS : 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)
            by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.fk_fsize_1024; unfold SAU_V_OFF, SAU_V_SIZE in VSZ; lia).
          intros x Hx Kx. split; [| intros W; exact (WMO (Mem.wa x) W)].
          destruct Kx as [Kx|[Kx|[(b & Hb & Kx)|[Kx|(a' & [Kx|Kx] & ->)]]]].
          + apply KCa; [exact Hx|]. apply OUTF; [lia| left].
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in Kx. lia.
          + apply KCa; [exact Hx|]. apply OUTF; [lia| right; left; lia].
          + apply KCb; [exact Hx|]. exists (to_ablock b). split; [apply In_LBa_l; exact Hb|].
            destruct b as [[p A] n]. unfold ab3_addr, ab3_size in Kx. cbn in Kx |- *. lia.
          + apply KCb; [exact Hx|]. exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cf) (ac_fr F)
                                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)).
            split; [apply In_LBa_fk; exact INF| cbn; lia].
          + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in Kx.
            pose proof (SHM a' ltac:(lia)) as (S1 & E1).
            apply KCa; [exact Hx|]. apply OUTF; [lia|]. right; right; left. rewrite E1.
            clear - Kx. unfold SHB. Z.div_mod_to_equations. lia.
          + apply KCc; [| exact Hx].
            exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf).
            split; [apply In_LBa_fk; exact INF| lia].
        - exact MI'.
        - pose proof (stk_split psegsAUS m (ac_lo F) (ac_sp F - ARM_STACK_A) (ac_sp F) STK ltac:(unfold ARM_STACK_A; lia))
            as (STL & _).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_keepWA.stk_growK m m' _ _ STL GRO) as STL'.
          unfold arm_ctxA, push_fkA. cbn [ac_lo ac_sp].
          exact (stk_merge psegsAUS m' (ac_lo F) (ac_sp F - ARM_STACK_A) (ac_sp F) STL' ST' ltac:(unfold ARM_STACK_A; lia)).
        - unfold arm_ctxA, push_fkA. cbn [ac_sp].
          replace ((ac_sp F - (ac_sp F - ARM_STACK_A))%Z) with ARM_STACK_A in SZ' by lia. exact SZ'.
        - unfold arm_ctxA, push_fkA. cbn [ac_sp].
          replace ((ac_sp F - (ac_sp F - ARM_STACK_A))%Z) with ARM_STACK_A in SW' by lia. exact SW'.
        - unfold arm_ctxA, push_fkA. cbn [ac_L].
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_perm AI); [| exact HA'].
          unfold LBa, push_fkA, ds_fkblkA, SAU_DS_FKC. cbn [ac_lb ac_fk].
          apply Permutation_middle.
        - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PenvKeepSAU.penvA_m_munchSAU
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.fr_ivs
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out (ac_L F) ++ stk_out (ac_sp F) 4320))).
          + intros A n H1 H2 H3.
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.fr_ivs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out
                 stk_out app disjoint_from].
            pose proof FAKE as FK. clear - H1 H2 H3 FK LF1 LF2 AL AH ALO LOS SPAB AB47 A32.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
            unfold shadow_of, nshz, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
            rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
            Z.div_mod_to_equations. repeat split; lia.
          + intros A n H1 H2 H3.
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.fr_ivs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out
                 stk_out app disjoint_from].
            pose proof FAKE as FK. clear - H1 H2 H3 FK LF1 LF2 AL AH ALO LOS SPAB AB47 A32.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
            unfold shadow_of, nshz, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
            rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
            Z.div_mod_to_equations. repeat split; lia.
          + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.agree_out_munch _ m m' AGO).
          + exact WMO.
          + exact (proj1 PEN). }
  Qed.

   
  Hypothesis OPN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.op_name_siteSAU.A_dsl_op_name_SAU_stmt.
  Hypothesis NOTE : LiteralNoteAU.note_site_runtime librep hp AI.
  Hypothesis OPN_TAB_A : forall F RNG d s m, MemInvA librep hp AI F RNG d s m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.op_name_siteSAU.opn_table_cells m
    /\ shz psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.op_name_siteSAU.A_OPN_TABLE
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.op_name_siteSAU.OPN_TABLE_LEN.

  Lemma D_HEAD_OAU : forall k, (k < 59)%N ->
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA)
           (gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      dsl_call_preA RESV librep hp AI exit_kitA F RNG k d s gp tp fc m ->
      (28 <= k)%N -> SysState.FILE_MAX < SysState.sysm_file_size (zt_sys (d_t d)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG
        (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
                     zser_def zser_inf zser_gz zser_fd) k d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ exists (FB : Z) (m1 : mem),
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
                  (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC)
                /\ presFA AI F (fun _ => False) m m1 /\ dfk_tailA F FB m1
                /\ arm_postSAU librep hp AI F FB k d m1
                     (dsl_savesA (wz SAU_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) gp tp r s' RNG' ms')
        (dsl_entry_msA F k gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).
  Proof.
    intros k Hk F RNG d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m PRE H28 HCAP.
    destruct PRE as (_ & AOK & ESP & FPA & (c & MC) & DI & ROOM & NB & ARV & (fr & FRM) & EGP & ETP & FC0 & EK & GZR & STOP).
    destruct MC as (LA & LBL & errv & MO).
    change (MemInvAo librep hp AI F RNG d s m c LA LBL errv) in MO.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & ERRV & SYS & SB & GZ).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & ATP & FAKE & FKA & VFK & SMF4 & U2 & U1 & VR & VIM
                       & VAB & SMF0 & SMF3 & AT).
    pose proof FPA as (RSTK & RSTKSH & RIMG & RIMGSH & RFK & RV & RVSH & RFR & RFRSH).
    pose proof RT as (SHB0 & UAR0 & UGOT & _ & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    subst gp tp.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    unfold dsl_entry_msA.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut; [| intros ms' HX; exact HX].
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_tr_HEAD.SAU_tr_HEAD AI HSM4 _ RNG (ac_L F) (psa_m s)
              (LBa F LA LBL) m (ac_sp F) (V_A F) (ac_sp F - ARM_STACK_A)).
    - exact A32.
    - lia.
    - exact STOP.
    - unfold ARM_STACK_A. lia.
    - unfold ARM_STACK_A. lia.
    - unfold ARM_STACK_A. lia.
    - replace ((ac_sp F - 224)%Z) with (ac_s1 F) by (unfold SAU_DS_FRAME in ESP; lia). exact FRM.
    - exact MI.
    - exact (proj2 (stk_split psegsAUS m (ac_lo F) (ac_sp F - ARM_STACK_A) (ac_sp F) STK ltac:(unfold ARM_STACK_A; lia))).
    - exact UAR0.
    - exact SHB0.
    - exact UGOT.
    - replace ((ac_sp F - (ac_sp F - ARM_STACK_A))%Z) with ARM_STACK_A by lia. exact SZS0.
    - replace ((ac_sp F - (ac_sp F - ARM_STACK_A))%Z) with ARM_STACK_A by lia. exact SW0.
    - exact HP.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.lb_ablk_LBa AI _ _ _ F LA LBL m HP FKA).
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.sm_free_LBa. exact SMF4.
    - exact FAKE.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RSTK| unfold ARM_STACK_A; lia| lia].
    - exact RIMG.
    - exact RFK.
    - intros m' FB lo' mid hj y1 y5 y6 y7 y10 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31
        AGO FKK GRO MI' ST' UAR' SHB' UGOT' SZ' SW' FBP FB64 FBK FBL FBH HA' FRM' HDR LOC FLG SHP.
       
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
        as (_ & _ & _ & _ & _ & _ & LF1 & LF2).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in LF1.
      assert (OUTF : forall a, 0 <= a ->
                (a < AddrAUS.img_hi \/ (ac_sp F <= a < 2^47) \/ (SHB <= a < SHB + AddrAUS.img_hi / 8)
                 \/ (shadow_of (ac_sp F) <= a < shadow_of (2^47))) ->
                ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out (ac_L F) ++ stk_out (ac_sp F) 4320) a).
      { intros a A0 HA0. pose proof FAKE as FK.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out stk_out app
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
        clear - A0 HA0 FK LF1 LF2 AL AH ALO LOS SPAB AB47 A32.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
        unfold shadow_of, nshz, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
        Z.div_mod_to_equations. lia. }
      assert (KCa : forall a, 0 <= a < 2^64 ->
                ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out (ac_L F) ++ stk_out (ac_sp F) 4320) a ->
                m' (Mem.wa a) = m (Mem.wa a)).
      { intros a Ha N. apply AGO. rewrite Mem.wa_unsigned by lia. exact N. }
      assert (KCb : forall a, 0 <= a < 2^64 ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block (LBa F LA LBL) a ->
                m' (Mem.wa a) = m (Mem.wa a)).
      { intros a Ha B. exact (FKK a Ha (or_introl B)). }
      assert (KCc : forall a', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake (LBa F LA LBL) a' ->
                0 <= shadow_of a' < 2^64 -> m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))).
      { intros a' IF Ha. exact (FKK (shadow_of a') Ha (or_intror (ex_intro _ a' (conj IF eq_refl)))). }
      assert (KCd : forall p A n a',
                In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n) (LBa F LA LBL) ->
                A <= a' < A + n -> m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))).
      { intros p A n a' IN Hr.
        exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a'
                        HP IN HA' (or_intror IN) Hr)). }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.wmono_grow psegsAUS m m' GRO) as WMO.
      assert (SHM : forall a', 0 <= a' < 2^64 -> 0 <= shadow_of a' < 2^64 /\ shadow_of a' = a' / 8 + SHB).
      { intros a' A0. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
        split; [| reflexivity]. Z.div_mod_to_equations. lia. }
      enough (HMO' : MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m' c LA LBL errv).
      pose proof HMO' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & _ & _ & SYS' & _ & _).
      assert (SZB : 0 <= SysState.sysm_file_size (zt_sys (d_t d)) < 2 ^ 64).
      { pose proof SYS' as SC. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells in SC.
        destruct SC as (_ & _ & _ & _ & _ & SW). destruct SW as (_ & _ & _ & _ & _ & _ & _ & _ & SZ).
        unfold SysState.sysm_file_size. destruct (SysState.s_absent _); lia. }
      pose proof HCAP as HSZ. unfold SysState.FILE_MAX in HSZ.
       
      zstep. brF_f Br. clear Br.
      zstep.
      eapply (G_FSIZE_SAU _ RNG (zt_sys (d_t d))); [exact SYS'| exact MI'| apply bv_eq; vm_compute; reflexivity| exact RIMG|].
      intros y1'.
      zstep. zstep. zstep. brF_f Br. clear Br.
       
      zstep.
      eapply (G_FSIZE_SAU _ RNG (zt_sys (d_t d))); [exact SYS'| exact MI'| apply bv_eq; vm_compute; reflexivity| exact RIMG|].
      intros y1''.
      zstep. zstep. zstep.
       
      assert (MIA2 : MemInvA librep hp AI (arm_ctxA F FB) RNG d s m') by (exists c, LA, LBL, errv; exact HMO').
      destruct (OPN_TAB_A _ _ _ _ _ MIA2) as (OTC & OTZ).
      pose proof HMO' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK' & _).
      pose proof (stk_split psegsAUS m' (ac_lo F) (ac_sp F - 224) (ac_sp F) STK' ltac:(unfold ARM_STACK_A; lia))
        as (STLo & STHi).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
      { eapply (OPN RNG k (ac_sp F - 224) (ac_lo F) m' FR fc).
        - lia.
        - exact MI'.
        - exact OTC.
        - exact STLo.
        - unfold ARM_STACK_A; lia.
        - lia.
        - exact SHB'.
        - exact OTZ.
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RSTK| lia| lia].
        - exact RIMG.
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RIMGSH| |];
            (apply Z.leb_le; vm_compute; reflexivity). }
      intros ms2 (x11 & x12 & An & m2 & -> & MU2 & WM2 & MI2 & ST2 & SB2 & OT2 & HSTR).
       
      pose proof HMO' as (_ & _ & _ & _ & _ & HP' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZS0' & SW0'
                          & _ & _ & _ & PEN' & _).
      assert (HMO2 : MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m2 c LA LBL errv).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.minv_keepA librep hp AI LR_FRAME GS_FRAME
                 (arm_ctxA F FB) (arm_ctxA F FB) RNG d s m' c LA LBL errv m2).
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.fk_onlyA. repeat split.
        - exact (actx_site_pushA F FB AOK FBK).
        - exact HMO'.
        - intros x Hx Kx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.rawkeepA.
          split; [| intros W; exact (WM2 (Mem.wa x) W)].
          apply MU2. rewrite Mem.wa_unsigned by lia. cbn. split; [| exact I].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.keepA, arm_ctxA, push_fkA in Kx.
          cbn [ac_sp ac_lb ac_fr] in Kx.
          destruct Kx as [Kx|[Kx|[(b & Hb & Kx)|[Kx|(a' & Ka & ->)]]]].
          + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in Kx. unfold ARM_STACK_A in LOS. lia.
          + lia.
          + pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m b HP Hb)
              as (_ & _ & BR).
            unfold ARM_STACK_A in LOS. lia.
          + destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as BK. cbn in BK.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
            assert (FS : 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)
              by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.fk_fsize_1024; unfold SAU_V_OFF, SAU_V_SIZE in VSZ; lia).
            unfold ARM_STACK_A in LOS. lia.
          + assert (A47 : 0 <= a' < 2 ^ 47).
            { destruct Ka as [Ka|Ka].
              - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in Ka. lia.
              - destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as BK. cbn in BK.
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
                assert (FS : 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)
                  by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.fk_fsize_1024; unfold SAU_V_OFF, SAU_V_SIZE in VSZ; lia).
                lia. }
            pose proof (SHM a' ltac:(lia)) as (_ & E1). rewrite E1. unfold SHB. unfold ARM_STACK_A in LOS.
            Z.div_mod_to_equations. lia.
        - exact MI2.
        - unfold arm_ctxA, push_fkA. cbn [ac_lo ac_sp].
          apply (stk_merge psegsAUS m2 (ac_lo F) (ac_sp F - 224) (ac_sp F)); [exact ST2| | unfold ARM_STACK_A in LOS; lia].
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stk_munchA; [exact STHi| exact MU2| exact WM2|].
          cbn [disjoint_from]. repeat split; lia.
        - unfold stk_shz0 in *. unfold arm_ctxA, push_fkA in *. cbn [ac_sp] in *.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.shz0_munchA; [exact SZS0'| exact MU2|].
          cbn [disjoint_from]. clear - LOS ALO AL AH AB47 SPAB A32.
          unfold ARM_STACK_A, shadow_of, nshz, SHB in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. repeat split; lia.
        - unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW0'| exact WM2].
        - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HP'| exact MU2| exact WM2|].
          constructor; [| constructor]. cbn [fst snd].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range. left.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_app_range. left.
          unfold ARM_STACK_A in LOS. lia.
        - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PenvKeepSAU.penvA_m_munchSAU [(ac_sp F - 224 - 16, ac_sp F - 224)]).
          + intros A0 n H1 H2 H3. cbn [disjoint_from]. unfold ARM_STACK_A in LOS. repeat split; lia.
          + intros A0 n H1 H2 H3. cbn [disjoint_from]. unfold SHB in *.
            Z.div_mod_to_equations.
            unfold ARM_STACK_A in LOS. repeat split; lia.
          + exact MU2.
          + exact WM2.
          + exact (proj1 PEN'). }
      unfold ret_pc.
      match goal with |- context [bv_and (Z_to_bv 64 ?x) (bv_not (Z_to_bv 64 1))] =>
        replace (bv_and (Z_to_bv 64 x) (bv_not (Z_to_bv 64 1))) with (Z_to_bv 64 x) by (apply bv_eq; vm_compute; reflexivity) end.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
       
      cbn [dtD_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA DslZlibDS.zlib_targetS
           DslZlibDS.zlib_targetS_e].
      unfold DslZlibDS.z_stepS.
      replace (k =? 27)%N with false by (symmetry; apply N.eqb_neq; lia).
      replace (28 <=? k)%N with true by (symmetry; apply N.leb_le; lia).
       
      assert (TG : forall (f : zt -> MD PStateA aptrA zt zobj Z)
                     (Q0 : Z * DS -> PStateA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> machine_state -> Prop)
                     (ms0 : machine_state),
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (f (d_t d) d) s Q0 ms0 ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (DslMonad.bindD DslPrimD.tget f d) s Q0 ms0)
        by (intros f Q0 ms0 H; exact H).
      apply TG. cbv beta.
      replace (SysState.FILE_MAX <? SysState.sysm_file_size (zt_sys (d_t d))) with true
        by (symmetry; apply Z.ltb_lt; exact HCAP).
      cbv iota. unfold DslMonad.bindD.
       
      assert (lit : forall a name, LiteralDataAU.literal_check a name = true ->
        CalleeSnp6a.astr_ok RNG m2 a name).
      { intros a name checked. apply LiteralDataAU.literal_checked; [exact checked|exact MI2| |].
        - apply (fun H : glob_shzSAU m2 => proj1 H). unfold MemInvAo in HMO2. tauto.
        - exact (proj1 (proj2 (proj2 (proj2 FPA)))). }
      assert (name_ok := lit An _ HSTR).
      assert (ANB : 0 <= An < 2 ^ 64).
      { pose proof HSTR as B. unfold LiteralDataAU.literal_check in B.
        repeat rewrite Bool.andb_true_iff in B. destruct B as (((((((_ & _) & _) & LT) & L) & _) & _) & _).
        apply Z.leb_le in L. apply Z.ltb_lt in LT. lia. }
      assert (BVU : forall x, 0 <= x < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 x) = x).
      { intros x Hx. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia. }
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
      { eapply (NOTE (arm_ctxA F FB) RNG d s m2 c FileCapS.FMT_file_capS _
                  [Printf_model.PA_lu (SysState.sysm_file_size (zt_sys (d_t d)));
                   Printf_model.PA_s (DslZlibDS.op_nameS k); Printf_model.PA_u SysState.FILE_MAX]
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_FMT_FILECAP (ac_sp F - 224) []).
        - exact (actx_site_pushA F FB AOK FBK).
        - exact FPA.
        - exists LA, LBL, errv. exact HMO2.
        - exact (push_sm_free_neqA F FB 0 SAU_DS_FKC ltac:(unfold SAU_DS_FKC; lia) SMF0).
        - destruct SMF3 as (p31 & p32 & P31 & _ & _ & N31 & _).
          exact (push_sm_free_neqA F FB 3 SAU_DS_FKC ltac:(unfold SAU_DS_FKC; lia) (ex_intro _ p31 (conj P31 N31))).
        - unfold arm_ctxA, push_fkA. cbn [ac_sp].
          unfold ARM_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A. lia.
        - change (zlength (@nil word)) with 0. unfold arm_ctxA, push_fkA. cbn [ac_sp]. lia.
        - clear - A32 ESP. unfold SAU_DS_FRAME in *. Z.div_mod_to_equations. lia.
        - cbn [u64s]. apply bytes_at_nil. lia.
        - destruct FileCapSAU.fmt_static_file_capSAU as (literal & nul & pass).
          split; [apply lit; exact literal|now split].
        - cbn [CalleeSnp6a.aargs_ok app].
          split; [| split; [| split; [| exact I]]].
          + cbn [CalleeSnp6a.aarg_ok]. split; [exact SZB| apply BVU; exact SZB].
          + cbn [CalleeSnp6a.aarg_ok]. rewrite (BVU An ANB). exact name_ok.
          + exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FileCapSAU.file_max_argSAU.
        - apply FileCapS.line_file_capS. exact SZB.
        - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FileCapSAU.fp_calls_file_capSAU _ k).
        - exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FileCapSAU.file_cap_line_okSAU _ k)).
        - exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FileCapSAU.file_cap_line_okSAU _ k)).
        - destruct ROOM as ((HPC & HAN & HOB) & _). unfold ARM_OUT_MAX, ARM_NOTES_MAX in HOB. lia.
        - exact FC0. }
       
      intros [u d'] s' RNG' ms' (FPK & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                                 & FR' & fc' & m3 & -> & Hfc' & Ed' & HMC' & HPV & HMU & HWM & HKP).
      cbn [fst snd] in Ed', HMC' |- *.
      cbv beta iota.
      unfold DslPrimD.ret, DslMonad.retD.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
      unfold ret_pc.
      match goal with |- context [bv_and (Z_to_bv 64 ?x) (bv_not (Z_to_bv 64 1))] =>
        replace (bv_and (Z_to_bv 64 x) (bv_not (Z_to_bv 64 1))) with (Z_to_bv 64 x) by (apply bv_eq; vm_compute; reflexivity) end.
      zstep. zstep.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
       
      split; [exact FPK|].
      exists FB, m'.
      split; [exact FBK|].
      split.
      {  
        intros a Ha C. split; [| intros W; exact (WMO (Mem.wa a) W)].
        unfold aclientA in C.
        destruct C as [[C _]|[(b & Hb & C)|[(b & Hb & C & _)|[(C & _)|(a' & [C|(b & Hb & C)] & _ & ->)]]]].
        - apply KCa; [exact Ha|]. apply OUTF; [lia| right; left; lia].
        - apply KCb; [exact Ha|]. exists (to_ablock b). split; [apply In_LBa_l; apply in_or_app; left; exact Hb|].
          destruct b as [[p A] n]. unfold ab3_addr, ab3_size in C. cbn in C |- *. lia.
        - apply KCb; [exact Ha|]. exists b. split; [apply In_LBa_fk; exact Hb| exact C].
        - destruct C as (iv & IN & Hr).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
          apply KCa; [exact Ha|]. apply OUTF; [lia| left; lia].
        - pose proof (SHM a' ltac:(lia)) as (S1 & E1). pose proof (SHM (ac_sp F) ltac:(lia)) as (_ & E2).
          pose proof (SHM (2^47) ltac:(lia)) as (_ & E3).
          apply KCa; [exact Ha|]. apply OUTF; [lia|]. right; right; right. rewrite E1, E2, E3.
          clear - C. Z.div_mod_to_equations. lia.
        - destruct b as [kind A n]. pose proof (FKA _ Hb) as BK. cbn in C, BK.
          destruct kind as [p|cls].
          + apply (KCd p A n a'); [apply In_LBa_fk; exact Hb| exact C].
          + apply KCc; [exists cls, A, n; split; [apply In_LBa_fk; exact Hb| exact C]|].
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
            pose proof (SHM a' ltac:(lia)) as (S1 & _). exact S1. }
      split; [unfold dfk_tailA; exact FLG|].
       
      assert (FBV : FB + 1024 <= V_A F \/ V_A F + SAU_V_SIZE <= FB).
      { destruct VFK as (cf & INF & VSZ).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA') as ND.
        apply NoDup_cons_iff in ND. destruct ND as [NI _].
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_fk F LA LBL _ INF) as INV.
        assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 4) FB
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 4)
                     <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cf) (ac_fr F)
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf))
          by (intro E; rewrite E in NI; exact (NI INV)).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA'
                      (or_introl eq_refl) (or_intror INV) NE) as D.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in D.
        replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 4) with 1024 in D
          by (vm_compute; reflexivity).
        unfold V_A. unfold SAU_V_OFF, SAU_V_SIZE in *. lia. }
       
      assert (KR : forall x, ac_sp F - 224 <= x < ac_sp F ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m' m3 x).
      { intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep.
        assert (E : m3 (Mem.wa x) = m' (Mem.wa x)).
        { rewrite (HKP x ltac:(lia)). apply MU2. rewrite Mem.wa_unsigned by lia. cbn. split; [lia| exact I]. }
        split; [unfold mrd; rewrite E; reflexivity| intros W; exact (HWM _ (WM2 _ W))]. }
       
      assert (KF : forall x, (FB <= x < FB + 1024) \/ (shadow_of FB <= x < shadow_of FB + 128) ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m' m3 x).
      { intros x Hx.
        pose proof FBK as BK. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
        pose proof (SHM FB ltac:(lia)) as (_ & EFB).
        assert (X64 : 0 <= x < ATOP) by (rewrite EFB in Hx; unfold SHB in Hx; Z.div_mod_to_equations; lia).
        assert (E2 : m2 (Mem.wa x) = m' (Mem.wa x)).
        { apply MU2. rewrite Mem.wa_unsigned by lia. cbn. split; [| exact I]. unfold ARM_STACK_A in LOS. lia. }
        assert (C : aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) x).
        { unfold aclientA, winVA, arm_ctxA, push_fkA, V_A. cbn [ac_fk ac_fr].
          destruct Hx as [Hx|Hx].
          - right; right; left. exists (ds_fkblkA FB). split; [left; reflexivity|].
            unfold ds_fkblkA. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
            replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024
              by (vm_compute; reflexivity).
            unfold V_A in FBV. lia.
          - right; right; right; right. exists (FB + 8 * (x - shadow_of FB)). split.
            + right. exists (ds_fkblkA FB). split; [left; reflexivity|].
              unfold ds_fkblkA. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
              replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024
                by (vm_compute; reflexivity).
              lia.
            + split; [unfold V_A in FBV; lia|].
              pose proof (SHM (FB + 8 * (x - shadow_of FB)) ltac:(lia)) as (_ & E3). rewrite E3, EFB.
              rewrite EFB in Hx. clear - FB64 Hx. Z.div_mod_to_equations. lia. }
        destruct (HPV x ltac:(lia) C) as (E3 & W3).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep. split.
        - unfold mrd. rewrite E3, E2. reflexivity.
        - intros W. exact (W3 (WM2 _ W)). }
       
      assert (PW : forall (W W' : Z -> Prop) (mA mB : mem), (forall a, W a -> W' a) ->
                 presFA AI (arm_ctxA F FB) W mA mB -> presFA AI (arm_ctxA F FB) W' mA mB).
      { intros W W' mA mB HW HP0 a Ha C. apply HP0; [exact Ha|]. unfold aclientA in *.
        destruct C as [[C1 C2]|[C|[(b & Hb & C1 & C2)|[C|(a' & C1 & C2 & C3)]]]].
        - left. split; [exact C1| intros X; exact (C2 (HW _ X))].
        - right; left; exact C.
        - right; right; left. exists b. split; [exact Hb|]. split; [exact C1| intros X; exact (C2 (HW _ X))].
        - right; right; right; left; exact C.
        - right; right; right; right. exists a'. split; [exact C1|]. split; [intros X; exact (C2 (HW _ X))| exact C3]. }
       
      unfold arm_postSAU.
      exists (wz (AddrAUS.f_dsl_step + 0x2d8)), t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7',
        (wz (SysState.sysm_file_size (zt_sys (d_t d)))), s7, s8, s9, (wz SHB), (wz (V_A F)), t3', t4', t5', t6', FR', fc', m3, lo', mid.
      split. { unfold arm_regsSAU. replace (ac_s1 F) with (ac_sp F - 224) by (unfold SAU_DS_FRAME in ESP; lia). reflexivity. }
      split; [exact Hfc'|].
      split; [unfold DSL_SKIP; lia|].
      split; [eexists; exact HMC'|].
      split.
      { unfold dframeA. replace (ac_s1 F) with (ac_sp F - 224) by (unfold SAU_DS_FRAME in ESP; lia).
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact FRM'|]. intros x Hx. apply KR.
        match type of Hx with context [Z.of_nat (cells_size ?cs)] =>
          let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n in Hx end.
        lia. }
      split.
      { unfold dfkA. split; [| split].
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact HDR|]. intros x Hx. apply KF. left.
          match type of Hx with context [Z.of_nat (cells_size ?cs)] =>
            let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n in Hx end.
          lia.
        - exists hj. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact LOC|].
          intros x Hx. apply KF. left.
          rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_CB1A in Hx.
          unfold SAU_DS_LOC, SAU_DS_LOCSZ in *. lia.
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact SHP|]. intros x Hx. apply KF. right.
          match type of Hx with context [Z.of_nat (cells_size ?cs)] =>
            let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n in Hx end.
          lia. }
      split.
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans AI (arm_ctxA F FB) (winArmSAU F FB) m' m2 m3).
        - apply (PW (winVA (arm_ctxA F FB))); [intros a Ha; right; exact Ha|].
          apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.presF_armA AI (arm_ctxA F FB) RNG s LA LBL m' m2
                   [(ac_sp F - 224 - 16, ac_sp F - 224)] []).
          + exact HP'.
          + exact (actx_site_pushA F FB AOK FBK).
          + exact MU2.
          + exact WM2.
          + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmA_cons_stk;
              [| | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmA_nil];
              unfold arm_ctxA, push_fkA; cbn [ac_lo ac_sp]; unfold ARM_STACK_A in LOS; lia.
          + intros iv [].
        - apply (PW (winVA (arm_ctxA F FB))); [intros a Ha; right; exact Ha| exact HPV]. }
      rewrite Ed'.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FileCapSAU.file_cap_line_okSAU (SysState.sysm_file_size (zt_sys (d_t d))) k) as (LL & _).
      destruct ROOM as ((HPC & _ & _) & _).
      apply arm_frame_vnoteSAU; [exact (proj2 LL)| exact (Z.le_trans 0 1 _ ltac:(lia) (proj1 LL))| exact HPC].
       
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.minv_keepA librep hp AI LR_FRAME GS_FRAME
                 F (arm_ctxA F FB) RNG d s m c LA LBL errv m').
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.fk_onlyA, arm_ctxA, push_fkA. cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L].
          repeat split; reflexivity.
        - exact (actx_okA_site F AOK).
        - exact MO.
        - destruct VFK as (cf & INF & VSZ).
          assert (FS : 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)
            by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.fk_fsize_1024; unfold SAU_V_OFF, SAU_V_SIZE in VSZ; lia).
          intros x Hx Kx. split; [| intros W; exact (WMO (Mem.wa x) W)].
          destruct Kx as [Kx|[Kx|[(b & Hb & Kx)|[Kx|(a' & [Kx|Kx] & ->)]]]].
          + apply KCa; [exact Hx|]. apply OUTF; [lia| left].
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in Kx. lia.
          + apply KCa; [exact Hx|]. apply OUTF; [lia| right; left; lia].
          + apply KCb; [exact Hx|]. exists (to_ablock b). split; [apply In_LBa_l; exact Hb|].
            destruct b as [[p A] n]. unfold ab3_addr, ab3_size in Kx. cbn in Kx |- *. lia.
          + apply KCb; [exact Hx|]. exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cf) (ac_fr F)
                                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)).
            split; [apply In_LBa_fk; exact INF| cbn; lia].
          + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in Kx.
            pose proof (SHM a' ltac:(lia)) as (S1 & E1).
            apply KCa; [exact Hx|]. apply OUTF; [lia|]. right; right; left. rewrite E1.
            clear - Kx. unfold SHB. Z.div_mod_to_equations. lia.
          + apply KCc; [| exact Hx].
            exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf).
            split; [apply In_LBa_fk; exact INF| lia].
        - exact MI'.
        - pose proof (stk_split psegsAUS m (ac_lo F) (ac_sp F - ARM_STACK_A) (ac_sp F) STK ltac:(unfold ARM_STACK_A; lia))
            as (STL & _).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_keepWA.stk_growK m m' _ _ STL GRO) as STL'.
          unfold arm_ctxA, push_fkA. cbn [ac_lo ac_sp].
          exact (stk_merge psegsAUS m' (ac_lo F) (ac_sp F - ARM_STACK_A) (ac_sp F) STL' ST' ltac:(unfold ARM_STACK_A; lia)).
        - unfold arm_ctxA, push_fkA. cbn [ac_sp].
          replace ((ac_sp F - (ac_sp F - ARM_STACK_A))%Z) with ARM_STACK_A in SZ' by lia. exact SZ'.
        - unfold arm_ctxA, push_fkA. cbn [ac_sp].
          replace ((ac_sp F - (ac_sp F - ARM_STACK_A))%Z) with ARM_STACK_A in SW' by lia. exact SW'.
        - unfold arm_ctxA, push_fkA. cbn [ac_L].
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_perm AI); [| exact HA'].
          unfold LBa, push_fkA, ds_fkblkA, SAU_DS_FKC. cbn [ac_lb ac_fk].
          apply Permutation_middle.
        - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PenvKeepSAU.penvA_m_munchSAU
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.fr_ivs
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out (ac_L F) ++ stk_out (ac_sp F) 4320))).
          + intros A n H1 H2 H3.
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.fr_ivs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out
                 stk_out app disjoint_from].
            pose proof FAKE as FK. clear - H1 H2 H3 FK LF1 LF2 AL AH ALO LOS SPAB AB47 A32.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
            unfold shadow_of, nshz, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
            rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
            Z.div_mod_to_equations. repeat split; lia.
          + intros A n H1 H2 H3.
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.fr_ivs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out
                 stk_out app disjoint_from].
            pose proof FAKE as FK. clear - H1 H2 H3 FK LF1 LF2 AL AH ALO LOS SPAB AB47 A32.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
            unfold shadow_of, nshz, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
            rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
            Z.div_mod_to_equations. repeat split; lia.
          + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.agree_out_munch _ m m' AGO).
          + exact WMO.
          + exact (proj1 PEN). }
  Qed.

   
  Theorem D_HEAD_SAU : forall k, (k < 59)%N ->
    D_HEAD_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA k.
  Proof.
    intros k Hk. unfold D_HEAD_stmtSAU.
    intros F RNG d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m Hpre.
    split.
    - intros Hc. exact (D_HEAD_UAU k Hk F RNG d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                  t3 t4 t5 t6 FR fc m Hpre Hc).
    - intros H28 Hsz. exact (D_HEAD_OAU k Hk F RNG d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                       s11 t3 t4 t5 t6 FR fc m Hpre H28 Hsz).
  Qed.
End DHeadSAU.
