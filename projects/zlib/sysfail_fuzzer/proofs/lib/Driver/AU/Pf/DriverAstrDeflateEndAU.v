(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP A_hsiteS A_zallocA RelroLawsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS A_deStmtS ZdEndStmtAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import KillKitSA KillKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdKillA2S ZdKillA3S ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAUx.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Lemma aefx_size4096A : forall l, Z.of_nat (cells_size [CB 4096 l]) = 4096.
Proof. intros l. vm_compute. reflexivity. Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require kill_stmtSAU.
Local Ltac Zify.zify_post_hook ::= Z.to_euclidean_division_equations.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_R.
Section KillDefAU.
  Context {rc : runConstT}.
  Variable srep_defA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable gz_rhinvA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).

  Hypothesis RL : rep_lawsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
  Hypothesis END : dend_walkA AI RESV.
  Hypothesis KD_ENTRY : forall (m : mem) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (HA : Z -> option Z) (pv : Z)
      (z : zstrm) (ds : deflate_state),
    srep_defA m (bmapA bl LBL) HA pv z ds ->
    exists (kP kH kR kW kS : ablk3) (iP iH iR iW : N),
      ds_pending_buf_blk ds = Some iP /\ ds_head_blk ds = Some iH /\ ds_prev_blk ds = Some iR /\ ds_window_blk ds = Some iW
      /\ bmapA bl LBL (ds_self_blk ds) = Some kS /\ bmapA bl LBL iP = Some kP /\ bmapA bl LBL iH = Some kH
      /\ bmapA bl LBL iR = Some kR /\ bmapA bl LBL iW = Some kW
      /\ ab3_addr kS + 32 + 128 <= ab3_addr kS + ab3_size kS
      /\ ade_cellsA m pv (ab3_addr kS + 32) 0 (ds_status ds) (ab3_addr kP + 32) (ab3_addr kH + 32) (ab3_addr kR + 32)
                    (ab3_addr kW + 32)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds = false /\ drk_status_ok (ds_status ds) /\ pv mod 8 = 0.

  Hypothesis GS_ACI : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAUS.d___stack_chk_guard /\ AddrAUS.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAUS.d_ofl_lock /\ (AddrAUS.d_stdout__buf + 0x428) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAUS.img_lo /\ (AddrAUS.seg1_lo + 0x1000) <= snd iv.

  Hypothesis ACI_SYS : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent
                                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent <= snd iv.
  Hypothesis ACI_SB_IO : exists iv, In iv CI /\ fst iv <= AddrAUS.d_sc_io /\ AddrAUS.d_sc_io + 32769 <= snd iv.
  Hypothesis ACI_SB_FILE : exists iv, In iv CI /\ fst iv <= AddrAUS.d_sc_file /\ AddrAUS.d_sc_file + 65536 <= snd iv.
  Hypothesis ACI_SB_ASTR : exists iv, In iv CI /\ fst iv <= AddrAUS.d_sc_astr /\ AddrAUS.d_sc_astr + 40001 <= snd iv.
  Hypothesis ACI_SB_WIN : exists iv, In iv CI /\ fst iv <= AddrAUS.d_ser_win /\ AddrAUS.d_ser_win + 32768 <= snd iv.

  Theorem kill_def_AU : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    forall HA, kill_stmtSAU.kill_stmtPSAU (fun m d ps LA LBL => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAH srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA HA m d ps LA LBL /\ KeepDefsSAU.astr_okSAU m) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA AI
                 kill_stmtSAU.SAU_DEFLATE_END kill_stmtSAU.KILL_STACK_SAU kill_frame
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def (amallocD RESV) afreeD z ds) pv F i d.
  Proof.

    intros F d i z ds pv SLOT HA0. unfold kill_stmtSAU.kill_stmtPSAU.
    intros RNG s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK FP MK DI SPR STOP1 SP16 Hgp Htp Hra Ha0 Hfc HLOC HLOC2.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GDF & GIF & GRF & GDM & GIM & GRM & TFT).
    destruct (minvo_hclrA _ hpA AI F RNG i pv d s m c LA LBL MK) as (errv & MO & [LX buffer]).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAH in LX.
    pose proof MO as (V & REL & WFh & CH & SCR & HP & _ & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & ERRV & SYS & SBUF & GZc).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof AOK as (A32 & ALO4 & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB & ATR).
    assert (SPV : 0 <= bv_unsigned sp < 2 ^ 64) by (unfold ARM_STACK_A, kill_stmtSAU.KILL_STACK_SAU in *; lia).

    pose proof LX as LX0.
    destruct LX0 as (STc & (TR & SL) & LBr & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    rewrite nthN_nth in SLOT.
    assert (Hni : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [L|G]; [exact L|]. rewrite nth_overflow in SLOT by lia. discriminate SLOT. }
    rewrite length_set_nthN in P16.
    assert (PSI : nth (N.to_nat i) (set_nthN i (pws c) pv) 0 = pv)
      by (rewrite set_nthN_set_nth; apply nth_set_nth_same; lia).
    pose proof (SL (N.to_nat i) Hni) as SRi. rewrite PSI in SRi. destruct SRi as (_ & HPV & SRm). rewrite SLOT in SRm.
    destruct SRm as [IAR SRD].
    destruct (KD_ENTRY m (d_blocks d) LBL HA0 pv z ds SRD)
      as (kP & kH & kR & kW & kS & iP & iH & iR & iW & EP & EH & ER & EW & BS & BP & BH & BR & BW & SSZ & CELLS & CHK & STOK
          & PV8).
    destruct IAR as (bz & INZp & EPV & SZB).
    pose proof (pay_LA LA bz INZp) as INZ.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                  (In_LBa_l F LA LBL bz ltac:(apply in_or_app; right; apply in_or_app; left; exact INZ))) as (BZ0 & _ & BZT).
    cbn in BZ0, BZT. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BZ0.

    assert (NDB : List.NoDup (map fst (d_blocks d))) by exact (proj2 (di_ids _ DI)).
    assert (NDS : List.NoDup (flat_map (fun e => obj_blksA (h_p e)) (d_h d)))
      by (change (List.NoDup (slots_blksA (d_h d))); eapply Permutation_NoDup; [exact PM| exact NDB]).
    pose proof (nodup_flat_map_nthA (fun e => obj_blksA (h_p e)) (d_h d) (N.to_nat i) h_empty ltac:(lia) NDS) as NDi.
    cbv beta in NDi. rewrite SLOT in NDi. cbv beta iota delta [obj_blksA def_blksA] in NDi. rewrite EP, EH, ER, EW in NDi.
    cbn [oblkA app] in NDi.
    assert (PERM : Permutation [iP; iH; iR; iW; ds_self_blk ds] (obj_blksA (h_p (nth (N.to_nat i) (d_h d) h_empty)))).
    { rewrite SLOT. cbv beta iota delta [obj_blksA def_blksA]. rewrite EP, EH, ER, EW. cbn [oblkA app].
      change [iP; iH; iR; iW; ds_self_blk ds] with (rev [ds_self_blk ds; iW; iR; iH; iP]).
      apply Permutation_sym. apply Permutation_rev. }
    assert (NDF : List.NoDup [iP; iH; iR; iW; ds_self_blk ds]).
    { eapply Permutation_NoDup; [apply Permutation_sym; exact PERM|]. rewrite SLOT. cbv beta iota delta [obj_blksA def_blksA].
      rewrite EP, EH, ER, EW. cbn [oblkA app]. exact NDi. }

    assert (HA1 : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock ((ac_lb F ++ LA) ++ LBL) ++ ac_fk F) m)
      by (rewrite <- app_assoc; exact HP).
    assert (LR1 : lbl_relA (d_blocks (hclr i d)) LBL) by (rewrite d_blocks_hclrA; exact LBr).
    assert (NDB1 : List.NoDup (map fst (d_blocks (hclr i d)))) by (rewrite d_blocks_hclrA; exact NDB).
    assert (ST1 : stk psegsAUS m (ac_lo F) (bv_unsigned sp))
      by exact (proj1 (stk_split psegsAUS m (ac_lo F) (bv_unsigned sp) (ac_sp F) STK ltac:(unfold ARM_STACK_A, kill_stmtSAU.KILL_STACK_SAU in *; lia))).
    assert (LOS1 : ac_lo F + 80 + 8192 <= bv_unsigned sp)
      by (unfold ARM_STACK_A, kill_stmtSAU.KILL_STACK_SAU in *; lia).
    assert (TRS : Forall (fun r => In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; r]
                                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U (ac_L F))) (ade_ras ++ [A_DE_RA_ST])).
    { unfold ade_ras, A_DE_RA_PB, A_DE_RA_ST. cbn [app].
      repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat (first [left; reflexivity| right])]|]).
      apply Forall_nil. }
    assert (BS1 : bmapA (d_blocks (hclr i d)) LBL (ds_self_blk ds) = Some kS) by (rewrite d_blocks_hclrA; exact BS).
    assert (BP1 : bmapA (d_blocks (hclr i d)) LBL iP = Some kP) by (rewrite d_blocks_hclrA; exact BP).
    assert (BH1 : bmapA (d_blocks (hclr i d)) LBL iH = Some kH) by (rewrite d_blocks_hclrA; exact BH).
    assert (BR1 : bmapA (d_blocks (hclr i d)) LBL iR = Some kR) by (rewrite d_blocks_hclrA; exact BR).
    assert (BW1 : bmapA (d_blocks (hclr i d)) LBL iW = Some kW) by (rewrite d_blocks_hclrA; exact BW).
    assert (INZ1 : In bz (ac_lb F ++ LA)) by (apply in_or_app; right; exact INZ).
    assert (Z1 : ab3_addr bz <= pv) by lia.
    assert (Z2 : pv + 112 <= ab3_addr bz + ab3_size bz) by lia.
    pose proof (END (ac_L F) RNG (hclr i d) s (ac_lb F ++ LA) LBL (ac_fk F) m
                  ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                  (bv_unsigned sp) (ac_lo F) ds z pv 0 bz kP kH kR kW kS iP iH iR iW (ds_self_blk ds)
                  HA1 LR1 NDB1 MI ST1 RT ALO4 LOS1 SP16 STOP1 (proj1 FP) (proj1 (proj2 (proj2 FP))) TRS
                  INZ1 Z1 Z2 PV8 ltac:(lia) eq_refl EP EH ER EW BS1 BP1 BH1 BR1 BW1 NDF SSZ CELLS CHK STOK) as WK.
    rewrite Z_to_bv_bv_unsigned in WK. subst tp a0.

    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def.
    eapply implMDA_bindDS; [exact WK|].
    intros zr d5 sT5 RNG5 ms5 PW. cbv beta in PW.
    apply implMDA_retDS. apply ExecF.evtF_done.
    destruct PW as (LE & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                    & EMS & EZR & ED5 & HA' & SOE & MI' & ST' & RT' & ZS' & KP & KRBw).
    cbn [snd] in ED5. subst ms5.
    rewrite d_blocks_hclrA in HA', KP.
    assert (HP' : AHEAPa (ac_L F) RNG5 (psa_m sT5) (LBa F LA (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL)) m')
      by (unfold LBa; rewrite <- app_assoc in HA'; exact HA').
    assert (ZP : forall a, 0 <= a < 2^64 ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI
                   (LBa F LA (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL)) (bv_unsigned sp) a ->
                 ~ (pv + 56 <= a < pv + 64) ->
                 m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)).
    { intros a Ha HC NX. apply KP; [exact Ha| unfold LBa in HC; rewrite <- app_assoc; exact HC| exact NX]. }
    assert (INCL : incl (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL) LBL).
    { intros x Hx. revert Hx. generalize (d_blocks d) LBL x. generalize [iP; iH; iR; iW; ds_self_blk ds] as FF.
      induction FF as [|b F' IH]; intros bl L y Hy; cbn [lremsA] in Hy; [exact Hy|].
      exact (lremA_incl b bl L y (IH _ _ _ Hy)). }

    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.LU_KILL_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL m d (set_nthN i (pws c) pv) LA LBL HA0 (N.to_nat i)
                  [iP; iH; iR; iW; ds_self_blk ds] LX Hni NDB PERM) as LK.
    assert (EPWS : set_nth (N.to_nat i) (set_nthN i (pws c) pv) 0 = pws c)
      by exact (pws_slot0A hpA (ac_pay F) (ac_cfg F) d c i pv REL ltac:(intros w Hw; exact Hw) ltac:(lia)).
    rewrite EPWS in LK.
    pose proof (kill_keepsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA AI TFP ACI_DSLC F RNG RNG5 (psa_m s) (psa_m sT5) m m' LA LBL
                  (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL) (bv_unsigned sp) d (set_nthN i (pws c) pv) HA0
                  (N.to_nat i) [iP; iH; iR; iW; ds_self_blk ds] pv bz (fun a => pv + 56 <= a < pv + 64)
                  HP HP' INCL ZP ltac:(intros a Xa; cbv beta in Xa; lia) INZ EPV Z2 LX Hni ltac:(left; exists z, ds; exact SLOT) PSI)
      as KEEPS.
    rewrite EPWS in KEEPS.
    pose proof (lrx_frame_fineA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA SDF SIF TRF GDF GIF GRF GDM GIM GRM m m' _ (pws c) LA _ HA0 LK KEEPS) as LK'.
    rewrite N2Nat.id in LK'.
    assert (ED5' : d5 = sd_blocks (hclr i d) (bremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d)))
      by (rewrite ED5, d_blocks_hclrA; reflexivity).
    assert (AEFd : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m (sd_blocks (hclr i d) (bremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d))))
      by (destruct d; exact AEF).

    assert (KCIv : forall iv x, In iv CI -> fst iv <= x < snd iv -> m' (Mem.wa x) = m (Mem.wa x)).
    { intros iv x IN Hx.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HLo.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
      refine (proj1 (ZP x _ _ _)); [lia| right; left; exists iv; split; [exact IN| exact Hx]| unfold ab3_addr, ab3_size in *; lia]. }
    split; [exact LE|].
    exists t0', t1', t2', (wz (ade_ret (ds_status ds))), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR, fc, m'.
    split; [reflexivity|]. split; [exact Hfc|].
    split.
    {
      exists LA, (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL), errv. cbn [snd].
      eapply (minvc_close_killA (fun _ _ _ _ _ => True) hpA AI GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC
                ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG (fun m d ps LA LBL => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAH srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA HA0 m d ps LA LBL /\ KeepDefsSAU.astr_okSAU m) F RNG RNG5 (hclr i d) d5 s sT5 m m' c
                LA LBL (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL) errv (bv_unsigned sp)
                (fun a => pv + 56 <= a < pv + 64));
        [exact AOK| exact MO| lia| lia| exact LE| exact ZP| | exact HP'| exact SOE| | exact MI'| exact RT'| exact ST'
        | | | | | | | | | | | ].
      - intros a Xa. cbv beta in Xa. left. exists bz.
        split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.pay_arenaA_sub LA bz INZp)| unfold ab3_addr, ab3_size in *; lia].
      -
        rewrite ED5'. destruct ACI_DSLC as (iv & IN & Lv & Hv).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
        assert (KA : forall x, 0 <= x < 2 ^ 64 -> A_DSLC_LO <= x < A_DSLC_HI -> m' (Mem.wa x) = m (Mem.wa x)).
        { intros x Hx0 Hx. apply (ZP x Hx0); [right; left; exists iv; split; [exact IN| lia]|].
          unfold A_DSLC_LO, A_DSLC_HI, ab3_addr in *. lia. }
        destruct AEFd as (AE1 & AE2 & AE3 & (rest & RL' & AE4)).
        unfold PAEF_BLOCK, PAEF_EXT in *.
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.rw_cells_keepA; [exact AE1|]; intros x Hx0 Hx; apply (KA x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.rw_cells_keepA; [exact AE2|]; intros x Hx0 Hx; apply (KA x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.rw_cells_keepA; [exact AE3|]; intros x Hx0 Hx; apply (KA x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
        exists rest. split; [exact RL'|].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.rw_cells_keepA; [exact AE4|]. intros x Hx0 Hx. apply (KA x Hx0). rewrite aefx_size4096A in Hx. unfold A_DSLC_LO, A_DSLC_HI. lia.
      - rewrite ED5'. apply vm_rel_sd_blocksA. exact REL.
      - rewrite ED5'. apply vm_wf_sd_blocksA. exact WFh.
      - rewrite ED5'. destruct d; reflexivity.
      - rewrite ED5'. destruct d; reflexivity.
      - rewrite ED5'. destruct d; reflexivity.
      - rewrite ED5'. destruct d; reflexivity.
      - split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAH; rewrite ED5'; exact LK'|].
        destruct buffer as (bytes & cell & valid). exists bytes. split; [|exact valid].
        eapply rw_cells_agreeA; [exact cell|]. intros a inside.
        destruct ACI_SB_ASTR as (iv & listed & lo & hi). apply (KCIv iv a listed).
        rewrite SAU_fr_R.cb_size_40001SAU in inside. change (AddrAUS.d_sc_astr<=a<AddrAUS.d_sc_astr+40001) in inside. lia.
      - assert (EDT : d_t d5 = d_t (hclr i d)) by (rewrite ED5'; destruct d; reflexivity). rewrite EDT.
        destruct ACI_SYS as (iv & IN & L1 & H1).
        eapply sys_cells_agreeSA; [exact SYS|]. intros x Hx. apply (KCIv iv x IN). lia.
      - eapply sbufs_cellsA_agree; [exact SBUF|].
        intros x [Hx|[Hx|[Hx|Hx]]];
          [destruct ACI_SB_IO as (iv & IN & L1 & H1)| destruct ACI_SB_FILE as (iv & IN & L1 & H1)
          | destruct ACI_SB_ASTR as (iv & IN & L1 & H1)| destruct ACI_SB_WIN as (iv & IN & L1 & H1)];
          apply (KCIv iv x IN); lia.
      - intros j g Hj Hg.
        assert (E1 : d_h d5 = d_h (hclr i d)) by (rewrite ED5'; destruct d; reflexivity).
        assert (E2 : d_steps d5 = d_steps (hclr i d)) by (rewrite ED5'; destruct d; reflexivity).
        rewrite E2. apply (GZc j g Hj). rewrite <- E1. exact Hg.
      - exact KRBw. }
    split.
    { exact (presF_killA AI F RNG RNG5 (psa_m s) (psa_m sT5) LA LBL (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL)
               (bv_unsigned sp) m m' (fun a => pv + 56 <= a < pv + 64)
               AOK HP HP' ltac:(lia) ltac:(lia) ZP
               ltac:(intros a Xa; cbv beta in Xa; exists bz; split; [exact INZ| unfold ab3_addr, ab3_size in *; lia])). }
    split.
    { intros a (b & Hb & Hr) NX.
      assert (INb : In (to_ablock b) (LBa F LA (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL)))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP' INb) as (B0 & _ & BT').
      cbn in B0, BT'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B0.
      apply (ZP a); [unfold ab3_addr, ab3_size in Hr; lia| right; right; left; exists (to_ablock b); split; [exact INb| destruct b as [[??]?]; exact Hr]|].
      intros Xa. apply NX. lia. }
    split.
    { intros a Ha. apply (ZP a); [lia| left; lia|]. intros Xa. unfold ab3_addr, ab3_size in *. lia. }
    split; [rewrite ED5; exact (dinv_killA d i [iP; iH; iR; iW; ds_self_blk ds] DI)|].
    split; [rewrite ED5; apply kill_frameA|].
    intros a Ha (b & Hb & Hr) W0.
    assert (INb : In (to_ablock b) (LBa F LA (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL)))
      by (apply In_LBa_l; rewrite app_assoc; apply in_or_app; left; exact Hb).
    destruct (Z_lt_le_dec a (pv + 56)) as [L1|L1]; [| destruct (Z_lt_le_dec a (pv + 64)) as [L2|L2]].
    - apply (proj2 (ZP a Ha ltac:(right; right; left; exists (to_ablock b); split; [exact INb| destruct b as [[??]?]; exact Hr]) ltac:(lia)) W0).
    - destruct ZS' as [_ (W1 & W2 & W)].
      replace a with (pv + 56 + (a - (pv + 56))) by ring. apply W. cbn [cells_size csize Nat.add]. lia.
    - apply (proj2 (ZP a Ha ltac:(right; right; left; exists (to_ablock b); split; [exact INb| destruct b as [[??]?]; exact Hr]) ltac:(lia)) W0).
  Qed.

End KillDefAU.
