(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                    , C-ZINST batch 4,          ;            's              ), by hand over the REVIEW lines:
   Section hypotheses ACI_SSP / ACI_BUFH / ACI_RSEG are sites/au/AsanLawsA_r2 ed.2's bodies (AddrAU.d___stack_chk_guard;
   AddrAU.d_ofl_lock .. (addr! (AddrAU.d_stdin__buf + 0x20)); AddrAU.seg0_lo .. (AddrAU.seg0_hi + 0x1000)); Require Import
   AddrEval added for addr!. *)
(*         both twin of                   (template md5         ); made by                        ; then edited by hand *)
(* reloc14 ff04b5d378659886412e3ed8d5a77829 *)
(*              (ASan deflate, deflateEnd's kill, THE TOP,           ): KILL_DEF on ASan, the twin of
   DU/Zd/ZdKillU.kill_def_U: deflateEnd entered from dsl_hclear's tail jump, at the concrete ZdRepA.srep_defA and any
   srep_infA / trepA / tfpA with their laws (rep_lawsA), in the x form (A_killXS.kill_stmtAx, U's kill_stmtUx), with the
   2^47-bounded stack clause of ZdKillA4.kill_stmtA47 until ArmStmtA r18 lays.
   The chain: MemInvKcA opened at slot i's stream (ZdKillA1.kd_entryA: the ids, blocks and cells the walk reads) -> the
   walk (ZdEndA7.dend_walkA_ok, layer 1) -> the D-state after the frees (bremsA / lremsA, LU_KILL_A at the entry memory,
   the fine frame to the exit memory: ZdKillA2 / ZdKillA3) -> the invariant after the call (ZdKillCloseA.minvc_close_killA)
   -> the kill post's keeps (ZdKillA4.presF_killA and the walk's frame rule). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*           C5 AU port: addr! in ACI_BUFH *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRepA ArmSpecA ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitTD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_killXS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_deStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA7.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdKillCloseA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdKillA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdKillA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdKillA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdKillA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section KillTop.
  Context {rc : runConstT}.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation srep_defA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA.

  (** the representation laws (the composition's rep_lawsA) and A_sitesA's heap-interface laws, as there *)
  Hypothesis RL : rep_lawsA srep_defA srep_infA trepA tfpA.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.

  #[local] Abbreviation LIBAt := (A_killXS.librepAtA srep_defA srep_infA trepA tfpA).

  Definition kill_stmtAx47 (entry : Z) (act : DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA (unit * DS)) (pv : Z) (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (i : N) (d : DS)
      : Prop :=
    forall LA HA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdKillA4.kill_stmtA47 (LIBAt LA HA) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA AI glob_shzA entry act pv F i d.

  Theorem kill_def_A47 : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    kill_stmtAx47 A_hclearA.A_DEFLATE_END (ZArmsD.zkillD_def (amallocD RESV) afreeD z ds) pv F i d.
  Proof.
    intros F d i z ds pv SLOT LA0 HA0. unfold kill_stmtA47.
    intros RNG s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK FP MK DI SPR SP16 Hgp Htp Hra Ha0 Hfc.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
    destruct (minvo_hclrA _ hpA AI glob_shzA F RNG i pv d s m c LA LBL MK) as (errv & MO & (ELA & LX)).
    subst LA0.
    pose proof MO as (V & REL & WFh & CH & SCR & HP & _ & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof AOK as (A32 & ALO4 & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB & ATR).
    assert (SPV : 0 <= bv_unsigned sp < 2 ^ 64) by (unfold ARM_STACK_A, KILL_STACK_A in *; lia).
    (* ---- slot i ---- *)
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
    destruct (kd_entryA m (d_blocks d) LBL HA0 pv z ds SRD)
      as (kP & kH & kR & kW & kS & iP & iH & iR & iW & EP & EH & ER & EW & BS & BP & BH & BR & BW & SSZ & CELLS & CHK & STOK
          & PV8).
    destruct IAR as (bz & INZp & EPV & SZB).
    pose proof (pay_LA LA bz INZp) as INZ.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                  (In_LBa_l F LA LBL bz ltac:(apply in_or_app; right; apply in_or_app; left; exact INZ))) as (BZ0 & _ & BZT).
    cbn in BZ0, BZT. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BZ0.
    (* ---- the ids freed: slot i's, distinct ---- *)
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
    (* ---- the walk's premises ---- *)
    assert (HA1 : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock ((ac_lb F ++ LA) ++ LBL) ++ ac_fk F) m)
      by (rewrite <- app_assoc; exact HP).
    assert (LR1 : lbl_relA (d_blocks (hclr i d)) LBL) by (rewrite d_blocks_hclrA; exact LBr).
    assert (NDB1 : List.NoDup (map fst (d_blocks (hclr i d)))) by (rewrite d_blocks_hclrA; exact NDB).
    assert (ST1 : stk psegs m (ac_lo F) (bv_unsigned sp))
      by exact (proj1 (stk_split psegs m (ac_lo F) (bv_unsigned sp) (ac_sp F) STK ltac:(unfold ARM_STACK_A, KILL_STACK_A in *; lia))).
    assert (LOS1 : ac_lo F + 64 + 8192 <= bv_unsigned sp)   (* + AFREE_STACK *)
      by (unfold ARM_STACK_A, KILL_STACK_A in *; lia).
    assert (STOP1 : bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)) by lia.
    assert (TRS : Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r]
                                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U (ac_L F))) (ade_ras ++ [A_DE_RA_ST])).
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
    pose proof (dend_walkA_ok AI RESV (ac_L F) RNG (hclr i d) s (ac_lb F ++ LA) LBL (ac_fk F) m
                  ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                  (bv_unsigned sp) (ac_lo F) ds z pv 0 bz kP kH kR kW kS iP iH iR iW (ds_self_blk ds)
                  HA1 LR1 NDB1 MI ST1 RT ALO4 LOS1 SP16 STOP1 (proj1 FP) (proj1 (proj2 (proj2 FP))) TRS
                  INZ1 Z1 Z2 PV8 ltac:(lia) eq_refl EP EH ER EW BS1 BP1 BH1 BR1 BW1 NDF SSZ CELLS CHK STOK) as WK.
    rewrite Z_to_bv_bv_unsigned in WK. subst tp a0.
    (* ---- the model: zliftD's deflateEnd, then ret tt ---- *)
    unfold ZArmsD.zkillD_def.
    eapply A_hookF.implMDA_bindD; [exact WK|].
    intros zr d5 sT5 RNG5 ms5 PW. cbv beta in PW.
    apply A_zallocA.implMDA_retD. apply ExecF.evtF_done.
    destruct PW as (LE & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                    & EMS & EZR & ED5 & HA' & SOE & MI' & ST' & RT' & ZS' & KP).
    cbn [snd] in ED5. subst ms5.
    rewrite d_blocks_hclrA in HA', KP.
    assert (HP' : AHEAPa (ac_L F) RNG5 (psa_m sT5) (LBa F LA (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL)) m')
      by (unfold LBa; rewrite <- app_assoc in HA'; exact HA').
    assert (ZP : forall a, 0 <= a < 2^64 ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI
                   (LBa F LA (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL)) (bv_unsigned sp) a ->
                 ~ (pv + 56 <= a < pv + 64) ->
                 m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a Ha HC NX. apply KP; [exact Ha| unfold LBa in HC; rewrite <- app_assoc; exact HC| exact NX]. }
    assert (INCL : incl (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL) LBL).
    { intros x Hx. revert Hx. generalize (d_blocks d) LBL x. generalize [iP; iH; iR; iW; ds_self_blk ds] as FF.
      induction FF as [|b F' IH]; intros bl L y Hy; cbn [lremsA] in Hy; [exact Hy|].
      exact (lremA_incl b bl L y (IH _ _ _ Hy)). }
    (* ---- the representation after the kill ---- *)
    pose proof (LibRepAP.LU_KILL_A_ok srep_defA srep_infA trepA tfpA RL m d (set_nthN i (pws c) pv) LA LBL HA0 (N.to_nat i)
                  [iP; iH; iR; iW; ds_self_blk ds] LX Hni NDB PERM) as LK.
    assert (EPWS : set_nth (N.to_nat i) (set_nthN i (pws c) pv) 0 = pws c)
      by exact (pws_slot0A hpA (ac_pay F) (ac_cfg F) d c i pv REL ltac:(intros w Hw; exact Hw) ltac:(lia)).
    rewrite EPWS in LK.
    pose proof (kill_keepsA srep_defA srep_infA trepA tfpA AI TFP ACI_DSLC F RNG RNG5 (psa_m s) (psa_m sT5) m m' LA LBL
                  (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL) (bv_unsigned sp) d (set_nthN i (pws c) pv) HA0
                  (N.to_nat i) [iP; iH; iR; iW; ds_self_blk ds] pv bz (fun a => pv + 56 <= a < pv + 64)
                  HP HP' INCL ZP ltac:(intros a Xa; cbv beta in Xa; lia) INZ EPV Z2 LX Hni ltac:(rewrite SLOT; reflexivity) PSI)
      as KEEPS.
    rewrite EPWS in KEEPS.
    pose proof (lrx_frame_fineA srep_defA srep_infA trepA tfpA SDF SIF TRF m m' _ (pws c) LA _ HA0 LK KEEPS) as LK'.
    rewrite N2Nat.id in LK'.
    assert (ED5' : d5 = sd_blocks (hclr i d) (bremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d)))
      by (rewrite ED5, d_blocks_hclrA; reflexivity).
    assert (AEFd : aef_cells psegs PAEF_BLOCK PAEF_EXT m (sd_blocks (hclr i d) (bremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d))))
      by (destruct d; exact AEF).
    (* ---- the kill post ---- *)
    split; [exact LE|].
    exists t0', t1', t2', (wz (ade_ret (ds_status ds))), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR, fc, m'.
    split; [reflexivity|]. split; [exact Hfc|].
    split.
    { (* MemInvAc: the close for a call that drops library blocks *)
      exists LA, (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL), errv. cbn [snd].
      eapply (minvc_close_killA (fun _ _ _ _ _ => True) hpA AI glob_shzA GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC
                ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG (LIBAt LA HA0) F RNG RNG5 (hclr i d) d5 s sT5 m m' c
                LA LBL (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL) errv (bv_unsigned sp)
                (fun a => pv + 56 <= a < pv + 64));
        [exact AOK| exact MO| lia| lia| exact LE| exact ZP| | exact HP'| exact SOE| | exact MI'| exact RT'| exact ST'
        | | | | | | | ].
      - intros a Xa. cbv beta in Xa. left. exists bz.
        split; [exact (LibRepAP.pay_arenaA_sub LA bz INZp)| unfold ab3_addr, ab3_size in *; lia].
      - (*            client image data, kept *)
        rewrite ED5'. destruct ACI_DSLC as (iv & IN & Lv & Hv).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
        assert (KA : forall x, 0 <= x < 2 ^ 64 -> A_DSLC_LO <= x < A_DSLC_HI -> m' (Mem.wa x) = m (Mem.wa x)).
        { intros x Hx0 Hx. apply (ZP x Hx0); [right; left; exists iv; split; [exact IN| lia]|].
          unfold A_DSLC_LO, A_DSLC_HI, ab3_addr in *. lia. }
        destruct AEFd as (AE1 & AE2 & AE3 & (rest & RL' & AE4)).
        unfold PAEF_BLOCK, PAEF_EXT in *.
        split; [eapply LibRepAP.rw_cells_keepA; [exact AE1|]; intros x Hx0 Hx; apply (KA x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
        split; [eapply LibRepAP.rw_cells_keepA; [exact AE2|]; intros x Hx0 Hx; apply (KA x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
        split; [eapply LibRepAP.rw_cells_keepA; [exact AE3|]; intros x Hx0 Hx; apply (KA x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
        exists rest. split; [exact RL'|].
        (*                speed, proof only: the 4096-byte cell's size once by vm_compute (cbn of the unary nat: 2.37 s u) *)
        assert (E4 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 4096 rest]) = 4096)
          by (vm_compute; reflexivity).
        eapply LibRepAP.rw_cells_keepA; [exact AE4|]. intros x Hx0 Hx. apply (KA x Hx0). first [ rewrite E4 in Hx | cbn in Hx ].
        unfold A_DSLC_LO, A_DSLC_HI. lia.
      - rewrite ED5'. apply vm_rel_sd_blocksA. exact REL.
      - rewrite ED5'. apply vm_wf_sd_blocksA. exact WFh.
      - rewrite ED5'. destruct d; reflexivity.
      - rewrite ED5'. destruct d; reflexivity.
      - rewrite ED5'. destruct d; reflexivity.
      - rewrite ED5'. destruct d; reflexivity.
      - split; [reflexivity|]. rewrite ED5'. exact LK'. }
    split.
    { exact (presF_killA AI F RNG RNG5 (psa_m s) (psa_m sT5) LA LBL (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL)
               (bv_unsigned sp) m m' (fun a => pv + 56 <= a < pv + 64)
               AOK HP HP' ltac:(lia) ltac:(lia) ZP
               ltac:(intros a Xa; cbv beta in Xa; exists bz; split; [exact INZ| unfold ab3_addr, ab3_size in *; lia])). }
    split.
    { intros a (b & Hb & Hr) NX.
      assert (INb : In (to_ablock b) (LBa F LA (lremsA [iP; iH; iR; iW; ds_self_blk ds] (d_blocks d) LBL)))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP' INb) as (B0 & _ & BT').
      cbn in B0, BT'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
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
End KillTop.
