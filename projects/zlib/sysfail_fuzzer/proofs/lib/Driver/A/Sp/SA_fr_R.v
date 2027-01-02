(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem SysStep InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpKitBSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpKitSA ArmKeepKitSA ASpPresSA RelroLawsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA A_zallocA SA_tr_J SA_tr_R ShadowKitA A_hclearA A_zsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameEntSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Odr4KeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ImgShKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ZGrantKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MDS := (MD PStateA aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).


 
 
 
Section KitR.
  Context {rc : runConstT}.

  

  Definition RstabSA (F : actxA) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : word -> option byte)
      (k : saconst) (s : pslotsSA) (sv : svregsSA) (LA : list (aptrA * Z * Z)) (head armed : Z) : Prop :=
    arena_chain psegsAS m head (d_arena d) LA
    /\ Forall (fun b : aptrA * Z * Z => rw_cells psegsAS m (ab3_addr b + 16)
                  [CB (Z.to_nat (ab3_size b - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (ab3_size b - 16)))]) LA
    /\ 0 <= armed < 256 /\ rw_cells psegsAS m AddrAS.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)]
    /\ rw_cells psegsAS m AddrAS.d_fa_ready [C1 (Z_to_bv 8 1)]
    /\ rw_cells psegsAS m AddrAS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
    /\ shz0 psegsAS m (V_A F) SA_V_SIZE /\ BaseSA F RNG d st m /\ vhull_okA RNG m (V_A F)
    /\ sprivSA F SPE k s sv m.
End KitR.

 
 
 
 
Lemma sprivSA_savesSA : forall F SPE k s sv m, sprivSA F SPE k s sv m ->
  rw_cells psegsAS m (SPE - 104) (sv_cellsSA sv).
Proof.
  intros F SPE k s sv m (_ & (padc & PS & RC) & _).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app in RC. destruct RC as [_ SV].
  unfold SA_TR_FRAME, SA_TR_SAVES in *.
  replace (ac_sp F + (512 - 104) + Z.of_nat (cells_size padc)) with (SPE - 104) in SV by lia. exact SV.
Qed.

Section KitU.
  Context {rc : runConstT}.

  

  Lemma aunw_trSA : forall F SPE k s sv m RNG PC ra,
    actx_okA F -> sprivSA F SPE k s sv m -> unw_okSA F SPE sv ->
    ac_sp F + 512 <= SPE -> SPE <= 2^47 -> SPE mod 16 = 0 ->
    SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F) ->
    In (PC :: bv_unsigned ra :: atr_unwSA (ac_L F) (wz SPE) (sv1 sv))
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U (ac_L F)) ->
    bv_unsigned (sv1 sv) <> PC ->
    rng RNG (ac_lo F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F) - ac_lo F) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aunw m (ac_L F) RNG (ac_lo F) PC (wz (ac_sp F)) (wz SPE)
      ra (atr_unwSA (ac_L F) (wz SPE) (sv1 sv)).
  Proof.
    intros F SPE k s sv m RNG PC ra AOK SPR UW L1 S47 S16 TOPB IU NPC RR.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof UW as (U1 & U2 & U3 & CS & _).
    pose proof (sprivSA_savesSA _ _ _ _ _ _ SPR) as SV.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitBSA.rw_cells_takeSA _ _ _ 1
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitBSA.rw_cells_skipSA _ _ _ 11 SV)) as S8.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitBSA.rw_cells_skipSA _ _ _ 12 SV) as S1.
    unfold sv_cellsSA, sa_saves_cells in S8, S1.
    cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in S8, S1.
    replace (SPE - 104 + 88) with (SPE - 16) in S8 by lia. replace (SPE - 104 + 96) with (SPE - 8) in S1 by lia.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at in S8.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at in S1.
    cbn [cells_bytes cbytes] in S8, S1. rewrite app_nil_r in S8, S1.
    pose proof (bv_unsigned_in_range 64 (sv8 sv)) as R8. pose proof (bv_unsigned_in_range 64 (sv1 sv)) as R1.
    unfold bv_modulus in R8, R1. cbn in R8, R1.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aunw.
    unfold ARM_STACK_A in ALS.
    rewrite (unsigned_lit SPE) by lia. rewrite (unsigned_lit (ac_sp F)) by lia.
    left. split; [lia|]. split; [| split; [unfold atr_unwSA; destruct (_ <? _); cbn; lia| split; [exact IU| exact RR]]].
    unfold atr_unwSA. rewrite (unsigned_lit SPE) by lia.
    destruct (Z.ltb_spec (SPE + 16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F))) as [LT|GE].
    - replace [bv_unsigned (sv1 sv)] with ((if bv_unsigned (sv1 sv) =? PC then [] else [bv_unsigned (sv1 sv)]) ++ [])
        by (rewrite (proj2 (Z.eqb_neq _ _) NPC); reflexivity).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uc_step _ _ _ _ _ _ (bv_unsigned (sv8 sv))
                (bv_unsigned (sv1 sv)) []).
      + lia.
      + lia.
      + Z.div_mod_to_equations. lia.
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.UDEPTH. lia.
      + rewrite Z_to_bv_bv_unsigned. exact S8.
      + rewrite Z_to_bv_bv_unsigned. exact S1.
      + lia.
      + lia.
      + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uc_stop. unfold atr_cstopSA in CS.
        rewrite (unsigned_lit SPE) in CS by lia. intros (X1 & X2 & X3 & _). apply CS. lia.
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uc_stop. lia.
  Qed.
End KitU.

 
 
 
 
Lemma eqon_shadow_spanSA : forall (m m' : word -> option byte) lo hi, 0 <= lo -> lo mod 8 = 0 ->
  (forall a', lo <= a' < hi -> ASpKitSA.eqon m m' (shadow_of a')) ->
  forall x, shadow_of lo <= x < shadow_of lo + (hi - lo) / 8 -> ASpKitSA.eqon m m' x.
Proof.
  intros m m' lo hi L0 L8 E x Hx.
  unfold shadow_of in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  assert (SX : SHB <= x) by (pose proof (Z.div_pos lo 8 L0 ltac:(lia)); lia).
  rewrite <- (ASpKitSA.shadow_of_granule x SX). apply E. Z.div_mod_to_equations. lia.
Qed.

 
Lemma shadow_span_inSA : forall lo hi P len, 0 <= lo -> lo mod 8 = 0 -> (hi - lo) mod 8 = 0 -> lo <= P -> 0 < len ->
  P + len <= hi -> forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) ->
  shadow_of lo <= a < shadow_of lo + (hi - lo) / 8.
Proof.
  intros lo hi P len L0 L8 H8 LP LN PH a Ha. unfold shadow_of, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia.
  change (2 ^ 3) with 8 in *. rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

 
Lemma cb_size_4096SA : forall l, Z.of_nat (cells_size [CB 4096 l]) = 4096.
Proof. intros l. reflexivity. Qed.
Lemma cb_size_32769SA : forall l, Z.of_nat (cells_size [CB 32769 l]) = 32769.
Proof. intros l. reflexivity. Qed.
Lemma cb_size_65536SA : forall l, Z.of_nat (cells_size [CB 65536 l]) = 65536.
Proof. intros l. reflexivity. Qed.
Lemma cb_size_40001SA : forall l, Z.of_nat (cells_size [CB 40001 l]) = 40001.
Proof. intros l. reflexivity. Qed.
Lemma cb_size_32768SA : forall l, Z.of_nat (cells_size [CB 32768 l]) = 32768.
Proof. intros l. reflexivity. Qed.

#[local] Abbreviation fk_fsizeA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize.

Section KitK.
  Context {rc : runConstT}.

   
  Lemma sys_cells_eqonSA : forall m m' s,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m s ->
    (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= x
               < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent -> ASpKitSA.eqon m m' x) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' s.
  Proof.
    intros m m' s SC OUT.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_cells in *.
    destruct SC as (H1 & H2 & H3 & H4 & (j & H5) & WF).
    pose proof WF as (L0 & _ & L2 & L3 & _ & L4 & L5 & L6 & _).
    assert (K : forall A cs, rw_cells psegsAS m A cs ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= A ->
                  A + Z.of_nat (cells_size cs) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent ->
                  rw_cells psegsAS m' A cs).
    { intros A cs H LO HI. eapply ASpKitSA.rw_cells_eqon; [exact H|]. intros x Hx. apply OUT. lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.FBYTES, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SINK in *.
    split; [| split; [| split; [| split; [| split]]]].
    - apply K; [exact H1| lia|]. cbn [cells_size csize]. lia.
    - apply K; [exact H2| lia|]. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app. cbn [cells_size csize].
      rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app, ?ASpPresSA.cells_size_mapC4A, ?ASpPresSA.cells_size_descA,
        ?L4, ?L5, ?L6, ?L2.
      unfold SysState.NFD. cbn. lia.
    - apply K; [exact H3| lia|]. rewrite ASpPresSA.cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - apply K; [exact H4| lia|]. rewrite ASpPresSA.cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - exists j. apply K; [exact H5| lia|]. rewrite ASpPresSA.cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - exact WF.
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

   
  #[local] Ltac aciK ACI KI := let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
    pose proof ACI as (iv & IN & L & H);
    let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply (KI iv x IN); cbn in Hx;
    clear - L H Hx;
    unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST, RAUXV_CELL in *; lia.

  

  Lemma rstab_keepSA : forall F K SPE RNG RNG' (d : DS) st st' m m' k s sv LA head armed,
    spctx_okSA F K SPE ->
    (forall b, In b LA -> 16 <= ab3_size b) ->
    RstabSA F SPE RNG d st m k s sv LA head armed ->
    (forall x, ac_sp F <= x < 2^47 -> ASpKitSA.eqon m m' x) ->
    (forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrAS.d_sc_in <= x < AddrAS.d_sc_win + 8) -> ASpKitSA.eqon m m' x) ->
    (forall x, ac_fr F <= x < ac_fr F + fk_fsizeA SA_TR_FKC -> ~ (V_A F <= x < V_A F + SA_V_SIZE) -> ASpKitSA.eqon m m' x) ->
    (forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> ASpKitSA.eqon m m' x) ->
    (forall a', ac_sp F <= a' < 2^47 -> ASpKitSA.eqon m m' (shadow_of a')) ->
    (forall a', ac_fr F <= a' < ac_fr F + fk_fsizeA SA_TR_FKC -> ASpKitSA.eqon m m' (shadow_of a')) ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_sp F) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m' ->
    (forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO <= i
               < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA RNG' m' ->
    stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A -> stk_shw psegsAS m' (ac_sp F) ARM_STACK_A ->
    psa_so st' = psa_so st -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG' ->
    RstabSA F SPE RNG' d st' m' k s sv LA head armed.
  Proof.
    intros F K SPE RNG RNG' d st st' m m' k s sv LA head armed SOK B16
      (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR) ES EI EF EB EHS EHF KHI MI' ST' RT' RR' PEN' SZ0' SW' SOE LE.
    pose proof SOK as (AOK & _ & _ & _ & _ & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & _ & _ & _ & _ & _ & _ & _ & _ & VIM & _).
    pose proof ATOP_range as [TP _]. unfold ATOP_MIN in TP.
    change (fk_fsizeA SA_TR_FKC) with 2048 in EF, EHF.
    assert (FR0 : 0 <= ac_fr F) by (unfold V_A, SA_V_OFF in VIM; lia).
    assert (FR8 : ac_fr F mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (EI' : forall iv x, In iv CI -> fst iv <= x < snd iv -> (x < AddrAS.d_sc_in \/ AddrAS.d_sc_win + 8 <= x) ->
                    ASpKitSA.eqon m m' x)
      by (intros iv x IN Hx HS; apply (EI iv x IN Hx); lia).
    assert (EHF' : forall x, shadow_of (ac_fr F) <= x < shadow_of (ac_fr F) + 256 -> ASpKitSA.eqon m m' x).
    { intros x Hx. apply (eqon_shadow_spanSA m m' (ac_fr F) (ac_fr F + 2048) FR0 FR8 EHF).
      replace (ac_fr F + 2048 - ac_fr F) with 2048 by lia. exact Hx. }
     
    split.
    { eapply ArmKeepKitSA.arena_chain_keepA; [| exact CH]. intros b A cs Hb H1 H2 RC.
      eapply ASpKitSA.rw_cells_eqon; [exact RC|]. intros x Hx. apply (EB b x); [apply in_or_app; right; exact Hb| lia]. }
    split.
    { apply Forall_forall. intros b Hb. pose proof (proj1 (Forall_forall _ _) PZ b Hb) as RC. cbv beta in RC.
      eapply ASpKitSA.rw_cells_eqon; [exact RC|]. intros x Hx. pose proof (B16 b Hb) as B6.
      cbn [cells_size csize Nat.add] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
      apply (EB b x); [apply in_or_app; right; exact Hb| lia]. }
     
    split; [exact AR|].
    split; [eapply ASpKitSA.rw_cells_eqon; [exact ARMC| aciK ACI_DSLC EI']|].
    split; [eapply ASpKitSA.rw_cells_eqon; [exact FAR| aciK ACI_DSLC EI']|].
    split; [eapply ASpKitSA.rw_cells_eqon; [exact IH| aciK ACI_DSLC EI']|].
     
    split.
    { eapply ASpKitSA.shz0_eqon; [exact SZV|]. intros a Ha. apply EHF'.
      pose proof (shadow_span_inSA (ac_fr F) (ac_fr F + 2048) (V_A F) SA_V_SIZE FR0 FR8 ltac:(Z.div_mod_to_equations; lia)
                    ltac:(unfold V_A, SA_V_OFF; lia) ltac:(unfold SA_V_SIZE; lia) ltac:(unfold V_A, SA_V_OFF, SA_V_SIZE; lia) a Ha) as X.
      replace (ac_fr F + 2048 - ac_fr F) with 2048 in X by lia. exact X. }
     
    split.
    { destruct BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN & SYS
                        & SBUF).
      assert (INBb : In (ac_buf F) (ac_lb F ++ LA)) by (apply in_or_app; left; exact INB).
      split.
      { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)).
        split; [eapply ASpKitSA.rw_cells_eqon; [exact A1| aciK ACI_DSLC EI']|].
        split; [eapply ASpKitSA.rw_cells_eqon; [exact A2| aciK ACI_DSLC EI']|].
        split; [eapply ASpKitSA.rw_cells_eqon; [exact A3| aciK ACI_DSLC EI']|].
        exists rest. split; [exact LRr| eapply ASpKitSA.rw_cells_eqon; [exact A4| rewrite cb_size_4096SA; aciK ACI_DSLC EI']]. }
      split.
      { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5).
        exists flags, mode, tail, bufbytes.
        split; [eapply ASpKitSA.rw_cells_eqon; [exact F1| aciK ACI_FILE EI']|]. split; [exact F2|].
        split; [eapply ASpKitSA.rw_cells_eqon; [exact F3| aciK ACI_BUF EI']|]. split; [exact F4| exact F5]. }
      split.
      { eapply ASpKitSA.bytes_at_eqon; [exact PAY|]. intros a Ha.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Ha.
        apply (proj1 (EB (ac_buf F) a INBb ltac:(lia))). }
      split.
      { eapply ASpKitSA.bytes_at_eqon; [exact CFG|]. intros a Ha.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Ha.
        apply (proj1 (EB (ac_buf F) a INBb ltac:(lia))). }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [eapply ASpKitSA.rw_cells_eqon; [exact ERR| aciK ACI_ERRNO EI']|].
      split; [split; [apply ACI_GOTSTD; exact RR'| apply ACI_STDC; exact RR']|].
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
        exists av, auxvs, auxr, rnd. split; [| split; [| split]].
        - eapply ASpKitSA.rw_cells_eqon; [exact C1| aciK ACI_AUXV EI'].
        - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
          eapply ASpKitSA.bytes_at_eqon; [exact B1|]. intros a Ha.
          rewrite LN in Ha. apply (proj1 (ES a ltac:(lia))).
        - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
          eapply ASpKitSA.bytes_at_eqon; [exact B2|]. intros a Ha.
          rewrite LN in Ha. apply (proj1 (ES a ltac:(lia))).
        - repeat (split; [assumption|]). exact XS. }
      split; [exact RT'|]. split; [exact SZ0'|]. split; [exact SW'|].
      split; [exact (GS_FRAME m m' GLOB KHI)|].
      split; [exact PEN'|].
      split.
      { eapply sys_cells_eqonSA; [exact SYS|]. pose proof ACI_DSLC as (iv & IN & L & H).
        intros x Hx. apply (EI' iv x IN); clear - L H Hx;
          unfold A_DSLC_LO, A_DSLC_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in *; lia. }
      { destruct SBUF as ((io & S1) & (fb & S2) & (sa & S3) & (sw & S4)).
        split; [exists io; eapply ASpKitSA.rw_cells_eqon; [exact S1| rewrite cb_size_32769SA; aciK ACI_DSLC EI']|].
        split; [exists fb; eapply ASpKitSA.rw_cells_eqon; [exact S2| rewrite cb_size_65536SA; aciK ACI_DSLC EI']|].
        split; [exists sa; eapply ASpKitSA.rw_cells_eqon; [exact S3| rewrite cb_size_40001SA; aciK ACI_DSLC EI']|].
        exists sw; eapply ASpKitSA.rw_cells_eqon; [exact S4| rewrite cb_size_32768SA; aciK ACI_DSLC EI']. } }
     
    split.
    { destruct VHU as (VHW & VHR). split; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; [exact LE| exact VHR]].
      eapply ASpKitSA.shw_eqon; [exact VHW|]. intros a Ha. apply EHF'.
      assert (HL : ac_fr F <= vhullA_lo (V_A F)) by (unfold vhullA_lo, V_A, SA_V_OFF; Z.div_mod_to_equations; lia).
      assert (HH : vhullA_hi (V_A F) <= ac_fr F + 2048) by (unfold vhullA_hi, V_A, SA_V_OFF, VSIZE; Z.div_mod_to_equations; lia).
      assert (HP : vhullA_lo (V_A F) < vhullA_hi (V_A F)) by (unfold vhullA_lo, vhullA_hi, VSIZE; Z.div_mod_to_equations; lia).
      pose proof (shadow_span_inSA (ac_fr F) (ac_fr F + 2048) (vhullA_lo (V_A F)) (vhullA_hi (V_A F) - vhullA_lo (V_A F))
                    FR0 FR8 ltac:(Z.div_mod_to_equations; lia) HL ltac:(lia) ltac:(lia) a Ha) as X.
      replace (ac_fr F + 2048 - ac_fr F) with 2048 in X by lia. exact X. }
     
    { destruct SPR as ((X & sh & sn & st0 & pad & S1) & (padc & PSZ & S2) & FKP & SZ & SW).
      pose proof (sa_tr_slot_cells_size (ac_fr F) (shadow_of (ac_fr F)) (ac_fr F) k (ps_af s) (ps_rep s) X sh sn st0 pad) as SLZ.
      unfold SA_TR_SAVES, SA_TR_FRAME in SLZ, PSZ.
      assert (SPE1 : ac_sp F + 512 <= SPE) by lia.
      assert (SP0 : 0 <= ac_sp F) by (unfold ARM_STACK_A in ALS; lia).
      split.
      { exists X, sh, sn, st0, pad. eapply ASpKitSA.rw_cells_eqon; [exact S1|]. intros a Ha. apply ES. lia. }
      split.
      { exists padc. split; [unfold SA_TR_FRAME; exact PSZ|]. eapply ASpKitSA.rw_cells_eqon; [exact S2|]. intros a Ha.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app, Nat2Z.inj_add in Ha.
        unfold sv_cellsSA in Ha. rewrite sa_saves_cells_size in Ha. unfold SA_TR_FRAME, SA_TR_SAVES in Ha.
        apply ES. lia. }
      split.
      { destruct FKP as (K1 & (j1 & K2) & (j2 & K3) & (ln & K4) & (j3 & K5) & K6 & K7 & K8).
        assert (Z1 : Z.of_nat (cells_size sa_tr_fkhdr_cells) = 24) by reflexivity.
        assert (Z2 : Z.of_nat (cells_size sa_tr_sh_hd_cells) = 4) by reflexivity.
        assert (Z3 : Z.of_nat (cells_size sa_tr_sh_tl_cells) = 55) by reflexivity.
        assert (EFv : forall x, ac_fr F <= x < ac_fr F + 2048 -> ~ (V_A F <= x < V_A F + SA_V_SIZE) -> ASpKitSA.eqon m m' x)
          by exact EF.
        split; [eapply ASpKitSA.rw_cells_eqon; [exact K1|]; intros a Ha; rewrite Z1 in Ha; apply EFv;
                unfold V_A, SA_V_OFF, SA_V_SIZE; lia|].
        split; [exists j1; eapply ASpKitSA.rw_cells_eqon; [exact K2|]; intros a Ha; cbn in Ha; apply EFv;
                unfold V_A, SA_V_OFF, SA_V_SIZE; lia|].
        split; [exists j2; eapply ASpKitSA.rw_cells_eqon; [exact K3|]; intros a Ha; cbn in Ha; apply EFv;
                unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia|].
        split; [exists ln; eapply ASpKitSA.rw_cells_eqon; [exact K4|]; intros a Ha; cbn in Ha; apply EFv;
                unfold V_A, SA_V_OFF, SA_V_SIZE, SA_TR_LINE in *; lia|].
        split; [exists j3; eapply ASpKitSA.rw_cells_eqon; [exact K5|]; intros a Ha; cbn in Ha; apply EFv;
                unfold V_A, SA_V_OFF, SA_V_SIZE, SA_TR_LINE, SA_TR_LINE_SZ in *; lia|].
        split; [eapply ASpKitSA.rw_cells_eqon; [exact K6|]; intros a Ha;
                change (fk_fsizeA SA_TR_FKC) with 2048 in Ha; cbn [cells_size csize Nat.add] in Ha; apply EFv;
                unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia|].
        split; [eapply ASpKitSA.rw_cells_eqon; [exact K7|]; intros a Ha; rewrite Z2 in Ha; apply EHF'; lia|].
        eapply ASpKitSA.rw_cells_eqon; [exact K8|]; intros a Ha; rewrite Z3 in Ha; apply EHF'; unfold SA_TR_SH_TL in Ha; lia. }
      split.
      { eapply ASpKitSA.shz0_eqon; [exact SZ|]. intros a Ha.
        apply (eqon_shadow_spanSA m m' (ac_sp F) (2^47) SP0 ltac:(Z.div_mod_to_equations; lia) EHS).
        eapply shadow_span_inSA; [| | | | | | exact Ha]; Z.div_mod_to_equations; lia. }
      { eapply ASpKitSA.shw_eqon; [exact SW|]. intros a Ha.
        apply (eqon_shadow_spanSA m m' (ac_sp F) (2^47) SP0 ltac:(Z.div_mod_to_equations; lia) EHS).
        eapply shadow_span_inSA; [| | | | | | exact Ha]; Z.div_mod_to_equations; lia. } }
  Qed.

  

  Lemma base_keepSA : forall F K SPE RNG RNG' (d : DS) st st' m m',
    spctx_okSA F K SPE -> BaseSA F RNG d st m ->
    (forall x, ac_ab F <= x < 2^47 -> ASpKitSA.eqon m m' x) ->
    (forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrAS.d_sc_in <= x < AddrAS.d_sc_win + 8) ->
                  ~ (AddrAS.d_ihdr <= x < AddrAS.d_ihdr + 48) -> ASpKitSA.eqon m m' x) ->
    (forall x, ab3_addr (ac_buf F) <= x < ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> ASpKitSA.eqon m m' x) ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_sp F) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m' ->
    (forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO <= i
               < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA RNG' m' ->
    stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A -> stk_shw psegsAS m' (ac_sp F) ARM_STACK_A ->
    psa_so st' = psa_so st ->
    BaseSA F RNG' d st' m'.
  Proof.
    intros F K SPE RNG RNG' d st st' m m' SOK BASE ES EI EBUF KHI MI' ST' RT' RR' PEN' SZ0' SW' SOE.
    pose proof SOK as (AOK & _ & _ & _ & _ & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & _).
    pose proof ATOP_range as [TP _]. unfold ATOP_MIN in TP.
    assert (EI' : forall iv x, In iv CI -> fst iv <= x < snd iv -> (x < AddrAS.d_sc_in \/ AddrAS.d_sc_win + 8 <= x) ->
                    (x < AddrAS.d_ihdr \/ AddrAS.d_ihdr + 48 <= x) -> ASpKitSA.eqon m m' x)
      by (intros iv x IN Hx HS HI; apply (EI iv x IN Hx); lia).
    destruct BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN & SYS
                      & SBUF).
    split.
    { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)).
      split; [eapply ASpKitSA.rw_cells_eqon; [exact A1| aciK ACI_DSLC EI']|].
      split; [eapply ASpKitSA.rw_cells_eqon; [exact A2| aciK ACI_DSLC EI']|].
      split; [eapply ASpKitSA.rw_cells_eqon; [exact A3| aciK ACI_DSLC EI']|].
      exists rest. split; [exact LRr| eapply ASpKitSA.rw_cells_eqon; [exact A4| rewrite cb_size_4096SA; aciK ACI_DSLC EI']]. }
    split.
    { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5).
      exists flags, mode, tail, bufbytes.
      split; [eapply ASpKitSA.rw_cells_eqon; [exact F1| aciK ACI_FILE EI']|]. split; [exact F2|].
      split; [eapply ASpKitSA.rw_cells_eqon; [exact F3| aciK ACI_BUF EI']|]. split; [exact F4| exact F5]. }
    split.
    { eapply ASpKitSA.bytes_at_eqon; [exact PAY|]. intros a Ha.
      unfold to_bytes, Prelim.zlength in *. rewrite length_map in Ha.
      apply (proj1 (EBUF a ltac:(lia))). }
    split.
    { eapply ASpKitSA.bytes_at_eqon; [exact CFG|]. intros a Ha.
      unfold to_bytes, Prelim.zlength in *. rewrite length_map in Ha.
      apply (proj1 (EBUF a ltac:(lia))). }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply ASpKitSA.rw_cells_eqon; [exact ERR| aciK ACI_ERRNO EI']|].
    split; [split; [apply ACI_GOTSTD; exact RR'| apply ACI_STDC; exact RR']|].
    split; [exact MI'|]. split; [exact ST'|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - eapply ASpKitSA.rw_cells_eqon; [exact C1| aciK ACI_AUXV EI'].
      - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
        eapply ASpKitSA.bytes_at_eqon; [exact B1|]. intros a Ha.
        rewrite LN in Ha. apply (proj1 (ES a ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply ASpKitSA.bytes_at_eqon; [exact B2|]. intros a Ha.
        rewrite LN in Ha. apply (proj1 (ES a ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [exact RT'|]. split; [exact SZ0'|]. split; [exact SW'|].
    split; [exact (GS_FRAME m m' GLOB KHI)|].
    split; [exact PEN'|].
    split.
    { eapply sys_cells_eqonSA; [exact SYS|]. pose proof ACI_DSLC as (iv & IN & L & H).
      intros x Hx. apply (EI' iv x IN); clear - L H Hx;
        unfold A_DSLC_LO, A_DSLC_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in *; lia. }
    { destruct SBUF as ((io & S1) & (fb & S2) & (sa & S3) & (sw & S4)).
      split; [exists io; eapply ASpKitSA.rw_cells_eqon; [exact S1| rewrite cb_size_32769SA; aciK ACI_DSLC EI']|].
      split; [exists fb; eapply ASpKitSA.rw_cells_eqon; [exact S2| rewrite cb_size_65536SA; aciK ACI_DSLC EI']|].
      split; [exists sa; eapply ASpKitSA.rw_cells_eqon; [exact S3| rewrite cb_size_40001SA; aciK ACI_DSLC EI']|].
      exists sw; eapply ASpKitSA.rw_cells_eqon; [exact S4| rewrite cb_size_32768SA; aciK ACI_DSLC EI']. }
  Qed.

  

  Lemma base_reset_keepSA : forall F K SPE RNG RNG' (d d' : DS) st st' m m',
    spctx_okSA F K SPE -> BaseSA F RNG d st m ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    DslZlibS.zt_errno (d_t d') = DslZlibS.zt_errno (d_t d) ->
    (forall x, ac_ab F <= x < 2^47 -> ASpKitSA.eqon m m' x) ->
    (forall iv x, In iv CI -> fst iv <= x < snd iv ->
                  ~ (AddrAS.d_fabsent - 1054208 <= x < AddrAS.d_fabsent + 1624) -> ASpKitSA.eqon m m' x) ->
    (forall x, ab3_addr (ac_buf F) <= x < ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> ASpKitSA.eqon m m' x) ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_sp F) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m' ->
    (forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO <= i
               < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA RNG' m' ->
    stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A -> stk_shw psegsAS m' (ac_sp F) ARM_STACK_A ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (DslZlibS.zt_sys (d_t d')) ->
    psa_so st' = psa_so st ->
    BaseSA F RNG' d' st' m'.
  Proof.
    intros F K SPE RNG RNG' d d' st st' m m' SOK BASE EP EC E32 EA EE ES EI EBUF KHI MI' ST' RT' RR' PEN' SZ0' SW' SYSC SOE.
    pose proof SOK as (AOK & _ & _ & _ & _ & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & _).
    pose proof ATOP_range as [TP _]. unfold ATOP_MIN in TP.
    assert (EI' : forall iv x, In iv CI -> fst iv <= x < snd iv ->
                    (x < AddrAS.d_fabsent - 1054208 \/ AddrAS.d_fabsent + 1624 <= x) -> ASpKitSA.eqon m m' x)
      by (intros iv x IN Hx HS; apply (EI iv x IN Hx); lia).
    destruct BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN & SYS
                      & SBUF).
    unfold BaseSA, aef_cells. rewrite EP, EC, E32, EA, EE.
    split.
    { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)).
      split; [eapply ASpKitSA.rw_cells_eqon; [exact A1| aciK ACI_DSLC EI']|].
      split; [eapply ASpKitSA.rw_cells_eqon; [exact A2| aciK ACI_DSLC EI']|].
      split; [eapply ASpKitSA.rw_cells_eqon; [exact A3| aciK ACI_DSLC EI']|].
      exists rest. split; [exact LRr| eapply ASpKitSA.rw_cells_eqon; [exact A4| rewrite cb_size_4096SA; aciK ACI_DSLC EI']]. }
    split.
    { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5).
      exists flags, mode, tail, bufbytes.
      split; [eapply ASpKitSA.rw_cells_eqon; [exact F1| aciK ACI_FILE EI']|]. split; [exact F2|].
      split; [eapply ASpKitSA.rw_cells_eqon; [exact F3| aciK ACI_BUF EI']|]. split; [exact F4| exact F5]. }
    split.
    { eapply ASpKitSA.bytes_at_eqon; [exact PAY|]. intros a Ha.
      unfold to_bytes, Prelim.zlength in *. rewrite length_map in Ha.
      apply (proj1 (EBUF a ltac:(lia))). }
    split.
    { eapply ASpKitSA.bytes_at_eqon; [exact CFG|]. intros a Ha.
      unfold to_bytes, Prelim.zlength in *. rewrite length_map in Ha.
      apply (proj1 (EBUF a ltac:(lia))). }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply ASpKitSA.rw_cells_eqon; [exact ERR| aciK ACI_ERRNO EI']|].
    split; [split; [apply ACI_GOTSTD; exact RR'| apply ACI_STDC; exact RR']|].
    split; [exact MI'|]. split; [exact ST'|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - eapply ASpKitSA.rw_cells_eqon; [exact C1| aciK ACI_AUXV EI'].
      - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
        eapply ASpKitSA.bytes_at_eqon; [exact B1|]. intros a Ha.
        rewrite LN in Ha. apply (proj1 (ES a ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply ASpKitSA.bytes_at_eqon; [exact B2|]. intros a Ha.
        rewrite LN in Ha. apply (proj1 (ES a ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [exact RT'|]. split; [exact SZ0'|]. split; [exact SW'|].
    split; [exact (GS_FRAME m m' GLOB KHI)|].
    split; [exact PEN'|].
    split; [exact SYSC|].
    { destruct SBUF as ((io & S1) & (fb & S2) & (sa & S3) & (sw & S4)).
      split; [exists io; eapply ASpKitSA.rw_cells_eqon; [exact S1| rewrite cb_size_32769SA; aciK ACI_DSLC EI']|].
      split; [exists fb; eapply ASpKitSA.rw_cells_eqon; [exact S2| rewrite cb_size_65536SA; aciK ACI_DSLC EI']|].
      split; [exists sa; eapply ASpKitSA.rw_cells_eqon; [exact S3| rewrite cb_size_40001SA; aciK ACI_DSLC EI']|].
      exists sw; eapply ASpKitSA.rw_cells_eqon; [exact S4| rewrite cb_size_32768SA; aciK ACI_DSLC EI']. }
  Qed.
End KitK.

 
Lemma v_region_splitSA : forall {rc : runConstT} (m : word -> option byte) A cs, rw_cells psegsAS m A cs -> cells_size cs = 648%nat ->
  exists j0 j1, rw_cells psegsAS m A [CB 16 j0; CB 632 j1].
Proof.
  intros rc m A cs H S.
  assert (L : length (cells_bytes cs) = 648%nat) by (rewrite cells_bytes_length; [exact S| destruct H as [[W _] _]; exact W]).
  exists (firstn 16 (cells_bytes cs)), (skipn 16 (cells_bytes cs)).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.rw_cells_recast;
    [exact H| cbn; rewrite length_firstn, length_skipn; repeat split; lia| | cbn; rewrite S; reflexivity].
  cbn [cells_bytes cbytes app]. rewrite app_nil_r. apply firstn_skipn.
Qed.

 
Definition set_repSA (s : pslotsSA) (rep : Z) : pslotsSA := PSLSA (ps_af s) rep.

 
Lemma seed_ofSA_eq : forall c1, 0 <= c1 < 256 -> seed_ofSA c1 = seed_of c1.
Proof.
  intros c1 H.
  assert (EX : SA_RNG_XOR = seed_of 0) by (vm_compute; reflexivity).
  unfold seed_ofSA. rewrite EX. unfold seed_of. cbv zeta.
  match goal with |- context [Z.eqb (Z.lxor ?K c1) 0] => destruct (Z.eqb_spec (Z.lxor K c1) 0) as [E|E] end.
  - apply (proj1 (Z.lxor_eq_0_iff _ _)) in E. rewrite <- E in H. lia.
  - f_equal; try (vm_compute; reflexivity).
Qed.

 
Lemma fresh_vmcSA_wf : forall k CL ab,
  0 <= pk_pay k < 2^64 -> 0 <= pk_pay_len k < 2^64 -> 0 <= pk_cfg k < 2^64 -> 0 <= CL < 2^64 ->
  0 <= cfg_repeats (pk_c0 k) < 2^32 -> 0 <= cfg_terse (pk_c0 k) < 2^31 -> 0 <= cfg_step_max (pk_c0 k) < 2^64 ->
  0 <= pk_seed k < 2^64 -> 0 <= ab < 2^32 ->
  vmc_wf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.fresh_vmcSA k CL ab).
Proof.
  intros k CL ab P1 P2 P3 P4 P5 P6 P7 P8 P9.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.fresh_vmcSA. split; cbn; unfold zu64, zu32, zi31; try lia.
  all: try (unfold SA_FNV_BASIS; lia).
  all: try apply repeat_length.
  all: repeat (constructor; [unfold hzero, h_wf, zi31, zu64; lia|]); try constructor.
Qed.

 
 
 
 
Lemma eqon_munchSA : forall {rc : runConstT} W (m m' : word -> option byte) x, munch W m m' -> wmono psegsAS m m' ->
  0 <= x < 2^64 -> outside W x -> ASpKitSA.eqon m m' x.
Proof. intros rc W m m' x MU WM Hx O. split; [apply MU; rewrite Mem.wa_unsigned by lia; exact O| apply WM]. Qed.



 
Definition astr_keepSA {rc : runConstT} (m m' : word -> option byte) : Prop :=
  (forall x, AddrAS.d_sc_astr <= x < AddrAS.d_sc_astr + 40001 -> ASpKitSA.eqon m m' x)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.Odr4KeepSA.odr4_keepSA m m'
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m m'.
Lemma astr_keep_reflSA : forall {rc : runConstT} (m : word -> option byte), astr_keepSA m m.
Proof.
  intros rc m. split; [intros x _; split; [reflexivity| intros W; exact W]| split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.Odr4KeepSA.odr4_keepSA_refl| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA_refl]].
Qed.
Lemma astr_keep_transSA : forall {rc : runConstT} (m1 m2 m3 : word -> option byte),
  astr_keepSA m1 m2 -> astr_keepSA m2 m3 -> astr_keepSA m1 m3.
Proof.
  intros rc m1 m2 m3 (H1 & O1 & G1) (H2 & O2 & G2).
  split; [| split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.Odr4KeepSA.odr4_keepSA_trans _ _ _ O1 O2)| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA_trans _ _ _ G1 G2)]].
  intros x Hx. destruct (H1 x Hx) as [E1 W1]. destruct (H2 x Hx) as [E2 W2].
  split; [rewrite E2; exact E1| intros W; exact (W2 (W1 W))].
Qed.


Local Lemma imgsh_keepSA_of_wmonoSA : forall {rc : runConstT} (m m' : word -> option byte),
  wmono psegsAS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m m'.
Proof.
  intros rc m m' WM A n W _ _. cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at] in *.
  destruct W as (H0 & H1 & HW). split; [exact H0| split; [exact H1| intros i Hi; apply WM; exact (HW i Hi)]].
Qed.



Section PenvKitSA.
  Context {rc : runConstT}.
  #[local] Abbreviation shad := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad.

  Lemma disjoint_from_subSA : forall W A k A' k', disjoint_from W A k -> A <= A' -> A' + k' <= A + k -> disjoint_from W A' k'.
  Proof.
    induction W as [|[l h] W IH]; cbn [disjoint_from]; intros A k A' k' H H1 H2; [exact I|].
    destruct H as [H3 H4]. split; [lia| exact (IH A k A' k' H4 H1 H2)].
  Qed.

  Lemma penvA_m_munch6SA : forall W (m m' : word -> option byte), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m ->
    munch W m m' -> wmono psegsAS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashsafe W ->
    disjoint_from W OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.got_ssp 8 ->
    disjoint_from W AddrAS.d___stack_chk_guard 8 ->
    disjoint_from W (shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout)) (shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout) - shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout)) ->
    disjoint_from W AddrAS.img_lo (AddrAS.f__start - AddrAS.img_lo) ->
    disjoint_from W (shad AddrAS.img_lo) (shad AddrAS.f__start - shad AddrAS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m'.
  Proof.
    intros W m m' (ASH & (cn & SSP) & RCL & STRS) MU WM D1 D2 D3 D4 D5 D6.
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM| exact D1]|].
    split.
    { exists cn. destruct SSP as [G1 G2].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.got_ssp,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.ssp_guard in *.
      split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add]; assumption. }
    split.
    { destruct RCL as [SH LT]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout in *.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_lo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_hi
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rhi] in *.
      split; [| exact LT].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
      exact D4. }
    eapply Forall_impl; [| exact STRS]. intros [a str] (B & FA & A0 & AH & U & AW).
    cbn [fst snd] in *. unfold zlength in AH.
    split.
    { eapply bytes_at_transport; [exact B| exact MU|]. eapply disjoint_from_subSA; [exact D5| lia|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb. rewrite length_app, length_map. cbn [length]. lia. }
    split; [exact FA|]. split; [exact A0|]. split; [unfold zlength; exact AH|].
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
      eapply disjoint_from_subSA; [exact D6| |];
        rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.shad_div;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, zlength in *; Z.div_mod_to_equations; lia. }
    destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW). split; [exact AR|]. split; [exact AN|].
    exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
  Qed.
End PenvKitSA.




Lemma slot_cells_splitSA : forall {rc : runConstT} (m : word -> option byte) S1 FK SHF SM k af rep X sh sn st pad,
  rw_cells psegsAS m S1 (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad) ->
  rw_cells psegsAS m S1 (firstn 40 (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad))
  /\ rw_cells psegsAS m (S1 + 320) [C8 (wz rep)]
  /\ rw_cells psegsAS m (S1 + 328) (skipn 41 (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad)).
Proof.
  intros rc m S1 FK SHF SM k af rep X sh sn st pad H.
  replace (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad)
    with (firstn 40 (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad) ++ [C8 (wz rep)]
          ++ skipn 41 (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad)) in H by reflexivity.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app in H. destruct H as [H1 H2].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app in H2. destruct H2 as [H2 H3].
  assert (Z40 : Z.of_nat (cells_size (firstn 40 (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad))) = 320) by reflexivity.
  assert (Z8 : Z.of_nat (cells_size [C8 (wz rep)]) = 8) by reflexivity.
  rewrite Z40 in H2, H3. rewrite Z8 in H3. replace (S1 + 320 + 8) with (S1 + 328) in H3 by lia.
  split; [exact H1| split; [exact H2| exact H3]].
Qed.

 
Lemma slot_cells_joinSA : forall {rc : runConstT} (m : word -> option byte) S1 FK SHF SM k af r1 rep X sh sn st pad,
  rw_cells psegsAS m S1 (firstn 40 (sa_tr_slot_cells FK SHF SM k af r1 X sh sn st pad)) ->
  rw_cells psegsAS m (S1 + 320) [C8 (wz rep)] ->
  rw_cells psegsAS m (S1 + 328) (skipn 41 (sa_tr_slot_cells FK SHF SM k af r1 X sh sn st pad)) ->
  rw_cells psegsAS m S1 (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad).
Proof.
  intros rc m S1 FK SHF SM k af r1 rep X sh sn st pad H1 H2 H3.
  replace (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad)
    with (firstn 40 (sa_tr_slot_cells FK SHF SM k af r1 X sh sn st pad) ++ [C8 (wz rep)]
          ++ skipn 41 (sa_tr_slot_cells FK SHF SM k af r1 X sh sn st pad)) by reflexivity.
  assert (Z40 : Z.of_nat (cells_size (firstn 40 (sa_tr_slot_cells FK SHF SM k af r1 X sh sn st pad))) = 320) by reflexivity.
  assert (Z8 : Z.of_nat (cells_size [C8 (wz rep)]) = 8) by reflexivity.
  apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app _ _ _ _ _)). split; [exact H1|].
  rewrite Z40. apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app _ _ _ _ _)).
  split; [exact H2|]. rewrite Z8. replace (S1 + 320 + 8) with (S1 + 328) by lia. exact H3.
Qed.



Lemma spriv_keepSA : forall {rc : runConstT} F K SPE k s s' sv (m m' : word -> option byte) X sh sn st pad,
  spctx_okSA F K SPE -> sprivSA F SPE k s sv m ->
  rw_cells psegsAS m' (ac_sp F)
    (sa_tr_slot_cells (ac_fr F) (shadow_of (ac_fr F)) (ac_fr F) k (ps_af s') (ps_rep s') X sh sn st pad) ->
  (forall x, ac_sp F + (SA_TR_FRAME - SA_TR_SAVES) <= x < 2^47 -> ASpKitSA.eqon m m' x) ->
  (forall x, ac_fr F <= x < ac_fr F + 2048 -> ~ (V_A F <= x < V_A F + SA_V_SIZE) -> ASpKitSA.eqon m m' x) ->
  (forall a', ac_sp F <= a' < 2^47 -> ASpKitSA.eqon m m' (shadow_of a')) ->
  (forall a', ac_fr F <= a' < ac_fr F + 2048 -> ASpKitSA.eqon m m' (shadow_of a')) ->
  sprivSA F SPE k s' sv m'.
Proof.
  intros rc F K SPE k s s' sv m m' X sh sn st pad SOK SPR SL ES EF EHS EHF.
  pose proof SOK as (AOK & _ & _ & _ & _ & SAB & _).
  pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & _ & _ & _ & _ & _ & _ & _ & _ & VIM & _).
  pose proof ATOP_range as [TP _]. unfold ATOP_MIN in TP.
  assert (FR0 : 0 <= ac_fr F) by (unfold V_A, SA_V_OFF in VIM; lia).
  assert (FR8 : ac_fr F mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (EHF' : forall x, shadow_of (ac_fr F) <= x < shadow_of (ac_fr F) + 256 -> ASpKitSA.eqon m m' x).
  { intros x Hx. apply (eqon_shadow_spanSA m m' (ac_fr F) (ac_fr F + 2048) FR0 FR8 EHF).
    replace (ac_fr F + 2048 - ac_fr F) with 2048 by lia. exact Hx. }
  destruct SPR as (_ & (padc & PSZ & S2) & FKP & SZ & SW).
  unfold SA_TR_SAVES, SA_TR_FRAME in PSZ, ES.
  assert (SPE1 : ac_sp F + 512 <= SPE) by lia.
  assert (SP0 : 0 <= ac_sp F) by (unfold ARM_STACK_A in ALS; lia).
  split; [exists X, sh, sn, st, pad; exact SL|].
  split.
  { exists padc. split; [unfold SA_TR_FRAME; exact PSZ|]. eapply ASpKitSA.rw_cells_eqon; [exact S2|]. intros a Ha.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app, Nat2Z.inj_add in Ha.
    unfold sv_cellsSA in Ha. rewrite sa_saves_cells_size in Ha. unfold SA_TR_FRAME, SA_TR_SAVES in Ha.
    apply ES. lia. }
  split.
  { destruct FKP as (K1 & (j1 & K2) & (j2 & K3) & (ln & K4) & (j3 & K5) & K6 & K7 & K8).
    assert (Z1 : Z.of_nat (cells_size sa_tr_fkhdr_cells) = 24) by reflexivity.
    assert (Z2 : Z.of_nat (cells_size sa_tr_sh_hd_cells) = 4) by reflexivity.
    assert (Z3 : Z.of_nat (cells_size sa_tr_sh_tl_cells) = 55) by reflexivity.
    split; [eapply ASpKitSA.rw_cells_eqon; [exact K1|]; intros a Ha; rewrite Z1 in Ha; apply EF;
            unfold V_A, SA_V_OFF, SA_V_SIZE; lia|].
    split; [exists j1; eapply ASpKitSA.rw_cells_eqon; [exact K2|]; intros a Ha; cbn in Ha; apply EF;
            unfold V_A, SA_V_OFF, SA_V_SIZE; lia|].
    split; [exists j2; eapply ASpKitSA.rw_cells_eqon; [exact K3|]; intros a Ha; cbn in Ha; apply EF;
            unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia|].
    split; [exists ln; eapply ASpKitSA.rw_cells_eqon; [exact K4|]; intros a Ha; cbn in Ha; apply EF;
            unfold V_A, SA_V_OFF, SA_V_SIZE, SA_TR_LINE in *; lia|].
    split; [exists j3; eapply ASpKitSA.rw_cells_eqon; [exact K5|]; intros a Ha; cbn in Ha; apply EF;
            unfold V_A, SA_V_OFF, SA_V_SIZE, SA_TR_LINE, SA_TR_LINE_SZ in *; lia|].
    split; [eapply ASpKitSA.rw_cells_eqon; [exact K6|]; intros a Ha;
            change (fk_fsizeA SA_TR_FKC) with 2048 in Ha; cbn [cells_size csize Nat.add] in Ha; apply EF;
            unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia|].
    split; [eapply ASpKitSA.rw_cells_eqon; [exact K7|]; intros a Ha; rewrite Z2 in Ha; apply EHF'; lia|].
    eapply ASpKitSA.rw_cells_eqon; [exact K8|]; intros a Ha; rewrite Z3 in Ha; apply EHF'; unfold SA_TR_SH_TL in Ha; lia. }
  split.
  { eapply ASpKitSA.shz0_eqon; [exact SZ|]. intros a Ha.
    apply (eqon_shadow_spanSA m m' (ac_sp F) (2^47) SP0 ltac:(Z.div_mod_to_equations; lia) EHS).
    eapply shadow_span_inSA; [| | | | | | exact Ha]; Z.div_mod_to_equations; lia. }
  { eapply ASpKitSA.shw_eqon; [exact SW|]. intros a Ha.
    apply (eqon_shadow_spanSA m m' (ac_sp F) (2^47) SP0 ltac:(Z.div_mod_to_equations; lia) EHS).
    eapply shadow_span_inSA; [| | | | | | exact Ha]; Z.div_mod_to_equations; lia. }
Qed.

 
 
 
 
Definition rmregsSA {rc : runConstT} (F : actxA) (SPE ra t : Z)
    (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y28 y29 y30 y31 : word) : bvmap 5 word :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_J.lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (wz ra) y5 y6 y7 (wz t)
    y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y28 y29 y30 y31.

Section MallocR.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  

  Hypothesis PENV_ZK : forall F LB sp m m' L RNG st LB0 L' RNG' st' LB',
    actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zpresSA AI LB sp (V_A F) m m' ->
    AHEAPa L RNG st LB0 m -> AHEAPa L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m'.
   
  Hypothesis AMK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMapKeepA.AI_mapkeep AI.

  Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].
  Local Ltac sassum_ce := match goal with H : ?T |- ?G => constr_eq T G; exact H end.

  

  Lemma r_mallocSA : forall F K SPE RNG (d : DS) st m m0 k s sv c LA head armed w1 w2 w3 w4 (n ra : Z)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    spctx_okSA F K SPE -> fpA F RNG -> unw_okSA F SPE sv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> In ra SA_TR_MALLOC_RAS ->
    0 <= n <= 65536 -> 0 <= d_live d -> d_live d + (16 + n) <= 4194304 ->
    RstabSA F SPE RNG d st m k s sv LA head armed ->
    (forall b, In b LA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                          /\ 16 <= ab3_size b) ->
    VAT psegsAS m (V_A F) c ->
    rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz w1)] -> rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz w2)] ->
    rw_cells psegsAS m AddrAS.d_sc_dict [C8 (wz w3)] -> rw_cells psegsAS m AddrAS.d_sc_win [C8 (wz w4)] ->
    AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m ->
    presFA AI F (winFSA F SPE) m0 m ->
    (forall (p : aptrA) (A : Z) (junk : list byte) (st1 : PStateA) (RNG1 : footprint) (m1 : word -> option byte)
            (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG1 -> psa_so st1 = psa_so st ->
       RstabSA F SPE RNG1 d st1 m1 k s sv LA head armed ->
       VAT psegsAS m1 (V_A F) c ->
       rw_cells psegsAS m1 AddrAS.d_sc_in [C8 (wz w1)] -> rw_cells psegsAS m1 AddrAS.d_sc_out [C8 (wz w2)] ->
       rw_cells psegsAS m1 AddrAS.d_sc_dict [C8 (wz w3)] -> rw_cells psegsAS m1 AddrAS.d_sc_win [C8 (wz w4)] ->
       AHEAPa (ac_L F) RNG1 (psa_m st1)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p)
            A (16 + n) :: (map to_ablock (ac_lb F ++ LA) ++ ac_fk F)) m1 ->
       rw_cells psegsAS m1 A [CB (Z.to_nat (16 + n)) junk] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock_range A (16 + n) ->
       rng RNG1 A (16 + n) ->
       rng RNG1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (16 + n + 7)) ->
       presFA AI F (winFSA F SPE) m0 m1 -> mem_inv psegsAS m1 -> astr_keepSA m m1 ->
       ExecF.evtF psegsAS RNG1 (Q1 (true, zgrantSA d p (16 + n)) st1 RNG1)
         (MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_J.lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (wz ra)
                t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7 y19 y20 y21 t3 t4 t5 t6)
             FR (wz ra) fc None m1 (seg_rom psegsAS))) ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) Lz (Z.to_N n) d) st Q1
      (MS (rmregsSA F SPE ra (16 + n) y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y28 y29 y30 y31) FR
          (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_SYM) fc None m (seg_rom psegsAS)).
  Proof.
    intros F K SPE RNG d st m m0 k s sv c LA head armed w1 w2 w3 w4 n ra y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y28
      y29 y30 y31 FR fc Q1 SP FP UW RSV RAS NR L0 LOK RS BLA V SC1 SC2 SC3 SC4 HP PR0 KC.
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & _ & _ & _ & _ & _ & _ & _ & _ & _ & SP0 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (spctx_tr_stackSA F K SPE SP) as TRS. unfold TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in TRS.
    assert (S512 : 512 <= SPE) by lia.
    pose proof (sa_tr_s1_cases SPE S512 SPE16) as (TS & _). rewrite <- ES1 in TS.
    unfold ARM_STACK_A in ALS.
    pose proof RS as (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR).
    pose proof BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN & SYS
                        & SBUF).
    pose proof UW as (U1 & U2 & U3 & CS & UM & UF).
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      unfold SA_START_OFF. Z.div_mod_to_equations. lia. }
    assert (RAE : 4096 <= ra /\ ra <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC /\ ra mod 2 = 0 /\ ra < 2^47).
    { unfold SA_TR_MALLOC_RAS in RAS. clear - RAS.
      destruct RAS as [<-|[<-|[<-|[<-|[]]]]];
        (split; [vm_compute; discriminate|]); (split; [intro E; vm_compute in E; discriminate E|]);
        split; vm_compute; reflexivity. }
    set (LB := map to_ablock (ac_lb F ++ LA) ++ ac_fk F) in *.
     
    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX Lz) with 65536%N. change (DSL_LIVE_MAX Lz) with 4194304%N.
    change (DSL_ARENA_HDR Lz) with 16%N.
    apply implMDA_getDSA.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK2].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    replace (Z.of_N (16 + Z.to_N n)) with (16 + n) by lia.
    unfold rmregsSA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_J.lregs0S.
    eapply (implMDA_liftP_bindSA RNG (amallocD RESV (16 + n)) _ d st
              (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                 match r with
                 | Some p => psa_so s' = psa_so st
                     /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.amalloc_post CI AHEAPa (ac_L F) RNG
                          (wz ra) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) (wz SPE) (wz (ac_sp F)) (wz SHB) y19 y20 y21
                          (wz SA_FNV_BASIS) (wz (shadow_of (ac_fr F))) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192))
                          (wz 1) FR fc (psa_m st) LB (16 + n) (ac_lo F) m (psa_m s', Some p) RNG' ms'
                        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m (ms_mem ms'))
                 | None => False
                 end)).
    assert (U_ra : bv_unsigned (wz ra) = ra) by (apply unsigned_lit; lia_nd).
    assert (U_sp : bv_unsigned (wz (ac_sp F)) = ac_sp F) by (apply unsigned_lit; lia_nd).
    assert (U_spe : bv_unsigned (wz SPE) = SPE) by (apply unsigned_lit; lia_nd).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_amalloc.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_epost_mono.
      - eapply (proj1 AMK (ac_L F) RNG
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m st) LB (16 + n) (ac_lo F)
                  (atr_unwSA (ac_L F) (wz SPE) (sv1 sv)) RESV).
        all: rewrite ?U_ra, ?U_sp, ?U_spe.
        all: rewrite ?unsigned_lit by first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; lia_nd)
                                            | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC in *; lia_nd) ].
        all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX.
        all: try sassum_ce.
        all: try first [ exact HP | exact MEMI | exact RSV | reflexivity ].
        all: try (eapply stk_split; [exact STK| lia_nd]).
        all: try (eapply aunw_trSA; [exact AOK| exact SPR| exact UW| lia| lia| exact SPE16| exact TOPB
                                    | rewrite unsigned_lit by lia; apply UM; exact RAS| exact U2
                                    | eapply ExecF.rng_sub'; [exact FP1| lia]]).
        all: try (eapply ExecF.rng_sub'; [exact FP1| lia]).
        all: try lia_nd.
        all: try (Z.div_mod_to_equations; lia).
      - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
     
    intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction].
    destruct HQ1 as (SOE & (LE & t0 & t1 & t2 & a0' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & EMS & MI1 & ST1
                     & PRES1 & RR) & IMGK).
    subst ms'. cbn [ms_mem] in IMGK. cbn [snd] in RR. destruct RR as (A & junk & EA & BR & HA2 & BLK & RA & RAS' & _). subst a0'.
    cbv beta iota. apply implMDA_modify_retSA.
    change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs) with (seg_rom psegsAS).
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs with psegsAS in MI1, ST1, BLK.
    replace (ret_pc (wz ra)) with (wz ra) by (symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even; lia).
    rewrite unsigned_lit in PRES1, ST1 by lia_nd.
    change (sd_arena_calls (sd_live (sd_arena d ((p, 16 + n) :: d_arena d)) (d_live d + (16 + n))) (N.succ (d_arena_calls d)))
      with (zgrantSA d p (16 + n)).
     
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    assert (FK5' : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC)) LB)
      by (subst LB; apply in_or_app; right; exact FK5).
    assert (EP : forall a, 0 <= a < 2^64 ->
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI LB (ac_sp F) a ->
                   ASpKitSA.eqon m m1 a)
      by (intros a Ha HC; exact (PRES1 a Ha HC)).
    assert (ES : forall x, ac_sp F <= x < 2^47 -> ASpKitSA.eqon m m1 x) by (intros x Hx; apply EP; [lia| left; lia]).
    assert (EI : forall iv x, In iv CI -> fst iv <= x < snd iv -> ASpKitSA.eqon m m1 x).
    { intros iv x IN Hx. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in H1.
      apply EP; [lia|]. right. left. exists iv. split; [exact IN| lia]. }
    assert (EF : forall x, ac_fr F <= x < ac_fr F + 2048 -> ASpKitSA.eqon m m1 x).
    { intros x Hx. apply EP; [lia|]. right. right. left. eexists. split; [exact FK5'|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size].
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048. lia. }
    assert (EB : forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> ASpKitSA.eqon m m1 x).
    { intros b x Hb Hx. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (BB0 & _ & BB1).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size in Hx. cbn [to_ablock fst snd
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in *.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BB0.
      apply EP; [lia|]. right. right. left. exists (to_ablock (q, A0, n0)). split; [exact IN| cbn; lia]. }
    assert (EH : forall a', 0 <= a' < 2^47 ->
                 (ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a'
                  \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_fake LB a') -> ASpKitSA.eqon m m1 (shadow_of a')).
    { intros a' R H. apply EP; [rewrite shadow_of_div; pose proof (div8_bounds a'); unfold SHB; lia|].
      right. right. right. exists a'. split; [exact H| symmetry; apply ArmKeepKitSA.shad_shadow_of]. }
    assert (EHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> ASpKitSA.eqon m m1 (shadow_of a')).
    { intros a' Ha. apply EH; [lia|]. right. right.
      exists SA_TR_FKC, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC).
      split; [exact FK5'| change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048; lia]. }
    assert (EHS : forall a', ac_sp F <= a' < 2^47 -> ASpKitSA.eqon m m1 (shadow_of a'))
      by (intros a' Ha; apply EH; [lia| left; lia]).
    assert (KHI : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
              m1 (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
              /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m1 (Mem.wa (shadow_of a)) <> None)).
    { intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in H1.
      apply PRES1; [rewrite shadow_of_div; pose proof (div8_bounds a); unfold SHB; lia_nd|].
      right. right. right. exists a. split; [right; left; exists iv; split; [exact Hiv| lia]| symmetry; apply ArmKeepKitSA.shad_shadow_of]. }
     
    assert (SPS : ac_lo F <= ac_sp F - 131072) by lia.
    assert (EHstk : forall x, shadow_of (ac_sp F - 131072) <= x < shadow_of (ac_sp F - 131072) + (ac_sp F - (ac_sp F - 131072)) / 8 ->
                      ASpKitSA.eqon m m1 x).
    { apply eqon_shadow_spanSA; [lia| Z.div_mod_to_equations; lia|]. intros a' Ha'. apply EH; [lia| left; lia]. }
     
    assert (RS1 : RstabSA F SPE RNG' d s' m1 k s sv LA head armed).
    { eapply (rstab_keepSA AI GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                F K SPE RNG RNG' d st s' m m1 k s sv LA head armed SP (fun b Hb => proj2 (BLA b Hb)) RS ES
                (fun iv x IN Hx _ => EI iv x IN Hx) (fun x Hx _ => EF x Hx) EB EHS EHF KHI MI1 ST1
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HA2 RTC)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HA2)
                (conj (PENV_ZK F LB (ac_sp F) m m1 _ _ _ _ _ _ _ _ (actx_okA_site F AOK)
                         (fun a Ha HC _ => PRES1 a Ha HC) HP HA2 (proj1 PEN))
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.penvA_rng_mono RNG RNG' LE (proj2 PEN))));
        [| | exact SOE| exact LE].
      - unfold stk_shz0 in *. eapply ASpKitSA.shz0_eqon; [exact SZ0|]. intros a Ha. apply EHstk.
        eapply (shadow_span_inSA (ac_sp F - 131072) (ac_sp F) (ac_sp F - 131072) 131072); [| | | | | | exact Ha];
          Z.div_mod_to_equations; lia.
      - unfold stk_shw in *. eapply ASpKitSA.shw_eqon; [exact SW|]. intros a Ha. apply EHstk.
        eapply (shadow_span_inSA (ac_sp F - 131072) (ac_sp F) (ac_sp F - 131072) 131072); [| | | | | | exact Ha];
          Z.div_mod_to_equations; lia. }
    assert (V1 : VAT psegsAS m1 (V_A F) c).
    { unfold VAT in *. eapply ASpKitSA.rw_cells_eqon; [exact V|]. intros x Hx. rewrite vcells_size in Hx.
      unfold VSIZE, V_A, SA_V_OFF in *. apply EF. lia. }
    assert (KSC : forall A0 w, rw_cells psegsAS m A0 [C8 w] -> A_DSLC_LO <= A0 -> A0 + 8 <= A_DSLC_HI ->
                    rw_cells psegsAS m1 A0 [C8 w]).
    { intros A0 w H L1 L2. eapply ASpKitSA.rw_cells_eqon; [exact H|]. destruct ACI_DSLC as (iv & IN & I1 & I2).
      intros x Hx. apply (EI iv x IN). cbn in Hx. lia. }
    eapply KC; try eassumption.
    all: try (apply KSC; [eassumption| unfold A_DSLC_LO, A_DSLC_HI; lia| unfold A_DSLC_LO, A_DSLC_HI; lia]).
     
    all: try (lazymatch goal with |- astr_keepSA _ _ =>
                split;
                [ let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                  destruct ACI_DSLC as (iv & IN & I1 & I2); apply (EI iv x IN);
                  unfold A_DSLC_LO, A_DSLC_HI in *; lia
                | split;
                  [ let a := fresh "a" in let Ha := fresh "Ha" in let Hin := fresh "Hin" in intros a Ha Hin;
                    destruct ACI_DSLC as (iv & IN & I1 & I2); cbn [In] in Hin;
                    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; apply (EI iv _ IN);
                    unfold A_DSLC_LO, A_DSLC_HI in *; lia
                  | exact IMGK ] ] end).
     
    eapply ASpPresSA.presFA_trans; [exact PR0|].
    intros a Ha HC. unfold aclientA, winFSA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - apply PRES1; [exact Ha|]. left. lia_nd.
    - apply PRES1; [exact Ha|]. right. right. left. exists (to_ablock b).
      split; [subst LB; apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb|].
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size in Hr. cbn. cbn in Hr. lia.
    - apply PRES1; [exact Ha|]. right. right. left. exists b. split; [subst LB; apply in_or_app; right; exact Hb| exact Hr].
    - apply PRES1; [exact Ha|]. right. left. exact Hi.
    - assert (A47 : 0 <= a' < 2^47).
      { destruct Ha' as [X|(b & Hb & Hr)]; [lia_nd|]. pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FK.
        first [ (clear - FK Hr; lia) | lia ]. }
      destruct Ha' as [X|(b & Hb & Hr)].
      + apply PRES1; [exact Ha|]. right. right. right. exists a'. split; [left; lia_nd| symmetry; apply ArmKeepKitSA.shad_shadow_of].
      + destruct b as [[q|cl0] A0 n0].
        * assert (INb : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap q) A0 n0) LB)
            by (subst LB; apply in_or_app; right; exact Hb).
          cbn in Hr.
          destruct (ArmKeepKitSA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ q A0 n0 a' HP INb HA2 (or_intror INb) Hr) as [E W].
          split; [exact E| intros _; exact W].
        * apply PRES1; [exact Ha|]. right. right. right. exists a'. split; [| symmetry; apply ArmKeepKitSA.shad_shadow_of].
          right. right. exists cl0, A0, n0. split; [subst LB; apply in_or_app; right; exact Hb| cbn in Hr; exact Hr].
  Qed.

   
  Local Ltac ko KO := apply KO; [lia| cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA outside];
                                   unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia].
  

  Local Ltac pdjSA := lazymatch goal with
    | |- disjoint_from _ ?B ?n =>
        let a := eval vm_compute in B in let b := eval vm_compute in n in change n with b; change B with a;
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA disjoint_from]; unfold V_A, SA_V_OFF in *;
        repeat split; try exact I; lia
    | |- _ /\ _ => split; pdjSA
    end.

  

  Lemma r_closeSA : forall F K SPE RNG (d : DS) st m1 m' m0 k s sv c LA armed (p : aptrA) (A t SC : Z),
    spctx_okSA F K SPE ->
    16 <= t <= 16 + 65536 -> AddrAS.d_sc_in <= SC -> SC <= AddrAS.d_sc_win ->
    RstabSA F SPE RNG d st m1 k s sv LA (mv_arena c) armed ->
    (forall b, In b LA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                          /\ 16 <= ab3_size b) ->
    AHEAPa (ac_L F) RNG (psa_m st)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A t
         :: (map to_ablock (ac_lb F ++ LA) ++ ac_fk F)) m1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock_range A t ->
    presFA AI F (winFSA F SPE) m0 m1 ->
    rw_cells psegsAS m' A [C8 (wz (mv_arena c)); C8 (wz t)] ->
    rw_cells psegsAS m' (A + 16) [CB (Z.to_nat (t - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (t - 16)))] ->
    munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA A t (V_A F) SC (ac_sp F)) m1 m' ->
    wmono psegsAS m1 m' -> mem_inv psegsAS m' ->
    stk_shz0 psegsAS m' (ac_sp F) 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m' (ac_sp F - 4096) 4096 ->
    RstabSA F SPE RNG (zgrantSA d p t) st m' k s sv ((p, A, t) :: LA) A armed
    /\ (forall b, In b ((p, A, t) :: LA) ->
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b) /\ 16 <= ab3_size b)
    /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ (p, A, t) :: LA) ++ ac_fk F) m'
    /\ presFA AI F (winFSA F SPE) m0 m'
    /\ astr_keepSA m1 m'.
  Proof.
    intros F K SPE RNG d st m1 m' m0 k s sv c LA armed p A t SC SP T16 SC1 SC2 RS BLA HP1 BR PR0 HD PL MU WM MI' SZW MP.
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSA F K SPE SP) as TRS. unfold TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in TRS.
    assert (S512 : 512 <= SPE) by lia.
    pose proof (sa_tr_s1_cases SPE S512 SPE16) as (TS & _). rewrite <- ES1 in TS.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048 in FKF, FK5.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    pose proof BR as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
    pose proof RS as (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR).
    pose proof BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN & SYS
                        & SBUF).
    set (LB := map to_ablock (ac_lb F ++ LA) ++ ac_fk F) in *.
    assert (FK5' : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC) (ac_fr F) 2048) LB)
      by (subst LB; apply in_or_app; right; exact FK5).
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP1) as ND.
    inversion ND as [|? ? NIN ND']. subst.
    assert (DJB : forall b, In b LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                                         + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b <= A
                                       \/ A + t <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b).
    { intros b Hb. assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A t <> b)
        by (intros E; subst b; exact (NIN Hb)).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP1
                    (or_introl eq_refl) (or_intror Hb) NE) as D. cbn in D. lia. }
    pose proof (DJB _ FK5') as DJF. cbn in DJF.
     
    assert (SHW : shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096) = shadow_of (ac_sp F)).
    { unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    assert (SHB8 : forall a', 0 <= a' < 2^47 -> SHB <= shadow_of a' < SHB + 2^44)
      by (intros a' Ha'; rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    assert (SHM : forall a' b', 0 <= a' -> a' + 8 <= b' -> shadow_of a' + 1 <= shadow_of b')
      by (intros a' b' H1 H2; rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
    pose proof (SHB8 (ac_sp F) ltac:(lia)) as SBS. pose proof (SHB8 (ac_sp F - 4096) ltac:(lia)) as SBW.
    assert (SHW2 : 8 * (shadow_of (ac_sp F - 4096) - SHB) <= ac_sp F - 4096 < 8 * (shadow_of (ac_sp F - 4096) - SHB) + 8)
      by (rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    unfold SHB in SBS, SBW, SHB8, SHW2.
     
    assert (KO : forall x, 0 <= x < 2^64 ->
                   outside (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA A t (V_A F) SC (ac_sp F)) x ->
                   ASpKitSA.eqon m1 m' x)
      by (intros x Hx O; exact (eqon_munchSA _ m1 m' x MU WM Hx O)).
    assert (KS : forall x, ac_sp F <= x < 2^47 -> ASpKitSA.eqon m1 m' x) by (intros x Hx; ko KO).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrAS.d_sc_in <= x < AddrAS.d_sc_win + 8) ->
                   ASpKitSA.eqon m1 m' x).
    { intros iv x IN Hx NS. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in H1. ko KO. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> ~ (V_A F <= x < V_A F + SA_V_SIZE) -> ASpKitSA.eqon m1 m' x).
    { intros x Hx NV. unfold SA_V_SIZE in NV. ko KO. }
     
    assert (BLB : forall b, In b (ac_lb F ++ LA) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
              /\ (ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + 2048 <= ab3_addr b)
              /\ (ab3_addr b + ab3_size b <= A \/ A + t <= ab3_addr b)).
    { intros b Hb. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP1 (or_intror IN))
        as (_ & (BK0 & _) & _).
      assert (NE : to_ablock (q, A0, n0) <>
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC) (ac_fr F) 2048) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP1
                    (or_intror IN) (or_intror FK5') NE) as D. cbn in D.
      pose proof (DJB _ IN) as D2. cbn in D2.
      split; [exact BK0| split; lia]. }
    assert (KB : forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> ASpKitSA.eqon m1 m' x).
    { intros b x Hb Hx. destruct (BLB b Hb) as (BKb & DF & DA).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BKb.
      clear FKF BK TS. ko KO. }
    assert (KHS : forall a', ac_sp F <= a' < 2^47 -> ASpKitSA.eqon m1 m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      assert (SM : shadow_of (ac_sp F) <= shadow_of a') by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      ko KO. }
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> ASpKitSA.eqon m1 m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      pose proof (SHM a' (ac_sp F - 4096) ltac:(lia) ltac:(lia)) as SM. ko KO. }
    assert (KHI : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
              m' (Mem.wa (shadow_of a)) = m1 (Mem.wa (shadow_of a))
              /\ (wview psegsAS m1 (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)).
    { intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in H1.
      pose proof (SHB8 a ltac:(lia)) as SB.
      pose proof (SHM a (ac_sp F - 4096) ltac:(lia) ltac:(lia)) as SM.
      exact (KO (shadow_of a) ltac:(lia) ltac:(cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA outside];
                                                  unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia)). }
     
    assert (ST' : stk psegsAS m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport; [exact STK| exact MU| exact WM|]. intros x Hx.
      destruct (Z_lt_le_dec x (ac_sp F - 4096)) as [LX|LX].
      - left. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA outside]; unfold V_A, SA_V_OFF in *;
          repeat split; try exact I; lia.
      - right. assert (NN : m' (Mem.wa x) <> None) by (apply MP; rewrite Mem.wa_unsigned by lia; lia).
        destruct (m' (Mem.wa x)) as [b|] eqn:E; [exists b; reflexivity| contradiction]. }
    assert (RT' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|]. intros x Hx.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_rt_pages in Hx.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA outside]; unfold V_A, SA_V_OFF in *;
        repeat split; try exact I; lia. }
    assert (SZ0' : stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, ARM_STACK_A in *.
      replace 131072 with ((131072 - 4096) + 4096) by reflexivity.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_app; [lia| lia| lia| Z.div_mod_to_equations; lia
                                                                            | Z.div_mod_to_equations; lia| lia| |].
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m1 (ac_sp F - ((131072 - 4096) + 4096))
                      ((131072 - 4096) + 4096) (ac_sp F - ((131072 - 4096) + 4096)) (131072 - 4096) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ0)
          as S1.
        eapply ASpKitSA.shz0_eqon; [exact S1|]. intros a Ha.
        assert (SA0 : shadow_of (ac_sp F - ((131072 - 4096) + 4096)) <= a < shadow_of (ac_sp F - 4096)).
        { unfold shadow_of, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
          rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
        pose proof (SHB8 (ac_sp F - ((131072 - 4096) + 4096)) ltac:(lia)) as SB.
        apply KO; [lia| cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA outside];
                        unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia].
      - replace (ac_sp F - ((131072 - 4096) + 4096) + (131072 - 4096)) with (ac_sp F - 4096) by lia. exact SZW. }
    assert (SW' : stk_shw psegsAS m' (ac_sp F) ARM_STACK_A)
      by (unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]).
    assert (RR' : forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO <= i
                            < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None).
    { intros i Hi. pose proof Hi as Hi0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI in Hi0.
      rewrite MU; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP1 i Hi)|].
      rewrite Mem.wa_unsigned by lia. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA outside];
        unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia. }
    assert (PEN' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA RNG m').
    { split; [| exact (proj2 PEN)].
      eapply penvA_m_munch6SA; [exact (proj1 PEN)| exact MU| exact WM| | | | | |].
      all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashsafe.
      all: clear TS.
      1: pdjSA. 1: pdjSA. 1: pdjSA. all: pdjSA. }
    pose proof (rstab_keepSA AI GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                  F K SPE RNG RNG d st st m1 m' k s sv LA (mv_arena c) armed SP (fun b Hb => proj2 (BLA b Hb)) RS KS KI
                  (fun x Hx NV => KF x ltac:(change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC)
                                               with 2048 in Hx; exact Hx) NV)
                  KB KHS
                  (fun a' Ha' => KHF a' ltac:(change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC)
                                                with 2048 in Ha'; exact Ha'))
                  KHI MI' ST' RT' RR' PEN' SZ0' SW' eq_refl (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl RNG))
      as (CH' & PZ' & AR' & ARMC' & FAR' & IH' & SZV' & BASE' & VHU' & SPR').
    split; [| split; [| split; [| split]]].
    -  
      split.
      { cbn [zgrantSA d_arena sd_arena_calls sd_live sd_arena arena_chain].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. exists (mv_arena c). split; [exact HD| exact CH']. }
      split; [constructor; [cbn [ab3_addr ab3_size fst snd]; exact PL| exact PZ']|].
      split; [exact AR'|]. split; [exact ARMC'|]. split; [exact FAR'|]. split; [exact IH'|]. split; [exact SZV'|].
      split; [exact BASE'|]. split; [exact VHU'| exact SPR'].
    - intros b [<-|Hb]; [| exact (BLA b Hb)]. unfold ab3_addr, ab3_size. cbn [fst snd].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI; exact BK| lia].
    -  
      assert (HP' : AHEAPa (ac_L F) RNG (psa_m st)
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A t :: LB) m').
      { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG (psa_m st) _ m1 m'
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA A t (V_A F) SC (ac_sp F)) HP1 MU WM _).
        destruct ACI_DSLC as (iv & IN & I1 & I2).
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA].
        constructor; [right; left; exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A t);
                      split; [left; reflexivity| cbn; lia]|].
        constructor; [left; right; right; exists SA_TR_FKC, (ac_fr F), 2048; split; [right; exact FK5'|
                        cbn [fst snd]; unfold V_A, SA_V_OFF; lia]|].
        constructor; [left; right; left; exists iv; split; [exact IN| cbn [fst snd]; unfold A_DSLC_LO, A_DSLC_HI in *; lia]|].
        constructor; [left; left; cbn [fst snd]; lia|].
        constructor; [| constructor].
        right; right; left; cbn [fst snd]; unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
          rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_perm; [| exact HP'].
      subst LB. rewrite !map_app. cbn [map]. rewrite <- !app_assoc. cbn [app]. apply Permutation_middle.
    -  
      eapply ASpPresSA.presFA_trans; [exact PR0|].
      intros a Ha HC. split; [| intros X; apply WM; exact X].
      apply MU. rewrite Mem.wa_unsigned by lia. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA outside].
      unfold aclientA, winFSA, alib_w in HC. unfold V_A, SA_V_OFF in *.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      + repeat split; try exact I; lia.
      + destruct (BLB b ltac:(apply in_or_app; left; exact Hb)) as (BKb & DF & DA).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BKb.
        clear FKF BK TS.
        repeat split; try exact I.
        1: lia. 1: lia. all: lia.
      + pose proof (FKA _ Hb) as FKb. assert (INb : In b LB) by (subst LB; apply in_or_app; right; exact Hb).
        pose proof (DJB _ INb) as DB.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKb.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048 in NW.
        clear FKF BK TS.
        repeat split; try exact I.
        1: lia. 1: lia. 1: lia. all: lia.
      + destruct Hi as (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, A_DSLC_LO, A_DSLC_HI in *.
        repeat split; try exact I; lia.
      + assert (A47 : 0 <= a' < 2^47 /\ (ac_sp F <= a' \/ a' + 131072 <= ac_sp F)).
        { destruct Ha' as [X|(b & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as FK.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FK. lia. }
        pose proof (SHB8 a' ltac:(lia)) as SB.
        assert (SM : shadow_of (ac_sp F) <= shadow_of a' \/ shadow_of a' + 1 <= shadow_of (ac_sp F - 4096))
          by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
        repeat split; try exact I.
        all: lia.
    -  
      split.
      + intros x Hx. destruct ACI_DSLC as (iv & IN & I1 & I2).
        apply (KI iv x IN); [unfold A_DSLC_LO, A_DSLC_HI in *; lia| lia].
      + split; [| exact (imgsh_keepSA_of_wmonoSA m1 m' WM)].
        intros a Ha Hin. destruct ACI_DSLC as (iv & IN & I1 & I2). cbn [In] in Hin.
        destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; apply (KI iv _ IN); unfold A_DSLC_LO, A_DSLC_HI in *; lia.
  Qed.

   
  Lemma fresh_blockSA : forall L RNG st LB m (p : aptrA) A t,
    AHEAPa L RNG st (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A t :: LB) m ->
    16 <= t <= 16 + 65536 ->
    shz psegsAS m A t /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m A t
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG A t
    /\ u8ro psegsAS m (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 2) /\ rng RNG (Z.shiftr A 3 + SHB) 2
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock_range A t.
  Proof.
    intros L RNG st LB m p A t HA T16.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA (or_introl eq_refl))
      as (_ & BR & _ & RAS & ABS & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
    pose proof BR as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs with psegsAS in WRW.
    assert (A8 : A mod 8 = 0) by (Z.div_mod_to_equations; lia).
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShzHeapA.shz_of_ablock_any psegsAS m A t A t ABS ltac:(lia) ltac:(lia) A8
                     ltac:(lia) ltac:(lia) ltac:(lia))|].
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|].
      split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|]. unfold shw. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS.
      replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)
        by (unfold shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB; lia).
      replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI - RLO)); [exact WRW|].
      unfold nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.win_shad_rng_blk AI _ _ _ _ _ p A t A t HA (or_introl eq_refl)
                     ltac:(lia) ltac:(lia) ltac:(lia))|].
    split.
    { unfold u8ro, bytes_at.
      split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
      split; [cbn [length repeat]; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
      intros i Hi. cbn [length repeat] in Hi. rewrite nth_error_repeat by lia.
      pose proof (ABS (Z.of_nat i) ltac:(lia) ltac:(lia)) as E.
      replace (8 * Z.of_nat i + 8 <=? t) with true in E by (symmetry; apply Z.leb_le; lia).
      unfold Mem.mrd.
      replace (Mem.wa (Z.shiftr A 3 + SHB + Z.of_nat i)) with (Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A + Z.of_nat i))
        by (f_equal; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB; lia).
      rewrite E. reflexivity. }
    split; [| exact BR].
    eapply ExecF.rng_sub; [exact RAS| |];
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB;
      rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
  Qed.

  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Hypothesis LR_HP_NONE : hp None 0.

  

  Lemma vm_rel_freshSA : forall {St : Type} (tgt : DslRunD.DslTargetD St aptrA DslZlibS.zt DslZlibS.zobj) F K k CL out sch ab ac bl t,
    DslRunD.dtD_limits tgt = Lz ->
    pk_pay k = ac_pay F -> pk_pay_len k = zlength (k_prog K) -> pk_cfg k = ac_cfg F -> CL = zlength (k_cfg K) ->
    cfg_repeats (pk_c0 k) = k_repeats K -> cfg_terse (pk_c0 k) = zb (k_terse K) -> cfg_step_max (pk_c0 k) = k_step_max K ->
    pk_seed k = seed_ofSA (nth 1 (k_cfg K) 0) -> 0 <= nth 1 (k_cfg K) 0 < 256 ->
    vm_rel hp (ac_pay F) (ac_cfg F)
      (DslRunD.fresh_dstate tgt (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K) out sch ab ac bl t)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.fresh_vmcSA k CL ab).
  Proof.
    intros St tgt F K k CL out sch ab ac bl t HL E1 E2 E3 E4 E5 E6 E7 E8 HC.
    unfold vm_rel, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.fresh_vmcSA, DslRunD.fresh_dstate. rewrite HL. cbn.
    rewrite E1, E2, E3, E4, E5, E6, E7, E8.
    repeat split; try reflexivity; try exact LR_HP_NONE; try lia.
    all: apply seed_ofSA_eq; exact HC.
  Qed.

  

  Definition RentSA (F : actxA) (SPE : Z) (k : saconst) (s : pslotsSA) (sv : svregsSA) (m0 : word -> option byte)
      (RNG0 : footprint) (ra t L : Z) (LA : list (aptrA * Z * Z)) (w1 w2 w3 w4 armed : Z) (d : DS) (st : PStateA)
      (RNG : footprint) (ms : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG0 RNG /\ fpA F RNG /\ d_live d = L
    /\ exists (c : vmc) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
              (m : word -> option byte),
      ms = MS (rmregsSA F SPE ra t y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 (wz t) y20 (wz (pk_cfg_len k)) y28 y29 y30 y31) FR
              (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_SYM) fc None m (seg_rom psegsAS)
      /\ frm0 fc
      /\ RstabSA F SPE RNG d st m k s sv LA (mv_arena c) armed
      /\ (forall b, In b LA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                               /\ 16 <= ab3_size b)
      /\ VAT psegsAS m (V_A F) c /\ vmc_wf c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz w1)] /\ rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz w2)]
      /\ rw_cells psegsAS m AddrAS.d_sc_dict [C8 (wz w3)] /\ rw_cells psegsAS m AddrAS.d_sc_win [C8 (wz w4)]
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m
      /\ presFA AI F (winFSA F SPE) m0 m /\ astr_keepSA m0 m.

   
  Lemma r_step1SA : forall F K SPE k s sv m0 RNG0 armed (d : DS) st RNG ms
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    spctx_okSA F K SPE -> unw_okSA F SPE sv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    RentSA F SPE k s sv m0 RNG0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM1 SA_ZSZ_A 0 [] 0 0 0 0 armed d st RNG ms ->
    (forall (p : aptrA) A st' RNG' ms',
       RentSA F SPE k s sv m0 RNG0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM2 SA_ZSZ_B SA_ZSZ_A
              [(p, A, SA_ZSZ_A)] (A + 16) 0 0 0 armed (zgrantSA d p SA_ZSZ_A) st' RNG' ms' ->
       Q1 (true, zgrantSA d p SA_ZSZ_A) st' RNG' ms') ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) Lz (Z.to_N 8192) d) st Q1 ms.
  Proof.
    intros F K SPE k s sv m0 RNG0 armed d st RNG ms Q1 SP UW RSV RE KQ.
    destruct RE as (LE0 & FP & DL & c & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y28 & y29 & y30 & y31
                    & FR & fc & m & -> & FRM & RS & BLA & V & WFC & REL & WF & SC1 & SC2 & SC3 & SC4 & HP & PR & AK).
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & _ & _ & _ & _ & _ & _ & _ & _ & _ & SP0 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSA F K SPE SP) as TRS. unfold TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in TRS.
    assert (S512 : 512 <= SPE) by lia.
    pose proof (sa_tr_s1_cases SPE S512 SPE16) as (TS & _). rewrite <- ES1 in TS.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      unfold SA_START_OFF. Z.div_mod_to_equations. lia. }
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
    change (rmregsSA F SPE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM1 SA_ZSZ_A)
      with (rmregsSA F SPE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM1 (16 + 8192)).
    eapply (r_mallocSA F K SPE RNG d st m m0 k s sv c [] (mv_arena c) armed 0 0 0 0 8192
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM1
              y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 (wz SA_ZSZ_A) y20 (wz (pk_cfg_len k)) y28 y29 y30 y31 FR fc Q1 SP FP UW RSV);
      [unfold SA_TR_MALLOC_RAS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM1; left; reflexivity| lia| lia| lia
      | exact RS| exact BLA| exact V| exact SC1| exact SC2| exact SC3| exact SC4| exact HP| exact PR|].
    intros p A junk st1 RNG1 m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 LE1 SOE RS1 V1 S1 S2 S3 S4 HP1 BLK BR RA RAS PR1 MI1 AK1.
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameEntSA.fpA_mono F RNG RNG1 LE1 FP) as FP1.
    pose proof FP1 as (FS1 & FSS1 & FI1 & FIS1 & FAK1 & FV1 & FVS1 & FFR1 & FFRS1).
    pose proof RS1 as (CH1 & PZ1 & AR1 & ARMC1 & FAR1 & IH1 & SZV1 & BASE1 & VHU1 & SPR1).
    pose proof BASE1 as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN & SYS
                         & SBUF).
    pose proof SPR1 as ((X0 & sh0 & sn0 & st0 & pad0 & SL0) & _).
    destruct (slot_cells_splitSA m1 (ac_sp F) _ _ _ _ _ _ _ _ _ _ _ SL0) as (SLP & SLR & SLS).
    destruct (fresh_blockSA _ _ _ _ _ p A (16 + 8192) HP1 ltac:(lia)) as (SZA & AWA & WSA & SAZ & RSA & BR').
    pose proof BR' as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    assert (DJF : A + 8208 <= ac_fr F \/ ac_fr F + 2048 <= A).
    { assert (IN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC))
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (16 + 8192)
                        :: (map to_ablock (ac_lb F ++ []) ++ ac_fk F)))
        by (right; apply in_or_app; right; exact FK5).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP1
                    (or_introl eq_refl) IN ltac:(discriminate)) as D. cbn in D.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048 in D. lia. }
    assert (SAS : Z.shiftr A 3 + SHB + 2 <= shadow_of (ac_sp F - 4096)).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SAL : SHB <= Z.shiftr A 3 + SHB) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SZS : stk_shz0 psegsAS m1 (ac_sp F) 4096).
    { unfold stk_shz0, ARM_STACK_A in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia. }
    assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m1 (ac_sp F - 4096) 4096)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.stk_mapped; [exact STK| lia| lia| lia]).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_tr_R1 RNG1 _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
             (ps_af s) (ps_rep s) (pk_cfg_len k) A (Z.shiftr A 3 + SHB) k X0 sh0 sn0 st0 pad0 c (wz 0) junk m1 FR fc
             t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 y20 t3 t4 t5 t6).
    all: try sassum_ce.
    all: try first [ reflexivity | (rewrite ELIVE; exact DL) ].
    all: try (eapply ExecF.rng_sub'; [exact FS1| lia]).
    all: try first [ exact BLK | exact RA | exact FV1 | exact FI1 | exact SLP | exact SLR | exact SLS | exact V1 | exact WFC
                   | exact SZA | exact AWA | exact WSA | exact SAZ | exact RSA | exact S1 | exact RTC | exact MI1 | exact SZS
                   | exact MAPS | exact SAL | exact SAS ].
    all: try (lazymatch goal with |- forall _, _ => fail | |- _ => idtac end;
              first [ (unfold amem_rng, SHB, HIGHMEM_LO in *; unfold V_A, SA_V_OFF in *; lia)
                    | (unfold V_A, SA_V_OFF, HIGHMEM_LO in *; lia) ]).
     
    intros m' z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 HD PL V' SCn SLP' SLR' SLS' MU WM MI' SZW MAP'.
    apply ExecF.evtF_done.
    destruct (r_closeSA F K SPE RNG1 d st1 m1 m' m0 k s sv c [] armed p A (16 + 8192) AddrAS.d_sc_in SP ltac:(lia) ltac:(lia)
                ltac:(lia) RS1 BLA HP1 BR' PR1 HD PL MU WM MI' SZW MAP') as (RS2 & BLA2 & HP2 & PR2 & AK2).
    pose proof (zgrantSA_fields d p SA_ZSZ_A) as (_ & _ & _ & _ & _ & _ & ELV).
    assert (SB : SHB <= shadow_of (ac_sp F - 4096)) by (rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    assert (KSC : forall A0 w, rw_cells psegsAS m1 A0 [C8 w] -> AddrAS.d_sc_in + 8 <= A0 -> A0 + 8 <= AddrAS.d_sc_win + 8 ->
                    rw_cells psegsAS m' A0 [C8 w]).
    { intros A0 w H L1 L2. eapply ASpKitSA.rw_cells_eqon; [exact H|]. intros x Hx. cbn in Hx.
      apply (eqon_munchSA _ m1 m' x MU WM); [lia|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA outside]; unfold V_A, SA_V_OFF, SHB in *;
        repeat split; try exact I; lia. }
    apply (KQ p A). split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_trans; eassumption|].
    split; [exact FP1|]. split; [rewrite ELV, DL; reflexivity|].
    exists (set_arena c A 8208), z5, z6, z7, z11, z12, z13, z14, z15, z16, z17, (wz (A + 16)), z28, z29, z30, z31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact RS2|]. split; [exact BLA2|]. split; [exact V'|].
    split; [apply set_arena_wfSA; [exact WFC| unfold zu64; lia| unfold zu64; lia]|].
    split.
    { pose proof (zgrowSA_rel hp _ _ d c p A SA_ZSZ_A REL) as R2. unfold zgrowSA_c in R2. rewrite ELIVE, DL in R2. exact R2. }
    split; [apply zgrowSA_wf; [exact WF| unfold SA_ZSZ_A; lia| unfold SA_ZSZ_A; lia]|].
    split; [exact SCn|]. split; [apply KSC; [exact S2| lia| lia]|].
    split; [apply KSC; [exact S3| lia| lia]|]. split; [apply KSC; [exact S4| lia| lia]|].
    split; [exact HP2| split; [exact PR2| exact (astr_keep_transSA _ _ _ AK (astr_keep_transSA _ _ _ AK1 AK2))]].
  Qed.

   
  Lemma r_step2SA : forall F K SPE k s sv m0 RNG0 armed (d : DS) st RNG ms (p1 : aptrA) A1
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    spctx_okSA F K SPE -> unw_okSA F SPE sv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    RentSA F SPE k s sv m0 RNG0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM2 SA_ZSZ_B SA_ZSZ_A [(p1, A1, SA_ZSZ_A)] (A1 + 16) 0 0 0 armed d st RNG ms ->
    (forall (p : aptrA) A st' RNG' ms',
       RentSA F SPE k s sv m0 RNG0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM3 SA_ZSZ_C (SA_ZSZ_A + SA_ZSZ_B)
              [(p, A, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] (A1 + 16) (A + 16) 0 0 armed (zgrantSA d p SA_ZSZ_B) st' RNG' ms' ->
       Q1 (true, zgrantSA d p SA_ZSZ_B) st' RNG' ms') ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) Lz (Z.to_N 16384) d) st Q1 ms.
  Proof.
    intros F K SPE k s sv m0 RNG0 armed d st RNG ms p1 A1 Q1 SP UW RSV RE KQ.
    destruct RE as (LE0 & FP & DL & c & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y28 & y29 & y30 & y31
                    & FR & fc & m & -> & FRM & RS & BLA & V & WFC & REL & WF & SC1 & SC2 & SC3 & SC4 & HP & PR & AK).
    unfold SA_ZSZ_A in DL.
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & _ & _ & _ & _ & _ & _ & _ & _ & _ & SP0 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSA F K SPE SP) as TRS. unfold TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in TRS.
    assert (S512 : 512 <= SPE) by lia.
    pose proof (sa_tr_s1_cases SPE S512 SPE16) as (TS & _). rewrite <- ES1 in TS.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      unfold SA_START_OFF. Z.div_mod_to_equations. lia. }
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
    change (rmregsSA F SPE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM2 SA_ZSZ_B)
      with (rmregsSA F SPE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM2 (16 + 16384)).
    eapply (r_mallocSA F K SPE RNG d st m m0 k s sv c [(p1, A1, SA_ZSZ_A)] (mv_arena c) armed (A1 + 16) 0 0 0 16384
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM2
              y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 (wz SA_ZSZ_B) y20 (wz (pk_cfg_len k)) y28 y29 y30 y31 FR fc Q1 SP FP UW RSV);
      [unfold SA_TR_MALLOC_RAS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM2; right; left; reflexivity| lia| lia| lia
      | exact RS| exact BLA| exact V| exact SC1| exact SC2| exact SC3| exact SC4| exact HP| exact PR|].
    intros p A junk st1 RNG1 m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 LE1 SOE RS1 V1 S1 S2 S3 S4 HP1 BLK BR RA RAS PR1 MI1 AK1.
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameEntSA.fpA_mono F RNG RNG1 LE1 FP) as FP1.
    pose proof FP1 as (FS1 & FSS1 & FI1 & FIS1 & FAK1 & FV1 & FVS1 & FFR1 & FFRS1).
    pose proof RS1 as (CH1 & PZ1 & AR1 & ARMC1 & FAR1 & IH1 & SZV1 & BASE1 & VHU1 & SPR1).
    pose proof BASE1 as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN & SYS
                         & SBUF).
    pose proof SPR1 as ((X0 & sh0 & sn0 & st0 & pad0 & SL0) & _).
    destruct (slot_cells_splitSA m1 (ac_sp F) _ _ _ _ _ _ _ _ _ _ _ SL0) as (SLP & SLR & SLS).
    destruct (fresh_blockSA _ _ _ _ _ p A (16 + 16384) HP1 ltac:(lia)) as (SZA & AWA & WSA & SAZ & RSA & BR').
    pose proof BR' as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    assert (DJF : A + 16400 <= ac_fr F \/ ac_fr F + 2048 <= A).
    { assert (IN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC))
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (16 + 16384)
                        :: (map to_ablock (ac_lb F ++ [(p1, A1, SA_ZSZ_A)]) ++ ac_fk F)))
        by (right; apply in_or_app; right; exact FK5).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP1
                    (or_introl eq_refl) IN ltac:(discriminate)) as D. cbn in D.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048 in D. lia. }
    assert (SAS : Z.shiftr A 3 + SHB + 2 <= shadow_of (ac_sp F - 4096)).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SAL : SHB <= Z.shiftr A 3 + SHB) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SZS : stk_shz0 psegsAS m1 (ac_sp F) 4096).
    { unfold stk_shz0, ARM_STACK_A in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia. }
    assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m1 (ac_sp F - 4096) 4096)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.stk_mapped; [exact STK| lia| lia| lia]).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_tr_R2 RNG1 _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
             (ps_af s) (ps_rep s) (pk_cfg_len k) A (Z.shiftr A 3 + SHB) k X0 sh0 sn0 st0 pad0 c (wz 0) junk m1 FR fc
             t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 y20 t3 t4 t5 t6).
    all: try sassum_ce.
    all: try first [ reflexivity | (rewrite ELIVE; exact DL) ].
    all: try (eapply ExecF.rng_sub'; [exact FS1| lia]).
    all: try first [ exact BLK | exact RA | exact FV1 | exact FI1 | exact SLP | exact SLR | exact SLS | exact V1 | exact WFC
                   | exact SZA | exact AWA | exact WSA | exact SAZ | exact RSA | exact S1 | exact RTC | exact MI1 | exact SZS
                   | exact MAPS | exact SAL | exact SAS ].
    all: try (lazymatch goal with |- forall _, _ => fail | |- _ => idtac end;
              first [ (unfold amem_rng, SHB, HIGHMEM_LO in *; unfold V_A, SA_V_OFF in *; lia)
                    | (unfold V_A, SA_V_OFF, HIGHMEM_LO in *; lia) ]).
     
    intros m' z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 HD PL V' SCn SLP' SLR' SLS' MU WM MI' SZW MAP'.
    apply ExecF.evtF_done.
    destruct (r_closeSA F K SPE RNG1 d st1 m1 m' m0 k s sv c [(p1, A1, SA_ZSZ_A)] armed p A (16 + 16384) AddrAS.d_sc_out SP ltac:(lia) ltac:(lia)
                ltac:(lia) RS1 BLA HP1 BR' PR1 HD PL MU WM MI' SZW MAP') as (RS2 & BLA2 & HP2 & PR2 & AK2).
    pose proof (zgrantSA_fields d p SA_ZSZ_B) as (_ & _ & _ & _ & _ & _ & ELV).
    assert (SB : SHB <= shadow_of (ac_sp F - 4096)) by (rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    assert (KSC : forall A0 w, rw_cells psegsAS m1 A0 [C8 w] -> AddrAS.d_sc_in <= A0 -> A0 + 8 <= AddrAS.d_sc_win + 8 ->
                    (A0 + 8 <= AddrAS.d_sc_out \/ AddrAS.d_sc_out + 8 <= A0) -> rw_cells psegsAS m' A0 [C8 w]).
    { intros A0 w H L1 L2 L3. eapply ASpKitSA.rw_cells_eqon; [exact H|]. intros x Hx. cbn in Hx.
      apply (eqon_munchSA _ m1 m' x MU WM); [lia|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA outside]; unfold V_A, SA_V_OFF, SHB in *;
        repeat split; try exact I; lia. }
    apply (KQ p A). split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_trans; eassumption|].
    split; [exact FP1|]. split; [rewrite ELV, DL; reflexivity|].
    exists (set_arena c A 24608), z5, z6, z7, z11, z12, z13, z14, z15, z16, z17, (wz (A + 16)), z28, z29, z30, z31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact RS2|]. split; [exact BLA2|]. split; [exact V'|].
    split; [apply set_arena_wfSA; [exact WFC| unfold zu64; lia| unfold zu64; lia]|].
    split.
    { pose proof (zgrowSA_rel hp _ _ d c p A SA_ZSZ_B REL) as R2. unfold zgrowSA_c in R2. rewrite ELIVE, DL in R2. exact R2. }
    split; [apply zgrowSA_wf; [exact WF| unfold SA_ZSZ_B; lia| unfold SA_ZSZ_B; lia]|].
    split; [apply KSC; [exact S1| lia| lia| lia]|]. split; [exact SCn|].
    split; [apply KSC; [exact S3| lia| lia| lia]|]. split; [apply KSC; [exact S4| lia| lia| lia]|].
    split; [exact HP2| split; [exact PR2| exact (astr_keep_transSA _ _ _ AK (astr_keep_transSA _ _ _ AK1 AK2))]].
  Qed.

   
  Lemma r_step3SA : forall F K SPE k s sv m0 RNG0 armed (d : DS) st RNG ms (p1 p2 : aptrA) A1 A2
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    spctx_okSA F K SPE -> unw_okSA F SPE sv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    RentSA F SPE k s sv m0 RNG0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM3 SA_ZSZ_C (SA_ZSZ_A + SA_ZSZ_B) [(p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] (A1 + 16) (A2 + 16) 0 0 armed d st RNG ms ->
    (forall (p : aptrA) A st' RNG' ms',
       RentSA F SPE k s sv m0 RNG0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM4 SA_ZSZ_C (SA_ZSZ_A + SA_ZSZ_B + SA_ZSZ_C)
              [(p, A, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] (A1 + 16) (A2 + 16) (A + 16) 0 armed
              (zgrantSA d p SA_ZSZ_C) st' RNG' ms' ->
       Q1 (true, zgrantSA d p SA_ZSZ_C) st' RNG' ms') ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) Lz (Z.to_N 32768) d) st Q1 ms.
  Proof.
    intros F K SPE k s sv m0 RNG0 armed d st RNG ms p1 p2 A1 A2 Q1 SP UW RSV RE KQ.
    destruct RE as (LE0 & FP & DL & c & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y28 & y29 & y30 & y31
                    & FR & fc & m & -> & FRM & RS & BLA & V & WFC & REL & WF & SC1 & SC2 & SC3 & SC4 & HP & PR & AK).
    unfold SA_ZSZ_A, SA_ZSZ_B in DL.
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & _ & _ & _ & _ & _ & _ & _ & _ & _ & SP0 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSA F K SPE SP) as TRS. unfold TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in TRS.
    assert (S512 : 512 <= SPE) by lia.
    pose proof (sa_tr_s1_cases SPE S512 SPE16) as (TS & _). rewrite <- ES1 in TS.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      unfold SA_START_OFF. Z.div_mod_to_equations. lia. }
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
    change (rmregsSA F SPE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM3 SA_ZSZ_C)
      with (rmregsSA F SPE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM3 (16 + 32768)).
    eapply (r_mallocSA F K SPE RNG d st m m0 k s sv c [(p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] (mv_arena c) armed (A1 + 16) (A2 + 16) 0 0 32768
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM3
              y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 (wz SA_ZSZ_C) y20 (wz (pk_cfg_len k)) y28 y29 y30 y31 FR fc Q1 SP FP UW RSV);
      [unfold SA_TR_MALLOC_RAS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM3; right; right; left; reflexivity| lia| lia| lia
      | exact RS| exact BLA| exact V| exact SC1| exact SC2| exact SC3| exact SC4| exact HP| exact PR|].
    intros p A junk st1 RNG1 m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 LE1 SOE RS1 V1 S1 S2 S3 S4 HP1 BLK BR RA RAS PR1 MI1 AK1.
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameEntSA.fpA_mono F RNG RNG1 LE1 FP) as FP1.
    pose proof FP1 as (FS1 & FSS1 & FI1 & FIS1 & FAK1 & FV1 & FVS1 & FFR1 & FFRS1).
    pose proof RS1 as (CH1 & PZ1 & AR1 & ARMC1 & FAR1 & IH1 & SZV1 & BASE1 & VHU1 & SPR1).
    pose proof BASE1 as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN & SYS
                         & SBUF).
    pose proof SPR1 as ((X0 & sh0 & sn0 & st0 & pad0 & SL0) & _).
    destruct (slot_cells_splitSA m1 (ac_sp F) _ _ _ _ _ _ _ _ _ _ _ SL0) as (SLP & SLR & SLS).
    destruct (fresh_blockSA _ _ _ _ _ p A (16 + 32768) HP1 ltac:(lia)) as (SZA & AWA & WSA & SAZ & RSA & BR').
    pose proof BR' as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    assert (DJF : A + 32784 <= ac_fr F \/ ac_fr F + 2048 <= A).
    { assert (IN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC))
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (16 + 32768)
                        :: (map to_ablock (ac_lb F ++ [(p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)]) ++ ac_fk F)))
        by (right; apply in_or_app; right; exact FK5).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP1
                    (or_introl eq_refl) IN ltac:(discriminate)) as D. cbn in D.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048 in D. lia. }
    assert (SAS : Z.shiftr A 3 + SHB + 2 <= shadow_of (ac_sp F - 4096)).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SAL : SHB <= Z.shiftr A 3 + SHB) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SZS : stk_shz0 psegsAS m1 (ac_sp F) 4096).
    { unfold stk_shz0, ARM_STACK_A in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia. }
    assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m1 (ac_sp F - 4096) 4096)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.stk_mapped; [exact STK| lia| lia| lia]).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_tr_R3 RNG1 _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
             (ps_af s) (ps_rep s) (pk_cfg_len k) A (Z.shiftr A 3 + SHB) k X0 sh0 sn0 st0 pad0 c (wz 0) junk m1 FR fc
             t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 y20 t3 t4 t5 t6).
    all: try sassum_ce.
    all: try first [ reflexivity | (rewrite ELIVE; exact DL) ].
    all: try (eapply ExecF.rng_sub'; [exact FS1| lia]).
    all: try first [ exact BLK | exact RA | exact FV1 | exact FI1 | exact SLP | exact SLR | exact SLS | exact V1 | exact WFC
                   | exact SZA | exact AWA | exact WSA | exact SAZ | exact RSA | exact S1 | exact RTC | exact MI1 | exact SZS
                   | exact MAPS | exact SAL | exact SAS ].
    all: try (lazymatch goal with |- forall _, _ => fail | |- _ => idtac end;
              first [ (unfold amem_rng, SHB, HIGHMEM_LO in *; unfold V_A, SA_V_OFF in *; lia)
                    | (unfold V_A, SA_V_OFF, HIGHMEM_LO in *; lia) ]).
     
    intros m' z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 HD PL V' SCn SLP' SLR' SLS' MU WM MI' SZW MAP'.
    apply ExecF.evtF_done.
    destruct (r_closeSA F K SPE RNG1 d st1 m1 m' m0 k s sv c [(p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] armed p A (16 + 32768) AddrAS.d_sc_dict SP ltac:(lia) ltac:(lia)
                ltac:(lia) RS1 BLA HP1 BR' PR1 HD PL MU WM MI' SZW MAP') as (RS2 & BLA2 & HP2 & PR2 & AK2).
    pose proof (zgrantSA_fields d p SA_ZSZ_C) as (_ & _ & _ & _ & _ & _ & ELV).
    assert (SB : SHB <= shadow_of (ac_sp F - 4096)) by (rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    assert (KSC : forall A0 w, rw_cells psegsAS m1 A0 [C8 w] -> AddrAS.d_sc_in <= A0 -> A0 + 8 <= AddrAS.d_sc_win + 8 ->
                    (A0 + 8 <= AddrAS.d_sc_dict \/ AddrAS.d_sc_dict + 8 <= A0) -> rw_cells psegsAS m' A0 [C8 w]).
    { intros A0 w H L1 L2 L3. eapply ASpKitSA.rw_cells_eqon; [exact H|]. intros x Hx. cbn in Hx.
      apply (eqon_munchSA _ m1 m' x MU WM); [lia|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA outside]; unfold V_A, SA_V_OFF, SHB in *;
        repeat split; try exact I; lia. }
    apply (KQ p A). split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_trans; eassumption|].
    split; [exact FP1|]. split; [rewrite ELV, DL; reflexivity|].
    exists (set_arena c A 57392), z5, z6, z7, z11, z12, z13, z14, z15, z16, z17, (wz (A + 16)), z28, z29, z30, z31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact RS2|]. split; [exact BLA2|]. split; [exact V'|].
    split; [apply set_arena_wfSA; [exact WFC| unfold zu64; lia| unfold zu64; lia]|].
    split.
    { pose proof (zgrowSA_rel hp _ _ d c p A SA_ZSZ_C REL) as R2. unfold zgrowSA_c in R2. rewrite ELIVE, DL in R2. exact R2. }
    split; [apply zgrowSA_wf; [exact WF| unfold SA_ZSZ_C; lia| unfold SA_ZSZ_C; lia]|].
    split; [apply KSC; [exact S1| lia| lia| lia]|]. split; [apply KSC; [exact S2| lia| lia| lia]|].
    split; [exact SCn|]. split; [apply KSC; [exact S4| lia| lia| lia]|].
    split; [exact HP2| split; [exact PR2| exact (astr_keep_transSA _ _ _ AK (astr_keep_transSA _ _ _ AK1 AK2))]].
  Qed.

   
  Lemma r_step4SA : forall F K SPE k s sv m0 RNG0 armed (d : DS) st RNG ms (p1 p2 p3 : aptrA) A1 A2 A3
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    spctx_okSA F K SPE -> unw_okSA F SPE sv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    RentSA F SPE k s sv m0 RNG0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM4 SA_ZSZ_C (SA_ZSZ_A + SA_ZSZ_B + SA_ZSZ_C)
      [(p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] (A1 + 16) (A2 + 16) (A3 + 16) 0 armed d st RNG ms ->
    (forall (p : aptrA) A st' RNG' (c' : vmc) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m' : word -> option byte),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG0 RNG' -> fpA F RNG' -> frm0 fc ->
       RstabSA F SPE RNG' (zgrantSA d p SA_ZSZ_C) st' m' k s sv [(p, A, SA_ZSZ_C); (p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] A armed ->
       (forall b, In b [(p, A, SA_ZSZ_C); (p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] ->
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b) /\ 16 <= ab3_size b) ->
       VAT psegsAS m' (V_A F) c' -> mv_arena c' = A -> vmc_wf c' ->
       vm_rel hp (ac_pay F) (ac_cfg F) (zgrantSA d p SA_ZSZ_C) c' -> vm_wf (zgrantSA d p SA_ZSZ_C) ->
       rw_cells psegsAS m' AddrAS.d_sc_in [C8 (wz (A1 + 16))] -> rw_cells psegsAS m' AddrAS.d_sc_out [C8 (wz (A2 + 16))] ->
       rw_cells psegsAS m' AddrAS.d_sc_dict [C8 (wz (A3 + 16))] -> rw_cells psegsAS m' AddrAS.d_sc_win [C8 (wz (A + 16))] ->
       AHEAPa (ac_L F) RNG' (psa_m st') (map to_ablock (ac_lb F ++ [(p, A, SA_ZSZ_C); (p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)]) ++ ac_fk F) m' ->
       presFA AI F (winFSA F SPE) m0 m' -> astr_keepSA m0 m' ->
       Q1 (true, zgrantSA d p SA_ZSZ_C) st' RNG'
         (MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_J.lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
                (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RTEST) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz SA_ZSZ_C) (wz (A + 16))
                (wz (pk_cfg_len k)) y28 y29 y30 y31)
             FR (wz AddrAS.f_tramp_sysm_reset) fc None m' (seg_rom psegsAS))) ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) Lz (Z.to_N 32768) d) st Q1 ms.
  Proof.
    intros F K SPE k s sv m0 RNG0 armed d st RNG ms p1 p2 p3 A1 A2 A3 Q1 SP UW RSV RE KQ.
    destruct RE as (LE0 & FP & DL & c & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y28 & y29 & y30 & y31
                    & FR & fc & m & -> & FRM & RS & BLA & V & WFC & REL & WF & SC1 & SC2 & SC3 & SC4 & HP & PR & AK).
    unfold SA_ZSZ_A, SA_ZSZ_B, SA_ZSZ_C in DL.
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & _ & _ & _ & _ & _ & _ & _ & _ & _ & SP0 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSA F K SPE SP) as TRS. unfold TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in TRS.
    assert (S512 : 512 <= SPE) by lia.
    pose proof (sa_tr_s1_cases SPE S512 SPE16) as (TS & _). rewrite <- ES1 in TS.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      unfold SA_START_OFF. Z.div_mod_to_equations. lia. }
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
    change (rmregsSA F SPE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM4 SA_ZSZ_C)
      with (rmregsSA F SPE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM4 (16 + 32768)).
    eapply (r_mallocSA F K SPE RNG d st m m0 k s sv c [(p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] (mv_arena c) armed (A1 + 16) (A2 + 16) (A3 + 16) 0 32768
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM4
              y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 (wz SA_ZSZ_C) y20 (wz (pk_cfg_len k)) y28 y29 y30 y31 FR fc Q1 SP FP UW RSV);
      [unfold SA_TR_MALLOC_RAS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM4; right; right; right; left; reflexivity| lia| lia| lia
      | exact RS| exact BLA| exact V| exact SC1| exact SC2| exact SC3| exact SC4| exact HP| exact PR|].
    intros p A junk st1 RNG1 m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 LE1 SOE RS1 V1 S1 S2 S3 S4 HP1 BLK BR RA RAS PR1 MI1 AK1.
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameEntSA.fpA_mono F RNG RNG1 LE1 FP) as FP1.
    pose proof FP1 as (FS1 & FSS1 & FI1 & FIS1 & FAK1 & FV1 & FVS1 & FFR1 & FFRS1).
    pose proof RS1 as (CH1 & PZ1 & AR1 & ARMC1 & FAR1 & IH1 & SZV1 & BASE1 & VHU1 & SPR1).
    pose proof BASE1 as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN & SYS
                         & SBUF).
    pose proof SPR1 as ((X0 & sh0 & sn0 & st0 & pad0 & SL0) & _).
    destruct (slot_cells_splitSA m1 (ac_sp F) _ _ _ _ _ _ _ _ _ _ _ SL0) as (SLP & SLR & SLS).
    destruct (fresh_blockSA _ _ _ _ _ p A (16 + 32768) HP1 ltac:(lia)) as (SZA & AWA & WSA & SAZ & RSA & BR').
    pose proof BR' as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    assert (DJF : A + 32784 <= ac_fr F \/ ac_fr F + 2048 <= A).
    { assert (IN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC))
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (16 + 32768)
                        :: (map to_ablock (ac_lb F ++ [(p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)]) ++ ac_fk F)))
        by (right; apply in_or_app; right; exact FK5).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP1
                    (or_introl eq_refl) IN ltac:(discriminate)) as D. cbn in D.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048 in D. lia. }
    assert (SAS : Z.shiftr A 3 + SHB + 2 <= shadow_of (ac_sp F - 4096)).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SAL : SHB <= Z.shiftr A 3 + SHB) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SZS : stk_shz0 psegsAS m1 (ac_sp F) 4096).
    { unfold stk_shz0, ARM_STACK_A in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia. }
    assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m1 (ac_sp F - 4096) 4096)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.stk_mapped; [exact STK| lia| lia| lia]).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_tr_R4 RNG1 _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
             (ps_af s) (ps_rep s) (pk_cfg_len k) A (Z.shiftr A 3 + SHB) k X0 sh0 sn0 st0 pad0 c (wz 0) junk m1 FR fc
             t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 y20 t3 t4 t5 t6).
    all: try sassum_ce.
    all: try first [ reflexivity | (rewrite ELIVE; exact DL) ].
    all: try (eapply ExecF.rng_sub'; [exact FS1| lia]).
    all: try first [ exact BLK | exact RA | exact FV1 | exact FI1 | exact SLP | exact SLR | exact SLS | exact V1 | exact WFC
                   | exact SZA | exact AWA | exact WSA | exact SAZ | exact RSA | exact S1 | exact RTC | exact MI1 | exact SZS
                   | exact MAPS | exact SAL | exact SAS ].
    all: try (lazymatch goal with |- forall _, _ => fail | |- _ => idtac end;
              first [ (unfold amem_rng, SHB, HIGHMEM_LO in *; unfold V_A, SA_V_OFF in *; lia)
                    | (unfold V_A, SA_V_OFF, HIGHMEM_LO in *; lia) ]).
     
    intros m' z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 HD PL V' SCn SLP' SLR' SLS' MU WM MI' SZW MAP'.
    apply ExecF.evtF_done.
    destruct (r_closeSA F K SPE RNG1 d st1 m1 m' m0 k s sv c [(p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] armed p A (16 + 32768) AddrAS.d_sc_win SP ltac:(lia) ltac:(lia)
                ltac:(lia) RS1 BLA HP1 BR' PR1 HD PL MU WM MI' SZW MAP') as (RS2 & BLA2 & HP2 & PR2 & AK2).
    assert (SB : SHB <= shadow_of (ac_sp F - 4096)) by (rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    assert (KSC : forall A0 w, rw_cells psegsAS m1 A0 [C8 w] -> AddrAS.d_sc_in <= A0 -> A0 + 8 <= AddrAS.d_sc_win + 8 ->
                    (A0 + 8 <= AddrAS.d_sc_win \/ AddrAS.d_sc_win + 8 <= A0) -> rw_cells psegsAS m' A0 [C8 w]).
    { intros A0 w H L1 L2 L3. eapply ASpKitSA.rw_cells_eqon; [exact H|]. intros x Hx. cbn in Hx.
      apply (eqon_munchSA _ m1 m' x MU WM); [lia|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rblk_wsSA outside]; unfold V_A, SA_V_OFF, SHB in *;
        repeat split; try exact I; lia. }
    apply (KQ p A st1 RNG1 (set_arena c A (SA_ZSZ_A + SA_ZSZ_B + SA_ZSZ_C + SA_ZSZ_C)) z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31
             FR fc m').
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_trans; eassumption.
    - exact FP1.
    - exact FRM.
    - exact RS2.
    - exact BLA2.
    - exact V'.
    - reflexivity.
    - apply set_arena_wfSA; [exact WFC| unfold zu64; lia| unfold zu64, SA_ZSZ_A, SA_ZSZ_B, SA_ZSZ_C; lia].
    - pose proof (zgrowSA_rel hp _ _ d c p A SA_ZSZ_C REL) as R2. unfold zgrowSA_c in R2. rewrite ELIVE, DL in R2. exact R2.
    - apply zgrowSA_wf; [exact WF| unfold SA_ZSZ_C; lia| unfold SA_ZSZ_C; lia].
    - apply KSC; [exact S1| lia| lia| lia].
    - apply KSC; [exact S2| lia| lia| lia].
    - apply KSC; [exact S3| lia| lia| lia].
    - exact SCn.
    - exact HP2.
    - exact PR2.
    - exact (astr_keep_transSA _ _ _ AK (astr_keep_transSA _ _ _ AK1 AK2)).
  Qed.
End MallocR.
