(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP SchedRepS GzCloseS GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).    

 
Definition gzarm_sp (F : actxS) : Z := ac_sp F - S_DS_FRAME.

 
Lemma gz_room_close : GzCloseS.GZCLOSE_STACK_S <= ARM_STACK_S.
Proof. unfold GzCloseS.GZCLOSE_STACK_S, ARM_STACK_S. lia. Qed.

Section GzArmCall.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  #[local] Abbreviation GZPRE := (GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP LibBlkMap.lbl_rel
                                   (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) rauxv_ok RATP prelro_cells0).

   
  Lemma gzarm_sp_room : forall F D, sactx_ok F -> 0 <= D <= ARM_STACK_S ->
    ac_lo F + D <= gzarm_sp F /\ gzarm_sp F mod 16 = 0.
  Proof.
    intros F D (A16 & ALO & AROOM & _) DR. unfold gzarm_sp, ARM_STACK_S, S_DS_FRAME in *. split; [lia|].
    rewrite Zminus_mod, A16. reflexivity.
  Qed.

  

  Definition minv_gz_call_pre_stmt : Prop :=
    forall (F : actxS) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) (sp D TICKS : Z) (ra : word)
           (fc : bv 32),
      sactx_ok F -> MemInvScNL hp F d s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
      LR_BLKS_lawS librep -> dinv d -> arm_room d ->
      0 <= D -> ac_lo F + D <= sp -> sp <= gzarm_sp F -> sp mod 16 = 0 -> 0 <= TICKS <= ARM_TICKS_MAX ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP) ->    
      GZPRE D TICKS m s d (ac_lb F ++ LA) LBL ra (Z_to_bv 64 sp) (Z_to_bv 64 RATP) fc (ac_lo F) (ac_ab F).

  Lemma minv_gz_call_pre : minv_gz_call_pre_stmt.
  Proof.
    unfold minv_gz_call_pre_stmt.
    intros F d s m c LA LBL sp D TICKS ra fc AOK MI LR LRB DI ROOM D0 DLO DHI SP16 TR RA FC LOC.
    destruct MI as (V & REL & WF & CH & SC & HP & BRK & AEF & SO & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX & GZB).
    destruct AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    destruct (LRB _ _ _ _ _ LR) as [_ LBR].
    pose proof (di_ids _ DI) as IDS.
    pose proof (vw_sched32 _ WF) as WS. pose proof (vw_alloc_n _ WF) as WA. pose proof (vw_cfg _ WF) as WC.
    destruct ROOM as (_ & RM2 & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold gzarm_sp, ARM_STACK_S, ARM_TICKS_MAX, S_DS_FRAME, S_TR_FRAME in *.
    destruct (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STL _].
    assert (RT : 0 <= RATP < 2^64) by (unfold RATP; lia).
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre,
      TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
    rewrite !(unsigned_lit sp) by lia. rewrite !(unsigned_lit RATP) by exact RT.
    replace (RATP + -164) with RERRNO by (unfold RATP, RERRNO; lia).
    split.
    -  
      split; [rewrite <- app_assoc; exact HP|].
      split; [exact LBR|].
      split; [exact (proj2 IDS)|].
      split; [exact AUX|].
      split; [lia|].
      split; [split; [exact SYSC| split; [exact STL| split; [lia| split; [exact MEMI| split; [left; lia| unfold RATP; lia]]]]]|].
      split; [split; [exact ERR| split; unfold RERRNO; lia]|].
      split; [unfold SchedRepS.sched_repS; exact AEF|].
      split; [exact ALO| exact BRK].
    -  
      split; [reflexivity|].
      split; [exact SP16|].
      split; [exact RA|].
      split; [exact FC|].
      split; [exact AB47|].
      split; [exact PRE|].
      split; [exact LOC|].
      split; [exact WS|].
      split; [lia|].
      split; [lia|].
      split; [exact WC|].
      exact IDS.
  Qed.

  

  Definition minv_gz_call_pre_room_stmt : Prop :=
    forall (F : actxS) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) (sp D TICKS : Z) (ra : word)
           (fc : bv 32),
      sactx_ok F -> MemInvScNL hp F d s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
      LR_BLKS_lawS librep -> dinv d -> d_alloc_n d + TICKS < 2^31 ->
      0 <= D -> ac_lo F + D <= sp -> sp <= gzarm_sp F -> sp mod 16 = 0 -> 0 <= TICKS <= ARM_TICKS_MAX ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP) ->
      GZPRE D TICKS m s d (ac_lb F ++ LA) LBL ra (Z_to_bv 64 sp) (Z_to_bv 64 RATP) fc (ac_lo F) (ac_ab F).

  Lemma minv_gz_call_pre_room : minv_gz_call_pre_room_stmt.
  Proof.
    unfold minv_gz_call_pre_room_stmt.
    intros F d s m c LA LBL sp D TICKS ra fc AOK MI LR LRB DI RMT D0 DLO DHI SP16 TR RA FC LOC.
    destruct MI as (V & REL & WF & CH & SC & HP & BRK & AEF & SO & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX & GZB).
    destruct AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    destruct (LRB _ _ _ _ _ LR) as [_ LBR].
    pose proof (di_ids _ DI) as IDS.
    pose proof (vw_sched32 _ WF) as WS. pose proof (vw_alloc_n _ WF) as WA. pose proof (vw_cfg _ WF) as WC.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold gzarm_sp, ARM_STACK_S, ARM_TICKS_MAX, S_DS_FRAME, S_TR_FRAME in *.
    destruct (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STL _].
    assert (RT : 0 <= RATP < 2^64) by (unfold RATP; lia).
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre,
      TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
    rewrite !(unsigned_lit sp) by lia. rewrite !(unsigned_lit RATP) by exact RT.
    replace (RATP + -164) with RERRNO by (unfold RATP, RERRNO; lia).
    split.
    -  
      split; [rewrite <- app_assoc; exact HP|].
      split; [exact LBR|].
      split; [exact (proj2 IDS)|].
      split; [exact AUX|].
      split; [lia|].
      split; [split; [exact SYSC| split; [exact STL| split; [lia| split; [exact MEMI| split; [left; lia| unfold RATP; lia]]]]]|].
      split; [split; [exact ERR| split; unfold RERRNO; lia]|].
      split; [unfold SchedRepS.sched_repS; exact AEF|].
      split; [exact ALO| exact BRK].
    -  
      split; [reflexivity|].
      split; [exact SP16|].
      split; [exact RA|].
      split; [exact FC|].
      split; [exact AB47|].
      split; [exact PRE|].
      split; [exact LOC|].
      split; [exact WS|].
      split; [lia|].
      split; [lia|].
      split; [exact WC|].
      exact IDS.
  Qed.

   
  #[local] Abbreviation GZPOST := (GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel
                                    (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok).

  

  Definition zlift_exit (d d' : DS) : Prop :=
    d' = sd_alloc_n (sd_t (sd_blocks d (d_blocks d'))
                          (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t d')))
                                                 (DslZlibS.zt_errno (d_t d'))))
                    (d_alloc_n d').

  

  Definition minv_of_gz_call_post_stmt : Prop :=
    forall (F : actxS) (d d' : DS) (s s' : PState) (m m' : mem) (c : vmc) (LA LBL LBL' : list block) (X : Z -> Prop)
           (sp : Z) (fc' : bv 32),
      sactx_ok F -> ac_lo F <= sp <= gzarm_sp F ->
      MemInvScNL hp F d s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
      GZPOST (Z_to_bv 64 sp) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL X (ac_lo F) m s' d' m' LBL' fc' (ac_ab F) ->
      (forall a, X a -> in_block LBL a) ->      
      zlift_exit d d' -> 0 <= d_alloc_n d' < 2^31 -> ps_so s' = ps_so s ->
      MemInvScNL hp F d' s' m' c LA LBL' (Z_to_bv 64 (DslZlibS.zt_errno (d_t d')))
      /\ presS F (winArmS F) m m'
      /\ magree psegsS (fun a => sp <= a) m m'    
      /\ frm0 fc' /\ List.NoDup (map fst (d_blocks d')) /\ ids_ok (d_blocks d') (d_alloc_n d').
End GzArmCall.
