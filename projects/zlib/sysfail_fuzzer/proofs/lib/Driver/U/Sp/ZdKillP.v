(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP AddrUS StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.                                                             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_closeXP.
                                                                                                  
                                                                                                             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep BrkKeepD BrkKeepMalloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts ZKillFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdEndWalk1U.                                                      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DS6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookUProof HookRawUProof ZiEndWalkU ZiEndWalkUProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HookU.                                                                                                          
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiKillP.                                                               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.                        
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section KillDP.
  Context {rc : runConstT}.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis DEND : ZdEndWalk1U.dend_walkU.

  Theorem kill_def_P : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
                                                                                              
    forall LA HA, kill_stmtPSU (librepPat ZdRepU.srep_def srep_inf trep tfp LA HA) hpP SU_DEFLATE_END KILL_STACK_SU kill_frame
                              (ZArmsD.zkillD_defP z ds) pv F i d.
  Proof.
    intros F d i z ds pv SLOT LA HA. unfold kill_stmtPSU.
    intros s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA' LBL.
    intros AOK MK DI SPR SP16 Hgp Htp Hra Ha0 Hfc HLOC HLOC2.
                                                                                                                                    
    destruct MK as (HVAT & REL & WF & CH & SCR & HPf & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SBUF
                    & MI & ST & AUX & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
                                                                          
    set (errv := Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) in ERR.
    destruct LR as (ELA & LX). subst LA'.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, KILL_STACK_SU in *.
                
    set (ni := N.to_nat i).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_statics LX) as STc. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_trep LX) as TR. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_slot_rep LX) as SL. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_lbl_rel LX) as LRl. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_perm LX) as PM. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_strm_tfp LX) as AP. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_la3 LX) as HL. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_h16 LX) as H16. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_ps16 LX) as P16. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_words_apart _ _ _ _ _ _ _ _ _ _ LX) as DW.
    assert (Hni : (ni < 16)%nat).
    { rewrite nthN_nth in SLOT. fold ni in SLOT. destruct (Nat.lt_ge_cases ni 16) as [L|G]; [exact L|].
      rewrite nth_overflow in SLOT by lia. discriminate SLOT. }
    assert (PSI : nth ni (set_nthN i (pws c) pv) 0 = pv)
      by (rewrite set_nthN_set_nth; apply nth_set_nth_same; rewrite length_set_nthN in P16; lia).
    pose proof (SL ni Hni) as SR. rewrite PSI in SR. rewrite nthN_nth in SLOT. fold ni in SLOT.
    destruct SR as (_ & HPV & SR). rewrite SLOT in SR. destruct SR as (IAR & SRD).
                                                          
    destruct SRD as (ds' & DQ & S0' & R4 & [CHK _] & _).
    destruct S0' as (S & p & gh & SAt).
    destruct SAt as (ZSr & PSTRM & S0 & S8 & SH & GZ & SC & ARr & TLr & RG & DZ & DB8 & WAr & PAr & HDr & PBr & BLK & WRb & APt & DIv).
    destruct ZSr as (C1 & C2 & C3 & C4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & _).
    destruct WRb as (WRS & _). unfold DS6u.ds6u_SIZE in WRS.
    destruct BLK as ((bS & LS & ES & RS) & (iw & EWi & (bw & LW & EWa & RW)) & (ip & EPi & (bp & LP & EPa & RP))
                     & (ih & EHi & (bh & LH & EHa & RH)) & (ib & EBi & (bb & LBb & EBa & RB)) & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.HookU.HOOK_HDR, HookU.HOOK_HDR, DS6u.ds6u_SIZE in ES, RS, EWa, EPa, EHa, EBa.
    destruct DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SLO & SHI & _). unfold DS6u.ds6u_SIZE in SHI.
    destruct RG as (STR & _).
                                                                
    assert (EST : ds_status ds' = ds_status ds) by ZdTwinU.deq_eq DQ.
    assert (ESF : ds_self_blk ds' = ds_self_blk ds) by ZdTwinU.deq_eq DQ.
    assert (EW : ds_window_blk ds' = ds_window_blk ds) by ZdTwinU.deq_eq DQ.
    assert (EP : ds_prev_blk ds' = ds_prev_blk ds) by ZdTwinU.deq_eq DQ.
    assert (EH : ds_head_blk ds' = ds_head_blk ds) by ZdTwinU.deq_eq DQ.
    assert (EB : ds_pending_buf_blk ds' = ds_pending_buf_blk ds) by ZdTwinU.deq_eq DQ.
    rewrite ESF in LS. rewrite EW in EWi. rewrite EP in EPi. rewrite EH in EHi. rewrite EB in EBi. rewrite EST in STR.
                                            
    pose proof (DS6u.ds6u_strm _ _ _ _ SC) as CSTRM. pose proof (DS6u.ds6u_status _ _ _ _ SC) as CSTAT.
    pose proof (DS6u.ds6u_pending_buf _ _ _ _ SC) as CPB. pose proof (DS6u.ds6u_window _ _ _ _ SC) as CWN.
    pose proof (DS6u.ds6u_prev _ _ _ _ SC) as CPR. pose proof (DS6u.ds6u_head _ _ _ _ SC) as CHD.
    rewrite PSTRM in CSTRM. cbn [ds_status set_gzhead] in CSTAT. rewrite EST in CSTAT.
                                                                                   
    assert (DB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds = [ds_self_blk ds; iw; ip; ih; ib])
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks; rewrite EWi, EPi, EHi, EBi; reflexivity).
    assert (EF : ZdEndWalk1U.de_frees ds = [ib; ih; ip; iw; ds_self_blk ds])
      by (unfold ZdEndWalk1U.de_frees; rewrite EWi, EPi, EHi, EBi; reflexivity).
    assert (PERMd : Permutation (ZdEndWalk1U.de_frees ds) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds)).
    { rewrite EF, DB. exact (Permutation_sym (Permutation_rev [ds_self_blk ds; iw; ip; ih; ib])). }
    assert (NDs : List.NoDup (slots_blks (d_h d))) by (eapply Permutation_NoDup; [exact PM| exact (proj2 (di_ids _ DI))]).
    pose proof (ZiKillP.slots_nodup_one (d_h d) ni NDs ltac:(lia)) as NDi. rewrite SLOT in NDi. cbn [obj_blks] in NDi.
    assert (NDF : List.NoDup (ZdEndWalk1U.de_frees ds)) by (eapply Permutation_NoDup; [apply Permutation_sym; exact PERMd| exact NDi]).
                                                       
    destruct IAR as (bv & INV & EPV & SZV).
    pose proof (lib_arena_sub LA bv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.pay_arena_sub _ _ INV)) as INV'.
    assert (RGV : rblock_range (blk_addr bv) (blk_size bv)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bv HPf). apply in_or_app. right. apply in_or_app. left. exact INV'. }
    destruct RGV as (RV1 & RV2 & RV3 & RV4 & RV5).
    pose proof (bmap_In _ _ _ _ LS) as INS.
    assert (RGS : rblock_range (blk_addr bS) (blk_size bS)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bS HPf). apply in_or_app. right. apply in_or_app. right. exact INS. }
    destruct RGS as (RS1 & RS2 & RS3 & RS4 & _).
    unfold DslZlib.SIZEOF_z_stream in SZV. cbn in SZV.
                                                         
    pose proof DEND as E. unfold ZdEndWalk1U.dend_walkU in E.
    unfold ZArmsD.zkillD_defP, ZArmsD.zkillD_def.
    apply implMD_bind_cps.
    eapply implM_mono.
    {                                                                                                                      
                                                        
      eapply (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free BrkKeepMalloc.brk_keeps_raw_malloc
                                         BrkKeepMalloc.brk_keeps_raw_free); [| exact BRK].
      rewrite Ha0.
      eapply E with (LB := ac_lb F ++ LA) (LBL := LBL) (lo := ac_lo F) (ab := ac_ab F) (errv := errv) (S := S) (opq := 0)
                    (PB := DSLayout.p_pending_buf p) (HD := DSLayout.p_head p) (PR := DSLayout.p_prev p)
                    (WN := DSLayout.p_window p).
      - rewrite <- app_assoc. exact HPf.
      - exact LRl.
      - exact (proj2 (di_ids _ DI)).
      - exact ERR.
      - exact AUX.
      - exact MI.
      - exact (proj1 (stk_split psegsUS m (ac_lo F) (bv_unsigned sp) (ac_sp F) ST ltac:(lia))).
      - exact CE.
      - unfold ZdEndWalk1U.DE_STACK_U. lia.
      - lia.
      - exact AB47.
      - exact Htp.
      - apply ZiEndWalkUProof.zs4_cells_split. split; [exact C1| split; [exact C2| split; [exact C3| exact C4]]].
      - exact PV0.
      - lia.
      - exact PV8.
      - right; right. exists bv. split; [apply in_or_app; right; exact INV'|]. lia.
      - lia.
      - left. lia.
      - eapply ZiKillP.cell_rw_C8; [rewrite Z.add_0_r in CSTRM; exact CSTRM| exact WRS| lia| lia].
      - eapply ZiKillP.cell_rw_C4; [exact CSTAT| exact WRS| lia| lia].
      - eapply ZiKillP.cell_rw_C8; [exact CPB| exact WRS| lia| lia].
      - eapply ZiKillP.cell_rw_C8; [exact CWN| exact WRS| lia| lia].
      - eapply ZiKillP.cell_rw_C8; [exact CPR| exact WRS| lia| lia].
      - eapply ZiKillP.cell_rw_C8; [exact CHD| exact WRS| lia| lia].
      - exact S0.
      - lia.
      - exact S8.
      - exact CHK.
      - exact STR.
      - exists bS. split; [exact LS|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.HookU.HOOK_HDR. lia.
      - unfold ZdEndWalk1U.dptr. rewrite EBi. exists bb. split; [exact LBb| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.HookU.HOOK_HDR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.HookU.HOOK_HDR; lia].
      - unfold ZdEndWalk1U.dptr. rewrite EHi. exists bh. split; [exact LH| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.HookU.HOOK_HDR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.HookU.HOOK_HDR; lia].
      - unfold ZdEndWalk1U.dptr. rewrite EPi. exists bp. split; [exact LP| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.HookU.HOOK_HDR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.HookU.HOOK_HDR; lia].
      - unfold ZdEndWalk1U.dptr. rewrite EWi. exists bw. split; [exact LW| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.HookU.HOOK_HDR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.HookU.HOOK_HDR; lia].
      - exact NDF. }
                  
    intros [zr d'] s' ms' [POST RT]. cbv beta iota in POST.                                 
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                      & EMS & EZR & ED' & HP' & SO' & MI' & ST' & ERR' & AUX' & ZS' & RP').
                                        
    cbn [snd]. apply implMD_ret. apply evt_done. unfold kill_postPSU.
    set (FF := ZdEndWalk1U.de_frees ds) in *.
    set (LBL' := lrems FF (d_blocks (hclr i d)) LBL) in *.
    rewrite <- app_assoc in HP', RP'.
                                                                             
    assert (XIN : forall a, pv + 56 <= a < pv + 64 -> blk_addr bv <= a < blk_addr bv + blk_size bv) by (intros a Ha; lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HPf) as NDH.
                                 
    assert (EDZ : d' = zapply (map ZF FF) [] (d_alloc_n (hclr i d)) (hclr i d))
      by (rewrite ED'; unfold zapply; rewrite brems_rapply; reflexivity).
    assert (FOZ : frees_onlyZ (map ZF FF)) by (unfold frees_onlyZ; apply Forall_map; apply Forall_forall; intros; exact I).
    exists t0', t1', t2', (Z_to_bv 64 (zr_rc zr)), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR, fc, m'.
    split; [exact EMS|]. split; [exact Hfc|].
    split.
    {                                                                                         
      set (XL := fun a => (pv + 56 <= a < pv + 64) \/ in_block LBL a).
      assert (WFh : vm_wf (hclr i d)) by exact (di_wf _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.dinv_clear_slot d i DI)).
                                                                                                                   
                                                                                            
      eapply (A_closeXP.minvc_close_hookX (librepPat ZdRepU.srep_def srep_inf trep tfp LA HA) hpP F (hclr i d) d' s s' m m' XL c c
                                       LA LBL LBL' LBL (ac_sp F)).
      - exact HVAT.
      - exact REL.
      - exact WFh.
      - exact CH.
      - exact SCR.
      - exact HPf.
      - exact PAY.
      - exact CFG.
      - exact IB1.
      - exact IB2.
      - exact IB3.
      - exact UP.
      - exact UR.
      - exact SO.
      - exact SYS.                                            
      - exact SBUF.                                
      - exact AOK.
      -                                                                                             
        intros a Ha HC NX. apply (RP' a Ha).
        + destruct HC as [H1|[HS|(b & Hb & Hab)]]; [left; lia| right; left; exact HS|].
          apply in_app_or in Hb. destruct Hb as [Hb|Hb].
          * right; right. exists b. split; [apply in_or_app; left; exact Hb| exact Hab].
          * apply in_app_or in Hb. destruct Hb as [Hb|Hb].
            -- right; right. exists b. split; [apply in_or_app; right; apply in_or_app; left; exact Hb| exact Hab].
            -- exfalso. apply NX. left. right. right. exists b. split; [exact Hb| exact Hab].
        + intros Xa. apply NX. left. right. left. exact Xa.
      - intros a [Xa|(b & Hb & Hab)].
        + right. exists bv. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.pay_arena_sub _ _ INV)|]. lia.
        + left. exists b. split; [exact Hb| exact Hab].
      - exact MI'.
      - eapply stk_merge; [exact ST'| | lia].
        eapply ZiKillP.stk_rpres; [exact (proj2 (stk_split psegsUS m (ac_lo F) (bv_unsigned sp) (ac_sp F) ST ltac:(lia)))| exact RP'| lia|].
        intros a Ha Xa. pose proof (XIN a Xa). lia.
      - exact SO'.
      - exact HP'.
      - exact RT.                                        
      -                                                                                      
        rewrite ED'. destruct AEF as (AEA & NC & EL & (rest & RL & EXT)).
        unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks hclr sd_h].
        unfold PAEF_BLOCK, PAEF_EXT in *.
        assert (NXa : forall A n, AddrUS.seg2_lo <= A -> A + n <= AddrUS.img_hi -> forall a, A <= a < A + n ->
                        ~ (pv + 56 <= a < pv + 64)) by (intros A n L1 L2 a Ha Xa; pose proof (XIN a Xa); lia).
        split; [eapply (rpres_rw_cells_n _ _ _ _ _ _ _ 1); [reflexivity| exact RP'| exact AEA| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia
                                       | apply NXa; lia]|].
        split; [eapply (rpres_rw_cells_n _ _ _ _ _ _ _ 8); [reflexivity| exact RP'| exact NC| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia
                                       | apply NXa; lia]|].
        split; [eapply (rpres_rw_cells_n _ _ _ _ _ _ _ 8); [reflexivity| exact RP'| exact EL| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia
                                       | apply NXa; lia]|].
        exists rest. split; [exact RL|].
        eapply (rpres_rw_cells_n _ _ _ _ _ _ _ 4096); [reflexivity| exact RP'| exact EXT
                                                     | right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia| apply NXa; lia].
      -                                                                      
        first [exact ERR' | rewrite ED'; exact ERR'].
      - exact AUX'.
      - split; [reflexivity|].
                                                                                                          
        assert (NDB : List.NoDup (map fst (d_blocks d))) by exact (proj2 (di_ids _ DI)).
        assert (PERM : Permutation FF (obj_blks (h_p (nth ni (d_h d) h_empty)))).
        { rewrite SLOT. cbn [obj_blks]. exact PERMd. }
        assert (LK : librepPx ZdRepU.srep_def srep_inf trep tfp m (sd_blocks (hclr (N.of_nat ni) d) (brems FF (d_blocks d)))
                       (set_nth ni (set_nthN i (pws c) pv) 0) LA (lrems FF (d_blocks d) LBL) HA).
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lu_kill; first [exact ZdLawsU.srep_def_map_ok | exact srep_inf_map | exact LX | exact Hni | exact NDB
                                        | exact PERM]. }
                                                                                
        assert (HSR : hs_rel hpP (d_h (hclr i d)) (mv_h c)).
        { pose proof REL as R'. unfold vm_rel in R'.
          repeat match type of R' with
                 | hs_rel _ _ _ /\ _ => exact (proj1 R')
                 | _ /\ _ => apply proj2 in R'
                 end. }
        assert (WZ : nth ni (pws c) 0 = 0).
        { assert (LHn : (ni < length (d_h (hclr i d)))%nat) by (unfold hclr; cbn [d_h sd_h]; rewrite length_set_nthN; lia).
          pose proof (hs_rel_nth hpP _ _ ni h_empty (0, 0, 0) HSR LHn) as HR.
          unfold hclr in HR. cbn [d_h sd_h] in HR. rewrite set_nthN_set_nth in HR. fold ni in HR.
          rewrite nth_set_nth_same in HR by lia.
          rewrite ZiKillP.pws_nth'. destruct (nth ni (mv_h c) (0, 0, 0)) as [[k pk] nk]. cbn in HR |- *.
          destruct HR as (_ & HP0 & _). exact HP0. }
        assert (EPS : set_nth ni (set_nthN i (pws c) pv) 0 = pws c).
        { rewrite set_nthN_set_nth. fold ni. rewrite ZiKillP.set_nth_set_nth. rewrite <- WZ. apply ZiKillP.set_nth_nth. }
        rewrite EPS in LK. replace (N.of_nat ni) with i in LK by (unfold ni; rewrite N2Nat.id; reflexivity).
        apply (ZiKillP.librepPx_ext ZdRepU.srep_def srep_inf trep tfp m (sd_blocks (hclr i d) (brems FF (d_blocks d))) d') in LK;
          [| rewrite ED'; reflexivity| rewrite ED'; reflexivity| rewrite ED'; reflexivity].
                                                                                                  
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lrx_frame_fine; [first [exact ZdLawsU.srep_def_frame_ok | exact srep_inf_frame | exact trep_frame]..| exact LK|].
        intros a FP. rewrite ED' in FP. unfold lib_fp in FP. cbn [d_t d_blocks d_h sd_alloc_n sd_blocks hclr sd_h] in FP.
        destruct FP as [HST|[HTF|(j & Hj & HSF)]].
        + unfold PDSL_STATICS in HST.
          apply (RP' a ltac:(lia)); [right; left; split; [lia| unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia]|].
          intros Xa. pose proof (XIN a Xa). lia.
        + destruct (trep_fp _ _ _ _ _ TR HTF) as [HI|(b & Hb & Hab)].
          * unfold ihdr_range, PDSL_STATICS in HI.
            apply (RP' a ltac:(lia)); [right; left; split; [lia| unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia]|].
            intros Xa. pose proof (XIN a Xa). lia.
          * assert (HbL : In b LA) by (unfold lib_arena in Hb; rewrite <- (firstn_skipn (length LA - 3) LA); apply in_or_app; left; exact Hb).
            assert (RGb : rblock_range (blk_addr b) (blk_size b))
              by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HPf); apply in_or_app; right; apply in_or_app; left; exact HbL).
            destruct RGb as (Rb1 & Rb2 & Rb3 & Rb4 & _).
            apply (RP' a ltac:(lia)); [right; right; exists b; split; [apply in_or_app; right; apply in_or_app; left; exact HbL| exact Hab]|].
            intros Xa. apply (AP ni a Hni); [rewrite SLOT; left; do 2 eexists; reflexivity| unfold fp_strm, DslZlib.SIZEOF_z_stream; rewrite PSI; cbn; lia| exact HTF].
        + destruct (Nat.eq_dec j ni) as [->|NE].
          * rewrite set_nthN_set_nth in HSF. fold ni in HSF. rewrite nth_set_nth_same in HSF by lia. cbn in HSF. destruct HSF.
          * rewrite set_nthN_set_nth in HSF. fold ni in HSF. rewrite nth_set_nth_other in HSF by exact NE.
            assert (PSJ : nth j (pws c) 0 = nth j (set_nthN i (pws c) pv) 0)
              by (rewrite set_nthN_set_nth; fold ni; rewrite nth_set_nth_other by exact NE; reflexivity).
            rewrite PSJ in HSF.
            pose proof (SL j Hj) as (_ & _ & Rj).
                                                                                                
            assert (OTHER : forall n, in_lib_arena LA (nth j (set_nthN i (pws c) pv) 0) n -> h_p (nth j (d_h d) h_empty) <> None ->
                              nth j (set_nthN i (pws c) pv) 0 <= a < nth j (set_nthN i (pws c) pv) 0 + n ->
                              m' (wa a) = m (wa a)).
            { intros n (bj & INj & EPj & SZj) OCC Ha.
              pose proof (lib_arena_sub LA bj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.pay_arena_sub _ _ INj)) as INj'.
              assert (RGj : rblock_range (blk_addr bj) (blk_size bj))
                by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bj HPf); apply in_or_app; right; apply in_or_app; left; exact INj').
              destruct RGj as (Rj1 & Rj2 & Rj3 & Rj4 & _).
              apply (RP' a ltac:(lia)); [right; right; exists bj; split; [apply in_or_app; right; apply in_or_app; left; exact INj'| lia]|].
              intros Xa. pose proof (XIN a Xa) as XB.
              assert (NWJ : nth j (set_nthN i (pws c) pv) 0 <> nth ni (set_nthN i (pws c) pv) 0).
              { apply (DW j ni Hj Hni NE OCC); [rewrite SLOT; discriminate| intros (_ & fd & Efd); rewrite SLOT in Efd; discriminate Efd]. }
              rewrite PSI in NWJ.
              assert (NIJ : blk_id bj <> blk_id bv).
              { intros EI. apply NWJ. rewrite EPj, EPV. f_equal. f_equal.
                apply (ZiKillP.nodup_ids_inj (ac_lb F ++ LA ++ LBL)); [exact NDH| apply in_or_app; right; apply in_or_app; left; exact INj'
                                                              | apply in_or_app; right; apply in_or_app; left; exact INV'| exact EI]. }
              destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ bj bv HPf
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact INj')
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact INV') NIJ) as [D|D]; lia. }
                                                                                  
            assert (LIBB : forall ids, (exists b blk, In b ids /\ bmap (brems FF (d_blocks d)) LBL' b = Some blk
                                                   /\ blk_addr blk <= a < blk_addr blk + blk_size blk) -> m' (wa a) = m (wa a)).
            { intros ids (b & blk & _ & EBk & Hr). pose proof (bmap_In _ _ _ _ EBk) as INK.
              assert (RGk : rblock_range (blk_addr blk) (blk_size blk))
                by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP'); apply in_or_app; right; apply in_or_app; right; exact INK).
              destruct RGk as (Rk1 & Rk2 & Rk3 & Rk4 & _).
              apply (RP' a ltac:(lia)); [right; right; exists blk; split; [apply in_or_app; right; apply in_or_app; right; exact INK| exact Hr]|].
              intros Xa. pose proof (XIN a Xa) as XB.
              pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP') as NDH'.
              assert (NIK : blk_id bv <> blk_id blk).
              { rewrite app_assoc in NDH'. eapply ZiKillP.ids_apart; [exact NDH'| apply in_or_app; right; exact INV'| exact INK]. }
              destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ bv blk HP'
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact INV')
                          ltac:(apply in_or_app; right; apply in_or_app; right; exact INK) NIK) as [D|D]; lia. }
            unfold slot_fp in HSF. unfold slot_rep in Rj.
            destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z1 ds1|z1 st1|g1|fd1]|] eqn:Ej.
            -- destruct Rj as (_ & _ & IAj). apply (OTHER (zlength bs) IAj ltac:(discriminate) HSF).
            -- destruct Rj as (_ & _ & IAj). apply (OTHER (zlength bs) IAj ltac:(discriminate) HSF).
            -- destruct Rj as (IAj & _). destruct HSF as [HS|HB]; [| exact (LIBB _ HB)].
               unfold DslZlib.SIZEOF_z_stream in IAj. unfold fp_strm, DslZlib.SIZEOF_z_stream in HS.
               exact (OTHER _ IAj ltac:(discriminate) HS).
            -- destruct Rj as (IAj & _). destruct HSF as [HS|HB]; [| exact (LIBB _ HB)].
               unfold DslZlib.SIZEOF_z_stream in IAj. unfold fp_strm, DslZlib.SIZEOF_z_stream in HS.
               exact (OTHER _ IAj ltac:(discriminate) HS).
            -- exact (LIBB _ HSF).                                                                                        
            -- destruct HSF.                                                  
            -- destruct HSF.
      - unfold VAT in *. eapply rpres_rw_cells; [exact RP'| exact HVAT| left; unfold SU_V_OFF; lia|].
        intros a Ha Xa. pose proof (XIN a Xa). unfold SU_V_OFF in Ha. lia.
      - rewrite ED'. exact REL.
      - rewrite ED'. destruct WFh; constructor; assumption.
      - reflexivity.
      - rewrite ED'. reflexivity.
      - rewrite ED'. reflexivity.
      - rewrite ED'. reflexivity.
      - rewrite ED'. reflexivity.
      -                                                                                                                    
                                                                          
        lazymatch goal with |- _ /\ _ => split; [| exact ASTRm] | _ => idtac end.
        intros j g Hj Ej. rewrite ED' in Ej |- *. cbn [d_h d_steps sd_alloc_n sd_blocks hclr sd_h] in Ej |- *.
        rewrite nthN_nth, set_nthN_set_nth in Ej. fold ni in Ej.
        destruct (Nat.eq_dec (N.to_nat j) ni) as [EJ|NE].
        + rewrite EJ in Ej. rewrite nth_set_nth_same in Ej by lia. discriminate Ej.
        + rewrite nth_set_nth_other in Ej by exact NE. apply (G23 j g Hj). rewrite nthN_nth. exact Ej. }
                                                                                                                              
    split.
    {                                                                                                        
                                                                                                  
      intros a Ha HC. apply (RP' a Ha).
      - unfold pclientSU in HC. destruct HC as [[H1 HW]|[(b & Hb & Hab)|[HS NU]]]; try (cbv beta in HW).
        + left. lia.
        + right; right. exists b. split; [apply in_or_app; left; exact Hb| exact Hab].
        + right; left. unfold plib_wSU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.GLOBALS_TOP, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO in *. split; [lia|]. intros R. apply NU. right; left. exact R.
      - intros Xa. pose proof (XIN a Xa) as XB. unfold pclientSU in HC. destruct HC as [[H1 HW]|[(b & Hb & Hab)|[HS NU]]]; try (cbv beta in HW).
        + lia.
        + assert (NE : blk_id b <> blk_id bv) by (eapply ZiKillP.ids_apart; [exact NDH| exact Hb| apply in_or_app; left; exact INV']).
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ b bv HPf ltac:(apply in_or_app; left; exact Hb)
                      ltac:(apply in_or_app; right; apply in_or_app; left; exact INV') NE) as [D|D]; lia.
        + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.GLOBALS_TOP, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO in HS. lia. }
    split.
    {                                                     
      intros a HIA NV. destruct HIA as (b & Hb & Hab).
      assert (RGb : rblock_range (blk_addr b) (blk_size b))
        by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HPf); apply in_or_app; right; apply in_or_app; left; exact Hb).
      destruct RGb as (Rb1 & Rb2 & Rb3 & Rb4 & _).
      apply (RP' a ltac:(lia)); [right; right; exists b; split; [apply in_or_app; right; apply in_or_app; left; exact Hb| exact Hab]|].
      intros Xa. apply NV. lia. }
    split.
    {                                
      intros a Ha. apply (RP' a ltac:(lia)); [left; lia|]. intros Xa. pose proof (XIN a Xa). lia. }
    split.
    { rewrite EDZ. apply dinv_zapply; [exact FOZ|]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.dinv_clear_slot. exact DI. }
    split.
    { rewrite EDZ. apply kill_frame_zapply. exact FOZ. }
    {                                                                                                             
                                  
      intros a Ha HIB WV.
      assert (HIB' : in_block (ac_lb F ++ LA ++ LBL') a).
      { destruct HIB as (b & Hb & Hab). exists b. split; [| exact Hab].
        apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb|].
        apply in_or_app; right; apply in_or_app; left; exact Hb. }
      destruct (Z_lt_le_dec a (pv + 56)) as [L1|L1]; [| destruct (Z_lt_le_dec a (pv + 64)) as [L2|L2]].
      - exact (proj2 (RP' a Ha (or_intror (or_intror HIB')) ltac:(intros Xa; lia)) WV).
      - destruct ZS' as [_ WZ]. destruct WZ as (_ & _ & WZ). cbn [cells_size csize ZiEndWalkU.zs4_cells Nat.add] in WZ.
        specialize (WZ (a - (pv + 56)) ltac:(lia)). replace (pv + 56 + (a - (pv + 56))) with a in WZ by lia. exact WZ.
      - exact (proj2 (RP' a Ha (or_intror (or_intror HIB')) ltac:(intros Xa; lia)) WV). }
  Qed.
End KillDP.

                                                                                                
Section Discharge.
  Context {rc : runConstT}.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis FREE : rfree_stmt.

  Theorem kill_def_P_ok : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
                                  
    forall LA HA, kill_stmtPSU (librepPat ZdRepU.srep_def srep_inf trep tfp LA HA) hpP SU_DEFLATE_END KILL_STACK_SU kill_frame
                              (ZArmsD.zkillD_defP z ds) pv F i d.
  Proof. apply kill_def_P; try assumption. exact (ZdEndWalk1U.dend_walkU_proof (HookRawUProof.zfree_hook_raw_ok FREE)). Qed.
End Discharge.
