(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateIeq.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HookU HookHdrU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookUProof ZiCopyWalkU ZiRepU ZiLawsU ZiEndWalkU ZiEndWalkUProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.                                        
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

                                                                           
                     

Lemma wr_at_sub : forall (m : mem) A n A' n', wr_at psegsUS m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' -> wr_at psegsUS m A' n'.
Proof.
  intros m A n A' n' (H0 & H1 & H) L1 L2 L3. split; [lia|]. split; [lia|]. intros j Hj.
  replace (A' + j) with (A + (A' - A + j)) by lia. apply H. lia.
Qed.

                                                                   
Lemma cell_rw_C8 : forall (m : mem) a v A n, MemRel.cell psegsUS m a 8 v -> wr_at psegsUS m A n -> A <= a -> a + 8 <= A + n ->
  rw_cells psegsUS m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C8 psegsUS); [exact C| lia| lia]|]. cbn. eapply wr_at_sub; [exact W| lia| lia| lia].
Qed.
Lemma cell_rw_C4 : forall (m : mem) a v A n, MemRel.cell psegsUS m a 4 v -> wr_at psegsUS m A n -> A <= a -> a + 4 <= A + n ->
  rw_cells psegsUS m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegsUS); [exact C| lia| lia]|]. cbn. eapply wr_at_sub; [exact W| lia| lia| lia].
Qed.

                                                               
Lemma set_nth_set_nth : forall {A} (l : list A) i x y, set_nth i (set_nth i l x) y = set_nth i l y.
Proof. intros A l. induction l as [|a l IH]; intros [|i] x y; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
Lemma set_nth_nth : forall {A} (l : list A) i d, set_nth i l (nth i l d) = l.
Proof. intros A l. induction l as [|a l IH]; intros [|i] d; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

                                                              
Lemma slots_nodup_one : forall (h : list (handle DslZlibS.zobj)) j, List.NoDup (slots_blks h) -> (j < length h)%nat ->
  List.NoDup (obj_blks (h_p (nth j h h_empty))).
Proof.
  intros h. induction h as [|e h IH]; intros [|j] ND Hj; cbn [length] in Hj; try lia; cbn [slots_blks flat_map] in ND |- *.
  - unfold slots_blks in ND. cbn [flat_map] in ND. eapply NoDup_app_remove_r. exact ND.
  - unfold slots_blks in ND. cbn [flat_map] in ND. apply IH; [| lia]. unfold slots_blks. eapply NoDup_app_remove_l. exact ND.
Qed.

Lemma in_pay_arena : forall (LA : list block) b, In b (pay_arena LA) -> In b LA.
Proof. intros LA b H. unfold pay_arena in H. rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H. Qed.

                                               
Lemma pay_lib_arena : forall (LA : list block) b, In b (pay_arena LA) -> In b (lib_arena LA).
Proof.
  intros LA b H. unfold pay_arena, lib_arena in *.
  replace (firstn (length LA - 4) LA) with (firstn (length LA - 4) (firstn (length LA - 3) LA)) in H
    by (rewrite firstn_firstn; f_equal; lia).
  rewrite <- (firstn_skipn (length LA - 4) (firstn (length LA - 3) LA)). apply in_or_app. left. exact H.
Qed.

                                                                                  
Lemma stk_rpres : forall L SP X (m m' : mem) lo hi, stk psegsUS m lo hi -> rpres L SP X m m' -> SP <= lo ->
  (forall a, lo <= a < hi -> ~ X a) -> stk psegsUS m' lo hi.
Proof.
  intros L SP X m m' lo hi (H0 & H1 & H) RP SL NX. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as (W & b & R). destruct (RP a ltac:(lia) ltac:(left; lia) (NX a Ha)) as (E & WV).
  split; [exact (WV W)|]. exists b. unfold mrd in *. rewrite E. exact R.
Qed.

                       
Lemma pws_nth' : forall c j, nth j (pws c) 0 = snd (fst (nth j (mv_h c) (0, 0, 0))).
Proof. intros c j. unfold pws. exact (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) j). Qed.

                                                              
Lemma nodup_ids_inj : forall (L : list block) x y, List.NoDup (map blk_id L) -> In x L -> In y L -> blk_id x = blk_id y -> x = y.
Proof.
  induction L as [|b L IH]; intros x y ND Hx Hy E; [destruct Hx|]. cbn [map] in ND. inversion ND as [|i l NI ND']; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy]; try reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - exact (IH x y ND' Hx Hy E).
Qed.

                                                                         
Lemma ids_apart : forall (L1 L2 : list block) b b', List.NoDup (map blk_id (L1 ++ L2)) -> In b L1 -> In b' L2 ->
  blk_id b <> blk_id b'.
Proof.
  intros L1 L2 b b' ND H1 H2 E. rewrite map_app in ND. apply HookUProof.nodup_app_split in ND. destruct ND as [_ D].
  apply (D (blk_id b)); [apply in_map; exact H1| rewrite E; apply in_map; exact H2].
Qed.

                                                            
Lemma seq_core3 : forall s s', InflateIeq.SEQ s s' ->
  is_mode s' = is_mode s /\ is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s.
Proof. intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

                                                                                                          
Lemma librepPx_ext : forall srep_def srep_inf trep tfp m (d d' : DS) ps LA LBL HA,
  d_h d' = d_h d -> d_blocks d' = d_blocks d -> d_t d' = d_t d ->
  librepPx srep_def srep_inf trep tfp m d ps LA LBL HA -> librepPx srep_def srep_inf trep tfp m d' ps LA LBL HA.
Proof.
  intros srep_def srep_inf trep tfp m d d' ps LA LBL HA EH EB ET H.
  exact (LibRepP.lrx_vm srep_def srep_inf trep tfp m d d' ps LA LBL HA H EH ET EB).
Qed.

                                                                                                                           
                                                                                                          

Section KillP.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis END : ZiEndWalkU.end_walkU.

                                                                                                                              
                                                                               
  Theorem kill_inf_P : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    forall LA HA, kill_stmtPSU (librepPat srep_def ZiRepU.srep_inf trep tfp LA HA) hpP SU_INFLATE_END KILL_STACK_SU kill_frame
                              (ZArmsD.zkillD_infP z st) pv F i d.
  Proof.
    intros F d i z st pv SLOT LA HA. unfold kill_stmtPSU.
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
    pose proof (LibRepP.lux_statics LX) as STc. pose proof (LibRepP.lux_trep LX) as TR. pose proof (LibRepP.lux_slot_rep LX) as SL. pose proof (LibRepP.lux_lbl_rel LX) as LRl. pose proof (LibRepP.lux_perm LX) as PM. pose proof (LibRepP.lux_strm_tfp LX) as AP. pose proof (LibRepP.lux_la3 LX) as HL. pose proof (LibRepP.lux_h16 LX) as H16. pose proof (LibRepP.lux_ps16 LX) as P16. pose proof (LibRepP.lux_words_apart _ _ _ _ _ _ _ _ _ _ LX) as DW.
    assert (Hni : (ni < 16)%nat).
    { rewrite nthN_nth in SLOT. fold ni in SLOT. destruct (Nat.lt_ge_cases ni 16) as [L|G]; [exact L|].
      rewrite nth_overflow in SLOT by lia. discriminate SLOT. }
    assert (PSI : nth ni (set_nthN i (pws c) pv) 0 = pv)
      by (rewrite set_nthN_set_nth; apply nth_set_nth_same; rewrite length_set_nthN in P16; lia).
    pose proof (SL ni Hni) as SR. rewrite PSI in SR. rewrite nthN_nth in SLOT. fold ni in SLOT.
    destruct SR as (_ & HPV & SR). rewrite SLOT in SR. destruct SR as (IAR & SRI).
                                     
    destruct SRI as (st' & (SQ & _) & S & W & h & SAt).
    destruct (ZiLawsU.seq_ids st st' SQ) as (IBK & IHD).
    destruct (seq_core3 st st' SQ) as (EMD & ESF & EWB).
    destruct SAt as (ZSr & GZ & SC & AR & WN & RG & BLK & WRb & APt & IV).
    destruct ZSr as (C1 & C2 & C3 & C4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & _).
    pose proof (IS6.is6_strm _ _ _ _ SC) as CSTRM. pose proof (IS6.is6_mode _ _ _ _ SC) as CMODE.
    pose proof (IS6.is6_window _ _ _ _ SC) as CWIN.
    cbn [ISLayout.q_strm ISLayout.q_window is_mode iset_head] in CSTRM, CMODE, CWIN. unfold DUSImg.psegsUS in CSTRM, CMODE, CWIN.
    rewrite EMD in CMODE.
    destruct WRb as (WRS & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in WRS.
    destruct BLK as ((bS & LS & ES & RS) & GW). unfold HookU.HOOK_HDR, HookHdrU.HOOK_HDR in ES.
    destruct IV as (S8 & SLO & SHI & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SHI, RS.
    destruct RG as (MR & _). unfold HEAD, SYNC in MR.
    rewrite ESF in LS. rewrite EWB in GW.
    pose proof (bmap_In _ _ _ _ LS) as INS.
                                    
    destruct IAR as (bv & INV & EPV & SZV).
    pose proof (lib_arena_sub LA bv (LibRepP.pay_arena_sub _ _ INV)) as INV'.
    assert (RGV : rblock_range (blk_addr bv) (blk_size bv)).
    { apply (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bv HPf). apply in_or_app. right. apply in_or_app. left. exact INV'. }
    destruct RGV as (RV1 & RV2 & RV3 & RV4 & RV5).
    assert (RGS : rblock_range (blk_addr bS) (blk_size bS)).
    { apply (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bS HPf). apply in_or_app. right. apply in_or_app. right. exact INS. }
    destruct RGS as (RS1 & RS2 & RS3 & RS4 & _).
    unfold DslZlib.SIZEOF_z_stream in SZV. cbn in SZV.
                                                         
    pose proof END as E. unfold ZiEndWalkU.end_walkU in E.
    unfold ZArmsD.zkillD_infP, ZArmsD.zkillD_inf.
    apply implMD_bind_cps.
    eapply implM_mono.
    {                                                                                                                       
                                                               
      eapply (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free BrkKeepMalloc.brk_keeps_raw_malloc
                                         BrkKeepMalloc.brk_keeps_raw_free); [| exact BRK].
      rewrite Ha0.
      eapply E with (LB := ac_lb F ++ LA) (LBL := LBL) (lo := ac_lo F) (ab := ac_ab F) (errv := errv) (S := S) (W := W)
                    (opq := 0) (mode := is_mode st).
      - rewrite <- app_assoc. exact HPf.
      - exact LRl.
      - exact (proj2 (di_ids _ DI)).
      - exact ERR.
      - exact AUX.
      - exact MI.
      - exact (proj1 (stk_split psegsUS m (ac_lo F) (bv_unsigned sp) (ac_sp F) ST ltac:(lia))).
      - exact CE.
      - unfold ZiEndWalkU.IE_STACK_U. lia.
      - lia.
      - exact AB47.
      - exact SP16.
      - exact Htp.
      - exact Hra.
      - exact Hfc.
      - apply ZiEndWalkUProof.zs4_cells_split. split; [exact C1| split; [exact C2| split; [exact C3| exact C4]]].
      - exact PV0.
      - unfold ZiCopyWalkU.ZS_SIZE. lia.
      - exact PV8.
      - right; right. exists bv. split; [apply in_or_app; right; exact INV'|]. unfold ZiCopyWalkU.ZS_SIZE. lia.
      - unfold ZiCopyWalkU.ZS_SIZE. lia.
      - apply ZiEndWalkUProof.strm_mode_split. split.
        + eapply cell_rw_C8; [rewrite Z.add_0_r in CSTRM; exact CSTRM| exact WRS| lia| lia].
        + eapply cell_rw_C4; [exact CMODE| exact WRS| lia| lia].
      - eapply cell_rw_C8; [exact CWIN| exact WRS| lia| lia].
      - lia.
      - unfold ZiCopyWalkU.IST_SIZE. lia.
      - exact S8.
      - right; right. exists bS. split; [apply in_or_app; right; exact INS|]. unfold ZiCopyWalkU.IST_SIZE. lia.
      - reflexivity.
      - unfold Inflate.inflateStateCheck. rewrite <- EMD. unfold HEAD, SYNC. apply orb_false_iff.
        split; apply Z.ltb_ge; lia.
      - exists bS. split; [exact LS| exact ES].
      - destruct (is_window_blk st) as [bw|] eqn:EWs; cbn [ZRepU.ogrant_at] in GW.
        + destruct GW as (bW & LW & EW' & RW). exists bW. split; [exact LW|]. split; [exact EW'|].
          intros Ebw. subst bw.
          assert (NDs : List.NoDup (slots_blks (d_h d))) by (eapply Permutation_NoDup; [exact PM| exact (proj2 (di_ids _ DI))]).
          pose proof (slots_nodup_one (d_h d) ni NDs ltac:(lia)) as NDi. rewrite SLOT in NDi.
          cbn [obj_blks inf_blks] in NDi. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks in NDi. rewrite EWs in NDi. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.oblk] in NDi.
          inversion NDi as [|x l NI _]. apply NI. left. reflexivity.
        + exact GW. }
                  
    intros [zr d'] s' ms' [POST RT]. cbv beta iota in POST.                                 
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                      & EMS & FRM' & EZR & ED' & HP' & SO' & MI' & ST' & ERR' & AUX' & ZS' & RP').
                                                                                                                                               
    cbn [snd]. apply implMD_ret. apply evt_done. unfold kill_postPSU.
    set (FF := ZiEndWalkU.ie_frees st) in *.
    set (LBL' := lrems FF (d_blocks (hclr i d)) LBL) in *.
    rewrite <- app_assoc in HP', RP'.
                                                                             
    assert (XIN : forall a, pv + 56 <= a < pv + 56 + 8 -> blk_addr bv <= a < blk_addr bv + blk_size bv) by (intros a Ha; lia).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HPf) as NDH.
                                 
    assert (EDZ : d' = zapply (map ZF FF) [] (d_alloc_n (hclr i d)) (hclr i d))
      by (rewrite ED'; unfold zapply; rewrite brems_rapply; reflexivity).
    assert (FOZ : frees_onlyZ (map ZF FF)) by (unfold frees_onlyZ; apply Forall_map; apply Forall_forall; intros; exact I).
    exists t0', t1', t2', (Z_to_bv 64 Z_OK), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m'.
    split; [exact EMS|]. split; [exact FRM'|].
    split.
    {                                                                                         
      set (XL := fun a => (pv + 56 <= a < pv + 56 + 8) \/ in_block LBL a).
      assert (WFh : vm_wf (hclr i d)) by exact (di_wf _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.dinv_clear_slot d i DI)).
                                                                                                                              
                                                                                                    
      eapply (A_closeXP.minvc_close_hookX (librepPat srep_def ZiRepU.srep_inf trep tfp LA HA) hpP F (hclr i d) d' s s' m m' XL c c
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
        + right. exists bv. split; [exact (LibRepP.pay_arena_sub _ _ INV)|]. lia.
        + left. exists b. split; [exact Hb| exact Hab].
      - exact MI'.
      - eapply stk_merge; [exact ST'| | lia].
        eapply stk_rpres; [exact (proj2 (stk_split psegsUS m (ac_lo F) (bv_unsigned sp) (ac_sp F) ST ltac:(lia)))| exact RP'| lia|].
        intros a Ha Xa. pose proof (XIN a Xa). lia.
      - exact SO'.
      - exact HP'.
      - exact RT.                                                   
      -                                                                                      
        rewrite ED'. destruct AEF as (AEA & NC & EL & (rest & RL & EXT)).
        unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks hclr sd_h].
        unfold PAEF_BLOCK, PAEF_EXT in *.
        assert (NXa : forall A n, AddrUS.seg2_lo <= A -> A + n <= AddrUS.img_hi -> forall a, A <= a < A + n ->
                        ~ (pv + 56 <= a < pv + 56 + 8)) by (intros A n L1 L2 a Ha Xa; pose proof (XIN a Xa); lia).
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
        { rewrite SLOT. cbn [obj_blks]. unfold FF, ZiEndWalkU.ie_frees, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks.
          destruct (is_window_blk st); cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.oblk]; [apply perm_swap| apply Permutation_refl]. }
        assert (LK : librepPx srep_def ZiRepU.srep_inf trep tfp m (sd_blocks (hclr (N.of_nat ni) d) (brems FF (d_blocks d)))
                       (set_nth ni (set_nthN i (pws c) pv) 0) LA (lrems FF (d_blocks d) LBL) HA).
        { eapply LibRepP.lu_kill; first [exact srep_def_map | exact ZiLawsU.srep_inf_map_ok | exact LX | exact Hni | exact NDB
                                        | exact PERM]. }
                                                                                
        assert (HSR : hs_rel hpP (d_h (hclr i d)) (mv_h c)).
        { pose proof REL as R'. unfold vm_rel in R'.
          repeat match type of R' with
                 | hs_rel _ _ _ /\ _ => exact (proj1 R')
                 | _ /\ _ => apply proj2 in R'
                 end. }
        assert (WZ : nth ni (pws c) 0 = 0).
        { assert (LH : (ni < length (d_h (hclr i d)))%nat) by (unfold hclr; cbn [d_h sd_h]; rewrite length_set_nthN; lia).
          pose proof (hs_rel_nth hpP _ _ ni h_empty (0, 0, 0) HSR LH) as HR.
          unfold hclr in HR. cbn [d_h sd_h] in HR. rewrite set_nthN_set_nth in HR. fold ni in HR.
          rewrite nth_set_nth_same in HR by lia.
          rewrite pws_nth'. destruct (nth ni (mv_h c) (0, 0, 0)) as [[k p] n]. cbn in HR |- *.
          destruct HR as (_ & HP0 & _). exact HP0. }
        assert (EPS : set_nth ni (set_nthN i (pws c) pv) 0 = pws c).
        { rewrite set_nthN_set_nth. fold ni. rewrite set_nth_set_nth. rewrite <- WZ. apply set_nth_nth. }
        rewrite EPS in LK. replace (N.of_nat ni) with i in LK by (unfold ni; rewrite N2Nat.id; reflexivity).
        apply (librepPx_ext srep_def ZiRepU.srep_inf trep tfp m (sd_blocks (hclr i d) (brems FF (d_blocks d))) d') in LK;
          [| rewrite ED'; reflexivity| rewrite ED'; reflexivity| rewrite ED'; reflexivity].
                                                                                                  
        eapply LibRepP.lrx_frame_fine; [first [exact srep_def_frame | exact ZiLawsU.srep_inf_frame_ok | exact trep_frame]..| exact LK|].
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
              by (apply (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HPf); apply in_or_app; right; apply in_or_app; left; exact HbL).
            destruct RGb as (Rb1 & Rb2 & Rb3 & Rb4 & _).
            apply (RP' a ltac:(lia)); [right; right; exists b; split; [apply in_or_app; right; apply in_or_app; left; exact HbL| exact Hab]|].
                                                                                                                               
            intros Xa. apply (AP ni a Hni); [rewrite SLOT; right; do 2 eexists; reflexivity| unfold fp_strm, DslZlib.SIZEOF_z_stream; rewrite PSI; cbn; lia| exact HTF].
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
              pose proof (lib_arena_sub LA bj (LibRepP.pay_arena_sub _ _ INj)) as INj'.
              assert (RGj : rblock_range (blk_addr bj) (blk_size bj))
                by (apply (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bj HPf); apply in_or_app; right; apply in_or_app; left; exact INj').
              destruct RGj as (Rj1 & Rj2 & Rj3 & Rj4 & _).
              assert (HJ : blk_addr bj <= a < blk_addr bj + blk_size bj) by (first [clear - Ha EPj SZj; lia | lia]).
              apply (RP' a ltac:(first [clear - HJ Rj1 Rj2 Rj3 Rj4; lia | lia]));
                [right; right; exists bj; split; [apply in_or_app; right; apply in_or_app; left; exact INj'| first [exact HJ | lia]]|].
              intros Xa. pose proof (XIN a Xa) as XB.
              assert (NWJ : nth j (set_nthN i (pws c) pv) 0 <> nth ni (set_nthN i (pws c) pv) 0).
              { apply (DW j ni Hj Hni NE OCC); [rewrite SLOT; discriminate| intros (_ & fd & Efd); rewrite SLOT in Efd; discriminate Efd]. }
              rewrite PSI in NWJ.
              assert (NIJ : blk_id bj <> blk_id bv).
              { intros EI. apply NWJ. rewrite EPj, EPV. f_equal. f_equal.
                apply (nodup_ids_inj (ac_lb F ++ LA ++ LBL)); [exact NDH| apply in_or_app; right; apply in_or_app; left; exact INj'
                                                              | apply in_or_app; right; apply in_or_app; left; exact INV'| exact EI]. }
              destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ bj bv HPf
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact INj')
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact INV') NIJ) as [D|D];
                first [clear - D XB Ha EPj SZj; lia | lia]. }
                                                                                  
            assert (LIBB : forall ids, (exists b blk, In b ids /\ bmap (brems FF (d_blocks d)) LBL' b = Some blk
                                                   /\ blk_addr blk <= a < blk_addr blk + blk_size blk) -> m' (wa a) = m (wa a)).
            { intros ids (b & blk & _ & EB & Hr). pose proof (bmap_In _ _ _ _ EB) as INK.
              assert (RGk : rblock_range (blk_addr blk) (blk_size blk))
                by (apply (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP'); apply in_or_app; right; apply in_or_app; right; exact INK).
              destruct RGk as (Rk1 & Rk2 & Rk3 & Rk4 & _).
              apply (RP' a ltac:(lia)); [right; right; exists blk; split; [apply in_or_app; right; apply in_or_app; right; exact INK| exact Hr]|].
              intros Xa. pose proof (XIN a Xa) as XB.
              pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP') as NDH'.
              assert (NIK : blk_id bv <> blk_id blk).
              { rewrite app_assoc in NDH'. eapply ids_apart; [exact NDH'| apply in_or_app; right; exact INV'| exact INK]. }
              destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ bv blk HP'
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
        + right; left. unfold plib_wSU, StdioFiles.GLOBALS_TOP, RDriver_iface.PRELRO_LO in *. split; [lia|]. intros R. apply NU. right; left. exact R.
      - intros Xa. pose proof (XIN a Xa) as XB. unfold pclientSU in HC. destruct HC as [[H1 HW]|[(b & Hb & Hab)|[HS NU]]];
          try (cbv beta in HW).
        + lia.
        + assert (NE : blk_id b <> blk_id bv) by (eapply ids_apart; [exact NDH| exact Hb| apply in_or_app; left; exact INV']).
          destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ b bv HPf ltac:(apply in_or_app; left; exact Hb)
                      ltac:(apply in_or_app; right; apply in_or_app; left; exact INV') NE) as [D|D]; lia.
        + unfold StdioFiles.GLOBALS_TOP, RDriver_iface.PRELRO_LO in HS. lia. }
    split.
    {                                                     
      intros a HIA NV. destruct HIA as (b & Hb & Hab).
      assert (RGb : rblock_range (blk_addr b) (blk_size b))
        by (apply (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HPf); apply in_or_app; right; apply in_or_app; left; exact Hb).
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
End KillP.

                                                                                                         
Section Discharge.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis FREE : rfree_stmt.

                                                  
  Theorem kill_inf_P_ok : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    forall LA HA, kill_stmtPSU (librepPat srep_def ZiRepU.srep_inf trep tfp LA HA) hpP SU_INFLATE_END KILL_STACK_SU kill_frame
                              (ZArmsD.zkillD_infP z st) pv F i d.
  Proof. apply kill_inf_P; try assumption. exact (ZiEndWalkUProof.end_walkU_ok FREE). Qed.
End Discharge.
