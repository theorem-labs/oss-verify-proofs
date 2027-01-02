(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.                                                                           
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP.                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio KLink.                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslPrimD.                         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP StdioFiles SSpFrame.                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.                                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsCFrame GzCloseS.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillPendS.                                      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvGzU.                                       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require A_hputLP.                                                          
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.                                           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS.                                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC.                                                                                                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.                                                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.                                                                                             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.                 
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section HputLFS.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

                                                                                                                      
  Definition librepPendF (fd : Z) (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) : Prop :=
    LIB m d ps LA LBL
    /\ (forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None ->
          ~ (exists fd', h_p (nthN j (d_h d) h_empty) = Some (ZO_fd fd')) -> nthN j ps 0 <> fd + 1).                     

                                                                                                                      
  Definition pend_laws_librepPendF_stmt : Prop :=
    forall (fd : Z), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE <= fd < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.NFD -> fd + 1 < 2^64 ->                
      pend_lawsS zkill_def zkill_inf zkill_gz GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC LIB hpP (librepPendF fd)
        K_FD (ZO_fd fd) (fd + 1) fd.

                                                                           
                                                                                                                       
                                                                                                                          
                                                                                                                    
                                                                                                                       
                                                                                                                        
                                                                           
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
      srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) a -> m' (wa a) = m (wa a)) ->
      srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis AM_KILL_DEFX : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtSx srep_def srep_inf trep tfp S_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INFX : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtSx srep_def srep_inf trep tfp S_INFLATE_END (zkill_inf z st) pv F i d.
  Hypothesis AM_KILL_GZX : forall F d i g pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      forall LA HA, kill_stmtPS (librepPat srep_def srep_inf trep tfp LA HA) hpP S_GZCLOSE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S kill_frame_gz (zkill_gz g) pv F i d.

                                                                                                   
  Lemma dwF_clear : forall (h : list (handle DslZlibS.zobj)) (ps : list Z) (i : N) (w : Z),
    (forall j, (j < 16)%N -> h_p (nthN j h h_empty) <> None -> nthN j ps 0 <> w) ->
    forall j, (j < 16)%N -> h_p (nthN j (set_nthN i h h_empty) h_empty) <> None -> nthN j (set_nthN i ps 0) 0 <> w.
  Proof.
    intros h ps i w DW j Hj HN. rewrite nthN_nth, set_nthN_set_nth in HN. rewrite nthN_nth, set_nthN_set_nth.
    destruct (Nat.eq_dec (N.to_nat j) (N.to_nat i)) as [E|NE].
    - exfalso. rewrite E in HN. exact (HN (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLP.hp_nth_set_nth_empty h (N.to_nat i))).
    - rewrite nth_set_nth_other in HN by exact NE. rewrite nth_set_nth_other by exact NE.
      pose proof (DW j Hj) as D. rewrite !nthN_nth in D. exact (D HN).
  Qed.

  Lemma dwF_clear_wk : forall (h : list (handle DslZlibS.zobj)) (ps : list Z) (i : N) (w : Z),
    (forall j, (j < 16)%N -> h_p (nthN j h h_empty) <> None ->
       ~ (exists fd', h_p (nthN j h h_empty) = Some (ZO_fd fd')) -> nthN j ps 0 <> w) ->
    forall j, (j < 16)%N -> h_p (nthN j (set_nthN i h h_empty) h_empty) <> None ->
      ~ (exists fd', h_p (nthN j (set_nthN i h h_empty) h_empty) = Some (ZO_fd fd')) -> nthN j (set_nthN i ps 0) 0 <> w.
  Proof.
    intros h ps i w DW j Hj HN HF.
    rewrite nthN_nth, set_nthN_set_nth in HN. rewrite nthN_nth, set_nthN_set_nth in HF. rewrite nthN_nth, set_nthN_set_nth.
    destruct (Nat.eq_dec (N.to_nat j) (N.to_nat i)) as [E|NE].
    - exfalso. rewrite E in HN. exact (HN (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLP.hp_nth_set_nth_empty h (N.to_nat i))).
    - rewrite nth_set_nth_other in HN by exact NE. rewrite nth_set_nth_other in HF by exact NE.
      rewrite nth_set_nth_other by exact NE.
      pose proof (DW j Hj) as D. rewrite !nthN_nth in D. exact (D HN HF).
  Qed.

  Lemma librepPendF_frame : forall fd m m' d ps LA LBL, librepPendF fd m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librepPendF fd m' d ps LA LBL.
  Proof.
    intros fd m m' d ps LA LBL ((HA & LX) & DW) AG _. split; [| exact DW].
    exists HA. eapply (lrx_frame srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame trep_fp); [exact LX|].
    intros a Ha. apply AG. exact Ha.
  Qed.

  Lemma librepPendF_vm : forall fd m d d' ps LA LBL, librepPendF fd m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librepPendF fd m d' ps LA LBL.
  Proof.
    intros fd m d d' ps LA LBL ((HA & LX) & DW) Eh Et Eb Ea. split.
    - exists HA. exact (lrx_vm srep_def srep_inf trep tfp m d d' ps LA LBL HA LX Eh Et Eb).
    - rewrite Eh. exact DW.
  Qed.

  Lemma librepPendF_kinds : forall fd,
    LR_KINDS_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC (librepPendF fd) hpP.
  Proof.
    intros fd m d ps LA LBL (H & _). exact (lr_kinds_ok srep_def srep_inf trep tfp m d ps LA LBL H).
  Qed.

  Lemma librepPendF_clear : forall fd m d ps LA LBL i, librepPendF fd m d ps LA LBL ->
    kill_noneS (h_p (nthN i (d_h d) h_empty)) = true -> librepPendF fd m (hclr i d) (set_nthN i ps 0) LA LBL.
  Proof.
    intros fd m d ps LA LBL i ((HA & LX) & DW) KN.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLP.kill_none_payload _ KN) as NP.
    split.
    { exists HA. rewrite nthN_nth in NP.
      pose proof (lrx_clear srep_def srep_inf trep tfp m d ps LA LBL HA (N.to_nat i) LX NP) as X.
      rewrite N2Nat.id in X. rewrite set_nthN_set_nth. exact X. }
    assert (E : d_h (hclr i d) = set_nthN i (d_h d) h_empty) by (unfold hclr; reflexivity).
    rewrite E. exact (dwF_clear_wk (d_h d) ps i (fd + 1) DW).
  Qed.

                                                                                                              
  Lemma librepPendF_file : forall fd m d ps LA LBL i,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE <= fd < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.NFD ->
    fd + 1 < 2^64 ->
    librepPendF fd m d ps LA LBL -> (i < 16)%N -> nthN i (d_h d) h_empty = h_empty ->
    LIB m (sd_h d (set_nthN i (d_h d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.HdropModelS.hput_eS K_FD (ZO_fd fd) fd))) (set_nthN i ps (fd + 1)) LA LBL.
  Proof.
    intros fd m d ps LA LBL i FR FW ((HA & LX) & DW) Hi HE.
    exists HA. rewrite nthN_nth in HE.
    pose proof (lu_replace_wk srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame m m
                  d ps LA LBL HA (N.to_nat i) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.HdropModelS.hput_eS K_FD (ZO_fd fd) fd) (fd + 1) [] [] LX ltac:(lia)
                  ltac:(first [exact I| constructor| cbn; tauto])
                  ltac:(intros b x Hb; cbn in Hb; contradiction)) as R.
    assert (ES : forall X, sd_blocks (sd_h d X) ([] ++ d_blocks d) = sd_h d X) by (intros X; destruct d; reflexivity).
    rewrite ES in R. rewrite !set_nthN_set_nth. apply R; clear R.
    - rewrite HE. cbn. first [apply Permutation_refl| constructor].
    - intros; reflexivity.
    - unfold slot_rep. cbn.
      first [ (repeat split); first [reflexivity| lia| (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.NFD in *; lia)]].
    - first [ (intros LP; cbn in LP; discriminate LP)].
    - intros _ j Hj NE HN NF. pose proof (DW (N.of_nat j) ltac:(lia)) as D. rewrite !nthN_nth, Nat2N.id in D.
      apply (D HN). intros (fd' & E). apply NF. split; [exists fd; first [reflexivity| (cbn; reflexivity)]| exists fd'; exact E].
    - first [exact I| (cbn; exact I)| (cbn; tauto)].
    - first [LibRepP.btn| (cbn; exact I)| (intros LP; cbn in LP; discriminate LP)].
    - first [exact I| (cbn; exact I)].
  Qed.

                                                                                                                      
                                                                             
  Lemma pendF_kill_gen : forall (entry kst : Z) (KF : DS -> DS -> Prop) (act : DS -> Monad.M PState (unit * DS)) fd F d i pv',
    (forall dc dk, KF dc dk -> d_h dk = d_h dc) ->
    (forall LA HA, kill_stmtPS (librepPat srep_def srep_inf trep tfp LA HA) hpP entry kst KF act pv' F i d) ->
    kill_stmtPS (librepPendF fd) hpP entry kst KF act pv' F i d.
  Proof.
    intros entry kst KF act fd F d i pv' KFH KX. unfold kill_stmtPS.
    intros s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK MK DINV SPR SP16 Egp Etp RA2 Ea0 FRM HLOC HLOC2.
    destruct MK as (V & REL & WF & CH & SCR & HP & BRK & LRP & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SBUF & MEMI & ST & AUX).
    destruct LRP as ((HA & LX) & DW).
    assert (MKc : MemInvSKc (librepPat srep_def srep_inf trep tfp LA HA) hpP F i pv' d s m c LA LBL).
    { unfold MemInvSKc. repeat (split; [first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact BRK| exact (conj eq_refl LX)
                                         | exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR
                                         | exact SYS| exact SBUF| exact MEMI| exact ST]|]). exact AUX. }
    pose proof (KX LA HA) as KSt. unfold kill_stmtPS in KSt.
    eapply implM_mono.
    { eapply (KSt s); first [exact AOK| exact MKc| exact DINV| exact SPR| exact SP16| exact Egp| exact Etp| exact RA2| exact Ea0| exact FRM| exact HLOC| exact HLOC2]. }
    cbv beta. intros [[] dk] st2 ms2 PO.
    unfold kill_postPS in PO. cbn [snd] in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
    pose proof MIc2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & UP2 & UR2 & SYS2 & SBUF2 & MEMI2 & ST2 & AUX2).
    destruct LR2 as [-> LX2].
    assert (DKH : d_h dk = set_nthN i (d_h d) h_empty) by (rewrite (KFH _ _ KF2); reflexivity).
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR2, fc2, m2.
    split; [reflexivity|]. split; [exact FRM2|].
    split.
    { cbn [snd]. exists LA, LBL2.
      do 7 (split; [first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact BRK2]|]).
      split; [| repeat (split; [first [exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'| exact ERR2| exact UP2| exact UR2
                                          | exact SYS2| exact SBUF2| exact MEMI2| exact ST2]|]); exact AUX2].
      split; [exists HA; exact LX2|].
      rewrite DKH.
      first [ exact (dwF_clear_wk (d_h d) _ i (fd + 1) DW)
            | (intros j Hj HN HF E;
               destruct (N.eq_dec j i) as [->|NE];
               [ apply HN; rewrite nthN_nth, set_nthN_set_nth; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLP.hp_nth_set_nth_empty
               | assert (NE' : N.to_nat j <> N.to_nat i) by (intro X; apply NE; apply N2Nat.inj; exact X);
                 rewrite nthN_nth, set_nthN_set_nth, nth_set_nth_other in HN by exact NE';
                 rewrite nthN_nth, set_nthN_set_nth, nth_set_nth_other in HF by exact NE';
                 apply (DW j Hj); [rewrite nthN_nth; exact HN|rewrite nthN_nth; exact HF|];
                 rewrite <- E; rewrite ?nthN_nth, ?set_nthN_set_nth, ?nth_set_nth_other by exact NE'; reflexivity ])
            | (intros j Hj HN E;
               destruct (N.eq_dec j i) as [->|NE];
               [ apply HN; rewrite nthN_nth, set_nthN_set_nth; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLP.hp_nth_set_nth_empty
               | assert (NE' : N.to_nat j <> N.to_nat i) by (intro X; apply NE; apply N2Nat.inj; exact X);
                 rewrite nthN_nth, set_nthN_set_nth, nth_set_nth_other in HN by exact NE';
                 apply (DW j Hj); [rewrite nthN_nth; exact HN|];
                 rewrite <- E; rewrite ?nthN_nth, ?set_nthN_set_nth, ?nth_set_nth_other by exact NE'; reflexivity ]) ]. }
    split; [exact PR2|]. split; [exact PA2|]. split; [exact STK2|]. split; [exact DINV2|]. split; [exact KF2|]. exact WMk.
  Qed.

  Lemma pendF_kill : forall fd, KILL_S_stmt zkill_def zkill_inf zkill_gz (librepPendF fd) hpP.
  Proof.
    intros fd F d i pv'. unfold kill_stmtS.
    destruct (h_p (nthN i (d_h d) h_empty)) as [[bs|bs|z ds|z st|g'|fd']|] eqn:EP; try exact I.
    - apply pendF_kill_gen.
      + intros dc dk KF0. pose proof (kf_eq _ _ KF0) as E. rewrite E; reflexivity.
      + intros LA HA. apply (AM_KILL_DEFX F d i z ds pv'). exact EP.
    - apply pendF_kill_gen.
      + intros dc dk KF0. pose proof (kf_eq _ _ KF0) as E. rewrite E; reflexivity.
      + intros LA HA. apply (AM_KILL_INFX F d i z st pv'). exact EP.
    - apply pendF_kill_gen.
      + intros dc dk KF0. pose proof (kg_eq _ _ KF0) as E. rewrite E; reflexivity.
      + intros LA HA. apply (AM_KILL_GZX F d i g' pv'). exact EP.
  Qed.

                                                                                                                    
  Theorem pend_laws_librepPendF : pend_laws_librepPendF_stmt.
  Proof using rc zkill_def zkill_inf zkill_gz srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp
              srep_def_map srep_inf_map AM_KILL_DEFX AM_KILL_INFX AM_KILL_GZX.
    unfold pend_laws_librepPendF_stmt. intros fd FR FW. constructor.
    - first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.NFD in FR; lia)].
    - intros m m' d ps LA LBL H AG AB. exact (librepPendF_frame fd m m' d ps LA LBL H AG AB).
    - intros m d d' ps LA LBL H Eh Et Eb Ea. exact (librepPendF_vm fd m d d' ps LA LBL H Eh Et Eb Ea).
    - exact (librepPendF_kinds fd).
    - intros m d ps LA LBL i H KN. exact (librepPendF_clear fd m d ps LA LBL i H KN).
    - exact (pendF_kill fd).
    - intros m d ps LA LBL i H Hi HE. exact (librepPendF_file fd m d ps LA LBL i FR FW H Hi HE).
  Qed.
End HputLFS.
