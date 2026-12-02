(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocTree. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMalloc_ifaceP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU ZtInvGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.                                                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.                                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsCFrame.                                               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.                                                  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillPendS ZKillPendCS ZKillPendGzS.                                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS GzCloseRunNoWf.                                                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseHinvP.                                                             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.                                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.                                                  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU.                                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import hput_siteSU.                          

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section PendGzSU.
  Context {rc : runConstT}.
                                                                     
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
                                                                                    
  Variable GZCLOSE_STACK_SU : Z.

                                                        
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trep m t' LA HA.
  Hypothesis tfp_t : forall t t' LA HA a, zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> tfp t' LA HA a -> tfp t LA HA a.

                                                                                                                          
                                                                                    
  Hypothesis AM_KILL_DEFSU : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtSUx srep_def srep_inf trep tfp SU_DEFLATE_END (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_defP z ds) pv F i d.
  Hypothesis AM_KILL_INFSU : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtSUx srep_def srep_inf trep tfp SU_INFLATE_END (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_infP z st) pv F i d.
  Hypothesis AM_KILL_GZSU : forall F d i g pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      forall LA HA, kill_stmtPSU (librepPat srep_def srep_inf trep tfp LA HA) hpP SU_GZCLOSE GZCLOSE_STACK_SU kill_frame_gz
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gzP g) pv F i d.

                                                                                                                         
  Hypothesis GZ_RUN_NOWF : GzCloseRunNoWf.gzclose_run_nowf_stmt.

                                                                            
  Definition librepPendGz (g : GzStateS.gzst) (pv : Z) (nb : list (N * (bptr * Z)))
      (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) : Prop :=
    exists (NL LBL0 : list block) (bl0 : list (N * (bptr * Z))) (HA : Z -> option Z),
      LBL = NL ++ LBL0 /\ lbl_rel nb NL /\ d_blocks d = nb ++ bl0
      /\ librepPx srep_def srep_inf trep tfp m (sd_blocks d bl0) ps LA LBL0 HA
      /\ Permutation (map fst nb) (GzStateS.gz_blks g)
      /\ (forall b x, In b (map fst nb) -> In x bl0 -> fst x <> b)
      /\ 0 < pv < 2^64
      /\ GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
           m (bmap (nb ++ bl0) (NL ++ LBL0)) pv g
      /\ (forall a, GzStateP.gzfp (bmap (nb ++ bl0) (NL ++ LBL0)) pv g a -> ~ (PDSL_STATICS <= a < PDSL_STATICS + 88))
      /\ (forall a, fp_strm pv a -> tfp (d_t d) LA HA a -> False)
      /\ (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv).

                                                                                                                           
                                                                                                                           
                                                                                                                         
                                   
  Lemma pend_intro_gzSU : forall m m' (d d' : DS) ps LA LBL HA (g : GzStateS.gzst) pv (nb : list (N * (bptr * Z))) (NL : list block),
    librepPx srep_def srep_inf trep tfp m d ps LA LBL HA ->
    (forall a, lib_fp tfp d ps LA LBL HA a -> m' (wa a) = m (wa a)) ->
    lbl_rel nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
    Permutation (map fst nb) (GzStateS.gz_blks g) -> 0 < pv < 2^64 ->
    GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
      m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) pv g ->
    (forall a, GzStateP.gzfp (bmap (nb ++ d_blocks d) (NL ++ LBL)) pv g a -> ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
    (forall a, fp_strm pv a -> tfp (d_t d) LA HA a -> False) ->
    (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv) ->
    d_h d' = d_h d -> d_blocks d' = nb ++ d_blocks d ->
    (exists sy er, d_t d' = zt_set_errno (zt_set_sys (d_t d) sy) er /\ - 2 ^ 31 <= er < 2 ^ 31) ->
    librepPendGz g pv nb m' d' ps LA (NL ++ LBL).
  Proof using srep_def_frame srep_inf_frame trep_frame trep_t tfp_t.
    intros m m' d d' ps LA LBL HA g pv nb NL LX AG LRn FRS PM PVR GI GS TA DW Eh Eb (sy & er & Et & HE).
    pose proof (lrx_frame_fine srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame m m' d ps LA LBL HA LX AG) as LX'.
                                                                         
    assert (TT : forall t s e, zt_win (zt_set_errno (zt_set_sys t s) e) = zt_win t /\ zt_ihdr (zt_set_errno (zt_set_sys t s) e) = zt_ihdr t
                               /\ zt_heads (zt_set_errno (zt_set_sys t s) e) = zt_heads t
                               /\ zt_ibufs (zt_set_errno (zt_set_sys t s) e) = zt_ibufs t)
      by (intros t s e; destruct t; repeat split).
    destruct (TT (d_t d) sy er) as (Ew & Ei & Ehd & Eib).
    assert (ZI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv (sd_blocks d' (d_blocks d))).
    { pose proof (lux_ztinv srep_def srep_inf trep tfp m' d ps LA LBL HA LX') as Z0.
      destruct d as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?]; destruct d'; cbn in Eh, Et |- *; subst.
       
      destruct Z0 as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & _).
      exact (conj Z1 (conj Z2 (conj Z3 (conj Z4 (conj Z5 (conj Z6 (conj Z7 (conj Z8 (conj Z9 (conj Z10 (conj Z11
        (conj Z12 HE)))))))))))). }
    assert (LXc : librepPx srep_def srep_inf trep tfp m' (sd_blocks d' (d_blocks d)) ps LA LBL HA).
    { eapply (lrx_t srep_def srep_inf trep tfp trep_t tfp_t m' d (sd_blocks d' (d_blocks d)) ps LA LBL HA LX');
        [destruct d'; cbn in *; exact Eh| destruct d'; reflexivity| | | | | exact ZI];
        destruct d'; cbn in Et |- *; rewrite Et; assumption. }
    exists NL, LBL, (d_blocks d), HA. split; [reflexivity|]. split; [exact LRn|]. split; [exact Eb|].
    split; [exact LXc|]. split; [exact PM|]. split; [exact FRS|]. split; [exact PVR|]. split; [exact GI|]. split; [exact GS|].
    split.
    - intros a Ha Ht. apply (TA a Ha). eapply tfp_t; [| | | | exact Ht]; rewrite Et; assumption.
    - rewrite Eh. exact DW.
  Qed.

                                                                                                                           
  Lemma pend_tfp_apart_gzSU : forall m d ps LA LBL HA pv, librepPx srep_def srep_inf trep tfp m d ps LA LBL HA ->
    (forall a, fp_strm pv a -> ~ ihdr_range a /\ ~ in_block (lib_arena LA) a) ->
    forall a, fp_strm pv a -> tfp (d_t d) LA HA a -> False.
  Proof using trep_fp.
    intros m d ps LA LBL HA pv LX AP a Ha Ht. destruct (AP a Ha) as [N1 N2].
    destruct (trep_fp m (d_t d) LA HA a (lux_trep LX) Ht) as [H|H]; [exact (N1 H)| exact (N2 H)].
  Qed.

                                                                                                  
  Lemma pgz_slot_rep : forall m L HA LA pv (g : GzStateS.gzst) n, 0 < pv < 2^64 ->
    GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L pv g ->
    (forall a, GzStateP.gzfp L pv g a -> ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
    slot_rep srep_def srep_inf m L HA LA pv (hput_eS K_GZ (ZO_gz g) n).
  Proof using.
    intros m L HA LA pv g n PVR GI GS. unfold slot_rep, hput_eS. cbn [h_kind h_p].
    split; [reflexivity|]. split; [cbn; lia|]. split; assumption.
  Qed.
  Lemma pgz_of_slot_rep : forall m L HA LA pv (g : GzStateS.gzst) n,
    slot_rep srep_def srep_inf m L HA LA pv (hput_eS K_GZ (ZO_gz g) n) ->
    GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L pv g
    /\ (forall a, GzStateP.gzfp L pv g a -> ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
  Proof using. intros m L HA LA pv g n (_ & _ & R). exact R. Qed.

                                               
  Lemma pendgz_frame : forall g pv nb m m' d ps LA LBL, librepPendGz g pv nb m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    librepPendGz g pv nb m' d ps LA LBL.
  Proof using srep_def_frame srep_inf_frame trep_frame trep_fp.
    intros g pv nb m m' d ps LA LBL (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & PM & FRS & PVR & GI & GS & TA & DW) AG.
    exists NL, LBL0, bl0, HA. split; [reflexivity|]. split; [exact LRn|]. split; [exact EB|].
    split.
    { eapply (lrx_frame srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame trep_fp); [exact LX|].
      intros a Ha. apply AG. destruct Ha as [(b & Hb & R)|Ha]; [left; exists b; split; [apply in_or_app; right; exact Hb| exact R]| right; exact Ha]. }
    split; [exact PM|]. split; [exact FRS|]. split; [exact PVR|].
    pose proof (slot_rep_frame srep_def srep_inf srep_def_frame srep_inf_frame m m' (bmap (nb ++ bl0) (NL ++ LBL0)) HA LA pv
                  (hput_eS K_GZ (ZO_gz g) 0) (pgz_slot_rep m _ HA LA pv g 0 PVR GI GS)) as SR'.
    destruct (pgz_of_slot_rep m' _ HA LA pv g 0 (SR' ltac:(intros a Ha; apply AG; left; exact (fp_blks_in_block _ _ _ a Ha))))
      as [GI' GS'].
    split; [exact GI'|]. split; [exact GS'|]. split; [exact TA| exact DW].
  Qed.

                                         
  Lemma pendgz_vm : forall g pv nb m d d' ps LA LBL, librepPendGz g pv nb m d ps LA LBL ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librepPendGz g pv nb m d' ps LA LBL.
  Proof using.
    intros g pv nb m d d' ps LA LBL (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & PM & FRS & PVR & GI & GS & TA & DW) Eh Et Eb Ea.
    exists NL, LBL0, bl0, HA. split; [reflexivity|]. split; [exact LRn|]. split; [rewrite Eb; exact EB|].
    split. { eapply (lrx_vm srep_def srep_inf trep tfp); [exact LX| | |]; destruct d, d'; cbn in *; congruence. }
    split; [exact PM|]. split; [exact FRS|]. split; [exact PVR|]. split; [exact GI|]. split; [exact GS|].
    split; [rewrite Et; exact TA| rewrite Eh; exact DW].
  Qed.

                                                                                                                         
                                                                                       
  Lemma pendgz_kinds : forall g pv nb,
    LR_KINDS_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC (librepPendGz g pv nb)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP.
  Proof using.
    intros g pv nb m d ps LA LBL (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & PM & FRS & PVR & GI & GS & TA & DW).
    destruct (lr_kinds_ok srep_def srep_inf trep tfp m (sd_blocks d bl0) ps LA LBL0 (ex_intro _ HA LX)) as (K1 & K2 & K3).
    split; [exact K1|]. split; [| exact K3].
    intros i g' Hi Hg. pose proof (K2 i g' Hi Hg) as G0. cbn [d_blocks sd_blocks] in G0.
    rewrite EB. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.gz_handle_invC_map; [exact G0|].
    intros b Hb. apply (bmap_app_new nb NL bl0 LBL0 b LRn). intros Hn.
    pose proof (lux_perm LX) as PMX. cbn [d_blocks sd_blocks] in PMX.
    assert (Hb' : In b (obj_blks (h_p (nth (N.to_nat i) (d_h (sd_blocks d bl0)) h_empty))))
      by (cbn [d_h sd_blocks]; rewrite <- nthN_nth, Hg; exact Hb).
    destruct (proj1 (in_map_iff fst bl0 b) (slot_ids_in _ _ _ _ PMX Hb')) as (x & Ex & Hx).
    exact (FRS b x Hn Hx Ex).
  Qed.

                                                       
  Lemma pendgz_clear : forall g pv nb m d ps LA LBL i, librepPendGz g pv nb m d ps LA LBL ->
    kill_noneS (h_p (nthN i (d_h d) h_empty)) = true -> librepPendGz g pv nb m (hclr i d) (set_nthN i ps 0) LA LBL.
  Proof using.
    intros g pv nb m d ps LA LBL i (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & PM & FRS & PVR & GI & GS & TA & DW) NK.
    assert (NP : lib_payload (h_p (nth (N.to_nat i) (d_h (sd_blocks d bl0)) h_empty)) = false).
    { cbn [d_h sd_blocks]. rewrite <- nthN_nth. revert NK. destruct (h_p (nthN i (d_h d) h_empty)) as [[]|]; cbn; congruence. }
    exists NL, LBL0, bl0, HA. split; [reflexivity|]. split; [exact LRn|]. split; [exact EB|].
    split.
    { pose proof (lrx_clear srep_def srep_inf trep tfp m (sd_blocks d bl0) ps LA LBL0 HA (N.to_nat i) LX NP) as X.
      rewrite N2Nat.id in X. rewrite set_nthN_set_nth. destruct d; exact X. }
    split; [exact PM|]. split; [exact FRS|]. split; [exact PVR|]. split; [exact GI|]. split; [exact GS|]. split; [exact TA|].
    intros j Hj HN.
    assert (E : d_h (hclr i d) = set_nth (N.to_nat i) (d_h d) h_empty) by (unfold hclr; rewrite <- set_nthN_set_nth; reflexivity).
    rewrite E in HN. rewrite set_nthN_set_nth.
    destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE].
    - exfalso. apply HN. destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d))) as [L|L];
        [rewrite nth_set_nth_same by exact L; reflexivity| rewrite nth_overflow by (rewrite length_set_nth; exact L); reflexivity].
    - rewrite nth_set_nth_other in HN by exact NE. rewrite nth_set_nth_other by exact NE. exact (DW j Hj HN).
  Qed.

                                                                                                                            
                                                                                           
  Lemma pendgz_file : forall g pv nb n m d ps LA LBL i, ZtInvGzU.gz_mode_n g n ->
    librepPendGz g pv nb m d ps LA LBL -> (i < 16)%N -> nthN i (d_h d) h_empty = h_empty ->
    librepP srep_def srep_inf trep tfp m (sd_h d (set_nthN i (d_h d) (hput_eS K_GZ (ZO_gz g) n))) (set_nthN i ps pv) LA LBL.
  Proof using srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame.
    intros g pv nb n m d ps LA LBL i M (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & PM & FRS & PVR & GI & GS & TA & DW) Hi HE.
    exists HA. rewrite nthN_nth in HE.
    set (dc := sd_blocks d bl0).
    assert (HEc : nth (N.to_nat i) (d_h dc) h_empty = h_empty) by exact HE.
    pose proof (lu_replace srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame
                  m m dc ps LA LBL0 HA (N.to_nat i) (hput_eS K_GZ (ZO_gz g) n) pv nb NL LX ltac:(lia) LRn FRS) as X.
    rewrite HEc in X. cbn [h_p obj_blks hput_eS app] in X.
    specialize (X ltac:(rewrite app_nil_r; exact PM) ltac:(intros; reflexivity)
                  (pgz_slot_rep m _ HA LA pv g n PVR GI GS) ltac:(intros _ a Ha Ht; exact (TA a Ha Ht))
                  ltac:(intros _ j Hj _ HN; exact (DW j Hj HN))
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.zt_slot_ok_of_gz (d_t dc) (hput_eS K_GZ (ZO_gz g) n) g eq_refl M)
                  I I).
    replace (sd_blocks (sd_h dc (set_nth (N.to_nat i) (d_h dc) (hput_eS K_GZ (ZO_gz g) n))) (nb ++ d_blocks dc))
      with (sd_h d (set_nthN i (d_h d) (hput_eS K_GZ (ZO_gz g) n))) in X
      by (unfold dc; destruct d; cbn in EB |- *; subst; rewrite set_nthN_set_nth; reflexivity).
    rewrite !set_nthN_set_nth in X |- *.
    first [exact X | (replace (set_nthN i ps pv) with (set_nth (N.to_nat i) ps pv) by (symmetry; apply set_nthN_set_nth); exact X)
          | (unfold set_nthN; exact X)].
  Qed.

                                                                           
                                                                                                                       
                                                                                                                    
                                                                                
                                                                           
  #[local] Abbreviation addnb := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.addnb.
  #[local] Abbreviation liftnb := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.liftnb.

  Definition ctx_nlSU (F : actxSU) (NL : list block) : actxSU :=
    ACTXSU (ac_sp F) (ac_gp F) (ac_buf F) (ac_lb F ++ NL) (ac_pay F) (ac_cfg F) (ac_lo F) (ac_ab F) (ac_k F).
  Lemma ctx_nl_okSU : forall F NL, suactx_ok F -> suactx_ok (ctx_nlSU F NL).
  Proof using.
    intros F NL (H1 & H2 & H3 & H4 & H5 & H6 & H7). unfold suactx_ok, ctx_nlSU; cbn [ac_sp ac_lo ac_ab ac_buf ac_lb ac_k ac_cfg].
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj (in_or_app _ _ _ (or_introl H6)) H7)))))).
  Qed.
  Lemma presSU_nlSU : forall F NL W m m', presSU (ctx_nlSU F NL) W m m' -> presSU F W m m'.
  Proof using.
    intros F NL W m m' PR a Ha HC. apply PR; [exact Ha|]. unfold pclientSU, ctx_nlSU in *. cbn [ac_sp ac_lb] in *.
    destruct HC as [HC|[(b & Hb & Rb)|HC]];
      [left; exact HC| right; left; exists b; split; [apply in_or_app; left; exact Hb| exact Rb]| right; right; exact HC].
  Qed.
  Lemma addnb_sdbSU : forall nb (d : DS) bl, d_blocks d = nb ++ bl -> addnb nb (sd_blocks d bl) = d.
  Proof using. intros nb d bl E. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.addnb. destruct d; cbn in *. rewrite E. reflexivity. Qed.
  Lemma sdb_addnb_backSU : forall nb (dk : DS), sd_blocks (addnb nb dk) (d_blocks dk) = dk.
  Proof using. intros nb dk. destruct dk; reflexivity. Qed.
  Lemma dinv_blocksSU : forall (d : DS) bl, dinv d -> ids_ok bl (d_alloc_n d) -> dinv (sd_blocks d bl).
  Proof using. intros d bl [W L A H0 B I] IO. constructor; cbn; try assumption. destruct W; constructor; cbn; assumption. Qed.
  Lemma ids_ok_addnbSU : forall (nb X Y : list (N * (bptr * Z))) n, ids_ok (nb ++ Y) n -> ids_ok X n ->
    (forall b x, In b (map fst nb) -> In x X -> fst x <> b) -> ids_ok (nb ++ X) n.
  Proof using.
    intros nb X Y n [F1 N1] [F2 N2] FR. split.
    - apply Forall_app. split; [| exact F2]. apply Forall_app in F1. exact (proj1 F1).
    - rewrite map_app in N1 |- *. apply NoDup_app_remove_r in N1.
      assert (FR' : forall b, In b (map fst nb) -> In b (map fst X) -> False).
      { intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FR b x Hb Hx Ex). }
      clear FR. revert N1 N2 FR'. generalize (map fst X) as l2. generalize (map fst nb) as l1.
      intros l1 l2 Na Nb FR'. induction l1 as [| a l IH]; [exact Nb|]. inversion Na as [| ? ? Hn Na']; subst. cbn [app]. constructor.
      + intros Hin. apply in_app_or in Hin as [Hin | Hin]; [exact (Hn Hin)|]. exact (FR' a (or_introl eq_refl) Hin).
      + apply IH; [exact Na'|]. intros b Hb Hb'. exact (FR' b (or_intror Hb) Hb').
  Qed.
                                                                                                             
  Lemma bmap_app_inSU : forall nb NL X Y b, lbl_rel nb NL -> In b (map fst nb) -> bmap (nb ++ X) (NL ++ Y) b = bmap nb NL b.
  Proof using.
    induction nb as [|[i [p n]] nb IH]; intros [|blk NL] X Y b Hr Hin; cbn in Hr, Hin |- *; try contradiction.
    destruct (N.eqb_spec i b) as [->|NE]; [reflexivity|].
    apply IH; [tauto| destruct Hin as [E|Hin]; [exfalso; apply NE; exact E| exact Hin]].
  Qed.

                                                                                                                           
                                                                                                                          
  Lemma pend_kill_gen : forall (entry kst : Z) (KF : DS -> DS -> Prop) (act : DS -> Monad.M PState (unit * DS))
      (g : GzStateS.gzst) pv nb F (d : DS) i pv',
    (forall F0 (dc : DS) LA HA, d_h dc = d_h d ->
       kill_stmtPSU (librepPat srep_def srep_inf trep tfp LA HA) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP
         entry kst KF act pv' F0 i dc) ->
    (forall (dc : DS) m ps LA LBL HA s Q ms, librepPx srep_def srep_inf trep tfp m dc ps LA LBL HA -> d_h dc = d_h d -> dinv dc ->
       0 <= d_alloc_n dc < 2^31 -> Forall (fun b => Z.of_N b < d_alloc_n dc) (map fst nb) ->
       Forall (fun b => ~ In b (map fst nb)) (obj_blks (h_p (nthN i (d_h d) h_empty))) ->
       implM psegsUS (act (hclr i dc)) s Q ms ->
       implM psegsUS (act (addnb nb (hclr i dc))) s (fun r s' ms' => exists r0, r = liftnb nb r0 /\ Q r0 s' ms') ms) ->
    (forall dc dk, KF dc dk -> KF (addnb nb dc) (addnb nb dk)) ->
    (forall dc dk, KF dc dk -> incl (d_blocks dk) (d_blocks dc) /\ d_h dk = d_h dc /\ d_alloc_n dc <= d_alloc_n dk
                              /\ zt_win (d_t dk) = zt_win (d_t dc) /\ zt_ihdr (d_t dk) = zt_ihdr (d_t dc)
                              /\ zt_heads (d_t dk) = zt_heads (d_t dc) /\ zt_ibufs (d_t dk) = zt_ibufs (d_t dc)) ->
    kill_stmtPSU (librepPendGz g pv nb) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP entry kst KF act pv' F i d.
  Proof using srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp_t.
    intros entry kst KF act g pv nb F d i pv' KX TR KFA KFP. unfold kill_stmtPSU.
    intros s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK MK DINV SPR SP16 Egp Etp RA2 Ea0 FRM HLOC HLOC2.
    destruct MK as (V & REL & WF & CH & SCR & HP & BRK & LRP & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB
                    & MEMI & ST & AUX & C23).
    destruct LRP as (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & PM & FRS & PVR & GI & GS & TA & DW).
    set (dc := sd_blocks d bl0) in *.
    set (F' := ctx_nlSU F NL).
    assert (AOK' : suactx_ok F') by (apply ctx_nl_okSU; exact AOK).
    assert (HPK : RHEAP s (ac_lb F' ++ LA ++ LBL0) m).
    { eapply RHEAP_perm; [exact HP|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head.
      apply Permutation_app_swap_app. }
    assert (IO1 : ids_ok (nb ++ bl0) (d_alloc_n d)) by (rewrite <- EB; exact (di_ids _ DINV)).
    assert (IO0 : ids_ok bl0 (d_alloc_n d)).
    { destruct IO1 as [F1 N1]. split; [apply Forall_app in F1; exact (proj2 F1)|]. rewrite map_app in N1. exact (NoDup_app_remove_l _ _ N1). }
    assert (DINVc : dinv dc) by (apply dinv_blocksSU; [exact DINV| exact IO0]).
    assert (WFc : vm_wf dc) by (destruct WF; constructor; assumption).
    assert (ALN : 0 <= d_alloc_n d < 2^31) by (pose proof WF as W0; destruct W0; assumption).
    assert (NBI : Forall (fun b => Z.of_N b < d_alloc_n d) (map fst nb)).
    { destruct IO1 as [F1 _]. apply Forall_app in F1. apply Forall_map. exact (proj1 F1). }
    assert (MKc : MemInvSUKc (librepPat srep_def srep_inf trep tfp LA HA) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP
                    F' i pv' dc s m c LA LBL0).
    { repeat (split; [first [exact V| exact REL| exact WFc| exact CH| exact SCR| exact HPK| exact BRK| exact (conj eq_refl LX)
                             | exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR
                             | exact SYS| exact SB| exact MEMI| exact ST| exact AUX]|]). exact C23. }
                                                
    assert (FA : Forall (fun b' => ~ In b' (map fst nb)) (obj_blks (h_p (nthN i (d_h d) h_empty)))).
    { apply Forall_forall. intros b' Hb Hn. pose proof (lux_perm LX) as PMX.
      assert (Hb' : In b' (obj_blks (h_p (nth (N.to_nat i) (d_h dc) h_empty)))) by (change (d_h dc) with (d_h d); rewrite <- nthN_nth; exact Hb).
      destruct (proj1 (in_map_iff fst bl0 b') (slot_ids_in _ _ _ _ PMX Hb')) as (x & Ex & Hx).
      exact (FRS b' x Hn Hx Ex). }
    assert (ED : hclr i d = addnb nb (hclr i dc)).
    { rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.hclr_addnb. f_equal. symmetry. apply addnb_sdbSU. exact EB. }
    rewrite ED.
    pose proof (KX F' dc LA HA eq_refl) as KSt. unfold kill_stmtPSU in KSt.
    eapply implM_mono.
    { eapply (TR dc m (set_nthN i (pws c) pv') LA LBL0 HA); [exact LX| reflexivity| exact DINVc| exact ALN| exact NBI| exact FA|].
      eapply (KSt s); first [exact AOK'| exact MKc| exact DINVc| exact SPR| exact SP16| exact Egp| exact Etp| exact RA2| exact Ea0| exact FRM| exact HLOC| exact HLOC2]. }
    cbv beta. intros [[] dk] st2 ms2 (r0 & Er & PO). destruct r0 as [[] dk0].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.liftnb in Er. cbn [fst snd] in Er. injection Er as Edk. subst dk.
    unfold kill_postPSU in PO. cbn [snd] in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2
                    & STK2 & DINV2 & KF2 & WMk).
    destruct MIc2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3'
                      & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & C232).
    destruct LR2 as [-> LX2].
    destruct (KFP _ _ KF2) as (DKB & DKH & DKN & DKw & DKi & DKhd & DKib).
                                                                                                      
    assert (AGR : forall a, fp_blks (bmap (nb ++ bl0) (NL ++ LBL0)) (GzStateS.gz_blks g) a -> m2 (wa a) = m (wa a)).
    { intros a (b' & k & Hb & Ek & Ra).
      assert (Hn : In b' (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]).
      rewrite (bmap_app_inSU nb NL bl0 LBL0 b' LRn Hn) in Ek. pose proof (bmap_In _ _ _ _ Ek) as Hk.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                    ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Hk)) as RR.
      unfold rblock_range in RR.
      refine (proj1 (PR2 a ltac:(lia) _)). unfold pclientSU. right. left. exists k.
      split; [change (ac_lb F') with (ac_lb F ++ NL); apply in_or_app; right; exact Hk| lia]. }
    pose proof (slot_rep_frame srep_def srep_inf srep_def_frame srep_inf_frame m m2 (bmap (nb ++ bl0) (NL ++ LBL0)) HA LA pv
                  (hput_eS K_GZ (ZO_gz g) 0) (pgz_slot_rep m _ HA LA pv g 0 PVR GI GS) AGR) as SR1.
    pose proof (slot_rep_map srep_def srep_inf srep_def_map srep_inf_map m2 (bmap (nb ++ bl0) (NL ++ LBL0))
                  (bmap (nb ++ d_blocks dk0) (NL ++ LBL2)) HA LA pv (hput_eS K_GZ (ZO_gz g) 0) SR1) as SR2.
    destruct (pgz_of_slot_rep m2 _ HA LA pv g 0 (SR2 ltac:(intros b' Hb; cbn [h_p obj_blks hput_eS] in Hb;
               assert (Hn : In b' (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]);
               rewrite (bmap_app_inSU nb NL _ _ b' LRn Hn), (bmap_app_inSU nb NL _ _ b' LRn Hn); reflexivity)))
      as [GI2 GS2].
    assert (DINVk : dinv (addnb nb dk0)).
    { apply dinv_blocksSU; [exact DINV2|]. pose proof (di_ids _ DINV2) as IOk.
      apply (ids_ok_addnbSU nb (d_blocks dk0) bl0 (d_alloc_n dk0) (ids_ok_mono _ _ _ IO1 DKN) IOk).
      intros b' x Hb Hx. exact (FRS b' x Hb (DKB x Hx)). }
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR2, fc2, m2.
    split; [reflexivity|]. split; [exact FRM2|].
    split.
    { cbn [snd]. exists LA, (NL ++ LBL2).
      assert (WFk : vm_wf (addnb nb dk0)) by (destruct WF2; constructor; assumption).
      do 5 (split; [first [exact V2| exact REL2| exact WFk| exact CH2| exact SCR2]|]).
      split.
      { eapply RHEAP_perm; [exact HP2|]. change (ac_lb F') with (ac_lb F ++ NL). rewrite <- app_assoc. apply Permutation_app_head.
        apply Permutation_app_swap_app. }
      split; [exact BRK2|].
      split; [| repeat (split; [first [exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'| exact ERR2
                                       | exact UP2| exact UR2| exact SYS2| exact SB2| exact MEMI2| exact ST2| exact AUX2]|]); exact C232].
      exists NL, LBL2, (d_blocks dk0), HA. split; [reflexivity|]. split; [exact LRn|].
      split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.d_blocks_addnb|].
      split; [rewrite sdb_addnb_backSU; exact LX2|]. split; [exact PM|].
      split; [intros b' x Hb Hx; exact (FRS b' x Hb (DKB x Hx))|]. split; [exact PVR|]. split; [exact GI2|]. split; [exact GS2|].
      split.
      - intros a Ha Ht. apply (TA a Ha). eapply tfp_t; [exact DKw| exact DKi| exact DKhd| exact DKib| exact Ht].
      - intros j Hj HN. change (d_h (addnb nb dk0)) with (d_h dk0) in HN. rewrite DKH in HN.
        change (d_h (hclr i dc)) with (set_nthN i (d_h d) h_empty) in HN. rewrite set_nthN_set_nth in HN.
        destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE].
        + exfalso. apply HN. destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d))) as [L|L];
            [rewrite nth_set_nth_same by exact L; reflexivity| rewrite nth_overflow by (rewrite length_set_nth; exact L); reflexivity].
        + rewrite nth_set_nth_other in HN by exact NE. intros E. apply (DW j Hj HN).
          rewrite set_nthN_set_nth, nth_set_nth_other by exact NE. exact E. }
    split; [exact (presSU_nlSU F NL _ m m2 PR2)|]. split; [exact PA2|]. split; [exact STK2|]. split; [exact DINVk|].
    split; [exact (KFA _ _ KF2)|].
    intros a Ha HB HW. apply (WMk a Ha); [| exact HW]. change (ac_lb F') with (ac_lb F ++ NL).
    destruct HB as (b' & Hb & Rb). exists b'. split; [| exact Rb].
    apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; apply in_or_app; left; exact Hb| right; exact Hb].
  Qed.

                                                                                                                           
  Lemma pend_kill_defSU : forall (g : GzStateS.gzst) pv nb F d i z ds pv', h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtPSU (librepPendGz g pv nb) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP SU_DEFLATE_END KILL_STACK_SU
        kill_frame (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_defP z ds) pv' F i d.
  Proof using srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp_t AM_KILL_DEFSU.
    intros g pv nb F d i z ds pv' EP. apply pend_kill_gen.
    - intros F0 dc LA HA Eh. assert (EP' : h_p (nthN i (d_h dc) h_empty) = Some (ZO_def z ds)) by (rewrite Eh; exact EP).
      exact (AM_KILL_DEFSU F0 dc i z ds pv' EP' LA HA).
    - intros dc m ps LA LBL HA s Q ms _ _ _ _ _ FA IM. rewrite EP in FA. cbn [obj_blks] in FA.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.implM_addnbT nb psegsUS _ _ s Q ms
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendCS.zkillD_def_pend_okT nb z ds FA) IM).
    - intros dc dk KF. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.kill_frame_addnb nb dc dk KF).
    - intros dc dk KF. split; [exact (kf_sub _ _ KF)|]. rewrite (kf_eq _ _ KF). cbn. repeat split; try reflexivity; try lia.
  Qed.
  Lemma pend_kill_infSU : forall (g : GzStateS.gzst) pv nb F d i z st pv', h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtPSU (librepPendGz g pv nb) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP SU_INFLATE_END KILL_STACK_SU
        kill_frame (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_infP z st) pv' F i d.
  Proof using srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp_t AM_KILL_INFSU.
    intros g pv nb F d i z st pv' EP. apply pend_kill_gen.
    - intros F0 dc LA HA Eh. assert (EP' : h_p (nthN i (d_h dc) h_empty) = Some (ZO_inf z st)) by (rewrite Eh; exact EP).
      exact (AM_KILL_INFSU F0 dc i z st pv' EP' LA HA).
    - intros dc m ps LA LBL HA s Q ms _ _ _ _ _ FA IM. rewrite EP in FA. cbn [obj_blks] in FA.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.implM_addnbT nb psegsUS _ _ s Q ms
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendCS.zkillD_inf_pend_okT nb z st FA) IM).
    - intros dc dk KF. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.kill_frame_addnb nb dc dk KF).
    - intros dc dk KF. split; [exact (kf_sub _ _ KF)|]. rewrite (kf_eq _ _ KF). cbn. repeat split; try reflexivity; try lia.
  Qed.

                                                                    
  Lemma NoDup_flat_map_inSU: forall {A B} (f : A -> list B) (l : list A) x, List.NoDup (flat_map f l) -> In x l -> List.NoDup (f x).
  Proof using.
    intros A B f l x. induction l as [|a l IH]; intros ND Hin; [destruct Hin|]. cbn in ND.
    destruct Hin as [<-|H]; [exact (NoDup_app_remove_r _ _ ND)| exact (IH (NoDup_app_remove_l _ _ ND) H)].
  Qed.
                                                                                                                             
                                                                                    
  Lemma gzclose_ok_slotSU : forall m (dc : DS) ps LA LBL HA i (g' : GzStateS.gzst),
    librepPx srep_def srep_inf trep tfp m dc ps LA LBL HA -> dinv dc ->
    h_p (nthN i (d_h dc) h_empty) = Some (ZO_gz g') -> GzCloseRunS.gzclose_ok g'.
  Proof using.
    intros m dc ps LA LBL HA i g' LX DI EP.
    assert (Hi : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [H|H]; [exact H|]. exfalso.
      rewrite nthN_nth, nth_overflow in EP by (rewrite (lux_h16 LX); exact H). discriminate EP. }
    pose proof (lux_slot_rep LX (N.to_nat i) Hi) as SR. pose proof EP as EP'. rewrite nthN_nth in EP'.
    unfold slot_rep in SR. rewrite EP' in SR. destruct SR as (_ & _ & GI & _).
    assert (ND : List.NoDup (GzStateS.gz_blks g')).
    { pose proof (lux_perm LX) as PMX. destruct (di_ids _ DI) as [_ NDb].
      pose proof (Permutation_NoDup PMX NDb) as NDs. unfold slots_blks in NDs.
      pose proof (NoDup_flat_map_inSU(fun e => obj_blks (h_p e)) (d_h dc) _ NDs
                    (nth_In (d_h dc) h_empty ltac:(rewrite (lux_h16 LX); exact Hi))) as X.
      cbn beta in X. rewrite EP' in X. exact X. }
    exact (GzCloseHinvP.gz_hinv_closeok_of psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
             (fun _ _ _ _ H => proj1 H) (fun _ _ _ _ H => proj1 H) m _ _ g' GI ND).
  Qed.

                                                                                                                    
  Lemma pend_kill_gzSU : forall (g : GzStateS.gzst) pv nb F d i g' pv', h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g') ->
      kill_stmtPSU (librepPendGz g pv nb) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP SU_GZCLOSE GZCLOSE_STACK_SU
        kill_frame_gz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gzP g') pv' F i d.
  Proof using srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp_t AM_KILL_GZSU GZ_RUN_NOWF.
    intros g pv nb F d i g' pv' EP. apply pend_kill_gen.
    - intros F0 dc LA HA Eh. assert (EP' : h_p (nthN i (d_h dc) h_empty) = Some (ZO_gz g')) by (rewrite Eh; exact EP).
      exact (AM_KILL_GZSU F0 dc i g' pv' EP' LA HA).
    - intros dc m ps LA LBL HA s Q ms LX Eh DI ALN NBI FA IM. rewrite EP in FA. cbn [obj_blks] in FA.
      assert (EPc : h_p (nthN i (d_h dc) h_empty) = Some (ZO_gz g')) by (rewrite Eh; exact EP).
      pose proof (gzclose_ok_slotSU m dc ps LA LBL HA i g' LX DI EPc) as OK.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendGzS.implM_addnbT_on nb
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendGzS.gzP nb) psegsUS
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gzP g') (hclr i dc) s Q ms
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendGzS.zkillD_gz_pend_okT_on nb GZ_RUN_NOWF g' OK FA)
               (conj ALN NBI) IM).
    - intros dc dk KF. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.kill_frame_gz_addnb nb dc dk KF).
    - intros dc dk KF. destruct (kg_ticks _ _ KF) as [T1 _]. split; [exact (kg_sub _ _ KF)|].
      rewrite (kg_eq _ _ KF). cbn. destruct (d_t dc). cbn. repeat split; try reflexivity; try lia.
  Qed.

                                                                                     
  Theorem pend_laws_gzSU : forall (g : GzStateS.gzst) pv nb n, 0 < pv < 2^64 -> ZtInvGzU.gz_mode_n g n ->
    pend_lawsSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_defP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_infP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gzP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
      (librepP srep_def srep_inf trep tfp) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP GZCLOSE_STACK_SU
      (librepPendGz g pv nb) K_GZ (ZO_gz g) pv n.
  Proof using srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame trep_fp tfp_t AM_KILL_DEFSU AM_KILL_INFSU
              AM_KILL_GZSU GZ_RUN_NOWF.
    intros g pv nb n PVR M. constructor.
    - exact PVR.
    - intros m m' d ps LA LBL H AG _. exact (pendgz_frame g pv nb m m' d ps LA LBL H AG).
    - intros m d d' ps LA LBL H Eh Et Eb Ea. exact (pendgz_vm g pv nb m d d' ps LA LBL H Eh Et Eb Ea).
    - exact (pendgz_kinds g pv nb).
    - intros m d ps LA LBL i H NK. exact (pendgz_clear g pv nb m d ps LA LBL i H NK).
    - intros F d i pv'. unfold kill_stmtSU.
      destruct (h_p (nthN i (d_h d) h_empty)) as [[bs|bs|z ds|z st|g'|fd]|] eqn:EP; try exact I.
      + exact (pend_kill_defSU g pv nb F d i z ds pv' EP).
      + exact (pend_kill_infSU g pv nb F d i z st pv' EP).
      + exact (pend_kill_gzSU g pv nb F d i g' pv' EP).
    - intros m d ps LA LBL i H Hi HE. exact (pendgz_file g pv nb n m d ps LA LBL i M H Hi HE).
  Qed.
End PendGzSU.
