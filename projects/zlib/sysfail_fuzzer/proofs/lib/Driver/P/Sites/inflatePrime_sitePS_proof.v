(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require OIdef.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep SSpFrame RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmtDP ZiStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require P_fr_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres PA_supd.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_minv.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP.              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudKeepD.    
 
Module SLI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepU ZtKeepQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarrier.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import inflatePrime_sitePS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma nodup_app_ne {X Y} (f : X -> Y) : forall (A B : list X) x y, List.NoDup (map f (A ++ B)) -> In x A -> In y B -> f x <> f y.
Proof.
  induction A as [|a A IH]; cbn; intros B x y ND IA IB E; [contradiction|].
  inversion ND as [|z l NIN ND']; subst. destruct IA as [<-|IA].
  - apply NIN. rewrite map_app. apply in_or_app. right. rewrite E. apply in_map. exact IB.
  - exact (IH B x y ND' IA IB E).
Qed.

 
Lemma lrem_incl : forall b bl LBL k, LibBlkMap.lbl_rel bl LBL -> In k (LibBlkMap.lrem b bl LBL) -> In k LBL.
Proof.
  intros b bl LBL k Hr Hk. destruct (LibBlkMap.bmap bl LBL b) as [blk|] eqn:Hm.
  - apply (Permutation_in _ (LibBlkMap.lrem_perm b bl LBL blk Hr Hm)). right. exact Hk.
  - rewrite (LibBlkMap.lrem_none b bl LBL Hr Hm) in Hk. exact Hk.
Qed.
Lemma lrems_incl : forall F bl LBL k, LibBlkMap.lbl_rel bl LBL -> In k (LibBlkMap.lrems F bl LBL) -> In k LBL.
Proof.
  induction F as [|b F IH]; intros bl LBL k Hr Hk; cbn in Hk; [exact Hk|].
  apply (lrem_incl b bl LBL k Hr). exact (IH (LibBlkMap.brem b bl) (LibBlkMap.lrem b bl LBL) k (LibBlkMap.lrem_brem_rel b bl LBL Hr) Hk).
Qed.
Lemma lrem_nodup : forall b bl LBL, LibBlkMap.lbl_rel bl LBL -> List.NoDup LBL -> List.NoDup (LibBlkMap.lrem b bl LBL).
Proof.
  intros b bl LBL Hr ND. destruct (LibBlkMap.bmap bl LBL b) as [blk|] eqn:Hm.
  - pose proof (Permutation_NoDup (Permutation_sym (LibBlkMap.lrem_perm b bl LBL blk Hr Hm)) ND) as ND'.
    inversion ND' as [|x l _ ND'']; exact ND''.
  - rewrite (LibBlkMap.lrem_none b bl LBL Hr Hm). exact ND.
Qed.
Lemma lrems_excl : forall F bl LBL b blk, List.NoDup (map fst bl) -> LibBlkMap.lbl_rel bl LBL -> List.NoDup LBL -> In b F ->
  LibBlkMap.bmap bl LBL b = Some blk -> ~ In blk (LibBlkMap.lrems F bl LBL).
Proof.
  induction F as [|b0 F IH]; intros bl LBL b blk ND Hr NL Hb Hm Hin; cbn in Hb, Hin; [contradiction|].
  assert (Hr' : LibBlkMap.lbl_rel (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL)) by (apply LibBlkMap.lrem_brem_rel; exact Hr).
  destruct (N.eq_dec b b0) as [->|NE].
  - pose proof (lrems_incl F (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL) blk Hr' Hin) as Hin1.
    pose proof (Permutation_NoDup (Permutation_sym (LibBlkMap.lrem_perm b0 bl LBL blk Hr Hm)) NL) as ND'.
    inversion ND' as [|x l NIN _]. exact (NIN Hin1).
  - destruct Hb as [E|Hb]; [exfalso; apply NE; symmetry; exact E|].
    apply (IH (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL) b blk);
      [apply LibBlkMap.NoDup_brem; exact ND| exact Hr'| apply lrem_nodup; assumption| exact Hb| | exact Hin].
    rewrite LibBlkMap.brem_remove. rewrite LibBlkMap.bmap_rem; [exact Hm| exact ND| exact NE| exact Hr].
Qed.

 
Lemma flat_map_set_nth_same {A B} (f : A -> list B) : forall (l : list A) i x d, (i < length l)%nat -> f x = f (nth i l d) ->
  flat_map f (set_nth i l x) = flat_map f l.
Proof.
  induction l as [|y l IH]; intros [|i] x d Hi E; cbn in Hi |- *; try lia.
  - cbn in E. rewrite E. reflexivity.
  - rewrite (IH i x d ltac:(lia) E). reflexivity.
Qed.


Definition ikp (s : inflate_state) : N * option N * Z * Z := (is_self_blk s, is_window_blk s, is_mode s, is_wbits s).
Lemma iprime_ikp : forall s bits value s' rc, InflateApi2.inflatePrime_m s bits value = (s', rc) -> ikp s' = ikp s.
Proof.
  intros s bits value s' rc E. unfold InflateApi2.inflatePrime_m in E.
  destruct (Inflate.inflateStateCheck s); [injection E as <- _; reflexivity|].
  destruct (bits =? 0); [injection E as <- _; reflexivity|].
  destruct (bits <? 0); [injection E as <- _; reflexivity|].
  destruct (_ || _); injection E as <- _; reflexivity.
Qed.
Lemma iprime_rq : forall s bits value s' rc, InflateApi2.inflatePrime_m s bits value = (s', rc) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.OIdef.rqk s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.OIdef.rqk s.
Proof.
  intros s bits value s' rc E. unfold InflateApi2.inflatePrime_m in E.
  destruct (Inflate.inflateStateCheck s); [injection E as <- _; reflexivity|].
  destruct (bits =? 0); [injection E as <- _; reflexivity|].
  destruct (bits <? 0); [injection E as <- _; reflexivity|].
  destruct (_ || _); injection E as <- _; reflexivity.
Qed.

 
Lemma hs_rel_same_pS : forall (hp : option DslZlibS.zobj -> Z -> Prop) (hs : list (handle DslZlibS.zobj)) cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> 0 <= pv < 2^64 -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *.
    destruct R1 as (R1a & R1b & R1c & R1d). rewrite EK, EN.
    split; [exact R1a|]. split; [exact (EP p R1b R1c)|]. split; [exact R1c| exact R1d].
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.


Section IPrimeProof.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
  Hypothesis ZI : ZiStmt2DPE.inflatePrime_stmtP_e srep_inf.

  Lemma inflatePrime_sitePS_proof : inflatePrime_sitePS_stmt librep hp srep_inf trep tfp hfp.
  Proof.
    unfold inflatePrime_sitePS_stmt.
    intros F sp d st m c slot hnv z ist bits value frame x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
           x27 x28 x29 x30 x31 FR fc SLAW BLKS ZTI HPS HPNZ ZSTRM AOK MI FRC FRB SP16 SPD DEPTH DINV SL ENT BR VR RA FRM.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SC & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    lazymatch type of GZ with _ /\ _ => destruct GZ as [GZ ASTRm] | _ => idtac end.
    assert (EP : h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist)) by (rewrite ENT; reflexivity).
    destruct (SLAW m d (pws c) LA LBL slot z ist LR SL EP (ex_intro _ st (ex_intro _ (ac_lb F) HP)))
      as (HA & SREP & TREP & CLOSE & _).
     
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    destruct (ZSTRM m d (pws c) LA LBL slot (ZO_inf z ist) LR SL EP (or_intror (ex_intro _ z (ex_intro _ ist eq_refl))))
      as (pz & Az & tz & INz & PVE & PVT).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; apply P_fr_lib.in_lib_arena; exact INz)) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in R1, R2, R3, R4, R5.
    set (pv := nthN slot (pws c) 0) in *.
    set (L := LibBlkMap.bmap (d_blocks d) LBL) in *.
    assert (STsp : stk psegsS m (ac_lo F) sp)
      by (exact (proj1 (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(unfold IPRIME_DEPTH_S, S_DS_FRAME in *; lia)))).
    assert (PRE : ZiStmtDP.zi_pure_pre srep_inf st (ac_lb F ++ LA ++ LBL) L HA pv (ac_lo F) (ac_ab F) z ist m
                    (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) x1 (wz sp) (wz RATP) fc).
    { unfold ZiStmtDP.zi_pure_pre. unfold wz.
      rewrite unsigned_lit by (pose proof ATOP_lo; unfold S_DS_FRAME, S_TR_FRAME, IPRIME_DEPTH_S in *; lia).
      split; [exact SREP|]. split; [exact HP|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact MEMI|].
      split; [exact STsp|]. split; [exact CE|].
      split; [unfold ZiStmtDP.ZI_STACK_P; unfold IPRIME_DEPTH_S in DEPTH; lia|].
      split; [unfold S_DS_FRAME, S_TR_FRAME in *; lia|]. split; [exact AB47|]. split; [exact SP16|]. split; [reflexivity|].
      split; [exact RA|]. split; [exact FRM|].
      split; [lia|]. split; [rewrite PVE; clear - R2; lia|].
      split.
      - right; right. exists (pz, Az, tz). cbn [blk_addr blk_size fst snd]. unfold ZiStmtDP.ZSTRM_SIZE'.
        split; [apply in_or_app; right; apply in_or_app; left; apply P_fr_lib.in_lib_arena; exact INz| lia].
      - intros b blk _ HB. apply in_or_app; right; apply in_or_app; right. exact (LibBlkMap.bmap_In _ _ _ _ HB). }
     
    eapply evt_cut;
      [exact (ZI st (ac_lb F ++ LA ++ LBL) L HA m FR fc (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) x1 (wz sp) (wz (ac_gp F)) (wz RATP)
                 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                 (ac_lo F) (ac_ab F) pv bits value z ist PRE BR VR)|].
    intros ms' POST. apply evt_done. cbv beta in POST |- *.
    destruct (InflateApi2.inflatePrime_m ist bits value) as [ist' rcv] eqn:EM.
    destruct POST as (RCR & POST). unfold ZiStmt2DPE.zi_pure_post_e in POST.
    destruct POST as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & HP' & ERR'
                      & AUX' & MI' & ST' & RP' & SREP').
    unfold wz in RP', ST'. rewrite unsigned_lit in RP', ST' by (pose proof ATOP_lo; unfold S_DS_FRAME, S_TR_FRAME, IPRIME_DEPTH_S in *; lia).
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR, fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact RCR|].
    split; [| split].
    -  
      set (e' := {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hnv |}).
      set (d' := sd_h d (set_nthN slot (d_h d) e')).
      assert (NXA : forall a, ATOP <= a -> ~ ZiStmtDP.X_state L ist a).
      { intros a Ha Xa. unfold ZiStmtDP.X_state in Xa. destruct Xa as (b & blk & Hb & HL & Hr).
        pose proof (LibBlkMap.bmap_In _ _ _ _ HL) as HBL.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact HBL))
          as (Q1 & Q2 & Q3 & Q4 & Q5).
        clear - Ha Hr Q4. lia. }
      assert (RPW : PSpPres.rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - S_DS_FRAME) (PA_supd.lupX (ac_lo F) (ac_sp F) (ZiStmtDP.X_state L ist)) m m').
      { eapply PSpPres.rpres_weaken; [exact RP'| unfold S_DS_FRAME in *; lia| intros b Hb; exact Hb| intros a Xa; right; exact Xa]. }
      assert (LDOM : PA_supd.libdom LA LBL (ZiStmtDP.X_state L ist)).
      { intros a Xa. unfold ZiStmtDP.X_state in Xa. destruct Xa as (b & blk & Hb & HL & Hr). left. exists blk.
        split; [exact (LibBlkMap.bmap_In _ _ _ _ HL)| exact Hr]. }
      assert (V' : VAT psegsS m' (ac_sp F + S_V_OFF) c).
      { unfold VAT in *. eapply PSpPres.rpres_rw_cells; [exact RP'| exact V| left; unfold S_V_OFF, S_DS_FRAME in *; lia|].
        intros a Ha. apply NXA. clear - Ha CE ALO SPD DEPTH. unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S, IPRIME_DEPTH_S in *. lia. }
      assert (STF : stk psegsS m' (ac_lo F) (ac_sp F)).
      { pose proof (proj2 (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(unfold IPRIME_DEPTH_S, S_DS_FRAME in *; lia))) as STU.
        assert (STU' : stk psegsS m' sp (ac_sp F)).
        { destruct STU as (U1 & U2 & U3). split; [exact U1|]. split; [exact U2|]. intros a Ha.
          destruct (U3 a Ha) as [W (bb & Hbb)].
          destruct (RP' a ltac:(lia) ltac:(left; lia) ltac:(apply NXA; clear - Ha CE ALO SPD DEPTH;
                                                         unfold S_DS_FRAME, ARM_STACK_S, IPRIME_DEPTH_S in *; lia)) as [E W'].
          split; [exact (W' W)| exists bb; unfold mrd in *; rewrite E; exact Hbb]. }
        eapply stk_merge; [exact ST'| exact STU'| unfold IPRIME_DEPTH_S, S_DS_FRAME in *; lia]. }
      pose proof (vw_h_len _ WF) as HLEN.
      assert (ENTn : nth (N.to_nat slot) (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
        by (rewrite <- nthN_nth; exact ENT).
      assert (LR' : librep m' d' (pws c) LA LBL).
      { destruct (BLKS m d (pws c) LA LBL LR) as (PERM & LBLR).
        pose proof (ZTI m d (pws c) LA LBL LR) as ZT.
        pose proof (iprime_ikp _ _ _ _ _ EM) as IK. unfold ikp in IK. injection IK as IK1 IK2 _ _.
        assert (IB : SLI.inf_blks ist' = SLI.inf_blks ist) by (unfold SLI.inf_blks; rewrite IK1, IK2; reflexivity).
        pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDB.
        assert (NLBL : List.NoDup LBL).
        { apply NoDup_map_inv in NDB. apply NoDup_app_remove_l in NDB. apply NoDup_app_remove_l in NDB. exact NDB. }
        assert (NDI : List.NoDup (map fst (d_blocks d))) by (exact (proj2 (di_ids _ DINV))).
         
        assert (XAPART : forall b blk a, In b (SLI.inf_blks ist) -> LibBlkMap.bmap (d_blocks d) LBL b = Some blk ->
                  blk_addr blk <= a < blk_addr blk + blk_size blk ->
                  ~ in_block (LibBlkMap.lrems (SLI.inf_blks ist) (d_blocks d) LBL) a /\ ~ in_block (lib_arena LA) a
                  /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
        { intros b blk a Hb HL Hr. pose proof (LibBlkMap.bmap_In _ _ _ _ HL) as HBL.
          assert (HBLB : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HBL).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HBLB) as (Q1 & Q2 & Q3 & Q4 & Q5).
          split; [| split].
          - intros (k & Hk & Hrk). pose proof (lrems_incl _ _ _ _ LBLR Hk) as HkL.
            assert (NEk : k <> blk) by (intros ->; exact (lrems_excl _ _ _ _ _ NDI LBLR NLBL Hb HL Hk)).
            assert (NEid : blk_id k <> blk_id blk).
            { intros E. apply NEk. eapply (PA_minv.nodup_map_inj blk_id (ac_lb F ++ LA ++ LBL)); [exact NDB| | exact HBLB| exact E].
              apply in_or_app; right; apply in_or_app; right; exact HkL. }
            pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP
                          ltac:(apply in_or_app; right; apply in_or_app; right; exact HkL) HBLB NEid) as DJ. lia.
          - intros (k & Hk & Hrk). pose proof (P_fr_lib.in_lib_arena _ _ Hk) as HkA.
            assert (NEid : blk_id k <> blk_id blk).
            { rewrite app_assoc in NDB. exact (nodup_app_ne blk_id (ac_lb F ++ LA) LBL k blk NDB (in_or_app _ _ _ (or_intror HkA)) HBL). }
            pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact HkA) HBLB NEid) as DJ. lia.
          - intros HS. unfold PDSL_STATICS in HS. destruct Q5 as [Q5|Q5]; lia. }
        eapply (CLOSE m' d' LBL z ist' (DslZlibS.zt_sys (d_t d)) (DslZlibS.zt_errno (d_t d)) [] [] []).
        - subst d' e'. cbn. rewrite ENT. reflexivity.
        - subst d'. cbn. destruct (d_t d); reflexivity.
        - reflexivity.
        - intros x [].
        - reflexivity.
        - reflexivity.
        - cbn. exact I.
        - exact NDI.
        - exact NDI.
        - subst d'. cbn. rewrite set_nthN_set_nth. unfold SLI.slots_blks.
          rewrite (flat_map_set_nth_same (fun e => SLI.obj_blks (h_p e)) (d_h d) (N.to_nat slot) e' h_empty ltac:(lia));
            [exact PERM|].
          rewrite ENTn. subst e'. cbn. exact IB.
        - subst d'. rewrite set_nthN_set_nth. apply LibRepP.ztinv_set; [exact ZT|].
          eapply (LibRepP.zt_slot_ok_inf_keep (d_t d) (nth (N.to_nat slot) (d_h d) h_empty) e' z ist z ist');
            [apply LibRepP.ztinv_slot; [exact ZT| lia]| rewrite ENTn; reflexivity| reflexivity
            | left; exact (ZtKeepU.iprime_head _ _ _ _ _ EM)| exact (InflateCarrier.car_prime _ _ _ _ _ EM)
            | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.OIdef.CARq_rqk _ _ (iprime_rq _ _ _ _ _ EM))| exact (ZtKeepQ.iprime_carw _ _ _ _ _ EM)].
        - exact SREP'.
        - intros a Ha. pose proof ATOP_hi as AH.
          assert (NXa : ~ ZiStmtDP.X_state L ist a).
          { intros Xa. unfold ZiStmtDP.X_state in Xa. destruct Xa as (b & blk & Hb & HL & Hr).
            destruct (XAPART b blk a Hb HL Hr) as (N1 & N2 & N3).
            destruct Ha as [Ha|[[Ha _]|Ha]]; contradiction. }
          destruct Ha as [Ha|[[Ha NZ]|Ha]].
          + destruct Ha as (k & Hk & Hrk). pose proof (lrems_incl _ _ _ _ LBLR Hk) as HkL.
            assert (HKB : In k (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HkL).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HKB) as RR. unfold rblock_range in RR.
            exact (proj1 (RP' a ltac:(lia) ltac:(right; right; exists k; split; [exact HKB| exact Hrk]) NXa)).
          + destruct Ha as (k & Hk & Hrk). pose proof (P_fr_lib.in_lib_arena _ _ Hk) as HkA.
            assert (HKB : In k (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact HkA).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HKB) as RR. unfold rblock_range in RR.
            exact (proj1 (RP' a ltac:(lia) ltac:(right; right; exists k; split; [exact HKB| exact Hrk]) NXa)).
          + unfold PDSL_STATICS in Ha.
            refine (proj1 (RP' a ltac:(lia) _ NXa)). right; left. split; [lia|].
            unfold ralloc_static. try unfold RLIBC; try unfold RCTX; try unfold RERRNO; try unfold RSSP_GUARD; try unfold RGOT_SSP.
            lia.
        - intros a b k Hb Hk Hr. rewrite IB in Hb. exact (XAPART b k a Hb Hk Hr). }
      assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c).
      { pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                           & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR & EB1 & EB2).
        unfold vm_rel. subst d'. dvcbn.
        repeat match goal with |- _ /\ _ => split end; try assumption.
        rewrite set_nthN_set_nth. eapply hs_rel_same_pS; [exact HSR| lia| exact ENTn| reflexivity| reflexivity|].
        cbn [h_p]. intros q Hq R. apply HPS. pose proof (HPNZ _ _ Hq). lia. }
      assert (WF' : vm_wf d').
      { pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) (nth (N.to_nat slot) (d_h d) h_empty) ltac:(apply nth_In; lia)) as HN.
        rewrite ENTn in HN. cbn in HN.
        assert (FH : Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) (set_nthN slot (d_h d) e'))
          by (rewrite set_nthN_set_nth; apply SpinePure.Forall_set_nth; [exact (vw_h _ WF)| subst e'; cbn; exact HN]).
        assert (LH : length (set_nthN slot (d_h d) e') = 16%nat) by (rewrite length_set_nthN; exact HLEN).
        subst d'. destruct WF; constructor; dvcbn; try assumption. }
      eapply (PA_supd.minvc_close_supd librep hp F d d' st m m' (ZiStmtDP.X_state L ist) c c LA LBL); try eassumption; try reflexivity.
       
      lazymatch goal with |- _ /\ _ => split; [| exact ASTRm] | _ => idtac end.
      intros i g Hi Hg. subst d'. cbn [d_h d_steps sd_h] in Hg |- *.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.nthN_set_nthN_cases (d_h d) slot i e' h_empty)
        as [E|E]; rewrite E in Hg; [subst e'; cbn in Hg; discriminate Hg | exact (GZ i g Hi Hg)].
    -  
      eapply PSpPres.rpres_rw_cells; [exact RP'| exact FRC| left; lia|].
      intros a Ha Xa. unfold ZiStmtDP.X_state in Xa. destruct Xa as (b & blk & Hb & HL & Hr).
      pose proof (LibBlkMap.bmap_In _ _ _ _ HL) as HBL.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact HBL))
        as (Q1 & Q2 & Q3 & Q4 & Q5).
      pose proof ATOP_lo. unfold IPRIME_DEPTH_S in DEPTH. lia.
    -  
      intros a Ha HC. pose proof ATOP_lo as AL.
      apply RP'; [exact Ha| |].
      + destruct HC as [[H1 H2]|[HC|[HC NU]]].
        * left. unfold S_DS_FRAME in *. lia.
        * right; right. destruct HC as (b & Hb & Hr). exists b. split; [apply in_or_app; left; exact Hb| exact Hr].
        * right; left. unfold plib_wS, ralloc_static, GLOBALS_TOP, PRELRO_LO in *. split; [lia|]. intros R. apply NU. right; left. exact R.
      + intros Xa. unfold ZiStmtDP.X_state in Xa. destruct Xa as (b & blk & Hb & HL & Hr).
        pose proof (LibBlkMap.bmap_In _ _ _ _ HL) as HBL.
        assert (HBLB : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HBL).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HBLB) as (Q1 & Q2 & Q3 & Q4 & Q5).
        destruct HC as [[H1 H2]|[HC|[HC NU]]].
        * clear - H1 Hr Q4 CE ALO. unfold S_DS_FRAME, ARM_STACK_S in *. lia.
        * destruct HC as (b1 & Hb1 & Hr1).
          assert (NE : blk_id b1 <> blk_id blk)
            by (exact (nodup_app_ne blk_id (ac_lb F) (LA ++ LBL) b1 blk (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) Hb1
                         ltac:(apply in_or_app; right; exact HBL))).
          pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb1) HBLB NE) as DJ.
          lia.
        * unfold GLOBALS_TOP, PRELRO_LO in *. clear - HC Hr Q5. destruct Q5 as [Q5|Q5]; lia.
  Qed.
End IPrimeProof.
