(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA BlkFactsKA LibRepAP KillKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdDeflRepA ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import deflateTune_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateReset_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdHdrpApiU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Definition strm_XA (L : N -> option ablk3) (pv : Z) (ds : deflate_state) (a : Z) :=
  fp_strmA pv a \/ fp_blksA L (def_blksA ds) a.
Lemma bmapA_injA : forall bl LBL b1 b2 (x : ablk3), List.NoDup LBL -> bmapA bl LBL b1 = Some x -> bmapA bl LBL b2 = Some x ->
  b1 = b2.
Proof.
  induction bl as [|[b' pr] bl IH]; intros [|blk LBL] b1 b2 x ND E1 E2; cbn in E1, E2; try discriminate.
  inversion ND as [|? ? NI ND']; subst.
  destruct (N.eqb_spec b' b1) as [<-|N1]; destruct (N.eqb_spec b' b2) as [<-|N2].
  - reflexivity.
  - injection E1 as <-. exfalso. apply NI. eapply LibRepAP.bmapA_In. exact E2.
  - injection E2 as <-. exfalso. apply NI. eapply LibRepAP.bmapA_In. exact E1.
  - eapply IH; eassumption.
Qed.
Lemma to_ablock_injA : forall (b1 b2 : ablk3), to_ablock b1 = to_ablock b2 -> b1 = b2.
Proof. intros [[p1 A1] n1] [[p2 A2] n2] E. cbn in E. injection E as E1 E2 E3. subst. reflexivity. Qed.

Lemma pay_arena_InA : forall (b : ablk3) LA, In b (A_hsiteS.pay_arenaA LA) -> In b LA.
Proof. intros b LA H. unfold A_hsiteS.pay_arenaA in H. rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H. Qed.

Lemma zt_slot_ok_refileA : forall (d : DS) e z ds z' ds' hnL, ZtInvU.ztinv d -> In e (d_h d) ->
  h_p e = Some (ZO_def z ds) -> ds_gzhead ds' = ds_gzhead ds ->
  (ZtInvU.def_hdr_ok (d_t d) (h_n e) ds -> ZtInvU.def_hdr_ok (d_t d) hnL ds') ->
  zt_slot_okA (d_t d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hnL |}.
Proof.
  intros d e z ds z' ds' hnL H Hin Hp EG DS.
  pose proof H as ((HF & N1) & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB & DH & _).
  unfold zt_slot_okA. cbn [h_p h_n]. rewrite EG. split; [| apply DS; exact (DH e z ds Hin Hp)].
  destruct (DG e z ds Hin Hp) as [G0|(Gin & GN)]; [left; exact G0| right].
  split; [exact Gin|]. split; [exact GN|]. split; [| exact (RD e z ds Hin Hp)].
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0|G0].
  - exfalso. rewrite G0 in Gin. pose proof (LibRepAP.zi_head_posA _ HF 0 Gin). lia.
  - exact (XL e z ds Hin Hp G0).
Qed.

Section RefileA.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (AMalloc_iface.aci AI).
  #[local] Abbreviation LIBX := (librepAx srep_defA srep_infA trepA tfpA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
  Hypothesis TFP : TREP_FP_A trepA tfpA.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  
  Lemma refile_agreeA : forall F RNG s LA LBL sp m m' (d : DS) ps HA L' RNG' st' LB' (i : nat) pv z ds,
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> ac_lo F <= sp ->
    (forall a, 0 <= a < 2^64 ->
       AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
       ~ strm_XA (bmapA (d_blocks d) LBL) pv ds a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    AHEAPa L' RNG' st' LB' m' -> incl (LBa F LA LBL) LB' ->
    LIBX m d ps LA LBL HA -> List.NoDup (map fst (d_blocks d)) ->
    (i < 16)%nat -> h_p (nth i (d_h d) h_empty) = Some (ZO_def z ds) -> nth i ps 0 = pv ->
    keepsA m m' (fun a => statics_rngA a \/ tfpA (d_t d) LA HA a
                          \/ (exists j, (j < 16)%nat /\ j <> i
                                        /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a)).
  Proof.
    intros F RNG s LA LBL sp m m' d ps HA L' RNG' st' LB' i pv z ds AOK HP SPL ZP HP' INC LX NDB HI EI EPV.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (INB : forall b, In b (LA ++ LBL) -> In (to_ablock b) (LBa F LA LBL)).
    { intros b Hb. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb. }
    
    assert (BB : forall b, In b (LA ++ LBL) ->
                 ABase.AIMG_HI <= ab3_addr b /\ 0 <= ab3_size b
                 /\ ab3_addr b + ab3_size b <= ATOP).
    { intros [[p A] n] Hb.
      pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (INB _ Hb))
        as (B0 & Bs & B1).
      cbn in B0, Bs, B1. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    assert (DJ : forall b1 b2, In b1 (LA ++ LBL) -> In b2 (LA ++ LBL) -> b1 <> b2 ->
                 ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1).
    { intros [[p1 A1] n1] [[p2 A2] n2] H1 H2 NE.
      assert (NE' : to_ablock (p1, A1, n1) <> to_ablock (p2, A2, n2)) by (intros E; apply NE; apply to_ablock_injA; exact E).
      pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (INB _ H1) (INB _ H2) NE') as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. lia. }
    
    assert (NDL : List.NoDup (map to_ablock LA ++ map to_ablock LBL)).
    { unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite !map_app in ND.
      exact (LibRepAP.nodup_app_lA _ _ ND). }
    assert (LALBL : forall b1 b2, In b1 LA -> In b2 LBL -> b1 <> b2).
    { intros b1 b2 H1 H2 ->. eapply LibRepAP.nodup_app_disjA;
        [exact NDL| apply in_map; exact H1| apply in_map; exact H2]. }
    assert (NDLBL : List.NoDup LBL)
      by (apply (NoDup_map_inv to_ablock); exact (LibRepAP.nodup_app_lA _ _ NDL)).
    assert (NDS : List.NoDup (slots_blksA (d_h d))) by (eapply Permutation_NoDup; [exact PERM| exact NDB]).
    assert (LBI : forall b blk', bmapA (d_blocks d) LBL b = Some blk' -> In blk' (LA ++ LBL))
      by (intros b blk' E; apply in_or_app; right; eapply LibRepAP.bmapA_In; exact E).
    assert (PAI : forall b, In b (A_hsiteS.pay_arenaA LA) -> In b (LA ++ LBL))
      by (intros b Hb; apply in_or_app; left; apply pay_arena_InA; exact Hb).
    assert (PAL : forall b, In b (A_hsiteS.pay_arenaA LA) -> In b LA)
      by (intros b Hb; apply pay_arena_InA; exact Hb).
    assert (LBLI : forall b blk', bmapA (d_blocks d) LBL b = Some blk' -> In blk' LBL)
      by (intros b blk' E; eapply LibRepAP.bmapA_In; exact E).
    
    pose proof (SLOTS i HI) as SRi. unfold slot_repA in SRi. destruct SRi as (_ & _ & SRi). rewrite EI in SRi.
    destruct SRi as ((bi & Hbi & Epi & Hni) & _). rewrite EPV in Epi.
    pose proof (BB bi (PAI bi Hbi)) as (BI0 & BIs & BI1).
    assert (OCCi : h_p (nth i (d_h d) h_empty) <> None) by (rewrite EI; discriminate).
    
    assert (XW : forall a, strm_XA (bmapA (d_blocks d) LBL) pv ds a ->
                 (ab3_addr bi <= a < ab3_addr bi + ab3_size bi)
                 \/ exists b' blk', In b' (def_blksA ds) /\ bmapA (d_blocks d) LBL b' = Some blk' /\ In blk' LBL
                                    /\ ab3_addr blk' <= a < ab3_addr blk' + ab3_size blk').
    { intros a [Hs|(b' & blk' & Hb' & E' & Hr')].
      - left. unfold fp_strmA in Hs. lia.
      - right. exists b', blk'. split; [exact Hb'|]. split; [exact E'|]. split; [exact (LBLI _ _ E')| exact Hr']. }
    
    assert (NXA : forall b a, In b LA -> b <> bi -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  ~ strm_XA (bmapA (d_blocks d) LBL) pv ds a).
    { intros b a Hb NE Ha Xa. destruct (XW a Xa) as [Hr|(b' & blk' & Hb' & E' & IL & Hr)].
      - destruct (DJ b bi (in_or_app _ _ _ (or_introl Hb)) (PAI bi Hbi) NE) as [D|D]; lia.
      - destruct (DJ b blk' (in_or_app _ _ _ (or_introl Hb)) (in_or_app _ _ _ (or_intror IL)) (LALBL b blk' Hb IL)) as [D|D];
          lia. }
    
    assert (KST : forall a, 0 <= a < 2^64 -> statics_rngA a \/ ihdr_rangeA a ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)).
    { intros a Ha0 Ha. pose proof ACI_DSLC as (iv & IN & IL & IH). assert (R : A_DSLC_LO <= a < A_DSLC_HI) by
        (destruct Ha; [apply LibRepAP.statics_rngA_dslc|apply LibRepAP.ihdr_rangeA_dslc]; assumption).
      pose proof (AMalloc_iface.AI_aci_img AI iv IN) as IR.
      apply ZP; [exact Ha0| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa.
      destruct (XW a Xa) as [Hr|(b' & blk' & Hb' & E' & IL' & Hr)]; [lia|].
      pose proof (BB blk' (in_or_app _ _ _ (or_intror IL'))) as (B0 & _ & _).
      lia. }
    
    assert (KBS : forall b a', In b (LA ++ LBL) -> ab3_addr b <= a' < ab3_addr b + ab3_size b ->
                  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                  /\ (wview psegsAUS m (Mem.wa (shadow_of a')) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a')) <> None)).
    { intros [[p A] n] a' Hb Ha. unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
      destruct (KillKitSA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HP
                  (INB _ Hb) HP' (INC _ (INB _ Hb)) Ha) as [E W].
      split; [exact E| intros _; exact W]. }
    
    assert (CLB : forall b a, In b (LA ++ LBL) -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a).
    { intros [[p A] n] a Hb Ha. right; right; left. exists (to_ablock (p, A, n)). split; [exact (INB _ Hb)|].
      unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha. cbn. lia. }
    intros a Ha0 [HST|[HT|(j & Hj & NEj & HS)]].
    - exact (KST a Ha0 (or_introl HST)).
    - destruct (TFP m (d_t d) LA HA a TR HT) as [Hi|(b & Hb & Hr)]; [exact (KST a Ha0 (or_intror Hi))|].
      assert (HbL : In b LA) by (apply In_lib_arenaA; exact Hb).
      apply ZP; [exact Ha0| exact (CLB b a (in_or_app _ _ _ (or_introl HbL)) Hr)|].
      intros Xa. destruct (XW a Xa) as [_|(b' & blk' & Hb' & E' & IL & Hr')].
      + unfold strm_XA in Xa. destruct Xa as [Hs|(b' & blk' & Hb' & E' & Hr')].
        * apply (SAP i a HI); [left; exists z, ds; exact EI| rewrite EPV; exact Hs| exact HT].
        * destruct (DJ b blk' (in_or_app _ _ _ (or_introl HbL)) (LBI _ _ E') (LALBL b blk' HbL (LBLI _ _ E'))) as [D|D];
            lia.
      + destruct (DJ b blk' (in_or_app _ _ _ (or_introl HbL)) (in_or_app _ _ _ (or_intror IL)) (LALBL b blk' HbL IL))
          as [D|D]; lia.
    - 
      assert (OCCj : h_p (nth j (d_h d) h_empty) <> None).
      { intros E. unfold slot_fpA in HS. rewrite E in HS. exact HS. }
      pose proof (SWA i j HI Hj (not_eq_sym NEj) OCCi OCCj) as NPV. specialize (NPV ltac:(intros [(fd & HD) _]; rewrite EI in HD; discriminate)). rewrite EPV in NPV.
      pose proof (SLOTS j Hj) as SRj. unfold slot_repA in SRj. destruct SRj as (_ & _ & SRj). unfold slot_fpA in HS.
      
      assert (PBJ : forall bj, In bj (A_hsiteS.pay_arenaA LA) -> nth j ps 0 = ab3_addr bj + 16 -> bj <> bi).
      { intros bj Hbj Ej ->. apply NPV. rewrite Ej, Epi. reflexivity. }
      
      assert (SBJ : forall bj blkj a1, In bj (obj_blksA (h_p (nth j (d_h d) h_empty))) ->
                    bmapA (d_blocks d) LBL bj = Some blkj -> ab3_addr blkj <= a1 < ab3_addr blkj + ab3_size blkj ->
                    ~ strm_XA (bmapA (d_blocks d) LBL) pv ds a1).
      { intros bj blkj a1 Hbj Ej Ha Xa. pose proof (LBLI _ _ Ej) as ILj.
        destruct (XW a1 Xa) as [Hr|(b' & blk' & Hb' & E' & IL & Hr')].
        - destruct (DJ bi blkj (PAI bi Hbi) (in_or_app _ _ _ (or_intror ILj)) (LALBL bi blkj (PAL bi Hbi) ILj)) as [D|D];
            lia.
        - destruct (ablk3_eq_dec blk' blkj) as [->|NE].
          + pose proof (bmapA_injA _ _ _ _ _ NDLBL E' Ej) as ->.
            apply (LibRepAP.slots_disjointA (d_h d) i j bj NDS (not_eq_sym NEj)
                     ltac:(rewrite HL16; exact HI) ltac:(rewrite HL16; exact Hj)); [rewrite EI; exact Hb'| exact Hbj].
          + destruct (DJ blk' blkj (in_or_app _ _ _ (or_intror IL)) (in_or_app _ _ _ (or_intror ILj)) NE) as [D|D]; lia. }
      destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|zj dsj|zj stj|gj|fdj]|] eqn:EJ; try contradiction.
      + destruct SRj as (_ & _ & (bj & Hbj & Ej & Hnj)). assert (0 <= zlength bs) by (unfold zlength; lia).
        apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))|].
        exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia)).
      + destruct SRj as (_ & _ & (bj & Hbj & Ej & Hnj)). assert (0 <= zlength bs) by (unfold zlength; lia).
        apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))|].
        exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia)).
      + destruct SRj as ((bj & Hbj & Ej & Hnj) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        * unfold fp_strmA in Hs. apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))|].
          exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia)).
        * apply ZP; [exact Ha0| exact (CLB blk' a (LBI _ _ E') Hr')|].
          exact (SBJ b' blk' a ltac:(cbn [obj_blksA]; exact Hb') E' Hr').
        * unfold fp_strmA in Hs. exact (KBS bj a' (PAI bj Hbj) ltac:(lia)).
        * exact (KBS blk' a' (LBI _ _ E') Hr').
      + destruct SRj as ((bj & Hbj & Ej & Hnj) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        * unfold fp_strmA in Hs. apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))|].
          exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia)).
        * apply ZP; [exact Ha0| exact (CLB blk' a (LBI _ _ E') Hr')|].
          exact (SBJ b' blk' a ltac:(cbn [obj_blksA]; exact Hb') E' Hr').
        * unfold fp_strmA in Hs. exact (KBS bj a' (PAI bj Hbj) ltac:(lia)).
        * exact (KBS blk' a' (LBI _ _ E') Hr').
      + destruct HS as [(b' & blk' & Hb' & E' & Hr')|(a' & (b' & blk' & Hb' & E' & Hr') & ->)].
        * apply ZP; [exact Ha0| exact (CLB blk' a (LBI _ _ E') Hr')|].
          exact (SBJ b' blk' a ltac:(cbn [obj_blksA]; exact Hb') E' Hr').
        * exact (KBS blk' a' (LBI _ _ E') Hr').
  Qed.
  
  Lemma presFA_refileA : forall F RNG s LA LBL sp m m' L' RNG' st' (X : Z -> Prop),
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> ac_lo F <= sp -> sp <= ac_sp F ->
    (forall a, 0 <= a < 2^64 ->
       AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    AHEAPa L' RNG' st' (LBa F LA LBL) m' ->
    (forall a, X a -> exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) ->
    presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG s LA LBL sp m m' L' RNG' st' X AOK HP SPL SPS ZP HP' XIN.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (XB : forall a, X a -> exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b
                   /\ ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                   /\ ab3_addr b + ab3_size b <= ATOP
                   /\ In (to_ablock b) (LBa F LA LBL)).
    { intros a Xa. destruct (XIN a Xa) as (b & Hb & Hr). exists b. split; [exact Hb|]. split; [exact Hr|].
      pose proof (blkA_range AI _ _ _ F LA LBL m b HP (in_or_app _ _ _ (or_intror Hb))) as (BK & _ & BT).
      split; [exact BK|]. split; [exact BT|]. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb. }
    
    assert (NLB : forall bq b, In bq (ac_lb F) -> In b (LA ++ LBL) -> to_ablock bq <> to_ablock b).
    { intros bq b Hq Hb. pose proof ND as ND2. unfold LBa in ND2. rewrite map_app, <- app_assoc in ND2.
      eapply nodup_app_neq; [exact ND2| apply in_map; exact Hq|].
      apply in_or_app; left. apply in_map. exact Hb. }
    assert (NFK : forall bq b, In bq (ac_fk F) -> In b (LA ++ LBL) -> bq <> to_ablock b).
    { intros bq b Hq Hb E. pose proof ND as ND2. unfold LBa in ND2.
      apply (nodup_app_neq _ _ (to_ablock b) bq ND2); [apply in_map; apply in_or_app; right; exact Hb| exact Hq| symmetry; exact E]. }
    
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ X (shadow_of a')).
    { intros a' Ha' Xa. destruct (XB _ Xa) as (b & Hb & Hr & BK & BT & _).
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      unfold ABase.ablk, ABase.KLS,
        ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR. lia. }
    intros a Ha HC. unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
    - apply ZP; [exact Ha| left; lia|]. intros Xa. destruct (XB a Xa) as (b & _ & Hr & _ & BT & _). lia.
    - apply ZP; [exact Ha| |].
      + right; right; left. exists (to_ablock bq). split.
        * apply in_or_app; left; apply in_map. apply in_or_app; left; exact Hb.
        * destruct bq as [[pb Ab] kb]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
      + intros Xa. destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
        assert (INq : In (to_ablock bq) (LBa F LA LBL))
          by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
        destruct (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INq INb
                    (NLB bq b Hb Hb')) as [D|D];
          destruct bq as [[pb Ab] kb]; destruct b as [[pb' Ab'] kb'];
          unfold ab3_addr, ab3_size in Hr, Hr'; cbn [fst snd] in Hr, Hr'; cbn in D; lia.
    - apply ZP; [exact Ha| right; right; left; exists bq; split; [apply in_or_app; right; exact Hb| exact Hr]|].
      intros Xa. destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
      assert (INq : In bq (LBa F LA LBL)) by (apply in_or_app; right; exact Hb).
      destruct (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INq INb
                  (NFK bq b Hb Hb')) as [D|D];
        destruct b as [[pb' Ab'] kb']; unfold ab3_addr, ab3_size in Hr'; cbn [fst snd] in Hr'; cbn in D; lia.
    - apply ZP; [exact Ha| right; left; exact Hi|].
      intros Xa. destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
      destruct Hi as (iv & Hiv & Hri).
      pose proof (AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INb) as (B0 & _ & _).
      destruct b as [[pb' Ab'] kb']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in B0.
      unfold ABase.AIMG_HI in HI, B0. lia.
    - destruct Ha' as [X1|(bq & Hb & Hr)].
      + apply ZP; [exact Ha| |].
        * right; right; right. exists a'.
          split; [left; lia| symmetry; apply KillKitSA.shad_shadow_of].
        * apply XNS. lia.
      + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
        * destruct (KillKitSA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP
                      (in_or_app _ _ _ (or_intror Hb)) HP' (in_or_app _ _ _ (or_intror Hb)) Hr) as [E W].
          split; [exact E| intros _; exact W].
        * pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                        (in_or_app _ _ _ (or_intror Hb))) as (B0 & _ & BB). cbn in B0, BB.
          apply ZP; [| |].
          -- unfold shadow_of, SHB. unfold ABase.AIMG_HI in B0.
             rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
          -- right; right; right. exists a'.
             split; [right; right; exists cl, bA, bn; split; [apply in_or_app; right; exact Hb| exact Hr]|].
             symmetry; apply KillKitSA.shad_shadow_of.
          -- apply XNS. unfold ABase.AIMG_HI in B0. lia.
  Qed.

End RefileA.
