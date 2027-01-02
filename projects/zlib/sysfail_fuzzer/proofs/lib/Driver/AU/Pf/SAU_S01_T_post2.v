(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA RtCellsA FrameA FrameOccA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA ShzArithA ASpPresSAU A_hclearA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import SAU_T_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import setshA_spec_r2 setshA_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_S01_T_alloc SAU_S01_T_fr25 SAU_S01_T_aecall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T0_walk SAU_S01_T1_walk SAU_S01_T_chain1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T5z_walk SAU_S01_T6_walk SAU_S01_T_slots SAU_S01_T_chain25.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DriverD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require RDriverBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RDriver_ifaceSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_S01_T.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Local Notation FKBo c F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c)).

 
 
 
Lemma Forall_skipnT : forall {X : Type} (P : X -> Prop) (n : nat) (l : list X), Forall P l -> Forall P (skipn n l).
Proof.
  intros X P n. induction n as [|n IH]; intros l H; [exact H|].
  destruct l as [|x l]; [constructor|]. cbn. apply IH. inversion H; assumption.
Qed.

Lemma Forall_firstnT : forall {X : Type} (P : X -> Prop) (n : nat) (l : list X), Forall P l -> Forall P (firstn n l).
Proof.
  intros X P n. induction n as [|n IH]; intros l H; [constructor|].
  destruct l as [|x l]; [constructor|]. cbn. inversion H; subst. constructor; [assumption| apply IH; assumption].
Qed.

 
Lemma sm_free_trT : forall L (LB LF : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) c F0, c <> 5 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (LB ++ LF) c ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L
    (LF ++ [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC) F0
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC)]) c.
Proof.
  intros L LB LF c F0 NE (pos & Hp & NI). exists pos. split; [exact Hp|].
  intros Hin. apply in_app_or in Hin. destruct Hin as [Hin|[E|[]]].
  - apply NI. apply in_or_app. right. exact Hin.
  - apply (f_equal OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind) in E. cbn in E.
    injection E as E. unfold SAU_TR_FKC in E. lia.
Qed.

Lemma sm_free2_trT : forall L (LB LF : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) c F0, c <> 5 ->
  sm_free2A L (LB ++ LF) c ->
  sm_free2A L
    (LF ++ [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC) F0
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC)]) c.
Proof.
  intros L LB LF c F0 NE (pos1 & pos2 & H1 & H2 & H3 & N1 & N2). exists pos1, pos2.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; intros Hin; apply in_app_or in Hin; destruct Hin as [Hin|[E|[]]].
  - apply N1. apply in_or_app. right. exact Hin.
  - apply (f_equal OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind) in E. cbn in E.
    injection E as E. unfold SAU_TR_FKC in E. lia.
  - apply N2. apply in_or_app. right. exact Hin.
  - apply (f_equal OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind) in E. cbn in E.
    injection E as E. unfold SAU_TR_FKC in E. lia.
Qed.

 
Local Ltac clear_na := repeat match goal with
  | H : munch _ _ _ |- _ => clear H
  | H : wmono _ _ _ |- _ => clear H
  | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep _ _ _ |- _ => clear H
  | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ _ |- _ => clear H
  | H : List.NoDup _ |- _ => clear H
  | H : In _ _ |- _ => clear H
  | H : forall _, _ |- _ => clear H
  end.

 
Local Ltac outz :=
  unfold t6_wrSAU, t25_wrSAU, t01_wrSAU, SAU_TR_FRAME, SAU_TR_SAVES,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.ae_wrSAU,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefF.AEF_EXT_STK, PAEF_EXT, PAEF_BLOCK;
  cbn [outside];
  rewrite ?ShzArithA.shadow_of_div;
  rewrite ?ShzArithA.nshz_val by lia;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk in *;
  unfold SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *;
  repeat split; try exact I;
  Z.div_mod_to_equations; lia.

Section Post2.
  Context {rc : runConstT}.

   
   
   
  Lemma fragT_presSAU :
    forall (AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface)
      (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout)
      (RNG RNG0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (st st0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate)
      (LB : list ablk3) (LF : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
      (p : aptrA) (A cap Lc SPE lo AB Fr gpv : Z) (m m1 m2 m3 m4 m5 : word -> option byte),
    munch (t01_wrSAU SPE) m m1 ->
    munch [(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L
            + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ);
           (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L),
            shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
            + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8);
           (sau_tr_s1 SPE - 4096, sau_tr_s1 SPE);
           (shadow_of (sau_tr_s1 SPE - 4096),
            shadow_of (sau_tr_s1 SPE - 4096) + Z.of_nat (nshz (sau_tr_s1 SPE - 4096) 4096))] m1 m2 ->
    munch (t25_wrSAU (sau_tr_s1 SPE) Fr) m2 m3 ->
    munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.ae_wrSAU (sau_tr_s1 SPE)) m3 m4 ->
    munch (t6_wrSAU (sau_tr_s1 SPE)) m4 m5 ->
    wmono psegsAUS m m1 -> wmono psegsAUS m1 m2 -> wmono psegsAUS m2 m3 -> wmono psegsAUS m3 m4 ->
    wmono psegsAUS m4 m5 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep (map to_ablock LB ++ LF) m1 m2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st (FKBo 5 Fr :: map to_ablock LB ++ LF) m2 ->
    ATOP + 4096 <= lo -> lo <= SPE - PTARGET_RUN_STACK_SAU -> SPE <= AB -> AB <= 2^47 -> SPE mod 16 = 0 ->
    0 < Fr -> Fr mod 64 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk Fr (Fr + 2048) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L <= Fr ->
    Fr + 2048 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L
                 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    (forall b, In b LF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b)
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                             + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG0 st0 (map to_ablock LB ++ LF) m ->
    presFA AI
      (ACTXA (sau_tr_s1 SPE) (sau_tr_s1 SPE - SAU_DS_FRAME) Fr gpv (p, A, cap) LB
             (LF ++ [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC) Fr
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC)])
             (A + 6 + Lc) (A + 2) lo AB L)
      (winFSAU
         (ACTXA (sau_tr_s1 SPE) (sau_tr_s1 SPE - SAU_DS_FRAME) Fr gpv (p, A, cap) LB
                (LF ++ [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC) Fr
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC)])
                (A + 6 + Lc) (A + 2) lo AB L) SPE)
      m m5.
  Proof.
    intros AI L RNG RNG0 st st0 LB LF p A cap Lc SPE lo AB Fr gpv m m1 m2 m3 m4 m5
      MU1 MU2 MU3 MU4 MU5 WM1 WM2 WM3 WM4 WM5 FKK HP2 LOA LO SAB AB47 SP16 F0 F64 FAB FLO FHI FKR LFB HP0.
    pose proof (@ATOP_range rc) as [AL AH]. unfold ATOP_MIN, ATOP_MAX in AL, AH.
    assert (PRS : PTARGET_RUN_STACK_SAU = 448 + 131072 + 16) by reflexivity.
    rewrite PRS in LO.
    assert (SPA : 448 <= SPE) by lia.
    assert (B : SPE - 464 <= sau_tr_s1 SPE <= SPE - 448)
      by (destruct (sau_tr_s1_cases SPE SPA SP16) as ([E|E] & _); lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
    apply NoDup_cons_iff in ND. destruct ND as [NIN _].
    unfold presFA. intros a Ha HC.
    split; [| intros WV; apply WM5; apply WM4; apply WM3; apply WM2; apply WM1; exact WV].
    assert (KP : forall W (m0 m0' : word -> option byte), munch W m0 m0' -> outside W a -> m0' (Mem.wa a) = m0 (Mem.wa a)).
    { intros W m0 m0' MU O. apply MU. rewrite Mem.wa_unsigned by lia. exact O. }
    assert (FKP : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block (map to_ablock LB ++ LF) a
                   \/ exists a', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake (map to_ablock LB ++ LF) a'
                                 /\ a = shadow_of a')
                  -> m2 (Mem.wa a) = m1 (Mem.wa a)).
    { intros H. exact (FKK a Ha H). }
    unfold aclientA, winFSAU in HC. cbn [ac_sp ac_fr ac_lb ac_fk] in HC.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC) with 2048 in HC.
    destruct HC as [(H1 & H2) | [(b & Hb & H3) | [(b & Hb & H3 & H4) | [(H5 & H6) | (a' & H7 & H8 & E)]]]].
    -  
      assert (HA : SPE <= a) by lia. clear H2.
      transitivity (m4 (Mem.wa a)); [apply (KP _ _ _ MU5); clear_na; outz|].
      transitivity (m3 (Mem.wa a)); [apply (KP _ _ _ MU4); clear_na; outz|].
      transitivity (m2 (Mem.wa a)); [apply (KP _ _ _ MU3); clear_na; outz|].
      transitivity (m1 (Mem.wa a)); [apply (KP _ _ _ MU2); clear_na; outz|].
      apply (KP _ _ _ MU1); clear_na; outz.
    -  
      destruct b as [[p' A'] n']. unfold ab3_addr, ab3_size in H3. cbn [fst snd] in H3.
      assert (INB2 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p') A' n')
                        (FKBo 5 Fr :: map to_ablock LB ++ LF)).
      { right. apply in_or_app. left. exact (in_map to_ablock LB (p', A', n') Hb). }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP2 INB2)
        as (_ & (BK & _ & _ & _) & _).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2 INB2
                    (or_introl eq_refl) ltac:(discriminate)) as D.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in D.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5) with 2048 in D.
      transitivity (m4 (Mem.wa a)); [apply (KP _ _ _ MU5); clear_na; outz|].
      transitivity (m3 (Mem.wa a)); [apply (KP _ _ _ MU4); clear_na; outz|].
      transitivity (m2 (Mem.wa a)); [apply (KP _ _ _ MU3); clear_na; outz|].
      transitivity (m1 (Mem.wa a)).
      { apply FKP. left.
        exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p') A' n'). split.
        - apply in_or_app. left. exact (in_map to_ablock LB (p', A', n') Hb).
        - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. lia. }
      apply (KP _ _ _ MU1); clear_na; outz.
    - apply in_app_or in Hb. destruct Hb as [Hb | [Hb | []]].
      +  
        pose proof (LFB b Hb) as BK.
        assert (INB2 : In b (FKBo 5 Fr :: map to_ablock LB ++ LF)) by (right; apply in_or_app; right; exact Hb).
        assert (NEQ : b <> FKBo 5 Fr) by (intros ->; apply NIN; apply in_or_app; right; exact Hb).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2 INB2
                      (or_introl eq_refl) NEQ) as D.
        destruct b as [k bA bn].
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in D, BK, H3.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5) with 2048 in D.
        clear H4.
        transitivity (m4 (Mem.wa a)); [apply (KP _ _ _ MU5); clear_na; outz|].
        transitivity (m3 (Mem.wa a)); [apply (KP _ _ _ MU4); clear_na; outz|].
        transitivity (m2 (Mem.wa a)); [apply (KP _ _ _ MU3); clear_na; outz|].
        transitivity (m1 (Mem.wa a)).
        { apply FKP. left. exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock k bA bn). split.
          - apply in_or_app. right. exact Hb.
          - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. lia. }
        apply (KP _ _ _ MU1); clear_na; outz.
      +  
        subst b. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in H3.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC) with 2048 in H3.
        exfalso. apply H4. right. lia.
    -  
      destruct H5 as (iv & Hiv & H5a & H5b).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as I1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as I2.
      assert (HD : a < A_DSLC_LO \/ A_DSLC_HI <= a) by (unfold alib_w in H6; lia).
      unfold A_DSLC_LO, A_DSLC_HI in HD. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in I1.
      assert (HI : 0 <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI; lia).
      clear H6 H5a H5b I1 I2.
      transitivity (m4 (Mem.wa a)); [apply (KP _ _ _ MU5); clear_na; outz|].
      transitivity (m3 (Mem.wa a)); [apply (KP _ _ _ MU4); clear_na; outz|].
      transitivity (m2 (Mem.wa a)); [apply (KP _ _ _ MU3); clear_na; outz|].
      transitivity (m1 (Mem.wa a)); [apply (KP _ _ _ MU2); clear_na; outz|].
      apply (KP _ _ _ MU1); clear_na; outz.
    - subst a. destruct H7 as [H7 | (b & Hb & H7)].
      +  
        assert (HA : SPE <= a') by lia. clear H8.
        transitivity (m4 (Mem.wa (shadow_of a'))); [apply (KP _ _ _ MU5); clear_na; outz|].
        transitivity (m3 (Mem.wa (shadow_of a'))); [apply (KP _ _ _ MU4); clear_na; outz|].
        transitivity (m2 (Mem.wa (shadow_of a'))); [apply (KP _ _ _ MU3); clear_na; outz|].
        transitivity (m1 (Mem.wa (shadow_of a'))); [apply (KP _ _ _ MU2); clear_na; outz|].
        apply (KP _ _ _ MU1); clear_na; outz.
      + apply in_app_or in Hb. destruct Hb as [Hb | [Hb | []]].
        *  
          pose proof (LFB b Hb) as BK.
          assert (INB2 : In b (FKBo 5 Fr :: map to_ablock LB ++ LF)) by (right; apply in_or_app; right; exact Hb).
          assert (INB0 : In b (map to_ablock LB ++ LF)) by (apply in_or_app; right; exact Hb).
          assert (NEQ : b <> FKBo 5 Fr) by (intros ->; apply NIN; apply in_or_app; right; exact Hb).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2 INB2
                        (or_introl eq_refl) NEQ) as D.
          destruct b as [k bA bn].
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in D, BK, H7.
          change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5) with 2048 in D.
          clear H8.
          transitivity (m4 (Mem.wa (shadow_of a'))); [apply (KP _ _ _ MU5); clear_na; outz|].
          transitivity (m3 (Mem.wa (shadow_of a'))); [apply (KP _ _ _ MU4); clear_na; outz|].
          transitivity (m2 (Mem.wa (shadow_of a'))); [apply (KP _ _ _ MU3); clear_na; outz|].
          destruct k as [hp | c].
          --  
             pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP2 INB2)
               as (_ & (_ & _ & _ & A16) & _ & _ & SH2 & _).
             pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP0 INB0)
               as (_ & _ & _ & _ & SH0 & _).
             assert (G0 : 0 <= (a' - bA) / 8) by (apply Z.div_pos; lia).
             assert (G1 : 8 * ((a' - bA) / 8) < bn) by (pose proof (Z.mul_div_le (a' - bA) 8 ltac:(lia)); lia).
             assert (E : shadow_of a' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad bA + (a' - bA) / 8).
             { clear - A16 H7. rewrite ShzArithA.shadow_of_div.
               unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
               rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB. Z.div_mod_to_equations. lia. }
             rewrite E. rewrite (SH2 _ G0 G1), (SH0 _ G0 G1). reflexivity.
          --  
             transitivity (m1 (Mem.wa (shadow_of a'))).
             { apply FKP. right. exists a'. split; [| reflexivity].
               exists c, bA, bn. split; [apply in_or_app; right; exact Hb| lia]. }
             apply (KP _ _ _ MU1); clear_na; outz.
        *  
          subst b. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in H7.
          change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC) with 2048 in H7.
          exfalso. apply H8. right. lia.
  Qed.

   
   
   
  Lemma fragT_spctxSAU :
    forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout)
      (LB : list ablk3) (LF : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
      (p : aptrA) (A cap Lc SPE lo AB Fr gpv : Z) (content : list Z),
    In (p, A, cap) LB ->
    (forall b, In b LF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b)
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                             + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) SAU_DS_FKC ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) 0 ->
    sm_free2A L (map to_ablock LB ++ LF) 3 -> atraces_okA L ->
    (forall a n, ~ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_DS_FKC) a n) LF) ->
    Forall (fun c => 0 <= c < 256) content ->
    zlength content <= cap -> cap <= 2^26 -> 0 <= Lc -> 6 + Lc <= zlength content -> cap mod 8 = 0 ->
    SPE <= AB -> AB <= 2^47 -> ATOP + 4096 <= lo -> lo <= SPE - PTARGET_RUN_STACK_SAU ->
    SPE + SAU_START_OFF = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_sp0 L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; (AddrAUS.f_dsl_zalloc + 0x98)]
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
    SPE mod 16 = 0 -> Fr mod 64 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk Fr (Fr + 2048) ->
    spctx_okSAU
      (ACTXA (sau_tr_s1 SPE) (sau_tr_s1 SPE - SAU_DS_FRAME) Fr gpv (p, A, cap) LB
             (LF ++ [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC) Fr
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC)])
             (A + 6 + Lc) (A + 2) lo AB L)
      (SPCSAU (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload Lc content)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content)
              (1 + nth 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) 0 mod 4)
              (Z.testbit (nth 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) 0) 2)
              (Z.shiftl 1024 (2 * ((nth 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) 0 / 8) mod 4))))
      SPE.
  Proof.
    intros L LB LF p A cap Lc SPE lo AB Fr gpv content INB LFB FKR SMD SM0 SM2 ATR NDS FBC ZLC CAP L0 L6 CAP8
      SAB AB47 LOA LO SP0 UNWZ UNWM SP16 F64 FAB.
    pose proof (@ATOP_range rc) as [AL AH]. unfold ATOP_MIN, ATOP_MAX in AL, AH.
    assert (PRS : PTARGET_RUN_STACK_SAU = 448 + 131072 + 16) by reflexivity. rewrite PRS in LO.
    assert (SPA : 448 <= SPE) by lia.
    destruct (sau_tr_s1_cases SPE SPA SP16) as (BC & S1A).
    assert (B : SPE - 464 <= sau_tr_s1 SPE <= SPE - 448) by (destruct BC; lia).
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L).
    { clear - SP0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top, page_round_up_Z.
      rewrite <- SP0. unfold SAU_START_OFF, page_size. Z.div_mod_to_equations. lia. }
    assert (CL : zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) = Lc).
    { unfold zlength, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config.
      rewrite length_firstn, length_skipn. unfold zlength in L6. lia. }
    assert (PL : zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload Lc content) = zlength content - 6 - Lc).
    { unfold zlength, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload.
      rewrite length_skipn. unfold zlength in L6. lia. }
    assert (FKD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC = 2048) by reflexivity.
    unfold spctx_okSAU, actx_okA, V_A.
    cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L k_prog k_cfg k_repeats k_terse k_step_max].
    unfold ab3_addr, ab3_size. cbn [fst snd].
    split.
    {  
      split; [exact S1A|].
      split; [exact LOA|].
      split; [unfold ARM_STACK_A; lia|].
      split; [lia|].
      split; [exact AB47|].
      split; [clear - F64; Z.div_mod_to_equations; lia|].
      split; [exact INB|].
      split; [lia|].
      split; [exact FKR|].
      split.
      { intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|[Hb|[]]]; [exact (LFB b Hb)|].
        subst b. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. rewrite FKD. exact FAB. }
      split.
      { exists SAU_TR_FKC. split; [apply in_or_app; right; left; reflexivity|].
        rewrite FKD. unfold SAU_V_OFF, SAU_V_SIZE. lia. }
      split; [apply (sm_free_trT L (map to_ablock LB) LF 4 Fr); [lia| exact SMD]|].
      split; [exact UNWZ|].
      split; [exact UNWM|].
      split.
      { unfold amem_rng, SAU_V_OFF, SAU_V_SIZE, SHB, HIGHMEM_LO.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FAB. lia. }
      split.
      { unfold SAU_V_OFF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FAB. lia. }
      split.
      { unfold SAU_V_OFF, SAU_V_SIZE. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FAB. lia. }
      split; [apply (sm_free_trT L (map to_ablock LB) LF 0 Fr); [lia| exact SM0]|].
      split; [apply (sm_free2_trT L (map to_ablock LB) LF 3 Fr); [lia| exact SM2]|].
      exact ATR. }
    split; [apply in_or_app; right; left; reflexivity|].
    split; [lia|].
    split; [reflexivity|].
    split; [exact SP16|].
    split; [exact SAB|].
    split; [lia|].
    split; [rewrite CL; lia|].
    split; [rewrite PL; lia|].
    split; [exact CAP|].
    split; [exact CAP8|].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload; apply Forall_skipnT; exact FBC|].
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config. apply Forall_firstnT. apply Forall_skipnT.
      exact FBC. }
    split.
    { pose proof (Z.mod_pos_bound (nth 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) 0) 4
                    ltac:(lia)). lia. }
    split.
    { remember ((nth 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) 0 / 8) mod 4) as r eqn:Er.
      assert (R : 0 <= r < 4) by (subst r; apply Z.mod_pos_bound; lia).
      assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3) as [ -> | [ -> | [ -> | -> ] ] ] by lia;
        [left| right; left| right; right; left| right; right; right]; reflexivity. }
    split.
    { intros a0 n0 Hin. apply in_app_or in Hin. destruct Hin as [Hin|[E|[]]]; [exact (NDS a0 n0 Hin)|].
      apply (f_equal OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind) in E. cbn in E.
      injection E as E. unfold SAU_TR_FKC, SAU_DS_FKC in E. lia. }
    exact SP0.
  Qed.

   
   
   
  Lemma fragT_fpaSAU :
    forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout)
      (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (LB : list ablk3) (LF : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
      (p : aptrA) (A cap Lc SPE lo AB Fr gpv : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of lo)
      (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) - shadow_of lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
    0 < Fr -> Fr mod 64 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L <= Fr ->
    Fr + 2048 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L
                 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ ->
    fpA (ACTXA (sau_tr_s1 SPE) (sau_tr_s1 SPE - SAU_DS_FRAME) Fr gpv (p, A, cap) LB
               (LF ++ [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC) Fr
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC)])
               (A + 6 + Lc) (A + 2) lo AB L) RNG.
  Proof.
    intros L RNG LB LF p A cap Lc SPE lo AB Fr gpv RLO RLOSH RIMG RIMGSH RFAKE F0 F64 FLO FHI.
    unfold fpA, V_A. cbn [ac_lo ac_L ac_fr].
    pose proof RFAKE as (RF1 & RF2 & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in RF2.
    rewrite !Z.shiftr_div_pow2 in RF2 by lia. change (2 ^ 3) with 8 in RF2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_bounds _ _ _ RF1) as (RB1 & RB2).
    split; [exact RLO|]. split; [exact RLOSH|]. split; [exact RIMG|]. split; [exact RIMGSH|]. split; [exact RFAKE|].
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RF1| |]; unfold SAU_V_OFF, SAU_V_SIZE; lia. }
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RF2| |];
        rewrite ?ShzArithA.shadow_of_div; rewrite ?ShzArithA.nshz_val by (unfold SAU_V_OFF, SAU_V_SIZE; lia);
        unfold SAU_V_OFF, SAU_V_SIZE, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *;
        Z.div_mod_to_equations; lia. }
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RF1| lia| lia]. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RF2| |];
      rewrite ?ShzArithA.shadow_of_div;
      unfold SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *;
      Z.div_mod_to_equations; lia.
  Qed.
End Post2.
