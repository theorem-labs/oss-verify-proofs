(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap GzReadM GzReadRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadLoopInvU GzReadLoopInv1bU GzReadCallKitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).

 
Lemma rl0_munch1_wordU : forall (m m' : mem) l h (x : word), Frame.munch [(l, h)] m m' ->
  (bv_unsigned x < l \/ h <= bv_unsigned x) -> m' x = m x.
Proof. intros m m' l h x MU Hx. apply MU. cbn [Frame.outside]. split; [lia | exact I]. Qed.

Lemma rl0_magree_of_munch1U : forall (m m' : mem) l h,
  Frame.munch [(l, h)] m m' -> Frame.wmono PS m m' ->
  DrvAgree.magree PS (fun a => a < l \/ h <= a) m m'.
Proof.
  intros m m' l h MU WM a Ha Hp. split.
  - apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I].
  - apply WM.
Qed.

Section ReadInitU.
  Context {rc : runConstT}.
  

  Variables (Dr Tr : Z).
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 : word) (m1 : mem).
  Variable f : nat.
  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -80)).
  Hypothesis PRE0 : @GzReadLoopInvU.ZCPREU rc Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDr : 80 <= Dr.
  Variable ra1 : word.
  Hypothesis PRE1 : @GzReadLoopInvU.ZCPREU rc (Dr - 80) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B.
  Hypothesis H_ENTRY : GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.

   
  Lemma rl1_init : @GzReadLoopInvU.INIT_stmt rc Dr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
                     s0 s1 s2 s3 s4 s5 s6 m1.
  Proof using PRE0 HDr PRE1 H_ENTRY.
    intros MU WM MI1 ST1 FR1 HREP HIH HRI HWQ HUI HMO HWB HCP HEA HBND HSZ HF2 (junk & HJ).
    pose proof H_ENTRY as HEN.
    destruct HEN as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18
                     & E19 & E20 & E21 & E22 & E23).
    assert (PF : ATOP <= lo /\ lo <= bv_unsigned sp - Dr /\ tp = Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP
                 /\ bv_unsigned sp <= 2^47)
      by (eapply GzReadLoopInv1bU.rl1_pre0_facts; exact PRE0).
    destruct PF as (HAT & _ & _ & _).
    pose proof PRE0 as [DP _]. destruct DP as (RH0 & _).
    pose proof (rl0_magree_of_munch1U m0 m1 (bv_unsigned sp - 80) (bv_unsigned sp) MU WM) as MA.
     
    assert (UFP : forall a, gzfp (Lof d0 LBL0) p g0 a -> m1 (wa a) = m0 (wa a)).
    { intros a Ha.
      assert (Hlt : 0 <= a < bv_unsigned sp - 80).
      { destruct Ha as [Ha | (b0 & k0 & Hb & Hbs & Hk & Ha)]; [lia|].
        destruct HIH as (_ & HIN & _). destruct (HIN b0 Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GzCallConcU.gzc_rheap_belowU st0 (LB ++ LBL0) m0 k0 RH0 Hin) as (HA0 & _ & HBk). lia. }
      apply (rl0_munch1_wordU m0 m1 _ _ (wa a) MU). rewrite wa_unsigned by lia. left. lia. }
    split; [|split; [|split; [|split]]].
    -  
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj FR1 (conj _ (conj _ (conj _ _))))))))).
      + intros D T ra' HD0 HD HT0 HT Hra.
        exact (GzReadCallKitU.zpre_nextU (Dr - 80) 0 D T m1 st0 d0 LB LBL0 ra1 ra' spk tp fc0 lo B (fun _ => False) st0 d0 m1
                 LBL0 fc0 PRE1
                 (GzReadCallKitU.cpost_reflU (Dr - 80) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B (fun _ => False) PRE1
                    ltac:(lia))
                 (fun a H => False_ind _ H) ltac:(lia) Hra eq_refl eq_refl (Z.le_refl _) HT).
      + exact (GzReadCallKitU.cpost_reflU (Dr - 80) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B _ PRE1 ltac:(lia)).
      + intros k Hk. left. exact Hk.
      + intros x e k _ _ Ekx. exact (LibBlkMap.bmap_In _ _ _ _ Ekx).
      + intros a Ha. left. exact Ha.
      + lia.
      + intros b0 _ _. reflexivity.
      + unfold GzReadP.GZREAD_TICKS_S, GzReadPW2.GZREAD_TICKS_W. lia.
      + intros x e L. left. exact L.
    -  
      split.
      { exact (GzStateP.gzrep_agree PS _ _ m0 m1 (Lof d0 LBL0) (Lof d0 LBL0) p g0 GzReadFrameHU.gz_defrepC_heap_frame
                 GzReadFrameHU.gz_infrepC_heap_frame HREP WM (fun _ _ => eq_refl) UFP). }
      split; [exact HIH|]. split; [exact (conj HRI HMO)|]. split; [exact (conj HWB (conj HWQ HUI))|].
      split; [exact HCP|]. split; [exact HF2|]. split; [exact HEA | exact HSZ].
    -  
      assert (HJ1 : rw_cells PS m1 b [CB (Z.to_nat len) junk]).
      { apply (DrvAgree.rw_cells_magree PS _ m0 m1 _ _ MA HJ). cbn [cells_size csize]. intros a Ha.
        assert (HB : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; lia).
        pose proof (E21 a HB). lia. }
      split; [|split].
      + unfold GzReadP.buf_bytes. cbn [length map]. split.
        * cbn. repeat split; try reflexivity; try lia; cbn; [lia | intros i Hi; lia].
        * unfold wr_at. cbn. split; [lia|]. split; [lia|]. intros i Hi. lia.
      + exists junk. cbn [length Z.of_nat]. rewrite Z.add_0_r, Z.sub_0_r. exact HJ1.
      + cbn [length Z.of_nat]. lia.
    -  
      destruct HBND as (HLOW & HSUM). split; [exact HLOW|].
      destruct HRI as (_ & _ & _ & HHV & _).
      unfold GzBoundS.gz_sum in HSUM. cbn [length Z.of_nat]. lia.
    -  
      exact E14.
  Qed.
End ReadInitU.
