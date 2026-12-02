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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC GzReadP GzReadPW2 RMalloc_iface
  GzZrC0 GzZrC1 GzZrC1b GzZrC9a GzReadFrameP AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadSegP GzReadLen0P GzReadLoopInvP GzReadLoopInv1bP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).

Section ReadInit.
  Context {rc : runConstT}.
  

  Variables (Dr Tr : Z).
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem).
  Variable f : nat.
  #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -112)).
  Hypothesis PRE0 : GzZrC0.ZCPRE Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDr : 112 <= Dr.
  Variable ra1 : word.
  Hypothesis PRE1 : GzZrC0.ZCPRE (Dr - 112) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B.
  Hypothesis H_ENTRY : GzReadLoopInvP.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.

   
  Lemma rl1_init : GzReadLoopInvP.INIT_stmt (rc:=rc) Dr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
                     s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Proof using PRE0 HDr PRE1 H_ENTRY.
    intros MU WM MI1 ST1 FR1 HREP HIH HRI HWQ HUI HMO HWB HCP HEA HBND HSZ HF2 (junk & HJ).
    pose proof H_ENTRY as HEN.
    destruct HEN as (E1 & E2 & _ & E4 & E5 & E6 & E7 & E8 & _ & _ & _ & _ & E13 & _ & _ & _ & _ & _ & E19 & _).
    assert (PF : ATOP <= lo /\ lo <= bv_unsigned sp - Dr /\ tp = Z_to_bv 64 GzCallConcP.gzc_RATP
                 /\ bv_unsigned sp <= 2^47)
      by (eapply GzReadLoopInv1bP.rl1_pre0_facts; exact PRE0).
    destruct PF as (HAT & _ & _ & _).
    pose proof PRE0 as [DP _]. destruct DP as (RH0 & _).
    pose proof (GzReadLen0P.rl0_magree_of_munch1 m0 m1 (bv_unsigned sp - 112) (bv_unsigned sp) MU WM) as MA.
     
    assert (UFP : forall a, gzfp (Lof d0 LBL0) p g0 a -> m1 (wa a) = m0 (wa a)).
    { intros a Ha.
      assert (Hlt : 0 <= a < bv_unsigned sp - 112).
      { destruct Ha as [Ha | (b0 & k0 & Hb & Hbs & Hk & Ha)]; [lia|].
        destruct HIH as (_ & HIN & _). destruct (HIN b0 Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GzCallConcP.gzc_rheap_below st0 (LB ++ LBL0) m0 k0 RH0 Hin) as (HA0 & _ & HBk). lia. }
      apply (GzReadLen0P.rl0_munch1_word m0 m1 _ _ (wa a) MU). rewrite wa_unsigned by lia. left. lia. }
    split; [|split; [|split; [|split]]].
    -  
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj FR1 (conj _ (conj _ (conj _ _))))))))).
      + intros D T ra' HD0 HD HT0 HT Hra.
        exact (GzZrC9a.zpre_next (Dr - 112) 0 D T m1 st0 d0 LB LBL0 ra1 ra' spk tp fc0 lo B (fun _ => False) st0 d0 m1
                 LBL0 fc0 PRE1
                 (GzZrC1b.cpost_refl (Dr - 112) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B (fun _ => False) PRE1
                    ltac:(lia))
                 (fun a H => False_ind _ H) ltac:(lia) Hra eq_refl eq_refl (Z.le_refl _) HT).
      + exact (GzZrC1b.cpost_refl (Dr - 112) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B _ PRE1 ltac:(lia)).
      + intros k Hk. left. exact Hk.
      + intros x e k _ _ Ekx. exact (LibBlkMap.bmap_In _ _ _ _ Ekx).
      + intros a Ha. left. exact Ha.
      + lia.
      + intros b0 _ _. reflexivity.
      + unfold GzReadP.GZREAD_TICKS_S, GzReadPW2.GZREAD_TICKS_W. lia.
      + intros x e L. left. exact L.
    -  
      split.
      { exact (GzStateP.gzrep_agree PS _ _ m0 m1 (Lof d0 LBL0) (Lof d0 LBL0) p g0 GzReadFrameP.gz_defrepC_heap_frame
                 GzReadFrameP.gz_infrepC_heap_frame HREP WM (fun _ _ => eq_refl) UFP). }
      split; [exact HIH|]. split; [exact (conj HRI HMO)|]. split; [exact (conj HWB (conj HWQ HUI))|].
      split; [exact HCP|]. split; [exact HF2|]. split; [exact HEA | exact HSZ].
    -  
      assert (HJ1 : rw_cells PS m1 b [CB (Z.to_nat len) junk]).
      { apply (DrvAgree.rw_cells_magree PS _ m0 m1 _ _ MA HJ). cbn [cells_size csize]. intros a Ha.
        assert (HB : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; lia).
        pose proof (E19 a HB). lia. }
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
      exact E13.
  Qed.
End ReadInit.
