(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_lib PA_model PA_minv USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunFacts ZHooksS GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSExitErrnoP ZliftSRefileP SysCellsP GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit GzqStmtSU GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzqLeafPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A49_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf GzqS GzWriteRun GzWrite_m GzBoundS_proof GzErrorRun GzSetparamsBoundS GzFlushM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzFlushPS GzFlushPS5K.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSeekSU GzFlushSU5K.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSUf GzRefileMachSU SU_A37_proof GzPutArmSitesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2_proof hget0_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ExitKitUS SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A49_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A49.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma S49_ENTRY_arm : SU_ARM_ENTRY 49 = S49_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma mf_sd_pc49 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma vm_wf_sd_pc49 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc49 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. destruct DI as [W L A H0 B I]. constructor.
  - apply vm_wf_sd_pc49; [exact W| exact R].
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H0.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.
Lemma cells_size_map_C8_49 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.
Lemma choice_val49 : forall b (n : N), 0 <= b -> Z.of_N (Z.to_N b mod n) = b mod Z.of_N n.
Proof. intros b n B. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

 
Lemma signed_lit49 : forall z, -2^63 <= z < 2^63 -> bv_signed (Z_to_bv 64 z) = z.
Proof.
  intros z R. rewrite zb_signed, unsigned_lit_wrap.
  destruct (Z.le_gt_cases 0 z) as [P|P].
  - rewrite (Z.mod_small z) by lia. rewrite (proj2 (Z.ltb_lt z (2^63))) by lia. reflexivity.
  - replace (z mod 2^64) with (z + 2^64)
      by (rewrite <- (Z.mod_add z 1 (2^64)) by lia; rewrite Z.mod_small by lia; lia).
    rewrite (proj2 (Z.ltb_ge (z + 2^64) (2^63))) by lia. lia.
Qed.

 
Lemma mod64_s32_49 : forall r, -2^31 <= r < 2^31 -> (r mod 2^64 =? 0) = (r =? 0).
Proof.
  intros r R. destruct (Z.le_gt_cases 0 r) as [P|P].
  - rewrite Z.mod_small by lia. reflexivity.
  - replace (r mod 2^64) with (r + 2^64)
      by (rewrite <- (Z.mod_add r 1 (2^64)) by lia; rewrite Z.mod_small by lia; lia).
    destruct (Z.eqb_spec (r + 2^64) 0); destruct (Z.eqb_spec r 0); first [reflexivity | (exfalso; lia)].
Qed.

Lemma z64_mod49 : forall r, Z_to_bv 64 r = Z_to_bv 64 (r mod 2^64).
Proof. intros r. rewrite <- unsigned_lit_wrap. symmetry. apply Z_to_bv_bv_unsigned. Qed.

Section SU49.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis Z49S : zstepS 49%N = ArmsGz4951S.op_gz_flush raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK49S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 49%N.
  Hypothesis BKK49S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 49%N.
  Hypothesis HGET0 : hget0_siteSU.hget0_siteSU_stmt.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
   
  Variable GZFLUSH_STACK_SU : Z.
  Hypothesis GZF_LE : 0 <= GZFLUSH_STACK_SU <= ARM_STACK_SU.
  Hypothesis GZFL_K : @GzFlushSU5K.gzflush_spec_sU5K_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzflush
      GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU
      GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GZFLUSH_STACK_SU.
   
  Hypothesis COMP_B : GzWriteRun.gz_comp_run_L_b_stmt.
  Hypothesis ZERO_B : GzWriteRun.gz_zero_run_fine_b_stmt.

   
  Lemma run_flushLK49 : forall g fl, (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzStateS.gz_u32 (GzStateS.gz_have g) -> GzBoundS.gz_bndU g ->
    GzRunFacts.gz_runL 16 16 ZHooksD.G0 (fun hk => GzFlushM.gzflush_m hk g fl) (GzStateS.gz_blks g)
      (fun r kept => Permutation (GzStateS.gz_blks (snd r)) kept).
  Proof using ZERO_B COMP_B.
    intros g fl HW HU BND. unfold GzFlushM.gzflush_m.
    assert (CP : forall g2 fl2 kept, GzWriteRun.gz_wokw g2 -> 0 <= fl2 <= 5 -> Permutation (GzStateS.gz_blks g2) kept ->
              GzRunFacts.gz_runL 8 8 ZHooksD.G0
                (fun hk => GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 fl2) kept
                (fun r kept' => Permutation (GzStateS.gz_blks (snd r)) kept')).
    { intros g2 fl2 kept W2 HF2 P2. eapply GzRunFacts.gz_runL_perm; [exact P2| intros a k k' Pk Hk; eapply perm_trans; [exact Hk| exact Pk]|].
      pose proof (COMP_B g2 fl2 W2 HF2) as CB.
      eapply (GzRunFacts.gz_runL_weaken 8 8 8 8); [lia| lia| | exact CB].
      intros a k (WR & _). exact (proj1 (proj2 WR)). }
    match goal with |- GzRunFacts.gz_runL _ _ _ (fun hk => if ?c then _ else _) _ _ => destruct c eqn:B end.
    - apply GzRunFacts.gz_runL_ret; [lia| lia| apply Permutation_refl].
    - assert (HM : GzStateS.gz_mode g = GzStateS.GZ_WRITE).
      { apply Bool.orb_false_iff in B as [B _]. apply Bool.negb_false_iff in B. apply Z.eqb_eq in B. exact B. }
      pose proof (HW HM) as W0.
      eapply (GzRunFacts.gz_runL_weaken (0 + 16) (0 + 16) 16 16); [lia| lia| intros a k Hk; exact Hk|].
      eapply (GzRunFacts.gz_runL_bind 0 0 16 16); [lia| apply GzErrorRun.gz_error_none_runL; [exact (proj1 (proj2 W0))| apply Permutation_refl]|].
      intros g1 kept1 [P1 E1]. cbv beta.
      assert (W1 : GzWriteRun.gz_wokw g1) by (rewrite E1; apply GzErrorRun.gz_error_m_wokw; exact W0).
      assert (BND1 : GzBoundS.gz_bndU g1) by (rewrite E1; exact BND).
      assert (HU1 : GzStateS.gz_u32 (GzStateS.gz_have g1)) by (rewrite E1; exact HU).
      match goal with |- GzRunFacts.gz_runL _ _ _ (fun hk => if ?c then _ else _) _ _ => destruct c eqn:F end.
      + apply GzRunFacts.gz_runL_ret; [lia| lia| exact P1].
      + assert (HF : 0 <= fl <= 5).
        { apply Bool.orb_false_iff in F as [F1 F2]. apply Z.ltb_ge in F1. apply Z.ltb_ge in F2.
          unfold GzWrite_m.ZW_FINISH in F2. lia. }
        destruct (GzStateS.gz_skip g1 =? 0) eqn:SK.
        * eapply (GzRunFacts.gz_runL_weaken (0 + 8) (0 + 8) 16 16); [lia| lia| intros a k Hk; exact Hk|].
          eapply (GzRunFacts.gz_runL_bind 0 0 8 8); [lia|
            apply GzRunFacts.gz_runL_ret with (R := fun p kept => p = (0, g1) /\ Permutation (GzStateS.gz_blks g1) kept);
              [lia| lia| split; [reflexivity| exact P1]]|].
          intros p kept2 [-> P2]. cbv beta iota. cbn [negb andb].
          eapply (GzRunFacts.gz_runL_weaken (8 + 0) (8 + 0) 8 8); [lia| lia| intros a k Hk; exact Hk|].
          eapply (GzRunFacts.gz_runL_bind 8 8 0 0); [lia| exact (CP g1 fl kept2 W1 HF P2)|].
          intros [r3 g3] kept3 P3. cbv beta iota. apply GzRunFacts.gz_runL_ret; [lia| lia| exact P3].
        * assert (HS : 0 < GzStateS.gz_skip g1).
          { destruct W1 as [Wk _]. unfold GzWrite_m.gz_wok in Wk. destruct Wk as (_ & _ & _ & _ & Hsk & _).
            apply Z.eqb_neq in SK. lia. }
          pose proof (ZERO_B g1 W1 HS BND1 HU1) as ZB.
          eapply (GzRunFacts.gz_runLd_bind (fun r => if GzStateS.gz_size (snd r) =? 0 then 7 else 8) (fun _ => 8) 8 8 16);
            [lia| intros a; cbv beta; destruct (GzStateS.gz_size (snd a) =? 0); lia|
             (eapply GzRunFacts.gz_runLd_perm; [exact P1| | exact ZB];
              intros a k k' Pk ((Wa & Pa & Sa) & La & Ua);
              split; [split; [exact Wa| split; [eapply perm_trans; [exact Pa| exact Pk]| exact Sa]]| split; [exact La| exact Ua]])|].
          intros [r g2] kept2 ((W2 & P2 & _) & _). cbv beta iota. cbn [negb andb].
          destruct (r =? -1).
          -- apply GzRunFacts.gz_runL_ret; [lia| lia| exact P2].
          -- eapply (GzRunFacts.gz_runL_weaken (8 + 0) (8 + 0) 8 8); [lia| lia| intros a k Hk; exact Hk|].
             eapply (GzRunFacts.gz_runL_bind 8 8 0 0); [lia| exact (CP g2 fl kept2 W2 HF P2)|].
             intros [r3 g3] kept3 P3. cbv beta iota. apply GzRunFacts.gz_runL_ret; [lia| lia| exact P3].
  Qed.

  

  Lemma gzflush_bound49 : forall g fl (gh gh' : ZHooksS.zgS) r g',
    GzStateS.gz_u32 (GzStateS.gz_have g) -> (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzBoundS.gz_lowU g -> GzBoundS.gz_sum g < 2^62 ->
    SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzFlushM.gzflush_m (ZHooksS.hooksS ZHooksD.G0) g fl gh = Prog.MRet ((r, g'), gh') ->
    GzSetparamsBoundS.spb g g' /\ (GzStateS.gz_mode g <> GzStateS.GZ_WRITE -> g' = g)
    /\ (r = GzWrite_m.ZW_STREAM_ERROR \/ r = GzStateS.gz_err g').
  Proof using ZERO_B COMP_B.
    intros g fl gh gh' r g' HU WM LOW SUM SW H. unfold GzFlushM.gzflush_m in H.
    assert (P0 : GzSetparamsBoundS.spb g g) by (split; [exact LOW|]; split; [lia | reflexivity]).
    match type of H with context [if ?c then _ else _] => destruct c eqn:C0 end.
    { cbv [ZIface.sret] in H. injection H as E1 E2 E3. subst r g'.
      split; [exact P0|]. split; [intros _; reflexivity| left; reflexivity]. }
    apply orb_false_iff in C0 as [C0 _]. apply negb_false_iff, Z.eqb_eq in C0. pose proof (WM C0) as W0.
    cbv [ZIface.sbind] in H. apply GzSetparamsBoundS.mbind_ret_invB in H as ([g1 s1] & H1 & H). cbn [fst snd] in H.
    destruct (GzSetparamsBoundS.err_none_stepB g Z_OK gh s1 g1 SW H1) as (EG1 & SW1). subst g1.
    assert (P1 : GzSetparamsBoundS.spb g (GzStateS.gz_error_m g Z_OK None None))
      by (eapply GzSetparamsBoundS.spb_fields; [reflexivity .. | exact P0]).
    assert (W1 : GzWriteRun.gz_wokw (GzStateS.gz_error_m g Z_OK None None)) by (apply GzSetparamsBoundS.err_none_wokwB; exact W0).
    set (g1 := GzStateS.gz_error_m g Z_OK None None) in *.
    match type of H with context [if ?c then _ else _] => destruct c eqn:CF end.
    { cbv [ZIface.sret] in H. injection H as E1 E2 E3. subst r g'.
      split; [exact P1|]. split; [intros X; exfalso; exact (X C0)| left; reflexivity]. }
    assert (HF : 0 <= fl <= 5).
    { apply orb_false_iff in CF as [F1 F2]. apply Z.ltb_ge in F1. apply Z.ltb_ge in F2.
      unfold GzWrite_m.ZW_FINISH in F2. lia. }
    apply GzSetparamsBoundS.mbind_ret_invB in H as ([[r1 g2] s2] & H2 & H). cbn [fst snd] in H.
     
    assert (Q2 : GzSetparamsBoundS.spb g g2 /\ GzWriteRun.gz_wokw g2 /\ SysState.sys_wf (ZHooksS.gs_sys s2)).
    { destruct (GzStateS.gz_skip g1 =? 0) eqn:CS.
      - cbv [ZIface.sret] in H2. injection H2 as E1 E2 E3. subst. split; [exact P1|]. split; [exact W1 | exact SW1].
      - apply Z.eqb_neq in CS. destruct P1 as ((LS & LP) & S1 & M1).
        assert (BND : GzBoundS.gz_bndU g1).
        { split; [split; assumption|]. unfold GzBoundS.GZ_BND. lia. }
        assert (U32 : GzStateS.gz_u32 (GzStateS.gz_have g1)) by (change (GzStateS.gz_u32 (GzStateS.gz_have g)); exact HU).
        destruct (ZERO_B g1 W1 ltac:(lia) BND U32 s1 SW1)
          as (a & gh2 & es & E & _ & _ & _ & _ & _ & _ & _ & _ & SW2 & (WR & LK & SK)).
        cbv beta in E. rewrite E in H2. injection H2 as E1 E2. subst a s2.
        destruct WR as (WW & _ & _ & _). cbn [snd] in WW, LK, SK.
        split; [| split; [exact WW | exact SW2]].
        split; [exact (LK (conj LS LP))|]. split; [lia|].
        destruct WW as ((MW & _) & _). rewrite MW, C0. reflexivity. }
    destruct Q2 as (P2 & W2 & SW2).
    match type of H with context [if ?c then _ else _] => destruct c end.
    { cbv [ZIface.sret] in H. injection H as E1 E2 E3. subst r g'.
      split; [exact P2|]. split; [intros X; exfalso; exact (X C0)| right; reflexivity]. }
    apply GzSetparamsBoundS.mbind_ret_invB in H as ([[r4 g4] s4] & H4 & H3). cbn [fst snd] in H3.
    cbv [ZIface.sret] in H3. injection H3 as E1 E2 E3. subst r g'.
    destruct (COMP_B g2 fl W2 HF s2 SW2)
      as (a & gh4 & es & E & _ & _ & _ & _ & _ & _ & _ & _ & _ & (WR & LK & SK)).
    cbv beta in E. rewrite E in H4. injection H4 as E1 E2. subst a s4.
    destruct WR as (WW & _ & _ & _). cbn [snd] in WW, LK, SK.
    destruct P2 as (L2 & S2 & M2).
    split; [| split; [intros X; exfalso; exact (X C0)| right; reflexivity]].
    split; [exact (LK L2)|]. split; [lia|]. destruct WW as ((MW & _) & _). rewrite MW, C0. reflexivity.
  Qed.

   
  Lemma presSU_of_munchG49 : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME) ->
    GLOBALS_TOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> Wp a /\ ac_sp F - SU_DS_FRAME <= a) Wl ->
    presSU F Wp m m'.
  Proof.
    intros F Wp Wl m m' KB GT MU WM FW a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (~ Wp x \/ x < ac_sp F - SU_DS_FRAME) -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] Wr IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. destruct (F1 x R) as [F1a F1b]. destruct Hx as [Hx|Hx]; [apply Hx; exact F1a| lia]. }
    apply OUT. unfold pclientSU in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; exact H2| right| right].
    - destruct HC as (b & Hb & Hr). exact (KB b a Hb Hr).
    - unfold PRELRO_LO in HC. lia.
  Qed.

  Lemma presSU_monoG49 : forall F (W W' : Z -> Prop) (m m' : mem), presSU F W m m' -> (forall a, W a -> W' a) -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

  Theorem su49_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 49%N.
  Proof.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
     
    assert (FSZ0 : (28 <= 49)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX).
    { intros H. first [ exact (FSZ H) | exact (proj1 (FSZ H)) ]. }
    clear FSZ. rename FSZ0 into FSZ.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((49 =? 27)%N) with false. change ((28 <=? 49)%N) with true. cbv iota.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))).
    rewrite Z49S. unfold ArmsGz4951S.op_gz_flush.
    rewrite S49_ENTRY_arm.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss49_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (HGET0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ (ac_sp F - SU_DS_FRAME));
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU49_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (MF2 : mf 0 d d2).
    { apply mf_sd_pc49. pose proof (vw_cur _ (di_wf _ DI)) as CUR. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    rewrite (ret_pc_even S49_RET_HGET) by (unfold S49_RET_HGET; cbn; lia).
    assert (DI2 : dinv d2).
    { apply dinv_sd_pc49; [exact DI|]. pose proof (vw_cur _ (di_wf _ DI)) as CUR.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
     
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22
                       & IB32 & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & G232).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.u8_pre_ofA hp F d2 st m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (E21 & E22 & E23 & E24 & E25 & _).
    set (P2 := to_bytes (d_prog d2)) in *.
    assert (PB2 : u8ro psegsUS m2 (mv_prog c2) P2) by (rewrite E21; exact PAY2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (UB5 & REL5 & WF5 & K5).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind _ (A26D.choiceD 9)); [intros st0; apply A26D.dsl_choice_run|].
    assert (CH5 : A26D.choiceD 9 d2 = ((Z.to_N (fst (A26D.u8D d2)) mod 9)%N, snd (A26D.u8D d2)))
      by (unfold A26D.choiceD; destruct (A26D.u8D d2); reflexivity).
    rewrite CH5. cbn [fst snd].
    set (b := fst (A26D.u8D d2)) in *. set (d5 := snd (A26D.u8D d2)) in *.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    apply ss49_s1.
    eapply evt_cut; [eapply (U_u8.dsl_u8_spec (ac_sp F + SU_V_OFF) c2 P2 m2); [exact V2| exact PB2| exact MEMI2| exact PRE2]|].
    cbv beta. intros ms5 (y81 & y82 & y83 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5).
    rewrite (ret_pc_even S49_RET_U8) by (unfold S49_RET_U8; cbn; lia).
    rewrite <- UB5.
    set (c5 := set_pc c2 (U_u8.u8_pc c2)) in *.
    assert (BR : 0 <= b < 256) by (rewrite UB5; apply U_u8.u8_val_range).
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); pose proof (vw_cur _ (di_wf _ DI)); lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d2) as PS5.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS5 PC2) as MF5.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PS5 PC2 DI2) as DI5.
    assert (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST2| exact MU5| exact WM5| cbn; split; [unfold SU_V_OFF; lia| exact I]]. }
    assert (DST5 : d_steps d5 = d_steps d2)
      by exact (af_steps _ _ (mf_arm_frame 0 d2 d5 MF5 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof K5 as (KP5 & KC5 & KFE5 & KH5 & KT5 & KA5 & KB5 & KS5 & KN5 & KOB5 & KOW5 & KDG5 & KTE5).
    assert (MC5 : MemInvSUc librep hp F d5 st m5 c5).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d5 st m2 m5 _ c2 c5 AOK MC2 MU5 WM5);
        try first [exact MI5| exact ST5| exact V5| exact REL5| exact WF5| exact KA5| exact KH5| exact KT5| exact KB5| exact KP5
                  | exact KC5| exact KS5| exact KN5| exact DST5| exact (Z.eq_le_incl _ _ (eq_sym DST5))| reflexivity].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_nil. }
     
    assert (SCIO_LO : SU_SC_IO + 32769 <= ac_lo F).
    { pose proof ATOP_range as (AR1 & _).
      assert (E : (SU_SC_IO + 32769 <=? ATOP_MIN) = true) by (vm_compute; reflexivity). apply Z.leb_le in E. lia. }
    assert (SV5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_49 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [| exact MU5| exact WM5
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia]. }
    assert (LOC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [| exact MU5| exact WM5
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]. }
    assert (PRA25 : presSU F (winArmSU F) m2 m5).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.presSU_arm F st LA2 LBL2 m2 m5 _ []); [exact HP2| exact AOK| exact MU5| exact WM5| | intros iv []].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_nil. }
    assert (PRA5 : presSU F (winArmSU F) m m5).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply presSU_monoG49; [exact PR2| intros q X; left; exact X]| exact PRA25]. }
    assert (MFA : arm_frame d d5).
    { assert (M5 : mf (0 + 0) d d5) by (apply (mf_trans 0 0 d d2 d5); [exact MF2| exact MF5| lia| lia]).
      apply (mf_arm_frame (0 + 0) d d5 M5). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia. }
    rewrite (choice_val49 b 9) by lia. change (Z.of_N 9) with 9.
     
    eapply (ss49_s2 _ (ac_sp F - SU_DS_FRAME) pv b m5 FR fc); [exact A0R| exact BR| |].
    -  
      intros PZ. apply evt_done.
      destruct w as [[slot e]|].
      + exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
      + cbv zeta iota. apply implMD_ret. apply evt_done.
        unfold arm_postSU.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
        split; [exists c5; exact MC5|].
        split; [exact SV5|]. split; [exact LOC5|]. split; [exact PRA5| exact MFA].
    -  
      intros PNZ ya12.
      destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
      assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0). rewrite <- PVE in HPA, P0.
       
      assert (DF2 : d_h d2 = d_h d /\ d_blocks d2 = d_blocks d /\ d_alloc_n d2 = d_alloc_n d
                    /\ d_out_bytes d2 = d_out_bytes d /\ d_steps d2 = d_steps d).
      { unfold d2. destruct d; cbn; repeat split. }
      destruct DF2 as (DH2 & DB2 & DN2 & DO2 & DS2).
      assert (DH5 : d_h d5 = d_h d) by (rewrite KH5; exact DH2).
      assert (DB5 : d_blocks d5 = d_blocks d) by (rewrite KB5; exact DB2).
      assert (DN5 : d_alloc_n d5 = d_alloc_n d) by (rewrite KN5; exact DN2).
      assert (DO5 : d_out_bytes d5 = d_out_bytes d) by (rewrite KOB5; exact DO2).
      assert (DS5 : d_steps d5 = d_steps d) by (rewrite DST5; exact DS2).
      assert (MH5 : mv_h c5 = mv_h c) by (unfold c5, c2; vmcbn; reflexivity).
      assert (PWS5 : pws c5 = pws c) by (unfold pws; rewrite MH5; reflexivity).
      cbv zeta iota.
      apply evt_done.
       
      destruct (proj1 (MemInvSUc_NL librep hp F d5 st m5 c5) MC5) as (LAc & LBLc & MNLc & LRc).
      pose proof MNLc as (Vc & RELc & WFc & CHc & SCRc & HPc & BRKc & AEFc & SOc & PAYc & CFGc & B1c & B2c & B3c & ERRc
                          & SOPc & PREc & SYSc & SBc & MEMIc & STc & AUXc & GZBc).
      destruct (LR_KINDS m5 d5 (pws c5) LAc LBLc LRc) as (KEc & KGc & _).
      assert (EIN : In e (d_h d5)).
      { rewrite DH5, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WFc) as HL. rewrite DH5 in HL. lia. }
      pose proof (KEc e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      rewrite HPG. cbv iota.
      assert (HPGc : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_gz g)) by (rewrite DH5, <- EE; exact HPG).
      assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- EE; exact HPG).
      pose proof (KGc slot g SL HPGc) as HINVc. rewrite PWS5, <- PVE in HINVc.
      pose proof HINVc as ((pa5 & ma5 & ia5 & oa5 & nx5 & st5 & jk5 & hw5 & ef5 & rs5 & fn5 & ni5 & no5 & ao5 & pd15 & pd25
                            & zr15 & zr25 & BI5 & _ & _ & _ & _ & _ & RG5 & _) & _).
      assert (PTR : 0 < pv /\ pv mod 8 = 0).
      { split; [lia|].
        destruct BI5 as (k & Lk & Ak & Sk).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPc
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & _).
        rewrite <- Ak. Z.div_mod_to_equations. lia. }
      assert (ROOMc : arm_room d5).
      { pose proof (vw_cur _ WFc) as CURc. destruct ROOM as (_ & RM2 & RM3). split; [lia|]. rewrite DN5, DO5. split; assumption. }
      destruct (LR_BLKS _ _ _ _ _ LRc) as [PERMc LBLRc].
      assert (NDLc : List.NoDup (map blk_id LBLc)).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HPc) as ND. rewrite !map_app in ND.
        apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
      assert (NDc : List.NoDup (map fst (d_blocks d5))) by exact (proj2 (di_ids _ DI5)).
      pose proof (GzInHeapS.gz_in_heap_slotS d5 [] LBLc slot g HPGc NDc PERMc LBLRc NDLc) as GIH.
       
      destruct GR as (GR1 & GR2).
      pose proof (GR2 slot g SL HPGd) as RUNg.
      pose proof (vw_steps _ WFc) as STPc. pose proof (vw_budget _ WFc) as BUDc. pose proof (vw_step_max _ WFc) as SMXc.
      assert (SUM62 : GzBoundS.gz_sum g < 2^62).
      { destruct RUNg as (_ & SUMg). unfold GzBoundS.GZ_STEP in SUMg. rewrite DS5 in STPc.
        destruct SMXc as [SX|[SX|[SX|SX]]]; rewrite SX in BUDc; lia. }
      assert (BNDg : GzBoundS.gz_bndU g) by (split; [exact (proj1 RUNg)| unfold GzBoundS.GZ_BND; lia]).
       
      assert (FLR : -1 <= b mod 9 - 1 < 8) by (pose proof (Z.mod_pos_bound b 9 ltac:(lia)); lia).
      set (fl := b mod 9 - 1) in *.
       
      assert (WOKW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g).
      { intros WM. destruct HINVc as (_ & _ & HW). exact (proj1 (proj2 (HW WM))). }
      pose proof (run_flushLK49 g fl WOKW (proj1 RG5) BNDg) as RUNL.
      pose proof (GzRunFacts.gz_runS_of_runL _ _ _ _ _ _ RUNL) as RUNS.
      pose proof (SysCellsP.sys_cells_wf _ _ _ _ SYSc) as SWFc.
      destruct (RUNS (ZHooksS.gs0 d5) eq_refl SWFc) as (a0' & gh' & EQR & S32R & CFGR & EVR & TKR & NTR & RQR & PKR & SWR & RR).
      pose proof (vw_alloc_n _ WFc) as ANc.
      pose proof (GzArmCallSU.gzarm_sp_roomU F GZFLUSH_STACK_SU AOK GZF_LE) as (SPR & SP16).
      unfold GzArmCallSU.gzarm_spU in SPR, SP16.
       
      assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d5) LBLc) pv g a -> in_block LBLc a).
      { intros a [Ha|(b0 & k & Hb & _ & Lk & Hr)].
        - destruct BI5 as (k & Lk & Ak & Sk). exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)|].
          first [ (clear - Ha Ak Sk; lia) | lia ].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| exact Hr]. }
       
      assert (TKS : ZHooksS.gs_tick gh' = d_alloc_n d5 + Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh'))).
      { rewrite TKR. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        assert (TSM : forall k t, 0 <= t -> t + Z.of_nat k < 2^32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks k t = t + Z.of_nat k).
        { clear. induction k as [|k IH]; intros t H0 H1; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks]; [lia|].
          rewrite IH by lia. rewrite ZliftSRefileP.rf_m32_small by lia. lia. }
        first [ (apply TSM; clear - ANc NTR; lia) | (idtac "SU49_SLOW_TKS"; apply TSM; lia) ]. }
      

      eapply implMD_bind.
      { eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno _ _ ZHooksD.G0 _ d5 a0' gh' st _ _ EQR).
        eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free _ _ ZHooksD.G0 _ snd _ 16 16 d5 slot g st _ _ RUNL).
        - intros a kept P. exact P.
        - exact SWFc.
        - exact HPGc.
        - exact PERMc.
        - exact NDc.
        - exact (proj1 (di_ids _ DI5)).
        - lia.
        - destruct ROOMc as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42. lia.
        -  
          lazymatch goal with
          | |- Monad.implM _ _ _ _ (MS (mkR ?w1 ?w2 ?w3 ?w4 ?w5 ?w6 ?w7 ?w8 ?w9 ?w10 ?w11 ?w12 ?w13 ?w14 ?w15 ?w16 ?w17 ?w18
                                          ?w19 ?w20 ?w21 ?w22 ?w23 ?w24 ?w25 ?w26 ?w27 ?w28 ?w29 ?w30 ?w31) _ _ _ _ _ _) =>
              eapply (GZFL_K w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24
                        w25 w26 w27 w28 w29 w30 w31 FR fc m5 st d5 (ac_lb F ++ LAc) LBLc pv g fl (ac_lo F) (ac_ab F))
          end.
          + apply signed_lit49. lia.
          + unfold GzStateS.gz_s32. lia.
          + split.
            * split; [apply unsigned_lit; exact A0R|].
              split; [exact (proj1 PTR)|].
              split; [exact (proj1 HINVc)|].
              split; [exact GIH|].
              split; [intros RM; exact (proj1 (proj1 (proj2 HINVc) RM))|].
              split; [exact (proj2 (proj2 HINVc))|].
              eapply (GzArmCallSU.minv_gz_call_preU librep hp F d5 st m5 c5 LAc LBLc (ac_sp F - SU_DS_FRAME)
                        GZFLUSH_STACK_SU GzFlushPS.GZFLUSH_TICKS);
                first [ exact AOK | exact MNLc | exact LRc | exact LR_BLKS | exact DI5 | exact ROOMc | exact FRM
                      | exact (GzPutArmSitesU.loc_presSU F m m5 XK PRA5)
                      | exact SPR | exact SP16 | exact (proj1 GZF_LE)
                      | (unfold GzArmCallSU.gzarm_spU; apply Z.le_refl)
                      | (apply Z.leb_le; vm_compute; reflexivity)
                      | (split; apply Z.leb_le; vm_compute; reflexivity)
                      | (vm_compute; reflexivity)
                      | (match goal with |- ?G => idtac "SU49_PRE_LIA" G end; lia)
                      | (match goal with |- ?G => idtac "SU49_PRE_LEFT" G end; fail 1) ].
            * unfold GzHandleSU.gz_ptrU. exact PTR.
          + exact BNDg.
          + first [ (vm_compute; reflexivity)
                  | (rewrite (unsigned_lit RATP) by (unfold RATP; lia); unfold RATP; reflexivity)
                  | (match goal with |- ?G => idtac "SU49_ERRNO" G end; fail 1) ]. }
      cbv beta. intros [r g'] d6 st6 ms6 ((PO6 & RF6) & EA6 & ZX6 & AN6 & SO6 & ZE6).
      cbn [fst snd] in EA6, ZX6, AN6, RF6, ZE6.
      unfold GzFlushPS5K.gzflush_postK in PO6. cbv beta iota in PO6.
      destruct PO6 as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & F6 & fc6 & m6 & LBL6
                       & -> & POST6 & BK6 & LK6 & GZR6 & GIH6 & HR6 & HW6).
       
      pose proof EQR as EQ6. rewrite <- EA6 in EQ6.
      destruct (gzflush_bound49 g fl (ZHooksS.gs0 d5) gh' r g' (proj1 RG5) WOKW (proj1 RUNg) SUM62 SWFc EQ6)
        as ((LOWg' & SUMg' & MODEg') & KEEPg & RESg).
       
      assert (HR6c : GzStateS.gz_mode g' = GzStateS.GZ_READ ->
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC m6 (LibBlkMap.bmap (d_blocks d6) LBL6) pv g').
      { intros RM6. split; [exact (HR6 RM6)|].
        assert (RMg : GzStateS.gz_mode g = GzStateS.GZ_READ) by (rewrite <- MODEg'; exact RM6).
        assert (NWg : GzStateS.gz_mode g <> GzStateS.GZ_WRITE)
          by (intros WM; rewrite RMg in WM; vm_compute in WM; discriminate WM).
        rewrite (KEEPg NWg).
        exact (proj2 (proj1 (proj2 HINVc) RMg)). }
       
      assert (AN69 : d_alloc_n d5 <= d_alloc_n d6 <= d_alloc_n d5 + 16 /\ d_alloc_n d6 < 2^31).
      { rewrite AN6, TKS.
        destruct ROOMc as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42.
        first [ (clear - RM42 ANc NTR; lia) | (idtac "SU49_SLOW_AN69"; lia) ]. }
      assert (AN6R : 0 <= d_alloc_n d6 < 2^31) by (clear - AN69 ANc; lia).
       
      destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d5 d6 st st6 m5 m6 c5 LAc LBLc LBL6
                  (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d5) LBLc) pv g) (ac_sp F - SU_DS_FRAME) fc6 AOK
                  ltac:(unfold GzArmCallSU.gzarm_spU; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) MNLc POST6 XIN ZX6 AN6R SO6)
        as (MNL6 & PRS6 & MAG6 & FRM6 & NDB6 & IDS6).
      pose proof MNL6 as (V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & BRK6 & AEF6 & SO6' & PAY6 & CFG6 & B16 & B26 & B36 & ERR6
                          & SOP6 & PRE6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & GZB6). lazymatch type of GZB6 with _ /\ _ => destruct GZB6 as [GZB6 ASTR6] | _ => idtac end.
      rewrite (ret_pc_even S49_RET_GZFL) by (unfold S49_RET_GZFL; cbn; lia).
       
      unfold ZArmsGen.hstore.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
      set (d7 := sd_h d6 (set_nthN slot (d_h d6) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})) in *.
       
      assert (LOC6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
      { eapply (DrvAgree.rw_cells_magree psegsUS _ m5 m6); [exact MAG6| exact LOC5|].
        cbn [cells_size csize]. intros a Ha. lia. }
      destruct (SU_A37_proof.locals_C4 psegsUS m6 _ loc LOC6) as (lx & ly & lw & Llx & Lly & SPL6).
      assert (CW6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME + 128) [C4 lw]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m6 _ _ 1 1 SPL6) as X. cbn in X. exact X. }
       
      assert (HINV6 : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
                        m6 (LibBlkMap.bmap (d_blocks d6) LBL6) pv g')
        by (split; [exact GZR6| split; [exact HR6c| exact HW6]]).
      destruct (SU_A37_proof.gzrep_gzerror_cells psegsUS _ _ m6 _ pv g' GZR6 ltac:(lia)) as (msg & GEC6).
      assert (MODE6 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true).
      { destruct GZR6 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & _ & _ & _ & _ & _ & _ & _ & _ & _ & MD & _).
        unfold GzqLeaf.gz_mode_ok. destruct MD as [-> | ->]; [reflexivity| apply orb_true_r]. }
       
      assert (PHI : pv + 248 <= ac_sp F - SU_DS_FRAME + 128).
      { destruct GZR6 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & BI & _). destruct BI as (k & Lk & Ak & Sk).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP6
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & R3 & R4 & _).
        pose proof ATOP_lo as ATL.
        first [ (clear - R1 R2 R3 R4 Ak Sk ATL A16 ALO ARS ATR AB47 SPR; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (idtac "SU49_SLOW_PHI"; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
       
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (ss49_s3 _ (ac_sp F - SU_DS_FRAME) (Z_to_bv 64 r) (Z_to_bv 64 pv) lw m6 F6 fc6);
        [exact MEMI6| exact CW6|].
      intros m7 CW7 MU7 WM7 MI7.
      assert (GEC7 : GzqLeaf.gzerror_cells psegsUS m7 pv (GzStateS.gz_mode g') (GzStateS.gz_err g') msg).
      { destruct GEC6 as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
        split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
        split; [eapply (rw_cells_transport psegsUS); [exact C1| exact MU7| exact WM7| cbn [disjoint_from cells_size csize]; lia]|].
        split; [eapply (rw_cells_transport psegsUS); [exact C2| exact MU7| exact WM7| cbn [disjoint_from cells_size csize]; lia]|].
        eapply (rw_cells_transport psegsUS); [exact C3| exact MU7| exact WM7| cbn [disjoint_from cells_size csize]; lia]. }
      eapply (GzqLeafPfU.gzerror_stmtSU_proof _ pv (ac_sp F - SU_DS_FRAME + 128) (GzStateS.gz_mode g') (GzStateS.gz_err g') msg
                m7 F6 fc6).
      { exact MI7. }
      { right. split; [exact GEC7| unfold GzHandleSU.gz_ptrU; exact PTR]. }
      { right. pose proof ATOP_lo as ATL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
        split; [first [ (clear - ATL AR A16 ALO ARS ATR AB47 SPR SP16; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
                      | (idtac "SU49_SLOW_GE1"; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]|].
        split; [first [ (clear - ATL AR A16 ALO ARS ATR AB47 SPR SP16; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia)
                      | (idtac "SU49_SLOW_GE2"; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia) ]|].
        split; [first [ (clear - A16 SP16; unfold SU_DS_FRAME in *; Z.div_mod_to_equations; lia)
                      | (idtac "SU49_SLOW_GE3"; unfold SU_DS_FRAME; Z.div_mod_to_equations; lia) ]|].
        split; [exists (Z_to_bv 64 0); exact CW7| right; first [ (clear - PHI; lia) | (idtac "SU49_SLOW_GE4"; lia) ]]. }
      { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE6 in NS.
        rewrite (proj2 (Z.eqb_neq pv 0)) in NS by (clear - PTR; lia).
        rewrite (proj2 (Z.eqb_neq (ac_sp F - SU_DS_FRAME + 128) 0)) in NS
          by (pose proof ATOP_lo as ATL; clear - PHI PTR; lia).
        cbn in NS. discriminate NS. }
      intros m8 e11 e12 e13 STO CE8 MU8 WM8 MI8.
       
      rewrite (ret_pc_even S49_RET_GZERR) by (unfold S49_RET_GZERR; cbn; lia).
      pose proof GEC7 as (_ & _ & _ & ER7 & _). unfold GzStateS.gz_s32 in ER7.
      eapply (ss49_s4 _ (ac_sp F - SU_DS_FRAME) (GzStateS.gz_err g') (Z_to_bv 64 fl) (Z_to_bv 64 r) m8 F6 fc6);
        [exact ER7| exact MI8| exact CE8|].
      apply evt_done.
       
      assert (MCI8 : MemInvSUc librep hp F d7 st6 m8 c5).
      {  
        destruct (SU_A37_proof.zlift_exit_fields38 d5 d6 ZX6) as (XH6 & XA6 & XS6 & XT6).
         
        pose proof RF6 as RF6c. destruct RF6 as (FR7 & nb & FINC & DB6 & DH6r & PERM7 & NDB6r & NBF).
        pose proof POST6 as ((_ & _ & _ & _ & LBR6 & _) & _).
        assert (NDL6 : List.NoDup (map blk_id LBL6)).
        { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP6) as ND. rewrite !map_app in ND.
          apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
        assert (LKEEP : ZliftSRefileP.gz_lkeep d5 d6 LBLc LBL6) by exact LK6.    
        destruct (ZliftSRefileP.refile_lbl d5 d6 FR7 nb LBLc LBL6 DB6 LBLRc LBR6 NDc NDB6r NDL6 LKEEP) as (NL & ELBL & LRNL).
         
        assert (PV5 : pv = nthN slot (pws c5) 0) by (rewrite PWS5; exact PVE).
        pose proof POST6 as POST6c. rewrite PV5 in POST6c.
        pose proof BI5 as BI5c. try rewrite PV5 in BI5c.
        destruct (GzRefileMachSU.refile_machU hp F d5 d6 st st6 m5 m6 c5 LAc LBLc LBL6 (ac_sp F - SU_DS_FRAME) fc6 slot g g' 16
                    AOK ltac:(unfold GzArmCallSU.gzarm_spU; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) MNLc POST6c SL HPGc
                    BI5c PERMc NDc LBLRc RF6c) as (M2 & M3).
         
        assert (DH7 : d_h d7 = set_nthN slot (d_h d5)
                        {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN slot (d_h d5) h_empty) |}).
        { change (d_h d7) with (set_nthN slot (d_h d6) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}).
          rewrite XH6, DH5, <- EE. reflexivity. }
         
        assert (LR7 : librep m6 d7 (pws c5) LAc LBL6).
        { pose proof (LR_ZTINV _ _ _ _ _ LRc) as ZTI4.
          pose proof ZTI4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSM4). lazymatch type of GSM4 with _ /\ _ => destruct GSM4 as [GSM4 ER5] | _ => idtac end.
          eapply (LR_REFILE_GZ m5 m6 d5 d7 (pws c5) LAc LBLc LBL6 slot g g' (DslZlibS.zt_sys (d_t d6))
                    (DslZlibS.zt_errno (d_t d6)) FR7 nb NL);
            [ exact LRc | exact SL | exact HPGc | exact DH7 | exact XT6 | exact XA6 | exact FINC | exact DB6 | exact ELBL
            | exact LRNL | exact NDc | exact NDB6r | (rewrite DH7; exact PERM7) | idtac | (rewrite <- PV5; exact HINV6) | exact M2
            | exact M3 ].
          eapply (SU_A37_proof.ztinv_refileU d5 d7 slot _ (DslZlibS.zt_sys (d_t d6)) (DslZlibS.zt_errno (d_t d6)) ZTI4 XT6 DH7).
          all: lazymatch goal with
               | |- GzRdErrno.erange _ =>
                   refine (eq_ind_r GzRdErrno.erange (GzWrErrno.gzflush_m_errno ZHooksD.G0 g fl (ZHooksS.gs0 d5) _ gh' _ EQR) ZE6);
                   exact ER5
               | _ => idtac
               end.
          - intros z ds E. cbn in E. discriminate E.
          - intros z s0 E. cbn in E. discriminate E.
          - intros g0 E. cbn in E. injection E as <-. cbn [h_n]. rewrite MODEg', DH5, <- EE. exact (GSM4 e g EIN HPG). }
         
        assert (E6x : nth (N.to_nat slot) (d_h d6) h_empty = e).
        { rewrite XH6, DH5, <- nthN_nth. symmetry. exact EE. }
        assert (HS7 : hs_rel hp (set_nthN slot (d_h d6) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})
                        (mv_h c5)).
        { assert (HS6 : hs_rel hp (d_h d6) (mv_h c5)) by (clear - REL6; unfold vm_rel in REL6; tauto).
          rewrite set_nthN_set_nth. apply (SU_A37_proof.hs_rel_set_nth38 hp _ _ _ _ h_empty HS6).
          rewrite E6x. intros [[k7 p7] n7] (Hk & Hp & Hr & Hn). unfold h_rel. cbn [h_kind h_p h_n].
          rewrite HPG in Hp. pose proof (LR_HP_NZ _ _ Hp) as PNZ7.
          split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; lia|]. split; [exact Hr | exact Hn]. }
        assert (WF7 : vm_wf d7).
        { apply SU_A37_proof.vm_wf_sd_h38;
            [exact WF6 | rewrite set_nthN_set_nth, SU_A37_proof.set_nth_length38; exact (vw_h_len _ WF6) |].
          pose proof (vw_h _ WF6) as FH6. rewrite set_nthN_set_nth. apply Forall_forall. intros x Hx.
          destruct (SU_A37_proof.In_set_nth38 _ _ _ _ Hx) as [->|Hx'].
          - assert (EIN6 : In e (d_h d6)) by (rewrite XH6; exact EIN).
            pose proof (proj1 (Forall_forall _ _) FH6 e EIN6) as (K1 & N1). cbn [h_kind h_n]. rewrite <- HK.
            split; [exact K1 | exact N1].
          - exact (proj1 (Forall_forall _ _) FH6 x Hx'). }
        assert (REL7 : vm_rel hp (ac_pay F) (ac_cfg F) d7 c5) by (apply SU_A37_proof.vm_rel_sd_h38; [exact REL6 | exact HS7]).
         
        assert (GZB7 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h d7) h_empty) = Some (ZO_gz g0) ->
                         GzBoundS.gz_runU (d_steps d7) g0).
        { intros i g0 Hi Hg. change (d_steps d7) with (d_steps d6).
          change (d_h d7) with (set_nthN slot (d_h d6) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}) in Hg.
          rewrite nthN_nth, set_nthN_set_nth in Hg.
          destruct (N.eq_dec i slot) as [->|NEi].
          - rewrite nth_set_nth_same in Hg by (rewrite (vw_h_len _ WF6); lia).
            cbn in Hg. injection Hg as <-. rewrite XS6, DS5.
            replace (d_steps d) with (d_steps d - 1 + 1) by lia.
            apply (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g');
              [ first [ (clear - STPc DS5 GR1; lia) | (idtac "SU49_SLOW_RS1"; lia) ]
              | exact RUNg| exact LOWg'
              | unfold GzBoundS.GZ_STEP; first [ (clear - SUMg'; lia) | (idtac "SU49_SLOW_RS2"; lia) ] ].
          - rewrite nth_set_nth_other in Hg by (clear - NEi; lia).
            rewrite <- nthN_nth in Hg. exact (GZB6 i g0 Hi Hg). }
        assert (MNL7 : MemInvSUcNL hp F d7 st6 m6 c5 LAc LBL6 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d7)))).
        { split; [exact V6|]. split; [exact REL7|]. split; [exact WF7|]. split; [exact CH6|]. split; [exact SCR6|].
          split; [exact HP6|]. split; [exact BRK6|]. split; [exact AEF6|]. split; [exact SO6'|]. split; [exact PAY6|].
          split; [exact CFG6|]. split; [exact B16|]. split; [exact B26|]. split; [exact B36|]. split; [exact ERR6|].
          split; [exact SOP6|]. split; [exact PRE6|]. split; [exact SYS6|]. split; [exact SB6|]. split; [exact MEMI6|].
          split; [exact ST6|]. split; [exact AUX6 | lazymatch goal with |- _ /\ _ => split; [exact GZB7 | exact ASTR6] | _ => exact GZB7 end]. }
        assert (MCI6 : MemInvSUc librep hp F d7 st6 m6 c5).
        { apply (proj2 (MemInvSUc_NL librep hp F d7 st6 m6 c5)). exists LAc, LBL6. split; [exact MNL7 | exact LR7]. }
         
        replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in MU8 by lia.
        assert (MU68 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] m6 m8)
          by (eapply munch_trans; [exact MU7 | exact MU8]).
        assert (WM68 : wmono psegsUS m6 m8) by (eapply wmono_trans; [exact WM7 | exact WM8]).
        assert (ST8 : stk psegsUS m8 (ac_lo F) (ac_sp F)).
        { destruct (stk_split psegsUS m6 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F) ST6
                      ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SA8 SB8].
          destruct (stk_split psegsUS m6 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 132) (ac_sp F) SB8
                      ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [_ SC8].
          pose proof (stk_of_rw_cells psegsUS m8 _ _ CE8) as SM8. rewrite SU_A37_proof.cells_size_C4_38 in SM8.
          replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in SM8 by lia.
          eapply (stk_merge psegsUS m8 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F));
            [ eapply (stk_transport_disjoint psegsUS); [exact SA8 | exact MU68 | exact WM68 | cbn [disjoint_from]; lia]
            | eapply (stk_merge psegsUS m8 _ (ac_sp F - SU_DS_FRAME + 132) (ac_sp F));
                [ exact SM8
                | eapply (stk_transport_disjoint psegsUS); [exact SC8 | exact MU68 | exact WM68 | cbn [disjoint_from]; lia]
                | unfold ARM_STACK_SU, SU_DS_FRAME in *; lia ]
            | unfold ARM_STACK_SU, SU_DS_FRAME in *; lia ]. }
        assert (V8 : VAT psegsUS m8 (ac_sp F + SU_V_OFF) c5).
        { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V6 | exact MU68 | exact WM68 |].
          rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME in *; lia. }
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d7 d7 st6 m6 m8
                  [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] c5 c5);
          first [ exact AOK | exact MCI6 | exact MU68 | exact WM68 | exact MI8 | exact ST8 | exact V8 | exact REL7
                | exact WF7 | reflexivity | apply Z.le_refl
                | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia)
                | (match goal with |- ?G => idtac "MCI7_LEFT" G end; fail 1) ]. }
       
      assert (LX8 : rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME) [CB 128 lx]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m6 _ _ 0 1 SPL6) as X. cbn in X. rewrite ?Z.add_0_r in X.
        eapply (rw_cells_transport psegsUS); [| exact MU8| exact WM8| cbn [cells_size csize disjoint_from]; lia].
        eapply (rw_cells_transport psegsUS); [exact X| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia]. }
      assert (LY8 : rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME + 132) [CB 116 ly]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m6 _ _ 2 1 SPL6) as X. cbn in X.
        eapply (rw_cells_transport psegsUS); [| exact MU8| exact WM8| cbn [cells_size csize disjoint_from]; lia].
        eapply (rw_cells_transport psegsUS); [exact X| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia]. }
      assert (LOC8 : rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)]).
      { apply SU_A37_proof.locals_merge; [exact Llx| exact Lly|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m8 _ [CB 128 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 ly])).
        split; [exact LX8|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m8 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g'))] [CB 116 ly])).
        split.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; lia) end. exact CE8.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 132) by (cbn; lia) end. exact LY8. }
      assert (SV8 : rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
      { pose proof (cells_size_map_C8_49 sv) as CS. rewrite LSV in CS.
        eapply (rw_cells_transport psegsUS); [| exact MU8| exact WM8| cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia].
        eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia].
        eapply (DrvAgree.rw_cells_magree psegsUS _ m5 m6); [exact MAG6| exact SV5|].
        intros a Ha. unfold SU_DS_SAVES_OFF in *. lia. }
      assert (FR8 : rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME)
                      ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv)).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS m8 _ _ _)). split; [exact LOC8|].
        match goal with |- rw_cells _ _ ?A _ =>
          replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
        exact SV8. }
       
      assert (ERR7 : -2^31 <= GzStateS.gz_err g' < 2^31) by (clear - ER7; lia).
      assert (RR32 : -2^31 <= r < 2^31).
      { destruct RESg as [-> | ->]; [unfold GzWrite_m.ZW_STREAM_ERROR; lia| exact ERR7]. }
      assert (FLR32 : -2^31 <= fl < 2^31) by (clear - FLR; lia).
      assert (OB7 : d_out_bytes d7 + 239 < 2^63).
      { assert (E : d_out_bytes d7 = d_out_bytes d5) by (subst d7; rewrite ZX6; reflexivity).
        destruct ROOMc as (_ & _ & RM43). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM43.
        first [ (clear - E RM43; lia) | (idtac "SU49_SLOW_OB7"; lia) ]. }
       
      assert (EN7 : GzqS.gz_errnum g' = GzStateS.gz_err g').
      { unfold GzqS.gz_errnum.
        change (GzqS.gz_valid g') with (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g')). rewrite MODE6. reflexivity. }
      rewrite EN7.
       
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d7 st6 m8 c5
                  SU_A49_note.ZF_gz_flush49
                  (SU_A49_note.fl49_line fl r (GzStateS.gz_err g'))
                  (SU_A49_note.fl49_args fl r (GzStateS.gz_err g'))
                  S49_FMT [] ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv));
          [ exact AOK
          | exact MCI8
          | exact FR8
          | pose proof (cells_size_map_C8_49 sv) as CS; rewrite LSV in CS; cbn [cells_size app csize];
            first [ (clear - CS; unfold SU_DS_FRAME in *; lia) | (idtac "SU49_SLOW_N1"; unfold SU_DS_FRAME in *; lia) ]
          | unfold SU_DS_FRAME; clear - A16; lia
          | first [ (clear - A16 ALO ARS ATR AB47 SPR SP16; lia) | (idtac "SU49_SLOW_N3"; lia) ]
          | first [ (clear - A16 ALO ARS ATR AB47 SPR SP16; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia)
                  | (idtac "SU49_SLOW_N4"; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia) ]
          | cbn [u64s map app concat]; apply bytes_at_nil;
            pose proof ATOP_lo as ATL; pose proof (@ATOP_range rc) as AR; unfold ATOP_MIN, ATOP_MAX in AR;
            first [ (clear - ATL AR A16 ALO ARS ATR AB47 SPR SP16; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia)
                  | (idtac "SU49_SLOW_N5"; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia) ]
          | exact SU_A49_note.fl49_fmt_static
          | apply SU_A49_note.fl49_args_static; clear - FLR32 RR32 ERR7; lia
          | apply SU_A49_note.fl49_renders; clear - FLR32 RR32 ERR7; lia
          | apply SU_A49_note.fl49_fp_calls
          | apply SU_A49_note.fl49_line_len
          | apply SU_A49_note.fl49_line_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME;
            first [ (clear - A16 ALO ARS ATR AB47 SPR SP16; lia) | (idtac "SU49_SLOW_N6"; lia) ]
          | exact OB7
          | exact FRM6 ]. }
      cbv beta. intros [] d9 st9 ms9 PO9.
      destruct PO9 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR9 & fc9 & m9 & -> & FC9 & Ed9
                       & MC9 & FRM9 & PR89 & MU9 & WM9).
      cbn [snd] in Ed9. subst d9. cbn [snd] in MC9.
       
      assert (PCc : d_pc d5 <= d_fe d5) by (destruct ROOMc as (RP & _); exact RP).
      assert (PC6 : d_pc d6 <= d_fe d6) by (rewrite ZX6; cbn; exact PCc).
      assert (MF56 : mf 16 d5 d6).
      { clear - ZX6 AN69 PCc. clearbody d5. rewrite ZX6. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
      assert (MF67 : mf 0 d6 d7).
      { clear - PC6. subst d7. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
      assert (PC7 : d_pc d7 <= d_fe d7) by (subst d7; cbn; exact PC6).
      set (ln49 := SU_A49_note.fl49_line fl r (GzStateS.gz_err g')) in *.
      pose proof (SU_A49_note.fl49_line_len fl r (GzStateS.gz_err g')) as LL1. fold ln49 in LL1.
      assert (MF79 : mf 1 d7 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true ln49 d7))
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [first [ (clear - LL1; lia) | lia ]| exact PC7]).
      assert (MF09 : mf (0 + 0 + 16 + 0 + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true ln49 d7)).
      { clear - MF2 MF5 MF56 MF67 MF79.
        eapply mf_trans; [| exact MF79| lia| lia].
        eapply mf_trans; [| exact MF67| lia| lia].
        eapply mf_trans; [| exact MF56| lia| lia].
        eapply mf_trans; [exact MF2| exact MF5| lia| lia]. }
      assert (AF9 : arm_frame d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true ln49 d7))
        by (clear - MF09; eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
       
      assert (KB9 : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
      { intros bk a9 Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPc (in_or_app _ _ _ (or_introl Hb)))
          as (_ & _ & _ & R4 & _). pose proof ATOP_lo as ATL.
        first [ (clear - R4 Hr ATL A16 ALO ARS ATR AB47 SPR; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (idtac "SU49_SLOW_KB9"; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
      assert (GT9 : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME).
      { pose proof ATOP_lo as ATL.
        first [ (clear - ATL A16 ALO ARS ATR AB47 SPR SCIO_LO; unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (idtac "SU49_SLOW_GT9"; unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
      assert (PR67 : presSU F (winArmSU F) m6 m7).
      { eapply presSU_of_munchG49; [exact KB9| exact GT9| exact MU7| exact WM7|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq. clear - Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
      assert (PR78 : presSU F (winArmSU F) m7 m8).
      { eapply presSU_of_munchG49; [exact KB9| exact GT9| exact MU8| exact WM8|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq. clear - Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
      assert (PR09 : presSU F (winArmSU F) m m9).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply presSU_monoG49; [exact PR89| intros q X; left; exact X]].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact PR78].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact PR67].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA5| exact PRS6]. }
       
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM9) as [LO9 SV9].
      match type of SV9 with rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV9
          by (clear - A16; cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
       
      rewrite (ret_pc_even S49_RET_NOTE) by (unfold S49_RET_NOTE; cbn; lia).
      apply implMD_ret.
      rewrite (z64_mod49 r).
      eapply (ss49_s5 _ (ac_sp F - SU_DS_FRAME) (r mod 2^64) m9 FR9 fc9); [apply Z.mod_pos_bound; lia|].
      apply evt_done.
       
      assert (EQRC : (if r mod 2^64 =? 0 then 0 else 1) = (if r =? 0 then DSL_OK else DSL_LIBERR)).
      { rewrite (mod64_s32_49 r RR32). destruct (r =? 0); reflexivity. }
      rewrite EQRC.
      unfold arm_postSU. cbv beta iota.
      do 31 eexists.
      split; [reflexivity|].
      split; [exact FC9|].
      split; [destruct (r =? 0); cbv [DSL_OK DSL_LIBERR]; first [ reflexivity | lia ]|].
      split; [eexists; exact MC9|].
      split; [exact SV9|].
      split; [exact LO9|].
      split; [exact PR09| exact AF9].
  Qed.

  Theorem SU_A49_proof : SU_A49.SU_A49_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold SU_A49.SU_A49_stmt. eapply arm_stmtSUxB_of0; [exact su49_core | exact BK49S | exact BKK49S].
  Qed.
End SU49.
