(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.                              
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.                              
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState ITree Nodes Decode RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP MPaths STree Malloc Stdio Driver
  PState Prog StepB KLink KEv ModelInv EquivShared EquivProg RSim RSimProg PTotal AsanCtrl AsanCtrlProps SizeHist FreshIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DriverDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require CapsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require ModelInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ModelX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import PairA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import OwnA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import OwnALaws. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import PairAInst. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapSitesSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapLawsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require AKl AFreeK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.J3 Require Import PhiPA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import RunDSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.J3 Require Import ReadAllM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS.                           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require KillTblSA.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvLift SysOkD GzModeTie GzTieD BudKeepD.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splitsA := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require EquivDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require Import FrameSlots.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require SanitizedRun.

Section EquivDA. Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation OWNJ := (OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A).
  #[local] Abbreviation RXA := (RXP_A OWNJ).
  #[local] Abbreviation rsimA := (rsim nstep nstep nexit nexit PhiP PhiPA).
  #[local] Abbreviation rsimeqA := (rsimeq nstep nstep PhiP PhiPA).
  #[local] Abbreviation MI2 := (fun mo => minv (ModelX.strip mo)).
  #[local] Abbreviation ioA := (Driver.io_S psa_so set_so_psa).

  Section Main.
    Variable zstepD : N -> MD PState bptr zt zobj Z.
    Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
    Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
    Variable zkill_gz : GzStateS.gzst -> MD PState bptr zt zobj unit.                       
    Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
    Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
    Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.                                  
    Variable zser_fd : zt -> Z -> list Z.                                                   
    Variable libinv : dstate bptr zt zobj -> Prop.
    Hypothesis AM : arm_model zstepD zkill_def zkill_inf zkill_gz libinv.
    
    Hypothesis KSW : forall k, (k < 59)%N -> k <> 27%N ->
      SysOkD.keeps_sysok (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ SysOkD.sys_ok (zt_sys (d_t d))) (zstepD k).
    Hypothesis KSW27 : SysOkD.keeps_sysok (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ SysOkD.sys_ok (zt_sys (d_t d)))
      (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf zkill_gz).
    Hypothesis PS_OF : forall d, dinv d -> arm_room d -> libinv d -> SysState.sys_wf (zt_sys (d_t d)) -> DinvLift.DPRE d.
    Hypothesis KSWK_def : forall i z ds, SysOkD.keeps_sysok (fun d => SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d /\ libinv d
      /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds)) (fun d => zkill_def z ds (hclr i d)).
    Hypothesis KSWK_inf : forall i z st, SysOkD.keeps_sysok (fun d => SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d /\ libinv d
      /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st)) (fun d => zkill_inf z st (hclr i d)).
    Hypothesis KSWK_gz : forall i g, SysOkD.keeps_sysok (fun d => SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d /\ libinv d
      /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g)) (fun d => zkill_gz g (hclr i d)).
    Hypothesis KTIE : forall k, (k < 59)%N -> k <> 27%N ->
      GzTieD.keeps_tie (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ GzModeTie.gz_mode_tie (d_h d)) (zstepD k).
    Hypothesis KTIE27 : GzTieD.keeps_tie (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ GzModeTie.gz_mode_tie (d_h d))
      (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf zkill_gz).
    Hypothesis KRUN27 : forall s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.dT
      (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok (s - 1) d)
      (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf zkill_gz)
      (fun _ d' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok s d').
    Hypothesis LIBINV_CAP : forall d, dinv d -> libinv d -> Z.of_nat (length (d_blocks d)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.CapsD.LIB_CAP.
    Hypothesis LIBINV_PERM : forall d, libinv d -> Permutation (map fst (d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)).
    Hypothesis LIBINV_OKH : forall d, libinv d -> OKH (d_h d).
    Variable zstepA : N -> MD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj Z.
    Variable zkdA : zstrm -> deflate_state -> MD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj unit.
    Variable zkiA : zstrm -> inflate_state -> MD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj unit.
    Variable zkgA : GzStateS.gzst -> MD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj unit.   
    Hypothesis HA : forall k, (k < 59)%N -> k <> 27%N ->                                     
      forall E w, LROOM_A (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) -> frame_state w ->
        RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RXA E w (zstepD k) (zstepA k) eqA.
    Hypothesis HKd : forall z ds, RSDA RESV (zkill_def z ds) (zkdA z ds).
    Hypothesis HKi : forall z st, RSDA RESV (zkill_inf z st) (zkiA z st).
    
    Hypothesis HKgk : forall g, GzCloseRunS.gzclose_ok g -> RSDA RESV (zkill_gz g) (zkgA g).
    Hypothesis HKKd : forall z ds, KillTblSA.HKEEP1 nstep PhiP (zkill_def z ds).
    Hypothesis HKKi : forall z st, KillTblSA.HKEEP1 nstep PhiP (zkill_inf z st).
    Hypothesis HKKg : forall g, KillTblSA.HKEEP1 nstep PhiP (zkill_gz g).

    #[local] Abbreviation RUNP := (runDP zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
    #[local] Abbreviation RUNA := (runD_zlibS (amallocD RESV) afreeD psa_so set_so_psa zstepA zkdA zkiA zkgA zser_def zser_inf zser_gz zser_fd).

    Theorem main_modelD_pairA : forall rs1 rs2 argv, Forall (fun a => zlength a <= ARG_MAX_LEN) argv ->
      OpenSafeR.argok (map (Z_to_bv 8) (nth 1 argv [])) ->
      rsimeqA (fun s1 mo1 s2 mo2 => RXA [] s1 mo1 s2 mo2 /\ GI [] s1 mo1 /\ lowest_fd_none (m_fds mo1) = false)
              (main_modelD io raw_malloc raw_free rs1 RUNP argv) (main_modelD ioA (amallocD RESV) afreeD rs2 RUNA argv)
              (fun _ s1 mo1 s2 mo2 => exists X, RXA X s1 mo1 s2 mo2).
    Proof.
      intros rs1 rs2 argv Hargv Hok. unfold main_modelD.
      assert (HnthA : forall i, zlength (nth i argv []) <= ARG_MAX_LEN).
      { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [exact (proj1 (Forall_forall _ _) Hargv _ Hin)| unfold zlength, ARG_MAX_LEN; cbn; lia]. }
      assert (Hnth : forall i, zlength (nth i argv []) <= PIECE_MAX) by (intros i; pose proof (HnthA i); unfold ARG_MAX_LEN, PIECE_MAX in *; lia).
      assert (HR0 : ModelInvC.RDX (@nil (bptr * Z))) by (unfold ModelInvC.RDX; split; [| split]; reflexivity).
      apply rsimeq_if; intros _.
      { apply rsimeq_pre with (R := RXA []); [| intros s1 mo1 s2 mo2 [Ho _]; exact Ho].
        eapply rsimeq_seq; [apply EquivDSA.diagR|]. intros _. apply rsimeq_ret. intros s1 mo1 s2 mo2 Ho. exists []. exact Ho. }
      eapply rsimeq_bind_r.
      { eapply (rsim_conj1 nstep nstep PhiP PhiPA); [eapply rsim_pre; [apply EquivDSA.read_all_pairA; apply Hnth| intros s1 mo1 s2 mo2 [Ho _]; exact (EquivDSA.RXcA_of0 RESV _ _ _ _ Ho)]|].
        intros s1 mo1 s2 mo2 [_ HG] HG1 tr a s1' mo1' Hp.
        exact (EquivD.mspecP_glob_tpath _ _ _ s1 mo1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.read_allD_specP rs1 [] _ (HnthA 1%nat) HR0 Hok) HG HG1 tr a s1' mo1' Hp). }
      intros [|buf1 c1] [|buf2 c2]; cbn beta iota;
        [| apply rsimeq_pre with (R := fun _ _ _ _ => False); [split; intros ? ? ? ? []| intros ? ? ? ? [[] _]]
         | apply rsimeq_pre with (R := fun _ _ _ _ => False); [split; intros ? ? ? ? []| intros ? ? ? ? [[] _]] |].
      { apply rsimeq_ret. intros s1 mo1 s2 mo2 [(C' & k' & X' & Ho) _]. exists X'. exact (proj1 Ho). }
      apply rsimeq_pre with (R := fun s1 mo1 s2 mo2 =>
                                    (exists cap, (RXA [(buf1, buf2, cap)] s1 mo1 s2 mo2 /\ GI [buf1] s1 mo1)
                                                 /\ (exists j, (j <= 10)%nat /\ cap = 65536 * 2 ^ Z.of_nat j))
                                    /\ (c2 = c1 /\ zlength c1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Driver.MAX_INPUT /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.bytes_ok c1)).
      2: { intros s1 mo1 s2 mo2 [[(cap & Ho & Hj) [E Hlen]] (j & _ & HG & _ & HB)].
           split; [exists cap; split; [split; [exact (proj1 Ho)| exact HG]| exact Hj]| split; [exact E| split; [exact Hlen| exact HB]]]. }
      apply rsimeq_pure_r. intros (-> & Hlen & HB). apply rsimeq_exI. intros cap.
      apply rsimeq_pure_r. intros (j & Hj & Hcap).
      apply rsimeq_if; intros C1.
      { apply rsimeq_pre with (R := RXA [(buf1, buf2, cap)]); [| intros s1 mo1 s2 mo2 [Ho _]; exact Ho].
        eapply rsimeq_seq; [apply EquivDSA.diagR|]. intros _. eapply rsimeq_seq_r; [apply HF_A|]. intros _ _.
        apply rsimeq_ret. intros s1 mo1 s2 mo2 Ho. exists []. exact Ho. }
      apply rsimeq_if; intros C2.
      { apply rsimeq_pre with (R := RXA [(buf1, buf2, cap)]); [| intros s1 mo1 s2 mo2 [Ho _]; exact Ho].
        eapply rsimeq_seq; [apply EquivDSA.diagR|]. intros _. eapply rsimeq_seq_r; [apply HF_A|]. intros _ _.
        apply rsimeq_ret. intros s1 mo1 s2 mo2 Ho. exists []. exact Ho. }
      assert (HCAP : CAP_A 0 [] [] [(buf1, buf2, cap)]).
      { pose proof (Z.pow_pos_nonneg 2 (Z.of_nat j) ltac:(lia) ltac:(lia)) as Hp.
        apply CAP_start_A; [constructor; [cbn; lia| constructor]| cbn; lia]. }
      eapply rsimeq_bind_r.
      { 
        eapply (SanitizedRun.runDA_R RESV) with (zstepD := zstepD) (zkill_def := zkill_def) (zkill_inf := zkill_inf) (zkill_gz := zkill_gz)
          (zser_def := zser_def) (zser_inf := zser_inf) (zser_gz := zser_gz) (zser_fd := zser_fd) (libinv := libinv) (AM := AM)
          (KSW := KSW) (KSW27 := KSW27) (PS_OF := PS_OF) (KSWK_def := KSWK_def) (KSWK_inf := KSWK_inf) (KSWK_gz := KSWK_gz)
          (KTIE := KTIE) (KTIE27 := KTIE27) (KRUN27 := KRUN27) (LIBINV_CAP := LIBINV_CAP) (LIBINV_PERM := LIBINV_PERM) (LIBINV_OKH := LIBINV_OKH)
          (zstepA := zstepA) (zkdA := zkdA) (zkiA := zkiA) (zkgA := zkgA) (HA := HA) (HKd := HKd) (HKi := HKi) (HKgk := HKgk)
          (HKKd := HKKd) (HKKi := HKKi) (HKKg := HKKg) (E := [(buf1, buf2, cap)]).
        - match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.inputs_ok (hdr_config (Z.land ?cw ?m) _) _ =>
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.land_7fff_range cw) as Hcl; destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.hdr_config_ok _ c1 HB Hcl) as [HC1 HC2];
            destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.hdr_payload_ok (Z.land cw m) c1 HB Hlen) as [HP1 HP2] end.
          constructor; try assumption; lia.
        - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.hdr_bitmap_ok. exact HB.
        - exact HCAP. }
      intros [st1 n1] [st2 n2]. cbn beta iota. unfold rsimeq. apply rsim_pure. intros E12. injection E12 as <- <-.
      apply rsim_exI. intros X.
      eapply rsim_pre; [| intros s1 mo1 s2 mo2 Ho; apply (EquivDSA.RXA_perm RESV (X ++ [(buf1, buf2, cap)]) ((buf1, buf2, cap) :: X)); [apply Permutation_sym; apply Permutation_cons_append| exact Ho]].
      eapply rsim_bind; [apply HF_A|]. intros [] []. apply rsim_ret. intros s1 mo1 s2 mo2 Ho. split; [reflexivity|]. exists X. exact Ho.
    Qed.
  End Main.
End EquivDA.
