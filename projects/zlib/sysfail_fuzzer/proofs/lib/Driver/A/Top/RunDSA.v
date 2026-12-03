(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.                               
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.                               
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe Stdio StepB KEv ModelInv RSim RSimProg
  PTotal AsanCtrl AsanCtrlProps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require CapsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import PairA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import OwnA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import OwnALaws. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import PairAInst. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapSitesSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapLawsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.J3 Require Import PhiPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require KillTblSA RSimRunkSA.                  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvLift SysOkD GzModeTie GzTieD BudKeepD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Open Scope Z_scope.

 
Definition ALLOC_CAP_A : Z := UWIN - 2 * K_USER_MAP - 64.
Lemma caps_ok_AJ : caps_okA PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A.
Proof. exact caps_ok_A. Qed.

Section RunDA. Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Notation OWNJ := (OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A).
  #[local] Notation RXA := (RXP_A OWNJ).

   
  Lemma RXA_get : forall X s1 mo1 s2 mo2, RXA X s1 mo1 s2 mo2 -> ps_so s1 = psa_so s2.
  Proof. intros X s1 mo1 s2 mo2 (_ & _ & H & _). exact H. Qed.
  Lemma RXA_set : forall X s1 mo1 s2 mo2 v, RXA X s1 mo1 s2 mo2 -> RXA X (set_so_ps v s1) mo1 (set_so_psa v s2) mo2.
  Proof.
    intros X s1 mo1 s2 mo2 v (H1 & H2 & Hso & Hfd & Hfs).
    destruct (own_a_laws_inst RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A) as (_ & LS & _).
    unfold RXP_A. split; [| split; [exact (LS _ _ _ v H2)| split; [| split; assumption]]].
    - eapply OWN_other; [exact H1| destruct s1; reflexivity| destruct s1; reflexivity| exact I].
    - rewrite EquivD.p_get_set, psa_get_set. reflexivity.
  Qed.
  Lemma RXA_models : forall X s1 mo1 s2 mo2, RXA X s1 mo1 s2 mo2 ->
    m_halted mo1 = None /\ m_halted mo2 = None /\ m_fds mo1 = m_fds mo2 /\ m_fsys mo1 = m_fsys mo2.
  Proof.
    intros X s1 mo1 s2 mo2 (H1 & H2 & _ & Hfd & Hfs).
    destruct (own_a_laws_inst RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A) as (LM & _ & _).
    destruct (EquivD.OWN_minv _ _ _ H1) as [_ K1]. destruct (LM _ _ _ H2) as [_ K2]. auto.
  Qed.

   
  Lemma HM_A : forall X n, 0 <= n <= REQMAXD -> RXcapA X n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim nstep nstep nexit nexit PhiP PhiPA (RXA X) (raw_malloc n) (amallocD RESV n) (QM RXA X n).
  Proof. exact (malloc_pairQ_A_inst RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A caps_ok_AJ). Qed.
  Lemma HF_A : forall X p q n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim nstep nstep nexit nexit PhiP PhiPA (RXA ((p, q, n) :: X)) (raw_free p) (afreeD q) (fun _ _ => RXA X).
  Proof. exact (free_pair_A_inst RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A caps_ok_AJ). Qed.

   
  Definition RSDA {A} (m1 : MD PState bptr zt zobj A) (m2 : MD PStateA aptr zt zobj A) : Prop :=
    RSD (CAP:=CAP_A) nstep nstep PhiP PhiPA RXA m1 m2.

  Section Zlib.
     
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
    Hypothesis LIBINV_OKH : forall d, libinv d -> OKH (d_h d).
     
    Variable zstepA : N -> MD PStateA aptr zt zobj Z.
    Variable zkdA : zstrm -> deflate_state -> MD PStateA aptr zt zobj unit.
    Variable zkiA : zstrm -> inflate_state -> MD PStateA aptr zt zobj unit.
    Variable zkgA : GzStateS.gzst -> MD PStateA aptr zt zobj unit.
     
    Hypothesis HA : forall k, (k < 59)%N -> k <> 27%N ->
      forall E w, LROOM_A (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) ->
        RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RXA E w (zstepD k) (zstepA k) eqA.
    Hypothesis HKd : forall z ds, RSDA (zkill_def z ds) (zkdA z ds).
    Hypothesis HKi : forall z st, RSDA (zkill_inf z st) (zkiA z st).
     
    Hypothesis HKgk : forall g, GzCloseRunS.gzclose_ok g -> RSDA (zkill_gz g) (zkgA g).
    Hypothesis HKKd : forall z ds, KillTblSA.HKEEP1 nstep PhiP (zkill_def z ds).
    Hypothesis HKKi : forall z st, KillTblSA.HKEEP1 nstep PhiP (zkill_inf z st).
    Hypothesis HKKg : forall g, KillTblSA.HKEEP1 nstep PhiP (zkill_gz g).

    Lemma LIBINV_ROOM_A : forall d, dinv d -> libinv d -> LROOM_A (length (d_blocks d)) ARM_ROOM.
    Proof. intros d Hd Hl. apply LROOM_A_arm. exact (LIBINV_CAP d Hd Hl). Qed.

    

    Theorem runDA_R : forall E bitmap config payload, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.inputs_ok config payload ->
      0 <= bitmap < 2^32 -> CAP_A 0 [] [] E ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim nstep nstep nexit nexit PhiP PhiPA (fun s1 mo1 s2 mo2 => RXA E s1 mo1 s2 mo2 /\ GI (pXA E) s1 mo1)
           (runD_zlibS raw_malloc raw_free ps_so set_so_ps zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd bitmap config payload)
           (runD_zlibS (amallocD RESV) afreeD psa_so set_so_psa zstepA zkdA zkiA zkgA zser_def zser_inf zser_gz zser_fd bitmap config payload)
           (fun r1 r2 s1 mo1 s2 mo2 => r1 = r2 /\ exists X, RXA (X ++ E) s1 mo1 s2 mo2).
    Proof.
      intros E bitmap config payload IO Hbm HC0.
      eapply rsim_pre.
      - eapply (@RSimRunkSA.runD_zlibS_e_Rk PState PStateA bptr aptr nstep nstep PhiP PhiPA);
          first [ exact EquivD.sub1 | exact EquivD.same1 | exact EquivD.io1
                | exact RXA_get | exact RXA_set | exact RXA_models | exact HM_A | exact CL_A | exact HF_A
                | exact HA | exact HKd | exact HKi | exact HKgk | exact HKKd | exact HKKi | exact HKKg
                | (eapply EquivD.Inv1LawsP with (zstepD := zstepD) (zkill_def := zkill_def) (zkill_inf := zkill_inf)
                     (zkill_gz := zkill_gz) (zser_def := zser_def) (zser_inf := zser_inf) (zser_gz := zser_gz) (zser_fd := zser_fd)
                     (libinv := libinv) (AM := AM) (KSW := KSW) (KSW27 := KSW27) (PS_OF := PS_OF) (KSWK_def := KSWK_def)
                     (KSWK_inf := KSWK_inf) (KSWK_gz := KSWK_gz) (KTIE := KTIE) (KTIE27 := KTIE27) (KRUN27 := KRUN27)
                     (LIBINV_ROOM := LIBINV_ROOM_A) (LIBINV_OKH := LIBINV_OKH) (X := pXA E) (config := config)
                     (payload := payload) (IO := IO))
                | exact HC0 ].
      - intros s1 mo1 s2 mo2 [HR HG]. split; [exact HR|].
         
        eapply EquivD.IKP_init with (zstepD := zstepD) (zkill_def := zkill_def) (zkill_inf := zkill_inf) (zkill_gz := zkill_gz)
          (zser_def := zser_def) (zser_inf := zser_inf) (zser_gz := zser_gz) (zser_fd := zser_fd) (libinv := libinv)
          (X := pXA E) (config := config) (payload := payload) (bitmap := bitmap) (s := s1) (mo := mo1);
          first [ exact Hbm | exact HG | assumption ].
    Qed.
  End Zlib.
End RunDA.
