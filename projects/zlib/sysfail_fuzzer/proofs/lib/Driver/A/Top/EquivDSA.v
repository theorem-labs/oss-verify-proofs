(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate EquivDSA to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/Spec/EquivPA.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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

 
Lemma fold_prim_le : forall (X : list (bptr * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z)), Forall (fun b => 0 <= snd b) X ->
  0 <= fold_right (fun b acc => prim_bytes (snd b) + acc) 0 X <= 65536 * Z.of_nat (length X).
Proof.
  induction X as [|b X IH]; intros HF; [cbn; lia|]. apply Forall_cons_iff in HF as [Hb HF].
  cbn [fold_right length]. pose proof (prim_bytes_le_any _ Hb). specialize (IH HF). lia.
Qed.

 
Definition PCMAXA : Z := CDONEM 0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Driver.MAX_INPUT + 0 + 0.
Lemma PCMAXA_le_Q : PCMAXA <= Q_MAX.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Section EquivDA. Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Notation OWNJ := (OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A).
  #[local] Notation RXA := (RXP_A OWNJ).
  #[local] Notation rsimA := (rsim nstep nstep nexit nexit PhiP PhiPA).
  #[local] Notation rsimeqA := (rsimeq nstep nstep PhiP PhiPA).
  #[local] Notation MI2 := (fun mo => minv (ModelX.strip mo)).
  #[local] Notation ioA := (Driver.io_S psa_so set_so_psa).

   
  Lemma OWNJ_fds : forall X s mo f, OWNJ X s mo -> minv (ModelX.strip (with_fds f mo)) -> m_halted (with_fds f mo) = None ->
    OWNJ X s (with_fds f mo).
  Proof.
    intros X s mo f (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _ & _ & H11 & H12 & H13 & H14) Hm Hh.
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|].
    split; [unfold AFreeK.AKLw, AKl.AKLc in *; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.m_vmmaps_with_fds; exact H7|].
    split; [exact H8|]. split; [exact Hm|]. split; [exact Hh|]. split; [exact H11|]. split; [exact H12|].
    split; [exact H13| exact H14].
  Qed.

   
  Lemma OWNJ_vm : forall X s mo mo', OWNJ X s mo -> m_vmmaps mo' = m_vmmaps mo -> minv (ModelX.strip mo') ->
    m_halted mo' = None -> OWNJ X s mo'.
  Proof.
    intros X s mo mo' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _ & _ & H11 & H12 & H13 & H14) Hv Hm Hh.
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|].
    split; [unfold AFreeK.AKLw, AKl.AKLc in *; rewrite Hv; exact H7|].
    split; [exact H8|]. split; [exact Hm|]. split; [exact Hh|]. split; [exact H11|]. split; [exact H12|].
    split; [exact H13| exact H14].
  Qed.

  Lemma RXA_modelsM : forall X s1 mo1 s2 mo2, RXA X s1 mo1 s2 mo2 ->
    minv mo1 /\ MI2 mo2 /\ m_halted mo1 = None /\ m_halted mo2 = None /\ m_fds mo1 = m_fds mo2 /\ m_fsys mo1 = m_fsys mo2.
  Proof.
    intros X s1 mo1 s2 mo2 (H1 & H2 & _ & Hfd & Hfs).
    destruct (own_a_laws_inst RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A) as (LM & _ & _).
    destruct (EquivD.OWN_minv _ _ _ H1) as [M1 K1]. destruct (LM _ _ _ H2) as [M2 K2]. splitsA; assumption.
  Qed.
   
  Lemma RXA_tablesM : forall X s1 mo1 s2 mo2 mo1' mo2', RXA X s1 mo1 s2 mo2 ->
    m_vmmaps mo1' = m_vmmaps mo1 -> m_vmmaps mo2' = m_vmmaps mo2 ->
    minv mo1' -> MI2 mo2' -> m_halted mo1' = None -> m_halted mo2' = None ->
    m_fds mo1' = m_fds mo2' -> m_fsys mo1' = m_fsys mo2' -> RXA X s1 mo1' s2 mo2'.
  Proof.
    intros X s1 mo1 s2 mo2 mo1' mo2' (H1 & H2 & Hso & _ & _) V1 V2 M1 M2 K1 K2 Hfd Hfs. unfold RXP_A.
    split; [exact (EquivD.OWN_vm _ _ _ _ H1 V1 M1 K1)|]. split; [exact (OWNJ_vm _ _ _ _ H2 V2 M2 K2)|].
    split; [exact Hso|]. split; [exact Hfd| exact Hfs].
  Qed.
  Lemma RXA_perm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RXA X s1 mo1 s2 mo2 -> RXA Y s1 mo1 s2 mo2.
  Proof.
    intros X Y s1 mo1 s2 mo2 HP (H1 & H2 & Hr).
    destruct (own_a_laws_inst RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A) as (_ & _ & LP).
    unfold RXP_A. split; [| split; [| exact Hr]].
    - eapply OWN_perm; [| exact H1]. unfold pXA. apply Permutation_map. exact HP.
    - eapply LP; [| exact H2]. unfold qXA. apply Permutation_map. exact HP.
  Qed.

   
  Definition RXcA (C k : Z) (X : list triple_A) : rel PState PStateA := fun s1 mo1 s2 mo2 =>
    RXA X s1 mo1 s2 mo2 /\ 0 <= C /\ Z.of_nat (length X) <= k /\ Forall (fun b => 0 <= snd b) X.

  Lemma RXcA_models : forall C k X s1 mo1 s2 mo2, RXcA C k X s1 mo1 s2 mo2 ->
    minv mo1 /\ MI2 mo2 /\ m_halted mo1 = None /\ m_halted mo2 = None /\ m_fds mo1 = m_fds mo2 /\ m_fsys mo1 = m_fsys mo2.
  Proof. intros C k X s1 mo1 s2 mo2 [HR _]. exact (RXA_modelsM _ _ _ _ _ HR). Qed.
  Lemma RXcA_tables : forall C k X s1 mo1 s2 mo2 mo1' mo2', RXcA C k X s1 mo1 s2 mo2 ->
    m_vmmaps mo1' = m_vmmaps mo1 -> m_vmmaps mo2' = m_vmmaps mo2 ->
    minv mo1' -> MI2 mo2' -> m_halted mo1' = None -> m_halted mo2' = None ->
    m_fds mo1' = m_fds mo2' -> m_fsys mo1' = m_fsys mo2' -> RXcA C k X s1 mo1' s2 mo2'.
  Proof.
    intros C k X s1 mo1 s2 mo2 mo1' mo2' [HR Hp] V1 V2 M1 M2 K1 K2 Hfd Hfs.
    split; [exact (RXA_tablesM _ _ _ _ _ _ _ HR V1 V2 M1 M2 K1 K2 Hfd Hfs)| exact Hp].
  Qed.
  Lemma RXcA_perm : forall C k X Y s1 mo1 s2 mo2, Permutation X Y -> RXcA C k X s1 mo1 s2 mo2 -> RXcA C k Y s1 mo1 s2 mo2.
  Proof.
    intros C k X Y s1 mo1 s2 mo2 HP (HR & HC & HL & HF). split; [exact (RXA_perm _ _ _ _ _ _ HP HR)|].
    split; [exact HC|]. split; [rewrite <- (Permutation_length HP); exact HL|]. eapply Permutation_Forall; [exact HP| exact HF].
  Qed.
  Lemma RXcA_mono : forall C C' k k' X s1 mo1 s2 mo2, C <= C' -> k <= k' -> RXcA C k X s1 mo1 s2 mo2 -> RXcA C' k' X s1 mo1 s2 mo2.
  Proof. intros C C' k k' X s1 mo1 s2 mo2 H1 H2 (HR & HC & HL & HF). split; [exact HR|]. splitsA; [lia| lia| exact HF]. Qed.
  Lemma RXcA_of0 : forall s1 mo1 s2 mo2, RXA [] s1 mo1 s2 mo2 -> RXcA 0 0 [] s1 mo1 s2 mo2.
  Proof. intros s1 mo1 s2 mo2 HR. split; [exact HR|]. splitsA; [lia| cbn; lia| constructor]. Qed.

   
  Lemma diagR : forall (R : rel PState PStateA) d,
    rsimeqA R (io_diag io d) (io_diag ioA d) (fun _ => R).
  Proof. intros R d. cbn [io io_diag io_S]. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSimProg.s_diag_sim nstep nstep PhiP PhiPA EquivD.sub1 EquivD.same1 EquivD.sub1 EquivD.same1). Qed.
  Lemma diag_pairA : forall C k X d, diag_short d -> rsimeqA (RXcA C k X) (io_diag io d) (io_diag ioA d) (fun _ => RXcA C k X).
  Proof. intros C k X d _. apply diagR. Qed.
  Lemma open_pairA : forall C k X path,
    rsimeqA (RXcA C k X) (msys (NOpenR path) dec_open) (msys (NOpenR path) dec_open) (fun _ => RXcA C k X).
   
  Proof.
    intros C k X path.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSimProg.open_sim nstep nstep PhiP PhiPA EquivD.sub1 EquivD.io1 EquivD.sub1 EquivD.io1 minv MI2 EquivD.MI1_pres MI2_pres
             (RXcA C k X) (RXcA_models C k X) (RXcA_tables C k X)).
  Qed.
  Lemma close_pairA : forall C k X fd,
    rsimeqA (RXcA C k X) (msys (NClose fd) dec_close) (msys (NClose fd) dec_close) (fun _ => RXcA C k X).
  Proof.
    intros C k X fd.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSimProg.close_sim nstep nstep PhiP PhiPA EquivD.sub1 EquivD.io1 EquivD.sub1 EquivD.io1 minv MI2 EquivD.MI1_pres MI2_pres
             (RXcA C k X) (RXcA_models C k X) (RXcA_tables C k X)).
  Qed.
  Lemma read_pairA : forall C k X fd buf1 buf2 cnt, 0 <= cnt < 2^64 ->
    rsimeqA (RXcA C k X) (msys (NRead fd buf1 cnt) (dec_read buf1 cnt)) (msys (NRead fd buf2 cnt) (dec_read buf2 cnt))
            (fun a => match a with RdData bs => fun s1 mo1 s2 mo2 => RXcA C k X s1 mo1 s2 mo2 /\ zlength bs <= cnt | RdErr _ => RXcA C k X end).
  Proof.
    intros C k X fd buf1 buf2 cnt Hcnt.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSimProg.read_sim nstep nstep PhiP PhiPA EquivD.sub1 EquivD.io1 EquivD.sub1 EquivD.io1 minv MI2 EquivD.MI1_pres MI2_pres
             (RXcA C k X) (RXcA_models C k X) (RXcA_tables C k X)).
    exact Hcnt.
  Qed.
  Lemma ioexit_pairA : forall X, rsimeqA (RXA X) (io_exit io) (io_exit ioA) (fun _ => RXA X).
  Proof.
    intros X. cbn [io io_exit io_S].
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSimProg.stdout_exit_flush_sim nstep nstep PhiP PhiPA EquivD.sub1 EquivD.same1 EquivD.io1 EquivD.sub1 EquivD.same1 EquivD.io1
             ps_so set_so_ps psa_so set_so_psa (RXA X) (RXA_get RESV X) (RXA_set RESV X)).
  Qed.
  Lemma exitnode_pairA : forall X c (Q : Empty_set -> Empty_set -> rel PState PStateA),
    rsimA (RXA X) (msys (NExit c) dec_exit) (msys (NExit c) dec_exit) Q.
  Proof. intros X c Q. apply (exit_node_sim nstep nstep PhiP PhiPA EquivD.sub1 EquivD.sub1 minv MI2 (RXA X) (RXA_modelsM X)). Qed.

   
  Lemma mallocc_pairA : forall C k X n s10 s20, 1 <= n -> 0 <= n <= REQMAX -> HISTOK (n :: map snd X) ->
    FPRE (RSimProg.xsz X) k n -> C + n + 0 <= PCMAXA ->
    rsimA (fun s1 mo1 s2 mo2 => s1 = s10 /\ s2 = s20 /\ RXcA C k X s1 mo1 s2 mo2) (raw_malloc n) (amallocD RESV n)
          (RSimProg.Qm RXcA 0 (fun _ _ _ => true) (fun _ _ _ => true) C k X n s10 s20).
  Proof.
    intros C k X n s10 s20 H1 Hn _ (Hk & _) HC. apply rsim_pointwise. intros s1 mo1 s2 mo2 (_ & _ & HR & HC0 & HL & HF).
    pose proof PCMAXA_le_Q as HQ. pose proof (fold_prim_le X HF) as HP. pose proof (prim_bytes_le_any n ltac:(lia)) as Hpn.
    assert (Hn63 : n <= Q_MAX) by lia.
    assert (HL98 : Z.of_nat (length X) <= 98) by (eapply Z.le_trans; [exact HL| apply Hk]).
    assert (Hsum : fold_right (fun b acc => prim_bytes (snd b) + acc) 0 X + prim_bytes n <= PRIM_CAP_A) by (rewrite PRIM_CAP_A_val; lia).
    assert (Hcap : RXcapA X n).
    { unfold RXcapA, RXcap_A. split; [exact Hsum|]. split; [split; [exact H1| exact Hn63]|]. rewrite CNT_CAP_A_val. lia. }
    eapply rsim_conseq; [apply (HM_A RESV X n ltac:(pose proof REQMAX_le_D; lia) Hcap)| intros ? ? ? ? (-> & -> & -> & ->); exact HR|].
    intros [p|] [q|] s1' mo1' s2' mo2' HQm; cbn [QM RSimProg.Qm] in HQm |- *; try exact HQm.
    split; [| split; [unfold Q_MAX in HQ; lia| intros _; split; reflexivity]].
    split; [exact HQm|]. splitsA; [lia| cbn [length]; lia| constructor; [cbn; lia| exact HF]].
  Qed.
  Lemma freec_pairA : forall C k X p q n, rsimA (RXcA C k ((p, q, n) :: X)) (raw_free p) (afreeD q) (fun _ _ => RXcA C k X).
  Proof.
    intros C k X p q n. apply rsim_pointwise. intros s1 mo1 s2 mo2 (HR & HC & HL & HF).
    eapply rsim_conseq; [apply (HF_A RESV X p q n)| intros ? ? ? ? (-> & -> & -> & ->); exact HR|].
    intros a b s1' mo1' s2' mo2' HX. split; [exact HX|]. apply Forall_cons_iff in HF as [_ HF].
    cbn [length] in HL. rewrite Nat2Z.inj_succ in HL.
    split; [exact HC|]. split; [| exact HF]. apply Z.le_trans with (m := Z.succ (Z.of_nat (length X))); [apply Z.le_succ_diag_r| exact HL].
  Qed.

   
  Lemma read_all_pairA : forall rs1 rs2 path, zlength path <= PIECE_MAX ->
    rsimA (RXcA 0 0 []) (read_all io raw_malloc raw_free rs1 path) (read_all ioA (amallocD RESV) afreeD rs2 path) (QRM RXcA 0).
  Proof.
    intros rs1 rs2 path Hpath.
    eapply (read_all_simM nstep nstep PhiP PhiPA io ioA raw_malloc (amallocD RESV) raw_free afreeD
              (fun _ _ _ => true) (fun _ _ _ => true) rs1 rs2 RXcA 0 PCMAXA 0);
      first [ exact mallocc_pairA | exact freec_pairA | exact RXcA_perm | exact RXcA_mono | exact diag_pairA
            | exact open_pairA | exact close_pairA | exact read_pairA | exact Hpath | lia | (unfold PCMAXA; lia) ].
  Qed.

   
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
    Hypothesis LIBINV_OKH : forall d, libinv d -> OKH (d_h d).
    Variable zstepA : N -> MD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj Z.
    Variable zkdA : zstrm -> deflate_state -> MD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj unit.
    Variable zkiA : zstrm -> inflate_state -> MD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj unit.
    Variable zkgA : GzStateS.gzst -> MD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj unit.    
    Hypothesis HA : forall k, (k < 59)%N -> k <> 27%N ->                                      
      forall E w, LROOM_A (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) ->
        RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RXA E w (zstepD k) (zstepA k) eqA.
    Hypothesis HKd : forall z ds, RSDA RESV (zkill_def z ds) (zkdA z ds).
    Hypothesis HKi : forall z st, RSDA RESV (zkill_inf z st) (zkiA z st).
     
    Hypothesis HKgk : forall g, GzCloseRunS.gzclose_ok g -> RSDA RESV (zkill_gz g) (zkgA g).
    Hypothesis HKKd : forall z ds, KillTblSA.HKEEP1 nstep PhiP (zkill_def z ds).
    Hypothesis HKKi : forall z st, KillTblSA.HKEEP1 nstep PhiP (zkill_inf z st).
    Hypothesis HKKg : forall g, KillTblSA.HKEEP1 nstep PhiP (zkill_gz g).

    

    #[local] Notation RUNP := (runDP zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
    #[local] Notation RUNA := (runD_zlibS (amallocD RESV) afreeD psa_so set_so_psa zstepA zkdA zkiA zkgA zser_def zser_inf zser_gz zser_fd).

     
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
        eapply rsimeq_seq; [apply diagR|]. intros _. apply rsimeq_ret. intros s1 mo1 s2 mo2 Ho. exists []. exact Ho. }
      eapply rsimeq_bind_r.
      { eapply (rsim_conj1 nstep nstep PhiP PhiPA); [eapply rsim_pre; [apply read_all_pairA; apply Hnth| intros s1 mo1 s2 mo2 [Ho _]; exact (RXcA_of0 _ _ _ _ Ho)]|].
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
        eapply rsimeq_seq; [apply diagR|]. intros _. eapply rsimeq_seq_r; [apply HF_A|]. intros _ _.
        apply rsimeq_ret. intros s1 mo1 s2 mo2 Ho. exists []. exact Ho. }
      apply rsimeq_if; intros C2.
      { apply rsimeq_pre with (R := RXA [(buf1, buf2, cap)]); [| intros s1 mo1 s2 mo2 [Ho _]; exact Ho].
        eapply rsimeq_seq; [apply diagR|]. intros _. eapply rsimeq_seq_r; [apply HF_A|]. intros _ _.
        apply rsimeq_ret. intros s1 mo1 s2 mo2 Ho. exists []. exact Ho. }
      assert (HCAP : CAP_A 0 [] [] [(buf1, buf2, cap)]).
      { pose proof (Z.pow_pos_nonneg 2 (Z.of_nat j) ltac:(lia) ltac:(lia)) as Hp.
        apply CAP_start_A; [constructor; [cbn; lia| constructor]| cbn; lia]. }
      eapply rsimeq_bind_r.
      {  
        eapply (runDA_R RESV) with (zstepD := zstepD) (zkill_def := zkill_def) (zkill_inf := zkill_inf) (zkill_gz := zkill_gz)
          (zser_def := zser_def) (zser_inf := zser_inf) (zser_gz := zser_gz) (zser_fd := zser_fd) (libinv := libinv) (AM := AM)
          (KSW := KSW) (KSW27 := KSW27) (PS_OF := PS_OF) (KSWK_def := KSWK_def) (KSWK_inf := KSWK_inf) (KSWK_gz := KSWK_gz)
          (KTIE := KTIE) (KTIE27 := KTIE27) (KRUN27 := KRUN27) (LIBINV_CAP := LIBINV_CAP) (LIBINV_OKH := LIBINV_OKH)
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
      eapply rsim_pre; [| intros s1 mo1 s2 mo2 Ho; apply (RXA_perm (X ++ [(buf1, buf2, cap)]) ((buf1, buf2, cap) :: X)); [apply Permutation_sym; apply Permutation_cons_append| exact Ho]].
      eapply rsim_bind; [apply HF_A|]. intros [] []. apply rsim_ret. intros s1 mo1 s2 mo2 Ho. split; [reflexivity|]. exists X. exact Ho.
    Qed.
  End Main.

  Lemma exit_modelD_pairA : forall code (Q : Empty_set -> Empty_set -> rel PState PStateA),
    rsimA (fun s1 mo1 s2 mo2 => exists X, RXA X s1 mo1 s2 mo2) (exit_model io code) (exit_model ioA code) Q.
  Proof.
    intros code Q. unfold exit_model. apply rsim_exI. intros X.
    eapply rsim_bind; [apply ioexit_pairA|]. intros ? ?. apply rsim_pure. intros _. apply exitnode_pairA.
  Qed.
End EquivDA.
