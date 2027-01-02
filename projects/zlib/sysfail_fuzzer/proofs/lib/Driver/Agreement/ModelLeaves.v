(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysWfSysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokTickKitSA MokTickSA MokLogicSA MokRoomSA MokRunSA MokPrimSA MokCapsSA MokRulesSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require SlotModes DriverWalk OperationWalk SlotBudget.
Local Open Scope Z_scope.
Section Leaves.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  #[local] Abbreviation nm := MokRoomSA.NMAX_A.
  #[local] Abbreviation ks := MokPrimSA.K_SEC_SA.
  #[local] Abbreviation h := MokRoomSA.H_A.
  #[local] Abbreviation own := (MokRulesSA.OWNA_A MokRoomSA.LIM_A).
  #[local] Abbreviation DB := (MokPrimSA.DB nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own).
  #[local] Abbreviation term := (DriverWalk.arm resv sc).
  #[local] Abbreviation certified := (DriverWalk.certified resv sc B6 L6 B8 NL0 NA0 N0 Y0).
  #[local] Abbreviation op := (OperationWalk.operation resv sc B6 L6 B8 NL0 NA0 N0 Y0).
  #[local] Abbreviation file_ok k d := ((28 <= k)%N -> SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX).
  Local Opaque MokRoomSA.NMAX_A.

  Definition bounded k := MokRunSA.graded nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own MokCapsSA.CAPS
    (term k) (MokPrimSA.KS_SA k) (fun d => file_ok k d).
  Lemma attach_mode k : (k < 59)%N -> bounded k -> certified k.
  Proof.
    intros K G X kb t d s mo R A n (D & [C M] & B).
    pose proof (G X kb t d s mo R A n (conj D (conj C B))) as T.
    eapply tsafeQ_epost_mono; [eapply MokTickSA.tsafeQ_tall; [exact T|exact (SlotModes.modes resv sc k K d s M)]|].
    intros [[x d'] s'] R' A' mo' _ [(n' & L & D' & C' & B') M']. cbn [fst snd] in *.
    exact (ex_intro _ n' (conj L (conj D' (conj (conj C' M') B')))).
  Qed.

  Lemma from_counted k : (k < 59)%N ->
    (forall X kb ceiling, ceiling < 2^31 -> MokLogicSA.dspecT nm
      (DB X kb (MokPrimSA.KS_SA k) (fun d => MokCapsSA.CAPS X d /\ SlotBudget.remaining ceiling 64 d)) (term k)
      (fun _ => DB X kb 0 (fun d => MokCapsSA.CAPS X d /\ SlotBudget.remaining ceiling 0 d))) ->
    certified k.
  Proof.
    intros K G. apply attach_mode; [exact K|]. intros X kb t d s mo R A n (D & C & B & M & L & H & F).
    eapply tsafeQ_epost_mono; [apply (G X kb (t+64) H d s mo R A n);
      split; [exact D|]; split; [split; [exact C|unfold SlotBudget.remaining; lia]|exact (conj B M)]|].
    intros [[x d'] s'] R' A' mo' _ (n' & N & D' & [C' [L' H']] & B' & M'). cbn [fst snd] in *.
    exists n'. split; [exact N|]. split; [exact D'|]. split; [exact C'|lia].
  Qed.

  Lemma from_private k : (k < 59)%N -> MokPrimSA.VMP nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own (term k) -> certified k.
  Proof.
    intros K V. apply from_counted; [exact K|]. intros X kb ceiling H.
    eapply MokLogicSA.dspecT_conseq.
    - apply (V X kb (MokPrimSA.KS_SA k) (fun d => MokCapsSA.CAPS X d /\ SlotBudget.remaining ceiling 64 d)).
      apply MokPrimSA.vstable_and; [apply MokTickKitSA.CAPS_vstable|].
      intros d d' R (_ & _ & _ & _ & N & _). unfold SlotBudget.remaining in *. now rewrite N.
    - intros; assumption.
    - intros x d s mo R A n (D & [C [L U]] & B & M). pose proof (MokPrimSA.KS_SA_le k).
      split; [exact D|]. split; [split; [exact C|unfold SlotBudget.remaining; lia]|lia].
  Qed.

  Lemma from_events k side : (28 <= k < 59)%N -> (forall (d : dstate aptr DslZlibS.zt DslZlibS.zobj), ZtInvU.GZ_SLOT_MODE d -> side d) ->
    op k side -> certified k.
  Proof.
    intros [Lo Hi] condition O X kb t d s mo R A n (D & [C M] & B & K & L & H & FS).
    specialize (FS Lo).
    assert (H64 : d_alloc_n d + 64 < 2^31) by lia.
    pose proof (OperationWalk.accounting _ _ _ _ _ _ _ _ _ _ _ O X kb d s mo R A n
      (conj D (conj C (conj B (conj K (conj (proj1 L) (conj H64 FS))))))) as T.
    pose proof (OperationWalk.handles _ _ _ _ _ _ _ _ _ _ _ O X d s C (proj1 L) H64 FS (condition d M)) as C'.
    pose proof (OperationWalk.ticks _ _ _ _ _ _ _ _ _ _ _ O d s (proj1 L) H64 (conj (MokCapsSA.cp_okh _ _ _ C) FS)) as N'.
    pose proof (SlotModes.modes resv sc k Hi d s M) as M'.
    unfold DriverWalk.certified. rewrite (DriverWalk.library_arm resv sc k ltac:(lia)) in M' |- *.
    eapply tsafeQ_epost_mono; [eapply MokTickSA.tsafeQ_tall; [exact T|eapply SysWfSysS.tall_andS; [exact C'|eapply SysWfSysS.tall_andS; [exact M'|exact N']]]|].
    intros [[x d'] s'] R' A' mo' _ [(n' & N & D' & B') [C0 [M0 N0']]]. cbn [fst snd] in *.
    exists n'. split; [exact N|]. split; [exact D'|]. split; [exact (conj C0 M0)|]. split; [exact B'|lia].
  Qed.

  Lemma from_graded k ticks : (k < 59)%N -> 0 <= ticks <= 64 ->
    (forall X kb d0, MokLogicSA.dspecT nm
      (DB X kb (MokPrimSA.KS_SA k) (fun d => MokCapsSA.CAPS X d /\ MokPrimSA.WTA 0 d0 d)) (term k)
      (fun _ => DB X kb 0 (fun d => MokCapsSA.CAPS X d /\ MokPrimSA.WTA ticks d0 d))) ->
    certified k.
  Proof.
    intros K T G. apply attach_mode; [exact K|]. intros X kb t d s mo R A n (D & C & B & M & L & H & F).
    eapply tsafeQ_epost_mono; [apply (G X kb d d s mo R A n); split; [exact D|];
      split; [split; [exact C|apply MokPrimSA.WTA_start; unfold MokPrimSA.HR; lia]|exact (conj B M)]|].
    intros [[x d'] s'] R' A' mo' _ (n' & N & D' & [C' [W _]] & B' & M'). cbn [fst snd] in *.
    exists n'. split; [exact N|]. split; [exact D'|]. split; [exact C'|lia].
  Qed.
End Leaves.
