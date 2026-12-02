(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD SysWfKeepD SysOkOpsDA ZArmsModelSA BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokTickSA MokLogicSA MokPrimSA MokCapsSA MokRoomSA MokRulesSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require DriverWalk RepeatSystem SlotBudget.
Local Open Scope Z_scope.
Section Files.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  #[local] Abbreviation term := (DriverWalk.arm resv sc).
  #[local] Abbreviation cert := (DriverWalk.certified resv sc B6 L6 B8 NL0 NA0 N0 Y0).
  #[local] Abbreviation framed := (DriverWalk.framed resv sc B6 L6 B8 NL0 NA0 N0 Y0).
  #[local] Abbreviation sok d := (SysOkD.sys_ok (DslZlibS.zt_sys (d_t d))).
  #[local] Abbreviation size k d := ((28 <= k)%N -> SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX).
  Definition keeps_file k := forall X, BudKeepD.dT
    (fun d => MokCapsSA.CAPS X d /\ ZtInvU.GZ_SLOT_MODE d /\ sok d /\ size k d) (term k) (fun _ d => sok d).
  Lemma from_KW k : SysWfKeepD.KW SysOkD.sys_ok (term k) -> keeps_file k.
  Proof.
    intros W X. eapply BudKeepD.dT_conseq; [exact W| |].
    - intros d (C & _ & S & _). split; [exact S|apply RepeatSystem.closable; exact (MokCapsSA.cp_okh _ _ _ C)].
    - intros x d [S _]. exact S.
  Qed.
  Lemma low_file k : (k <= 27)%N -> keeps_file k.
  Proof.
    intro K. apply from_KW. destruct (N.eq_dec k 27) as [->|D].
    - apply SysOkOpsDA.KW_ok_27A.
    - rewrite DriverWalk.library_arm by assumption. unfold ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all.
      assert (T : (k <=? 26)%N = true) by (apply N.leb_le; lia). rewrite T.
      apply SysOkOpsDA.KW_ok_loA; lia.
  Qed.
  Lemma attach k : cert k -> keeps_file k -> framed k.
  Proof.
    intros C W X kb t d s mo R A n (D & [[P M] S] & B & KB & T & L & F).
    pose proof (MokPrimSA.KS_SA_le k) as [_ Cost].
    assert (K : n + MokPrimSA.KS_SA k <= kb) by lia.
    pose proof (C X kb t d s mo R A n (conj D (conj (conj P M) (conj K (conj KB (conj T (conj L F))))))) as E.
    eapply tsafeQ_epost_mono; [eapply MokTickSA.tsafeQ_tall; [exact E|exact (W X d s (conj P (conj M (conj S F))))]|].
    intros [[x d'] s'] R' A' mo' _ [(n' & J & D' & CM & N) S']. cbn [fst snd] in *.
    exact (ex_intro _ n' (conj J (conj D' (conj (conj CM S') N)))).
  Qed.
End Files.
