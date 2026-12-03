(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqM GzDirectRunOI GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS SysOkGzI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokRoomSA MokLogicSA MokPrimSA MokInvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require GzipInputs GzipGrant GzipBound DriverWalk.
Local Open Scope Z_scope.
Lemma direct g : GzipGrant.returns 4 g (fun hk => GzqM.gzdirect_hm hk g) snd.
Proof.
  eapply GzipGrant.from_run.
  - intros O. exists 4. apply GzRunFacts.gz_runS_of_runL, GzDirectRunOI.gzdirect_run_oi, O.
  - intros a kept O (P & O' & _) ND. exact (conj P (O' ND)).
  - intros d a gh _ S E. eapply SysOkGzI.K55_AOK; eassumption.
Qed.
Section Direct.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  Hypothesis room : MokInvSA.ROOM_MAX MokRoomSA.NMAX_A NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A MokRoomSA.PTR_MAX_A
    MokRoomSA.SEC_MAX_A MokPrimSA.K_SEC_SA MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  Local Opaque MokRoomSA.NMAX_A.
  Lemma ready_55 : DriverWalk.framed resv sc B6 L6 B8 NL0 NA0 N0 Y0 55%N.
  Proof.
    apply GzipBound.arm with (cost:=4); [lia|lia|]. intros X kb ceiling L.
    change (DriverWalk.arm resv sc 55) with (@ArmsGzqS.op_gz_direct PStateA aptr (amallocD resv) afreeD psa_so set_so_psa).
    unfold ArmsGzqS.op_gz_direct.
    eapply MokLogicSA.dspecT_bind; [eapply GzipInputs.handle, GzipInputs.account_stable|].
    intros [[[i n] g]|].
    - eapply MokLogicSA.dspecT_bind.
      + apply (GzipGrant.acquire resv B6 L6 B8 NL0 NA0 N0 Y0 room _ snd i g 4 X kb 0 ceiling 64); [lia|lia|lia|exact L|apply direct].
      + intros [r g']. eapply MokLogicSA.dspecT_bind; [apply GzipGrant.store|intros].
        eapply MokLogicSA.dspecT_bind; [apply GzipInputs.note, GzipInputs.account_stable|intros].
        eapply GzipInputs.finish; [lia| |intros d C; exact C]; lia.
    - eapply GzipInputs.finish with (j:=64); [lia|lia|intros d [C _]; exact C].
  Qed.
End Direct.
