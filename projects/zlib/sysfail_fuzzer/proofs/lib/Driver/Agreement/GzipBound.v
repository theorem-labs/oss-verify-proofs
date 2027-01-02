(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokRoomSA MokLogicSA MokPrimSA MokTickSA MokRulesSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require DriverWalk SlotModes GzipGrant SlotBudget.
Local Open Scope Z_scope.
Section Bounds.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  #[local] Abbreviation nm := MokRoomSA.NMAX_A.
  #[local] Abbreviation db := (MokPrimSA.DB nm B6 L6 B8 NL0 NA0 N0 Y0 MokPrimSA.K_SEC_SA MokRoomSA.H_A (MokRulesSA.OWNA_A MokRoomSA.LIM_A)).
  #[local] Abbreviation term := (DriverWalk.arm resv sc).
  Local Opaque MokRoomSA.NMAX_A.
  Lemma arm k cost : (k < 59)%N -> 0 <= cost <= 38 ->
    (forall X kb ceiling, ceiling < 2^31 -> MokLogicSA.dspecT nm
      (db X kb cost (GzipGrant.account X ceiling 64)) (term k) (fun _ => db X kb 0 (GzipGrant.account X ceiling 0))) ->
    DriverWalk.framed resv sc B6 L6 B8 NL0 NA0 N0 Y0 k.
  Proof.
    intros K Cost Run X kb t d s mo R A n (D & [[C M] S] & B & KB & T & L & F).
    pose proof (SlotModes.modes resv sc k K d s M) as P.
    change (n+38<=kb) in B.
    eapply tsafeQ_epost_mono; [eapply MokTickSA.tsafeQ_tall; [apply (Run X kb (t+64) L d s mo R A n)|exact P]|].
    - split; [exact D|]. split; [split; [exact C|split; [unfold SlotBudget.remaining; lia|exact S]]|lia].
    - intros [[x d'] s'] R' A' mo' _ [(n' & N & D' & (C' & [U V] & S') & B' & Mx) M'].
      cbn [fst snd] in *. exists n'. split; [exact N|]. split; [exact D'|]. split; [exact (conj (conj C' M') S')|lia].
  Qed.
End Bounds.
