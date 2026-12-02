(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Mem Cells Walk FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAU stage_siteSA_io_proof.
Import ListNotations. Local Open Scope Z_scope.
Module S := stage_siteSA_io_proof.



Lemma append_at base m final n p sp prior bytes junk :
  let offset:=Z.of_nat (length prior) in let k:=Z.of_nat (length bytes) in
  offset+k<=n -> (base+n<=p \/ p+248<=base) -> (base+n<=sp-4368 \/ sp<=base) ->
  munch [(base+offset,base+offset+k);(sp-4368,sp);(p,p+248)] m final -> wmono psegsAUS m final ->
  GzReadSAU.buf_bytesA base prior m -> rw_cells psegsAUS m (base+offset) [CB (Z.to_nat (n-offset)) junk] ->
  GzReadSAU.buf_bytesA (base+offset) bytes final ->
  GzReadSAU.buf_bytesA base (prior++bytes) final /\
  rw_cells psegsAUS final (base+Z.of_nat (length (prior++bytes)))
     [CB (Z.to_nat (n-Z.of_nat (length (prior++bytes)))) (skipn (length bytes) junk)].
Proof.
  intros offset k width above below changed mono prefix window copied.
  rewrite length_app,Nat2Z.inj_add. fold offset k.
  split.
  - unfold GzReadSAU.buf_bytesA. rewrite length_app,map_app. apply S.rw_cells_CB_appA;[|exact copied].
    eapply rw_cells_transport;[exact prefix|exact changed|exact mono|].
    cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r;fold offset.
    cbn [fst snd];intuition lia.
  - assert (sum:(length bytes+Z.to_nat (n-(offset+k)))%nat=Z.to_nat (n-offset)) by (unfold k in *;lia).
    pose proof (S.rw_cells_CB_suffixA m (base+offset) (length bytes) (Z.to_nat (n-(offset+k))) junk
      ltac:(rewrite sum;exact window)) as tail. fold k in tail.
    rewrite <- Z.add_assoc in tail. eapply rw_cells_transport;[exact tail|exact changed|exact mono|].
    cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r,Z2Nat.id by lia.
    cbn [fst snd];intuition lia.
Qed.

Lemma joined_whole base m n out junk :
  Z.of_nat (length out)<=n -> GzReadSAU.buf_bytesA base out m ->
  rw_cells psegsAUS m (base+Z.of_nat (length out)) [CB (Z.to_nat (n-Z.of_nat (length out))) junk] ->
  exists bytes,rw_cells psegsAUS m base [CB (Z.to_nat n) bytes].
Proof.
  intros width prefix tail. unfold GzReadSAU.buf_bytesA in prefix.
  eexists;replace (Z.to_nat n) with (length out+Z.to_nat (n-Z.of_nat (length out)))%nat by lia.
  eapply S.rw_cells_CB_appA;[exact prefix|exact tail].
Qed.
