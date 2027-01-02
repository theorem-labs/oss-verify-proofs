(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerBodyA SerializerWritesA SerializerDigestA SerializerRegionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serU32A EntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Local Opaque Z.to_nat.
Module B:=SerializerBodyA.
Module G:=SerializerRegionA.
Module W:=SerializerWritesA.
Definition cell4 m loc k v := rw_cells psegsAS m (loc+8*k)[C4(wz v)] /\ rw_cells psegsAS m (shadow_of loc+k)[C1(Z_to_bv 8 4)].
Definition live (df:bool) (loc rsp qs:Z) m p b n :=
 if df then cell4 m loc 4 p /\ cell4 m loc 6 b /\ cell4 m loc 8 n /\
 rw_cells psegsAS m (rsp+24)[C8(wz(loc+64))] /\ rw_cells psegsAS m (rsp+16)[C8(wz(qs+1))]
 else cell4 m loc 10 n.
Definition untouched ef loc rsp :=
 disjoint_from ef (loc+32) 52 /\ disjoint_from ef (shadow_of loc+4) 7 /\ disjoint_from ef (rsp+16) 16.
Lemma sub ef a n b k : disjoint_from ef a n -> a<=b -> b+k<=a+n -> disjoint_from ef b k.
Proof.
 intros D L H;induction ef as [|[l h] rest IH];[exact I|]. cbn [disjoint_from] in D|-*. destruct D as [A B]. split;[lia|apply IH,B].
Qed.
Lemma carry df loc rsp qs p b n m m' ef : live df loc rsp qs m p b n -> munch ef m m' ->
 untouched ef loc rsp -> live df loc rsp qs m' p b n.
Proof.
 intros C MU (LD & SH & SP). assert (CELL:forall k v,4<=k<=10 -> cell4 m loc k v -> cell4 m' loc k v).
 { intros k v B [D Q];split;eapply ASpPresSA.rw_cells_munchD;[exact D|exact MU|change (disjoint_from ef (loc+8*k) 4);eapply sub;[exact LD|lia|lia]|exact Q|exact MU|change (disjoint_from ef (shadow_of loc+k) 1);eapply sub;[exact SH|lia|lia]]. }
 destruct df;cbn [live] in *;[|eapply CELL;[lia|exact C]].
 destruct C as (P & BT & N & PTR & QS). split;[eapply CELL;[lia|exact P]|]. split;[eapply CELL;[lia|exact BT]|]. split;[eapply CELL;[lia|exact N]|].
 split;eapply ASpPresSA.rw_cells_munchD;[exact PTR|exact MU|change (disjoint_from ef (rsp+24) 8);eapply sub;[exact SP|lia|lia]|exact QS|exact MU|change(disjoint_from ef (rsp+16) 8);eapply sub;[exact SP|lia|lia]].
Qed.
