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
Section Steps.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(st:AsanCtrl.astate)(LB live:list ABase.ablock)(m0:mem)(sav:list cell)(fk loc sp:Z).
Hypotheses (CTX:spctx_okSA F K SPE)(BK:EntryKitA.lb_ablk LB)(SAV:Z.of_nat(cells_size sav)=104).
Let body:=B.state F R st LB live m0 sav fk loc sp.
Let S:=G.slot F.
Lemma same s m m' ef : body s m -> munch ef m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
 Forall (fun i:Z*Z=>W.region F loc sp (fst i)(snd i)) ef -> disjoint_from ef S 20 -> disjoint_from ef AddrAS.d_ser_win 32768 -> body s m'.
Proof.
 intros B0 MU GR MI AL OUT DI. pose proof B0 as [_ SC _ _]. eapply (B.raw F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact B0|exact MU|exact GR|exact MI|exact AL| |].
 - eapply ASpPresSA.rw_cells_munchD;[exact SC|exact MU|exact OUT].
 - eapply B.buffer_after;[exact B0|exact MU|exact DI].
Qed.
Lemma append s n b m m' ef : body s m -> munch ef m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
 Forall (fun i:Z*Z=>W.region F loc sp (fst i)(snd i)) ef -> disjoint_from ef (S+16) 4 -> disjoint_from ef AddrAS.d_ser_win 32768 ->
 zlength s=n -> n<4194304 -> rw_cells psegsAS m' S [C8 (wz(Z.lxor (fnv64 s) b*1099511628211))] ->
 rw_cells psegsAS m' (S+8) [C8(wz(n+1))] -> body(s++[b]) m'.
Proof.
 intros B0 MU GR MI AL OUT DI LEN CAP H C. pose proof B0 as [_ SC _ _].
 eapply (B.raw F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact B0|exact MU|exact GR|exact MI|exact AL| |].
 - eapply SerializerDigestA.snoc;[exact LEN|exact CAP|exact H|exact C|].
   destruct (SerializerDigestA.view m S s n SC LEN ltac:(lia)) as (_ & _ & T).
   eapply ASpPresSA.rw_cells_munchD;[exact T|exact MU|exact OUT].
 - eapply B.buffer_after;[exact B0|exact MU|exact DI].
Qed.
End Steps.
