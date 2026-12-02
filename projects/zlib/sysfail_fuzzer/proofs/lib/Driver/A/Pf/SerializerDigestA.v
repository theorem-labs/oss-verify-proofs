(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require H_serbytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Local Opaque Z.to_nat.
Lemma uncapped m a bytes n : zlength bytes=n -> n<=4194304 ->
 A_serU32A.scellsA m a bytes <-> rw_cells psegsAS m a [C8(wz(fnv64 bytes));C8(wz n);C4(wz 0)].
Proof.
 intros L CAP. unfold A_serU32A.scellsA. rewrite firstn_all2 by (apply Nat2Z.inj_le;rewrite Z2Nat.id by lia;unfold zlength in L;lia).
 rewrite L,(proj2 (Z.leb_le _ _) CAP);reflexivity.
Qed.
Lemma view m a bytes n : A_serU32A.scellsA m a bytes -> zlength bytes=n -> n<=4194304 ->
 rw_cells psegsAS m a [C8(wz(fnv64 bytes))] /\ rw_cells psegsAS m (a+8) [C8(wz n)] /\ rw_cells psegsAS m (a+16) [C4(wz 0)].
Proof.
 intros SC LEN CAP. apply (proj1(uncapped _ _ _ _ LEN CAP)) in SC.
 apply (proj1(Startup_kit.rw_cells_app _ _ _ [C8(wz(fnv64 bytes))] _)) in SC as [H T]. split;[exact H|].
 apply (proj1(Startup_kit.rw_cells_app _ _ _ [C8(wz n)] _)) in T as [L T]. split;[exact L|]. replace (a+16) with (a+8+8) by lia;exact T.
Qed.
Lemma snoc m a bytes n b :
 zlength bytes=n -> n<4194304 -> rw_cells psegsAS m a [C8(wz(Z.lxor (fnv64 bytes) b*1099511628211))] ->
 rw_cells psegsAS m (a+8) [C8(wz(n+1))] -> rw_cells psegsAS m (a+16) [C4(wz 0)] -> A_serU32A.scellsA m a (bytes++[b]).
Proof.
 intros L N H C T. assert (LE:zlength(bytes++[b])=n+1) by (unfold zlength in *;rewrite length_app,Nat2Z.inj_add;cbn;lia).
 apply (proj2(uncapped _ _ _ _ LE ltac:(lia))).
 rewrite H_serbytes.fnv64_snoc,fnv_step_spec;unfold two64,fnv_prime. rewrite Z_to_bv_mod64'.
 apply (proj2(Startup_kit.rw_cells_app _ _ _ [C8(wz(Z.lxor (fnv64 bytes) b*1099511628211))] _));split;[exact H|].
 apply (proj2(Startup_kit.rw_cells_app _ _ _ [C8(wz(n+1))] _));split;[exact C|]. change (rw_cells psegsAS m (a+8+8) [C4(wz 0)]);replace (a+8+8) with (a+16) by lia;exact T.
Qed.
