(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerRegionA SerializerRangesA SerializerStorageA SerializerBodyA SerializerJoinedA SerializerPreparedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import InitMem.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module S:=SerializerStorageA.
Module P:=SerializerPreparedA.
Module G:=SerializerRegionA.
Module D:=SerializerRangesA.
Module B:=SerializerBodyA.
Lemma cell1 m a bs : rw_cells psegsAS m a [CB 1 bs] -> exists v,rw_cells psegsAS m a [C1 v].
Proof. intros [[[LEN _] BY] WR]. change (length bs=1%nat) in LEN. destruct bs as [|v [|v' bs]];cbn in LEN;try discriminate. exists v. exact(conj(conj(conj I I) BY) WR). Qed.
Lemma cell4 m a bs : rw_cells psegsAS m a [CB 4 bs] -> exists v,rw_cells psegsAS m a [C4 v].
Proof. intros [[[LEN _] BY] WR]. change (length bs=4%nat) in LEN. exists (le_bytes_to_word bs). split;[split;[exact(conj I I)|]|exact WR]. cbn [cells_bytes cbytes] in BY|-*. rewrite ABytes.le4_of_bytes by exact LEN. exact BY. Qed.
Lemma cell8 m a bs : rw_cells psegsAS m a [CB 8 bs] -> exists v,rw_cells psegsAS m a [C8 v].
Proof. intros [[[LEN _] BY] WR]. change (length bs=8%nat) in LEN. exists (le_bytes_to_word bs). split;[split;[exact(conj I I)|]|exact WR]. cbn [cells_bytes cbytes] in BY|-*. rewrite ABytes.le8_of_bytes by exact LEN. exact BY. Qed.
Section Locals.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(st:AsanCtrl.astate)(LB live:list ABase.ablock)(m0:mem)(sav:list cell)(fk loc sp:Z).
Hypothesis CTX:spctx_okSA F K SPE.
Let body:=B.state F R st LB live m0 sav fk loc sp.
Variable (s:list Z)(m:mem).
Hypothesis BODY:body s m.
Lemma data a (n:nat) : (loc<=a /\ a+Z.of_nat n<=loc+192) \/ (ac_sp F-160<=a /\ a+Z.of_nat n<=ac_sp F) -> exists bs,rw_cells psegsAS m a [CB n bs].
Proof.
 pose proof BODY as [[PL HA _ _ _ ST _ _ REC _ _ _] _ _ _]. intros [H|H].
 - eapply S.stack_bytes;[exact REC|lia|]. unfold SerializerJoinedA.frame_size;destruct(fk=?0);lia.
 - eapply S.stack_bytes;[exact ST| |lia]. pose proof (proj1 CTX) as (_ & _ & ROOM & _);unfold ARM_STACK_A in *;lia.
Qed.
Lemma shade a : shadow_of loc<=a<shadow_of loc+24 -> exists v,rw_cells psegsAS m a [C1 v].
Proof.
 intro X. pose proof BODY as [[PL _ _ _ _ _ _ _ _ WR _ _] _ _ _].
 pose proof (G.geometry F K SPE LB live fk loc sp CTX PL) as (AL & _ & L0 & _).
 pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (_ & GH & _).
 assert (RW:wr_at psegsAS m (shadow_of loc) 24).
 { unfold shw in WR. eapply (wr_at_sub psegsAS m);[exact WR|lia|].
   set (sz:=SerializerJoinedA.frame_size fk). assert (192<=sz) by (unfold sz,SerializerJoinedA.frame_size;destruct (fk=?0);lia).
   rewrite ShzArithA.nshz_val by lia;Z.div_mod_to_equations;lia. }
 destruct (S.available m a 1 ltac:(lia) ltac:(eapply wr_at_sub;[exact RW|lia|change (a+1<=shadow_of loc+24);lia])) as [bs BY]. eapply cell1;exact BY.
Qed.
End Locals.
