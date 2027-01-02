(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image Mem RunConst Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamMessageA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RoLitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_gz_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Local Open Scope Z_scope.
Local Lemma padding : forall a text m, RoLitSA.ro_lit_b a text = true -> mem_inv psegsAS m ->
  exists sl, bytes_at psegsAS m a (GzStateP.zbytes text ++ Z_to_bv 8 0 :: sl) /\ length sl = 7%nat.
Proof.
  intros a text m H MI. unfold RoLitSA.ro_lit_b in H.
  destruct (image_bytes psegsAS (a + Z.of_nat (length text) + 1) 7) as [sl|] eqn:IM; [| discriminate].
  pose proof (image_bytes_length psegsAS 7 _ _ IM) as LS.
  apply andb_prop in H as [H HI]. apply andb_prop in H as [H LO]. apply andb_prop in H as [RB _].
  apply Z.leb_le in HI, LO. exists sl. split; [|exact LS].
  apply ro_bytes_b_sound in RB.
  assert (B : bytes_at psegsAS m a (map (Z_to_bv 8) (text ++ [0]) ++ sl)).
  { apply Mem.ro_bytes_at; [exact MI|exact LO|rewrite length_app,length_map,length_app,LS; cbn [length]; lia|exact RB]. }
  rewrite map_app, <-app_assoc in B. exact B.
Qed.

Lemma string m n p : mem_inv psegsAS m -> GlobShzA.glob_shz_tabA m ->
 StreamMessageA.literal n p=true -> note_msg_siteSA.msg_strSA m p (ZApiMisc.zmsg n).
Proof.
 intros mi global cert.
 destruct (StreamMessageA.decode n p cert) as (pos & lit & row & rel & high & _).
 destruct (padding _ _ _ lit mi) as (pad & raw & size).
 destruct (RoLitSA.ro_lit_of_b _ _ lit) as (_ & _ & characters).
 destruct (GlobShzA.glob_okA _ _ _ global row rel) as (shz & runtime).
 pose proof GlobShzA.asan_globals_rowsA as rows. rewrite Forall_forall in rows.
 destruct (rows _ row) as (lo & hi & _). cbn [fst snd] in lo,hi.
 exists pad. change (bytes_at psegsAS m p (Stdio.to_bytes (ZApiMisc.zmsg n)++Z_to_bv 8 0::pad)) in raw.
 split.
 - pose proof (bytes_at_rdn psegsAS m p _ 0 (length (Stdio.to_bytes (ZApiMisc.zmsg n)++Z_to_bv 8 0::pad)) raw ltac:(lia)) as rd.
   rewrite Z.add_0_r in rd. cbn [skipn] in rd. rewrite firstn_all,length_app in rd. unfold Stdio.to_bytes in rd;rewrite length_map in rd;exact rd.
 - split;[apply ser_gz_siteSU_proof.zbytes_nonul;exact characters|].
   split;[rewrite size;pose proof (Z.mod_pos_bound (-(p+zlength (ZApiMisc.zmsg n)+1)) 8 ltac:(lia));lia|].
   split;[eapply Forall_impl;[|exact characters];cbn;intros;lia|].
   split;[exact lo|]. split;[unfold zlength;lia|]. exact (conj shz runtime).
Qed.

Lemma deflate m n ma : mem_inv psegsAS m -> GlobShzA.glob_shz_tabA m -> ZdRepA.zmsg_defA n ma ->
 (n=ZIface.MSG_NULL -> ma mod 2^64=0) /\
 (n<>ZIface.MSG_NULL -> 0<ma mod 2^64 /\ note_msg_siteSA.msg_strSA m (ma mod 2^64) (ZApiMisc.zmsg n)).
Proof.
 intros mi gs msg. destruct (StreamMessageA.deflate _ _ msg) as [(eq & zero)|(neq & lit)].
 - split;[auto|contradiction].
 - split;[contradiction|]. intros _. split;[exact (proj1 (StreamMessageA.decode _ _ lit))|eapply string;eassumption].
Qed.
