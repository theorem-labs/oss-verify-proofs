(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Walk Frame Step RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitBSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerSetupAU.
Import ListNotations. Open Scope Z_scope.

Lemma word1 {rc : runConstT} m a sz bytes off :
  rw_cells psegsAUS m a [CB sz bytes] -> (off+1<=sz)%nat ->
  exists v, rw_cells psegsAUS m (a+Z.of_nat off) [C1 v].
Proof.
  intros C L. destruct (SerializerSetupAU.cb_window m a sz bytes off 1 C L) as (bs & LEN & B).
  destruct bs as [|v [|v' bs]]; cbn in LEN; try discriminate.
  exists v. destruct B as [[_ BA] WR]. exact (conj (conj (conj I I) BA) WR).
Qed.

Lemma word4 {rc : runConstT} m a sz bytes off :
  rw_cells psegsAUS m a [CB sz bytes] -> (off+4<=sz)%nat ->
  exists v, rw_cells psegsAUS m (a+Z.of_nat off) [C4 v].
Proof.
  intros C L. destruct (SerializerSetupAU.cb_window m a sz bytes off 4 C L) as (bs & LEN & B).
  exists (le_bytes_to_word bs). destruct B as [[_ BC] WC]. split; [split; [exact (conj I I)|]|exact WC].
  cbn [cells_bytes cbytes] in BC |- *. rewrite ABytes.le4_of_bytes by exact LEN. exact BC.
Qed.

Lemma word8 {rc : runConstT} m a sz bytes off :
  rw_cells psegsAUS m a [CB sz bytes] -> (off+8<=sz)%nat ->
  exists v, rw_cells psegsAUS m (a+Z.of_nat off) [C8 v].
Proof.
  intros C L. destruct (SerializerSetupAU.cb_window m a sz bytes off 8 C L) as (bs & LEN & B).
  exists (le_bytes_to_word bs). destruct B as [[_ BC] WC]. split; [split; [exact (conj I I)|]|exact WC].
  cbn [cells_bytes cbytes] in BC |- *. rewrite ABytes.le8_of_bytes by exact LEN. exact BC.
Qed.

Lemma start {rc : runConstT} m sp f d : SerializerSetupAU.storage m (sp+160) f d ->
  exists tag ok clo off flags cx p q,
    rw_cells psegsAUS m (f+64) [C1 tag] /\
    rw_cells psegsAUS m (f+48) [C1 ok] /\
    rw_cells psegsAUS m (f+32) [C1 clo] /\
    rw_cells psegsAUS m (f+208) [C8 off] /\
    rw_cells psegsAUS m (f+240) [C4 flags] /\
    rw_cells psegsAUS m (f+256) [C4 cx] /\
    rw_cells psegsAUS m (sp+16) [C8 p] /\
    rw_cells psegsAUS m (sp+24) [C8 q] /\
    rw_cells psegsAUS m (shadow_of f+4) [C1 (Z_to_bv 8 (-8))] /\
    rw_cells psegsAUS m (shadow_of f+6) [C1 (Z_to_bv 8 (-8))] /\
    rw_cells psegsAUS m (shadow_of f+8) [C1 (Z_to_bv 8 (-8))] /\
    rw_cells psegsAUS m (shadow_of f+26) [C1 (Z_to_bv 8 (-8))] /\
    rw_cells psegsAUS m (shadow_of f+30) [C1 (Z_to_bv 8 (-8))] /\
    rw_cells psegsAUS m (shadow_of f+32) [C1 (Z_to_bv 8 (-8))].
Proof.
  intros ((bytes & B) & SH & (scratch & R) & _).
  replace (sp+160+ -152) with (sp+8) in R by lia.
  destruct (word1 m (f+24) 480 bytes 40 B ltac:(lia)) as (tag & Htag).
  replace (f+24+Z.of_nat 40) with (f+64) in Htag by lia.
  destruct (word1 m (f+24) 480 bytes 24 B ltac:(lia)) as (ok & Hok).
  replace (f+24+Z.of_nat 24) with (f+48) in Hok by lia.
  destruct (word1 m (f+24) 480 bytes 8 B ltac:(lia)) as (clo & Hclo).
  replace (f+24+Z.of_nat 8) with (f+32) in Hclo by lia.
  destruct (word8 m (f+24) 480 bytes 184 B ltac:(lia)) as (off & Hoff).
  replace (f+24+Z.of_nat 184) with (f+208) in Hoff by lia.
  destruct (word4 m (f+24) 480 bytes 216 B ltac:(lia)) as (flags & Hflags).
  replace (f+24+Z.of_nat 216) with (f+240) in Hflags by lia.
  destruct (word4 m (f+24) 480 bytes 232 B ltac:(lia)) as (cx & Hcx).
  replace (f+24+Z.of_nat 232) with (f+256) in Hcx by lia.
  destruct (word8 m (sp+8) 40 scratch 8 R ltac:(lia)) as (p & Hp).
  replace (sp+8+Z.of_nat 8) with (sp+16) in Hp by lia.
  destruct (word8 m (sp+8) 40 scratch 16 R ltac:(lia)) as (q & Hq).
  replace (sp+8+Z.of_nat 16) with (sp+24) in Hq by lia.
  exists tag,ok,clo,off,flags,cx,p,q.
  repeat (split;[assumption|]).
  split; [exact (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 4 SH))|].
  split; [exact (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 6 SH))|].
  split; [exact (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 8 SH))|].
  split; [exact (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 26 SH))|].
  split; [exact (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 30 SH))|].
  exact (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 32 SH)).
Qed.
