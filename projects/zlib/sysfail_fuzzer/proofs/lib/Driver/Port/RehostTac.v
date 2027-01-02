(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate RehostTac to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dkit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Notation mem := (word -> option byte) (only parsing).



Definition gz_head (have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                    reset skip seek err msg : Z) (pad0 pad1 : list byte) : list cell :=
  [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos);
   C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
   C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0)); C4 (wz how); CB 4 (firstn 4 (skipn 8 pad0));
   C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 pad0)); C8 (wz msg)].
Definition zs_head (ni ai ti no ao to : Z) (pad1 pad2 : list byte) : list cell :=
  [C8 (wz ni); C4 (wz ai); CB 4 pad1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 pad2; C8 (wz to)].
Definition GZ_STATE_SIZE : Z := 248.

 
Lemma sx32_wz : forall v, - 2^31 <= v < 2^31 -> sx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold sx32. apply bv_eq. rewrite !Z_to_bv_unsigned. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in Hv. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Lemma zx32_wz : forall v, 0 <= v < 2^32 -> zx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold zx32. f_equal. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  change (2 ^ 32) with 4294967296 in *. rewrite (Z.mod_small v) by lia. apply Z.mod_small. lia.
Qed.
Lemma bv_swrap32_id : forall z, - 2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2 ^ 31) with 2147483648 in Hz. change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.
Lemma le8_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 8 z = le8 (wz z).
Proof. intros z Hz. unfold le8, word_to_le_bytes. rewrite unsigned_lit by lia. reflexivity. Qed.
Lemma le4_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 4 z = le4 (wz z).
Proof. intros z Hz. unfold le4. rewrite unsigned_lit by lia. reflexivity. Qed.
Lemma le2_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 2 z = le2 (wz z).
Proof. intros z Hz. unfold le2. rewrite unsigned_lit by lia. reflexivity. Qed.
Ltac fix_litstore :=
  match goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) => rewrite (le8_lit z) by lia
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) => rewrite (le4_lit z) by lia
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 2 ?z)) _) => rewrite (le2_lit z) by lia
  end.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt); rewrite ?sx32_wz, ?zx32_wz, ?bv_swrap32_id by lia.
Lemma land_ones64 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof. intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Ltac br_norm K := zify_cond K; rewrite ?unsigned_lit in K by lia; rewrite ?land_ones64 in K by lia.
Ltac br_true := let K := fresh "K" in if_cases K; br_norm K; [clear K | exfalso; lia].
Ltac br_false := let K := fresh "K" in if_cases K; br_norm K; [exfalso; lia | clear K].

 
Definition pad0_ag (v : Z) (p : list byte) : list byte := firstn 8 p ++ le4 (wz v) ++ skipn 12 p.

Lemma le4_length14 : forall w : word, length (le4 w) = 4%nat.
Proof. intros w. reflexivity. Qed.

Lemma pad0_ag_parts : forall v p, (12 <= length p)%nat ->
  firstn 4 (pad0_ag v p) = firstn 4 p
  /\ firstn 4 (skipn 4 (pad0_ag v p)) = firstn 4 (skipn 4 p)
  /\ firstn 4 (skipn 8 (pad0_ag v p)) = le4 (wz v)
  /\ firstn 4 (skipn 12 (pad0_ag v p)) = firstn 4 (skipn 12 p).
Proof.
  intros v p L. unfold pad0_ag.
  assert (L8 : length (firstn 8 p) = 8%nat) by (rewrite length_firstn; lia).
  split; [| split; [| split]].
  - rewrite firstn_app, L8. replace (4 - 8)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
    rewrite firstn_firstn. reflexivity.
  - rewrite skipn_app, L8. replace (4 - 8)%nat with 0%nat by lia. rewrite skipn_O.
    rewrite skipn_firstn_comm. replace (8 - 4)%nat with 4%nat by lia.
    rewrite firstn_app, length_firstn, length_skipn.
    replace (4 - Nat.min 4 (length p - 4))%nat with 0%nat by lia.
    rewrite firstn_O, app_nil_r, firstn_firstn. reflexivity.
  - rewrite skipn_app, L8. replace (8 - 8)%nat with 0%nat by lia. rewrite skipn_O.
    rewrite skipn_all2 by lia. cbn [app]. rewrite firstn_app, le4_length14. replace (4 - 4)%nat with 0%nat by lia.
    rewrite firstn_O, app_nil_r. apply firstn_all2. rewrite le4_length14. lia.
  - rewrite skipn_app, L8. rewrite skipn_all2 by lia. cbn [app].
    rewrite skipn_app, le4_length14. replace (12 - 8 - 4)%nat with 0%nat by lia. rewrite skipn_O.
    rewrite skipn_all2 by (rewrite le4_length14; lia). reflexivity.
Qed.

 
Lemma rw_cells_c4_cb4 : forall segs m A pre (w : word) post,
  rw_cells segs m A (pre ++ C4 w :: post) -> rw_cells segs m A (pre ++ CB 4 (le4 w) :: post).
Proof.
  intros segs m A pre w post [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [_ H3]].
  split; [split|].
  - apply cells_wf_app. split; [exact H1| split; [reflexivity| exact H3]].
  - rewrite cells_bytes_app in *. cbn [cells_bytes cbytes] in *. exact Hb.
  - rewrite cells_size_app in *. cbn [cells_size csize] in *. exact Hw.
Qed.

 
Lemma gz_head_pad0_len : forall segs m A have nxt pos mode fd path size want inp outp direct how start eof past level
                                strategy reset skip seek err msg pad0 pad1,
  rw_cells segs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                             reset skip seek err msg pad0 pad1) ->
  (12 <= length pad0)%nat.
Proof.
  intros until pad1. intros [[Hwf _] _]. unfold gz_head in Hwf. cbn [cells_wf cell_wf] in Hwf.
  destruct Hwf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  rewrite length_firstn, length_skipn in H. lia.
Qed.

 
Lemma head_again_set : forall segs m A have nxt pos mode fd path size want inp outp direct how start eof past level
                              strategy reset skip seek err msg pad0 pad1 v,
  (12 <= length pad0)%nat ->
  rw_cells segs m A
    [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos);
     C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
     C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0)); C4 (wz how); C4 (wz v);
     C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
     C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 pad0)); C8 (wz msg)] ->
  rw_cells segs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                             reset skip seek err msg (pad0_ag v pad0) pad1).
Proof.
  intros until v. intros L H.
  apply (rw_cells_c4_cb4 segs m A
           [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos);
            C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
            C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0)); C4 (wz how)]) in H.
  destruct (pad0_ag_parts v pad0 L) as (E1 & E2 & E3 & E4).
  unfold gz_head. rewrite E1, E2, E3, E4. exact H.
Qed.

 
Lemma pad0_ag_ag : forall v w p, (12 <= length p)%nat -> pad0_ag v (pad0_ag w p) = pad0_ag v p.
Proof.
  intros v w p L. unfold pad0_ag.
  assert (L8 : length (firstn 8 p) = 8%nat) by (rewrite length_firstn; lia).
  assert (L12 : length (firstn 8 p ++ le4 (wz w)) = 12%nat) by (rewrite length_app, L8, le4_length14; reflexivity).
  f_equal.
  - rewrite firstn_app, L8. replace (8 - 8)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r, firstn_firstn.
    reflexivity.
  - f_equal. rewrite app_assoc, skipn_app, L12. rewrite skipn_all2 by lia.
    replace (12 - 12)%nat with 0%nat by lia. rewrite skipn_O. reflexivity.
Qed.

 
Lemma lts0_pos : forall r, 0 < r < 2 ^ 63 -> bv_lts (Z_to_bv 64 0) (Z_to_bv 64 r) = true.
Proof.
  intros r H. rewrite bv_lts_zero_l, Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
  rewrite Z.mod_small by lia. apply andb_true_intro. split; apply Z.ltb_lt; lia.
Qed.
Lemma lts_0_m1 : bv_lts (Z_to_bv 64 0) (Z_to_bv 64 (-1)) = false.
Proof. vm_compute. reflexivity. Qed.
Lemma lts_m1_0 : bv_lts (Z_to_bv 64 (-1)) (Z_to_bv 64 0) = true.
Proof. vm_compute. reflexivity. Qed.
