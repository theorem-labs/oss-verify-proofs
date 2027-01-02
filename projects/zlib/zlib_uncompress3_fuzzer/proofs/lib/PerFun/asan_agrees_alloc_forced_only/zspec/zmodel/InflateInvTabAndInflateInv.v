(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/Inflate.v, SHA-256
   3677e752beb3bc2e02b2aec17bf19b1fec56cac4454ccc1c3dfa0afe6db07bd3 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/InflateInv.v, SHA-256
   099d59d77f009917668606b3328c4c0558e098eac0c2f6db4aca8ebb45e7fb30 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/InflateInvTab.v, SHA-256
   5a3b9e8d639572b6aa4e29586a0b194dacac76a4335a6a5132799284f3207764; 3 files joined in one, each a module with its old
   name; only the library's path. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/InflateInvAnd2More.v,
   SHA-256 15c451a6385a150287b0459028ac6e37f32e4b679b91de79034b90460b487988; 2 modules of that file joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/InflateInvTabAndInflateInv.v,
   SHA-256 15f5dfbc380b32b0b77d62ca1dc0ac54fb5686c866e604e6650b4d04ddec60b5; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them InflateInvTabAndInflateInv.<module>:
   InflateInv, InflateInvTab. *)
From Stdlib Require btauto.Btauto ZArith.ZArith Lists.List Bool.Bool micromega.Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require Prog
  ZIface
  InflateState Inftrees InflateFastAnd2More InflateGarbBase.

Module InflateInv.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Prog ZIface
  InflateState
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateFastAnd2More.InflateFast InflateFastAnd2More.InflateArms InflateGarbBase.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition term_ok (ty : codetype) (maxb : Z) (e : Z) : bool :=
  let op := code_op e in let b := code_bits e in let v := code_val e in
  (1 <=? b) && (b <=? maxb) &&
  match ty with
  | LENS => ((op =? 0) && (v <? 256))
            || ((16 <=? op) && (op <=? 21) && (3 <=? v) && (v + Z.shiftl 1 (op - 16) - 1 <=? 258))
            || (negb (Z.land op 64 =? 0) && (Z.land op 16 =? 0))
  | DISTS => ((16 <=? op) && (op <=? 29) && (1 <=? v) && (v + Z.shiftl 1 (op - 16) - 1 <=? 32768))
             || (negb (Z.land op 64 =? 0) && (Z.land op 16 =? 0) && (Z.land op 32 =? 0))
  | CODES => (op =? 0) || (op =? 64)
  end.

Definition is_linkop (op : Z) : bool := (1 <=? op) && (op <=? 15).

Definition root_ok (ty : codetype) (rd : Z -> Z) (root ext : Z) (e : Z) : bool :=
  let op := code_op e in
  if is_linkop op then
    (code_bits e =? root) && (op <=? 15 - root) && (Z.shiftl 1 root <=? code_val e) && (code_val e + Z.shiftl 1 op <=? ext)
    && forallb (fun j => let e' := rd (code_val e + j) in negb (is_linkop (code_op e')) && term_ok ty (15 - root) e')
               (zupto (Z.shiftl 1 op))
  else term_ok ty root e.

Definition tab_ok (ty : codetype) (rd : Z -> Z) (root ext : Z) : bool :=
  (1 <=? root) && (root <=? 15) && (Z.shiftl 1 root <=? ext) &&
  forallb (fun i => root_ok ty rd root ext (rd i)) (zupto (Z.shiftl 1 root)).

Lemma lenfix_ok : tab_ok LENS (arr_get lenfix_a) 9 512 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma distfix_ok : tab_ok DISTS (arr_get distfix_a) 5 32 = true.
Proof. vm_compute. reflexivity. Qed.

Definition cat (codes : arr) (p : codeptr) (i : Z) : Z :=
  match p with
  | CDyn ofs => arr_get codes (ofs + i)
  | CLenfix => arr_get lenfix_a i
  | CDistfix => arr_get distfix_a i
  end.

Definition mrank (m : Z) : Z :=
  if m =? EXLEN then 7 else if m =? EXTRA then 6 else if m =? NAME then 5
  else if (m =? COMMENT) || (m =? COPY_) then 4
  else if (m =? HCRC) || (m =? HEAD) || (m =? DICT) || (m =? COPY) || (m =? LENLENS) then 3
  else if (m =? TYPE) || (m =? TYPEDO) || (m =? CODELENS) || (m =? DISTEXT) then 2
  else if (m =? CHECK) || (m =? LENGTH) || (m =? FLAGS) || (m =? STORED) || (m =? LEN_) || (m =? LENEXT) || (m =? MATCH) then 1
  else 0.
Definition PHI (w : iw) : Z :=
  let r := w_r w in 8 * (8 * ir_have r + ir_bits r + ir_left r) + mrank (is_mode (w_s w)).

Lemma shiftl_1 : forall n, 0 <= n -> Z.shiftl 1 n = 2 ^ n.
Proof. intros n Hn. rewrite Z.shiftl_1_l. reflexivity. Qed.

Lemma tab_ok_root : forall ty rd root ext, tab_ok ty rd root ext = true ->
  1 <= root <= 15 /\ 2 ^ root <= ext /\
  forall i, 0 <= i < 2 ^ root -> root_ok ty rd root ext (rd i) = true.
Proof.
  intros ty rd root ext H. unfold tab_ok in H.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.leb_le in H3. rewrite shiftl_1 in H3 by lia.
  split; [lia|]. split; [exact H3|]. intros i Hi. apply (forallb_zupto _ _ H4). rewrite shiftl_1 by lia. exact Hi.
Qed.

Lemma root_ok_cases : forall ty rd root ext e, 0 <= root -> root_ok ty rd root ext e = true ->
  (is_linkop (code_op e) = false /\ term_ok ty root e = true)
  \/ (is_linkop (code_op e) = true /\ code_bits e = root /\ code_op e <= 15 - root /\ 2 ^ root <= code_val e
      /\ code_val e + 2 ^ code_op e <= ext
      /\ forall j, 0 <= j < 2 ^ code_op e ->
           is_linkop (code_op (rd (code_val e + j))) = false /\ term_ok ty (15 - root) (rd (code_val e + j)) = true).
Proof.
  intros ty rd root ext e Hr H. unfold root_ok in H.
  destruct (is_linkop (code_op e)) eqn:L.
  - right. unfold is_linkop in L. apply andb_prop in L as [L1 L2]. apply Z.leb_le in L1. apply Z.leb_le in L2.
    apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2]. apply andb_prop in H as [H1 H5].
    apply Z.eqb_eq in H1. apply Z.leb_le in H5. apply Z.leb_le in H2. apply Z.leb_le in H3. rewrite !shiftl_1 in H2, H3 by lia.
    split; [reflexivity|]. split; [exact H1|]. split; [exact H5|]. split; [exact H2|]. split; [exact H3|].
    intros j Hj. pose proof (forallb_zupto _ _ H4 j ltac:(rewrite shiftl_1 by lia; exact Hj)) as Hx. cbv beta in Hx.
    apply andb_prop in Hx as [X1 X2]. split; [| exact X2]. destruct (is_linkop _); [discriminate X1 | reflexivity].
  - left. split; [reflexivity | exact H].
Qed.

Lemma term_ok_bits : forall ty maxb e, term_ok ty maxb e = true -> 1 <= code_bits e <= maxb.
Proof.
  intros ty maxb e H. unfold term_ok in H. apply andb_prop in H as [H _]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.
End InflateInv.

Module InflateInvTab.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Prog ZIface
  InflateState
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateFastAnd2More.InflateFast InflateFastAnd2More.InflateArms InflateGarbBase.
Import InflateInv.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma op_base_tests : forall op, 16 <= op < 32 ->
  Z.land op 16 = 16 /\ Z.land op 64 = 0 /\ Z.land op 32 = 0 /\ Z.land op 240 = 16 /\ Z.land op 15 = op - 16 /\ op <> 0.
Proof.
  intros op H.
  assert (E : op = 16 \/ op = 17 \/ op = 18 \/ op = 19 \/ op = 20 \/ op = 21 \/ op = 22 \/ op = 23 \/ op = 24 \/ op = 25
              \/ op = 26 \/ op = 27 \/ op = 28 \/ op = 29 \/ op = 30 \/ op = 31) by lia.
  repeat (destruct E as [E|E]; [subst op; repeat split; reflexivity || discriminate|]). subst op; repeat split; reflexivity || discriminate.
Qed.

Lemma op_link_tests : forall op, 1 <= op <= 15 ->
  Z.land op 16 = 0 /\ Z.land op 64 = 0 /\ Z.land op 240 = 0 /\ op <> 0.
Proof.
  intros op H.
  assert (E : op = 1 \/ op = 2 \/ op = 3 \/ op = 4 \/ op = 5 \/ op = 6 \/ op = 7 \/ op = 8 \/ op = 9 \/ op = 10
              \/ op = 11 \/ op = 12 \/ op = 13 \/ op = 14 \/ op = 15) by lia.
  repeat (destruct E as [E|E]; [subst op; repeat split; reflexivity || discriminate|]). subst op; repeat split; reflexivity || discriminate.
Qed.

Lemma term_ok_LENS : forall maxb e, term_ok LENS maxb e = true ->
  1 <= code_bits e <= maxb /\
  ((code_op e = 0 /\ code_val e < 256)
   \/ (16 <= code_op e < 32 /\ 3 <= code_val e /\ code_val e + Z.shiftl 1 (code_op e - 16) - 1 <= 258 /\ code_op e <= 21)
   \/ (Z.land (code_op e) 64 <> 0 /\ Z.land (code_op e) 16 = 0)).
Proof.
  intros maxb e H. unfold term_ok in H. cbv zeta in H.
  apply andb_prop in H as [H K]. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  split; [lia|].
  apply Bool.orb_prop in K as [K|K]; [apply Bool.orb_prop in K as [K|K]|].
  - left. apply andb_prop in K as [K1 K2]. apply Z.eqb_eq in K1. apply Z.ltb_lt in K2. lia.
  - right; left. apply andb_prop in K as [K K4]. apply andb_prop in K as [K K3]. apply andb_prop in K as [K1 K2].
    apply Z.leb_le in K1. apply Z.leb_le in K2. apply Z.leb_le in K3. apply Z.leb_le in K4. lia.
  - right; right. apply andb_prop in K as [K1 K2]. apply Bool.negb_true_iff in K1. apply Z.eqb_neq in K1. apply Z.eqb_eq in K2. lia.
Qed.

Lemma term_ok_DISTS : forall maxb e, term_ok DISTS maxb e = true ->
  1 <= code_bits e <= maxb /\
  ((16 <= code_op e < 32 /\ 1 <= code_val e /\ code_val e + Z.shiftl 1 (code_op e - 16) - 1 <= 32768 /\ code_op e <= 29)
   \/ (Z.land (code_op e) 64 <> 0 /\ Z.land (code_op e) 16 = 0 /\ Z.land (code_op e) 32 = 0)).
Proof.
  intros maxb e H. unfold term_ok in H. cbv zeta in H.
  apply andb_prop in H as [H K]. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  split; [lia|].
  apply Bool.orb_prop in K as [K|K].
  - left. apply andb_prop in K as [K K4]. apply andb_prop in K as [K K3]. apply andb_prop in K as [K1 K2].
    apply Z.leb_le in K1. apply Z.leb_le in K2. apply Z.leb_le in K3. apply Z.leb_le in K4. lia.
  - right. apply andb_prop in K as [K K3]. apply andb_prop in K as [K1 K2].
    apply Bool.negb_true_iff in K1. apply Z.eqb_neq in K1. apply Z.eqb_eq in K2. apply Z.eqb_eq in K3. lia.
Qed.

Lemma is_linkop_true : forall op, is_linkop op = true <-> 1 <= op <= 15.
Proof.
  intros op. unfold is_linkop. rewrite Bool.andb_true_iff, Z.leb_le, Z.leb_le. lia.
Qed.
Lemma is_linkop_false : forall op, is_linkop op = false <-> ~ (1 <= op <= 15).
Proof.
  intros op. rewrite <- is_linkop_true. destruct (is_linkop op); split; intros; congruence.
Qed.


Lemma tab_root_entry : forall ty rd root ext i, tab_ok ty rd root ext = true -> 0 <= i < 2 ^ root ->
  1 <= code_bits (rd i) <= root /\ 1 <= root <= 15 /\ 2 ^ root <= ext /\
  ((is_linkop (code_op (rd i)) = false /\ term_ok ty root (rd i) = true)
   \/ (1 <= code_op (rd i) <= 15 - root /\ code_bits (rd i) = root /\ 2 ^ root <= code_val (rd i)
       /\ code_val (rd i) + 2 ^ code_op (rd i) <= ext
       /\ forall j, 0 <= j < 2 ^ code_op (rd i) ->
            is_linkop (code_op (rd (code_val (rd i) + j))) = false /\ term_ok ty (15 - root) (rd (code_val (rd i) + j)) = true)).
Proof.
  intros ty rd root ext i T Hi. destruct (tab_ok_root _ _ _ _ T) as (R1 & R2 & R3).
  pose proof (root_ok_cases ty rd root ext (rd i) ltac:(lia) (R3 i Hi)) as C.
  destruct C as [[L TM] | (L & B & OP & V & X & SUB)].
  - split; [apply (term_ok_bits _ _ _ TM)|]. split; [exact R1|]. split; [exact R2|]. left. split; assumption.
  - apply is_linkop_true in L. split; [lia|]. split; [exact R1|]. split; [exact R2|]. right.
    split; [lia|]. split; [exact B|]. split; [exact V|]. split; [exact X|]. exact SUB.
Qed.

Lemma tab_ok_ext : forall ty rd rd' root ext,
  (forall i, 0 <= i < ext -> rd' i = rd i) -> tab_ok ty rd root ext = true -> tab_ok ty rd' root ext = true.
Proof.
  intros ty rd rd' root ext E T. pose proof (tab_ok_root _ _ _ _ T) as (R1 & R2 & R3).
  unfold tab_ok. apply andb_true_intro. split; [apply andb_true_intro; split; [apply andb_true_intro; split; apply Z.leb_le; lia | apply Z.leb_le; rewrite shiftl_1 by lia; lia]|].
  apply forallb_forall. intros i Hi. apply zupto_spec in Hi. rewrite shiftl_1 in Hi by lia.
  rewrite (E i) by lia.
  destruct (root_ok_cases ty rd root ext (rd i) ltac:(lia) (R3 i Hi)) as [[L TM] | (L & B & OP & V & X & SUB)]; unfold root_ok; rewrite L.
  - exact TM.
  - pose proof (proj1 (is_linkop_true _) L) as L'. apply andb_true_intro. split.
    + repeat (apply andb_true_intro; split); try (apply Z.leb_le; rewrite ?shiftl_1 by lia; lia). apply Z.eqb_eq. exact B.
    + apply forallb_forall. intros j Hj. apply zupto_spec in Hj. rewrite shiftl_1 in Hj by lia.
      cbv beta. rewrite (E (code_val (rd i) + j)) by lia. destruct (SUB j Hj) as [A1 A2]. rewrite A1, A2. reflexivity.
Qed.
End InflateInvTab.
