(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From Stdlib Require Import Strings.String.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
 
 
Local Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Local Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Local Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.
Local Lemma hex_aux_length : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Local Lemma hex16_length : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_length. reflexivity. Qed.

 
 
 
Definition ib_init_line (wb rc : Z) : list Z := s"inf_back init wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc ++ [10].
Definition ib_wb_line (wb inn pre rc rce : Z) : list Z :=
  s"inf_back wb=" ++ sdecZ wb ++ s" in=" ++ udecZ inn ++ s" pre=" ++ sdecZ pre ++ s" rc=" ++ sdecZ rc ++ s" end=" ++ sdecZ rce ++ [10].
Definition ib_outn_line (outn calls stopped h : Z) : list Z :=
  s"  outn=" ++ udecZ outn ++ s" calls=" ++ udecZ calls ++ s" stopped=" ++ sdecZ stopped ++ s" h=" ++ hex16 h ++ [10].

Lemma ib_init_line_len : forall wb rc, 1 <= zlength (ib_init_line wb rc) <= 239.
Proof.
  intros wb rc. unfold ib_init_line, zlength. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length wb) as L1. pose proof (sdecZ_length rc) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma ib_init_line_bytes : forall wb rc, Forall (fun ch => 0 <= ch < 256) (ib_init_line wb rc).
Proof.
  intros wb rc. unfold ib_init_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma ib_wb_line_len : forall wb inn pre rc rce, 1 <= zlength (ib_wb_line wb inn pre rc rce) <= 239.
Proof.
  intros wb inn pre rc rce. unfold ib_wb_line, zlength. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length wb) as L1. pose proof (udecZ_length inn) as L2. pose proof (sdecZ_length pre) as L3.
  pose proof (sdecZ_length rc) as L4. pose proof (sdecZ_length rce) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ wb). generalize dependent (udecZ inn). generalize dependent (sdecZ pre).
  generalize dependent (sdecZ rc). generalize dependent (sdecZ rce). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma ib_wb_line_bytes : forall wb inn pre rc rce, Forall (fun ch => 0 <= ch < 256) (ib_wb_line wb inn pre rc rce).
Proof.
  intros. unfold ib_wb_line.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma ib_outn_line_len : forall outn calls stopped h, 1 <= zlength (ib_outn_line outn calls stopped h) <= 239.
Proof.
  intros outn calls stopped h. unfold ib_outn_line, zlength. cbv delta [DslBytes.byte].
  pose proof (udecZ_length outn) as L1. pose proof (udecZ_length calls) as L2. pose proof (sdecZ_length stopped) as L3.
  pose proof (hex16_length h) as L4. cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ outn). generalize dependent (udecZ calls). generalize dependent (sdecZ stopped).
  generalize dependent (hex16 h). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma ib_outn_line_bytes : forall outn calls stopped h, Forall (fun ch => 0 <= ch < 256) (ib_outn_line outn calls stopped h).
Proof.
  intros. unfold ib_outn_line.
  repeat first [apply bytes_ok_hex16| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

Lemma mod64_mod32_24SU : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

 
Ltac li24SU H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_24SU].
Ltac lu24SU H := split; [clear - H; lia| rewrite unsigned_lit by (clear - H; lia); reflexivity].

 
 
 
Lemma rw_cells_4C8_24SU : forall sg m A w1 w2 w3 w4, rw_cells sg m A [C8 w1; C8 w2; C8 w3; C8 w4] ->
  rw_cells sg m A [C8 w1] /\ rw_cells sg m (A + 24) [C8 w4].
Proof.
  intros sg m A w1 w2 w3 w4 H. pose proof (proj1 (rw_cells_app sg m A [C8 w1] [C8 w2; C8 w3; C8 w4]) H) as [H1 H2].
  split; [exact H1|]. pose proof (proj1 (rw_cells_app sg m _ [C8 w2; C8 w3] [C8 w4]) H2) as [_ H3].
  cbn [cells_size csize Nat.add Z.of_nat] in H3. replace (A + 24) with (A + 8 + 16) by lia. exact H3.
Qed.

 
Lemma munch_pt24SU : forall W m m' a, munch W m m' -> 0 <= a < 2^64 -> outside W a -> m' (wa a) = m (wa a).
Proof. intros W m m' a MU Ha Hout. apply MU. rewrite wa_unsigned by lia. exact Hout. Qed.

 
Lemma band24_of3 : forall sg (m : word -> option byte) (A A2 A3 : Z) (c1 c2 c3 : list cell) (n : nat),
  rw_cells sg m A c1 -> rw_cells sg m A2 c2 -> rw_cells sg m A3 c3 ->
  A2 = A + Z.of_nat (cells_size c1) -> A3 = A2 + Z.of_nat (cells_size c2) -> n = cells_size (c1 ++ c2 ++ c3) ->
  exists bs, rw_cells sg m A [CB n bs].
Proof.
  intros sg m A A2 A3 c1 c2 c3 n H1 H2 H3 -> -> ->.
  assert (X : rw_cells sg m A ([] ++ (c1 ++ c2 ++ c3) ++ [])).
  { cbn [app]. rewrite app_nil_r. apply (proj2 (rw_cells_app sg m A c1 (c2 ++ c3))). split; [exact H1|].
    apply (proj2 (rw_cells_app sg m _ c2 c3)). split; [exact H2| exact H3]. }
  pose proof (rw_cells_merge sg m A [] (c1 ++ c2 ++ c3) [] X) as Y. cbn [app] in Y. eexists. exact Y.
Qed.
Lemma band24_of2 : forall sg (m : word -> option byte) (A A2 : Z) (c1 c2 : list cell) (n : nat),
  rw_cells sg m A c1 -> rw_cells sg m A2 c2 ->
  A2 = A + Z.of_nat (cells_size c1) -> n = cells_size (c1 ++ c2) ->
  exists bs, rw_cells sg m A [CB n bs].
Proof.
  intros sg m A A2 c1 c2 n H1 H2 -> ->.
  assert (X : rw_cells sg m A ([] ++ (c1 ++ c2) ++ [])).
  { cbn [app]. rewrite app_nil_r. apply (proj2 (rw_cells_app sg m A c1 c2)). split; [exact H1| exact H2]. }
  pose proof (rw_cells_merge sg m A [] (c1 ++ c2) [] X) as Y. cbn [app] in Y. eexists. exact Y.
Qed.

 
 
 
 
Lemma locals_split24 : forall sg (m : word -> option byte) (SPD : Z) (loc : list byte),
  rw_cells sg m SPD [CB 248 loc] ->
  exists b0 b1 b2 b3, rw_cells sg m SPD [CB 80 b0] /\ rw_cells sg m (SPD + 80) [CB 48 b1]
                   /\ rw_cells sg m (SPD + 128) [CB 112 b2] /\ rw_cells sg m (SPD + 240) [CB 8 b3].
Proof.
  intros sg m SPD loc H.
  pose proof (rw_cells_split_CB sg m SPD [] 248 loc [] [80; 48; 112; 8]%nat H eq_refl) as X.
  cbn [app mk_CB_cells] in X.
  set (b0 := firstn 80 loc) in X. set (b1 := firstn 48 (skipn 80 loc)) in X.
  set (b2 := firstn 112 (skipn 48 (skipn 80 loc))) in X. set (b3 := firstn 8 (skipn 112 (skipn 48 (skipn 80 loc)))) in X.
  exists b0, b1, b2, b3.
  pose proof (proj1 (rw_cells_app sg m SPD [CB 80 b0] [CB 48 b1; CB 112 b2; CB 8 b3]) X) as [X0 X1].
  pose proof (proj1 (rw_cells_app sg m _ [CB 48 b1] [CB 112 b2; CB 8 b3]) X1) as [Y1 Y2].
  pose proof (proj1 (rw_cells_app sg m _ [CB 112 b2] [CB 8 b3]) Y2) as [Z2 Z3].
  cbn [cells_size csize Nat.add] in Y1, Z2, Z3.
  change (Z.of_nat 80) with 80 in Y1, Z2, Z3. change (Z.of_nat 48) with 48 in Z2, Z3. change (Z.of_nat 112) with 112 in Z3.
  replace (SPD + 80 + 48) with (SPD + 128) in Z2, Z3 by lia. replace (SPD + 128 + 112) with (SPD + 240) in Z3 by lia.
  split; [exact X0| split; [exact Y1| split; [exact Z2| exact Z3]]].
Qed.

 
Lemma locals_merge24 : forall sg (m : word -> option byte) (SPD : Z) (b0 b3 : list byte) (cs zs : list cell),
  rw_cells sg m SPD [CB 80 b0] -> rw_cells sg m (SPD + 80) cs -> cells_size cs = 48%nat ->
  rw_cells sg m (SPD + 128) zs -> cells_size zs = 112%nat -> rw_cells sg m (SPD + 240) [CB 8 b3] ->
  exists loc', rw_cells sg m SPD [CB 248 loc'].
Proof.
  intros sg m SPD b0 b3 cs zs H0 H1 S1 H2 S2 H3.
  assert (X : rw_cells sg m SPD ([CB 80 b0] ++ cs ++ zs ++ [CB 8 b3])).
  { apply (proj2 (rw_cells_app sg m SPD [CB 80 b0] (cs ++ zs ++ [CB 8 b3]))). split; [exact H0|].
    cbn [cells_size csize Nat.add]. change (Z.of_nat 80) with 80.
    apply (proj2 (rw_cells_app sg m _ cs (zs ++ [CB 8 b3]))). split; [exact H1|]. rewrite S1. change (Z.of_nat 48) with 48.
    apply (proj2 (rw_cells_app sg m _ zs [CB 8 b3])). split.
    - replace (SPD + 80 + 48) with (SPD + 128) by lia. exact H2.
    - rewrite S2. change (Z.of_nat 112) with 112. replace (SPD + 80 + 48 + 112) with (SPD + 240) by lia. exact H3. }
  destruct (rw_cells_forget sg m SPD _ X) as [junk J].
  rewrite !cells_size_app, S1, S2 in J. cbn [cells_size csize Nat.add] in J.
  exists junk. exact J.
Qed.
