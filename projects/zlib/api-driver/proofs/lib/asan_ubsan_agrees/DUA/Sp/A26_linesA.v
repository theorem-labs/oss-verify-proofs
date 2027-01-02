(*         (ASan arm 26 [checksum], r0           ;          ): the three note lines of arm 26's model
   (A26_modelA.s26A_line1/2/3) are 1 .. 239 bytes long and bytes, as the note site asks (U's DU/Sp/A26 line_len /
   line_bytes, the renderers' lengths as A_infoA's). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc.
Import -(notations) ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ByteFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require A26_modelA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma udigits_aux_length26 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length26 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length26 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length26 : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length26 (- v)). pose proof (udecZ_length26 v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hexdigits_aux_length26 : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof.
  induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|]. destruct (v =? 0); [lia|].
  etransitivity; [apply IH|]. cbn. lia.
Qed.
Lemma hex8_length26 : forall v, (1 <= length (DslZlib.hex8 v) <= 20)%nat.
Proof.
  intros v. unfold DslZlib.hex8, DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_length26 20 v []) as L. cbn [length Nat.add] in L. lia.
Qed.
Lemma bytes_ok_hexdigits_aux26 : forall f v acc, bytes_ok acc -> bytes_ok (DslZlib.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|]. destruct (v =? 0); [exact H|].
  apply IH. constructor; [apply hexdigit_range; apply land15_range| exact H].
Qed.
Lemma bytes_ok_hex8_26 : forall v, bytes_ok (DslZlib.hex8 v).
Proof.
  intros v. unfold DslZlib.hex8, DslZlib.hexw. cbv zeta. apply bytes_ok_app; [| apply bytes_ok_hexdigits_aux26; apply bytes_ok_nil].
  rewrite repeatN_repeat. apply ByteFacts.bytes_ok_repeat. lia.
Qed.

Ltac line_bytes26 := unfold nl; repeat first [apply bytes_ok_hex8_26| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_s
                                               | apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Ltac line_len26 :=
  unfold zlength, nl; cbv delta [DslBytes.byte];
  repeat match goal with
  | |- context [udecZ ?v] =>
      let X := fresh "L" in pose proof (udecZ_length26 v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (udecZ v); intros
  | |- context [sdecZ ?v] =>
      let X := fresh "L" in pose proof (sdecZ_length26 v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (sdecZ v); intros
  | |- context [DslZlib.hex8 ?v] =>
      let X := fresh "L" in pose proof (hex8_length26 v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (DslZlib.hex8 v); intros
  end;
  repeat rewrite length_app; cbn [DslBytes.s Datatypes.length Nat.add]; lia.

Lemma line26_1_ok : forall inb cut, 1 <= zlength (A26_modelA.s26A_line1 inb cut) <= 239
  /\ Forall (fun ch => 0 <= ch < 256) (A26_modelA.s26A_line1 inb cut).
Proof. intros. unfold A26_modelA.s26A_line1. split; [line_len26| line_bytes26]. Qed.
Lemma line26_2_ok : forall inb cut, 1 <= zlength (A26_modelA.s26A_line2 inb cut) <= 239
  /\ Forall (fun ch => 0 <= ch < 256) (A26_modelA.s26A_line2 inb cut).
Proof. intros. unfold A26_modelA.s26A_line2. split; [line_len26| line_bytes26]. Qed.
Lemma line26_3_ok : forall inb cut, 1 <= zlength (A26_modelA.s26A_line3 inb cut) <= 239
  /\ Forall (fun ch => 0 <= ch < 256) (A26_modelA.s26A_line3 inb cut).
Proof. intros. unfold A26_modelA.s26A_line3. split; [line_len26| line_bytes26]. Qed.
