(*                      (          's word       ;           ): D17b/DUA/Tr2/Sp/A24_linesA.v = the six IMAGE-FREE note-line facts
   the ASan arm-24 top (row A_A24, port of         D17b/DUA/Sp/A24A.v) reads from the 11-15 D17b/DU/Sp/A24_aux.v (l.39-87):
   ib_init_line / ib_wb_line / ib_outn_line with _len / _bytes, under their 11-15 names (    restatement, text verbatim).
   The same six are in the plain D17b/DP/Tr2/Pf/P_A24_aux.v (         ,         , l.66-114; 11-15 P_ibackO_aux l.51-99) and the
   DU D17b/DU/Tr2/Pf/U_A24_lib.v (         ,         ); neither can be imported by an ASan text (their image and frame).
   No image and no frame here; only the A_A24 top imports it. Nothing else of A24_aux (its hook / minvc pieces are UBSan-frame).
   The proofs need the renderer lengths udigits_aux_length .. hex16_length (11-15 P_fr_note.v l.82-99, U_fr_note): restated
   below as LOCAL lemmas (not exported on Import, so they never shadow a twin in an importer). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.   (* first: List's [length] below must win over String's *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* ===================================================================== *)
(** ** renderer lengths (11-15 P_fr_note.v l.82-99,    ; LOCAL)            *)
(* ===================================================================== *)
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

(* ===================================================================== *)
(** ** the three lines (11-15 D17b/DU/Sp/A24_aux.v l.39-87, verbatim)    *)
(* ===================================================================== *)
Definition ib_init_line (wb rc : Z) : list Z := s"inf_back init wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc ++ nl.
Definition ib_wb_line (wb inn pre rc rce : Z) : list Z :=
  s"inf_back wb=" ++ sdecZ wb ++ s" in=" ++ udecZ inn ++ s" pre=" ++ sdecZ pre ++ s" rc=" ++ sdecZ rc ++ s" end=" ++ sdecZ rce ++ nl.
Definition ib_outn_line (outn calls stopped h : Z) : list Z :=
  s"  outn=" ++ udecZ outn ++ s" calls=" ++ udecZ calls ++ s" stopped=" ++ sdecZ stopped ++ s" h=" ++ hex16 h ++ nl.

Lemma ib_init_line_len : forall wb rc, 1 <= zlength (ib_init_line wb rc) <= 239.
Proof.
  intros wb rc. unfold ib_init_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length wb) as L1. pose proof (sdecZ_length rc) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma ib_init_line_bytes : forall wb rc, Forall (fun ch => 0 <= ch < 256) (ib_init_line wb rc).
Proof.
  intros wb rc. unfold ib_init_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma ib_wb_line_len : forall wb inn pre rc rce, 1 <= zlength (ib_wb_line wb inn pre rc rce) <= 239.
Proof.
  intros wb inn pre rc rce. unfold ib_wb_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length wb) as L1. pose proof (udecZ_length inn) as L2. pose proof (sdecZ_length pre) as L3.
  pose proof (sdecZ_length rc) as L4. pose proof (sdecZ_length rce) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ wb). generalize dependent (udecZ inn). generalize dependent (sdecZ pre).
  generalize dependent (sdecZ rc). generalize dependent (sdecZ rce). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma ib_wb_line_bytes : forall wb inn pre rc rce, Forall (fun ch => 0 <= ch < 256) (ib_wb_line wb inn pre rc rce).
Proof.
  intros. unfold ib_wb_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma ib_outn_line_len : forall outn calls stopped h, 1 <= zlength (ib_outn_line outn calls stopped h) <= 239.
Proof.
  intros outn calls stopped h. unfold ib_outn_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_length outn) as L1. pose proof (udecZ_length calls) as L2. pose proof (sdecZ_length stopped) as L3.
  pose proof (hex16_length h) as L4. cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ outn). generalize dependent (udecZ calls). generalize dependent (sdecZ stopped).
  generalize dependent (hex16 h). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma ib_outn_line_bytes : forall outn calls stopped h, Forall (fun ch => 0 <= ch < 256) (ib_outn_line outn calls stopped h).
Proof.
  intros. unfold ib_outn_line, nl.
  repeat first [apply bytes_ok_hex16| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.
