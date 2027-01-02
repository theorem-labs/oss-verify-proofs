(*           (               )            (row A_A04,             ): D17b/DUA/Tr2/Pf/A_A04_line.v = arm 4's note line on r2,
   IMAGE FREE (no address). The 11-15 home of these four names is         D17b/DU/Sp/A4.v l.107-130 (0 replay lines), a
   text with no r2 home;            (      ): restate them in the row text. They are restated here under their 11-15 names
   and statements, in the small import cone of the placed               (              9492cbeb, zline_def_params):
     params_line          (11-15 A4.v l.107; [nl] written DslZlib.nl, which the 11-15 text had imported)
     params_line_renders  (l.111, by A4_line.zline_def_params as there)
     params_line_len      (l.116)
     params_line_bytes    (l.126)
   The r2 model's note (DslSpec/ZArmsGen op_def_params_r2 l.944) is this line: the r2 dsl.c format is the 11-15 one
   ("def_params lvl=%d st=%d rc=%d pend=%u bits=%d\n" = AddrA.d___str__44, 11-15 .str.45,           RENAME row).
   udecZ_length / sdecZ_length / udigits_aux_length are the usual restatements (as D17b/DP/Tr2/Pf/P_A13_line), LOCAL
   here (                   A9_dlemA has copies under the same names; a text importing both must not see two). *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_convs Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A4_line.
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

(** the note's line, the cursor cells, small list facts (11-15 A4.v l.107-130) *)
Definition params_line (lvl st rc pend bits : Z) : list Z :=
  s"def_params lvl=" ++ sdecZ lvl ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ rc ++ s" pend=" ++ udecZ pend
  ++ s" bits=" ++ sdecZ bits ++ DslZlib.nl.

Lemma params_line_renders : forall lvl st rc pend bits,
  -2^31 <= lvl < 2^31 -> -2^31 <= st < 2^31 -> -2^31 <= rc < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
  renders ZF_def_params_lvl [PA_i lvl; PA_i st; PA_i rc; PA_u pend; PA_i bits] (params_line lvl st rc pend bits).
Proof. intros. unfold params_line, DslZlib.nl. apply A4_line.zline_def_params; assumption. Qed.

Lemma params_line_len : forall lvl st rc pend bits, 1 <= zlength (params_line lvl st rc pend bits) <= 239.
Proof.
  intros. unfold params_line, zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length lvl) as L1. pose proof (sdecZ_length st) as L2. pose proof (sdecZ_length rc) as L3.
  pose proof (udecZ_length pend) as L4. pose proof (sdecZ_length bits) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ lvl). generalize dependent (sdecZ st). generalize dependent (sdecZ rc).
  generalize dependent (udecZ pend). generalize dependent (sdecZ bits). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma params_line_bytes : forall lvl st rc pend bits, Forall (fun ch => 0 <= ch < 256) (params_line lvl st rc pend bits).
Proof.
  intros. unfold params_line, DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
