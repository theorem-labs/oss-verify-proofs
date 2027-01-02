(*                      (claim                  ;                           , the     's A18_uhdrA conditions,     local
   helper): the SIX names my row A_A09's A9_topJA / A9_topKA use from two 11-15 DU texts that       does not place (their
   closure is 36 unplaced         UBSan texts), each PROVED HERE as a copy of the         declaration, byte-equal:
   - from         D17b/DU/Sp/A11_lem.v (                                ): pend_cells, sx32_u32_low;
   - from         D17b/DU/Sp/A9_dprime.v (                                ): dprime_line, dprime_line_renders,
     dprime_line_len, dprime_line_bytes.
   Their image-free helpers, Local copies of         D17b/DU/Sp/U_fr_note.v's: udigits_aux_length, udecZ_length,
   sdecZ_length. DIFF against the sources: none in the copied declarations; the imports are the sources' own lines
   minus every         and DU text, plus the placed                 (zline_def_prime) and                  (the bytes_ok lemmas).
   Every import is a placed r2 text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import A9_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the decimal renderers' lengths (Local copies of         D17b/DU/Sp/U_fr_note.v's) *)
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

(** from         D17b/DU/Sp/A9_dprime.v: the note's line *)
Definition dprime_line (bits value rc pend pbits : Z) : list Z :=
  s"def_prime bits=" ++ sdecZ bits ++ s" val=" ++ sdecZ value ++ s" rc=" ++ sdecZ rc ++ s" pend=" ++ udecZ pend
  ++ s" pbits=" ++ sdecZ pbits ++ nl.

Lemma dprime_line_renders : forall bits value rc pend pbits,
  -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> -2^31 <= rc < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= pbits < 2^31 ->
  renders ZF_def_prime_bits [PA_i bits; PA_i value; PA_i rc; PA_u pend; PA_i pbits] (dprime_line bits value rc pend pbits).
Proof. intros. unfold dprime_line, nl. apply zline_def_prime; assumption. Qed.

Lemma dprime_line_len : forall bits value rc pend pbits, 1 <= zlength (dprime_line bits value rc pend pbits) <= 239.
Proof.
  intros. unfold dprime_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length bits) as L1. pose proof (sdecZ_length value) as L2. pose proof (sdecZ_length rc) as L3.
  pose proof (udecZ_length pend) as L4. pose proof (sdecZ_length pbits) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ bits). generalize dependent (sdecZ value). generalize dependent (sdecZ rc).
  generalize dependent (udecZ pend). generalize dependent (sdecZ pbits). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma dprime_line_bytes : forall bits value rc pend pbits, Forall (fun ch => 0 <= ch < 256) (dprime_line bits value rc pend pbits).
Proof.
  intros. unfold dprime_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** from         D17b/DU/Sp/A11_lem.v: %u reads the low 32 bits of the sign-extended u32 *)
Lemma sx32_u32_low : forall p, 0 <= p < 2^32 -> bv_unsigned (sx32 (Z_to_bv 64 p)) mod 2^32 = p.
Proof.
  intros p Hp. unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. Z.div_mod_to_equations. nia.
Qed.

(** from         D17b/DU/Sp/A11_lem.v: deflatePending's two outputs are written as the model's on every non-error path *)
Lemma pend_cells : forall ds rcv p b, DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 p) = Z_to_bv 64 p
  /\ (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 b) = Z_to_bv 64 b.
Proof.
  intros ds rcv p b E. unfold DeflateApi2.deflatePending14_m in E.
  destruct (Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- <- <-; split; reflexivity.
Qed.
