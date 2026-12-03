(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_zfmts Printf_zconvs Printf_lines Printf_pieces Printf_sn Printf_fmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
Import ListNotations. Local Open Scope Z_scope.
Definition line (a b r:Z):=s"inf_new wb=" ++ sdecZ a ++ s" plain=" ++ sdecZ b ++ s" rc=" ++ sdecZ r ++ nl.
Lemma line_len : forall a b r, 1 <= zlength (line a b r) <= 239.
Proof.
  intros a b r. unfold line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (SA_A15_lib.sdecZ_lengthSA a) as L1. pose proof (SA_A15_lib.sdecZ_lengthSA b) as L2. pose proof (SA_A15_lib.sdecZ_lengthSA r) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ a). generalize dependent (sdecZ b). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma line_bytes : forall a b r, Forall (fun ch => 0 <= ch < 256) (line a b r).
Proof.
  intros a b r. unfold line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma renders_line a b c : -2^31<=a<2^31 -> -2^31<=b<2^31 -> -2^31<=c<2^31 ->
 renders ZF_inf_new_wb [PA_i a;PA_i b;PA_i c] (line a b c).
Proof. intros. unfold line. pp_zline. Qed.
Lemma window_bits b mode : 0<=b -> let w:=SA_A15_lib.nwbSA b mode in (w<0 -> -15<=w) /\
 ((if w<?0 then -w else if w<?48 then Z.land w 15 else w)=0 \/
  8<=(if w<?0 then -w else if w<?48 then Z.land w 15 else w)<=15).
Proof.
 intros nonnegative;cbv zeta;unfold SA_A15_lib.nwbSA. pose proof (Z.mod_pos_bound b 8 ltac:(lia)).
 remember (b mod 8) as base;clear Heqbase. pose proof (Z.mod_pos_bound mode 5 ltac:(lia)). remember (mode mod 5) as md;clear Heqmd.
 assert (modes: md=0 \/ md=1 \/ md=2 \/ md=3 \/ md=4) by lia.
 assert (cases:base=0 \/ base=1 \/ base=2 \/ base=3 \/ base=4 \/ base=5 \/ base=6 \/ base=7) by lia.
 repeat match goal with h : _ \/ _ |- _ => destruct h end;subst base md;vm_compute;intuition congruence.
Qed.
