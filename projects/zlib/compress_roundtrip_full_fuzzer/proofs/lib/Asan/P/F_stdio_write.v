(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 110b44951640c4e925572c14c20e0f9c *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.SysStep ubsan_halts.Lib.MonadX ubsan_halts.Lib.Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue Asan.P.Stdio_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

Lemma length_to_bytes : forall l, length (to_bytes l) = length l.
Proof. intros l. unfold to_bytes. apply length_map. Qed.

Lemma to_bytes_zdrop : forall k l, to_bytes (zdrop k l) = skipn (Z.to_nat k) (to_bytes l).
Proof. intros k l. unfold to_bytes, zdrop. rewrite skipn_map. reflexivity. Qed.

Lemma zlength_app' : forall {A} (a b : list A), zlength (a ++ b) = zlength a + zlength b.
Proof. intros A a b. unfold zlength. rewrite app_length. lia. Qed.

Lemma iov_total_1 : forall a, iov_total [a] = zlength a.
Proof. intros a. unfold iov_total. cbn [concat]. rewrite app_nil_r. reflexivity. Qed.

Lemma iov_total_2 : forall a b, iov_total [a; b] = zlength a + zlength b.
Proof. intros a b. unfold iov_total. cbn [concat]. rewrite app_nil_r. apply zlength_app'. Qed.

Lemma iov_start_cons : forall (b s : list Z), b <> [] -> iov_start b s = [b; s].
Proof. intros b s H. destruct b; [congruence| reflexivity]. Qed.

Lemma zlength_nonneg : forall {A} (l : list A), 0 <= zlength l.
Proof. intros A l. unfold zlength. lia. Qed.


Lemma sx32_small : forall z, 0 <= z < 2^31 -> sx32 (Z_to_bv 64 z) = Z_to_bv 64 z.
Proof.
  intros z Hz. unfold sx32. f_equal. rewrite unsigned_lit by lia. apply swrap32_small. lia.
Qed.

Lemma bv_eqb_refl : forall {n} (x : bv n), bv_eqb x x = true.
Proof. intros n x. unfold bv_eqb. apply Z.eqb_refl. Qed.

Ltac if_refl :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if bv_eqb ?x ?x then _ else _) _ _ _ _) => rewrite (bv_eqb_refl x); cbv iota
  | |- evt _ _ (MS _ _ (if negb (bv_eqb ?x ?x) then _ else _) _ _ _ _) => rewrite (bv_eqb_refl x); cbv beta iota delta [negb]
  end.

Section StdioWriteProof.
  Context {St : Type}.

  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
            (m0 : mem) (st : St)
            (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
            (buf s : list Z) (S lo : Z) (canary : word).
  Notation usp := (bv_unsigned sp).
  Notation l := (zlength s).

  Notation W := [(usp - 112, usp); (Fp + 32, Fp + 64)].
  Notation WF := [(usp - 112, usp)].

  Hypothesis FD : fd = 1 \/ fd = 2.
  Hypothesis LO : lo <= usp - 112.
  Hypothesis GLO : 0x40000 <= lo.
  Hypothesis Fp0 : 0 <= Fp.
  Hypothesis FPLO : Fp + 232 <= lo.
  Hypothesis FSEP1 : Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp.
  Hypothesis FSEP2 : Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp.
  Hypothesis B0 : 0 <= B.
  Hypothesis BS0 : 0 <= bufsize.
  Hypothesis BUFLE : zlength buf <= bufsize.
  Hypothesis BShi : B + bufsize < 2^64.
  Hypothesis LENS : zlength buf + zlength s <= 2^26.
  Hypothesis S0 : 0 <= S < 2^64.
  Hypothesis Shi : S + zlength s <= 2^64.
  Hypothesis SEPS : s = [] \/ ((S + zlength s <= lo \/ usp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S)).
  Hypothesis SEPB : B + zlength buf <= lo \/ usp <= B.

  Hypothesis SNIL : S = 0 \/ 0 < zlength s.
  Hypothesis SPHI : usp < 2^64.








  Definition frame (j : list byte) (b0 l0 b1 l1 : word) : list cell :=
    [CB 8 j; C8 b0; C8 l0; C8 b1; C8 l1; C8 canary; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].






  Lemma iov_advance_1 : forall a k, k <= zlength a -> iov_advance [a] k = [zdrop k a].
  Proof.
    intros a k Hk. cbn [iov_advance]. destruct (Z.ltb_spec0 (zlength a) k); [lia| reflexivity].
  Qed.
  Lemma iov_advance_2l : forall a b k, k <= zlength a -> iov_advance [a; b] k = [zdrop k a; b].
  Proof.
    intros a b k Hk. cbn [iov_advance]. destruct (Z.ltb_spec0 (zlength a) k); [lia| reflexivity].
  Qed.
  Lemma iov_advance_2r : forall a b k, zlength a < k -> iov_advance [a; b] k = [zdrop (k - zlength a) b].
  Proof.
    intros a b k Hk. cbn [iov_advance]. destruct (Z.ltb_spec0 (zlength a) k); [reflexivity| lia].
  Qed.





End StdioWriteProof.

