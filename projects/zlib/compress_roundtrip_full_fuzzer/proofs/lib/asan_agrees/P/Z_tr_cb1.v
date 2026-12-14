(* reloc-zl14g5 b172c1557fa29134a04f291bb103c8f0 *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_tr_kit asan_agrees.P.Z_tr_rod asan_agrees.P.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel CompressModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition cbR (L : dlay) (LT DT sx : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp (wz 65535) (wz Z_LENGTH_CODE) (wz 4) s0 s1 (wz (dl_As L)) (wz LT) (wz DT) (wz (dl_As L + 5888)) (wz sx)
      (wz 16) (wz (-20)) (wz 257) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.




Lemma unsigned_wz_neg : forall z, - 2^63 <= z < 0 -> bv_unsigned (wz z) = z + 2^64.
Proof.
  intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite <- (Z.mod_add z 1 (2^64)) by lia. apply Z.mod_small. lia.
Qed.

Lemma cb_range_test : forall code, 0 <= code < 29 -> bv_ltu (wz (code + -28)) (wz (-20)) = negb ((8 <=? code) && (code <=? 27)).
Proof.
  intros code H. unfold bv_ltu. rewrite (unsigned_wz_neg (-20)) by lia.
  destruct (Z.eq_dec code 28) as [->|NE].
  - change (28 + -28) with 0. rewrite unsigned_lit by lia. reflexivity.
  - rewrite unsigned_wz_neg by lia.
    destruct (Z.leb_spec 8 code), (Z.leb_spec code 27); cbn [andb negb]; [apply Z.ltb_ge| | apply Z.ltb_lt| apply Z.ltb_lt]; lia.
Qed.


