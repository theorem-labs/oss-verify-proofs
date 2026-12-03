(*                             for        (        R3.4,    ,    ; claim                                           ): PROOF of
   the UBSan (DU) SITE compressBound_seg_r2 (statement by          ,                                         md5         ).
   Port of 11-15                              (compressBound_small, compressBound_seg) and of the plain r2 twin
                                              (           ), the same steps. r2 UBSan pin (objdump, function-relative):
   compressBound+0x0..+0x28 = [srl a1,a0,12] [srl a2,a0,14] [srl a3,a0,25] [add a1,a0,a1] [add a2,a2,a3] [add a1,a1,a2]
   [add a1,a1,13] [sltu a0,a1,a0] [neg a0,a0] [or a0,a0,a1] [ret], as 11-15 and as plain r2. compressBound_small is the
   11-15 pure lemma, kept local (RULING    ). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.compressBound_seg_r2_proof
   (RULING    ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import compressBound_seg_r2.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** 11-15                          (plain twin P_zmisc.v:122) *)
Lemma compressBound_small : forall n, 0 <= n < 2^20 ->
  Deflate.compressBound_m n = n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13 /\ 0 <= Deflate.compressBound_m n < 2^21.
Proof.
  intros n Hn. unfold Deflate.compressBound_m, ZIface.wrap64. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^12) with 4096. change (2^14) with 16384. change (2^25) with 33554432.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2^64) with 18446744073709551616.
  rewrite Z.mod_small by lia. lia.
Qed.

Theorem compressBound_seg_r2 : compressBound_seg_r2_stmt.
Proof.
  unfold compressBound_seg_r2_stmt. intros until x31. intros NR K. unfold U_COMPRESSBOUND in *.
  pose proof (compressBound_small n NR) as [E R].
  (* the sum goes to a1, then sltu / neg / or answer -1 on a wrapped sum; under n < 2^20 the sum does not wrap *)
  do 10 zstep.
  lazymatch goal with |- evt _ _ (MS ?r _ _ _ _ _ _) =>
    lazymatch r with
    | context [Z_to_bv 64 (Z.lor ?x ?y)] => replace (Z.lor x y) with (Deflate.compressBound_m n)
    | _ => idtac "PROBE compressBound regs:"; idtac r; fail 1
    end end.
  2:{ rewrite E.
      assert (SB : n <= n + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + 13 < 18446744073709551616).
      { rewrite !Z.shiftr_div_pow2 by lia. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia. }
      change 18446744073709551615 with (Z.ones 64). rewrite ?Z.land_ones by lia.
      rewrite ?(Z.mod_small (n + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + 13)) by (cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]; lia).
      replace (n + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + 13 <? n) with false by (symmetry; apply Z.ltb_ge; lia).
      change (0 + - Z.b2z false) with 0. rewrite ?Z.mod_0_l by (cbn; lia). rewrite ?Z.lor_0_l, ?Z.lor_0_r.
      rewrite ?Z.shiftr_div_pow2 by lia. lia. }
  zstep. apply K.
Qed.

Print Assumptions compressBound_seg_r2.
