(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import compressBound_seg_r2.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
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
  unfold compressBound_seg_r2_stmt. intros until x31. intros NR K. unfold P_COMPRESSBOUND in *.
  pose proof (compressBound_small n NR) as [E R].
   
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
