(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzReadWalkU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma rtcu_lxor63w : forall a, -2^63 <= a < 2^63 ->
  Z.lxor (a mod 18446744073709551616) 9223372036854775808 = a + 9223372036854775808.
Proof.
  intros a A. destruct (Z_le_gt_dec 0 a) as [G|G].
  - rewrite Z.mod_small by lia. exact (gr_lxor63 a ltac:(lia)).
  - assert (E : a mod 18446744073709551616 = (a + 9223372036854775808) + 9223372036854775808)
      by (Z.div_mod_to_equations; lia).
    rewrite E. set (x := a + 9223372036854775808).
    assert (Hx : 0 <= x < 2^63) by (unfold x; lia).
    rewrite <- (gr_lxor63 x Hx). rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
Qed.



Lemma gr_dcN : forall (Q : machine_state -> Prop) (p n buf pos len got : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < p -> p + 248 <= 2^64 -> 0 <= n < 2^31 -> 0 < buf -> buf + n < 2^64 -> -2^63 <= pos -> pos + n < 2^63 ->
  n <= len < 2^64 -> 0 <= got -> got + n < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (p + 16) [C8 (wz pos)] ->
  (forall (m' : word -> option byte) (y11 y12 y13 y14 y15 : word),
     munch [(p + 16, p + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (p + 16) [C8 (wz (pos + n))] ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (got + n)) x10 y11 y12 y13 y14 y15 x16 x17 (wz (len - n))
                           (wz (buf + n)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (wz GR_120) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz got) x10 (wz n) x12 x13 x14 x15 x16 x17 (wz len) (wz buf) x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (wz GR_dc) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB NR B0 BB S0 SB LR G0 GB MI CS K. unfold GR_dc, GR_120 in *.
  pose proof (munch_refl [(p + 16, p + 24)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep.
  try rewrite (Z.mod_small n 18446744073709551616) by lia.
  try rewrite (Z.mod_small n 4294967296) by lia.
  zstep. try rewrite (Z.mod_small (buf + n)) by lia.
  zstep. first [br_f G; try clear G | if_false].
  zstep. zstep. zstep.
  replace (0 <? buf) with true by (symmetry; apply Z.ltb_lt; lia).
  rewrite (gr_ptr_ok buf n B0 ltac:(lia) BB). cbn [Z.b2z Z.lxor].
  zstep. first [br_f G; try clear G | if_false].
  zstep.
  zstep.
  zstep. rewrite (rtcu_lxor63w (pos + n) ltac:(lia)), (rtcu_lxor63w pos ltac:(lia)).
  replace (pos + n + 9223372036854775808 <? pos + 9223372036854775808) with false
    by (symmetry; apply Z.ltb_ge; lia).
  zstep. rewrite (gr_lxor63 n ltac:(lia)).
  replace (n + 9223372036854775808 <? 0 + 9223372036854775808) with false by (symmetry; apply Z.ltb_ge; lia).
  cbn [Z.b2z].
  zstep. first [br_f G; try clear G | if_false].
  zstep. try rewrite (Z.mod_small (len - n)) by lia.
  zstep. try rewrite (Z.mod_small (got + n)) by lia.
  zstep. zstep.
  eapply K; eassumption.
Qed.
