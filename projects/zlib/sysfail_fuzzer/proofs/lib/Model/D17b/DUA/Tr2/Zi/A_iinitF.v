(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require A_u16.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zi Require Import A_updwinF A_iendF A_iinitStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Lemma signed_small64 : forall x, 0 <= x < 2 ^ 63 -> bv_signed (Z_to_bv 64 x) = x.
Proof.
  intros x H. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64)%Z with (2^64)%Z. change (2 ^ 64 `div` 2)%Z with (2^63)%Z.
  ZBridge.mlia.
Qed.

Section Walk.
Context {rc : runConstT}.

 
Lemma rw_cells_CB_sub : forall (m : word -> option byte) A n bs o k, 0 <= o -> 0 <= k -> o + k <= Z.of_nat n ->
  rw_cells psegs m A [CB n bs] -> rw_cells psegs m (A + o) [CB (Z.to_nat k) (firstn (Z.to_nat k) (skipn (Z.to_nat o) bs))].
Proof.
  intros m A n bs o k O0 K0 OK H.
  pose proof (rw_cells_split_CB psegs m A [] n bs [] [Z.to_nat o; Z.to_nat k; (n - Z.to_nat o - Z.to_nat k)%nat] H
                ltac:(cbn [sum_nat]; lia)) as H2.
  cbn [app mk_CB_cells] in H2.
  apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegs m A
                  [CB (Z.to_nat o) (firstn (Z.to_nat o) bs)] _)) in H2.
  destruct H2 as [_ H3]. cbn [cells_size csize Nat.add] in H3. rewrite Nat.add_0_r, Z2Nat.id in H3 by lia.
  apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegs m (A + o)
                  [CB (Z.to_nat k) (firstn (Z.to_nat k) (skipn (Z.to_nat o) bs))] _)) in H3.
  destruct H3 as [H4 _]. exact H4.
Qed.

 
Lemma aiiA_jump_ok : aiiA_jump.
Proof.
  unfold aiiA_jump.
  intros RNG F fc Q m x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
    x27 x28 x29 x30 x31 RIMG MI K.
  unfold A_II in *.
  zstep. zstep. zstep. zstep.
  exact K.
Qed.
End Walk.
