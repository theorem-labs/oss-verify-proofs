(*                      (                   ;                   /        /       ;     , ICOPY's import chain): r2
   edition D17b/DUA/Tr2/Zi/A_iinitF of the 11-15         D17b/DUA/Zi/A_iinitF.v (        , replay-free), by the counted
   rule file                                                  import paths to the r2 Tr2 vocabulary, nothing else (the
   code is the 11-15 code up to relocation). NO STATEMENT CHANGED. The 11-15 header follows. *)
(* pc-inflate (ASan (B),                      item 2): the walk of DUA/Zi/A_iinitStmt's statement, inflateInit_ on
   the dsl ASan image in the footprint form.
   zlib 1.4 (                 ): inflateInit_ is four instructions (A_iinitStmt.aiiA_jump); the 1.3.1 walks of the
   inlined body (aiiA_za0_ok, aiiA_enter_ok, aiiA_zaS_ok) went with their statements. The two helper lemmas the reset
   and init walks share stay here under their names: signed_small64, rw_cells_CB_sub. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.   (* sxb_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinF A_iendF A_iinitStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** a small nonnegative literal's signed value (the shadow slow path's signed compare) *)
Lemma signed_small64 : forall x, 0 <= x < 2 ^ 63 -> bv_signed (Z_to_bv 64 x) = x.
Proof.
  intros x H. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64)%Z with (2^64)%Z. change (2 ^ 64 `div` 2)%Z with (2^63)%Z.
  ZBridge.mlia.
Qed.

Section Walk.
Context {rc : runConstT}.

(** the k bytes at offset o of a byte cell, as a cell of their own *)
Lemma rw_cells_CB_sub : forall (m : word -> option byte) A n bs o k, 0 <= o -> 0 <= k -> o + k <= Z.of_nat n ->
  rw_cells psegs m A [CB n bs] -> rw_cells psegs m (A + o) [CB (Z.to_nat k) (firstn (Z.to_nat k) (skipn (Z.to_nat o) bs))].
Proof.
  intros m A n bs o k O0 K0 OK H.
  pose proof (rw_cells_split_CB psegs m A [] n bs [] [Z.to_nat o; Z.to_nat k; (n - Z.to_nat o - Z.to_nat k)%nat] H
                ltac:(cbn [sum_nat]; lia)) as H2.
  cbn [app mk_CB_cells] in H2.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m A
                  [CB (Z.to_nat o) (firstn (Z.to_nat o) bs)] _)) in H2.
  destruct H2 as [_ H3]. cbn [cells_size csize Nat.add] in H3. rewrite Nat.add_0_r, Z2Nat.id in H3 by lia.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (A + o)
                  [CB (Z.to_nat k) (firstn (Z.to_nat k) (skipn (Z.to_nat o) bs))] _)) in H3.
  destruct H3 as [H4 _]. exact H4.
Qed.

(** zlib 1.4: mv a3,a2 ; mv a2,a1 ; li a1,15 ; j inflateInit2_ *)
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
