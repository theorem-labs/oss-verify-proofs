(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_iinitF.v (unit-d (               ),           ;             's cut
                                     ). The both twin of                    the two helper lemmas only, word for word,
   with the Requires moved to the both layer. The ASan text's third lemma, aiiA_jump_ok, has NO twin: its statement
   A_iinitStmt.aiiA_jump has none either (      's             row 3: the both inflateInit_ is its own body of 175
   instructions, stated in Both/DUA/Zi/B_i1Stmt.v). Citers of the two helpers: b5's Both/DUA/Zi/A_rkKitA, b6's
   A_ser*A texts. The comment below is the ASan template's. *)
(* pc-inflate (ASan (B),                      item 2): the walk of DUA/Zi/A_iinitStmt's statement, inflateInit_ on
   the dsl ASan image in the footprint form.
   zlib 1.4 (                 ): inflateInit_ is four instructions (A_iinitStmt.aiiA_jump); the 1.3.1 walks of the
   inlined body (aiiA_za0_ok, aiiA_enter_ok, aiiA_zaS_ok) went with their statements. The two helper lemmas the reset
   and init walks share stay here under their names: signed_small64, rw_cells_CB_sub. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.   (* sxb_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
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
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A
                  [CB (Z.to_nat o) (firstn (Z.to_nat o) bs)] _)) in H2.
  destruct H2 as [_ H3]. cbn [cells_size csize Nat.add] in H3. rewrite Nat.add_0_r, Z2Nat.id in H3 by lia.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A + o)
                  [CB (Z.to_nat k) (firstn (Z.to_nat k) (skipn (Z.to_nat o) bs))] _)) in H3.
  destruct H3 as [H4 _]. exact H4.
Qed.

(* aiiA_jump_ok: no both twin (see the header) *)
End Walk.
