(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                          (                    , scope r2 = SER-ZS;                     dsl_ser_u32 is BYTECMP EQUAL on the
   asan-ubsan pin): the AU port of the 11-15 Both text above,                  (port_r4 +             + retarget_r5 +
              ; TOOLS 3786b230). retarget_r5: no REVIEW line, no value changed. By hand: the two 11-15 absolute addresses in
   comments replaced by the symbol name. Statements unchanged (module paths only); over          's AU A_serBytesA
   (dc57040f). Symbol plus offset only. *)
(*                             (      ): over                                                                3 border Require(s) re-pointed at the twin's D17b/ texts, 4 line(s) changed; nothing else differs *)
(*        (                ; seat S5 of             , lent to             's Both/ layer),           , EDITION e1:
   the NON-WALK part of the both twin of                    (ASan template md5         ;        's text) under the
   split by name: the template's A_DSL_SER_U32, scellsA and ser_cells_convA_K WORD FOR WORD (their statements name
   no image address; the other serializer texts cite them). NOT MADE: A_U32_LOOP (the head of the inline FNV loop:
   on the both image dsl_ser_u32 puts the four bytes into a fake-frame buffer and CALLS dsl_ser_bytes)
   and cb8_bytes4A (the ASan frame's buffer layout; cited by no other text). The walk is A_serU32AW.v. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem RunConst Frame SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_serbytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_seru32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serBytesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_DSL_SER_U32 : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_ser_u32.                        (** dsl_ser_u32 *)

(** the S cells of a whole stream (ArmStmtA.S_cellsNA's, at an address) *)
Definition scellsA (m : mem) (A : Z) (s : list Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv64 (firstn (Z.to_nat 4194304) s))); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (firstn (Z.to_nat 4194304) s)));
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength s <=? 4194304 then 0 else 1))].

(** H_serbytes.ser_cells_conv at the ASan image: the loop's cells over the accepted prefix of [s] are the cells of
    [s ++ bz], over an abstract cap [K] *)
Lemma ser_cells_convA_K : forall (K : nat) (m' : mem) (A : Z) (s bz : list Z) (n : Z),
  Z.of_nat K = 4194304 -> Z.of_nat (length bz) = n -> 0 < n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serBytesA.ser_cellsA m' A (firstn K s) (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength s <=? 4194304 then 0 else 1) bz n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv64 (firstn K (s ++ bz)))); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (firstn K (s ++ bz))));
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (s ++ bz) <=? 4194304 then 0 else 1))].
Proof.
  intros K m' A s bz n EK LEN N0 CASES.
  assert (LACC : zlength (firstn K s) = Z.min 4194304 (zlength s)) by (unfold zlength; rewrite length_firstn; lia).
  destruct CASES as [(ROOMn & SC)|(j & Hj & CAPj & SC)].
  - rewrite LACC in ROOMn.
    assert (SL : zlength s + n <= 4194304) by lia.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serbytes.acc_all K s bz) by (rewrite length_firstn; unfold zlength in SL; lia).
    replace (zlength s <=? 4194304) with true in SC by (symmetry; apply Z.leb_le; lia).
    replace (zlength (s ++ bz) <=? 4194304) with true by (symmetry; apply Z.leb_le; unfold zlength in *; rewrite length_app; lia).
    replace (zlength (firstn K s ++ bz)) with (zlength (firstn K s) + n) by (unfold zlength; rewrite length_app; lia).
    exact SC.
  - rewrite LACC in CAPj.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serbytes.acc_cap K s bz (Z.to_nat j)) by (rewrite ?length_firstn; unfold zlength in *; lia).
    replace (zlength (s ++ bz) <=? 4194304) with false by (symmetry; apply Z.leb_gt; unfold zlength in *; rewrite length_app; lia).
    replace (zlength (firstn K s ++ firstn (Z.to_nat j) bz)) with (zlength (firstn K s) + j)
      by (unfold zlength; rewrite length_app, (length_firstn (Z.to_nat j)); lia).
    exact SC.
Qed.
