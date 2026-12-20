(*                     (                      ;              v3, for A_A00 / A_A01 / A_A09 / A_A11): r2 ASan twin (pin         )
   of the 11-15 D17b/DUA/Sp/A_leavesA, module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_leavesA. Text =           
   relabel/e7 edition (replay count 0) with the rules of                                     r2 has no get_crc_table function, so
   get_crc_table_segA and A_GETCRCTAB are left out; zlibCompileFlags (+0x0 .. +0x4) and compressBound (+0x0 .. +0x28, the zlib 1.4
   wrap test) are the 11-15 leaves, unchanged; addresses by AddrA's names. *)
(*        (                ),            (G2, the ASan ORIGINAL image; the kit;             's        of       ):
   Orig/DUA/Sp/A_leavesA.v r0: THE FOUR LIBRARY LEAVES of the patched DUA/Sp/A_tr_IA.v (        ), its lines 372 to
   439, VERBATIM under the Orig names: [compressBound_smallA], [zlibCompileFlags_segA], [get_crc_table_segA],
   [compressBound_segA], with the four constants A_ZLIBFLAGS, A_GETCRCTAB, A_CRC_TABLE, A_COMPRESSBOUND.
   WHY A TEXT OF ITS OWN: A_tr_IA is arm 0's walk of dsl_step and has no Orig twin; these four walk zlib's own leaf
   functions, which the original has unchanged (image addresses only through AddrA's names). Arm 1's head calls
   compressBound_segA; arm 0 calls all four. No arm text states any of them.
   WHAT IS NOT VERBATIM: this header and the imports below (the Orig names; only what the four need), and ONE
   COMMENT: the patched line 377 ended in the patched image's address of the table; that number is left out. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Length LengthSite.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface ZChecksum ZApiMisc Deflate.
Import -(notations) ZIface ZChecksum ZApiMisc Deflate.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** the leaves: zlibCompileFlags, get_crc_table, compressBound (U_zmisc's, footprint form)            *)
(* ===================================================================== *)
Definition A_ZLIBFLAGS : Z := AddrA.f_zlibCompileFlags.

Definition A_CRC_TABLE : Z := AddrA.d_crc_table.          (** the CRC table *)
Definition A_COMPRESSBOUND : Z := AddrA.f_compressBound.

Lemma compressBound_smallA : forall n, 0 <= n < 2^20 ->
  compressBound_m n = n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13 /\ 0 <= compressBound_m n < 2^21.
Proof. exact Length.small. Qed.

Section LeavesA.
  Context {rc : runConstT}.

  Lemma zlibCompileFlags_segA : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz zlibCompileFlags_m) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                              x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                              x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz A_ZLIBFLAGS) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold A_ZLIBFLAGS, zlibCompileFlags_m in *. zstep. zstep. exact K. Qed.


  Lemma compressBound_segA : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^20 ->
    (forall (y11 y12 y13 : word),
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (compressBound_m n)) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20
                                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                              x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz A_COMPRESSBOUND) fc None m (seg_rom psegs)).
  Proof.
  LengthSite.prove ltac:(unfold A_COMPRESSBOUND; do 10 zstep) ltac:(fun _ => zstep).
Qed.
End LeavesA.

(* the rest of the patched A_tr_IA (arm 0's own walks, zError, the CRC table's fold) is not in this text *)
