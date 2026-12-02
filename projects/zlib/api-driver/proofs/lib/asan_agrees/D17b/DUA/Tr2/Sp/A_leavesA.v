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
Proof.
  intros n Hn. unfold compressBound_m, wrap64. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^12) with 4096. change (2^14) with 16384. change (2^25) with 33554432.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2^64) with 18446744073709551616.
  rewrite Z.mod_small by lia. lia.
Qed.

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
    intros until x31. intros NR K. unfold A_COMPRESSBOUND in *.
    pose proof (compressBound_smallA n NR) as [E R].
    (* zlib 1.4 (      ): the sum goes to a1, then sltu a0,a1,a0 ; neg a0,a0 ; or a0,a0,a1 answer -1 on a wrapped
       sum; for a 20-bit n the sum does not wrap, so a0 is the sum (the walk of A11_segA.cboundA) *)
    do 10 zstep.
    lazymatch goal with |- evtF _ _ _ (MS ?r _ _ _ _ _ _) =>
      lazymatch r with
      | context [Z_to_bv 64 (Z.lor ?x ?y)] => replace (Z.lor x y) with (compressBound_m n)
      | _ => idtac "S4-PROBE compressBound_segA regs:"; idtac r; fail 1
      end end.
    2:{ rewrite E.
        assert (SBD14 : n <= n + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + 13 < 18446744073709551616).
        { rewrite !Z.shiftr_div_pow2 by lia. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia. }
        change 18446744073709551615 with (Z.ones 64). rewrite ?Z.land_ones by lia.
        rewrite ?(Z.mod_small (n + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + 13))
          by (cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]; lia).
        replace (n + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + 13 <? n) with false
          by (symmetry; apply Z.ltb_ge; lia).
        change (0 + - Z.b2z false) with 0. rewrite ?Z.mod_0_l by (cbn; lia). rewrite ?Z.lor_0_l, ?Z.lor_0_r.
        first [reflexivity | lia]. }
    zstep. apply K.
  Qed.
End LeavesA.

(* the rest of the patched A_tr_IA (arm 0's own walks, zError, the CRC table's fold) is not in this text *)
