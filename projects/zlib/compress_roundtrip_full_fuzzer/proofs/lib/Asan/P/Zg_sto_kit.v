(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 21a131f0f152662fb11f5f0b0b0f827d *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  Core.P.Z_dview Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_defl_iface Core.P.Z_slow_kit
  Core.P.Zg_defl_iface ubsan_halts.P.Zg_sto_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_HEAD : Z := 0x1a8e8.
Definition Z_STO_LATCH : Z := 0x1a8e4.
Definition Z_STO_BREAK : Z := 0x1ab60.
Definition Z_STO_BREAK2 : Z := 0x1ab84.
Definition Z_STO_LASTT : Z := 0x1aca4.
Definition Z_STO_FILL : Z := 0x1acdc.
Definition Z_STO_FIN2 : Z := 0x1ae10.
Definition Z_STO_EPI : Z := 0x1af88.

(* 1.4: sp+0 is never written (j0: the carve's 8 junk bytes); ai0 at 8, lz at 16, flush at 24, (flush<>0) at 32,
   min_block at 40, (flush==4) at 48. *)
Definition sto_frame (j0 : list byte) (flush ai0 lz : Z) (r : sregs) : list cell :=
  [CB 8 j0; C8 (wz ai0); C8 (wz lz); C8 (wz flush); C8 (wz (if flush =? 0 then 0 else 1)); C8 (wz 32768);
   C8 (wz (if flush =? 4 then 1 else 0));
   C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Lemma sto_c32 : forall flush, 0 <= flush <= 5 ->
  Z.b2z (0 <? flush mod 18446744073709551616) = (if flush =? 0 then 0 else 1).
Proof.
  intros flush H.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; reflexivity.
Qed.

Lemma sto_c48 : forall flush, 0 <= flush <= 5 ->
  Z.b2z ((flush + -4) mod 18446744073709551616 <? 1) = (if flush =? 4 then 1 else 0).
Proof.
  intros flush H.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; reflexivity.
Qed.


Ltac sr :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some ?x31) TEmpty) (Some ?x15) TEmpty) (Some ?x7) (TNode TEmpty (Some ?x23) TEmpty))
         (Some ?x3) (TNode (TNode TEmpty (Some ?x19) TEmpty) (Some ?x11) (TNode TEmpty (Some ?x27) TEmpty)))
       (Some ?x1) (TNode (TNode (TNode TEmpty (Some ?x17) TEmpty) (Some ?x9) (TNode TEmpty (Some ?x25) TEmpty)) (Some ?x5)
                         (TNode (TNode TEmpty (Some ?x21) TEmpty) (Some ?x13) (TNode TEmpty (Some ?x29) TEmpty))))
     None
     (TNode (TNode (TNode (TNode TEmpty (Some ?x16) TEmpty) (Some ?x8) (TNode TEmpty (Some ?x24) TEmpty)) (Some ?x4)
                   (TNode (TNode TEmpty (Some ?x20) TEmpty) (Some ?x12) (TNode TEmpty (Some ?x28) TEmpty)))
       (Some ?x2) (TNode (TNode (TNode TEmpty (Some ?x18) TEmpty) (Some ?x10) (TNode TEmpty (Some ?x26) TEmpty)) (Some ?x6)
                         (TNode (TNode TEmpty (Some ?x22) TEmpty) (Some ?x14) (TNode TEmpty (Some ?x30) TEmpty))))) _ ?pc _ _ _ _) =>
      idtac "== pc" pc; idtac "s1" x9; idtac "a0" x10; idtac "a1" x11; idtac "a2" x12; idtac "a3" x13; idtac "a4" x14;
      idtac "a5" x15; idtac "a6" x16; idtac "s2" x18; idtac "s3" x19; idtac "s4" x20; idtac "s5" x21; idtac "s6" x22; idtac "s7" x23;
      idtac "s10" x26; idtac "s11" x27
  | |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "== pc (non-mkR regs)" pc
  end.

Definition sto_W := slow_W.

(* 1.4 register roles: s0 = As, s7 = s10 = As + 5928, s8 = 65535, s9 = 65534. s7 is clobbered (strm) between the
   flush_bits call and the copy; stoR7 leaves it free. *)
Definition stoR7 (L : dlay) (r : sregs) (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x27 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -160)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 x23 (wz 65535) (wz 65534) (wz (dl_As L + 5928)) x27 x28 x29 x30 x31.

Definition stoR (L : dlay) (r : sregs) (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x27 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  stoR7 L r x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz (dl_As L + 5928)) x27 x28 x29 x30 x31.





(* at Z_STO_LASTT: a0 = a1 = strstart, a3 = flush *)

Section KIT.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).


Definition Z_STO_EPIBU : Z := 0x1af78.

(* 1.4: li a1,8; sw a1,16(s7) (s->bi_used = 8, a junk cell); j epi *)
End KIT.
