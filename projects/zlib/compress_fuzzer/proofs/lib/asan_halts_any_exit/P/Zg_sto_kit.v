(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 5 lemmas that no proof uses are taken out; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit Zg_defl_iface Zg_sto_model.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_HEAD : Z := 0x17ee8.
Definition Z_STO_LATCH : Z := 0x17ee4.
Definition Z_STO_BREAK : Z := 0x18160.
Definition Z_STO_BREAK2 : Z := 0x18184.
Definition Z_STO_LASTT : Z := 0x182a4.
Definition Z_STO_FILL : Z := 0x182dc.
Definition Z_STO_FIN2 : Z := 0x18410.
Definition Z_STO_EPI : Z := 0x18588.

(* 1.4: sp+0 is never written (j0: the carve's 8 junk bytes); ai0 at 8, lz at 16, flush at 24, (flush<>0) at 32,
   min_block at 40, (flush==4) at 48. *)
Definition sto_frame (j0 : list byte) (flush ai0 lz : Z) (r : sregs) : list cell :=
  [CB 8 j0; C8 (wz ai0); C8 (wz lz); C8 (wz flush); C8 (wz (if flush =? 0 then 0 else 1)); C8 (wz 32768);
   C8 (wz (if flush =? 4 then 1 else 0));
   C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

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

Record sto_ctx (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkStoCtx {
  tc_lo : lo <= bv_unsigned (r_sp r) - Z_STORED_STACK;
  tc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  tc_lay : dlay_ok L;
  tc_bel : dlay_below L lo (bv_unsigned (r_sp r));
  tc_io : dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo;
  tc_din : din me L inp }.

Definition STOINV (L : dlay) (flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ (exists j0, rw_cells psegs m (bv_unsigned (r_sp r) + -160) (sto_frame j0 flush ai0 lz r))
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -160)
  /\ munch (sto_W L rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

Definition TK (L : dlay) (flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31 : word) (m' : mem),
    STOINV L flush ai0 lz rest0 lo r me X m' ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

Definition TK10 (L : dlay) (flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (v : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31 : word) (m' : mem),
    STOINV L flush ai0 lz rest0 lo r me X m' ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 y9 (wz v) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

(* at Z_STO_LASTT: a0 = a1 = strstart, a3 = flush *)
Definition TK11 (L : dlay) (flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y12 y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31 : word) (m' : mem),
    STOINV L flush ai0 lz rest0 lo r me X m' ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 y9 (wz (ds_strstart X)) (wz (ds_strstart X)) y12 (wz flush) y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

Section KIT.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctx L inp rest0 lo r me.

Definition Z_STO_EPIBU : Z := 0x18578.

End KIT.
