(*                     (api r2          PLAIN, lps         ): ARM 18 (OP_INF_HEADER) on r2, the machine piece of THE SIX
   OPERAND BYTES: the arm's three inline dsl_bounded u16 reads (emax, nmax, cmax before their mods), each byte 0 past the
   frame end, the cursor at sp + 536 (V + 16) stored after every byte read.                 11-15 text
   D17b/DP/Sp/P_infhdrO_rd.v (              ) with the r2 offsets and frame:
     +0xe54  bltu a3,a2 ; [j +0x2ac4: li a1,0 ; bltu ; j +0xe78] ; the low byte of u16 #1 into a1 ; bgeu ;
     +0xe78  li a4,0 ; bgeu ; [j +0x2af0] ; +0xe84 li s8,0 ; bgeu ; [j +0x2b0c] ; +0xe90 li s10,0 ; bgeu ; [j +0x2b2c] ;
     +0xe9c  li s6,0 ; bgeu ; [j +0x2b48] ; +0xea8 li s11,0 ; j +0x2b60
     +0x2ad0 the high byte of u16 #1 into a4 (<< 8) ; +0x2af0 the low byte of u16 #2 into s8 ; +0x2b0c its high byte
             into s10 (<< 8) ; +0x2b2c the low byte of u16 #3 into s6 ; +0x2b48 the high byte of u16 #3 into s11 (<< 8),
             falling into +0x2b60
   Seven paths (0 .. 6 bytes left before the frame end); each byte's register is 0 on the paths that do not read it.
   r2 change against 11-15: NO spill of s3 on this stretch (11-15 stored s3 at sp + 288 at +0x2db4; r2 spills it at
   +0x3864, A18_opt.oih_s9), and the s6 path ends with its own bgeu at +0xea0. V at SPF + 520.
   RAW MACHINE LEVEL: no model, no invariant, no Section. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A18_head.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac brtIH := let B := fresh "BR" in br_t B; clear B.
Ltac brfIH := let B := fresh "BR" in br_f B; clear B.
(** the shared tails of the short paths, every later test taken (the cursor is at the frame end) *)
Ltac rdIH_s6 := zstep; zstep; brtIH; zstep; zstep.            (* li s6,0 ; bgeu ; li s11,0 ; j +0x2b60 *)
Ltac rdIH_s10 := zstep; zstep; brtIH; rdIH_s6.                (* li s10,0 ; bgeu *)
Ltac rdIH_s8 := zstep; zstep; brtIH; rdIH_s10.                (* li s8,0 ; bgeu *)
Ltac rdIH_a4 := zstep; zstep; brtIH; rdIH_s8.                 (* li a4,0 ; bgeu *)
(** `sll r,r,8` of a byte, in whichever of the two forms zstep leaves it, as 256 * the byte *)
Lemma shl8b_IH : forall h, 0 <= h < 256 -> Z.shiftl h 8 = 256 * h.
Proof. intros h Hh. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.
Ltac shl8IH h :=
  first [ rewrite (shl8_IH h) by lia
        | rewrite (shl8b_IH h) by lia
        | match goal with |- evt _ _ (MS ?R _ _ _ _ _ _) => idtac "shl8IH: no form matched; registers:" R end ].
(** the continuation's side goals *)
(** r2 (    size gate): the continuation's side goals in three sentences: the cheap ones, the three u16 equations, V *)
Ltac leaf0 PB := first [ exact PB | eassumption | lia ].
Ltac leafUs := lazymatch goal with |- _ = u16_val _ _ => ofunIH; zbIH; lia | _ => idtac end.
Ltac leafV := ofunIH; vat_close; eassumption.
Ltac leafIH PB :=
  lazymatch goal with
  | |- VAT _ _ _ _ => first [ (ofunIH; vat_close; eassumption) | (idtac "LEAF-FAIL-VAT"; fail) ]
  | |- _ = u16_val _ _ => first [ (ofunIH; zbIH; lia) | (idtac "LEAF-FAIL-U16"; fail) ]
  | |- _ => first [ exact PB | eassumption | lia | (match goal with |- ?g => idtac "LEAF-FAIL" g end; fail) ]
  end.

(** +0xe54 .. +0x2b60: the six operand bytes. a0 (the new live) and every saved register but s6 / s8 / s10 / s11 pass
    through. At +0x2b60: a1 = l0, a4 = 256 h0, s8 = l1, s10 = 256 h1, s6 = l2, s11 = 256 h2, with l_i + 256 h_i the i-th
    u16 and V's cursor past all three. *)
Lemma oih_s3 : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  (forall (m' : word -> option byte) (l0 h0 l1 h1 l2 h2 : Z) (z12 z13 z15 : word),
     0 <= l0 < 256 -> 0 <= h0 < 256 -> 0 <= l1 < 256 -> 0 <= h1 < 256 -> 0 <= l2 < 256 -> 0 <= h2 < 256 ->
     l0 + 256 * h0 = u16_val v P -> l1 + 256 * h1 = u16_val (vr1IH v P) P -> l2 + 256 * h2 = u16_val (vr2IH v P) P ->
     VAT psegs m' (SP + 520) (vr3IH v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 l0) z12 z13 (Z_to_bv 64 (256 * h0)) z15 x16 x17
                      x18 x19 x20 x21 (Z_to_bv 64 l2) x23 (Z_to_bv 64 l1) x25 (Z_to_bv 64 (256 * h1)) (Z_to_bv 64 (256 * h2))
                      x28 x29 x30 x31)
           F (Z_to_bv 64 P_IH_MOD0) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v)) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IH_RD0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE PLO K.
  unfold P_IH_RD0, P_IH_MOD0 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* bltu a3,a2 *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: { (* ===== P0: no byte: all six 0 ===== *)
    brfIH.
    (* j +0x2ac4 ; li a1,0 ; bltu (not taken) ; j +0xe78 *)
    zstep. zstep. zstep. brfIH. zstep.
    rdIH_a4.
    eapply (K _ 0 0 0 0 0 0). all: try leaf0 PB. 1: leafUs. 1: leafUs. 1: leafUs. all: leafV. }
  brtIH.
  (* ===== the low byte of u16 #1 ===== *)
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
  (* ld a1,520(sp) ; add a1,a1,a3 ; add a3,a3,1 ; sd a3,536(sp) *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
  (* lbu a1 *)
  zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
  (* bgeu a3,a2 *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
  2: { (* ===== P1: one byte ===== *)
    brtIH.
    rdIH_a4.
    eapply (K _ (bv_unsigned b0) 0 0 0 0 0). all: try leaf0 PB. 1: leafUs. 1: leafUs. 1: leafUs. all: leafV. }
  brfIH.
  (* ===== the high byte of u16 #1 ===== *)
  destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  (* j +0x2ad0 ; ld a4,520(sp) ; add a4,a4,a3 ; add a3,a3,1 ; sd a3,536(sp) *)
  zstep. zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
  (* lbu a4 ; sll a4,a4,8 *)
  zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
  zstep. shl8IH (bv_unsigned b1).
  (* bltu a3,a2 *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 2) (mv_frame_end v)) as [LT3|GE3].
  2: { (* ===== P2: two bytes ===== *)
    brfIH.
    (* j +0xe84 *)
    zstep.
    rdIH_s8.
    eapply (K _ (bv_unsigned b0) (bv_unsigned b1) 0 0 0 0). all: try leaf0 PB. 1: leafUs. 1: leafUs. 1: leafUs. all: leafV. }
  brtIH.
  (* ===== the low byte of u16 #2 ===== *)
  destruct (nth_error_in P (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
  (* ld a5,520(sp) ; add a5,a5,a3 ; add a3,a3,1 ; sd a3,536(sp) *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 2) b2 (wa (mv_prog v + (mv_pc v + 2))) PB NB2 ltac:(lia) eq_refl) as RD2.
  (* lbu s8 *)
  zstep. pose proof (bv_unsigned_in_range 8 b2) as RB2. unfold bv_modulus in RB2. cbn in RB2.
  (* bltu a3,a2 *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 3) (mv_frame_end v)) as [LT4|GE4].
  2: { (* ===== P3: three bytes ===== *)
    brfIH.
    (* j +0xe90 *)
    zstep.
    rdIH_s10.
    eapply (K _ (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) 0 0 0). all: try leaf0 PB. 1: leafUs. 1: leafUs. 1: leafUs. all: leafV. }
  brtIH.
  (* ===== the high byte of u16 #2 ===== *)
  destruct (nth_error_in P (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
  (* ld a5,520(sp) ; add a5,a5,a3 ; add a3,a3,1 ; sd a3,536(sp) *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 3) b3 (wa (mv_prog v + (mv_pc v + 3))) PB NB3 ltac:(lia) eq_refl) as RD3.
  (* lbu s10 ; sll s10,s10,8 *)
  zstep. pose proof (bv_unsigned_in_range 8 b3) as RB3. unfold bv_modulus in RB3. cbn in RB3.
  zstep. shl8IH (bv_unsigned b3).
  (* bltu a3,a2 *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 4) (mv_frame_end v)) as [LT5|GE5].
  2: { (* ===== P4: four bytes ===== *)
    brfIH.
    (* j +0xe9c *)
    zstep.
    rdIH_s6.
    eapply (K _ (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3) 0 0). all: try leaf0 PB. 1: leafUs. 1: leafUs. 1: leafUs. all: leafV. }
  brtIH.
  (* ===== the low byte of u16 #3 ===== *)
  destruct (nth_error_in P (mv_pc v + 4) ltac:(lia) ltac:(lia)) as (b4 & NB4 & ZB4).
  (* ld a5,520(sp) ; add a5,a5,a3 ; add a3,a3,1 ; sd a3,536(sp) *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 4) b4 (wa (mv_prog v + (mv_pc v + 4))) PB NB4 ltac:(lia) eq_refl) as RD4.
  (* lbu s6 *)
  zstep. pose proof (bv_unsigned_in_range 8 b4) as RB4. unfold bv_modulus in RB4. cbn in RB4.
  (* bltu a3,a2 *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 5) (mv_frame_end v)) as [LT6|GE6].
  2: { (* ===== P5: five bytes ===== *)
    brfIH.
    (* j +0xea8 ; li s11,0 ; j +0x2b60 *)
    zstep. zstep. zstep.
    eapply (K _ (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3) (bv_unsigned b4) 0). all: try leaf0 PB. 1: leafUs. 1: leafUs. 1: leafUs. all: leafV. }
  brtIH.
  (* ===== P6: the high byte of u16 #3 ===== *)
  destruct (nth_error_in P (mv_pc v + 5) ltac:(lia) ltac:(lia)) as (b5 & NB5 & ZB5).
  (* ld a2,520(sp) ; add a5,a3,1 ; sd a5,536(sp) ; add a2,a2,a3 *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 5) b5 (wa (mv_prog v + (mv_pc v + 5))) PB NB5 ltac:(lia) eq_refl) as RD5.
  (* lbu s11 ; sll s11,s11,8 (falls into +0x2b60) *)
  zstep. pose proof (bv_unsigned_in_range 8 b5) as RB5. unfold bv_modulus in RB5. cbn in RB5.
  zstep. shl8IH (bv_unsigned b5).
  eapply (K _ (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3) (bv_unsigned b4) (bv_unsigned b5)). all: try leaf0 PB. 1: leafUs. 1: leafUs. 1: leafUs. all: leafV.
Qed.
