(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_i2Fb.v (mmap-port (               ),           ; ZI-12, unit-d's twelve): the both
   RE-WALK of DUA/Zi/A_i2Fb.v. The ASan part held the two windowBits legs of the inlined inflateReset2 (ai2_rej,
   ai2_acc); the both inflateInit2_ CALLS inflateReset2 (`jal` at + 0x1ac, B l.112771), so its one leg here is the
   laid statement ai2A_r2e (NEW in the both layer): back from inflateReset2 with a code rc <> 0 (+ 0x1b0, B l.112772)
   to strm->zfree's entry: beqz a0 (not taken) ; mv s4,a0 ; lbu shadow(pv + 72) via s6 ; bnez ;
   lbu shadow(pv + 80) via s7 ; bnez ; ld a2 = zfree ; ld a0 = opaque ; mv a1,s3 ; jalr a2 (B l.112772-      ).
   Nothing is written. `jalr a2` lands at zfree & ~1, so the walk needs `zfh mod 2 = 0`: A_i2Stmt EDITION 2
   (        ,       's           , on mmap-port's row ruled YES by              at       ) carries it, and this text
   proves the laid ai2A_r2e. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_rkKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_irStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_ir2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2Fk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.

(** [sh_back E X B a k]: the inverse of sh_atx, everywhere: X + k back to the shadow address of [a] *)
Local Ltac sh_back E X B a k :=
  try (replace (X + k) with (Z.shiftr a 3 + 2147450880) in *
         by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia])).

(** a 32-bit code other than 0 is a register other than 0 *)
Lemma rc_nz64 : forall rc, - 2 ^ 31 <= rc < 2 ^ 31 -> rc <> 0 -> bv_unsigned (Z_to_bv 64 rc) <> 0.
Proof.
  intros rc R N. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

Section Walk.
Context {rc : runConstT}.

Lemma ai2A_r2e_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2A_r2e.
Proof.
  unfold ai2A_r2e.
  intros RNG F fc sp lo pv S rcv Q m msg st zah zfh opq
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP MI ZS SZP ZF ZFE ZO RCR RC0 K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_I2_RA_ZF, A_I2_RA_IR, aii_strm in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  pose proof (rc_nz64 rcv RCR RC0) as RCN.
  unfold shz0 in SZP. rewrite (nshz_al8 pv 112 PV0 PV8 eq_refl eq_refl) in SZP.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, K |- *. unfold SHB in SZP, RPVS, K |- *.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  sh_atx ESVP SVP pv (pv + 72) 9. sh_atx ESVP SVP pv (pv + 80) 10.
  (* + 0x1b0: beqz a0 (rc <> 0: not taken) ; mv s4,a0 *)
  zstep.
  brF_f_by KZ ltac:(first [ apply RCN; exact KZ
                          | rewrite ?Z_to_bv_unsigned in KZ; unfold bv_wrap, bv_modulus in KZ;
                            change (2 ^ Z.of_N 64) with 18446744073709551616 in KZ; Z.div_mod_to_equations; lia ]).
  clear KZ. zstep.
  (* lbu a0 = shadow(pv + 72) via s6 ; bnez ; lbu a0 = shadow(pv + 80) via s7 ; bnez ; ld a2 = zfree ;
     ld a0 = opaque ; mv a1,s3 ; jalr a2 *)
  sh_rd SZP 9. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
  replace (ret_pc (Z_to_bv 64 zfh)) with (Z_to_bv 64 zfh) by (symmetry; apply ret_pc_even; [lia| exact ZFE]).
  sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVP SVP pv (pv + 80) 10.
  exact K.
Qed.
End Walk.
