(*                       module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A10_walkS5 = my walk text au/AU10_s5.v (md5                                 ) with only its AU10Base import re-pointed to Pf.AU_A10_base. *)
(*                      (             ): AU arm 10 pieces au10_s5a (+0x1e18 .. +0x1e38) and au10_s5b (+0x1e38 .. +0x1e4c),
   r2 ASAN+UBSAN pin 82286177; symbol + offset only. s5a: back from dsl_hset: a0 := s + 32 (slot 232) ; UBSan &flushes[fl] <> NULL
   (trap +0x3df4 not taken) ; a1 := shadow(s + 32) (slot 160) ; its byte (4-byte check of avail_out; slow path +0x3934 not
   entered) ; a4 := (u8) hn. s5b: a1 := shadow(s + 8) (slot 168) ; its byte (4-byte check of avail_in; slow path +0x3944 not
   entered) ; a1 := avail_out. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require Import AU_A10_base.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  Lemma au10_s5a : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB pv hn SH fl : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < pv -> pv + 112 <= 2^64 -> 0 <= hn < 2^64 -> 0 <= fl < 7 ->
    0 <= SH -> SH + 5 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 232) [C8 (wz (pv + 32))] -> LibA.ExecF.rng RNG (SB + 232) 8 ->
    rw_cells psegs m (SB + 160) [C8 (wz (SH + 4))] -> LibA.ExecF.rng RNG (SB + 160) 8 ->
    rw_cells psegs m (SB + 504) [CB 8 (le8 (wz hn))] -> LibA.ExecF.rng RNG (SB + 504) 8 ->
    u8ro psegs m SH z5 -> LibA.ExecF.rng RNG SH 5 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz (pv + 32)) (wz 0) x12 x13 (wz (hn mod 256)) x15 x16 x17
                              (wz pv) x19 (wz (P10_FLUSHES + 4 * fl)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_J4) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 (wz (P10_FLUSHES + 4 * fl)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_RET_HSET) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB P0 PB HR FLR SH0 SHB MI C232 R232 C160 R160 C504 R504 USH RSH K.
    unfold P10_RET_HSET, P10_J4, P10_FLUSHES in *.
    (* ld a0,232(s1) ; bnez s4 (UBSan: &flushes[fl] is not NULL; taken) *)
    zstep. zstep. first [ brF_t B | au10_probe 50 ]. try clear B.
    (* ld a1,160(s1) ; lb a1,0(a1) ; lbu a4,504(s1) ; beqz a1 *)
    zstep.
    pose proof (au10_z5_read m SH 4 USH ltac:(lia)) as RD4.
    first [ zstep | au10_probe 51 ]. first [ zstep | au10_probe 52 ]. rewrite ?au10_sxb0. rewrite ?au10_lbu_hn.
    zstep. first [ brF_t B | au10_probe 53 ]. try clear B.
    first [ exact K | au10_probe 54 ].
  Qed.

  Lemma au10_s5b : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB pv ao SH : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < pv -> pv + 112 <= 2^64 -> 0 <= ao < 2^31 ->
    0 <= SH -> SH + 5 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 168) [C8 (wz (SH + 1))] -> LibA.ExecF.rng RNG (SB + 168) 8 ->
    rw_cells psegs m (pv + 32) [C4 (wz ao)] -> LibA.ExecF.rng RNG (pv + 32) 4 ->
    u8ro psegs m SH z5 -> LibA.ExecF.rng RNG SH 5 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz (pv + 32)) (wz ao) (wz 0) x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_J5) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz (pv + 32)) x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_J4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB P0 PB AOR SH0 SHB MI C168 R168 C32 R32 USH RSH K.
    unfold P10_J4, P10_J5 in *.
    (* ld a1,168(s1) ; lb a2,0(a1) ; lw a1,0(a0) ; beqz a2 *)
    zstep.
    pose proof (au10_z5_read m SH 1 USH ltac:(lia)) as RD1.
    first [ zstep | au10_probe 55 ]. first [ zstep | au10_probe 56 ]. rewrite ?au10_sxb0. rewrite ?(au10_sx32 ao) by lia.
    zstep. first [ brF_t B | au10_probe 57 ]. try clear B.
    first [ exact K | au10_probe 58 ].
  Qed.
End Seg.
