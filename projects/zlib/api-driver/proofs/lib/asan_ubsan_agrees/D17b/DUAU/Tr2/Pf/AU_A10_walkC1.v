(*                       module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A10_walkC1 = my walk text au/AU10_c1.v (md5                                 ) with only its AU10Base import re-pointed to Pf.AU_A10_base. *)
(*                      (             ): AU arm 10 piece au10_c1 (+0x1cb0 .. +0x1cfc), r2 ASAN+UBSAN pin         ; symbol +
   offset only. UBSan alignment of s (trap +0x3df4 not taken) ; a5 := SH = shadow(s) ; its byte (8-byte check of next_in; report
   +0x3e70 not taken) ; next_in := sc_in ; a4 := s + 8 ; a2 := SH + 1 = shadow(s + 8) into s1 + 168 ; its byte (4-byte check of
   avail_in; the slow path +0x38b0 not entered). The stream's shadow bytes are 0 (u8ro SH z5, SH = (s >> 3) + sho, sho = slot
   392 = ASpFrame.ta_shoff), and SH's 5 bytes lie outside the stream and the real frame. *)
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

  Lemma au10_c1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB pv b2 sci sho SH : Z) (w0 w168 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < pv -> pv + 112 <= 2^64 -> pv mod 8 = 0 -> 0 <= b2 < 256 ->
    0 <= sci < 2^64 -> 0 <= sho < 2^64 -> SH = Z.shiftr pv 3 + sho -> 0 <= SH -> SH + 5 <= 2^64 ->
    (SH + 5 <= pv \/ pv + 40 <= SH) -> (SH + 5 <= SB \/ SB + 536 <= SH) -> (pv + 112 <= SB \/ SB + 536 <= pv) -> mem_inv psegs m ->
    rw_cells psegs m (SB + 392) [C8 (wz sho)] -> LibA.ExecF.rng RNG (SB + 392) 8 ->
    rw_cells psegs m (SB + 440) [C8 (wz P10_SCI_BASE)] -> LibA.ExecF.rng RNG (SB + 440) 8 ->
    rw_cells psegs m AddrAU.d_sc_in [C8 (wz sci)] -> LibA.ExecF.rng RNG AddrAU.d_sc_in 8 ->
    rw_cells psegs m pv [C8 w0] -> LibA.ExecF.rng RNG pv 8 ->
    rw_cells psegs m (SB + 168) [C8 w168] -> LibA.ExecF.rng RNG (SB + 168) 8 ->
    u8ro psegs m SH z5 -> LibA.ExecF.rng RNG SH 5 ->
    (forall m', munch [(pv, pv + 8); (SB + 168, SB + 176)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz sci)] -> rw_cells psegs m' (SB + 168) [C8 (wz (SH + 1))] -> u8ro psegs m' SH z5 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz b2) (wz 0) (wz (SH + 1)) (wz sho) (wz (pv + 8)) (wz SH) x16 x17
                                 (wz pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz P10_J1) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz b2) x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_RET_U8C) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB P0 PB P8 B2R SIR SHOR ESH SH0 SHB SEPS SEPF SEPP MI C392 R392 C440 R440 CSI RSI C0 R0 C168 R168 USH RSH K.
    unfold P10_RET_U8C, P10_J1, P10_SCI_BASE in *.
    pose proof (munch_refl [(pv, pv + 8); (SB + 168, SB + 176)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* and a1,s2,7 ; beqz a1 (UBSan alignment: taken) *)
    zstep. rewrite (land7_mod8 pv) by lia. first [ zstep | au10_probe 10 ]. first [ brF_t B | au10_probe 101 ]. try clear B.
    (* srl a1,s2,3 ; ld a3,392(s1) ; add a5,a1,a3 *)
    zstep. zstep. zstep.
    first [ rewrite <- ESH | au10_probe 11 ].
    pose proof (au10_z5_read m SH 0 USH ltac:(lia)) as RD0. rewrite Z.add_0_r in RD0.
    (* lbu a1,0(a5) ; beqz a1 (the 8-byte check: shadow 0, taken) *)
    first [ zstep | au10_probe 12 ]. first [ zstep | au10_probe 121 ]. first [ brF_t B | au10_probe 13 ]. try clear B.
    (* ld a1,440(s1) ; ld a1,1192(a1) ; add a4,s2,8 ; srl a2,a4,3 *)
    zstep. first [ zstep | au10_probe 14 ]. zstep. zstep.
    first [ rewrite (au10_shr_8 pv) by lia | au10_probe 141 ].
    (* sd a1,0(s2) *)
    first [ zstep | au10_probe 15 ].
    (* add a2,a2,a3 *)
    zstep.
    first [ replace (Z.shiftr pv 3 + 1 + sho) with (SH + 1) by lia | au10_probe 151 ].
    (* sd a2,168(s1) *)
    first [ zstep | au10_probe 16 ].
    (* lb a1,0(a2) ; beqz a1 (the 4-byte check of avail_in: shadow 0, taken; the slow path +0x38b0 is not entered) *)
    lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [ pose proof (au10_z5_read mx SH 1 ltac:(assumption) ltac:(lia)) as RD1 | au10_probe 161 ] end.
    first [ zstep | au10_probe 17 ]. rewrite ?au10_sxb0. first [ zstep | au10_probe 171 ]. first [ brF_t B | au10_probe 18 ]. try clear B.
    first [ eapply K; eassumption | au10_probe 19 ].
  Qed.
End Seg.
