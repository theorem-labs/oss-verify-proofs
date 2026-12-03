(*                       module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A10_walkS10 = my walk text au/AU10_s10.v (md5                                 ) with only its AU10Base import re-pointed to Pf.AU_A10_base. *)
(*                      (             ): AU arm 10 pieces au10_s10a (+0x1ecc .. +0x1f00) and au10_s10b (+0x1f00 .. +0x1f2c), r2
   ASAN+UBSAN pin 82286177; symbol + offset only. s10a: back from keep: shadow(s) (slot 136) ; its byte (8-byte check of next_in;
   report +0x3e80 not taken) ; next_in := 0 ; a3 := the byte of shadow(s + 8) (slot 168) ; a2 := sho ; s6 := op (slot 360) ;
   a0 := s + 8 (slot 152) ; a4 := s + 24 (slot 144) ; (4-byte check of avail_in; slow path +0x3958 not entered). s10b:
   avail_in := 0 ; the byte of shadow(s + 24) (s5; 8-byte check of next_out; report +0x3e88 not taken) ; a0 := s + 32 (slot
   232) ; next_out := 0 ; a3 := the byte of shadow(s + 32) (slot 160) ; s5 := slot 368 ; (4-byte check of avail_out; slow
   path +0x3968 not entered). *)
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

  Lemma au10_s10a : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB pv sho SH : Z) (w0 wop : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < pv -> pv + 112 <= 2^64 -> 0 <= sho < 2^64 -> 0 <= SH -> SH + 5 <= 2^64 ->
    (SH + 5 <= pv \/ pv + 40 <= SH) -> (SH + 5 <= SB \/ SB + 536 <= SH) -> (pv + 112 <= SB \/ SB + 536 <= pv) -> mem_inv psegs m ->
    rw_cells psegs m (SB + 136) [C8 (wz SH)] -> LibA.ExecF.rng RNG (SB + 136) 8 ->
    rw_cells psegs m (SB + 168) [C8 (wz (SH + 1))] -> LibA.ExecF.rng RNG (SB + 168) 8 ->
    rw_cells psegs m (SB + 392) [C8 (wz sho)] -> LibA.ExecF.rng RNG (SB + 392) 8 ->
    rw_cells psegs m (SB + 360) [C8 wop] -> LibA.ExecF.rng RNG (SB + 360) 8 ->
    rw_cells psegs m (SB + 152) [C8 (wz (pv + 8))] -> LibA.ExecF.rng RNG (SB + 152) 8 ->
    rw_cells psegs m (SB + 144) [C8 (wz (pv + 24))] -> LibA.ExecF.rng RNG (SB + 144) 8 ->
    rw_cells psegs m pv [C8 w0] -> LibA.ExecF.rng RNG pv 8 ->
    u8ro psegs m SH z5 -> LibA.ExecF.rng RNG SH 5 ->
    (forall m', munch [(pv, pv + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz 0)] -> u8ro psegs m' SH z5 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz (pv + 8)) x11 (wz sho) (wz 0) (wz (pv + 24)) x15 x16 x17
                                 (wz pv) x19 x20 x21 wop x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz P10_J6) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_RET_KEEP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB P0 PB SHOR SH0 SHB SEPS SEPF SEPP MI C136 R136 C168 R168 C392 R392 C360 R360 C152 R152 C144 R144
      C0 R0 USH RSH K.
    unfold P10_RET_KEEP, P10_J6 in *.
    pose proof (munch_refl [(pv, pv + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a0,136(s1) ; lbu a0,0(a0) ; beqz a0 (8-byte check of next_in: taken) *)
    zstep.
    pose proof (au10_z5_read m SH 0 USH ltac:(lia)) as RD0. rewrite Z.add_0_r in RD0.
    first [ zstep | au10_probe 60 ]. zstep. first [ brF_t B | au10_probe 61 ]. try clear B.
    (* sd zero,0(s2) (next_in := 0) *)
    first [ zstep | au10_probe 62 ].
    (* ld a0,168(s1) ; lb a3,0(a0) ; ld a2,392(s1) ; ld s6,360(s1) ; ld a0,152(s1) ; ld a4,144(s1) ; beqz a3 *)
    zstep.
    lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [ pose proof (au10_z5_read mx SH 1 ltac:(assumption) ltac:(lia)) as RD1 | au10_probe 63 ] end.
    first [ zstep | au10_probe 64 ]. rewrite ?au10_sxb0. zstep. zstep. zstep. zstep. zstep. first [ brF_t B | au10_probe 65 ]. try clear B.
    first [ eapply K; eassumption | au10_probe 66 ].
  Qed.

  Lemma au10_s10b : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB pv SH : Z) (w8 w24 w368 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x15 x16 x17 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < pv -> pv + 112 <= 2^64 -> 0 <= SH -> SH + 5 <= 2^64 ->
    (SH + 5 <= pv \/ pv + 40 <= SH) -> (SH + 5 <= SB \/ SB + 536 <= SH) -> (pv + 112 <= SB \/ SB + 536 <= pv) -> mem_inv psegs m ->
    rw_cells psegs m (SB + 232) [C8 (wz (pv + 32))] -> LibA.ExecF.rng RNG (SB + 232) 8 ->
    rw_cells psegs m (SB + 160) [C8 (wz (SH + 4))] -> LibA.ExecF.rng RNG (SB + 160) 8 ->
    rw_cells psegs m (SB + 368) [C8 w368] -> LibA.ExecF.rng RNG (SB + 368) 8 ->
    rw_cells psegs m (pv + 8) [C4 w8] -> LibA.ExecF.rng RNG (pv + 8) 4 ->
    rw_cells psegs m (pv + 24) [C8 w24] -> LibA.ExecF.rng RNG (pv + 24) 8 ->
    u8ro psegs m SH z5 -> LibA.ExecF.rng RNG SH 5 ->
    (forall m' (y11 : word), munch [(pv + 8, pv + 12); (pv + 24, pv + 32)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (pv + 8) [C4 (wz 0)] -> rw_cells psegs m' (pv + 24) [C8 (wz 0)] -> u8ro psegs m' SH z5 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz (pv + 32)) y11 x12 (wz 0) (wz (pv + 24)) x15 x16 x17
                                 (wz pv) x19 x20 w368 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz P10_J7) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz (pv + 8)) x11 x12 x13 (wz (pv + 24)) x15 x16 x17
                              (wz pv) x19 x20 (wz (SH + 3)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_J6) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB P0 PB SH0 SHB SEPS SEPF SEPP MI C232 R232 C160 R160 C368 R368 C8' R8 C24 R24 USH RSH K.
    unfold P10_J6, P10_J7 in *.
    pose proof (munch_refl [(pv + 8, pv + 12); (pv + 24, pv + 32)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sw zero,0(a0) (avail_in := 0) *)
    first [ zstep | au10_probe 70 ].
    (* lbu a1,0(s5) ; ld a0,232(s1) ; beqz a1 (8-byte check of next_out: taken) *)
    lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [ pose proof (au10_z5_read mx SH 3 ltac:(assumption) ltac:(lia)) as RD3 | au10_probe 71 ] end.
    first [ zstep | au10_probe 72 ]. zstep. zstep. first [ brF_t B | au10_probe 73 ]. try clear B.
    (* sd zero,0(a4) (next_out := 0) *)
    first [ zstep | au10_probe 74 ].
    (* ld a1,160(s1) ; lb a3,0(a1) ; ld s5,368(s1) ; beqz a3 *)
    zstep.
    lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [ pose proof (au10_z5_read mx SH 4 ltac:(assumption) ltac:(lia)) as RD4 | au10_probe 75 ] end.
    first [ zstep | au10_probe 76 ]. rewrite ?au10_sxb0. zstep. zstep. first [ brF_t B | au10_probe 77 ]. try clear B.
    first [ eapply K; eassumption | au10_probe 78 ].
  Qed.
End Seg.
