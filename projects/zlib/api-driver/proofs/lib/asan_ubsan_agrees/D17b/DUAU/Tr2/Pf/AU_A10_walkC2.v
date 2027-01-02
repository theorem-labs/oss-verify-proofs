(*                       module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A10_walkC2 = my walk text au/AU10_c2.v (md5                                 ) with only its AU10Base import re-pointed to Pf.AU_A10_base. *)
(*                      (             ): AU arm 10 piece au10_c2 (+0x1cfc .. +0x1d4c), r2 ASAN+UBSAN pin         ; symbol +
   offset only. avail_in := n_in ; s5 := SH + 3 = shadow(s + 24) ; its byte (8-byte check of next_out; report +0x3e78 not
   taken) ; SH, s + 24, s + 8 into s1 + 136, 144, 152 ; a1 := sc_out ; a5 := s + 32 ; next_out := sc_out ; a2 := SH + 4 =
   shadow(s + 32) into s1 + 160 ; its byte (4-byte check of avail_out; the slow path +0x38c0 not entered). *)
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

  Lemma au10_c2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB pv nin sco sho SH : Z)
      (a0 a1 w8 w24 w136 w144 w152 w160 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x16 x17 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < pv -> pv + 112 <= 2^64 -> pv mod 8 = 0 ->
    0 <= nin < 2^64 -> 0 <= sco < 2^64 -> 0 <= sho < 2^64 -> SH = Z.shiftr pv 3 + sho -> 0 <= SH -> SH + 5 <= 2^64 ->
    (SH + 5 <= pv \/ pv + 40 <= SH) -> (SH + 5 <= SB \/ SB + 536 <= SH) -> (pv + 112 <= SB \/ SB + 536 <= pv) ->
    (pv + 112 <= AddrAU.d_sc_out \/ AddrAU.d_sc_out + 8 <= pv) -> (SB + 536 <= AddrAU.d_sc_out \/ AddrAU.d_sc_out + 8 <= SB) ->
    mem_inv psegs m ->
    rw_cells psegs m (SB + 424) [C8 (wz P10_SCO_BASE)] -> LibA.ExecF.rng RNG (SB + 424) 8 ->
    rw_cells psegs m AddrAU.d_sc_out [C8 (wz sco)] -> LibA.ExecF.rng RNG AddrAU.d_sc_out 8 ->
    rw_cells psegs m (pv + 8) [C4 w8] -> LibA.ExecF.rng RNG (pv + 8) 4 ->
    rw_cells psegs m (pv + 24) [C8 w24] -> LibA.ExecF.rng RNG (pv + 24) 8 ->
    rw_cells psegs m (SB + 136) [C8 w136] -> LibA.ExecF.rng RNG (SB + 136) 8 ->
    rw_cells psegs m (SB + 144) [C8 w144] -> LibA.ExecF.rng RNG (SB + 144) 8 ->
    rw_cells psegs m (SB + 152) [C8 w152] -> LibA.ExecF.rng RNG (SB + 152) 8 ->
    rw_cells psegs m (SB + 160) [C8 w160] -> LibA.ExecF.rng RNG (SB + 160) 8 ->
    u8ro psegs m SH z5 -> LibA.ExecF.rng RNG SH 5 ->
    (forall m', munch [(pv + 8, pv + 12); (pv + 24, pv + 32); (SB + 136, SB + 168)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (pv + 8) [C4 (wz nin)] -> rw_cells psegs m' (pv + 24) [C8 (wz sco)] ->
       rw_cells psegs m' (SB + 136) [C8 (wz SH)] -> rw_cells psegs m' (SB + 144) [C8 (wz (pv + 24))] ->
       rw_cells psegs m' (SB + 152) [C8 (wz (pv + 8))] -> rw_cells psegs m' (SB + 160) [C8 (wz (SH + 4))] ->
       u8ro psegs m' SH z5 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) a0 (wz 0) (wz (SH + 4)) (wz sho) (wz (pv + 8)) (wz (pv + 32)) x16 x17
                                 (wz pv) x19 x20 (wz (SH + 3)) (wz nin) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz P10_J2) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) a0 a1 (wz (SH + 1)) (wz sho) (wz (pv + 8)) (wz SH) x16 x17
                              (wz pv) x19 x20 x21 (wz nin) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_J1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB P0 PB P8 NR SOR SHOR ESH SH0 SHB SEPS SEPF SEPP SEPO SEPOF MI C424 R424 CSO RSO C8' R8 C24 R24
      C136 R136 C144 R144 C152 R152 C160 R160 USH RSH K.
    unfold P10_J1, P10_J2, P10_SCO_BASE in *.
    pose proof (munch_refl [(pv + 8, pv + 12); (pv + 24, pv + 32); (SB + 136, SB + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sw s6,8(s2) (avail_in := n_in) *)
    first [ zstep | au10_probe 20 ].
    (* add a2,s2,24 ; srl s5,a2,3 ; add s5,s5,a3 *)
    zstep. zstep. zstep.
    first [ rewrite (au10_shr_24 pv) by lia | au10_probe 21 ].
    first [ replace (Z.shiftr pv 3 + 3 + sho) with (SH + 3) by lia | au10_probe 211 ].
    (* lbu a1,0(s5) ; beqz a1 (the 8-byte check of next_out: shadow 0, taken) *)
    lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [ pose proof (au10_z5_read mx SH 3 ltac:(assumption) ltac:(lia)) as RD3 | au10_probe 212 ] end.
    first [ zstep | au10_probe 22 ]. zstep. first [ brF_t B | au10_probe 23 ]. try clear B.
    (* sd a5,136(s1) ; sd a2,144(s1) ; sd a4,152(s1) *)
    first [ zstep | au10_probe 24 ]. first [ zstep | au10_probe 241 ]. first [ zstep | au10_probe 242 ].
    (* ld a1,424(s1) ; ld a1,1216(a1) ; add a5,s2,32 ; srl a2,a5,3 *)
    zstep. first [ zstep | au10_probe 25 ]. zstep. zstep.
    first [ rewrite (au10_shr_32 pv) by lia | au10_probe 251 ].
    (* sd a1,24(s2) (next_out := sc_out) ; add a2,a2,a3 ; sd a2,160(s1) *)
    first [ zstep | au10_probe 26 ]. zstep.
    first [ replace (Z.shiftr pv 3 + 4 + sho) with (SH + 4) by lia | au10_probe 261 ].
    first [ zstep | au10_probe 27 ].
    (* lb a1,0(a2) ; beqz a1 (the 4-byte check of avail_out: shadow 0, taken; the slow path +0x38c0 not entered) *)
    lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [ pose proof (au10_z5_read mx SH 4 ltac:(assumption) ltac:(lia)) as RD4 | au10_probe 271 ] end.
    first [ zstep | au10_probe 28 ]. rewrite ?au10_sxb0. zstep. first [ brF_t B | au10_probe 29 ]. try clear B.
    first [ eapply K; eassumption | au10_probe 30 ].
  Qed.
End Seg.
