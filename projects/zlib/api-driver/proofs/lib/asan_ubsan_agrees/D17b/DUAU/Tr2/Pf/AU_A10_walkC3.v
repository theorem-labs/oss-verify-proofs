(*                       module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A10_walkC3 = my walk text au/AU10_c3.v (md5                                 ) with only its AU10Base import re-pointed to Pf.AU_A10_base. *)
(*                      (             ): AU arm 10 pieces au10_c3a (+0x1d4c .. +0x1dd0) and au10_c3b (+0x1dd0 .. +0x1de8), r2
   ASAN+UBSAN pin 82286177; symbol + offset only. c3a: u16 = b0 | b1 << 8 ; s3 := cap = u16 mod 16385 (by the reciprocal) ;
   fl = b2 mod 7 (by the reciprocal) ; s4 := &flushes[fl] ; avail_out := cap ; UBSan: &flushes[fl] does not wrap (trap +0x3df4
   not taken) ; s + 32 into s1 + 232. c3b: the shadow byte k of &flushes[fl] (4-byte check; slow path +0x38e0 with
   (a mod 8) + 3 < k when k <> 0). *)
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

  Lemma au10_c3a : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB pv b0 b1 b2 sho : Z) (w32 w232 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x14 x16 x17 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < pv -> pv + 112 <= 2^64 -> pv mod 8 = 0 ->
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= sho < 2^64 -> (pv + 112 <= SB \/ SB + 536 <= pv) -> mem_inv psegs m ->
    rw_cells psegs m (pv + 32) [C4 w32] -> LibA.ExecF.rng RNG (pv + 32) 4 ->
    rw_cells psegs m (SB + 232) [C8 w232] -> LibA.ExecF.rng RNG (SB + 232) 8 ->
    (forall m' (y10 y11 y12 y13 y14 : word), munch [(pv + 32, pv + 36); (SB + 232, SB + 240)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       rw_cells psegs m' (pv + 32) [C4 (wz ((b0 + 256 * b1) mod 16385))] -> rw_cells psegs m' (SB + 232) [C8 (wz (pv + 32))] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) y10 y11 y12 y13 y14 (wz (pv + 32)) x16 x17
                                 (wz pv) (wz ((b0 + 256 * b1) mod 16385)) (wz (P10_FLUSHES + 4 * (b2 mod 7))) x21 x22 x23
                                 (wz b1) x25 x26 x27 x28 x29 x30 x31)
                            F (wz P10_J2B) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz b2) x11 x12 (wz sho) x14 (wz (pv + 32)) x16 x17
                              (wz pv) (wz b0) x20 x21 x22 x23 (wz b1) x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_J2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB P0 PB P8 B0R B1R B2R SHOR SEPP MI C32 R32 C232 R232 K.
    unfold P10_J2, P10_J2B, P10_FLUSHES in *.
    pose proof (munch_refl [(pv + 32, pv + 36); (SB + 232, SB + 240)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* the 26 arithmetic instructions +0x1d4c .. +0x1db0, in short runs (      a symbolic run's cost grows faster than its length);
       sllw a1,s8,8 ; lui a2,0x10 ; zext.b a3,a0 ; or a1,a1,s3: the u16, named at once *)
    do 4 zstep.
    rewrite (au10_lorA b0 b1) by lia.
    set (uu := b0 + 256 * b1) in *. assert (UR : 0 <= uu < 65536) by (subst uu; lia). clearbody uu.
    (* li a4,37 ; addw a2,a2,-3 ; mul a3,a3,a4 ; mul a2,a1,a2 ; srlw a4,a2,30 *)
    do 5 zstep.
    (* srl a2,a2,30 ; sll a2,a2,14 ; or a2,a2,a4 ; srl a3,a3,8 ; subw a1,a1,a2 *)
    do 5 zstep.
    (* subw a2,a0,a3 ; sll a2,a2,56 ; srl a2,a2,57 ; add a2,a2,a3 *)
    do 4 zstep.
    (* auipc a3 ; sll a1,a1,48 ; srl a2,a2,2 ; srl s3,a1,48 : cap *)
    do 4 zstep.
    first [ au10_cap uu UR | au10_probe 32 ].
    (* add a0,a0,a2 ; sll a2,a2,3 ; sub a0,a0,a2 ; zext.b a0,a0 : fl *)
    do 4 zstep.
    first [ au10_mod7 b2 B2R | au10_probe 33 ].
    (* sll a0,a0,2 ; add s4,a3,-1008 ; add s4,a0,s4 *)
    zstep. zstep. zstep.
    pose proof (Z.mod_pos_bound b2 7 ltac:(lia)) as FLB.
    repeat match goal with |- context [Z_to_bv 64 ?e] =>
      lazymatch e with context [Z.shiftl (b2 mod 7) 2] =>
        first [ replace e with (AddrAU.d_dsl_step__flushes + 4 * (b2 mod 7)) by (rewrite ?Z.shiftl_mul_pow2 by lia; lia)
              | replace e with (4 * (b2 mod 7)) by (rewrite ?Z.shiftl_mul_pow2 by lia; lia) ]
      end
    end.
    (* sw s3,0(a5) (avail_out := cap) *)
    first [ zstep | au10_probe 34 ].
    (* bgeu s4,a0 (UBSan: &flushes[fl] does not wrap; taken) *)
    zstep. first [ brF_t B | au10_probe 35 ]. try clear B.
    (* sd a5,232(s1) *)
    first [ zstep | au10_probe 36 ].
    first [ eapply K; eassumption | au10_probe 37 ].
  Qed.

  Lemma au10_c3b : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB fl sho k : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 <= fl < 7 -> 0 <= sho < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 392) [C8 (wz sho)] -> LibA.ExecF.rng RNG (SB + 392) 8 ->
    u8ro psegs m (Z.shiftr (P10_FLUSHES + 4 * fl) 3 + sho) [Z_to_bv 8 k] ->
    LibA.ExecF.rng RNG (Z.shiftr (P10_FLUSHES + 4 * fl) 3 + sho) 1 ->
    (k = 0 \/ (1 <= k <= 7 /\ (P10_FLUSHES + 4 * fl) mod 8 + 3 < k)) ->
    (forall (y10 y11 : word),
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) y10 y11 x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz (P10_FLUSHES + 4 * fl)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz P10_J3) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz (P10_FLUSHES + 4 * fl)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_J2B) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB FLR SHOR MI C392 R392 UT RT KC K.
    unfold P10_J2B, P10_J3, P10_FLUSHES in *.
    (* srl a0,s4,3 ; ld a1,392(s1) ; add a0,a0,a1 *)
    zstep. zstep. zstep.
    pose proof (u8ro_read psegs m (Z.shiftr (AddrAU.d_dsl_step__flushes + 4 * fl) 3 + sho) [Z_to_bv 8 k] 0 (Z_to_bv 8 k)
                  (wa (Z.shiftr (AddrAU.d_dsl_step__flushes + 4 * fl) 3 + sho + 0)) UT eq_refl ltac:(lia) eq_refl) as RD.
    rewrite Z.add_0_r in RD.
    (* lb a0,0(a0) ; beqz a0 *)
    first [ zstep | au10_probe 38 ].
    destruct KC as [-> | (KR & KM)].
    - rewrite ?au10_sxb0. zstep. first [ brF_t B | au10_probe 39 ]. try clear B.
      first [ eapply K | au10_probe 391 ].
    - rewrite au10_sxb_small by lia. zstep. first [ brF_f B | au10_probe 392 ]. try clear B.
      (* j +0x38e0 ; and a1,s4,7 ; add a1,a1,3 ; bge a1,a0 (not taken) ; j +0x1de8 *)
      zstep. zstep. rewrite ?au10_land7 by lia. zstep. zstep.
      rewrite au10_lts_small by (pose proof (Z.mod_pos_bound (AddrAU.d_dsl_step__flushes + 4 * fl) 8 ltac:(lia)); lia).
      cbn [negb]. first [ brF_f B | idtac ]. try clear B. zstep.
      first [ eapply K | au10_probe 394 ].
  Qed.
End Seg.
