(*                      (             ; p10cutE,              's split       ): AU arm 10's rc map for EVERY 32-bit rc.
   my walk piece au10_s10c (Pf/AU_A10_walkS10c) takes -2^31 <= rc < 2^31 - 5, so that `addw s8,s8,5` does not wrap; here the
   wrap case 2^31 - 5 <= rc < 2^31 (rc + 5 wraps to a negative int, so the unsigned bound check rc + 5 > 6 is taken: the
   out-of-range branch +0x30a8, s4 := 1, the same exit as rc > 1), and au10_s10cA, the two joined at -2^31 <= rc < 2^31
   (the deflate site's rc range), so no caller needs a bound from the deflate model. r2 ASAN+UBSAN pin 82286177; symbol +
   offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A10_walkS10c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require Import AU_A10_base.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** addw s8,s8,5 when rc + 5 wraps (2^31 - 5 <= rc < 2^31) *)
Lemma au10_addw5w : forall r, 2^31 - 5 <= r < 2^31 -> bv_swrap 32 (r mod 18446744073709551616 + 5) = r + 5 - 2^32.
Proof.
  intros r R. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with 2147483648. change (bv_modulus 32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.
Lemma au10_addw5w' : forall r, 2^31 - 5 <= r < 2^31 -> bv_swrap 32 (r + 5) = r + 5 - 2^32.
Proof.
  intros r R. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with 2147483648. change (bv_modulus 32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  (** the wrap case: the out-of-range branch, as au10_s10c's rc > 1 branch *)
  Lemma au10_s10c_w : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB pv rcz sho : Z) (w32 wop w368 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x18 x19 x20 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < pv -> pv + 112 <= 2^64 -> 2^31 - 5 <= rcz < 2^31 -> 0 <= sho < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (pv + 32) [C4 w32] -> LibA.ExecF.rng RNG (pv + 32) 4 ->
    LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    (forall m' (y10 y11 y12 : word), munch [(pv + 32, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (pv + 32) [C4 (wz 0)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 (wz (AU_A10_walkS10c.au10_res rcz)) w368 wop x23 (wz 1) x25 x26 x27 x28 x29 x30 x31)
                            F (wz P10_CLAMP) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz (pv + 32)) x11 (wz sho) x13 x14 x15 x16 x17
                              x18 x19 x20 w368 wop x23 (wz rcz) x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_J7) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB P0 PB RCR SHOR MI C32 R32 RIMG K.
    unfold P10_J7, P10_CLAMP in *.
    pose proof (munch_refl [(pv + 32, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* addw s8,s8,5 (wraps) ; li a1,6 ; sw zero,0(a0) ; bgeu a1,s8 (not taken: s8 is negative as an int, huge unsigned) *)
    zstep. rewrite ?(au10_addw5w rcz) by lia. rewrite ?(au10_addw5w' rcz) by lia. zstep. first [ zstep | au10_probe 110 ]. zstep.
    first [ brF_f B | au10_probe 111 ]. try clear B.
    (* j +0x30a8 ; li s4,1 ; j +0x34f0 ; li s8,1 ; j +0x35e4 *)
    do 5 zstep.
    replace (AU_A10_walkS10c.au10_res rcz) with 1 in K
      by (unfold AU_A10_walkS10c.au10_res; destruct (Z.eqb_spec rcz 0); destruct (Z.eqb_spec rcz 1); cbn; lia).
    first [ eapply K; eassumption | au10_probe 112 ].
  Qed.

  (** the rc map for every 32-bit rc: au10_s10c below 2^31 - 5, au10_s10c_w above *)
  Lemma au10_s10cA : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB pv rcz sho k : Z) (w32 wop w368 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x18 x19 x20 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < pv -> pv + 112 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= sho < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (pv + 32) [C4 w32] -> LibA.ExecF.rng RNG (pv + 32) 4 ->
    LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    (-5 <= rcz <= 1 ->
       u8ro psegs m (AU_A10_walkS10c.au10_rts rcz sho) [Z_to_bv 8 k] /\ LibA.ExecF.rng RNG (AU_A10_walkS10c.au10_rts rcz sho) 1 /\
       (k = 0 \/ (1 <= k <= 7 /\ (P10_RCMAP + 4 * (rcz + 5)) mod 8 + 3 < k)) /\
       (AU_A10_walkS10c.au10_rts rcz sho + 1 <= pv + 32 \/ pv + 36 <= AU_A10_walkS10c.au10_rts rcz sho)) ->
    (forall m' (y10 y11 y12 : word), munch [(pv + 32, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (pv + 32) [C4 (wz 0)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 (wz (AU_A10_walkS10c.au10_res rcz)) w368 wop x23 (wz 1) x25 x26 x27 x28 x29 x30 x31)
                            F (wz P10_CLAMP) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz (pv + 32)) x11 (wz sho) x13 x14 x15 x16 x17
                              x18 x19 x20 w368 wop x23 (wz rcz) x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_J7) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB P0 PB RCR SHOR MI C32 R32 RIMG KT K.
    destruct (Z_lt_dec rcz (2^31 - 5)) as [L|L].
    - eapply AU_A10_walkS10c.au10_s10c;
        [ exact SB0 | exact SBB | exact P0 | exact PB | lia | exact SHOR | exact MI | exact C32 | exact R32 | exact RIMG
        | exact KT | exact K ].
    - eapply au10_s10c_w;
        [ exact SB0 | exact SBB | exact P0 | exact PB | lia | exact SHOR | exact MI | exact C32 | exact R32 | exact RIMG
        | exact K ].
  Qed.
End Seg.
