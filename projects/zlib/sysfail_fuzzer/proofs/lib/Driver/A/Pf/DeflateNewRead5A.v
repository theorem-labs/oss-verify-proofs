(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateNewByteA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz := (Z_to_bv 64).

Section Read.
Context {rc:runConstT}.
Lemma read (Q:machine_state->Prop) (RNG:footprint) (m:mem) (vA:Z) (v:vmc) (P:list byte) (FR:bvmap 5 word) (fc:bv 32) (bs:Z) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x28 x29 x30 x31:word) :
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0<=bs<8 ->
    (forall (m':mem) (y10 y11 y12 y13 y14 y15:word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 y14 y15 x16 x17 x18 x19 (wz (vA)) x21 x22 x23 x24 x25 (wz (if u8_val v P mod 3 =? 0 then bs+8 else if u8_val v P mod 3 =? 1 then -8-bs else bs+24)) (wz (SHB)) x28 x29 x30 x31 ) FR (wz ((addr! (AddrAS.f_dsl_step + 0x3810)))) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (vA+16)) x11 (wz (Z.shiftr (vA+16) 3+SHB)) (wz (mv_frame_end v)) x14 x15 x16 x17 x18 x19 (wz (vA)) x21 x22 x23 x24 x25 (wz (bs)) (wz (SHB)) x28 x29 x30 x31 ) FR (wz ((addr! (AddrAS.f_dsl_step + 0x3788)))) fc None m (seg_rom psegsAS)).
Proof.
    intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS BS K.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.

    vsh vA 16 SV ESV. shz_rd SZV' 2. zstep. zstep. brlit.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.

    do 2 zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      next_byte vA v P K SV ESV SZV' PB r LAST EPB SZU NB NBR SPB.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brlit.
        do 8 zstep. modk_fixS b BR 3. zstep. zstep.
        destruct (Z.eqb_spec (bv_unsigned b mod 3) 1) as [B1|B1].
        * brF_t B2. do 3 zstep. rewrite B1 in K;cbn [Z.eqb] in K. replace (wz (18446744073709551608-bs)) with (wz (-8-bs)) by (apply bv_eq;rewrite !Z_to_bv_unsigned;change ((-8-bs) mod (2^64)=(18446744073709551608-bs) mod (2^64));replace (18446744073709551608-bs) with ((-8-bs)+1*2^64) by lia;rewrite Z.mod_add by lia;reflexivity). u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
        * brF_f B2. zstep. destruct (Z.eqb_spec (bv_unsigned b mod 3) 0) as [B0|B0].
          -- brF_f B3. zstep. try rewrite B0 in K. u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
          -- brF_t B3. do 2 zstep. try rewrite (proj2 (Z.eqb_neq _ 0) B0),(proj2 (Z.eqb_neq _ 1) B1) in K. u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
      + partial_shadow v ks AOK.
        do 8 zstep. modk_fixS b BR 3. zstep. zstep.
        destruct (Z.eqb_spec (bv_unsigned b mod 3) 1) as [B1|B1].
        * brF_t B2. do 3 zstep. rewrite B1 in K;cbn [Z.eqb] in K. replace (wz (18446744073709551608-bs)) with (wz (-8-bs)) by (apply bv_eq;rewrite !Z_to_bv_unsigned;change ((-8-bs) mod (2^64)=(18446744073709551608-bs) mod (2^64));replace (18446744073709551608-bs) with ((-8-bs)+1*2^64) by lia;rewrite Z.mod_add by lia;reflexivity). u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
        * brF_f B2. zstep. destruct (Z.eqb_spec (bv_unsigned b mod 3) 0) as [B0|B0].
          -- brF_f B3. zstep. try rewrite B0 in K. u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
          -- brF_t B3. do 2 zstep. try rewrite (proj2 (Z.eqb_neq _ 0) B0),(proj2 (Z.eqb_neq _ 1) B1) in K. u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
    - brF_t K2. clear K2. zstep.
      end_of_input v P K V PB MI MU WM N81 SZV' ESV SV r LAST EPB SZU.
  Qed.
End Read.
