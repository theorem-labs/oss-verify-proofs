(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateNewByteA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz := (Z_to_bv 64).

Section Read.
Context {rc:runConstT}.
Lemma read (Q:machine_state->Prop) (RNG:footprint) (m:mem) (vA:Z) (v:vmc) (P:list byte) (FR:bvmap 5 word) (fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) :
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (mv_pc v<mv_frame_end v -> forall (m':mem) (y11 y12 y13 y14 y15 y30:word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR (wz (addr! (AddrAS.f_dsl_step + 0x2dbc))) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) y11 y12 y13 y14 y15 x16 x17 x18 x19 (wz vA) x21 x22 (wz (u8_val v P mod 5)) x24 x25 x26 (wz SHB) x28 x29 y30 x31) FR (wz AddrAS.f_dsl_flag) fc None m' (seg_rom psegsAS))) ->
    (mv_frame_end v<=mv_pc v -> forall (m':mem) (y11 y12 y13 y14 y15 y30:word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR (wz (addr! (AddrAS.f_dsl_step + 0x2f0c))) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) y11 y12 y13 y14 y15 x16 x17 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 y30 x31) FR (wz AddrAS.f_dsl_flag) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (vA+16)) x11 (wz (Z.shiftr (vA+16) 3+SHB)) (wz (mv_frame_end v)) x14 x15 x16 x17 x18 x19 (wz (vA)) x21 x22 x23 x24 x25 x26 (wz (SHB)) x28 x29 x30 x31 ) FR (wz ((addr! (AddrAS.f_dsl_step + 0x2d40)))) fc None m (seg_rom psegsAS)).
Proof.
    intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K1 K0.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.

    vsh vA 16 SV ESV. shz_rd SZV' 2. zstep. zstep. brlit.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.

    do 2 zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2. specialize (K1 LT).
      next_byte vA v P K1 SV ESV SZV' PB r LAST EPB SZU NB NBR SPB.
      destruct (Z.eqb_spec ks 0) as [KS|KN].
      + subst ks. zstep. brlit.
        do 9 zstep.
       match goal with |- context [wz (bv_swrap 32 ?e)] =>
        replace (bv_swrap 32 e) with (bv_unsigned b mod 5) by
         (clear -BR;generalize dependent (bv_unsigned b);intros bb Hb;ASegKitA.byte_eq20 bb Hb) end.
        u8_close K1 V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
      + partial_shadow v ks AOK.
        do 9 zstep.
       match goal with |- context [wz (bv_swrap 32 ?e)] =>
        replace (bv_swrap 32 e) with (bv_unsigned b mod 5) by
         (clear -BR;generalize dependent (bv_unsigned b);intros bb Hb;ASegKitA.byte_eq20 bb Hb) end.
        u8_close K1 V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
    - brF_t K2. clear K2. specialize (K0 GE). do 2 zstep.
      assert (EPC : set_pc v (u8_pc v)=v) by (unfold u8_pc;rewrite (proj2 (Z.ltb_ge _ _) GE);destruct v;reflexivity).
      rewrite EPC in K0. unfold id in ESV;subst SV. u8_close K0 V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
  Qed.
End Read.
