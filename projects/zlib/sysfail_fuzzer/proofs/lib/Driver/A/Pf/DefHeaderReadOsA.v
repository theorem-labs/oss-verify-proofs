(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateNewByteA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz := (Z_to_bv 64).

Section Read.
Context {rc:runConstT}.
Lemma read (Q:machine_state->Prop) (RNG:footprint) (m:mem) (vA:Z) (v:vmc) (P:list byte) (FR:bvmap 5 word) (fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) :
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m':mem) (y11 y15:word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (vA+16)) y11 (wz (Z.shiftr vA 3+SHB+2)) (wz (mv_frame_end v)) (wz (u8_val v P)) y15 x16 x17 x18 x19 (wz (vA)) x21 x22 x23 x24 x25 x26 (wz (SHB)) x28 x29 x30 x31 ) FR (wz ((addr! (AddrAS.f_dsl_step + 0x547c)))) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (vA)) x21 x22 x23 x24 x25 x26 (wz (SHB)) x28 x29 x30 x31 ) FR (wz ((addr! (AddrAS.f_dsl_step + 0x53f4)))) fc None m (seg_rom psegsAS)).
Proof.
    intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.

    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV' 2. zstep. zstep. brlit.

    zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV' 4. zstep. zstep. brlit.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.

    do 3 zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      next_byte vA v P K SV ESV SZV' PB r LAST EPB SZU NB NBR SPB.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brlit.
        do 2 zstep.
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
      + assert (valid:1<=ks<=7) by (destruct AOK as [z|[k r0]];lia).
        rewrite (sxb_small ks) by lia. zstep. brF_t out. try clear out.
        do 2 zstep. rewrite (lts_land7 (mv_prog v+mv_pc v) ks) by (destruct AOK as [z|[k r0]];lia). try brlit.
        do 2 zstep.
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
    - brF_t K2. clear K2. zstep.
      end_of_input v P K V PB MI MU WM N81 SZV' ESV SV r LAST EPB SZU.
  Qed.
End Read.
