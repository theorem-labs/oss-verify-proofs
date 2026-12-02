(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateNewByteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A36_walk.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz := (Z_to_bv 64).

Section Read.
Context {rc:runConstT}.
Lemma read_descriptor (third:bool) (Q:machine_state->Prop) (RNG:footprint) (m:mem) (vA:Z) (v:vmc) (P:list byte) (FR:bvmap 5 word) (fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) :
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m':mem) (a0 a1 a2 a3:word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a0 a1 a2 a3
         (wz (Z.shiftr vA 3+SHB)) x15 x16 x17 x18 x19 (wz vA) (wz (if third then 3 else 1))
         (wz ((if third then SU_A36_walk.fd_src3 else SU_A36_walk.fd_src1) (u8_val v P))) x23 x24 x25 x26
         (wz SHB) x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x4ed0))) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (vA+16)) x11 (wz (Z.shiftr (vA+16) 3+SHB))
      (wz (mv_frame_end v)) (wz (Z.shiftr vA 3+SHB)) x15 x16 x17 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26
      (wz SHB) x28 x29 x30 x31) FR (if third then wz (addr! (AddrAS.f_dsl_step+0x455c)) else wz (addr! (AddrAS.f_dsl_step+0x868)))
      fc None m (seg_rom psegsAS)).
Proof.
    intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.


    destruct third; cbn beta iota in K |- *.
    all: vsh vA 16 SV ESV; shz_rd SZV' 2; zstep; zstep; brlit.
    all: pose proof (munch_refl [(vA+16,vA+24)] m) as MU; pose proof (wmono_refl psegsAS m) as WM.
    all: vat_open V; do 3 zstep.
    all: destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    all: try (match goal with eof_bound : mv_frame_end ?c <= mv_pc ?c |- _ =>
      first [brF_t eof;clear eof;zstep;end_of_input v P K V PB MI MU WM N81 SZV' ESV SV r LAST EPB SZU
            |brF_f eof;clear eof;do 3 zstep;end_of_input v P K V PB MI MU WM N81 SZV' ESV SV r LAST EPB SZU]
      end).
    all: first [brF_t live|brF_f live];clear live.
    all: assert (cursor:u8_pc v=mv_pc v+1) by (unfold u8_pc;rewrite (proj2 (Z.ltb_lt _ _) LT);reflexivity).
    all: replace (Z.shiftr vA 3+SHB) with SV by (unfold id in ESV;lia);
      shz_rd SZV' 0;fix0;do 2 zstep;brlit;do 2 zstep;brlit;do 6 zstep;
      u8_opnd v r LAST EPB SZU NB NBR SPB;zstep.
    all: assert (value:u8_val v P=zbyte_at P (mv_pc v)) by (unfold u8_val;rewrite (proj2 (Z.ltb_lt _ _) LT);reflexivity);
      rewrite value,cursor in K;destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & member & byte);
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v+mv_pc v)) PB member ltac:(lia) eq_refl) as read;
      pose proof (bv_unsigned_in_range 8 b) as BR; change (0<=bv_unsigned b<256) in BR;
      rewrite byte in K; unfold id in ESV;subst SV.
    all: first [destruct (Z.eqb_spec ks 0) as [K0|KN];[subst ks;zstep;brlit|partial_shadow v ks AOK]].
    1-2: do 4 zstep.
    3-4: do 7 zstep.
    all: match goal with |- context [Some (wz (bv_swrap 32 (?x+?y)))] =>
      lazymatch type of K with context [wz (?f (bv_unsigned ?operand))] =>
        replace (bv_swrap 32 (x+y)) with (f (bv_unsigned operand)) by (unfold SU_A36_walk.fd_src1, SU_A36_walk.fd_src3;clear -BR;generalize dependent (bv_unsigned operand);intros val bound;SU_A36_walk.byte_eq val bound)
      end end;u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
Qed.
End Read.
