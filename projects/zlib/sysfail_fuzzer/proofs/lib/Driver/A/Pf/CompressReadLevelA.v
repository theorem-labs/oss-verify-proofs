(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CompressCallerA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Section Operand.
  Context {rc : runConstT}.
  Variables (Q : machine_state -> Prop) (RNG : footprint) (vA dlc : Z) (v : vmc) (P : list byte).
  Variables (FR : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x22 x23 x24 x26 x28 x29 x30 x31 : word.

  Local Definition operand_state m pc ra a0 a1 a2 a3 level :=
    MS (mkR ra x2 x3 x4 x5 x6 x7 x8 x9 a0 a1 a2 a3 x14 x15 x16 x17 x18 x19
            (wz vA) (wz dlc) x22 x23 level (wz CompressCallerA.output_base) x26 (wz SHB) x28 x29 x30 x31)
       FR (wz pc) fc None m (seg_rom psegsAS).

  Lemma read_level m x10 x11 x12 x13 :
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall m' y11 y12 y13,
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (operand_state m' AddrAS.f_dsl_flag (wz (addr! (AddrAS.f_dsl_step + 0x40dc)))
         (wz vA) y11 y12 y13 (wz (u8_val v P mod 11 - 1)))) ->
    evtF psegsAS RNG Q (operand_state m (addr! (AddrAS.f_dsl_step + 0x4014)) x1 x10 x11 x12 x13 x24).
  Proof.
    intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold operand_state in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.
     
    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV' 2. zstep. zstep. brlit.
     
    zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV' 4. zstep. zstep. brlit.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
     
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
       
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV' 0. fix0. zstep. zstep. brlit. zstep. zstep. brlit.
       
      assert (preserve_shadow : forall m1, munch [(vA + 16, vA + 24)] m m1 ->
        u8ro psegsAS m1 SPB (shz_bytes (mv_prog v) (mv_prog_len v) r)).
      { intros m1 agree. eapply u8ro_transport; [exact SZU|exact agree|].
        cbn [disjoint_from]. rewrite HNB. split; [destruct SVR as [[_ before]|[_ after]]; first [left; lia | right; lia] | exact I]. }
      zstep. zstep. zstep. zstep. zstep. zstep.
      try clear SZU. pose proof (preserve_shadow _ MU) as SZU.
      u8_opnd v r LAST EPB SZU NB NBR SPB.
       
      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC1 in K.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite ZB in K. unfold id in ESV. subst SV.
       
      assert (SLOW : ks = 0 \/ ks <> 0) by lia.
      

      destruct SLOW as [K0|KN];
        [ subst ks; zstep; brlit
        | assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
          rewrite (sxb_small ks) by lia;
          zstep; brF_f K3; clear K3;
          zstep; zstep; zstep;
          rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia);
          brlit; zstep ].
      all: zstep; eapply CompressCallerA.level_from_byte; [exact BR | intros y11 y12].
      all: u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
    - brF_t K2. clear K2.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 11 - 1) with (-1) in K.
      unfold id in ESV. subst SV. eapply CompressCallerA.default_level.
      u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
  Qed.
End Operand.
