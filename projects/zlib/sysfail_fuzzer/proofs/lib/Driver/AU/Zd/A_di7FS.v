(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_diStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_dikitFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_dibStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

Lemma adi_bad_facts : forall level wb ml st0, Deflate.di_bad level 8 wb ml st0 = true ->
  wb < -15 \/ ~ (0 <= st0 <= 4) \/ ~ (0 <= Deflate.di_level level <= 9) \/ ~ (1 <= ml <= 9)
  \/ ~ (8 <= Deflate.di_wb wb <= 15) \/ (Deflate.di_wb wb = 8 /\ Deflate.di_wrap wb <> 1).
Proof.
  intros level wb ml st0 H. unfold Deflate.di_bad, Deflate.di_chk, ZIface.MAX_MEM_LEVEL, ZIface.Z_FIXED,
    ZIface.Z_DEFLATED in H.

  repeat rewrite Bool.orb_true_iff in H.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end.
  all: repeat match goal with
         | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H as [H ?Ha]
         | H : negb _ = true |- _ => apply negb_true_iff in H
         | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
         | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
         | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
         end.
  all: lia.
Qed.

Lemma wrap10_bad : forall ml, - 2 ^ 31 <= ml < 2 ^ 31 -> ~ (1 <= ml <= 9) ->
  bv_ltu (Z_to_bv 64 (bv_swrap 32 (ml mod 2 ^ 64 + -10))) (Z_to_bv 64 (-9)) = false -> False.
Proof.
  intros ml MR MBAD K5. zify_cond K5.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus in *; try change (2 ^ Z.of_N 32) with 4294967296 in *;
  Z.div_mod_to_equations; lia.
Qed.

Lemma w8_bad : forall w, 0 <= w < 2 ^ 31 -> ~ (8 <= w <= 15) ->
  negb (bv_eqb (Z_to_bv 64 ((w ≫ 3) ≪ 3)) (Z_to_bv 64 8)) = false -> False.
Proof.
  intros w WRG WBAD K6. zify_cond K6.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 in K6 by lia; change (2 ^ 3) with 8 in K6;
  Z.div_mod_to_equations; lia.
Qed.
Lemma wrap10_ok : forall ml, 1 <= ml <= 9 ->
  bv_ltu (Z_to_bv 64 (ml mod 2 ^ 64 + -10)) (Z_to_bv 64 (-9)) = true -> False.
Proof. intros ml MOK K5. zify_cond K5. Z.div_mod_to_equations; lia. Qed.
Lemma wrap10_ok2 : forall ml, 1 <= ml <= 9 ->
  bv_ltu (Z_to_bv 64 (ml + -10)) (Z_to_bv 64 (-9)) = true -> False.
Proof. intros ml MOK K5. zify_cond K5. Z.div_mod_to_equations; lia. Qed.

Lemma land_m8_gen : forall w, 0 <= w < 2 ^ 64 -> Z.land w 18446744073709551608 = Z.shiftl (Z.shiftr w 3) 3.
Proof.
  intros w H.
  replace 18446744073709551608 with (Z.land (Z.ones 64) (Z.lnot (Z.ones 3))) by reflexivity.
  rewrite Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land. apply Z.ldiff_ones_r. lia.
Qed.

Section Walk.
Context {rc : runConstT}.

Lemma adiA_bad_ok : adiA_bad.
Proof.
  unfold adiA_bad.
  intros RNG F fc sp lo pv Q m lv wb ml strat VER vk msg st zah zfh opq
    x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SZP MSG STR ZA ZF ZO LR WR MR SR DB VR VB VSH VOK VKR RV RVS K.
  pose proof (adi_bad_facts _ _ _ _ DB) as BADF. clear DB.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).

  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7.
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold A_DI, adiA_frame, adi_strm in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, RVS, VSH. unfold SHB in SZP, RPVS, RVS, VSH, SHV.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 176)
    by (clear - PVR SPL; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVR : 0 <= Z.shiftr VER 3 + 2147450880 /\ Z.shiftr VER 3 + 2147450880 + 1 <= sp - 176)
    by (clear - VR SPL; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SPA : Z.shiftr pv 3 + 2147450880 + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + 2147450880)
    by (clear - PVR PVM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVA : Z.shiftr VER 3 + 2147450880 + 1 <= pv \/ pv + 112 <= Z.shiftr VER 3 + 2147450880)
    by (clear - VR PVR PVM PI; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVV := Z.shiftr VER 3 + 2147450880) in *.
  assert (ESVV : id (SVV = Z.shiftr VER 3 + 2147450880)) by reflexivity. clearbody SVV.
  pose proof (munch_refl [(sp - 176, sp); (pv + 48, pv + 56)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

  zstep. carve_frame 176%nat ST. apply adi_frame_split in FR. unfold adi_slots in FR.

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. brF_f K0. clear K0.

  zstep. zstep. zstep. zstep. zstep.
  replace (Z.shiftr VER 3 + 2147450880) with SVV by (unfold id in ESVV; rewrite ESVV; reflexivity).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RDV : ov_read_bytes psegsAUS mm (wa SVV) 1 = Some [Z_to_bv 8 vk])
      by (unfold u8ro in VSH; pose proof (bytes_at_read psegsAUS mm SVV _ 0 1 VSH ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R);
    assert (RDB : ov_read_bytes psegsAUS mm (wa VER) 1 = Some [Z_to_bv 8 49])
      by (pose proof (bytes_at_read psegsAUS mm VER _ 0 1 VB ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R)
  end.
  zstep. rewrite (A_flag.sxb_small vk) by (destruct VOK as [?|[? ?]]; lia).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL0 : forall t1' t2' : word,
      evtF psegsAUS RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -176)) x3 x4 (Z_to_bv 64 pv) t1' t2' x8 x9 (Z_to_bv 64 (-6)) (Z_to_bv 64 lv)
                 (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 VER) (Z_to_bv 64 112)
                 x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2147450880) x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateInit2_ + 0x60)) fc None M0 (seg_rom psegsAUS)))
  end.
  { intros t1' t2'.

    zstep. zstep. if_false. zstep. zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.

    zstep. zstep. brF_f KTa. clear KTa.

    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_false. zstep.

    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false.
    zstep. zstep. brF_t K2. clear K2.

    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false.
    zstep. zstep. brF_t K3. clear K3.

    zstep.

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (TAILE : forall (t1'' a1' a2' a3' a4' a5' a6' a7' s6' : word),
        evtF psegsAUS RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp + -176)) x3 x4 (Z_to_bv 64 pv) t1'' t2' (Z_to_bv 64 (pv + 48))
                   (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (-2)) a1' a2' a3' a4' a5' a6' a7'
                   x18 x19 x20 x21 s6' x23 (Z_to_bv 64 (SVP + 8)) x25 (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 6))
                   x28 x29 x30 x31)
              F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateInit2_ + 0x658)) fc None M1 (seg_rom psegsAUS)))
    end.
    { intros t1'' a1' a2' a3' a4' a5' a6' a7' s6'.
      do 14 zstep. release_frame FR ST sp. zstep. apply evtF_done.
      try (match goal with |- context [Z_to_bv 64 (?a + 176)] => replace (a + 176) with sp by lia end).
      lazymatch goal with |- Q (MS _ _ _ _ _ ?mm _) =>
        assert (SZP1 : shz0 psegsAUS mm pv 112)
          by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
              change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
        assert (RT1 : rt_cellsA mm)
          by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
              intros xx Hxx; cbn [outside]; repeat split; try exact I; lia)
      end.
      eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact ZS | exact SZP1]. }

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (TAILC : forall (lvp w f wr : Z) (a7' : word), (f = 0 \/ f = 1) -> -2^31 <= lvp < 2^31 -> 0 <= w < 2^31 ->
        ~ (0 <= lvp <= 9 /\ 1 <= ml <= 9 /\ 8 <= w <= 15 /\ (w = 8 -> f = 1)) ->
        evtF psegsAUS RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp + -176)) x3 x4 (Z_to_bv 64 pv) (Z_to_bv 64 zfh) t2' (Z_to_bv 64 (pv + 48))
                   (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (-2)) (Z_to_bv 64 lvp) (Z_to_bv 64 8)
                   (Z_to_bv 64 w) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 f) a7'
                   x18 x19 x20 x21 (Z_to_bv 64 wr) x23 (Z_to_bv 64 (SVP + 8)) x25
                   (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 6)) x28 x29 x30 x31)
              F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateInit2_ + 0x148)) fc None M1 (seg_rom psegsAUS)))
    end.
    { intros lvp w f wr a7' FV LPR WRG NOK.

      zstep. zstep.
      assert (LD : (0 <= lvp <= 9) \/ ~ (0 <= lvp <= 9)) by lia.
      destruct LD as [LOK|LBAD].
      2: { brF_t_by K4 ltac:(clear - K4 LBAD LPR; destruct (Z_lt_le_dec lvp 0); Z.div_mod_to_equations; lia). clear K4. apply TAILE. }
      brF_f K4. clear K4. zstep. zstep. if_false.

      zstep.
      assert (MD : (1 <= ml <= 9) \/ ~ (1 <= ml <= 9)) by lia.
      destruct MD as [MOK|MBAD].
      2: {
           zstep. zstep.
           lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
             destruct c eqn:K5; [ | exfalso; exact (wrap10_bad ml MR MBAD K5) ] end.
           clear K5. apply TAILE. }
      rewrite swrap_id32 by lia. zstep. zstep. lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
        destruct c eqn:K5; [ exfalso; exact (wrap10_ok ml MOK K5) | ] end. clear K5.

      zstep. zstep. zstep.
      assert (WD : (8 <= w <= 15) \/ ~ (8 <= w <= 15)) by lia.
      destruct WD as [WOK|WBAD].
      2: { rewrite (land_m8_gen w ltac:(lia)).
           lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
             destruct c eqn:K6; [ | exfalso; exact (w8_bad w WRG WBAD K6) ] end.
           clear K6. apply TAILE. }
      rewrite (land_m8 _ WOK). if_false.

      destruct (Z.eq_dec w 8) as [E8|E8].
      - destruct FV as [F0|F1].
        + subst f. zstep. zstep. zstep.
          replace (Z.b2z (0 <? w + -8)) with 0 by (rewrite E8; reflexivity).
          zstep. brF_f KW. clear KW. zstep. zstep. if_true. apply TAILE.
        + exfalso. apply NOK. repeat split; lia.
      - exfalso. apply NOK. repeat split; try lia. }

    unfold Deflate.di_level, Deflate.di_wrap, Deflate.di_wb, ZIface.Z_DEFAULT_COMPRESSION in BADF.
    destruct (Z.eq_dec lv (-1)) as [->|L1].
    -
      zstep. if_false. zstep.
      rewrite Z.eqb_refl in BADF. cbv beta iota in BADF.
      destruct (Z_lt_le_dec wb 0) as [WN|WP].
      +
        zstep. brF_t K7. clear K7. zstep. zstep.
        assert (WD : wb < -15 \/ -15 <= wb) by lia.
        destruct WD as [WB|WB].
        { brF_t_by K8 ltac:(clear - K8 WB WR; Z.div_mod_to_equations; lia). clear K8. apply TAILE. }
        brF_f_by K8 ltac:(clear - K8 WB WN WR; Z.div_mod_to_equations; lia). clear K8.

        zstep. zstep. zstep. rewrite negw_small by lia. zstep. zstep.
        rewrite (proj2 (Z.ltb_lt wb 0) WN) in BADF. cbv beta iota in BADF.
        assert (SD : (0 <= strat <= 4) \/ ~ (0 <= strat <= 4)) by lia.
        destruct SD as [SOK|SBAD].
        *
          brF_t K9. clear K9. eapply TAILC; [left; reflexivity | lia | lia | ].
          intros (A1 & A2 & A3 & A4). destruct BADF as [B1|[B1|[B1|[B1|[B1|[B1 B2]]]]]]; [lia | lia | lia | lia | lia | specialize (A4 B1); lia].
        *
          brF_f_by K9 ltac:(clear - K9 SBAD SR; Z.div_mod_to_equations; lia). clear K9. zstep. apply TAILE.
      +
        zstep. brF_f K7. clear K7. zstep. zstep. zstep. zstep.
        destruct (Z_lt_le_dec 15 wb) as [WG|WL].
        *
          brF_f K8. clear K8. zstep. zstep. rewrite swrap_id32 by lia. zstep. zstep. zstep.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in BADF. cbv beta iota in BADF.
          assert (SD : (0 <= strat <= 4) \/ ~ (0 <= strat <= 4)) by lia.
          destruct SD as [SOK|SBAD].
          -- brF_f K9. clear K9. eapply TAILC; [left; reflexivity | lia | lia | ].
             intros (A1 & A2 & A3 & A4). destruct BADF as [B1|[B1|[B1|[B1|[B1|[B1 B2]]]]]]; [lia | lia | lia | lia | lia | specialize (A4 B1); lia].
          -- brF_t_by K9 ltac:(clear - K9 SBAD SR; Z.div_mod_to_equations; lia). clear K9. apply TAILE.
        *
          brF_t K8. clear K8. zstep. zstep.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in BADF. cbv beta iota in BADF.
          assert (SD : (0 <= strat <= 4) \/ ~ (0 <= strat <= 4)) by lia.
          destruct SD as [SOK|SBAD].
          -- brF_f K9. clear K9. eapply TAILC; [right; reflexivity | lia | lia | ].
             intros (A1 & A2 & A3 & A4). destruct BADF as [B1|[B1|[B1|[B1|[B1|[B1 B2]]]]]]; [lia | lia | lia | lia | lia | specialize (A4 B1); lia].
          -- brF_t_by K9 ltac:(clear - K9 SBAD SR; Z.div_mod_to_equations; lia). clear K9. apply TAILE.
    - zstep. brF_t K6. clear K6.
      rewrite (proj2 (Z.eqb_neq lv (-1)) L1) in BADF. cbv beta iota in BADF.
      destruct (Z_lt_le_dec wb 0) as [WN|WP].
      + zstep. brF_t K7. clear K7. zstep. zstep.
        assert (WD : wb < -15 \/ -15 <= wb) by lia.
        destruct WD as [WB|WB].
        { brF_t_by K8 ltac:(clear - K8 WB WR; Z.div_mod_to_equations; lia). clear K8. apply TAILE. }
        brF_f_by K8 ltac:(clear - K8 WB WN WR; Z.div_mod_to_equations; lia). clear K8.
        zstep. zstep. zstep. rewrite negw_small by lia. zstep. zstep.
        rewrite (proj2 (Z.ltb_lt wb 0) WN) in BADF. cbv beta iota in BADF.
        assert (SD : (0 <= strat <= 4) \/ ~ (0 <= strat <= 4)) by lia.
        destruct SD as [SOK|SBAD].
        * brF_t K9. clear K9. eapply TAILC; [left; reflexivity | lia | lia | ].
          intros (A1 & A2 & A3 & A4). destruct BADF as [B1|[B1|[B1|[B1|[B1|[B1 B2]]]]]]; [lia | lia | lia | lia | lia | specialize (A4 B1); lia].
        * brF_f_by K9 ltac:(clear - K9 SBAD SR; Z.div_mod_to_equations; lia). clear K9. zstep. apply TAILE.
      + zstep. brF_f K7. clear K7. zstep. zstep. zstep. zstep.
        destruct (Z_lt_le_dec 15 wb) as [WG|WL].
        * brF_f K8. clear K8. zstep. zstep. rewrite swrap_id32 by lia. zstep. zstep. zstep.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in BADF. cbv beta iota in BADF.
          assert (SD : (0 <= strat <= 4) \/ ~ (0 <= strat <= 4)) by lia.
          destruct SD as [SOK|SBAD].
          -- brF_f K9. clear K9. eapply TAILC; [left; reflexivity | lia | lia | ].
             intros (A1 & A2 & A3 & A4). destruct BADF as [B1|[B1|[B1|[B1|[B1|[B1 B2]]]]]]; [lia | lia | lia | lia | lia | specialize (A4 B1); lia].
          -- brF_t_by K9 ltac:(clear - K9 SBAD SR; Z.div_mod_to_equations; lia). clear K9. apply TAILE.
        * brF_t K8. clear K8. zstep. zstep.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in BADF. cbv beta iota in BADF.
          assert (SD : (0 <= strat <= 4) \/ ~ (0 <= strat <= 4)) by lia.
          destruct SD as [SOK|SBAD].
          -- brF_f K9. clear K9. eapply TAILC; [right; reflexivity | lia | lia | ].
             intros (A1 & A2 & A3 & A4). destruct BADF as [B1|[B1|[B1|[B1|[B1|[B1 B2]]]]]]; [lia | lia | lia | lia | lia | specialize (A4 B1); lia].
          -- brF_t_by K9 ltac:(clear - K9 SBAD SR; Z.div_mod_to_equations; lia). clear K9. apply TAILE. }

  destruct VOK as [V0|(V1 & V2)].
  - subst vk. zstep. if_false. apply TAIL0.
  - zstep. brF_t K0. clear K0. zstep.
    zstep. replace (Z.land VER 7) with (VER mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z.mod_pos_bound VER 8 ltac:(lia)) as VM8.
    brF_t_by K0 ltac:(rewrite !signed_small64 in K0 by lia; lia). clear K0.
    apply TAIL0.
Qed.

End Walk.
