(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import A_dkitF A_diStmtS A_dikitFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

Section Walk.
Context {rc : runConstT}.

Lemma adiA_enter_ok : adiA_enter.
Proof.
  unfold adiA_enter.
  intros RNG F fc sp lo pv Q m lv wb ml strat VER vk msg st zah zfh opq
    x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SZP MSG STR ZA ZA2 ZF ZO LR WR MR SR DB VR VB VSH VOK VKR RV RVS K.
  destruct (adi_ok_facts _ _ _ _ DB) as (MLR & STRR & DLR & DWR & W15 & W8).
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in GOT, SHV.
  unfold A_DI, A_DI_RA_S, DI_SIZE, adiA_frame, adi_strm in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, RVS, VSH. unfold SHB in SZP, RPVS, RVS, VSH, SHV.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 176)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVR : 0 <= Z.shiftr VER 3 + 2147450880 /\ Z.shiftr VER 3 + 2147450880 + 1 <= sp - 176)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SPA : Z.shiftr pv 3 + 2147450880 + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVA : Z.shiftr VER 3 + 2147450880 + 1 <= pv \/ pv + 112 <= Z.shiftr VER 3 + 2147450880)
    by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVV := Z.shiftr VER 3 + 2147450880) in *.
  assert (ESVV : id (SVV = Z.shiftr VER 3 + 2147450880)) by reflexivity. clearbody SVV.
  pose proof (munch_refl [(sp - 176, sp); (pv + 48, pv + 56)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.

  zstep. carve_frame 176%nat ST. apply adi_frame_split in FR. unfold adi_slots in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_f K0. clear K0.

  zstep. zstep. zstep. zstep. zstep.
  replace (Z.shiftr VER 3 + 2147450880) with SVV by (unfold id in ESVV; rewrite ESVV; reflexivity).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RDV : ov_read_bytes psegsAS mm (wa SVV) 1 = Some [Z_to_bv 8 vk])
      by (unfold u8ro in VSH; pose proof (bytes_at_read psegsAS mm SVV _ 0 1 VSH ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R);
    assert (RDB : ov_read_bytes psegsAS mm (wa VER) 1 = Some [Z_to_bv 8 49])
      by (pose proof (bytes_at_read psegsAS mm VER _ 0 1 VB ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R)
  end.
  zstep. rewrite (A_flag.sxb_small vk) by (destruct VOK as [?|[? ?]]; lia).

  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL0 : forall t1' t2' : word,
      evtF psegsAS RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -176)) x3 x4 (Z_to_bv 64 pv) t1' t2' x8 x9 (Z_to_bv 64 (-6)) (Z_to_bv 64 lv)
                 (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 VER) (Z_to_bv 64 112)
                 x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2147450880) x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAS.f_deflateInit2_ + 0x60)) fc None M0 (seg_rom psegsAS)))
  end.
  { intros t1' t2'.

    zstep. zstep. if_false. zstep. zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.

    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_false. zstep.

    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false.
    zstep. zstep. brF_t K2. clear K2.

    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false.
    zstep. zstep. brF_t K3. clear K3.

    zstep.

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (TAIL : forall (f : Z) (a7' : word), (f = 0 \/ f = 1) -> (Deflate.di_wb wb = 8 -> f = 1) ->
        evtF psegsAS RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp + -176)) x3 x4 (Z_to_bv 64 pv) (Z_to_bv 64 zfh) t2' (Z_to_bv 64 (pv + 48))
                   (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (-2)) (Z_to_bv 64 (Deflate.di_level lv)) (Z_to_bv 64 8)
                   (Z_to_bv 64 (Deflate.di_wb wb)) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 f) a7'
                   x18 (Z_to_bv 64 (SVP + 8)) x20 (Z_to_bv 64 (Deflate.di_wrap wb)) x22 x23 x24 x25
                   (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 6)) x28 x29 x30 x31)
              F (Z_to_bv 64 (AddrAS.f_deflateInit2_ + 0x140)) fc None M1 (seg_rom psegsAS)))
    end.
    { intros f a7' FV F8.

      zstep. zstep. brF_f K4. clear K4. zstep. zstep. if_false.

      zstep. rewrite swrap_id32 by lia. zstep. zstep. brF_f K5. clear K5.

      zstep. zstep. zstep. rewrite (land_m8 _ DWR). if_false.

      destruct (Z.eq_dec (Deflate.di_wb wb) 8) as [E8|E8];
      [ rewrite (F8 E8); zstep; zstep; zstep; zstep;
        replace (Z.b2z (0 <? Deflate.di_wb wb + -8)) with 0 by (rewrite E8; reflexivity); if_false
      | zstep; zstep; zstep; zstep;
        replace (Z.b2z (0 <? Deflate.di_wb wb + -8)) with 1
          by (destruct (Z.ltb_spec 0 (Deflate.di_wb wb + -8)); [reflexivity | lia]);
        destruct FV as [-> | ->]; if_false ].

      - sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep.
        sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
        zstep. zstep. zstep. rewrite ret_pc_even by lia.
        replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        replace (SVP + 6) with (Z.shiftr (pv + 48) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZP1 : shz0 psegsAS mm pv 112) by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP); assert (RT1 : rt_cellsA mm) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|]; intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia) end).
        eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1].
      - sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep.
        sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
        zstep. zstep. zstep. rewrite ret_pc_even by lia.
        replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        replace (SVP + 6) with (Z.shiftr (pv + 48) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZP1 : shz0 psegsAS mm pv 112) by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP); assert (RT1 : rt_cellsA mm) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|]; intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia) end).
        eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1].
      - sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep.
        sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
        zstep. zstep. zstep. rewrite ret_pc_even by lia.
        replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        replace (SVP + 6) with (Z.shiftr (pv + 48) 3 + 2147450880) by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZP1 : shz0 psegsAS mm pv 112) by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP); assert (RT1 : rt_cellsA mm) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|]; intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia) end).
        eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1]. }

    unfold Deflate.di_level, Deflate.di_wrap, Deflate.di_wb, ZIface.Z_DEFAULT_COMPRESSION in TAIL, DLR, DWR, W8.
    destruct (Z.eq_dec lv (-1)) as [->|L1].
    -
      zstep. if_false. zstep.
      rewrite Z.eqb_refl in TAIL, DLR. cbv beta iota in TAIL, DLR.
      destruct (Z_lt_le_dec wb 0) as [WN|WP].
      +
        zstep. brF_t K7. clear K7.
        zstep. zstep. brF_f K8. clear K8. zstep. zstep. zstep. rewrite negw_small by lia. zstep. zstep. brF_t K9. clear K9.
        rewrite (proj2 (Z.ltb_lt wb 0) WN) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
        eapply TAIL; [left; reflexivity | intros E; specialize (W8 E); lia].
      + zstep. brF_f K7. clear K7. zstep. zstep. zstep. zstep.
        destruct (Z_lt_le_dec 15 wb) as [WG|WL].
        *
          brF_f K8. clear K8. zstep. zstep. rewrite swrap_id32 by lia. zstep. zstep. zstep. brF_f K9. clear K9.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
          eapply TAIL; [left; reflexivity | intros E; specialize (W8 E); lia].
        *
          brF_t K8. clear K8. zstep. zstep. brF_f K9. clear K9.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
          eapply TAIL; [right; reflexivity | intros; reflexivity].
    - zstep. brF_t K6. clear K6.
      rewrite (proj2 (Z.eqb_neq lv (-1)) L1) in TAIL, DLR. cbv beta iota in TAIL, DLR.
      destruct (Z_lt_le_dec wb 0) as [WN|WP].
      + zstep. brF_t K7. clear K7.
        zstep. zstep. brF_f K8. clear K8. zstep. zstep. zstep. rewrite negw_small by lia. zstep. zstep. brF_t K9. clear K9.
        rewrite (proj2 (Z.ltb_lt wb 0) WN) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
        eapply TAIL; [left; reflexivity | intros E; specialize (W8 E); lia].
      + zstep. brF_f K7. clear K7. zstep. zstep. zstep. zstep.
        destruct (Z_lt_le_dec 15 wb) as [WG|WL].
        * brF_f K8. clear K8. zstep. zstep. rewrite swrap_id32 by lia. zstep. zstep. zstep. brF_f K9. clear K9.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
          eapply TAIL; [left; reflexivity | intros E; specialize (W8 E); lia].
        * brF_t K8. clear K8. zstep. zstep. brF_f K9. clear K9.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
          eapply TAIL; [right; reflexivity | intros; reflexivity]. }

  destruct VOK as [V0|(V1 & V2)].
  - subst vk. zstep. if_false. apply TAIL0.
  - zstep. brF_t K0. clear K0. zstep.
    zstep. replace (Z.land VER 7) with (VER mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z.mod_pos_bound VER 8 ltac:(lia)) as VM8.
    brF_t_by K0 ltac:(rewrite !signed_small64 in K0 by lia; lia). clear K0.
    apply TAIL0.
Qed.

End Walk.
