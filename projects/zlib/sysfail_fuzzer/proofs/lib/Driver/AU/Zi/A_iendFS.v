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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_updwinFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iendStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma shb_off : forall B X a k, B mod 8 = 0 -> 0 <= B -> X = Z.shiftr B 3 + 2147450880 -> 0 <= k ->
  B + 8 * k <= a < B + 8 * k + 8 -> Z.shiftr a 3 + 2147450880 = X + k.
Proof.
  intros B X a k HB B0 EX K0 HA. subst X. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

Lemma mode_chk : forall mode, 16180 <= mode <= 16211 ->
  bv_swrap 32 (bv_unsigned (sx32 (Z_to_bv 64 mode)) + 18446744073709535436) = mode - 16180.
Proof.
  intros mode H. unfold sx32. rewrite (unsigned_lit mode) by lia. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  ZBridge.mlia.
Qed.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

Section Walk.
Context {rc : runConstT}.

Lemma aieA_zfs_ok : aieA_zfs.
Proof.
  unfold aieA_zfs.
  intros RNG F fc sp lo pv S Q m jk x1 x8 x9 x18 x19 x20 x21
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR WS SZP K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_IE_RA_S, aieA_frame in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  unfold shz0 in SZP. rewrite (nshz_al (pv + 56) 32) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (32 / 8)) with 4%nat in SZP.
  unfold shadow_of in SZP, RPVS |- *. unfold SHB in SZP, RPVS |- *.
  assert (SPS : 0 <= Z.shiftr (pv + 56) 3 + 2147450880 /\ Z.shiftr (pv + 56) 3 + 2147450880 + 4 <= sp - 64)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SPA : Z.shiftr (pv + 56) 3 + 2147450880 + 4 <= pv + 56 \/ pv + 88 <= Z.shiftr (pv + 56) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr (pv + 56) 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr (pv + 56) 3 + 2147450880)) by reflexivity. clearbody SVP.
  pose proof (munch_refl [(pv + 56, pv + 64)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

  replace SVP with (SVP + 0) by lia. sh_rd SZP 0.
  zstep. zstep. if_false.
  zstep. zstep. zstep.

  do 8 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  assert (SZP1 : shz0 psegsAUS m0 (pv + 56) 32)
    by (unfold shz0; rewrite (nshz_al (pv + 56) 32) by (Z.div_mod_to_equations; lia); change (Z.to_nat (32 / 8)) with 4%nat;
        unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP).
  match goal with |- context [Z_to_bv 64 (?a + 64)] => replace (a + 64) with sp by lia end.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact WS | exact SZP1].
Qed.

Lemma aieA_zfw_ok : aieA_zfw.
Proof.
  unfold aieA_zfw.
  intros RNG F fc sp lo pv S Q m zah zfh opq
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP MI ZS SZP ZF ZF2 ZO K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA) as _.
  unfold A_IE_RA_W, A_IE_RA_S, aie_strm in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  unfold shz0 in SZP. rewrite (nshz_al (pv + 56) 32) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (32 / 8)) with 4%nat in SZP.
  unfold shadow_of in SZP, RPVS |- *. unfold SHB in SZP, RPVS |- *.
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr (pv + 56) 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr (pv + 56) 3 + 2147450880)) by reflexivity. clearbody SVP.

  sh_atx ESVP SVP (pv + 56) (pv + 72) 2. sh_rd SZP 2. zstep. zstep. if_false.

  zstep. zstep. sh_atx ESVP SVP (pv + 56) (pv + 80) 3. sh_rd SZP 3. zstep. zstep. if_false.

  replace SVP with (SVP + 0) by lia. sh_rd SZP 0. zstep. zstep. if_false.

  zstep. zstep. zstep. zstep.
  rewrite ret_pc_even by lia.
  rewrite ?Z.add_0_r.
  replace (SVP + 2) with (Z.shiftr (pv + 72) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off (pv + 56)); [lia | lia | exact E' | lia | lia]).
  unfold id in ESVP. rewrite ESVP.
  eapply K.
Qed.

Lemma aieA_enterW_ok : aieA_enterW.
Proof.
  unfold aieA_enterW.
  intros RNG F fc sp lo pv S Q m zah zfh opq mode W
    x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SC WC SZP SZS ZA ZF ZF2 ZO MR WR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold A_IE, A_IE_RA_W, aieA_frame, aie_strm, IE_HEAD, IE_SYNC in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  unfold shz0 in SZP, SZS. rewrite (nshz_al (pv + 56) 32) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 96) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (32 / 8)) with 4%nat in SZP. change (Z.to_nat (96 / 8)) with 12%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHV |- *.
  assert (SPS : 0 <= Z.shiftr (pv + 56) 3 + 2147450880 /\ Z.shiftr (pv + 56) 3 + 2147450880 + 4 <= sp - 64)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 12 <= sp - 64)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 12)) = 12) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr (pv + 56) 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr (pv + 56) 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 96 <= 2 ^ 47) by (clear - S0 SM; lia).

  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.

  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  zstep. carve_frame 64%nat ST. do 2 zstep. do 2 zstep. do 2 zstep. zstep.
  zstep. zstep. brF_f K0. clear K0.
  zstep. zstep. brF_f KA. clear KA.

  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP (pv + 56) (pv + 64) 1. sh_rd SZP 1.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.

  zstep. zstep. zstep. sh_atx ESVP SVP (pv + 56) (pv + 72) 2. sh_rd SZP 2.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.

  zstep. zstep. zstep. replace (Z.shiftr (pv + 56) 3 + 2147450880) with (SVP + 0)
    by (unfold id in ESVP; rewrite ESVP; lia). sh_rd SZP 0.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.

  zstep. zstep. brF_f KB. clear KB.

  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (mode_chk mode) by lia. brF_f K5. clear K5.

  zstep. zstep. if_false. zstep.

  zstep. brF_f KC. clear KC. zstep. zstep. brF_f KD. clear KD.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 88) 11. sh_rd SZS 11.
  zstep. zstep. if_false. zstep. zstep.

  zstep. brF_f K6. clear K6. zstep. zstep. if_false.
  zstep. zstep. sh_atx ESVP SVP (pv + 56) (pv + 80) 3. sh_rd SZP 3. zstep. zstep. if_false.

  zstep. zstep. zstep.
  rewrite ret_pc_even by lia.

  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegsAUS mm (pv + 56) 32)
      by (unfold shz0; rewrite (nshz_al (pv + 56) 32) by (Z.div_mod_to_equations; lia); change (Z.to_nat (32 / 8)) with 4%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZS1 : shz0 psegsAUS mm S 96)
      by (unfold shz0; rewrite (nshz_al S 96) by (Z.div_mod_to_equations; lia); change (Z.to_nat (96 / 8)) with 12%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    pose proof (rt_cellsA_munch _ _ m mm RT MU ltac:(lia)) as RT1
  end.
  replace (SVP + 2) with (Z.shiftr (pv + 72) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off (pv + 56)); [lia | lia | exact E' | lia | lia]).
  rewrite ?Z.add_0_r. unfold id in ESVP. rewrite ESVP.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SC | exact WC
            | exact SZP1 | exact SZS1].
Qed.

Lemma aieA_enter0_ok : aieA_enter0.
Proof.
  unfold aieA_enter0.
  intros RNG F fc sp lo pv S Q m zah zfh opq mode
    x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SC WC SZP SZS ZA ZF ZF2 ZO MR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold A_IE, A_IE_RA_S, aieA_frame, aie_strm, IE_HEAD, IE_SYNC in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  unfold shz0 in SZP, SZS. rewrite (nshz_al (pv + 56) 32) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 96) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (32 / 8)) with 4%nat in SZP. change (Z.to_nat (96 / 8)) with 12%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHV |- *.
  assert (SPS : 0 <= Z.shiftr (pv + 56) 3 + 2147450880 /\ Z.shiftr (pv + 56) 3 + 2147450880 + 4 <= sp - 64)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 12 <= sp - 64)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 12)) = 12) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr (pv + 56) 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr (pv + 56) 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 96 <= 2 ^ 47) by (clear - S0 SM; lia).

  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.

  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  zstep. carve_frame 64%nat ST. do 2 zstep. do 2 zstep. do 2 zstep. zstep.
  zstep. zstep. brF_f K0. clear K0.
  zstep. zstep. brF_f KA. clear KA.
  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP (pv + 56) (pv + 64) 1. sh_rd SZP 1.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  zstep. zstep. zstep. sh_atx ESVP SVP (pv + 56) (pv + 72) 2. sh_rd SZP 2.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  zstep. zstep. zstep. replace (Z.shiftr (pv + 56) 3 + 2147450880) with (SVP + 0)
    by (unfold id in ESVP; rewrite ESVP; lia). sh_rd SZP 0.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.

  zstep. zstep. brF_f KB. clear KB.
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (mode_chk mode) by lia. brF_f K5. clear K5.
  zstep. zstep. if_false. zstep.

  zstep. brF_f KC. clear KC. zstep. zstep. brF_f KD. clear KD.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 88) 11. sh_rd SZS 11.
  zstep. zstep. if_false. zstep. zstep.

  zstep. brF_t K6. clear K6.

  zstep. zstep. if_false.
  zstep. zstep. sh_atx ESVP SVP (pv + 56) (pv + 80) 3. sh_rd SZP 3. zstep. zstep. if_false.
  zstep. zstep. if_false.

  zstep. zstep. zstep. zstep.
  rewrite ret_pc_even by lia.

  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegsAUS mm (pv + 56) 32)
      by (unfold shz0; rewrite (nshz_al (pv + 56) 32) by (Z.div_mod_to_equations; lia); change (Z.to_nat (32 / 8)) with 4%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZS1 : shz0 psegsAUS mm S 96)
      by (unfold shz0; rewrite (nshz_al S 96) by (Z.div_mod_to_equations; lia); change (Z.to_nat (96 / 8)) with 12%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    pose proof (rt_cellsA_munch _ _ m mm RT MU ltac:(lia)) as RT1
  end.
  replace (SVP + 2) with (Z.shiftr (pv + 72) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off (pv + 56)); [lia | lia | exact E' | lia | lia]).
  rewrite ?Z.add_0_r. unfold id in ESVP. rewrite ESVP.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SC | exact WC
            | exact SZP1 | exact SZS1].
Qed.

End Walk.
