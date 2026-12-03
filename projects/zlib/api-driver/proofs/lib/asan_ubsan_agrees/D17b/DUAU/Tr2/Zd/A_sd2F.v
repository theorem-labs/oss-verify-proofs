From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dikitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_new E X B k := match goal with |- context [Z.shiftr ?a 3 + 2147450880] => sh_atx E X B a k end.
Local Ltac sh_back E X B a k :=
  replace (X + k) with (Z.shiftr a 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac disj := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.
Local Ltac bad_tail FR ST K MU WM RT sp :=
  zstep; do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done;
  try (match goal with |- context [Z_to_bv 64 (?a + 288)] => replace (a + 288) with sp by lia end);
  lazymatch goal with |- _ (MS _ _ _ _ _ ?mm _) =>
    let RT1 := fresh "RT1" in
    assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mm)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; cbn [outside]; repeat split; try exact I; lia);
    eapply K; [exact MU | exact WM | assumption | exact RT1 | exact ST]
  end.

Lemma zx32_fitS : forall w, 0 <= w < 2 ^ 32 -> zx32 (Z_to_bv 64 w) = Z_to_bv 64 w.
Proof. intros w Hw. unfold zx32. rewrite (unsigned_lit w) by lia. rewrite (Z.mod_small w) by lia. reflexivity. Qed.

Lemma asd_lxor_ones : forall a, 0 <= a < 2 ^ 64 -> Z.lxor a 18446744073709551615 = 18446744073709551615 - a.
Proof.
  intros a Ha.
  assert (E : 18446744073709551615 - a = Z.lnot a mod 2 ^ 64).
  { unfold Z.lnot. change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations. lia. }
  rewrite E. rewrite <- (Z.mod_small a (2 ^ 64)) at 1 by lia.
  change 18446744073709551615 with (Z.ones 64).
  apply Z.bits_inj'. intros k Hk. rewrite Z.lxor_spec.
  destruct (Z_lt_le_dec k 64) as [LK|GK].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.ones_spec_low by lia. rewrite Z.lnot_spec by lia.
    destruct (Z.testbit a k); reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. rewrite Z.ones_spec_high by lia. reflexivity.
Qed.

Section Walk.
Context {rc : runConstT}.

Lemma asdA_enter1_ok : asdA_enter1.
Proof using .
  unfold asdA_enter1.
  intros RNG F fc sp lo pv S Q m za zf dp dl adl
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS ZAD SC SW SL SZP SZS ZA ZF DPR DLR ADR K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  eapply asd_head; [exact GEO0 | exact FP0 | exact ST | exact MI | exact RT | exact ZS | exact SC | exact SZP | exact SZS
                   | exact ZA | exact ZF | left; reflexivity | ].
  intros m0 jA t0 a7 MU WM MI0 RT0 ST0 FR ZS0 SC0 SZP0 SZS0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (ZAD0 : rw_cells psegs m0 (pv + 96) [C8 (Z_to_bv 64 adl)])
    by (eapply rw_cells_transport; [exact ZAD | exact MU | exact WM | disj]).
  assert (SW0 : rw_cells psegs m0 (S + 48) [C4 (Z_to_bv 64 1)])
    by (eapply rw_cells_transport; [exact SW | exact MU | exact WM | disj]).
  assert (SL0 : rw_cells psegs m0 (S + 180) [C4 (Z_to_bv 64 0)])
    by (eapply rw_cells_transport; [exact SL | exact MU | exact WM | disj]).
  clear ZAD SW SL ZS SC SZP SZS.
  unfold A_SD_RA_ADL, asd_strm, asdA_frame in *.
  unfold shz0 in SZP0, SZS0. rewrite (nshz_al pv 112) in SZP0 by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS0 by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP0. change (Z.to_nat (5968 / 8)) with 746%nat in SZS0.
  unfold shadow_of in SZP0, SZS0, RPVS, RSS, K |- *. unfold SHB in SZP0, SZS0, RPVS, RSS, K |- *.
  assert (SPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  sh_atx ESVP SVP pv (pv + 56) 7.
  zstep. brF_f K5. clear K5.
  sh_rd SZP0 7. zstep. zstep. if_false. zstep.
  zstep. brF_f KTa. clear KTa. zstep. zstep. brF_f KTb. clear KTb.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS0 6. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 1) by lia. zstep. zstep. if_false.
  zstep. zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS0 1. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 42) by lia. zstep. zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS0 22. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep.
  zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 96) 12. sh_rd SZP0 12. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  sh_back ESVP SVP pv (pv + 96) 12. sh_back ESVS SVS S (S + 48) 6. sh_back ESVS SVS S (S + 180) 22.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegs mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
          change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP0);
    assert (SZS1 : shz0 psegs mm S 5968)
      by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia);
          change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS0);
    assert (RT1 : rt_cellsA mm)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; cbn [outside]; repeat split; try exact I; lia)
  end.
  eapply K; [exact MU | exact WM | exact MI0 | exact RT1 | exact ST0 | exact FR | exact ZS0 | exact ZAD0 | exact SC0
            | exact SW0 | exact SL0 | exact SZP1 | exact SZS1].
Qed.

  Lemma asd2F_tailw :
    forall (RNG : footprint)
      (F : bvmap 5 word)
      (fc : bv 32)
      (sp : Z)
      (lo : Z)
      (pv : Z)
      (S : Z)
      (Q : machine_state -> Prop)
      (m : mem)
      (za : Z)
      (zf : Z)
      (st : Z)
      (dp : Z)
      (dl : Z)
      (wr : Z)
      (wsz : Z)
      (nxt : Z)
      (avl : Z)
      (bs : Z)
      (ss : Z)
      (x1 : word)
      (x3 : word)
      (x4 : word)
      (x5 : word)
      (x6 : word)
      (x7 : word)
      (x8 : word)
      (x9 : word)
      (x13 : word)
      (x14 : word)
      (x15 : word)
      (x16 : word)
      (x17 : word)
      (x18 : word)
      (x19 : word)
      (x20 : word)
      (x21 : word)
      (x22 : word)
      (x23 : word)
      (x24 : word)
      (x25 : word)
      (x26 : word)
      (x27 : word)
      (x28 : word)
      (x29 : word)
      (x30 : word)
      (x31 : word)
      (LO : lo + 288 <= sp)
      (SP16 : sp mod 16 = 0)
      (SPH : sp <= 2 ^ 47)
      (SPL : 17594333495296 <= sp - 288)
      (PV0 : 0 < pv)
      (PV8 : pv mod 8 = 0)
      (PVM : 0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47)
      (PVA : pv + 112 <= lo \/ sp <= pv)
      (S0 : 0 < S)
      (S8 : S mod 8 = 0)
      (SM : 0 <= S /\ S + 5968 <= 2147450880 \/ 17594333495296 <= S /\ S + 5968 <= 2 ^ 47)
      (SA : S + 5968 <= lo \/ sp <= S)
      (PS : pv + 112 <= S \/ S + 5968 <= pv)
      (SI : (AddrAU.seg3_hi + 0x0) <= S)
      (PI : (AddrAU.seg3_hi + 0x0) <= pv)
      (LI : (AddrAU.seg3_hi + 0x0) <= lo)
      (RIMG : rng RNG 65536 ((AddrAU.seg3_hi + 0x0) - 65536))
      (RSTK : rng RNG (sp - 288) 288)
      (RPV : rng RNG pv 112)
      (SVP : Z)
      (RPVS : rng RNG SVP 14)
      (RS : rng RNG S 5968)
      (SVS : Z)
      (RSS : rng RNG SVS 746)
      (ST : stk psegs m lo sp)
      (MI : mem_inv psegs m)
      (RT : rt_cellsA m)
      (ZA : 0 < za < 2 ^ 64)
      (ZF : 0 < zf < 2 ^ 64)
      (SOK : drk_status_ok st)
      (DPR : 0 < dp < 2 ^ 64)
      (DLR : 0 <= dl < 2 ^ 31)
      (WRR : - 2 ^ 31 <= wr < 2 ^ 31)
      (W1 : id (wr <> 1))
      (WSR : 0 < wsz < 2 ^ 31)
      (NXR : 0 <= nxt < 2 ^ 64)
      (AVR : - 2 ^ 31 <= avl < 2 ^ 31)
      (DPDL : dp + dl < 2 ^ 64)
      (NCL : id (dl < wsz \/ wr <> 0))
      (BSR : 0 <= bs < 2 ^ 64)
      (SSR : 0 <= ss < 2 ^ 32)
      (BSE : id (wr = 0 -> bs = ss))
      (K : forall (m' : mem) (jA j40 j64 jB : list byte) (t0 t1 a2 a4 a5 a6 a7 : word), munch [(sp - 288, sp); (pv, pv + 12); (S + 48, S + 52)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 288) -> rw_cells psegs m' (sp - 288) [CB 32 jA; C8 (Z_to_bv 64 nxt); CB 8 j40; C8 (Z_to_bv 64 avl); C8 (Z_to_bv 64 ((pv + 8) ≫ 3 + 2147450880)); CB 8 j64; C8 (Z_to_bv 64 (S + 152)); C8 (Z_to_bv 64 ((S + 48) ≫ 3 + 2147450880)); C8 (Z_to_bv 64 wr); C8 (Z_to_bv 64 (S + 48)); C8 (Z_to_bv 64 ((S + 5932) ≫ 3)); C8 (Z_to_bv 64 (S + 5932)); CB 40 jB; C8 (Z_to_bv 64 pv); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 (S + 172)); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] -> rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] -> rw_cells psegs m' pv [C8 (Z_to_bv 64 (asd_dp dp dl wsz)); C4 (Z_to_bv 64 (asd_dl dl wsz))] -> rw_cells psegs m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegs m' (S + 48) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 wsz)] -> rw_cells psegs m' (S + 152) [C8 (Z_to_bv 64 bs)] -> rw_cells psegs m' (S + 172) [C4 (Z_to_bv 64 ss)] -> rw_cells psegs m' (S + 180) [C4 (Z_to_bv 64 0)] -> shz0 psegs m' pv 112 -> shz0 psegs m' S 5968 -> evtF psegs RNG Q (MS (mkR (Z_to_bv 64 ((AddrAU.f_deflateSetDictionary + 0x0) + 1080)) (Z_to_bv 64 (sp - 288)) x3 x4 t0 t1 x7 (Z_to_bv 64 (pv + 8)) x9 (Z_to_bv 64 S) (Z_to_bv 64 (asd_dp dp dl wsz)) a2 (Z_to_bv 64 (asd_dl dl wsz)) a4 a5 a6 a7 (Z_to_bv 64 (S + 172)) (Z_to_bv 64 SVP) x20 x21 (Z_to_bv 64 2147450880) (Z_to_bv 64 wr) x24 (Z_to_bv 64 (S + 180)) (Z_to_bv 64 ((S + 180) ≫ 3 + 2147450880)) (Z_to_bv 64 (S + 152)) x28 x29 x30 x31) F (Z_to_bv 64 (AddrAU.f_fill_window + 0x0)) fc None m' (seg_rom psegs)))
      (GEO0 : asdA_geo sp lo pv S)
      (FP0 : asdA_fp RNG sp pv S)
      (m0 : mem)
      (jA : list byte)
      (t0 : word)
      (a7 : word)
      (m1 : mem)
      (m2 : mem)
      (m4 : mem)
      (WM : wmono psegs m m4)
      (MI0 : mem_inv psegs m4)
      (RT0 : rt_cellsA m0)
      (ST0 : stk psegs m4 lo (sp - 288))
      (ZS0 : rw_cells psegs m4 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)])
      (SC0 : rw_cells psegs m4 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)])
      (SZP0 : u8ro psegs m4 SVP (repeat (Z_to_bv 8 0) 14))
      (SZS0 : u8ro psegs m4 SVS (repeat (Z_to_bv 8 0) 746))
      (S7 : Z.land S 7 = 0)
      (LO0 : 0 <= lo)
      (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47)
      (SR : 0 < S /\ S + 5968 <= 2 ^ 47)
      (ZPV0 : rw_cells psegs m4 pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)])
      (SWZ0 : rw_cells psegs m4 (S + 80) [C4 (Z_to_bv 64 wsz)])
      (SBS0 : rw_cells psegs m4 (S + 152) [C8 (Z_to_bv 64 bs)])
      (SSS0 : rw_cells psegs m4 (S + 172) [C4 (Z_to_bv 64 ss)])
      (SL0 : rw_cells psegs m4 (S + 180) [C4 (Z_to_bv 64 0)])
      (MU : munch [(sp - 288, sp); (pv, pv + 12); (S + 48, S + 52)] m m4)
      (SPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
      (SSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
      (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14)
      (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746)
      (ESVP : id (SVP = pv ≫ 3 + 2147450880))
      (ESVS : id (SVS = S ≫ 3 + 2147450880))
      (RD : ov_read_bytes psegs m0 (wa (SVP + 7)) 1 = Some [Z_to_bv 8 0])
      (RD0 : ov_read_bytes psegs m0 (wa (SVS + 6)) 1 = Some [Z_to_bv 8 0])
      (RD1 : ov_read_bytes psegs m0 (wa (SVS + 22)) 1 = Some [Z_to_bv 8 0])
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (RD2 : ov_read_bytes psegs m1 (wa (SVS + 6)) 1 = Some [Z_to_bv 8 0])
      (SW0 : rw_cells psegs m4 (S + 48) [C4 (Z_to_bv 64 0)])
      (RD3 : ov_read_bytes psegs m2 (wa (SVS + 10)) 1 = Some [Z_to_bv 8 0])
      (FR : rw_cells psegs m4 (sp - 288) [CB 72 (firstn 72 (firstn 80 (firstn 96 (firstn 160 jA)))); C8 (Z_to_bv 64 (S + 152)); C8 (Z_to_bv 64 (SVS + 6)); C8 (Z_to_bv 64 wr); C8 (Z_to_bv 64 (S + 48)); C8 (Z_to_bv 64 ((S + 5932) ≫ 3)); C8 (Z_to_bv 64 (S + 5932)); CB 40 (skipn 16 (skipn 104 (firstn 160 jA))); C8 (Z_to_bv 64 pv); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 (S + 172)); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
      (d1 : Z)
      (d2 : Z)
      (a2' : word)
      (a4'' : word)
      (E1 : d1 = asd_dp dp dl wsz)
      (E2 : d2 = asd_dl dl wsz),
    evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 (sp - 288)) x3 x4 (Z_to_bv 64 (SVS + 6)) (Z_to_bv 64 S) x7 (Z_to_bv 64 (SVS + 10)) x9 (Z_to_bv 64 pv) (Z_to_bv 64 d1) a2' (Z_to_bv 64 d2) a4'' a5' (Z_to_bv 64 (SVP + 7)) (Z_to_bv 64 (S + 48)) (Z_to_bv 64 (S + 172)) (Z_to_bv 64 (S + 80)) x20 x21 (Z_to_bv 64 2147450880) (Z_to_bv 64 wr) x24 (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (SVS + 22)) (Z_to_bv 64 (S + 152)) x28 x29 x30 x31) F (Z_to_bv 64 ((AddrAU.f_deflateSetDictionary + 0x0) + 1008)) fc None m4 (seg_rom psegs)).
  Proof using .
    intros RNG F fc sp lo pv S Q m za zf st dp dl wr wsz nxt avl bs ss x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS ST MI RT ZA ZF SOK DPR DLR WRR W1 WSR NXR AVR DPDL NCL BSR SSR BSE K GEO0 FP0 m0 jA t0 a7 m1 m2 m4 WM MI0 RT0 ST0 ZS0 SC0 SZP0 SZS0 S7 LO0 PVR SR ZPV0 SWZ0 SBS0 SSS0 SL0 MU SPB SSB HN14 HN744 ESVP ESVS RD RD0 RD1 a3' a4' a5' RD2 SW0 RD3 FR d1 d2 a2' a4'' E1 E2.
      assert (D1R : 0 < d1 < 2 ^ 64) by (subst d1; unfold asd_dp; destruct (Z.leb_spec wsz dl); lia).
      assert (D2R : 0 <= d2 < 2 ^ 31) by (subst d2; unfold asd_dl; destruct (Z.leb_spec wsz dl); lia).
      zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 8) 1. zstep. sh_rd SZP0 1. zstep. sx0. zstep. if_false.
      zstep. zstep. replace (Z.shiftr pv 3 + 2147450880) with (SVP + 0) by (unfold id in ESVP; rewrite ESVP; lia).
      sh_rd SZP0 0. zstep. zstep. if_false.
      zstep. zstep. zstep. rewrite (sx32_small avl) by lia. zstep. zstep. zstep. zstep. zstep.
      replace (SVP + 1) with (Z.shiftr (pv + 8) 3 + 2147450880) in FR
        by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
      replace (SVS + 6) with (Z.shiftr (S + 48) 3 + 2147450880) in FR
        by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
      replace (SVP + 0) with (Z.shiftr pv 3 + 2147450880) by (unfold id in ESVP; rewrite ESVP; lia).
      sh_back ESVS SVS S (S + 180) 22.
      subst d1 d2.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
        assert (SZP1 : shz0 psegs mm pv 112)
          by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
              change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP0);
        assert (SZS1 : shz0 psegs mm S 5968)
          by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia);
              change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS0);
        assert (RT1 : rt_cellsA mm)
          by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
              intros xx Hxx; cbn [outside]; repeat split; try exact I; lia)
      end.
      eapply K; [exact MU | exact WM | exact MI0 | exact RT1 | exact ST0 | exact FR | exact ZS0 | exact ZPV0 | exact SC0
                | exact SW0 | exact SWZ0 | exact SBS0 | exact SSS0 | exact SL0 | exact SZP1 | exact SZS1].
  Qed.

  Lemma asd2F_common :
    forall (RNG : footprint)
      (F : bvmap 5 word)
      (fc : bv 32)
      (sp : Z)
      (lo : Z)
      (pv : Z)
      (S : Z)
      (Q : machine_state -> Prop)
      (m : mem)
      (za : Z)
      (zf : Z)
      (st : Z)
      (dp : Z)
      (dl : Z)
      (wr : Z)
      (wsz : Z)
      (nxt : Z)
      (avl : Z)
      (bs : Z)
      (ss : Z)
      (x1 : word)
      (x3 : word)
      (x4 : word)
      (x5 : word)
      (x6 : word)
      (x7 : word)
      (x8 : word)
      (x9 : word)
      (x13 : word)
      (x14 : word)
      (x15 : word)
      (x16 : word)
      (x17 : word)
      (x18 : word)
      (x19 : word)
      (x20 : word)
      (x21 : word)
      (x22 : word)
      (x23 : word)
      (x24 : word)
      (x25 : word)
      (x26 : word)
      (x27 : word)
      (x28 : word)
      (x29 : word)
      (x30 : word)
      (x31 : word)
      (LO : lo + 288 <= sp)
      (SP16 : sp mod 16 = 0)
      (SPH : sp <= 2 ^ 47)
      (SPL : 17594333495296 <= sp - 288)
      (PV0 : 0 < pv)
      (PV8 : pv mod 8 = 0)
      (PVM : 0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47)
      (PVA : pv + 112 <= lo \/ sp <= pv)
      (S0 : 0 < S)
      (S8 : S mod 8 = 0)
      (SM : 0 <= S /\ S + 5968 <= 2147450880 \/ 17594333495296 <= S /\ S + 5968 <= 2 ^ 47)
      (SA : S + 5968 <= lo \/ sp <= S)
      (PS : pv + 112 <= S \/ S + 5968 <= pv)
      (SI : (AddrAU.seg3_hi + 0x0) <= S)
      (PI : (AddrAU.seg3_hi + 0x0) <= pv)
      (LI : (AddrAU.seg3_hi + 0x0) <= lo)
      (RIMG : rng RNG 65536 ((AddrAU.seg3_hi + 0x0) - 65536))
      (RSTK : rng RNG (sp - 288) 288)
      (RPV : rng RNG pv 112)
      (SVP : Z)
      (RPVS : rng RNG SVP 14)
      (RS : rng RNG S 5968)
      (SVS : Z)
      (RSS : rng RNG SVS 746)
      (ST : stk psegs m lo sp)
      (MI : mem_inv psegs m)
      (RT : rt_cellsA m)
      (ZA : 0 < za < 2 ^ 64)
      (ZF : 0 < zf < 2 ^ 64)
      (SOK : drk_status_ok st)
      (DPR : 0 < dp < 2 ^ 64)
      (DLR : 0 <= dl < 2 ^ 31)
      (WRR : - 2 ^ 31 <= wr < 2 ^ 31)
      (W1 : id (wr <> 1))
      (WSR : 0 < wsz < 2 ^ 31)
      (NXR : 0 <= nxt < 2 ^ 64)
      (AVR : - 2 ^ 31 <= avl < 2 ^ 31)
      (DPDL : dp + dl < 2 ^ 64)
      (NCL : id (dl < wsz \/ wr <> 0))
      (BSR : 0 <= bs < 2 ^ 64)
      (SSR : 0 <= ss < 2 ^ 32)
      (BSE : id (wr = 0 -> bs = ss))
      (K : forall (m' : mem) (jA j40 j64 jB : list byte) (t0 t1 a2 a4 a5 a6 a7 : word), munch [(sp - 288, sp); (pv, pv + 12); (S + 48, S + 52)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 288) -> rw_cells psegs m' (sp - 288) [CB 32 jA; C8 (Z_to_bv 64 nxt); CB 8 j40; C8 (Z_to_bv 64 avl); C8 (Z_to_bv 64 ((pv + 8) ≫ 3 + 2147450880)); CB 8 j64; C8 (Z_to_bv 64 (S + 152)); C8 (Z_to_bv 64 ((S + 48) ≫ 3 + 2147450880)); C8 (Z_to_bv 64 wr); C8 (Z_to_bv 64 (S + 48)); C8 (Z_to_bv 64 ((S + 5932) ≫ 3)); C8 (Z_to_bv 64 (S + 5932)); CB 40 jB; C8 (Z_to_bv 64 pv); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 (S + 172)); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] -> rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] -> rw_cells psegs m' pv [C8 (Z_to_bv 64 (asd_dp dp dl wsz)); C4 (Z_to_bv 64 (asd_dl dl wsz))] -> rw_cells psegs m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegs m' (S + 48) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 wsz)] -> rw_cells psegs m' (S + 152) [C8 (Z_to_bv 64 bs)] -> rw_cells psegs m' (S + 172) [C4 (Z_to_bv 64 ss)] -> rw_cells psegs m' (S + 180) [C4 (Z_to_bv 64 0)] -> shz0 psegs m' pv 112 -> shz0 psegs m' S 5968 -> evtF psegs RNG Q (MS (mkR (Z_to_bv 64 ((AddrAU.f_deflateSetDictionary + 0x0) + 1080)) (Z_to_bv 64 (sp - 288)) x3 x4 t0 t1 x7 (Z_to_bv 64 (pv + 8)) x9 (Z_to_bv 64 S) (Z_to_bv 64 (asd_dp dp dl wsz)) a2 (Z_to_bv 64 (asd_dl dl wsz)) a4 a5 a6 a7 (Z_to_bv 64 (S + 172)) (Z_to_bv 64 SVP) x20 x21 (Z_to_bv 64 2147450880) (Z_to_bv 64 wr) x24 (Z_to_bv 64 (S + 180)) (Z_to_bv 64 ((S + 180) ≫ 3 + 2147450880)) (Z_to_bv 64 (S + 152)) x28 x29 x30 x31) F (Z_to_bv 64 (AddrAU.f_fill_window + 0x0)) fc None m' (seg_rom psegs)))
      (GEO0 : asdA_geo sp lo pv S)
      (FP0 : asdA_fp RNG sp pv S)
      (m0 : mem)
      (jA : list byte)
      (t0 : word)
      (a7 : word)
      (m1 : mem)
      (WM : wmono psegs m m1)
      (MI0 : mem_inv psegs m1)
      (RT0 : rt_cellsA m0)
      (ST0 : stk psegs m1 lo (sp - 288))
      (ZS0 : rw_cells psegs m1 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)])
      (SC0 : rw_cells psegs m1 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)])
      (SZP0 : u8ro psegs m1 SVP (repeat (Z_to_bv 8 0) 14))
      (SZS0 : u8ro psegs m1 SVS (repeat (Z_to_bv 8 0) 746))
      (S7 : Z.land S 7 = 0)
      (LO0 : 0 <= lo)
      (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47)
      (SR : 0 < S /\ S + 5968 <= 2 ^ 47)
      (ZPV0 : rw_cells psegs m1 pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)])
      (SW0 : rw_cells psegs m1 (S + 48) [C4 (Z_to_bv 64 wr)])
      (SWZ0 : rw_cells psegs m1 (S + 80) [C4 (Z_to_bv 64 wsz)])
      (SBS0 : rw_cells psegs m1 (S + 152) [C8 (Z_to_bv 64 bs)])
      (SSS0 : rw_cells psegs m1 (S + 172) [C4 (Z_to_bv 64 ss)])
      (SL0 : rw_cells psegs m1 (S + 180) [C4 (Z_to_bv 64 0)])
      (MU : munch [(sp - 288, sp); (pv, pv + 12); (S + 48, S + 52)] m m1)
      (SPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
      (SSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
      (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14)
      (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746)
      (ESVP : id (SVP = pv ≫ 3 + 2147450880))
      (ESVS : id (SVS = S ≫ 3 + 2147450880))
      (RD : ov_read_bytes psegs m0 (wa (SVP + 7)) 1 = Some [Z_to_bv 8 0])
      (RD0 : ov_read_bytes psegs m0 (wa (SVS + 6)) 1 = Some [Z_to_bv 8 0])
      (RD1 : ov_read_bytes psegs m0 (wa (SVS + 22)) 1 = Some [Z_to_bv 8 0])
      (FR : rw_cells psegs m1 (sp - 288) [CB 160 (firstn 160 jA); C8 (Z_to_bv 64 pv); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 (S + 172)); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
      (a3' : word)
      (a4' : word)
      (a5' : word),
    evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 (sp - 288)) x3 x4 (Z_to_bv 64 (SVS + 6)) (Z_to_bv 64 S) x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) a3' a4' a5' (Z_to_bv 64 (SVP + 7)) (Z_to_bv 64 (S + 48)) (Z_to_bv 64 (S + 172)) x19 x20 x21 (Z_to_bv 64 2147450880) (Z_to_bv 64 wr) x24 (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (SVS + 22)) (Z_to_bv 64 (S + 152)) x28 x29 x30 x31) F (Z_to_bv 64 ((AddrAU.f_deflateSetDictionary + 0x0) + 632)) fc None m1 (seg_rom psegs)).
  Proof using .
    intros RNG F fc sp lo pv S Q m za zf st dp dl wr wsz nxt avl bs ss x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS ST MI RT ZA ZF SOK DPR DLR WRR W1 WSR NXR AVR DPDL NCL BSR SSR BSE K GEO0 FP0 m0 jA t0 a7 m1 WM MI0 RT0 ST0 ZS0 SC0 SZP0 SZS0 S7 LO0 PVR SR ZPV0 SW0 SWZ0 SBS0 SSS0 SL0 MU SPB SSB HN14 HN744 ESVP ESVS RD RD0 RD1 FR a3' a4' a5'.
    zstep. zstep. sh_rd SZS0 6. zstep. sx0. zstep. if_false. zstep.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS0 10. zstep. sx0. zstep. if_false.
    zstep. rewrite (sx32_small wsz) by lia.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (TAILW : forall (d1 d2 : Z) (a2' a4'' : word), d1 = asd_dp dp dl wsz -> d2 = asd_dl dl wsz ->
        evtF psegs RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp - 288)) x3 x4 (Z_to_bv 64 (SVS + 6)) (Z_to_bv 64 S) x7 (Z_to_bv 64 (SVS + 10)) x9
                   (Z_to_bv 64 pv) (Z_to_bv 64 d1) a2' (Z_to_bv 64 d2) a4'' a5' (Z_to_bv 64 (SVP + 7)) (Z_to_bv 64 (S + 48))
                   (Z_to_bv 64 (S + 172)) (Z_to_bv 64 (S + 80)) x20 x21 (Z_to_bv 64 2147450880) (Z_to_bv 64 wr) x24
                   (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (SVS + 22)) (Z_to_bv 64 (S + 152)) x28 x29 x30 x31)
              F (Z_to_bv 64 (AddrAU.f_deflateSetDictionary + 0x3f0)) fc None M1 (seg_rom psegs)))
    end.
    { intros d1 d2 a2' a4'' E1 E2.
        exact (asd2F_tailw RNG F fc sp lo pv S Q m za zf st dp dl wr wsz nxt avl bs ss x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS ST MI RT ZA ZF SOK DPR DLR WRR W1 WSR NXR AVR DPDL NCL BSR SSR BSE K GEO0 FP0 m0 jA t0 a7 m1 m2 m4 WM MI0 RT0 ST0 ZS0 SC0 SZP0 SZS0 S7 LO0 PVR SR ZPV0 SWZ0 SBS0 SSS0 SL0 MU SPB SSB HN14 HN744 ESVP ESVS RD RD0 RD1 a3' a4' a5' RD2 SW0 RD3 FR d1 d2 a2' a4'' E1 E2).
    }
    destruct (Z_lt_le_dec dl wsz) as [LT|GE].
    -
      brF_f K9. clear K9. zstep. zstep.
      eapply TAILW; unfold asd_dp, asd_dl; destruct (Z.leb_spec wsz dl); lia.
    -
      brF_t K9. clear K9.
      assert (WN0 : wr <> 0) by (clear - NCL GE; unfold id in NCL; lia).
      zstep. brF_t K10. clear K10.
      sh_rd SZS0 10. zstep. sx0. zstep. if_false.
      zstep. rewrite (sx32_small wsz) by lia. zstep. rewrite swrap32_id by lia. zstep. zstep.
      rewrite (Z.mod_small (dl - wsz) 4294967296) by lia.
      zstep. rewrite (asd_lxor_ones dp) by lia.
      zstep. brF_f K11. clear K11. zstep.
      eapply TAILW; unfold asd_dp, asd_dl; destruct (Z.leb_spec wsz dl); lia.
  Qed.

Lemma asdA_enter0n_ok : asdA_enter0n.
Proof using .
  unfold asdA_enter0n.
  intros RNG F fc sp lo pv S Q m za zf st dp dl wr wsz nxt avl bs ss
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS ZPV SC SW SWZ SBS SSS SL SZP SZS ZA ZF SOK DPR DLR WRR W1 W2 WSR NXR AVR DPDL NCL BSR SSR BSE K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  eapply asd_head; [exact GEO0 | exact FP0 | exact ST | exact MI | exact RT | exact ZS | exact SC | exact SZP | exact SZS
                   | exact ZA | exact ZF | exact SOK | ].
  intros m0 jA t0 a7 MU WM MI0 RT0 ST0 FR ZS0 SC0 SZP0 SZS0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (ZPV0 : rw_cells psegs m0 pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)])
    by (eapply rw_cells_transport; [exact ZPV | exact MU | exact WM | disj]).
  assert (SW0 : rw_cells psegs m0 (S + 48) [C4 (Z_to_bv 64 wr)])
    by (eapply rw_cells_transport; [exact SW | exact MU | exact WM | disj]).
  assert (SWZ0 : rw_cells psegs m0 (S + 80) [C4 (Z_to_bv 64 wsz)])
    by (eapply rw_cells_transport; [exact SWZ | exact MU | exact WM | disj]).
  assert (SBS0 : rw_cells psegs m0 (S + 152) [C8 (Z_to_bv 64 bs)])
    by (eapply rw_cells_transport; [exact SBS | exact MU | exact WM | disj]).
  assert (SSS0 : rw_cells psegs m0 (S + 172) [C4 (Z_to_bv 64 ss)])
    by (eapply rw_cells_transport; [exact SSS | exact MU | exact WM | disj]).
  assert (SL0 : rw_cells psegs m0 (S + 180) [C4 (Z_to_bv 64 0)])
    by (eapply rw_cells_transport; [exact SL | exact MU | exact WM | disj]).
  clear ZPV SW SWZ SBS SSS SL ZS SC SZP SZS.
  assert (MU' : munch [(sp - 288, sp); (pv, pv + 12); (S + 48, S + 52)] m m0)
    by (eapply munch_weaken; [| exact MU]; unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia).
  clear MU. rename MU' into MU.
  unfold A_SD_RA_FW, asd_strm, asdA_frame, asdA_fwframe in *.
  unfold shz0 in SZP0, SZS0. rewrite (nshz_al pv 112) in SZP0 by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS0 by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP0. change (Z.to_nat (5968 / 8)) with 746%nat in SZS0.
  unfold shadow_of in SZP0, SZS0, RPVS, RSS, K |- *. unfold SHB in SZP0, SZS0, RPVS, RSS, K |- *.
  assert (SPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  sh_atx ESVP SVP pv (pv + 56) 7.
  zstep. brF_f K5. clear K5.
  sh_rd SZP0 7. zstep. zstep. if_false. zstep.
  zstep. brF_f KTa. clear KTa. zstep. zstep. brF_f KTb. clear KTb.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS0 6. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small wr) by lia. zstep. zstep. brF_f K6. clear K6.
  clear W2.
  zstep. zstep. brF_t K7. clear K7.
  hide W1. hide NCL. hide BSE.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS0 22. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (COMMON : forall a3' a4' a5' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp - 288)) x3 x4 (Z_to_bv 64 (SVS + 6)) (Z_to_bv 64 S) x7 x8 x9 (Z_to_bv 64 pv)
                 (Z_to_bv 64 dp) (Z_to_bv 64 dl) a3' a4' a5' (Z_to_bv 64 (SVP + 7)) (Z_to_bv 64 (S + 48))
                 (Z_to_bv 64 (S + 172)) x19 x20 x21 (Z_to_bv 64 2147450880) (Z_to_bv 64 wr) x24 (Z_to_bv 64 (S + 180))
                 (Z_to_bv 64 (SVS + 22)) (Z_to_bv 64 (S + 152)) x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAU.f_deflateSetDictionary + 0x278)) fc None M0 (seg_rom psegs)))
  end.
  { intros a3' a4' a5'.
        exact (asd2F_common RNG F fc sp lo pv S Q m za zf st dp dl wr wsz nxt avl bs ss x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS ST MI RT ZA ZF SOK DPR DLR WRR W1 WSR NXR AVR DPDL NCL BSR SSR BSE K GEO0 FP0 m0 jA t0 a7 m1 WM MI0 RT0 ST0 ZS0 SC0 SZP0 SZS0 S7 LO0 PVR SR ZPV0 SW0 SWZ0 SBS0 SSS0 SL0 MU SPB SSB HN14 HN744 ESVP ESVS RD RD0 RD1 FR a3' a4' a5').
  }
  zstep.
  destruct (Z.eq_dec wr 0) as [W0|W0].
  -
    subst wr. if_true.
    assert (EB : bs = ss) by (unfold id in BSE; apply BSE; reflexivity). subst bs.
    clear NCL BSE W1.
    zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS0 21. zstep. sx0. zstep. if_false.
    zstep. zstep. sh_atx ESVS SVS S (S + 152) 19. sh_rd SZS0 19. zstep. zstep. if_false.
    zstep. rewrite (zx32_fitS ss) by lia. zstep. zstep. brF_f K8. clear K8.
    apply COMMON.
  -
    brF_f K8. clear K8. zstep. zstep. unfold id in W1. brF_t K9. clear K9.
    apply COMMON.
Qed.

Lemma asdA_bad0_ok : asdA_bad0.
Proof using .
  unfold asdA_bad0.
  intros RNG F fc sp lo pv S Q m za zf st dp dl bs ss
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SC SW SBS SSS SL SZP SZS ZA ZF SOK DPR DLR BSR SSR BNE K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  eapply asd_head; [exact GEO0 | exact FP0 | exact ST | exact MI | exact RT | exact ZS | exact SC | exact SZP | exact SZS
                   | exact ZA | exact ZF | exact SOK | ].
  intros m0 jA t0 a7 MU WM MI0 RT0 ST0 FR ZS0 SC0 SZP0 SZS0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (SW0 : rw_cells psegs m0 (S + 48) [C4 (Z_to_bv 64 0)])
    by (eapply rw_cells_transport; [exact SW | exact MU | exact WM | disj]).
  assert (SBS0 : rw_cells psegs m0 (S + 152) [C8 (Z_to_bv 64 bs)])
    by (eapply rw_cells_transport; [exact SBS | exact MU | exact WM | disj]).
  assert (SSS0 : rw_cells psegs m0 (S + 172) [C4 (Z_to_bv 64 ss)])
    by (eapply rw_cells_transport; [exact SSS | exact MU | exact WM | disj]).
  assert (SL0 : rw_cells psegs m0 (S + 180) [C4 (Z_to_bv 64 0)])
    by (eapply rw_cells_transport; [exact SL | exact MU | exact WM | disj]).
  clear SW SBS SSS SL ZS SC SZP SZS.
  unfold asd_strm in *.
  unfold shz0 in SZP0, SZS0. rewrite (nshz_al pv 112) in SZP0 by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS0 by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP0. change (Z.to_nat (5968 / 8)) with 746%nat in SZS0.
  unfold shadow_of in SZP0, SZS0, RPVS, RSS |- *. unfold SHB in SZP0, SZS0, RPVS, RSS |- *.
  assert (SPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  sh_atx ESVP SVP pv (pv + 56) 7.
  zstep. brF_f K5. clear K5.
  sh_rd SZP0 7. zstep. zstep. if_false. zstep.
  zstep. brF_f KTa. clear KTa. zstep. zstep. brF_f KTb. clear KTb.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS0 6. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia. zstep. zstep. if_false.
  zstep. zstep. if_true.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS0 22. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep.
  zstep. if_true.
  zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS0 21. zstep. sx0. zstep. if_false.
  zstep. zstep. sh_atx ESVS SVS S (S + 152) 19. sh_rd SZS0 19. zstep. zstep. if_false.
  zstep. rewrite (zx32_fitS ss) by lia. zstep. zstep. brF_t K8. clear K8.
  bad_tail FR ST0 K MU WM RT sp.
Qed.

End Walk.
