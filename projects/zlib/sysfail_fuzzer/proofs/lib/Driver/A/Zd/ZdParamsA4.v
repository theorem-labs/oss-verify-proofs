(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import A_drkStmt A_dkitF A_drStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_drFS ZdParamsA1 ZdParamsA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation mem := (word -> option byte).
Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac cfg_shv :=
  unfold shadow_of, SHB;
  let v := eval vm_compute in (Z.shiftr AddrAS.d_configuration_table 3 + 2147450880) in
  change (Z.shiftr AddrAS.d_configuration_table 3 + 2147450880) with v.
Section Walk.
Context {rc : runConstT}.
Lemma apa_setA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (S lvl strategy : Z) (Q : machine_state -> Prop)
    (m : mem) (bs ml pm ma ss msx la pl mc mlz lv st gm nm : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
  0 < S -> S mod 8 = 0 -> amem_rng S 5968 -> AddrAS.img_hi <= S -> mem_inv psegsAS m ->
  rw_cells psegsAS m (S + 152) (drA_ms bs ml pm ma ss msx la pl mc mlz lv st gm nm) ->
  ro_cells psegsAS m (AddrAS.d_configuration_table + 16 * lvl) (cfgA_row lvl) ->
  shz0 psegsAS m S 5968 -> shz0 psegsAS m AddrAS.d_configuration_table 160 -> 0 <= lvl <= 9 ->
  (forall (m' : mem) (z10 z11 z13 z14 : word),
     munch [(S + 152, S + 212)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     rw_cells psegsAS m' (S + 152)
       (drA_ms bs ml pm ma ss msx la pl (Z_to_bv 64 (cfgA_chain lvl)) (Z_to_bv 64 (cfgA_lazy lvl)) (Z_to_bv 64 lvl) st
               (Z_to_bv 64 (cfgA_good lvl)) (Z_to_bv 64 (cfgA_nice lvl))) ->
     evtF psegsAS RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) z10 z11 (Z_to_bv 64 strategy) z13 z14 x15 x16 x17
                (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (shadow_of (S + 196)))
                x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x46c)) fc None m' (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14 x15 x16 x17
             (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (shadow_of (S + 196)))
             x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x394)) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG F fc S lvl strategy Q m bs ml pm ma ss msx la pl mc mlz lv st gm nm x1 x2 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15
    x16 x17 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 RIMG RS RSS RCS S0 S8 SM SI MI CM CR SZS SZC LVR K.
  unfold drA_ms, cfgA_row in *.
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  unfold shz0 in SZS, SZC. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al AddrAS.d_configuration_table 160) in SZC by (vm_compute; try reflexivity; discriminate).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS. change (Z.to_nat (160 / 8)) with 20%nat in SZC.
  unfold shadow_of in SZS, SZC, RSS, RCS, K |- *. unfold SHB in SZS, SZC, RSS, RCS, K |- *.
  let v := eval vm_compute in (Z.shiftr AddrAS.d_configuration_table 3 + 2147450880) in
    change (Z.shiftr AddrAS.d_configuration_table 3 + 2147450880) with v in SZC.
  let lo := eval vm_compute in (Z.shiftr AddrAS.img_lo 3 + 2147450880) in
    change (Z.shiftr AddrAS.img_lo 3 + 2147450880) with lo in RCS.
  let hi := eval vm_compute in (Z.shiftr AddrAS.img_hi 3 + 2147450880) in
    change (Z.shiftr AddrAS.img_hi 3 + 2147450880) with hi in RCS.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (HN20 : Z.of_nat (length (repeat (Z_to_bv 8 0) 20)) = 20) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (DJS : S + 5968 <= SVS \/ SVS + 746 <= S)
    by (clear - SM SVSB; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  let v := eval vm_compute in (Z.shiftr AddrAS.d_configuration_table 3 + 2147450880) in
  assert (DJC : S + 5968 <= v \/ v + 20 <= S)
    by (clear - SM; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  assert (E196 : Z.shiftr (S + 196) 3 + 2147450880 = SVS + 24)
    by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  rewrite E196 in K |- *.
  pose proof (munch_refl [(S + 152, S + 212)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  sh_rd SZS 24. zstep. replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep.
  zstep. rewrite (shl4_mul lvl) by lia. zstep. zstep. zstep.
  remember (AddrAS.d_configuration_table + 16 * lvl) as cb eqn:Ecb in *. zstep. zstep. zstep.
  rewrite (cfg_shc_d cb lvl 2 Ecb) by lia. cfg_shv. sh_rd SZC (2 * lvl). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 192) 24. sh_rd SZS 24. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
  zstep. zstep. rewrite (cfg_shc_0 cb lvl Ecb) by lia. cfg_shv. sh_rd SZC (2 * lvl). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 204) 25. sh_rd SZS 25. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
  zstep. zstep. zstep. rewrite (cfg_shc_d cb lvl 4 Ecb) by lia. cfg_shv. sh_rd SZC (2 * lvl). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 208) 26. sh_rd SZS 26. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
  zstep. zstep. zstep. rewrite (cfg_shc_d cb lvl 6 Ecb) by lia. cfg_shv. sh_rd SZC (2 * lvl). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 188) 23. sh_rd SZS 23. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
  pose proof (A_drFS.cfgA_bounds lvl LVR) as (BG & BL & BN & BC).
  rewrite (zx16_small (cfgA_good lvl)), (zx16_small (cfgA_lazy lvl)), (zx16_small (cfgA_nice lvl)),
    (zx16_small (cfgA_chain lvl)) in CM by first [assumption | lia].
  eapply K; [exact MU | exact WM | exact MI | exact CM].
Qed.
Lemma apa_finA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo S strategy : Z) (Q : machine_state -> Prop)
    (m : mem) (j : list byte) (bs ml pm ma ss msx la pl mc mlz lv st gm nm : word)
    (x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f : word)
    (x1 x3 x4 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x9 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  lo + 96 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 96 ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 96) 96 -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  0 < S -> S mod 8 = 0 -> amem_rng S 5968 -> AddrAS.img_hi <= S -> (S + 5968 <= lo \/ sp <= S) ->
  stk psegsAS m lo (sp - 96) -> mem_inv psegsAS m ->
  ZdParamsA1.apaA_frame sp m j x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f ->
  rw_cells psegsAS m (S + 152) (drA_ms bs ml pm ma ss msx la pl mc mlz lv st gm nm) ->
  shz0 psegsAS m S 5968 -> -2 ^ 31 <= strategy < 2 ^ 31 ->
  (forall m' : mem,
     munch [(S + 152, S + 212)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo sp ->
     rw_cells psegsAS m' (S + 152) (drA_ms bs ml pm ma ss msx la pl mc mlz lv (Z_to_bv 64 strategy) gm nm) ->
     Q (MS (mkR x1f (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8f x9f (Z_to_bv 64 0) x11 (Z_to_bv 64 strategy) x13 x14 x15 x16 x17
               x18f x19f x20f x21f x22f x23f x24f x25f x26 x27 x28 x29 x30 x31) F (ret_pc x1f) fc None m' (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q
    (MS (mkR x1 (Z_to_bv 64 (sp - 96)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) x9 x10 x11 (Z_to_bv 64 strategy) x13 x14
             x15 x16 x17 x18 x19 (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 200))) x22 x23 x24 x25
             x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x46c)) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG F fc sp lo S strategy Q m j bs ml pm ma ss msx la pl mc mlz lv st gm nm x1f x8f x9f x18f x19f x20f x21f x22f
    x23f x24f x25f x1 x3 x4 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x9 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    LO SP16 SPH SPL RIMG RSTK RS RSS S0 S8 SM SI SA ST MI FR CM SZS STR K.
  unfold drA_ms, ZdParamsA1.apaA_frame in *. unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS |- *. unfold SHB in SZS, RSS |- *.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (DJS : S + 5968 <= SVS \/ SVS + 746 <= S)
    by (clear - SM SVSB; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  pose proof (munch_refl [(S + 152, S + 212)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  sh_atx ESVS SVS S (S + 200) 25. sh_rd SZS 25. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. zstep. zstep.
  do 12 zstep. release_frame FR ST sp. zstep. apply evtF_done.
  try (match goal with |- context [Z_to_bv 64 (?a + 96)] => replace (a + 96) with sp by lia end).
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact CM].
Qed.
End Walk.
