(** * ZL2W.UA_rt_sd_c2 — ASan rt_settings_decode, the case of 2 bytes read *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA2 UA_rt_settings_decode UA_rt_sd_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require U_rt_settings_decode UA_run_end UU_rt_cur U_run_init.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* r2 (          ,           ): one branch per placement of the plan S (the kit's rta_sd_case r2); every tactic of the
   proof below runs on every branch *)
Local Set Default Goal Selector "all".
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shA | solve_load_shC | solve_load_shL | solve_load_shzR psegs
        | solve_load_shzL psegs | sh_guard | solve_load_base | solve_load_image ].

Local Ltac flia ::= sd_flia.

Lemma sda_c2 : rta_sd_case 2.
Proof.
  unfold rta_sd_case, rta_settings_decode_entry. intros until junk.
  intros Hk ST LO LOG E0 E1 C0 CA CH S0 SH CUR DAT LEN SET Hp Hp2 Hn [G1 G2] ZS AP AS AT SPC SPS DP D1 D2 D3
    H1 H2 H3 H4 MI.
  change (shad 0) with 2147450880 in SPS. change (shad 140737488355328) with 17594333495296 in SPS.
  destruct SPS as [SPS|(SPL & [SPI|SPI] & [SPH|(SPH & SPCU & SPPU)])]; try (exfalso; lia).
  subst a0 a1. unfold rta_got_shadow, rta_shadow_dyn in G1, G2, LOG. unfold rta_strategy_table in AT, H4.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (C, C + 16); (S, S + 28)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (ESHB : SHB = 2147450880) by reflexivity.
  destruct (acc4_lit m S ltac:(intros i Hi; apply AS; lia) ltac:(lia)) as (sb0 & SB0 & OK0).
  destruct (acc4_lit m (S + 4) (acc_sub m S 28 4 4 AS ltac:(lia) ltac:(lia)) ltac:(lia)) as (sb1 & SB1 & OK1).
  destruct (acc4_lit m (S + 8) (acc_sub m S 28 8 4 AS ltac:(lia) ltac:(lia)) ltac:(lia)) as (sb2 & SB2 & OK2).
  destruct (acc4_lit m (S + 12) (acc_sub m S 28 12 4 AS ltac:(lia) ltac:(lia)) ltac:(lia)) as (sb3 & SB3 & OK3).
  destruct (acc4_lit m (S + 16) (acc_sub m S 28 16 4 AS ltac:(lia) ltac:(lia)) ltac:(lia)) as (sb4 & SB4 & OK4).
  destruct (acc4_lit m (S + 20) (acc_sub m S 28 20 4 AS ltac:(lia) ltac:(lia)) ltac:(lia)) as (sb5 & SB5 & OK5).
  destruct (acc4_lit m (S + 24) (acc_sub m S 28 24 4 AS ltac:(lia) ltac:(lia)) ltac:(lia)) as (sb6 & SB6 & OK6).
  assert (ESS0 : Z.shiftr S 3 = S / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (ESS4 : Z.shiftr (S + 4) 3 = (S + 4) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (ESS8 : Z.shiftr (S + 8) 3 = (S + 8) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (ESS12 : Z.shiftr (S + 12) 3 = (S + 12) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (ESS16 : Z.shiftr (S + 16) 3 = (S + 16) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (ESS20 : Z.shiftr (S + 20) 3 = (S + 20) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (ESS24 : Z.shiftr (S + 24) 3 = (S + 24) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold SHB in SB0, SB1, SB2, SB3, SB4, SB5, SB6.
  rewrite ESS0 in SB0. rewrite ESS4 in SB1. rewrite ESS8 in SB2. rewrite ESS12 in SB3. rewrite ESS16 in SB4.
  rewrite ESS20 in SB5. rewrite ESS24 in SB6.
  unfold zshR, shad, SHB in ZS, H1, H2, H3, H4. cbn [repeat] in ZS.
  destruct (acc4_lit m (135296 + 0) (acc_sub m 135296 20 0 4 AT ltac:(lia) ltac:(lia)) ltac:(lia)) as (tb0 & TB0 & TK0).
  destruct (acc4_lit m (135296 + 4) (acc_sub m 135296 20 4 4 AT ltac:(lia) ltac:(lia)) ltac:(lia)) as (tb1 & TB1 & TK1).
  destruct (acc4_lit m (135296 + 8) (acc_sub m 135296 20 8 4 AT ltac:(lia) ltac:(lia)) ltac:(lia)) as (tb2 & TB2 & TK2).
  destruct (acc4_lit m (135296 + 12) (acc_sub m 135296 20 12 4 AT ltac:(lia) ltac:(lia)) ltac:(lia)) as (tb3 & TB3 & TK3).
  destruct (acc4_lit m (135296 + 16) (acc_sub m 135296 20 16 4 AT ltac:(lia) ltac:(lia)) ltac:(lia)) as (tb4 & TB4 & TK4).
  change (Z.shiftr (135296 + 0) 3 + SHB) with 2147467792 in TB0.
  change (Z.shiftr (135296 + 4) 3 + SHB) with 2147467792 in TB1.
  change (Z.shiftr (135296 + 8) 3 + SHB) with 2147467793 in TB2.
  change (Z.shiftr (135296 + 12) 3 + SHB) with 2147467793 in TB3.
  change (Z.shiftr (135296 + 16) 3 + SHB) with 2147467794 in TB4.
  pose proof (ro1_det m _ _ _ TB1 TB0) as E10. subst tb1. clear TB1.
  pose proof (ro1_det m _ _ _ TB3 TB2) as E32. subst tb3. clear TB3.
  apply (tag_okS 0%nat) in OK0. apply (tag_okS 1%nat) in OK1. apply (tag_okS 2%nat) in OK2.
  apply (tag_okS 3%nat) in OK3. apply (tag_okS 4%nat) in OK4. apply (tag_okS 5%nat) in OK5.
  apply (tag_okS 6%nat) in OK6.
  apply (tag_okT 0%nat) in TK0. apply (tag_okT 1%nat) in TK1. apply (tag_okT 2%nat) in TK2.
  apply (tag_okT 3%nat) in TK3. apply (tag_okT 4%nat) in TK4.
  destruct bs as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 bs7]]]]]]]; cbn [length] in LEN, Hk; cbn [map] in DAT;
    try (exfalso; lia).
  assert (N2 : n = 2) by lia. subst n.
  destruct (acc_cell psegs m p (Z.min 2 6) 0 AP ltac:(lia) ltac:(lia)) as (sp0 & SP0 & OP0).
  rewrite Z.add_0_r in SP0, OP0. rewrite Z.shiftr_div_pow2 in SP0 by lia. change (2 ^ 3) with 8 in SP0.
  unfold SHB in SP0. pose proof (sh_ok_lit _ _ OP0) as OQ0. clear OP0.
  apply (tag_okP 0%nat) in OQ0. pose proof (I : btag 0%nat b0) as BT0.
  destruct (acc_cell psegs m p (Z.min 2 6) 1 AP ltac:(lia) ltac:(lia)) as (sp1 & SP1 & OP1).
  rewrite Z.shiftr_div_pow2 in SP1 by lia. change (2 ^ 3) with 8 in SP1.
  unfold SHB in SP1. pose proof (sh_ok_lit _ _ OP1) as OQ1. clear OP1.
  apply (tag_okP 1%nat) in OQ1. pose proof (I : btag 1%nat b1) as BT1.
  carve_frame 16%nat ST.
  all: time awalk.
  all: rewrite ?U_run_init.ri_sx32_small in * by lia.
  all: release_frame FR ST (bv_unsigned sp).
  all: time aleaf.
Qed.
