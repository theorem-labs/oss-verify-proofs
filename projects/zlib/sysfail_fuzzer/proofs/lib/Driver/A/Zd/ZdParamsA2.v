(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate ZdParamsA2 to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/Plain/FlKit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import A_drkStmt A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_drStmt ZdParamsA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation mem := (word -> option byte).
Lemma bytes_at_pristineA : forall (M : word -> option byte) a n bs,
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat n -> M x = None) ->
  image_bytes psegsAS a n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2^64 -> bytes_at psegsAS M a bs.
Proof.
  intros M a n. revert a. induction n as [|n IH]; intros a bs HP HI Ha Hn; cbn [image_bytes] in HI.
  - injection HI as <-. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - destruct (seg_rom psegsAS (wa a)) as [b|] eqn:E; [|discriminate].
    destruct (image_bytes psegsAS (a + 1) n) as [r|] eqn:E2; [|discriminate]. injection HI as <-.
    pose proof (IH (a + 1) r ltac:(intros x Hx; apply HP; lia) E2 ltac:(lia) ltac:(lia)) as (_ & L & B).
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. unfold mrd. rewrite (HP (wa a)) by (rewrite wa_unsigned by lia; lia). exact E.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B. cbn in Hi. lia.
Qed.
Lemma ro_CB_relroA : forall (M : word -> option byte) a n bs,
  (forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO <= i
             < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI -> M (wa i) = None) ->
  image_bytes psegsAS a n = Some bs ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO <= a ->
  a + Z.of_nat n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI -> ro_cells psegsAS M a [CB n bs].
Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI.
  intros M a n bs HP HI Hlo Hhi.
  pose proof (image_bytes_length psegsAS n a bs HI) as L.
  split; [cbn; split; [exact L| exact I]|]. cbn [cells_bytes cbytes]. rewrite app_nil_r.
  apply (bytes_at_pristineA M a n bs); [| exact HI| lia| lia].
  intros x Hx. rewrite <- (bv_of_unsigned x) || idtac.
  pose proof (HP (bv_unsigned x) ltac:(lia)) as E. unfold wa in E.
  rewrite Z_to_bv_bv_unsigned in E || rewrite bv_of_unsigned in E || idtac. exact E.
Qed.
Definition cfg_fcellA (l : Z) : list cell := [C8 (Z_to_bv 64 (DeflPremA.cfg_funcA l))].
Lemma cfg_funcA_ro : forall (m : mem) l, DeflPremA.relro_noneA m -> 0 <= l <= 9 ->
  ro_cells psegsAS m (AddrAS.d_configuration_table + (16 * l + 8)) (cfg_fcellA l).
Proof.
  intros m l HR Hl.
  assert (IB : image_bytes psegsAS (AddrAS.d_configuration_table + (16 * l + 8)) 8 = Some (cells_bytes (cfg_fcellA l))).
  { assert (HIN : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
    destruct HIN as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]; vm_compute;
      repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]. }
  pose proof (ro_CB_relroA m _ 8 _ ltac:(intros i Hi; apply HR; exact Hi) IB
                ltac:(unfold ABase.ARELRO_LO; lia) ltac:(unfold ABase.ARELRO_HI; lia)) as RT.
  destruct RT as (_ & B). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  split; [cbn; tauto | exact B].
Qed.
Lemma cfg_funcA_range : forall l, 0 < DeflPremA.cfg_funcA l < 2 ^ 31.
Proof. intros l. unfold DeflPremA.cfg_funcA. destruct (l =? 0); [| destruct (l <=? 3)]; vm_compute; split; reflexivity. Qed.
Lemma eqb_lit_eqA : forall x, bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 x) = true.
Proof. intros x. unfold bv_eqb. apply Z.eqb_refl. Qed.
Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.
Section Walk.
Context {rc : runConstT}.
Lemma apa_lfA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp S lf : Z) (Q : machine_state -> Prop)
    (m : mem) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 ->
  rw_cells psegsAS m (S + 76) [C4 (Z_to_bv 64 lf)] -> shz0 psegsAS m S 5968 -> -2 ^ 31 <= lf < 2 ^ 31 ->
  (forall y14 : word, lf = -2 ->
     evtF psegsAS RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 (-2)) x11 x12 x13 y14 x15 x16 x17 x18 x19
                (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x1e8)) fc None m (seg_rom psegsAS))) ->
  (lf <> -2 ->
     evtF psegsAS RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 lf) x11 x12 x13 (Z_to_bv 64 (-2)) x15 x16 x17 x18 x19
                (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x25c)) fc None m (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 2147450880)
             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x1c8)) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG F fc sp S lf Q m x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 RIMG RS RSS S0 S8 S47 CLF SZS LFR KS KF.
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small lf) by lia. zstep. zstep.
  destruct (Z.eq_dec lf (-2)) as [EL|EL].
  - subst lf. rewrite eqb_lit_eqA. cbn [negb]. apply KS. reflexivity.
  - rewrite (ZdParamsA1.eqb_lit_neqA lf (-2)) by lia. cbn [negb]. apply KF. exact EL.
Qed.
Lemma cfg_shc8 : forall cb l, cb = AddrAS.d_configuration_table + 16 * l -> 0 <= l <= 9 ->
  (cb + 8) ≫ 3 + 2147450880 = shadow_of AddrAS.d_configuration_table + 1 + 2 * l.
Proof.
  intros cb l -> Hl. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.
Local Ltac cfg_shv :=
  unfold shadow_of, SHB;
  let v := eval vm_compute in (Z.shiftr AddrAS.d_configuration_table 3 + 2147450880) in
  change (Z.shiftr AddrAS.d_configuration_table 3 + 2147450880) with v.
Lemma apa_cmpA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (pv S lvl strategy st0 lv0 za zf : Z)
    (Q : machine_state -> Prop) (m : mem) (bs ml pm ma ss msx la pl mc mlz gm nm : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
  rng RNG pv 112 -> 0 < pv -> pv mod 8 = 0 -> pv + 112 <= 2 ^ 47 ->
  0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 ->
  rw_cells psegsAS m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
  rw_cells psegsAS m (S + 152) (A_drStmt.drA_ms bs ml pm ma ss msx la pl mc mlz (Z_to_bv 64 lv0) (Z_to_bv 64 st0) gm nm) ->
  shz0 psegsAS m S 5968 -> shz0 psegsAS m AddrAS.d_configuration_table 160 -> DeflPremA.relro_noneA m ->
  0 <= lv0 <= 9 -> 0 <= lvl <= 9 -> 0 <= strategy <= 4 -> -2 ^ 31 <= st0 < 2 ^ 31 ->
  (forall y10 y14 y15 : word, strategy = st0 -> DeflPremA.cfg_funcA lv0 = DeflPremA.cfg_funcA lvl ->
     evtF psegsAS RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) (Z_to_bv 64 S) y10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy)
                x13 y14 y15 x16 x17 (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880)
                (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 (Z.shiftr (S + 196) 3))
                x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x1e8)) fc None m (seg_rom psegsAS))) ->
  (forall y10 y14 y15 : word, strategy <> st0 \/ DeflPremA.cfg_funcA lv0 <> DeflPremA.cfg_funcA lvl ->
     evtF psegsAS RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) (Z_to_bv 64 S) y10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy)
                x13 y14 y15 x16 x17 (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880)
                (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 (Z.shiftr (S + 196) 3))
                x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x1c8)) fc None m (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 (Z_to_bv 64 (pv + 56)) x15 x16 x17
             x18 x19 (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x144)) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG F fc pv S lvl strategy st0 lv0 za zf Q m bs ml pm ma ss msx la pl mc mlz gm nm x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x15 x16 x17 x18 x19 x21 x22 x23
    x24 x25 x26 x27 x28 x29 x30 x31 RIMG RS RSS RCS RPV PV0 PV8 PV47 S0 S8 S47 ZS CLS SZS SZC HR LV0 LVL STR ST0 KE KC.
  unfold A_drStmt.drA_ms in CLS.
  unfold shz0 in SZS, SZC. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al AddrAS.d_configuration_table 160) in SZC by (vm_compute; try reflexivity; discriminate).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS. change (Z.to_nat (160 / 8)) with 20%nat in SZC.
  unfold shadow_of in SZS, SZC, RSS, RCS |- *. unfold SHB in SZS, SZC, RSS, RCS |- *.
  let v := eval vm_compute in (Z.shiftr AddrAS.d_configuration_table 3 + 2147450880) in
    change (Z.shiftr AddrAS.d_configuration_table 3 + 2147450880) with v in SZC.
  let lo := eval vm_compute in (Z.shiftr AddrAS.img_lo 3 + 2147450880) in
    change (Z.shiftr AddrAS.img_lo 3 + 2147450880) with lo in RCS.
  let hi := eval vm_compute in (Z.shiftr AddrAS.img_hi 3 + 2147450880) in
    change (Z.shiftr AddrAS.img_hi 3 + 2147450880) with hi in RCS.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (HN20 : Z.of_nat (length (repeat (Z_to_bv 8 0) 20)) = 20) by (rewrite repeat_length; reflexivity).
  pose proof (cfg_funcA_ro m lv0 HR LV0) as R0. pose proof (cfg_funcA_ro m lvl HR LVL) as R1.
  unfold cfg_fcellA in R0, R1.
  pose proof (cfg_funcA_range lv0) as F0. pose proof (cfg_funcA_range lvl) as F1.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 200) 25. sh_rd SZS 25. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small st0) by lia. zstep. zstep. zstep.
  replace (SVS + 25) with (Z.shiftr (S + 200) 3 + 2147450880)
    by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  destruct (Z.eq_dec strategy st0) as [ES|ES].
  2:{ rewrite (ZdParamsA1.eqb_lit_neqA strategy st0) by lia. cbn [negb]. apply KC. left. exact ES. }
  subst st0. rewrite eqb_lit_eqA. cbn [negb].
  zstep. sh_atx ESVS SVS S (S + 196) 24. sh_rd SZS 24. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small lv0) by lia.
  zstep. zstep. rewrite (shl4_mul lv0) by lia. zstep. zstep.
  remember (AddrAS.d_configuration_table + 16 * lv0) as cb0 eqn:Ecb0 in *. zstep. zstep. zstep.
  rewrite (cfg_shc8 cb0 lv0 Ecb0) by lia. cfg_shv. sh_rd SZC (2 * lv0 + 1). zstep. zstep. if_false.
  zstep. rewrite (shl4_mul lvl) by lia. zstep.
  remember (AddrAS.d_configuration_table + 16 * lvl) as cb1 eqn:Ecb1 in *. zstep. zstep. zstep.
  rewrite (cfg_shc8 cb1 lvl Ecb1) by lia. cfg_shv. sh_rd SZC (2 * lvl + 1). zstep. zstep. if_false.
  replace (AddrAS.d_configuration_table + (16 * lv0 + 8)) with (cb0 + 8) in R0 by (rewrite Ecb0; lia).
  replace (AddrAS.d_configuration_table + (16 * lvl + 8)) with (cb1 + 8) in R1 by (rewrite Ecb1; lia).
  zstep. zstep. zstep.
  destruct (Z.eq_dec (DeflPremA.cfg_funcA lv0) (DeflPremA.cfg_funcA lvl)) as [EF|EF].
  - rewrite EF, eqb_lit_eqA. apply KE; [reflexivity | exact EF].
  - rewrite (ZdParamsA1.eqb_lit_neqA (DeflPremA.cfg_funcA lv0) (DeflPremA.cfg_funcA lvl)) by lia.
    apply KC. right. exact EF.
Qed.
End Walk.
