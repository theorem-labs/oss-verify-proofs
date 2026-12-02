(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsA2.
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
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Lemma sub_neg_eqA : forall ss bs la, 0 <= ss < 2 ^ 32 -> -2 ^ 62 <= bs < 2 ^ 62 -> 0 <= la < 2 ^ 32 ->
  bv_eqb (Z_to_bv 64 (ss - bs)) (Z_to_bv 64 (- la)) = (ss - bs + la =? 0).
Proof.
  intros ss bs la Hs Hb Hl. unfold bv_eqb. rewrite !unsigned_lit_wrap.
  destruct (Z.eqb_spec (ss - bs + la) 0) as [E|E].
  - apply Z.eqb_eq. replace (ss - bs) with (- la) by lia. reflexivity.
  - apply Z.eqb_neq. Z.div_mod_to_equations. lia.
Qed.
Lemma apa_sgn_flip : forall x, -2 ^ 63 <= x < 2 ^ 63 ->
  Z.lxor (Z.land x 18446744073709551615) 9223372036854775808 = x + 9223372036854775808.
Proof.
  intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change 9223372036854775808 with (2 ^ 63).
  rewrite zb_lxor_sign by (apply Z.mod_pos_bound; lia).
  rewrite Zplus_mod_idemp_l. apply Z.mod_small. lia.
Qed.
Lemma apa_sgn_flip_nn : forall x, 0 <= x < 2 ^ 63 -> Z.lxor x 9223372036854775808 = x + 9223372036854775808.
Proof. intros x Hx. change 9223372036854775808 with (2 ^ 63). apply zb_lxor_pow2_small; lia. Qed.
Section Walk.
Context {rc : runConstT}.
Lemma apa_callA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (pv lvl strategy : Z)
    (Q : machine_state -> Prop) (m : mem)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateParams + 0x2a4)) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 5)
             (Z_to_bv 64 strategy) x13 x14 x15 x16 x17 x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 (Z_to_bv 64 lvl)
             (Z_to_bv 64 strategy) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14 x15 x16 x17 x18
             x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateParams + 0x290)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG F fc pv lvl strategy Q m x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
    x27 x28 x29 x30 x31 RIMG K.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.
Lemma apa_retA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (pv S lvl strategy drc ai : Z)
    (Q : machine_state -> Prop) (m : mem) (bs ml pm ma ss msx la pl mc mlz lv st gm nm : Z)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of pv) 14 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 5968 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) 746 ->
  0 < pv -> pv mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng pv 112 -> 0 < S -> S mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 5968 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 8) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 ai)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 152)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drStmtS.drA_ms (Z_to_bv 64 bs) (Z_to_bv 64 ml) (Z_to_bv 64 pm) (Z_to_bv 64 ma) (Z_to_bv 64 ss) (Z_to_bv 64 msx)
            (Z_to_bv 64 la) (Z_to_bv 64 pl) (Z_to_bv 64 mc) (Z_to_bv 64 mlz) (Z_to_bv 64 lv) (Z_to_bv 64 st)
            (Z_to_bv 64 gm) (Z_to_bv 64 nm)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 5968 ->
  -2 ^ 31 <= drc < 2 ^ 31 -> -2 ^ 31 <= ai < 2 ^ 31 -> 0 <= ss < 2 ^ 31 -> -2 ^ 62 <= bs < 2 ^ 62 -> 0 <= la < 2 ^ 31 ->
  (forall y11 y12 : word, drc = -2 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 (-2)) y11 y12 (Z_to_bv 64 (-2)) x14 x15 x16 x17
                (Z_to_bv 64 (S + 196)) (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 196)))
                x23 x24 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateParams + 0xc8)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  (forall y10 y14 y15 : word, drc <> -2 -> (ai <> 0 \/ ss - bs + la <> 0) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 y10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) (Z_to_bv 64 (-5)) y14
                y15 x16 x17 (Z_to_bv 64 (S + 196)) (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 196))) x23 x24 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateParams + 0xc8)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  (forall y10 y14 y15 : word, drc <> -2 -> ai = 0 -> ss - bs + la = 0 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 y10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) (Z_to_bv 64 (-5)) y14
                y15 x16 x17 (Z_to_bv 64 (S + 196)) (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 196))) x23 x24 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateParams + 0x228)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 drc) x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 (S + 196)) (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 196)))
             x23 x24 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateParams + 0x2a4)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG F fc pv S lvl strategy drc ai Q m bs ml pm ma ss msx la pl mc mlz lv st gm nm x1 x2 x3 x4 x5 x6 x7 x9 x11 x12
    x13 x14 x15 x16 x17 x21 x23 x24 x27 x28 x29 x30 x31 RIMG RPV RPVS RS RSS PV0 PV8 PVM S0 S8 SM CAI CM SZP SZS RCR AIR
    SSR BSR LAR KE2 KE5 KOK.
  unfold drA_ms in CM.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS |- *.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  zstep. zstep.
  destruct (Z.eq_dec drc (-2)) as [E2|E2].
  { subst drc. rewrite ZdParamsA2.eqb_lit_eqA. apply KE2. reflexivity. }
  rewrite (ZdParamsA1.eqb_lit_neqA drc (-2)) by lia.
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 8) 1. sh_rd SZP 1. zstep. sx0.
  zstep. if_false. zstep. rewrite (sx32_small ai) by lia. zstep. zstep.
  destruct (Z.eq_dec ai 0) as [A0|A0].
  2:{ rewrite (ZdParamsA1.eqb_lit_neqA ai 0) by lia. cbn [negb]. apply KE5; [exact E2 | left; exact A0]. }
  subst ai. rewrite ZdParamsA2.eqb_lit_eqA. cbn [negb].
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS 21. zstep. sx0. zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 152) 19. sh_rd SZS 19. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite ?(Z.mod_small ss 4294967296) by (clear - SSR; lia). rewrite ?Z.add_opp_r.
  replace (bv_unsigned (zx32 (Z_to_bv 64 ss))) with ss
    by (unfold zx32; rewrite (unsigned_lit ss) by (clear - SSR; lia); rewrite (Z.mod_small ss) by (clear - SSR; lia);
        rewrite unsigned_lit by (clear - SSR; lia); reflexivity).
  rewrite (apa_sgn_flip bs) by lia.
  replace (Z.land (ss - Z.land bs 18446744073709551615) 18446744073709551615)
    with (Z.land (ss - bs) 18446744073709551615)
    by (change 18446744073709551615 with (Z.ones 64); rewrite !Z.land_ones by lia;
        rewrite Zminus_mod_idemp_r; reflexivity).
  rewrite (apa_sgn_flip (ss - bs)) by lia. rewrite (apa_sgn_flip_nn ss) by lia.
  replace (9223372036854775808 <? bs + 9223372036854775808) with (0 <? bs)
    by (destruct (Z.ltb_spec 0 bs); destruct (Z.ltb_spec 9223372036854775808 (bs + 9223372036854775808));
        first [reflexivity | exfalso; lia]).
  replace (ss - bs + 9223372036854775808 <? ss + 9223372036854775808) with (0 <? bs)
    by (destruct (Z.ltb_spec 0 bs); destruct (Z.ltb_spec (ss - bs + 9223372036854775808) (ss + 9223372036854775808));
        first [reflexivity | exfalso; lia]).
  replace (Z_to_bv 64 (ss - Z.land bs 18446744073709551615)) with (Z_to_bv 64 (ss - bs))
    by (apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia;
        clear - SSR BSR; Z.div_mod_to_equations; lia).
  rewrite ZdParamsA2.eqb_lit_eqA. cbn [negb].
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS 22. zstep. sx0. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep.
  rewrite ?(Z.mod_small la 4294967296) by (clear - LAR; lia).
  replace (bv_unsigned (zx32 (Z_to_bv 64 la))) with la
    by (unfold zx32; rewrite (unsigned_lit la) by (clear - LAR; lia); rewrite (Z.mod_small la) by (clear - LAR; lia);
        rewrite unsigned_lit by (clear - LAR; lia); reflexivity).
  rewrite (apa_sgn_flip_nn la) by lia.
  try (replace (la + 9223372036854775808 <? 0 + 9223372036854775808) with false by (symmetry; apply Z.ltb_ge; lia)).
  try (replace (la + 9223372036854775808 <? 9223372036854775808) with false by (symmetry; apply Z.ltb_ge; lia)).
  rewrite (apa_sgn_flip (ss - bs + la)) by lia. rewrite (apa_sgn_flip (ss - bs)) by lia.
  replace (ss - bs + la + 9223372036854775808 <? ss - bs + 9223372036854775808) with false
    by (symmetry; apply Z.ltb_ge; lia).
  rewrite ZdParamsA2.eqb_lit_eqA. cbn [negb].
  zstep.
  destruct (Z.eq_dec (ss - bs + la) 0) as [EZ|EZ].
  2:{ rewrite (ZdParamsA1.eqb_lit_neqA (ss - bs + la) 0) by lia. cbn [negb]. apply KE5; [exact E2 | right; exact EZ]. }
  rewrite EZ. rewrite ZdParamsA2.eqb_lit_eqA. cbn [negb].
  zstep. apply KOK; [exact E2 | reflexivity | exact EZ].
Qed.
End Walk.
