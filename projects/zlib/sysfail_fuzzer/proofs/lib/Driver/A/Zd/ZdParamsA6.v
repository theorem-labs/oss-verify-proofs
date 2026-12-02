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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdParamsA1 ZdParamsA2.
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
Lemma sub_neg_eqA : forall ss bs la, 0 <= ss < 2 ^ 32 -> -2 ^ 62 <= bs < 2 ^ 62 -> 0 <= la < 2 ^ 32 ->
  bv_eqb (Z_to_bv 64 (ss - bs)) (Z_to_bv 64 (- la)) = (ss - bs + la =? 0).
Proof.
  intros ss bs la Hs Hb Hl. unfold bv_eqb. rewrite !unsigned_lit_wrap.
  destruct (Z.eqb_spec (ss - bs + la) 0) as [E|E].
  - apply Z.eqb_eq. replace (ss - bs) with (- la) by lia. reflexivity.
  - apply Z.eqb_neq. Z.div_mod_to_equations. lia.
Qed.
Section Walk.
Context {rc : runConstT}.
Lemma apa_callA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (pv lvl strategy : Z)
    (Q : machine_state -> Prop) (m : mem)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  evtF psegsAS RNG Q
    (MS (mkR (Z_to_bv 64 (AddrAS.f_deflateParams + 0x270)) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 5)
             (Z_to_bv 64 strategy) x13 x14 x15 x16 x17 x18 (Z_to_bv 64 pv) x20 x21 x22 (Z_to_bv 64 lvl)
             (Z_to_bv 64 strategy) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrAS.f_deflate) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14 x15 x16 x17 x18
             (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x25c)) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG F fc pv lvl strategy Q m x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26
    x27 x28 x29 x30 x31 RIMG K.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.
Lemma apa_retA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (pv S lvl strategy drc ai : Z)
    (Q : machine_state -> Prop) (m : mem) (bs ml pm ma ss msx la pl mc mlz lv st gm nm : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x21 x25 x26 x27 x28 x29 x30 x31 : word),
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG pv 112 -> rng RNG (shadow_of pv) 14 -> rng RNG S 5968 ->
  rng RNG (shadow_of S) 746 ->
  0 < pv -> pv mod 8 = 0 -> amem_rng pv 112 -> 0 < S -> S mod 8 = 0 -> amem_rng S 5968 ->
  rw_cells psegsAS m (pv + 8) [C4 (Z_to_bv 64 ai)] ->
  rw_cells psegsAS m (S + 152)
    (drA_ms (Z_to_bv 64 bs) (Z_to_bv 64 ml) (Z_to_bv 64 pm) (Z_to_bv 64 ma) (Z_to_bv 64 ss) (Z_to_bv 64 msx)
            (Z_to_bv 64 la) (Z_to_bv 64 pl) (Z_to_bv 64 mc) (Z_to_bv 64 mlz) (Z_to_bv 64 lv) (Z_to_bv 64 st)
            (Z_to_bv 64 gm) (Z_to_bv 64 nm)) ->
  shz0 psegsAS m pv 112 -> shz0 psegsAS m S 5968 ->
  -2 ^ 31 <= drc < 2 ^ 31 -> -2 ^ 31 <= ai < 2 ^ 31 -> 0 <= ss < 2 ^ 31 -> -2 ^ 62 <= bs < 2 ^ 62 -> 0 <= la < 2 ^ 31 ->
  (forall y11 y12 y13 : word, drc = -2 ->
     evtF psegsAS RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 (-2)) y11 y12 y13 x14 x15 x16 x17
                (Z_to_bv 64 (S + 196)) (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (Z.shiftr (S + 196) 3))
                (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrAS.f_deflateParams + 0xb4)) fc None m (seg_rom psegsAS))) ->
  (forall y13 y14 y15 y16 : word, drc <> -2 -> (ai <> 0 \/ ss - bs + la <> 0) ->
     evtF psegsAS RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 (-5)) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) y13 y14
                y15 y16 x17 (Z_to_bv 64 (S + 196)) (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21
                (Z_to_bv 64 (Z.shiftr (S + 196) 3)) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrAS.f_deflateParams + 0xb4)) fc None m (seg_rom psegsAS))) ->
  (forall y10 y13 y14 y15 y16 : word, drc <> -2 -> ai = 0 -> ss - bs + la = 0 ->
     evtF psegsAS RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) y10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) y13 y14
                y15 y16 x17 (Z_to_bv 64 (S + 196)) (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21
                (Z_to_bv 64 (Z.shiftr (S + 196) 3)) (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x1e8)) fc None m (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 drc) x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 (S + 196)) (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (Z.shiftr (S + 196) 3))
             (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x270)) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG F fc pv S lvl strategy drc ai Q m bs ml pm ma ss msx la pl mc mlz lv st gm nm x1 x2 x3 x4 x5 x6 x7 x8 x11 x12
    x13 x14 x15 x16 x17 x21 x25 x26 x27 x28 x29 x30 x31 RIMG RPV RPVS RS RSS PV0 PV8 PVM S0 S8 SM CAI CM SZP SZS RCR AIR
    SSR BSR LAR KE2 KE5 KOK.
  unfold drA_ms in CM.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS.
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
  zstep. zstep. zstep.
  destruct (Z.eq_dec drc (-2)) as [E2|E2].
  { subst drc. rewrite ZdParamsA2.eqb_lit_eqA. apply KE2. reflexivity. }
  rewrite (ZdParamsA1.eqb_lit_neqA drc (-2)) by lia.
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 8) 1. sh_rd SZP 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small ai) by lia. zstep. zstep.
  destruct (Z.eq_dec ai 0) as [A0|A0].
  2:{ rewrite (ZdParamsA1.eqb_lit_neqA ai 0) by lia. cbn [negb]. apply KE5; [exact E2 | left; exact A0]. }
  subst ai. rewrite ZdParamsA2.eqb_lit_eqA. cbn [negb].
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS 21. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 152) 19. sh_rd SZS 19. zstep. zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS 22. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
  replace (bv_unsigned (zx32 (Z_to_bv 64 la))) with la
    by (unfold zx32; rewrite (unsigned_lit la) by (clear - LAR; lia); rewrite (Z.mod_small la) by (clear - LAR; lia);
        rewrite unsigned_lit by (clear - LAR; lia); reflexivity).
  replace (bv_unsigned (zx32 (Z_to_bv 64 ss))) with ss
    by (unfold zx32; rewrite (unsigned_lit ss) by (clear - SSR; lia); rewrite (Z.mod_small ss) by (clear - SSR; lia);
        rewrite unsigned_lit by (clear - SSR; lia); reflexivity).
  replace (Z_to_bv 64 (ss - Z.land bs 18446744073709551615)) with (Z_to_bv 64 (ss - bs))
    by (apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia;
        clear - SSR BSR; Z.div_mod_to_equations; lia).
  rewrite ?Z.sub_0_l.
  rewrite sub_neg_eqA by lia.
  destruct (Z.eqb_spec (ss - bs + la) 0) as [EZ|EZ]; cbn [negb].
  -
    zstep. apply KOK; [exact E2 | reflexivity | exact EZ].
  - apply KE5; [exact E2 | right; exact EZ].
Qed.
End Walk.
