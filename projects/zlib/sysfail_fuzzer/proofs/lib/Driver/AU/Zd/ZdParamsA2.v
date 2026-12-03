(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdReset2A1.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_drStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation mem := (word -> option byte).
Definition cfg_fcellA (l : Z) : list cell := [C8 (Z_to_bv 64 (DeflPremA.cfg_funcA l))].
Lemma cfg_funcA_ro : forall (m : mem) l, DeflPremA.relro_noneA m -> 0 <= l <= 9 ->
  ro_cells psegsAUS m (AddrAUS.d_configuration_table + (16 * l + 8)) (cfg_fcellA l).
Proof.
  intros m l HR Hl.
  assert (RT : ro_cells psegsAUS m AddrAUS.d_configuration_table [CB 160 ZdReset2A1.cfg_tab_bytesAU]).
  { apply (ZdReset2A1.RelroR15.ro_CB_relroA m); [| vm_compute; reflexivity | unfold ABase.ARELRO_LO; lia | unfold ABase.ARELRO_HI; lia].
    intros i Hi. apply HR. unfold ABase.ARELRO_LO, ABase.ARELRO_HI in *. lia. }
  destruct RT as (_ & B). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  assert (SPL : ZdReset2A1.cfg_tab_bytesAU = firstn (Z.to_nat (16 * l + 8)) ZdReset2A1.cfg_tab_bytesAU
                                          ++ cells_bytes (cfg_fcellA l)
                                          ++ skipn (Z.to_nat (16 * l + 8) + 8) ZdReset2A1.cfg_tab_bytesAU).
  { assert (HIN : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
    destruct HIN as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]].
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]). }
  rewrite SPL in B. apply Mem.bytes_at_app in B as [_ B]. apply Mem.bytes_at_app in B as [B _].
  rewrite firstn_length_le in B by (unfold ZdReset2A1.cfg_tab_bytesAU; cbn [length]; lia).
  rewrite Z2Nat.id in B by lia.
  split; [cbn; tauto | exact B].
Qed.
Lemma cfg_funcA_range : forall l, 0 < DeflPremA.cfg_funcA l < 2 ^ 31.
Proof. intros l. unfold DeflPremA.cfg_funcA. destruct (l =? 0); [| destruct (l <=? 3)]; vm_compute; split; reflexivity. Qed.
Lemma eqb_lit_eqA : forall x, bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 x) = true.
Proof. intros x. unfold bv_eqb. apply Z.eqb_refl. Qed.
Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_back E X B a k :=
  replace (X + k) with (Z.shiftr a 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.
Local Ltac cfg_lit :=
  let w := eval vm_compute in ((AddrAUS.d_configuration_table + 8) / 8 + 2147450880) in
  change ((AddrAUS.d_configuration_table + 8) / 8 + 2147450880) with w.
Section Walk.
Context {rc : runConstT}.
Lemma apa_lfA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp S lf : Z) (Q : machine_state -> Prop)
    (m : mem) (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) 746 ->
  0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 76) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 lf)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 5968 -> -2 ^ 31 <= lf < 2 ^ 31 ->
  (forall y14 : word, lf = -2 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 x11 x12 (Z_to_bv 64 (-2)) y14 x15 x16 x17 x18 x19
                (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateParams + 0x228)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  (lf <> -2 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 x11 x12 (Z_to_bv 64 lf) (Z_to_bv 64 (-2)) x15 x16 x17 x18 x19
                (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateParams + 0x290)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 2147450880)
             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateParams + 0x208)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG F fc sp S lf Q m x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 RIMG RS RSS S0 S8 S47 CLF SZS LFR KS KF.
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep. sx0.
  zstep. if_false. zstep. rewrite (sx32_small lf) by lia. zstep. zstep.
  destruct (Z.eq_dec lf (-2)) as [EL|EL].
  - subst lf. rewrite eqb_lit_eqA. cbn [negb]. apply KS. reflexivity.
  - rewrite (ZdParamsA1.eqb_lit_neqA lf (-2)) by lia. cbn [negb]. apply KF. exact EL.
Qed.
Lemma cfg_shc8 : forall cb l, cb = AddrAUS.d_configuration_table + 16 * l -> 0 <= l <= 9 -> (cb + 8) ≫ 3 + 2147450880 = ((AddrAUS.d_configuration_table + 8) / 8 + 2147450880) + 2 * l.
Proof.
  intros cb l -> Hl. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.
Lemma apa_cmpA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (pv S lvl strategy st0 lv0 za zf : Z)
    (Q : machine_state -> Prop) (m : mem) (bs ml pm ma ss msx la pl mc mlz gm nm : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) 746 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of AddrAUS.img_lo) ((AddrAUS.img_hi - AddrAUS.img_lo) / 8) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG pv 112 -> 0 < pv -> pv mod 8 = 0 -> pv + 112 <= 2 ^ 47 ->
  0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 za); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 zf)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 152) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drStmtS.drA_ms bs ml pm ma ss msx la pl mc mlz (Z_to_bv 64 lv0) (Z_to_bv 64 st0) gm nm) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_configuration_table 160 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.relro_noneA m ->
  0 <= lv0 <= 9 -> 0 <= lvl <= 9 -> 0 <= strategy <= 4 -> -2 ^ 31 <= st0 < 2 ^ 31 ->
  (forall y13 y14 y15 : word, strategy = st0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.cfg_funcA lv0 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.cfg_funcA lvl ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy)
                y13 y14 y15 x16 x17 (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880)
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 200))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 196)))
                (Z_to_bv 64 AddrAUS.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAUS.d_configuration_table)) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateParams + 0x228)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  (forall y13 y14 y15 : word, strategy <> st0 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.cfg_funcA lv0 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.cfg_funcA lvl ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy)
                y13 y14 y15 x16 x17 (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880)
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 200))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 196)))
                (Z_to_bv 64 AddrAUS.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAUS.d_configuration_table)) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateParams + 0x208)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 (Z_to_bv 64 (pv + 56)) x15 x16 x17
             x18 x19 (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateParams + 0x164)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG F fc pv S lvl strategy st0 lv0 za zf Q m bs ml pm ma ss msx la pl mc mlz gm nm x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x15 x16 x17 x18 x19 x21 x22 x23
    x24 x25 x26 x27 x28 x29 x30 x31 RIMG RS RSS RCS RPV PV0 PV8 PV47 S0 S8 S47 ZS CLS SZS SZC HR LV0 LVL STR ST0 KE KC.
  unfold A_drStmtS.drA_ms in CLS.
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  unfold shz0 in SZS, SZC. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al AddrAUS.d_configuration_table 160) in SZC by (vm_compute; try reflexivity; discriminate).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS. change (Z.to_nat (160 / 8)) with 20%nat in SZC.
  unfold shadow_of in SZS, SZC, RSS, RCS |- *. unfold SHB in SZS, SZC, RSS, RCS |- *.
  let v := eval vm_compute in (Z.shiftr AddrAUS.d_configuration_table 3 + 2147450880) in
    change (Z.shiftr AddrAUS.d_configuration_table 3 + 2147450880) with v in SZC.
  let a := eval vm_compute in (Z.shiftr AddrAUS.img_lo 3 + 2147450880) in
    change (Z.shiftr AddrAUS.img_lo 3 + 2147450880) with a in RCS.
  let n := eval vm_compute in ((AddrAUS.img_hi - AddrAUS.img_lo) / 8) in
    change ((AddrAUS.img_hi - AddrAUS.img_lo) / 8) with n in RCS.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (HN20 : Z.of_nat (length (repeat (Z_to_bv 8 0) 20)) = 20) by (rewrite repeat_length; reflexivity).
  pose proof (cfg_funcA_ro m lv0 HR LV0) as R0. pose proof (cfg_funcA_ro m lvl HR LVL) as R1.
  unfold cfg_fcellA in R0, R1.
  pose proof (cfg_funcA_range lv0) as F0. pose proof (cfg_funcA_range lvl) as F1.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  zstep. zstep. brF_f KTa. clear KTa. zstep. zstep. brF_f KTb. clear KTb.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 196) 24. sh_rd SZS 24. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small lv0) by lia. zstep. zstep. brF_f KTc. clear KTc.
  zstep. rewrite (shl4_mul lv0) by lia. zstep. zstep. zstep. zstep. brF_f KTd. clear KTd.
  zstep. remember (AddrAUS.d_configuration_table + 16 * lv0) as cb0 eqn:Ecb0 in *. zstep. zstep. zstep.
  rewrite (cfg_shc8 cb0 lv0 Ecb0) by lia. cfg_lit. sh_rd SZC (2 * lv0 + 1). zstep. zstep. if_false.
  replace (AddrAUS.d_configuration_table + (16 * lv0 + 8)) with (cb0 + 8) in R0 by (rewrite Ecb0; lia).
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 200) 25. sh_rd SZS 25. zstep. sx0. zstep. zstep. if_false.
  zstep. rewrite (sx32_small st0) by lia. zstep.
  sh_back ESVS SVS S (S + 200) 25. sh_back ESVS SVS S (S + 196) 24.
  destruct (Z.eq_dec strategy st0) as [ES|ES].
  2:{ rewrite (ZdParamsA1.eqb_lit_neqA strategy st0) by lia. cbn [negb]. apply KC. left. exact ES. }
  subst st0. rewrite eqb_lit_eqA. cbn [negb].
  zstep. rewrite (shl4_mul lvl) by lia. zstep. brF_f KTe. clear KTe.
  zstep. remember (AddrAUS.d_configuration_table + 16 * lvl) as cb1 eqn:Ecb1 in *. zstep. zstep. zstep.
  rewrite (cfg_shc8 cb1 lvl Ecb1) by lia. cfg_lit. sh_rd SZC (2 * lvl + 1). zstep. zstep. if_false.
  replace (AddrAUS.d_configuration_table + (16 * lvl + 8)) with (cb1 + 8) in R1 by (rewrite Ecb1; lia).
  zstep. zstep.
  destruct (Z.eq_dec (DeflPremA.cfg_funcA lv0) (DeflPremA.cfg_funcA lvl)) as [EF|EF].
  - rewrite EF, eqb_lit_eqA. apply KE; [reflexivity | exact EF].
  - rewrite (ZdParamsA1.eqb_lit_neqA (DeflPremA.cfg_funcA lv0) (DeflPremA.cfg_funcA lvl)) by lia.
    apply KC. right. exact EF.
Qed.
End Walk.
