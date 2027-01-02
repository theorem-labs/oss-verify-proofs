(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate BtA_17 to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/BuildTree6u_9.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require BtA_2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require BtA_3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require BtA_10. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require BtA_12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require BtA_16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_1 BuildTree6u_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac symex_read_hook ::= bt_read_hook.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp sa : Z).
Variable (t : tree_id).
Variable (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation U := (bt_upd ds t).

Hypothesis HH : BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Let HLb : BRH F S p PBL := bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp BT_FRAME6a := bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : amem_rng (sp - BT_FRAME6a) BT_FRAME6a := bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 320 <= sa <= sp - 288 := bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - BT_FRAME6a) BT_FRAME6a := bta_rF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

Local Abbreviation GB := (BtA_1.GB S).
Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp).
Local Abbreviation LOC := (BtA_1.LOC S sa t).
Local Abbreviation L1REGS := (BtA_1.L1REGS S t).
Local Abbreviation P2REGS := (BtA_1.P2REGS S sa t).
Local Abbreviation LOC3 := (BtA_3.LOC3 S sa t).
Local Abbreviation LOCG := (BtA_10.LOCG S sa t).
Local Abbreviation stF := (BuildTree6u_1.stF t).
Local Abbreviation FB := BuildTree6u_1.FB.
Local Abbreviation tsize_elems := (BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (BuildTree6u_1.elems_range t).
Local Abbreviation toff_mod4 := (BuildTree6u_1.toff_mod4 t).

Lemma ci_shz2 : forall m1 m X, CI m1 m X -> shz0 s6a_segs m1 S dsl_SIZE -> shz0 s6a_segs m S dsl_SIZE.
Proof. exact (BtA_1.ci_shz F mem0 mem S p PBL ds ra sp sa RNG HH). Qed.
Lemma LOC_keep2 : forall m1 m Fv FBa, agree_out GB m1 m -> LOC m1 Fv FBa -> LOC m Fv FBa.
Proof. exact (BtA_1.LOC_keep F mem0 mem S p PBL ds ra sp sa t RNG HH). Qed.
Lemma HRSd2 : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact (bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH)]. Qed.

Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shz2 _ _ _ HC HZ) as HSZ; unfold dsl_SIZE in HSZ;
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold mapped, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  clear Hsc Har;
  let HFf := fresh "HFf" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in let Hsp' := fresh "Hsp'" in
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP); unfold BT_FRAME6a, dsl_SIZE in Hsp', HFf, HfS, HfP;
  let APS := fresh "AP_SP" in assert (APS : apz S 5968 PB PBL) by (unfold apz; lia);
  let APF := fresh "AP_FS" in assert (APF : apz (sp - 4608) 4608 S 5968) by (unfold apz; lia);
  let APP := fresh "AP_FP" in assert (APP : apz (sp - 4608) 4608 PB PBL) by (unfold apz; lia);
  clear HD HfS HfP;
  let BS := fresh "BS" in
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X; lia);
  let BF := fresh "BF" in
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47) by (pose proof HAF as X; unfold amem_rng, SHB, HIGHMEM_LO, BT_FRAME6a in X; lia);
  let HAS5 := fresh "HAS5" in assert (HAS5 : amem_rng S 5968) by exact HAS;
  let HAS5' := fresh "HAS5'" in assert (HAS5' : amem_rng S 5968) by exact HAS;
  let HAF5 := fresh "HAF5" in assert (HAF5 : amem_rng (sp - 4608) 4608) by exact HAF;
  let HRS5 := fresh "HRS5" in assert (HRS5 : rng RNG S 5968) by exact HRS;
  let HRF5 := fresh "HRF5" in assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF;
  let HRSd := fresh "HRSd" in pose proof HRSd2 as HRSd;
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa'.

Local Ltac bt_side_closerL :=
  try solve [ assumption
            | bt_nf; bt_vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; bt_nf; lia | reflexivity
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | sh_rd
            | sh_sep
            | bt_nf; symex_read_auto
            | bt_nf; bt_vfix; symex_read_auto
            | bt_nf; bt_vfix; symex_store_auto
            | bt_nf; bt_vfix; symex_sok_auto
            | change (2 ^ 3) with 8 in *; zcond_close
            | intros; bt_nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia]
            | symexF_acc
            | bt_apz_lia
            | bt_apz_div
            | bt_div_lia0 ].
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac sxF_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sxF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sxF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_acc := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac lia_ndE := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_bandE := repeat match goal with H : _ \/ _ |- _ => lazymatch type of H with context [17594333495296] => fail | _ => clear H end end; lia.
Local Ltac sh_rd_pkE :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      match goal with
      | H : shz0 segs m ?P ?len |- _ =>
          lazymatch x with context [P] => idtac end; apply (sh0_rd segs m P len x H); lia_ndE
      end
  end.
Local Ltac sh_rd_pkbE :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      match goal with
      | H : shz0 segs m ?P ?len |- _ =>
          lazymatch x with context [P] => idtac end; apply (sh0_rd segs m P len x H); lia_bandE
      end
  end.
Local Ltac bt_div_monoL :=
  lazymatch goal with
  | |- ?a / 2 ^ 3 + ?k <= ?x / 2 ^ 3 + ?k /\ ?x / 2 ^ 3 + ?k + _ <= ?a / 2 ^ 3 + ?k + (?b / 2 ^ 3 - ?a / 2 ^ 3 + 1) =>
      let H1 := fresh "HDM" in let H2 := fresh "HDM" in
      assert (H1 : a / 2 ^ 3 <= x / 2 ^ 3) by (apply Z.div_le_mono; lia);
      assert (H2 : x / 2 ^ 3 <= b / 2 ^ 3) by (apply Z.div_le_mono; lia);
      lia
  end.
Local Ltac bt_acc_hookL :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          first [ (match goal with H : rng RNG (_ / 2 ^ 3 + _) _ |- _ =>
                    eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | solve [bt_div_monoL]] end)
                | bt_acc_hook ]
      | context [sp] =>
          first [ match goal with H : rng RNG (sp - _) _ |- _ =>
                    eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia] end
                | bt_acc_hook ]
      | context [S] =>
          first [ (match goal with H : rng RNG S _ |- _ =>
                    eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia] end)
                | bt_acc_hook ]
      | _ => bt_acc_hook
      end
  end.
Local Ltac is_arithL T :=
  lazymatch T with
  | ?A /\ ?B => is_arithL A; is_arithL B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac clear_nadivL :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithL T then fail else
             lazymatch T with context [Z.div _ _] => clear H | context [Z.modulo _ _] => clear H end
         end.
Local Ltac bt_acc_divM :=
  lazymatch goal with
  | |- acc_in ?RNG (_, ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
          eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
            [exact H | reflexivity | lia | (clear_nadivL; Z.div_mod_to_equations; lia)]
      end
  end.
Local Ltac symexF_acc_hook0 ::= fail.
Local Ltac rg_tailE := match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closerL end.
Local Ltac acc_oneE := symex_cbn; try (symexF_acc); rg_tailE.
Local Ltac acc_skipE := symex_cbn; rg_tailE.
Local Ltac sok_preE := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac sok_oneE :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto; rg_tailE.
Local Ltac sto_fastE :=
  apply symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx; match goal with W : forall y, _ -> ?mm y <> None |- _ => apply W; clear - Hx; lia end ].
Local Ltac sto_bandE :=
  apply symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx; match goal with W : forall y, _ -> ?mm y <> None |- _ => apply W; lia_bandE end ].
Local Ltac sok_stoE :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]);
  first [ solve [sto_fastE] | solve [sto_bandE] | (symex_auto; rg_tailE) ].
Local Ltac fb_preE := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac fb_oneE := try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto; rg_tailE.
Local Ltac vb_preE := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac vb_oneE := try exact I; symex_auto; rg_tailE.
Local Ltac scgE := symex_cbn; symex_auto; rg_tailE.
Local Ltac bt_runL C vb fuel dirs rds pins pv stf RNG :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals stf F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => bt_side_closerL
  end.
Local Ltac bt_runL_open C vb fuel dirs rds pins pv stf RNG :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals stf F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run C vb fuel dirs rds pins pv FC DL HP DP BC := bt_runL C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.
Local Ltac run_open C vb fuel dirs rds pins pv FC DL HP DP BC := bt_runL_open C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.

Local Abbreviation ML := (sd_max_length t).
Local Abbreviation BASE := (sd_extra_base t).
Local Abbreviation xbits := (GenBitlenModel.xbits t).
Local Abbreviation GBASE := (BtA_12.GBASE S sa t).
Local Abbreviation GLR := (BtA_12.GLR S sa t).
Local Abbreviation GLL := (BtA_12.GLL S sa t).
Local Abbreviation GLB := (BtA_12.GLB S sa t).
Local Abbreviation GLX := (BtA_12.GLX S sa t).

Lemma wrap16_sx_addkA : forall a k, wrap16 (szwrap 16 a + k) = wrap16 (a + k).
Proof using S sa.
  intros a k. rewrite !wrap16_mod.
  rewrite Z.add_mod, szwrap_eqm, <- Z.add_mod by lia. reflexivity.
Qed.

Lemma bc_readA : forall m BC i a, cells s6a_segs m (S + 2976) 2 2 16 (arr_get BC) -> 0 <= i < 16 ->
  0 <= arr_get BC i < 65536 -> a = S + i * 2 ^ 1 + 2976 ->
  exists bs, rdn s6a_segs m (zw a) 2 = Some bs /\ bytes_le_to_Z bs = pb BC i.
Proof.
  intros m BC i a Hc Hi Hr ->. unfold pb. rewrite Z.mod_small by exact Hr.
  replace (S + i * 2 ^ 1 + 2976) with (S + 2976 + 2 * i) by lia.
  apply (cells_read_small s6a_segs m (S + 2976) 2 2 16 (arr_get BC) i Hc Hi). cbn. lia.
Qed.

Lemma shrd_k : forall m a x k, cell s6a_segs m (shadow_of x) 1 k -> 0 <= k < 8 -> a = x / 2 ^ 3 + 2147450880 ->
  exists bs, rdn s6a_segs m (zw a) 1 = Some bs /\ bytes_le_to_Z bs = k.
Proof.
  intros m a x k Hc Hk ->. rewrite <- shadow_of_div. exists (Z_to_le_bytes 1 k). split; [exact Hc|].
  rewrite bytes_le_to_Z_of_Z. apply Z.mod_small. cbn. lia.
Qed.
Lemma ml_rangeA : 7 <= ML <= 15.
Proof. clear - t. destruct t; cbn; unfold MAX_BITS, MAX_BL_BITS; lia. Qed.
Lemma base_rangeA : 0 <= BASE < 300 /\ BASE < E.
Proof. pose proof elems_range. destruct t; cbn in *; unfold LITERALS, L_CODES, LENGTH_CODES in *; lia. Qed.
Lemma xbits_rangeA : forall n, 0 <= xbits n < 16.
Proof.
  intros n. unfold GenBitlenModel.xbits. destruct (BASE <=? n); [|lia].
  pose proof (extra_lbits_bound (n - BASE)). pose proof (extra_dbits_bound (n - BASE)).
  pose proof (extra_blbits_bound (n - BASE)).
  destruct t; cbn [sd_extra_bits]; lia.
Qed.
Lemma EXP_rangeA : AddrAS.d_extra_lbits <= EXP R6a t /\ EXP R6a t + 4 * (E - BASE) <= AddrAS.d_extra_blbits + 0x4c /\ EXP R6a t mod 8 = 0.
Proof.
  clear - t. destruct t; cbn; unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES;
    repeat split; try lia; reflexivity.
Qed.
Lemma extra_readA : forall m i a, trees_rod_clearA m -> 0 <= i < E - BASE -> a = EXP R6a t + i * 2 ^ 2 ->
  exists bs, rdn s6a_segs m (zw a) 4 = Some bs /\ bytes_le_to_Z bs = arr_get (sd_extra_bits t) i mod 2 ^ 32.
Proof.
  intros m i a HRC Hi ->.
  destruct t; cbn [TreesRod.EXP sd_extra_bits sd_elems sd_extra_base] in *;
    unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES in *.
  - pose proof (extra_lbits_bound i). rewrite Z.mod_small by lia.
    apply (extra_lbits_readA s6a_segs m trodA_ok6a HRC i); cbn; lia.
  - pose proof (extra_dbits_bound i). rewrite Z.mod_small by lia.
    apply (extra_dbits_readA s6a_segs m trodA_ok6a HRC i); cbn; lia.
  - pose proof (extra_blbits_bound i). rewrite Z.mod_small by lia.
    apply (extra_blbits_readA s6a_segs m trodA_ok6a HRC i); cbn; lia.
Qed.

Lemma LOCG_keep3 : forall m1 m Fv FBa mc, agree_out GB m1 m -> LOCG m1 Fv FBa mc -> LOCG m Fv FBa mc.
Proof. exact (BtA_10.LOCG_keep F mem0 mem S p PBL ds ra sp sa t RNG HH). Qed.

Local Ltac gregs HR Hfr := unfold BtA_12.GLX, BtA_12.GLB, BtA_12.GLL, BtA_12.GLR, BtA_12.GBASE; bt_regs_of HR Hfr.

Local Ltac nf_in H :=
  let T := type of H in let T' := eval cbn [BuildTree6u_1.stF] in T in symex_recast H T'.

Local Ltac vclose :=
  lazymatch goal with
  | H : mstepsF _ _ _ _ |- _ => fail
  | |- _ => bt_nf;
            first [ eapply bc_readA; [eassumption | lia | lia | lia]
                  | bt_vfix; rewrite ?(szwrap_small 32) by lia; rewrite ?Z.mod_small by lia;
                    first [ bt_apz_lia | sh_sep | solve [bt_div_monoL] | split; bt_div_lia0 | bt_acc_hookL ] ]
  end.

Local Abbreviation H1O := (BtA_16.H1O S sa t).

Definition OB (R : bvmap 5 word) (MC : Z) : Prop :=
  getr R 24 = zw (S + 2976) /\ getr R 23 = zw T /\ getr R 25 = zw MC /\ getr R 20 = zw (S + 5912)
  /\ getr R 26 = zw 2147450880 /\ getr R 9 = zw sa /\ getr R 14 = zw (S + 3004) /\ getr R 12 = zw (S + 3004)
  /\ getr R 15 = zw ((S + 5912) / 2 ^ 3 + 2147450880).

Definition O3 (R : bvmap 5 word) (MC bits h : Z) : Prop := OB R MC /\ getr R 22 = zw bits /\ getr R 13 = zw h.

Definition I3 (R : bvmap 5 word) (MC bits n h : Z) : Prop :=
  O3 R MC bits h /\ getr R 16 = zw n /\ getr R 10 = zw (S + 3004 + 4 * h) /\ getr R 11 = zw (S + 3004 + 4 * h).

Definition OBP : list (Z * expr) :=
  [(24, EAdd (EVar 32) (ELit 2976)); (23, EVar 33); (25, EVar 37); (20, EAdd (EVar 32) (ELit 5912));
   (26, ELit 2147450880); (9, EVar 34); (14, EAdd (EVar 32) (ELit 3004)); (12, EAdd (EVar 32) (ELit 3004));
   (15, EAdd (EShr (EAdd (EVar 32) (ELit 5912)) 3) (ELit 2147450880))].
Definition O3P : list (Z * expr) := OBP ++ [(22, EVar 38); (13, EVar 36)].
Definition I3P : list (Z * expr) :=
  O3P ++ [(16, EVar 39); (10, EAdd (EAdd (EVar 32) (ELit 3004)) (EShl (EVar 36) 2));
          (11, EAdd (EAdd (EVar 32) (ELit 3004)) (EShl (EVar 36) 2))].

Definition VBq : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 16); (36%nat, 600); (37%nat, 600); (38%nat, 16);
   (39%nat, 65536); (40%nat, 2 ^ 64)].

Local Ltac oregs HR Hfr := unfold I3, O3, OB; bt_regs_of HR Hfr.

Local Ltac blk_finG Hms HB HRC HAG MS MP MF HFf ks pure tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ split; [bt_ci_tower HB HRC HAG MS MP MF HFf M ks | pure] | tregs ]
  end.
Local Ltac oclose :=
  lazymatch goal with
  | H : mstepsF _ _ _ _ |- _ => fail
  | |- _ => first [ f_equal; bt_nf; rewrite ?(szwrap_small 32) by lia; first [lia | f_equal; f_equal; lia]
                  | apply bv_eq; vm_compute; reflexivity ]
  end.

Section H2.
Variables (FC HP : arr) (HL HM : Z) (DP BC : arr) (SL MC : Z) (Fv FBa mc : Z).
Local Abbreviation W DL OL := (U FC DL HP HL HM DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis LHP : arr_len HP = 573.
Hypothesis Hmc : 0 <= MC < E.
Hypothesis RBC : forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536.
Hypothesis LBC : arr_len BC = 16.

Definition GI2 (m1 m : word -> option byte) (DL : arr) (OL : Z) : Prop :=
  CI m1 m (W DL OL) /\ (forall i, 0 <= i < tsize t -> 0 <= arr_get DL i < 65536) /\ arr_len DL = tsize t
  /\ 0 <= OL < 2 ^ 64.

Definition QO : Z := (addr! (AddrAS.f_build_tree + 0x1514)).
Definition btCq0 : cfg := CFG FB [] [EVar 1%nat] [QO] [].

Lemma q2_entryA : forall regs m1 m DL OL ovf,
  GI2 m1 m DL OL -> LOCG m1 Fv FBa mc -> 0 <= FBa < 2 ^ 63 -> H1O regs MC FBa ovf ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x14e4)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAS.f_build_tree + 0x1514)) : word) m s6a_rom)
    /\ O3 R MC ML 573
    /\ (forall r : reg, reg_in r [10; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m DL OL ovf (HC & RDL & LDL & ROL) HLG HFBa HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOCG_keep3 m1 m Fv FBa mc HAG0 HLG)
    as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104 & D72 & D136 & D112 & D40 & D48 & D80 & D32).
  clear HAG0.
  pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsa as Hsa'.
  pose proof Hcf as (Hsp' & _). unfold BT_FRAME6a in Hsp'.
  assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF.
  pose proof ml_rangeA as Hml. pose proof elems_range as He.
  pose proof HR0 as ((P10 & P16 & P17 & P6 & P12 & P13 & P24 & P26 & P9 & P22 & P23 & P25 & P20 & P14 & P27) & P15).
  bt_runL_open btCq0 VBq 20%nat [false] [RVal (EVar 32); RVal (EAdd (EVar 32) (ELit 2047))]
      [(22, EVar 35); (24, EAdd (EVar 32) (ELit 2976)); (14, ELit 2976); (9, EVar 34); (26, ELit 2147450880);
       (20, EAdd (EVar 32) (ELit 5912)); (23, EVar 33); (25, EVar 37)]
      [S; T; sa; ML; 0; MC; 0; 0; 0] (stF FC DL HP DP BC) RNG.
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
  6-7: acc_oneE.
  5: sok_preE.
  5: sok_oneE.
  4: fb_preE.
  9-11: fb_oneE.
  7-8: fb_oneE.
  5-6: fb_oneE.
  4: fb_oneE.
  3: (sxF_vb; rg_tailE).
  2: (sxF_pins; rg_tailE).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
  1-3: scgE.
  bt_blk_nomem Hms ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
  all: try oclose.
Qed.

Definition QL : Z := (addr! (AddrAS.f_build_tree + 0x150c)).
Definition QI : Z := (addr! (AddrAS.f_build_tree + 0x1550)).
Definition btCq1 : cfg := CFG FB [] [EVar 1%nat] [QL; QI] [].

Lemma q2_outerA : forall regs m1 m DL OL bits h,
  GI2 m1 m DL OL -> shz0 s6a_segs m1 S dsl_SIZE -> 1 <= bits <= ML -> 0 <= h <= 573 ->
  O3 regs MC bits h ->
  let n := arr_get BC bits in
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x1514)) : word) m s6a_rom)
            (mkst R (if n =? 0 then ((waddr! (AddrAS.f_build_tree + 0x150c)) : word)
                     else ((waddr! (AddrAS.f_build_tree + 0x1550)) : word)) m s6a_rom)
    /\ (if n =? 0 then O3 R MC bits h else I3 R MC bits n h)
    /\ (forall r : reg, reg_in r [10; 11; 16]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m DL OL bits h (HC & RDL & LDL & ROL) HZ Hbits Hh HR0.
  open_ci HC HZ.
  pose proof ml_rangeA as Hml.
  pose proof HR0 as ((P24 & P23 & P25 & P20 & P26 & P9 & P14 & P12 & P15) & P22 & P13).
  assert (Vb : pb BC bits = arr_get BC bits)
    by (apply (pb_get BC); [intros q Hq; apply RBC; rewrite <- LBC; exact Hq | rewrite LBC; lia]).
  pose proof (RBC bits ltac:(lia)) as Rb.
  cbv zeta. destruct (Z.eqb_spec (arr_get BC bits) 0) as [Cz|Cz].
  - run_open btCq1 VBq 20%nat [false; false] [RVal (ELit 0); RVal (EApp1 4 (EVar 38))] O3P
        [S; T; sa; ML; h; MC; bits; 0; 0] FC DL HP DP BC.
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
    6-7: acc_oneE.
    5: sok_preE.
    5-6: sok_oneE.
    4: (sxF_fb; rg_tailE).
    3: (sxF_vb; rg_tailE).
    2: (sxF_pins; rg_tailE).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    4: scgE.
    3: symex_cbn.
    1-2: scgE.
    all: try (vclose).
    bt_blk_nomem Hms ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
    all: try oclose.
  - run_open btCq1 VBq 20%nat [false; true] [RVal (ELit 0); RVal (EApp1 4 (EVar 38))] O3P
        [S; T; sa; ML; h; MC; bits; 0; 0] FC DL HP DP BC.
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
    6-7: acc_oneE.
    5: sok_preE.
    5-6: sok_oneE.
    4: fb_preE.
    5-11: fb_oneE.
    4: fb_oneE.
    3: (sxF_vb; rg_tailE).
    2: (sxF_pins; rg_tailE).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    4: scgE.
    3: symex_cbn.
    1-2: scgE.
    all: try (vclose).
    bt_blk_nomem Hms ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
    all: try oclose. all: try (bt_nf; rewrite Vb; f_equal; lia).
Qed.

Definition QX : Z := (addr! (AddrAS.f_build_tree + 0x1624)).
Definition btCq2 : cfg := CFG FB [] [EVar 1%nat] [QO; QX] [].

Lemma q2_latchA : forall regs m bits h,
  1 <= bits <= ML -> 0 <= h <= 573 -> O3 regs MC bits h ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x150c)) : word) m s6a_rom)
            (mkst R (if bits - 1 =? 0 then ((waddr! (AddrAS.f_build_tree + 0x1624)) : word)
                     else ((waddr! (AddrAS.f_build_tree + 0x1514)) : word)) m s6a_rom)
    /\ O3 R MC (bits - 1) h
    /\ (forall r : reg, reg_in r [22]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m bits h Hbits Hh HR0.
  pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsa as Hsa'.
  pose proof Hcf as (Hsp' & _). unfold BT_FRAME6a in Hsp'.
  pose proof ml_rangeA as Hml. pose proof elems_range as He.
  pose proof HR0 as ((P24 & P23 & P25 & P20 & P26 & P9 & P14 & P12 & P15) & P22 & P13).
  destruct (Z.eqb_spec (bits - 1) 0) as [Cb|Cb].
  - bt_runL btCq2 VBq 10%nat [true] (@nil (option expr)) O3P [S; T; sa; ML; h; MC; bits; 0; 0]
        (stF (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0)) RNG.
    bt_blk_nomem Hms ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
    all: try oclose.
  - bt_runL btCq2 VBq 10%nat [false] (@nil (option expr)) O3P [S; T; sa; ML; h; MC; bits; 0; 0]
        (stF (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0)) RNG.
    bt_blk_nomem Hms ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
    all: try oclose.
Qed.

Definition btCq3 : cfg := CFG FB [] [EVar 1%nat] [QL; QI] [].

Lemma q2_stepA : forall regs m1 m DL OL bits n h,
  GI2 m1 m DL OL -> shz0 s6a_segs m1 S dsl_SIZE -> 1 <= bits <= ML -> 1 <= h <= 573 -> 1 <= n < 65536 ->
  0 <= arr_get HP (h - 1) < 573 ->
  I3 regs MC bits n h ->
  let m_ := arr_get HP (h - 1) in
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x1550)) : word) m s6a_rom)
            (mkst R (if MC <? m_ then ((waddr! (AddrAS.f_build_tree + 0x1550)) : word)
                     else if n - 1 =? 0 then ((waddr! (AddrAS.f_build_tree + 0x150c)) : word)
                     else ((waddr! (AddrAS.f_build_tree + 0x1550)) : word)) m' s6a_rom)
    /\ GI2 m1 m' (if MC <? m_ then DL else if arr_get DL m_ =? bits then DL else arr_set DL m_ (wrap16 bits))
                 (if MC <? m_ then OL else if arr_get DL m_ =? bits then OL
                  else wrap64 (OL + (bits - arr_get DL m_) * arr_get FC m_))
    /\ (if MC <? m_ then I3 R MC bits n (h - 1)
        else if n - 1 =? 0 then O3 R MC bits (h - 1) else I3 R MC bits (n - 1) (h - 1))
    /\ (forall r : reg, reg_in r [5; 6; 10; 11; 13; 16; 17]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m DL OL bits n h (HC & RDL & LDL & ROL) HZ Hbits Hh Hn Rm HR0.
  open_ci HC HZ.
  pose proof ml_rangeA as Hml.
  pose proof HR0 as (((P24 & P23 & P25 & P20 & P26 & P9 & P14 & P12 & P15) & P22 & P13) & P16 & P10 & P11).
  assert (Vh : hv HP (h - 1) = arr_get HP (h - 1)) by (apply hv_get; lia).
  cbv zeta. set (m_ := arr_get HP (h - 1)) in *.
  destruct (Z.ltb_spec MC m_) as [Cm|Cm].
  - run_open btCq3 VBq 20%nat [false; true] [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1)))] I3P
        [S; T; sa; ML; h; MC; bits; n; OL] FC DL HP DP BC.
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
    6-7: acc_oneE.
    5: sok_preE.
    5-6: sok_oneE.
    4: fb_preE.
    6-11: fb_oneE.
    4-5: fb_oneE.
    3: (sxF_vb; rg_tailE).
    2: (sxF_pins; rg_tailE).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    4: scgE.
    3: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    1-2: scgE.
    all: try (vclose).
    exists R, m. split; [exact Hms|].
    split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | split; [exact RDL | split; [exact LDL | exact ROL]]]|].
    split; [oregs HR Hfr | bt_fr_weak Hfr].
    all: try oclose.
  - assert (Rm' : 0 <= m_ < tsize t).
    { pose proof tsize_elems as Hte2. pose proof elems_range as He2. lia. }
    assert (Vh' : hv HP (h - 1) = m_) by exact Vh.
    assert (Vd : pb DL m_ = arr_get DL m_)
      by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]).
    assert (Vf : pb FC m_ = arr_get FC m_)
      by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
    assert (Vd' : pb DL (hv HP (h - 1)) = arr_get DL m_) by (rewrite Vh'; exact Vd).
    assert (Vf' : pb FC (hv HP (h - 1)) = arr_get FC m_) by (rewrite Vh'; exact Vf).
    pose proof (RDL m_ Rm') as Rd. pose proof (RFC m_ Rm') as Rf.
    destruct (Z.eqb_spec (arr_get DL m_) bits) as [Ce|Ce]; destruct (Z.eqb_spec (n - 1) 0) as [Cn|Cn].
    + run_open btCq3 VBq 40%nat [false; false; false; true; true]
          [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1))); RVal (ELit 0);
           RVal (EApp1 1 (EApp1 2 (ESub (EVar 36) (ELit 1))))] I3P
          [S; T; sa; ML; h; MC; bits; n; OL] FC DL HP DP BC.
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
    9: acc_skipE.
    8: acc_skipE.
    6-7: acc_oneE.
    5: sok_preE.
    8: sok_oneE.
    7: sok_stoE.
    6: sok_oneE.
    5: sok_stoE.
    4: fb_preE.
    8-11: fb_oneE.
    5-7: fb_oneE.
    4: fb_oneE.
    3: (sxF_vb; rg_tailE).
    2: (sxF_pins; rg_tailE).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    9: (symex_cbn; first [ solve [bt_nf; bt_vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ]] | (symex_auto; rg_tailE) ]).
    8: scgE.
    7: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    6: scgE.
    5: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    4: scgE.
    3: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    1-2: scgE.
      all: try (vclose).
      exists R, m. split; [exact Hms|].
      split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | split; [exact RDL | split; [exact LDL | exact ROL]]]|].
      split; [oregs HR Hfr | bt_fr_weak Hfr].
      all: try oclose.
    + run_open btCq3 VBq 40%nat [false; false; false; true; false]
          [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1))); RVal (ELit 0);
           RVal (EApp1 1 (EApp1 2 (ESub (EVar 36) (ELit 1))))] I3P
          [S; T; sa; ML; h; MC; bits; n; OL] FC DL HP DP BC.
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
    9: acc_skipE.
    8: acc_skipE.
    6-7: acc_oneE.
    5: sok_preE.
    8: sok_oneE.
    7: sok_stoE.
    6: sok_oneE.
    5: sok_stoE.
    4: fb_preE.
    7-11: fb_oneE.
    4-6: fb_oneE.
    3: (sxF_vb; rg_tailE).
    2: (sxF_pins; rg_tailE).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    9: (symex_cbn; first [ solve [bt_nf; bt_vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ]] | (symex_auto; rg_tailE) ]).
    8: scgE.
    7: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    6: scgE.
    5: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    4: scgE.
    3: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    1-2: scgE.
      all: try (vclose).
      exists R, m. split; [exact Hms|].
      split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | split; [exact RDL | split; [exact LDL | exact ROL]]]|].
      split; [oregs HR Hfr | bt_fr_weak Hfr].
      all: try oclose.
    + run_open btCq3 VBq 60%nat [false; false; false; false; false; false; true; true]
          [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1))); RVal (ELit 0);
           RVal (EApp1 1 (EApp1 2 (ESub (EVar 36) (ELit 1)))); RVal (ELit 0); RVal (ELit 0);
           RVal (EApp1 0 (EApp1 2 (ESub (EVar 36) (ELit 1)))); RVal (EVar 40)] I3P
          [S; T; sa; ML; h; MC; bits; n; OL] FC DL HP DP BC.
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
    16: acc_skipE.
    15: acc_skipE.
    13-14: acc_oneE.
    12: acc_skipE.
    11: acc_oneE.
    10: acc_skipE.
    9: acc_skipE.
    8: acc_skipE.
    6-7: acc_oneE.
    5: sok_preE.
    11-13: sok_oneE.
    10: sok_stoE.
    9: sok_stoE.
    8: sok_oneE.
    7: sok_stoE.
    6: sok_oneE.
    5: sok_stoE.
    4: fb_preE.
    8-11: fb_oneE.
    5-7: fb_oneE.
    4: fb_oneE.
    3: (sxF_vb; rg_tailE).
    2: (sxF_pins; rg_tailE).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    17: (symex_cbn; first [ solve [bt_nf; bt_vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ]] | (symex_auto; rg_tailE) ]).
    16: scgE.
    15: symex_cbn.
    14: scgE.
    13: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    10-12: scgE.
    9: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    8: scgE.
    7: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    6: scgE.
    5: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    4: scgE.
    3: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    1-2: scgE.
      all: try (vclose).
      nf_in Hms. rewrite ?Vh, ?Vd, ?Vf in Hms.
      blk_finG Hms HB HRC HAG MS MP MF HFf [KOptW; KDl m_]
        ltac:(split; [intros i Hi; rewrite arr_get_set; destruct (_ && _);
                      [pose proof (wrap16_range bits); lia | apply RDL; exact Hi]
                     | split; [rewrite arr_len_set; exact LDL | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap64_range]])
        ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
      all: try (first [reflexivity | f_equal; lia | f_equal; ring]).
      all: try oclose.
    + run_open btCq3 VBq 60%nat [false; false; false; false; false; false; true; false]
          [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1))); RVal (ELit 0);
           RVal (EApp1 1 (EApp1 2 (ESub (EVar 36) (ELit 1)))); RVal (ELit 0); RVal (ELit 0);
           RVal (EApp1 0 (EApp1 2 (ESub (EVar 36) (ELit 1)))); RVal (EVar 40)] I3P
          [S; T; sa; ML; h; MC; bits; n; OL] FC DL HP DP BC.
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
    16: acc_skipE.
    15: acc_skipE.
    13-14: acc_oneE.
    12: acc_skipE.
    11: acc_oneE.
    10: acc_skipE.
    9: acc_skipE.
    8: acc_skipE.
    6-7: acc_oneE.
    5: sok_preE.
    10-13: sok_oneE.
    9: sok_stoE.
    8: sok_oneE.
    7: sok_stoE.
    6: sok_oneE.
    5: sok_stoE.
    4: fb_preE.
    8-11: fb_oneE.
    5-7: fb_oneE.
    4: fb_oneE.
    3: (sxF_vb; rg_tailE).
    2: (sxF_pins; rg_tailE).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    16-17: scgE.
    15: symex_cbn.
    14: scgE.
    13: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    10-12: scgE.
    9: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    8: scgE.
    7: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    6: scgE.
    5: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    4: scgE.
    3: (symex_cbn; first [ solve [bt_nf; symex_read_auto] | (symex_auto; rg_tailE) ]).
    1-2: scgE.
      all: try (vclose).
      nf_in Hms. rewrite ?Vh, ?Vd, ?Vf in Hms.
      blk_finG Hms HB HRC HAG MS MP MF HFf [KOptW; KDl m_]
        ltac:(split; [intros i Hi; rewrite arr_get_set; destruct (_ && _);
                      [pose proof (wrap16_range bits); lia | apply RDL; exact Hi]
                     | split; [rewrite arr_len_set; exact LDL | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap64_range]])
        ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
      all: try (first [reflexivity | f_equal; lia | f_equal; ring]).
      all: try oclose.
Qed.

Definition CLOBQ : list reg := [5; 6; 10; 11; 13; 16; 17; 22]%bv.

Lemma gb3i_ok_SA : forall f X bits n h,
  gb3i_ok t MC (Datatypes.S f) X bits n h =
  (if negb (n =? 0) then
     1 <= h <= 573 /\ 0 <= heap_get X (h - 1) < 573
     /\ (let '(X', n', h') := GenBitlenModel.GB3i t MC X bits n h in gb3i_ok t MC f X' bits n' h')
   else True).
Proof. reflexivity. Qed.

Lemma q2_innerA : forall f regs m1 m DL OL bits n h,
  GI2 m1 m DL OL -> shz0 s6a_segs m1 S dsl_SIZE -> 1 <= bits <= ML -> 1 <= n < 65536 -> h <= Z.of_nat f ->
  gb3i_ok t MC (Datatypes.S f) (W DL OL) bits n h ->
  I3 regs MC bits n h ->
  let '(X', h') := gen_bitlen_loop3i (Datatypes.S f) (W DL OL) t MC bits n h in
  exists R m' DL' OL', X' = W DL' OL'
    /\ mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x1550)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrAS.f_build_tree + 0x150c)) : word) m' s6a_rom)
    /\ GI2 m1 m' DL' OL' /\ O3 R MC bits h' /\ 0 <= h' <= 573
    /\ (forall r : reg, reg_in r CLOBQ = false -> getr R r = getr regs r).
Proof.
  induction f as [|f IH]; intros regs m1 m DL OL bits n h HG HZ Hbits Hn Hf HOK HR0.
  - exfalso. rewrite gb3i_ok_SA in HOK.
    replace (negb (n =? 0)) with true in HOK by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia). lia.
  - rewrite GenBitlenModel.GL3i_step. rewrite gb3i_ok_SA in HOK.
    replace (negb (n =? 0)) with true in * by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
    destruct HOK as (Hh & Rm & HOK). rewrite bt_heap_get in Rm.
    rewrite (GenBitlenModel.GB3i_flat t MC ds FC DL HP HL HM DP BC OL SL bits n h) in HOK |- *. cbv zeta in HOK. cbv zeta.
    destruct (q2_stepA regs m1 m DL OL bits n h HG HZ Hbits Hh Hn Rm HR0) as (R1 & m2 & Hms1 & HG1 & HR1 & Hfr1).
    destruct (Z.ltb_spec MC (arr_get HP (h - 1))) as [Cm|Cm].
    + specialize (IH R1 m1 m2 DL OL bits n (h - 1) HG1 HZ Hbits Hn ltac:(lia) HOK HR1).
      destruct (gen_bitlen_loop3i (Datatypes.S f) (W DL OL) t MC bits n (h - 1)) as [X' h'].
      destruct IH as (R2 & m3 & DL' & OL' & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2).
      exists R2, m3, DL', OL'. split; [exact E2|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HG2|]. split; [exact HR2|]. split; [exact Hh2|].
      intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
    + set (DL1 := if arr_get DL (arr_get HP (h - 1)) =? bits then DL
                  else arr_set DL (arr_get HP (h - 1)) (wrap16 bits)) in *.
      set (OL1 := if arr_get DL (arr_get HP (h - 1)) =? bits then OL
                  else wrap64 (OL + (bits - arr_get DL (arr_get HP (h - 1))) * arr_get FC (arr_get HP (h - 1)))) in *.
      assert (EX : (if arr_get DL (arr_get HP (h - 1)) =? bits then (W DL OL, n - 1, h - 1)
                    else (W (arr_set DL (arr_get HP (h - 1)) (wrap16 bits))
                            (wrap64 (OL + (bits - arr_get DL (arr_get HP (h - 1))) * arr_get FC (arr_get HP (h - 1)))),
                          n - 1, h - 1))
                   = (W DL1 OL1, n - 1, h - 1)) by (subst DL1 OL1; destruct (_ =? bits); reflexivity).
      rewrite EX in HOK |- *.
      destruct (Z.eqb_spec (n - 1) 0) as [Cn|Cn].
      * rewrite Cn in *. rewrite GenBitlenModel.GL3i_done.
        exists R1, m2, DL1, OL1. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HG1|].
        split; [exact HR1|]. split; [lia|].
        intros r Hr. apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
      * specialize (IH R1 m1 m2 DL1 OL1 bits (n - 1) (h - 1) HG1 HZ Hbits ltac:(lia) ltac:(lia) HOK HR1).
        destruct (gen_bitlen_loop3i (Datatypes.S f) (W DL1 OL1) t MC bits (n - 1) (h - 1)) as [X' h'].
        destruct IH as (R2 & m3 & DL' & OL' & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2).
        exists R2, m3, DL', OL'. split; [exact E2|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
        split; [exact HG2|]. split; [exact HR2|]. split; [exact Hh2|].
        intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

Lemma q2_loopA : forall f bits regs m1 m DL OL h,
  Z.of_nat f = bits -> GI2 m1 m DL OL -> shz0 s6a_segs m1 S dsl_SIZE -> 1 <= bits <= ML -> 0 <= h <= 573 ->
  gb3_ok t MC f (W DL OL) bits h ->
  O3 regs MC bits h ->
  exists R m' DL' OL' h',
    gen_bitlen_loop3 f (W DL OL) t MC bits h = W DL' OL'
    /\ mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x1514)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrAS.f_build_tree + 0x1624)) : word) m' s6a_rom)
    /\ GI2 m1 m' DL' OL' /\ O3 R MC 0 h'
    /\ (forall r : reg, reg_in r CLOBQ = false -> getr R r = getr regs r).
Proof.
  induction f as [|f IH]; intros bits regs m1 m DL OL h Hf HG HZ Hbits Hh HOK HR0; [lia|].
  rewrite GenBitlenModel.GL3_step. cbn [gb3_ok] in HOK.
  replace (negb (bits =? 0)) with true in * by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
  rewrite !bt_bl_count_get in HOK |- *.
  destruct HOK as [HOKi HOK].
  pose proof ml_rangeA as Hml. pose proof (RBC bits ltac:(lia)) as Rb.
  destruct (q2_outerA regs m1 m DL OL bits h HG HZ Hbits Hh HR0) as (R1 & Hms1 & HR1 & Hfr1).
  destruct (Z.eqb_spec (arr_get BC bits) 0) as [Cz|Cz].
  - rewrite Cz in *. rewrite GenBitlenModel.GL3i_done in HOK |- *.
    destruct (q2_latchA R1 m bits h Hbits Hh HR1) as (R2 & Hms2 & HR2 & Hfr2).
    destruct (Z.eqb_spec (bits - 1) 0) as [Cb|Cb].
    + replace f with 0%nat by lia. cbn [gen_bitlen_loop3]. rewrite Cb in HR2.
      exists R2, m, DL, OL, h. split; [reflexivity|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HG|]. split; [exact HR2|].
      intros r Hr. rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
    + destruct (IH (bits - 1) R2 m1 m DL OL h ltac:(lia) HG HZ ltac:(lia) Hh HOK HR2)
        as (R3 & m3 & DL' & OL' & h' & E3 & Hms3 & HG3 & HC3 & Hfr3).
      exists R3, m3, DL', OL', h'. split; [exact E3|].
      split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HG3|]. split; [exact HC3|].
      intros r Hr. rewrite (Hfr3 r Hr). rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
  - pose proof (q2_innerA 573 R1 m1 m DL OL bits (arr_get BC bits) h HG HZ Hbits ltac:(lia) ltac:(lia) HOKi HR1) as HI.
    change 574%nat with (Datatypes.S 573) in HOK |- *.
    destruct (gen_bitlen_loop3i (Datatypes.S 573) (W DL OL) t MC bits (arr_get BC bits) h) as [X' h'].
    destruct HI as (R2 & m2 & DL1 & OL1 & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2). subst X'.
    destruct (q2_latchA R2 m2 bits h' Hbits Hh2 HR2) as (R3 & Hms3 & HR3 & Hfr3).
    destruct (Z.eqb_spec (bits - 1) 0) as [Cb|Cb].
    + replace f with 0%nat by lia. cbn [gen_bitlen_loop3]. rewrite Cb in HR3.
      exists R3, m2, DL1, OL1, h'. split; [reflexivity|].
      split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HG2|]. split; [exact HR3|].
      intros r Hr. rewrite (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)), (Hfr2 r Hr).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
    + destruct (IH (bits - 1) R3 m1 m2 DL1 OL1 h' ltac:(lia) HG2 HZ ltac:(lia) Hh2 HOK HR3)
        as (R4 & m4 & DL' & OL' & h'' & E4 & Hms4 & HG4 & HC4 & Hfr4).
      exists R4, m4, DL', OL', h''. split; [exact E4|].
      split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 |
              eapply mstepsF_trans; [exact Hms3 | exact Hms4]]]|].
      split; [exact HG4|]. split; [exact HC4|].
      intros r Hr. rewrite (Hfr4 r Hr), (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)), (Hfr2 r Hr).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

End H2.
End Walk.
End FXG.
