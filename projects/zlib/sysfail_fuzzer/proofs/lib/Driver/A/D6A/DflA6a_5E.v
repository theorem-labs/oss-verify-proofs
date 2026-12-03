(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DflA6a_5E to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/Defl6_1.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflBlkApi6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZsPtrsZin0S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKit6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKitA6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKitF6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflStgAE.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DflA6a_3E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DflA6a_1E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import DflA6a_1E.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 336).
Local Abbreviation FR := DEFL_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6aE.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p (zin0 zp) ds := ZRH6aE_L _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HI0 : arr_len (cs_input (ds_strm ds)) = 0 := ZRH6aE_I0 _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Lemma FRf : rng RNG (sp - K) K.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo).
Proof. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.
Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.
Lemma AF_wbytes_topD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. unfold DEFL_FR6a in *. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    rewrite ZRF_zin0_6a. unfold ZRF. cbn [in_franges]. left. unfold DEFL_FR6a in *. lia.
Qed.
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.
Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc
            | spill_rd ].
Definition dfVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].
Local Ltac run_cfg C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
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
Local Ltac sxF_acc_a := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac sxF_acc_b := cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sxF_sok_a := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac sxF_sok_b := try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_sc_a := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac sxF_sc_b := symex_cbn; symex_auto.
Local Ltac rg_tail := match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => side_closer end.
Local Ltac run_cfg_open C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].
Lemma cell_write_same_eqD : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4D by lia; reflexivity
        | rewrite mod8_offD by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].
Lemma cell_wo_offD : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 336) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 336)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 336 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.
Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 336) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 336)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 336 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 336, HB1 : sp - 336 + 336 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac own_agree :=
  repeat (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]);
  apply agree_out_refl.
Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd zin0 zp_in zp_out] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.
Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold DEFL_FR6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DEFL_FR6a; lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apply zsl_input_nil_6a; rewrite Ein; exact HI0|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). rewrite ZRF_zin0_6a. unfold ZRF. cbn [in_franges]. lia. }
  split; [intros x Hx; apply wbytes_localD; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6aE.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.
Local Abbreviation BRm := (BR s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc
                              (DeflKit6aE.Fd S p zp ds sp K) mem S p PBL).
Local Ltac other9D A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headD UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9D D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).
Lemma BR_st_statusD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 v)) (set_status s v).
Proof. scalar_headD (dsl_upd_status s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof. scalar_headD (dsl_upd_wrap s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof. scalar_headD (dsl_upd_last_flush s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc). Qed.
Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].
Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_wrapD : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v).
Proof. di_scalarD BR_st_wrapD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof. di_scalarD BR_st_last_flushD. Qed.
Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  zsl_scalars s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6a_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof.
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.
Lemma cset_msg_ioD : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.
Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgD m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.
Lemma cset_adler_ioD : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.
Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.
Local Ltac the_DI := match goal with H : DeflKit6aE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Abbreviation dfCA1 := DflA6a_3E.dfCA1.
Local Abbreviation FB3SPL := (DflA6a_3E.FB3SPL S p flush sp).
Lemma le4_m1D : Z_to_le_bytes 4 18446744073709551615 = Z_to_le_bytes 4 (-1).
Proof. apply DeflSlow6_1_free.Z_to_le_bytes_mod_eq. reflexivity. Qed.
Local Ltac open_fk HDI HAF HSPL :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Hsc := fresh "Hsc" in
  let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _);
  unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold mapped in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in let Ein := fresh "Ein" in
  let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol);
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI;
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK; unfold DEFL_FR6a in HFK, HKF;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & AS6 & AS7);
  let B47S := fresh "B47S" in let B47z := fresh "B47z" in
  assert (B47S : S + 5968 <= 2 ^ 47) by (clear - AS1; unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE in AS1; lia);
  assert (B47z : strm + 112 <= 2 ^ 47) by (clear - AS6; unfold amem_rng, SHB, HIGHMEM_LO, zsl_SIZE in AS6; lia);
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  pose proof HSPL as (L216 & L96 & L104 & L176 & L184 & L112 & L224 & L160 & L168);
  unfold cell in L216, L96, L104, L176, L184, L112, L224, L160, L168;
  let C8 := fresh "C8" in let Z8 := fresh "Z8" in
  pose proof (ds6a_status _ _ _ _ Hsc) as C8; pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as Z8;
  unfold cell in C8, Z8;
  let T := fresh "T" in let MZm := fresh "MZm" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGRm x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let A01 := fresh "A01" in let A06 := fresh "A06" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06.
Lemma fi_goA : forall regs m v,
  FB3SPL m -> getr regs 10 = zw v -> 0 < v < 2 ^ 31 -> getr regs 2 = zw SP ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate + 0x3d0)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrAS.f_deflate + 0x450)) : word) m s6a_rom)
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m v HSPL P10 Hv P2.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK; unfold DEFL_FR6a in HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  run_cfg dfCA1 [(10, EVar 36%nat); (2, EVar 33%nat)] 10%nat [true] [RVal (ELit 0)]
    [(36%nat, 2 ^ 31)] [v].
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FIG" g; fail end.
  exists R. split; [exact Hms | fr_weak Hfr].
Qed.
Lemma fi_zeroA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> FB3SPL m -> getr regs 10 = zw 0 -> getr regs 2 = zw SP ->
  getr regs 21 = zw (S + 76) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate + 0x3d0)) : word) m s6a_rom) (mkst R pc_epiA M s6a_rom)
    /\ DI m1 M (set_last_flush X (-1)) /\ AF M /\ FRMSD sp M regs0 /\ getr R 10 = zw 0 /\ getr R 2 = zw SP
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs regs0 m1 m X HDI HAF HFR HSPL P10 P2 P21.
  open_fk HDI HAF HSPL.
  unfold pc_epiA.
  run_cfg dfCA1 [(10, ELit 0); (2, EVar 33%nat); (21, EAdd (EVar 32%nat) (ELit 76))] 20%nat [false; false]
    [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 76)) 3) (ELit 2147450880)); RVal (ELit 0)]
    (@nil (nat * Z)) (@nil Z).
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FIZ" g; fail end.
  rewrite ?le4_m1D in Hms.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eo & Ho & _)) & _).
  pose proof (DI_st_last_flushD m1 m X (-1) (S + 76) HDI eq_refl) as HDI2.
  pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm X) m (S + 76) (Z_to_le_bytes 4 (-1)) HAF ltac:(lia)
                ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                ltac:(rewrite ?length_Z_to_le_bytes; unfold DeflKit6aE.GDo;
                      apply sub_franges_later; apply sub_franges_here; unfold ds6_SIZE; cbn; lia) ltac:(lia)) as HAF2.
  exists R, (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 (-1))).
  split; [exact Hms|]. split; [exact HDI2|]. split; [exact HAF2|].
  split; [| split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; apply Hfr; reflexivity].
  destruct HFR as (C1 & C8' & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27).
  unfold FRMSD, DEFL_FR6a in *.
  repeat split; (apply cell_write_other; [assumption | lia | cbn; lia | lia
                                         | rewrite ?length_Z_to_le_bytes; cbn; lia
                                         | rewrite ?length_Z_to_le_bytes; cbn; lia]).
Qed.
Lemma rank_code_lfA : forall lf, - 2 ^ 30 <= lf < 2 ^ 30 ->
  szwrap 64 (szwrap 32 (Z.land ((if szwrap 64 (lf mod 2 ^ 64) <? 5 then 1 else 0) + -1) (-9) + lf mod 2 ^ 64 * 2 ^ 1))
  = RANK lf.
Proof.
  intros lf H.
  assert (E1 : szwrap 64 (lf mod 2 ^ 64) = lf) by (unfold szwrap; Z.div_mod_to_equations; lia).
  rewrite E1. unfold RANK.
  destruct (Z.ltb_spec lf 5); destruct (Z.ltb_spec 4 lf); try lia.
  - replace (Z.land (1 + -1) (-9)) with 0 by reflexivity. unfold szwrap. Z.div_mod_to_equations. lia.
  - replace (Z.land (0 + -1) (-9)) with (-9) by reflexivity. unfold szwrap. Z.div_mod_to_equations. lia.
Qed.
Lemma rank_code_fA : forall f, 0 <= f <= 5 ->
  szwrap 64 (szwrap 32 (Z.land ((if 0 <? (f + -5) mod 2 ^ 64 then 1 else 0) + -1) (-9) + f * 2 ^ 1)) = RANK f.
Proof.
  intros f H. assert (E : f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5) by lia.
  destruct E as [-> | [-> | [-> | [-> | [-> | ->]]]]]; reflexivity.
Qed.
Definition FJREGS (R : bvmap 5 word) : Prop :=
  getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 18 = zw 2147450880
  /\ getr R 27 = zw S /\ getr R 8 = zw ((strm + 56) / 2 ^ 3 + 2147450880) /\ getr R 23 = zw (strm + 56)
  /\ getr R 26 = zw (strm + 32) /\ getr R 25 = zw (S + 40) /\ getr R 22 = zw ((S + 40) / 2 ^ 3 + 2147450880)
  /\ getr R 24 = zw (strm + 24) /\ getr R 21 = zw (S + 76).
Local Ltac fj_run dirs rds vbx pvx :=
  run_cfg dfCA1 [(10, EVar 36%nat); (11, EVar 34%nat); (14, EVar 37%nat); (2, EVar 33%nat); (18, ELit 2147450880)]
    40%nat dirs rds vbx pvx.
Lemma fj_goA : forall regs m (lf ai : Z),
  FB3SPL m -> FJREGS regs -> getr regs 10 = zw lf -> getr regs 14 = zw ai ->
  - 2 ^ 30 <= lf < 2 ^ 30 -> 0 <= ai < 2 ^ 31 -> (ai <> 0 \/ flush = 4 \/ RANK lf < RANK flush) ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate + 0x448)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrAS.f_deflate + 0x450)) : word) m s6a_rom)
    /\ getr R 13 = zw strm /\ (forall r : reg, reg_in r [10; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m lf ai HSPL HRG P10 P14 Hlf Hai Hc.
  pose proof HSPL as (L216 & L96 & L104 & L176 & L184 & L112 & L224 & L160 & L168).
  unfold cell in L224.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK; unfold DEFL_FR6a in HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof HRG as (P11 & P2 & P18 & _).
  rewrite <- zw_mod in P10.
  pose proof (Z.mod_pos_bound lf (2 ^ 64) ltac:(lia)) as Hlb.
  destruct (Z.eqb_spec ai 0) as [A0|A0].
  - destruct (Z.eqb_spec flush 4) as [F4|F4].
    + fj_run [true; true] [RVal (EVar 35%nat)] [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31)] [lf mod 2 ^ 64; ai].
      all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FJ4" g; fail end.
      exists R. split; [exact Hms|]. split; [reg1 HR Hfr | fr_weak Hfr].
    + destruct Hc as [Hc|[Hc|Hc]]; [lia | lia |].
      fj_run [true; false; true] [RVal (EVar 35%nat)] [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31)] [lf mod 2 ^ 64; ai].
      all: try (rewrite rank_code_lfA, rank_code_fA by lia; lia).
      all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FJR" g; fail end.
      exists R. split; [exact Hms|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - fj_run [false] [RVal (EVar 35%nat)] [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31)] [lf mod 2 ^ 64; ai].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FJA" g; fail end.
    exists R. split; [exact Hms|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.
Definition dfront_nxA (X : deflate_state) : dstgA :=
  if ds_status X =? 42 then D_INIT else if ds_status X =? 666 then D_BLKF else D_GZ.
Definition FKREGS (R : bvmap 5 word) : Prop :=
  FJREGS R /\ getr R 13 = zw strm.
Local Ltac dreg_tac HR Hfr :=
  let r := fresh "r" in let v := fresh "v" in let Hin := fresh "Hin" in
  intros r v Hin; unfold dreg_of in Hin; cbn [app In] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; reg1 HR Hfr|]); destruct Hin.
Local Ltac fk_run dirs rds vbx pvx :=
  run_cfg dfCA1 [(25, EAdd (EVar 32%nat) (ELit 40)); (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880));
                 (27, EVar 32%nat); (26, EAdd (EVar 35%nat) (ELit 32)); (24, EAdd (EVar 35%nat) (ELit 24));
                 (13, EVar 35%nat); (2, EVar 33%nat); (18, ELit 2147450880)]
    40%nat dirs rds vbx pvx.
Local Ltac fk_run_open dirs rds vbx pvx :=
  run_cfg_open dfCA1 [(25, EAdd (EVar 32%nat) (ELit 40)); (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880));
                 (27, EVar 32%nat); (26, EAdd (EVar 35%nat) (ELit 32)); (24, EAdd (EVar 35%nat) (ELit 24));
                 (13, EVar 35%nat); (2, EVar 33%nat); (18, ELit 2147450880)]
    40%nat dirs rds vbx pvx.
Local Ltac fk_fin HDI HAF :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 336) by lia; assert (HB1 : sp - 336 + 336 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6aE.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, M, mb; split; [exact Hms|]; split; [the_DI|]; split; [the_AF|];
      split; [unfold FRMSD, DEFL_FR6a in *; repeat split; frame_cells|];
      split; [unfold SPLD, DEFL_FR6a; repeat split; frame_cells|];
      split; [unfold SPLD144, DEFL_FR6a; frame_cells|];
      split; [own_agree|];
      split; [unfold dregA; dreg_tac HR Hfr | fr_weak Hfr]
    end
  end.
Lemma fk_stgA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> FB3SPL m -> FKREGS regs ->
  0 <= ds_status X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 31 ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0) ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate + 0x450)) : word) m s6a_rom)
           (mkst R (dstg_pc (dfront_nxA X)) M s6a_rom)
    /\ DI m1' M X /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD144 p sp M
    /\ agree_out [(SP, 336)] m1 m1'
    /\ dregA S p flush sp (dfront_nxA X) X R
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs regs0 m1 m X HDI HAF HFR HSPL ((P11 & P2 & P18 & P27 & P8 & P23 & P26 & P25 & P22 & P24 & P21) & P13)
         Hst Hai H666.
  open_fk HDI HAF HSPL.
  pose proof HFR as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).
  unfold dfront_nxA.
  destruct (Z.eqb_spec (ds_status X) 42) as [E42|N42].
  - rewrite E42 in C8. cbn iota.
    fk_run_open [true; true]
      [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 8));
       RVal (ELit 42)] (@nil (nat * Z)) (@nil Z).
    6: sxF_acc; rg_tail.
    5: sxF_sok; rg_tail.
    4: sxF_fb; rg_tail.
    3: sxF_vb; rg_tail.
    2: sxF_pins; rg_tail.
    1: sxF_sc; rg_tail.
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FK42" g; fail end.
    fk_fin HDI HAF.
  - destruct (Z.eqb_spec (ds_status X) 666) as [E666|N666]; cbn iota.
    + pose proof (H666 E666) as A0. rewrite E666 in C8. rewrite A0 in Z8.
      fk_run [true; false; false; true; false]
        [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 8));
         RVal (ELit 666); RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0);
         RVal (EAdd (EVar 35%nat) (ELit 8)); RVal (ELit 0)]
        (@nil (nat * Z)) (@nil Z).
      all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FKF" g; fail end.
      fk_fin HDI HAF.
    + fk_run [true; false; true]
        [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 8));
         RVal (EVar 36%nat)] [(36%nat, 2 ^ 31)] [ds_status X].
      all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FKG" g; fail end.
      fk_fin HDI HAF.
Qed.
Lemma fj_errA : forall regs (regs0 : bvmap 5 word) m1 m X (lf : Z),
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> FB3SPL m -> FJREGS regs -> getr regs 10 = zw lf -> getr regs 14 = zw 0 ->
  - 2 ^ 30 <= lf < 2 ^ 30 -> flush <> 4 -> RANK flush <= RANK lf ->
  DeflPremA.relro_noneA m -> shz0 s6a_segs m AddrAS.d_z_errmsg 80 -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrAS.d_zutil____str__7 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate + 0x448)) : word) m s6a_rom) (mkst R pc_epiA M s6a_rom)
    /\ DI m1 M (set_strm X (cset_msg (ds_strm X) (MSG_ERR Z_BUF_ERROR))) /\ AF M /\ FRMSD sp M regs0
    /\ getr R 2 = zw SP /\ getr R 10 = zw (-5) /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs regs0 m1 m X lf HDI HAF HFR HSPL HRG P10 P14 Hlf F4 Hrk HRO HZE Emsg.
  open_fk HDI HAF HSPL.
  destruct (DflA6a_3E.zerr_shD m HZE) as (SZ32 & SZ56).
  destruct (DflA6a_3E.zmsg_cellsD m HRO) as (Q1 & Q2 & Q3). unfold cell in Q1, Q2, Q3.
  assert (Q1' : rdn s6a_segs m (zw (0 + AddrAS.a_deflate_3)) 8 = Some (Z_to_le_bytes 8 AddrAS.d_z_errmsg)) by exact Q1.
  assert (Q3' : rdn s6a_segs m (zw (0 + ltac:(let v := eval vm_compute in (AddrAS.d_z_errmsg + 56) in exact v))) 8 = Some (Z_to_le_bytes 8 AddrAS.d_zutil____str__7)) by exact Q3.
  pose proof HRG as (P11 & P2 & P18 & _).
  rewrite <- zw_mod in P10.
  pose proof (Z.mod_pos_bound lf (2 ^ 64) ltac:(lia)) as Hlb.
  unfold pc_epiA.
  fj_run [true; false; false; true; true]
    [RVal (EVar 35%nat); RVal (ELit AddrAS.d_z_errmsg); RVal (ELit 0); RVal (ELit 0); RVal (ELit AddrAS.d_zutil____str__7)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31)] [lf mod 2 ^ 64; 0].
  all: try (rewrite rank_code_lfA, rank_code_fA by lia; lia).
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FJE" g; fail end.
  clear_aparts.
  destruct (DflA6a_3E.err_postD ROM mem S p zp ds flush ra sp K HA m1 m X Z_BUF_ERROR AddrAS.d_zutil____str__7 regs0 HDI HAF HFR Emsg)
    as (HDI2 & HAF2 & HFR2).
  exists R, (wbytes m (zw (strm + 48)) (Z_to_le_bytes 8 AddrAS.d_zutil____str__7)).
  split; [exact Hms|]. split; [exact HDI2|]. split; [exact HAF2|]. split; [exact HFR2|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; apply Hfr; reflexivity.
Qed.
Lemma fk_errA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> FB3SPL m -> FKREGS regs ->
  ds_status X = 666 -> 0 < cs_avail_in (ds_strm X) < 2 ^ 31 ->
  DeflPremA.relro_noneA m -> shz0 s6a_segs m AddrAS.d_z_errmsg 80 -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrAS.d_zutil____str__7 ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate + 0x450)) : word) m s6a_rom) (mkst R pc_epiA M s6a_rom)
    /\ DI m1' M (set_strm X (cset_msg (ds_strm X) (MSG_ERR Z_BUF_ERROR))) /\ AF M /\ FRMSD sp M regs0
    /\ agree_out [(SP, 336)] m1 m1'
    /\ getr R 2 = zw SP /\ getr R 10 = zw (-5) /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs regs0 m1 m X HDI HAF HFR HSPL ((P11 & P2 & P18 & P27 & P8 & P23 & P26 & P25 & P22 & P24 & P21) & P13)
         E666 Hai HRO HZE Emsg.
  open_fk HDI HAF HSPL. rewrite E666 in C8.
  pose proof HFR as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).
  destruct (DflA6a_3E.zerr_shD m HZE) as (SZ32 & SZ56).
  destruct (DflA6a_3E.zmsg_cellsD m HRO) as (Q1 & Q2 & Q3). unfold cell in Q1, Q2, Q3.
  assert (Q1' : rdn s6a_segs m (zw (0 + AddrAS.a_deflate_3)) 8 = Some (Z_to_le_bytes 8 AddrAS.d_z_errmsg)) by exact Q1.
  assert (Q3' : rdn s6a_segs m (zw (0 + ltac:(let v := eval vm_compute in (AddrAS.d_z_errmsg + 56) in exact v))) 8 = Some (Z_to_le_bytes 8 AddrAS.d_zutil____str__7)) by exact Q3.
  unfold pc_epiA.
  fk_run [true; false; false; true; true; true; true]
    [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 8));
     RVal (ELit 666); RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 35%nat) (ELit 8)); RVal (EVar 36%nat); RVal (ELit AddrAS.d_z_errmsg); RVal (ELit 0); RVal (ELit 0);
     RVal (ELit AddrAS.d_zutil____str__7)]
    [(36%nat, 2 ^ 31)] [cs_avail_in (ds_strm X)].
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FKE" g; fail end.
  clear_aparts.
  assert (HB0 : 0 <= sp - 336) by lia. assert (HB1 : sp - 336 + 336 <= 2 ^ 64) by lia.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ (wbytes ?M1 (zw ?a) ?bs) _) |- _ =>
    dia_top HDI HAF M1;
    lazymatch goal with H1 : DeflKit6aE.DI _ _ _ _ _ _ _ _ _ ?mb M1 _, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
      assert (HFR1 : FRMSD sp M1 regs0) by (unfold FRMSD, DEFL_FR6a in *; repeat split; frame_cells);
      destruct (DflA6a_3E.err_postD ROM mem S p zp ds flush ra sp K HA mb M1 X Z_BUF_ERROR AddrAS.d_zutil____str__7 regs0 H1 H1' HFR1 Emsg)
        as (HDI2 & HAF2 & HFR2);
      exists R, (wbytes M1 (zw (strm + 48)) (Z_to_le_bytes 8 AddrAS.d_zutil____str__7)), mb;
      split; [exact Hms|]; split; [exact HDI2|]; split; [exact HAF2|]; split; [exact HFR2|];
      split; [own_agree|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; apply Hfr; reflexivity
    end
  end.
Qed.
End Walk.
End FXG.
