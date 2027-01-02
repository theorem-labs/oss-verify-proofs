(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflA_LITp to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/InflA_LIT.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p InflCtx6p InflArmLib6p.
Import ListNotations.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms := symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx; symex_closed decl; lazymatch ms with | mkst ?regs ?pcw ?mem ?rom => let pcz := lazymatch pcw with | zw ?z => z | Z_to_bv 64 ?z => z | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StepTac.vm_eval (bv_unsigned pcw) end in let nv := symex_len pvals in let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in let ss0 := constr:(entry_state pcz pins vbx nv sok) in let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in lazymatch res with | (?ss1, ?scs) => let scsr := eval vm_compute in (rev scs) in let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in let Hsc := fresh "Hsc" in let Hpins := fresh "Hpins" in let Hvb := fresh "Hvb" in let Hfb := fresh "Hfb" in let Hsok := fresh "Hsok" in let Hinv := fresh "Hinv" in assert (Hsc : scs_denot segs mem EE scsr); [ idtac | let Hsc0 := fresh "Hsc0" in assert (Hsc0 : scs_denot segs mem EE scs) by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc); clear Hsc; rename Hsc0 into Hsc; assert (Hpins : pins_ok EE regs pins); [ idtac | assert (Hvb : vb_goals EE vbx); [ idtac | let fbv := eval vm_compute in (c_fb C) in assert (Hfb : fb_goals EE fbv); [ idtac | assert (Hsok : rg_goals segs mem EE sok); [ idtac | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom ss1 scs ltac:(vm_compute; reflexivity) ltac:(reflexivity) ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ]) Hsc Hpins Hvb Hfb Hsok) as (R & HR & Hfr & Hinv & Hms); clear Hsc Hpins Hvb Hfb Hsok; let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr; cbn [s_regs s_pc s_log] in HR, Hms, Hinv; symex_cbn_in Hms; symex_pc_lit_in Hms ] ] ] ] ] end end. Local Ltac arm_openP P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms := let pins := eval vm_compute in (P ++ xpins) in let vb := eval vm_compute in (arm_vb ++ xvb) in let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in symex_open DPSImg.psegsS C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms. Local Ltac arm_open C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms := arm_openP arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms. Local Ltac ob_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto. Local Ltac ob_pins := cbn [pins_ok]; repeat match goal with | |- context [reg_of_nat (Z.to_nat ?z)] => let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in change (reg_of_nat (Z.to_nat z)) with n end; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto. Local Ltac ob_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto. Local Ltac ob_fb := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto. Local Ltac ob_sok := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Lemma arm_LIT_eq : forall s c r,
  arm_LIT (mkW s c r)
  = if ir_left r =? 0 then ALeave (mkW s c r)
    else ARun tt (mkW (iset_mode s LEN)
                      (icset_outbuf c (arr_set (ic_outbuf c) (ir_put r) (wrap8 (is_length s))))
                      (irset_left (irset_put r (ir_put r + 1)) (wrap32 (ir_left r - 1)))).
Proof.
  intros s c r. unfold arm_LIT, abind, gr, gs, uc, ur, us, set_mode, aleave.
  cbn [w_s w_c w_r wset_s wset_c wset_r]. destruct (ir_left r =? 0); reflexivity.
Qed.

Section ArmLIT.

  Theorem arm_LIT_sim : arm_stmt LIT.
  Proof.
    intros v w R M C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) LIT) with arm_LIT. rewrite arm_LIT_eq.
    destruct HE as (HM & HRC & HX & (HF & HV & G8)).
    change (arm6p_pc LIT) with (addr! (AddrPS.f_inflate + 0x1e4)).
    arm_begin C HM HRC HX HF HV HP.
    pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    destruct (Z.eq_dec (ir_left r) 0) as [E0|E0].
    -  
      rewrite (proj2 (Z.eqb_eq _ _) E0).
      arm_open ilS 6%nat [false] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 64)] v r [ir_ret r mod 2 ^ 64] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x1e4))) M s6p_rom) R' HR' Hfr Hms. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      exists R', M, pc6p_leave. split; [by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| apply MFRAME_refl].
      split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl|].
       
      symex_reg HR' (9%bv : reg) as G8'.
      unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r].
      repeat match goal with |- _ /\ _ => split end;
        try (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end).
      rewrite G8'. apply zw_neg_mod.
    -  
      rewrite (proj2 (Z.eqb_neq _ _) E0).
      arm_open ilS 30%nat [true; true] [RVal (EVar 45%nat); RVal (ELit (AddrPS.f_inflate + 0x1458 - AddrPS.a_inflate_1))] (@nil (Z * expr)) [(45%nat, 256)] v r
        [is_length s mod 256] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x1e4))) M s6p_rom) R' HR' Hfr Hms. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      7: try arm_side. 6: try arm_side. 5: try arm_side. 4: try arm_side. 3: try arm_side. 2: try arm_side. 1: try arm_side.
      { apply (code_read_op DPSImg.psegsS M (cv_S v + 108) (is_length s)) in C92. rewrite code_op_eq in C92. exact C92. }
      set (M1 := wbytes M (zw (cv_P0 v + ir_put r)) (Z_to_le_bytes 1 (is_length s mod 256))) in Hms.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16200)) in Hms.
      exists R', M2, (addr! (AddrPS.f_inflate + 0x1458)). split; [by_run Hms|].
      set (s' := iset_mode s LEN). set (c' := icset_outbuf c (arr_set (ic_outbuf c) (ir_put r) (wrap8 (is_length s)))).
      set (r' := irset_left (irset_put r (ir_put r + 1)) (wrap32 (ir_left r - 1))).
      pose proof (icset_outbuf_facts c (arr_set (ic_outbuf c) (ir_put r) (wrap8 (is_length s)))) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
      assert (Hleft1 : wrap32 (ir_left r - 1) = ir_left r - 1) by (apply wrap32_pred; clear - E0 Rlf0 Rpt0 Rpl CP0; lia).
      assert (HM1 : LMEM v (mkW s c' r') M1).
      { subst M1 c'. apply (LMEM_store_out v C s c r r' M _ _ HM); [clear - E0 Rpt0 Rlf0 Rpl; lia | exact Col | reflexivity | | reflexivity  ].
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.InflArmLib6p.wrap8_mod. reflexivity. }
      assert (HM2 : LMEM v (mkW s' c' r') M2).
      { subst M2 s'. apply (LMEM_store_scalar v C s c' r' _ M1 8 _ HM1); [lia | cbn; lia | cbn [r' ir_put irset_left irset_put]; clear - E0 Rpt0 Rlf0 Rpl; lia | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6p_upd_mode_h M1 (cv_S v) _ s LEN (lm_sc _ _ _ HM1)); [clear - CS; lia | unfold is6_SIZE; clear - CS; lia]. }
      cbn [arm_post]. split; [| split; [| split]].
      +   subst s'. reflexivity.
      +  
        split; [exact HM2|]. split.
        {   subst M2 M1. apply (RETC_other v C); [| clear - CS; lia | clear - CS; cbn; lia | unfold sep in CfS; clear - CfS; cbn; lia].
          apply (RETC_other v C); [| clear - CP0 Rpt0; lia | clear - CP0 Rpt0 Rpl Rlf0 E0; cbn; lia | specialize (CfP ltac:(clear - Rpt0 Rpl Rlf0 E0; lia)); unfold sep in CfP; clear - CfP Rpt0 Rpl Rlf0 E0; cbn; lia].
          eapply RETC_regs; [exact HRC | reflexivity]. }
        split.
        *  
          unfold LX; cbn [w_s w_c w_r]. subst s' c' r'. cbn [is_wrap is_wbits is_mode is_flags iset_mode ir_out ir_left ir_in ir_ret irset_left irset_put].
          rewrite F11. destruct s; cbn in *.
           
          assert (Xwb' : ((is_wbits = 0 /\ (LEN = HEAD \/ LEN = BAD)) \/ 8 <= is_wbits <= 23)
                         /\ (cv_WN v = 0 \/ 1 <= is_wbits /\ cv_WN v = 2 ^ is_wbits)).
          { apply (lxwb_to _ is_mode _ _ Xwbits). intros W0. exfalso. clear - Xwbits W0 Hmode.
            destruct Xwbits as [[[_ XM] | XR] _]; [rewrite Hmode in XM; unfold LIT, HEAD, BAD in XM; lia | lia]. }
          refine (conj Xwrap (conj Xwb' (conj _ (conj _ (conj Xin (conj Xret (conj Xmsg (conj Xhd (conj _ _))))))))).
          -- unfold live_mode, LEN, FLAGS, HCRC, SYNC. lia.
          -- destruct Xflags as [X0 | [(X1 & XM & XO) | [Xr | Xg]]]; [left; exact X0 | exfalso; rewrite Hmode in XM; unfold LIT, HEAD, BAD in XM; lia
             | right; right; left; exact Xr | right; right; right; exact Xg].
          -- bk_side.
          -- fg_side.
        *  
          unfold LREG_arm. split; [| split].
          -- apply (LFIX_frame v R R' _ HF Hfr). reflexivity.
          -- symex_reg HR' (1%bv : reg) as G1'. symex_reg HR' (19%bv : reg) as G18'.
             unfold LVARS; cbn [w_r]. subst r'. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_left irset_put].
             repeat match goal with |- _ /\ _ => split end;
               try (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end).
             ++ rewrite G18'. f_equal. lia.
             ++ rewrite G1', Hleft1. rewrite szwrap32_small by lia. reflexivity.
          -- symex_reg HR' (9%bv : reg) as G8'. intros _; exact G8'.
      +  
        subst s'. split; [reflexivity | split; reflexivity].
      +  
        subst M2. apply (MFRAME_store v (ir_put r) (ir_put r + 1) (ir_put r + 1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        subst M1. apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r + 1) M M); [apply MFRAME_refl | lia | clear - CP0 Rpt0; lia | clear - CP0 Rpt0 Rpl Rlf0; cbn; lia |].
        right; right; right. cbn. clear; lia.
  Qed.
End ArmLIT.
End FXG.
