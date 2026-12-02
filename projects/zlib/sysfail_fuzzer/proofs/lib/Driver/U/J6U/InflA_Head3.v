(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflA_Head3 to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/InflA_Head3.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_Head3a InflA_Head3b InflA_Head3c.
Module InflA_Head1 := InflA_Head3a.InflA_Head1.
Module InflA_Head2 := InflA_Head3b.InflA_Head2.
Module InflA_Head2c := InflA_Head3c.InflA_Head2c.

 
 
 
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6. Import InflA_Head1. Import InflA_Head2. Import InflA_Head2c.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.    
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
End FXG.
Ltac wrap_brc Hw :=
  lazymatch goal with
  | |- _ mod _ <> _ => clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; cbv; discriminate
  | |- _ <> _ mod _ => clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; cbv; discriminate
  | |- _ mod _ = _ => clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity
  | |- _ / _ = _ => clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity
  end.


Local Ltac hide17 H := let T := type of H in change (@id Prop T) in H.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section HeadBody2.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac open_hje HJ :=
    let X := fresh in pose proof HJ as X; unfold HJE in X;
    destruct X as (HF & G9 & G22 & G14 & G19 & G26 & G12); open_fixa HF.

   
  Lemma head_B_sim_c31 : forall s c r1 R M,
    is_mode s = HEAD -> (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (is_wbits s = 0 \/ 8 <= is_wbits s <= 23) -> cv_hd v = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 16 <= ir_bits r1 ->
    595056260442243601 <= ((((ir_hold r1 * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + ir_hold r1 / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64) ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1038))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (head_B (mkW s c r1)) R' M' pc'.
  Proof using fx v C.
    intros s c r1 R M Hmode Hw Hwb Hhd HM HRC HX HJ RI CI Hb16 NDV0.
    open_hje HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (Hwb24 : 0 <= is_wbits s < 24) by (clear - Hwb; lia).
    change (@id Prop (is_wbits s = 0 \/ 8 <= is_wbits s <= 23)) in Hwb.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6_wbits_h _ _ _ _ Msc) as C56.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia). assert (Hw1 : (Z.land (is_wrap s) 1 =? 0) = false) by (clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity).
    pose proof (mod31_cell M Mrod : cell s6u_segs M (0 + AddrUS.a_inflate_10) 8 595056260442243601) as Crod.
    unfold head_B. cbn [w_s w_c w_r].
    assert (Hhx : 0 <= hx (ir_hold r1) < 2 ^ 57).
    { unfold hx. pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ 8) ltac:(lia)).
      assert (0 <= ir_hold r1 / 2 ^ 8 < 2 ^ 56) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). lia. }
    assert (Hq4 : 0 <= ir_hold r1 / 2 ^ 4 < 2 ^ 60) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (Hm4 : 0 <= (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
    assert (Hm4' : 0 <= ir_hold r1 mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
    rewrite <- mod31_magic by (clear - Hhx; lia).
    rewrite <- (hx_exec (ir_hold r1)) by exact Rhold64. rewrite <- inv31_exec. unfold INV31X, MOD31_MAGIC.
    destruct (Z.ltb_spec ((((ir_hold r1 * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + ir_hold r1 / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64) 595056260442243601) as [DV|NDV]; cbn [negb].
    2:{  
      hide17 Hw. hide17 Xhd.
      arm_symexP hje_pins ilS 40%nat [true; false; true] [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 595056260442243601)]
        [(14, EVar 45%nat)] [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1038))) M s6u_rom) R' HR' Hfr Hms.
      all: try wrap_brc Hw.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFT1" G end.
      set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrUS.a_inflate_11)) in *.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
      set (c' := icset_msg c MSG_incorrect_header_check).
      assert (HM1 : LMEM v (mkW s c' r1) M1) by (exact (LMEM_store_msg v C s c r1 M MSG_incorrect_header_check HM Hput)).
      assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r1) M2).
      { apply (LMEM_store_scalar v C s c' r1 _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      pose proof (icset_msg_facts c MSG_incorrect_header_check) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M2, (arm6_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
      + split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
        * unfold LX; cbn [w_s w_c w_r]. subst c'. rewrite E11. replace (is_wrap (iset_mode s BAD)) with (is_wrap s) by (destruct s; reflexivity).
          replace (is_wbits (iset_mode s BAD)) with (is_wbits s) by (destruct s; reflexivity). replace (is_flags (iset_mode s BAD)) with (is_flags s) by (destruct s; reflexivity).
          replace (is_mode (iset_mode s BAD)) with BAD by (destruct s; reflexivity).
          replace (is_havedict (iset_mode s BAD)) with (is_havedict s) by (destruct s; reflexivity).
          refine (conj Xwrap (conj (lxwb_to _ _ _ _ Xwbits (fun _ => or_intror eq_refl)) (conj _ (conj _ (conj Xin (conj Xret (conj _ (conj Xhd (conj _ _))))))))); [live_mode_tac | | unfold MSG_incorrect_header_check; lia | bk_side | fg_side].
          destruct Xflags as [X0 | [(X1 & _ & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; destruct Hw as [E|[E|[E|E]]]; rewrite E in Xr0; discriminate Xr0
          | right; right; right; exact Xg4].
          split; [exact X1|]. split; [right; reflexivity | exact XO].
        * symex_reg HR' (19%bv : reg) as G18'. symex_reg HR' (26%bv : reg) as G25'. symex_reg HR' (23%bv : reg) as G24'.
          unfold LREG_arm, LVARS; cbn [w_r]. split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr; first [exact G18' | exact G25' | exact G24' | match goal with |- ?G => idtac "REG1 LEFT" G end].
      + subst M2 M1.
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia]. }
    exfalso; exact (proj1 (Z.lt_nge _ _) DV NDV0).
  Qed.

   
  Lemma head_B_sim_cm : forall s c r1 R M,
    is_mode s = HEAD -> (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (is_wbits s = 0 \/ 8 <= is_wbits s <= 23) -> cv_hd v = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 16 <= ir_bits r1 ->
    ((((ir_hold r1 * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + ir_hold r1 / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64) < 595056260442243601 ->
    ir_hold r1 mod 2 ^ 4 <> 8 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1038))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (head_B (mkW s c r1)) R' M' pc'.
  Proof using fx v C.
    intros s c r1 R M Hmode Hw Hwb Hhd HM HRC HX HJ RI CI Hb16 DV0 M8n.
    open_hje HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (Hwb24 : 0 <= is_wbits s < 24) by (clear - Hwb; lia).
    change (@id Prop (is_wbits s = 0 \/ 8 <= is_wbits s <= 23)) in Hwb.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6_wbits_h _ _ _ _ Msc) as C56.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia). assert (Hw1 : (Z.land (is_wrap s) 1 =? 0) = false) by (clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity).
    pose proof (mod31_cell M Mrod : cell s6u_segs M (0 + AddrUS.a_inflate_10) 8 595056260442243601) as Crod.
    unfold head_B. cbn [w_s w_c w_r].
    assert (Hhx : 0 <= hx (ir_hold r1) < 2 ^ 57).
    { unfold hx. pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ 8) ltac:(lia)).
      assert (0 <= ir_hold r1 / 2 ^ 8 < 2 ^ 56) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). lia. }
    assert (Hq4 : 0 <= ir_hold r1 / 2 ^ 4 < 2 ^ 60) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (Hm4 : 0 <= (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
    assert (Hm4' : 0 <= ir_hold r1 mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
    rewrite <- mod31_magic by (clear - Hhx; lia).
    rewrite <- (hx_exec (ir_hold r1)) by exact Rhold64. rewrite <- inv31_exec. unfold INV31X, MOD31_MAGIC.
    destruct (Z.ltb_spec ((((ir_hold r1 * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + ir_hold r1 / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64) 595056260442243601) as [DV|NDV]; cbn [negb].
    2:{ exfalso; exact (proj1 (Z.lt_nge _ _) DV0 NDV). }
    destruct (Z.eqb_spec (ir_hold r1 mod 2 ^ 4) 8) as [M8|M8]; cbn [negb].
    2:{  
      hide17 Hw. hide17 Xhd.
      arm_symexP hje_pins ilS 50%nat [true; false; false; true]
        [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 595056260442243601); RVal (ELit 16209); RVal (EVar 35%nat)]
        [(14, EVar 45%nat)] [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1038))) M s6u_rom) R' HR' Hfr Hms.
      all: try wrap_brc Hw.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFT2" G end.
      set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrUS.a_inflate_6)) in *.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
      set (c' := icset_msg c MSG_unknown_compression_method).
      assert (HM1 : LMEM v (mkW s c' r1) M1) by (exact (LMEM_store_msg v C s c r1 M MSG_unknown_compression_method HM Hput)).
      assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r1) M2).
      { apply (LMEM_store_scalar v C s c' r1 _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      pose proof (icset_msg_facts c MSG_unknown_compression_method) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M2, (arm6_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
      + split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
        * unfold LX; cbn [w_s w_c w_r]. subst c'. rewrite E11. replace (is_wrap (iset_mode s BAD)) with (is_wrap s) by (destruct s; reflexivity).
          replace (is_wbits (iset_mode s BAD)) with (is_wbits s) by (destruct s; reflexivity). replace (is_flags (iset_mode s BAD)) with (is_flags s) by (destruct s; reflexivity).
          replace (is_mode (iset_mode s BAD)) with BAD by (destruct s; reflexivity).
          replace (is_havedict (iset_mode s BAD)) with (is_havedict s) by (destruct s; reflexivity).
          refine (conj Xwrap (conj (lxwb_to _ _ _ _ Xwbits (fun _ => or_intror eq_refl)) (conj _ (conj _ (conj Xin (conj Xret (conj _ (conj Xhd (conj _ _))))))))); [live_mode_tac | | unfold MSG_unknown_compression_method; lia | bk_side | fg_side].
          destruct Xflags as [X0 | [(X1 & _ & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; destruct Hw as [E|[E|[E|E]]]; rewrite E in Xr0; discriminate Xr0
          | right; right; right; exact Xg4].
          split; [exact X1|]. split; [right; reflexivity | exact XO].
        * symex_reg HR' (19%bv : reg) as G18'. symex_reg HR' (26%bv : reg) as G25'. symex_reg HR' (23%bv : reg) as G24'.
          unfold LREG_arm, LVARS; cbn [w_r]. split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr; first [exact G18' | exact G25' | exact G24' | match goal with |- ?G => idtac "REG2 LEFT" G end].
      + subst M2 M1.
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia]. }
    exfalso; exact (M8n M8).
  Qed.

   
  Lemma head_B_sim_cw : forall s c r1 R M,
    is_mode s = HEAD -> (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (is_wbits s = 0 \/ 8 <= is_wbits s <= 23) -> cv_hd v = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 16 <= ir_bits r1 ->
    ((((ir_hold r1 * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + ir_hold r1 / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64) < 595056260442243601 ->
    ir_hold r1 mod 2 ^ 4 = 8 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1038))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (head_B (mkW s c r1)) R' M' pc'.
  Proof using fx v C.
    intros s c r1 R M Hmode Hw Hwb Hhd HM HRC HX HJ RI CI Hb16 DV0 M80.
    open_hje HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (Hwb24 : 0 <= is_wbits s < 24) by (clear - Hwb; lia).
    change (@id Prop (is_wbits s = 0 \/ 8 <= is_wbits s <= 23)) in Hwb.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6_wbits_h _ _ _ _ Msc) as C56.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia). assert (Hw1 : (Z.land (is_wrap s) 1 =? 0) = false) by (clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity).
    pose proof (mod31_cell M Mrod : cell s6u_segs M (0 + AddrUS.a_inflate_10) 8 595056260442243601) as Crod.
    unfold head_B. cbn [w_s w_c w_r].
    assert (Hhx : 0 <= hx (ir_hold r1) < 2 ^ 57).
    { unfold hx. pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ 8) ltac:(lia)).
      assert (0 <= ir_hold r1 / 2 ^ 8 < 2 ^ 56) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). lia. }
    assert (Hq4 : 0 <= ir_hold r1 / 2 ^ 4 < 2 ^ 60) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (Hm4 : 0 <= (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
    assert (Hm4' : 0 <= ir_hold r1 mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
    rewrite <- mod31_magic by (clear - Hhx; lia).
    rewrite <- (hx_exec (ir_hold r1)) by exact Rhold64. rewrite <- inv31_exec. unfold INV31X, MOD31_MAGIC.
    destruct (Z.ltb_spec ((((ir_hold r1 * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + ir_hold r1 / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64) 595056260442243601) as [DV|NDV]; cbn [negb].
    2:{ exfalso; exact (proj1 (Z.lt_nge _ _) DV0 NDV). }
    destruct (Z.eqb_spec (ir_hold r1 mod 2 ^ 4) 8) as [M8|M8]; cbn [negb].
    2:{ exfalso; exact (M8 M80). }
    set (len := (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) in *.
    set (r2 := irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4)) in *.
    destruct (Z.ltb_spec 15 len) as [BW|BW]; cbn [orb].
    {  
      assert (BW' : 7 < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4) by (clear - BW; lia).
      hide17 Hw. hide17 Xhd.
      arm_symexP hje_pins ilS 60%nat [true; false; false; false; true]
        [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 595056260442243601); RVal (ELit 16209); RVal (EVar 35%nat)]
        [(14, EVar 45%nat)] [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1038))) M s6u_rom) R' HR' Hfr Hms.
      all: try wrap_brc Hw.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFT3" G end.
      set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrUS.a_inflate_19)) in *.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
      set (c' := icset_msg c MSG_invalid_window_size).
      assert (HM1 : LMEM v (mkW s c' r2) M1) by (apply (LMEM_regs v s c' r1 c' r2); [exact (LMEM_store_msg v C s c r1 M MSG_invalid_window_size HM Hput) | subst r2; reflexivity ..]).
      assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r2) M2).
      { apply (LMEM_store_scalar v C s c' r2 _ M1 8 _ HM1); [lia | cbn; lia | subst r2; exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      pose proof (icset_msg_facts c MSG_invalid_window_size) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M2, (arm6_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
      + split; [exact HM2|]. split; [subst M2 M1; apply (RETC_regs v (mkW s c r1)); [retc_tower C HRC | subst r2; reflexivity]|]. split.
        * unfold LX; cbn [w_s w_c w_r]. subst c' r2. rewrite E11. cbn [ir_in ir_ret irset_bits irset_hold].
          replace (is_wrap (iset_mode s BAD)) with (is_wrap s) by (destruct s; reflexivity).
          replace (is_wbits (iset_mode s BAD)) with (is_wbits s) by (destruct s; reflexivity). replace (is_flags (iset_mode s BAD)) with (is_flags s) by (destruct s; reflexivity).
          replace (is_mode (iset_mode s BAD)) with BAD by (destruct s; reflexivity).
          replace (is_havedict (iset_mode s BAD)) with (is_havedict s) by (destruct s; reflexivity).
          refine (conj Xwrap (conj (lxwb_to _ _ _ _ Xwbits (fun _ => or_intror eq_refl)) (conj _ (conj _ (conj Xin (conj Xret (conj _ (conj Xhd (conj _ _))))))))); [live_mode_tac | | unfold MSG_invalid_window_size; lia | bk_side | fg_side].
          destruct Xflags as [X0 | [(X1 & _ & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; destruct Hw as [E|[E|[E|E]]]; rewrite E in Xr0; discriminate Xr0
          | right; right; right; exact Xg4].
          split; [exact X1|]. split; [right; reflexivity | exact XO].
        * symex_reg HR' (19%bv : reg) as G18'. symex_reg HR' (26%bv : reg) as G25'. symex_reg HR' (23%bv : reg) as G24'. symex_reg HR' (25%bv : reg) as G22'.
          unfold LREG_arm, LVARS; cbn [w_r]. subst r2. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
          split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr; first [exact G24' | exact G22' | rewrite G18'; rewrite ?szwrap32_small by (clear - Rbits Hb16; lia); f_equal; lia | exact G25' | match goal with |- ?G => idtac "REG3 LEFT" G end].
      + subst M2 M1 r2. cbn [ir_put irset_bits irset_hold].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia]. }
     
    destruct (is_wbits s =? 0) eqn:E0; cbn [negb andb].
    { pose proof (head_ok v C s c r1 R M Hmode Hw Hwb Hhd HM HRC HX HJ RI CI Hb16 DV M8 ltac:(subst len; clear - BW; lia)
                    (or_introl (proj1 (Z.eqb_eq _ _) E0))) as HO.
      rewrite E0 in HO. exact HO. }
    destruct (Z.ltb_spec (is_wbits s) len) as [BW2|BW2].
    {  
      assert (BW' : ~ 7 < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4) by (clear - BW; lia).
      assert (BW2' : is_wbits s < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) by (subst len; exact BW2).
      hide17 Hw. hide17 Xhd.
      arm_symexP hje_pins ilS 60%nat [true; false; false; false; false; false; false]
        [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 595056260442243601); RVal (EVar 46%nat); RVal (ELit 16209); RVal (EVar 35%nat)]
        [(14, EVar 45%nat)] [(45%nat, 8); (46%nat, 24)] v r1 [is_wrap s; is_wbits s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1038))) M s6u_rom) R' HR' Hfr Hms.
      all: try wrap_brc Hw.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFT3b" G end.
      set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrUS.a_inflate_19)) in *.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
      set (c' := icset_msg c MSG_invalid_window_size).
      assert (HM1 : LMEM v (mkW s c' r2) M1) by (apply (LMEM_regs v s c' r1 c' r2); [exact (LMEM_store_msg v C s c r1 M MSG_invalid_window_size HM Hput) | subst r2; reflexivity ..]).
      assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r2) M2).
      { apply (LMEM_store_scalar v C s c' r2 _ M1 8 _ HM1); [lia | cbn; lia | subst r2; exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      pose proof (icset_msg_facts c MSG_invalid_window_size) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M2, (arm6_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
      + split; [exact HM2|]. split; [subst M2 M1; apply (RETC_regs v (mkW s c r1)); [retc_tower C HRC | subst r2; reflexivity]|]. split.
        * unfold LX; cbn [w_s w_c w_r]. subst c' r2. rewrite E11. cbn [ir_in ir_ret irset_bits irset_hold].
          replace (is_wrap (iset_mode s BAD)) with (is_wrap s) by (destruct s; reflexivity).
          replace (is_wbits (iset_mode s BAD)) with (is_wbits s) by (destruct s; reflexivity). replace (is_flags (iset_mode s BAD)) with (is_flags s) by (destruct s; reflexivity).
          replace (is_mode (iset_mode s BAD)) with BAD by (destruct s; reflexivity).
          replace (is_havedict (iset_mode s BAD)) with (is_havedict s) by (destruct s; reflexivity).
          refine (conj Xwrap (conj (lxwb_to _ _ _ _ Xwbits (fun _ => or_intror eq_refl)) (conj _ (conj _ (conj Xin (conj Xret (conj _ (conj Xhd (conj _ _))))))))); [live_mode_tac | | unfold MSG_invalid_window_size; lia | bk_side | fg_side].
          destruct Xflags as [X0 | [(X1 & _ & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; destruct Hw as [E|[E|[E|E]]]; rewrite E in Xr0; discriminate Xr0
          | right; right; right; exact Xg4].
          split; [exact X1|]. split; [right; reflexivity | exact XO].
        * symex_reg HR' (19%bv : reg) as G18'. symex_reg HR' (26%bv : reg) as G25'. symex_reg HR' (23%bv : reg) as G24'. symex_reg HR' (25%bv : reg) as G22'.
          unfold LREG_arm, LVARS; cbn [w_r]. subst r2. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
          split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr; first [exact G24' | exact G22' | rewrite G18'; rewrite ?szwrap32_small by (clear - Rbits Hb16; lia); f_equal; lia | exact G25' | match goal with |- ?G => idtac "REG3b LEFT" G end].
      + subst M2 M1 r2. cbn [ir_put irset_bits irset_hold].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia]. }
     
    assert (BW2n : ~ is_wbits s < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) by (subst len; clear - BW2; lia).
    pose proof (head_ok v C s c r1 R M Hmode Hw Hwb Hhd HM HRC HX HJ RI CI Hb16 DV M8 ltac:(subst len; clear - BW; lia)
                  (or_intror BW2n)) as HO.
    rewrite E0 in HO. exact HO.
  Qed.

  Lemma head_B_sim : forall s c r1 R M,
    is_mode s = HEAD -> (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (is_wbits s = 0 \/ 8 <= is_wbits s <= 23) -> cv_hd v = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 16 <= ir_bits r1 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1038))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (head_B (mkW s c r1)) R' M' pc'.
  Proof using fx v C.
    intros s c r1 R M Hmode Hw Hwb Hhd HM HRC HX HJ RI CI Hb16.
    destruct (Z_lt_le_dec ((((ir_hold r1 * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + ir_hold r1 / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64) 595056260442243601) as [DV0|NDV0].
    - destruct (Z.eq_dec (ir_hold r1 mod 2 ^ 4) 8) as [M80|M8n].
      + exact (head_B_sim_cw s c r1 R M Hmode Hw Hwb Hhd HM HRC HX HJ RI CI Hb16 DV0 M80).
      + exact (head_B_sim_cm s c r1 R M Hmode Hw Hwb Hhd HM HRC HX HJ RI CI Hb16 DV0 M8n).
    - exact (head_B_sim_c31 s c r1 R M Hmode Hw Hwb Hhd HM HRC HX HJ RI CI Hb16 NDV0).
  Qed.
End HeadBody2.

Section HeadRaw.
  Variable v : icv.
  Hypothesis C : ictx v.

  

  Lemma head_raw : forall s c r R M,
    is_mode s = HEAD -> is_wrap s = 0 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1a4))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (ARun tt (mkW (iset_mode s TYPEDO) c r)) R' M' pc'.
  Proof using fx v C.
    intros s c r R M Hmode Hw0 HM HRC HX HF HV RI CI.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_fix HF. open_vars HV. open_rinv RI. open_cinv CI. open_frame Mfr.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. rewrite Hw0 in C16.
    arm_symex ilS 10%nat [true] [RVal (ELit 0)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1a4))) M s6u_rom) R' HR' Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "RAW LEFT" G end.
    set (M1 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16192)) in *.
    assert (HM1 : LMEM v (mkW (iset_mode s TYPEDO) c r) M1).
    { apply (LMEM_store_scalar v C s c r _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_mode_h M (cv_S v) _ s TYPEDO Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    arm_disp C HM1 Hfr R2 Hms2 G26' Hfr2.
    exists R2, M1, (arm6_pc (is_mode (iset_mode s TYPEDO))). split; [eapply msteps_trans; [| exact Hms2]; subst M1; by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
    - split; [exact HM1|]. split; [subst M1; retc_tower C HRC|]. split.
      + assert (Ef : is_flags (iset_mode s TYPEDO) = is_flags s) by (destruct s; reflexivity).
        assert (Ew : is_wrap (iset_mode s TYPEDO) = is_wrap s) by (destruct s; reflexivity).
        apply (LX_step8 v s c r (iset_mode s TYPEDO) c r HX); try (destruct s; reflexivity);
          [live_mode_tac | destruct Xwrap as [[[E|E] | (_ & E)] | [E|[E|[E|E]]]]; first [exact E | rewrite Hw0 in E; discriminate E]
          | | exact Xret | exact Xmsg | bk_side].
        rewrite Ef, Ew. destruct Xflags as [X0 | [(X1 & _ & _) | [(X1 & _) | (Xg & _)]]];
          [left; exact X0 | right; right; left; split; [exact X1 | exact Hw0] | right; right; left; split; [exact X1 | exact Hw0]
          | exfalso; clear - Hw0 Xg; lia].
      + unfold LREG_arm, LVARS; cbn [w_r]. split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
        regs_via2 Hfr2 Hfr; first [assumption | match goal with |- ?G => idtac "RAW REG LEFT" G end].
    - subst M1.
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.
End HeadRaw.

Lemma sr_head : forall s, SRNGq s -> is_head s = 0.
Proof using. intros s H. do 30 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.
 
Lemma sr_wbits : forall s, SRNGq s -> is_wbits s = 0 \/ 8 <= is_wbits s <= 23.
Proof using. intros s H. do 8 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.

 
End FXG.
