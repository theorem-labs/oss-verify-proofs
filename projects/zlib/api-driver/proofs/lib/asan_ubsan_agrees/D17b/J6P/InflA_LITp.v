(*         TRIAL            (ZI_INFLATE_P converter route): J6S/InflA_LIT carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import L1SymSplitArm6p.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*     (         , step 2 of         's method): open disjunctions hidden from lia over each walk, shown again after it *)
Definition lia_hid_inflalitp (P : Prop) : Prop := P.
Ltac hide_disj_inflalitp := repeat match goal with H : ?A \/ ?B |- _ => change (lia_hid_inflalitp (A \/ B)) in H end.
Ltac unhide_disj_inflalitp := unfold lia_hid_inflalitp in *.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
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
    change (arm6p_pc LIT) with (addr! (AddrP.f_inflate + 0x1e4)).
    arm_begin C HM HRC HX HF HV HP.
    pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    destruct (Z.eq_dec (ir_left r) 0) as [E0|E0].
    - (* [comment removed for export] *)
      rewrite (proj2 (Z.eqb_eq _ _) E0).
      hide_disj_inflalitp. l1sx_arm ilS 6%nat [false] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 64)] v r [ir_ret r mod 2 ^ 64] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1e4))) M s6p_rom) R' HR' Hfr Hms.
      5: l1sx_ob_sok.
      4: l1sx_ob_fb.
      3: l1sx_cut_vb.
      12-30: l1sx_go.
      3-11: l1sx_go.
      2: l1sx_ob_pins.
      1: l1sx_ob_sc.
      all: unhide_disj_inflalitp.
      all: try arm_side.
      exists R', M, pc6p_leave. split; [by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| apply MFRAME_refl].
      split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl|].
      (* [comment removed for export] *)
      symex_reg HR' (9%bv : reg) as G8'.
      unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r].
      repeat match goal with |- _ /\ _ => split end;
        try (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end).
      rewrite G8'. apply zw_neg_mod.
    - (* [comment removed for export] *)
      rewrite (proj2 (Z.eqb_neq _ _) E0).
      hide_disj_inflalitp. l1sx_arm ilS 30%nat [true; true] [RVal (EVar 45%nat); RVal (ELit (AddrP.f_inflate + 0x1458 - AddrP.a_inflate_1))] (@nil (Z * expr)) [(45%nat, 256)] v r
        [is_length s mod 256] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1e4))) M s6p_rom) R' HR' Hfr Hms.
      5: l1sx_ob_sok.
      4: l1sx_ob_fb.
      3: l1sx_cut_vb.
      5-30: l1sx_go.
      3-4: l1sx_go.
      2: l1sx_ob_pins.
      1: l1sx_ob_sc.
      all: unhide_disj_inflalitp.
      7: try arm_side.
      6: try arm_side.
      5: try arm_side.
      4: try arm_side.
      3: try arm_side.
      2: try arm_side.
      1: try arm_side.
      { apply (code_read_op DPImg.psegs M (cv_S v + 108) (is_length s)) in C92. rewrite code_op_eq in C92. exact C92. }
      set (M1 := wbytes M (zw (cv_P0 v + ir_put r)) (Z_to_le_bytes 1 (is_length s mod 256))) in Hms.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16200)) in Hms.
      exists R', M2, (addr! (AddrP.f_inflate + 0x1458)). split; [by_run Hms|].
      set (s' := iset_mode s LEN). set (c' := icset_outbuf c (arr_set (ic_outbuf c) (ir_put r) (wrap8 (is_length s)))).
      set (r' := irset_left (irset_put r (ir_put r + 1)) (wrap32 (ir_left r - 1))).
      pose proof (icset_outbuf_facts c (arr_set (ic_outbuf c) (ir_put r) (wrap8 (is_length s)))) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
      assert (Hleft1 : wrap32 (ir_left r - 1) = ir_left r - 1) by (apply wrap32_pred; clear - E0 Rlf0 Rpt0 Rpl CP0; lia).
      assert (HM1 : LMEM v (mkW s c' r') M1).
      { subst M1 c'. apply (LMEM_store_out v C s c r r' M _ _ HM); [clear - E0 Rpt0 Rlf0 Rpl; lia | exact Col | reflexivity | | reflexivity (* [comment removed for export] *)].
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6p.wrap8_mod. reflexivity. }
      assert (HM2 : LMEM v (mkW s' c' r') M2).
      { subst M2 s'. apply (LMEM_store_scalar v C s c' r' _ M1 8 _ HM1); [lia | cbn; lia | cbn [r' ir_put irset_left irset_put]; clear - E0 Rpt0 Rlf0 Rpl; lia | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6p_upd_mode_h M1 (cv_S v) _ s LEN (lm_sc _ _ _ HM1)); [clear - CS; lia | unfold is6_SIZE; clear - CS; lia]. }
      cbn [arm_post]. split; [| split; [| split]].
      + (* [comment removed for export] *) subst s'. reflexivity.
      + (* [comment removed for export] *)
        split; [exact HM2|]. split.
        { (* [comment removed for export] *) subst M2 M1. apply (RETC_other v C); [| clear - CS; lia | clear - CS; cbn; lia | unfold sep in CfS; clear - CfS; cbn; lia].
          apply (RETC_other v C); [| clear - CP0 Rpt0; lia | clear - CP0 Rpt0 Rpl Rlf0 E0; cbn; lia | specialize (CfP ltac:(clear - Rpt0 Rpl Rlf0 E0; lia)); unfold sep in CfP; clear - CfP Rpt0 Rpl Rlf0 E0; cbn; lia].
          eapply RETC_regs; [exact HRC | reflexivity]. }
        split.
        * (* [comment removed for export] *)
          unfold LX; cbn [w_s w_c w_r]. subst s' c' r'. cbn [is_wrap is_wbits is_mode is_flags iset_mode ir_out ir_left ir_in ir_ret irset_left irset_put].
          rewrite F11. destruct s; cbn in *.
          (* P2-A (J6U's E9z window): LX's wbits clause names the mode; at LIT, wbits is not 0 *)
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
        * (* [comment removed for export] *)
          unfold LREG_arm. split; [| split].
          -- apply (LFIX_frame v R R' _ HF Hfr). reflexivity.
          -- symex_reg HR' (1%bv : reg) as G1'. symex_reg HR' (19%bv : reg) as G18'.
             unfold LVARS; cbn [w_r]. subst r'. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_left irset_put].
             repeat match goal with |- _ /\ _ => split end;
               try (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end).
             ++ rewrite G18'. f_equal. lia.
             ++ rewrite G1', Hleft1. rewrite szwrap32_small by lia. reflexivity.
          -- symex_reg HR' (9%bv : reg) as G8'. intros _; exact G8'.
      + (* [comment removed for export] *)
        subst s'. split; [reflexivity | split; reflexivity].
      + (* [comment removed for export] *)
        subst M2. apply (MFRAME_store v (ir_put r) (ir_put r + 1) (ir_put r + 1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        subst M1. apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r + 1) M M); [apply MFRAME_refl | lia | clear - CP0 Rpt0; lia | clear - CP0 Rpt0 Rpl Rlf0; cbn; lia |].
        right; right; right. cbn. clear; lia.
  Qed.
End ArmLIT.
End FXG.
