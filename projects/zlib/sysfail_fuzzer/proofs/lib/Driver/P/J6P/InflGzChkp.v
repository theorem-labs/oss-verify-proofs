(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflGzChkp to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/InflA_Check2.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun AdlerModel ZChecksum ZChkAdl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import CalleeAny6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflAdlerExact.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflArmLib6cp InflNeed6p InflA_Check1p InflA_Check2p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Callee6cp InflGzLenp InflDisp6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6P Require Export InflGzChk0p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require CkModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require CkZAgree.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Transparent UPDATE_CHECK_bytes iadler32_upd ZSWAP32 icrc32_upd crc32_model.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
 
Definition lia_hid_inflgzchkp (P : Prop) : Prop := P.
Ltac hide_disj_inflgzchkp := repeat match goal with
  | H : ?A \/ ?B |- _ => change (lia_hid_inflgzchkp (A \/ B)) in H
  | H : ?A -> ?B |- _ => lazymatch type of A with Prop => lazymatch type of B with Prop => change (lia_hid_inflgzchkp (A -> B)) in H end end
  end.
Ltac unhide_disj_inflgzchkp := unfold lia_hid_inflgzchkp in *.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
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
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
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
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.


Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b0 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_fbq :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; cbv [F0]; split; [apply Z.le_refl | reflexivity]);
  try (intros; cbn [famA]; first [ apply bmod_range | apply hmod_range | apply wmod_range ]);
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac arm_symexP_open P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  symex_open DPSImg.psegsS C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Local Ltac arm_symex_open C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexP_open arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition check_G (w1 : iw) : ares unit :=
  let s := w_s w1 in let c := w_c w1 in let r := w_r w1 in
  let out := ir_out r - ir_left r in
  let c2 := icset_total_out c (wrap64 (ic_total_out c + out)) in
  let s2 := iset_total s (wrap64 (is_total s + out)) in
  let A := UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ir_put r - out) out) in
  let upd := negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) in
  let s3 := if upd then iset_check s2 A else s2 in
  let c3 := if upd then icset_adler c2 A else c2 in
  let r3 := irset_out r (ir_left r) in
  let hv := if negb (is_flags s =? 0) then ir_hold r else ZSWAP32 (ir_hold r) in
  if negb (Z.land (is_wrap s) 4 =? 0) && negb (hv =? is_check s3)
  then ARun tt (mkW (iset_mode s3 BAD) (icset_msg c3 MSG_incorrect_data_check) r3)
  else arm_LENGTH (mkW (iset_mode s3 LENGTH) c3 (irset_bits (irset_hold r3 0) 0)).

 
Ltac rhs_fix EB s c1 :=
  lazymatch type of EB with ?B = _ =>
    lazymatch goal with
    | |- _ = (if true then _ else _) => idtac
    | |- _ = (if false then _ else _) => idtac
    | |- _ = (if ?B' then _ else _) => let E := fresh in assert (E : B' = B) by (destruct s, c1; reflexivity); rewrite E, EB
    end
  end.

Lemma arm_CHECK_runG : forall s c r c1 r1,
  is_wrap s <> 0 ->
  NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c1 r1) ->
  0 <= ir_out r1 - ir_left r1 < 2 ^ 32 ->
  arm_CHECK (mkW s c r) = check_G (mkW s c1 r1).
Proof.
  intros s c r c1 r1 Hw HN Ho.
  unfold arm_CHECK. mstep1 (@gs_eq inflate_state). rewrite (proj2 (Z.eqb_neq _ _) Hw). change (negb false) with true. cbv iota.
  rewrite abind_run. rewrite abind_run, HN. mstep1 (@gr_eq iregs). rewrite (wrap32_id (ir_out r1 - ir_left r1)) by exact Ho.
  mstep1 ur_eq. mstep1 uc_eq. mstep1 us_eq. mstep1 (@gs_eq inflate_state). irnorm.
  replace (is_wrap (iset_total s _)) with (is_wrap s) by (destruct s; reflexivity).
  unfold check_G. cbn [w_s w_c w_r].
  destruct (negb (Z.land (is_wrap s) 4 =? 0) && negb (ir_out r1 - ir_left r1 =? 0)) eqn:EU; cbv iota.
  - rewrite abind_run. cbv beta. cbn [w_c w_r]. mstep1 set_adler_check_eq.
    mstep1 ur_eq. mstep1 HOLD_eq. mstep1 (@gs_eq inflate_state). irnorm.
    match goal with |- context [if ?B then ?X else _] => lazymatch X with context [go_bad] => destruct B eqn:EB end end.
    + mstep1 go_bad_eq. rewrite aret_eq. cbv iota. rewrite aret_eq.
      rhs_fix EB s c1.
      destruct s, c1; reflexivity.
    + mstep1 INITBITS_eq. rewrite aret_eq. cbv iota. mstep1 set_mode_eq.
      rhs_fix EB s c1.
      destruct s, c1; reflexivity.
  - mstep1 (@aret_eq unit). mstep1 ur_eq. mstep1 HOLD_eq. mstep1 (@gs_eq inflate_state). irnorm.
    match goal with |- context [if ?B then ?X else _] => lazymatch X with context [go_bad] => destruct B eqn:EB end end.
    + mstep1 go_bad_eq. rewrite aret_eq. cbv iota. rewrite aret_eq.
      rhs_fix EB s c1.
      destruct s, c1; reflexivity.
    + mstep1 INITBITS_eq. rewrite aret_eq. cbv iota. mstep1 set_mode_eq.
      rhs_fix EB s c1.
      destruct s, c1; reflexivity.
Qed.

 
Lemma land4_set : forall w, 0 < w < 8 -> Z.land w 4 <> 0 -> Z.land w 4 = 4.
Proof.
  intros w Hw H. assert (Hc : w = 1 \/ w = 2 \/ w = 3 \/ w = 4 \/ w = 5 \/ w = 6 \/ w = 7) by lia.
  destruct Hc as [E|[E|[E|[E|[E|[E|E]]]]]]; subst w; cbv in H |- *; congruence.
Qed.

Section CheckG.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_cje HJ :=
    let X := fresh in pose proof HJ as X; unfold CJE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G13 & G26 & G27); open_fix HF.

  

  Definition KC (wv : Z) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ LVR v r R /\ getr R 13 = zw wv /\ getr R 14 = zw (Z.land wv 4)
    /\ getr R 27 = zw (cv_I0 v + ir_next r) /\ getr R 26 = zw (cv_I0 v + ir_next r).
  Ltac open_kc HK :=
    let X := fresh in pose proof HK as X; unfold KC, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G13 & G14 & G26 & G27); open_fix HF.

   
  Definition r_len (r : iregs) : iregs := irset_bits (irset_hold (irset_out r (ir_left r)) 0) 0.
  Definition cmp_bad (s : inflate_state) (r : iregs) : bool :=
    negb (Z.land (is_wrap s) 4 =? 0) && negb ((if negb (is_flags s =? 0) then ir_hold r else ZSWAP32 (ir_hold r)) =? is_check s).

  Ltac len_facts HR' Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR' n as G; rewrite G; first [reflexivity | assumption | f_equal; lia] end
          | match goal with |- ?G => idtac "KLEN LEFT" G end ].

  Ltac kc_close HR Hfr :=
    unfold KC, LVR, LFIX, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR n as G; rewrite G;
              first [ reflexivity | assumption
                    | (change 18446744073709535436 with ((-16180) mod 2 ^ 64); apply zw_neg_mod)
                    | (rewrite ?szwrap32_of_mod32 by lia; rewrite ?Z.mod_small by lia; reflexivity)
                    | f_equal; lia
                    | match goal with |- ?GG => idtac "KC REG" GG end ] end
          | match goal with |- ?G => idtac "KC CLOSE LEFT" G end ].

   
  Lemma chkG_cmp : forall s c r R M,
    is_mode s = CHECK -> 0 < is_wrap s < 8 -> - 2 ^ 31 <= is_flags s < 2 ^ 31 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> KC (is_wrap s) r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPSImg.psegsS (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xfec))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ if cmp_bad s r
         then arm_post v (mkW s c r) M (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_data_check) (irset_out r (ir_left r)))) R' M' pc'
         else pc' = addr! (AddrPS.f_inflate + 0x1050)
              /\ LMEM v (mkW (iset_mode s LENGTH) c (r_len r)) M' /\ RETC v (mkW (iset_mode s LENGTH) c (r_len r)) M'
              /\ LX v (mkW (iset_mode s LENGTH) c (r_len r)) /\ LFIX v R' /\ LVARS v (mkW (iset_mode s LENGTH) c (r_len r)) R'
              /\ getr R' 13 = zw (is_wrap s)
              /\ MFRAME v (ir_put r) (ir_put r) M M' /\ RINV (cv_NI v) (cv_NO v) (r_len r).
  Proof.
    intros s c r R M Hmode Hw Hflr Hck HM HRC HX HK RI CI. open_kc HK.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24. pose proof (is6p_check_h _ _ _ _ Msc) as C32.
     
    set (Mo := wbytes M (zw (cv_sp v - 224 + 80)) (Z_to_le_bytes 8 (ir_left r))).
    set (M3 := wbytes Mo (zw (cv_S v + 8)) (Z_to_le_bytes 4 16207)).
    assert (HM3 : LMEM v (mkW (iset_mode s LENGTH) c (r_len r)) M3).
    { assert (HMo : LMEM v (mkW s c (irset_out r (ir_left r))) Mo).
      { subst Mo. apply (LMEM_store_outc v C s c r (irset_out r (ir_left r)) M HM Hput); [reflexivity | cbn; clear - Rlf0 Rpl Rpt0 CP0; lia]. }
      apply (LMEM_regs v (iset_mode s LENGTH) c (irset_out r (ir_left r)) c (r_len r)); [| reflexivity ..].
      apply (LMEM_store_scalar v C s c (irset_out r (ir_left r)) _ Mo 8 _ HMo); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h Mo (cv_S v) _ s LENGTH (lm_sc _ _ _ HMo)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HRC3 : RETC v (mkW (iset_mode s LENGTH) c (r_len r)) M3) by (subst M3 Mo; apply (RETC_regs v (mkW s c r)); [retc_tower C HRC | reflexivity]).
    assert (HX3 : LX v (mkW (iset_mode s LENGTH) c (r_len r))).
    { apply (LX_step0 v s c r _ c (r_len r) HX NH NB); try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side]. }
    assert (HF3 : MFRAME v (ir_put r) (ir_put r) M M3).
    { subst M3 Mo. apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - Csp; lia | clear - Csp; cbn; lia | left; unfold INF_FRAME, INF_SCRATCH; clear; cbn; lia]. }
    assert (RI3 : RINV (cv_NI v) (cv_NO v) (r_len r)) by (unfold r_len, RINV; irnorm; change (2 ^ 0) with 1; clear - Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp; lia).
     
    set (Mb1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrPS.d_lit_imsg_incorrect_data_check)).
    set (Mb2 := wbytes Mb1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)).
    set (Mb := wbytes Mb2 (zw (cv_sp v - 224 + 80)) (Z_to_le_bytes 8 (ir_left r))).
    set (cb := icset_msg c MSG_incorrect_data_check).
    assert (HMb : LMEM v (mkW (iset_mode s BAD) cb (irset_out r (ir_left r))) Mb).
    { assert (HMb1 : LMEM v (mkW s cb r) Mb1) by (exact (LMEM_store_msg v C s c r M MSG_incorrect_data_check HM Hput)).
      assert (HMb2 : LMEM v (mkW (iset_mode s BAD) cb r) Mb2).
      { apply (LMEM_store_scalar v C s cb r _ Mb1 8 _ HMb1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6p_upd_mode_h Mb1 (cv_S v) _ s BAD (lm_sc _ _ _ HMb1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      subst Mb. apply (LMEM_store_outc v C (iset_mode s BAD) cb r (irset_out r (ir_left r)) Mb2 HMb2 Hput); [reflexivity | cbn; clear - Rlf0 Rpl Rpt0 CP0; lia]. }
    pose proof (icset_msg_facts c MSG_incorrect_data_check) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    assert (HXb : LX v (mkW (iset_mode s BAD) cb (irset_out r (ir_left r)))).
    { apply (LX_step0 v s c r _ cb (irset_out r (ir_left r)) HX NH NB); subst cb; try reflexivity; [live_mode_tac | exact Xret | rewrite E11; unfold MSG_incorrect_data_check; lia | bk_side]. }
    assert (HFb : MFRAME v (ir_put r) (ir_put r) M Mb).
    { subst Mb Mb2 Mb1.
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - Csp; lia | clear - Csp; cbn; lia | left; unfold INF_FRAME, INF_SCRATCH; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia]. }
    unfold cmp_bad.
    destruct (Z.eqb_spec (Z.land (is_wrap s) 4) 0) as [W0|W4]; cbn [negb andb].
    -  
      rewrite W0 in G14.
      hide_disj_inflgzchkp. arm_symexP_open j1011_pins (ilSx [] []) 20%nat [true] (@nil (option expr)) [(13, EVar 45%nat); (14, ELit 0)] [(45%nat, 8)] v r [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xfec))) M s6p_rom) R' HR' Hfr Hms. 5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: first [ solve [arm_side] | unhide_disj_inflgzchkp; try arm_side ].
      all: unhide_disj_inflgzchkp.
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "KC0 LEFT" G end.
      exists R', M3, (addr! (AddrPS.f_inflate + 0x1050)). split; [subst M3 Mo; by_run Hms|].
      split; [reflexivity|]. split; [exact HM3|]. split; [exact HRC3|]. split; [exact HX3|].
      split; [apply (LFIX_frame v R R' _ HF Hfr); reflexivity|]. split; [unfold LVARS, r_len; cbn [w_r]; irnorm; len_facts HR' Hfr|].
      split; [rewrite (Hfr (13%bv : reg) eq_refl); exact G13|]. split; [exact HF3 | exact RI3].
    - pose proof (land4_set (is_wrap s) Hw W4) as Ew4. rewrite Ew4 in G14.
      destruct (Z.eq_dec (is_flags s) 0) as [Hf|Hfn].
      +  
        rewrite Hf in C24 |- *. cbn [Z.eqb negb]. rewrite <- (zswap_exec (ir_hold r)).
        set (X := (Z.lor (Z.lor (ir_hold r * 2 ^ 24) (Z.land (ir_hold r) 65280 * 2 ^ 8)) (Z.lor (Z.land (ir_hold r / 2 ^ 8) 65280) (ir_hold r mod 2 ^ 32 / 2 ^ 24))) mod 2 ^ 32).
        destruct (Z.eqb_spec X (is_check s)) as [EQ|NE]; cbn [negb].
        * hide_disj_inflgzchkp. arm_symexP_open j1011_pins (ilSx [] []) 40%nat [false; false; false] [RVal (ELit 0); RVal (EVar 46%nat)] [(13, EVar 45%nat); (14, ELit 4)]
            [(45%nat, 8); (46%nat, 2 ^ 64)] v r [is_wrap s; is_check s] NoVals (famA c s)
            (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xfec))) M s6p_rom) R' HR' Hfr Hms. 5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
          all: first [ solve [arm_side] | unhide_disj_inflgzchkp; try arm_side ].
          all: unhide_disj_inflgzchkp.
          all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "KC1 LEFT" G end.
          exists R', M3, (addr! (AddrPS.f_inflate + 0x1050)). split; [subst M3 Mo; by_run Hms|].
          split; [reflexivity|]. split; [exact HM3|]. split; [exact HRC3|]. split; [exact HX3|].
          split; [apply (LFIX_frame v R R' _ HF Hfr); reflexivity|]. split; [unfold LVARS, r_len; cbn [w_r]; irnorm; len_facts HR' Hfr|].
          split; [rewrite (Hfr (13%bv : reg) eq_refl); exact G13|]. split; [exact HF3 | exact RI3].
        * hide_disj_inflgzchkp. arm_symexP_open j1011_pins (ilSx [pc6p_disp] []) 40%nat [false; false; true] [RVal (ELit 0); RVal (EVar 46%nat)] [(13, EVar 45%nat); (14, ELit 4)]
            [(45%nat, 8); (46%nat, 2 ^ 64)] v r [is_wrap s; is_check s] NoVals (famA c s)
            (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xfec))) M s6p_rom) R' HR' Hfr Hms. 5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
          all: first [ solve [arm_side] | unhide_disj_inflgzchkp; try arm_side ].
          all: unhide_disj_inflgzchkp.
          all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "KC2 LEFT" G end.
          arm_disp C HMb Hfr R2 Hms2 G8' Hfr2.
          exists R2, Mb, (arm6p_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst Mb Mb2 Mb1; by_run Hms|].
          cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode | exact HFb]].
          split; [exact HMb|]. split; [subst Mb Mb2 Mb1; apply (RETC_regs v (mkW s c r)); [retc_tower C HRC | reflexivity]|]. split; [exact HXb|].
          unfold LREG_arm, LVARS; cbn [w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_out].
          split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G8'].
          regs_via2 Hfr2 Hfr; first [ assumption
                                    | lazymatch goal with |- getr ?R2 27 = _ =>
                                        match goal with H : getr R2 27 = getr _ 26 |- _ => rewrite H, (Hfr (26%bv : reg) eq_refl); assumption end end
                                    | match goal with |- ?G => idtac "KC2 REG LEFT" G end].
      +  
        assert (Hfz : szwrap 32 (is_flags s mod 2 ^ 32) mod 2 ^ 64 <> 0).
        { rewrite szwrap32_of_mod32 by (clear - Hflr; lia). intros Y. apply Hfn.
          destruct (Z_lt_le_dec (is_flags s) 0) as [Neg|Nn].
          - exfalso. rewrite <- (Z.mod_unique (is_flags s) (2 ^ 64) (-1) (is_flags s + 2 ^ 64)) in Y by (clear - Hflr Neg; lia). clear - Y Hflr. lia.
          - rewrite Z.mod_small in Y by (clear - Hflr Nn; lia); exact Y. }
        rewrite (proj2 (Z.eqb_neq _ _) Hfn). cbn [negb].
        destruct (Z.eqb_spec (ir_hold r) (is_check s)) as [EQ|NE]; cbn [negb].
        * hide_disj_inflgzchkp. arm_symexP_open j1011_pins (ilSx [] []) 40%nat [false; true; false] [RVal (EVar 47%nat); RVal (EVar 46%nat)] [(13, EVar 45%nat); (14, ELit 4)]
            [(45%nat, 8); (46%nat, 2 ^ 64); (47%nat, 2 ^ 32)] v r [is_wrap s; is_check s; is_flags s mod 2 ^ 32] NoVals (famA c s)
            (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xfec))) M s6p_rom) R' HR' Hfr Hms. 5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
          all: first [ solve [arm_side] | unhide_disj_inflgzchkp; try arm_side ].
          all: unhide_disj_inflgzchkp.
          all: try exact Hfz.
          all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "KC3 LEFT" G end.
          exists R', M3, (addr! (AddrPS.f_inflate + 0x1050)). split; [subst M3 Mo; by_run Hms|].
          split; [reflexivity|]. split; [exact HM3|]. split; [exact HRC3|]. split; [exact HX3|].
          split; [apply (LFIX_frame v R R' _ HF Hfr); reflexivity|]. split; [unfold LVARS, r_len; cbn [w_r]; irnorm; len_facts HR' Hfr|].
          split; [rewrite (Hfr (13%bv : reg) eq_refl); exact G13|]. split; [exact HF3 | exact RI3].
        * hide_disj_inflgzchkp. arm_symexP_open j1011_pins (ilSx [pc6p_disp] []) 40%nat [false; true; true] [RVal (EVar 47%nat); RVal (EVar 46%nat)] [(13, EVar 45%nat); (14, ELit 4)]
            [(45%nat, 8); (46%nat, 2 ^ 64); (47%nat, 2 ^ 32)] v r [is_wrap s; is_check s; is_flags s mod 2 ^ 32] NoVals (famA c s)
            (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xfec))) M s6p_rom) R' HR' Hfr Hms. 5: ob_sok_a. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
          all: first [ solve [arm_side] | unhide_disj_inflgzchkp; try arm_side ].
          all: unhide_disj_inflgzchkp.
          all: try exact Hfz.
          all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "KC4 LEFT" G end.
          arm_disp C HMb Hfr R2 Hms2 G8' Hfr2.
          exists R2, Mb, (arm6p_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst Mb Mb2 Mb1; by_run Hms|].
          cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode | exact HFb]].
          split; [exact HMb|]. split; [subst Mb Mb2 Mb1; apply (RETC_regs v (mkW s c r)); [retc_tower C HRC | reflexivity]|]. split; [exact HXb|].
          unfold LREG_arm, LVARS; cbn [w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_out].
          split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G8'].
          regs_via2 Hfr2 Hfr; first [ assumption
                                    | lazymatch goal with |- getr ?R2 27 = _ =>
                                        match goal with H : getr R2 27 = getr _ 26 |- _ => rewrite H, (Hfr (26%bv : reg) eq_refl); assumption end end
                                    | match goal with |- ?G => idtac "KC4 REG LEFT" G end].
  Qed.

  Definition ilKG : cfg := ilSx [AddrPS.f_crc32; (addr! (AddrPS.f_inflate + 0xfec))] [].

   
  Definition M_tot (s : inflate_state) (c : icall) (r : iregs) (M : word -> option byte) : word -> option byte :=
    wbytes (wbytes M (zw (cv_ZP v + 40)) (Z_to_le_bytes 8 (wrap64 (ic_total_out c + (ir_out r - ir_left r)))))
           (zw (cv_S v + 48)) (Z_to_le_bytes 8 (wrap64 (is_total s + (ir_out r - ir_left r)))).

   
  Lemma chkG_pre0 : forall s c r R M,
    0 < is_wrap s < 8 -> (Z.land (is_wrap s) 4 = 0 \/ ir_out r - ir_left r = 0) ->
    0 <= is_total s < 2 ^ 64 -> 0 <= ic_total_out c < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> CJE v (is_wrap s) c r R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R',
      msteps DPSImg.psegsS (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xbb4))) M s6p_rom)
        (mkst R' (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xfec))) (M_tot s c r M) s6p_rom)
      /\ KC (is_wrap s) r R'.
  Proof.
    intros s c r R M Hw Hnu Htot Htoto HM HJ RI. open_cje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. open_frame Mfr. open_zs Mzs. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (is6p_total_h _ _ _ _ Msc) as C40.
    assert (Hout : 0 <= ir_out r - ir_left r <= ir_put r /\ ir_out r - ir_left r < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
    unfold M_tot.
    destruct (Z.eqb_spec (Z.land (is_wrap s) 4) 0) as [W0|W4].
    - hide_disj_inflgzchkp. arm_symexP_open j1011_pins ilKG 30%nat [true] [RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)] [(13, EVar 45%nat)]
        [(45%nat, 8); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)] v r [is_wrap s; ic_total_out c; is_total s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xbb4))) M s6p_rom) R' HR' Hfr Hms. 5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: first [ solve [arm_side] | unhide_disj_inflgzchkp; try arm_side ].
      all: unhide_disj_inflgzchkp.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "KP0 LEFT" G end.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms by (clear - Hout; lia).
      rewrite <- (le8_wrap64 (ic_total_out c + _)), <- (le8_wrap64 (is_total s + _)) in Hms.
      exists R'. split; [by_run Hms | kc_close HR' Hfr].
    - destruct Hnu as [Hnu | E0]; [exfalso; exact (W4 Hnu)|].
      assert (Eol : ir_out r = ir_left r) by (clear - E0; lia).
      hide_disj_inflgzchkp. arm_symexP_open j1011_pins ilKG 30%nat [false; true] [RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)] [(13, EVar 45%nat)]
        [(45%nat, 8); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)] v r [is_wrap s; ic_total_out c; is_total s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xbb4))) M s6p_rom) R' HR' Hfr Hms. 5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: first [ solve [arm_side] | unhide_disj_inflgzchkp; try arm_side ].
      all: unhide_disj_inflgzchkp.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "KP1 LEFT" G end.
      rewrite E0 in Hms |- *. rewrite (Z.mod_small 0 (2 ^ 32)) in Hms by lia.
      rewrite <- (le8_wrap64 (ic_total_out c + 0)), <- (le8_wrap64 (is_total s + 0)) in Hms.
      exists R'. split; [by_run Hms | kc_close HR' Hfr].
  Qed.

   
  Definition GZPP (A : Z) (r : iregs) (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (cv_sp v - INF_FRAME) /\ getr R 8 = zw (cv_S v) /\ getr R 22 = zw (cv_S v + 168) /\ getr R 25 = zw A6P_JTAB
    /\ getr R 20 = zw 16209 /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 9 = zw (ir_left r)
    /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r)
    /\ getr R 27 = zw (cv_I0 v + ir_next r) /\ getr R 26 = zw (cv_I0 v + ir_next r) /\ getr R 10 = zw A.
  Definition pp_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (22, EAdd (EVar 33%nat) (ELit 168)); (25, ELit AddrPS.a_inflate_1); (20, ELit 16209);
     (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (9, EVar 39%nat); (23, EVar 40%nat); (24, EVar 41%nat);
     (27, EAdd (EVar 43%nat) (EVar 44%nat)); (26, EAdd (EVar 43%nat) (EVar 44%nat)); (10, EVar 45%nat)].

  

  Lemma chkG_post : forall pc0 s c r A R M,
    pc0 = addr! (AddrPS.f_inflate + 0xfc4) \/ pc0 = addr! (AddrPS.f_inflate + 0xc00) ->
    0 < is_wrap s < 8 -> 0 <= A < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> GZPP A r R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R',
      msteps DPSImg.psegsS (mkst R (Z_to_bv 64 pc0) M s6p_rom)
        (mkst R' (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xfec))) (wbytes (wbytes M (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 A)) s6p_rom)
      /\ KC (is_wrap s) r R'.
  Proof.
    intros pc0 s c r A R M Hpc Hw HA HM HP RI.
    destruct HP as (G2 & G25 & G21 & G24 & G19 & G3 & G4 & G9 & G18 & G8 & G22 & G23 & G26 & G27 & G10).
    open_ictx C. open_lmem HM. open_rinv RI. open_frame Mfr. unfold mapped in *.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16.
    destruct Hpc as [-> | ->].
    -
      lazymatch goal with |- exists _, msteps _ ?st0 _ /\ _ =>
        hide_disj_inflgzchkp; arm_symexP_open pp_pins ilKG 30%nat (@nil bool) [RVal (EVar 46%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 18446744073709535436)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 8)] v r [A; is_wrap s] NoVals F0 st0 R' HR' Hfr Hms end.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: unhide_disj_inflgzchkp.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "KPOST LEFT" G end.
      exists R'; split; [by_run Hms | kc_close HR' Hfr].
    -
      lazymatch goal with |- exists _, msteps _ ?st0 _ /\ _ =>
        hide_disj_inflgzchkp; arm_symexP_open pp_pins ilKG 30%nat (@nil bool) [RVal (EVar 46%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 18446744073709535436)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 8)] v r [A; is_wrap s] NoVals F0 st0 R' HR' Hfr Hms end.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: unhide_disj_inflgzchkp.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "KPOST LEFT" G end.
      exists R'; split; [by_run Hms | kc_close HR' Hfr].
  Qed.

  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.

  

  Ltac upd_prefix s c r R M HM HRC Hput CS CZP dirs rds xvb xvals R1 HR1 Hfr1 Hms1 :=
    set (s2 := iset_total s (wrap64 (is_total s + (ir_out r - ir_left r)))) in *;
    set (c2 := icset_total_out c (wrap64 (ic_total_out c + (ir_out r - ir_left r)))) in *;
    set (M1 := wbytes M (zw (cv_ZP v + 40)) (Z_to_le_bytes 8 (wrap64 (ic_total_out c + (ir_out r - ir_left r)))));
    set (M2 := wbytes M1 (zw (cv_S v + 48)) (Z_to_le_bytes 8 (wrap64 (is_total s + (ir_out r - ir_left r)))));
    assert (HM1 : LMEM v (mkW s c2 r) M1) by (exact (LMEM_store_total_out v C s c r M _ HM Hput));
    assert (HM2 : LMEM v (mkW s2 c2 r) M2)
      by (apply (LMEM_store_scalar v C s c2 r _ M1 48 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity];
          apply (is6p_upd_total_h M1 (cv_S v) _ s _ (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]);
    assert (HF2 : MFRAME v (ir_put r) (ir_put r) M M2)
      by (subst M2 M1; apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia];
          apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia]);
    assert (HRC2 : RETC v (mkW s2 c2 r) M2) by (subst M2 M1; apply (RETC_regs v (mkW s c r)); [retc_tower C HRC | reflexivity]);
    hide_disj_inflgzchkp; arm_symexP_open j1011_pins ilKG 30%nat dirs rds [(13, EVar 45%nat)] xvb v r xvals NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xbb4))) M s6p_rom) R1 HR1 Hfr1 Hms1.

   
  Ltac pp_close Hfr2 Hfr1 B2 B10 :=
    unfold GZPP; repeat match goal with |- _ /\ _ => split end;
    first [ exact B2 | exact B10
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr2 n eq_refl), (Hfr1 n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr2 n eq_refl); assumption end
          | match goal with |- ?G => idtac "GZPP LEFT" G end ].

  Hypothesis ADLER : adler32_any_run6p ROM.

   
  Lemma chkG_pre_adler : forall s c r R M,
    0 < is_wrap s < 8 -> Z.land (is_wrap s) 4 <> 0 -> ir_out r - ir_left r <> 0 -> is_flags s = 0 -> 0 <= is_check s < 2 ^ 64 ->
    0 <= is_total s < 2 ^ 64 -> 0 <= ic_total_out c < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> CJE v (is_wrap s) c r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    let A := iadler32_upd (is_check s) (arr_slice (ic_outbuf c) (ir_put r - (ir_out r - ir_left r)) (ir_out r - ir_left r)) in
    let s3 := iset_check (iset_total s (wrap64 (is_total s + (ir_out r - ir_left r)))) A in
    let c3 := icset_adler (icset_total_out c (wrap64 (ic_total_out c + (ir_out r - ir_left r)))) A in
    exists R' M',
      msteps DPSImg.psegsS (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xbb4))) M s6p_rom) (mkst R' (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xfec))) M' s6p_rom)
      /\ KC (is_wrap s) r R' /\ LMEM v (mkW s3 c3 r) M' /\ RETC v (mkW s3 c3 r) M' /\ MFRAME v (ir_put r) (ir_put r) M M' /\ 0 <= A < 2 ^ 32.
  Proof.
    intros s c r R M Hw W4 E0 Hf Hck Htot Htoto HM HRC HJ RI CI A s3 c3. open_cje HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_rinv RI. open_cinv CI. open_frame Mfr. open_zs Mzs. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24. rewrite Hf in C24.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (is6p_total_h _ _ _ _ Msc) as C40. pose proof (is6p_check_h _ _ _ _ Msc) as C32.
    assert (Hout : 0 <= ir_out r - ir_left r <= ir_put r /\ ir_out r - ir_left r < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
    assert (HNO : 0 < cv_NO v) by (clear - E0 Hout Hput; lia).
    upd_prefix s c r R M HM HRC Hput CS CZP [false; false; true]
      [RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (ELit 0); RVal (EVar 48%nat)]
      [(45%nat, 8); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64)] [is_wrap s; ic_total_out c; is_total s; is_check s] R1 HR1 Hfr1 Hms1. 5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: unhide_disj_inflgzchkp.
    all: try arm_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "KPA LEFT" G end.
    rewrite (Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
    rewrite <- (le8_wrap64 (ic_total_out c + _)), <- (le8_wrap64 (is_total s + _)) in Hms1. fold M1 in Hms1. fold M2 in Hms1.
    symex_reg HR1 (10%bv : reg) as A10. symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (12%bv : reg) as A12. symex_reg HR1 (1%bv : reg) as A1.
    symex_reg HR1 (9%bv : reg) as A8.
    rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in A11 by (clear - Hout; lia).
    rewrite ?szwrap32_small in A11 by (clear - Hout; lia). rewrite ?szwrap32_small in A12 by (clear - Hout; lia).
    rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in A12 by (clear - Hout; lia).
    assert (A2 : getr R1 2 = zw (cv_sp v - 224)) by (rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2).
    set (n := Z.to_nat (ir_out r - ir_left r)).
    assert (Hn : Z.of_nat n = ir_out r - ir_left r) by (subst n; apply Z2Nat.id; clear - Hout; lia).
    set (d := cbytes (arr_get (ic_outbuf c)) (ir_put r - (ir_out r - ir_left r)) n).
    assert (Hlen : length d = n) by (subst d; apply cbytes_length).
    pose proof HM2 as HM2'. clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
    clear Fsv F104 F96 F88 F72 F56 F48 F40 F32 F24 F16 F8 Fd0 Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88 C24 C16 C40 C32.
    open_lmem HM2'. unfold mapped in *.
    pose proof (cells_rdn_bytes DPSImg.psegsS M2 (cv_P0 v) (ir_put r) (arr_get (ic_outbuf c)) (ir_put r - (ir_out r - ir_left r)) n Mout
                  ltac:(clear - Hout; lia) ltac:(rewrite Hn; clear - Hout; lia) ltac:(clear - CP0; lia) ltac:(clear - CP0 Hput; lia)) as Hrdn.
    fold d in Hrdn. rewrite <- Hlen in Hrdn.
    destruct (ADLER M2 R1 (is_check s) (cv_P0 v + (ir_put r - (ir_out r - ir_left r))) d (cv_sp v - 224) (zw (addr! (AddrPS.f_inflate + 0xfc4))) Hrdn
                Hck ltac:(clear - CP0 Hout Hput; lia)
                ltac:(rewrite Hlen, Hn; clear - CP0 Hout Hput; lia) ltac:(rewrite Hlen, Hn; clear - Hout; lia)
                ltac:(unfold ADLER_FR6p; clear - Csp; lia) ltac:(clear - Csp; lia))
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { intros x Hx. apply Mmap_f. unfold ADLER_FR6p in Hx. clear - Hx. lia. }
    { rewrite Hlen, Hn. intros _. specialize (CfP HNO). unfold sep, ADLER_FR6p in *. clear - CfP Hout Hput Rpl CP0. lia. }
    { apply ROMok. exact Mrod. }
    { apply ret_ok_lit; [lia | reflexivity]. }
    { exact A1. }
    { exact A2. }
    { exact A10. }
    { change (reg_get R1 11) with (getr R1 11). rewrite A11. f_equal. lia. }
    { change (reg_get R1 12) with (getr R1 12). rewrite A12, Hlen, Hn. reflexivity. }
    assert (EA : iadler32_upd (is_check s) (bZ d) = A).
    { subst A d.
      rewrite bZ_cbytes; [rewrite Hn; reflexivity|]. intros i Hi. apply Coutb. rewrite Hn in Hi. clear - Hi Hout Hput. lia. }
    rewrite EA in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    pose proof (InflAdlerExact.iadler32_upd_range32 (is_check s) (arr_slice (ic_outbuf c) (ir_put r - (ir_out r - ir_left r)) (ir_out r - ir_left r))) as HA32.
    change (iadler32_upd _ _) with A in HA32.
    assert (AG' : agree_out (SCR v) M2 mem3).
    { eapply agree_out_weaken; [exact AG|]. intros x Hx. unfold SCR, INF_FRAME, INF_SCRATCH, ADLER_FR6p in *. cbn in Hx |- *. clear - Hx. lia. }
    pose proof (LMEM_agree_scratch v C s2 c2 r M2 mem3 HM2 Hput AG' Hgrow) as HM3.
    pose proof (RETC_agree_scratch v C (mkW s2 c2 r) M2 mem3 HRC2 AG') as HRC3.
    assert (HF3 : MFRAME v (ir_put r) (ir_put r) M mem3).
    { destruct HF2 as (_ & Hg2 & HE2). split; [lia|]. split; [intros x Hx; apply Hgrow, Hg2, Hx|].
      intros x N1 N2 N3 N4. rewrite (AG x) by (unfold in_franges, ADLER_FR6p, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia). apply HE2; assumption. }
    assert (Ew2 : is_wrap s2 = is_wrap s) by (subst s2; destruct s; reflexivity).
    destruct (chkG_post (addr! (AddrPS.f_inflate + 0xfc4)) s2 c2 r A R2 mem3 (or_introl eq_refl) ltac:(rewrite Ew2; exact Hw) HA32
                HM3 ltac:(pp_close Hfr2 Hfr1 B2 B10) RI) as (R' & Hms3 & HK').
    rewrite Ew2 in HK'.
    set (M3 := wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) in *.
    set (M4 := wbytes M3 (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 A)) in *.
    assert (HM3b : LMEM v (mkW s3 c2 r) M3).
    { apply (LMEM_store_scalar v C s2 c2 r _ mem3 40 _ HM3); [lia | cbn; lia | exact Hput | | subst s3; reflexivity ..].
      apply (is6p_upd_check_h mem3 (cv_S v) _ s2 A (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM4 : LMEM v (mkW s3 c3 r) M4) by (exact (LMEM_store_adler v C s3 c2 r M3 A HM3b Hput)).
    exists R', M4. split.
    { apply (msteps_trans _ _ (mkst R1 (Z_to_bv 64 AddrPS.f_adler32) M2 s6p_rom)); [subst M2 M1; by_run Hms1|].
      apply (msteps_trans _ _ (mkst R2 (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xfc4))) mem3 s6p_rom)); [by_run Hms2|]. subst M4 M3; exact Hms3. }
    split; [exact HK'|]. split; [exact HM4|]. split; [subst M4 M3; apply (RETC_regs v (mkW s2 c2 r)); [retc_tower C HRC3 | reflexivity]|].
    split; [| exact HA32].
    subst M4 M3.
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
    exact HF3.
  Qed.

  Hypothesis CRC : crc32_run6pj ROM.

   
  Lemma chkG_pre_crc : forall s c r R M,
    0 < is_wrap s < 8 -> Z.land (is_wrap s) 4 <> 0 -> ir_out r - ir_left r <> 0 -> is_flags s <> 0 -> - 2 ^ 31 <= is_flags s < 2 ^ 31 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_total s < 2 ^ 64 -> 0 <= ic_total_out c < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> CJE v (is_wrap s) c r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    let A := icrc32_upd (is_check s) (arr_slice (ic_outbuf c) (ir_put r - (ir_out r - ir_left r)) (ir_out r - ir_left r)) in
    let s3 := iset_check (iset_total s (wrap64 (is_total s + (ir_out r - ir_left r)))) A in
    let c3 := icset_adler (icset_total_out c (wrap64 (ic_total_out c + (ir_out r - ir_left r)))) A in
    exists R' M',
      msteps DPSImg.psegsS (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xbb4))) M s6p_rom) (mkst R' (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xfec))) M' s6p_rom)
      /\ KC (is_wrap s) r R' /\ LMEM v (mkW s3 c3 r) M' /\ RETC v (mkW s3 c3 r) M' /\ MFRAME v (ir_put r) (ir_put r) M M' /\ 0 <= A < 2 ^ 32.
  Proof.
    intros s c r R M Hw W4 E0 Hfn Hflr Hck Htot Htoto HM HRC HJ RI CI A s3 c3. open_cje HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_rinv RI. open_cinv CI. open_frame Mfr. open_zs Mzs. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (is6p_total_h _ _ _ _ Msc) as C40. pose proof (is6p_check_h _ _ _ _ Msc) as C32.
    assert (Hfz : szwrap 32 (is_flags s mod 2 ^ 32) mod 2 ^ 64 <> 0).
    { rewrite szwrap32_of_mod32 by (clear - Hflr; lia). intros Y. apply Hfn.
      destruct (Z_lt_le_dec (is_flags s) 0) as [Neg|Nn].
      - exfalso. rewrite <- (Z.mod_unique (is_flags s) (2 ^ 64) (-1) (is_flags s + 2 ^ 64)) in Y by (clear - Hflr Neg; lia). clear - Y Hflr. lia.
      - rewrite Z.mod_small in Y by (clear - Hflr Nn; lia); exact Y. }
    assert (Hout : 0 <= ir_out r - ir_left r <= ir_put r /\ ir_out r - ir_left r < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
    assert (HNO : 0 < cv_NO v) by (clear - E0 Hout Hput; lia).
    upd_prefix s c r R M HM HRC Hput CS CZP [false; false; false]
      [RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 49%nat); RVal (EVar 48%nat)]
      [(45%nat, 8); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 32)] [is_wrap s; ic_total_out c; is_total s; is_check s; is_flags s mod 2 ^ 32] R1 HR1 Hfr1 Hms1. 5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: unhide_disj_inflgzchkp.
    all: try arm_side.
    all: try exact Hfz.
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "KPC LEFT" G end.
    rewrite (Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
    rewrite <- (le8_wrap64 (ic_total_out c + _)), <- (le8_wrap64 (is_total s + _)) in Hms1. fold M1 in Hms1. fold M2 in Hms1.
    symex_reg HR1 (10%bv : reg) as A10. symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (12%bv : reg) as A12. symex_reg HR1 (1%bv : reg) as A1.
    symex_reg HR1 (9%bv : reg) as A8.
    rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in A11 by (clear - Hout; lia).
    rewrite ?szwrap32_small in A11 by (clear - Hout; lia). rewrite ?szwrap32_small in A12 by (clear - Hout; lia).
    rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in A12 by (clear - Hout; lia).
    assert (A2 : getr R1 2 = zw (cv_sp v - 224)) by (rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2).
    set (n := Z.to_nat (ir_out r - ir_left r)).
    assert (Hn : Z.of_nat n = ir_out r - ir_left r) by (subst n; apply Z2Nat.id; clear - Hout; lia).
    set (d := cbytes (arr_get (ic_outbuf c)) (ir_put r - (ir_out r - ir_left r)) n).
    assert (Hlen : length d = n) by (subst d; apply cbytes_length).
    pose proof HM2 as HM2'. clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
    clear Fsv F104 F96 F88 F72 F56 F48 F40 F32 F24 F16 F8 Fd0 Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88 C24 C16 C40 C32.
    open_lmem HM2'. unfold mapped in *.
    pose proof (cells_rdn_bytes DPSImg.psegsS M2 (cv_P0 v) (ir_put r) (arr_get (ic_outbuf c)) (ir_put r - (ir_out r - ir_left r)) n Mout
                  ltac:(clear - Hout; lia) ltac:(rewrite Hn; clear - Hout; lia) ltac:(clear - CP0; lia) ltac:(clear - CP0 Hput; lia)) as Hrdn.
    fold d in Hrdn. rewrite <- Hlen in Hrdn.
    destruct (CRC M2 R1 (is_check s) (cv_P0 v + (ir_put r - (ir_out r - ir_left r))) d (cv_sp v - 224) (zw (addr! (AddrPS.f_inflate + 0xc00))) Hrdn
                ltac:(clear - Hck; lia) ltac:(clear - CP0 Hout Hput; lia)
                ltac:(rewrite Hlen, Hn; clear - CP0 Hout Hput; lia) ltac:(rewrite Hlen, Hn; clear - Hout; lia)
                ltac:(unfold CRC_FR6pJ; clear - Csp; lia) ltac:(clear - Csp; lia))
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { intros x Hx. apply Mmap_f. unfold CRC_FR6pJ in Hx. clear - Hx. lia. }
    { rewrite Hlen, Hn. intros _. specialize (CfP HNO). unfold sep, CRC_FR6pJ in *. clear - CfP Hout Hput Rpl CP0. lia. }
    { apply ROMok. exact Mrod. }
    { apply ret_ok_lit; [lia | reflexivity]. }
    { exact A1. }
    { exact A2. }
    { exact A10. }
    { change (reg_get R1 11) with (getr R1 11). rewrite A11. f_equal. lia. }
    { change (reg_get R1 12) with (getr R1 12). rewrite A12, Hlen, Hn. reflexivity. }
    assert (Hbm : Forall (fun b => 0 <= b < 256) (map bv_unsigned d)).
    { apply Forall_forall. intros b Hb. apply in_map_iff in Hb. destruct Hb as (y & <- & _).
      pose proof (bv_unsigned_in_range _ y) as Ry. unfold bv_modulus in Ry. change (2 ^ Z.of_N 8) with 256 in Ry. exact Ry. }
    assert (EC0 : CkModel.crc32_z_model (cv_P0 v + (ir_put r - (ir_out r - ir_left r))) (is_check s) (map bv_unsigned d) = icrc32_upd (is_check s) (map bv_unsigned d))
      by (rewrite CkZAgree.crc32_z_agree by exact Hbm; reflexivity).
    assert (EC : CkModel.crc32_z_model (cv_P0 v + (ir_put r - (ir_out r - ir_left r))) (is_check s) (map bv_unsigned d) = A).
    { rewrite EC0. subst A d. f_equal.
      pose proof (bZ_cbytes (ic_outbuf c) (ir_put r - (ir_out r - ir_left r)) n) as HbZ. rewrite Hn in HbZ. apply HbZ.
      intros i Hi. apply Coutb. clear - Hi Hout Hput. lia. }
    assert (HA32 : 0 <= A < 2 ^ 32) by (rewrite <- EC, EC0; apply icrc32_upd_range32; exact Hbm).
    rewrite EC in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) M2 mem3).
    { eapply agree_out_weaken; [exact AG|]. intros x Hx. unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6pJ in *. cbn in Hx |- *. clear - Hx. lia. }
    pose proof (LMEM_agree_scratch v C s2 c2 r M2 mem3 HM2 Hput AG' Hgrow) as HM3.
    pose proof (RETC_agree_scratch v C (mkW s2 c2 r) M2 mem3 HRC2 AG') as HRC3.
    assert (HF3 : MFRAME v (ir_put r) (ir_put r) M mem3).
    { destruct HF2 as (_ & Hg2 & HE2). split; [lia|]. split; [intros x Hx; apply Hgrow, Hg2, Hx|].
      intros x N1 N2 N3 N4. rewrite (AG x) by (unfold in_franges, CRC_FR6pJ, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia). apply HE2; assumption. }
    assert (Ew2 : is_wrap s2 = is_wrap s) by (subst s2; destruct s; reflexivity).
    destruct (chkG_post (addr! (AddrPS.f_inflate + 0xc00)) s2 c2 r A R2 mem3 (or_intror eq_refl) ltac:(rewrite Ew2; exact Hw) HA32
                HM3 ltac:(pp_close Hfr2 Hfr1 B2 B10) RI) as (R' & Hms3 & HK').
    rewrite Ew2 in HK'.
    set (M3 := wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) in *.
    set (M4 := wbytes M3 (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 A)) in *.
    assert (HM3b : LMEM v (mkW s3 c2 r) M3).
    { apply (LMEM_store_scalar v C s2 c2 r _ mem3 40 _ HM3); [lia | cbn; lia | exact Hput | | subst s3; reflexivity ..].
      apply (is6p_upd_check_h mem3 (cv_S v) _ s2 A (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM4 : LMEM v (mkW s3 c3 r) M4) by (exact (LMEM_store_adler v C s3 c2 r M3 A HM3b Hput)).
    exists R', M4. split.
    { apply (msteps_trans _ _ (mkst R1 (Z_to_bv 64 AddrPS.f_crc32) M2 s6p_rom)); [subst M2 M1; by_run Hms1|].
      apply (msteps_trans _ _ (mkst R2 (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xc00))) mem3 s6p_rom)); [by_run Hms2|]. subst M4 M3; exact Hms3. }
    split; [exact HK'|]. split; [exact HM4|]. split; [subst M4 M3; apply (RETC_regs v (mkW s2 c2 r)); [retc_tower C HRC3 | reflexivity]|].
    split; [| exact HA32].
    subst M4 M3.
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
    exact HF3.
  Qed.

  

  Lemma chkG_tail : forall s c r s3 c3 R3 M M3,
    is_mode s3 = CHECK -> (is_wrap s3 = 2 \/ is_wrap s3 = 3 \/ is_wrap s3 = 6 \/ is_wrap s3 = 7) -> - 2 ^ 31 <= is_flags s3 < 2 ^ 31 ->
    0 <= is_check s3 < 2 ^ 64 -> same_blocks s s3 -> MFRAME v (ir_put r) (ir_put r) M M3 ->
    LMEM v (mkW s3 c3 r) M3 -> RETC v (mkW s3 c3 r) M3 -> LX v (mkW s3 c3 r) -> KC (is_wrap s3) r R3 ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c3 ->
    exists R' M' pc',
      msteps DPSImg.psegsS (mkst R3 (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xfec))) M3 s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M
           (if cmp_bad s3 r then ARun tt (mkW (iset_mode s3 BAD) (icset_msg c3 MSG_incorrect_data_check) (irset_out r (ir_left r)))
            else arm_LENGTH (mkW (iset_mode s3 LENGTH) c3 (r_len r))) R' M' pc'.
  Proof.
    intros s c r s3 c3 R3 M M3 Hmode Hg Hflr Hck SB HF HM HRC HX HK RI CI.
    assert (Hw : 0 < is_wrap s3 < 8) by (clear - Hg; destruct Hg as [E|[E|[E|E]]]; rewrite E; lia).
    destruct (chkG_cmp s3 c3 r R3 M3 Hmode Hw Hflr Hck HM HRC HX HK RI CI) as (R' & M' & pc' & Hms & HC).
    destruct (cmp_bad s3 r).
    - exists R', M', pc'. split; [exact Hms|]. exact (arm_post_chain v (mkW s c r) (mkW s3 c3 r) M M3 _ R' M' pc' SB HF HC).
    - destruct HC as (-> & HM4 & HRC4 & HX4 & HF4 & HV4 & H13 & HFR4 & RI4).
      assert (SB4 : same_blocks (w_s (mkW s c r)) (w_s (mkW (iset_mode s3 LENGTH) c3 (r_len r)))) by (apply (same_blocks_trans _ _ _ SB); apply same_blocks_mode).
      assert (HF5 : MFRAME v (ir_put (w_r (mkW s c r))) (ir_put (w_r (mkW (iset_mode s3 LENGTH) c3 (r_len r)))) M M') by (exact (MFRAME_trans v _ _ _ _ _ _ HF HFR4)).
      destruct (Z.eq_dec (is_flags s3) 0) as [Hf|Hfn].
      + rewrite (arm_LENGTH_run0 (iset_mode s3 LENGTH) c3 (r_len r) ltac:(cbn; clear - Hw; lia) Hf).
        destruct (length_f0_j v C (iset_mode s3 LENGTH) c3 (r_len r) R' M' eq_refl Hw Hf HM4 HRC4 HX4 HF4 HV4 H13 RI4 CI) as (R'' & M'' & H1 & H2).
        exists R'', M'', pc6p_leave. split; [eapply msteps_trans; [exact Hms | exact H1]|].
        exact (arm_post_chain v _ _ M M' _ R'' M'' pc6p_leave SB4 HF5 H2).
      + destruct (length_gz_j v C (iset_mode s3 LENGTH) c3 (r_len r) R' M' eq_refl Hg Hfn Hflr HM4 HRC4 HX4 HF4 HV4 H13 RI4 CI) as (R'' & M'' & pc'' & H1 & H2).
        exists R'', M'', pc''. split; [eapply msteps_trans; [exact Hms | exact H1]|].
        exact (arm_post_chain v _ _ M M' _ R'' M'' pc'' SB4 HF5 H2).
  Qed.

  

  Lemma checkG_B_sim : forall s c r1 R M,
    is_mode s = CHECK -> (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) -> - 2 ^ 31 <= is_flags s < 2 ^ 31 ->
    0 <= is_check s < 2 ^ 64 ->
    0 <= is_total s < 2 ^ 64 -> 0 <= ic_total_out c < 2 ^ 64 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> CJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPSImg.psegsS (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0xbb4))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r1) M (check_G (mkW s c r1)) R' M' pc'.
  Proof.
    intros s c r1 R M Hmode Hg Hflr Hck Htot Htoto HM HRC HX HJ RI CI.
    assert (Hw : 0 < is_wrap s < 8) by (clear - Hg; destruct Hg as [E|[E|[E|E]]]; rewrite E; lia).
    pose proof HX as HX'. open_lx HX'.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof RI as RI'. open_rinv RI'. pose proof C as C'. open_ictx C'.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof CI as CI'. destruct CI' as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14).
    unfold check_G. cbn [w_s w_c w_r].
    destruct (negb (Z.land (is_wrap s) 4 =? 0) && negb (ir_out r1 - ir_left r1 =? 0)) eqn:EU; cbv iota.
    - apply andb_prop in EU. destruct EU as (EU1 & EU2).
      apply negb_true_iff, Z.eqb_neq in EU1. apply negb_true_iff, Z.eqb_neq in EU2.
      destruct (Z.eq_dec (is_flags s) 0) as [Hf|Hfn].
      + rewrite (UCB_adler s _ _ Hf).
        destruct (chkG_pre_adler s c r1 R M Hw EU1 EU2 Hf Hck Htot Htoto HM HRC HJ RI CI) as (R3 & M3 & Hms3 & HK3 & HM3 & HRC3 & HF3 & HA).
        set (A := iadler32_upd (is_check s) (arr_slice (ic_outbuf c) (ir_put r1 - (ir_out r1 - ir_left r1)) (ir_out r1 - ir_left r1))) in *.
        set (s3 := iset_check (iset_total s (wrap64 (is_total s + (ir_out r1 - ir_left r1)))) A) in *.
        set (c3 := icset_adler (icset_total_out c (wrap64 (ic_total_out c + (ir_out r1 - ir_left r1)))) A) in *.
        assert (HX3 : LX v (mkW s3 c3 r1)) by (subst s3 c3; apply (LX_step0 v s c r1 _ _ r1 HX NH NB); try reflexivity; [exact Xlive | exact Xret | exact Xmsg | bk_side]).
        assert (CI3 : CINV (cv_NI v) (cv_NO v) c3)
          by (subst c3; refine (conj K1 (conj K2 (conj K3 (conj K4 (conj K5 (conj K6 (conj K7 (conj K8 (conj K9 (conj K10 (conj K11 (conj _ (conj _ K14)))))))))))));
              [cbn [ic_total_out icset_adler icset_total_out]; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap64_range | cbn [ic_adler icset_adler]; clear - HA; lia]).
        destruct (chkG_tail s c r1 s3 c3 R3 M M3 Hmode Hg Hflr ltac:(change (is_check s3) with A; clear - HA; lia) ltac:(split; [reflexivity | split; reflexivity])
                    HF3 HM3 HRC3 HX3 HK3 RI CI3) as (R' & M' & pc' & Hms4 & HPOST).
        exists R', M', pc'. split; [eapply msteps_trans; [exact Hms3 | exact Hms4] | exact HPOST].
      + rewrite (UCB_crc s _ _ Hfn).
        destruct (chkG_pre_crc s c r1 R M Hw EU1 EU2 Hfn Hflr Hck Htot Htoto HM HRC HJ RI CI) as (R3 & M3 & Hms3 & HK3 & HM3 & HRC3 & HF3 & HA).
        set (A := icrc32_upd (is_check s) (arr_slice (ic_outbuf c) (ir_put r1 - (ir_out r1 - ir_left r1)) (ir_out r1 - ir_left r1))) in *.
        set (s3 := iset_check (iset_total s (wrap64 (is_total s + (ir_out r1 - ir_left r1)))) A) in *.
        set (c3 := icset_adler (icset_total_out c (wrap64 (ic_total_out c + (ir_out r1 - ir_left r1)))) A) in *.
        assert (HX3 : LX v (mkW s3 c3 r1)) by (subst s3 c3; apply (LX_step0 v s c r1 _ _ r1 HX NH NB); try reflexivity; [exact Xlive | exact Xret | exact Xmsg | bk_side]).
        assert (CI3 : CINV (cv_NI v) (cv_NO v) c3)
          by (subst c3; refine (conj K1 (conj K2 (conj K3 (conj K4 (conj K5 (conj K6 (conj K7 (conj K8 (conj K9 (conj K10 (conj K11 (conj _ (conj _ K14)))))))))))));
              [cbn [ic_total_out icset_adler icset_total_out]; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap64_range | cbn [ic_adler icset_adler]; clear - HA; lia]).
        destruct (chkG_tail s c r1 s3 c3 R3 M M3 Hmode Hg Hflr ltac:(change (is_check s3) with A; clear - HA; lia) ltac:(split; [reflexivity | split; reflexivity])
                    HF3 HM3 HRC3 HX3 HK3 RI CI3) as (R' & M' & pc' & Hms4 & HPOST).
        exists R', M', pc'. split; [eapply msteps_trans; [exact Hms3 | exact Hms4] | exact HPOST].
    - assert (Hnu : Z.land (is_wrap s) 4 = 0 \/ ir_out r1 - ir_left r1 = 0).
      { apply andb_false_iff in EU. destruct EU as [E|E]; apply negb_false_iff, Z.eqb_eq in E; [left | right]; exact E. }
      destruct (chkG_pre0 s c r1 R M Hw Hnu Htot Htoto HM HJ RI) as (R3 & Hms3 & HK3).
      set (s2 := iset_total s (wrap64 (is_total s + (ir_out r1 - ir_left r1)))) in *.
      set (c2 := icset_total_out c (wrap64 (ic_total_out c + (ir_out r1 - ir_left r1)))) in *.
      assert (HM1 : LMEM v (mkW s c2 r1) (wbytes M (zw (cv_ZP v + 40)) (Z_to_le_bytes 8 (wrap64 (ic_total_out c + (ir_out r1 - ir_left r1))))))
        by (exact (LMEM_store_total_out v C s c r1 M _ HM Hput)).
      assert (HM2 : LMEM v (mkW s2 c2 r1) (M_tot s c r1 M)).
      { unfold M_tot. apply (LMEM_store_scalar v C s c2 r1 _ _ 48 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6p_upd_total_h _ (cv_S v) _ s _ (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HF2 : MFRAME v (ir_put r1) (ir_put r1) M (M_tot s c r1 M)).
      { unfold M_tot. apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia]. }
      assert (HRC2 : RETC v (mkW s2 c2 r1) (M_tot s c r1 M)) by (unfold M_tot; apply (RETC_regs v (mkW s c r1)); [retc_tower C HRC | reflexivity]).
      assert (HX2 : LX v (mkW s2 c2 r1)) by (subst s2 c2; apply (LX_step0 v s c r1 _ _ r1 HX NH NB); try reflexivity; [exact Xlive | exact Xret | exact Xmsg | bk_side]).
      assert (CI2 : CINV (cv_NI v) (cv_NO v) c2)
        by (subst c2; refine (conj K1 (conj K2 (conj K3 (conj K4 (conj K5 (conj K6 (conj K7 (conj K8 (conj K9 (conj K10 (conj K11 (conj _ (conj K13 K14)))))))))))));
            cbn [ic_total_out icset_total_out]; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap64_range).
      destruct (chkG_tail s c r1 s2 c2 R3 M (M_tot s c r1 M) Hmode Hg Hflr Hck ltac:(split; [reflexivity | split; reflexivity])
                  HF2 HM2 HRC2 HX2 HK3 RI CI2) as (R' & M' & pc' & Hms4 & HPOST).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms3 | exact Hms4] | exact HPOST].
  Qed.
End CheckG.

Lemma arm_CHECK_leaveG : forall s c r w1,
  is_wrap s <> 0 -> NEEDBITS 32 (mkW s c r) = ALeave w1 -> arm_CHECK (mkW s c r) = ALeave w1.
Proof.
  intros s c r w1 Hw HN. unfold arm_CHECK. mstep1 (@gs_eq inflate_state). rewrite (proj2 (Z.eqb_neq _ _) Hw). change (negb false) with true. cbv iota.
  rewrite abind_run. rewrite abind_run, HN. reflexivity.
Qed.
End FXG.
