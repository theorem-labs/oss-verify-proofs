(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p InflDisp6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Callee6cp InflGzCom1p InflGzHcrc1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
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

Section HcrcBody.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  Ltac open_hcje HJ :=
    let X := fresh in pose proof HJ as X; unfold HCJE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G12 & G26 & G27); open_fix HF.

   
  Definition HCALL (r : iregs) (R : bvmap 5 word) : Prop :=
    getr R 1 = zw (addr! (AddrPS.f_inflate + 0x13ec)) /\ getr R 2 = zw (cv_sp v - 224) /\ getr R 11 = zw 0
    /\ getr R 8 = zw (cv_S v) /\ getr R 9 = zw (ir_left r) /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r)
    /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r) /\ getr R 27 = zw (cv_I0 v + ir_next r)
    /\ getr R 26 = zw (cv_I0 v + ir_next r) /\ getr R 20 = zw 16209 /\ getr R 22 = zw (cv_S v + 168) /\ getr R 25 = zw A6P_JTAB
    /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4.

  Ltac hcall_close HR Hfr :=
    unfold HCALL; repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR n as G; rewrite G; first [reflexivity | f_equal; lia] end
          | match goal with |- ?G => idtac "HCALL LEFT" G end ].

   
  Lemma hcrc_tail : forall s c r R M,
    is_mode s = HCRC -> LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) ->
    RINV (cv_NI v) (cv_NO v) r -> HCALL r R ->
    exists R' M' pc',
      msteps DPSImg.psegsS (mkst R (Z_to_bv 64 AddrPS.f_crc32) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r)) R' M' pc'.
  Proof using C CRCN ROMok.
    intros s c r R M Hmode HM HRC HX RI HC.
    destruct HC as (A1 & A2 & A11 & A25 & A8 & A9 & A18 & A22 & A23 & A26 & A27 & A19 & A21 & A24 & A3 & A4).
    open_ictx C. pose proof HM as HM0. open_lmem HM0. open_frame Mfr. open_lx HX. open_rinv RI. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    destruct (CRCN M R (cv_sp v - 224) (zw (addr! (AddrPS.f_inflate + 0x13ec))))
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { unfold CRC_FR6pJ; clear - Csp; lia. }
    { clear - Csp; lia. }
    { intros x Hx. apply Mmap_f. unfold CRC_FR6pJ in Hx. clear - Hx. lia. }
    { apply ROMok. exact Mrod. }
    { apply ret_ok_lit; [lia | reflexivity]. }
    { exact A1. }
    { exact A2. }
    { exact A11. }
    change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) M mem3).
    { eapply agree_out_weaken; [exact AG|]. intros x Hx. unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6pJ in *. cbn in Hx |- *. clear - Hx. lia. }
    pose proof (LMEM_agree_scratch v C s c r M mem3 HM Hput AG' Hgrow) as HM3.
    pose proof (RETC_agree_scratch v C (mkW s c r) M mem3 HRC AG') as HRC3.
    assert (HF3 : MFRAME v (ir_put r) (ir_put r) M mem3).
    { split; [lia|]. split; [exact Hgrow|].
      intros x N1 N2 N3 N4. rewrite (AG x) by (unfold in_franges, CRC_FR6pJ, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity. }
    assert (P25 : getr R2 8 = zw (cv_S v)) by (rewrite (Hfr2 (8%bv : reg) eq_refl); exact A25).
    assert (P8 : getr R2 9 = zw (ir_left r)) by (rewrite (Hfr2 (9%bv : reg) eq_refl); exact A8).
    assert (P9 : getr R2 18 = zw (ir_have r)) by (rewrite (Hfr2 (18%bv : reg) eq_refl); exact A9).
    assert (P18 : getr R2 19 = zw (cv_P0 v + ir_put r)) by (rewrite (Hfr2 (19%bv : reg) eq_refl); exact A18).
    assert (P22 : getr R2 23 = zw (ir_hold r)) by (rewrite (Hfr2 (23%bv : reg) eq_refl); exact A22).
    assert (P23 : getr R2 24 = zw (ir_bits r)) by (rewrite (Hfr2 (24%bv : reg) eq_refl); exact A23).
    assert (P26 : getr R2 27 = zw (cv_I0 v + ir_next r)) by (rewrite (Hfr2 (27%bv : reg) eq_refl); exact A26).
    assert (P27 : getr R2 26 = zw (cv_I0 v + ir_next r)) by (rewrite (Hfr2 (26%bv : reg) eq_refl); exact A27).
    assert (P19 : getr R2 20 = zw 16209) by (rewrite (Hfr2 (20%bv : reg) eq_refl); exact A19).
    assert (P21 : getr R2 22 = zw (cv_S v + 168)) by (rewrite (Hfr2 (22%bv : reg) eq_refl); exact A21).
    assert (P24 : getr R2 25 = zw A6P_JTAB) by (rewrite (Hfr2 (25%bv : reg) eq_refl); exact A24).
    assert (P3 : getr R2 3 = getr (cv_R0 v) 3) by (rewrite (Hfr2 (3%bv : reg) eq_refl); exact A3).
    assert (P4 : getr R2 4 = getr (cv_R0 v) 4) by (rewrite (Hfr2 (4%bv : reg) eq_refl); exact A4).
    clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
    clear Fsv F104 F96 F88 F72 F56 F48 F40 F32 F24 F16 F8 Fd0.
    pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. unfold mapped in *.
     
    arm_symexP_open [(2, EVar 32%nat); (8, EVar 33%nat); (9, EVar 39%nat); (10, ELit 0); (22, EAdd (EVar 33%nat) (ELit 168));
                (25, ELit AddrPS.a_inflate_1); (20, ELit 16209);
                (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (23, EVar 40%nat); (24, EVar 41%nat);
                (27, EAdd (EVar 43%nat) (EVar 44%nat)); (26, EAdd (EVar 43%nat) (EVar 44%nat))]
      (ilSx [pc6p_disp] []) 20%nat (@nil bool) [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 18446744073709535436)]
      (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x13ec))) mem3 s6p_rom) R3 HR3 Hfr3 Hms3.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "HT3 LEFT" G end.
    symex_reg HR3 (31%bv : reg) as Q31. change 18446744073709535436 with ((-16180) mod 2 ^ 64) in Q31. rewrite zw_neg_mod in Q31.
    symex_reg HR3 (29%bv : reg) as Q29. symex_reg HR3 (10%bv : reg) as Q10. symex_reg HR3 (11%bv : reg) as Q11.
    symex_reg HR3 (1%bv : reg) as Q1.
    assert (Q25 : getr R3 8 = zw (cv_S v)) by (rewrite (Hfr3 (8%bv : reg) eq_refl); exact P25).
    assert (Q24 : getr R3 25 = zw A6P_JTAB) by (rewrite (Hfr3 (25%bv : reg) eq_refl); exact P24).
    set (Ma := wbytes mem3 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16191)) in *.
    set (Mb := wbytes Ma (zw (cv_S v + 40)) (Z_to_le_bytes 8 0)) in *.
    set (Mc := wbytes Mb (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 0)) in *.
    set (s2 := iset_mode (iset_check s icrc32_init) TYPE). set (c2 := icset_adler c icrc32_init).
    assert (HMa : LMEM v (mkW (iset_mode s TYPE) c r) Ma).
    { apply (LMEM_store_scalar v C s c r _ mem3 8 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h mem3 (cv_S v) _ s TYPE (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HMb : LMEM v (mkW (iset_check (iset_mode s TYPE) 0) c r) Mb).
    { apply (LMEM_store_scalar v C _ c r _ Ma 40 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_check_h Ma (cv_S v) _ _ 0 (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HMc : LMEM v (mkW s2 c2 r) Mc).
    { replace s2 with (iset_check (iset_mode s TYPE) 0) by (subst s2; unfold icrc32_init; destruct s; reflexivity).
      exact (LMEM_store_adler v C _ c r Mb 0 HMb Hput). }
    assert (HRC2 : RETC v (mkW s2 c2 r) Mc) by (subst Mc Mb Ma; retc_tower C HRC3).
    pose proof (icset_adler_facts c icrc32_init) as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
    assert (HX2 : LX v (mkW s2 c2 r)).
    { apply (LX_step0 v s c r s2 c2 r HX NH NB); subst s2 c2; try reflexivity;
        first [exact Xret | rewrite U9; exact Xmsg | live_mode_tac | bk_side]. }
    destruct (disp6p v s2 c2 r R3 Mc C HMc Q25 Q31 Q29 Q24 ltac:(subst s2; cbn [is_mode iset_mode]; cbv [HEAD MEM TYPE]; lia)) as (R4 & Hms4 & G8 & G26 & Hfr4).
    exists R4, Mc, (arm6p_pc (is_mode s2)). split.
    { eapply msteps_trans; [| exact Hms4]. eapply msteps_trans; [exact Hms2 |]. subst Mc Mb Ma. by_run Hms3. }
    cbn [arm_post]. split; [reflexivity|]. split; [| split].
    - split; [exact HMc|]. split; [exact HRC2|]. split; [exact HX2|].
      unfold LREG_arm, LFIX, LVARS, INF_FRAME; cbn [w_r]. repeat match goal with |- _ /\ _ => split end;
        first [ intros _; exact G8
              | rewrite G26; rewrite (Hfr3 (26%bv : reg) eq_refl); exact P27
              | rewrite Hfr4 by reflexivity;
                first [ assumption
                      | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end ]
              | match goal with |- ?G => idtac "HT REG LEFT" G end ].
    - unfold same_blocks; cbn [w_s]. subst s2. split; [| split]; first [reflexivity | destruct s; reflexivity].
    - cbn [w_r]. subst Mc Mb Ma.
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      exact HF3.
  Qed.

   
  Lemma hcrc_B1_ok : forall s c r1 R M,
    cv_hd v = 0 -> (Z.land (is_wrap s) 4 = 0 \/ ir_hold r1 = Z.land (is_check s) 65535) ->
    LMEM v (mkW s c r1) M -> HCJE v (is_flags s mod 2 ^ 32) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    exists R1,
      msteps DPSImg.psegsS (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x13a0))) M s6p_rom) (mkst R1 (Z_to_bv 64 AddrPS.f_crc32) M s6p_rom)
      /\ HCALL (irset_bits (irset_hold r1 0) 0) R1.
  Proof using C.
    intros s c r1 R M Hhd Hok HM HJ RI Hwr Hckr. open_hcje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (is6p_check_h _ _ _ _ Msc) as C32. pose proof (is6p_head_h _ _ _ _ Msc) as C48.
    rewrite Hhd in C48. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (cell_lo2_8 _ _ _ C32) as C32b.
    pose proof (Z.mod_pos_bound (is_check s) (2 ^ 16) ltac:(lia)) as Hckr16.
    destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [Hw4 | Hw4].
    -  
      arm_symexP_open (arm_pins ++ [(26, EAdd (EVar 43%nat) (EVar 44%nat))]) (ilSx [AddrPS.f_crc32] []) 30%nat [true; true] [RVal (EVar 45%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 8); (46%nat, 2 ^ 16)] v r1 [is_wrap s; is_check s mod 2 ^ 16] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x13a0))) M s6p_rom) R1 HR1 Hfr1 Hms1.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "HB1w LEFT" G end.
      exists R1. split; [by_run Hms1|]. hcall_close HR1 Hfr1.
    - destruct Hok as [Hok | Hok]; [contradiction|].
      assert (Hck' : ir_hold r1 = is_check s mod 2 ^ 16) by (rewrite Hok; change 65535 with (Z.ones 16); apply Z.land_ones; lia).
      arm_symexP_open (arm_pins ++ [(26, EAdd (EVar 43%nat) (EVar 44%nat))]) (ilSx [AddrPS.f_crc32] []) 30%nat [false; false; true] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 8); (46%nat, 2 ^ 16)] v r1 [is_wrap s; is_check s mod 2 ^ 16] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x13a0))) M s6p_rom) R1 HR1 Hfr1 Hms1.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "HB1 LEFT" G end.
      exists R1. split; [by_run Hms1|]. hcall_close HR1 Hfr1.
  Qed.

   
  Lemma hcrc_B_ok : forall s c r1 R M,
    is_mode s = HCRC -> cv_hd v = 0 -> (Z.land (is_wrap s) 4 = 0 \/ ir_hold r1 = Z.land (is_check s) 65535) ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HCJE v (is_flags s mod 2 ^ 32) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    exists R' M' pc',
      msteps DPSImg.psegsS (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x13a0))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r1) M
           (ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) (irset_bits (irset_hold r1 0) 0))) R' M' pc'.
  Proof using C CRCN ROMok.
    intros s c r1 R M Hmode Hhd Hok HM HRC HX HJ RI Hwr Hckr.
    destruct (hcrc_B1_ok s c r1 R M Hhd Hok HM HJ RI Hwr Hckr) as (R1 & Hms1 & HC1).
    assert (RI2 : RINV (cv_NI v) (cv_NO v) (irset_bits (irset_hold r1 0) 0)).
    { clear - RI. destruct RI as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11). destruct r1; cbn in *.
      unfold RINV; cbn; repeat split; lia. }
    set (r2 := irset_bits (irset_hold r1 0) 0) in *.
    assert (HM2 : LMEM v (mkW s c r2) M) by (apply (LMEM_regs v s c r1 c r2 M HM); reflexivity).
    assert (HRC2 : RETC v (mkW s c r2) M) by (eapply RETC_regs; [exact HRC | reflexivity]).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    open_lx HX.
    assert (HX2 : LX v (mkW s c r2))
      by (apply (LX_step0 v s c r1 s c r2 HX NH NB); try reflexivity; first [exact Xlive | exact Xret | exact Xmsg | bk_side]).
    destruct (hcrc_tail s c r2 R1 M Hmode HM2 HRC2 HX2 RI2 HC1) as (R' & M' & pc' & Hms2 & HP).
    exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    apply (arm_post_rebase v s c r1 c r2); [reflexivity | exact HP].
  Qed.

   
  Lemma hcrc_bad_ok : forall s c r1 R M,
    is_mode s = HCRC -> Z.land (is_wrap s) 4 <> 0 -> ir_hold r1 <> Z.land (is_check s) 65535 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HCJE v (is_flags s mod 2 ^ 32) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    exists R' M' pc',
      msteps DPSImg.psegsS (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x13a0))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r1) M (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1)) R' M' pc'.
  Proof using C.
    intros s c r1 R M Hmode Hw4 Hne HM HRC HX HJ RI Hwr Hckr. open_hcje HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_lx HX. open_rinv RI. unfold mapped in *.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (is6p_check_h _ _ _ _ Msc) as C32.
    pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (cell_lo2_8 _ _ _ C32) as C32b.
    pose proof (Z.mod_pos_bound (is_check s) (2 ^ 16) ltac:(lia)) as Hckr16.
    assert (Hne' : ir_hold r1 <> is_check s mod 2 ^ 16) by (rewrite <- (Z.land_ones (is_check s) 16) by lia; exact Hne).
    arm_symexP_open (arm_pins ++ [(26, EAdd (EVar 43%nat) (EVar 44%nat))]) (ilSx [pc6p_disp] []) 30%nat [false; true] [RVal (EVar 45%nat); RVal (EVar 46%nat)] (@nil (Z * expr))
      [(45%nat, 8); (46%nat, 2 ^ 16)] v r1 [is_wrap s; is_check s mod 2 ^ 16] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x13a0))) M s6p_rom) R' HR' Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "HBAD LEFT" G end.
    set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrPS.a_inflate_15)) in *.
    set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
    set (c' := icset_msg c MSG_header_crc_mismatch).
    assert (HM1 : LMEM v (mkW s c' r1) M1) by (exact (LMEM_store_msg v C s c r1 M MSG_header_crc_mismatch HM Hput)).
    assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r1) M2).
    { apply (LMEM_store_scalar v C s c' r1 _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    pose proof (icset_msg_facts c MSG_header_crc_mismatch) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    arm_disp C HM2 Hfr R2 Hms2 G8' Hfr2.
    exists R2, M2, (arm6p_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
    + split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
      * apply (LX_step0 v s c r1 (iset_mode s BAD) c' r1 HX NH NB); try reflexivity;
          first [exact Xret | (subst c'; rewrite E11; unfold MSG_header_crc_mismatch; lia) | live_mode_tac | bk_side].
      * unfold LREG_arm, LVARS; cbn [w_r]. split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G8'].
        regs_via2 Hfr2 Hfr; first [ assumption
                                  | lazymatch goal with |- getr ?R2 27 = _ =>
                                      match goal with H : getr R2 27 = getr _ 26 |- _ => rewrite H, (Hfr (26%bv : reg) eq_refl); assumption end end
                                  | match goal with |- ?G => idtac "HBAD REG LEFT" G end].
    + subst M2 M1.
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
  Qed.

   
  Lemma hcrc_skip_call : forall s c r R M,
    cv_hd v = 0 -> Z.land (is_flags s mod 2 ^ 32) 512 = 0 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPSImg.psegsS (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x1348))) M s6p_rom) (mkst R1 (Z_to_bv 64 AddrPS.f_crc32) M s6p_rom)
      /\ HCALL r R1.
  Proof using C.
    intros s c r R M Hhd Hf HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24. pose proof (is6p_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    arm_symex_open (ilSx [AddrPS.f_crc32] []) 16%nat [false; true] [RVal (EVar 45%nat); RVal (ELit 0)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x1348))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "HSK LEFT" G end.
    exists R1. split; [by_run Hms|]. hcall_close HR1 Hfr.
  Qed.
End HcrcBody.
End FXG.
