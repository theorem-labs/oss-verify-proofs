(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflHdHcrc to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/InflA_Cl3.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IS6 IS6h InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflA_Check1 InflGzHcrc1 InflGzHcrc2 InflGzHcrc3 Callee6c.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflHdS InflHd0 InflHd1 InflHd2 InflHdHcrcM.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.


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
Local Ltac arm_symexP_open P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  symex_open s6u_segs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Local Ltac arm_symex_open C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexP_open arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section HcrcH.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac open_hcje HJ :=
    let X := fresh in pose proof HJ as X; unfold HCJE in X;
    destruct X as (HF & G11 & G9 & G22 & G15 & G12 & G14); open_fixa HF.

  Definition hcj_pins_h : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (11, EVar 47%nat);
     (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat);
     (15, EAdd (EVar 43%nat) (EVar 44%nat)); (12, EVar 36%nat); (14, EVar 41%nat)].

   
  Lemma bit9 : forall f, (f mod 2 ^ 32) mod 2 ^ 10 / 2 ^ 9 = Z.land (Z.shiftr f 9) 1.
  Proof.
    intros f. rewrite Z.shiftr_div_pow2 by lia. change 1 with (Z.ones 1). rewrite Z.land_ones by lia.
    rewrite Z.mod_mod_divide by (exists (2 ^ 22); reflexivity).
    change (2 ^ 10) with 1024. change (2 ^ 9) with 512. change (2 ^ 1) with 2.
    Z.div_mod_to_equations. lia.
  Qed.

   
  Definition hcrc_mem (s : inflate_state) (M : word -> option byte) : word -> option byte :=
    wbytes (wbytes M (zw (cv_hd v + 68)) (Z_to_le_bytes 4 ((is_flags s mod 2 ^ 32) mod 2 ^ 10 / 2 ^ 9)))
           (zw (cv_hd v + 72)) (Z_to_le_bytes 4 1).

  Ltac hcall_close HR1 Hfr1 :=
    let A1 := fresh "A1" in let A11 := fresh "A11" in let A22 := fresh "A22" in let A18 := fresh "A18" in
    let A24 := fresh "A24" in let A25 := fresh "A25" in
    symex_reg HR1 (1%bv : reg) as A1; symex_reg HR1 (11%bv : reg) as A11; symex_reg HR1 (25%bv : reg) as A22;
    symex_reg HR1 (19%bv : reg) as A18; symex_reg HR1 (23%bv : reg) as A24; symex_reg HR1 (26%bv : reg) as A25;
    unfold HCALL; repeat match goal with |- _ /\ _ => split end;
      first [ exact A1 | exact A22 | exact A18 | exact A24 | exact A25
            | rewrite A11; reflexivity | rewrite A1; reflexivity | rewrite A22; reflexivity | rewrite A18; reflexivity
            | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
            | match goal with |- ?G => idtac "HCALL LEFT" G end ].

   
  Lemma hcrc_B1_h : forall s c r1 R M hb g,
    cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g ->
    (Z.land (is_wrap s) 4 = 0 \/ ir_hold r1 = Z.land (is_check s) 65535) ->
    LMEM v (mkW s c r1) M -> HCJE v (is_flags s mod 2 ^ 32) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1a14))) M s6u_rom)
                      (mkst R1 (Z_to_bv 64 AddrUS.f_crc32) (hcrc_mem s M) s6u_rom)
      /\ HCALL v (irset_bits (irset_hold r1 0) 0) R1.
  Proof.
    intros s c r1 R M hb g Hhd HH Hok HM HJ RI Hwr Hckr. open_hcje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (is6_check_h _ _ _ _ Msc) as C32. pose proof (is6_head_h _ _ _ _ Msc) as C48.
    pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (cell_lo2_8 _ _ _ C32) as C32b.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    pose proof (Z.mod_pos_bound (is_check s) (2 ^ 16) ltac:(lia)) as Hckr16.
    destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [Hw4 | Hw4].
    - arm_symexP_open hcj_pins_h ilS 30%nat [true; false; false] [RVal (EVar 45%nat); RVal (EVar 48%nat)] (@nil (Z * expr))
        [(45%nat, 8); (46%nat, 2 ^ 16); (47%nat, 2 ^ 32); (48%nat, 2 ^ 63)] v r1
        [is_wrap s; is_check s mod 2 ^ 16; is_flags s mod 2 ^ 32; cv_hd v] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1a14))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "HB1wh LEFT" G end.
      exists R1. split; [unfold hcrc_mem; by_run Hms1|]. hcall_close HR1 Hfr1.
    - destruct Hok as [Hok | Hok]; [contradiction|].
      assert (Hck' : ir_hold r1 = is_check s mod 2 ^ 16) by (rewrite Hok; change 65535 with (Z.ones 16); apply Z.land_ones; lia).
      arm_symexP_open hcj_pins_h ilS 30%nat [false; false; false; false] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 48%nat)]
        (@nil (Z * expr)) [(45%nat, 8); (46%nat, 2 ^ 16); (47%nat, 2 ^ 32); (48%nat, 2 ^ 63)] v r1
        [is_wrap s; is_check s mod 2 ^ 16; is_flags s mod 2 ^ 32; cv_hd v] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1a14))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "HB1kh LEFT" G end.
      exists R1. split; [unfold hcrc_mem; by_run Hms1|]. hcall_close HR1 Hfr1.
  Qed.

  Definition hca_pins_h : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209);
     (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (19, EVar 41%nat);
     (26, EAdd (EVar 43%nat) (EVar 44%nat))].

   
  Lemma hcrc_skip_call_h : forall s c r R M hb g,
    cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> Z.land (is_flags s mod 2 ^ 32) 512 = 0 ->
    LMEM v (mkW s c r) M -> LFIXa v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x19a0))) M s6u_rom)
                      (mkst R1 (Z_to_bv 64 AddrUS.f_crc32) (hcrc_mem s M) s6u_rom)
      /\ HCALL v r R1.
  Proof.
    intros s c r R M hb g Hhd HH Hf HM HF HV RI.
    open_ictx C. open_lmem HM. open_fixa HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    pose proof (is6_flags_h _ _ _ _ Msc) as C24. pose proof (is6_head_h _ _ _ _ Msc) as C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    arm_symexP_open hca_pins_h ilS 24%nat [true; false; false] [RVal (EVar 45%nat); RVal (EVar 46%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 63)] v r [is_flags s mod 2 ^ 32; cv_hd v] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x19a0))) M s6u_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "HSKh LEFT" G end.    exists R1. split; [unfold hcrc_mem; by_run Hms|].
    symex_reg HR1 (1%bv : reg) as A1. symex_reg HR1 (11%bv : reg) as A11.
    unfold HCALL. repeat match goal with |- _ /\ _ => split end;
      first [ exact A1 | rewrite A11; reflexivity | rewrite A1; reflexivity
            | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | match goal with |- ?G => idtac "HSKh HCALL LEFT" G end ].
  Qed.
   
  Lemma hcrc_mem_facts : forall s c r M hb g, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW s c r) (hcrc_mem s M) /\ RETC v (mkW s c r) (hcrc_mem s M)
    /\ hrep6 (hcrc_mem s M) (cv_hd v) hb (hcrc_g s g)
    /\ (forall x : word, ~ hfp6 (cv_hd v) hb g (bv_unsigned x) -> hcrc_mem s M x = M x)
    /\ (forall x, M x <> None -> hcrc_mem s M x <> None).
  Proof.
    intros s c r M hb g HC HR HM HRC Hput.
    pose proof HR as HR'. destruct HR' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    assert (Hag : agree_out [(cv_hd v + 68, 8)] M (hcrc_mem s M)).
    { unfold hcrc_mem. apply agree_out_wbytes; [apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |] | lia
        | rewrite length_Z_to_le_bytes; cbn; lia |];
        intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (Hg : forall a, M a <> None -> hcrc_mem s M a <> None) by (intros a Ha; unfold hcrc_mem; apply wbytes_grows, wbytes_grows, Ha).
    assert (Hfar : far6 v [(cv_hd v + 68, 8)]).
    { apply (far6_hfp v hb g M _ HC HR).
      - intros x Hx. cbn in Hx. left. lia.
      - intros x Hx. cbn in Hx. unfold offimg in *. lia. }
    split; [exact (LMEM_agree_far v C _ s c r M _ HM Hput Hfar Hag Hg)|].
    split; [exact (RETC_agree_far v C _ _ M _ HRC Hfar Hag)|].
    split.
    { unfold hcrc_mem. rewrite bit9. apply hrep6_st_hcrc_done; [exact HR | | lia | exact (hctx6_bufsep v hb g HC)].
      change 1 with (Z.ones 1). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr (is_flags s) 9) (2 ^ 1)). lia. }
    split; [| exact Hg].
    intros x Hx. apply Hag. intros Hin. apply Hx. cbn in Hin. left. lia.
  Qed.
End HcrcH.

Section ArmHCRCh.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6_clear M -> ROM M.
  Hypothesis CRCN : crc32_null_run6j ROM.

  Lemma hctx6_hcrc : forall v hb g s, hctx6 v hb g -> hctx6 v hb (hcrc_g s g).
  Proof. intros v hb g s H. apply (hctx6_same v hb g); try reflexivity; exact H. Qed.
  Lemma is_head_ic : forall s v m, is_head s = 0 -> is_head (iset_mode (iset_check s v) m) = 0.
  Proof. intros [] v m H; exact H. Qed.
  Lemma is_head_m : forall s m, is_head s = 0 -> is_head (iset_mode s m) = 0.
  Proof. intros [] m H; exact H. Qed.

   
  Lemma hcrc_core_h : forall v s c r R M hb g, ictx v ->
    is_mode s = HCRC -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIXa v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x19a0))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_HCRC (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hckr HM HRC HX HF HV RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by lia.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [Hf0 | Hf1].
    -  
      rewrite (harm_HCRC_skip_h s c r g (cv_hd v) Hhd Hf0).
      destruct (hcrc_skip_call_h v C s c r R M hb g Hhd HR ltac:(rewrite land512_mod32; exact Hf0) HM HF HV RI) as (R1 & Hms1 & HC1).
      destruct (hcrc_mem_facts v C s c r M hb g HC HR HM HRC Hput) as (HM1 & HRC1 & HR1 & E1 & G1).
      destruct (hcrc_tail v C ROM ROMok CRCN s c r R1 _ Hmode HM1 HRC1 HX RI HC1) as (R' & M' & pc' & Hms2 & HP2).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      exact (harm_post_of v hb g (hcrc_g s g) (mkW s c r)
               (ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r)) M _ R' M' pc'
               (hctx6_hcrc v hb g s HC)
               (is_head_ic s _ _ Hh0) ltac:(cbn; lia) ltac:(cbn; lia) E1 G1 HR1 HP2 (NOCLR_refl g)).    
    - pose proof (hcrc_need v C s c r R M ltac:(rewrite land512_mod32; exact Hf1) HM HRC HF HV RI CI) as HN.
      destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
      + destruct HN as (r1 & R1 & -> & Hms1 & HJ1 & RI1 & S5 & Hb16).
        destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
        assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
        assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
        assert (HX1 : LX v (mkW s c r1)).
        { apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]. }
        assert (Hput1 : 0 <= ir_put r1 <= cv_NO v) by (rewrite Q1; exact Hput).
        destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W0 | W1];
          [| destruct (Z.eq_dec (ir_hold r1) (Z.land (is_check s) 65535)) as [K0 | K1]].
        1, 2: assert (Hok : Z.land (is_wrap s) 4 = 0 \/ ir_hold r1 = Z.land (is_check s) 65535) by (first [left; exact W0 | right; exact K0]).
        1, 2: rewrite (harm_HCRC_ok_h s c r g (cv_hd v) Hhd r1 Hf1 EN Hok);
              destruct (hcrc_B1_h v C s c r1 R1 M hb g Hhd HR Hok HM1 HJ1 RI1 Hwr Hckr) as (R2 & Hms2 & HC2);
              set (r2 := irset_bits (irset_hold r1 0) 0) in *;
              assert (RI2 : RINV (cv_NI v) (cv_NO v) r2) by
                (clear - RI1; destruct RI1 as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11); destruct r1; cbn in *;
                 unfold RINV; cbn; repeat split; lia);
              assert (HM2 : LMEM v (mkW s c r2) M) by (apply (LMEM_regs v s c r1 c r2 M HM1); reflexivity);
              assert (HRC2 : RETC v (mkW s c r2) M) by (eapply RETC_regs; [exact HRC1 | reflexivity]);
              assert (HX2 : LX v (mkW s c r2)) by
                (apply (LX_step0 v s c r1 s c r2 HX1 NH NB); try reflexivity;
                 first [exact Xlive | (unfold r2; cbn [ir_ret irset_bits irset_hold]; rewrite Q5; exact Xret) | exact Xmsg | bk_side]);
              destruct (hcrc_mem_facts v C s c r2 M hb g HC HR HM2 HRC2 ltac:(subst r2; destruct r1; cbn in *; lia))
                as (HM3 & HRC3 & HR3 & E3 & G3);
              destruct (hcrc_tail v C ROM ROMok CRCN s c r2 R2 _ Hmode HM3 HRC3 HX2 RI2 HC2) as (R' & M' & pc' & Hms3 & HP3);
              exists R', M', pc'; split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|];
              apply (harm_post_of v hb g (hcrc_g s g) (mkW s c r)
                       (ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r2)) M _ R' M' pc'
                       (hctx6_hcrc v hb g s HC)
                       (is_head_ic s _ _ Hh0) ltac:(cbn; lia) ltac:(subst r2; destruct r1; cbn in *; lia) E3 G3 HR3);
              [apply (arm_post_rebase v s c r c r2); [subst r2; destruct r1; cbn in *; congruence | exact HP3]
              | exact (NOCLR_refl g)].    
        * rewrite (harm_HCRC_bad_h s c r g (cv_hd v) r1 Hf1 EN W1 K1).
          destruct (hcrc_bad_ok v C s c r1 R1 M Hmode W1 K1 HM1 HRC1 HX1 HJ1 RI1 Hwr Hckr) as (R' & M' & pc' & Hms2 & HPOST).
          exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
          apply (harm_post_of0 v hb g (mkW s c r) (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1))
                   M R' M' pc' HC (is_head_m s _ Hh0) ltac:(cbn; lia) ltac:(cbn; lia) HR).
          apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
      + destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
        destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
        rewrite (harm_HCRC_leave_h s c r g (cv_hd v) _ Hf1 EN).
        exists R1, M, pc6_leave. split; [exact Hms1|].
        apply (harm_post_of0 v hb g (mkW s c r) (ALeave (mkW s c r1)) M R1 M pc6_leave HC Hh0 ltac:(cbn; lia)
                 ltac:(cbn; rewrite Q1; lia) HR).
        cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
        split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
        split; [| split; [apply same_blocks_refl | exact HL1]].
        apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.

  Lemma dispatch_h_HCRC : forall v s c r g, is_mode s = HCRC ->
    dispatch_h ivar_16 (cv_flush v) (whd (mkW s c r) (cv_hd v), g) = harm_HCRC (mkW (iset_head s (cv_hd v)) c r, g).
  Proof.
    intros v s c r g Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
    replace (is_mode (iset_head s (cv_hd v))) with HCRC by (destruct s; cbn in *; symmetry; exact Hm).
    reflexivity.
  Qed.

  Theorem harm_HCRC_sim : harm_stmt HCRC.
  Proof.
    intros v w R M hb g C Hhd HC Hmode HE HP HR. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_h_HCRC by exact Hmode.
    change (arm6_pc HCRC) with (addr! (AddrUS.f_inflate + 0x19a0)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (hcrc_core_h v s c r R M hb g C Hmode Hhd HC HR (hc_sr_head s SR) (hc_sr_check s SR) HM HRC HX
             (LFIX_LFIXa v R HF) HV RI CI).
  Qed.
End ArmHCRCh.
End FXG.
