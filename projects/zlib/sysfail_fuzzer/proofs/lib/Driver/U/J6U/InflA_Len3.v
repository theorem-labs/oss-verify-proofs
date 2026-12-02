(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflA_Len3 to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/InflA_Len3.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateGarbBase InflateInvTab.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_Distext3. Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_Distext3.InflA_Distext2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflA_Distext3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflDec6 InflA_Match2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_Distext3. Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_Distext3.InflA_Distext2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflA_Dist3 InflA_Dist7. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_Lenext3. Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_Lenext3.InflA_Lenext1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_Lenext3. Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_Lenext3.InflA_Lenext2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflA_Lenext3.
 
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms := symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx; symex_closed decl; lazymatch ms with | mkst ?regs ?pcw ?mem ?rom => let pcz := lazymatch pcw with | zw ?z => z | Z_to_bv 64 ?z => z | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StepTac.vm_eval (bv_unsigned pcw) end in let nv := symex_len pvals in let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in let ss0 := constr:(entry_state pcz pins vbx nv sok) in let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in lazymatch res with | (?ss1, ?scs) => let scsr := eval vm_compute in (rev scs) in let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in let Hsc := fresh "Hsc" in let Hpins := fresh "Hpins" in let Hvb := fresh "Hvb" in let Hfb := fresh "Hfb" in let Hsok := fresh "Hsok" in let Hinv := fresh "Hinv" in assert (Hsc : scs_denot segs mem EE scsr); [ idtac | let Hsc0 := fresh "Hsc0" in assert (Hsc0 : scs_denot segs mem EE scs) by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc); clear Hsc; rename Hsc0 into Hsc; assert (Hpins : pins_ok EE regs pins); [ idtac | assert (Hvb : vb_goals EE vbx); [ idtac | let fbv := eval vm_compute in (c_fb C) in assert (Hfb : fb_goals EE fbv); [ idtac | assert (Hsok : rg_goals segs mem EE sok); [ idtac | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom ss1 scs ltac:(vm_compute; reflexivity) ltac:(reflexivity) ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ]) Hsc Hpins Hvb Hfb Hsok) as (R & HR & Hfr & Hinv & Hms); clear Hsc Hpins Hvb Hfb Hsok; let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr; cbn [s_regs s_pc s_log] in HR, Hms, Hinv; symex_cbn_in Hms; symex_pc_lit_in Hms ] ] ] ] ] end end. Local Ltac arm_openP P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms := let pins := eval vm_compute in (P ++ xpins) in let vb := eval vm_compute in (arm_vb ++ xvb) in let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in symex_open s6u_segs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms. Local Ltac arm_open C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms := arm_openP arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms. Local Ltac ob_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto. Local Ltac ob_pins := cbn [pins_ok]; repeat match goal with | |- context [reg_of_nat (Z.to_nat ?z)] => let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in change (reg_of_nat (Z.to_nat z)) with n end; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto. Local Ltac ob_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto. Local Ltac ob_fb := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto. Local Ltac ob_sok := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
 
 

 
Definition len_res (here BK : Z) (s : inflate_state) (c : icall) (r : iregs) : ares unit :=
  let r' := rdrop r (code_bits here) in
  let s1 := iset_length (iset_back s (swrap32 (BK + code_bits here))) (code_val here) in
  if code_op here =? 0 then ARun tt (mkW (iset_mode s1 LIT) c r')
  else if negb (Z.land (code_op here) 32 =? 0) then ARun tt (mkW (iset_mode (iset_back s1 (-1)) TYPE) c r')
  else if negb (Z.land (code_op here) 64 =? 0) then ARun tt (mkW (iset_mode s1 BAD) (icset_msg c MSG_invalid_literal_length_code) r')
  else arm_LENEXT ivar_16 (mkW (iset_mode (iset_extra s1 (Z.land (code_op here) 15)) LENEXT) c r').

 
Definition len_after1 (s0 : inflate_state) (last : Z) : AM unit :=
  (do here <- (if negb (code_op last =? 0) && (Z.land (code_op last) 240 =? 0) then
                 let last' := last in
                 do here <- DECODE2 (is_lencode s0) last' ;
                 DROPBITS (code_bits last') ;; add_back ivar_16 (code_bits last') ;; aret here
               else aret last) ;
   DROPBITS (code_bits here) ;; add_back ivar_16 (code_bits here) ;;
   us (fun s => iset_length s (code_val here)) ;;
   if code_op here =? 0 then set_mode LIT
   else if negb (Z.land (code_op here) 32 =? 0) then set_back ivar_16 (-1) ;; set_mode TYPE
   else if negb (Z.land (code_op here) 64 =? 0) then go_bad MSG_invalid_literal_length_code
   else us (fun s => iset_extra s (Z.land (code_op here) 15)) ;; set_mode LENEXT ;; arm_LENEXT ivar_16)%am.

 

Lemma len_tail_eq : forall s c r here,
  (DROPBITS (code_bits here) ;; add_back ivar_16 (code_bits here) ;;
   us (fun s => iset_length s (code_val here)) ;;
   if code_op here =? 0 then set_mode LIT
   else if negb (Z.land (code_op here) 32 =? 0) then set_back ivar_16 (-1) ;; set_mode TYPE
   else if negb (Z.land (code_op here) 64 =? 0) then go_bad MSG_invalid_literal_length_code
   else us (fun s => iset_extra s (Z.land (code_op here) 15)) ;; set_mode LENEXT ;; arm_LENEXT ivar_16)%am (mkW s c r)
  = len_res here (is_back s) s c r.
Proof.
  intros s c r here. mstep1 DROPBITS_eq. rewrite abind_run, add_back_eq. cbn [iv_aux ivar_16 bkv]. mstep1 us_eq.
  unfold len_res, rdrop.
  destruct (code_op here =? 0); [rewrite set_mode_eq; irnorm; reflexivity|].
  destruct (negb (Z.land (code_op here) 32 =? 0)); [rewrite abind_run, set_back_eq; cbn [iv_aux ivar_16 sbv]; rewrite set_mode_eq; irnorm; reflexivity|].
  destruct (negb (Z.land (code_op here) 64 =? 0)); [rewrite go_bad_eq; irnorm; reflexivity|].
  mstep1 us_eq. mstep1 set_mode_eq. irnorm. reflexivity.
Qed.

Lemma len_after1_term : forall s last c r,
  (negb (code_op last =? 0) && (Z.land (code_op last) 240 =? 0)) = false -> len_after1 s last (mkW s c r) = len_res last (is_back s) s c r.
Proof. intros s last c r E. unfold len_after1. rewrite E. mstep1 (@aret_eq Z). apply len_tail_eq. Qed.

Lemma len_after1_link : forall s last c r here r2,
  (negb (code_op last =? 0) && (Z.land (code_op last) 240 =? 0)) = true ->
  DECODE2 (is_lencode s) last (mkW s c r) = ARun here (mkW s c r2) ->
  len_after1 s last (mkW s c r) = len_res here (is_back s + code_bits last) s c (rdrop r2 (code_bits last)).
Proof.
  intros s last c r here r2 E HD2. unfold len_after1. rewrite E. rewrite abind_run. rewrite abind_run, HD2.
  mstep1 DROPBITS_eq. rewrite abind_run, add_back_eq. cbn [iv_aux ivar_16 bkv]. rewrite aret_eq.
  rewrite len_tail_eq. cbn [is_back iset_back]. unfold len_res, rdrop. irnorm.
  replace (iset_back (iset_back s (swrap32 (is_back s + code_bits last))) (swrap32 (swrap32 (is_back s + code_bits last) + code_bits here)))
    with (iset_back s (swrap32 (is_back s + code_bits last + code_bits here))) by (rewrite iset_back_back, swrap32_add_l; reflexivity).
  reflexivity.
Qed.

Lemma len_after1_leave2 : forall s last c r w2,
  (negb (code_op last =? 0) && (Z.land (code_op last) 240 =? 0)) = true ->
  DECODE2 (is_lencode s) last (mkW s c r) = ALeave w2 -> len_after1 s last (mkW s c r) = ALeave w2.
Proof. intros s last c r w2 E HD2. unfold len_after1. rewrite E. rewrite abind_run. rewrite abind_run, HD2. reflexivity. Qed.

 
 

 
 
 

Definition len_facts (v : icv) (s : inflate_state) (c : icall) : Prop :=
  is_sane s = 1
  /\ 0 <= is_whave s <= is_wsize s /\ 0 <= is_wnext s <= is_wsize s
  /\ arr_len (is_window s) = cv_WN v /\ (is_wsize s = 0 \/ is_wsize s = cv_WN v)
  /\ (forall i, 0 <= i < cv_WN v -> 0 <= arr_get (is_window s) i < 256)
  /\ CINV (cv_NI v) (cv_NO v) c
  /\ (exists ext, tab_ok LENS (cat (is_codes s) (is_lencode s)) (is_lenbits s) ext = true /\ ext <= cext (is_lencode s))
  /\ cofs_ok (is_lencode s)
  /\ (exists ext, tab_ok DISTS (cat (is_codes s) (is_distcode s)) (is_distbits s) ext = true /\ ext <= cext (is_distcode s))
  /\ cofs_ok (is_distcode s).

Lemma sr_lofs : forall s, SRNGq s -> cofs_ok (is_lencode s).
Proof. intros s H. do 17 (destruct H as [_ H]). destruct H as [H _]. unfold cofs_ok.
  destruct (is_lencode s); [lia| exact I| exact I]. Qed.    

Lemma len_facts_of_pinv : forall v s c r,
  is_mode s = LEN -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> len_facts v s c.
Proof.
  intros v s c r Hmode HP. open_pinv HP.
  pose proof (sr_sane s SR) as Hsane. pose proof (sinv_wcur s PS) as [Hwh Hwn].
  pose proof WI as WI'. unfold WINV in WI'. cbn [w_s] in WI'. destruct WI' as (Hwl & _ & _ & Hws).
  pose proof (sr_winb s SR) as Hwb. rewrite Hwl in Hwb.
  pose proof (len_tab s PS ltac:(rewrite Hmode; reflexivity)) as LT.
  pose proof (dist_tab s PS ltac:(rewrite Hmode; reflexivity)) as DT.
  pose proof (sr_lofs s SR) as Hlofs. pose proof (sr_dofs s SR) as Hdofs.
  unfold len_facts. repeat (split; [assumption|]). exact Hdofs.
Qed.

 
Lemma len_facts_back : forall v s c bk, len_facts v s c -> len_facts v (iset_back s bk) c.
Proof.
  intros v s c bk HD. destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CI & LT & Hlofs & DT & Hdofs).
  unfold len_facts. destruct s; cbn in *. repeat (split; [assumption || exact LT || exact DT|]). exact Hdofs.
Qed.

 
Lemma lenext_facts_len : forall v s c bk here,
  len_facts v s c -> 16 <= code_op here < 32 -> 3 <= code_val here -> code_val here + Z.shiftl 1 (code_op here - 16) - 1 <= 258 ->
  lenext_facts v (iset_mode (iset_extra (iset_length (iset_back s (swrap32 bk)) (code_val here)) (code_op here - 16)) LENEXT) c.
Proof.
  intros v s c bk here HD Hop Hv3 Hvle. destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CI & LT & Hlofs & DT & Hdofs).
  pose proof (swrap32_range bk). rewrite Z.shiftl_1_l in Hvle.
  assert (P : 1 <= 2 ^ (code_op here - 16)) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
  unfold lenext_facts, dist_facts. destruct s; cbn in *. rewrite Z.shiftl_1_l.
  repeat (split; [first [assumption | exact DT | lia] |]). exact Hdofs.
Qed.

 
 
 

Section LenFin.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_lfacts HD :=
    destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CI & (extL & TL & HextL) & Hlofs & (extD & TD & HextD) & Hdofs).

   
  Definition LFREG (s : inflate_state) (r : iregs) (here BK : Z) (R : bvmap 5 word) : Prop :=
    LFIXc v R /\ getr R 9 = zw (cv_P0 v + ir_put r)
    /\ getr R 25 = zw (ir_hold r) /\ getr R 11 = zw (ir_bits r) /\ getr R 12 = zw (ir_have r) /\ getr R 14 = zw (cv_I0 v + ir_next r)
    /\ getr R 7 = zw BK /\ getr R 28 = zw (cent here / 2 ^ 8) /\ getr R 20 = zw (cent here) /\ getr R 29 = zw (code_op here).

  Definition lfpins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (9, EAdd (EVar 37%nat) (EVar 38%nat));
     (25, EVar 40%nat); (11, EVar 41%nat); (12, EVar 36%nat); (14, EAdd (EVar 43%nat) (EVar 44%nat));
     (7, EVar 45%nat); (28, EVar 46%nat); (20, EVar 47%nat); (29, EVar 48%nat)].
  Definition lfvb : list (nat * Z) := [(45%nat, 16); (46%nat, 2 ^ 24); (47%nat, 2 ^ 32); (48%nat, 256)].

  Ltac open_lfreg HR :=
    destruct HR as (HF & G9 & G22 & G11 & G12 & G14 & G7 & G28 & G19 & G29); open_fixc HF;
    let XF := fresh in pose proof HF as XF; unfold LFIXc, INF_FRAME in XF; destruct XF as (P2 & P27 & P8 & _);
    pose proof G9 as P9; pose proof G22 as P22; pose proof G11 as P11; pose proof G12 as P12; pose proof G14 as P14.

  Lemma len_fin_base : forall s c r R M here BK maxb,
    is_mode s = LEN -> len_facts v s c -> RINV (cv_NI v) (cv_NO v) r ->
    term_ok LENS maxb here = true -> maxb <= 15 -> code_bits here <= ir_bits r -> 16 <= code_op here < 32 -> 0 <= BK <= 15 ->
    LMEM v (mkW (iset_back s BK) c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFREG s r here BK R ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1d94))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW (iset_back s BK) c r) M (len_res here BK s c r) R' M' pc'.
  Proof.
    intros s c r R M here BK maxb Hmode HD RI TE Hmaxb Hhb O16 HBK HM HRC HX HR. pose proof HD as HD0. open_lfacts HD. open_lfreg HR.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. pose proof RI as RI0. open_rinv RI. pose proof CI as CI'. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (term_ok_LENS _ _ TE) as (Bh & CL).
    pose proof (code_op_range here) as Hop. pose proof (code_val_range here) as Hval. pose proof (code_bits_range here) as Hcb.
    pose proof (cent_range here) as Hcent. pose proof (cent_shr8_range here) as Hc8.
    pose proof (is6_back_h _ _ _ _ Msc) as C7148. cbn [is_back iset_back] in C7148.
    pose proof (RINV_drop (cv_NI v) (cv_NO v) ltac:(clear - CI0; lia) ltac:(clear - CP0; lia) r (code_bits here) RI0 ltac:(clear - Hhb Bh; lia)) as [EW RI'].
    destruct CL as [(O0 & _) | [(_ & V3 & VE & O21) | (I64 & I16)]]; [exfalso; clear - O0 O16; lia | | exfalso; destruct (op_base_tests (code_op here) O16) as (_ & E64 & _); exact (I64 E64)].
    destruct (op_base_tests (code_op here) O16) as (_ & E64 & E32 & _ & E15 & NZ).
    unfold len_res, rdrop. rewrite EW.
    replace (code_op here =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). rewrite E64, E32, E15. cbn [Z.eqb negb].
    rewrite (swrap32_smallv (BK + code_bits here)) by (clear - HBK Bh Hcb Hmaxb; lia).
    set (r' := irset_bits (irset_hold r (Z.shiftr (ir_hold r) (code_bits here))) (ir_bits r - code_bits here)) in *.
    pose proof (land192_cent here ltac:(clear - Hhb Rbits; lia)) as L192.
    set (s1 := iset_back s (BK + code_bits here)). set (s2 := iset_length s1 (code_val here)).
    set (s3 := iset_extra s2 (code_op here - 16)). set (s4 := iset_mode s3 LENEXT).
    assert (HD4 : lenext_facts v s4 c).
    { subst s4 s3 s2 s1. rewrite <- (swrap32_smallv (BK + code_bits here)) by (clear - HBK Bh Hcb Hmaxb; lia).
      replace (iset_length (iset_back s (swrap32 (BK + code_bits here))) (code_val here)) with (iset_length (iset_back s (swrap32 (BK + code_bits here))) (code_val here)) by reflexivity.
      pose proof (lenext_facts_len v s c (BK + code_bits here) here HD0 O16 V3 VE) as X.
      replace (iset_extra (iset_length (iset_back s (swrap32 (BK + code_bits here))) (code_val here)) (code_op here - 16))
        with (iset_extra (iset_length (iset_back s (swrap32 (BK + code_bits here))) (code_val here)) (code_op here - 16)) in X by reflexivity.
      exact X. }
     
    assert (TAIL : forall R1 (Hfr1 : forall rg, reg_in rg [10; 13; 15; 11; 25; 19; 16]%bv = false -> getr R1 rg = getr R rg),
              getr R1 25 = zw (zalu ALU_SRL (ir_hold r) (cent here / 2 ^ 8)) ->
              getr R1 19 = zw (szwrap 32 (ir_bits r - (cent here / 2 ^ 8) mod 2 ^ 6)) ->
              let M4 := wbytes (wbytes (wbytes (wbytes M (zw (cv_S v + 7164)) (Z_to_le_bytes 4 (BK + code_bits here)))
                                (zw (cv_S v + 108)) (Z_to_le_bytes 4 (code_val here)))
                                (zw (cv_S v + 116)) (Z_to_le_bytes 4 (code_op here - 16)))
                                (zw (cv_S v + 8)) (Z_to_le_bytes 4 16201) in
              LMEM v (mkW s4 c r') M4 /\ RETC v (mkW s4 c r') M4 /\ LX v (mkW s4 c r') /\ LFIXc v R1
              /\ getr R1 9 = zw (cv_P0 v + ir_put r') /\ getr R1 25 = zw (ir_hold r') /\ getr R1 19 = zw (ir_bits r')
              /\ getr R1 12 = zw (ir_have r') /\ getr R1 14 = zw (cv_I0 v + ir_next r')
              /\ MFRAME v (ir_put r) (ir_put r') M M4 /\ RINV (cv_NI v) (cv_NO v) r').
    { intros R1 Hfr1 Q22 Q18. cbv zeta.
      rewrite srl_cent in Q22 by (first [exact Rhold64 | clear - Hhb Rbits; lia]).
      rewrite cent_bits6 in Q18 by (clear - Hhb Rbits; lia). rewrite szwrap32_small in Q18 by (clear - Hhb Bh Rbits; lia).
      set (M1 := wbytes M (zw (cv_S v + 7164)) (Z_to_le_bytes 4 (BK + code_bits here))).
      set (M2 := wbytes M1 (zw (cv_S v + 108)) (Z_to_le_bytes 4 (code_val here))).
      set (M3 := wbytes M2 (zw (cv_S v + 116)) (Z_to_le_bytes 4 (code_op here - 16))).
      set (M4 := wbytes M3 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16201)).
      assert (HM1 : LMEM v (mkW s1 c r) M1).
      { subst s1. rewrite <- (iset_back_back s BK).
        apply (LMEM_store_scalar v C (iset_back s BK) c r _ M 7164 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_back_h M (cv_S v) _ (iset_back s BK) _ Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM2 : LMEM v (mkW s2 c r) M2).
      { apply (LMEM_store_scalar v C s1 c r _ M1 108 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_length_h M1 (cv_S v) _ s1 _ (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM3 : LMEM v (mkW s3 c r) M3).
      { apply (LMEM_store_scalar v C s2 c r _ M2 116 _ HM2); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_extra_h M2 (cv_S v) _ s2 _ (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM4' : LMEM v (mkW s4 c r) M4).
      { apply (LMEM_store_scalar v C s3 c r _ M3 8 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M3 (cv_S v) _ s3 LENEXT (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      split; [apply (LMEM_regs v s4 c r c r' M4 HM4'); subst r'; reflexivity|].
      split; [subst M4 M3 M2 M1; apply (RETC_regs v (mkW s c r)); [retc_tower C HRC | subst r'; reflexivity]|].
      split; [apply (LX_step0 v s c r s4 c r' HX NH NB); subst s4 s3 s2 s1 r'; try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side]|].
      split; [lfixc_close Hfr1 Hfr1|].
      subst r'. cbn [ir_put ir_hold ir_bits ir_have ir_next irset_bits irset_hold].
      split; [rewrite (Hfr1 (9%bv : reg) eq_refl); exact G9|]. split; [rewrite Z.shiftr_div_pow2 by (clear - Bh; lia); exact Q22|]. split; [exact Q18|].
      split; [rewrite (Hfr1 (12%bv : reg) eq_refl); exact G12|]. split; [rewrite (Hfr1 (14%bv : reg) eq_refl); exact G14|].
      split; [| exact RI'].
      subst M4 M3 M2 M1.
      do 4 (apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
      apply MFRAME_refl. }
    destruct (Z.eq_dec (code_op here) 16) as [E16|N16].
    -  
      hide_disj17.
      arm_openP (@nil (Z * expr)) ilS 24%nat [false; false; false; false; true] [RVal (EAdd (EVar 33%nat) (ELit 7160)); RVal (EVar 35%nat)] lfpins lfvb v r
        [BK; cent here / 2 ^ 8; cent here; code_op here] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1d94))) M s6u_rom) R1 HR1 Hfr1 Hms1. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: rewrite ?cent_val, ?cent_bits6 by (clear - Hhb Rbits; lia).
      all: try arm_side.
      all: try (rewrite E16; reflexivity).
      all: match goal with |- ?G => idtac "LEFTLF1" G end.
      rewrite (mod16_base (code_op here) O16) in Hms1. rewrite ?cent_val in Hms1. rewrite ?cent_bits6 in Hms1 by (clear - Hhb Rbits; lia).
      symex_reg HR1 (25%bv : reg) as Q22. symex_reg HR1 (19%bv : reg) as Q18.
      destruct (TAIL R1 ltac:(fr_weak Hfr1) Q22 Q18) as (HM4 & HRC4 & HX4 & HF4 & T9 & T22 & T18 & T12 & T14 & HMF & RI4).
      rewrite (arm_LENEXT_zero s4 c r') by (subst s4 s3 s2 s1; cbn; clear - E16; lia).
      destruct (lenext_ztail v C s4 c r' R1 _ ltac:(reflexivity) HD4 RI4 HM4 HRC4 HX4 HF4 T9 T22 T18 T12 T14) as (R' & M' & pc' & Hms2 & HPOST).
      exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1|].
      eapply (arm_post_chain v (mkW (iset_back s BK) c r) (mkW s4 c r') M); [subst s4 s3 s2 s1; split; [reflexivity | split; reflexivity] | exact HMF | exact HPOST].
    -  
      assert (NE16 : code_op here mod 2 ^ 4 <> 0) by (rewrite (mod16_base (code_op here) O16); clear - N16 O16; lia).
      hide_disj17.
      arm_openP (@nil (Z * expr)) ilS 24%nat [false; false; false; false; false] [RVal (EAdd (EVar 33%nat) (ELit 7160)); RVal (EVar 35%nat)] lfpins lfvb v r
        [BK; cent here / 2 ^ 8; cent here; code_op here] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1d94))) M s6u_rom) R1 HR1 Hfr1 Hms1. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: rewrite ?cent_val, ?cent_bits6 by (clear - Hhb Rbits; lia).
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTLF2" G end.
      rewrite (mod16_base (code_op here) O16) in Hms1. rewrite ?cent_val in Hms1. rewrite ?cent_bits6 in Hms1 by (clear - Hhb Rbits; lia).
      symex_reg HR1 (25%bv : reg) as Q22. symex_reg HR1 (19%bv : reg) as Q18.
      symex_reg HR1 (11%bv : reg) as Q11. rewrite (mod16_base (code_op here) O16) in Q11.
      destruct (TAIL R1 ltac:(fr_weak Hfr1) Q22 Q18) as (HM4 & HRC4 & HX4 & HF4 & T9 & T22 & T18 & T12 & T14 & HMF & RI4).
      destruct (lenext_nz v C s4 c r' R1 _ ltac:(reflexivity) HD4 RI4 ltac:(subst s4 s3 s2 s1; cbn; clear - N16 O16; lia) HM4 HRC4 HX4 HF4 T9 T22 T18
                  ltac:(rewrite Q11; subst s4 s3 s2 s1; reflexivity) T12 T14) as (R' & M' & pc' & Hms2 & HPOST).
      exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1|].
      eapply (arm_post_chain v (mkW (iset_back s BK) c r) (mkW s4 c r') M); [subst s4 s3 s2 s1; split; [reflexivity | split; reflexivity] | exact HMF | exact HPOST].
  Qed.
End LenFin.
End FXG.
