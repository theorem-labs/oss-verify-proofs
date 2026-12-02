(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflA_Check1 InflGzHcrc2 InflGzExt1 InflGzCom1 InflGzCom2 InflGzCrcB InflGzOs1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms := symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx; symex_closed decl; lazymatch ms with | mkst ?regs ?pcw ?mem ?rom => let pcz := lazymatch pcw with | zw ?z => z | Z_to_bv 64 ?z => z | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StepTac.vm_eval (bv_unsigned pcw) end in let nv := symex_len pvals in let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in let ss0 := constr:(entry_state pcz pins vbx nv sok) in let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in lazymatch res with | (?ss1, ?scs) => let scsr := eval vm_compute in (rev scs) in let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in let Hsc := fresh "Hsc" in let Hpins := fresh "Hpins" in let Hvb := fresh "Hvb" in let Hfb := fresh "Hfb" in let Hsok := fresh "Hsok" in let Hinv := fresh "Hinv" in assert (Hsc : scs_denot segs mem EE scsr); [ idtac | let Hsc0 := fresh "Hsc0" in assert (Hsc0 : scs_denot segs mem EE scs) by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc); clear Hsc; rename Hsc0 into Hsc; assert (Hpins : pins_ok EE regs pins); [ idtac | assert (Hvb : vb_goals EE vbx); [ idtac | let fbv := eval vm_compute in (c_fb C) in assert (Hfb : fb_goals EE fbv); [ idtac | assert (Hsok : rg_goals segs mem EE sok); [ idtac | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom ss1 scs ltac:(vm_compute; reflexivity) ltac:(reflexivity) ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ]) Hsc Hpins Hvb Hfb Hsok) as (R & HR & Hfr & Hinv & Hms); clear Hsc Hpins Hvb Hfb Hsok; let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr; cbn [s_regs s_pc s_log] in HR, Hms, Hinv; symex_cbn_in Hms; symex_pc_lit_in Hms ] ] ] ] ] end end. Local Ltac arm_openP P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms := let pins := eval vm_compute in (P ++ xpins) in let vb := eval vm_compute in (arm_vb ++ xvb) in let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in symex_open s6u_segs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms. Local Ltac arm_open C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms := arm_openP arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms. Local Ltac ob_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto. Local Ltac ob_pins := cbn [pins_ok]; repeat match goal with | |- context [reg_of_nat (Z.to_nat ?z)] => let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in change (reg_of_nat (Z.to_nat z)) with n end; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto. Local Ltac ob_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto. Local Ltac ob_fb := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto. Local Ltac ob_sok := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition olje_pins : list (Z * expr) :=
  [(2, EVar 32%nat); (8, EVar 33%nat); (13, EVar 34%nat); (18, EVar 34%nat); (11, EVar 35%nat); (1, ELit 16209);
   (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (26, EAdd (EVar 43%nat) (EVar 44%nat))].

Section OsTail.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_olje HJ :=
    let X := fresh in pose proof HJ as X; unfold OLJE in X;
    destruct X as (HF & G9 & G22 & G24 & G25); open_fix HF.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "OS REG" GG end ] end
          | lia
          | match goal with |- ?GG => idtac "OS CLOSE LEFT" GG end ].

   
  Definition OCALL (r : iregs) (R : bvmap 5 word) : Prop :=
    getr R 8 = zw (cv_S v) /\ getr R 18 = zw (cv_ZP v) /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r) /\ getr R 23 = zw (ir_have r)
    /\ getr R 26 = zw (cv_I0 v + ir_next r).

   
  Lemma os_hi : forall s c r R M, 16 <= ir_bits r ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x448))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x133c))) M s6u_rom)
               /\ OLJE v c r R1.
  Proof.
    intros s c r R M Hb HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    arm_symex ilOs 6%nat [false] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x448))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSHI LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold OLJE, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

   
  Lemma os_lo : forall s c r R M, ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x448))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x12e0))) M s6u_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    intros s c r R M Hb HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    arm_symex (ilSx [(addr! (AddrUS.f_inflate + 0x12e0))] []) 6%nat [true] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x448))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSLO LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

   
  Lemma os_need0 : forall s c r R M,
    ir_bits r < 16 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x12e0))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x133c))) M s6u_rom)
        /\ OLJE v c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 16 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x12e0))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end.
  Proof.
    intros s c r R M Hb HM HRC HF HV RI CI.
    pose proof RI as RI'. open_rinv RI'.
    destruct (os_pre v C s c r R M HM HF HV RI) as (R1 & Hms1 & HJS1).
    pose proof (need_loop v 16 (addr! (AddrUS.f_inflate + 0x12f4)) (addr! (AddrUS.f_inflate + 0x133c))
                  (OLJS v (ir_have r) (ir_next r) (ir_bits r)) (OLJE v) C ltac:(lia)
                  (fun s0 c0 r0 R0 M0 => os_step_H v C _ _ _ s0 c0 r0 R0 M0) (fun s0 c0 r0 R0 M0 => os_step_E v C _ _ _ s0 c0 r0 R0 M0)
                  (fun s0 c0 r0 R0 M0 => os_dry v C _ _ _ s0 c0 r0 R0 M0)
                  8%nat s c r R1 M HM HRC HJS1 RI CI Hb ltac:(cbn; clear - Hb Rbits; lia)) as NL.
    change (NEEDBITS_k 8 16) with (NEEDBITS 16) in NL.
    destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1]; [| | exact NL].
    - destruct NL as (r1 & R2 & E & Hms2 & HJE2 & RI1 & S5 & Hb1 & _). exists r1, R2.
      split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HJE2|]. split; [exact RI1|]. split; [exact S5 | clear - Hb1; lia].
    - destruct NL as (r1 & R2 & E & Hms2 & HL & RI1 & S5 & _). exists r1, R2.
      split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HL|]. split; [exact RI1 | exact S5].
  Qed.

   
  Lemma os_need : forall s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x448))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x133c))) M s6u_rom)
        /\ OLJE v c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 16 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x448))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end.
  Proof.
    intros s c r R M HM HRC HF HV RI CI.
    destruct (Z.leb_spec 16 (ir_bits r)) as [GE|LT].
    - destruct (os_hi s c r R M GE HM HF HV RI) as (R1 & Hms1 & HJE1).
      unfold NEEDBITS. rewrite NEEDBITS_k_done by (cbn; exact GE).
      exists r, R1. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HJE1|]. split; [exact RI|]. split; [apply same5_refl | exact GE].
    - destruct (os_lo s c r R M LT HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
      pose proof (os_need0 s c r R1 M LT HM HRC HF1 HV1 RI CI) as NL.
      destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1]; [| | exact NL].
      + destruct NL as (r1 & R2 & E & Hms2 & HJE2 & RI1 & S5 & Hb1). exists r1, R2.
        split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HJE2|]. split; [exact RI1|]. split; [exact S5 | exact Hb1].
      + destruct NL as (r1 & R2 & E & Hms2 & HL & RI1 & S5). exists r1, R2.
        split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HL|]. split; [exact RI1 | exact S5].
  Qed.

   
  Lemma os_tail_off : forall s c r R M,
    hcrc_on s = false -> cv_hd v = 0 -> 0 <= is_wrap s < 8 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> OLJE v c r R ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x133c))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x13c4))) M s6u_rom)
               /\ OLJE v c r R1.
  Proof.
    intros s c r R M Hon Hhd Hwr HM RI HJ. open_olje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    pose proof (cm_flags_b1 v s M (is6_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    unfold hcrc_on in Hon.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [F0 | F1].
    - assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 = 0) by (apply (proj2 (flagb1_bit (is_flags s) 1 ltac:(lia))); exact F0).
      remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
      arm_symexP olje_pins (ilSx [(addr! (AddrUS.f_inflate + 0x13c4))] []) 10%nat [true; true] [RVal (ELit 0); RVal (EVar 45%nat)] (@nil (Z * expr))
        [(45%nat, 256)] v r [fb] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x133c))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSTO0 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold OLJE, LFIX, INF_FRAME. reg_close HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0).
      { rewrite (proj2 (Z.eqb_neq _ _) F1) in Hon. cbn [negb andb] in Hon. apply Bool.negb_false_iff in Hon. apply Z.eqb_eq. exact Hon. }
      assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 <> 0).
      { intros E. apply F1. apply (proj1 (flagb1_bit (is_flags s) 1 ltac:(lia))). exact E. }
      remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
      arm_openP olje_pins (ilSx [(addr! (AddrUS.f_inflate + 0x13c4))] []) 12%nat [true; false; true] [RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat)]
        (@nil (Z * expr)) [(45%nat, 256); (46%nat, 8)] v r [fb; is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x133c))) M s6u_rom) R1 HR1 Hfr Hms. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSTO1 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold OLJE, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

   
  Lemma os_tc_call : forall s c r R M,
    hcrc_on s = true -> cv_hd v = 0 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> OLJE v c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x133c))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 AddrUS.f_crc32)
           (wbytes (wbytes M (zw (cv_sp v - 256 + 148)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 256 + 149)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8))) s6u_rom)
      /\ CCALL v (addr! (AddrUS.f_inflate + 0x13ac)) (is_check s) 2 R1 /\ OCALL r R1.
  Proof.
    intros s c r R M Hon Hhd Hwr Hck HM RI HJ. open_olje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6_check_h _ _ _ _ Msc) as C32.
    pose proof (cm_flags_b1 v s M (is6_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    unfold hcrc_on in Hon. apply andb_prop in Hon. destruct Hon as [F1 W1].
    apply Bool.negb_true_iff, Z.eqb_neq in F1. apply Bool.negb_true_iff, Z.eqb_neq in W1.
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 <> 0).
    { intros E. apply F1. apply (proj1 (flagb1_bit (is_flags s) 1 ltac:(lia))). exact E. }
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symexP olje_pins ilS 24%nat [true; false; false; true] [RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)]
      (@nil (Z * expr)) [(45%nat, 256); (46%nat, 8); (47%nat, 2 ^ 64)] v r [fb; is_wrap s; is_check s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x133c))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSTC LEFT" G end.
    exists R1. split; [by_run Hms1|].
    unfold CCALL, OCALL. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | f_equal; lia] end
            | match goal with |- ?GG => idtac "OSTC CLOSE LEFT" GG end ].
  Qed.

   
  Lemma os_tc_post : forall s c r R2 mem3 A,
    LMEM v (mkW s c r) mem3 -> RINV (cv_NI v) (cv_NO v) r -> 0 <= A < 2 ^ 32 ->
    getr R2 10 = zw A -> getr R2 2 = zw (cv_sp v - 256) -> OCALL r R2 ->
    exists R3,
      msteps s6u_segs (mkst R2 (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x13ac))) mem3 s6u_rom)
        (mkst R3 (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x13c4))) (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) s6u_rom)
      /\ OLJE v c r R3.
  Proof.
    intros s c r R2 mem3 A HM3 RI HA B10 B2 HO.
    destruct HO as (P27 & P8 & P3 & P4 & P9 & P22 & P24 & P25).
    open_ictx C. pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. open_rinv RI. unfold mapped in *.
    arm_symexP [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (10, EVar 45%nat);
                (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (26, EAdd (EVar 43%nat) (EVar 44%nat))]
      (ilSx [(addr! (AddrUS.f_inflate + 0x13c4))] []) 10%nat (@nil bool) [RVal (ELit 16209); RVal (EVar 35%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [A] NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x13ac))) mem3 s6u_rom) R3 HR3 Hfr3 Hms3.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSTP LEFT" G end.
    exists R3. split; [by_run Hms3|].
    unfold OLJE, LFIX, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR3 n as G; rewrite G; reflexivity end
            | match goal with |- ?GG => idtac "OSTP CLOSE LEFT" GG end ].
  Qed.

   
  Lemma os_init_lo : forall s c r R M,
    Z.land (is_flags s) 1024 <> 0 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> OLJE v c r R ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x13c4))) M s6u_rom)
                 (mkst R1 (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x1404))) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16184)) s6u_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R1 /\ getr R1 12 = zw (is_flags s mod 2 ^ 32).
  Proof.
    intros s c r R M Hf HM RI HJ. open_olje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_flags_h _ _ _ _ Msc) as C24.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    arm_symexP olje_pins (ilSx [(addr! (AddrUS.f_inflate + 0x1404)); (addr! (AddrUS.f_inflate + 0x13e0))] []) 10%nat [true] [RVal (EVar 45%nat)]
      (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x13c4))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSIL LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

   
  Lemma os_init_clear : forall s c r R M,
    Z.land (is_flags s) 1024 = 0 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> OLJE v c r R ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x13c4))) M s6u_rom)
                 (mkst R1 (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x13e0))) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16184)) s6u_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R1.
  Proof.
    intros s c r R M Hf HM RI HJ. open_olje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_flags_h _ _ _ _ Msc) as C24.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 = 0) by (rewrite land_mod32_m by lia; exact Hf).
    arm_symexP olje_pins (ilSx [(addr! (AddrUS.f_inflate + 0x1404)); (addr! (AddrUS.f_inflate + 0x13e0))] []) 10%nat [false] [RVal (EVar 45%nat)]
      (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x13c4))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "OSIC LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.
End OsTail.
End FXG.
