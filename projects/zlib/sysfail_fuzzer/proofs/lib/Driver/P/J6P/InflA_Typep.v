(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflA_Typep to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/InflA_Type.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
Unset Lia Cache. Unset Nia Cache. Local Ltac fld_eq := first [ lazymatch goal with |- @eq _ _ (?F ?X) => let x := fresh "x" in generalize X; intro x; destruct x; reflexivity end | reflexivity ]. Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms := symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx; symex_closed decl; lazymatch ms with | mkst ?regs ?pcw ?mem ?rom => let pcz := lazymatch pcw with | zw ?z => z | Z_to_bv 64 ?z => z | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StepTac.vm_eval (bv_unsigned pcw) end in let nv := symex_len pvals in let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in let ss0 := constr:(entry_state pcz pins vbx nv sok) in let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in lazymatch res with | (?ss1, ?scs) => let scsr := eval vm_compute in (rev scs) in let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in let Hsc := fresh "Hsc" in let Hpins := fresh "Hpins" in let Hvb := fresh "Hvb" in let Hfb := fresh "Hfb" in let Hsok := fresh "Hsok" in let Hinv := fresh "Hinv" in assert (Hsc : scs_denot segs mem EE scsr); [ idtac | let Hsc0 := fresh "Hsc0" in assert (Hsc0 : scs_denot segs mem EE scs) by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc); clear Hsc; rename Hsc0 into Hsc; assert (Hpins : pins_ok EE regs pins); [ idtac | assert (Hvb : vb_goals EE vbx); [ idtac | let fbv := eval vm_compute in (c_fb C) in assert (Hfb : fb_goals EE fbv); [ idtac | assert (Hsok : rg_goals segs mem EE sok); [ idtac | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom ss1 scs ltac:(vm_compute; reflexivity) ltac:(reflexivity) ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ]) Hsc Hpins Hvb Hfb Hsok) as (R & HR & Hfr & Hinv & Hms); clear Hsc Hpins Hvb Hfb Hsok; let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr; cbn [s_regs s_pc s_log] in HR, Hms, Hinv; symex_cbn_in Hms; symex_pc_lit_in Hms ] ] ] ] ] end end. Local Ltac arm_openP P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms := let pins := eval vm_compute in (P ++ xpins) in let vb := eval vm_compute in (arm_vb ++ xvb) in let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in symex_open DPSImg.psegsS C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms. Local Ltac arm_open C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms := arm_openP arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms. Local Ltac ob_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto. Local Ltac ob_pins := cbn [pins_ok]; repeat match goal with | |- context [reg_of_nat (Z.to_nat ?z)] => let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in change (reg_of_nat (Z.to_nat z)) with n end; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto. Local Ltac ob_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto. Local Ltac ob_fb := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto. Local Ltac ob_sok := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto. Local Ltac j11_open C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms := arm_openP j11_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
 
Definition lia_hid_inflatypep (P : Prop) : Prop := P.
Ltac hide_disj_inflatypep := repeat match goal with
  | H : ?A \/ ?B |- _ => change (lia_hid_inflatypep (A \/ B)) in H
  | H : ?A -> ?B |- _ => lazymatch type of A with Prop => lazymatch type of B with Prop => change (lia_hid_inflatypep (A -> B)) in H end end
  end.
Ltac unhide_disj_inflatypep := unfold lia_hid_inflatypep in *.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
 
 

 
Definition r_drop3 (r : iregs) : iregs := irset_bits (irset_hold r (ir_hold r / 2 ^ 3)) (ir_bits r - 3).

 
Definition typedo_B (flush : Z) (w : iw) : ares unit :=
  let s := w_s w in let c := w_c w in let r := w_r w in
  let v := ir_hold r mod 2 ^ 1 in
  let t := (ir_hold r / 2 ^ 1) mod 2 ^ 2 in
  let s1 := iset_last s v in
  if t =? 0 then ARun tt (mkW (iset_mode s1 STORED) c (r_drop3 r))
  else if t =? 1 then
    (if flush =? Z_TREES then ALeave (mkW (iset_mode (fixedtables s1) LEN_) c (r_drop3 r))
     else ARun tt (mkW (iset_mode (fixedtables s1) LEN_) c (r_drop3 r)))
  else if t =? 2 then ARun tt (mkW (iset_mode s1 TABLE) c (r_drop3 r))
  else ARun tt (mkW (iset_mode s1 BAD) (icset_msg c MSG_invalid_block_type) (r_drop3 r)).

 
Lemma arm_TYPEDO_run : forall flush s c r s1 c1 r1,
  is_last s = 0 ->
  NEEDBITS 3 (mkW s c r) = ARun tt (mkW s1 c1 r1) ->
  3 <= ir_bits r1 < 64 -> 0 <= ir_hold r1 < 2 ^ ir_bits r1 ->
  arm_TYPEDO ivar_16 flush (mkW s c r) = typedo_B flush (mkW s1 c1 r1).
Proof.
  intros flush s c r s1 c1 r1 Hlast HN Hb Hh.
  assert (E1 : wrap32 (ir_bits r1 - 1) = ir_bits r1 - 1) by (apply wrap32_id; lia).
  assert (E2 : wrap32 (ir_bits r1 - 1 - 2) = ir_bits r1 - 3) by (rewrite wrap32_id by lia; lia).
  assert (E3 : Z.shiftr (ir_hold r1 / 2 ^ 1) 2 = ir_hold r1 / 2 ^ 3).
  { rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_div by lia. reflexivity. }
  assert (E4 : Z.shiftr (ir_hold r1) 1 = ir_hold r1 / 2 ^ 1) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (B1 : BITSv (ir_hold r1) 1 = ir_hold r1 mod 2 ^ 1) by (rewrite BITSv_land, Z.land_ones by lia; reflexivity).
  assert (B2 : BITSv (ir_hold r1 / 2 ^ 1) 2 = (ir_hold r1 / 2 ^ 1) mod 2 ^ 2) by (rewrite BITSv_land, Z.land_ones by (first [apply Z.div_pos; lia | lia]); reflexivity).
  unfold arm_TYPEDO. mstep1 (@gs_eq inflate_state). rewrite Hlast. cbn [Z.eqb negb].
  rewrite abind_run, HN.
  mstep1 BITS_eq. mstep1 us_eq. mstep1 DROPBITS_eq. irnorm. rewrite E1, E4. mstep1 BITS_eq. irnorm. rewrite B1, B2.
  unfold typedo_B, r_drop3. irnorm.
  destruct ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2 =? 0) eqn:T0.
  { rewrite abind_run. rewrite abind_run. rewrite set_mode_eq. cbv beta iota. rewrite aret_eq. rewrite DROPBITS_eq. irnorm. rewrite E3, E2. reflexivity. }
  destruct ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2 =? 1) eqn:T1.
  { rewrite abind_run. rewrite abind_run. rewrite us_eq. cbv beta iota. rewrite abind_run. rewrite set_mode_eq. cbv beta iota. cbn [iv_flush_exits ivar_16 andb].
    destruct (flush =? Z_TREES).
    - rewrite abind_run, DROPBITS_eq. cbv beta iota. rewrite aleave_eq. irnorm. rewrite E3, E2. reflexivity.
    - rewrite aret_eq. rewrite DROPBITS_eq. irnorm. rewrite E3, E2. reflexivity. }
  destruct ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2 =? 2) eqn:T2.
  { rewrite abind_run. rewrite abind_run. rewrite set_mode_eq. cbv beta iota. rewrite aret_eq. rewrite DROPBITS_eq. irnorm. rewrite E3, E2. reflexivity. }
  rewrite abind_run. rewrite abind_run. rewrite go_bad_eq. cbv beta iota. rewrite aret_eq. rewrite DROPBITS_eq. irnorm. rewrite E3, E2. reflexivity.
Qed.

Lemma arm_TYPEDO_leave : forall flush s c r w1,
  is_last s = 0 -> NEEDBITS 3 (mkW s c r) = ALeave w1 ->
  arm_TYPEDO ivar_16 flush (mkW s c r) = ALeave w1.
Proof.
  intros flush s c r w1 Hlast HN.
  unfold arm_TYPEDO. mstep1 (@gs_eq inflate_state). rewrite Hlast. cbn [Z.eqb negb].
  rewrite abind_run, HN. reflexivity.
Qed.

Lemma arm_TYPEDO_last : forall flush s c r,
  is_last s <> 0 ->
  arm_TYPEDO ivar_16 flush (mkW s c r)
  = ARun tt (mkW (iset_mode s CHECK) c
                 (irset_bits (irset_hold r (Z.shiftr (ir_hold r) (Z.land (ir_bits r) 7))) (wrap32 (ir_bits r - Z.land (ir_bits r) 7)))).
Proof.
  intros flush s c r Hlast.
  unfold arm_TYPEDO. mstep1 (@gs_eq inflate_state). rewrite (proj2 (Z.eqb_neq _ _) Hlast). cbn [negb].
  mstep1 BYTEBITS_eq. rewrite set_mode_eq. reflexivity.
Qed.

 
Lemma NEEDBITS3_eq : forall s c r,
  0 <= ir_bits r < 64 ->
  NEEDBITS 3 (mkW s c r)
  = if ir_bits r <? 3 then
      (if ir_have r =? 0 then ALeave (mkW s c r) else ARun tt (mkW s c (pullr c r)))
    else ARun tt (mkW s c r).
Proof.
  intros s c r Hb. unfold NEEDBITS. rewrite NEEDBITS_k_S.
  destruct (ir_bits r <? 3) eqn:E; [|reflexivity]. destruct (ir_have r =? 0); [reflexivity|].
  apply NEEDBITS_k_done. unfold pullr. cbn [ir_bits]. apply Z.ltb_lt in E. rewrite wrap32_id by lia. lia.
Qed.

 
 
 

 
Definition ilT : cfg := ilSx [(addr! (AddrPS.f_inflate + 0x518))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Definition ilDT : cfg := CFG [] [] arm_rets (pc6p_disp :: arm_stops) [].
Section ArmTYPE.

   
  Ltac regs_via2T Hfr Hfr1 :=
    repeat match goal with |- _ /\ _ => split end;
    first [ assumption
          | lazymatch goal with |- getr _ ?n = _ =>
              rewrite (Hfr n eq_refl); first [assumption | rewrite (Hfr1 n eq_refl); assumption] end
          | match goal with |- ?G => idtac "REGS2 LEFT" G end ].
  Definition JREG (v : icv) (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIX v R /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 1 = zw (ir_left r)
    /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r)
    /\ getr R 26 = zw (cv_I0 v + ir_next r).

   
  Lemma typedo_A : forall v s c r R M,
    ictx v -> ENTRY v (mkW s c r) R M -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> is_last s = 0 ->
    exists R1,
      match NEEDBITS 3 (mkW s c r) with
      | ARun _ w1 =>
          msteps DPSImg.psegsS (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x4e0))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x518))) M s6p_rom)
          /\ JREG v w1 R1 /\ 3 <= ir_bits (w_r w1) /\ RINV (cv_NI v) (cv_NO v) (w_r w1)
          /\ w_s w1 = s /\ w_c w1 = c /\ ir_put (w_r w1) = ir_put r /\ ir_left (w_r w1) = ir_left r
          /\ ir_out (w_r w1) = ir_out r /\ ir_in (w_r w1) = ir_in r /\ ir_ret (w_r w1) = ir_ret r
      | ALeave w1 =>
          msteps DPSImg.psegsS (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x4e0))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
          /\ w1 = mkW s c r /\ LREG_leave v (mkW s c r) R1
      | ARet _ _ => False
      end.
  Proof.
    intros v s c r R M C HE HP Hlast. destruct HE as (HM & HRC & HX & (HF & HV & G8)).
    arm_begin C HM HRC HX HF HV HP.
    pose proof (is6p_last_h _ _ _ _ Msc) as C12. rewrite Hlast in C12.
    rewrite NEEDBITS3_eq by exact Rbits.
    destruct (Z.ltb_spec (ir_bits r) 3) as [Hb3|Hb3].
    - destruct (Z.eq_dec (ir_have r) 0) as [Hh0|Hh0].
      +  
        rewrite (proj2 (Z.eqb_eq _ _) Hh0).
        hide_disj_inflatypep. arm_open ilT 8%nat [false; false; false] [RVal (ELit 0); RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 64)] v r [ir_ret r mod 2 ^ 64] NoVals F0
          (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x4e0))) M s6p_rom) R1 HR1 Hfr Hms. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: first [ solve [arm_side] | unhide_disj_inflatypep; try arm_side ].
        all: unhide_disj_inflatypep.
        exists R1. split; [by_run Hms|]. split; [reflexivity|].
        symex_reg HR1 (9%bv : reg) as G8'.
        unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. regs_via Hfr. rewrite G8'. apply zw_neg_mod.
      +  
        rewrite (proj2 (Z.eqb_neq _ _) Hh0).
        assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh0 Rnx0 Rhv0 Rnh; lia).
        pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
        pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
        hide_disj_inflatypep. arm_open ilT 12%nat [false; false; true] [RVal (ELit 0)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals
          (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x4e0))) M s6p_rom) R1 HR1 Hfr Hms. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: first [ solve [arm_side] | unhide_disj_inflatypep; try arm_side ].
        all: unhide_disj_inflatypep.
        assert (Hh32 : 0 < ir_have r < 2 ^ 32) by (clear - Hh0 Rnx0 Rhv0 Rnh CI0; lia).
        rewrite (pullr_small' c r Hh32 ltac:(clear - Rbits Hb3; lia) Rhold Hby).
        exists R1. split; [by_run Hms|].
        symex_reg HR1 (26%bv : reg) as G27'. symex_reg HR1 (23%bv : reg) as G22'. symex_reg HR1 (18%bv : reg) as G9'. symex_reg HR1 (24%bv : reg) as G23'.
        cbn [famA] in G22'. rewrite bmod_get in G22' by exact Hby.
        rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in G22';
          [| clear - Hby; lia | clear - Rbits Hb3; lia | clear - Hby Rbits Hb3; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby); assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia].
        split.
        { unfold JREG; cbn [w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next].
          split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|]. regs_via Hfr.
          - rewrite G9'. rewrite szwrap32_small by (clear - Hh32 CI0 Rnh Rnx0; lia). reflexivity.
          - rewrite G22'. f_equal. lia.
          - rewrite G23'. rewrite lor8_small by (clear - Rbits Hb3; lia). reflexivity.
          - rewrite G27'. f_equal. lia. }
        cbn [w_s w_c w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_in ir_ret].
        split; [clear - Rbits Hb3; lia|].
        split.
        { pose proof (pull_hold_lt _ _ _ Rhold ltac:(clear - Rbits; lia) Hby) as HH.
          unfold RINV; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
          clear - HH Hh32 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Hb3. repeat (split; [lia|]). exact (proj2 HH). }
        repeat (split; [reflexivity|]). reflexivity.
    -  
      hide_disj_inflatypep. arm_open ilT 8%nat [false; true] [RVal (ELit 0)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x4e0))) M s6p_rom) R1 HR1 Hfr Hms. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: first [ solve [arm_side] | unhide_disj_inflatypep; try arm_side ].
      all: unhide_disj_inflatypep.
      exists R1. split; [by_run Hms|].
      split.
      { unfold JREG; cbn [w_r]. split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|]. regs_via Hfr.
        symex_reg HR1 (26%bv : reg) as G27'. exact G27'. }
      cbn [w_s w_c w_r]. split; [exact Hb3|]. split; [exact RI|]. repeat (split; [reflexivity|]). reflexivity.
  Qed.

   
  Lemma typedo_B_t1 : (forall (v : icv) (s : inflate_state) (c : icall) (r1 : iregs) (R1 : bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))) (M : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH)))))) (_ : ictx v) (_ : LMEM v (mkW s c r1) M) (_ : RETC v (mkW s c r1) M) (_ : LX v (mkW s c r1)) (_ : LFIX v R1) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xO xH))))) I)) (zw (ir_have (w_r (mkW s c r1))))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xO xH))))) I)) (zw (Z.add (cv_P0 v) (ir_put (w_r (mkW s c r1)))))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos xH) I)) (zw (ir_left (w_r (mkW s c r1))))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI (xO xH))))) I)) (zw (ir_hold (w_r (mkW s c r1))))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO (xI xH))))) I)) (zw (ir_bits (w_r (mkW s c r1))))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xI xH))))) I)) (zw (Z.add (cv_I0 v) (ir_next (w_r (mkW s c r1)))))) (_ : RINV (cv_NI v) (cv_NO v) r1) (_ : CINV (cv_NI v) (cv_NO v) c) (_ : or (@eq Z (is_mode s) TYPE) (@eq Z (is_mode s) TYPEDO)) (_ : Z.le (Zpos (xI xH)) (ir_bits r1)) (_ : ret_ok (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos xH) I))) (_ : and (Z.le (Z.add (Z.add (AddrPS.img_hi                                                                                              ) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_sp v)) (and (Z.lt (cv_sp v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (@eq Z (Z.modulo (cv_sp v) (Zpos (xO (xO (xO (xO xH)))))) Z0))) (_ : and (Z.lt Z0 (cv_ZP v)) (and (Z.lt (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH)))))))) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (@eq Z (Z.modulo (cv_ZP v) (Zpos (xO (xO (xO xH))))) Z0))) (_ : and (Z.lt Z0 (cv_S v)) (and (Z.lt (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH)))))))))))))) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (@eq Z (Z.modulo (cv_S v) (Zpos (xO (xO (xO (xO xH)))))) Z0))) (_ : and (Z.lt Z0 (cv_I0 v)) (and (Z.lt (Z.add (cv_I0 v) (cv_NI v)) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (and (Z.le (Zpos (xO (xO xH))) (cv_NI v)) (Z.lt (cv_NI v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH)))))))))) (_ : and (Z.lt Z0 (cv_P0 v)) (and (Z.lt (Z.add (cv_P0 v) (cv_NO v)) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (and (Z.le Z0 (cv_NO v)) (Z.lt (cv_NO v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH)))))))))) (_ : and (Z.le Z0 (cv_WB v)) (and (Z.lt (Z.add (cv_WB v) (cv_WN v)) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (or (and (@eq Z (cv_WN v) Z0) (@eq Z (cv_WB v) Z0)) (and (and (Z.lt Z0 (cv_WN v)) (Z.le (cv_WN v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xO xH)))))))) (and (Z.lt Z0 (cv_WB v)) (@eq Z (Z.modulo (cv_WB v) (Zpos (xO (xO (xO (xO xH)))))) Z0)))))) (_ : and (Z.le Z0 (cv_flush v)) (Z.le (cv_flush v) (Zpos (xO (xI xH))))) (_ : and (Z.le Z0 (cv_TOT0 v)) (Z.lt (cv_TOT0 v) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))) (_ : and (and (Z.le Z0 (cv_fa v)) (Z.lt (cv_fa v) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))) (and (and (Z.le Z0 (cv_ff v)) (Z.lt (cv_ff v) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))) (and (Z.le Z0 (cv_opq v)) (Z.lt (cv_opq v) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))))) (_ : True) (_ : offimg (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH)))))))) (_ : offimg (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH)))))))))))))) (_ : forall _ : Z.lt Z0 (cv_NI v), offimg (cv_I0 v) (cv_NI v)) (_ : forall _ : Z.lt Z0 (cv_NO v), offrod (cv_P0 v) (cv_NO v)) (_ : offimg (cv_WB v) (cv_WN v)) (_ : sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH)))))))) (_ : sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH)))))))))))))) (_ : forall _ : Z.lt Z0 (cv_NI v), sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_I0 v) (cv_NI v)) (_ : forall _ : Z.lt Z0 (cv_NO v), sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_P0 v) (cv_NO v)) (_ : sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_WB v) (cv_WN v)) (_ : sep (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))) (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH)))))))))))))) (_ : sep (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))) (cv_I0 v) (cv_NI v)) (_ : sep (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))) (cv_P0 v) (cv_NO v)) (_ : sep (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))) (cv_WB v) (cv_WN v)) (_ : forall _ : Z.lt Z0 (cv_NI v), sep (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))) (cv_I0 v) (cv_NI v)) (_ : forall _ : Z.lt Z0 (cv_NO v), sep (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))) (cv_P0 v) (cv_NO v)) (_ : sep (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))) (cv_WB v) (cv_WN v)) (_ : sep (cv_I0 v) (cv_NI v) (cv_P0 v) (cv_NO v)) (_ : forall _ : Z.lt Z0 (cv_NI v), sep (cv_I0 v) (cv_NI v) (cv_WB v) (cv_WN v)) (_ : forall _ : Z.lt Z0 (cv_NO v), sep (cv_P0 v) (cv_NO v) (cv_WB v) (cv_WN v)) (_ : Z.le (cv_sp v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xO xH)))))))) (_ : Z.le (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH)))))))))))))) (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))))) (_ : rod6p_clear M) (_ : is6_scalars M (cv_S v) (ISP (cv_ZP v) (cv_WB v)) (iset_head s (cv_hd v))) (_ : cells DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI (xO xH))))))))) (Zpos (xO xH)) (S (S O)) (Zpos (xO (xO (xO (xO (xO (xO (xI (xO xH))))))))) (@arr_get Z (is_lens s))) (_ : cells DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI (xO (xO (xI xH))))))))))) (Zpos (xO xH)) (S (S O)) (Zpos (xO (xO (xO (xO (xO (xI (xO (xO xH))))))))) (@arr_get Z (is_work s))) (_ : cells DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI (xI (xO (xI (xO xH)))))))))))) (Zpos (xO (xO xH))) (S (S (S (S O)))) (Zpos (xO (xO (xI (xO (xO (xI (xO (xI (xI (xO xH))))))))))) (@arr_get Z (is_codes s))) (_ : forall _ : not (@eq Z (cv_WN v) Z0), cells DPSImg.psegsS M (cv_WB v) (Zpos xH) (S O) (cv_WN v) (@arr_get Z (is_window s))) (_ : cells DPSImg.psegsS M (cv_I0 v) (Zpos xH) (S O) (cv_NI v) (@arr_get Z (ic_input c))) (_ : cells DPSImg.psegsS M (cv_P0 v) (Zpos xH) (S O) (ir_put r1) (@arr_get Z (ic_outbuf c))) (_ : izs6p v M c) (_ : iframe6p v M) (_ : cell DPSImg.psegsS M (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (ir_out r1)) (_ : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))))))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH)))))))) (_ : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (cv_ZP v) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH)))))))))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH)))))))) (_ : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (cv_S v) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH)))))))))))))))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH)))))))) (_ : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (cv_P0 v) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (cv_P0 v) (cv_NO v)))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH)))))))) (_ : forall (_ : not (@eq Z (cv_WN v) Z0)) (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (cv_WB v) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (cv_WB v) (cv_WN v)))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH)))))))) (_ : cell DPSImg.psegsS M (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (ir_ret r1)) (_ : @id Prop (or (or (or (@eq Z (is_wrap s) (Zpos (xI (xO xH)))) (@eq Z (is_wrap s) (Zpos xH))) (and (@eq Z (is_wrap s) Z0) (Z.le (Zpos (xO (xO (xO xH)))) (is_wbits s)))) (or (@eq Z (is_wrap s) (Zpos (xO xH))) (or (@eq Z (is_wrap s) (Zpos (xI xH))) (or (@eq Z (is_wrap s) (Zpos (xO (xI xH)))) (@eq Z (is_wrap s) (Zpos (xI (xI xH))))))))) (_ : @id Prop (and (or (and (@eq Z (is_wbits s) Z0) (or (@eq Z (is_mode s) HEAD) (@eq Z (is_mode s) BAD))) (and (Z.le (Zpos (xO (xO (xO xH)))) (is_wbits s)) (Z.le (is_wbits s) (Zpos (xI (xI (xI (xO xH)))))))) (or (@eq Z (cv_WN v) Z0) (and (Z.le (Zpos xH) (is_wbits s)) (@eq Z (cv_WN v) (Z.pow (Zpos (xO xH)) (is_wbits s))))))) (_ : live_mode (is_mode s)) (_ : @id Prop (or (@eq Z (is_flags s) Z0) (or (and (@eq Z (is_flags s) (Zneg xH)) (and (or (@eq Z (is_mode s) HEAD) (@eq Z (is_mode s) BAD)) (@eq Z (ir_out r1) (ir_left r1)))) (or (and (@eq Z (is_flags s) (Zneg xH)) (@eq Z (is_wrap s) Z0)) (and (or (@eq Z (is_wrap s) (Zpos (xO xH))) (or (@eq Z (is_wrap s) (Zpos (xI xH))) (or (@eq Z (is_wrap s) (Zpos (xO (xI xH)))) (@eq Z (is_wrap s) (Zpos (xI (xI xH))))))) (and (Z.le (Z.opp (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH))))))) (is_flags s)) (Z.lt (is_flags s) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH))))))))))))) (_ : @eq Z (ir_in r1) (cv_NI v)) (_ : and (Z.le (Z.opp (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH))))))) (ir_ret r1)) (Z.lt (ir_ret r1) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH)))))))) (_ : and (Z.le (Zneg xH) (ic_msg c)) (Z.le (ic_msg c) (Zpos (xI (xI (xO (xI xH))))))) (_ : or (@eq Z (is_havedict s) Z0) (@eq Z (is_havedict s) (Zpos xH))) (_ : bk_ok (is_mode s) (is_back s)) (_ : @id Prop (forall _ : @eq Z (is_mode s) FLAGS, or (@eq Z (is_wrap s) (Zpos (xO xH))) (or (@eq Z (is_wrap s) (Zpos (xI xH))) (or (@eq Z (is_wrap s) (Zpos (xO (xI xH)))) (@eq Z (is_wrap s) (Zpos (xI (xI xH)))))))) (_ : and (Z.le Z0 (is_wrap s)) (Z.le (is_wrap s) (Zpos (xI (xI xH))))) (_ : and (Z.le Z0 (is_wbits s)) (Z.le (is_wbits s) (Zpos (xI (xI (xI (xO xH))))))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xO xH)) I)) (zw (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO xH)))) I)) (zw (cv_S v))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO xH)))) I)) (zw (cv_ZP v))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO xH)))) I)) (zw (cv_flush v))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xI (xO xH))))) I)) (zw (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI (xO xH))))))))))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI (xI xH))))) I)) (zw (Zneg (xO (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH)))))))))))))))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xI (xI xH))))) I)) (zw (Zpos (xO (xI (xI (xI xH))))))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO (xI xH))))) I)) (zw A6P_JTAB)) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI (xO xH))))) I)) (zw (Zpos (xI (xO (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH)))))))))))))))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xI xH)) I)) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI xH)) I))) (_ : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xO (xO xH))) I)) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO xH))) I))) (_ : Z.le Z0 (ir_next r1)) (_ : Z.le Z0 (ir_have r1)) (_ : @eq Z (Z.add (ir_next r1) (ir_have r1)) (cv_NI v)) (_ : Z.le Z0 (ir_put r1)) (_ : Z.le Z0 (ir_left r1)) (_ : @eq Z (Z.add (ir_put r1) (ir_left r1)) (cv_NO v)) (_ : @eq Z (ir_in r1) (cv_NI v)) (_ : and (Z.le (ir_left r1) (ir_out r1)) (Z.le (ir_out r1) (cv_NO v))) (_ : Z.le (Z.sub (ir_out r1) (ir_left r1)) (ir_put r1)) (_ : and (Z.le Z0 (ir_bits r1)) (Z.lt (ir_bits r1) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))) (_ : and (Z.le Z0 (ir_hold r1)) (Z.lt (ir_hold r1) (Z.pow (Zpos (xO xH)) (ir_bits r1)))) (_ : and (Z.le Z0 (ir_hold r1)) (Z.lt (ir_hold r1) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))) (_ : @eq Z (@arr_len Z (ic_input c)) (cv_NI v)) (_ : @eq Z (@arr_len Z (ic_outbuf c)) (cv_NO v)) (_ : Z.le Z0 (ic_next_in c)) (_ : Z.le Z0 (ic_avail_in c)) (_ : @eq Z (Z.add (ic_next_in c) (ic_avail_in c)) (cv_NI v)) (_ : Z.le Z0 (ic_next_out c)) (_ : Z.le Z0 (ic_avail_out c)) (_ : @eq Z (Z.add (ic_next_out c) (ic_avail_out c)) (cv_NO v)) (_ : forall (i : Z) (_ : and (Z.le Z0 i) (Z.lt i (cv_NI v))), and (Z.le Z0 (@arr_get Z (ic_input c) i)) (Z.lt (@arr_get Z (ic_input c) i) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))) (_ : forall (i : Z) (_ : and (Z.le Z0 i) (Z.lt i (cv_NO v))), and (Z.le Z0 (@arr_get Z (ic_outbuf c) i)) (Z.lt (@arr_get Z (ic_outbuf c) i) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))) (_ : and (Z.le Z0 (ic_total_in c)) (Z.lt (ic_total_in c) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))) (_ : and (Z.le Z0 (ic_total_out c)) (Z.lt (ic_total_out c) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))) (_ : and (Z.le Z0 (ic_adler c)) (Z.lt (ic_adler c) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))) (_ : and (Z.le (Z.opp (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH))))))) (ic_data_type c)) (Z.lt (ic_data_type c) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH)))))))) (_ : and (Z.le Z0 (ir_hold r1)) (Z.lt (ir_hold r1) (Z.pow (Zpos (xO xH)) (ir_bits r1)))) (_ : not (@eq Z (is_mode s) HEAD)) (_ : not (@eq Z (is_mode s) BAD)), let t : Z := Z.modulo (Z.div (ir_hold r1) (Z.pow (Zpos (xO xH)) (Zpos xH))) (Z.pow (Zpos (xO xH)) (Zpos (xO xH))) in let lastv : Z := Z.modulo (ir_hold r1) (Z.pow (Zpos (xO xH)) (Zpos xH)) in forall (_ : and (Z.le Z0 t) (Z.lt t (Zpos (xO (xO xH))))) (_ : and (Z.le Z0 lastv) (Z.lt lastv (Zpos (xO xH)))) (_ : @eq Z (Z.div (Z.modulo (ir_hold r1) (Z.pow (Zpos (xO xH)) (Zpos (xI xH)))) (Z.pow (Zpos (xO xH)) (Zpos xH))) t) (_ : @eq Z (Z.modulo (ir_hold r1) (Z.pow (Zpos (xO xH)) (Zpos xH))) lastv) (_ : and (Z.le Z0 (ir_put r1)) (Z.le (ir_put r1) (cv_NO v))), let r' : iregs := r_drop3 r1 in forall _ : LMEM v (mkW s c r') M, let s1 : inflate_state := iset_last s lastv in let M1 : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))) := wbytes M (zw (Z.add (cv_S v) (Zpos (xO (xO (xI xH)))))) (Z_to_le_bytes (S (S (S (S O)))) lastv) in forall (_ : LMEM v (mkW s1 c r') M1) (_ : not (@eq Z t (Zpos (xO xH)))) (_ : not (@eq Z t Z0)) (_ : @eq Z t (Zpos xH)), @ex (bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))) (fun R' : bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) => @ex (forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH)))))) (fun M' : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))) => @ex Z (fun pc' : Z => and (msteps DPSImg.psegsS (@mkst fx R1 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (addr! (AddrPS.f_inflate + 0x518)                                                            )) M s6p_rom) (@mkst fx R' (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) pc') M' s6p_rom)) (arm_post v (mkW s c r1) M match Z.eqb (cv_flush v) Z_TREES return ares unit with | true => @ALeave unit (mkW (iset_mode (fixedtables s1) LEN_) c r') | false => @ARun unit tt (mkW (iset_mode (fixedtables s1) LEN_) c r') end R' M' pc'))))).
  Proof using All.
    intros v s c r1 R1 M C HM HRC HX HF G9 G18 G1 G22 G23 G27 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G25 G10 G11 G21 G31 G29 G24 G19 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB t lastv Ht Hlastv Et El Hput r' HM0 s1 M1 HM1 T2 T0 T1.
      destruct (Z.eqb_spec (cv_flush v) Z_TREES) as [F6|F6].
      { 

        

        open_frame Mfr. unfold mapped in *.
        hide_disj_inflatypep. j11_open ilS 70%nat [false; true; false]
          [RVal (ELit 18446744073709535436); RVal (EVar 35%nat); RVal (EVar 34%nat); RVal (EVar 45%nat)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 64)] v r1 [ir_ret r1 mod 2 ^ 64] NoVals (famA c s)
          (mkst R1 (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x518))) M s6p_rom) R' HR' Hfr Hms. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: first [ solve [arm_side] | unhide_disj_inflatypep; try arm_side ].
        all: unhide_disj_inflatypep.
        all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "FIXED TREES LEFT" G end.
        set (M2 := wbytes M1 (zw (cv_S v + 120)) (Z_to_le_bytes 8 AddrPS.d_inflate__fixedtables__lenfix)).
        set (M3 := wbytes M2 (zw (cv_S v + 128)) (Z_to_le_bytes 8 AddrPS.d_inflate__fixedtables__distfix)).
        set (M4 := wbytes M3 (zw (cv_S v + 136)) (Z_to_le_bytes 8 21474836489)).
        set (M5 := wbytes M4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16199)).
        assert (HM2 : LMEM v (mkW (iset_lencode s1 CLenfix) c r') M2).
        { apply (LMEM_store_scalar v C _ c r' _ M1 120 _ HM1); [lia | cbn; lia | exact Hput | | fld_eq | fld_eq | fld_eq | fld_eq].
          apply (is6p_upd_lencode_h M1 (cv_S v) _ _ CLenfix (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        assert (HM3 : LMEM v (mkW (iset_distcode (iset_lencode s1 CLenfix) CDistfix) c r') M3).
        { apply (LMEM_store_scalar v C _ c r' _ M2 128 _ HM2); [lia | cbn; lia | exact Hput | | fld_eq | fld_eq | fld_eq | fld_eq].
          apply (is6p_upd_distcode_h M2 (cv_S v) _ _ CDistfix (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        assert (HM4 : LMEM v (mkW (iset_distbits (iset_lenbits (iset_distcode (iset_lencode s1 CLenfix) CDistfix) 9) 5) c r') M4).
        { apply (LMEM_store_scalar v C _ c r' _ M3 136 _ HM3); [lia | cbn; lia | exact Hput | | fld_eq | fld_eq | fld_eq | fld_eq].
          subst M4. rewrite (wbytes_sd_split M3 (cv_S v + 136) 21474836489).
          replace (cv_S v + 136 + 4) with (cv_S v + 140) by lia. change (Z.shiftr 21474836489 32) with 5.
          apply (is6p_upd_distbits_h _ (cv_S v) _ _ 5); [| clear - CS; lia | clear - CS; unfold is6_SIZE; lia].
          rewrite (le4_eqm 21474836489 9) by reflexivity.
          apply (is6p_upd_lenbits_h M3 (cv_S v) _ _ 9 (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        assert (Efx : iset_distbits (iset_lenbits (iset_distcode (iset_lencode s1 CLenfix) CDistfix) 9) 5 = fixedtables s1) by (clear; unfold fixedtables; destruct s1; reflexivity).
        rewrite Efx in HM4.
        assert (HM5 : LMEM v (mkW (iset_mode (fixedtables s1) LEN_) c r') M5).
        { apply (LMEM_store_scalar v C _ c r' _ M4 8 _ HM4). 8: fld_eq. 7: fld_eq. 6: fld_eq. 5: fld_eq. 3: exact Hput. 2: (cbn; lia). 1: lia.
          apply (is6p_upd_mode_h M4 (cv_S v) _ _ LEN_ (lm_sc _ _ _ HM4)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        exists R', M5, pc6p_leave. split; [subst M5 M4 M3 M2 M1; rewrite El in Hms; by_run Hms|].
        cbn [arm_post]. split; [reflexivity|]. split.
        2:{ subst M5 M4 M3 M2 M1.
            do 5 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
            apply MFRAME_refl. }
        split; [exact HM5|]. split.
        { apply (LX_step0 v s c r1 _ c r' HX NH NB); subst s1 r'; try reflexivity; try (clear; unfold fixedtables; destruct s; reflexivity);
          [live_mode_tac | exact Xret | exact Xmsg
          | 

            assert (Mm : forall x m, is_mode (iset_mode x m) = m) by reflexivity;
            unfold bk_ok; rewrite Mm; split; intros E; exfalso; clear - E; cbv [LEN_ LENEXT DIST] in E; lia]. }
        split; [subst s1; clear; split; [| split]; unfold fixedtables; destruct s; reflexivity|].
        symex_reg HR' (23%bv : reg) as G22'. symex_reg HR' (24%bv : reg) as G23'. symex_reg HR' (27%bv : reg) as G26'. symex_reg HR' (9%bv : reg) as G8'.
        unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. subst r'. cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_ret irset_bits irset_hold].
        repeat match goal with |- _ /\ _ => split end;
          first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
                | exact G22'
                | exact G26'
                | rewrite G23'; first [reflexivity | rewrite szwrap32_small by (clear - Hb3 Rbits; lia); reflexivity | f_equal; lia]
                | rewrite G8'; apply zw_neg_mod
                | match goal with |- ?G => idtac "FIXED TREES REG LEFT" G end ]. }
      open_frame Mfr. unfold mapped in *.
      hide_disj_inflatypep. j11_open ilDT 60%nat [false; true; true]
        [RVal (ELit 18446744073709535436); RVal (EVar 35%nat); RVal (EVar 34%nat)]
        (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
        (mkst R1 (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x518))) M s6p_rom) R2 HR2 Hfr2 Hms2. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: first [ solve [arm_side] | unhide_disj_inflatypep; try arm_side ].
      all: unhide_disj_inflatypep.
      all: match goal with |- ?G => idtac "LEFTT1" G end.
      set (M2 := wbytes M1 (zw (cv_S v + 120)) (Z_to_le_bytes 8 AddrPS.d_inflate__fixedtables__lenfix)).
      set (M3 := wbytes M2 (zw (cv_S v + 128)) (Z_to_le_bytes 8 AddrPS.d_inflate__fixedtables__distfix)).
      set (M4 := wbytes M3 (zw (cv_S v + 136)) (Z_to_le_bytes 8 21474836489)).
      set (M5 := wbytes M4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16199)).
      assert (HM2 : LMEM v (mkW (iset_lencode s1 CLenfix) c r') M2).
      { apply (LMEM_store_scalar v C _ c r' _ M1 120 _ HM1); [lia | cbn; lia | exact Hput | | fld_eq | fld_eq | fld_eq | fld_eq].
        apply (is6p_upd_lencode_h M1 (cv_S v) _ _ CLenfix (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM3 : LMEM v (mkW (iset_distcode (iset_lencode s1 CLenfix) CDistfix) c r') M3).
      { apply (LMEM_store_scalar v C _ c r' _ M2 128 _ HM2); [lia | cbn; lia | exact Hput | | fld_eq | fld_eq | fld_eq | fld_eq].
        apply (is6p_upd_distcode_h M2 (cv_S v) _ _ CDistfix (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM4 : LMEM v (mkW (iset_distbits (iset_lenbits (iset_distcode (iset_lencode s1 CLenfix) CDistfix) 9) 5) c r') M4).
      { apply (LMEM_store_scalar v C _ c r' _ M3 136 _ HM3); [lia | cbn; lia | exact Hput | | fld_eq | fld_eq | fld_eq | fld_eq].
        subst M4. rewrite (wbytes_sd_split M3 (cv_S v + 136) 21474836489).
        replace (cv_S v + 136 + 4) with (cv_S v + 140) by lia. change (Z.shiftr 21474836489 32) with 5.
        apply (is6p_upd_distbits_h _ (cv_S v) _ _ 5); [| clear - CS; lia | clear - CS; unfold is6_SIZE; lia].
        rewrite (le4_eqm 21474836489 9) by reflexivity.
        apply (is6p_upd_lenbits_h M3 (cv_S v) _ _ 9 (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (Efx : iset_distbits (iset_lenbits (iset_distcode (iset_lencode s1 CLenfix) CDistfix) 9) 5 = fixedtables s1) by (clear; unfold fixedtables; destruct s1; reflexivity).
      rewrite Efx in HM4.
      assert (HM5 : LMEM v (mkW (iset_mode (fixedtables s1) LEN_) c r') M5).
      { apply (LMEM_store_scalar v C _ c r' _ M4 8 _ HM4). 8: fld_eq. 7: fld_eq. 6: fld_eq. 5: fld_eq. 3: exact Hput. 2: (cbn; lia). 1: lia.
        apply (is6p_upd_mode_h M4 (cv_S v) _ _ LEN_ (lm_sc _ _ _ HM4)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      pose proof (lm_rod _ _ _ HM5) as Mrod5. pose proof (is6_mode _ _ _ _ (lm_sc _ _ _ HM5)) as C8'. cbn [w_s] in C8'.
      replace (is_mode (iset_mode (fixedtables s1) LEN_)) with LEN_ in C8' by (destruct (fixedtables s1); reflexivity).
      symex_reg HR2 (1%bv : reg) as Q1. symex_reg HR2 (10%bv : reg) as Q10. symex_reg HR2 (11%bv : reg) as Q11.
      symex_reg HR2 (29%bv : reg) as Q29. symex_reg HR2 (31%bv : reg) as Q31.
      change 18446744073709535436 with ((-16180) mod 2 ^ 64) in Q31. rewrite zw_neg_mod in Q31.
      symex_reg HR2 (23%bv : reg) as Q23. symex_reg HR2 (24%bv : reg) as Q24.
      rewrite ?szwrap32_small in Q24 by (clear - Hb3 Rbits; lia).
      clear HR2.
      hide_disj_inflatypep. j11_open ilS 12%nat [true] [RVal (ELit 16199); RVal (ELit (JT LEN_))] (@nil (Z * expr)) (@nil (nat * Z)) v r' (@nil Z) NoVals F0
        (mkst R2 (Z_to_bv 64 pc6p_disp) M5 s6p_rom) R' HR' Hfr Hms. 5: ob_sok. 4: ob_fb. 3: (cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I). 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: ob_pins. 1: ob_sc.
      all: unhide_disj_inflatypep.
      all: unfold r'; cbn [r_drop3 ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret irset_bits irset_hold].
      all: try (lazymatch goal with |- getr _ ?n = zw _ =>
                  first [assumption | rewrite (Hfr2 n eq_refl); assumption | rewrite Q23; f_equal; lia | rewrite Q24; f_equal; lia] end).
      all: try arm_side.
      all: try (assert (0 <= ir_hold r1 / 2 ^ 3 <= ir_hold r1) by (split; [apply Z.div_pos | apply Z.div_le_upper_bound]; lia); lia).
      all: match goal with |- ?G => idtac "LEFTT2" G end.
      exists R', M5, (arm6p_pc LEN_). split.
      { apply (msteps_trans _ _ (mkst R2 (Z_to_bv 64 pc6p_disp) M5 s6p_rom)); [| by_run Hms].
        subst M5 M4 M3 M2 M1; rewrite El in Hms2; by_run Hms2. }
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [subst s1; clear; split; [| split]; unfold fixedtables; destruct s; reflexivity |]].
      - split; [exact HM5|]. split; [subst M5 M4 M3 M2 M1; retc_tower C HRC|]. split.
        + apply (LX_step0 v s c r1 _ c r' HX NH NB); subst s1 r'; try reflexivity; try (clear; unfold fixedtables; destruct s; reflexivity);
          [live_mode_tac | exact Xret | exact Xmsg
          | 

            assert (Mm : forall x m, is_mode (iset_mode x m) = m) by reflexivity;
            unfold bk_ok; rewrite Mm; split; intros E; exfalso; clear - E; cbv [LEN_ LENEXT DIST] in E; lia].
        + symex_reg HR' (27%bv : reg) as G26'. symex_reg HR' (9%bv : reg) as G8'.
          unfold LREG_arm, LVARS; cbn [w_r]. subst r'.
          cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold] in *.
          split; [unfold LFIX, INF_FRAME, A6P_JTAB; regs_via2T Hfr Hfr2|]. split; [| intros _; exact G8'].
          regs_via2T Hfr Hfr2.
      - subst M5 M4 M3 M2 M1.
        do 5 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
        apply MFRAME_refl.
  Qed.

  Lemma typedo_B_sim : forall v s c r1 R1 M,
    ictx v -> LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> JREG v (mkW s c r1) R1 ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c ->
    (is_mode s = TYPE \/ is_mode s = TYPEDO) -> 3 <= ir_bits r1 ->
    exists R' M' pc',
      msteps DPSImg.psegsS (mkst R1 (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x518))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r1) M (typedo_B (cv_flush v) (mkW s c r1)) R' M' pc'.
  Proof.
    intros v s c r1 R1 M C HM HRC HX HJ RI CI Hmode Hb3.
    destruct HJ as (HF & G9 & G18 & G1 & G22 & G23 & G27).
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_fix HF. open_rinv RI. open_cinv CI.
    pose proof Rhold as Hh1.
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (clear - Hmode; destruct Hmode as [E|E]; rewrite E; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (clear - Hmode; destruct Hmode as [E|E]; rewrite E; cbv; discriminate).
    unfold typedo_B. cbn [w_s w_c w_r].
    set (t := (ir_hold r1 / 2 ^ 1) mod 2 ^ 2). set (lastv := ir_hold r1 mod 2 ^ 1).
    assert (Ht : 0 <= t < 4) by (subst t; apply Z.mod_pos_bound; lia).
    assert (Hlastv : 0 <= lastv < 2) by (subst lastv; apply Z.mod_pos_bound; lia).
     
    assert (Et : (ir_hold r1 mod 2 ^ 3) / 2 ^ 1 = t).
    { subst t. clear - Hh1. rewrite <- (Z.mod_small ((ir_hold r1 mod 2 ^ 3) / 2 ^ 1) (2 ^ 2)).
      2:{ split; [apply Z.div_pos; [apply Z.mod_pos_bound|]; lia|]. apply Z.div_lt_upper_bound; [lia|]. change (2 ^ 1 * 2 ^ 2) with (2 ^ 3). apply Z.mod_pos_bound; lia. }
      rewrite <- !Z.shiftr_div_pow2 by lia. rewrite <- !Z.land_ones by lia.
      apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, !Z.shiftr_spec, Z.land_spec by lia.
      destruct (Z_lt_le_dec n 2).
      - rewrite !Z.ones_spec_low by lia. rewrite !andb_true_r. reflexivity.
      - rewrite (Z.ones_spec_high 2 n) by lia. rewrite !andb_false_r. reflexivity. }
    assert (El : ir_hold r1 mod 2 ^ 1 = lastv) by reflexivity.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
     
    set (r' := r_drop3 r1).
    assert (HM0 : LMEM v (mkW s c r') M) by (apply (LMEM_regs v s c r1 c r' M HM); reflexivity).
    set (s1 := iset_last s lastv).
    set (M1 := wbytes M (zw (cv_S v + 12)) (Z_to_le_bytes 4 lastv)).
    assert (HM1 : LMEM v (mkW s1 c r') M1).
    { apply (LMEM_store_scalar v C s c r' s1 M 12 _ HM0); [lia | cbn; lia | exact Hput | | fld_eq | fld_eq | fld_eq | fld_eq].
      apply (is6p_upd_last_h M (cv_S v) _ s lastv Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
     
    destruct (Z.eqb_spec t 2) as [T2|T2].
    {  
      replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (t =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      hide_disj_inflatypep. j11_open ilS 30%nat [true; false; true] [RVal (ELit (JT TABLE))] (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
        (mkst R1 (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x518))) M s6p_rom) R' HR' Hfr Hms. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: first [ solve [arm_side] | unhide_disj_inflatypep; try arm_side ].
      all: unhide_disj_inflatypep.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16196)).
      assert (HM2 : LMEM v (mkW (iset_mode s1 TABLE) c r') M2).
      { apply (LMEM_store_scalar v C s1 c r' _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | fld_eq | fld_eq | fld_eq | fld_eq].
        apply (is6p_upd_mode_h M1 (cv_S v) _ s1 TABLE (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      exists R', M2, (arm6p_pc TABLE). split; [subst M2 M1; rewrite El in Hms; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [subst s1; split; [reflexivity | split; reflexivity] |]].
      - split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
        + apply (LX_step0 v s c r1 _ c r' HX NH NB); subst s1 r'; try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side].
        + symex_reg HR' (23%bv : reg) as G22'. symex_reg HR' (24%bv : reg) as G23'. symex_reg HR' (27%bv : reg) as G26'. symex_reg HR' (9%bv : reg) as G8'.
          unfold LREG_arm, LVARS; cbn [w_r]. subst r'. cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
          split; [apply (LFIX_frame v R1 R' _ HF Hfr); reflexivity|]. split; [| intros _; exact G8'].
          regs_via Hfr.
          * exact G22'.
          * rewrite G23'. rewrite szwrap32_small by (clear - Hb3 Rbits; lia). reflexivity.
          * exact G26'.
      - subst M2 M1.
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
    destruct (Z.eqb_spec t 0) as [T0|T0].
    {  
      replace (t =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      hide_disj_inflatypep. j11_open ilS 30%nat [false; false; true] [RVal (ELit (JT STORED))] (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
        (mkst R1 (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x518))) M s6p_rom) R' HR' Hfr Hms. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: first [ solve [arm_side] | unhide_disj_inflatypep; try arm_side ].
      all: unhide_disj_inflatypep.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16193)).
      assert (HM2 : LMEM v (mkW (iset_mode s1 STORED) c r') M2).
      { apply (LMEM_store_scalar v C s1 c r' _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | fld_eq | fld_eq | fld_eq | fld_eq].
        apply (is6p_upd_mode_h M1 (cv_S v) _ s1 STORED (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      exists R', M2, (arm6p_pc STORED). split; [subst M2 M1; rewrite El in Hms; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [subst s1; split; [reflexivity | split; reflexivity] |]].
      - split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
        + apply (LX_step0 v s c r1 _ c r' HX NH NB); subst s1 r'; try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side].
        + symex_reg HR' (23%bv : reg) as G22'. symex_reg HR' (24%bv : reg) as G23'. symex_reg HR' (27%bv : reg) as G26'. symex_reg HR' (9%bv : reg) as G8'.
          unfold LREG_arm, LVARS; cbn [w_r]. subst r'. cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
          split; [apply (LFIX_frame v R1 R' _ HF Hfr); reflexivity|]. split; [| intros _; exact G8'].
          regs_via Hfr.
          * exact G22'.
          * rewrite G23'. rewrite szwrap32_small by (clear - Hb3 Rbits; lia). reflexivity.
          * exact G26'.
      - subst M2 M1.
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
    destruct (Z.eqb_spec t 1) as [T1|T1].
    {   repeat (lazymatch goal with X : _ |- _ => tryif constr_eq X fx then fail else revert X end). exact typedo_B_t1. }
     
    assert (T3 : t = 3) by lia.
    hide_disj_inflatypep. j11_open ilS 40%nat [true; true; true] [RVal (ELit (JT BAD))] (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
      (mkst R1 (Z_to_bv 64 (addr! (AddrPS.f_inflate + 0x518))) M s6p_rom) R' HR' Hfr Hms. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: first [ solve [arm_side] | unhide_disj_inflatypep; try arm_side ].
    all: unhide_disj_inflatypep.
    set (M2 := wbytes M1 (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrPS.d_lit_imsg_invalid_block_type)).
    set (M3 := wbytes M2 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)).
    set (c' := icset_msg c MSG_invalid_block_type).
    assert (HM2 : LMEM v (mkW s1 c' r') M2) by (exact (LMEM_store_msg v C s1 c r' M1 MSG_invalid_block_type HM1 Hput)).
    assert (HM3 : LMEM v (mkW (iset_mode s1 BAD) c' r') M3).
    { apply (LMEM_store_scalar v C s1 c' r' _ M2 8 _ HM2); [lia | cbn; lia | exact Hput | | fld_eq | fld_eq | fld_eq | fld_eq].
      apply (is6p_upd_mode_h M2 (cv_S v) _ s1 BAD (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    pose proof (icset_msg_facts c MSG_invalid_block_type) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
    exists R', M3, (arm6p_pc BAD). split; [subst M3 M2 M1; rewrite El in Hms; by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split; [| split; [subst s1; split; [reflexivity | split; reflexivity] |]].
    - split; [exact HM3|]. split; [subst M3 M2 M1; retc_tower C HRC|]. split.
      + apply (LX_step0 v s c r1 _ c' r' HX NH NB); subst s1 r' c'; try reflexivity; [live_mode_tac | exact Xret | rewrite F11; unfold MSG_invalid_block_type; lia | bk_side].
      + symex_reg HR' (23%bv : reg) as G22'. symex_reg HR' (24%bv : reg) as G23'. symex_reg HR' (27%bv : reg) as G26'. symex_reg HR' (9%bv : reg) as G8'.
        unfold LREG_arm, LVARS; cbn [w_r]. subst r'. cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
        split; [apply (LFIX_frame v R1 R' _ HF Hfr); reflexivity|]. split; [| intros _; exact G8'].
        regs_via Hfr.
        * exact G22'.
        * rewrite G23'. rewrite szwrap32_small by (clear - Hb3 Rbits; lia). reflexivity.
        * exact G26'.
    - subst M3 M2 M1.
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.
End ArmTYPE.
End FXG.
