(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate H_report to the zlib scripted driver library. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
Import -(notations) DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr ITree Nodes Decode SysStep MonadX InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg F_syscalls StdioFiles Stdio_kit F_fwrite_so F_fwrite_so_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg F_vsnprintf F_vfprintf Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.     From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_fold. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_vnote.                  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_DSL_REPORT : Z := AddrUS.f_dsl_report.

 
Lemma fmt_report_static : fmt_static AddrUS.a_dsl_report_2 FMT_report = true.
Proof. vm_compute. reflexivity. Qed.

 
Lemma udigits_aux_length' : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length' : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length' 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length' : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length' (- v)). pose proof (udecZ_length' v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hex_aux_length' : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_length' : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_length'. reflexivity. Qed.

Lemma report_line_length : forall what rc p, (length what <= 64)%nat ->
  1 <= zlength (report_line what rc p) < 2^31.
Proof.
  intros what rc p H. unfold report_line, zlength. rewrite !length_app. cbn [length s String.length Ascii.N_of_ascii].
  pose proof (sdecZ_length' rc). pose proof (udecZ_length' (Z.of_N (lengthN p))). unfold udecN. rewrite hex16_length'. lia.
Qed.

Lemma str_static_bytes : forall a s0, str_static a s0 = true -> Forall (fun c => 0 <= c < 256) s0.
Proof.
  intros a s0 H. unfold str_static in H. destruct (image_bytes _ _ _); [| discriminate].
  apply andb_prop in H. destruct H as [H _]. apply andb_prop in H. destruct H as [H _]. apply andb_prop in H. destruct H as [_ H].
  rewrite forallb_forall in H. apply Forall_forall. intros c Hc. specialize (H c Hc). apply andb_prop in H. destruct H as [H1 H2].
  apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. lia.
Qed.

Lemma str_static_range : forall a s0, str_static a s0 = true -> 65536 <= a /\ a + zlength s0 + 1 <= STATIC_SPLIT.
Proof.
  intros a s0 H. unfold str_static in H. destruct (image_bytes _ _ _); [| discriminate].
  apply andb_prop in H. destruct H as [H H4]. apply andb_prop in H. destruct H as [H H3].
  apply Z.leb_le in H3. apply Z.leb_le in H4. pose proof (zlength_nonneg' s0). unfold str_pad in H4.
  pose proof (Z.mod_pos_bound (- (a + zlength s0 + 1)) 8 ltac:(lia)). lia.
Qed.

Lemma report_line_bytes : forall what rc p, Forall (fun c => 0 <= c < 256) what ->
  Forall (fun c => 0 <= c < 256) (report_line what rc p).
Proof.
  intros what rc p H. unfold report_line.
  repeat (apply Forall_app; split); first [exact H | apply bytes_ok_s | apply bytes_ok_sdecZ | apply bytes_ok_udecN | apply bytes_ok_hex16
    | constructor; [lia| constructor]].
Qed.

Section Report.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall s so, get_so (set_so so s) = so.
  Hypothesis SS : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Hypothesis TW : towrite_stmt.

  

  Lemma report_loop : forall (Q : machine_state -> Prop) (vA W P : Z) (rcw : word) (pb : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 : word) (k : nat) (i : Z) (y28 : word),
    bytes_at psegsUS m P pb -> 0 < P -> mem_inv psegsUS m ->
    (forall (y5 y6 y7 y17 y28 : word),
       Q (MS (mkR x1 x2 gp tp y5 y6 y7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 AddrUS.a_dsl_report_2) (Z_to_bv 64 W) rcw (Z_to_bv 64 (Z.of_nat (length pb)))
                 (Z_to_bv 64 (fnv64 (map bv_unsigned pb))) rcw y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
            F (Z_to_bv 64 U_DSL_NOTE) fc None m (seg_rom psegsUS))) ->
    Z.to_nat (Z.of_nat (length pb) - i) = k -> 0 <= i < Z.of_nat (length pb) ->
    evt psegsUS Q
      (MS (mkR x1 x2 gp tp (Z_to_bv 64 (P + i)) (Z_to_bv 64 (P + i)) (Z_to_bv 64 (Z.of_nat (length pb) - i)) x8 x9
               (Z_to_bv 64 vA) (Z_to_bv 64 1) (Z_to_bv 64 W) (Z_to_bv 64 P) (Z_to_bv 64 (Z.of_nat (length pb)))
               (Z_to_bv 64 (fnv_fold fnv_basis (map bv_unsigned (firstn (Z.to_nat i) pb)))) rcw (Z_to_bv 64 fnv_prime)
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrUS.f_dsl_report + 0x30))) fc None m (seg_rom psegsUS)).
  Proof.
    intros until y28. intros PB PP MI K. revert i y28. induction k as [|k IH]; intros i y28 Hk Hi; [lia|].
    unfold U_DSL_NOTE, fnv_prime, fnv_basis in *.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. set (n := Z.of_nat (length pb)) in *.
    pose proof (fnv_fold_range (map bv_unsigned (firstn (Z.to_nat i) pb)) 1469598103934665603 ltac:(lia)) as Rh.
    destruct (nth_error_in pb i ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    pose proof (u8ro_read psegsUS _ P pb i b (wa (P + i)) PB NB ltac:(lia) eq_refl) as RD.
     
    zstep. br_f K0. clear K0.
    zstep. zstep. replace (P + i <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z Z.lxor].
    zstep. br_f K1. clear K1.
    zstep. br_f K2. clear K2.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
     
    replace (Z_to_bv 64 (Z.lxor (fnv_fold 1469598103934665603 (map bv_unsigned (firstn (Z.to_nat i) pb))) (bv_unsigned b) * 1099511628211))
      with (Z_to_bv 64 (fnv_fold 1469598103934665603 (map bv_unsigned (firstn (Z.to_nat (i + 1)) pb))))
      by (rewrite Z.add_1_r, Z2Nat.inj_succ, (firstn_S_snoc _ _ _ NB), map_app by lia; cbn [map];
          rewrite fnv_fold_app1; unfold fnv_step, m64, ones64, fnv_prime; change 18446744073709551615 with (Z.ones 64);
          rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
    replace (P + i + 1) with (P + (i + 1)) by lia.
     
    zstep.
    destruct (Z.eq_dec (i + 1) n) as [END|MORE].
    - br_f K3. clear K3.
       
      zstep. zstep. zstep. zstep.
      replace (fnv_fold 1469598103934665603 (map bv_unsigned (firstn (Z.to_nat (i + 1)) pb))) with (fnv64 (map bv_unsigned pb))
        by (unfold fnv64, fnv_basis; rewrite firstn_all2 by lia; reflexivity).
      apply evt_done. apply K.
    - br_t K3. clear K3.
      replace (n - i + -1) with (n - (i + 1)) by lia.
      apply (IH (i + 1)); lia.
  Qed.

   
  Lemma report_head : forall (Q : machine_state -> Prop) (vA W rc P : Z) (rcw : word) (pb : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 gp tp x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    bytes_at psegsUS m P pb -> 0 < P -> mem_inv psegsUS m ->
    (forall (y5 y6 y7 y17 y28 : word),
       Q (MS (mkR x1 x2 gp tp y5 y6 y7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 AddrUS.a_dsl_report_2) (Z_to_bv 64 W) rcw (Z_to_bv 64 (Z.of_nat (length pb)))
                 (Z_to_bv 64 (fnv64 (map bv_unsigned pb))) rcw y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
            F (Z_to_bv 64 U_DSL_NOTE) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 x2 gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 W) rcw (Z_to_bv 64 P) (Z_to_bv 64 (Z.of_nat (length pb)))
               x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_DSL_REPORT) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros PB PP MI K. unfold U_DSL_REPORT, U_DSL_NOTE in *.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. set (n := Z.of_nat (length pb)) in *.
     
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    - br_t K0. clear K0.
       
      zstep. zstep. zstep. zstep.
      assert (pb = []) as -> by (destruct pb; [reflexivity| subst n; cbn [length] in N0; lia]).
      apply evt_done. apply K.
    - br_f K0. clear K0.
       
      zstep. replace (0 <? P) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
      zstep. zstep. zstep. zstep. zstep. zstep.
      eapply evt_eq; [| eapply (report_loop Q vA W P rcw pb m F fc x1 x2 gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31
                                  (Z.to_nat n) 0); [exact PB | exact PP | exact MI | exact K | subst n; lia | lia]].
      subst n. rewrite Z.add_0_r, Z.sub_0_r. cbn [Z.to_nat firstn map fnv_fold fold_left]. reflexivity.
  Qed.

  

  Lemma dsl_report_spec : forall (sp vA lo W P rc : Z) (rcw : word) (v : vmc) (st : St) (canary : word) (what : list Z) (pb : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 gp tp x5 x6 x7 x8 x9 x15 x16 x17 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let line := report_line what rc (map bv_unsigned pb) in
    let l := firstn (Z.to_nat DSL_LINE_CLIP) line in let em := vnote_emitted v (zlength l) in
    GLOBALS_TOP <= lo -> lo + VNOTE_DEPTH <= sp -> sp <= vA -> vA + VSIZE <= 2^47 -> sp mod 16 = 0 -> vA mod 8 = 0 ->
    VAT psegsUS m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    str_static W what = true -> (length what <= 64)%nat -> -2^31 <= rc < 2^31 -> bv_unsigned rcw mod 2^32 = rc mod 2^32 ->
    bytes_at psegsUS m P pb -> 0 < P ->
    stk psegsUS m lo sp -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegsUS m -> frm0 fc ->
    implM psegsUS (if em then stdout_fwritex get_so set_so l else mret tt) st
          (vnv_post get_so sp gp tp x8 x9 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA 1 v l em lo canary m)
          (MS (mkR x1 (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 W) rcw (Z_to_bv 64 P) (Z_to_bv 64 (Z.of_nat (length pb)))
                   x15 x16 x17 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_REPORT) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. cbv zeta. intros LO0 LO SPV VB SP16 VA8 V WF B1 B2 WS WL RC RCW PB PP ST SOF SSP SPC MI FRM.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (str_static_range _ _ WS) as [WR1 WR2]. unfold STATIC_SPLIT in WR2.
    pose proof (zlength_nonneg' what) as WL0. pose proof LO as LO'. unfold VNOTE_DEPTH, GLOBALS_TOP in LO', LO0.
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    eapply (implM_evt psegsUS). 2:{ intros ms' H; exact H. } cbv beta.
    eapply (report_head _ vA W rc P rcw pb m F fc); [exact PB | exact PP | exact MI |]. intros y5 y6 y7 y17 y28. cbv beta.
    pose proof (fnv_fold_range (map bv_unsigned pb) fnv_basis ltac:(unfold fnv_basis; lia)) as Rh. fold (fnv64 (map bv_unsigned pb)) in Rh.
    assert (LN : lengthN (map bv_unsigned pb) = N.of_nat (length pb)) by (rewrite lengthN_length, length_map; reflexivity).
    eapply (dsl_note_spec get_so set_so GS SS TW sp vA lo AddrUS.a_dsl_report_2 v st canary FMT_report
              [PA_s what; PA_i rc; PA_lu (Z.of_nat (length pb)); PA_lu (fnv64 (map bv_unsigned pb))] (report_line what rc (map bv_unsigned pb)) []);
      try assumption.
    - unfold zlength. cbn [length]. lia.
    - exact fmt_report_static.
    - cbn [args_static arg_static app]. rewrite !unsigned_lit by lia.
      split; [exact WS|]. split; [split; [exact RC| exact RCW]|]. split; [split; [lia| reflexivity]|]. split; [split; [exact Rh| reflexivity]| exact I].
    - unfold report_line. rewrite LN.
      replace (Z.of_nat (length pb)) with (Z.of_N (N.of_nat (length pb))) by lia.
      apply line_report; [unfold zlength; lia| exact RC| lia| exact Rh].
    - vm_compute. reflexivity.
    - apply report_line_length. exact WL.
    - apply report_line_bytes. apply forallb_range_0. pose proof (str_static_bytes _ _ WS) as BY.
      apply forallb_forall. intros c Hc. pose proof (proj1 (Forall_forall _ _) BY c Hc) as R. cbn in R.
      apply andb_true_intro. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
    - cbn [u64s]. split; [lia|]. split; [cbn [length]; lia|]. intros i Hi. cbn [length] in Hi. lia.
  Qed.
End Report.
