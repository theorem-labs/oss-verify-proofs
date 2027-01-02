(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma tramp_sysm_file_sizeSAU_spec :
  TrampSysStmtSAU.tramp_sysm_file_sizeSAU_stmt.
Proof.
  unfold TrampSysStmtSAU.tramp_sysm_file_sizeSAU_stmt, TrampSysStmtF.tramp_sysm_file_size_stmtF, TrampSysStmtF.sysm_getter_stmtF.
  intros until lo. intros PRE. intros RIMG.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof SC as SC0.
  destruct SC as (C0 & C1 & C2 & C3 & C4 & WF).
  unfold entry_ms.
  pose proof (proj1 (rw_cells_app psegsAUS _ _ [C8 (Z_to_bv 64 (s_size s))] _) C1) as [HSZ _].
  match type of HSZ with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 8)) in HSZ by reflexivity end.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  assert (A0 : Z.land (Z.land (bv_unsigned (Z_to_bv 8 (b2z (s_absent s))) + -1) 18446744073709551615)
                      (Z.land (s_size s) 18446744073709551615) = sysm_file_size s).
  { destruct WF as (_ & _ & _ & _ & _ & _ & _ & _ & SZ). unfold sysm_file_size.
    change 18446744073709551615 with (Z.ones 64).
    destruct (s_absent s); cbn [b2z].
    - change (bv_unsigned (Z_to_bv 8 1)) with 1. replace (1 + -1) with 0 by lia.
      rewrite !Z.land_0_l. reflexivity.
    - change (bv_unsigned (Z_to_bv 8 0)) with 0. replace (0 + -1) with (-1) by lia.
      rewrite Z.land_m1_l, Z.land_comm, !Z.land_ones by lia.
      rewrite (Z.mod_small (s_size s)) by lia. rewrite (Z.mod_small (s_size s)) by lia. reflexivity. }
  rewrite A0.
  apply evtF_done. unfold sys_post.
  do 15 eexists. split; [reflexivity |].
  split; [apply munch_refl |]. split; [apply wmono_refl |]. split; [exact MI |]. split; [exact ST | exact SC0].
Qed.

 
Lemma tramp_sysm_file_presentSAU_spec :
  TrampSysStmtSAU.tramp_sysm_file_presentSAU_stmt.
Proof.
  unfold TrampSysStmtSAU.tramp_sysm_file_presentSAU_stmt, TrampSysStmtF.tramp_sysm_file_present_stmtF, TrampSysStmtF.sysm_getter_stmtF.
  intros until lo. intros PRE. intros RIMG.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof SC as SC0.
  destruct SC as (C0 & C1 & C2 & C3 & C4 & WF).
  unfold entry_ms.
  lstep. lstep. lstep. lstep. lstep.
  assert (A0 : Z.land (Z.lxor (bv_unsigned (Z_to_bv 8 (b2z (s_absent s)))) 18446744073709551615) 1 = sysm_file_present s)
    by (unfold sysm_file_present; destruct (s_absent s); reflexivity).
  rewrite A0.
  apply evtF_done. unfold sys_post.
  do 15 eexists. split; [reflexivity |].
  split; [apply munch_refl |]. split; [apply wmono_refl |]. split; [exact MI |]. split; [exact ST | exact SC0].
Qed.




 
Definition cnt_used (ds : list desc) : Z := Z.of_nat (length (List.filter (fun d => negb (d_used d =? 0)) ds)).

Lemma cnt_used_cons : forall d ds, cnt_used (d :: ds) = (if d_used d =? 0 then 0 else 1) + cnt_used ds.
Proof.
  intros d ds. unfold cnt_used. cbn [List.filter].
  destruct (d_used d =? 0); cbn [negb].
  - reflexivity.
  - cbn [length]. rewrite Nat2Z.inj_succ. symmetry. apply Z.add_1_l.
Qed.

 
Lemma sys_cells_fds : forall segs B m s, sys_cells segs B m s ->
  rw_cells segs m (B + 88) (concat (map desc_cells (s_fds s))).
Proof.
  intros segs B m s SC. pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  destruct WF as (_ & _ & _ & _ & _ & LL & LP & LC & _).
  destruct SC as (_ & C1 & _).
  apply rw_cells_app in C1 as [_ C1]. apply rw_cells_app in C1 as [_ C1].
  apply rw_cells_app in C1 as [_ C1]. apply rw_cells_app in C1 as [_ C1].
  cbn [cells_size csize] in C1. rewrite !map_C4_size, LL, LP, LC in C1.
  eapply rwc_at; [| exact C1]. lia.
Qed.

Lemma swrap_wrap_int : forall u, - 2 ^ 31 <= u < 2 ^ 31 -> bv_swrap 32 (bv_wrap 64 u) = u.
Proof.
  intros u Hu. rewrite swrap32_eqL. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma snez_used : forall u, - 2 ^ 31 <= u < 2 ^ 31 ->
  Z.b2z (0 <? bv_unsigned (sx32 (Z_to_bv 64 u))) = if u =? 0 then 0 else 1.
Proof.
  intros u Hu. unfold sx32. rewrite Z_to_bv_unsigned. rewrite Z_to_bv_unsigned. rewrite swrap_wrap_int by exact Hu.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  destruct (Z.eqb_spec u 0) as [-> | NZ]; [reflexivity |].
  replace (0 <? u mod 2 ^ 64) with true; [reflexivity |].
  symmetry. apply Z.ltb_lt. Z.div_mod_to_equations. lia.
Qed.

Lemma swrap_small : forall x, 0 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof. intros x Hx. rewrite swrap32_eqL. rewrite Z.mod_small by lia. lia. Qed.

 
Section FP1.
Variable RNG : footprint.
Hypothesis RIMG : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).

Lemma nfds_loop : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (ds : list desc) (d : desc)
    (acc A : Z) (a3 : word),
  A + 24 * Z.of_nat (length (d :: ds)) = addr! (AddrAUS.d_fabsent + 1624) -> 0 <= A ->
  0 <= acc -> acc + Z.of_nat (length (d :: ds)) <= 64 ->
  Forall (fun x => - 2 ^ 31 <= d_used x < 2 ^ 31) (d :: ds) ->
  rw_cells psegsAUS m A (concat (map desc_cells (d :: ds))) ->
  mem_inv psegsAUS m ->
  (forall a3', evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (acc + cnt_used (d :: ds)))
                                   (Z_to_bv 64 (addr! (AddrAUS.d_fabsent + 1624)))
                                   (Z_to_bv 64 (addr! (AddrAUS.d_fabsent + 1624)))
                                   a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_nfds + 0x28))) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 acc) (Z_to_bv 64 A)
                        (Z_to_bv 64 (addr! (AddrAUS.d_fabsent + 1624)))
                        a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_nfds + 0x14))) fc None m (seg_rom psegsAUS)).
Proof.
  intros Q ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m ds.
  induction ds as [| d' ds IH]; intros d acc A a3 HL HA H0 HC HF CS MI K;
    pose proof (Forall_inv HF) as HU; pose proof (Forall_inv_tail HF) as HF'; cbv beta in HU;
    cbn [map concat] in CS; apply rw_cells_app in CS as [CD CR];
    rewrite desc_cells_size in CR; change (Z.of_nat 24) with 24 in CR; unfold desc_cells in CD;
    cbn [length] in HL, HC.
  -  
    lstep. lstep. lstep. lstep. lstep.
    if_cases KC; zify_cond KC.
    + exfalso. lia.
    + rewrite (snez_used _ HU). rewrite (swrap_small (acc + _)) by (destruct (d_used d =? 0); lia).
      replace (A + 24) with (addr! (AddrAUS.d_fabsent + 1624)) by lia.
      replace (acc + (if d_used d =? 0 then 0 else 1)) with (acc + cnt_used [d])
        by (rewrite cnt_used_cons; unfold cnt_used; cbn [List.filter length]; lia).
      apply K.
  -  
    lstep. lstep. lstep. lstep. lstep.
    if_cases KC; zify_cond KC.
    + rewrite (snez_used _ HU). rewrite (swrap_small (acc + _)) by (destruct (d_used d =? 0); lia).
      apply (IH d' (acc + (if d_used d =? 0 then 0 else 1)) (A + 24)).
      * cbn [length]. lia.
      * lia.
      * destruct (d_used d =? 0); lia.
      * cbn [length]. destruct (d_used d =? 0); lia.
      * exact HF'.
      * exact CR.
      * exact MI.
      * intros a3'. replace (acc + (if d_used d =? 0 then 0 else 1) + cnt_used (d' :: ds))
                      with (acc + cnt_used (d :: d' :: ds)) by (rewrite (cnt_used_cons d); lia).
        apply K.
    + exfalso. lia.
Qed.

End FP1.

Lemma tramp_sysm_nfdsSAU_spec :
  TrampSysStmtSAU.tramp_sysm_nfdsSAU_stmt.
Proof.
  unfold TrampSysStmtSAU.tramp_sysm_nfdsSAU_stmt, TrampSysStmtF.tramp_sysm_nfds_stmtF, TrampSysStmtF.sysm_getter_stmtF.
  intros until lo. intros PRE. intros RIMG.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof (sys_cells_fds _ _ _ _ SC) as FD.
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  destruct WF as (_ & _ & LF & _ & _ & _ & _ & _ & _ & _ & _ & _ & FR).
  assert (FU : Forall (fun x => - 2 ^ 31 <= d_used x < 2 ^ 31) (s_fds s))
    by (eapply Forall_impl; [| exact FR]; intros x Hx; exact (proj1 Hx)).
  assert (EN : cnt_used (s_fds s) = sysm_nfds s).
  { unfold sysm_nfds, nfds_open. rewrite firstn_all2 by (rewrite LF; lia). reflexivity. }
  remember (s_fds s) as fds eqn:EF.
  destruct fds as [| d ds]; [cbn in LF; unfold NFD in LF; discriminate |].
  unfold entry_ms.
  lstep. lstep. lstep. lstep. lstep.
  eapply (nfds_loop RNG RIMG) with (ds := ds) (d := d) (acc := 0) (A := addr! (AddrAUS.d_fabsent + 88)).
  - rewrite LF. unfold NFD. reflexivity.
  - lia.
  - lia.
  - rewrite LF. unfold NFD. lia.
  - exact FU.
  - exact FD.
  - exact MI.
  - intros a3'. rewrite Z.add_0_l, EN.
    lstep.
    apply evtF_done. unfold sys_post.
    do 15 eexists. split; [reflexivity |].
    split; [apply munch_refl |]. split; [apply wmono_refl |]. split; [exact MI |]. split; [exact ST | exact SC].
Qed.
