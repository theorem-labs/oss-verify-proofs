(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require WriteKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS F_tramp_sysm_get F_tramp_sysm_calls F_tramp_sysm_file_digest.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CloseCountAU.
Section ReadStat.
Variable RNG : footprint.
Variable IMG : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).
Local Notation SC := (sys_cells psegsAUS AddrAUS.d_fabsent).
Local Ltac close_ret := apply evtF_done; unfold stat_ro_ret; do 14 eexists; reflexivity.

Lemma stat_count_roSA : forall ra sp gp tp t0 t1 t2 s0 s1 k a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m sy,
  SC m sy -> mem_inv psegsAUS m -> 0 <= k < 6 ->
  evtF psegsAUS RNG (stat_ro_ret (sx32z (sysm_calls sy k)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m)
    (entry_ms psegsAUS AddrAUS.f_tramp_sysm_calls ra sp gp tp t0 t1 t2 s0 s1 (wz k) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).
Proof.
  intros until sy. intros C MI HK. pose proof (sys_cells_wf _ _ _ _ C) as WF.
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m sy 0 WF ltac:(unfold NFD; lia))) in C.
  destruct C as (_ & _ & _ & _ & CC & _).
  destruct WF as (_ & _ & _ & _ & _ & _ & _ & LC & _ & _ & _ & FC & _).
  remember (s_calls sy) as cl eqn:EC.
  destruct cl as [|c0 [|c1 [|c2 [|c3 [|c4 [|c5 [|c6 cs]]]]]]]; cbn [length] in LC; try discriminate.
  cbn [map] in CC. match type of CC with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CC end.
  pose proof (Forall_inv_tail FC) as F1. pose proof (Forall_inv_tail F1) as F2.
  pose proof (Forall_inv_tail F2) as F3. pose proof (Forall_inv_tail F3) as F4. pose proof (Forall_inv_tail F4) as F5.
  apply Forall_inv in FC. apply Forall_inv in F1. apply Forall_inv in F2. apply Forall_inv in F3.
  apply Forall_inv in F4. apply Forall_inv in F5.
  assert (KC : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5) by lia.
  unfold entry_ms. do 2 lstep. if_cases K.
  - destruct KC as [-> | [-> | [-> | [-> | [-> | ->]]]]]; vm_compute in K; discriminate.
  - destruct KC as [-> | [-> | [-> | [-> | [-> | ->]]]]];
      do 6 lstep; apply evtF_done; unfold stat_ro_ret; do 14 eexists;
      unfold sysm_calls, NKINDS; rewrite <- EC;
      rewrite <- F_tramp_sysm_calls.sx32_sx32z by (first [exact FC|exact F1|exact F2|exact F3|exact F4|exact F5]); reflexivity.
Qed.

Local Lemma digest_tail_ro : forall ra sp gp tp t0 t1 t2 s0 s1 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m sy nv,
  SC m sy -> mem_inv psegsAUS m -> nv = zmin (s_size sy) FILE_MAX ->
  evtF psegsAUS RNG (stat_ro_ret (sysm_file_digest sy) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 1048576) (wz nv) (wz (s_size sy)) a3
       (wz (bv_unsigned (Z_to_bv 8 (b2z (s_absent sy))))) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       FR (wz (addr! (AddrAUS.f_tramp_sysm_file_digest + 0x20))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until nv. intros (_ & _ & _ & CB & _ & WF) MI EN.
  match type of CB with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CB end.
  destruct WF as (LB & BR & _ & _ & _ & _ & _ & _ & SR & _).
  assert (LB' : length (s_bytes sy) = 1048576%nat) by (rewrite LB; apply WriteKitP.to_nat_1M).
  assert (HN : 0 <= nv <= 1048576) by (rewrite EN; unfold zmin, FILE_MAX; destruct (Z.ltb_spec (s_size sy) 1048576); lia).
  assert (SZL : Z.land (s_size sy) (Z.ones 64) = s_size sy) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  do 3 lstep. if_cases KA; zify_cond KA.
  - assert (EA : s_absent sy = true) by (destruct (s_absent sy); [reflexivity | exfalso; apply KA; reflexivity]).
    replace (wz 1469598103934665603) with (wz (sysm_file_digest sy)) by (unfold sysm_file_digest; rewrite EA; reflexivity).
    lstep. close_ret.
  - assert (EA : s_absent sy = false) by (destruct (s_absent sy) eqn:E; [exfalso | reflexivity]; rewrite ?E in KA; vm_compute in KA; discriminate KA).
    lstep. if_cases KZ; zify_cond KZ; rewrite ?SZL in KZ.
    + replace (wz 1469598103934665603) with (wz (sysm_file_digest sy)) by (unfold sysm_file_digest; rewrite EA, KZ; reflexivity).
      lstep. close_ret.
    + assert (HN1 : 1 <= nv) by (rewrite EN; unfold zmin, FILE_MAX; clear - KZ SR; destruct (Z.ltb_spec (s_size sy) 1048576); lia).
      do 7 lstep. change z64 with (wz 0).
      eapply (F_tramp_sysm_file_digest.fd_loop RNG IMG) with (bs:=s_bytes sy) (k:=(Z.to_nat nv - 1)%nat) (i:=0) (N:=nv) (h:=FNV_OFFSET);
        [lia | lia | lia | unfold FNV_OFFSET; lia | exact LB' | exact BR | exact CB | exact MI |].
      intros a5'. replace (S (Z.to_nat nv - 1)) with (Z.to_nat nv) by lia. rewrite Z2Nat.id by lia.
      replace (wz (fnv1a FNV_OFFSET (slice (s_bytes sy) 0 nv))) with (wz (sysm_file_digest sy))
        by (unfold sysm_file_digest; rewrite EA, <- EN; reflexivity).
      lstep. close_ret.
Qed.

Lemma stat_digest_roSA : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m sy,
  SC m sy -> mem_inv psegsAUS m ->
  evtF psegsAUS RNG (stat_ro_ret (sysm_file_digest sy) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m)
    (entry_ms psegsAUS AddrAUS.f_tramp_sysm_file_digest ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).
Proof.
  intros until sy. intros C MI. pose proof C as (C0 & C1 & _ & _ & _ & WF).
  pose proof (proj1 (rw_cells_app psegsAUS _ _ [C8 (wz (s_size sy))] _) C1) as [SZ _].
  change (AddrAUS.d_fabsent + 8) with (addr! (AddrAUS.d_fabsent + 8)) in SZ.
  destruct WF as (_ & _ & _ & _ & _ & _ & _ & _ & SR & _).
  assert (SZL : Z.land (s_size sy) (Z.ones 64) = s_size sy) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  unfold entry_ms. do 7 lstep. if_cases K; zify_cond K; rewrite ?SZL in K.
  - eapply digest_tail_ro with (sy:=sy) (nv:=s_size sy); [exact C|exact MI|].
    unfold zmin, FILE_MAX. replace (s_size sy <? 1048576) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - lstep. eapply digest_tail_ro with (sy:=sy) (nv:=1048576); [exact C|exact MI|].
    unfold zmin, FILE_MAX. replace (s_size sy <? 1048576) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Local Ltac returned off :=
  let ms := fresh in let H := fresh in intros ms H; unfold stat_ro_ret in H;
  repeat lazymatch type of H with ex _ => destruct H as [? H] end; subst ms;
  try match goal with |- context [ret_pc (wz ?v)] => rewrite (ret_pc_even v) by (first [split; vm_compute; congruence | reflexivity]) end.
Local Ltac count_at stateArg kindArg off := do 3 zstep; eapply evtF_cut;
  [eapply stat_count_roSA with (sy:=stateArg) (k:=kindArg); [assumption|assumption|lia] | returned off].

Lemma stat_collectSA : forall B gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m sy,
  SC m sy -> mem_inv psegsAUS m ->
  let md := write_to_mem m (wa (B+64)) (le8 (wz (sysm_file_digest sy))) in
  SC md sy -> mem_inv psegsAUS md -> wr_at psegsAUS m B 88 -> rng RNG B 88 ->
  let k := fun i => wz (sx32z (sysm_calls sy i)) in
  evtF psegsAUS RNG (fun ms => exists u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6,
    ms = entry_ms psegsAUS (AddrAUS.f_dsl_step + 0x24ac) (wz (AddrAUS.f_dsl_step + 0x24ac))
      (wz B) gp tp u0 u1 u2 s0 (wz B) (k 5) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 (k 3) (k 4)
      s11 (wz (sysm_nfds sy)) (k 0) (k 1) (k 2) u3 u4 u5 u6 FR fc md)
    (entry_ms psegsAUS AddrAUS.f_tramp_sysm_file_digest (wz (AddrAUS.f_dsl_step + 0x2458)) (wz B) gp tp t0 t1 t2 s0 (wz B) a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).
Proof.
  intros until sy. intros C MI md CD MID WR RG. cbv zeta.
  pose proof (wr_at_store_ok psegsAUS m B 88 64 8 WR ltac:(lia) ltac:(lia)) as WD. eapply evtF_cut; [eapply stat_digest_roSA; eassumption | returned 0x2458].
  zstep. fold md. zstep. eapply evtF_cut; [eapply stat_nfds_roSA; eassumption | returned 0x2460].
  count_at sy 0 0x246c. count_at sy 1 0x2478. count_at sy 2 0x2484.
  zstep. count_at sy 3 0x2494. count_at sy 4 0x24a0. count_at sy 5 0x24ac.
  apply evtF_done. do 14 eexists. reflexivity.
Qed.
End ReadStat.
