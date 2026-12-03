(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Frame AddrEval RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree STRW_tac Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (AddrAUS.f_dsl_step + off) (only parsing).



Definition stat_spill_mem (m : word -> option byte) (B : Z) (sy : sysS) :=
  write_to_mem (write_to_mem m (wa (B + 80)) (le8 (wz (sysm_file_present sy))))
               (wa (B + 72)) (le8 (wz (sysm_file_size sy))).

Lemma stat_slotsSA : forall m B sy,
  0 <= B -> B + 88 <= 2^64 ->
  bytes_at psegsAUS (stat_spill_mem m B sy) (B + 80) (le8 (wz (sysm_file_present sy))) /\
  bytes_at psegsAUS (stat_spill_mem m B sy) (B + 72) (le8 (wz (sysm_file_size sy))).
Proof.
  intros m B sy L H. unfold stat_spill_mem. split.
  - apply bytes_at_write_other; rewrite ?length_le8; change (Z.of_nat 8) with 8 in *;
      first [apply bytes_at_write_same; rewrite ?length_le8; lia | right; lia | lia].
  - apply bytes_at_write_same; rewrite ?length_le8; lia.
Qed.

Definition stat_spill_all m B sy :=
  write_to_mem (stat_spill_mem m B sy) (wa (B+64)) (le8 (wz (sysm_file_digest sy))).

Lemma stat_full_slots m B sy : 0 <= B -> B+88 <= 2^64 ->
  bytes_at psegsAUS (stat_spill_all m B sy) (B+80) (le8 (wz (sysm_file_present sy))) /\
  bytes_at psegsAUS (stat_spill_all m B sy) (B+72) (le8 (wz (sysm_file_size sy))) /\
  bytes_at psegsAUS (stat_spill_all m B sy) (B+64) (le8 (wz (sysm_file_digest sy))).
Proof.
  intros L H. destruct (stat_slotsSA m B sy L H) as [P S]. unfold stat_spill_all.
  split; [|split].
  - apply bytes_at_write_other; first [exact P|right; rewrite !length_le8; lia|rewrite ?length_le8; lia].
  - apply bytes_at_write_other; first [exact S|right; rewrite !length_le8; lia|rewrite ?length_le8; lia].
  - apply bytes_at_write_same; rewrite ?length_le8; lia.
Qed.

Lemma stat_spillsSA : forall RNG ra B gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7
  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m sy,
  TrampSysStmtSAU.sys_cells m sy -> mem_inv psegsAUS m ->
  TrampSysStmt.SYS_END AddrAUS.d_fabsent <= B -> wr_at psegsAUS m B 88 ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG B 88 ->
  evtF psegsAUS RNG (fun ms => exists a1', ms =
    entry_ms psegsAUS AddrAUS.f_tramp_sysm_file_digest (wz (pc 0x2458)) (wz B) gp tp t0 t1 t2 s0 (wz B)
      (wz (sysm_file_size sy)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc (stat_spill_mem m B sy))
    (entry_ms psegsAUS (SAU_ARM_ENTRY 32%N) ra (wz B) gp tp t0 t1 t2 s0 (wz B)
      a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).
Proof.
  intros until sy. intros SC MI SEP WR IMG ST.
  pose proof WR as (B0 & B88 & _).
  pose proof (wr_at_store_ok psegsAUS m B 88 80 8 WR ltac:(lia) ltac:(lia)) as W80.
  set (m1 := write_to_mem m (wa (B+80)) (le8 (wz (sysm_file_present sy)))).
  assert (MU : munch [(B+80,B+88)] m m1).
  { unfold m1. apply munch_write; [apply munch_refl | lia | rewrite length_le8; lia |].
    rewrite length_le8. left. split; lia. }
  assert (WM : wmono psegsAUS m m1) by (apply wmono_write, wmono_refl).
  assert (SC1 : TrampSysStmtSAU.sys_cells m1 sy).
  { eapply sys_cells_magree; [exact (magree_of_munch psegsAUS _ _ _ MU WM) | | exact SC].
    intros x H. cbn [outside]. split; [lia | exact I]. }
  assert (MI1 : mem_inv psegsAUS m1).
  { apply (mem_inv_store_cbytes psegsAUS m (wa (B+80)) (C8 (wz (sysm_file_present sy))));
      [exact MI | exact I | exact W80]. }
  pose proof (wr_at_transport psegsAUS m m1 B 88 WR WM) as WR1.
  pose proof (wr_at_store_ok psegsAUS m1 B 88 72 8 WR1 ltac:(lia) ltac:(lia)) as W72.
  destruct SC as (C0 & _).
  destruct SC1 as (C0' & C1 & _ & _ & _ & WF).
  pose proof (proj1 (rw_cells_app psegsAUS _ _ [C8 (wz (s_size sy))] _) C1) as [SZ _].
  change (AddrAUS.d_fabsent + 8) with (addr! (AddrAUS.d_fabsent + 8)) in SZ.
  assert (PRES : Z.land (Z.lxor (bv_unsigned (Z_to_bv 8 (b2z (s_absent sy)))) (Z.ones 64)) 1 = sysm_file_present sy)
    by (unfold sysm_file_present; destruct (s_absent sy); reflexivity).
  assert (SIZE : Z.land (Z.land (bv_unsigned (Z_to_bv 8 (b2z (s_absent sy))) + -1) (Z.ones 64))
                       (Z.land (s_size sy) (Z.ones 64)) = sysm_file_size sy).
  { destruct WF as (_ & _ & _ & _ & _ & _ & _ & _ & SZR & _). unfold sysm_file_size.
    destruct (s_absent sy); cbn [b2z].
    - change (bv_unsigned (Z_to_bv 8 1)) with 1. replace (1 + -1) with 0 by lia.
      rewrite !Z.land_0_l. reflexivity.
    - change (bv_unsigned (Z_to_bv 8 0)) with 0. replace (0 + -1) with (-1) by lia.
      rewrite Z.land_m1_l, Z.land_comm, !Z.land_ones by lia.
      rewrite (Z.mod_small (s_size sy)) by lia. rewrite (Z.mod_small (s_size sy)) by lia. reflexivity. }
  unfold entry_ms. change (SAU_ARM_ENTRY 32%N) with (pc 0x2444).
  zstep. do 5 lstep. rewrite PRES.
  try rewrite (ret_pc_even (pc 0x2448)) by (first [split; vm_compute; congruence | reflexivity]).
  zstep. change (write_to_mem m (wz (B+80)) (le8 (wz (sysm_file_present sy)))) with m1. zstep. do 7 lstep. rewrite SIZE.
  try rewrite (ret_pc_even (pc 0x2450)) by (first [split; vm_compute; congruence | reflexivity]).
  zstep. zstep. apply evtF_done. eexists. reflexivity.
Qed.

 
Lemma stat_spill_inputsSA {rc : runConstT} : forall librep hp AI F FB RNG d s m,
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> fpA F RNG ->
  MemInvA librep hp AI (arm_ctxA F FB) RNG d s m ->
  TrampSysStmtSAU.sys_cells m (DslZlibS.zt_sys (DState.d_t d)) /\ mem_inv psegsAUS m /\
  SYS_END AddrAUS.d_fabsent <= ac_s1 F /\ wr_at psegsAUS m (ac_s1 F) 88 /\
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\ rng RNG (ac_s1 F) 88.
Proof.
  intros librep hp AI F FB RNG d s m OK E FP (c & LA & LBL & er & MO).
  destruct MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & ST & _ & _ & _ & _ & _ & _ & _ & _ & _ & SC & _).
  change (stk psegsAUS m (ac_lo F) (ac_sp F)) in ST.
  destruct ST as (LO0 & HI64 & MAP). destruct FP as (STACK & _ & IMG & _).
  destruct OK as (_ & LOW & ROOM & _ & _ & _ & _ & TOP & _).
  unfold SAU_DS_FRAME in E. unfold ARM_STACK_A in ROOM.
  pose proof (@ATOP_lo rc) as AL.
  assert (SEP : SYS_END AddrAUS.d_fabsent <= ATOP_MIN) by (vm_compute; congruence).
  unfold ATOP_MIN in SEP.
  split; [exact SC|]. split; [exact MI|]. split; [lia|]. split.
  - split; [lia|]. split; [lia|]. intros i I. apply (proj1 (MAP (ac_s1 F+i) ltac:(lia))).
  - split; [exact IMG |]. eapply rng_sub; [exact STACK|lia|lia].
Qed.

Lemma stat_exit_stepsSA : forall RNG m B ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc,
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  evtF psegsAUS RNG (fun ms => ms = entry_ms psegsAUS SAU_DEPI ra (wz B) gp tp t0 t1 t2 s0 s1
    a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m)
    (entry_ms psegsAUS (pc 0x24e8) ra (wz (B-32)) gp tp t0 t1 t2 s0 s1
      a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).
Proof.
  intros. unfold entry_ms. zstep. zstep. zstep. apply evtF_done.
  replace (B-32+32) with B by lia. reflexivity.
Qed.
