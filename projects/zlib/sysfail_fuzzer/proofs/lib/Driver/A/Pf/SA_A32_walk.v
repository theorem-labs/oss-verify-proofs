(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A32_spills SA_A32_reads SA_A32_marshal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Local Lemma stat_write_sys : forall m sy B i w,
  sys_cells psegsAS AddrAS.d_fabsent m sy -> mem_inv psegsAS m -> wr_at psegsAS m B 88 ->
  SYS_END AddrAS.d_fabsent <= B -> 0 <= i -> i+8 <= 88 ->
  sys_cells psegsAS AddrAS.d_fabsent (stat_sd m (B+i) w) sy /\ mem_inv psegsAS (stat_sd m (B+i) w).
Proof.
  intros m sy B i w C MI WR SE BI BJ. pose proof WR as (L & H & _).
  assert (MU : munch [(B+i,B+i+8)] m (stat_sd m (B+i) w)).
  { apply munch_write; [apply munch_refl|lia|rewrite length_le8;lia|]. rewrite length_le8. left; split; lia. }
  assert (WM : wmono psegsAS m (stat_sd m (B+i) w)) by (apply wmono_write, wmono_refl).
  split.
  - eapply sys_cells_magree; [exact (magree_of_munch psegsAS _ _ _ MU WM)| |exact C]. intros x Hx. split; [lia|exact Logic.I].
  - apply (mem_inv_store_cbytes psegsAS m (wa (B+i)) (C8 w)); [exact MI|exact Logic.I|].
    exact (wr_at_store_ok psegsAS m B 88 i 8 WR BI BJ).
Qed.

Lemma stat_reach_noteSA : forall RNG m B sy ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 V s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc,
  sys_cells psegsAS AddrAS.d_fabsent m sy -> mem_inv psegsAS m -> SYS_END AddrAS.d_fabsent <= B ->
  wr_at psegsAS m (B-32) 120 -> rng RNG (B-32) 120 -> rng RNG AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  let k := fun i => wz (sx32z (sysm_calls sy i)) in
  let mN := stat_pack (stat_spill_mem m B sy) (B-32) (k 2) (k 3) (k 4) (k 5) in
  evtF psegsAS RNG (fun ms => exists u0 u1 u2 u3 u4 u5 u6,
    ms = entry_ms psegsAS AddrAS.f_dsl_note (wz (AddrAS.f_dsl_step+0x1f00)) (wz (B-32)) gp tp u0 u1 u2 s0 (wz B)
      V (wz AddrAS.d___str__85) (wz (sysm_file_present sy)) (wz (sysm_file_size sy)) (wz (sysm_file_digest sy)) (wz (sysm_nfds sy))
      (k 0) (k 1) s2 s3 V (k 3) (k 4) (wz (sysm_file_digest sy)) (wz (sysm_nfds sy)) (k 0) (k 1) (k 2) u3 u4 u5 u6 FR fc mN
    /\ bytes_at psegsAS mN (B-32) (u64s [k 2; k 3; k 4; k 5]))
    (entry_ms psegsAS (SA_ARM_ENTRY 32%N) ra (wz B) gp tp t0 t1 t2 s0 (wz B) a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 V s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).
Proof.
  intros until fc. intros C MI SE WR RG IMG. cbv zeta.
  pose proof WR as (LW & HW & _). assert (W : wr_at psegsAS m B 88) by (eapply wr_at_sub; [exact WR|lia|lia]).
  assert (RG' : rng RNG B 88) by (eapply rng_sub; [exact RG|lia|lia]).
  destruct (stat_write_sys m sy B 80 (wz (sysm_file_present sy)) C MI W SE ltac:(lia) ltac:(lia)) as [C1 MI1].
  destruct (stat_write_sys _ sy B 72 (wz (sysm_file_size sy)) C1 MI1 (wr_at_write _ _ _ _ _ _ W) SE ltac:(lia) ltac:(lia)) as [C2 MI2].
  change (sys_cells psegsAS AddrAS.d_fabsent (stat_spill_mem m B sy) sy) in C2.
  change (mem_inv psegsAS (stat_spill_mem m B sy)) in MI2.
  assert (W2 : wr_at psegsAS (stat_spill_mem m B sy) (B-32) 32).
  { apply wr_at_write, wr_at_write. eapply wr_at_sub; [exact WR|lia|lia]. }
  destruct (stat_slotsSA m B sy ltac:(lia) ltac:(lia)) as [VP VZ].
  eapply evtF_cut; [eapply stat_spillsSA; eassumption|]. intros ms (a1' & ->).
  eapply evtF_cut; [eapply (stat_collectSA RNG IMG) with (sy:=sy); eassumption|].
  intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
  pose proof (stat_marshalSA RNG (stat_spill_mem m B sy) (B-32) (wz (AddrAS.f_dsl_step+0x1ec4)) gp tp u0 u1 u2 s0
    b1 b2 b3 b4 b5 b6 b7 s2 s3 V (wz (sx32z (sysm_calls sy 0))) (wz (sx32z (sysm_calls sy 1)))
    (wz (sx32z (sysm_calls sy 2))) (wz (sx32z (sysm_calls sy 3))) (wz (sx32z (sysm_calls sy 4))) (wz (sx32z (sysm_calls sy 5)))
    (wz (sysm_file_digest sy)) (wz (sysm_nfds sy)) (wz (sysm_file_present sy)) (wz (sysm_file_size sy))
    u3 u4 u5 u6 FR fc IMG RG W2) as M.
  replace (B-32+32) with B in M by lia. replace (B-32+112) with (B+80) in M by lia.
  replace (B-32+104) with (B+72) in M by lia.
  eapply evtF_mono; [exact (M VP VZ)|]. intros ms'' ->. do 7 eexists. split; [reflexivity|]. apply stat_pack_bytesSA; lia.
Qed.
