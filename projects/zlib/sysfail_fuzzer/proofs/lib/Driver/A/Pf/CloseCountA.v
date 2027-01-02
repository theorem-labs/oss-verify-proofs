(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require WriteKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition stat_ro_ret (v : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
  (FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (ms : machine_state) :=
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (ret_pc ra) fc None m (seg_rom psegsAS).

Section ReadStat.
Variable RNG : footprint.
Variable IMG : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo).
Local Notation SC := (sys_cells psegsAS AddrAS.d_fabsent).
Local Ltac close_ret := apply evtF_done; unfold stat_ro_ret; do 14 eexists; reflexivity.

Lemma stat_nfds_roSA : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m sy,
  SC m sy -> mem_inv psegsAS m ->
  evtF psegsAS RNG (stat_ro_ret (sysm_nfds sy) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m)
    (entry_ms psegsAS AddrAS.f_tramp_sysm_nfds ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).
Proof.
  intros until sy. intros C MI. pose proof (F_tramp_sysm_get.sys_cells_fds _ _ _ _ C) as FD.
  destruct (sys_cells_wf _ _ _ _ C) as (_ & _ & LF & _ & _ & _ & _ & _ & _ & _ & _ & _ & FRng).
  assert (FU : Forall (fun x => -2^31 <= d_used x < 2^31) (s_fds sy))
    by (eapply Forall_impl; [|exact FRng]; intros x H; exact (proj1 H)).
  assert (EN : F_tramp_sysm_get.cnt_used (s_fds sy) = sysm_nfds sy).
  { unfold sysm_nfds, nfds_open. rewrite firstn_all2 by (rewrite LF; lia). reflexivity. }
  remember (s_fds sy) as fds eqn:E. destruct fds as [|d ds]; [cbn in LF; unfold NFD in LF; discriminate|].
  unfold entry_ms. do 5 lstep.
  eapply (F_tramp_sysm_get.nfds_loop RNG IMG) with (ds := ds) (d := d) (acc := 0) (A := addr! (AddrAS.d_fabsent + 88));
    [rewrite LF; unfold NFD; reflexivity | lia | lia | rewrite LF; unfold NFD; lia | exact FU | exact FD | exact MI |].
  intros a3'. rewrite Z.add_0_l, EN. lstep. close_ret.
Qed.

End ReadStat.
