(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Frame AddrEval RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (addr! (AddrAUS.f_dsl_step + off)) (only parsing).


Lemma getters_to_note30SA {rc : runConstT} F FB RNG sy m
   (ra gp tp t0 t1 t2 n a1 a2 a3 a4 a5 a6 a7 kind buf s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) FR fc :
  s11=wz (V_A F) -> TrampSysStmtSAU.sys_cells m sy -> mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  evtF psegsAUS RNG (eq (MS (arm_regsSAU F FB kind (wz (pc 0x2414)) gp tp t0 t1 t2
       (wz (V_A F)) (wz AddrAUS.d___str__83) (wz (sysm_file_present sy)) (wz (sysm_file_size sy))
       a4 a5 a6 a7 buf n (wz (sysm_file_present sy)) s9 s10 s11 t3 t4 t5 t6)
      FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)))
   (MS (arm_regsSAU F FB kind ra gp tp t0 t1 t2 n a1 a2 a3 a4 a5 a6 a7 buf s7 s8 s9 s10 s11 t3 t4 t5 t6)
       FR (wz (pc 0x23ec)) fc None m (seg_rom psegsAUS)).
Proof.
  intros -> (C0 & C1 & _ & _ & _ & WF) MI IMG.
  pose proof (proj1 (rw_cells_app psegsAUS _ _ [C8 (wz (s_size sy))] _) C1) as [SZ _].
  change (AddrAUS.d_fabsent + 8) with (addr! (AddrAUS.d_fabsent + 8)) in SZ.
  assert (P : Z.land (Z.lxor (bv_unsigned (Z_to_bv 8 (b2z (s_absent sy)))) (Z.ones 64)) 1 = sysm_file_present sy)
    by (unfold sysm_file_present; destruct (s_absent sy); reflexivity).
  assert (S : Z.land (Z.land (bv_unsigned (Z_to_bv 8 (b2z (s_absent sy))) + -1) (Z.ones 64))
                        (Z.land (s_size sy) (Z.ones 64)) = sysm_file_size sy).
  { destruct WF as (_ & _ & _ & _ & _ & _ & _ & _ & R & _). unfold sysm_file_size.
    destruct (s_absent sy); cbn [b2z].
    - change (bv_unsigned (Z_to_bv 8 1)) with 1. replace (1 + -1) with 0 by lia. rewrite !Z.land_0_l. reflexivity.
    - change (bv_unsigned (Z_to_bv 8 0)) with 0. replace (0 + -1) with (-1) by lia.
      rewrite Z.land_m1_l, (Z.land_ones (s_size sy) 64) by lia.
      rewrite (Z.mod_small _ _ R), Z.land_comm, Z.land_ones by lia. exact (Z.mod_small _ _ R). }
  unfold arm_regsSAU. do 2 zstep. do 5 lstep. rewrite P.
  try rewrite (ret_pc_even (pc 0x23f4)) by (first [split; vm_compute; congruence | reflexivity]).
  do 2 zstep. do 7 lstep. rewrite S.
  try rewrite (ret_pc_even (pc 0x23fc)) by (first [split; vm_compute; congruence | reflexivity]).
  do 6 zstep. apply evtF_done. reflexivity.
Qed.
