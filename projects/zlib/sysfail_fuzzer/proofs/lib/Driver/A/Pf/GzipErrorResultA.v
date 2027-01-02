(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzipMessageBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg GzCallA GzCallInstSA ArmStmtSA GzOpenSA
  GzRepsCA GzRepsCKeepA GzStackDepthsSA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintExecuteA GzipMessageAllocationA GzipGrantedHandleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation absblock := (AsanCtrl.aptr * Z * Z)%type.
Local Notation data := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation mem := (word -> option byte).
Local Notation image := DASImg.psegsAS.
Section Result.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSA.AI_SA rc).
Definition result (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
  (L : ABase.alayout) (RNG : footprint) (m : mem) (d : data) (LB LBL : list absblock) (FK : list ABase.ablock)
  (p : Z) (g : gzst) (err : Z) (s : list Z) (lo B : Z) :=
 @GzOpenSA.gz_error_postDA rc (AMalloc_iface.AHEAP AI) (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA
   GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA
   GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
   GzStackDepthsSA.GZERROR_STACK_SA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
   L RNG LB LBL FK lo B p g (bmapA (DState.d_blocks d) LBL) m d.
Definition success resv := GzipPrintExecuteA.run_with resv result.

Definition either_allocation resv := GzipPrintExecuteA.run_when false resv result.

#[local] Abbreviation cpre resv := (@GzOpenSA.cpreA rc (AMalloc_iface.AHEAP AI)
  GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
  GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)).
Lemma after_print resv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG m st d LB LBL FK p g err s lo B r st' R final :
  cpre resv GzStackDepthsSA.GZERROR_STACK_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
  gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR -> gz_s32 err -> Forall (fun c => 0 < c < 256) s ->
  GzOpenSA.repA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m (bmapA (DState.d_blocks d) LBL) p g ->
  GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
  GzipPrintExecuteA.formatted ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F
    L RNG m d LB LBL FK p g err s lo B r st' R final ->
  result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG m d LB LBL FK p g err s lo B r st' R final.
Proof.
  destruct r as [g' d']. intros pre no_old not_oom range letters rep owned (fresh & ar & finished & F' & fc' & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 &
      u3 & u4 & u5 & u6 & -> & registers & mg & md & addr & size & apart & post & bkeep & lkeep & c120 & c128 & bytes & shadow).
    destruct pre as [(old & paired & _)
      (thread & _ & _ & _ & _ & _ & _ & positive & _ & _ & (ordered & _) & _)].
    pose proof (proj1 post) as (_ & _ & _ & _ & new_heap & _ & frame & _).
    pose proof (GzipMessageBlocks.add (DState.d_blocks d) LBL fresh (DState.d_alloc_n d) (gz_msg_size g s) g err
      (gz_path g ++ [58;32] ++ s) no_old positive ordered paired owned) as granted.
    specialize (granted ltac:(intros k member; eapply GzipMessageAllocationA.fresh_id; [exact new_heap|exact member])).
    destruct granted as (at_id & old_entries & old_lookup & tracked).
    assert (kept : forall k a, In k LBL -> ab3_addr k <= a < ab3_addr k + ab3_size k ->
        ~ (p+120 <= a < p+124) -> ~ (p+128 <= a < p+136) ->
        finished (wa a) = m (wa a) /\ (wview image m (wa a) <> None -> wview image finished (wa a) <> None)).
    { intros k a listed inside off_err off_msg.
      assert (live : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK)).
      { unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. now right. }
      pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ old live) as (low & _ & high).
      change (ABase.AIMG_HI <= ab3_addr k) in low. change (ab3_addr k + ab3_size k <= ATOP) in high.
      pose proof (@ATOP_hi rc). apply (frame a ltac:(unfold ABase.AIMG_HI in low; lia) (GzCallInstSA.gzc_aclient_heapA AI _ _ a k live inside)).
      intros [[he|[hm|(b & freed & _)]]|sys]; [exact (off_err he)|exact (off_msg hm)| |].
      - unfold gz_msg_freed in freed. rewrite no_old in freed. discriminate.
      - rewrite thread in sys. exact (GzCallInstSA.gzc_aheap_off_xsysA AI _ _ _ _ _ _ a old live inside sys). }
    unfold result, GzOpenSA.gz_error_postDA. exists F',fc'. split; [exact registers|].
    unfold GzOpenSA.gz_error_postCA.
    exists u0,u1,u2,(Z_to_bv 64 (gz_msg_size g s-1)),v1,v2,v3,v4,v5,v6,v7,u3,u4,u5,u6,finished,(fresh::LBL).
    split; [reflexivity|]. split; [exact post|]. split; [intros x e hx; left; rewrite md; exact (old_lookup _ _ hx)|].
    split; [exact lkeep|]. split.
    + rewrite mg,md. eapply GzipGrantedHandleA.rebuild with (AI := AI) (m := m) (L := L) (R := RNG) (R' := R) (st := ModelA.psa_m st) (st' := ModelA.psa_m st')
        (LB := LB) (LBL := LBL) (FK := FK) (fresh := fresh) (map := bmapA (DState.d_blocks d) LBL);
        first [exact GzRepsCKeepA.gz_defrepCA_keepA|exact GzRepsCKeepA.gz_infrepCA_keepA|exact letters|eassumption].
    + split; [rewrite mg,md; exact tracked|]. intros x e valid _. rewrite md. exact (old_lookup _ _ valid).
Qed.

Lemma rebuild resv : GzipPrintExecuteA.formatted_execution resv -> success resv.
Proof.
  intros formatted ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc L RNG m st d LB LBL FK p g err s lo B prefix no_old not_oom a0p pos a1e range msg path rep owned locale pre grant.
  eapply ImplAKit.implMDA_mono.
  - exact (formatted ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc L RNG m st d LB LBL FK p g err s lo B prefix no_old not_oom a0p pos a1e range msg path rep owned locale pre grant).
  - intros r st' R final done. eapply after_print; first [eassumption|exact (proj1 (proj2 (proj1 msg)))].
Qed.
End Result.
