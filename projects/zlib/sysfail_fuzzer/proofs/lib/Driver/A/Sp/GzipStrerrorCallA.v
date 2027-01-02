(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Step Cells Frame MState PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError LibBlkMapA GzStateBlkA GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzOpenSA ArmStmtSA GzRepsCA GzStackDepthsSA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPfA GzCompPf2A GzErrNullA GzipRuntimePinA
  GzipErrorResultA GzipStrerrorMessageA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RoLitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipDiagnosticA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Call.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSA.AI_SA rc).
Local Notation cpre resv := (@GzOpenSA.cpreA rc (AMalloc_iface.AHEAP AI)
  GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
  GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)).
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.

Definition combine := @GzipDiagnosticA.combine rc.

Lemma diagnose resv RNG m L st d LB LBL FK lo B p g e
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) :
  bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = -1 ->
  GzPathS.gz_path_ok g ->
  GzOpenSA.repA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
  (forall x, GzOpenSA.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x -> AddrAS.img_hi <= x) ->
  AddrAS.d_errmsgstr <= bv_unsigned text ->
  bv_unsigned text + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AddrAS.d_errmsgstr + AddrAS.dz_errmsgstr ->
  bytes_at psegsAS m (bv_unsigned text) (map (Z_to_bv 8) (StrError.strerror_m e ++ [0])) ->
  GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
  cpre resv depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
  ImplA.implMDA RNG (GzOpenSA.gz_error_zA resv g (-1) (Some (StrError.strerror_m e)) d) st
    (GzipErrorResultA.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
      L RNG m d LB LBL FK p g (-1) (StrError.strerror_m e) lo B)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).
Proof.
  intros ptr pos code path rep owned outside low high bytes pin pre.
  pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & inv & _) _].
  destruct (RoLitSA.strerror_ro_lit e (bv_unsigned text) m inv low high bytes) as (_ & persistent & _).
  eapply GzipDiagnosticA.diagnose; first [eassumption|solve [unfold gz_s32; lia]|discriminate|idtac].
  intros R m' d' blocks h inv' globals img sh away.
  eapply GzipStrerrorMessageA.message; first [eassumption|exact (persistent m' inv')].
Qed.

Local Notation frame := 288.
Definition return_pc (direct : bool) := if direct then GzCompPf2A.GZC_1468 else GzCompPf2A.GZC_1636.
Definition call_pc (direct : bool) := if direct then GzCompPf2A.GZC_1448 else GzCompPf2A.GZC_1616.

Lemma report resv (direct : bool) RNG m L st d LB LBL FK lo B p g e SP
    (ra gp tp t0 t1 t2 s0 s1 text a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) :
  let ret := wz (return_pc direct) in let sp := wz (SP-frame) in
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
  (if direct then rng RNG (SP-160) 8 /\ rw_cells psegsAS m (SP-160) [C8 (wz p)] else bv_unsigned s0 = p) ->
  0 < p < 2^64 ->
  GzPathS.gz_path_ok g ->
  GzOpenSA.repA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
  (forall x, GzOpenSA.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x -> AddrAS.img_hi <= x) ->
  AddrAS.d_errmsgstr <= bv_unsigned text ->
  bv_unsigned text + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AddrAS.d_errmsgstr + AddrAS.dz_errmsgstr ->
  bytes_at psegsAS m (bv_unsigned text) (map (Z_to_bv 8) (StrError.strerror_m e ++ [0])) ->
  GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
  cpre resv GzStackDepthsSA.GZERROR_STACK_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ret sp tp fc lo B ->
  ImplA.implMDA RNG (GzOpenSA.gz_error_zA resv g (-1) (Some (StrError.strerror_m e)) d) st
    (GzipErrorResultA.result ret sp gp tp s0 s1 s2 s3 s4 (wz (-1)) s6 s7 s8 s9 s10 s11 F fc
      L RNG m d LB LBL FK p g (-1) (StrError.strerror_m e) lo B)
    (GzCompPfA.gzc_any ra SP gp tp t0 t1 t2 s0 s1 text a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 F (call_pc direct) fc m).
Proof.
  intros ret sp img shadows arg positive path rep owned outside low high bytes pinned pre.
  pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & inv & _ & globals & _) _].
  apply GzErrNullA.implMDA_prefixE.
  destruct direct; cbn [call_pc];
    [destruct arg as [slot saved]; eapply GzCompPf2A.gzc_p1448A; [exact img|exact slot|exact saved|]
    |eapply GzCompPf2A.gzc_p1616A; [exact img|]].
  all: apply evtF_done; eapply (diagnose resv);
    first [exact (proj2 (proj2 pinned))|exact (proj1 pinned)|eassumption|apply unsigned_lit; lia|
      exact (proj1 positive)|reflexivity|discriminate|solve [unfold gz_s32; lia]|
      eapply GzipStrerrorMessageA.message; eassumption].
Qed.
End Call.
