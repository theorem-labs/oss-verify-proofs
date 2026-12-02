(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Step Cells Frame MState PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError LibBlkMapA GzStateBlkA GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzOpenSAU ArmStmtSAU GzRepsCAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU GzCompPf3AU GzErrNullAU GzipRuntimePinAU
  GzipErrorResultAU GzipStrerrorMessageAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipDiagnosticAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Call.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation cpre resv := (@GzOpenSAU.cpreA rc (AMalloc_iface.AHEAP AI)
  GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
  GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)).
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.

Definition combine := @GzipDiagnosticAU.combine rc.

Lemma diagnose resv RNG m L st d LB LBL FK lo B p g e
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) :
  bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = -1 ->
  GzPathS.gz_path_ok g ->
  GzOpenSAU.repA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
  (forall x, GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x -> AddrAUS.img_hi <= x) ->
  AddrAUS.d_errmsgstr <= bv_unsigned text ->
  bv_unsigned text + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr ->
  bytes_at psegsAUS m (bv_unsigned text) (map (Z_to_bv 8) (StrError.strerror_m e ++ [0])) ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
  cpre resv depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
  ImplA.implMDA RNG (GzOpenSAU.gz_error_zA resv g (-1) (Some (StrError.strerror_m e)) d) st
    (GzipErrorResultAU.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
      L RNG m d LB LBL FK p g (-1) (StrError.strerror_m e) lo B)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
Proof.
  intros ptr pos code path rep owned outside low high bytes pin pre.
  pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & inv & _) _].
  destruct (RoLitSAU.strerror_ro_lit e (bv_unsigned text) m inv low high bytes) as (_ & persistent & _).
  eapply GzipDiagnosticAU.diagnose; first [eassumption|solve [unfold gz_s32; lia]|discriminate|idtac].
  intros R m' d' blocks h inv' globals img sh away.
  eapply GzipStrerrorMessageAU.message; first [eassumption|exact (persistent m' inv')].
Qed.

Local Notation frame := 272.
Definition return_pc (direct : bool) := if direct then GzCompPf3AU.GZC_1568 else GzCompPf3AU.GZC_1732.
Definition call_pc (direct : bool) := if direct then GzCompPf3AU.GZC_1548 else GzCompPf3AU.GZC_1712.

Lemma report resv (direct : bool) RNG m L st d LB LBL FK lo B p g e SP
    (ra gp tp t0 t1 t2 s0 s1 text a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) :
  let ret := wz (return_pc direct) in let sp := wz (SP-frame) in
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
  (if direct then rng RNG (SP-144) 8 /\ rw_cells psegsAUS m (SP-144) [C8 (wz p)] else bv_unsigned s0 = p) ->
  0 < p < 2^64 ->
  GzPathS.gz_path_ok g ->
  GzOpenSAU.repA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
  (forall x, GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x -> AddrAUS.img_hi <= x) ->
  AddrAUS.d_errmsgstr <= bv_unsigned text ->
  bv_unsigned text + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr ->
  bytes_at psegsAUS m (bv_unsigned text) (map (Z_to_bv 8) (StrError.strerror_m e ++ [0])) ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
  cpre resv GzStackDepthsSA.GZERROR_STACK_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ret sp tp fc lo B ->
  ImplA.implMDA RNG (GzOpenSAU.gz_error_zA resv g (-1) (Some (StrError.strerror_m e)) d) st
    (GzipErrorResultAU.result ret sp gp tp s0 s1 s2 s3 s4 (wz (-1)) s6 s7 s8 s9 s10 s11 F fc
      L RNG m d LB LBL FK p g (-1) (StrError.strerror_m e) lo B)
    (GzCompPfAU.gzc_any ra SP gp tp t0 t1 t2 s0 s1 text a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 F (call_pc direct) fc m).
Proof.
  intros ret sp img shadows arg positive path rep owned outside low high bytes pinned pre.
  pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & inv & _ & globals & _) _].
  apply GzErrNullAU.implMDA_prefixEAU.
  destruct direct; cbn [call_pc];
    [destruct arg as [slot saved]; eapply GzCompPf3AU.gzc_p1548AU; [exact img|exact slot|exact saved|]
    |eapply GzCompPf3AU.gzc_p1712AU; [exact img|]].
  all: apply evtF_done; eapply (diagnose resv);
    first [exact (proj2 (proj2 pinned))|exact (proj1 pinned)|eassumption|apply unsigned_lit; lia|
      exact (proj1 positive)|reflexivity|discriminate|solve [unfold gz_s32; lia]|
      eapply GzipStrerrorMessageAU.message; eassumption].
Qed.
End Call.
