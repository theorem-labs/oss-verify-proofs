(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Step Cells Frame MState PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzRdOpsM LibBlkMapA GzStateBlkA GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzOpenSAU ArmStmtSAU GzRepsCAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipErrorResultAU
  GzipErrorCasesAU GzErrLitPfAU GzipInflateMessagesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipDiagnosticAU GzipMemErrorAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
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

Lemma report addr code message resv RNG m L st d LB LBL FK lo B p g
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) :
  bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = code -> bv_unsigned text = addr ->
  gz_s32 code -> addr <= SHB -> In (addr,message) GzipInflateMessagesAU.rows ->
  GzPathS.gz_path_ok g ->
  GzOpenSAU.repA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
  (forall x, GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x -> AddrAUS.img_hi <= x) ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
  cpre resv depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
  ImplA.implMDA RNG (GzOpenSAU.gz_error_zA resv g code (Some message) d) st
    (GzipErrorResultAU.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
      L RNG m d LB LBL FK p g code message lo B)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
Proof.
  intros ptr pos value at_text range low row path rep owned outside pin pre.
  assert (valid : (forall R m' d' blocks h, mem_inv psegsAUS m' -> GzCallInstSAU.gzc_glob_shzA m' ->
     rng R AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
     rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
     (forall x, GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d') blocks) p h x -> AddrAUS.img_hi <= x) ->
     GzipErrorCasesAU.gzerr_msg_okA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
       (GzCallInstSAU.gzc_aclientA AI) (fun _ _ => True) R m' LB blocks FK sp tp d' p h text (Some message))).
  {
    intros R m' d' blocks h inv (table & _) img sh away.
    destruct (GzipInflateMessagesAU.branch GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA
      GzCallInstSAU.gzc_sys_fpA GlobShzA.glob_shz_tabA (fun _ _ => True) GzErrLitPfAU.gz_str_out_ro_trueA
      GzipInflateMessagesAU.shadow R m' (GzCallInstSAU.gzc_aclientA AI) (GzCallAU.gz_blocksA LB blocks FK)
      sp tp addr message (LibBlkMapA.bmapA (DState.d_blocks d') blocks) p h
      row inv table img sh away) as (string & positive & length & slack & pad & kept & shadow & avoids & bound).
    destruct (GzipInflateMessagesAU.window m' _ _ table row) as [location window].
    assert (top : addr <= ATOP).
    { pose proof (@ATOP_lo rc).
      unfold SHB in *; lia. }
    unfold GzipErrorCasesAU.gzerr_msg_okA. rewrite at_text.
    refine (conj string (conj positive (conj top (conj length _)))).
    exists slack. exact (conj pad (conj kept (conj shadow (conj location (conj window (conj avoids bound)))))).
  }
  destruct (Z.eq_dec code Z_MEM_ERROR) as [oom|ordinary].
  - pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & inv & _ & globals & _ & _ & (_ & _ & img & sh) & _) _].
    exact (GzipMemErrorAU.error resv ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L RNG m st d LB LBL FK p g code (Some message) lo B
      oom ptr pos value range (valid RNG m d LBL g inv globals img sh outside) path rep owned (proj1 pin) pre).
  - eapply GzipDiagnosticAU.diagnose;assumption.
Qed.

Lemma report_literal addr code message resv RNG m L st d LB LBL FK lo B p g
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) :
  bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = code -> bv_unsigned text = addr ->
  gz_s32 code -> addr <= SHB -> In (addr,message) RoLitSAU.gz_ro_lits ->
  GzPathS.gz_path_ok g ->
  GzOpenSAU.repA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
  (forall x, GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x -> AddrAUS.img_hi <= x) ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
  cpre resv depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
  ImplA.implMDA RNG (GzOpenSAU.gz_error_zA resv g code (Some message) d) st
    (GzipErrorResultAU.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
      L RNG m d LB LBL FK p g code message lo B)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
Proof. intros. eapply report;try eassumption. now apply GzipInflateMessagesAU.literal. Qed.

Lemma diagnose_literal addr code message resv RNG m L st d LB LBL FK lo B p g
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) :
  bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = code -> bv_unsigned text = addr ->
  gz_s32 code -> code <> Z_MEM_ERROR -> addr <= SHB -> In (addr,message) RoLitSAU.gz_ro_lits ->
  GzPathS.gz_path_ok g ->
  GzOpenSAU.repA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
  (forall x, GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x -> AddrAUS.img_hi <= x) ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
  cpre resv depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
  ImplA.implMDA RNG (GzOpenSAU.gz_error_zA resv g code (Some message) d) st
    (GzipErrorResultAU.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
      L RNG m d LB LBL FK p g code message lo B)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
Proof. intros; eapply report_literal;eassumption. Qed.

End Call.
