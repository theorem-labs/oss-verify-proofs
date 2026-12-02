(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Step Cells Frame MState PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzRdOpsM LibBlkMapA GzStateBlkA GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzOpenSA ArmStmtSA GzRepsCA GzStackDepthsSA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipErrorResultA
  GzErrorCaseStmtSA GzErrLitPfA GzipInflateMessagesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipDiagnosticA GzipMemErrorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RoLitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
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

Lemma report addr code message resv RNG m L st d LB LBL FK lo B p g
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) :
  bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = code -> bv_unsigned text = addr ->
  gz_s32 code -> addr <= SHB -> In (addr,message) GzipInflateMessagesA.rows ->
  GzPathS.gz_path_ok g ->
  GzOpenSA.repA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
  (forall x, GzOpenSA.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x -> AddrAS.img_hi <= x) ->
  GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
  cpre resv depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
  ImplA.implMDA RNG (GzOpenSA.gz_error_zA resv g code (Some message) d) st
    (GzipErrorResultA.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
      L RNG m d LB LBL FK p g code message lo B)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).
Proof.
  intros ptr pos value at_text range low row path rep owned outside pin pre.
  assert (valid : (forall R m' d' blocks h, mem_inv psegsAS m' -> GzCallInstSA.gzc_glob_shzA m' ->
     rng R AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
     rng R (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
     (forall x, GzOpenSA.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d') blocks) p h x -> AddrAS.img_hi <= x) ->
     GzErrorCaseStmtSA.gzerr_msg_okA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
       (GzCallInstSA.gzc_aclientA AI) (fun _ _ => True) R m' LB blocks FK sp tp d' p h text (Some message))).
  {
    intros R m' d' blocks h inv (table & _) img sh away.
    destruct (GzipInflateMessagesA.branch GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA
      GzCallInstSA.gzc_sys_fpA GlobShzA.glob_shz_tabA (fun _ _ => True) GzErrLitPfA.gz_str_out_ro_trueA
      GzipInflateMessagesA.shadow R m' (GzCallInstSA.gzc_aclientA AI) (GzCallA.gz_blocksA LB blocks FK)
      sp tp addr message (LibBlkMapA.bmapA (DState.d_blocks d') blocks) p h
      row inv table img sh away) as (string & positive & length & slack & pad & kept & shadow & avoids & bound).
    destruct (GzipInflateMessagesA.window m' _ _ table row) as [location window].
    assert (top : addr <= ATOP).
    { pose proof (@ATOP_lo rc).
      unfold SHB in *; lia. }
    unfold GzErrorCaseStmtSA.gzerr_msg_okA. rewrite at_text.
    refine (conj string (conj positive (conj top (conj length _)))).
    exists slack. exact (conj pad (conj kept (conj shadow (conj location (conj window (conj avoids bound)))))).
  }
  destruct (Z.eq_dec code Z_MEM_ERROR) as [oom|ordinary].
  - pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & inv & _ & globals & _ & _ & (_ & _ & img & sh) & _) _].
    exact (GzipMemErrorA.error resv ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L RNG m st d LB LBL FK p g code (Some message) lo B
      oom ptr pos value range (valid RNG m d LBL g inv globals img sh outside) path rep owned (proj1 pin) pre).
  - eapply GzipDiagnosticA.diagnose;assumption.
Qed.

Lemma report_literal addr code message resv RNG m L st d LB LBL FK lo B p g
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) :
  bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = code -> bv_unsigned text = addr ->
  gz_s32 code -> addr <= SHB -> In (addr,message) RoLitSA.gz_ro_lits ->
  GzPathS.gz_path_ok g ->
  GzOpenSA.repA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
  (forall x, GzOpenSA.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x -> AddrAS.img_hi <= x) ->
  GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
  cpre resv depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
  ImplA.implMDA RNG (GzOpenSA.gz_error_zA resv g code (Some message) d) st
    (GzipErrorResultA.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
      L RNG m d LB LBL FK p g code message lo B)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).
Proof. intros. eapply report;try eassumption. now apply GzipInflateMessagesA.literal. Qed.

Lemma diagnose_literal addr code message resv RNG m L st d LB LBL FK lo B p g
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) :
  bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = code -> bv_unsigned text = addr ->
  gz_s32 code -> code <> Z_MEM_ERROR -> addr <= SHB -> In (addr,message) RoLitSA.gz_ro_lits ->
  GzPathS.gz_path_ok g ->
  GzOpenSA.repA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
  (forall x, GzOpenSA.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x -> AddrAS.img_hi <= x) ->
  GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
  cpre resv depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
  ImplA.implMDA RNG (GzOpenSA.gz_error_zA resv g code (Some message) d) st
    (GzipErrorResultA.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
      L RNG m d LB LBL FK p g code message lo B)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).
Proof. intros; eapply report_literal;eassumption. Qed.

Lemma diagnose resv RNG m L st d LB LBL FK lo B p g
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) :
  bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = -3 -> bv_unsigned text = AddrAS.d_gzread____str__2 ->
  GzPathS.gz_path_ok g ->
  GzOpenSA.repA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
  (forall x, GzOpenSA.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x -> AddrAS.img_hi <= x) ->
  GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
  cpre resv depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
  ImplA.implMDA RNG (GzOpenSA.gz_error_zA resv g (-3) (Some GzRdOpsM.msg_ungetc_room) d) st
    (GzipErrorResultA.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
      L RNG m d LB LBL FK p g (-3) GzRdOpsM.msg_ungetc_room lo B)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).
Proof.
  intros. eapply diagnose_literal;first [eassumption|solve [unfold gz_s32;lia]|discriminate|apply Z.leb_le;reflexivity|idtac].
  unfold RoLitSA.gz_ro_lits. repeat first [left;reflexivity|right].
Qed.
End Call.
