(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ITree Exec RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzPathS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC RMalloc_iface RMallocTree RMallocRep SchedRepSU ArmStmtSU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStrKeptRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzErrorCaseCSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section LiftD.
Context {rc : runConstT}.

Lemma gz_error_postD_of_C : forall (c : Monad.M PState (gzst * DS)) (st : PState) (ms : machine_state)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (LB LBL : list MallocBlocks.block) (lo B p : Z) (g : gzst) (L : N -> option MallocBlocks.block) (m : mem) (d : DS),
  implM psegsUS c st
    (GzOpenS.gz_error_postC psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel
       (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) SchedRepSU.sched_fpSU RMallocTree.rauxv_ok LibBlkMap.bmap
       GzRepsC.gz_defrepC GzRepsC.gz_infrepC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g L m d)
    ms ->
  implM psegsUS c st
    (GzOpenS.gz_error_postD psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel
       (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) SchedRepSU.sched_fpSU RMallocTree.rauxv_ok LibBlkMap.bmap
       GzRepsC.gz_defrepC GzRepsC.gz_infrepC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g L m d)
    ms.
Proof.
  intros c st ms ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g L m d H.
  eapply implM_mono; [exact H|]. intros res st' ms' HQ. exists F, fc. split; [intros; reflexivity| exact HQ].
Qed.
End LiftD.

Section CaseD.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  #[local] Abbreviation L0 d LBL := (LibBlkMap.bmap (DState.d_blocks d) LBL).
  Hypothesis STRLEN : strlen_spec_r2.strlen_spec_r2_stmt.

  Lemma gzerr_caseD_oom :
    forall (D : Z), 64 <= D ->
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (s : list Z) (lo B : Z) (str_out : Z -> Z -> Prop),
      gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
      DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d) = true ->
      bv_unsigned a0 = p -> (0 < p /\ p mod 8 = 0) -> bv_signed a1 = err -> gz_s32 err ->
      (GzCallP.cstr_at psegsUS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ Z.of_nat (length s) <= 40
       /\ exists slack : list byte, GzOpenS.msg_slack psegsUS m (bv_unsigned a2) s slack
            /\ GzStrKeptRoP.gz_str_kept_ro psegsUS AddrUS.d_fabsent SchedRepSU.sched_fpSU RMalloc_iface.rclient_addr
                 (LB ++ LBL) sp tp (bv_unsigned a2) (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
            /\ GzOpenS.msg_avoids_x (L0 d LBL) p g (bv_unsigned a2)
                 (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
            /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47) ->
      GzPathS.gz_path_ok g ->
      gzrep psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (L0 d LBL) p g ->
      gz_in_heap (L0 d LBL) g LBL ->
      @GzOpenS.cpre rc psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel
        (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtSU.prelro_cells0
        D GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (GzOpenS.gz_error_z g err (Some s) d) st
        (GzOpenS.gz_error_postD psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel
           (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) SchedRepSU.sched_fpSU RMallocTree.rauxv_ok LibBlkMap.bmap
           GzRepsC.gz_defrepC GzRepsC.gz_infrepC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g
           (L0 d LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom psegsUS)).
  Proof.
    intros D HD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g err s lo B str_out Em Hne AB Ha0 Hal Ha1 Herr (HCS & HQ0 & HS40 & slack & HMS & HKR & HAV & _)
           HPO Hrep Hheap Hpre.
    apply gz_error_postD_of_C.
    refine (GzErrorCaseCSU.gzerr_caseC_oom STRLEN D HD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
              s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g err s lo B str_out slack Em Hne AB Ha0 Hal Ha1 Herr HCS HQ0 HS40
              HMS HKR _ HPO Hrep Hheap Hpre).
    intros x Hx Hw. apply (HAV x Hx). unfold GzOpenS.gz_error_x. left. exact Hw.
  Qed.
End CaseD.
