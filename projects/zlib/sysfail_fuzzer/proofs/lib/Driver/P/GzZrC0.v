(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzWriteRun GzRunFacts
  GzRunS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzCallP GzRepsC GzCallConcP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_iface RMallocTree RMallocRep SchedRepS ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzZrC0.
  Context {rc : runConstT}.

   
  Definition ZWH : mem -> DS -> list block -> Z -> gzst -> Prop :=
    GzWriteS.gz_whandle GzCallConcP.gzc_psegs GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC.
  Definition ZCPRE (D T : Z) :=
    @GzCallP.gz_call_pre rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_lbl_rel
      GzCallConcP.gzc_sched_rep GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 D T.
  Definition ZWPOST :=
    GzWriteS.gz_w_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok ZWH.
  Definition ZCPOST :=
    GzWriteS.gz_c_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC.

   
  Definition zinit_at (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> ZWH m d LBL p g -> gz_size g = 0 ->
      ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
      implM GzCallConcP.gzc_psegs (GzWriteS.gz_init_z g d) st
        (ZWPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_init) fc None m (seg_rom GzCallConcP.gzc_psegs)).

   
  Definition zcomp_at (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (flush : Z) (ext : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = flush -> 0 <= flush <= 5 -> ZWH m d LBL p g ->
      (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
         bytes_at GzCallConcP.gzc_psegs m a (zbytes ext) /\ gz_avail_in g <= Z.of_nat (length ext)
         /\ GzCallP.gz_str_kept GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rclient (LB ++ LBL) sp tp a
              (Z.of_nat (length ext))
         /\ (forall x, a <= x < a + Z.of_nat (length ext) -> ~ gzfp (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL) p g x)) ->
      ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
      ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
      implM GzCallConcP.gzc_psegs (GzWriteS.gz_comp_z g ext flush d) st
        (ZCPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_comp) fc None m (seg_rom GzCallConcP.gzc_psegs)).

   
  Definition zzero_at (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> ZWH m d LBL p g -> 0 < gz_skip g ->
      ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
      implM GzCallConcP.gzc_psegs (GzWriteS.gz_zero_z g d) st
        (ZWPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_zero) fc None m (seg_rom GzCallConcP.gzc_psegs)).

   
  Lemma zinit_at_placed :
    @GzWriteS.gz_init_stmtP rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC
    <-> zinit_at GzWriteS.GZINIT_STACK_S GzWriteS.GZINIT_TICKS_S.
  Proof. split; intros H; exact H. Qed.
  Lemma zzero_at_placed :
    @GzWriteS.gz_zero_stmtP rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC
    <-> zzero_at GzWriteS.GZZERO_STACK_S GzWriteS.GZZERO_TICKS_S.
  Proof. split; intros H; exact H. Qed.
End GzZrC0.

 
 
Definition cr (g g' : gzst) : Prop :=
  gz_self g' = gz_self g /\ gz_size g' = gz_size g /\ gz_want g' = gz_want g /\ gz_in g' = gz_in g
  /\ gz_skip g' = gz_skip g /\ gz_direct g' = gz_direct g
  /\ 0 <= gz_avail_in g' <= gz_avail_in g /\ (gz_avail_in g = 0 -> gz_next_in g' = gz_next_in g)
  /\ (gz_s32 (gz_err g) -> gz_s32 (gz_err g'))
  /\ gz_pos g' = gz_pos g /\ gz_have g' = gz_have g.
Definition cm_rel (g : gzst) (own : list N) (r : Z * gzst) (kept : list N) : Prop :=
  GzWriteRun.gz_wokw (snd r) /\ Permutation (gz_blks (snd r)) kept /\ cr g (snd r)
  /\ ((fst r = 0 /\ kept = own) \/ (fst r = -1 /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1)).
Definition ntz (r : Z * gzst) : Z := if fst r =? -1 then 1 else 0.

 
Definition CNZ_stmt : Prop :=
  forall g flush own, GzWriteRun.gz_wokw g -> 0 <= flush <= 5 -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
    GzRunFacts.gz_runLd ntz 1 ZHooksD.G0
      (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush) own (cm_rel g own).



Definition F2_stmt : Prop :=
  forall g gh a gh', GzWriteRun.gz_wokw g -> gz_size g <> 0 -> gz_next_in g = GpBuf 0 -> 0 < gz_avail_in g ->
    gz_comp_m (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0)) StrError.strerror_m g
      ZW_NO_FLUSH gh = Prog.MRet (a, gh') ->
    fst a = 0 -> gz_avail_in (snd a) = 0.
