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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMallocTree RMallocRep SchedRepSU ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzZrC0U.
  Context {rc : runConstT}.

   
  Definition ZWH : mem -> DS -> list block -> Z -> gzst -> Prop :=
    GzWriteS.gz_whandle GzCallConcU.gzc_psegsU GzCallConcU.gzc_bmapU U.GzRepsC.gz_defrepC U.GzRepsC.gz_infrepC.
  Definition ZCPRE (D T : Z) :=
    @GzCallP.gz_call_pre rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U D T.
  Definition ZWPOST :=
    GzWriteS.gz_w_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU ZWH.
  Definition ZCPOST :=
    GzWriteS.gz_c_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU U.GzRepsC.gz_defrepC U.GzRepsC.gz_infrepC.

   
  Definition zinit_at (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> ZWH m d LBL p g -> gz_size g = 0 ->
      ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
      implM GzCallConcU.gzc_psegsU (GzWriteS.gz_init_z g d) st
        (ZWPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_init) fc None m (seg_rom GzCallConcU.gzc_psegsU)).

   
  Definition zcomp_at (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (flush : Z) (ext : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = flush -> 0 <= flush <= 5 -> ZWH m d LBL p g ->
      (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
         bytes_at GzCallConcU.gzc_psegsU m a (zbytes ext) /\ gz_avail_in g <= Z.of_nat (length ext)
         /\ GzCallP.gz_str_kept GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rclientU (LB ++ LBL) sp tp a
              (Z.of_nat (length ext))
         /\ (forall x, a <= x < a + Z.of_nat (length ext) -> ~ gzfp (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL) p g x)) ->
      ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
      ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
      implM GzCallConcU.gzc_psegsU (GzWriteS.gz_comp_z g ext flush d) st
        (ZCPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_comp) fc None m (seg_rom GzCallConcU.gzc_psegsU)).

   
  Definition zzero_at (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> ZWH m d LBL p g -> 0 < gz_skip g ->
      ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
      implM GzCallConcU.gzc_psegsU (GzWriteS.gz_zero_z g d) st
        (ZWPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_zero) fc None m (seg_rom GzCallConcU.gzc_psegsU)).

End GzZrC0U.

 
 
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
