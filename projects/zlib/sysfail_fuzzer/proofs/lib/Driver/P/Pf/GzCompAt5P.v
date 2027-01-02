(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzCallP GzRepsC GzCallConcP GzZrC0 GzZrC0b.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Notation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).

Section GzCompAt5P.
  Context {rc : runConstT}.

  Definition zcomp_at5_bufs (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (flush : Z) (ext : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = flush -> 0 <= flush <= 5 -> GzZrC0.ZWH m d LBL p g ->
      gz_size g <> 0 ->
      (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
         0 < a /\ bytes_at GzCallConcP.gzc_psegs m a (zbytes ext) /\ GzWrite_m.byte_list ext
         /\ gz_avail_in g <= Z.of_nat (length ext) /\ gz_avail_in g < 2^31 /\ a + gz_avail_in g < 2^63
         /\ GzCallP.gz_str_kept GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rclient (LB ++ LBL) sp tp a
              (Z.of_nat (length ext))
         /\ (forall x, a <= x < a + Z.of_nat (length ext) -> ~ gzfp (Lof d LBL) p g x)) ->
      ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
      GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
      implM GzCallConcP.gzc_psegs (GzWriteS.gz_comp_z g ext flush d) st
        (GzZrC0b.ZCPOST5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_comp) fc None m (seg_rom GzCallConcP.gzc_psegs)).
End GzCompAt5P.
