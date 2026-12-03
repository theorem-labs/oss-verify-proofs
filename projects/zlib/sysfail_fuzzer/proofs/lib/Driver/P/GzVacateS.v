(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS StrError GzWrite_m GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt GzCallP GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzVacate.
  Context {rc : runConstT}.

  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

   
  Definition GZVACATE_STACK_S : Z := 16 + GZCOMP_STACK_S.
  Definition GZVACATE_TICKS_S : Z := GZCOMP_TICKS_S.

  Definition gz_vacate_z (g : gzst) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzPrintf_m.vacate_x hk g).

   
  Definition gz_vacate_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB LBL : list block) (lo B p : Z)
      (m : mem) (g : gzst) (d : DS) : (Z * gzst) * DS -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '((r, g'), d') := res in
      gz_w_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
        (fun m1 d1 LBL1 p1 g1 =>
           gz_whandle_c psegsS bmapS gz_defrep gz_infrep m1 d1 LBL1 p1 g1
           /\ gz_bufkeep (Lof d LBL) (Lof d1 LBL1) g g1
           /\ gz_avail_in g1 <= gz_avail_in g
           /\ (r = 0 -> gz_whandle psegsS bmapS gz_defrep gz_infrep m1 d1 LBL1 p1 g1)
           /\ (r <> 0 -> r = 1 /\ gz_next_in g1 = GpBuf 0 /\ gz_size g1 < gz_avail_in g1))
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d ((r, g'), d') st' ms'.

   
  Definition gz_vacate_stmtP : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> gz_whandle_c psegsS bmapS gz_defrep gz_infrep m d LBL p g -> gz_size g <> 0 ->
      (forall a, gz_next_in g = GpAt a -> a = 0 /\ gz_avail_in g = 0) ->
      gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZVACATE_STACK_S GZVACATE_TICKS_S
        m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gz_vacate_z g d) st
        (gz_vacate_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_vacate) fc None m (seg_rom psegsS)).
End GzVacate.
