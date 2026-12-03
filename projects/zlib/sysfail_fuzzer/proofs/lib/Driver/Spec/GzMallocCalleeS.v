(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzMallocCallee.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
   
  Variables (f_tramp_malloc TMALLOC_STACK_S : Z).

  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Definition malloc_t (d : DS) (e : Z) : DslZlibS.zt :=
    DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) (DslZlibS.zt_sys (DState.d_t d))) e.

   
  Definition malloc_res (n : Z) (d : DS) (LBL : list block) (r : option (Prog.blk * (Z -> Z))) (a : Z) (d' : DS)
      (LBL' : list block) (m' : mem) : Prop :=
    match r with
    | None =>
        a = 0 /\ LBL' = LBL
        /\ d' = DState.sd_alloc_n (DState.sd_t d (malloc_t d DslZlibS.ENOMEM)) (DslBytes.m32 (DState.d_alloc_n d + 1))
    | Some (b, _) =>
        b = Z.to_N (DState.d_alloc_n d)
        /\ exists (k : block) (junk : list byte),
             LBL' = k :: LBL /\ blk_addr k = a /\ blk_size k = n
             /\ d' = DState.sd_alloc_n
                       (DState.sd_t (DState.sd_blocks d ((b, (blk_id k, n)) :: DState.d_blocks d))
                          (malloc_t d (DslZlibS.zt_errno (DState.d_t d))))
                       (DslBytes.m32 (DState.d_alloc_n d + 1))
             /\ rw_cells psegsS m' a [CB (Z.to_nat n) junk]
    end.

   
   
   
  Definition malloc_spec_zS_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (n lo B : Z),
      bv_unsigned a0 = n -> 0 <= n < 2^32 ->
      cpre TMALLOC_STACK_S 1 m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZHooksS.gh_malloc hk n) d) st
        (fun res st' ms' => let '(r, d') := res in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (LBL' : list block) (a : Z),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 a) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                           s10 s11 t3' t4' t5' t6')
                      F' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ cpost sp tp LB LBL (fun _ => False) lo m st' d' m' LBL' fc' B
             /\ malloc_res n d LBL r a d' LBL' m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_tramp_malloc) fc None m (seg_rom psegsS)).
End GzMallocCallee.
