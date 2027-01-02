(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).



Definition GZCLOSE_STACK_S : Z := 20480.

Section GzClose.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variables (f_gzclose f_gzclose_r f_gzclose_w : Z).
   
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
   
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.

   
  Definition gzclose_r_z (g : gzst) : DS -> Monad.M PState (Z * DS) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzclose_r_m hk g).
  Definition gzclose_w_z (g : gzst) : DS -> Monad.M PState (Z * DS) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzclose_w_m hk g).
  Definition gzclose_z (g : gzst) : DS -> Monad.M PState (Z * DS) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g).

   
  Definition gzc_L (d : DS) (LBL : list block) : N -> option block := bmapS (DState.d_blocks d) LBL.

  

  Definition gzclose_post_s (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB LBL : list block) (lo : Z)
      (m : mem) (L : N -> option block) (p : Z) (g : gzst) (B : Z) : (Z * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '(r, d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
           (fun a => gzfp L p g a \/ gz_blks_fp L [gz_self g] a) lo m st' d'
           m' LBL' fc' B
       
      /\ (forall k, In k LBL -> In k LBL' \/ exists b, In b (gz_blks g) /\ L b = Some k).

   
  Definition gzclose_pre (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) : Prop :=
    GzCallP.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZCLOSE_STACK_S
      GzCloseM.GZCLOSE_TICKS_S m st d LB LBL ra sp tp fc lo B
    /\ gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) m (gzc_L d LBL) p g
    /\ gz_in_heap (gzc_L d LBL) g LBL.

  Definition gzclose_r_spec_s_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> gz_mode g = GZ_READ -> gzclose_pre m st d LB LBL p g ra sp tp fc lo B ->
      implM psegsS (gzclose_r_z g d) st
        (gzclose_post_s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo m (gzc_L d LBL) p g B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzclose_r) fc None m (seg_rom psegsS)).

  Definition gzclose_w_spec_s_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> gz_mode g = GZ_WRITE -> gzclose_pre m st d LB LBL p g ra sp tp fc lo B ->
      implM psegsS (gzclose_w_z g d) st
        (gzclose_post_s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo m (gzc_L d LBL) p g B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzclose_w) fc None m (seg_rom psegsS)).

   
  Definition gzclose_spec_s_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> gzclose_pre m st d LB LBL p g ra sp tp fc lo B ->
      implM psegsS (gzclose_z g d) st
        (gzclose_post_s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo m (gzc_L d LBL) p g B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzclose) fc None m (seg_rom psegsS)).

   
  Definition gzclose_null_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (a1 a2 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 : word) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (a1' a2' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m (seg_rom psegsS).
  Definition gzclose_null_spec_s_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem),
      bv_unsigned a0 = 0 ->
      evt psegsS (gzclose_null_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a1 a2 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzclose) fc None m (seg_rom psegsS)).

  

  Definition gzclose_r_mis_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 : word) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (a1' a2' a3' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m (seg_rom psegsS).
  Definition gzclose_r_mis_spec_s_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : N -> option block) (p : Z) (g : gzst),
      bv_unsigned a0 = p -> gz_mode g <> GZ_READ ->
      gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) m L p g ->
      evt psegsS (gzclose_r_mis_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzclose_r) fc None m (seg_rom psegsS)).

  

  Definition gzclose_w_mis_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 : word) (m : mem) (lo : Z) : machine_state -> Prop :=
    fun ms' => exists (a1' a2' : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegsS)
      /\ (forall a, 0 <= a < 2^64 -> ~ (bv_unsigned sp - 32 <= a < bv_unsigned sp) -> m' (wa a) = m (wa a))
      /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp).
  Definition gzclose_w_mis_spec_s_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : N -> option block) (p : Z) (g : gzst) (lo : Z),
      bv_unsigned a0 = p -> gz_mode g <> GZ_WRITE ->
      gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) m L p g ->
      mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
      (p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p) ->    
      evt psegsS (gzclose_w_mis_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzclose_w) fc None m (seg_rom psegsS)).
End GzClose.
