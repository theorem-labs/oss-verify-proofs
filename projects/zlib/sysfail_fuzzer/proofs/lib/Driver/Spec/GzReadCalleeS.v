(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateSync InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzCloseCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition ZSTRM_SIZE_R : Z := 112.
Definition GZ_WBITS_R : Z := 31.

Section GzReadCallee.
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
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variables (f_inflateInit2_ f_inflateReset f_memcpy a_zversion : Z).
  Variables (IINIT2_STACK_S IRESET_STACK_S MEMCPY_STACK_S IINIT2_TICKS_S : Z).

  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

  

  Definition granted_post (T : Z) (d d' : DS) (LBL LBL' : list block) (G : list N) : Prop :=
    NoDup G
    /\ DState.d_alloc_n d <= DState.d_alloc_n d' <= DState.d_alloc_n d + T
    /\ (forall b, In b G -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d'
                            /\ ZHooksD.blk_lookup b (DState.d_blocks d) = None
                            /\ exists k, bmapS (DState.d_blocks d') LBL' b = Some k /\ In k LBL')
    /\ (forall x, ~ In x G -> ZHooksD.blk_lookup x (DState.d_blocks d') = ZHooksD.blk_lookup x (DState.d_blocks d))
    /\ (forall k, In k LBL -> In k LBL')
    /\ (forall x k, bmapS (DState.d_blocks d) LBL x = Some k -> bmapS (DState.d_blocks d') LBL' x = Some k)
    /\ DState.d_sched32 d' = DState.d_sched32 d /\ DState.d_cfg d' = DState.d_cfg d.

   
  Definition callee_postR {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB LBL : list block)
      (lo B : Z) (m : mem) (X : Z -> Prop) (rv : A -> Z)
      (R : A -> DS -> list block -> mem -> Prop) : (A * DS) -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (rv res)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B
      /\ R res d' LBL' m'.

   
  Definition strm_in_listed (d : DS) (LBL : list block) (pv : Z) (ids : list N) : Prop :=
    exists k, In k LBL /\ blk_addr k <= pv /\ pv + ZSTRM_SIZE_R <= blk_addr k + blk_size k
              /\ forall b, In b ids -> bmapS (DState.d_blocks d) LBL b <> Some k.

   
   
   
  Definition iinit2_gz_spec_zS_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (pv : Z)
           (junk1 junk2 : list byte) (lo B : Z),
      bv_unsigned a0 = pv -> bv_unsigned a1 = GZ_WBITS_R -> bv_unsigned a2 = a_zversion ->
      bv_unsigned a3 = ZSTRM_SIZE_R ->
       
      rw_cells psegsS m pv [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 52 junk1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
                           C8 (Z_to_bv 64 0); CB 24 junk2] ->
      pv mod 8 = 0 -> strm_in_listed d LBL pv [] ->
      cpre IINIT2_STACK_S IINIT2_TICKS_S m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z hk)
                                  (ZIface.mkZCall [] 0 ZIface.zstrm0) GZ_WBITS_R) d) st
        (callee_postR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B m
           (fun a => pv + 12 <= a < pv + ZSTRM_SIZE_R) (fun res => ZIface.zr_rc (snd res))
           (fun res d' LBL' m' => let '(os, zr) := res in
              exists G, granted_post IINIT2_TICKS_S d d' LBL LBL' G
              /\ - 2 ^ 31 <= ZIface.zr_rc zr < 2 ^ 31
              /\ match os with
                 | Some s => ZIface.zr_rc zr = ZIface.Z_OK /\ Permutation G (gz_inf_blks s)
                             /\ gz_infrep m' (bmapS (DState.d_blocks d') LBL') pv (ZIface.zr_strm zr) s
                             /\ InflateState.is_head s = 0
                 | None => ZIface.zr_rc zr = ZIface.Z_MEM_ERROR /\ G = []
                 end))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_inflateInit2_) fc None m (seg_rom psegsS)).

   
   
   
  Definition ireset_gz_spec_zS_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (pv : Z)
           (z : ZIface.zstrm) (s : InflateState.inflate_state) (lo B : Z),
      bv_unsigned a0 = pv ->
      gz_infrep m (bmapS (DState.d_blocks d) LBL) pv z s ->
      InflateCarReq.CARq s -> InflateCarReq.CARw s ->
      GzCloseCalleeS.ids_listed bmapS d LBL (gz_inf_blks s) ->
      strm_in_listed d LBL pv (gz_inf_blks s) ->
      cpre IRESET_STACK_S 0 m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => InflateSync.inflateResetH_m (ZHooksS.gh_z hk) s z) d) st
        (callee_postR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B m
           (fun a => (pv <= a < pv + ZSTRM_SIZE_R) \/ gz_blks_fp (bmapS (DState.d_blocks d) LBL) (gz_inf_blks s) a)
           (fun res => snd res)
           (fun res d' LBL' m' => let '(sz, _) := res in let '(s', z') := sz in
              exists fr, fr = match InflateState.is_window_blk s, InflateState.is_window_blk s' with
                              | Some bw, None => [bw] | _, _ => [] end
              /\ GzCloseCalleeS.freed_post bmapS d d' LBL LBL' fr
              /\ Permutation (gz_inf_blks s) (fr ++ gz_inf_blks s')
              /\ gz_infrep m' (bmapS (DState.d_blocks d') LBL') pv z' s'
              /\ InflateCarReq.CARq s'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_inflateReset) fc None m (seg_rom psegsS)).

   
   
   
  Definition memcpy_gz_spec_S_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
           (bs junk : list byte) (lo B : Z),
      bytes_at psegsS m (bv_unsigned a1) bs -> length bs = Z.to_nat (bv_unsigned a2) ->
      rw_cells psegsS m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
      (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1) ->
      GzCallP.gz_str_kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) (bv_unsigned a2) ->
      cpre MEMCPY_STACK_S 0 m st d LB LBL ra sp tp fc lo B ->
      evt psegsS
        (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
           ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0 a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3' t4' t5' t6')
                    F (ret_pc ra) fc None m' (seg_rom psegsS)
           /\ cpost sp tp LB LBL (fun a => bv_unsigned a0 <= a < bv_unsigned a0 + bv_unsigned a2) lo m st d m' LBL fc B
           /\ rw_cells psegsS m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) bs])
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_memcpy) fc None m (seg_rom psegsS)).
End GzReadCallee.
