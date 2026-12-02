(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Exec Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzBoundS GzRunFacts GzEAKeepLoad GzReadSkipNx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzLoopAccP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSkipWalkU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
Local Notation wz := (Z_to_bv 64).

 
Definition skl_m (n f : nat) (g : gzst) : GH -> SMG (Z * gzst) :=
  fun hk => GzReadM.gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
              (@GzReadFuel.rd_decomp StrError.strerror_m f) hk n f g.

Section SkipInv.
  Context {rc : runConstT}.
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
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  

  Variables (LB LBL0 : list block) (d0 : DS) (mp : mem) (p : Z) (g0 : gzst).
  Variables (ra sp gp tp s0 s1 : word) (lo B : Z) (f : nat) (DK TS : Z).

  #[local] Notation cpre := (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                               prelro0S).
  #[local] Notation repU := (GzReadP.rep psegsUS gz_defrep gz_infrep).
  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

  Definition spk : word := wz (bv_unsigned sp - 32).

   
  Definition skl_acc (st : PState) (d : DS) (m : mem) (LBL : list block) (fc : bv 32) (g : gzst) : Prop :=
    GzLoopAccP.acc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
      spk tp LB LBL0 lo B p GzReadP.no_buf mp d0 g0 st d m LBL fc g.

   
  Definition skl_cpre (st : PState) (d : DS) (m : mem) (LBL : list block) (fc : bv 32) : Prop :=
    forall (D T : Z) (ra2 : word), 0 <= D <= DK -> 0 <= T -> DState.d_alloc_n d + T < 2 ^ 31 ->
      bv_unsigned ra2 mod 2 = 0 -> cpre D T m st d LB LBL ra2 spk tp fc lo B.

   
  Definition skl_frame (m : mem) : Prop :=
    GzSkipWalkU.gsk_frame m sp ra s0 s1 /\ stk psegsUS m lo (bv_unsigned sp + -32) /\ mem_inv psegsUS m.

   
  Definition skl_hnd (m : mem) (d : DS) (LBL : list block) (g : gzst) : Prop :=
    repU m (Lof d LBL) p g /\ gz_in_heap (Lof d LBL) g (LB ++ LBL)
    /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
    /\ (gz_how g = COPY -> gz_avail_in g = 0) /\ GzEAKeepLoad.gz_ea g
    /\ GzBoundS.gz_lowU g /\ gz_pos g + gz_skip g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
    /\ GzReadPW2.rd_f2s g d
    /\ (gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0).

   
  Definition skl_mod (n : nat) (d : DS) (g : gzst) : Prop :=
    (exists l, GzReadSkipNx.skip_nx f n g (GzRunFacts.gs_app (ZHooksS.gs0 d) l))
    /\ (exists r gh', skl_m n f g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, gh')
          /\ DState.d_alloc_n d <= ZHooksS.gs_tick gh' /\ ZHooksS.gs_tick gh' + (TS - 6) <= DState.d_alloc_n d0 + TS).

   
  Definition skl_inv (n : nat) (st : PState) (d : DS) (m : mem) (LBL : list block) (fc : bv 32) (g : gzst) : Prop :=
    skl_acc st d m LBL fc g /\ skl_cpre st d m LBL fc /\ skl_frame m /\ skl_hnd m d LBL g /\ skl_mod n d g.

   
  Definition skl_ms (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) : machine_state :=
    MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz p) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       F (wz GzSkipWalkU.PC_GSK_LOOP) fc None m (seg_rom psegsUS).

  

  Definition skl_post (s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (r : (Z * gzst) * DS) (st' : PState) (ms' : machine_state)
      : Prop :=
    let '((rv, g'), d') := r in
    exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
           (m' : mem) (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz rv) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3' t4' t5' t6') F' (ret_pc ra) fc' None m' (seg_rom psegsUS)
      /\ skl_acc st' d' m' LBL' fc' g'
      /\ stk psegsUS m' lo (bv_unsigned sp)
      /\ gz_in_heap (Lof d' LBL') g' (LB ++ LBL') /\ GzReadPW2.rd_f2s g' d'
      /\ repU m' (Lof d' LBL') p g' /\ GzReadM.gz_rhinv g' /\ GzReadRun.gz_wq g' /\ GzReadRun.gz_ui g'
      /\ (gz_how g' = COPY -> gz_avail_in g' = 0) /\ GzReadRun.gz_msgok g' /\ GzReadRun.gz_rdWB g'.

  #[local] Notation cpost := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                rauxv_okS).

   

   
  Definition skl_more_stmt : Prop :=
    forall (n : nat) (st : PState) (d : DS) (m : mem) (LBL : list block) (fc : bv 32) (g : gzst)
           (Q : machine_state -> Prop) (F : bvmap 5 word)
           (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      skl_inv (S n) st d m LBL fc g -> gz_have g <> 0 -> gz_have g < gz_skip g ->
      (forall (m' : mem) (ra2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
         skl_inv n st d m' LBL fc (GzReadM.gz_skip_have_m g) ->
         evt psegsUS Q (skl_ms m' F fc ra2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)) ->
      evt psegsUS Q (skl_ms m F fc ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).

   
  Definition skl_done_stmt : Prop :=
    forall (n : nat) (st : PState) (d : DS) (m : mem) (LBL : list block) (fc : bv 32) (g : gzst) (F : bvmap 5 word)
           (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      skl_inv (S n) st d m LBL fc g -> gz_have g <> 0 -> 0 < gz_skip g <= gz_have g ->
      evt psegsUS (skl_post s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ((0, GzReadM.gz_skip_have_m g), d) st)
        (skl_ms m F fc ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).

  

  Definition skl_step_stmt : Prop :=
    forall (st : PState) (d : DS) (m : mem) (LBL : list block) (fc : bv 32) (g : gzst)
           (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (g' : gzst),
      skl_acc st d m LBL fc g -> skl_hnd m d LBL g ->
      cpost spk tp LB LBL (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.no_buf a) lo m st' d' m' LBL' fc' B ->
      GzCallP.gz_lkeep bmapS d d' LBL LBL' ->
      DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
      DState.d_alloc_n d <= DState.d_alloc_n d' ->
      GzReadPW2.blk_mkeep g g' (Lof d LBL) (Lof d' LBL') -> gz_in_heap (Lof d' LBL') g' (LB ++ LBL') ->
      gz_self g' = gz_self g ->
       
      (forall b, In b (gz_blks g') -> ~ In b (gz_blks g) -> DState.d_alloc_n d <= Z.of_N b) ->
       
      (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d') = Some e ->
         ZHooksD.blk_lookup x (DState.d_blocks d) = Some e \/ DState.d_alloc_n d <= Z.of_N x) ->
       
      (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
         ZHooksD.blk_lookup x (DState.d_blocks d') = Some e \/ (In x (gz_blks g) /\ x <> gz_self g)) ->
      skl_acc st' d' m' LBL' fc' g'
      /\ (skl_cpre st d m LBL fc -> skl_cpre st' d' m' LBL' fc').

   
  Definition skl_loop_stmt : Prop :=
    forall (n : nat) (st : PState) (d : DS) (m : mem) (LBL : list block) (fc : bv 32) (g : gzst) (F : bvmap 5 word)
           (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      skl_inv n st d m LBL fc g -> 0 < gz_skip g ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (skl_m n f g) d) st
        (skl_post s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
        (skl_ms m F fc ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
End SkipInv.
