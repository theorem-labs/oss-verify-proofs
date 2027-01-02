(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzReadP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzRdSFuel GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmt2DP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzReadPW2.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variables f_gz_decomp f_gz_read f_gzread : Z.
  Variables GZDECOMP_DEPTH_S GZREAD_DEPTH_S GZREADX_DEPTH_S : Z.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation wz := GzReadP.wz.
  #[local] Abbreviation rd_contractB :=
    (GzReadP.rd_contractB (rc:=rc) psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
       bmapS gz_defrep gz_infrep).
  #[local] Abbreviation rd_hpost := (GzReadP.rd_hpost psegsS gz_defrep gz_infrep).
  #[local] Abbreviation buf_pre := (GzReadP.buf_pre psegsS SYS_B sched_fp).
  #[local] Abbreviation buf_bytes := (GzReadP.buf_bytes psegsS).
  #[local] Abbreviation rep_hn := (GzReadP.rep_hn psegsS gz_defrep gz_infrep).
  #[local] Abbreviation rep := (GzReadP.rep psegsS gz_defrep gz_infrep).
  #[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
  #[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

   
  Definition rdo_contractBK {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop)
      (xpre : mem -> (N -> option block) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option block) -> mem -> (N -> option block) -> Prop) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      @GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
        ra sp tp fc lo B ->
      rep m (bmapS (DState.d_blocks d) LBL) p g ->
      GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> xpre m (bmapS (DState.d_blocks d) LBL) tp ->
      (forall a, W a -> (a < bv_unsigned sp - D \/ bv_unsigned sp <= a) /\ a < B) ->
      (forall a, W a -> rclientS (LB ++ LBL) (bv_unsigned sp) a) ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st
        (fun r st' ms' => let '(res, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (LBL' : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (rv res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8
                           s9 s10 s11 t3' t4' t5' t6')
                      F' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
                  (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ W a) lo m st' d' m' LBL' fc' B
             /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
             /\ Q res m (bmapS (DState.d_blocks d) LBL) m' (bmapS (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsS)).
   
  Definition rd_contractBK {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (a1 a2 : word) (hpre : gzst -> Prop) (xpre : mem -> (N -> option block) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> (N -> option block) -> mem -> (N -> option block) -> Prop) : Prop :=
    rdo_contractBK D TICKS fentry model rv p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      hpre xpre W (fun res _ L m' L' => Q res L m' L').
   
  Lemma rdo_contractBK_B : forall {A} D TICKS fentry (model : GH -> SMG A) rv p g args hpre xpre W Q,
    rdo_contractBK D TICKS fentry model rv p g args hpre xpre W Q ->
    GzReadP.rdo_contractB (rc:=rc) psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
      bmapS gz_defrep gz_infrep D TICKS fentry model rv p g args hpre xpre W Q.
  Proof using Type.
    intros A D TICKS fentry model rv p g args hpre xpre W Q H. unfold GzReadP.rdo_contractB.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      lo B HA HP HR HH Hh Hx HW HC.
    eapply implM_mono;
      [exact (H d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc lo B HA HP HR HH Hh Hx HW HC)|].
    intros [res d'] st' ms'
      (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL' & E & P & _ & Q').
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m', LBL'.
    exact (conj E (conj P Q')).
  Qed.

   
  Definition blk_mkeep (g g' : gzst) (L L' : N -> option block) : Prop :=
    forall b0, In b0 (gz_blks g) -> In b0 (gz_blks g') -> L' b0 = L b0.

  

  Definition rd_f2 (g : gzst) (d : DS) : Prop :=
    SysState.desc_of (DslZlibS.zt_sys (DState.d_t d)) (gz_fd g) <> None ->
    SysState.s_size (DslZlibS.zt_sys (DState.d_t d)) <= GzReadM.GZ_RD_FILE_MAX.
   
  Definition rd_f2s (g : gzst) (d : DS) : Prop := rd_f2 g d /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))
     
    /\ - 2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31.

  

   
  Definition GZDECOMP_TICKS_W : Z := 4.
  Lemma GZDECOMP_TICKS_W_ok : GzReadP.GZDECOMP_TICKS_S + ZiStmt2DP.ZI2_TICKS <= GZDECOMP_TICKS_W.
  Proof. vm_compute. discriminate. Qed.
  Definition GZFETCH_TICKS_W : Z := 9.
  Lemma GZFETCH_TICKS_W_ok : GzReadP.GZFETCH_TICKS_S + Z.max GzReadP.GZLOOK_TICKS_S GZDECOMP_TICKS_W <= GZFETCH_TICKS_W.
  Proof. vm_compute. discriminate. Qed.
  Definition GZREAD_TICKS_W : Z := 17.
  Lemma GZREAD_TICKS_W_ok :
    GzReadP.GZREAD_TICKS_S + Z.max GZFETCH_TICKS_W (Z.max GZDECOMP_TICKS_W GzOpenS.GZERROR_TICKS) <= GZREAD_TICKS_W.
  Proof. vm_compute. discriminate. Qed.
   
  Definition GZREADX_TICKS_W : Z := 18.
  Lemma GZREADX_TICKS_W_ok :
    GzOpenS.GZERROR_TICKS + GZREAD_TICKS_W <= GZREADX_TICKS_W
    /\ GzReadP.GZREADX_TICKS_S + GzOpenS.GZERROR_TICKS <= GZREADX_TICKS_W.
  Proof. split; vm_compute; discriminate. Qed.

   
  Definition rdo_contractBKD {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop) (dpre : DS -> Prop)
      (xpre : mem -> (N -> option block) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option block) -> mem -> (N -> option block) -> Prop) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      @GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
        ra sp tp fc lo B ->
      rep m (bmapS (DState.d_blocks d) LBL) p g ->
      GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> dpre d -> xpre m (bmapS (DState.d_blocks d) LBL) tp ->
      (forall a, W a -> (a < bv_unsigned sp - D \/ bv_unsigned sp <= a) /\ a < B) ->
      (forall a, W a -> rclientS (LB ++ LBL) (bv_unsigned sp) a) ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st
        (fun r st' ms' => let '(res, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (LBL' : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (rv res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8
                           s9 s10 s11 t3' t4' t5' t6')
                      F' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
                  (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ W a) lo m st' d' m' LBL' fc' B
             /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
             /\ Q res m (bmapS (DState.d_blocks d) LBL) m' (bmapS (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsS)).
   
  Definition rd_contractBKD {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (a1 a2 : word) (hpre : gzst -> Prop) (dpre : DS -> Prop) (xpre : mem -> (N -> option block) -> word -> Prop)
      (W : Z -> Prop) (Q : A -> (N -> option block) -> mem -> (N -> option block) -> Prop) : Prop :=
    rdo_contractBKD D TICKS fentry model rv p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      hpre dpre xpre W (fun res _ L m' L' => Q res L m' L').
   
  Lemma rdo_contractBK_BKD : forall {A} D TICKS fentry (model : GH -> SMG A) rv p g args hpre dpre xpre W Q,
    rdo_contractBK D TICKS fentry model rv p g args hpre xpre W Q ->
    rdo_contractBKD D TICKS fentry model rv p g args hpre dpre xpre W Q.
  Proof using Type.
    intros A D TICKS fentry model rv p g args hpre dpre xpre W Q H. unfold rdo_contractBKD.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      lo B HA HP HR HH Hh _ Hx HW HC.
    exact (H d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc lo B HA HP HR HH Hh Hx HW HC).
  Qed.

  

  Definition rdo_contractBKDH {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop) (dpre : DS -> Prop)
      (xpre : mem -> (N -> option block) -> word -> Prop) (W : Z -> Prop) (gres : A -> gzst) (dpost : A -> DS -> Prop)
      (Q : A -> mem -> (N -> option block) -> mem -> (N -> option block) -> Prop) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      @GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
        ra sp tp fc lo B ->
      rep m (bmapS (DState.d_blocks d) LBL) p g ->
      GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> dpre d -> xpre m (bmapS (DState.d_blocks d) LBL) tp ->
      (forall a, W a -> (a < bv_unsigned sp - D \/ bv_unsigned sp <= a) /\ a < B) ->
      (forall a, W a -> rclientS (LB ++ LBL) (bv_unsigned sp) a) ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st
        (fun r st' ms' => let '(res, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (LBL' : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (rv res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8
                           s9 s10 s11 t3' t4' t5' t6')
                      F' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
                  (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ W a) lo m st' d' m' LBL' fc' B
             /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
             /\ GzStateP.gz_in_heap (bmapS (DState.d_blocks d') LBL') (gres res) (LB ++ LBL')
             /\ dpost res d'
             /\ Q res m (bmapS (DState.d_blocks d) LBL) m' (bmapS (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsS)).
   
  Definition rd_contractBKDH {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (a1 a2 : word) (hpre : gzst -> Prop) (dpre : DS -> Prop) (xpre : mem -> (N -> option block) -> word -> Prop)
      (W : Z -> Prop) (gres : A -> gzst) (dpost : A -> DS -> Prop)
      (Q : A -> (N -> option block) -> mem -> (N -> option block) -> Prop) : Prop :=
    rdo_contractBKDH D TICKS fentry model rv p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      hpre dpre xpre W gres dpost (fun res _ L m' L' => Q res L m' L').
   
  Lemma rdo_contractBKDH_BKD : forall {A} D TICKS fentry (model : GH -> SMG A) rv p g args hpre dpre xpre W gres dpost Q,
    rdo_contractBKDH D TICKS fentry model rv p g args hpre dpre xpre W gres dpost Q ->
    rdo_contractBKD D TICKS fentry model rv p g args hpre dpre xpre W Q.
  Proof using Type.
    intros A D TICKS fentry model rv p g args hpre dpre xpre W gres dpost Q H. unfold rdo_contractBKD.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      lo B HA HP HR HH Hh Hd Hx HW HC.
    eapply implM_mono;
      [exact (H d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc lo B HA HP HR HH Hh Hd Hx HW HC)|].
    intros [res d'] st' ms'
      (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL' & E & P & K
       & _ & _ & Q').
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m', LBL'.
    exact (conj E (conj P (conj K Q'))).
  Qed.

  

  Definition rdo_contractBKDB {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop) (dpre : DS -> Prop)
      (xpre : mem -> (N -> option block) -> word -> Prop) (W : Z -> Prop) (gres : A -> gzst)
      (Q : A -> mem -> (N -> option block) -> mem -> (N -> option block) -> Prop) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      @GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
        ra sp tp fc lo B ->
      rep m (bmapS (DState.d_blocks d) LBL) p g ->
      GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> dpre d -> xpre m (bmapS (DState.d_blocks d) LBL) tp ->
      (forall a, W a -> (a < bv_unsigned sp - D \/ bv_unsigned sp <= a) /\ a < B) ->
      (forall a, W a -> rclientS (LB ++ LBL) (bv_unsigned sp) a) ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st
        (fun r st' ms' => let '(res, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (LBL' : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (rv res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8
                           s9 s10 s11 t3' t4' t5' t6')
                      F' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
                  (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ W a) lo m st' d' m' LBL' fc' B
             /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
             /\ GzStateP.gz_in_heap (bmapS (DState.d_blocks d') LBL') (gres res) LBL'
             /\ GzCallP.gz_bkeep d d' LBL (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a)
             /\ Q res m (bmapS (DState.d_blocks d) LBL) m' (bmapS (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsS)).
   
  Definition rd_contractBKDB {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (a1 a2 : word) (hpre : gzst -> Prop) (dpre : DS -> Prop) (xpre : mem -> (N -> option block) -> word -> Prop)
      (W : Z -> Prop) (gres : A -> gzst) (Q : A -> (N -> option block) -> mem -> (N -> option block) -> Prop) : Prop :=
    rdo_contractBKDB D TICKS fentry model rv p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      hpre dpre xpre W gres (fun res _ L m' L' => Q res L m' L').
   
  Lemma rdo_contractBKDB_BKD : forall {A} D TICKS fentry (model : GH -> SMG A) rv p g args hpre dpre xpre W gres Q,
    rdo_contractBKDB D TICKS fentry model rv p g args hpre dpre xpre W gres Q ->
    rdo_contractBKD D TICKS fentry model rv p g args hpre dpre xpre W Q.
  Proof using Type.
    intros A D TICKS fentry model rv p g args hpre dpre xpre W gres Q H. unfold rdo_contractBKD.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      lo B HA HP HR HH Hh Hd Hx HW HC.
    eapply implM_mono;
      [exact (H d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc lo B HA HP HR HH Hh Hd Hx HW HC)|].
    intros [res d'] st' ms'
      (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL' & E & P & K
       & _ & _ & Q').
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m', LBL'.
    exact (conj E (conj P (conj K Q'))).
  Qed.

   
  Definition rd_hpostW2 {A : Type} (gres : A -> gzst) (p : Z) : A -> mem -> (N -> option block) -> Prop :=
    fun res m' L' => rd_hpost gres p res m' L' /\ GzReadRun.gz_wq (gres res) /\ GzReadRun.gz_ui (gres res)
      /\ (GzStateS.gz_how (gres res) = GzStateS.COPY -> GzStateS.gz_avail_in (gres res) = 0).

  

  Definition rep_hnW (m : mem) (L : N -> option block) (p : Z) (g : gzst) (h nx : Z) : Prop :=
    exists m0, rep m0 L p (gz_set_have 0 g) /\ rw_cells psegsS m p [C4 (wz h)] /\ rw_cells psegsS m (p + 8) [C8 (wz nx)]
      /\ (forall x : word, ~ (p <= bv_unsigned x < p + 4 \/ p + 8 <= bv_unsigned x < p + 16) -> m x = m0 x).

  Definition gz_decomp_user_stmtPW2 : Prop :=
    forall p g a1 a2 b n, 0 < n -> n < 2 ^ 32 -> 0 <= n <= GzReadM.GZ_RD_LEN_MAX ->
      forall f : nat, (GzReadM.GZ_RD_FUEL <= f)%nat ->
      rd_contractBKDH GZDECOMP_DEPTH_S GZDECOMP_TICKS_W f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzReadM.gz_rinv g /\ gz_how g = GZIP /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g)
        (rd_f2s g)
        (fun m L tp => rw_cells psegsS m (p + 160) [C8 (wz b)] /\ rw_cells psegsS m (p + 168) [C4 (wz n)]
           /\ buf_pre p g b n m L tp
           /\ (forall a, b <= a < b + n -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
           /\ (forall m1 m2 : mem, prelro0S m1 -> (forall x : word, ~ GzReadP.in_buf b n (bv_unsigned x) -> m2 x = m1 x)
                 -> prelro0S m2))
        (GzReadP.in_buf b n)
        (fun r => snd r) (fun r d' => rd_f2s (snd r) d')
        (fun r L m' L' => let '(_, bytes, g') := r in
            
           rep_hnW m' L' p g' (Z.of_nat (length bytes)) b /\ GzReadM.gz_rhinv (gz_set_have 0 g')
           /\ GzReadRun.gz_wq g' /\ GzReadRun.gz_ui g'
           /\ gz_have g' = Z.of_nat (length bytes) /\ buf_bytes b bytes m'
           /\ (GzStateS.gz_how g' = GzStateS.COPY -> GzStateS.gz_avail_in g' = 0)
           /\ blk_mkeep g g' L L'
           /\ GzReadRun.gz_msgok g' /\ GzReadRun.gz_rdWB g'
            
           /\ (exists junk, rw_cells psegsS m' b [CB (Z.to_nat n) junk])).

  Definition gz_read_stmtPW2 : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 = len -> 0 <= len <= GzReadM.GZ_RD_LEN_MAX ->
      forall f sf : nat, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      rd_contractBKDB GZREAD_DEPTH_S GZREAD_TICKS_W f_gz_read
        (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f sf f len g)
        (fun r => Z.of_nat (length (fst r))) p g a1 a2
        (fun g => GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ GzBoundS.gz_bndU g
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0))
        (rd_f2s g)
        (fun m L tp => buf_pre p g b len m L tp
           /\ (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)) /\ 0 < b
           /\ (forall m1 m2 : mem, prelro0S m1 -> (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> m2 x = m1 x)
                 -> prelro0S m2))
        (GzReadP.in_buf b len) (fun r => snd r)
        (fun r L m' L' => rd_hpostW2 snd p r m' L' /\ buf_bytes b (fst r) m' /\ blk_mkeep g (snd r) L L'
           /\ (exists junk, rw_cells psegsS m' b [CB (Z.to_nat len) junk]) /\ Z.of_nat (length (fst r)) <= len).

  Definition gzread_stmtPW2 : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> 0 <= len <= GzReadM.GZ_RD_LEN_MAX ->
      forall f sf : nat, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      rd_contractBKDB GZREADX_DEPTH_S GZREADX_TICKS_W f_gzread
        (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f sf f len g)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ GzBoundS.gz_bndU g
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0))
        (rd_f2s g)
        (fun m L tp => buf_pre p g b len m L tp
           /\ (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)) /\ 0 < b
           /\ (forall m1 m2 : mem, prelro0S m1 -> (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> m2 x = m1 x)
                 -> prelro0S m2))
        (GzReadP.in_buf b len) (fun r => snd r)
        (fun r L m' L' => let '(_, bytes, g') := r in
           rd_hpostW2 (fun _ => g') p r m' L' /\ buf_bytes b bytes m' /\ blk_mkeep g g' L L'
           /\ (exists junk, rw_cells psegsS m' b [CB (Z.to_nat len) junk])).
End GzReadPW2.
