(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC AddrPS GzZrC0 GzZrC1b GzDcW GzDcC
  GzDeflBridgeP GzReadFrameP GzDcY.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation DEFC := GzRepsC.gz_defrepC.
#[local] Abbreviation INFC := GzRepsC.gz_infrepC.
#[local] Notation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Lemma cells_cursor_split : forall g pa ma ia oa nx st' jk hw ef rs fn ni no ao no' ao' pad1 pad2 zr1 zr2,
  gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = firstn 29 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no' ao' pad1 pad2 zr1 zr2)
    ++ [c8 (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no); c4 (pick (gz_has_def g) (gz_avail_out g) ao)]
    ++ skipn 31 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no' ao' pad1 pad2 zr1 zr2).
Proof. intros. reflexivity. Qed.

 
Lemma cells_of_rep : forall (m : mem) L p g no ao,
  gzrep PS DEFC INFC m L p g -> gz_has_def g = false ->
  rw_cells PS m (p + 160) [C8 (wz no)] -> rw_cells PS m (p + 168) [C4 (wz ao)] ->
  exists (pa ma ia oa nx st' jk hw ef rs fn ni : Z) (pad1 pad2 zr1 zr2 : list byte),
    blk_is L (gz_self g) p 248
    /\ rw_cells PS m p (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
    /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat.
Proof.
  intros m L p g no ao Hrep HD C1 C2.
  destruct Hrep as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no' & ao' & q1 & q2 & q3 & q4 &
                    BI & Hc & L1 & L2 & L3 & L4 & _).
  exists pa, ma, ia, oa, nx, st', jk, hw, ef, rs, fn, ni, q1, q2, q3, q4.
  split; [exact BI|]. split; [|exact (conj L1 (conj L2 (conj L3 L4)))].
  rewrite (cells_cursor_split g pa ma ia oa nx st' jk hw ef rs fn ni no ao no' ao' q1 q2 q3 q4).
  rewrite (cells_cursor_split g pa ma ia oa nx st' jk hw ef rs fn ni no' ao' no' ao' q1 q2 q3 q4) in Hc.
  apply GzDeflBridgeP.rw_cells_split_d in Hc as (HP & HMS). apply GzDeflBridgeP.rw_cells_split_d in HMS as (_ & HS).
  replace (cells_size (firstn 29 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no' ao' q1 q2 q3 q4))) with 160%nat
    in HS by reflexivity.
  apply GzDeflBridgeP.rw_cells_app_d; [exact HP|]. apply GzDeflBridgeP.rw_cells_app_d.
  - replace (cells_size (firstn 29 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no' ao' q1 q2 q3 q4))) with 160%nat
      by reflexivity.
    unfold pick, c8, c4. rewrite HD.
    change ([Cells.C8 (Z_to_bv 64 no); Cells.C4 (Z_to_bv 64 ao)])
      with ([Cells.C8 (Z_to_bv 64 no)] ++ [Cells.C4 (Z_to_bv 64 ao)]).
    apply GzDeflBridgeP.rw_cells_app_d; [exact C1|].
    match goal with |- rw_cells _ _ ?A _ => replace A with (p + 168) by (cbn; lia) end.
    exact C2.
  - replace (cells_size (firstn 29 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no' ao' q1 q2 q3 q4))) with 160%nat
      by reflexivity.
    replace (cells_size [c8 (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no);
                         c4 (pick (gz_has_def g) (gz_avail_out g) ao)]) with 12%nat by reflexivity.
    replace (cells_size [c8 (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no');
                         c4 (pick (gz_has_def g) (gz_avail_out g) ao')]) with 12%nat in HS by reflexivity.
    exact HS.
Qed.

Section DcEntry.
  Context {rc : runConstT}.

  Lemma dentry : forall (Dz Tz : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc0 : bv 32) (lo B p : Z) (g : gzst) (no ao : Z) (P : machine_state -> Prop),
    GzZrC0.ZCPRE Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B -> 96 <= Dz -> 0 <= Tz ->
    0 < p -> p + 248 <= 2^47 ->
    gzrep PS DEFC INFC m0 (Lof d0 LBL0) p g -> gz_in_heap (Lof d0 LBL0) g (LB ++ LBL0) -> gz_has_def g = false ->
    rw_cells PS m0 (p + 160) [C8 (wz no)] -> rw_cells PS m0 (p + 168) [C4 (wz ao)] ->
    (forall (m1 : mem) (j : list byte),
       Frame.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 -> mem_inv PS m1 ->
       rw_cells PS m1 (bv_unsigned sp + -96)
         [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       (forall ra' : word, bv_unsigned ra' mod 2 = 0 ->
          GzZrC0.ZCPRE (Dz - 96) 0 m1 st0 d0 LB LBL0 ra' (wz (bv_unsigned sp + -96)) tp fc0 lo B) ->
       gzrep PS DEFC INFC m1 (Lof d0 LBL0) p g ->
       rw_cells PS m1 (p + 160) [C8 (wz no)] -> rw_cells PS m1 (p + 168) [C4 (wz ao)] ->
       P (MS (mkR ra (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz 0) (wz p) a1 a2 a3 a4 a5 a6 a7 (wz (p + 136))
                  (sx32 (wz ao)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6)
             F (wz (AddrPS.f_gz_decomp + 88)) fc0 None m1 (seg_rom PS))) ->
    evt PS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (wz AddrPS.f_gz_decomp) fc0 None m0 (seg_rom PS)).
  Proof.
    intros Dz Tz m0 st0 d0 LB LBL0 ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
      t5 t6 F fc0 lo B p g no ao P PRE HDz HTz Hp HPH REP HEAP HD CN CA HP.
    destruct (GzZrC1b.zcpre_mem Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE) as (MI0 & ST0 & Hlo).
    pose proof PRE as [DP XP]. destruct DP as (RH0 & _ & _ & _ & HSPB & _ & _ & _ & HAT & _).
    destruct XP as (_ & _ & _ & _ & HB47 & _ & _ & _ & HAL & HAT2 & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (SysStep.stk_lo_nonneg _ _ _ _ ST0) as LO0.
     
    assert (FPB : forall a, gzfp (Lof d0 LBL0) p g a -> 0 <= a /\ a + 1 <= ATOP).
    { intros a [Ha|(b & k & Hb & _ & Hk & Ha)].
      - destruct REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no' & ao' & q1 & q2 & q3 & q4 &
                         (k & Ek & Eka & Hks) & _).
        destruct HEAP as (_ & HIN & _).
        destruct (HIN (gz_self g) (or_introl eq_refl)) as (k' & Ek' & Hk'). rewrite Ek in Ek'. injection Ek' as <-.
        destruct (GzCallConcP.gzc_rheap_below st0 (LB ++ LBL0) m0 k RH0 Hk') as (B1 & B2 & B3). lia.
      - destruct HEAP as (_ & HIN & _).
        destruct (HIN b Hb) as (k' & Ek' & Hk'). rewrite Hk in Ek'. injection Ek' as <-.
        destruct (GzCallConcP.gzc_rheap_below st0 (LB ++ LBL0) m0 k RH0 Hk') as (B1 & B2 & B3). lia. }
    assert (SPB : p + 248 <= ATOP).
    { assert (H : gzfp (Lof d0 LBL0) p g (p + 247)) by (left; lia).
      destruct (FPB (p + 247) H). lia. }
    destruct (cells_of_rep m0 (Lof d0 LBL0) p g no ao REP HD CN CA)
      as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 & _ & Hc & L1 & L2 & L3 & L4).
    apply (GzDcW.decomp_entry ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc0
             m0 p g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo P Hp HPH Hc L1 L2 L3 L4 ST0 LO0);
      [lia | lia | lia | exact MI0 |].
    intros m1 j FR1 ST1 MU WM MI1 Hc1.
    assert (AGR : forall a, 0 <= a /\ a + 1 <= ATOP -> m1 (Mem.wa a) = m0 (Mem.wa a)).
    { intros a Ha. apply MU. cbn [outside]. rewrite GzDcY.wa_u by lia. split; [lia| exact I]. }
    unfold pick. rewrite HD.
    apply (HP m1 j MU WM MI1 FR1).
    - intros ra' Hra.
      exact (GzDcC.zpre_push96 Dz Tz (Dz - 96) 0 m0 m1 st0 d0 LB LBL0 ra ra' sp tp fc0 lo B PRE ltac:(lia) ltac:(lia) HTz
               ltac:(lia) Hra MU WM MI1 ST1).
    - apply (GzStateP.gzrep_agree PS DEFC INFC m0 m1 (Lof d0 LBL0) (Lof d0 LBL0) p g GzReadFrameP.gz_defrepC_heap_frame
               GzReadFrameP.gz_infrepC_heap_frame REP WM (fun b _ => eq_refl)).
      intros a Ha. exact (AGR a (FPB a Ha)).
    - apply (GzDcY.cells_eq_on m0 m1 (p + 160) _ CN). intros a Ha. cbn in Ha. apply AGR. lia.
    - apply (GzDcY.cells_eq_on m0 m1 (p + 168) _ CA). intros a Ha. cbn in Ha. apply AGR. lia.
  Qed.
End DcEntry.
