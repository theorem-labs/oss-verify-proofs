(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Exec Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzErrorRun GzReadM
  GzReadFuel GzReadRun GzRunFacts GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzDpostSeqP GzBmapLawsP GzRheapRoP GzOpenS ZliftSKitP GzStateRebuildP GzReadSkipW TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzWriteDSU GzOpenSU RoLitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Port Require RehostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSkipWalkU GzReadBridgeU GzErrorNullU GzAvailPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation wz := (Z_to_bv 64).



Lemma eof_have : forall g, gz_have (GzReadLoopDS.eofres g) = gz_have g. Proof. reflexivity. Qed.
Lemma eof_next : forall g, gz_next (GzReadLoopDS.eofres g) = gz_next g. Proof. reflexivity. Qed.
Lemma eof_pos : forall g, gz_pos (GzReadLoopDS.eofres g) = gz_pos g. Proof. reflexivity. Qed.
Lemma eof_skip : forall g, gz_skip (GzReadLoopDS.eofres g) = 0. Proof. reflexivity. Qed.
Lemma eof_past : forall g, gz_past (GzReadLoopDS.eofres g) = 1. Proof. reflexivity. Qed.
Lemma eof_strm : forall g, gz_strm (GzReadLoopDS.eofres g) = gz_strm g. Proof. reflexivity. Qed.
Lemma eof_mode : forall g, gz_mode (GzReadLoopDS.eofres g) = gz_mode g. Proof. reflexivity. Qed.
Lemma eof_fd : forall g, gz_fd (GzReadLoopDS.eofres g) = gz_fd g. Proof. reflexivity. Qed.
Lemma eof_size : forall g, gz_size (GzReadLoopDS.eofres g) = gz_size g. Proof. reflexivity. Qed.
Lemma eof_want : forall g, gz_want (GzReadLoopDS.eofres g) = gz_want g. Proof. reflexivity. Qed.
Lemma eof_direct : forall g, gz_direct (GzReadLoopDS.eofres g) = gz_direct g. Proof. reflexivity. Qed.
Lemma eof_junk : forall g, gz_junk (GzReadLoopDS.eofres g) = gz_junk g. Proof. reflexivity. Qed.
Lemma eof_how : forall g, gz_how (GzReadLoopDS.eofres g) = gz_how g. Proof. reflexivity. Qed.
Lemma eof_again : forall g, gz_again (GzReadLoopDS.eofres g) = gz_again g. Proof. reflexivity. Qed.
Lemma eof_start : forall g, gz_start (GzReadLoopDS.eofres g) = gz_start g. Proof. reflexivity. Qed.
Lemma eof_eof : forall g, gz_eof (GzReadLoopDS.eofres g) = gz_eof g. Proof. reflexivity. Qed.
Lemma eof_level : forall g, gz_level (GzReadLoopDS.eofres g) = gz_level g. Proof. reflexivity. Qed.
Lemma eof_strategy : forall g, gz_strategy (GzReadLoopDS.eofres g) = gz_strategy g. Proof. reflexivity. Qed.
Lemma eof_err : forall g, gz_err (GzReadLoopDS.eofres g) = gz_err g. Proof. reflexivity. Qed.
Lemma eof_next_in : forall g, gz_next_in (GzReadLoopDS.eofres g) = gz_next_in g. Proof. reflexivity. Qed.
Lemma eof_avail_in : forall g, gz_avail_in (GzReadLoopDS.eofres g) = gz_avail_in g. Proof. reflexivity. Qed.
Lemma eof_next_out : forall g, gz_next_out (GzReadLoopDS.eofres g) = gz_next_out g. Proof. reflexivity. Qed.
Lemma eof_avail_out : forall g, gz_avail_out (GzReadLoopDS.eofres g) = gz_avail_out g. Proof. reflexivity. Qed.
Lemma eof_in : forall g, gz_in (GzReadLoopDS.eofres g) = gz_in g. Proof. reflexivity. Qed.
Lemma eof_out : forall g, gz_out (GzReadLoopDS.eofres g) = gz_out g. Proof. reflexivity. Qed.
Lemma eof_msg : forall g, gz_msg (GzReadLoopDS.eofres g) = gz_msg g. Proof. reflexivity. Qed.
Lemma eof_path : forall g, gz_path (GzReadLoopDS.eofres g) = gz_path g. Proof. reflexivity. Qed.
Lemma eof_path_blk : forall g, gz_path_blk (GzReadLoopDS.eofres g) = gz_path_blk g. Proof. reflexivity. Qed.
Lemma eof_self : forall g, gz_self (GzReadLoopDS.eofres g) = gz_self g. Proof. reflexivity. Qed.
Lemma eof_reset : forall g, gz_reset (GzReadLoopDS.eofres g) = gz_reset g. Proof. reflexivity. Qed.
Lemma eof_finish : forall g, gz_finish (GzReadLoopDS.eofres g) = gz_finish g. Proof. reflexivity. Qed.
Lemma eof_blks : forall g, gz_blks (GzReadLoopDS.eofres g) = gz_blks g. Proof. reflexivity. Qed.
Lemma eof_owned : forall g, gz_owned (GzReadLoopDS.eofres g) = gz_owned g. Proof. reflexivity. Qed.
Ltac eof_rw := rewrite ?eof_have, ?eof_next, ?eof_pos, ?eof_skip, ?eof_past, ?eof_strm, ?eof_mode, ?eof_fd, ?eof_size,
  ?eof_want, ?eof_direct, ?eof_junk, ?eof_how, ?eof_again, ?eof_start, ?eof_eof, ?eof_level, ?eof_strategy, ?eof_err,
  ?eof_next_in, ?eof_avail_in, ?eof_next_out, ?eof_avail_out, ?eof_in, ?eof_out, ?eof_msg, ?eof_path, ?eof_path_blk,
  ?eof_self, ?eof_reset, ?eof_finish.



Lemma eof_list_gen : forall g' g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  GzStateP.gz_rd g = true -> gz_have g = 0 ->
  gz_have g' = gz_have g -> gz_next g' = gz_next g -> gz_pos g' = gz_pos g -> gz_mode g' = gz_mode g ->
  gz_fd g' = gz_fd g -> gz_size g' = gz_size g -> gz_want g' = gz_want g -> gz_direct g' = gz_direct g ->
  gz_junk g' = gz_junk g -> gz_how g' = gz_how g -> gz_again g' = gz_again g -> gz_start g' = gz_start g ->
  gz_eof g' = gz_eof g -> gz_past g' = 1 -> gz_level g' = gz_level g -> gz_strategy g' = gz_strategy g ->
  gz_skip g' = 0 -> gz_err g' = gz_err g -> gz_next_in g' = gz_next_in g -> gz_avail_in g' = gz_avail_in g ->
  gz_next_out g' = gz_next_out g -> gz_avail_out g' = gz_avail_out g -> gz_strm g' = gz_strm g ->
  gz_in g' = gz_in g -> gz_out g' = gz_out g ->
  GzStateP.gz_cells g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = [GzStateP.c4 0; CB 4 pad1; GzStateP.c8 nx; GzStateP.c8 (gz_pos g);
     GzStateP.c4 (gz_mode g); GzStateP.c4 (gz_fd g); GzStateP.c8 pa; GzStateP.c4 (gz_size g); GzStateP.c4 (gz_want g);
     GzStateP.c8 ia; GzStateP.c8 oa; GzStateP.c4 (gz_direct g); GzStateP.c4 (gz_junk g); GzStateP.c4 (gz_how g);
     GzStateP.c4 (gz_again g); GzStateP.c8 (gz_start g); GzStateP.c4 (gz_eof g); GzStateP.c4 1;
     GzStateP.c4 (gz_level g); GzStateP.c4 (gz_strategy g); GzStateP.c4 rs; GzStateP.c4 fn;
     GzStateP.c8 0; GzStateP.c4 (gz_err g); CB 4 pad2; GzStateP.c8 ma]
    ++ GzReadBridgeU.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)) (gz_avail_in g)
         (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
         (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2.
Proof.
  intros g' g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 RD H0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12
    E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25.
  unfold GzStateP.gz_cells, GzReadBridgeU.zs_cur, GzStateP.gz_next_live, GzStateP.gz_rd, GzStateP.gz_has_def,
    GzStateP.gz_bufs.
  rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14, ?E15, ?E16, ?E17, ?E18, ?E19, ?E20,
    ?E21, ?E22, ?E23, ?E24, ?E25.
  rewrite H0. unfold GzStateP.gz_rd in RD. rewrite RD. unfold GzStateP.pick. cbn [negb app].
  reflexivity.
Qed.

 
Lemma eof_list : forall g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  GzStateP.gz_rd g = true -> gz_have g = 0 ->
  GzStateP.gz_cells (GzReadLoopDS.eofres g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = [GzStateP.c4 0; CB 4 pad1; GzStateP.c8 nx; GzStateP.c8 (gz_pos g);
     GzStateP.c4 (gz_mode g); GzStateP.c4 (gz_fd g); GzStateP.c8 pa; GzStateP.c4 (gz_size g); GzStateP.c4 (gz_want g);
     GzStateP.c8 ia; GzStateP.c8 oa; GzStateP.c4 (gz_direct g); GzStateP.c4 (gz_junk g); GzStateP.c4 (gz_how g);
     GzStateP.c4 (gz_again g); GzStateP.c8 (gz_start g); GzStateP.c4 (gz_eof g); GzStateP.c4 1;
     GzStateP.c4 (gz_level g); GzStateP.c4 (gz_strategy g); GzStateP.c4 rs; GzStateP.c4 fn;
     GzStateP.c8 0; GzStateP.c4 (gz_err g); CB 4 pad2; GzStateP.c8 ma]
    ++ GzReadBridgeU.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)) (gz_avail_in g)
         (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
         (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2.
Proof.
  intros g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 RD H0.
  exact (eof_list_gen (GzReadLoopDS.eofres g) g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 RD H0
           (eof_have g) (eof_next g) (eof_pos g) (eof_mode g) (eof_fd g) (eof_size g) (eof_want g) (eof_direct g)
           (eof_junk g) (eof_how g) (eof_again g) (eof_start g) (eof_eof g) (eof_past g) (eof_level g) (eof_strategy g)
           (eof_skip g) (eof_err g) (eof_next_in g) (eof_avail_in g) (eof_next_out g) (eof_avail_out g) (eof_strm g)
           (eof_in g) (eof_out g)).
Qed.

 
Lemma eof_cells : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  GzStateP.gz_rd g = true -> gz_have g = 0 -> length pad1 = 4%nat -> length pad2 = 4%nat ->
  rw_cells psegsUS m p
    (RehostTac.gz_head 0 nx (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g) (gz_how g)
       (gz_start g) (gz_eof g) 1 (gz_level g) (gz_strategy g) rs 0 0 (gz_err g) ma
       (GzReadBridgeU.pad0_of pad1 (gz_junk g) (gz_again g) pad2) (le4 (wz fn))) ->
  rw_cells psegsUS m (p + 136)
    (GzReadBridgeU.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)) (gz_avail_in g)
       (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
       (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2) ->
  rw_cells psegsUS m p
    (GzStateP.gz_cells (GzReadLoopDS.eofres g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 RD H0 L1 L2 H1 H2.
  pose proof (GzReadBridgeU.gz_cells_unview m p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (gz_junk g) (gz_again g) fn
                pad1 pad2 _ L1 L2 H1 H2) as H.
  rewrite (eof_list g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 RD H0). exact H.
Qed.

 
Lemma eof_bytes : forall g, gz_bytes_ok g -> gz_bytes_ok (GzReadLoopDS.eofres g).
Proof. intros g H. unfold gz_bytes_ok in *. rewrite eof_path, eof_msg, eof_in, eof_out. exact H. Qed.

Lemma eof_ranges : forall g, gz_ranges g -> gz_ranges (GzReadLoopDS.eofres g).
Proof.
  intros g R. unfold gz_ranges, gz_posbound in *. eof_rw.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19
                 & R20 & R21 & R22 & (P1 & P2) & P3).
  refine (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11 (conj R12
           (conj _ (conj R14 (conj R15 (conj R16 (conj R17 (conj _ (conj R19 (conj R20 (conj R21
           (conj (eof_bytes g R22) _)))))))))))))))))))))).
  - unfold gz_s32. lia.
  - unfold gz_s64. lia.
  - lia.
Qed.

Section EofRep.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.

  

  Lemma eof_rep : forall (m m' : mem) L p g (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    GzStateP.gzrep psegsUS gz_defrep gz_infrep m L p g ->
    GzStateP.gzrest psegsUS gz_defrep gz_infrep m L p g pa ma ia oa ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    GzStateP.gz_rd g = true -> gz_have g = 0 ->
    Frame.wmono psegsUS m m' ->
    (forall a, (p <= a < p + 248 \/ GzStateP.gz_blks_fp L (GzStateP.gz_owned g) a) -> ~ GzStateP.gz_state_w p a ->
       m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' p
      (RehostTac.gz_head 0 nx (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g) (gz_how g)
         (gz_start g) (gz_eof g) 1 (gz_level g) (gz_strategy g) rs 0 0 (gz_err g) ma
         (GzReadBridgeU.pad0_of pad1 (gz_junk g) (gz_again g) pad2) (le4 (wz fn))) ->
    rw_cells psegsUS m' (p + 136)
      (GzReadBridgeU.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))
         (gz_avail_in g) (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
         (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2) ->
    GzStateP.gzrep psegsUS gz_defrep gz_infrep m' L p (GzReadLoopDS.eofres g).
  Proof using FDH FIH.
    intros m m' L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep Hrest L1 L2 L3 L4 RD H0 WM AG C1 C2.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3 & q4
                       & _ & _ & _ & _ & _ & _ & Hrg & _ & Hbf & Hmd & _).
    pose proof (eof_cells m' p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 RD H0 L1 L2 C1 C2) as C.
    assert (SB : GzStateRebuildP.gz_same_blocks g (GzReadLoopDS.eofres g)).
    { unfold GzStateRebuildP.gz_same_blocks. eof_rw. repeat split; try reflexivity. left. reflexivity. }
    assert (RS : GzStateP.gzrest psegsUS gz_defrep gz_infrep m L p (GzReadLoopDS.eofres g) pa ma ia oa).
    { apply (GzStateP.gzrest_rewin_out psegsUS gz_defrep gz_infrep m L p g _ pa ma ia oa Hrest); eof_rw;
        try reflexivity.
      unfold GzStateP.gz_win_in, gz_out_live. eof_rw. rewrite H0. unfold GzStateP.gz_rd in RD. rewrite RD.
      left. reflexivity. }
    apply (GzStateRebuildP.gzrep_rebuild psegsUS gz_defrep gz_infrep m m' L p g _ pa ma ia oa nx
             st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep SB RS (eof_ranges g Hrg)); eof_rw; try assumption.
  Qed.
End EofRep.

 
Lemma eof_zs_cur_head : forall (m : mem) (A ni ai no ao : Z) (zr1 zr2 : list byte),
  length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m A (GzReadBridgeU.zs_cur ni ai no ao zr1 zr2) ->
  rw_cells psegsUS m A (RehostTac.zs_head ni ai (bv_unsigned (le_bytes_to_word (skipn 4 zr1))) no ao
                          (bv_unsigned (le_bytes_to_word (firstn 8 (skipn 4 zr2)))) (firstn 4 zr1) (firstn 4 zr2)).
Proof.
  intros m A ni ai no ao zr1 zr2 L1 L2 H.
  assert (K1 : length (skipn 4 zr1) = 8%nat) by (rewrite length_skipn; lia).
  assert (K2 : length (firstn 8 (skipn 4 zr2)) = 8%nat) by (rewrite length_firstn, length_skipn; lia).
  assert (H' : rw_cells psegsUS m A
                 (RehostTac.zs_head ni ai (bv_unsigned (le_bytes_to_word (skipn 4 zr1))) no ao
                    (bv_unsigned (le_bytes_to_word (firstn 8 (skipn 4 zr2)))) (firstn 4 zr1) (firstn 4 zr2)
                  ++ [CB 64 (skipn 12 zr2)])).
  { apply (GzAvailPfU.rw_cells_rebytes m A _ _ H).
    - unfold RehostTac.zs_head. cbn [app cells_wf cell_wf]. rewrite !length_firstn, !length_skipn, L1, L2. cbn. repeat split.
    - unfold RehostTac.zs_head, GzReadBridgeU.zs_cur, GzStateP.c8, GzStateP.c4. cbn [app cells_bytes cbytes].
      rewrite !Z_to_bv_bv_unsigned, (GzAvailPfU.avail_le8_inv _ K1), (GzAvailPfU.avail_le8_inv _ K2).
      rewrite !app_nil_r. symmetry.
      rewrite <- (firstn_skipn 4 zr1) at 1. rewrite <- (firstn_skipn 4 zr2) at 1.
      rewrite <- (firstn_skipn 8 (skipn 4 zr2)) at 1. rewrite skipn_skipn. cbn [Nat.add].
      rewrite <- ?app_assoc. reflexivity. }
  exact (proj1 (GzAvailPfU.rw_cells_split2 m A _ _ H')).
Qed.

 
Lemma eof_view : forall gz_defrep gz_infrep (m : mem) L p g,
  GzStateP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GzStateP.gz_rd g = true ->
  exists (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    GzStateP.gzrest psegsUS gz_defrep gz_infrep m L p g pa ma ia oa
    /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat
    /\ rw_cells psegsUS m p
         (RehostTac.gz_head (gz_have g) (if GzStateP.gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_mode g)
            (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g) (gz_eof g) (gz_past g)
            (gz_level g) (gz_strategy g) rs (gz_skip g) 0 (gz_err g) ma
            (GzReadBridgeU.pad0_of pad1 (gz_junk g) (gz_again g) pad2) (le4 (wz fn)))
    /\ rw_cells psegsUS m (p + 136)
         (GzReadBridgeU.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))
            (gz_avail_in g) (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
            (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2).
Proof.
  intros gz_defrep gz_infrep m L p g Hrep RD.
  destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & _ & Hc & L1 & L2 & L3 & L4 & _ & Hrest & _ & _ & _).
  destruct (GzReadBridgeU.gz_cells_view m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
    as [H1 H2].
  unfold GzReadBridgeU.rd_head, GzStateP.pick in H1. rewrite RD in H1. cbn [negb] in H1.
  exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
  exact (conj Hrest (conj L1 (conj L2 (conj L3 (conj L4 (conj H1 H2)))))).
Qed.

 
Lemma eof_cells_above : forall (m m' : mem) (p q A : Z) (cs : list cell),
  Frame.munch [(p, q)] m m' -> Frame.wmono psegsUS m m' -> rw_cells psegsUS m A cs -> q <= A ->
  rw_cells psegsUS m' A cs.
Proof.
  intros m m' p q A cs MU WM H HA.
  pose proof (rw_cells_bound psegsUS _ _ _ H) as [B0 B1].
  apply (GzStateP.rw_cells_agree psegsUS m m' A cs H WM).
  intros a Ha. apply MU. hnf. split; [| exact I].
  rewrite wa_unsigned by lia. lia.
Qed.

 
Lemma eof_f2s_move : forall (g g' : gzst) (d d' : DS),
  gz_fd g' = gz_fd g -> DslZlibS.zt_sys (DState.d_t d') = DslZlibS.zt_sys (DState.d_t d) ->
  (- 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d) < 2 ^ 31 -> - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d') < 2 ^ 31) ->
  GzReadPW2.rd_f2s g d -> GzReadPW2.rd_f2s g' d'.
Proof.
  intros g g' d d' EF ES ER H. unfold GzReadPW2.rd_f2s, GzReadPW2.rd_f2 in *. rewrite EF, ES. tauto.
Qed.



Lemma eof_grd_u : bv_unsigned (wz GzSkipWalkU.GRD_MSG_EOF) = AddrUS.a_gz_skip_1.
Proof. vm_compute. reflexivity. Qed.

Lemma eof_lit : RoLitU.ro_lit AddrUS.a_gz_skip_1 GzReadM.msg_unexpected_eof.
Proof.
  apply RoLitU.gz_ro_lits_ok. unfold RoLitU.gz_ro_lits. cbn [In]. right. right. right. left. reflexivity.
Qed.

 
Definition eof_slack : list byte :=
  match image_bytes psegsUS (AddrUS.a_gz_skip_1 + 23) 7 with Some sl => sl | None => [] end.

Lemma eof_slack_ro : ro_bytes psegsUS (AddrUS.a_gz_skip_1 + 23) eof_slack /\ length eof_slack = 7%nat.
Proof. split; [apply ro_bytes_b_sound; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.

Lemma eof_addr_range : 0 < AddrUS.a_gz_skip_1 < 2 ^ 40.
Proof. split; vm_compute; reflexivity. Qed.

Section EofMsg.
  Variable sched_fp : Z -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.

  Lemma eof_msg_facts : forall (LBs : list block) (sp tp : word) (L : N -> option block) (p : Z) (g : gzst) (m : mem),
    mem_inv psegsUS m ->
    (forall x, GzOpenS.gz_error_x L p g x -> Mem.ro_addr psegsUS (Z_to_bv 64 x) = false) ->
    GzOpenS.cstr psegsUS (fun _ _ => True) m (bv_unsigned (wz GzSkipWalkU.GRD_MSG_EOF)) GzReadM.msg_unexpected_eof
    /\ 0 < bv_unsigned (wz GzSkipWalkU.GRD_MSG_EOF) /\ Z.of_nat (length GzReadM.msg_unexpected_eof) <= 40
    /\ exists slack : list byte,
         GzOpenS.msg_slack psegsUS m (bv_unsigned (wz GzSkipWalkU.GRD_MSG_EOF)) GzReadM.msg_unexpected_eof slack
         /\ GzOpenS.kept_ro psegsUS AddrUS.d_fabsent sched_fp rclientS LBs sp tp (bv_unsigned (wz GzSkipWalkU.GRD_MSG_EOF))
              (Z.of_nat (length GzReadM.msg_unexpected_eof) + 1 + Z.of_nat (length slack))
         /\ GzOpenS.msg_avoids_x L p g (bv_unsigned (wz GzSkipWalkU.GRD_MSG_EOF))
              (Z.of_nat (length GzReadM.msg_unexpected_eof) + 1 + Z.of_nat (length slack))
         /\ bv_unsigned (wz GzSkipWalkU.GRD_MSG_EOF) + Z.of_nat (length GzReadM.msg_unexpected_eof) + 1
            + Z.of_nat (length slack) <= 2 ^ 47.
  Proof.
    intros LBs sp tp L p g m MI NX. rewrite eof_grd_u.
    destruct eof_lit as (RO & BY & FB). pose proof eof_addr_range as AR.
    assert (LN : length GzReadM.msg_unexpected_eof = 22%nat) by reflexivity.
    split.
    { unfold GzOpenS.cstr, GzCallP.cstr_at. split; [exact (BY m MI)|]. split; [exact FB| exact I]. }
    split; [lia|]. split; [rewrite LN; lia|].
    destruct eof_slack_ro as (SR & SL).
    exists eof_slack. rewrite SL, LN.
    split.
    { unfold GzOpenS.msg_slack. rewrite LN, SL. split.
      - replace (AddrUS.a_gz_skip_1 + Z.of_nat 22 + 1) with (AddrUS.a_gz_skip_1 + 23) by lia.
        apply (Mem.ro_bytes_at psegsUS m _ eof_slack MI); [lia| rewrite SL; lia| exact SR].
      - pose proof (Z.mod_pos_bound (- (AddrUS.a_gz_skip_1 + Z.of_nat 22 + 1)) 8 ltac:(lia)). lia. }
    split.
    { unfold GzOpenS.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right. apply RO. rewrite LN. lia. }
    split.
    { unfold GzOpenS.msg_avoids_x. intros x Hx GX. pose proof (NX x GX) as F.
      rewrite (RO x) in F by (rewrite LN; lia). discriminate F. }
    lia.
  Qed.
End EofMsg.



Lemma eof_err_h_errno : forall garb (g : gzst) err msg (gh : ZHooksS.zgS) (a : gzst) (gh' : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh = Prog.MRet (a, gh') ->
  - 2 ^ 31 <= ZHooksS.gs_errno gh < 2 ^ 31 -> - 2 ^ 31 <= ZHooksS.gs_errno gh' < 2 ^ 31.
Proof.
  intros garb g err msg gh a gh' E HR.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in E.
  destruct (gz_msg_freed g) as [b|]; destruct msg as [s|]; try destruct (err =? ZIface.Z_MEM_ERROR);
    cbn -[gz_error_m gz_msg_size] in E;
    unfold ZIface.sret, ZHooksS.tramp_alloc in E; cbn -[gz_error_m gz_msg_size] in E;
    repeat match type of E with context [if ?c then _ else _] => destruct c end;
    cbn -[gz_error_m gz_msg_size] in E;
    injection E as _ <-; cbn; try unfold DslZlibS.ENOMEM; try unfold SysState.ENOMEM; lia.
Qed.

Lemma eof_err_h_alloc : forall garb (g : gzst) err msg (gh : ZHooksS.zgS) (a : gzst) (gh' : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh = Prog.MRet (a, gh') ->
  exists alloc, a = gz_error_m g err msg alloc /\ (forall b, alloc = Some b -> b = Z.to_N (ZHooksS.gs_tick gh)).
Proof.
  intros garb g err msg gh a gh' E.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in E.
  destruct (gz_msg_freed g) as [b|]; destruct msg as [s|]; try destruct (err =? ZIface.Z_MEM_ERROR);
    cbn -[gz_error_m gz_msg_size] in E;
    unfold ZIface.sret, ZHooksS.tramp_alloc in E; cbn -[gz_error_m gz_msg_size] in E;
    repeat match type of E with context [if ?c then _ else _] => destruct c end;
    cbn -[gz_error_m gz_msg_size] in E;
    injection E as <- _;
    first [ exists None; split; [reflexivity| intros b0 Hb; discriminate Hb]
          | exists (Some (Z.to_N (ZHooksS.gs_tick gh))); split; [reflexivity| intros b0 Hb; injection Hb as <-; reflexivity] ].
Qed.

 
Lemma eof_errm_blks : forall g e msg alloc,
  gz_blks (gz_error_m g e msg alloc)
  = [gz_self g; gz_path_blk g] ++ match gz_in g with Some (b, _) => [b] | None => [] end
    ++ match gz_out g with Some (b, _) => [b] | None => [] end
    ++ match gz_msg (gz_error_m g e msg alloc) with GzNoMsg => [] | GzMsg b _ => [b] end
    ++ gz_strm_blks (gz_strm g).
Proof. intros g e msg alloc. unfold gz_error_m, gz_set_errmsg. destruct msg; [destruct (e =? ZIface.Z_MEM_ERROR); [| destruct alloc]|]; reflexivity. Qed.

Lemma eof_errm_msg : forall g e msg alloc b s, gz_msg (gz_error_m g e msg alloc) = GzMsg b s -> alloc = Some b.
Proof.
  intros g e msg alloc b s. unfold gz_error_m, gz_set_errmsg.
  destruct msg; [destruct (e =? ZIface.Z_MEM_ERROR); [| destruct alloc]|]; cbn; intros H; try discriminate H.
  injection H as <- _. reflexivity.
Qed.



Lemma eof_not_freed : forall g e msg alloc (n : Z) (b0 : N),
  NoDup (gz_blks g) -> In b0 (gz_blks g) -> In b0 (gz_blks (gz_error_m g e msg alloc)) ->
  (forall b, alloc = Some b -> b = Z.to_N n) -> Z.of_N b0 < n ->
  gz_msg_freed g <> Some b0.
Proof.
  intros g e msg alloc n b0 ND I0 I1 AL LT EF. unfold gz_msg_freed in EF.
  destruct (gz_msg g) as [|bm sm] eqn:EM; [discriminate EF|].
  destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate EF|]. injection EF as <-.
  assert (GB : gz_blks g = ([gz_self g; gz_path_blk g] ++ match gz_in g with Some (b, _) => [b] | None => [] end
                             ++ match gz_out g with Some (b, _) => [b] | None => [] end) ++ bm :: gz_strm_blks (gz_strm g)).
  { unfold gz_blks. rewrite EM. rewrite <- !app_assoc. reflexivity. }
  rewrite GB in ND. apply NoDup_ListNoDup in ND. pose proof (NoDup_remove_2 _ _ _ ND) as NI.
  rewrite eof_errm_blks in I1.
  destruct (gz_msg (gz_error_m g e msg alloc)) as [|b1 s1] eqn:EM1.
  - apply NI. rewrite !in_app_iff in I1 |- *. cbn [In] in I1 |- *. tauto.
  - rewrite !in_app_iff in I1. destruct I1 as [I1|[I1|[I1|[I1|I1]]]].
    + apply NI. rewrite !in_app_iff. tauto.
    + apply NI. rewrite !in_app_iff. tauto.
    + apply NI. rewrite !in_app_iff. tauto.
    + destruct I1 as [E1|[]]. subst b1. pose proof (AL bm (eof_errm_msg g e msg alloc bm s1 EM1)) as EB.
      rewrite EB in LT. clear - LT. destruct n; cbn in LT; lia.
    + apply NI. rewrite !in_app_iff. tauto.
Qed.

 
Lemma eof_req_ok : forall (g : gzst) (s : list Z), GzPathS.gz_path_ok g -> Z.of_nat (length s) <= 40 ->
  forall b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s)).
Proof.
  intros g s HP HL b. unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in HP.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT, gz_msg_size.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpec.LIBREQ_MAX. lia.
Qed.

Lemma eof_err_h_sys : forall garb (g : gzst) err msg (gh : ZHooksS.zgS) (a : gzst) (gh' : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh = Prog.MRet (a, gh') -> ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.
Proof.
  intros garb g err msg gh a gh' E.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in E.
  destruct (gz_msg_freed g) as [b|]; destruct msg as [s|]; try destruct (err =? ZIface.Z_MEM_ERROR);
    cbn -[gz_error_m gz_msg_size] in E;
    unfold ZIface.sret, ZHooksS.tramp_alloc in E; cbn -[gz_error_m gz_msg_size] in E;
    repeat match type of E with context [if ?c then _ else _] => destruct c end;
    cbn -[gz_error_m gz_msg_size] in E;
    injection E as _ <-; reflexivity.
Qed.

Lemma eof_freed_in : forall g b, gz_msg_freed g = Some b -> In b (gz_owned g).
Proof.
  intros g b E. unfold gz_msg_freed in E. destruct (gz_msg g) as [|bm sm] eqn:EM; [discriminate E|].
  destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate E|]. injection E as <-.
  exact (GzStateP.in_owned_msg g bm sm EM).
Qed.

Lemma eof_owned_blks : forall g b, In b (gz_owned g) -> In b (gz_blks g).
Proof. intros g b H. unfold gz_owned in H. unfold gz_blks in *. cbn [app tl] in *. right. exact H. Qed.

 
Section GzSkipEofU.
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

   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.
   
  Hypothesis GZ_RHEAP_NOT_RO : GzRheapRoP.GZ_RHEAP_NOT_RO psegsUS RHEAP.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
   
  Hypothesis GZERR_D : @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS (fun _ _ => True) RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep
    GzWriteDSU.GZERROR_DEPTH_U.

  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                   prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                    rauxv_okS).
  #[local] Abbreviation repU := (GzReadP.rep psegsUS gz_defrep gz_infrep).
  #[local] Abbreviation hpostW2U := (@GzReadPW2.rd_hpostW2 psegsUS gz_defrep gz_infrep _).

   
  Definition skl_eof_stmt : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem) (p : Z) (g : gzst)
      (ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
    let spk := Z_to_bv 64 (bv_unsigned sp - 32) in
    let L := bmapS (DState.d_blocks d) LBL in
    (forall ra2 : word, bv_unsigned ra2 mod 2 = 0 ->
       cpre GzWriteDSU.GZERROR_DEPTH_U GzOpenS.GZERROR_TICKS m st d LB LBL ra2 spk tp fc lo B) ->
    GzSkipWalkU.gsk_frame m sp ra s0 s1 ->
    (forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) ->
    stk psegsUS m lo (bv_unsigned sp + -32) ->
    lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 -> bv_unsigned ra mod 2 = 0 ->
    0 < p -> p mod 8 = 0 -> p + 248 <= lo -> AddrUS.img_hi <= lo ->
    repU m L p g -> GzStateP.gz_in_heap L g (LB ++ LBL) ->
    GzHandleSU.gz_ptrU p -> GzReadM.gz_rhinv g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g ->
    GzReadRun.gz_msgok g -> GzReadRun.gz_rdWB g -> (gz_how g = COPY -> gz_avail_in g = 0) ->
    GzReadPW2.rd_f2s g d ->
    gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
    implM psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind
            (if (gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK)
             then GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) else ZIface.sret g)
            (fun g1 => ZIface.sret (0, gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1) 0 g1))))
         d) st
      (fun r st' ms' => let '(res, d') := r in
         exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                (m' : mem) (LBL' : list block),
           ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (fst res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
                         s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc' None m' (seg_rom psegsUS)
           /\ cpost spk tp LB LBL (fun a => GzStateP.gzfp L p g a \/ GzReadP.no_buf a) lo m st' d' m' LBL' fc' B
           /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
           /\ GzStateP.gz_in_heap (bmapS (DState.d_blocks d') LBL') (snd res) (LB ++ LBL')
           /\ GzReadPW2.rd_f2s (snd res) d'
           /\ hpostW2U snd p res m' (bmapS (DState.d_blocks d') LBL')
           /\ GzReadPW2.blk_mkeep g (snd res) L (bmapS (DState.d_blocks d') LBL')
           /\ GzReadRun.gz_msgok (snd res) /\ GzReadRun.gz_rdWB (snd res))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) a0 a1 a2 a3 a4 a5
               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 GzSkipWalkU.PC_GSK_LOOP) fc None m (seg_rom psegsUS)).

   
  Definition eof_post (d : DS) (LB LBL : list block) (m : mem) (p : Z) (g : gzst)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo B : Z)
      : (Z * gzst) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in
      exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
             (m' : mem) (LBL' : list block),
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (fst res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
                      s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc' None m' (seg_rom psegsUS)
        /\ cpost (Z_to_bv 64 (bv_unsigned sp - 32)) tp LB LBL
             (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) lo m st' d' m' LBL' fc' B
        /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
        /\ GzStateP.gz_in_heap (bmapS (DState.d_blocks d') LBL') (snd res) (LB ++ LBL')
        /\ GzReadPW2.rd_f2s (snd res) d'
        /\ hpostW2U snd p res m' (bmapS (DState.d_blocks d') LBL')
        /\ GzReadPW2.blk_mkeep g (snd res) (bmapS (DState.d_blocks d) LBL) (bmapS (DState.d_blocks d') LBL')
        /\ GzReadRun.gz_msgok (snd res) /\ GzReadRun.gz_rdWB (snd res).

   
  Lemma eof_state_blk : forall (m : mem) L p g (LBs : list block),
    GzStateP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GzStateP.gz_in_heap L g LBs ->
    forall x, p <= x < p + 248 -> GzCallP.gz_in_blks LBs x.
  Proof.
    intros m L p g LBs REP (ND & IN & ID) x Hx.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & q3 & q4
                     & (kS & LkS & AkS & SkS) & _).
    destruct (IN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k & Lk & Ik).
    rewrite LkS in Lk. injection Lk as <-. exists kS. split; [exact Ik| lia].
  Qed.

  Lemma eof_xcells : forall (m : mem) L p g (LBs : list block),
    GzStateP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GzStateP.gz_in_heap L g LBs ->
    forall x, GzOpenS.gz_error_x L p g x -> GzCallP.gz_in_blks LBs x.
  Proof.
    intros m L p g LBs REP INH x GX.
    destruct GX as [GX|[GX|(b & HBf & (b' & k & Hb' & Lk & Hr))]].
    - exact (eof_state_blk m L p g LBs REP INH x ltac:(lia)).
    - exact (eof_state_blk m L p g LBs REP INH x ltac:(lia)).
    - destruct Hb' as [<-|[]]. destruct INH as (_ & IN & _).
      destruct (IN b (eof_owned_blks g b (eof_freed_in g b HBf))) as (k2 & Lk2 & Ik2).
      rewrite Lk in Lk2. injection Lk2 as <-. exists k. split; [exact Ik2| exact Hr].
  Qed.

   
  Lemma eof_x_fp : forall (m : mem) L p g,
    GzStateP.gzrep psegsUS gz_defrep gz_infrep m L p g ->
    forall a, GzOpenS.gz_error_x L p g a -> GzStateP.gzfp L p g a \/ GzReadP.no_buf a.
  Proof.
    intros m L p g REP a GX. left.
    destruct GX as [GX|[GX|(b & HBf & (b' & k & Hb' & Lk & Hr))]]; [left; lia| left; lia|].
    destruct Hb' as [<-|[]]. right. exists b, k.
    pose proof (eof_freed_in g b HBf) as HO.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & q3 & q4
                     & BI & _ & _ & _ & _ & _ & _ & _ & _ & _ & AP).
    split; [exact (eof_owned_blks g b HO)|]. split; [exact (GzStateP.owned_not_self L g p b AP BI HO)|].
    split; [exact Lk| exact Hr].
  Qed.

   
  Lemma eof_nro : forall (st : PState) (LBs : list block) (m : mem) L p g,
    RHEAP st LBs m -> GzStateP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GzStateP.gz_in_heap L g LBs ->
    forall x, GzOpenS.gz_error_x L p g x -> Mem.ro_addr psegsUS (Z_to_bv 64 x) = false.
  Proof using GZ_RHEAP_NOT_RO.
    intros st LBs m L p g HR REP INH x GX. exact (GZ_RHEAP_NOT_RO st LBs m x HR (eof_xcells m L p g LBs REP INH x GX)).
  Qed.

   
  Lemma eof_frame_nx : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra spk tp : word)
      (fc : bv 32) (lo B p : Z) (g : gzst),
    cpre D TICKS m st d LB LBL ra spk tp fc lo B ->
    GzStateP.gzrep psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    forall a, lo <= a -> ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g a.
  Proof using GZ_RHEAP_BELOW.
    intros D TICKS m st d LB LBL ra spk tp fc lo B p g PRE REP INH a Ha GX.
    pose proof PRE as ((HR & _ & _ & _ & _ & _ & _ & _ & HATOP & _) & _).
    destruct (eof_xcells m _ p g (LB ++ LBL) REP INH a GX) as (k & Ik & Hk).
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Ik) as (K0 & K1 & K2). lia.
  Qed.

  Lemma eof_in_heap_lbl : forall bl LB LBL g,
    GzStateP.gz_in_heap (bmapS bl LBL) g (LB ++ LBL) -> GzStateP.gz_in_heap (bmapS bl LBL) g LBL.
  Proof using BMAP_IN.
    intros bl LB LBL g (ND & IN & ID). split; [exact ND|]. split; [| exact ID].
    intros b Hb. destruct (IN b Hb) as (k & Lk & _). exists k. split; [exact Lk| exact (BMAP_IN bl LBL b k Lk)].
  Qed.

  

  Theorem eof_errcall : forall {Bt : Type} (k : gzst -> GH -> ZIface.SM ZHooksS.zgS Bt)
      (err : Z) (msg : option (list Z)) (n2 j2 : Z) (own2 : gzst -> list N) (R2 : gzst -> Bt -> list N -> Prop)
      (fk : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo B q p : Z) (g : gzst) (cs : list cell)
      (Q : Bt * DS -> PState -> machine_state -> Prop),
    cpre GzWriteDSU.GZERROR_DEPTH_U GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
    bv_unsigned sp = q - fk ->
    rw_cells psegsUS m (q - fk) cs -> Z.of_nat (cells_size cs) = fk ->
    (forall a, q - fk <= a < q ->
       ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g a /\ ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) ->
    bv_unsigned a0 = p -> (0 < p /\ p mod 8 = 0) -> bv_signed a1 = err -> gz_s32 err ->
    match msg with
    | None => bv_unsigned a2 = 0
    | Some s => GzOpenS.cstr psegsUS (fun _ _ => True) m (bv_unsigned a2) s /\ 0 < bv_unsigned a2
                /\ Z.of_nat (length s) <= 40
                /\ exists slack : list byte, GzOpenS.msg_slack psegsUS m (bv_unsigned a2) s slack
                     /\ GzOpenS.kept_ro psegsUS AddrUS.d_fabsent sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ GzOpenS.msg_avoids_x (bmapS (DState.d_blocks d) LBL) p g (bv_unsigned a2)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47
    end ->
    GzPathS.gz_path_ok g ->
    GzStateP.gzrep psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadRun.gz_msgok g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    (forall g1 kept, (Permutation (gz_blks g1) kept /\ exists alloc, g1 = gz_error_m g err msg alloc) ->
       GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (k g1) (own2 g1) (R2 g1)) ->
    (forall g1, GzRunFacts.gz_lfr ZHooksD.G0 (k g1)) ->
    (forall (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (F1 : bvmap 5 word) (fc1 : bv 32)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       (exists alloc, g1 = gz_error_m g err msg alloc /\ (forall b, alloc = Some b -> b = Z.to_N (DState.d_alloc_n d))) ->
       cpost sp tp LB LBL (GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g) lo m st1 d1 m1 LBL1 fc1 B ->
       GzCallP.gz_lkeep bmapS d d1 LBL LBL1 ->
       GzOpenS.gz_error_lookup_keep g d d1 ->
       GzStateP.gzrep psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
       GzStateP.gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 LBL1 ->
       rw_cells psegsUS m1 (q - fk) cs ->
       DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d) ->
       (- 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d) < 2 ^ 31 -> - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d1) < 2 ^ 31) ->
       implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k g1) d1) st1 Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6')
             F1 (ret_pc ra) fc1 None m1 (seg_rom psegsUS))) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err msg) (fun g1 => k g1 hk)) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom psegsUS)).
  Proof using BMAP_IN GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT GZERR_D.
    intros Bt k err msg n2 j2 own2 R2 fk m st d LB LBL ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B q p g cs Q
           CPK HSP FR FRS HFX Ha0 Hal Ha1 Herr HMSG HPO REP IH MOK SW RL2 LF2 CONT.
    assert (HREQ : forall sm, msg = Some sm ->
                     forall b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g sm))).
    { intros sm E b. subst msg. destruct HMSG as (_ & _ & HL & _). exact (eof_req_ok g sm HPO HL b). }
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g err msg (gz_blks g) MOK (Permutation_refl _) HREQ) as RL1.
    destruct (RL1 (ZHooksS.gs0 d) SW) as (ar & gr & esr & E1 & _).
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free psegsUS gzst Bt ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g err msg) k d 1 1 n2 j2 (gz_blks g) _ own2 R2 st _ Q _ SW RL1 RL2 LF2).
    - eapply GzLiftSeqP.gzl_implM_leaves;
        [| exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0 _ d ar gr E1)].
      exact (GZERR_D ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m st d LB LBL p g err msg lo B Ha0 Hal Ha1 Herr HMSG HPO REP (eof_in_heap_lbl _ _ _ _ IH) CPK).
    - intros a1r d1 st1 ms1 [HPD (Ea & Esch & Ecfg & Ealloc & Esys & Eerr)].
      cbn [fst snd] in Ea, Esch, Ecfg. subst a1r.
      assert (SYS : DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d)).
      { rewrite Esys. exact (eof_err_h_sys ZHooksD.G0 g err msg (ZHooksS.gs0 d) ar gr E1). }
      assert (ERK : - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d) < 2 ^ 31 ->
                    - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d1) < 2 ^ 31).
      { intros HE. rewrite Eerr. exact (eof_err_h_errno ZHooksD.G0 g err msg (ZHooksS.gs0 d) ar gr E1 HE). }
      destruct (eof_err_h_alloc ZHooksD.G0 g err msg (ZHooksS.gs0 d) ar gr E1) as (alloc & Ear2 & AL).
      destruct HPD as (F1 & fc1 & _ & HPOST & HLK).
      destruct HPOST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1
                         & LBL1 & EMS & CP & _ & LK & REP1 & IH1).
      subst ms1. cbn [snd] in HLK.
      assert (FR1 : rw_cells psegsUS m1 (q - fk) cs).
      { apply (GzErrorNullU.keep_frame RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS GZ_RPRES_CLIENT
                 GZ_RCLIENT_ABOVE LB LBL sp tp _ lo m st1 d1 m1 LBL1 fc1 B (q - fk) cs CP HSP); [| exact FR].
        intros a Ha. rewrite FRS in Ha. apply HFX. lia. }
      exact (CONT ar d1 st1 m1 LBL1 F1 fc1 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
               (ex_intro _ alloc (conj Ear2 AL)) CP LK HLK REP1 IH1 FR1 SYS ERK).
  Qed.

   
  Lemma eof_store_post : forall (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra2 spk tp : word) (fc : bv 32)
      (lo B p : Z) (X Xk : Z -> Prop) (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32) (m' : mem),
    cpre GzWriteDSU.GZERROR_DEPTH_U GzOpenS.GZERROR_TICKS m st d LB LBL ra2 spk tp fc lo B ->
    cpost spk tp LB LBL Xk lo m st1 d1 m1 LBL1 fc1 B -> (forall a, Xk a -> X a) ->
    Frame.munch [(p, p + 136)] m1 m' -> Frame.wmono psegsUS m1 m' -> mem_inv psegsUS m' ->
    (forall x, p <= x < p + 136 -> X x /\ GzCallP.gz_in_blks (LB ++ LBL1) x) ->
    cpost spk tp LB LBL X lo m st1 d1 m' LBL1 fc1 B.
  Proof using GZ_HEAP_APART_XSYS GZ_RAUXV_HSTORE GZ_RHEAP_BELOW GZ_RHEAP_HSTORE GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_X
    GZ_SCHED_BELOW GZ_SCHED_FRAME.
    intros m st d LB LBL ra2 spk tp fc lo B p X Xk st1 d1 m1 LBL1 fc1 m' PRE P1 XS MU WM MI HIN.
    pose proof (bv_unsigned_in_range 64 spk) as SR. unfold bv_modulus in SR.
    assert (DE : 0 <= GzWriteDSU.GZERROR_DEPTH_U) by (apply Z.leb_le; vm_compute; reflexivity).
    apply (GzDpostSeqP.gz_call_post_seq_w psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
             GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GzWriteDSU.GZERROR_DEPTH_U GzOpenS.GZERROR_TICKS m st d LB LBL
             ra2 spk spk tp fc fc1 lo B m m1 m' Xk X st1 d1 LBL1 PRE).
    - lia.
    - intros x _ _. reflexivity.
    - apply Frame.wmono_refl.
    - exact P1.
    - intros x _ HN. apply MU. cbv beta iota delta [Frame.outside].
      split; [intros Hx; apply HN; exact (HIN _ Hx) | exact I].
    - exact WM.
    - exact MI.
    - unfold stk. split; [lia|]. split; [lia|]. intros a Ha. lia.
    - exact XS.
  Qed.

   
  Lemma eof_mkeep : forall (st1 : PState) (LB LBL LBL1 : list block) (m1 : mem) (d d1 : DS) (g : gzst) e msg alloc,
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    lbl_relS (DState.d_blocks d) LBL -> lbl_relS (DState.d_blocks d1) LBL1 -> RHEAP st1 (LB ++ LBL1) m1 ->
    GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d) ->
    (forall b, alloc = Some b -> b = Z.to_N (DState.d_alloc_n d)) ->
    GzOpenS.gz_error_lookup_keep g d d1 -> GzCallP.gz_lkeep bmapS d d1 LBL LBL1 ->
    GzReadPW2.blk_mkeep g (GzReadLoopDS.eofres (gz_error_m g e msg alloc)) (bmapS (DState.d_blocks d) LBL)
      (bmapS (DState.d_blocks d1) LBL1).
  Proof using BKEEP NODUP LOOKUP.
    intros st1 LB LBL LBL1 m1 d d1 g e msg alloc INH LR LR1 HR1 IDS AL HLK LK b0 Hb0 Hb1.
    rewrite eof_blks in Hb1.
    destruct INH as (ND & IN & _). destruct (IN b0 Hb0) as (k & Lk & _).
    pose proof (LOOKUP _ _ _ _ LR Lk) as LU.
    assert (LT : Z.of_N b0 < DState.d_alloc_n d).
    { destruct IDS as (IDF & _). rewrite Forall_forall in IDF.
      exact (IDF (b0, (blk_id k, blk_size k)) (GzLiftSeqP.gzl_lookup_in b0 _ _ LU)). }
    pose proof (eof_not_freed g e msg alloc (DState.d_alloc_n d) b0 ND Hb0 Hb1 AL LT) as NF.
    pose proof (HLK b0 _ LU NF) as LU1.
    pose proof (LK b0 _ k LU LU1 Lk) as Ik1.
    pose proof (NODUP st1 (LB ++ LBL1) m1 HR1) as NDL. rewrite map_app in NDL.
    pose proof (NoDup_app_remove_l _ _ NDL) as ND1.
    rewrite (BKEEP _ _ _ _ b0 k LR LR1 ND1 Lk (eq_trans LU1 (eq_sym LU)) Ik1). exact (eq_sym Lk).
  Qed.

   
  Lemma eof_ag : forall (st : PState) (LBs : list block) (m m' : mem) L p g lo,
    RHEAP st LBs m -> GzStateP.gz_in_heap L g LBs -> ATOP <= lo -> 0 < p -> p + 248 <= lo -> lo < 2 ^ 63 ->
    Frame.munch [(p, p + 136)] m m' ->
    forall a, (p <= a < p + 248 \/ GzStateP.gz_blks_fp L (GzStateP.gz_owned g) a) -> ~ GzStateP.gz_state_w p a ->
      m' (wa a) = m (wa a).
  Proof using GZ_RHEAP_BELOW.
    intros st LBs m m' L p g lo HR INH HA P0 PL LO MU a Hfp Hw.
    assert (AR : 0 <= a < 2 ^ 64).
    { destruct Hfp as [Hp|(b & k & Hb & Lk & Hr)]; [lia|].
      destruct INH as (_ & IN & _). destruct (IN b (eof_owned_blks g b Hb)) as (k2 & Lk2 & Ik2).
      rewrite Lk in Lk2. injection Lk2 as <-.
      destruct (GZ_RHEAP_BELOW st LBs m k HR Ik2) as (K0 & K1 & K2). lia. }
    apply MU. cbv beta iota delta [Frame.outside]. rewrite wa_unsigned by lia.
    split; [intros Hx; apply Hw; unfold GzStateP.gz_state_w; left; lia | exact I].
  Qed.

  Lemma eof_in_heap_app : forall L g (LB LBs : list block),
    GzStateP.gz_in_heap L g LBs -> GzStateP.gz_in_heap L g (LB ++ LBs).
  Proof.
    intros L g LB LBs (ND & IN & ID). split; [exact ND|]. split; [| exact ID].
    intros b Hb. destruct (IN b Hb) as (k & Lk & Ik). exists k. split; [exact Lk| apply in_or_app; right; exact Ik].
  Qed.

   
  Lemma eof_ok_case : forall (d : DS) (st : PState) (LB LBL : list block) (m : mem) (p : Z) (g : gzst)
      (ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
    (forall ra2 : word, bv_unsigned ra2 mod 2 = 0 ->
       cpre GzWriteDSU.GZERROR_DEPTH_U GzOpenS.GZERROR_TICKS m st d LB LBL ra2 (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc
         lo B) ->
    GzSkipWalkU.gsk_frame m sp ra s0 s1 -> stk psegsUS m lo (bv_unsigned sp + -32) ->
    lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 -> bv_unsigned ra mod 2 = 0 ->
    0 < p -> p mod 8 = 0 -> p + 248 <= lo -> AddrUS.img_hi <= lo ->
    repU m (bmapS (DState.d_blocks d) LBL) p g -> GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadM.gz_rhinv g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdWB g ->
    GzReadPW2.rd_f2s g d -> gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
    (gz_how g <> GZIP \/ gz_err g <> ZIface.Z_OK) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun _ => ZIface.sret (0, GzReadLoopDS.eofres g)) d) st
      (eof_post d LB LBL m p g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) a0 a1 a2 a3 a4 a5
               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 GzSkipWalkU.PC_GSK_LOOP) fc None m (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m p g ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B CPRE FRM STK LO SP63 RA2 P0 P8 PLO IMG REP INH RHI WQ UI MO WB F2S H0 E0 A0 NC.
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (0, GzReadLoopDS.eofres g) d st _ _)).
    apply implM_ret.
    pose proof (CPRE ra RA2) as CPK.
    pose proof CPK as ((HR & HL & _ & _ & _ & (_ & STK0 & LOD & MI & _) & _ & _ & HATOP & _) & _).
    pose proof (@ATOP_lo rc) as HA0.
    assert (IH0 : 0 < AddrUS.img_hi) by (apply Z.ltb_lt; vm_compute; reflexivity).
    assert (DE : 0 <= GzWriteDSU.GZERROR_DEPTH_U) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32) by (apply unsigned_lit; lia).
    pose proof RHI as RH0. destruct RH0 as (HMODE & _).
    assert (RD : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite HMODE; apply Z.eqb_refl).
    pose proof REP as REP0.
    destruct REP0 as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3 & q4
                      & _ & _ & _ & _ & _ & _ & Hrg & _).
    destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & HWr & _ & _ & HEr & _ & _ & _ & _ & _ & _ & HRr & _).
    destruct (eof_view gz_defrep gz_infrep m _ p g REP RD)
      as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
          & Hrest & L1 & L2 & L3 & L4 & HC1 & HC2).
    assert (NL : GzStateP.gz_next_live g = false) by (unfold GzStateP.gz_next_live; rewrite RD, H0; reflexivity).
    rewrite NL, H0 in HC1.
    pose proof (eof_zs_cur_head m (p + 136) _ _ _ _ zr1 zr2 L3 L4 HC2) as ZH. rewrite A0 in ZH.
    assert (HAlo' : p + RehostTac.GZ_STATE_SIZE <= lo) by (unfold RehostTac.GZ_STATE_SIZE; lia).
    destruct FRM as [j FR].
    eapply evt_cut.
    { exact (GzSkipWalkU.gsk_eof_skip p lo (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g) (gz_how g)
               (gz_start g) (gz_level g) (gz_strategy g) rs 0 ma (GzReadBridgeU.pad0_of pad1 (gz_junk g) (gz_again g) pad2)
               (le4 (wz fn)) _ _ _ _ _ P0 HAlo' IMG P8 nx (gz_pos g) (gz_eof g) (gz_past g) (gz_skip g) (gz_err g) _ _
               ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               (ex_intro _ j FR) STK LO SP63 HC1 ZH E0 HEr NC HWr HRr MI). }
    intros ms' (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m'
                & EMS & MU & WM & MI' & STK' & HC1').
    subst ms'. apply evt_done.
    assert (INV1 : GzReadSkipW.INVW (GzReadLoopDS.eofres g)).
    { apply GzReadSkipW.INVW_eof; [exact (conj (conj RHI MO) (conj WB (conj WQ UI)))|].
      rewrite A0. destruct (Z.eqb_spec (gz_eof g) 0) as [EE|_]; [contradiction| reflexivity]. }
    destruct INV1 as ((RHI' & MO') & (WB' & WQ' & UI')).
    assert (HC2' := eof_cells_above m m' p (p + 136) (p + 136) _ MU WM HC2 (Z.le_refl _)).
    assert (REP' : GzStateP.gzrep psegsUS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d) LBL) p (GzReadLoopDS.eofres g)).
    { exact (eof_rep gz_defrep gz_infrep FDH FIH m m' _ p g pa ma ia oa nx st1 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
               REP Hrest L1 L2 L3 L4 RD H0 WM (eof_ag st (LB ++ LBL) m m' _ p g lo HR INH HATOP P0 PLO ltac:(lia) MU)
               HC1' HC2'). }
    unfold eof_post. cbn [fst snd].
    exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', F, fc, m', LBL.
    split; [reflexivity|].
    split.
    { pose proof (GzDpostSeqP.gz_call_post_frame psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                    RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                    GzWriteDSU.GZERROR_DEPTH_U GzOpenS.GZERROR_TICKS m st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc
                    lo B (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32))) m (fun _ => False) CPK ltac:(lia)
                    (Frame.munch_refl _ _) (Frame.wmono_refl _ _) MI STK0) as PF.
      apply (eof_store_post m st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc lo B p _ (fun _ => False) st d m LBL
               fc m' CPK PF (fun a H => False_ind _ H) MU WM MI').
      intros x Hx. split; [left; left; lia|].
      exact (eof_state_blk m _ p g (LB ++ LBL) REP INH x ltac:(lia)). }
    split; [intros x e k _ _ Hk; exact (BMAP_IN _ _ _ _ Hk)|].
    split; [unfold GzStateP.gz_in_heap; rewrite eof_blks; exact INH|].
    split; [exact (eof_f2s_move g _ d d (eof_fd g) eq_refl (fun H => H) F2S)|].
    split.
    { unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost. cbn [snd].
      split; [split; [exact REP'| exact RHI']|]. split; [exact WQ'|]. split; [exact UI'|].
      intros _. rewrite eof_avail_in. exact A0. }
    split; [intros b0 _ _; reflexivity|].
    split; [exact MO'| exact WB'].
  Qed.

   
  Lemma eof_err_case : forall (d : DS) (st : PState) (LB LBL : list block) (m : mem) (p : Z) (g : gzst)
      (ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
    (forall ra2 : word, bv_unsigned ra2 mod 2 = 0 ->
       cpre GzWriteDSU.GZERROR_DEPTH_U GzOpenS.GZERROR_TICKS m st d LB LBL ra2 (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc
         lo B) ->
    GzSkipWalkU.gsk_frame m sp ra s0 s1 ->
    (forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) ->
    stk psegsUS m lo (bv_unsigned sp + -32) ->
    lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 -> bv_unsigned ra mod 2 = 0 ->
    0 < p -> p mod 8 = 0 -> p + 248 <= lo -> AddrUS.img_hi <= lo ->
    repU m (bmapS (DState.d_blocks d) LBL) p g -> GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadM.gz_rhinv g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdWB g ->
    GzReadPW2.rd_f2s g d -> gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
    gz_how g = GZIP -> gz_err g = ZIface.Z_OK ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
      (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
                   (fun g1 => ZIface.sret (0, GzReadLoopDS.eofres g1))) d) st
      (eof_post d LB LBL m p g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) a0 a1 a2 a3 a4 a5
               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 GzSkipWalkU.PC_GSK_LOOP) fc None m (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m p g ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B CPRE FRM FRX STK LO SP63 RA2 P0 P8 PLO IMG REP INH RHI WQ UI MO WB F2S H0 E0 A0 HG HE.
    pose proof (CPRE (Z_to_bv 64 GzSkipWalkU.PC_GSK_EOFERR) ltac:(vm_compute; reflexivity)) as CPK.
    pose proof CPK as ((HR & HL & _ & _ & _ & (_ & STK0 & LOD & MI & _) & _ & _ & HATOP & _)
                       & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IDS)).
    pose proof (@ATOP_lo rc) as HA0.
    assert (IH0 : 0 < AddrUS.img_hi) by (apply Z.ltb_lt; vm_compute; reflexivity).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32) by (apply unsigned_lit; lia).
    pose proof RHI as RH0. destruct RH0 as (HMODE & _).
    assert (RD : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite HMODE; apply Z.eqb_refl).
    pose proof REP as REP0.
    destruct REP0 as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3 & q4
                      & _ & _ & _ & _ & _ & _ & Hrg & _).
    destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & HWr & _ & _ & HEr & _).
    destruct (eof_view gz_defrep gz_infrep m _ p g REP RD)
      as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
          & Hrest & L1 & L2 & L3 & L4 & HC1 & HC2).
    assert (NL : GzStateP.gz_next_live g = false) by (unfold GzStateP.gz_next_live; rewrite RD, H0; reflexivity).
    clear st1. rewrite NL, H0, HE in HC1. change ZIface.Z_OK with 0 in HC1.
    pose proof (eof_zs_cur_head m (p + 136) _ _ _ _ zr1 zr2 L3 L4 HC2) as ZH. rewrite A0 in ZH.
    assert (HAlo' : p + RehostTac.GZ_STATE_SIZE <= lo) by (unfold RehostTac.GZ_STATE_SIZE; lia).
    destruct FRM as [j FR].
    eapply implM_evt.
    { exact (GzSkipWalkU.gsk_eof_err p lo (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g) (gz_how g)
               (gz_start g) (gz_level g) (gz_strategy g) rs 0 ma (GzReadBridgeU.pad0_of pad1 (gz_junk g) (gz_again g) pad2)
               (le4 (wz fn)) _ _ _ _ _ P0 HAlo' IMG P8 nx (gz_pos g) (gz_eof g) (gz_past g) (gz_skip g) _ _
               ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               HC1 ZH E0 HEr HG MI). }
    intros ms1 ->.
    change (Z_to_bv 64 RehostU.GZ_ERROR_FN) with (Z_to_bv 64 AddrUS.f_gz_error).
    assert (COND1 : (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true).
    { rewrite A0. destruct (Z.eqb_spec (gz_eof g) 0) as [EE|_]; [contradiction| reflexivity]. }
    assert (COND2 : (gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK) = true) by (rewrite HG, HE; reflexivity).
    apply (eof_errcall (fun g1 _ => ZIface.sret (0, GzReadLoopDS.eofres g1)) ZIface.Z_BUF_ERROR
             (Some GzReadM.msg_unexpected_eof) 0 0 (fun g1 => gz_blks g1) (fun _ _ _ => True) 32 m st d LB LBL
             (Z_to_bv 64 GzSkipWalkU.PC_GSK_EOFERR) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
             (Z_to_bv 64 p) (Z_to_bv 64 (-1)) (Z_to_bv 64 p) (Z_to_bv 64 (-5)) (Z_to_bv 64 GzSkipWalkU.GRD_MSG_EOF)
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B (bv_unsigned sp) p g
             [CB 8 j; C8 s1; C8 s0; C8 ra] _ CPK USP FR eq_refl).
    - intros a Ha. split.
      + apply (eof_frame_nx _ _ m st d LB LBL _ _ tp fc lo B p g CPK REP INH a). lia.
      + apply FRX. lia.
    - apply unsigned_lit. lia.
    - exact (conj P0 P8).
    - vm_compute. reflexivity.
    - unfold gz_s32, ZIface.Z_BUF_ERROR. lia.
    - exact (eof_msg_facts sched_fp rclientS (LB ++ LBL) (Z_to_bv 64 (bv_unsigned sp + -32)) tp _ p g m MI
               (eof_nro st (LB ++ LBL) m _ p g HR REP INH)).
    - exact (GzReadSkipW.INVW_path g (conj (conj RHI MO) (conj WB (conj WQ UI)))).
    - exact REP.
    - exact INH.
    - exact MO.
    - unfold GzReadPW2.rd_f2s in F2S. tauto.
    - intros g1 kept _. exact (GzRunFacts.gz_runL_ret 0 0 ZHooksD.G0 (0, GzReadLoopDS.eofres g1) (gz_blks g1)
                                 (fun _ _ => True) (Z.le_refl 0) (Z.le_refl 0) I).
    - intros g1. apply GzRunFacts.gz_lfr_ret.
    - intros g1 d1 st1 m1 LBL1 F1 fc1 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' (alloc & Eg1 & AL) CP1 LK
        HLK REP1 IH1 FR1 SYS ERK.
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (0, GzReadLoopDS.eofres g1) d1 st1 _ _)).
      apply implM_ret.
      assert (FRV : ret_pc (Z_to_bv 64 GzSkipWalkU.PC_GSK_EOFERR) = Z_to_bv 64 GzSkipWalkU.PC_GSK_EOFERR)
        by (apply ret_pc_even; unfold GzSkipWalkU.PC_GSK_EOFERR; [clear; lia | reflexivity]).
      rewrite FRV.
      assert (G1M : gz_mode g1 = gz_mode g) by (rewrite Eg1; destruct alloc; reflexivity).
      assert (G1H : gz_have g1 = 0) by (rewrite Eg1; destruct alloc; exact H0).
      assert (G1A : gz_avail_in g1 = 0) by (rewrite Eg1; destruct alloc; exact A0).
      assert (G1F : gz_fd g1 = gz_fd g) by (rewrite Eg1; destruct alloc; reflexivity).
      assert (RD1 : GzStateP.gz_rd g1 = true) by (unfold GzStateP.gz_rd in *; rewrite G1M; exact RD).
      pose proof (GzReadSkipW.INVW_eof_err g alloc (conj (conj RHI MO) (conj WB (conj WQ UI))) COND1 COND2) as INV1.
      rewrite <- Eg1 in INV1.
      destruct INV1 as ((RHI1 & MO1) & (WB1 & WQ1 & UI1)).
      pose proof CP1 as ((MI1 & STK1 & _ & HR1 & LR1 & _) & _).
      rewrite USP in STK1.
      pose proof (eof_in_heap_app _ g1 LB LBL1 IH1) as IH1'.
      destruct (eof_view gz_defrep gz_infrep m1 _ p g1 REP1 RD1)
        as (pa1 & ma1 & ia1 & oa1 & nx1 & st2 & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1 & r1 & r2 & z1 & z2
            & Hrest1 & K1 & K2 & K3 & K4 & HC1' & HC2').
      assert (NL1 : GzStateP.gz_next_live g1 = false) by (unfold GzStateP.gz_next_live; rewrite RD1, G1H; reflexivity).
      rewrite NL1, G1H in HC1'.
      eapply evt_cut.
      { exact (GzSkipWalkU.gsk_eoferr_ret p lo (gz_mode g1) (gz_fd g1) pa1 (gz_size g1) (gz_want g1) ia1 oa1 (gz_direct g1)
                 (gz_how g1) (gz_start g1) (gz_level g1) (gz_strategy g1) rs1 0 ma1
                 (GzReadBridgeU.pad0_of r1 (gz_junk g1) (gz_again g1) r2) (le4 (wz fn1)) P0 HAlo' IMG P8
                 0 nx1 (gz_pos g1) (gz_eof g1) (gz_past g1) (gz_skip g1) (gz_err g1)
                 (Z_to_bv 64 GzSkipWalkU.PC_GSK_EOFERR) ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 (-1))
                 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F1 fc1 m1
                 (ex_intro _ j FR1) STK1 LO SP63 HC1' MI1). }
      intros ms' (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m'
                  & EMS & MU & WM & MI' & STK' & HC1'').
      subst ms'. apply evt_done.
      assert (HC2'' := eof_cells_above m1 m' p (p + 136) (p + 136) _ MU WM HC2' (Z.le_refl _)).
      assert (REP' : GzStateP.gzrep psegsUS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d1) LBL1) p
                       (GzReadLoopDS.eofres g1)).
      { exact (eof_rep gz_defrep gz_infrep FDH FIH m1 m' _ p g1 pa1 ma1 ia1 oa1 nx1 st2 jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1
                 r1 r2 z1 z2 REP1 Hrest1 K1 K2 K3 K4 RD1 G1H WM
                 (eof_ag st1 (LB ++ LBL1) m1 m' _ p g1 lo HR1 IH1' HATOP P0 PLO ltac:(lia) MU) HC1'' HC2''). }
      unfold eof_post. cbn [fst snd].
      exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', F1, fc1, m', LBL1.
      split; [reflexivity|].
      split.
      { apply (eof_store_post m st d LB LBL (Z_to_bv 64 GzSkipWalkU.PC_GSK_EOFERR) (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc
                 lo B p _ _ st1 d1 m1 LBL1 fc1 m' CPK CP1 (eof_x_fp m _ p g REP) MU WM MI').
        intros x Hx. split; [left; left; lia|].
        exact (eof_state_blk m1 _ p g1 (LB ++ LBL1) REP1 IH1' x ltac:(lia)). }
      split; [exact LK|].
      split; [unfold GzStateP.gz_in_heap; rewrite eof_blks; exact IH1'|].
      split; [exact (eof_f2s_move g _ d d1 (eq_trans (eof_fd g1) G1F) SYS ERK F2S)|].
      split.
      { unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost. cbn [snd].
        split; [split; [exact REP'| exact RHI1]|]. split; [exact WQ1|]. split; [exact UI1|].
        intros _. rewrite eof_avail_in. exact G1A. }
      split; [rewrite Eg1; exact (eof_mkeep st1 LB LBL LBL1 m1 d d1 g _ _ alloc INH HL LR1 HR1 IDS AL HLK LK)|].
      split; [exact MO1| exact WB1].
  Qed.

   
  Lemma gz_skip_eof_armU : skl_eof_stmt.
  Proof.
    unfold skl_eof_stmt.
    intros d st LB LBL m p g ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B.
    cbv zeta.
    intros CPRE FRM FRX STK LO SP63 RA2 P0 P8 PLO IMG REP INH PTR RHI WQ UI MO WB CP F2S H0 E0 A0.
    destruct ((gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK)) eqn:C.
    - apply andb_prop in C as [C1 C2]. apply Z.eqb_eq in C1. apply Z.eqb_eq in C2.
      exact (eof_err_case d st LB LBL m p g ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc lo B CPRE FRM FRX STK LO SP63 RA2 P0 P8 PLO IMG REP INH RHI WQ UI MO WB F2S H0 E0 A0
               C1 C2).
    - assert (NC : gz_how g <> GZIP \/ gz_err g <> ZIface.Z_OK).
      { apply andb_false_iff in C. destruct C as [C|C]; [left| right]; apply Z.eqb_neq; exact C. }
      exact (eof_ok_case d st LB LBL m p g ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc lo B CPRE FRM STK LO SP63 RA2 P0 P8 PLO IMG REP INH RHI WQ UI MO WB F2S H0 E0 A0 NC).
  Qed.
End GzSkipEofU.
