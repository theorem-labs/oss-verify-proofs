(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_minv PA_supd.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepLawsP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepCurDef_r2 LibRepCur_r2.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section LibRepCurDefProof.
  Context {rc : runConstT}.
   
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis trep_cells : forall m t LA HA, trep m t LA HA -> exists cs, cells_size cs = 48%nat /\ rw_cells psegsS m (PDSL_STATICS + 40) cs.
  Hypothesis trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
      rw_cells psegsS m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegsS m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      trep m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trep m t' LA HA.
   
  Hypothesis SREP_DEF_RDI_P : forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.
  Hypothesis SREP_DEF_ZS_P : forall m L HA pv z ds, srep_def m L HA pv z ds -> exists S, ZRepP.zsrep m pv S z.
  Hypothesis SDC : forall m L HA pv z ds, srep_def m L HA pv z ds -> exists ni ai no ao : word, zs_curwR m pv ni ai no ao.
  Hypothesis SDCF : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, (fp_strm pv a /\ ~ ZRepLawsP.cur_ivlP pv a) \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) ->
      (exists ni ai no ao : word, zs_curwR m' pv ni ai no ao) -> srep_def m' L HA pv z ds.

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

  

  #[local] Definition strm_objP (o : zobj) : bool := match o with ZO_def _ _ | ZO_inf _ _ => true | _ => false end.
  #[local] Lemma strm_objP_disj : forall o, strm_objP o = true ->
    (exists z ds, Some o = Some (ZO_def z ds)) \/ (exists z st, Some o = Some (ZO_inf z st)).
  Proof using. intros o H; destruct o; cbn in H; try discriminate H; [left | right]; do 2 eexists; reflexivity. Qed.

   
  #[local] Lemma slot_strm_minv : forall F d st m c slot o,
    sactx_ok F -> MemInvSc LIB hpP F d st m c -> (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some o ->
    strm_objP o = true ->
    exists LA LBL HA blk, librepPx srep_def srep_inf trep tfp m d (pws c) LA LBL HA /\ RHEAP st (ac_lb F ++ LA ++ LBL) m
      /\ In blk (pay_arena LA) /\ nthN slot (pws c) 0 = blk_addr blk + 16 /\ 16 + 112 <= blk_size blk
      /\ blk_addr blk + blk_size blk <= ATOP /\ 0 <= blk_addr blk
      /\ match o with
         | ZO_def z ds => srep_def m (bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z ds
         | ZO_inf z s => srep_inf m (bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z s
         | _ => True
         end.
  Proof using rc srep_def srep_inf trep tfp.
    intros F d st m c slot o AOK MI SLT HPS LP.
    destruct MI as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & [HA LRX] & _).
    pose proof (lux_slot_rep LRX (N.to_nat slot) ltac:(lia)) as SR. unfold slot_rep in SR.
    rewrite <- !nthN_i16 in SR. rewrite HPS in SR.
    destruct o as [bs|bs|z ds|z s|g|fd]; cbn in LP; try discriminate LP.
    all: destruct SR as (_ & _ & (blk & INb & EPV & SZ) & SREP); change (Z.of_N SIZEOF_z_stream) with 112 in SZ.
    all: assert (INbL : In blk (ac_lb F ++ LA ++ LBL))
           by (apply in_or_app; right; apply in_or_app; left; apply in_lib_arena; exact (pay_arena_sub _ _ INb)).
    all: pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbL) as (R1 & R2 & R3 & R4 & R5).
    all: exists LA, LBL, HA, blk.
    all: split; [exact LRX|]; split; [exact HP|]; split; [exact INb|]; split; [exact EPV|].
    all: split; [lia|]; split; [lia|]; split; [lia| exact SREP].
  Qed.

   
   
   
   
  #[local] Lemma heap_two_blocks : forall s L m b1 b2, RHEAP s L m -> In b1 L -> In b2 L ->
    b1 = b2 \/ blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.
  Proof using.
    intros s L m b1 b2 HP H1 H2.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PA_minv.bptr_eq_dec (blk_id b1) (blk_id b2)) as [E|NE].
    - left. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PA_minv.nodup_map_inj blk_id L b1 b2
                     (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) H1 H2 E).
    - right. exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NE).
  Qed.
   
  #[local] Lemma la_lbl_apart : forall s LB LA LBL m b1 b2, RHEAP s (LB ++ LA ++ LBL) m -> In b1 LA -> In b2 LBL ->
    blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.
  Proof using.
    intros s LB LA LBL m b1 b2 HP H1 H2.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite map_app in ND. apply NoDup_app_remove_l in ND.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PA_minv.nodup_map_split blk_id LA LBL b1 b2 ND H1 H2) as NE.
    eapply RMalloc_ifaceP.RHEAP_blocks_disjoint_proof; [exact HP| | | exact NE];
      apply in_or_app; right; apply in_or_app; [left; exact H1| right; exact H2].
  Qed.
   
  #[local] Lemma set_nth_same {A} : forall (l : list A) i dflt, (i < length l)%nat -> set_nth i l (nth i l dflt) = l.
  Proof using. induction l as [|x l IH]; intros [|i] dflt H; cbn in *; try lia; [reflexivity| f_equal; apply IH; lia]. Qed.

  

  #[local] Lemma minvc_strm_write : forall F d st m m' c slot o W,
    sactx_ok F -> MemInvSc LIB hpP F d st m c -> (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some o ->
    strm_objP o = true ->
    munch W m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
    wbelow W (nthN slot (pws c) 0) (nthN slot (pws c) 0 + 112) ->
    (forall LBL HA, (forall a, fp_blks (bmap (d_blocks d) LBL) (obj_blks (Some o)) a -> m' (wa a) = m (wa a)) ->
       match o with
       | ZO_def z ds => srep_def m (bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z ds -> srep_def m' (bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z ds
       | ZO_inf z s => srep_inf m (bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z s -> srep_inf m' (bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z s
       | _ => True
       end) ->
    MemInvSc LIB hpP F d st m' c.
  Proof using rc srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame trep_fp.
    intros F d st m m' c slot o W AOK MI SLT HPS LP MU WM MI' FW KS.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & [HA LRX] & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                      & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    assert (Hi : (N.to_nat slot < 16)%nat) by lia.
    assert (HPSi : h_p (nth (N.to_nat slot) (d_h d) h_empty) = Some o) by (rewrite <- nthN_i16; exact HPS).
    assert (PVi : nth (N.to_nat slot) (pws c) 0 = nthN slot (pws c) 0) by (rewrite <- nthN_i16; reflexivity).
    pose proof (lux_slot_rep LRX (N.to_nat slot) Hi) as SR0. unfold slot_rep in SR0. rewrite HPSi, PVi in SR0.
    set (pv := nthN slot (pws c) 0) in *.
    destruct SR0 as (HK & HPV & SR).
     
    assert (BLK : exists blk, In blk (pay_arena LA) /\ pv = blk_addr blk + 16 /\ 16 + 112 <= blk_size blk).
    { destruct o as [bs|bs|z ds|z s|g|fd]; cbn in LP; try discriminate LP; cbn in SR;
        destruct SR as ((blk & INb & EPV & SZ) & _); exists blk; change (Z.of_N SIZEOF_z_stream) with 112 in SZ; auto. }
    destruct BLK as (blk & INb & EPV & SZ).
    assert (INbA : In blk LA) by exact (in_lib_arena _ _ (pay_arena_sub _ _ INb)).
    assert (INbL : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INbA).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbL) as (R1 & R2 & R3 & R4 & R5).
     
    assert (MUa : forall a, 0 <= a < 2^64 -> (a < pv \/ pv + 112 <= a) -> m' (wa a) = m (wa a)).
    { intros a Ra Oa. apply MU. rewrite wa_unsigned by lia. exact (wbelow_outside W pv (pv + 112) a FW Oa). }
     
    assert (BLKS : forall a, fp_blks (bmap (d_blocks d) LBL) (obj_blks (Some o)) a -> m' (wa a) = m (wa a)).
    { intros a (b0 & blk0 & Hb0 & Hblk0 & R0). pose proof (bmap_In _ _ _ _ Hblk0) as INb0.
      assert (INb0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INb0).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb0L) as (D1 & D2 & D3 & D4 & D5).
      pose proof (la_lbl_apart _ _ _ _ _ blk blk0 HP INbA INb0) as AP.
      apply MUa; lia. }
     
    assert (LRX1 : librepPx srep_def srep_inf trep tfp m' (sd_h d (set_nth (N.to_nat slot) (d_h d) (nth (N.to_nat slot) (d_h d) h_empty)))
                     (set_nth (N.to_nat slot) (pws c) (nth (N.to_nat slot) (pws c) 0)) LA LBL HA).
    { apply (lu_same srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame
               m m' d (pws c) LA LBL HA (N.to_nat slot) (nth (N.to_nat slot) (d_h d) h_empty) (nth (N.to_nat slot) (pws c) 0)
               LRX Hi (Permutation_refl _)).
      -  
        intros a [Ha|[Ha|(j & Hj & NE & FPj)]].
        + apply MUa; unfold PDSL_STATICS in Ha; lia.
        + destruct (trep_fp _ _ _ _ _ (lux_trep LRX) Ha) as [IH|(b & Hb & Rb)].
          * apply MUa; unfold ihdr_range, PDSL_STATICS in IH; lia.
          * assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact (in_lib_arena _ _ Hb)).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (B1 & B2 & B3 & B4 & B5).
            apply MUa; [lia|].
            destruct (Z_lt_le_dec a pv) as [L1|L1]; [left; exact L1|]. destruct (Z_lt_le_dec a (pv + 112)) as [L2|L2]; [|right; exact L2].
            exfalso. apply (lux_strm_tfp LRX (N.to_nat slot) a Hi ltac:(rewrite HPSi; exact (strm_objP_disj o LP))); [| exact Ha].
            rewrite PVi. unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. lia.
        + pose proof (lux_slot_rep LRX j Hj) as (HKj & HPVj & SRj). hnf in FPj.
          assert (WJ : h_p (nth j (d_h d) h_empty) <> None -> nth j (pws c) 0 <> pv).
          { intros Oj. rewrite <- PVi.
            pose proof (lux_words_same srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX Hi ltac:(rewrite HPSi; discriminate)) as LWS.
            lazymatch type of LWS with
            | ~ _ -> _ => exact (LWS ltac:(rewrite HPSi; intros [fd0 Efd0]; injection Efd0 as Efd0; rewrite Efd0 in LP; cbn in LP; discriminate LP) j Hj NE Oj)
            | _ => exact (LWS j Hj NE Oj)
            end. }
          revert FPj SRj WJ. destruct (h_p (nth j (d_h d) h_empty)) as [[bsj|bsj|zj dsj|zj sj|gj|fdj]|]; intros FPj SRj WJ;
            cbn in FPj; [| | | | | destruct FPj | destruct FPj].
          1,2: destruct SRj as (_ & _ & (blkj & INbj & EPVj & SZj));
                
               assert (ZLj : ZIface.zlength bsj = zlength bsj) by reflexivity;
               assert (INbjL : In blkj (ac_lb F ++ LA ++ LBL))
                 by (apply in_or_app; right; apply in_or_app; left; exact (in_lib_arena _ _ (pay_arena_sub _ _ INbj)));
               pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbjL) as (C1 & C2 & C3 & C4 & C5);
               destruct (heap_two_blocks _ _ _ blkj blk HP INbjL INbL) as [E|D];
               [subst blkj; exfalso; apply (WJ ltac:(discriminate)); lia| apply MUa; lia].
          1: destruct SRj as ((blkj & INbj & EPVj & SZj) & _); change (Z.of_N SIZEOF_z_stream) with 112 in SZj;
               destruct FPj as [FS|(b0 & blk0 & Hb0 & Hblk0 & R0)];
               [ unfold fp_strm in FS; change (Z.of_N SIZEOF_z_stream) with 112 in FS;
                 assert (INbjL : In blkj (ac_lb F ++ LA ++ LBL))
                   by (apply in_or_app; right; apply in_or_app; left; exact (in_lib_arena _ _ (pay_arena_sub _ _ INbj)));
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbjL) as (C1 & C2 & C3 & C4 & C5);
                 destruct (heap_two_blocks _ _ _ blkj blk HP INbjL INbL) as [E|D];
                 [subst blkj; exfalso; apply (WJ ltac:(discriminate)); lia| apply MUa; lia]
               | pose proof (bmap_In _ _ _ _ Hblk0) as INb0;
                 assert (INb0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INb0);
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb0L) as (D1 & D2 & D3 & D4 & D5);
                 pose proof (la_lbl_apart _ _ _ _ _ blk blk0 HP INbA INb0) as AP;
                 apply MUa; lia ].
          1: destruct SRj as ((blkj & INbj & EPVj & SZj) & _); change (Z.of_N SIZEOF_z_stream) with 112 in SZj;
               destruct FPj as [FS|(b0 & blk0 & Hb0 & Hblk0 & R0)];
               [ unfold fp_strm in FS; change (Z.of_N SIZEOF_z_stream) with 112 in FS;
                 assert (INbjL : In blkj (ac_lb F ++ LA ++ LBL))
                   by (apply in_or_app; right; apply in_or_app; left; exact (in_lib_arena _ _ (pay_arena_sub _ _ INbj)));
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbjL) as (C1 & C2 & C3 & C4 & C5);
                 destruct (heap_two_blocks _ _ _ blkj blk HP INbjL INbL) as [E|D];
                 [subst blkj; exfalso; apply (WJ ltac:(discriminate)); lia| apply MUa; lia]
               | pose proof (bmap_In _ _ _ _ Hblk0) as INb0;
                 assert (INb0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INb0);
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb0L) as (D1 & D2 & D3 & D4 & D5);
                 pose proof (la_lbl_apart _ _ _ _ _ blk blk0 HP INbA INb0) as AP;
                 apply MUa; lia ].
           
          destruct FPj as (b0 & blk0 & Hb0 & Hblk0 & R0). pose proof (bmap_In _ _ _ _ Hblk0) as INb0.
          assert (INb0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb0L) as (D1 & D2 & D3 & D4 & D5).
          pose proof (la_lbl_apart _ _ _ _ _ blk blk0 HP INbA INb0) as AP.
          apply MUa; lia.
      -  
        unfold slot_rep. rewrite HPSi, PVi. split; [exact HK|]. split; [exact HPV|].
        destruct o as [bs|bs|z ds|z s|g|fd]; cbn in LP; try discriminate LP; cbn in SR, KS |- *; destruct SR as (IA & SREP).
        + split; [exact IA|]. exact (KS LBL HA BLKS SREP).
        + split; [exact IA|]. exact (KS LBL HA BLKS SREP).
      - intros _ a FS TF. exact (lux_strm_tfp LRX (N.to_nat slot) a Hi ltac:(rewrite HPSi; exact (strm_objP_disj o LP)) FS TF).
      - intros _.
        pose proof (lux_words_same srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX Hi ltac:(rewrite HPSi; discriminate)) as LWS.
        lazymatch type of LWS with
        | ~ _ -> _ => exact (LWS ltac:(rewrite HPSi; intros [fd0 Efd0]; injection Efd0 as Efd0; rewrite Efd0 in LP; cbn in LP; discriminate LP))
        | _ => exact LWS
        end.
      - exact (lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX Hi).
      - hnf. rewrite HPSi. destruct o; try exact I; cbn in LP; discriminate LP.
      - hnf. rewrite HPSi. destruct o as [bs|bs|z ds|z s|g|fd]; try exact I. exact (lux_slot_blk LRX (N.to_nat slot) z ds Hi HPSi). }
    rewrite (set_nth_same (d_h d)) in LRX1 by (rewrite (vw_h_len _ WF); exact Hi).
    rewrite (set_nth_same (pws c)) in LRX1 by (erewrite lux_ps16; [exact Hi| exact LRX]).
    replace (sd_h d (d_h d)) with d in LRX1 by (destruct d; reflexivity).
     
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PA_supd.minvc_close_supd LIB hpP F d d st m m'
             (fun a => blk_addr blk + 16 <= a < blk_addr blk + blk_size blk) c c LA LBL
             V REL WF CH SCR HP AEF PAY CFG IB1 IB2 IB3 UP UR SO SYS SB AOK).
    -  
      intros a Ra Hcl Hx. split; [| intros X; apply WM; exact X].
      apply MUa; [exact Ra|]. destruct (Z_lt_le_dec a pv) as [L1|L1]; [left; exact L1|]. right.
      destruct (Z_lt_le_dec a (pv + 112)) as [L2|L2]; [exfalso; apply Hx; right; cbv beta; lia| exact L2].
    -  
      intros a Ha. right. exists blk. split; [exact (pay_arena_sub _ _ INb)| cbv beta in Ha; lia].
    - exact MI'.
    -  
      eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. eapply wbelow_disjoint; [exact FW| lia].
    -  
      eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact FW]. intros [l h] [F1 F2]. cbn [fst snd] in F1, F2. right; right. exists blk. split; [exact INbL|]. cbn. lia.
    - exact CB.
    -  
      eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. eapply wbelow_disjoint; [exact FW|]. cbn. unfold RERRNO. lia.
    -  
      eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact FW]. intros [l h] [F1 F2]. cbn [fst snd] in F1, F2 |- *. unfold RAUXV_CELL. lia.
    - exists HA; exact LRX1.
    -  
      unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. eapply wbelow_disjoint; [exact FW|].
      rewrite vcells_size. unfold S_V_OFF. lia.
    - exact REL.
    - exact WF.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact GZ.
  Qed.


  Theorem LibRepCur_def_cells_r2_ok : LibRepCur_def_cells_r2_stmt LIB hpP.
  Proof using rc srep_def srep_inf trep tfp SDC.
    unfold LibRepCur_def_cells_r2_stmt.
    intros F d st m c slot z ds AOK MI SLT HPS.
    destruct (slot_strm_minv F d st m c slot (ZO_def z ds) AOK MI SLT HPS eq_refl)
      as (LA & LBL & HA & blk & LRX & HP & INb & EPV & SZ & TOP & A0 & SREP).
    split; [lia|]. split; [lia|]. exact (SDC _ _ _ _ _ _ SREP).
  Qed.

  Theorem LibRepCur_def_rdi_r2_ok : LibRepCur_def_rdi_r2_stmt LIB hpP.
  Proof using rc srep_def srep_inf trep tfp SREP_DEF_RDI_P.
    unfold LibRepCur_def_rdi_r2_stmt.
    intros F d st m c slot z ds AOK MI SLT HPS.
    destruct (slot_strm_minv F d st m c slot (ZO_def z ds) AOK MI SLT HPS eq_refl)
      as (LA & LBL & HA & blk & LRX & HP & INb & EPV & SZ & TOP & A0 & SREP).
    exact (SREP_DEF_RDI_P _ _ _ _ _ _ SREP).
  Qed.

  Theorem LibRepCur_def_cnt_r2_ok : LibRepCur_def_cnt_r2_stmt LIB hpP.
  Proof using rc srep_def srep_inf trep tfp SREP_DEF_ZS_P.
    unfold LibRepCur_def_cnt_r2_stmt.
    intros F d st m c slot z ds AOK MI SLT HPS.
    destruct (slot_strm_minv F d st m c slot (ZO_def z ds) AOK MI SLT HPS eq_refl)
      as (LA & LBL & HA & blk & LRX & HP & INb & EPV & SZ & TOP & A0 & SREP).
    destruct (SREP_DEF_ZS_P _ _ _ _ _ _ SREP) as (S & ZS).
    unfold ZRepP.zsrep, ZRepP.zsrep_hz in ZS.
    destruct ZS as (_ & _ & _ & _ & T1 & T2 & T3 & T4 & _ & _ & R1 & R2 & R3 & R4 & _).
    unfold zs_cntR. exact (conj T1 (conj T2 (conj T3 (conj T4 (conj R1 (conj R2 (conj R3 R4))))))).
  Qed.

   
  Theorem LibRepCur_def_frame_r2_ok : LibRepCur_def_frame_r2_stmt LIB hpP.
  Proof using rc srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame trep_fp SDCF.
    unfold LibRepCur_def_frame_r2_stmt.
    intros F d st m m' c slot z ds ni ai no ao AOK MI SLT HPS MU WM MI' CW.
    destruct (slot_strm_minv F d st m c slot (ZO_def z ds) AOK MI SLT HPS eq_refl)
      as (LA & LBL & HA & blk & LRX & HP & INb & EPV & SZ & TOP & A0 & _).
    pose proof ATOP_hi as AH.
    refine (minvc_strm_write
              F d st m m' c slot (ZO_def z ds) _ AOK MI SLT HPS eq_refl MU WM MI' _ _).
    - unfold wbelow, cur_ivlsR. change AddrPS.o_z_stream__next_in with 0. change AddrPS.o_z_stream__avail_in with 8.
      change AddrPS.o_z_stream__next_out with 24. change AddrPS.o_z_stream__avail_out with 32. repeat constructor; cbn; lia.
    - intros LBL' HA' BLKS SREPm.
      apply (SDCF m m' _ HA' _ z ds SREPm).
      + intros a [[FS NC]|FB]; [| exact (BLKS a FB)].
        unfold fp_strm in FS. change (Z.of_N SIZEOF_z_stream) with 112 in FS.
        apply MU. rewrite wa_unsigned by lia. unfold cur_ivlsR. cbn [outside]. unfold ZRepLawsP.cur_ivlP in NC.
        change AddrPS.o_z_stream__next_in with 0 in NC |- *. change AddrPS.o_z_stream__avail_in with 8 in NC |- *.
        change AddrPS.o_z_stream__next_out with 24 in NC |- *. change AddrPS.o_z_stream__avail_out with 32 in NC |- *.
        split; [lia| split; [lia| exact I]].
      + exists ni, ai, no, ao. exact CW.
  Qed.
End LibRepCurDefProof.
