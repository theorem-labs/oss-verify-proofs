(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdEndWalkUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SymPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP ZRepLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 GzHeader DeflateDeq.
Import -(notations) DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.                                                                                       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import HookP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import HookRawP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiCopyWalkP ZiEndWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdModelU.                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRawU.                                           
Import ZdRawU(land3_mod4, dstatus_ok, dbound_fixed, dbound_store, dbound_res, dbound_res_tight, dbound_res_store,
  dbound_res_fixed, gz_strl, dwrap_hdr, sx32_add2_lo32, hcrc2, dwrap_nohdr, dwrap, dbound_bad).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRawP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitHookP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdEndWalk1P ZdInitEndP ZdInitFailP ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdCopyRawP ZdCopyRaw2P ZdCopyModelP ZdCopyRepP ZdCopySrcP ZdCopyRep2P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_wviewP.                                                         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14 DeflPend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdEndWalkU.                                                               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocTree.
                                                                                                                   
                                          
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import LiaTuning.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeqCopyU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiCopyKU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdEndWalk1U.                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMalloc_iface.                                                                 
Module RPI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require HookRawPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitHookPE ZdCopyE0.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.                                                                                                         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.                                                     
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
                                                                                                                   
                                                                                                                  
                                                                                                  
Lemma le8_of_bytesKP_s7 : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 8))%Z with (2^64)%Z in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.Z_to_le_bytes_to_Z.
Qed.
Lemma rw_C8_of_wviewP_s7 : forall (m : mem) A, 0 <= A -> A + 8 <= 2^64 -> (A + 8 <= AddrPS.img_lo \/ AddrPS.img_hi <= A) ->
  (forall a, A <= a < A + 8 -> wview psegsS m (wa a) <> None) -> exists w, rw_cells psegsS m A [C8 w].
Proof.
  intros m A H0 H1 HR W. destruct (PA_wviewP.rw_cb_of_wviewP m A 8 H0 H1 HR W) as (bs & [[Hwf Hb] Hw]).
  exists (le_bytes_to_word bs). destruct Hwf as [HL _]. cbn in HL.
  split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite app_nil_r in Hb |- *. rewrite le8_of_bytesKP_s7 by exact HL. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

                                                                          
Ltac hl := unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *; lia.

                                                                       
Lemma deq_core : forall s t, ZdDeqU.DEQs s t ->
  ds_status t = ds_status s /\ ds_w_size t = ds_w_size s /\ ds_hash_size t = ds_hash_size s
  /\ ds_lit_bufsize t = ds_lit_bufsize s /\ ds_gzhead t = ds_gzhead s /\ ds_wrap t = ds_wrap s.
Proof.
  intros s t (DR & _). unfold DeflateDeq.DREL, DeflateDeq.DRELh, DeflateDeq.dcoreq in DR. destruct DR as (C & _).
                                                                                                                                          
                                                                                                                           
  pose proof (f_equal (fun x => match x with
      (st, _, _, _, wr, g, _, _, ws, _, _, _, _, hs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
       lb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) => (st, ws, hs, lb, g, wr) end) C) as P.
  clear C. cbv beta iota in P.
  injection P; intros; repeat split; first [ assumption | (symmetry; assumption) | congruence ].
Qed.

                                                                         
Lemma grant_blk : forall (d : DS) LB LBL b ptr n, ZRepP.grant_at (bmap (d_blocks d) LBL) b ptr n ->
  exists blk, In blk (LB ++ LBL) /\ blk_addr blk <= ptr /\ ptr + n <= blk_addr blk + blk_size blk.
Proof.
  intros d LB LBL b ptr n (blk & L & E & R). exists blk.
  split; [apply in_or_app; right; exact (bmap_In _ _ _ _ L)|]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR in E. lia.
Qed.

Lemma sgrant_blk : forall (d : DS) LB LBL ob ptr n, ZdRepP.sgrant_at (bmap (d_blocks d) LBL) ob ptr n ->
  exists blk, In blk (LB ++ LBL) /\ blk_addr blk <= ptr /\ ptr + n <= blk_addr blk + blk_size blk.
Proof. intros d LB LBL ob ptr n (b & _ & G). exact (grant_blk d LB LBL b ptr n G). Qed.

                                                                          
Lemma front_keep : forall NB NL (T : list (N * (bptr * Z))) L F1 F2 b, lbl_rel NB NL -> map fst NB = F1 ++ F2 -> In b L ->
  In b (lrems F1 (NB ++ T) (NL ++ L)).
Proof.
  induction NB as [|[i [p k]] NB IH]; intros [|blk NL] T L F1 F2 b R E Hb; cbn in R; try contradiction.
  - destruct F1 as [|f F1]; cbn in E; [|discriminate]. cbn. exact Hb.
  - destruct R as (_ & _ & R). destruct F1 as [|f F1]; [cbn [lrems]; apply in_or_app; right; exact Hb|].
    cbn [map app] in E. injection E as Ef E. subst f.
    cbn [app lrems]. unfold brem. cbn [blk_lookup blk_remove lrem]. rewrite !N.eqb_refl.
    exact (IH NL T L F1 F2 b R E Hb).
Qed.

                                      
Lemma bmap_key_lt : forall (T : list (N * (bptr * Z))) L b blk n, ids_ok T n -> bmap T L b = Some blk -> Z.of_N b < n.
Proof.
  intros T L b blk n (FI & _). revert L. induction T as [|[k x] T IH]; intros [|y L] BM; cbn in BM; try discriminate.
  apply Forall_cons_iff in FI as [F0 FI]. cbn [fst] in F0.
  destruct (N.eqb_spec k b) as [<-|NE]; [exact F0| exact (IH FI L BM)].
Qed.

                                                                   
Lemma def_old : forall (L : list (N * (bptr * Z))) LBL dt S p n, ids_ok L n ->
  ZRepP.grant_at_hz 32 (bmap L LBL) (ds_self_blk dt) S 5968 ->
  ZdRepP.sgrant_at_hz 32 (bmap L LBL) (ds_window_blk dt) (DSLayout.p_window p) (arr_len (ds_window dt)) ->
  ZdRepP.sgrant_at_hz 32 (bmap L LBL) (ds_prev_blk dt) (DSLayout.p_prev p) (2 * arr_len (ds_prev dt)) ->
  ZdRepP.sgrant_at_hz 32 (bmap L LBL) (ds_head_blk dt) (DSLayout.p_head p) (2 * arr_len (ds_head dt)) ->
  ZdRepP.sgrant_at_hz 32 (bmap L LBL) (ds_pending_buf_blk dt) (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf dt)) ->
  forall b, In b (def_blks dt) -> Z.of_N b < n.
Proof.
  intros L LBL dt S p n IDS (bs & Es & _) (w & Ew & (bw & Ebw & _)) (q & Eq & (bq & Ebq & _)) (h & Eh & (bh & Ebh & _))
    (u & Eu & (bu & Ebu & _)) b Hb.
  unfold def_blks in Hb. rewrite Ew, Eq, Eh, Eu in Hb. cbn [oblk app In] in Hb.
  destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]]; eapply bmap_key_lt; eassumption.
Qed.

Section Z4.
  Context {rc : runConstT}.
                                                                                  
Lemma zs_zs4 : forall (m : mem) A z0 st za zf opq z1, rw_cells psegsS m A (ZiCopyWalkP.zs_cells z0 st za zf opq z1) ->
  rw_cells psegsS m (A + 56) (ZiEndWalkP.zs4_cells st za zf opq).
Proof using .
  intros m A z0 st za zf opq z1 H. apply zs_cells_split in H. destruct H as (_ & H56 & H64 & H72 & H80 & _).
  unfold ZiEndWalkP.zs4_cells. rewrite !rw_cells_cons2. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
  replace (A + 56 + 8) with (A + 64) by lia. replace (A + 64 + 8) with (A + 72) by lia.
  replace (A + 72 + 8) with (A + 80) by lia.
  exact (conj H56 (conj H64 (conj H72 H80))).
Qed.
End Z4.

                                                                                                                 
                                                                                                                      
                                                       
Section SK.
  Context {rc : runConstT}.
Lemma src_keep : forall st (m m' : mem) (d : DS) LB LBL HA pv z ds SP pd nb NL,
  ZdRepP.srep_def m (bmap (d_blocks d) LBL) HA pv z ds -> RHEAP st (LB ++ LBL) m ->
  rpres (LB ++ LBL) SP (ZdStmtDP.zdiX pd) m m' ->
  (forall a, pd <= a < pd + 112 -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a) ->
  (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) ->
  (forall b, In b (def_blks ds) -> bmap (nb ++ d_blocks d) (NL ++ LBL) b = bmap (d_blocks d) LBL b) ->
  ZdRepP.srep_def m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv z ds.
Proof using .
  intros st m m' d LB LBL HA pv z ds SP pd nb NL SR HP RP PDX PVB MAP.
  eapply ZdLawsP.srep_def_map_ok; [| intros b Hb; exact (MAP b Hb)].
  eapply ZdLawsP.srep_def_frame_ok; [exact SR|].
  assert (HEAP : forall a, in_block (LB ++ LBL) a -> ~ ZdStmtDP.zdiX pd a -> m' (wa a) = m (wa a)).
  { intros a IB NX. destruct IB as (b & Hb & B1 & B2).
    pose proof (RPI.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5).
    pose proof (@ATOP_hi rc) as AH.
    pose proof (RP a ltac:(lia) ltac:(right; right; exists b; split; [exact Hb| lia]) NX) as (E & _). exact E. }
  assert (NHX : forall a, in_block (LB ++ LBL) a -> ~ HookP.hook_X a).
  { intros a (b & Hb & B1 & B2) HX. apply ZdInitLibP.hook_X_img' in HX.
    pose proof (RPI.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
  intros a [FS|FB].
  - destruct PVB as (b & Hb & B1 & B2).
    assert (IB : in_block (LB ++ LBL) a)
      by (exists b; split; [exact Hb|]; unfold fp_strm in FS; replace (Z.of_N SIZEOF_z_stream) with 112 in FS by reflexivity; lia).
    apply HEAP; [exact IB|]. intros [X|X]; [| exact (NHX a IB X)].
    destruct (PDX a ltac:(unfold ZdStmtDP.ZSTRM_SIZE in X; lia)) as (Y & _). exact (Y FS).
  - destruct FB as (b & blk & Hb & Lb & B1 & B2).
    assert (IB : in_block (LB ++ LBL) a)
      by (exists blk; split; [apply in_or_app; right; exact (bmap_In _ _ _ _ Lb)| lia]).
    apply HEAP; [exact IB|]. intros [X|X]; [| exact (NHX a IB X)].
    destruct (PDX a ltac:(unfold ZdStmtDP.ZSTRM_SIZE in X; lia)) as (_ & Y). apply Y. exists b, blk. auto.
Qed.

                                                        
Lemma pd_apart_fp : forall pd pv L ids R k,
  (forall a, pd <= a < pd + 112 -> ~ fp_strm pv a /\ ~ fp_blks L ids a) ->
  (forall x, R <= x < R + k -> fp_strm pv x \/ fp_blks L ids x) -> 0 < k -> pd + 112 <= R \/ R + k <= pd.
Proof using .
  intros pd pv L ids R k PDX IN K0.
  destruct (Z_le_gt_dec (pd + 112) R) as [L1|L1]; [left; exact L1|].
  destruct (Z_le_gt_dec (R + k) pd) as [L2|L2]; [right; exact L2| exfalso].
  set (x := Z.max pd R). destruct (PDX x ltac:(unfold x; lia)) as (N1 & N2).
  destruct (IN x ltac:(unfold x; lia)) as [F|F]; [exact (N1 F)| exact (N2 F)].
Qed.

                                                              
Lemma grant_fp : forall L b ptr n ids x, ZRepP.grant_at L b ptr n -> In b ids -> ptr <= x < ptr + n -> fp_blks L ids x.
Proof using . intros L b ptr n ids x G I X. exact (ZRepLawsP.grant_in L b ptr n x ids G I X). Qed.

Lemma sgrant_fp : forall L ob ptr n ids x, ZdRepP.sgrant_at L ob ptr n -> (forall b, ob = Some b -> In b ids) ->
  ptr <= x < ptr + n -> fp_blks L ids x.
Proof using . intros L ob ptr n ids x G I X. exact (ZdLawsP.sgrant_in L ob ptr n x ids G I X). Qed.

                                                                                                                   
Definition srcf (m : mem) (pv S : Z) (cs : ZdCopyRawP.dcs) (z0 z1 : list byte) (ws hs lb : Z)
    (wsrc psrc hsrc bsrc : list byte) : Prop :=
  rw_cells psegsS m S (ZdCopyRawP.dc_cells cs)
  /\ rw_cells psegsS m pv (ZiCopyWalkP.zs_cells z0 S AddrPS.f_fa_zalloc_hook AddrPS.f_fa_zfree_hook 0 z1)
  /\ rw_cells psegsS m (ZdCopyRawP.c_win cs) [CB (Z.to_nat (2 * ws)) wsrc]
  /\ rw_cells psegsS m (ZdCopyRawP.c_prv cs) [CB (Z.to_nat (2 * ws)) psrc]
  /\ rw_cells psegsS m (ZdCopyRawP.c_hd cs) [CB (Z.to_nat (2 * hs)) hsrc]
  /\ rw_cells psegsS m (ZdCopyRawP.c_pb cs) [CB (Z.to_nat (4 * lb)) bsrc].

                                        
Definition srcf_ivls (pv S : Z) (cs : ZdCopyRawP.dcs) (ws hs lb : Z) : list (Z * Z) :=
  [(S, 5968); (pv, 112); (ZdCopyRawP.c_win cs, 2 * ws); (ZdCopyRawP.c_prv cs, 2 * ws); (ZdCopyRawP.c_hd cs, 2 * hs);
   (ZdCopyRawP.c_pb cs, 4 * lb)].

Lemma srcf_rp : forall (m m' : mem) LB SP (X : Z -> Prop) pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc,
  srcf m pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc -> rpres LB SP X m m' -> 0 <= ws -> 0 <= hs -> 0 <= lb ->
  Forall (fun iv => rclient_range LB SP (fst iv) (snd iv) /\ forall a, fst iv <= a < fst iv + snd iv -> ~ X a)
         (srcf_ivls pv S cs ws hs lb) ->
  srcf m' pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc.
Proof using .
  intros m m' LB SP X pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc (C1 & C2 & C3 & C4 & C5 & C6) RP W0 H0 L0 FA.
  unfold srcf_ivls in FA.
  repeat match type of FA with Forall _ (_ :: _) => let F := fresh "F" in apply Forall_cons_iff in FA; destruct FA as [F FA] end.
  cbn [fst snd] in *.
  split; [eapply rpres_rw_cells; [exact RP| exact C1| rewrite ZdCopyRepP.dc_cells_sizeZ; apply F| rewrite ZdCopyRepP.dc_cells_sizeZ; apply F]|].
  split; [eapply rpres_rw_cells; [exact RP| exact C2| rewrite zs_cells_size; apply F0| rewrite zs_cells_size; apply F0]|].
  split; [eapply rpres_rw_cells; [exact RP| exact C3| rewrite cb_size by lia; apply F1| rewrite cb_size by lia; apply F1]|].
  split; [eapply rpres_rw_cells; [exact RP| exact C4| rewrite cb_size by lia; apply F2| rewrite cb_size by lia; apply F2]|].
  split; [eapply rpres_rw_cells; [exact RP| exact C5| rewrite cb_size by lia; apply F3| rewrite cb_size by lia; apply F3]|].
  eapply rpres_rw_cells; [exact RP| exact C6| rewrite cb_size by lia; apply F4| rewrite cb_size by lia; apply F4].
Qed.

Lemma srcf_tr : forall (m m' : mem) W pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc,
  srcf m pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc -> munch W m m' -> wmono psegsS m m' -> 0 <= ws -> 0 <= hs -> 0 <= lb ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv)) (srcf_ivls pv S cs ws hs lb) ->
  srcf m' pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc.
Proof using .
  intros m m' W pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc (C1 & C2 & C3 & C4 & C5 & C6) MU WM W0 H0 L0 FA.
  unfold srcf_ivls in FA.
  repeat match type of FA with Forall _ (_ :: _) => let F := fresh "F" in apply Forall_cons_iff in FA; destruct FA as [F FA] end.
  cbn [fst snd] in *.
  split; [eapply rw_cells_transport_n; [apply ZdCopyRepP.dc_cells_sizeZ| exact C1| exact MU| exact WM| exact F]|].
  split; [eapply rw_cells_transport_n; [apply zs_cells_size| exact C2| exact MU| exact WM| exact F0]|].
  split; [eapply rw_cells_transport_n; [apply cb_size; lia| exact C3| exact MU| exact WM| exact F1]|].
  split; [eapply rw_cells_transport_n; [apply cb_size; lia| exact C4| exact MU| exact WM| exact F2]|].
  split; [eapply rw_cells_transport_n; [apply cb_size; lia| exact C5| exact MU| exact WM| exact F3]|].
  eapply rw_cells_transport_n; [apply cb_size; lia| exact C6| exact MU| exact WM| exact F4].
Qed.

                                                                                                               
Lemma srcf_hk : forall (m m' : mem) L L0 SP pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc,
  srcf m pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc -> rpres L SP HookP.hook_X m m' -> (forall b, In b L0 -> In b L) ->
  0 <= ws -> 0 <= hs -> 0 <= lb ->
  Forall (fun iv => (exists b, In b L0 /\ blk_addr b <= fst iv /\ fst iv + snd iv <= blk_addr b + blk_size b)
                    /\ forall a, fst iv <= a < fst iv + snd iv -> ~ HookP.hook_X a) (srcf_ivls pv S cs ws hs lb) ->
  srcf m' pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc.
Proof using .
  intros m m' L L0 SP pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc SR RP INC W0 H0 L0' FA.
  eapply srcf_rp; [exact SR| exact RP| exact W0| exact H0| exact L0'|].
  eapply Forall_impl; [| exact FA]. intros [R k] ((b & Hb & B1 & B2) & NX). cbn [fst snd] in *.
  split; [right; right; exists b; split; [exact (INC b Hb)| lia]| exact NX].
Qed.

                                                                                            
Lemma src_disj : forall st P R (m : mem) W ivs, RHEAP st (P ++ R) m ->
  Forall (fun w : Z * Z => exists bn, In bn P /\ blk_addr bn <= fst w /\ snd w <= blk_addr bn + blk_size bn) W ->
  Forall (fun iv : Z * Z => exists b, In b R /\ blk_addr b <= fst iv /\ fst iv + snd iv <= blk_addr b + blk_size b) ivs ->
  Forall (fun iv : Z * Z => disjoint_from W (fst iv) (snd iv)) ivs.
Proof using .
  intros st P R m W ivs HP FW FI. pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
  eapply Forall_impl; [| exact FI]. intros [x k] (b & Hb & B1 & B2). cbn [fst snd] in *.
  eapply MallocTree.Forall_disjoint_from; [exact FW|]. intros lo hi (bn & Hbn & N1 & N2). cbn [fst snd] in N1, N2.
  assert (NE : blk_id bn <> blk_id b).
  { intros E. apply (ZdInitLibP.nodup_app_disj _ _ (blk_id bn) ND (in_map _ _ _ Hbn)). rewrite E. apply in_map. exact Hb. }
  destruct (RPI.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (in_or_app _ _ _ (or_introl Hbn))
              (in_or_app _ _ _ (or_intror Hb)) NE) as [D|D]; lia.
Qed.

                                                                                                                
Lemma src_disj' : forall st P R (m : mem) W ivs, RHEAP st (P ++ R) m ->
  Forall (fun w : Z * Z => exists bn, In bn P /\ blk_addr bn <= fst w /\ snd w <= blk_addr bn + blk_size bn) W ->
  Forall (fun iv : Z * Z => (exists b, In b R /\ blk_addr b <= fst iv /\ fst iv + snd iv <= blk_addr b + blk_size b)
                            \/ ATOP <= fst iv) ivs ->
  Forall (fun iv : Z * Z => disjoint_from W (fst iv) (snd iv)) ivs.
Proof using .
  intros st P R m W ivs HP FW FI. pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
  eapply Forall_impl; [| exact FI]. intros [x k] H. cbn [fst snd] in *.
  eapply MallocTree.Forall_disjoint_from; [exact FW|]. intros lo hi (bn & Hbn & N1 & N2). cbn [fst snd] in N1, N2.
  pose proof (RPI.RHEAP_block_range_proof _ _ _ bn HP (in_or_app _ _ _ (or_introl Hbn))) as (R1 & R2 & R3 & R4 & R5).
  destruct H as [(b & Hb & B1 & B2)|HA]; [| lia].
  assert (NE : blk_id bn <> blk_id b).
  { intros E. apply (ZdInitLibP.nodup_app_disj _ _ (blk_id bn) ND (in_map _ _ _ Hbn)). rewrite E. apply in_map. exact Hb. }
  destruct (RPI.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (in_or_app _ _ _ (or_introl Hbn))
              (in_or_app _ _ _ (or_intror Hb)) NE) as [D|D]; lia.
Qed.

Lemma apart_sym : forall a n b k, ZdCopyRaw2P.apart a n b k -> ZdCopyRaw2P.apart b k a n.
Proof using . unfold ZdCopyRaw2P.apart. intros. lia. Qed.

                                                                                          
Lemma aa5 : forall a1 n1 a2 n2 a3 n3 a4 n4 a5 n5, ZdRepP.all_apart [(a1, n1); (a2, n2); (a3, n3); (a4, n4); (a5, n5)] ->
  ZdCopyRaw2P.apart a1 n1 a2 n2 /\ ZdCopyRaw2P.apart a1 n1 a3 n3 /\ ZdCopyRaw2P.apart a1 n1 a4 n4
  /\ ZdCopyRaw2P.apart a1 n1 a5 n5 /\ ZdCopyRaw2P.apart a2 n2 a3 n3 /\ ZdCopyRaw2P.apart a2 n2 a4 n4
  /\ ZdCopyRaw2P.apart a2 n2 a5 n5 /\ ZdCopyRaw2P.apart a3 n3 a4 n4 /\ ZdCopyRaw2P.apart a3 n3 a5 n5
  /\ ZdCopyRaw2P.apart a4 n4 a5 n5.
Proof using .
  intros a1 n1 a2 n2 a3 n3 a4 n4 a5 n5 H. cbn [ZdRepP.all_apart] in H. unfold ZdCopyRaw2P.apart.
  destruct H as (F1 & F2 & F3 & F4 & _).
  repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H as [? H] end.
                                                                                                                                           
  cbn [fst snd] in *. first [ solve [ repeat split; assumption ] | tauto ].
Qed.

                                                                                 
Lemma new_old_apart : forall st P R (m : mem) bn b x k y j, RHEAP st (P ++ R) m -> In bn P -> In b R ->
  blk_addr bn <= x -> x + k <= blk_addr bn + blk_size bn -> blk_addr b <= y -> y + j <= blk_addr b + blk_size b ->
  ZdCopyRaw2P.apart x k y j.
Proof using .
  intros st P R m bn b x k y j HP Hbn Hb N1 N2 B1 B2. pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  unfold ZdCopyRaw2P.apart. rewrite map_app in ND.
  assert (NE : blk_id bn <> blk_id b).
  { intros E. apply (ZdInitLibP.nodup_app_disj _ _ (blk_id bn) ND (in_map _ _ _ Hbn)). rewrite E. apply in_map. exact Hb. }
  destruct (RPI.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (in_or_app _ _ _ (or_introl Hbn))
              (in_or_app _ _ _ (or_intror Hb)) NE) as [D|D]; lia.
Qed.

                                                                                                                       
                                                        
Lemma src_frame : forall st (m m' : mem) (d : DS) LB LBL SP pv ds pd,
  RHEAP st (LB ++ LBL) m -> rpres (LB ++ LBL) SP (ZdStmtDP.zdiX pd) m m' ->
  (forall a, pd <= a < pd + 112 -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a) ->
  (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) ->
  forall a, fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a -> m' (wa a) = m (wa a).
Proof using .
  intros st m m' d LB LBL SP pv ds pd HP RP PDX PVB.
  assert (HEAP : forall a, in_block (LB ++ LBL) a -> ~ ZdStmtDP.zdiX pd a -> m' (wa a) = m (wa a)).
  { intros a IB NX. destruct IB as (b & Hb & B1 & B2).
    pose proof (RPI.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5).
    pose proof (@ATOP_hi rc) as AH.
    pose proof (RP a ltac:(lia) ltac:(right; right; exists b; split; [exact Hb| lia]) NX) as (E & _). exact E. }
  assert (NHX : forall a, in_block (LB ++ LBL) a -> ~ HookP.hook_X a).
  { intros a (b & Hb & B1 & B2) HX. apply ZdInitLibP.hook_X_img' in HX.
    pose proof (RPI.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
  intros a [FS|FB].
  - destruct PVB as (b & Hb & B1 & B2).
    assert (IB : in_block (LB ++ LBL) a)
      by (exists b; split; [exact Hb|]; unfold fp_strm in FS; replace (Z.of_N SIZEOF_z_stream) with 112 in FS by reflexivity; lia).
    apply HEAP; [exact IB|]. intros [X|X]; [| exact (NHX a IB X)].
    destruct (PDX a ltac:(unfold ZdStmtDP.ZSTRM_SIZE in X; lia)) as (Y & _). exact (Y FS).
  - destruct FB as (b & blk & Hb & Lb & B1 & B2).
    assert (IB : in_block (LB ++ LBL) a)
      by (exists blk; split; [apply in_or_app; right; exact (bmap_In _ _ _ _ Lb)| lia]).
    apply HEAP; [exact IB|]. intros [X|X]; [| exact (NHX a IB X)].
    destruct (PDX a ltac:(unfold ZdStmtDP.ZSTRM_SIZE in X; lia)) as (_ & Y). apply Y. exists b, blk. auto.
Qed.

                                                                                             
Lemma src_keep_at : forall (m m' : mem) L HA pv z dt S p gh,
  ZdRepP.srep_at m L HA pv z dt S p gh ->
  (forall a, fp_strm pv a \/ fp_blks L (def_blks dt) a -> m' (wa a) = m (wa a)) ->
  ZdRepP.srep_at m' L HA pv z dt S p gh.
Proof using .
  intros m m' L HA pv z dt S p gh SAt AG.
  pose proof SAt as SA0.
  destruct SA0 as (_ & PSTRM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & WZ) & _).
  apply (ZdLawsP.srep_at_frame_gen m m' L HA pv z dt S p gh SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (ZRepLawsP.zsrep_agree m m' pv S z ZS). intros x Hx. apply AG. left.
    unfold fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - rewrite PSTRM in WZ. eapply ZRepLawsP.wr_at_agree; [exact WZ|]. intros x Hx. apply AG. left.
    unfold fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.
End SK.

                                                                                         
Local Strategy expand [dd_tick].
                                                                           
                                                                                                                  
                                                                                                                     
                                                                  

Section ZF.
  Context {rc : runConstT}.
  Hypothesis ZFR : zfree_hook_raw.

  Lemma dc_zf : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d : DS) (st : PState)
      (LB : list block) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo ab : Z) (errv : word) (b : N) (p : bptr) (A n : Z),
    RHEAP st LB m -> In (p, A, n) LB -> blk_lookup b (d_blocks d) = Some (p, n) ->
    rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
    stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    (forall (st' : PState) (m' : mem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (lb_remove p LB) m' -> ps_so st' = ps_so st -> mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned sp) ->
       rw_cells psegsS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       rpres (lb_remove p LB) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegsS (replayD raw_malloc raw_free rest (sd_blocks d (blk_remove b (d_blocks d)))) st' Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR (ret_pc ra) fc None m' (seg_rom psegsS))) ->
    implM psegsS (replayD raw_malloc raw_free (ZF b :: rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (A + HOOK_HDR)) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrPS.f_fa_zfree_hook) fc None m (seg_rom psegsS)).
  Proof using ZFR.
    intros until n. intros HP INB LK ERR AUX MI ST ATL LOSP SPAB AB TP K.
    cbn [replayD]. apply implM_getD'. rewrite LK. cbn beta iota.
    apply implMD_bind_cps.
    eapply implMD_liftP.
    { eapply ZFR with (st := st) (LB := LB) (p := p) (A := A) (n := n) (lo := lo) (ab := ab) (errv := errv);
        [exact HP| exact INB| exact ERR| exact AUX| exact MI| exact ST| exact ATL| exact LOSP| exact SPAB| exact AB
        | exact TP]. }
    cbv beta. intros [] st2 ms2
      (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m2
       & E2 & HP2 & SO2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
    subst ms2. apply evt_done. apply implM_modify_seq.
    exact (K st2 m2 t0a t1a t2a a0a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a HP2 SO2 MI2 ST2 ERR2 AUX2 RP2).
  Qed.
End ZF.

                                                                           
                                                                                                                     
                                                                                                                        
                                                                                                                     
                                                                                 

Definition dcu_carry (m : mem) (pv S za opq NS pd FRA : Z) (z0 z1 : list byte) (c : ZdCopyRawP.dcs) (FRc : list cell)
    (dst : word) : Prop :=
  rw_cells psegsS m pv (ZiCopyWalkP.zs_cells z0 S za AddrPS.f_fa_zfree_hook opq z1)
  /\ rw_cells psegsS m NS (ZdCopyRawP.dc_cells c) /\ rw_cells psegsS m FRA FRc /\ rw_cells psegsS m (pd + 56) [C8 dst].

Lemma dcu_carry_pres : forall (m m' : mem) LK SP pv S za opq NS pd FRA z0 z1 c FRc dst,
  dcu_carry m pv S za opq NS pd FRA z0 z1 c FRc dst -> rpres LK SP (fun _ => False) m m' ->
  rclient_range LK SP pv 112 -> rclient_range LK SP NS 5968 -> rclient_range LK SP FRA (Z.of_nat (cells_size FRc)) ->
  rclient_range LK SP (pd + 56) 8 ->
  dcu_carry m' pv S za opq NS pd FRA z0 z1 c FRc dst.
Proof.
  intros m m' LK SP pv S za opq NS pd FRA z0 z1 c FRc dst (ZS & NC & FR & DC) RP RZ RN RF RD.
  refine (conj _ (conj _ (conj _ _))).
  - eapply rpres_rw_cells; [exact RP| exact ZS| exact RZ| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact NC| exact RN| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact FR| exact RF| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact DC| exact RD| intros a _ []].
Qed.

Lemma zfh_range : 0 <= AddrPS.f_fa_zfree_hook < 2^64.
Proof. lia. Qed.

Section Slots.
  Context {rc : runConstT}.
  Hypothesis ZFR : zfree_hook_raw.

                                                                    
  Local Ltac slot_hook HP INB LK0 ERR AUX MI ST ATL LOSP SPAB AB TP retaddr :=
    apply evt_done;
    eapply (dc_zf ZFR); [exact HP| exact INB| exact LK0| exact ERR| exact AUX| exact MI| exact ST| exact ATL| exact LOSP
                         | exact SPAB| exact AB| exact TP| ];
    intros ?st' ?m' ?t0' ?t1' ?t2' ?a0' ?a1' ?a2' ?a3' ?a4' ?a5' ?a6' ?a7' ?t3' ?t4' ?t5' ?t6' ?HP' ?SO' ?MI' ?ST' ?ERR'
      ?AUX' ?RP';
    rewrite (ret_pc_even retaddr) by lia.

  Lemma dcu_slot_b : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d : DS) (st : PState)
      (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 dst : word)
      (lo ab pv S za opq NS pd FRA B : Z) (errv : word) (z0 z1 : list byte) (c : ZdCopyRawP.dcs) (FRc : list cell)
      (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
    stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    0 < pv -> pv + 2^8 <= 2^64 -> 0 <= opq < 2^64 -> 0 <= B < 2^64 ->
    dcu_carry m pv S za opq NS pd FRA z0 z1 c FRc dst ->
    (forall b, In b LK -> In b (ZdEndWalkU.de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) pv 112 -> rclient_range LK (bv_unsigned sp) NS 5968 ->
    rclient_range LK (bv_unsigned sp) FRA (Z.of_nat (cells_size FRc)) -> rclient_range LK (bv_unsigned sp) (pd + 56) 8 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_slot d LB ob p A n B ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (ZdEndWalkU.de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegsS m' ->
       stk psegsS m' lo (bv_unsigned sp) -> rw_cells psegsS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       dcu_carry m' pv S za opq NS pd FRA z0 z1 c FRc dst ->
       rpres (ZdEndWalkU.de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegsS (replayD raw_malloc raw_free rest (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 pv) s3 s4 s5
                  s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x26c))) fc None m' (seg_rom psegsS))) ->
    implM psegsS (replayD raw_malloc raw_free (ZdEndWalkU.oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 B) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 pv) s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x25c))) fc None m (seg_rom psegsS)).
  Proof using ZFR.
    intros until n. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP PV0 PVH OPQ BR CAR KEEP RZ RN RF RD SLOT K.
    pose proof zfh_range as ZFH. pose proof CAR as (ZV & _ & _ & _).
    destruct ob as [b|]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_slot ZdEndWalkU.oZF app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_d ZdEndWalkU.de_lb] in *.
    - destruct SLOT as (LK0 & INB & EB).
      apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_b _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S za AddrPS.f_fa_zfree_hook opq B z0 z1);
        [lia| lia| lia| lia| lia| exact ZV| intros E; exfalso; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR in EB;
         pose proof (RPI.RHEAP_block_range_proof _ _ _ (p, A, n) HP INB) as (RA1 & _);
         cbn [blk_addr blk_size fst snd] in RA1; lia| intros _].
      zstep. subst B.
      slot_hook HP INB LK0 ERR AUX MI ST ATL LOSP SPAB AB TP (symaddr ((SymPS.s_deflateCopy + 0x26c)%Z)).
      eapply K; try eassumption.
      eapply dcu_carry_pres; [exact CAR| eapply rpres_weaken; [exact RP'| apply Z.le_refl| exact KEEP| intros ? Hf; exact Hf]
                             | exact RZ| exact RN| exact RF| exact RD].
    - subst B.
      apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_b _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S za AddrPS.f_fa_zfree_hook opq 0 z0 z1);
        [lia| lia| lia| lia| lia| exact ZV| intros _| intros E; exfalso; lia].
      apply evt_done. eapply K; [exact HP| reflexivity| exact MI| exact ST| exact ERR| exact AUX| exact CAR| apply rpres_refl].
  Qed.
End Slots.

Section Slots2.
  Context {rc : runConstT}.
  Hypothesis ZFR : zfree_hook_raw.

  Local Ltac slot_hook HP INB LK0 ERR AUX MI ST ATL LOSP SPAB AB TP retaddr :=
    apply evt_done;
    eapply (dc_zf ZFR); [exact HP| exact INB| exact LK0| exact ERR| exact AUX| exact MI| exact ST| exact ATL| exact LOSP
                         | exact SPAB| exact AB| exact TP| ];
    intros ?st' ?m' ?t0' ?t1' ?t2' ?a0' ?a1' ?a2' ?a3' ?a4' ?a5' ?a6' ?a7' ?t3' ?t4' ?t5' ?t6' ?HP' ?SO' ?MI' ?ST' ?ERR'
      ?AUX' ?RP';
    rewrite (ret_pc_even retaddr) by lia.

  Lemma dcu_slot_h : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d : DS) (st : PState)
      (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 dst : word)
      (lo ab pv S za opq NS pd FRA : Z) (errv : word) (z0 z1 : list byte) (c : ZdCopyRawP.dcs) (FRc : list cell)
      (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
    stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    0 < pv -> pv + 2^8 <= 2^64 -> 0 <= opq < 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 ->
    0 <= ZdCopyRawP.c_hd c < 2^64 ->
    dcu_carry m pv S za opq NS pd FRA z0 z1 c FRc dst ->
    (forall b, In b LK -> In b (ZdEndWalkU.de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) pv 112 -> rclient_range LK (bv_unsigned sp) NS 5968 ->
    rclient_range LK (bv_unsigned sp) FRA (Z.of_nat (cells_size FRc)) -> rclient_range LK (bv_unsigned sp) (pd + 56) 8 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_slot d LB ob p A n (ZdCopyRawP.c_hd c) ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (ZdEndWalkU.de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegsS m' ->
       stk psegsS m' lo (bv_unsigned sp) -> rw_cells psegsS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       dcu_carry m' pv S za opq NS pd FRA z0 z1 c FRc dst ->
       rpres (ZdEndWalkU.de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegsS (replayD raw_malloc raw_free rest (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 pv)
                  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x288))) fc None m' (seg_rom psegsS))) ->
    implM psegsS (replayD raw_malloc raw_free (ZdEndWalkU.oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 pv) s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x26c))) fc None m (seg_rom psegsS)).
  Proof using ZFR.
    intros until n. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP PV0 PVH OPQ N0 NH FR CAR KEEP RZ RN RF RD SLOT K.
    pose proof zfh_range as ZFH. pose proof CAR as (ZV & NC & _ & _).
    destruct ob as [b|]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_slot ZdEndWalkU.oZF app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_d ZdEndWalkU.de_lb] in *.
    - destruct SLOT as (LK0 & INB & EB).
      pose proof (RPI.RHEAP_block_range_proof _ _ _ (p, A, n) HP INB) as (RA1 & _).
      cbn [blk_addr blk_size fst snd] in RA1.
      apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_h _ m F fc ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S NS za AddrPS.f_fa_zfree_hook opq z0 z1 c);
        [lia| lia| lia| lia| lia| lia| lia| exact ZV| exact NC| intros E; exfalso; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR in EB; lia| intros _].
      zstep. rewrite EB.
      slot_hook HP INB LK0 ERR AUX MI ST ATL LOSP SPAB AB TP (symaddr ((SymPS.s_deflateCopy + 0x284)%Z)).
      apply implM_prefix'. apply ZdCopyRawP.dc_free_h_ret. apply evt_done.
      eapply K; try eassumption.
      eapply dcu_carry_pres; [exact CAR| eapply rpres_weaken; [exact RP'| apply Z.le_refl| exact KEEP| intros ? Hf; exact Hf]
                             | exact RZ| exact RN| exact RF| exact RD].
    - apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_h _ m F fc ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S NS za AddrPS.f_fa_zfree_hook opq z0 z1 c);
        [lia| lia| lia| lia| lia| lia| lia| exact ZV| exact NC| intros _| intros E; exfalso; lia].
      apply evt_done. eapply K; [exact HP| reflexivity| exact MI| exact ST| exact ERR| exact AUX| exact CAR| apply rpres_refl].
  Qed.


  Lemma dcu_slot_p : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d : DS) (st : PState)
      (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 dst : word)
      (lo ab pv S za opq NS pd FRA : Z) (errv : word) (z0 z1 : list byte) (c : ZdCopyRawP.dcs) (FRc : list cell)
      (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
    stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    0 < pv -> pv + 2^8 <= 2^64 -> 0 <= opq < 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 ->
    0 <= ZdCopyRawP.c_prv c < 2^64 ->
    dcu_carry m pv S za opq NS pd FRA z0 z1 c FRc dst ->
    (forall b, In b LK -> In b (ZdEndWalkU.de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) pv 112 -> rclient_range LK (bv_unsigned sp) NS 5968 ->
    rclient_range LK (bv_unsigned sp) FRA (Z.of_nat (cells_size FRc)) -> rclient_range LK (bv_unsigned sp) (pd + 56) 8 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_slot d LB ob p A n (ZdCopyRawP.c_prv c) ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (ZdEndWalkU.de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegsS m' ->
       stk psegsS m' lo (bv_unsigned sp) -> rw_cells psegsS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       dcu_carry m' pv S za opq NS pd FRA z0 z1 c FRc dst ->
       rpres (ZdEndWalkU.de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegsS (replayD raw_malloc raw_free rest (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 pv)
                  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x2a0))) fc None m' (seg_rom psegsS))) ->
    implM psegsS (replayD raw_malloc raw_free (ZdEndWalkU.oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 pv) s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x288))) fc None m (seg_rom psegsS)).
  Proof using ZFR.
    intros until n. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP PV0 PVH OPQ N0 NH FR CAR KEEP RZ RN RF RD SLOT K.
    pose proof zfh_range as ZFH. pose proof CAR as (ZV & NC & _ & _).
    destruct ob as [b|]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_slot ZdEndWalkU.oZF app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_d ZdEndWalkU.de_lb] in *.
    - destruct SLOT as (LK0 & INB & EB).
      pose proof (RPI.RHEAP_block_range_proof _ _ _ (p, A, n) HP INB) as (RA1 & _).
      cbn [blk_addr blk_size fst snd] in RA1.
      apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_p _ m F fc ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S NS za AddrPS.f_fa_zfree_hook opq z0 z1 c);
        [lia| lia| lia| lia| lia| lia| lia| exact ZV| exact NC| intros E; exfalso; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR in EB; lia| intros _].
      zstep. rewrite EB.
      slot_hook HP INB LK0 ERR AUX MI ST ATL LOSP SPAB AB TP (symaddr ((SymPS.s_deflateCopy + 0x29c)%Z)).
      apply implM_prefix'. apply ZdCopyRawP.dc_free_p_ret. apply evt_done.
      eapply K; try eassumption.
      eapply dcu_carry_pres; [exact CAR| eapply rpres_weaken; [exact RP'| apply Z.le_refl| exact KEEP| intros ? Hf; exact Hf]
                             | exact RZ| exact RN| exact RF| exact RD].
    - apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_p _ m F fc ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S NS za AddrPS.f_fa_zfree_hook opq z0 z1 c);
        [lia| lia| lia| lia| lia| lia| lia| exact ZV| exact NC| intros _| intros E; exfalso; lia].
      apply evt_done. eapply K; [exact HP| reflexivity| exact MI| exact ST| exact ERR| exact AUX| exact CAR| apply rpres_refl].
  Qed.


  Lemma dcu_slot_w : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d : DS) (st : PState)
      (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 dst : word)
      (lo ab pv S za opq NS pd FRA : Z) (errv : word) (z0 z1 : list byte) (c : ZdCopyRawP.dcs) (FRc : list cell)
      (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
    stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    0 < pv -> pv + 2^8 <= 2^64 -> 0 <= opq < 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 ->
    0 <= ZdCopyRawP.c_win c < 2^64 ->
    dcu_carry m pv S za opq NS pd FRA z0 z1 c FRc dst ->
    (forall b, In b LK -> In b (ZdEndWalkU.de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) pv 112 -> rclient_range LK (bv_unsigned sp) NS 5968 ->
    rclient_range LK (bv_unsigned sp) FRA (Z.of_nat (cells_size FRc)) -> rclient_range LK (bv_unsigned sp) (pd + 56) 8 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_slot d LB ob p A n (ZdCopyRawP.c_win c) ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (ZdEndWalkU.de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegsS m' ->
       stk psegsS m' lo (bv_unsigned sp) -> rw_cells psegsS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       dcu_carry m' pv S za opq NS pd FRA z0 z1 c FRc dst ->
       rpres (ZdEndWalkU.de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegsS (replayD raw_malloc raw_free rest (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 pv)
                  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x2b8))) fc None m' (seg_rom psegsS))) ->
    implM psegsS (replayD raw_malloc raw_free (ZdEndWalkU.oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 pv) s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x2a0))) fc None m (seg_rom psegsS)).
  Proof using ZFR.
    intros until n. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP PV0 PVH OPQ N0 NH FR CAR KEEP RZ RN RF RD SLOT K.
    pose proof zfh_range as ZFH. pose proof CAR as (ZV & NC & _ & _).
    destruct ob as [b|]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_slot ZdEndWalkU.oZF app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_d ZdEndWalkU.de_lb] in *.
    - destruct SLOT as (LK0 & INB & EB).
      pose proof (RPI.RHEAP_block_range_proof _ _ _ (p, A, n) HP INB) as (RA1 & _).
      cbn [blk_addr blk_size fst snd] in RA1.
      apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_w _ m F fc ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S NS za AddrPS.f_fa_zfree_hook opq z0 z1 c);
        [lia| lia| lia| lia| lia| lia| lia| exact ZV| exact NC| intros E; exfalso; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR in EB; lia| intros _].
      zstep. rewrite EB.
      slot_hook HP INB LK0 ERR AUX MI ST ATL LOSP SPAB AB TP (symaddr ((SymPS.s_deflateCopy + 0x2b4)%Z)).
      apply implM_prefix'. apply ZdCopyRawP.dc_free_w_ret. apply evt_done.
      eapply K; try eassumption.
      eapply dcu_carry_pres; [exact CAR| eapply rpres_weaken; [exact RP'| apply Z.le_refl| exact KEEP| intros ? Hf; exact Hf]
                             | exact RZ| exact RN| exact RF| exact RD].
    - apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_w _ m F fc ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S NS za AddrPS.f_fa_zfree_hook opq z0 z1 c);
        [lia| lia| lia| lia| lia| lia| lia| exact ZV| exact NC| intros _| intros E; exfalso; lia].
      apply evt_done. eapply K; [exact HP| reflexivity| exact MI| exact ST| exact ERR| exact AUX| exact CAR| apply rpres_refl].
  Qed.

End Slots2.

Section SlotS.
  Context {rc : runConstT}.
  Hypothesis ZFR : zfree_hook_raw.

                                                                                                                    
                                                                                                                
  Lemma dcu_slot_s : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d : DS) (st : PState)
      (LB : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra spc gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 dst : word)
      (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word)
      (lo ab pv S za opq NS pd : Z) (errv : word) (z0 z1 j : list byte) (b0 : N) (pS : bptr) (AS nS : Z),
    RHEAP st LB m -> rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
    stk psegsS m lo (bv_unsigned spc + -80) -> ATOP <= lo -> lo + HOOK_STACK_P + 80 <= bv_unsigned spc ->
    bv_unsigned spc <= ab -> ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    0 < pv -> pv + 2^8 <= 2^64 -> 0 <= opq < 2^64 ->
    0 < pd -> pd + 2^8 <= 2^64 -> pd mod 8 = 0 -> (pd + 112 <= lo \/ bv_unsigned spc <= pd) ->
    rw_cells psegsS m pv (ZiCopyWalkP.zs_cells z0 S za AddrPS.f_fa_zfree_hook opq z1) ->
    rw_cells psegsS m (bv_unsigned spc + -80) (ZdCopyRawP.dc_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
    rw_cells psegsS m (pd + 56) [C8 dst] ->
    rclient_range (lb_remove pS LB) (bv_unsigned spc + -80) (pd + 56) 8 ->
    blk_lookup b0 (d_blocks d) = Some (pS, nS) -> In (pS, AS, nS) LB -> NS = AS + HOOK_HDR ->
    (forall (st' : PState) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) ms',
       RHEAP st' (lb_remove pS LB) m' -> ps_so st' = ps_so st -> rw_cells psegsS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       rpres (lb_remove pS LB) (bv_unsigned spc + -80) (fun _ => False) m m' ->
       ZdCopyRawP.dc_fail_post F fc fra spc gp tp t0' t1' t2' fs0 fs1 a1' a2' a3' a4' a5' a6' a7' fs2 fs3 fs4 fs5
         fs6 fs7 s8 s9 s10 s11 t3' t4' t5' t6' lo pd m' ms' ->
       implM psegsS (replayD raw_malloc raw_free rest (sd_blocks d (blk_remove b0 (d_blocks d)))) st' Q ms') ->
    implM psegsS (replayD raw_malloc raw_free (ZF b0 :: rest) d) st Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned spc + -80)) gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 pv) s3 s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x2b8))) fc None m (seg_rom psegsS)).
  Proof using ZFR.
    intros until nS.
    intros HP ERR AUX MI ST ATL LOSP SPAB AB TP PV0 PVH OPQ PD0 PDH PD8 PDS ZV FR DC RD LK0 INB ENS K.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof (proj1 ST) as LO0.
    pose proof zfh_range as ZFH. unfold HOOK_STACK_P in LOSP.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned spc + -80)) = bv_unsigned spc + -80)
      by (rewrite unsigned_lit by lia; reflexivity).
    apply implM_prefix'.
    eapply (ZdCopyRawP.dc_free_s _ m F fc ra (Z_to_bv 64 (bv_unsigned spc + -80)) gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7
              s3 s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 pv S NS za AddrPS.f_fa_zfree_hook opq z0 z1);
      [lia| lia| lia| lia| exact ZV| ].
    zstep. subst NS.
    apply evt_done.
    eapply (dc_zf ZFR); [exact HP| exact INB| exact LK0| exact ERR| exact AUX| exact MI| rewrite USP; exact ST| exact ATL
                         | rewrite USP; unfold HOOK_STACK_P; lia| rewrite USP; lia| exact AB| exact TP| ].
    intros st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' HP' SO' MI' ST' ERR' AUX' RP'.
    rewrite (ret_pc_even (symaddr ((SymPS.s_deflateCopy + 0x2c8)%Z))) by lia.
    rewrite USP in ST', RP'.
    assert (FR' : rw_cells psegsS m' (bv_unsigned spc + -80) (ZdCopyRawP.dc_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7))
      by (eapply rpres_rw_cells; [exact RP'| exact FR| left; lia| intros ? _ Hf; exact Hf]).
    assert (DC' : rw_cells psegsS m' (pd + 56) [C8 dst])
      by (eapply rpres_rw_cells; [exact RP'| exact DC| exact RD| intros ? _ Hf; exact Hf]).
    apply implM_prefix'.
    eapply evt_cut.
    { eapply (ZdCopyRawP.dc_fail_ret m' F fc (Z_to_bv 64 (symaddr ((SymPS.s_deflateCopy + 0x2c8)%Z))) spc gp tp t0' t1' t2' _ s1 a0' a1' a2' a3' a4' a5' a6' a7'
                (Z_to_bv 64 pv) s3 s4 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 dst lo pd j);
        [exact MI'| exact ST'| lia| exact FR'| exact PD0| exact PDH| exact PD8| exact PDS| exact DC']. }
    intros ms' POST. apply evt_done.
    eapply K; [exact HP'| exact SO'| exact ERR'| exact AUX'| exact RP'| exact POST].
  Qed.
End SlotS.

                                                                           
                                                                                                                     
                                                                                                                   
                                                                                                                
                                                                            

Lemma dcu_lbr_head : forall (q : bptr) A r (L : list block), List.NoDup (map blk_id ((q, A, r) :: L)) ->
  lb_remove q ((q, A, r) :: L) = L.
Proof.
  intros q A r L ND. cbn [map] in ND. apply List.NoDup_cons_iff in ND as [NI _].
  rewrite HookPProof.lb_remove_cons_drop by reflexivity. apply HookPProof.lb_remove_notin'. exact NI.
Qed.

Lemma dcu_stage : forall (d : DS) (o : option (bptr * Z * list byte)) (k r : Z) (T : list (N * (bptr * Z)))
    (L : list block) (p0 : bptr),
  List.NoDup (map blk_id (ZdInitLibP.oblkI o r ++ L)) ->
  exists p A n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_slot (sd_blocks d (ZdInitFailP.onb o k r ++ T)) (ZdInitLibP.oblkI o r ++ L)
                  (ZdInitModelP.ob (ZdInitLibP.isnone o) k) p A n (ZdInitLibP.oval o)
    /\ ZdEndWalkU.de_lb (ZdInitLibP.oblkI o r ++ L) (ZdInitModelP.ob (ZdInitLibP.isnone o) k) p = L
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_d (sd_blocks d (ZdInitFailP.onb o k r ++ T)) (ZdInitModelP.ob (ZdInitLibP.isnone o) k)
       = sd_blocks d T.
Proof.
  intros d [[[q A] b]|] k r T L p0 ND.
  - exists q, A, r.
    cbn [ZdInitLibP.oblkI ZdInitFailP.onb ZdInitLibP.isnone ZdInitModelP.ob app ZdInitLibP.oval
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_slot ZdEndWalkU.de_lb OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_d] in *.
    rewrite !d_blocks_sd, sd_blocks_sd_blocks. cbn [blk_lookup blk_remove]. rewrite N.eqb_refl.
    split; [split; [reflexivity| split; [left; reflexivity| reflexivity]]|].
    split; [apply dcu_lbr_head; exact ND| reflexivity].
  - exists p0, 0, 0.
    cbn [ZdInitLibP.oblkI ZdInitFailP.onb ZdInitLibP.isnone ZdInitModelP.ob app ZdInitLibP.oval
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_slot ZdEndWalkU.de_lb OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkUS.de_d].
    split; [reflexivity| split; reflexivity].
Qed.

Lemma dcu_aef_rp : forall (mA mB : mem) L SP (dX : DS), rpres L SP (fun _ => False) mA mB ->
  aef_cells psegsS PAEF_BLOCK PAEF_EXT mA dX -> aef_cells psegsS PAEF_BLOCK PAEF_EXT mB dX.
Proof.
  intros mA mB L SP dX RP (AR & NCa & EL & (rest & RL & EXT)).
  unfold aef_cells. unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [eapply rpres_rw_cells; [exact RP| exact AR| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                                 | intros ? _ []]|].
  split; [eapply rpres_rw_cells; [exact RP| exact NCa| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                                 | intros ? _ []]|].
  split; [eapply rpres_rw_cells; [exact RP| exact EL| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                                 | intros ? _ []]|].
  exists rest. split; [exact RL|].
  eapply (rpres_rw_cells_n _ _ _ _ _ _ _ 4096);
    [reflexivity| exact RP| exact EXT| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
    | intros ? _ []].
Qed.

Lemma dcu_aef_eq : forall (m : mem) (d1 d2 : DS), aef_cells psegsS PAEF_BLOCK PAEF_EXT m d1 ->
  d_sched32 d1 = d_sched32 d2 -> d_alloc_n d1 = d_alloc_n d2 -> d_cfg d1 = d_cfg d2 ->
  aef_cells psegsS PAEF_BLOCK PAEF_EXT m d2.
Proof. intros m d1 d2 H E1 E2 E3. unfold aef_cells in *. rewrite <- E1, <- E2, <- E3. exact H. Qed.

                                                                                                   
Local Ltac dcu_in_q0 := repeat (apply in_or_app; right); left; reflexivity.
Local Ltac dcu_in_tail H := repeat (apply in_or_app; right); exact H.
Local Ltac dcu_in_old H := repeat (apply in_or_app; right); right; exact H.

                                                                           
                                                                      

                                                                               
Lemma dcu_deq_more : forall s t, ZdDeqU.DEQs s t ->
  ds_sym_next t = ds_sym_next s /\ ds_pending_buf_size t = ds_pending_buf_size s /\ ds_pending_out t = ds_pending_out s
  /\ ds_pending t = ds_pending s /\ ds_high_water t = ds_high_water s /\ ds_strstart t = ds_strstart s
  /\ ds_insert t = ds_insert s.
Proof.
  intros s t (DR & _). unfold DeflateDeq.DREL, DeflateDeq.DRELh, DeflateDeq.dcoreq in DR. destruct DR as (C & _).
                                                                                                                                          
  injection C; intros; repeat split; first [ assumption | (symmetry; assumption) | congruence ].
Qed.

                                                                       
Lemma dcu_prev_n_range : forall s, 0 <= ds_w_size s -> 0 <= Api14.dcopy14_prev_n s <= ds_w_size s.
Proof.
  intros s W0. unfold Api14.dcopy14_prev_n. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c eqn:E end; [lia|].
  apply orb_false_iff in E as [_ E]. apply Z.ltb_ge in E.
  pose proof (ZIface.wrap32_range (ds_strstart s - ds_insert s)) as R. lia.
Qed.

                                                                           
                                 

Section Main.
  Context {rc : runConstT}.
  Hypothesis ZAD : zalloc_hook_denied.
  Hypothesis ZAGE : HookRawPE.zalloc_hook_grantedE.
  Hypothesis ZFR : zfree_hook_raw.
  Hypothesis BKM : forall n, BrkKeep.brk_keeps (raw_malloc n).
  Hypothesis BKF : forall p, BrkKeep.brk_keeps (raw_free p).
                                                                                                                   
                                                                                                                   
                                                                                                                  
                                                                                                                 
  Hypothesis DEQ_DC14 : forall s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb', ZdDeqU.DEQs s1 s2 -> DeflPend.PH s1 ->
    0 < ds_w_size s1 -> 0 <= ds_strstart s1 - ds_insert s1 < 2 ^ 32 -> 0 <= ds_high_water s1 <= 2 * ds_w_size s1 ->
    0 <= ds_pending_out s1 -> ds_pending_out s1 + ds_pending s1 <= 4 * ds_lit_bufsize s1 ->
    0 <= ds_lit_bufsize s1 -> ds_lit_bufsize s1 + ds_sym_next s1 <= 4 * ds_lit_bufsize s1 ->
    ZdDeqU.DEQs (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb').
  Hypothesis RDI_DC14 : forall ds z b0 bw bp bh bb gw gp gb, ZdRdiDefU.dsk_rdi ds z -> DeflPend.PH ds ->
    0 < ds_w_size ds -> 0 <= ds_strstart ds - ds_insert ds < 2 ^ 32 -> 0 <= ds_high_water ds <= 2 * ds_w_size ds ->
    0 <= ds_pending_out ds -> ds_pending_out ds + ds_pending ds <= 4 * ds_lit_bufsize ds ->
    0 <= ds_lit_bufsize ds -> ds_lit_bufsize ds + ds_sym_next ds <= 4 * ds_lit_bufsize ds ->
    ZdRdiDefU.dsk_rdi (DeflPend.dcpy14 ds b0 bw bp bh bb gw gp gb) z.
                                                                                                                     
                                                                                            
  Hypothesis PH_DEQ : forall s1 s2, ZdDeqU.DEQs s1 s2 -> DeflPend.PH s1.

                                                                                                              
  Lemma copy_after_b :
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (HA : forall _ : Z, option Z),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : bv 64),
    forall (FR : bvmap 5 (bv 64)),
    forall (fc : bv 32),
    forall (lo ab pv pd : Z),
    forall (errv : bv 64),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (pdj : list (bv 8)),
    forall (HP : RHEAP st (app LB LBL) m),
    forall (LBL0 : lbl_rel (d_blocks d) LBL),
    forall (AEF : aef_cells psegsS PAEF_BLOCK PAEF_EXT m d),
    forall (ERR : rw_cells psegsS m RERRNO (cons (C4 errv) nil)),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegsS m),
    forall (ST : stk psegsS m lo (bv_unsigned sp)),
    forall (ATL : Z.le ATOP lo),
    forall (LOSP : Z.le (Z.add lo 16384) (bv_unsigned sp)),
    forall (SPAB : Z.le (bv_unsigned sp) ab),
    forall (AB : Z.le ab (Z.pow 2 47)),
    forall (SP16 : eq (Z.modulo (bv_unsigned sp) 16) 0),
    forall (TP : eq tp (Z_to_bv 64 RATP)),
    forall (RAE : eq (Z.modulo (bv_unsigned ra) 2) 0),
    forall (FRM : frm0 fc),
    forall (SCH : and (Z.le 0 (d_sched32 d)) (Z.lt (d_sched32 d) (Z.pow 2 32))),
    let n : Z := d_alloc_n d in
    forall (AN0 : Z.le 0 n),
    forall (AN1 : Z.lt (Z.add n 5) (Z.pow 2 31)),
    forall (CFG : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) n),
    forall (dt : deflate_state),
    forall (DQ : ZdDeqU.DEQs ds dt),
    forall (S : Z),
    forall (p : DSLayout.ds_ptrs),
    forall (gh : Z),
    forall (SA : ZdRepP.srep_at_hz AddrPS.f_fa_zalloc_hook AddrPS.f_fa_zfree_hook 32 m (bmap (d_blocks d) LBL) HA pv z dt S p gh),
    forall (R4 : ZdRepP.dsk_ranges4 ds),
    forall (LG : ZdRepP.dsk_legal ds),
    forall (SY : ZdRepP.dsk_sym ds),
    forall (RDs : ZdRdiDefU.dsk_rdi ds z),
    forall (PDC : rw_cells psegsS m pd (cons (CB (Z.to_nat 112) pdj) nil)),
    forall (PD8 : eq (Z.modulo pd 8) 0),
    forall (PD0 : Z.lt 0 pd),
    forall (PDR : rclient_range (app LB LBL) (bv_unsigned sp) pd 112),
    forall (PDAB : Z.le (Z.add pd 112) ab),
    forall (PVB : ex (fun b : block => and (In b (app LB LBL)) (and (Z.le (blk_addr b) pv) (Z.le (Z.add pv 112) (Z.add (blk_addr b) (blk_size b)))))),
    forall (PDX : forall (a : Z) (_ : and (Z.le pd a) (Z.lt a (Z.add pd 112))), and (not (fp_strm pv a)) (not (fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a))),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (LO0 : Z.le 0 lo),
    forall (SRD0 : ZdRepP.srep_def m (bmap (d_blocks d) LBL) HA pv z ds),
    forall (CHK : eq (Deflate.deflateStateCheck ds) false),
    forall (Est : eq (ds_status dt) (ds_status ds)),
    let WSZ : Z := ds_w_size dt in
    forall (Ews : eq WSZ (ds_w_size ds)),
    let HSZ : Z := ds_hash_size dt in
    forall (Ehs : eq HSZ (ds_hash_size ds)),
    let LBZ : Z := ds_lit_bufsize dt in
    forall (Elb : eq LBZ (ds_lit_bufsize ds)),
    forall (Egz : eq (ds_gzhead dt) (ds_gzhead ds)),
    forall (Ewr : eq (ds_wrap dt) (ds_wrap ds)),
    let BIT : forall _ : Z, bool := aef_bit (d_sched32 d) (sched_ext (d_cfg d)) in
    let Q : forall (_ : prod unit (dstate bptr zt zobj)) (_ : PState) (_ : machine_state), Prop := fun (pr : prod unit (dstate bptr zt zobj)) (s' : PState) (ms' : machine_state) => implM psegsS (bindD (modify (fun d : dstate bptr zt zobj => sd_alloc_n d (if BIT n then ZdInitModelP.tk1 n else ZdInitModelP.tk5 n))) (fun _ : unit => ret (ZdCopyModelP.dc_res14 G0 BIT ds n)) (snd pr)) s' (fun (r : prod (prod (option deflate_state) Z) (dstate bptr zt zobj)) (st' : PState) (ms'0 : machine_state) => let 'pair (pair od rcv) d' := r in ex (fun t0' : bv 64 => ex (fun t1' : bv 64 => ex (fun t2' : bv 64 => ex (fun a1 : bv 64 => ex (fun a2' : bv 64 => ex (fun a3' : bv 64 => ex (fun a4' : bv 64 => ex (fun a5' : bv 64 => ex (fun a6' : bv 64 => ex (fun a7' : bv 64 => ex (fun t3' : bv 64 => ex (fun t4' : bv 64 => ex (fun t5' : bv 64 => ex (fun t6' : bv 64 => ex (fun FR' : bvmap 5 (bv 64) => ex (fun fc' : bv 32 => ex (fun m' : forall _ : bv 64, option (bv 8) => ex (fun nb : list (prod N (prod bptr Z)) => ex (fun NL : list block => and (eq ms'0 (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsS))) (and (frm0 fc') (and (and (Z.le (Z.opp (Z.pow 2 31)) rcv) (Z.lt rcv (Z.pow 2 31))) (and (eq d' (sd_alloc_n (sd_blocks d (app nb (d_blocks d))) (d_alloc_n d'))) (and (and (Z.le n (d_alloc_n d')) (Z.le (d_alloc_n d') (Z.add n 5))) (and (forall (b : N) (_ : In b (map fst nb)), and (Z.le n (Z.of_N b)) (Z.lt (Z.of_N b) (d_alloc_n d'))) (and (List.NoDup (map fst nb)) (and (lbl_rel nb NL) (and (RHEAP st' (app LB (app NL LBL)) m') (and (eq (ps_so st') (ps_so st)) (and (aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d') (and (mem_inv psegsS m') (and (stk psegsS m' lo (bv_unsigned sp)) (and (rw_cells psegsS m' RERRNO (cons (C4 errv) nil)) (and (rauxv_ok m' ab) (and (rpres (app LB LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m') (and (ZdRepP.srep_def m' (bmap (app nb (d_blocks d)) (app NL LBL)) HA pv z ds) match od with | Some dd => and (eq rcv Z_OK) (and (Permutation (map fst nb) (def_blks dd)) (and (ZdRepP.srep_def m' (bmap (app nb (d_blocks d)) (app NL LBL)) HA pd z dd) (and (eq (ds_gzhead dd) (ds_gzhead ds)) (and (eq (ds_status dd) (ds_status ds)) (and (eq (ds_wrap dd) (ds_wrap ds)) (eq (ds_gzindex dd) (ds_gzindex ds))))))) | None => and (not (eq rcv Z_OK)) (and (eq nb nil) (eq NL nil)) end)))))))))))))))))))))))))))))))))))) ms' in
    forall (b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14 : list (bv 8)),
    let cs : ZdCopyRawP.dcs := ZdCopySrcP.dc_src dt p S b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14 in
    forall (SC : rw_cells psegsS m S (ZdCopyRawP.dc_cells cs)),
    forall (ZSv : ZRepP.zsrep_hz AddrPS.f_fa_zalloc_hook AddrPS.f_fa_zfree_hook m pv S z),
    forall (PSTRM : eq (DSLayout.p_strm p) pv),
    forall (S0 : Z.lt 0 S),
    forall (S8 : eq (Z.modulo S 8) 0),
    forall (SH : Z.le (Z.add S (Z.pow 2 13)) (Z.pow 2 64)),
    forall (GZ : ZRepP.gzh_addr HA (ds_gzhead dt) gh),
    forall (SCAL : DS6p.ds6p_scalars m S p (set_gzhead dt gh)),
    forall (ARR : DS6p.ds6p_arrays m S dt),
    forall (TL : TreeModel.tree_lens dt),
    forall (RG : ZdRepP.dsk_ranges dt),
    forall (DZ1 : and (Z.le 9 (ds_w_bits dt)) (Z.le (ds_w_bits dt) 15)),
    forall (DZ2 : and (Z.le 8 (ds_hash_bits dt)) (Z.le (ds_hash_bits dt) 16)),
    forall (DZ3 : eq WSZ (Z.pow 2 (ds_w_bits dt))),
    forall (DZ4 : eq (ds_w_mask dt) (Z.sub WSZ 1)),
    forall (DZ5 : eq HSZ (Z.pow 2 (ds_hash_bits dt))),
    forall (DZ6 : eq (ds_hash_mask dt) (Z.sub HSZ 1)),
    forall (DZ7 : eq (ds_hash_shift dt) (Z.div (Z.add (ds_hash_bits dt) 2) 3)),
    forall (DZ8 : eq LBZ (Z.pow 2 (Z.sub (ds_hash_bits dt) 1))),
    forall (DZ9 : eq (ds_window_size dt) (Z.mul 2 WSZ)),
    forall (DZ10 : eq (arr_len (ds_window dt)) (Z.mul 2 WSZ)),
    forall (DZ11 : eq (arr_len (ds_prev dt)) WSZ),
    forall (DZ12 : eq (arr_len (ds_head dt)) HSZ),
    forall (DZ13 : eq (arr_len (ds_pending_buf dt)) (Z.mul 4 LBZ)),
    forall (DZ14 : eq (ds_pending_buf_size dt) (Z.mul 4 LBZ)),
    forall (DB : ZdRepP.dsk_bytes dt),
    forall (WA : DS6p.ds6p_windowA m p dt),
    forall (PA : DS6p.ds6p_prevA m p dt),
    forall (HA' : DS6p.ds6p_headA m p dt),
    forall (PB' : DS6p.ds6p_pendA m p dt),
    forall (GS : ZRepP.grant_at_hz 32 (bmap (d_blocks d) LBL) (ds_self_blk dt) S 5968),
    forall (GW : ZdRepP.sgrant_at_hz 32 (bmap (d_blocks d) LBL) (ds_window_blk dt) (DSLayout.p_window p) (arr_len (ds_window dt))),
    forall (GP : ZdRepP.sgrant_at_hz 32 (bmap (d_blocks d) LBL) (ds_prev_blk dt) (DSLayout.p_prev p) (Z.mul 2 (arr_len (ds_prev dt)))),
    forall (GH : ZdRepP.sgrant_at_hz 32 (bmap (d_blocks d) LBL) (ds_head_blk dt) (DSLayout.p_head p) (Z.mul 2 (arr_len (ds_head dt)))),
    forall (GB : ZdRepP.sgrant_at_hz 32 (bmap (d_blocks d) LBL) (ds_pending_buf_blk dt) (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf dt))),
    forall (BOUT : ZdRepP.dsk_bout (bmap (d_blocks d) LBL) dt),
    forall (WR : ZdRepP.dsk_wr m dt S p),
    forall (AP : ZdRepP.dsk_apart pv S p dt),
    forall (INV : ZdRepP.dsk_inv dt S p),
    forall (PV0 : Z.lt 0 pv),
    forall (PV8 : eq (Z.modulo pv 8) 0),
    forall (PVH : Z.le (Z.add pv (Z.pow 2 8)) (Z.pow 2 64)),
    forall (NHXv : forall (a : Z) (_ : and (Z.le pv a) (Z.lt a (Z.add pv 112))), not (hook_X a)),
    forall (PVA : Z.le (Z.add pv 112) ATOP),
    forall (WPV : wr_at psegsS m pv 112),
    forall (z0 z1 : list (bv 8)),
    forall (ZV : rw_cells psegsS m pv (ZiCopyWalkP.zs_cells z0 S AddrPS.f_fa_zalloc_hook AddrPS.f_fa_zfree_hook 0 z1)),
    forall (wsrc psrc hsrc bsrc : list (bv 8)),
    forall (WS : rw_cells psegsS m (DSLayout.p_window p) (cons (CB (Z.to_nat (Z.mul 2 WSZ)) wsrc) nil)),
    forall (PS : rw_cells psegsS m (DSLayout.p_prev p) (cons (CB (Z.to_nat (Z.mul 2 WSZ)) psrc) nil)),
    forall (HS : rw_cells psegsS m (DSLayout.p_head p) (cons (CB (Z.to_nat (Z.mul 2 HSZ)) hsrc) nil)),
    forall (BS : rw_cells psegsS m (DSLayout.p_pending_buf p) (cons (CB (Z.to_nat (Z.mul 4 LBZ)) bsrc) nil)),
    forall (bS : block),
    forall (IbS : In bS (app LB LBL)),
    forall (BS1 : Z.le (blk_addr bS) S),
    forall (BS2 : Z.le (Z.add S 5968) (Z.add (blk_addr bS) (blk_size bS))),
    forall (NHXs : forall (a : Z) (_ : and (Z.le S a) (Z.lt a (Z.add S 5968))), not (hook_X a)),
    forall (SA0 : Z.le (Z.add S 5968) ATOP),
    forall (PDB : or (ex (fun b : block => and (In b (app LB LBL)) (and (Z.le (blk_addr b) pd) (Z.le (Z.add pd 112) (Z.add (blk_addr b) (blk_size b)))))) (and (Z.le (bv_unsigned sp) pd) (Z.le (Z.add pd 112) ab))),
    forall (NHXd : forall (a : Z) (_ : and (Z.le pd a) (Z.lt a (Z.add pd 112))), not (hook_X a)),
    forall (PDA : id (or (Z.le (Z.add pd 112) ATOP) (Z.le (bv_unsigned sp) pd))),
    forall (PDI' : id (or (Z.le (Z.add pd 112) 65536) (Z.le 1667072 pd))),
    forall (PDAB' : Z.le (Z.add pd 112) ab),
    forall (C00 : rw_cells psegsS m S (cons (C8 (Z_to_bv 64 pv)) nil)),
    forall (C08 : rw_cells psegsS m (Z.add S 8) (cons (C4 (Z_to_bv 64 (ds_status dt))) nil)),
    forall (SOK : dstatus_ok (ds_status dt)),
    forall (SRC0 : srcf m pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc),
    forall (DBK : eq (def_blks dt) (def_blks ds)),
    forall (SZP : and (Z.lt 0 WSZ) (and (Z.lt 0 HSZ) (Z.lt 0 LBZ))),
    forall (SRCI : Forall (fun iv : prod Z Z => and (ex (fun b : block => and (In b (app LB LBL)) (and (Z.le (blk_addr b) (fst iv)) (Z.le (Z.add (fst iv) (snd iv)) (Z.add (blk_addr b) (blk_size b)))))) (and (or (Z.le (Z.add pd 112) (fst iv)) (Z.le (Z.add (fst iv) (snd iv)) pd)) (Z.lt 0 (snd iv)))) (srcf_ivls pv S cs WSZ HSZ LBZ)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (j : list (bv 8)),
    forall (a4' a5' a6' : bv 64),
    forall (MI1 : mem_inv psegsS m1),
    forall (ST1 : stk psegsS m1 lo (Z.add (bv_unsigned sp) (-80))),
    forall (MU1 : munch (cons (pair (Z.add (bv_unsigned sp) (-80)) (bv_unsigned sp)) nil) m m1),
    forall (WM1 : wmono psegsS m m1),
    forall (USP : eq (bv_unsigned (Z_to_bv 64 (Z.add (bv_unsigned sp) (-80)))) (Z.sub (bv_unsigned sp) 80)),
    forall (AEF1 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m1 d),
    forall (ERR1 : rw_cells psegsS m1 RERRNO (cons (C4 errv) nil)),
    forall (AUX1 : rauxv_ok m1 ab),
    forall (HP1 : RHEAP st (app LB LBL) m1),
    forall (RP1 : rpres (app LB LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m1),
    forall (B0 : eq (BIT n) false),
    forall (q0 : bptr),
    forall (st2 : PState),
    forall (t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a : bv 64),
    forall (FRa : bvmap 5 (bv 64)),
    forall (fca : bv 32),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (A0 : Z),
    forall (body0 : list (bv 8)),
    forall (FRM2 : frm0 fca),
    forall (SO2 : eq (ps_so st2) (ps_so st)),
    forall (HDR0 : rw_cells psegsS m2 A0 (cons (C8 (Z_to_bv 64 (Z.mul 1 5968))) nil)),
    forall (NS : Z),
    forall (ENS : eq NS (Z.add A0 32)),
    forall (BODY0 : rw_cells psegsS m2 NS (cons (CB (Z.to_nat (Z.mul 1 5968)) body0) nil)),
    forall (MI2 : mem_inv psegsS m2),
    forall (RA1 : Z.lt 0 A0),
    forall (RA2 : eq (Z.modulo A0 16) 0),
    forall (RA3 : Z.le 0 (Z.add 32 (Z.mul 1 5968))),
    forall (RA4 : Z.le (Z.add A0 (Z.add 32 (Z.mul 1 5968))) ATOP),
    forall (RA5 : id (or (Z.le (Z.add A0 (Z.add 32 (Z.mul 1 5968))) 65536) (Z.le 1667072 A0))),
    forall (WSR : and (Z.le 512 WSZ) (Z.le WSZ 32768)),
    forall (HSR : and (Z.le 256 HSZ) (Z.le HSZ 65536)),
    forall (LBR : and (Z.le 128 LBZ) (Z.le LBZ 32768)),
    forall (W32 : forall (x : Z) (_ : and (Z.le 0 x) (Z.lt x (Z.pow 2 32))), eq (wrap32 x) x),
    let d1 : dstate bptr zt zobj := ZdInitHookP.d_grant d n q0 (req_fa 1 5968) in
    let TLG : list zev := if ZdInitModelP.anyd BIT n then app (ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n))) (app (ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n))) (app (ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n))) (app (ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n))) (cons (ZF (Z.to_N n)) nil)))) else nil in
    forall (FNS : forall (R k : Z) (_ : rclient_range (app LB LBL) (bv_unsigned sp) R k) (_ : Z.le 0 k), or (Z.le (Z.add A0 (Z.add 32 (Z.mul 1 5968))) R) (Z.le (Z.add R k) A0)),
    forall (m3 : forall _ : bv 64, option (bv 8)),
    forall (t0b t1b t2b a4b a5b a6b a7b t3b t4b t5b t6b : bv 64),
    forall (MI3 : mem_inv psegsS m3),
    forall (NC3 : rw_cells psegsS m3 NS (ZdCopyRawP.dc_cells cs)),
    forall (AEF3 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m3 (dd_tick d)),
    forall (ERR3 : rw_cells psegsS m3 RERRNO (cons (C4 errv) nil)),
    forall (AUX3 : rauxv_ok m3 ab),
    forall (HP3 : RHEAP st2 (cons (pair (pair q0 A0) (req_fa 1 5968)) (app LB LBL)) m3),
    forall (RP3 : rpres (app LB LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m3),
    forall (SRC3 : srcf m3 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc),
    forall (PDNS : or (Z.le (Z.add pd 112) NS) (Z.le (Z.add NS 5968) pd)),
    forall (FR3 : rw_cells psegsS m3 (Z.add (bv_unsigned sp) (-80)) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)),
    forall (PDC3 : rw_cells psegsS m3 pd (cons (CB 112 pdj) nil)),
    forall (ST3 : stk psegsS m3 lo (Z.sub (bv_unsigned sp) 80)),
    forall (SRCH : Forall (fun iv : prod Z Z => and (ex (fun b : block => and (In b (app LB LBL)) (and (Z.le (blk_addr b) (fst iv)) (Z.le (Z.add (fst iv) (snd iv)) (Z.add (blk_addr b) (blk_size b)))))) (forall (a : Z) (_ : and (Z.le (fst iv) a) (Z.lt a (Z.add (fst iv) (snd iv)))), not (hook_X a))) (srcf_ivls pv S cs WSZ HSZ LBZ)),
    forall (HKC : forall (L : list (prod (prod bptr Z) Z)) (mA mB : forall _ : bv 64, option (bv 8)) (c : ZdCopyRawP.dcs) (_ : forall (b : prod (prod bptr Z) Z) (_ : In b (cons (pair (pair q0 A0) (req_fa 1 5968)) (app LB LBL))), In b L) (_ : rpres L (Z.sub (bv_unsigned sp) 80) hook_X mA mB) (_ : rw_cells psegsS mA (Z.add (bv_unsigned sp) (-80)) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)) (_ : rw_cells psegsS mA pd (cons (CB 112 pdj) nil)) (_ : rw_cells psegsS mA NS (ZdCopyRawP.dc_cells c)) (_ : srcf mA pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc), and (rw_cells psegsS mB (Z.add (bv_unsigned sp) (-80)) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)) (and (rw_cells psegsS mB pd (cons (CB 112 pdj) nil)) (and (rw_cells psegsS mB NS (ZdCopyRawP.dc_cells c)) (srcf mB pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc)))),
    forall (SGC : forall (mA mB : forall _ : bv 64, option (bv 8)) (_ : munch (cons (pair NS (Z.add NS 5968)) nil) mA mB) (_ : wmono psegsS mA mB) (_ : stk psegsS mA lo (Z.sub (bv_unsigned sp) 80)) (_ : rw_cells psegsS mA (Z.add (bv_unsigned sp) (-80)) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)) (_ : rw_cells psegsS mA pd (cons (CB 112 pdj) nil)) (_ : srcf mA pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc), and (stk psegsS mB lo (Z.sub (bv_unsigned sp) 80)) (and (rw_cells psegsS mB (Z.add (bv_unsigned sp) (-80)) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)) (and (rw_cells psegsS mB pd (cons (CB 112 pdj) nil)) (srcf mB pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc)))),
    forall (PVNS : or (Z.le (Z.add pv 112) NS) (Z.le (Z.add NS 5968) pv)),
    forall (ow op oh ob : option (prod (prod bptr Z) (list (bv 8)))) (st5 : PState) (m5 : forall _ : bv 64, option (bv 8)) (FR5 : bvmap 5 (bv 64)) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : bv 64) (_ : eq (BIT (ZdInitModelP.tk1 n)) (ZdInitLibP.isnone ow)) (_ : eq (BIT (ZdInitModelP.tk2 n)) (ZdInitLibP.isnone op)) (_ : eq (BIT (ZdInitModelP.tk3 n)) (ZdInitLibP.isnone oh)) (_ : eq (BIT (ZdInitModelP.tk4 n)) (ZdInitLibP.isnone ob)) (_ : frm0 fc5) (_ : RHEAP st5 (app (ZdInitLibP.oblkI ob (req_fa LBZ 4)) (app (ZdInitLibP.oblkI oh (req_fa HSZ 2)) (app (ZdInitLibP.oblkI op (req_fa WSZ 2)) (app (ZdInitLibP.oblkI ow (req_fa WSZ 2)) (cons (pair (pair q0 A0) (req_fa 1 5968)) (app LB LBL)))))) m5) (_ : eq (ps_so st5) (ps_so st)) (_ : aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d)))))) (_ : mem_inv psegsS m5) (_ : stk psegsS m5 lo (Z.sub (bv_unsigned sp) 80)) (_ : rw_cells psegsS m5 RERRNO (cons (C4 errv) nil)) (_ : rauxv_ok m5 ab) (_ : rw_cells psegsS m5 (Z.add (bv_unsigned sp) (-80)) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)) (_ : rw_cells psegsS m5 pd (cons (CB 112 pdj) nil)) (_ : rw_cells psegsS m5 NS (ZdCopyRawP.dc_cells (ZdCopyRawP.dc_hd (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow)) (ZdInitLibP.oval op)) (ZdInitLibP.oval oh)))) (_ : srcf m5 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc) (_ : ZdInitLibP.obody m5 ow (Z.to_nat (Z.mul WSZ 2))) (_ : ZdInitLibP.obody m5 op (Z.to_nat (Z.mul WSZ 2))) (_ : ZdInitLibP.obody m5 oh (Z.to_nat (Z.mul HSZ 2))) (_ : ZdInitLibP.obody m5 ob (Z.to_nat (Z.mul LBZ 4))) (_ : rpres (app LB LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5), implM psegsS (replayD raw_malloc raw_free TLG (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2)) (ZdInitModelP.tk2 n) op (req_fa WSZ 2)) (ZdInitModelP.tk3 n) oh (req_fa HSZ 2)) (ZdInitModelP.tk4 n) ob (req_fa LBZ 4))) st5 Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x158))) (Z_to_bv 64 (Z.add (bv_unsigned sp) (-80))) gp tp t0c t1c t2c (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibP.oval ob)) a1c a2c a3c a4c a5c a6c a7c (Z_to_bv 64 pv) (Z_to_bv 64 5968) (Z_to_bv 64 (Z.add NS 5888)) (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c) FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x158))) fc5 None m5 (seg_rom psegsS)).
  Proof using DEQ_DC14 PH_DEQ RDI_DC14 ZFR.
    intros d st LB LBL m HA ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv pd errv z ds pdj HP LBL0 AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH n AN0 AN1 CFG IDS dt DQ S p gh SA R4 LG SY RDs PDC PD8 PD0 PDR PDAB PVB PDX AL AH LO0 SRD0 CHK Est WSZ Ews HSZ Ehs LBZ Elb Egz Ewr BIT Q b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14 cs SC ZSv PSTRM S0 S8 SH GZ SCAL ARR TL RG DZ1 DZ2 DZ3 DZ4 DZ5 DZ6 DZ7 DZ8 DZ9 DZ10 DZ11 DZ12 DZ13 DZ14 DB WA PA HA' PB' GS GW GP GH GB BOUT WR AP INV PV0 PV8 PVH NHXv PVA WPV z0 z1 ZV wsrc psrc hsrc bsrc WS PS HS BS bS IbS BS1 BS2 NHXs SA0 PDB NHXd PDA PDI' PDAB' C00 C08 SOK SRC0 DBK SZP SRCI m1 j a4' a5' a6' MI1 ST1 MU1 WM1 USP AEF1 ERR1 AUX1 HP1 RP1 B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 A0 body0 FRM2 SO2 HDR0 NS ENS BODY0 MI2 RA1 RA2 RA3 RA4 RA5 WSR HSR LBR W32 d1 TLG FNS m3 t0b t1b t2b a4b a5b a6b a7b t3b t4b t5b t6b MI3 NC3 AEF3 ERR3 AUX3 HP3 RP3 SRC3 PDNS FR3 PDC3 ST3 SRCH HKC SGC PVNS.
      pose (errv2 := errv).
        intros ow op oh ob st5 m5 FR5 fc5 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP BH BB FRM5 HP5 SO5 AEF5 MI5 ST5 ERR5 AUX5 FRa5 PD5 NC5 SRC5 OBW5 OBP5 OBH5 OBB5 RP5.
          pose (errv5 := errv).
        clear HKC.
                                                                                                                         
        try clear SC. try clear ZSv. try clear ZV. try clear WS. try clear PS. try clear HS. try clear BS.
        try clear SRC0. try clear SRC3. try clear C00. try clear C08. try clear PDC. try clear SCAL. try clear ARR.
        try clear TL. try clear DB. try clear WA. try clear PA. try clear HA'. try clear PB'. try clear BOUT. try clear WR.
        try clear AP. try clear GZ. try clear SOK. try clear NHXv. try clear NHXs. try clear WPV. try clear PV8.
        try clear PSTRM. try clear S8. try clear W32. try clear Ews. try clear Ehs. try clear Elb. try clear Egz.
        try clear Ewr. try clear RAE. try clear PDR. try clear FNS. try clear SRCH.
        try clear LO0. try clear BS1. try clear BS2. try clear SA0. try clear PVA.
        try clear MI1. try clear ST1. try clear MU1. try clear WM1. try clear AEF1. try clear ERR1. try clear AUX1. try clear HP1.
        try clear RP1. try clear MI2. try clear ST2. try clear SO2. try clear HDR0. try clear BODY0. try clear FRM2.
        try clear FR3. try clear PDC3. try clear NC3. try clear MI3. try clear ST3. try clear AEF3. try clear ERR3. try clear AUX3.
        try clear HP3. try clear RP3. try clear AEF. try clear ERR. try clear AUX. try clear MI. try clear ST. try clear FRM.
        try clear SP16.
                                                                                                    
        assert (B0n : BIT n = false) by exact B0.
        assert (TK1 : ZdInitModelP.tk1 n = n + 1) by (unfold ZdInitModelP.tk1; apply m32_small; lia).
        assert (TK2 : ZdInitModelP.tk2 n = n + 2) by (unfold ZdInitModelP.tk2; rewrite TK1, m32_small by lia; try lia).
        assert (TK3 : ZdInitModelP.tk3 n = n + 3) by (unfold ZdInitModelP.tk3; rewrite TK2, m32_small by lia; try lia).
        assert (TK4 : ZdInitModelP.tk4 n = n + 4) by (unfold ZdInitModelP.tk4; rewrite TK3, m32_small by lia; try lia).
        assert (TK5 : ZdInitModelP.tk5 n = n + 5) by (unfold ZdInitModelP.tk5; rewrite TK4, m32_small by lia; try lia).
        assert (ED5 : ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2))
                        (ZdInitModelP.tk2 n) op (req_fa WSZ 2)) (ZdInitModelP.tk3 n) oh (req_fa HSZ 2))
                        (ZdInitModelP.tk4 n) ob (req_fa LBZ 4)
                      = sd_blocks d (ZdInitFailP.onb ob (n + 4) (req_fa LBZ 4) ++ ZdInitFailP.onb oh (n + 3) (req_fa HSZ 2)
                                     ++ ZdInitFailP.onb op (n + 2) (req_fa WSZ 2) ++ ZdInitFailP.onb ow (n + 1) (req_fa WSZ 2)
                                     ++ (Z.to_N n, (q0, req_fa 1 5968)) :: d_blocks d)).
        { unfold d1, ZdInitHookP.d_grant. rewrite !ZdInitFailP.dgo_sd, TK1, TK2, TK3, TK4. rewrite <- ?app_assoc. reflexivity. }
        rewrite ED5.
        assert (COW : (ZdInitLibP.isnone ow = true /\ ZdInitLibP.oval ow = 0)
                     \/ (ZdInitLibP.isnone ow = false /\ HOOK_HDR < ZdInitLibP.oval ow
                         /\ ZdInitLibP.oval ow - HOOK_HDR + req_fa WSZ 2 <= ATOP)).
        { eapply ZdInitLibP.oval_cases; [exact HP5|]. intros q A b E. subst ow.
          apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; left; reflexivity. }
        assert (COP : (ZdInitLibP.isnone op = true /\ ZdInitLibP.oval op = 0)
                     \/ (ZdInitLibP.isnone op = false /\ HOOK_HDR < ZdInitLibP.oval op
                         /\ ZdInitLibP.oval op - HOOK_HDR + req_fa WSZ 2 <= ATOP)).
        { eapply ZdInitLibP.oval_cases; [exact HP5|]. intros q A b E. subst op.
          apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; left; reflexivity. }
        assert (COH : (ZdInitLibP.isnone oh = true /\ ZdInitLibP.oval oh = 0)
                     \/ (ZdInitLibP.isnone oh = false /\ HOOK_HDR < ZdInitLibP.oval oh
                         /\ ZdInitLibP.oval oh - HOOK_HDR + req_fa HSZ 2 <= ATOP)).
        { eapply ZdInitLibP.oval_cases; [exact HP5|]. intros q A b E. subst oh.
          apply in_or_app; right; apply in_or_app; left; left; reflexivity. }
        assert (COB : (ZdInitLibP.isnone ob = true /\ ZdInitLibP.oval ob = 0)
                     \/ (ZdInitLibP.isnone ob = false /\ HOOK_HDR < ZdInitLibP.oval ob
                         /\ ZdInitLibP.oval ob - HOOK_HDR + req_fa LBZ 4 <= ATOP)).
        { eapply ZdInitLibP.oval_cases; [exact HP5|]. intros q A b E. subst ob.
          apply in_or_app; left; left; reflexivity. }
        assert (OVB : 0 <= ZdInitLibP.oval ow < 2^47 /\ 0 <= ZdInitLibP.oval op < 2^47 /\ 0 <= ZdInitLibP.oval oh < 2^47
                      /\ 0 <= ZdInitLibP.oval ob < 2^47).
        { unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *.
          destruct COW as [(_ & W0)|(_ & W1 & W2)], COP as [(_ & P0)|(_ & P1 & P2)], COH as [(_ & H0)|(_ & H1 & H2)],
            COB as [(_ & B0')|(_ & B1 & B2)]; lia. }
        clear COW COP COH COB.
        assert (IO : forall o : option (bptr * Z * list byte), ZdInitLibP.isnone o = true -> ZdInitLibP.oval o = 0)
          by (intros [[[? ?] ?]|] E; [discriminate E| reflexivity]).
        destruct (orb (orb (orb (ZdInitLibP.isnone ow) (ZdInitLibP.isnone op)) (ZdInitLibP.isnone oh))
                   (ZdInitLibP.isnone ob)) eqn:ANY.
        -                                                                                                          
                                                               
          assert (NUL : ZdInitLibP.oval ow = 0 \/ ZdInitLibP.oval op = 0 \/ ZdInitLibP.oval oh = 0 \/ ZdInitLibP.oval ob = 0).
          { repeat rewrite orb_true_iff in ANY.
            destruct ANY as [[[E|E]|E]|E]; [left| right; left| right; right; left| right; right; right]; exact (IO _ E). }
          apply implM_prefix'.
          eapply (ZdCopyRawP.dc_seg5_fail _ m5 FR5 fc5) with (NS := NS) (B := ZdInitLibP.oval ob)
            (c := ZdCopyRawP.dc_hd (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow)) (ZdInitLibP.oval op))
                    (ZdInitLibP.oval oh));
            [exact MI5| lia| lia| lia
            | cbn [ZdCopyRawP.c_win ZdCopyRawP.dc_hd ZdCopyRawP.dc_prv ZdCopyRawP.dc_win ZdCopyRawP.dc_set]; lia
            | cbn [ZdCopyRawP.c_prv ZdCopyRawP.dc_hd ZdCopyRawP.dc_prv ZdCopyRawP.dc_win ZdCopyRawP.dc_set]; lia
            | cbn [ZdCopyRawP.c_hd ZdCopyRawP.dc_hd ZdCopyRawP.dc_prv ZdCopyRawP.dc_win ZdCopyRawP.dc_set]; lia
            | exact NUL| exact NC5| ].
          intros mF a0x a2x NCF MUF WMF MIF.
          apply evt_done.
          clear NUL.
          set (cF := ZdCopyRawP.dc_pbuf (ZdCopyRawP.dc_hd (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow))
                                                             (ZdInitLibP.oval op)) (ZdInitLibP.oval oh)) (ZdInitLibP.oval ob)) in *.
          destruct (SGC m5 mF MUF WMF ST5 FRa5 PD5 SRC5) as (STF & FRF & PDF & SRCF).
                                                                                                          
          destruct (ZdInitLibP.keep_lib st5 _ m5 mF _ errv5 ab _ HP5 AEF5 ERR5 AUX5 MUF WMF) as (AEFF & ERRF & AUXF & HPF).
          { constructor; [|constructor]. right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
            split; [dcu_in_q0| lia]. }
          assert (RPF : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m5 mF).
          { eapply (ZdInitLibP.rpres_fresh st5 (ZdInitLibP.oblkI ob (req_fa LBZ 4) ++ ZdInitLibP.oblkI oh (req_fa HSZ 2)
                      ++ ZdInitLibP.oblkI op (req_fa WSZ 2) ++ ZdInitLibP.oblkI ow (req_fa WSZ 2) ++ [(q0, A0, req_fa 1 5968)])
                      (LB ++ LBL) m5 mF (bv_unsigned sp) lo);
              [rewrite <- !app_assoc; exact HP5| exact MUF| exact WMF| exact ATL| lia|].
            constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                          split; [dcu_in_q0| lia]| constructor]. }
          destruct (rw_C8_of_wviewP_s7 mF (pd + 56) ltac:(lia) ltac:(lia) ltac:(unfold id in PDI'; lia)) as (dst & DST).
          { intros a Ha. destruct PDF as (_ & (_ & _ & WV)). replace a with (pd + (a - pd)) by lia. apply WV.
            cbn [cells_size csize]. lia. }
          assert (CARF : dcu_carry mF pv S AddrPS.f_fa_zalloc_hook 0 NS pd (bv_unsigned sp + -80) z0 z1 cF
                           (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) dst)
            by exact (conj (proj1 (proj2 SRCF)) (conj NCF (conj FRF DST))).
                                                                                                                
          set (LK := (q0, A0, req_fa 1 5968) :: LB ++ LBL).
          assert (RZ : rclient_range LK (bv_unsigned sp - 80) pv 112).
          { destruct PVB as (b & Hb & B1 & B2). right; right. exists b. split; [right; exact Hb| lia]. }
          assert (RN : rclient_range LK (bv_unsigned sp - 80) NS 5968).
          { right; right. exists (q0, A0, req_fa 1 5968). split; [left; reflexivity|].
            cbn [blk_addr blk_size fst snd]. unfold req_fa. lia. }
          assert (RF : rclient_range LK (bv_unsigned sp - 80) (bv_unsigned sp + -80)
                         (Z.of_nat (cells_size (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)))) by (left; lia).
          assert (RD : rclient_range LK (bv_unsigned sp - 80) (pd + 56) 8).
          { destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; right; exists b; split; [right; exact Hb| lia]| left; lia]. }
                                                          
          unfold TLG, ZdInitModelP.anyd. rewrite BW, BP, BH, BB, ANY, TK1, TK2, TK3, TK4.
                                    
          pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HPF) as ND0.
          destruct (dcu_stage d ob (n + 4) (req_fa LBZ 4)
                      (ZdInitFailP.onb oh (n + 3) (req_fa HSZ 2) ++ ZdInitFailP.onb op (n + 2) (req_fa WSZ 2)
                       ++ ZdInitFailP.onb ow (n + 1) (req_fa WSZ 2) ++ (Z.to_N n, (q0, req_fa 1 5968)) :: d_blocks d)
                      _ q0 ND0) as (pB & AB1 & nB & SL1 & EL1 & ED1).
          eapply (dcu_slot_b ZFR) with (LK := LK) (lo := lo) (ab := ab) (errv := errv5) (pv := pv) (S := S)
            (za := AddrPS.f_fa_zalloc_hook) (opq := 0) (NS := NS) (pd := pd) (FRA := bv_unsigned sp + -80)
            (z0 := z0) (z1 := z1) (c := cF) (FRc := ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) (dst := dst)
            (p := pB) (A := AB1) (n := nB);
            [exact HPF| exact ERRF| exact AUXF| exact MIF| rewrite USP; exact STF| exact ATL
            | rewrite USP; unfold HOOK_STACK_P; lia| rewrite USP; lia| exact AB| exact TP| lia| lia| lia| lia| exact CARF
            | intros b Hb; rewrite EL1; dcu_in_tail Hb
            | rewrite USP; exact RZ| rewrite USP; exact RN| rewrite USP; exact RF| rewrite USP; exact RD| exact SL1| ].
          intros stb mb rab t0e t1e t2e a0e a1e a2e a3e a4e a5e a6e a7e t3e t4e t5e t6e HPb SOb MIb STb ERRb AUXb CARb RPb.
          rewrite EL1 in HPb, RPb. rewrite ED1.
                             
          pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HPb) as ND1.
          destruct (dcu_stage d oh (n + 3) (req_fa HSZ 2)
                      (ZdInitFailP.onb op (n + 2) (req_fa WSZ 2)
                       ++ ZdInitFailP.onb ow (n + 1) (req_fa WSZ 2) ++ (Z.to_N n, (q0, req_fa 1 5968)) :: d_blocks d)
                      _ q0 ND1) as (pH & AH1 & nH & SL2 & EL2 & ED2).
          eapply (dcu_slot_h ZFR) with (LK := LK) (lo := lo) (ab := ab) (errv := errv5) (pv := pv) (S := S)
            (za := AddrPS.f_fa_zalloc_hook) (opq := 0) (NS := NS) (pd := pd) (FRA := bv_unsigned sp + -80)
            (z0 := z0) (z1 := z1) (c := cF) (FRc := ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) (dst := dst)
            (p := pH) (A := AH1) (n := nH);
            [exact HPb| exact ERRb| exact AUXb| exact MIb| exact STb| exact ATL
            | rewrite USP; unfold HOOK_STACK_P; lia| rewrite USP; lia| exact AB| exact TP| lia| lia| lia| lia| lia
            | unfold cF; cbn [ZdCopyRawP.c_hd ZdCopyRawP.dc_pbuf ZdCopyRawP.dc_hd ZdCopyRawP.dc_prv ZdCopyRawP.dc_win ZdCopyRawP.dc_set];
              lia
            | exact CARb| intros b Hb; rewrite EL2; dcu_in_tail Hb
            | rewrite USP; exact RZ| rewrite USP; exact RN| rewrite USP; exact RF| rewrite USP; exact RD| exact SL2| ].
          intros sth mh rah t0g t1g t2g a1g a2g a3g a4g a5g a6g a7g t3g t4g t5g t6g HPh SOh MIh STh ERRh AUXh CARh RPh.
          rewrite EL2 in HPh, RPh. rewrite ED2.
                             
          pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HPh) as ND2.
          destruct (dcu_stage d op (n + 2) (req_fa WSZ 2)
                      (ZdInitFailP.onb ow (n + 1) (req_fa WSZ 2) ++ (Z.to_N n, (q0, req_fa 1 5968)) :: d_blocks d)
                      _ q0 ND2) as (pP & AP1 & nP & SL3 & EL3 & ED3).
          eapply (dcu_slot_p ZFR) with (LK := LK) (lo := lo) (ab := ab) (errv := errv5) (pv := pv) (S := S)
            (za := AddrPS.f_fa_zalloc_hook) (opq := 0) (NS := NS) (pd := pd) (FRA := bv_unsigned sp + -80)
            (z0 := z0) (z1 := z1) (c := cF) (FRc := ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) (dst := dst)
            (p := pP) (A := AP1) (n := nP);
            [exact HPh| exact ERRh| exact AUXh| exact MIh| exact STh| exact ATL
            | rewrite USP; unfold HOOK_STACK_P; lia| rewrite USP; lia| exact AB| exact TP| lia| lia| lia| lia| lia
            | unfold cF; cbn [ZdCopyRawP.c_prv ZdCopyRawP.dc_pbuf ZdCopyRawP.dc_hd ZdCopyRawP.dc_prv ZdCopyRawP.dc_win ZdCopyRawP.dc_set];
              lia
            | exact CARh| intros b Hb; rewrite EL3; dcu_in_tail Hb
            | rewrite USP; exact RZ| rewrite USP; exact RN| rewrite USP; exact RF| rewrite USP; exact RD| exact SL3| ].
          intros stp mp rap t0h t1h t2h a1h a2h a3h a4h a5h a6h a7h t3h t4h t5h t6h HPp SOp MIp STp ERRp AUXp CARp RPp.
          rewrite EL3 in HPp, RPp. rewrite ED3.
                               
          pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HPp) as ND3.
          destruct (dcu_stage d ow (n + 1) (req_fa WSZ 2) ((Z.to_N n, (q0, req_fa 1 5968)) :: d_blocks d)
                      _ q0 ND3) as (pW & AW1 & nW & SL4 & EL4 & ED4).
          eapply (dcu_slot_w ZFR) with (LK := LK) (lo := lo) (ab := ab) (errv := errv5) (pv := pv) (S := S)
            (za := AddrPS.f_fa_zalloc_hook) (opq := 0) (NS := NS) (pd := pd) (FRA := bv_unsigned sp + -80)
            (z0 := z0) (z1 := z1) (c := cF) (FRc := ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) (dst := dst)
            (p := pW) (A := AW1) (n := nW);
            [exact HPp| exact ERRp| exact AUXp| exact MIp| exact STp| exact ATL
            | rewrite USP; unfold HOOK_STACK_P; lia| rewrite USP; lia| exact AB| exact TP| lia| lia| lia| lia| lia
            | unfold cF; cbn [ZdCopyRawP.c_win ZdCopyRawP.dc_pbuf ZdCopyRawP.dc_hd ZdCopyRawP.dc_prv ZdCopyRawP.dc_win ZdCopyRawP.dc_set];
              lia
            | exact CARp| intros b Hb; rewrite EL4; dcu_in_tail Hb
            | rewrite USP; exact RZ| rewrite USP; exact RN| rewrite USP; exact RF| rewrite USP; exact RD| exact SL4| ].
          intros stw mw ra_w t0i t1i t2i a1i a2i a3i a4i a5i a6i a7i t3i t4i t5i t6i HPw SOw MIw STw ERRw AUXw CARw RPw.
          rewrite EL4 in HPw, RPw. rewrite ED4.
                                                                 
          pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HPw) as ND4.
          assert (ELS : lb_remove q0 ((q0, A0, req_fa 1 5968) :: LB ++ LBL) = LB ++ LBL) by (apply dcu_lbr_head; exact ND4).
          assert (EDS : sd_blocks (sd_blocks d ((Z.to_N n, (q0, req_fa 1 5968)) :: d_blocks d))
                          (blk_remove (Z.to_N n) (d_blocks (sd_blocks d ((Z.to_N n, (q0, req_fa 1 5968)) :: d_blocks d))))
                        = d).
          { rewrite d_blocks_sd, sd_blocks_sd_blocks. cbn [blk_remove]. rewrite N.eqb_refl. apply HookPProof.sd_blocks_id. }
          rewrite USP in STw.
          destruct CARw as (ZVw & _ & FRw & DCw).
          eapply (dcu_slot_s ZFR) with (lo := lo) (ab := ab) (errv := errv5) (pv := pv) (S := S)
            (za := AddrPS.f_fa_zalloc_hook) (opq := 0) (NS := NS) (pd := pd) (z0 := z0) (z1 := z1) (j := j)
            (dst := dst) (b0 := Z.to_N n) (pS := q0) (AS := A0) (nS := req_fa 1 5968);
            [exact HPw| exact ERRw| exact AUXw| exact MIw
            | replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact STw| exact ATL
            | unfold HOOK_STACK_P; lia| lia| exact AB| exact TP| lia| lia| lia| exact PD0| lia| exact PD8
            | unfold id in PDA; lia| exact ZVw| exact FRw| exact DCw
            | rewrite ELS; destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; right; exists b; split; [exact Hb| lia]| left; lia]
            | rewrite d_blocks_sd; cbn [blk_lookup]; rewrite N.eqb_refl; reflexivity
            | left; reflexivity
            | unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR; lia| ].
          intros sts mS t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f t3f t4f t5f t6f msS HPs SOs ERRs AUXs RPs POST.
          rewrite ELS in HPs, RPs. rewrite EDS.
          destruct POST as (mT & ET & MIT & STT & DCT & MUT & WMT). subst msS.
                                                                                                       
          assert (AEFs : aef_cells psegsS PAEF_BLOCK PAEF_EXT mS (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d)))))).
          { eapply dcu_aef_rp; [exact RPs|]. eapply dcu_aef_rp; [exact RPw|]. eapply dcu_aef_rp; [exact RPp|].
            eapply dcu_aef_rp; [exact RPh|]. eapply dcu_aef_rp; [exact RPb|]. exact AEFF. }
          destruct (ZdInitLibP.keep_lib sts (LB ++ LBL) mS mT _ errv5 ab _ HPs AEFs ERRs AUXs MUT WMT)
            as (AEFT & ERRT & AUXT & HPT).
          { constructor; [| constructor].
            destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; exists b; cbn [fst snd]; split; [exact Hb| lia]| left; cbn [fst snd]; lia]. }
          assert (RPT : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m mT).
          { eapply rpres_trans; [exact RP5|]. eapply rpres_trans; [exact RPF|].
            eapply rpres_trans; [eapply rpres_weaken; [exact RPb| rewrite USP; lia| intros b Hb; dcu_in_old Hb| intros a []]|].
            eapply rpres_trans; [eapply rpres_weaken; [exact RPh| rewrite USP; lia| intros b Hb; dcu_in_old Hb| intros a []]|].
            eapply rpres_trans; [eapply rpres_weaken; [exact RPp| rewrite USP; lia| intros b Hb; dcu_in_old Hb| intros a []]|].
            eapply rpres_trans; [eapply rpres_weaken; [exact RPw| rewrite USP; lia| intros b Hb; dcu_in_old Hb| intros a []]|].
            eapply rpres_trans; [eapply rpres_weaken; [exact RPs| lia| intros b Hb; exact Hb| intros a []]|].
            eapply (PSpPres.rpres_of_munch sts (LB ++ LBL) (bv_unsigned sp) lo); [exact HPs| exact MUT| exact WMT| | exact ATL| lia].
            constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE; left; lia
                         | constructor]. }
          cbn [replayD]. apply implMD_ret. apply evt_done.
          unfold Q. cbv beta. try fold BIT. try fold n. cbn [fst snd].
          apply implM_modify_ret'. apply evt_done.
          unfold ZdCopyModelP.dc_res14. rewrite B0n. unfold ZdInitModelP.anyd. rewrite BW, BP, BH, BB, ANY.
          cbv beta iota zeta.
          do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
          split; [reflexivity|]. split; [exact FRM5|].
          split; [vm_compute; split; congruence|].
          split; [apply sd_alloc_n_selfx|].
          split; [rewrite d_alloc_n_sd, TK5; try unfold ZdStmtDP.ZD_TICKS; lia|].
          split; [intros b []|]. split; [constructor|].
          split; [exact I|].
          split; [cbn [app]; exact HPT|].
          split; [rewrite SOs, SOw, SOp, SOh, SOb; exact SO5|].
          split; [eapply dcu_aef_eq; [exact AEFT| reflexivity| reflexivity| reflexivity]|].
          split; [exact MIT|]. split; [exact STT|]. split; [exact ERRT|]. split; [exact AUXT|].
          split; [exact RPT|].
          split; [eapply (src_keep st m mT d LB LBL HA pv z ds (bv_unsigned sp) pd [] []);
                  [exact SRD0| exact HP| exact RPT| exact PDX| exact PVB| intros b _; reflexivity]|].
          split; [intros E; vm_compute in E; discriminate E|]. split; reflexivity.

        -                                                                                                        
                                                                 
          repeat rewrite orb_false_iff in ANY. destruct ANY as (((IW & IP) & IH) & IB).
          destruct ow as [[[qW Aw] bW]|]; [|discriminate IW].
          destruct op as [[[qP Ap] bP]|]; [|discriminate IP].
          destruct oh as [[[qH Ah] bH]|]; [|discriminate IH].
          destruct ob as [[[qB Ab] bB]|]; [|discriminate IB].
          clear IW IP IH IB IO.
          cbn [ZdInitLibP.isnone ZdInitLibP.oval ZdInitLibP.obody ZdInitLibP.oblkI app] in BW, BP, BH, BB, OBW5, OBP5, OBH5,
            OBB5, OVB, HP5, NC5 |- *.
          set (NB := ZdInitFailP.nb5 (Some (qW, Aw, bW)) (Some (qP, Ap, bP)) (Some (qH, Ah, bH)) (Some (qB, Ab, bB)) n q0
                       (req_fa WSZ 2) (req_fa HSZ 2) (req_fa LBZ 4) (req_fa 1 5968)).
          set (NL := ZdInitFailP.nl5 (Some (qW, Aw, bW)) (Some (qP, Ap, bP)) (Some (qH, Ah, bH)) (Some (qB, Ab, bB)) q0 A0
                       (req_fa WSZ 2) (req_fa HSZ 2) (req_fa LBZ 4) (req_fa 1 5968)).
          assert (NLE : NL = [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2); (qW, Aw, req_fa WSZ 2);
                              (q0, A0, req_fa 1 5968)]) by reflexivity.
          assert (HP5' : RHEAP st5 (NL ++ LB ++ LBL) m5) by exact HP5.
          assert (INSn : In (q0, A0, req_fa 1 5968) (NL ++ LB ++ LBL))
            by (apply in_or_app; left; rewrite NLE; right; right; right; right; left; reflexivity).
          pose proof (ZdInitFailP.nb5_all qW Aw bW qP Ap bP qH Ah bH qB Ab bB n q0 A0 (req_fa WSZ 2) (req_fa HSZ 2)
                        (req_fa LBZ 4) (req_fa 1 5968) (d_blocks d) LBL AN0) as LK.
          cbv zeta in LK. fold NB NL in LK. destruct LK as (LKS & LKW & LKP & LKH & LKB).
                                       
          pose proof (RPI.RHEAP_block_range_proof _ _ _ (qW, Aw, req_fa WSZ 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; right; right; left; reflexivity)) as (QW1 & QW2 & QW3 & QW4 & QW5).
          pose proof (RPI.RHEAP_block_range_proof _ _ _ (qP, Ap, req_fa WSZ 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; right; left; reflexivity)) as (QP1 & QP2 & QP3 & QP4 & QP5).
          pose proof (RPI.RHEAP_block_range_proof _ _ _ (qH, Ah, req_fa HSZ 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; left; reflexivity)) as (QH1 & QH2 & QH3 & QH4 & QH5).
          pose proof (RPI.RHEAP_block_range_proof _ _ _ (qB, Ab, req_fa LBZ 4) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; left; reflexivity)) as (QB1 & QB2 & QB3 & QB4 & QB5).
          cbn [blk_addr blk_size fst snd] in QW1, QW2, QW3, QW4, QW5, QP1, QP2, QP3, QP4, QP5, QH1, QH2, QH3, QH4, QH5,
            QB1, QB2, QB3, QB4, QB5.
          unfold req_fa in QW3, QW4, QW5, QP3, QP4, QP5, QH3, QH4, QH5, QB3, QB4, QB5.
          match type of QW5 with ?T => change (id T) in QW5 end. match type of QP5 with ?T => change (id T) in QP5 end.
          match type of QH5 with ?T => change (id T) in QH5 end. match type of QB5 with ?T => change (id T) in QB5 end.
          assert (HPn : RHEAP st5 ([(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                    (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)] ++ LB ++ LBL) m5)
            by (rewrite <- NLE; exact HP5').
                                                                                                                          
                               
          assert (AAP : ZdRepP.all_apart [(pd, 112); (NS, 5968); (Aw + HOOK_HDR, 2 * WSZ); (Ap + HOOK_HDR, 2 * WSZ);
                                          (Ah + HOOK_HDR, 2 * HSZ); (Ab + HOOK_HDR, 4 * LBZ)]).
          { assert (NDq : List.NoDup (map blk_id NL)).
            { pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HP5') as ND. rewrite map_app in ND.
              exact (NoDup_app_remove_r _ _ ND). }
            destruct PDB as [(bz & Hbz & Bz1 & Bz2)|(PF1 & PF2)].
            2:{ match goal with |- ZdRepP.all_apart ((?a, ?n) :: ?r) =>
                  change (Forall (fun bk : Z * Z => a + n <= fst bk \/ fst bk + snd bk <= a) r /\ ZdRepP.all_apart r) end.
                split.
                - repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; right;
                    clear - ENS RA4 QW4 QP4 QH4 QB4 PF1 ATL LOSP; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR in *; lia.
                - apply NoDup_rev in NDq. rewrite NLE in NDq. cbn [map app rev blk_id fst] in NDq.
                  eapply (ZdInitLibP.all_apart_blocks st5 (NL ++ LB ++ LBL) m5 _
                            [(q0, A0, req_fa 1 5968); (qW, Aw, req_fa WSZ 2); (qP, Ap, req_fa WSZ 2); (qH, Ah, req_fa HSZ 2);
                             (qB, Ab, req_fa LBZ 4)]); [exact HP5'| | exact NDq|].
                  + intros b Hb. apply in_or_app. left. rewrite NLE. cbn [In] in Hb |- *. clear - Hb. tauto.
                  + unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *.
                    repeat apply Forall2_cons; try apply Forall2_nil; cbn [blk_addr blk_size fst snd]; split; lia. }
            assert (NDp : List.NoDup (map blk_id (NL ++ [bz]))).
            { rewrite map_app. apply (ZdInitLibP.nodup_prefix_pick _ (map blk_id (LB ++ LBL))).
              - rewrite <- map_app. exact (RPI.RHEAP_blocks_nodup_proof _ _ _ HP5').
              - apply in_map. exact Hbz. }
            apply NoDup_rev in NDp. rewrite NLE in NDp. cbn [map app rev blk_id fst] in NDp.
            eapply (ZdInitLibP.all_apart_blocks st5 (NL ++ LB ++ LBL) m5 _
                      [bz; (q0, A0, req_fa 1 5968); (qW, Aw, req_fa WSZ 2); (qP, Ap, req_fa WSZ 2); (qH, Ah, req_fa HSZ 2);
                       (qB, Ab, req_fa LBZ 4)]); [exact HP5'| | exact NDp|].
            + intros b Hb. apply in_or_app. destruct Hb as [<-|Hb]; [right; exact Hbz|].
              left. rewrite NLE. cbn [In] in Hb |- *. clear - Hb. tauto.
            + unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *.
              repeat apply Forall2_cons; try apply Forall2_nil; cbn [blk_addr blk_size fst snd]; split; lia. }
          match type of PDB with ?T => change (id T) in PDB end.
          pose proof AAP as AA6. cbn [ZdRepP.all_apart] in AA6. destruct AA6 as (APD & AA5).
          apply Forall_cons_iff in APD as [A_pd_NS APD]. apply Forall_cons_iff in APD as [A_pd_W APD].
          apply Forall_cons_iff in APD as [A_pd_P APD]. apply Forall_cons_iff in APD as [A_pd_H APD].
          apply Forall_cons_iff in APD as [A_pd_B _]. cbn [fst snd] in A_pd_NS, A_pd_W, A_pd_P, A_pd_H, A_pd_B.
          destruct (aa5 _ _ _ _ _ _ _ _ _ _ AA5) as (A_NW & A_NP & A_NH & A_NB & A_WP & A_WH & A_WB & A_PH & A_PB & A_HB).
          clear AA5.
                                                                                                          
          pose proof SRCI as SRI. unfold srcf_ivls in SRI.
          apply Forall_cons_iff in SRI as [SIs SRI]. apply Forall_cons_iff in SRI as [SIv SRI].
          apply Forall_cons_iff in SRI as [SIw SRI]. apply Forall_cons_iff in SRI as [SIp SRI].
          apply Forall_cons_iff in SRI as [SIh SRI]. apply Forall_cons_iff in SRI as [SIb _].
          cbn [fst snd] in SIs, SIv, SIw, SIp, SIh, SIb.
          destruct SIs as ((bS' & IbS' & KS1 & KS2) & DS_S & _). destruct SIv as ((bvb & Ibv & KV1 & KV2) & DS_v & _).
          destruct SIw as ((bw & Ibw & KW1 & KW2) & DS_w & _). destruct SIp as ((bp & Ibp & KP1 & KP2) & DS_p & _).
          destruct SIh as ((bh & Ibh & KH1 & KH2) & DS_h & _). destruct SIb as ((bb & Ibb & KB1 & KB2) & DS_b & _).
                                                                                                     
          match type of A_pd_NS with ?T => change (id T) in A_pd_NS end. match type of A_pd_W with ?T => change (id T) in A_pd_W end.
          match type of A_pd_P with ?T => change (id T) in A_pd_P end. match type of A_pd_H with ?T => change (id T) in A_pd_H end.
          match type of A_pd_B with ?T => change (id T) in A_pd_B end. match type of DS_S with ?T => change (id T) in DS_S end.
          match type of DS_v with ?T => change (id T) in DS_v end. match type of DS_w with ?T => change (id T) in DS_w end.
          match type of DS_p with ?T => change (id T) in DS_p end. match type of DS_h with ?T => change (id T) in DS_h end.
          match type of DS_b with ?T => change (id T) in DS_b end. try (match type of PVNS with ?T => change (id T) in PVNS end).
          pose proof (RPI.RHEAP_block_range_proof _ _ _ bw HP Ibw) as (OW1 & OW2 & OW3 & OW4 & _).
          pose proof (RPI.RHEAP_block_range_proof _ _ _ bp HP Ibp) as (OP1 & OP2 & OP3 & OP4 & _).
          pose proof (RPI.RHEAP_block_range_proof _ _ _ bh HP Ibh) as (OH1 & OH2 & OH3 & OH4 & _).
          pose proof (RPI.RHEAP_block_range_proof _ _ _ bb HP Ibb) as (OB1 & OB2 & OB3 & OB4 & _).
                                                                              
          assert (NOA : forall bn b x k y jj, In bn [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                                    (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)] -> In b (LB ++ LBL) ->
                          blk_addr bn <= x -> x + k <= blk_addr bn + blk_size bn -> blk_addr b <= y ->
                          y + jj <= blk_addr b + blk_size b -> ZdCopyRaw2P.apart x k y jj)
            by (intros bn b x k y jj Hbn Hb B1 B2 B3 B4;
                exact (new_old_apart st5 [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                          (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)] (LB ++ LBL) m5
                                         bn b x k y jj HPn Hbn Hb B1 B2 B3 B4)).
                                                                                                      
          assert (IBS : In (q0, A0, req_fa 1 5968) [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                                     (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)])
            by (right; right; right; right; left; reflexivity).
          assert (IBW : In (qW, Aw, req_fa WSZ 2) [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                                   (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)])
            by (right; right; right; left; reflexivity).
          assert (IBP : In (qP, Ap, req_fa WSZ 2) [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                                   (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)])
            by (right; right; left; reflexivity).
          assert (IBH : In (qH, Ah, req_fa HSZ 2) [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                                   (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)])
            by (right; left; reflexivity).
          assert (IBB : In (qB, Ab, req_fa LBZ 4) [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                                   (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)])
            by (left; reflexivity).

          assert (DCA : ZdCopyRaw2P.dc_ap14 pd NS (Aw + HOOK_HDR) (Ap + HOOK_HDR) (Ah + HOOK_HDR) (Ab + HOOK_HDR)
                          pv S (ZdCopyRawP.c_win cs) (ZdCopyRawP.c_prv cs) (ZdCopyRawP.c_hd cs) (ZdCopyRawP.c_pb cs)
                          (2 * WSZ) (2 * HSZ) (4 * LBZ)).
          { unfold ZdCopyRaw2P.dc_ap14.
            split; [exact A_pd_NS|].
            split; [exact A_pd_W|].
            split; [exact A_pd_P|].
            split; [exact A_pd_H|].
            split; [exact A_pd_B|].
            split; [exact A_NW|].
            split; [exact A_NP|].
            split; [exact A_NH|].
            split; [exact A_NB|].
            split; [exact A_WP|].
            split; [exact A_WH|].
            split; [exact A_WB|].
            split; [exact A_PH|].
            split; [exact A_PB|].
            split; [exact A_HB|].
            split; [exact DS_v|].
            split; [exact DS_S|].
            split; [exact DS_w|].
            split; [exact DS_p|].
            split; [exact DS_h|].
            split; [exact DS_b|].
            split; [eapply (NOA _ _ _ _ _ _ IBS Ibv); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBS IbS'); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBS Ibw); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBS Ibp); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBS Ibh); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBS Ibb); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBW Ibv); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBW IbS'); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBW Ibw); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBW Ibp); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBW Ibh); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBW Ibb); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBP Ibv); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBP IbS'); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBP Ibw); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBP Ibp); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBP Ibh); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBP Ibb); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBH Ibv); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBH IbS'); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBH Ibw); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBH Ibp); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBH Ibh); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBH Ibb); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBB Ibv); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBB IbS'); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBB Ibw); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBB Ibp); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBB Ibh); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            eapply (NOA _ _ _ _ _ _ IBB Ibb); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]. }

                                                                                            
          set (cH := ZdCopyRawP.dc_hd (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (Aw + HOOK_HDR)) (Ap + HOOK_HDR))
                       (Ah + HOOK_HDR)) in *.
          destruct (deq_core ds dt DQ) as (_ & Ews' & _ & Elb' & _ & _). fold LBZ in Elb'. fold WSZ in Ews'.
          destruct (dcu_deq_more ds dt DQ) as (Esn & Epbs & Epo3 & Epn3 & Ehw3 & Est3 & Ein3).
          pose proof SY as (SN0 & SNR).
          pose proof INV as (_ & _ & _ & _ & PO0 & PO1 & _ & _ & _ & PPV2 & PHD2 & _ & _ & WPL & WIN2 & PPL & PRV2 & HPL & HD2
                             & BPL & PB2 & HWR & INS0).
          match type of WPL with ?T => change (id T) in WPL end. match type of PPL with ?T => change (id T) in PPL end.
          match type of HPL with ?T => change (id T) in HPL end. match type of BPL with ?T => change (id T) in BPL end.
          pose proof RG as (_ & PEN & _).
          pose proof (dcu_prev_n_range dt ltac:(change (ds_w_size dt) with WSZ; lia)) as PNR.
          assert (EPO : ZdCopyRawP.c_po cs - ZdCopyRawP.c_pb cs = ds_pending_out dt)
            by (change (ZdCopyRawP.c_po cs) with (DSLayout.p_pending_buf p + ds_pending_out dt);
                change (ZdCopyRawP.c_pb cs) with (DSLayout.p_pending_buf p); lia).
          pose proof SRC5 as (SC5 & ZV5 & WS5 & PS5 & HS5 & BS5).
                                                                                                                   
                            
          apply implM_prefix'.
          eapply (ZdCopyRaw2P.dc_ok _ m5 FR5 fc5) with (pv := pv) (pd := pd) (S := S) (NS := NS) (B := Ab + HOOK_HDR)
            (za := AddrPS.f_fa_zalloc_hook) (zf := AddrPS.f_fa_zfree_hook) (opq := 0) (z0 := z0) (z1 := z1) (pdj := pdj)
            (wj := bW) (wsrc := wsrc) (pj := bP) (psrc := psrc) (hj := bH) (hsrc := hsrc) (bj := bB) (bsrc := bsrc)
            (c := cH) (cs := cs).
          { exact MI5. }
          { lia. }
          { lia. }
          { lia. }
          { lia. }
          { exact PD8. }
          { lia. }
          { lia. }
          { lia. }
          { lia. }
          { unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { change (ZdCopyRawP.c_ws cH) with WSZ. lia. }
          { change (ZdCopyRawP.c_hs cH) with HSZ. lia. }
          { change (ZdCopyRawP.c_lb cH) with LBZ. lia. }
          { change (ZdCopyRawP.c_win cH) with (Aw + HOOK_HDR). unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { change (ZdCopyRawP.c_win cH) with (Aw + HOOK_HDR). change (ZdCopyRawP.c_ws cH) with WSZ. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { lia. }
          { change (ZdCopyRawP.c_ws cH) with WSZ. pose proof (@ATOP_hi rc). lia. }
          { change (ZdCopyRawP.c_ws cH) with WSZ. change (ZdCopyRawP.c_hw cs) with (ds_high_water dt). lia. }
          { change (ZdCopyRawP.c_prv cH) with (Ap + HOOK_HDR). unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { change (ZdCopyRawP.c_prv cH) with (Ap + HOOK_HDR). change (ZdCopyRawP.c_ws cH) with WSZ. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { change (ZdCopyRawP.c_prv cH) with (Ap + HOOK_HDR). unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. clear - QP2. Z.div_mod_to_equations. lia. }
          { lia. }
          { change (ZdCopyRawP.c_ws cH) with WSZ. pose proof (@ATOP_hi rc). lia. }
          { exact PPV2. }
          { change (ZdCopyRawP.c_hd cH) with (Ah + HOOK_HDR). unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { change (ZdCopyRawP.c_hd cH) with (Ah + HOOK_HDR). change (ZdCopyRawP.c_hs cH) with HSZ. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { change (ZdCopyRawP.c_hd cH) with (Ah + HOOK_HDR). unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. clear - QH2. Z.div_mod_to_equations. lia. }
          { lia. }
          { change (ZdCopyRawP.c_hs cH) with HSZ. pose proof (@ATOP_hi rc). lia. }
          { exact PHD2. }
          { change (ZdCopyRawP.c_lb cH) with LBZ. pose proof (@ATOP_hi rc). unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { lia. }
          { change (ZdCopyRawP.c_lb cH) with LBZ. pose proof (@ATOP_hi rc). lia. }
          { change (ZdCopyRawP.c_po cs) with (DSLayout.p_pending_buf p + ds_pending_out dt).
            change (ZdCopyRawP.c_pb cs) with (DSLayout.p_pending_buf p). lia. }
          { change (ZdCopyRawP.c_pn cs) with (ds_pending dt). lia. }
          { change (ZdCopyRawP.c_po cs) with (DSLayout.p_pending_buf p + ds_pending_out dt).
            change (ZdCopyRawP.c_pb cs) with (DSLayout.p_pending_buf p). change (ZdCopyRawP.c_pn cs) with (ds_pending dt).
            change (ZdCopyRawP.c_lb cH) with LBZ. lia. }
          { reflexivity. }
          { change (ZdCopyRawP.c_sn cs) with (ds_sym_next dt). lia. }
          { change (ZdCopyRawP.c_sn cs) with (ds_sym_next dt). change (ZdCopyRawP.c_lb cH) with LBZ. lia. }
          { exact DCA. }
          { exact ZV5. }
          { exact PD5. }
          { exact NC5. }
          { exact SC5. }
          { change (ZdCopyRawP.c_win cH) with (Aw + HOOK_HDR). change (ZdCopyRawP.c_ws cH) with WSZ.
            replace (2 * WSZ) with (WSZ * 2) by lia. exact (proj1 OBW5). }
          { exact WS5. }
          { change (ZdCopyRawP.c_prv cH) with (Ap + HOOK_HDR). change (ZdCopyRawP.c_ws cH) with WSZ.
            replace (2 * WSZ) with (WSZ * 2) by lia. exact (proj1 OBP5). }
          { exact PS5. }
          { change (ZdCopyRawP.c_hd cH) with (Ah + HOOK_HDR). change (ZdCopyRawP.c_hs cH) with HSZ.
            replace (2 * HSZ) with (HSZ * 2) by lia. exact (proj1 OBH5). }
          { exact HS5. }
          { change (ZdCopyRawP.c_lb cH) with LBZ. replace (4 * LBZ) with (LBZ * 4) by lia. exact (proj1 OBB5). }
          { exact BS5. }
          intros m6 t0e t1e t2e a4e a5e a6e a7e t3e t4e t5e t6e MI6 NC6 ZD6 W6 P6 H6 B6 ZV6 SC6 WS6 PS6 HS6 BS6 MU6 WM6.
          change (ZdCopyRawP.c_win cH) with (Aw + HOOK_HDR) in MU6, W6.
          change (ZdCopyRawP.c_prv cH) with (Ap + HOOK_HDR) in MU6, P6.
          change (ZdCopyRawP.c_hd cH) with (Ah + HOOK_HDR) in MU6, H6.
          change (ZdCopyRawP.c_ws cH) with WSZ in MU6, W6, P6, WS6, PS6.
          change (ZdCopyRawP.c_hs cH) with HSZ in MU6, H6, HS6.
          change (ZdCopyRawP.c_lb cH) with LBZ in MU6, B6, BS6.
          rewrite EPO in B6.

                                                                                                                            
          assert (FW6 : Forall (fun w : Z * Z => exists bn, In bn NL /\ blk_addr bn <= fst w /\ snd w <= blk_addr bn + blk_size bn)
                          [(NS, NS + 5968); (Aw + HOOK_HDR, Aw + HOOK_HDR + 2 * WSZ); (Ap + HOOK_HDR, Ap + HOOK_HDR + 2 * WSZ);
                           (Ah + HOOK_HDR, Ah + HOOK_HDR + 2 * HSZ); (Ab + HOOK_HDR, Ab + HOOK_HDR + 4 * LBZ)]).
          { rewrite NLE. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
            - exists (q0, A0, req_fa 1 5968). split; [right; right; right; right; left; reflexivity|].
              cbn [blk_addr blk_size fst snd]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa. lia.
            - exists (qW, Aw, req_fa WSZ 2). split; [right; right; right; left; reflexivity|].
              cbn [blk_addr blk_size fst snd]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa. lia.
            - exists (qP, Ap, req_fa WSZ 2). split; [right; right; left; reflexivity|].
              cbn [blk_addr blk_size fst snd]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa. lia.
            - exists (qH, Ah, req_fa HSZ 2). split; [right; left; reflexivity|].
              cbn [blk_addr blk_size fst snd]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa. lia.
            - exists (qB, Ab, req_fa LBZ 4). split; [left; reflexivity|].
              cbn [blk_addr blk_size fst snd]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa. lia. }
          destruct (ZdInitLibP.keep_lib st5 (NL ++ LB ++ LBL) m5 m6 _ errv5 ab _ HP5' AEF5 ERR5 AUX5 MU6 WM6)
            as (AEF6 & ERR6 & AUX6 & HP6).
          { constructor.
            - destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; exists b; cbn [fst snd]; split; [apply in_or_app; right; exact Hb| lia]| left; cbn [fst snd]; lia].
            - eapply Forall_impl; [| exact FW6]. intros [x y] (bn & Hbn & N1 & N2). right. exists bn.
              split; [apply in_or_app; left; exact Hbn| exact (conj N1 N2)]. }
          assert (RP6 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m5 m6).
          { eapply (ZdInitLibP.rpres_fresh st5 NL (LB ++ LBL) m5 m6 (bv_unsigned sp) lo);
              [exact HP5'| exact MU6| exact WM6| exact ATL| lia|].
            constructor.
            - left. intros a Ha. cbn [fst snd] in Ha. unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE. left. lia.
            - eapply Forall_impl; [| exact FW6]. intros [x y] (bn & Hbn & N1 & N2). right; right. exists bn.
              split; [exact Hbn| exact (conj N1 N2)]. }
          assert (ST6 : stk psegsS m6 lo (bv_unsigned sp - 80)).
          { eapply stk_transport_disjoint; [exact ST5| exact MU6| exact WM6|].
            unfold id in PDA. cbn [disjoint_from]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          assert (FR6 : rw_cells psegsS m6 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)).
          { eapply rw_cells_transport; [exact FRa5| exact MU6| exact WM6|]. unfold ZdCopyRawP.dc_frame. simpl_sizes.
            unfold id in PDA. cbn [disjoint_from]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          clear MU6 WM6.
                            
          eapply evt_cut.
          { eapply (ZdCopyRawP.dc_ret m6 FR5 fc5) with (sp := sp) (lo := lo) (j := j);
              [replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact ST6| lia| exact FR6]. }
          intros ms8 (E8 & ST8). subst ms8. apply evt_done.
                                                                         
          unfold TLG, ZdInitModelP.anyd. rewrite BW, BP, BH, BB. cbn [orb replayD].
          apply implMD_ret. apply evt_done.
          unfold Q. cbv beta. try fold BIT. try fold n. cbn [fst snd].
          apply implM_modify_ret'. apply evt_done.
          unfold ZdCopyModelP.dc_res14. rewrite B0n. unfold ZdInitModelP.anyd. rewrite BW, BP, BH, BB. cbn [orb].
          cbv beta iota zeta.

          set (DD := DeflPend.dcpy14 ds (Z.to_N n) (Z.to_N (ZdInitModelP.tk1 n)) (Z.to_N (ZdInitModelP.tk2 n))
                       (Z.to_N (ZdInitModelP.tk3 n)) (Z.to_N (ZdInitModelP.tk4 n)) (G0 (ZdInitModelP.tk1 n))
                       (G0 (ZdInitModelP.tk2 n)) (G0 (ZdInitModelP.tk4 n))).
          set (TW := DeflPend.dcpy14 dt (Z.to_N n) (Z.to_N (ZdInitModelP.tk1 n)) (Z.to_N (ZdInitModelP.tk2 n))
                       (Z.to_N (ZdInitModelP.tk3 n)) (Z.to_N (ZdInitModelP.tk4 n)) (ZdInitCellP.bor bW)
                       (ZdInitCellP.bor bP) (ZdInitCellP.bor bB)).
          assert (RPT : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m6)
            by (eapply rpres_trans; [exact RP5| exact RP6]).
          assert (FRS : forall a, fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a -> m6 (wa a) = m (wa a))
            by exact (src_frame st m m6 d LB LBL (bv_unsigned sp) pv ds pd HP RPT PDX PVB).
                                                                                                        
          assert (LW : arr_len (ds_window TW) = 2 * WSZ).
          { unfold TW. DeflPend.dcpy14_cbn. fold WSZ. rewrite ZIface.arr_len_blit, ZdCopyRep2P.blk_bytes_len by lia. reflexivity. }
          assert (LP : arr_len (ds_prev TW) = WSZ).
          { unfold TW. DeflPend.dcpy14_cbn. fold WSZ. rewrite ZIface.arr_len_blit, ZdCopyRep2P.blk_ush_len by lia. reflexivity. }
          assert (LH : arr_len (ds_head TW) = HSZ).
          { unfold TW. DeflPend.dcpy14_cbn. exact DZ12. }
          assert (LB4 : arr_len (ds_pending_buf TW) = 4 * LBZ).
          { unfold TW. DeflPend.dcpy14_cbn. fold LBZ. rewrite !ZIface.arr_len_blit, ZdCopyRep2P.blk_bytes_len by lia. lia. }
          set (L5 := bmap (NB ++ d_blocks d) (NL ++ LBL)).
          assert (DBL : ZdRepP.dsk_blocks L5 TW NS (DSLayout.DSP pd (Aw + HOOK_HDR) (Ap + HOOK_HDR) (Ah + HOOK_HDR) (Ab + HOOK_HDR))).
          { unfold ZdRepP.dsk_blocks, ZdRepP.dsk_blocks_hz, ZdRepP.sgrant_at_hz.
            change (ds_self_blk TW) with (Z.to_N n).
            change (ds_window_blk TW) with (Some (Z.to_N (ZdInitModelP.tk1 n))).
            change (ds_prev_blk TW) with (Some (Z.to_N (ZdInitModelP.tk2 n))).
            change (ds_head_blk TW) with (Some (Z.to_N (ZdInitModelP.tk3 n))).
            change (ds_pending_buf_blk TW) with (Some (Z.to_N (ZdInitModelP.tk4 n))).
            rewrite LW, LP, LH, LB4.
            cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
            split.
            { exists (q0, A0, req_fa 1 5968). split; [exact LKS|]. cbn [blk_addr blk_size fst snd].
              unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa, DS6p.ds6p_SIZE. split; lia. }
            split.
            { exists (Z.to_N (ZdInitModelP.tk1 n)). split; [reflexivity|]. exists (qW, Aw, req_fa WSZ 2).
              rewrite TK1. split; [exact LKW|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| hl]. }
            split.
            { exists (Z.to_N (ZdInitModelP.tk2 n)). split; [reflexivity|]. exists (qP, Ap, req_fa WSZ 2).
              rewrite TK2. split; [exact LKP|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| hl]. }
            split.
            { exists (Z.to_N (ZdInitModelP.tk3 n)). split; [reflexivity|]. exists (qH, Ah, req_fa HSZ 2).
              rewrite TK3. split; [exact LKH|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| hl]. }
            split.
            { exists (Z.to_N (ZdInitModelP.tk4 n)). split; [reflexivity|]. exists (qB, Ab, req_fa LBZ 4).
              rewrite TK4. split; [exact LKB|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| hl]. }
            { intros b blk Hb Lb.
              change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks TW) with [Z.to_N n; Z.to_N (ZdInitModelP.tk1 n); Z.to_N (ZdInitModelP.tk2 n);
                                                 Z.to_N (ZdInitModelP.tk3 n); Z.to_N (ZdInitModelP.tk4 n)] in Hb.
              unfold L5 in Lb. unfold ZdRepP.blk_out.
              destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]].
              - rewrite LKS in Lb. injection Lb as <-. cbn [blk_addr blk_size fst snd]. unfold req_fa.
                unfold id in RA5. clear - RA1 RA5. lia.
              - rewrite TK1, LKW in Lb. injection Lb as <-. cbn [blk_addr blk_size fst snd]. unfold req_fa.
                unfold id in QW5. clear - QW1 QW5. lia.
              - rewrite TK2, LKP in Lb. injection Lb as <-. cbn [blk_addr blk_size fst snd]. unfold req_fa.
                unfold id in QP5. clear - QP1 QP5. lia.
              - rewrite TK3, LKH in Lb. injection Lb as <-. cbn [blk_addr blk_size fst snd]. unfold req_fa.
                unfold id in QH5. clear - QH1 QH5. lia.
              - rewrite TK4, LKB in Lb. injection Lb as <-. cbn [blk_addr blk_size fst snd]. unfold req_fa.
                unfold id in QB5. clear - QB1 QB5. lia. } }
          assert (DAP : ZdRepP.dsk_apart pd NS (DSLayout.DSP pd (Aw + HOOK_HDR) (Ap + HOOK_HDR) (Ah + HOOK_HDR) (Ab + HOOK_HDR)) TW).
          { unfold ZdRepP.dsk_apart. rewrite LW, LP, LH, LB4.
            cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf]. unfold DS6p.ds6p_SIZE.
            exact AAP. }
          assert (DPL : ZdCopyRep2P.dc_place dt NS (DSLayout.DSP pd (Aw + HOOK_HDR) (Ap + HOOK_HDR) (Ah + HOOK_HDR) (Ab + HOOK_HDR))).
          { unfold ZdCopyRep2P.dc_place. cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
            rewrite DZ10, DZ11, DZ12, DZ13. unfold DS6p.ds6p_SIZE, HOOK_HDR.
            unfold id in RA5, QW5, QP5, QH5, QB5. pose proof (@ATOP_hi rc) as AH'.
            refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))).
            - clear - QP2. Z.div_mod_to_equations. lia.
            - clear - QH2. Z.div_mod_to_equations. lia.
            - clear - ENS RA1 RA5. lia.
            - clear - ENS RA4 AH'. lia.
            - clear - QW1 QW5. lia.
            - clear - QW4 AH'. lia.
            - clear - QP1 QP5. lia.
            - clear - QP4 AH'. lia.
            - clear - QH1 QH5. lia.
            - clear - QH4 AH'. lia.
            - clear - QB1 QB5. lia.
            - clear - QB4 AH'. lia. }
                                                                                                           
          assert (RDS : 0 < ds_w_size ds /\ 0 <= ds_strstart ds - ds_insert ds < 2 ^ 32
                        /\ 0 <= ds_high_water ds <= 2 * ds_w_size ds /\ 0 <= ds_pending_out ds
                        /\ ds_pending_out ds + ds_pending ds <= 4 * ds_lit_bufsize ds /\ 0 <= ds_lit_bufsize ds
                        /\ ds_lit_bufsize ds + ds_sym_next ds <= 4 * ds_lit_bufsize ds).
          { pose proof RG as (_ & _ & _ & _ & STR & _).
            pose proof SNR as SNR'. rewrite <- Elb', <- Esn, <- Epbs in SNR'.
            rewrite <- Ews', <- Elb', <- Est3, <- Ein3, <- Ehw3, <- Epo3, <- Epn3, <- Esn.
            clear - WSR LBR INS0 STR HWR DZ9 PO0 PO1 DZ14 SNR'. lia. }
          do 17 eexists. exists NB, NL.
          split; [reflexivity|]. split; [exact FRM5|].
          split; [vm_compute; split; congruence|].
          split; [rewrite d_alloc_n_sd; reflexivity|].
          split; [rewrite d_alloc_n_sd, TK5; try unfold ZdStmtDP.ZD_TICKS; lia|].
          split; [intros b Hb; rewrite d_alloc_n_sd, TK5; unfold NB in Hb; apply ZdInitFailP.nb5_ids in Hb; [lia| exact AN0]|].
          split; [unfold NB; apply ZdInitFailP.nb5_nodup; try exact AN0|].
          split; [unfold NB, NL; apply ZdInitFailP.nb5_rel|].
          split; [eapply RHEAP_perm; [exact HP6| apply Permutation_app_swap_app]|].
          split; [exact SO5|].
          split; [exact AEF6|].
          split; [exact MI6|]. split; [exact ST8|]. split; [exact ERR6|]. split; [exact AUX6|].
          split; [exact RPT|].
          split.
          { eapply (src_keep st m m6 d LB LBL HA pv z ds (bv_unsigned sp) pd NB NL);
              [exact SRD0| exact HP| exact RPT| exact PDX| exact PVB|].
            intros b Hb. apply bmap_app_new; [unfold NB, NL; apply ZdInitFailP.nb5_rel|].
            intros Hin. unfold NB in Hin. apply ZdInitFailP.nb5_ids in Hin; [| exact AN0].
            rewrite <- DBK in Hb. pose proof (def_old (d_blocks d) LBL dt S p n IDS GS GW GP GH GB b Hb). lia. }
          split; [reflexivity|].
          split.
          { change (def_blks DD) with [Z.to_N n; Z.to_N (ZdInitModelP.tk1 n); Z.to_N (ZdInitModelP.tk2 n);
                                       Z.to_N (ZdInitModelP.tk3 n); Z.to_N (ZdInitModelP.tk4 n)].
            unfold NB. rewrite ZdInitFailP.nb5_all_keys, TK1, TK2, TK3, TK4.
            change [Z.to_N n; Z.to_N (n + 1); Z.to_N (n + 2); Z.to_N (n + 3); Z.to_N (n + 4)]
              with (rev [Z.to_N (n + 4); Z.to_N (n + 3); Z.to_N (n + 2); Z.to_N (n + 1); Z.to_N n]).
            apply Permutation_rev. }
          split.
          {                                                                                                        
            destruct RDS as (RD1 & RD2 & RD3 & RD4 & RD5 & RD6 & RD7).
            exists TW. split; [exact (DEQ_DC14 _ _ _ _ _ _ _ _ _ _ _ _ _ DQ (PH_DEQ _ _ DQ) RD1 RD2 RD3 RD4 RD5 RD6 RD7)|].
            split; [| split; [exact R4| split; [exact LG| split; [exact SY|
              exact (RDI_DC14 _ _ _ _ _ _ _ _ _ _ RDs (PH_DEQ _ _ DQ) RD1 RD2 RD3 RD4 RD5 RD6 RD7)]]]].
            exists NS, (DSLayout.DSP pd (Aw + HOOK_HDR) (Ap + HOOK_HDR) (Ah + HOOK_HDR) (Ab + HOOK_HDR)), gh.
            eapply (ZdCopyRep2P.copy_srep_at14 m6 m5 (bmap (d_blocks d) LBL) L5 HA pv pd z dt S p gh NS (Aw + HOOK_HDR)
                      (Ap + HOOK_HDR) (Ah + HOOK_HDR) (Ab + HOOK_HDR) _ _ _ _ _ b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12
                      b13 b14 z0 z1 wsrc psrc hsrc bsrc bW bP bB).
            - apply (src_keep_at m m6 _ HA pv z dt S p gh SA). rewrite DBK. exact FRS.
            - exact SC6.
            - exact NC6.
            - exact ZV6.
            - exact ZD6.
            - exact WS6.
            - exact W6.
            - change (ds_w_size dt) with WSZ. replace (2 * WSZ) with (WSZ * 2) by lia. exact (proj1 OBW5).
            - exact PS6.
            - exact P6.
            - change (ds_w_size dt) with WSZ. replace (2 * WSZ) with (WSZ * 2) by lia. exact (proj1 OBP5).
            - exact HS6.
            - exact H6.
            - exact BS6.
            - exact B6.
            - change (ds_lit_bufsize dt) with LBZ. replace (4 * LBZ) with (LBZ * 4) by lia. exact (proj1 OBB5).
            - change (ds_w_size dt) with WSZ. lia.
            - exact PNR.
            - lia.
            - change (ds_lit_bufsize dt) with LBZ. lia.
            - exact PD0.
            - exact PD8.
            - lia.
            - rewrite ENS. Z.div_mod_to_equations. lia.
            - exact DBL.
            - exact DAP.
            - exact DPL. }
          repeat split; reflexivity.
  Qed.

                  
  Theorem copy_ok0 : ZdCopyE0.deflateCopy_stmtP_e0 ZdRepP.srep_def.
  Proof using DEQ_DC14 PH_DEQ RDI_DC14 ZAD ZAGE ZFR.
    unfold ZdCopyE0.deflateCopy_stmtP_e0.
    intros d st LB LBL m HA ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab
      pv pd errv z ds pdj HP CB0 LBL0 AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRD PDC PD8 PD0 PDR
      PDI PDAB PVB PDX.
    unfold ZdStmtDP.ZD_STACK_P, ZdStmtDP.ZD_TICKS, ZdStmtDP.ZSTRM_SIZE in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof (proj1 ST) as LO0.
                                                  
    pose proof SRD as SRD0.
    destruct SRD as (dt & DQ & (S & p & gh & SA) & R4 & LG & SY & RDs).
    pose proof LG as (CHK & _).
    destruct (deq_core ds dt DQ) as (Est & Ews & Ehs & Elb & Egz & Ewr).
                         
    unfold zliftD. apply implM_getD'.
    rewrite (ZdCopyModelP.dcopy14_run G0 ds (d_alloc_n d) (d_sched32 d) (d_cfg d) CHK).
    cbn [zg_log zg_tick]. rewrite rev_involutive, ZdInitLibP.di_log_cons.
    apply implMD_bind_cps.
    match goal with |- implM _ _ _ ?QQ _ => set (Q := QQ) end.
                                                                                           
    destruct (ZdCopySrcP.src_dc _ _ _ _ _ _ _ _ _ SA)
      as (b1 & b2 & b3 & b4 & b5 & b6 & b6a & b7 & b8 & b9 & b10 & b11 & b12 & b13 & b14 & SC).
    set (cs := ZdCopySrcP.dc_src dt p S b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14) in *.
    pose proof SA as (ZSv & PSTRM & S0 & S8 & SH & GZ & SCAL & ARR & TL & RG & DSZ & DB & WA & PA & HA' & PB' & BLK & WR & AP & INV).
    pose proof ZSv as ZSv'. unfold ZRepP.zsrep, ZRepP.zsrep_hz in ZSv'.
    destruct ZSv' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
    destruct (ZdInitLibP.pv_heap st (LB ++ LBL) m pv 112 HP PVB ltac:(lia)) as (NHXv & PVA & PVI).
    pose proof WR as (_ & _ & _ & _ & _ & WPV). rewrite PSTRM in WPV.
    destruct (ZdCopySrcP.src_zs m pv S z ZSv WPV PVI) as (z0 & z1 & ZV).
    destruct (ZdCopySrcP.src_arrs _ _ _ _ _ _ _ _ _ SA) as (wsrc & psrc & hsrc & bsrc & WS & PS & HS & BS).
    destruct BLK as (GS & GW & GP & GH & GB & BOUT).
    destruct (grant_blk d LB LBL _ _ _ GS) as (bS & IbS & BS1 & BS2).
    destruct (ZdInitLibP.pv_heap st (LB ++ LBL) m S DS6p.ds6p_SIZE HP (ex_intro _ bS (conj IbS (conj BS1 BS2)))
                ltac:(unfold DS6p.ds6p_SIZE; lia)) as (NHXs & SA0 & SI).
    unfold DS6p.ds6p_SIZE in *.
                                                                              
    assert (PDB : (exists b, In b (LB ++ LBL) /\ blk_addr b <= pd /\ pd + 112 <= blk_addr b + blk_size b)
                  \/ (bv_unsigned sp <= pd /\ pd + 112 <= ab)).
    { destruct PDR as [H|[H|H]]; [right; lia| exfalso| left; exact H]. clear - H PDI. lia. }
    destruct (ZdInitLibP.pv_place st (LB ++ LBL) m pd 112 (bv_unsigned sp) ab HP ltac:(lia) ltac:(lia) ltac:(lia) PDB)
      as (NHXd & PDA & PDI' & PDAB').
    match type of PDA with ?T => change (id T) in PDA end.
                                               
    assert (PDV : pd + 112 <= pv \/ pv + 112 <= pd).
    { destruct (Z_lt_le_dec pd pv) as [L1|L1]; [left|right].
      - destruct (Z_lt_le_dec (pd + 112) (pv + 1)) as [L2|L2]; [lia| exfalso].
        destruct (PDX pv ltac:(lia)) as (X & _). apply X. unfold fp_strm. replace (Z.of_N SIZEOF_z_stream) with 112 by reflexivity. lia.
      - destruct (Z_lt_le_dec pd (pv + 112)) as [L2|L2]; [exfalso| lia].
        destruct (PDX pd ltac:(lia)) as (X & _). apply X. unfold fp_strm. replace (Z.of_N SIZEOF_z_stream) with 112 by reflexivity. lia. }
                                                   
    pose proof (ZdInitLibP.sub_C8 m S 5968 _ 0 (DSLayout.p_strm p) SC (ZdCopyRepP.dc_cells_sizeZ cs) eq_refl
                  ltac:(lia) ltac:(lia) ltac:(lia)) as C00.
    rewrite Z.add_0_r, PSTRM in C00.
    pose proof (ZdInitLibP.sub_C4 m S 5968 _ 8 (ds_status dt) SC (ZdCopyRepP.dc_cells_sizeZ cs) eq_refl
                  ltac:(lia) ltac:(lia) ltac:(lia)) as C08.
    assert (SOK : ZdRawU.dstatus_ok (ds_status dt)) by (rewrite Est; apply ZdModelU.deflateStateCheck_false; exact CHK).

                                                                                                                  
    assert (SRC0 : srcf m pv S cs z0 z1 (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt) wsrc psrc hsrc bsrc)
      by exact (conj SC (conj ZV (conj WS (conj PS (conj HS BS))))).
    assert (DBK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks dt = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) by exact (ZdTwinU.DEQs_def_blks _ _ DQ).
    assert (SZP : 0 < ds_w_size dt /\ 0 < ds_hash_size dt /\ 0 < ds_lit_bufsize dt).
    { unfold ZdRepP.dsizesP in DSZ. destruct DSZ as (DZ1 & DZ2 & DZ3 & _ & DZ5 & _ & _ & DZ8 & _).
      rewrite DZ3, DZ5, DZ8. split; [|split]; apply Z.pow_pos_nonneg; lia. }
    assert (SRCI : Forall (fun iv => (exists b, In b (LB ++ LBL) /\ blk_addr b <= fst iv /\ fst iv + snd iv <= blk_addr b + blk_size b)
                                     /\ (pd + 112 <= fst iv \/ fst iv + snd iv <= pd) /\ 0 < snd iv)
                   (srcf_ivls pv S cs (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt))).
    { unfold ZdRepP.dsizesP in DSZ.
      destruct DSZ as (DZ1 & DZ2 & DZ3 & DZ4 & DZ5 & DZ6 & DZ7 & DZ8 & DZ9 & DZ10 & DZ11 & DZ12 & DZ13 & DZ14).
      unfold srcf_ivls. cbn [cs ZdCopySrcP.dc_src ZdCopyRawP.c_win ZdCopyRawP.c_prv ZdCopyRawP.c_hd ZdCopyRawP.c_pb].
      assert (FPX : forall R k, 0 < k -> (forall x, R <= x < R + k -> fp_strm pv x \/ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) x) ->
                      pd + 112 <= R \/ R + k <= pd)
        by (intros R k K0 IN; exact (pd_apart_fp pd pv _ _ R k PDX IN K0)).
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      - split; [exists bS; split; [exact IbS| lia]|]. split; [| lia].
        apply FPX; [lia|]. intros x Hx. right. eapply grant_fp; [exact GS| rewrite <- DBK; apply ZdLawsP.in_def_self| lia].
      - split; [exact PVB|]. split; [| lia].
        apply FPX; [lia|]. intros x Hx. left. unfold fp_strm. replace (Z.of_N SIZEOF_z_stream) with 112 by reflexivity. lia.
      - destruct (sgrant_blk d LB LBL _ _ _ GW) as (bw & Ibw & BW1 & BW2).
        split; [exists bw; split; [exact Ibw| lia]|]. split; [| lia].
        apply FPX; [lia|]. intros x Hx. right. eapply sgrant_fp; [exact GW| intros b Eb; rewrite <- DBK; apply ZdLawsP.in_def_win; exact Eb| lia].
      - destruct (sgrant_blk d LB LBL _ _ _ GP) as (bp & Ibp & BP1 & BP2).
        split; [exists bp; split; [exact Ibp| lia]|]. split; [| lia].
        apply FPX; [lia|]. intros x Hx. right. eapply sgrant_fp; [exact GP| intros b Eb; rewrite <- DBK; apply ZdLawsP.in_def_prev; exact Eb| lia].
      - destruct (sgrant_blk d LB LBL _ _ _ GH) as (bh & Ibh & BH1 & BH2).
        split; [exists bh; split; [exact Ibh| lia]|]. split; [| lia].
        apply FPX; [lia|]. intros x Hx. right. eapply sgrant_fp; [exact GH| intros b Eb; rewrite <- DBK; apply ZdLawsP.in_def_head; exact Eb| lia].
      - destruct (sgrant_blk d LB LBL _ _ _ GB) as (bb & Ibb & BB1 & BB2).
        split; [exists bb; split; [exact Ibb| lia]|]. split; [| lia].
        apply FPX; [lia|]. intros x Hx. right. eapply sgrant_fp; [exact GB| intros b Eb; rewrite <- DBK; apply ZdLawsP.in_def_pend; exact Eb| lia]. }
                                                                                                     
    apply implM_prefix'.
    eapply (ZdCopyRawP.dc_seg0 _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              lo pv pd S (ds_status dt) AddrPS.f_fa_zalloc_hook AddrPS.f_fa_zfree_hook 0 z0 z1);
      [exact MI| exact ST| lia| exact PV0| exact PVH| exact PV8| exact PD0| lia| exact S0| exact SH| exact S8| lia| lia
      | exact ZV| lia| lia| lia| exact C00| exact C08| exact SOK| ].
    intros m1 j a4' a5' a6' MI1 ST1 FR1 MU1 WM1.
    zstep.
    apply evt_done.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80) by (rewrite unsigned_lit by lia; lia).
    destruct (ZdInitLibP.keep_lib st (LB ++ LBL) m m1 d errv ab _ HP AEF ERR AUX MU1 WM1) as (AEF1 & ERR1 & AUX1 & HP1).
    { constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (RP1 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m1).
    { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU1| exact WM1| | exact ATL| lia].
      constructor; [right; cbn [fst snd]; split; lia| constructor]. }
    assert (PDC1 : rw_cells psegsS m1 pd [CB 112 pdj]).
    { eapply rw_cells_transport; [exact PDC| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize].
      unfold id in PDA. lia. }
                            
    eapply (ZdInitHookPE.di_zaE ZAD ZAGE) with (d := d) (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv).
    { unfold hook_preR. rewrite USP.
      split; [exact HP1|]. split; [exact AEF1|]. split; [exact ERR1|]. split; [exact AUX1|]. split; [exact MI1|].
      split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST1|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
      split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
      split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [lia|]. exact CFG. }
    { reflexivity. }
    { lia. }
    { lia. }
    { unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
    { exact CB0. }
    -                                                                             
      intros B0 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 FRM2 HP2 AEF2 MI2 ST2 ERR2 AUX2 RP2.
      rewrite B0. cbn [replayD]. rewrite USP in RP2, ST2.
      rewrite (ret_pc_even (symaddr ((SymPS.s_deflateCopy + 0xcc)%Z))) by lia.
      assert (FR2 : rw_cells psegsS m2 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)).
      { eapply rpres_rw_cells; [exact RP2| exact FR1| left; lia|].
        unfold ZdCopyRawP.dc_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. lia. }
      assert (PDC2 : rw_cells psegsS m2 pd [CB 112 pdj]).
      { eapply rpres_rw_cells; [exact RP2| exact PDC1| |].
        - cbn [cells_size csize]. destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; right; exists b; split; [exact Hb| lia]| left; lia].
        - cbn [cells_size csize]. intros a Ha. apply NHXd. lia. }
      destruct (rw_C8_of_wviewP_s7 m2 (pd + 56) ltac:(lia) ltac:(lia) ltac:(unfold id in PDI'; lia)) as (dst & DST).
      { intros a Ha. destruct PDC2 as (_ & (_ & _ & WV)). replace a with (pd + (a - pd)) by lia. apply WV.
        cbn [cells_size csize]. lia. }
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (ZdCopyRawP.dc_seg1_null m2 FRa fca) with (sp := sp) (lo := lo) (pd := pd) (dst := dst) (j := j);
          [exact MI2| replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) in ST2 by lia; exact ST2| lia| exact FR2
          | exact PD0| lia| exact PD8| unfold id in PDA; lia| exact DST]. }
      intros ms3 (m3 & E3 & MI3 & ST3 & DC3 & MU3 & WM3). subst ms3. apply evt_done.
      destruct (ZdInitLibP.keep_lib st (LB ++ LBL) m2 m3 (dd_tick d) errv ab _ HP2 AEF2 ERR2 AUX2 MU3 WM3)
        as (AEF3 & ERR3 & AUX3 & HP3).
      { constructor; [| constructor].
        destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
          [right; exists b; cbn [fst snd]; split; [exact Hb| lia]| left; cbn [fst snd]; lia]. }
      apply implMD_ret. apply evt_done. unfold Q. cbv beta. cbn [fst snd].
      apply implM_modify_ret'. apply evt_done.
      unfold ZdCopyModelP.dc_res14. rewrite B0. cbv beta iota zeta.
      do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM2|].
      split; [vm_compute; split; congruence|].
      split; [apply sd_alloc_n_selfx|].
      split; [rewrite d_alloc_n_sd; unfold ZdInitModelP.tk1; rewrite m32_small by lia; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP3|].
      split; [reflexivity|].
      split; [exact AEF3|].
      split; [exact MI3|]. split; [exact ST3|]. split; [exact ERR3|]. split; [exact AUX3|].
      assert (RPT : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m3).
      { eapply rpres_trans; [exact RP1|].
        eapply rpres_trans; [eapply rpres_weaken; [exact RP2| lia| auto| intros a Xa; right; exact Xa]|].
        eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP2| exact MU3| exact WM3| | exact ATL| lia].
        constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE; left; lia
                     | constructor]. }
      split; [exact RPT|].
      split; [eapply (src_keep st m m3 d LB LBL HA pv z ds (bv_unsigned sp) pd [] []);
              [exact SRD0| exact HP| exact RPT| exact PDX| exact PVB| intros b _; reflexivity]|].
      split; [intros E; vm_compute in E; discriminate E|]. split; reflexivity.
    -                           
      intros B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 A0 body0
        CB2 FRM2 HP2 SO2 HDR0 BODY0 AEF2 MI2 ST2 ERR2 AUX2 RP2.
      pose (errv2 := errv).
      rewrite B0. cbv iota. unfold ZdInitLibP.di_rest. cbn [app].
      rewrite USP in RP2, ST2.
      rewrite (ret_pc_even (symaddr ((SymPS.s_deflateCopy + 0xcc)%Z))) by lia.
      unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR in *.
      remember (A0 + 32) as NS eqn:ENS.
      pose proof (RPI.RHEAP_block_range_proof _ _ _ (q0, A0, req_fa 1 5968) HP2 (or_introl eq_refl))
        as (RA1 & RA2 & RA3 & RA4 & RA5).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. unfold req_fa in RA3, RA4, RA5.
      match type of RA5 with ?T => change (id T) in RA5 end.
                                                             
      unfold ZdRepP.dsizesP in DSZ.
      destruct DSZ as (DZ1 & DZ2 & DZ3 & DZ4 & DZ5 & DZ6 & DZ7 & DZ8 & DZ9 & DZ10 & DZ11 & DZ12 & DZ13 & DZ14).
      assert (WSR : 512 <= ds_w_size dt <= 32768)
        by (rewrite DZ3; split; [change 512 with (2 ^ 9)| change 32768 with (2 ^ 15)]; apply Z.pow_le_mono_r; lia).
      assert (HSR : 256 <= ds_hash_size dt <= 65536)
        by (rewrite DZ5; split; [change 256 with (2 ^ 8)| change 65536 with (2 ^ 16)]; apply Z.pow_le_mono_r; lia).
      assert (LBR : 128 <= ds_lit_bufsize dt <= 32768)
        by (rewrite DZ8; split; [change 128 with (2 ^ 7)| change 32768 with (2 ^ 15)]; apply Z.pow_le_mono_r; lia).
      assert (W32 : forall x, 0 <= x < 2^32 -> wrap32 x = x)
        by (intros x Hx; unfold wrap32; change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia;
            apply Z.mod_small; lia).
      rewrite <- Ews, <- Ehs, <- Elb, !W32 by lia.
      set (WSZ := ds_w_size dt) in *. set (HSZ := ds_hash_size dt) in *. set (LBZ := ds_lit_bufsize dt) in *.
      set (n := d_alloc_n d) in *.
      set (BIT := aef_bit (d_sched32 d) (sched_ext (d_cfg d))) in *.
      set (d1 := ZdInitHookP.d_grant d n q0 (req_fa 1 5968)).
      match goal with |- context [replayD raw_malloc raw_free (_ :: _ :: _ :: _ :: ?T) _] => set (TLG := T) end.
                                                           
      assert (FNS : forall R k, rclient_range (LB ++ LBL) (bv_unsigned sp) R k -> 0 <= k ->
                      A0 + (32 + 1 * 5968) <= R \/ R + k <= A0)
        by (intros R k HR K0; eapply fresh_apart; [exact HP2| exact HR| exact K0| lia]).
                                                                                               
      assert (SRC1 : srcf m1 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc).
      { eapply srcf_tr; [exact SRC0| exact MU1| exact WM1| lia| lia| lia|].
        eapply Forall_impl; [| exact SRCI]. intros [R k] ((b & Hb & B1 & B2) & PA' & K0). cbn [fst snd] in *.
        pose proof (RPI.RHEAP_block_range_proof _ _ _ b HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5).
        cbn [disjoint_from]. lia. }
      assert (SRC2 : srcf m2 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc).
      { eapply srcf_rp; [exact SRC1| exact RP2| lia| lia| lia|].
        eapply Forall_impl; [| exact SRCI]. intros [R k] ((b & Hb & B1 & B2) & PA' & K0). cbn [fst snd] in *.
        pose proof (RPI.RHEAP_block_range_proof _ _ _ b HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5).
        split; [right; right; exists b; split; [exact Hb| lia]|].
                                                                                                               
        intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX.
        first [ solve [ clear - Ha HX B1 B2 Q1 Q2 Q3 Q4 Q5; lia ] | lia ]. }
      assert (FR2 : rw_cells psegsS m2 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)).
      { eapply rpres_rw_cells; [exact RP2| exact FR1| left; lia|].
        unfold ZdCopyRawP.dc_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. lia. }
      assert (PDC2 : rw_cells psegsS m2 pd [CB 112 pdj]).
      { eapply rpres_rw_cells; [exact RP2| exact PDC1| |].
        - cbn [cells_size csize]. destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; right; exists b; split; [exact Hb| lia]| left; lia].
        - cbn [cells_size csize]. intros a Ha. apply NHXd. lia. }
      assert (RP2' : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m2).
      { eapply rpres_trans; [exact RP1|].
        eapply rpres_weaken; [exact RP2| lia| auto| intros a Xa; right; exact Xa]. }
      pose proof SRC2 as (SC2 & ZV2 & _ & _ & _ & _).
      try rewrite <- ENS in BODY0.
      clear FR1 PDC1 RP2 SRC1.
                                                                                                         
      apply implM_prefix'.
                                                                                                                              
                 
      eapply (ZdCopyRawP.dc_seg1 _ m2 FRa fca) with (pv := pv) (pd := pd) (S := S) (NS := NS)
        (za := AddrPS.f_fa_zalloc_hook) (zf := AddrPS.f_fa_zfree_hook) (opq := 0) (z0 := z0) (z1 := z1) (body := body0) (c := cs).
      { exact MI2. } { exact PV0. } { exact PVH. } { exact S0. } { exact SH. }
      { lia. }
      { lia. }
      { rewrite ENS; Z.div_mod_to_equations; lia. }
      { pose proof SRCI as SIQ. unfold srcf_ivls in SIQ. apply Forall_cons_iff in SIQ. destruct SIQ as (_ & SIQ).
        apply Forall_cons_iff in SIQ. destruct SIQ as ((PVB' & _ & _) & _). cbn [fst snd] in PVB'.
        destruct (FNS pv 112 ltac:(right; right; exact PVB') ltac:(lia)) as [X|X]; [right| left]; lia. }
      { destruct (FNS S 5968 ltac:(right; right; exists bS; split; [exact IbS| lia]) ltac:(lia)) as [X|X]; [right| left]; lia. }
      { exact ZV2. }
      { lia. }
      { lia. }
      { exact SC2. }
      { cbn [cs ZdCopySrcP.dc_src ZdCopyRawP.c_ws]; lia. }
      { exact BODY0. }
      intros m3 t0b t1b t2b a4b a5b a6b a7b t3b t4b t5b t6b MI3 ZV3 SC3 NC3 MU3 WM3.
      zstep.
      apply evt_done.
                                                                                               
      destruct (ZdInitLibP.keep_lib st2 ((q0, A0, req_fa 1 5968) :: LB ++ LBL) m2 m3 (dd_tick d) errv2 ab _ HP2 AEF2 ERR2 AUX2
                  MU3 WM3) as (AEF3 & ERR3 & AUX3 & HP3).
      { constructor; [|constructor].
        right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
        split; [left; reflexivity| lia]. }
      assert (RP3 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m3).
      { eapply rpres_trans; [exact RP2'|].
        eapply (ZdInitLibP.rpres_fresh st2 [(q0, A0, req_fa 1 5968)] (LB ++ LBL) m2 m3 (bv_unsigned sp) lo);
          [exact HP2| exact MU3| exact WM3| exact ATL| lia|].
        constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                      split; [left; reflexivity| lia]| constructor]. }
      assert (SRC3 : srcf m3 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc).
      { eapply srcf_tr; [exact SRC2| exact MU3| exact WM3| lia| lia| lia|].
        eapply Forall_impl; [| exact SRCI]. intros [R k] ((b & Hb & B1 & B2) & PA' & K0). cbn [fst snd] in *.
        destruct (FNS R k ltac:(right; right; exists b; split; [exact Hb| lia]) ltac:(lia)) as [X|X];
          cbn [disjoint_from]; lia. }
      assert (PDNS : pd + 112 <= NS \/ NS + 5968 <= pd) by (destruct (FNS pd 112 PDR ltac:(lia)) as [X|X]; [right| left]; lia).
      assert (FR3 : rw_cells psegsS m3 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)).
      { eapply rw_cells_transport; [exact FR2| exact MU3| exact WM3|]. unfold ZdCopyRawP.dc_frame. simpl_sizes.
        cbn [disjoint_from]. lia. }
      assert (PDC3 : rw_cells psegsS m3 pd [CB 112 pdj]).
      { eapply rw_cells_transport; [exact PDC2| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize]. lia. }
      assert (ST3 : stk psegsS m3 lo (bv_unsigned sp - 80))
        by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn [disjoint_from]; lia]).
      clear MU3 WM3 HP2 AEF2 ERR2 AUX2 RP2' FR2 PDC2 SRC2 SC2 ZV2 ZV3 SC3 PDV PDI PVI SI ST2.
      match type of PDI' with ?T => change (id T) in PDI' end.
                                                                                
      assert (SRCH : Forall (fun iv => (exists b, In b (LB ++ LBL) /\ blk_addr b <= fst iv /\ fst iv + snd iv <= blk_addr b + blk_size b)
                                      /\ forall a, fst iv <= a < fst iv + snd iv -> ~ HookP.hook_X a)
                       (srcf_ivls pv S cs WSZ HSZ LBZ)).
      { eapply Forall_impl; [| exact SRCI]. intros [R k] ((b & Hb & B1 & B2) & _ & K0). cbn [fst snd] in *.
        split; [exists b; split; [exact Hb| lia]|].
        pose proof (RPI.RHEAP_block_range_proof _ _ _ b HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5).
        intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. lia. }
                                                                                                    
      assert (HKC : forall L (mA mB : mem) c, (forall b, In b ((q0, A0, req_fa 1 5968) :: LB ++ LBL) -> In b L) ->
                rpres L (bv_unsigned sp - 80) HookP.hook_X mA mB ->
                rw_cells psegsS mA (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
                rw_cells psegsS mA pd [CB 112 pdj] ->
                rw_cells psegsS mA NS (ZdCopyRawP.dc_cells c) -> srcf mA pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc ->
                rw_cells psegsS mB (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)
                /\ rw_cells psegsS mB pd [CB 112 pdj]
                /\ rw_cells psegsS mB NS (ZdCopyRawP.dc_cells c) /\ srcf mB pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc).
      { intros L mA mB c INC RP FRA PDA' NCA SRA.
        split.
        { eapply rpres_rw_cells; [exact RP| exact FRA| left; lia|].
          unfold ZdCopyRawP.dc_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. lia. }
        split.
        { eapply rpres_rw_cells; [exact RP| exact PDA'| |]; cbn [cells_size csize].
          - destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; right; exists b; split; [apply INC; right; exact Hb| lia]| left; lia].
          - intros a Ha. apply NHXd. lia. }
        split.
        { eapply rpres_rw_cells; [exact RP| exact NCA| |]; rewrite ZdCopyRepP.dc_cells_sizeZ.
          - right; right. exists (q0, A0, req_fa 1 5968). cbn [blk_addr blk_size fst snd]. unfold req_fa.
            split; [apply INC; left; reflexivity| lia].
          - intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. unfold id in RA5. lia. }
        eapply srcf_hk; [exact SRA| exact RP| intros b Hb; apply INC; right; exact Hb| lia| lia| lia| exact SRCH]. }
                                                                                                                  
      assert (SGC : forall mA mB : mem, munch [(NS, NS + 5968)] mA mB -> wmono psegsS mA mB ->
                stk psegsS mA lo (bv_unsigned sp - 80) ->
                rw_cells psegsS mA (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
                rw_cells psegsS mA pd [CB 112 pdj] ->
                srcf mA pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc ->
                stk psegsS mB lo (bv_unsigned sp - 80)
                /\ rw_cells psegsS mB (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)
                /\ rw_cells psegsS mB pd [CB 112 pdj]
                /\ srcf mB pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc).
      { intros mA mB MU WM STA FRA PDA' SRA.
        split; [eapply stk_transport_disjoint; [exact STA| exact MU| exact WM| cbn [disjoint_from]; lia]|].
        split.
        { eapply rw_cells_transport; [exact FRA| exact MU| exact WM|]. unfold ZdCopyRawP.dc_frame. simpl_sizes.
          cbn [disjoint_from]. lia. }
        split.
        { eapply rw_cells_transport; [exact PDA'| exact MU| exact WM|]. cbn [disjoint_from cells_size csize]. lia. }
        eapply srcf_tr; [exact SRA| exact MU| exact WM| lia| lia| lia|].
        eapply Forall_impl; [| exact SRCI]. intros [R k] ((b & Hb & B1 & B2) & _ & K0). cbn [fst snd] in *.
        destruct (FNS R k ltac:(right; right; exists b; split; [exact Hb| lia]) ltac:(lia)) as [X|X];
          cbn [disjoint_from]; lia. }

      assert (PVNS : pv + 112 <= NS \/ NS + 5968 <= pv).
      { pose proof SRCI as SIQ. unfold srcf_ivls in SIQ. apply Forall_cons_iff in SIQ. destruct SIQ as (_ & SIQ).
        apply Forall_cons_iff in SIQ. destruct SIQ as ((PVB' & _ & _) & _). cbn [fst snd] in PVB'.
        destruct (FNS pv 112 ltac:(right; right; exact PVB') ltac:(lia)) as [X|X]; [right| left]; lia. }
                                                                                        
      assert (AFTER_B : forall (ow op oh ob : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh -> BIT (ZdInitModelP.tk4 n) = ZdInitLibP.isnone ob ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI ob (req_fa LBZ 4) ++ ZdInitLibP.oblkI oh (req_fa HSZ 2) ++ ZdInitLibP.oblkI op (req_fa WSZ 2)
                    ++ ZdInitLibP.oblkI ow (req_fa WSZ 2) ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d))))) ->
         mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 errv] -> rauxv_ok m5 ab ->
         rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsS m5 pd [CB 112 pdj] ->
         rw_cells psegsS m5 NS (ZdCopyRawP.dc_cells (ZdCopyRawP.dc_hd (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow))
                                                     (ZdInitLibP.oval op)) (ZdInitLibP.oval oh))) ->
         srcf m5 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc ->
         ZdInitLibP.obody m5 ow (Z.to_nat (WSZ * 2)) -> ZdInitLibP.obody m5 op (Z.to_nat (WSZ * 2)) ->
         ZdInitLibP.obody m5 oh (Z.to_nat (HSZ * 2)) -> ZdInitLibP.obody m5 ob (Z.to_nat (LBZ * 4)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5 ->
         implM psegsS (replayD raw_malloc raw_free TLG
                        (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2))
                           (ZdInitModelP.tk2 n) op (req_fa WSZ 2)) (ZdInitModelP.tk3 n) oh (req_fa HSZ 2))
                           (ZdInitModelP.tk4 n) ob (req_fa LBZ 4))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x158))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibP.oval ob))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 pv) (Z_to_bv 64 5968) (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x158))) fc5 None m5 (seg_rom psegsS))).

      {
                      
        exact (copy_after_b d st LB LBL m HA ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv pd errv z ds pdj HP LBL0 AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS dt DQ S p gh SA R4 LG SY RDs PDC PD8 PD0 PDR PDAB PVB PDX AL AH LO0 SRD0 CHK Est Ews Ehs Elb Egz Ewr b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14 SC ZSv PSTRM S0 S8 SH GZ SCAL ARR TL RG DZ1 DZ2 DZ3 DZ4 DZ5 DZ6 DZ7 DZ8 DZ9 DZ10 DZ11 DZ12 DZ13 DZ14 DB WA PA HA' PB' GS GW GP GH GB BOUT WR AP INV PV0 PV8 PVH NHXv PVA WPV z0 z1 ZV wsrc psrc hsrc bsrc WS PS HS BS bS IbS BS1 BS2 NHXs SA0 PDB NHXd PDA PDI' PDAB' C00 C08 SOK SRC0 DBK SZP SRCI m1 j a4' a5' a6' MI1 ST1 MU1 WM1 USP AEF1 ERR1 AUX1 HP1 RP1 B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 A0 body0 FRM2 SO2 HDR0 NS ENS BODY0 MI2 RA1 RA2 RA3 RA4 RA5 WSR HSR LBR W32 FNS m3 t0b t1b t2b a4b a5b a6b a7b t3b t4b t5b t6b MI3 NC3 AEF3 ERR3 AUX3 HP3 RP3 SRC3 PDNS FR3 PDC3 ST3 SRCH HKC SGC PVNS).
                    
      }

                                                                                   
      assert (AFTER_H : forall (ow op oh : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI oh (req_fa HSZ 2) ++ ZdInitLibP.oblkI op (req_fa WSZ 2) ++ ZdInitLibP.oblkI ow (req_fa WSZ 2)
                    ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick d)))) ->
         mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 errv] -> rauxv_ok m5 ab ->
         rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsS m5 pd [CB 112 pdj] ->
         rw_cells psegsS m5 NS (ZdCopyRawP.dc_cells (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow)) (ZdInitLibP.oval op))) ->
         srcf m5 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc ->
         ZdInitLibP.obody m5 ow (Z.to_nat (WSZ * 2)) -> ZdInitLibP.obody m5 op (Z.to_nat (WSZ * 2)) ->
         ZdInitLibP.obody m5 oh (Z.to_nat (HSZ * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5 ->
         Malloc.c_brk (Malloc.s_ctx (ps_m st5)) <> Malloc.BrkUntried ->
         implM psegsS (replayD raw_malloc raw_free
                        (ZdInitHookP.zev_of (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBZ 4 :: TLG)
                        (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2))
                           (ZdInitModelP.tk2 n) op (req_fa WSZ 2)) (ZdInitModelP.tk3 n) oh (req_fa HSZ 2))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x13c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibP.oval oh))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 pv) (Z_to_bv 64 5968) (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x13c))) fc5 None m5 (seg_rom psegsS))).
      { intros ow op oh st4 m4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP BH FRM4 HP4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 PD4 NC4 SRC4 OBW4 OBP4 OBH4 RP4 CB4.
        pose (errv4 := errv).
        set (PRE := ZdInitLibP.oblkI oh (req_fa HSZ 2) ++ ZdInitLibP.oblkI op (req_fa WSZ 2) ++ ZdInitLibP.oblkI ow (req_fa WSZ 2)) in *.
        assert (HP4' : RHEAP st4 (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m4) by (unfold PRE; rewrite <- !app_assoc; exact HP4).
        assert (OVH : 0 <= ZdInitLibP.oval oh < 2^64).
        { assert (OIH : forall q A b, oh = Some (q, A, b) -> In (q, A, req_fa HSZ 2) (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL))
            by (intros q A b E; unfold PRE; rewrite E; left; reflexivity).
          destruct (ZdInitLibP.oval_cases st4 _ m4 oh (req_fa HSZ 2) HP4' OIH) as [(_ & E)|(_ & E1 & E2)];
            [rewrite E; lia| unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *; lia]. }
        apply implM_prefix'.
        eapply (ZdCopyRawP.dc_seg4 _ m4 FR4 fc4) with (pv := pv) (S := S) (NS := NS) (H := ZdInitLibP.oval oh)
          (za := AddrPS.f_fa_zalloc_hook) (zf := AddrPS.f_fa_zfree_hook) (opq := 0) (z0 := z0) (z1 := z1)
          (c := ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow)) (ZdInitLibP.oval op));
          [exact MI4| lia| lia| lia| lia| exact OVH| exact PVNS| exact (proj1 (proj2 SRC4))| lia| lia| exact NC4
          | change (ZdCopyRawP.c_lb (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow)) (ZdInitLibP.oval op))) with LBZ; lia| ].
        intros m5 ZV5 NC5 MU5 WM5 MI5.
        zstep. apply evt_done.
        destruct (ZdInitLibP.keep_lib st4 _ m4 m5 _ errv4 ab _ HP4' AEF4 ERR4 AUX4 MU5 WM5) as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
          split; [apply in_or_app; right; left; reflexivity| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibP.rpres_fresh st4 (PRE ++ [(q0, A0, req_fa 1 5968)]) (LB ++ LBL) m4 m5 (bv_unsigned sp) lo);
            [rewrite <- app_assoc; exact HP4'| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (FW5 : Forall (fun iv : Z * Z => blk_addr (q0, A0, req_fa 1 5968) <= fst iv
                                               /\ snd iv <= blk_addr (q0, A0, req_fa 1 5968) + blk_size (q0, A0, req_fa 1 5968))
                        [(NS, NS + 5968)]) by (constructor; [cbn [fst snd blk_addr blk_size]; unfold req_fa; lia| constructor]).
        assert (OBW5 : ZdInitLibP.obody m5 ow (Z.to_nat (WSZ * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBW4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst ow. split; [unfold PRE; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
          unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBP5 : ZdInitLibP.obody m5 op (Z.to_nat (WSZ * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBP4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst op. split; [unfold PRE; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
          unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBH5 : ZdInitLibP.obody m5 oh (Z.to_nat (HSZ * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBH4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst oh. split; [unfold PRE; apply in_or_app; left; left; reflexivity|].
          unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        destruct (SGC m4 m5 MU5 WM5 ST4 FRa4 PD4 SRC4) as (ST5 & FRa5 & PD5 & SRC5).
        clear MU5 WM5 HP4 HP4' AEF4 ERR4 AUX4 RP4 FRa4 PD4 NC4 OBW4 OBP4 OBH4 SRC4 ST4 ZV5.
                                      
        try change (ZdCopyRawP.c_lb (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow)) (ZdInitLibP.oval op))) with LBZ.
        eapply (ZdInitHookPE.di_zaE ZAD ZAGE) with
          (d := ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2)) (ZdInitModelP.tk2 n) op
                  (req_fa WSZ 2)) (ZdInitModelP.tk3 n) oh (req_fa HSZ 2))
          (dd := dd_tick (dd_tick (dd_tick (dd_tick d)))) (LB := PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := errv4) (items := LBZ) (size := 4).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          rewrite (m32_small (d_alloc_n d + 1 + 1 + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1 + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { reflexivity. }
        { lia. }
        { lia. }
        { unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
        { exact CB4. }
        - intros BB t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6. rewrite (ret_pc_even (symaddr ((SymPS.s_deflateCopy + 0x158)%Z))) by lia.
          destruct (HKC _ m5 m6 _ (fun b Hb => in_or_app _ _ _ (or_intror Hb)) RP6 FRa5 PD5 NC5 SRC5) as (FR6' & PD6 & NC6 & SRC6).
          eapply (AFTER_B ow op oh None st4 m6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact BB.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- !app_assoc in HP6. exact HP6.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + exact FR6'.
          + exact PD6.
          + exact NC6.
          + exact SRC6.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBW5|].
            intros q A b E. subst ow.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBP5|].
            intros q A b E. subst op.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBH5|].
            intros q A b E. subst oh. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
        - intros BB q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 A body
            CB6 FRM6 HP6 SO6 HDR BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
        pose (errv6 := errv).
          rewrite USP in RP6, ST6. rewrite (ret_pc_even (symaddr ((SymPS.s_deflateCopy + 0x158)%Z))) by lia.
          destruct (HKC _ m5 m6 _ (fun b Hb => in_or_app _ _ _ (or_intror Hb)) RP6 FRa5 PD5 NC5 SRC5) as (FR6' & PD6 & NC6 & SRC6).
          eapply (AFTER_B ow op oh (Some (q, A, body)) st6 m6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact BB.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- !app_assoc in HP6. exact HP6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + exact FR6'.
          + exact PD6.
          + exact NC6.
          + exact SRC6.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBW5|].
            intros q' A' b' E. subst ow.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBP5|].
            intros q' A' b' E. subst op.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBH5|].
            intros q' A' b' E. subst oh. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + cbn [ZdInitLibP.obody]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa]. }


                                             
      assert (AFTER_P : forall (ow op : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI op (req_fa WSZ 2) ++ ZdInitLibP.oblkI ow (req_fa WSZ 2) ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick d))) ->
         mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 errv] -> rauxv_ok m5 ab ->
         rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsS m5 pd [CB 112 pdj] ->
         rw_cells psegsS m5 NS (ZdCopyRawP.dc_cells (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow))) ->
         srcf m5 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc ->
         ZdInitLibP.obody m5 ow (Z.to_nat (WSZ * 2)) -> ZdInitLibP.obody m5 op (Z.to_nat (WSZ * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5 ->
         Malloc.c_brk (Malloc.s_ctx (ps_m st5)) <> Malloc.BrkUntried ->
         implM psegsS (replayD raw_malloc raw_free (ZdInitHookP.zev_of (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) HSZ 2 :: ZdInitHookP.zev_of (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBZ 4 :: TLG) (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2)) (ZdInitModelP.tk2 n) op (req_fa WSZ 2))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x120))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibP.oval op))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 pv) (Z_to_bv 64 5968) (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x120))) fc5 None m5 (seg_rom psegsS))).
      { intros ow op st4 m4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          Bow Bop FRM4 HP4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 PD4 NC4 SRC4 OBow4 OBop4 RP4 CB4.
        pose (errv4 := errv).
        set (PRE := ZdInitLibP.oblkI op (req_fa WSZ 2) ++ ZdInitLibP.oblkI ow (req_fa WSZ 2)) in *.
        assert (HP4' : RHEAP st4 (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m4) by (unfold PRE; rewrite <- ?app_assoc; exact HP4).
        assert (OVL : 0 <= ZdInitLibP.oval op < 2^64).
        { assert (OIL : forall q A b, op = Some (q, A, b) -> In (q, A, req_fa WSZ 2) (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL))
            by (intros q A b E; unfold PRE; rewrite E; left; reflexivity).
          destruct (ZdInitLibP.oval_cases st4 _ m4 op (req_fa WSZ 2) HP4' OIL) as [(_ & E)|(_ & E1 & E2)];
            [rewrite E; lia| unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *; lia]. }
        apply implM_prefix'.
        eapply (ZdCopyRawP.dc_seg3 _ m4 FR4 fc4) with (pv := pv) (S := S) (NS := NS) (P := ZdInitLibP.oval op)
          (za := AddrPS.f_fa_zalloc_hook) (zf := AddrPS.f_fa_zfree_hook) (opq := 0) (z0 := z0) (z1 := z1)
          (c := (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow)));
          [exact MI4| lia| lia| lia| lia| exact OVL| exact PVNS| exact (proj1 (proj2 SRC4))| lia| lia| exact NC4
          | change (ZdCopyRawP.c_hs (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow))) with HSZ; lia| ].
        intros m5 ZV5 NC5 MU5 WM5 MI5.
        zstep. apply evt_done.
        destruct (ZdInitLibP.keep_lib st4 _ m4 m5 _ errv4 ab _ HP4' AEF4 ERR4 AUX4 MU5 WM5) as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
          split; [apply in_or_app; right; left; reflexivity| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibP.rpres_fresh st4 (PRE ++ [(q0, A0, req_fa 1 5968)]) (LB ++ LBL) m4 m5 (bv_unsigned sp) lo);
            [rewrite <- app_assoc; exact HP4'| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (FW5 : Forall (fun iv : Z * Z => blk_addr (q0, A0, req_fa 1 5968) <= fst iv
                                               /\ snd iv <= blk_addr (q0, A0, req_fa 1 5968) + blk_size (q0, A0, req_fa 1 5968))
                        [(NS, NS + 5968)]) by (constructor; [cbn [fst snd blk_addr blk_size]; unfold req_fa; lia| constructor]).
        assert (OBow5 : ZdInitLibP.obody m5 ow (Z.to_nat (WSZ * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBow4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst ow. split; [unfold PRE; apply in_or_app; right; left; reflexivity|].
          unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBop5 : ZdInitLibP.obody m5 op (Z.to_nat (WSZ * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBop4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst op. split; [unfold PRE; apply in_or_app; left; left; reflexivity|].
          unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        destruct (SGC m4 m5 MU5 WM5 ST4 FRa4 PD4 SRC4) as (ST5 & FRa5 & PD5 & SRC5).
        clear MU5 WM5 HP4 HP4' AEF4 ERR4 AUX4 RP4 FRa4 PD4 NC4 OBow4 OBop4 SRC4 ST4 ZV5.
                               
        try change (ZdCopyRawP.c_hs (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow))) with HSZ.
        eapply (ZdInitHookPE.di_zaE ZAD ZAGE) with
          (d := (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2)) (ZdInitModelP.tk2 n) op (req_fa WSZ 2)))
          (dd := dd_tick (dd_tick (dd_tick d))) (LB := PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := errv4) (items := HSZ) (size := 2).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia.
          rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          rewrite (m32_small (d_alloc_n d + 1 + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { reflexivity. }
        { lia. }
        { lia. }
        { unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
        { exact CB4. }
        - intros BN t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6. rewrite (ret_pc_even (symaddr ((SymPS.s_deflateCopy + 0x13c)%Z))) by lia.
          destruct (HKC _ m5 m6 _ (fun b Hb => in_or_app _ _ _ (or_intror Hb)) RP6 FRa5 PD5 NC5 SRC5) as (FR6' & PD6 & NC6 & SRC6).
          eapply (AFTER_H ow op None st4 m6 FR6 fc6).
          + exact Bow.
          + exact Bop.
          + exact BN.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- ?app_assoc in HP6. exact HP6.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + exact FR6'.
          + exact PD6.
          + exact NC6.
          + exact SRC6.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBow5|].
            intros q A b E. subst ow.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBop5|].
            intros q A b E. subst op.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
          + exact CB4.
        - intros BN q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 A body
            CB6 FRM6 HP6 SO6 HDR BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
        pose (errv6 := errv).
          rewrite USP in RP6, ST6. rewrite (ret_pc_even (symaddr ((SymPS.s_deflateCopy + 0x13c)%Z))) by lia.
          destruct (HKC _ m5 m6 _ (fun b Hb => in_or_app _ _ _ (or_intror Hb)) RP6 FRa5 PD5 NC5 SRC5) as (FR6' & PD6 & NC6 & SRC6).
          eapply (AFTER_H ow op (Some (q, A, body)) st6 m6 FR6 fc6).
          + exact Bow.
          + exact Bop.
          + exact BN.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- ?app_assoc in HP6. exact HP6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + exact FR6'.
          + exact PD6.
          + exact NC6.
          + exact SRC6.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBow5|].
            intros q' A' b' E. subst ow.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBop5|].
            intros q' A' b' E. subst op.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + cbn [ZdInitLibP.obody]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
          + exact CB6. }

                                               
      assert (AFTER_W : forall (ow : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI ow (req_fa WSZ 2) ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick d)) ->
         mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 errv] -> rauxv_ok m5 ab ->
         rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsS m5 pd [CB 112 pdj] ->
         rw_cells psegsS m5 NS (ZdCopyRawP.dc_cells cs) ->
         srcf m5 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc ->
         ZdInitLibP.obody m5 ow (Z.to_nat (WSZ * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5 ->
         Malloc.c_brk (Malloc.s_ctx (ps_m st5)) <> Malloc.BrkUntried ->
         implM psegsS (replayD raw_malloc raw_free (ZdInitHookP.zev_of (BIT (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n) WSZ 2 :: ZdInitHookP.zev_of (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) HSZ 2 :: ZdInitHookP.zev_of (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBZ 4 :: TLG) (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x104))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibP.oval ow))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 pv) (Z_to_bv 64 5968) (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x104))) fc5 None m5 (seg_rom psegsS))).
      { intros ow st4 m4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          Bow FRM4 HP4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 PD4 NC4 SRC4 OBow4 RP4 CB4.
        pose (errv4 := errv).
        set (PRE := ZdInitLibP.oblkI ow (req_fa WSZ 2)) in *.
        assert (HP4' : RHEAP st4 (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m4) by (unfold PRE; rewrite <- ?app_assoc; exact HP4).
        assert (OVL : 0 <= ZdInitLibP.oval ow < 2^64).
        { assert (OIL : forall q A b, ow = Some (q, A, b) -> In (q, A, req_fa WSZ 2) (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL))
            by (intros q A b E; unfold PRE; rewrite E; left; reflexivity).
          destruct (ZdInitLibP.oval_cases st4 _ m4 ow (req_fa WSZ 2) HP4' OIL) as [(_ & E)|(_ & E1 & E2)];
            [rewrite E; lia| unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *; lia]. }
        apply implM_prefix'.
        eapply (ZdCopyRawP.dc_seg2 _ m4 FR4 fc4) with (pv := pv) (S := S) (NS := NS) (W := ZdInitLibP.oval ow)
          (za := AddrPS.f_fa_zalloc_hook) (zf := AddrPS.f_fa_zfree_hook) (opq := 0) (z0 := z0) (z1 := z1)
          (c := cs);
          [exact MI4| lia| lia| lia| lia| exact OVL| exact PVNS| exact (proj1 (proj2 SRC4))| lia| lia| exact NC4
          | change (ZdCopyRawP.c_ws cs) with WSZ; lia| ].
        intros m5 ZV5 NC5 MU5 WM5 MI5.
        zstep. apply evt_done.
        destruct (ZdInitLibP.keep_lib st4 _ m4 m5 _ errv4 ab _ HP4' AEF4 ERR4 AUX4 MU5 WM5) as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
          split; [apply in_or_app; right; left; reflexivity| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibP.rpres_fresh st4 (PRE ++ [(q0, A0, req_fa 1 5968)]) (LB ++ LBL) m4 m5 (bv_unsigned sp) lo);
            [rewrite <- app_assoc; exact HP4'| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (FW5 : Forall (fun iv : Z * Z => blk_addr (q0, A0, req_fa 1 5968) <= fst iv
                                               /\ snd iv <= blk_addr (q0, A0, req_fa 1 5968) + blk_size (q0, A0, req_fa 1 5968))
                        [(NS, NS + 5968)]) by (constructor; [cbn [fst snd blk_addr blk_size]; unfold req_fa; lia| constructor]).
        assert (OBow5 : ZdInitLibP.obody m5 ow (Z.to_nat (WSZ * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBow4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst ow. split; [unfold PRE; left; reflexivity|].
          unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        destruct (SGC m4 m5 MU5 WM5 ST4 FRa4 PD4 SRC4) as (ST5 & FRa5 & PD5 & SRC5).
        clear MU5 WM5 HP4 HP4' AEF4 ERR4 AUX4 RP4 FRa4 PD4 NC4 OBow4 SRC4 ST4 ZV5.
                               
        try change (ZdCopyRawP.c_ws cs) with WSZ.
        eapply (ZdInitHookPE.di_zaE ZAD ZAGE) with
          (d := (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2)))
          (dd := dd_tick (dd_tick d)) (LB := PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := errv4) (items := WSZ) (size := 2).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia.
          rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { reflexivity. }
        { lia. }
        { lia. }
        { unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
        { exact CB4. }
        - intros BN t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6. rewrite (ret_pc_even (symaddr ((SymPS.s_deflateCopy + 0x120)%Z))) by lia.
          destruct (HKC _ m5 m6 _ (fun b Hb => in_or_app _ _ _ (or_intror Hb)) RP6 FRa5 PD5 NC5 SRC5) as (FR6' & PD6 & NC6 & SRC6).
          eapply (AFTER_P ow None st4 m6 FR6 fc6).
          + exact Bow.
          + exact BN.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- ?app_assoc in HP6. exact HP6.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + exact FR6'.
          + exact PD6.
          + exact NC6.
          + exact SRC6.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBow5|].
            intros q A b E. subst ow.
            split; [unfold PRE; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
          + exact CB4.
        - intros BN q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 A body
            CB6 FRM6 HP6 SO6 HDR BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
        pose (errv6 := errv).
          rewrite USP in RP6, ST6. rewrite (ret_pc_even (symaddr ((SymPS.s_deflateCopy + 0x120)%Z))) by lia.
          destruct (HKC _ m5 m6 _ (fun b Hb => in_or_app _ _ _ (or_intror Hb)) RP6 FRa5 PD5 NC5 SRC5) as (FR6' & PD6 & NC6 & SRC6).
          eapply (AFTER_P ow (Some (q, A, body)) st6 m6 FR6 fc6).
          + exact Bow.
          + exact BN.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- ?app_assoc in HP6. exact HP6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + exact FR6'.
          + exact PD6.
          + exact NC6.
          + exact SRC6.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBow5|].
            intros q' A' b' E. subst ow.
            split; [unfold PRE; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + cbn [ZdInitLibP.obody]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
          + exact CB6. }

                               
      try change (ZdCopyRawP.c_ws cs) with WSZ.
      eapply (ZdInitHookPE.di_zaE ZAD ZAGE) with (d := d1) (dd := dd_tick d) (LB := (q0, A0, req_fa 1 5968) :: LB ++ LBL)
        (lo := lo) (ab := ab) (errv := errv2) (items := WSZ) (size := 2).
      { unfold hook_preR. rewrite USP.
        split; [exact HP3|]. split; [exact AEF3|]. split; [exact ERR3|]. split; [exact AUX3|]. split; [exact MI3|].
        split; [exact ST3|].
        split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
        split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
        split; [exact FRM2|].
        unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
        rewrite (m32_small (d_alloc_n d + 1)) by lia.
        split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
      { reflexivity. }
      { lia. }
      { lia. }
      { unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
      { exact CB2. }
      -- intros BW t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c FR4 fc4 m4 FRM4 HP4 AEF4 MI4 ST4 ERR4 AUX4 RP4.
        rewrite USP in RP4, ST4. rewrite (ret_pc_even (symaddr ((SymPS.s_deflateCopy + 0x104)%Z))) by lia.
        destruct (HKC _ m3 m4 cs (fun b Hb => Hb) RP4 FR3 PDC3 NC3 SRC3) as (FR4' & PD4 & NC4 & SRC4).
        eapply (AFTER_W None st2 m4 FR4 fc4).
        + exact BW.
        + exact FRM4.
        + exact HP4.
        + exact SO2.
        + exact AEF4.
        + exact MI4.
        + exact ST4.
        + exact ERR4.
        + exact AUX4.
        + exact FR4'.
        + exact PD4.
        + exact NC4.
        + exact SRC4.
        + exact I.
        + eapply rpres_trans; [exact RP3|].
          eapply rpres_weaken; [exact RP4| lia| intros b Hb; right; exact Hb| intros a Xa; right; exact Xa].
        + exact CB2.
      -- intros BW q st4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c FR4 fc4 m4 A body
           CB4 FRM4 HP4 SO4 HDR BODY AEF4 MI4 ST4 ERR4 AUX4 RP4.
      pose (errv4 := errv).
        rewrite USP in RP4, ST4. rewrite (ret_pc_even (symaddr ((SymPS.s_deflateCopy + 0x104)%Z))) by lia.
        destruct (HKC _ m3 m4 cs (fun b Hb => Hb) RP4 FR3 PDC3 NC3 SRC3) as (FR4' & PD4 & NC4 & SRC4).
        eapply (AFTER_W (Some (q, A, body)) st4 m4 FR4 fc4).
        + exact BW.
        + exact FRM4.
        + exact HP4.
        + rewrite SO4. exact SO2.
        + exact AEF4.
        + exact MI4.
        + exact ST4.
        + exact ERR4.
        + exact AUX4.
        + exact FR4'.
        + exact PD4.
        + exact NC4.
        + exact SRC4.
        + cbn [ZdInitLibP.obody]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
        + eapply rpres_trans; [exact RP3|].
          eapply rpres_weaken; [exact RP4| lia| intros b Hb; right; exact Hb| intros a Xa; right; exact Xa].
        + exact CB4.
  Qed.

  Theorem copy_okE : ZdStmt2DPE.deflateCopy_stmtP_e ZdRepP.srep_def.
  Proof using BKF BKM DEQ_DC14 PH_DEQ RDI_DC14 ZAD ZAGE ZFR.
    exact (ZdCopyE0.e_of_e0 ZdRepP.srep_def BKM BKF copy_ok0).
  Qed.
End Main.
