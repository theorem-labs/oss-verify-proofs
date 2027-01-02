(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ASan deflate() G6, the final instance;          ): D6A/DeflApiF6a.deflate_run6agF at the heap
   interface's AHEAP AI, the image ROM (the memory invariant, DUA/Zd/ZdSetDictBrA.ROMA's text), any stack window
   K >= 32768 (compress2's DEFL_STACK_A), and the precondition DeflOblA.SAFEGA over [CSAFEA]: each strategy's lz arm
   at its run theorem's SAFE, _tr_flush_block's FBSAFE6u for the four that flush a block. From
   DeflTopA.deflate_run6agF_of: dparts_at from the stage theorems (       , unit-d, pc-inflate), the five arms at their
   frames, AFN (DAfnA), the callee contracts and the call's memory facts:
   - GRO / GCFG: DeflPremA.dcfg_okA's two halves; GRCA: the trees tables lie in the r-- segment (the memory invariant)
     and the three descriptors in the RELRO page (relro_noneA);
   - GGEO: the heap interface's fake-region geometry, FrameShA.frame_geo_a AI, the one Section hypothesis
     (FrameShA.frame_geo_AI_of at the instance AI_of);
   - HKM: AI's frame law (FrameHeapA.aheap_frame_of_AI) over ZRF's client ranges (DStA6a_Y.lz_client_rngA);
   - the front's premise DflA6a_7.DFPRE: the model facts from SAFEGA (dliveh / dlivex and the entry flush's clause),
     next_out from lz_live and AI's block bounds, z_errmsg's shadow from AI's runtime cells (GlobRelroA). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout ZSLayout FillWinMem RomRead TreesRod DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel DeflateLz DeflateBlk Deflate DeflateGz FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgAX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflChainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflOblA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Defl6_M_free Defl6_1_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Defl6h_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require TFB6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require GlobRelroA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_P. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DExHtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DnmA6a_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DnmA6a_B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_S. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_J. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DAfnA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkBridgeA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkNullPfA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrSmallF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrAlign6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TfA_26. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_28. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrStored6aB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SendTree6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require InitBlk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CompressBlk6a_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Lmatch6aD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflCallFbF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DSlA6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DRlA6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DFsA6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DSlA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DRlA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DFsA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the image ROM: no byte stored into a read-only segment (ZdSetDictBrA.ROMA's text) *)
Definition ROM6aI (m : word -> option byte) : Prop := Mem.mem_inv s6a_segs m.

(** the trees tables [tr_lo, tr_hi) lie in the r-- segment, the three descriptors in the RELRO page *)
Lemma trees_rod_clear_ofI : forall mem, ROM6aI mem -> DeflPremA.relro_noneA mem -> TreesRodA6a.trees_rod_clearA mem.
Proof.
  intros mem MI RO. unfold TreesRodA6a.trees_rod_clearA, rom_clear. split; intros x Hx.
  - destruct (mem x) as [b|] eqn:E; [exfalso | reflexivity].
    pose proof (MI x b E) as R. unfold s6a_segs in R. rewrite DAImg.p_ro_addr in R.
    cbn [tr_lo tr_hi R6a] in Hx.
    apply andb_false_iff in R. destruct R as [R|R]; [apply Z.leb_gt in R | apply Z.ltb_ge in R]; lia.
  - unfold TreesRodA6a.SDL_A in Hx.
    rewrite <- (Z_to_bv_bv_unsigned _ x). apply RO.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI.
    lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** U's entry-flush premise in the front's form (DflA6a_G.fp_preG's argument, with avail_out below 2 ^ 31) *)
Lemma fpf_of_pre6I : forall ds X, Defl6_M_free.fp_pre6 (ds_lit_bufsize ds * 4) X -> DflA6a_6.fpf_pre ds X.
Proof.
  intros ds X H. unfold Defl6_M_free.fp_pre6 in H. unfold DflA6a_6.fpf_pre. cbv zeta in *.
  destruct H as (B & P1 & P2 & P3 & P4 & A1 & T1).
  split; [exact B|]. split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
  split; [| split; [exact A1 | exact T1]].
  unfold DeflM.fp_len. cbv zeta.
  rewrite (wrap32_id (ds_pending (tr_flush_bits X))) by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm (tr_flush_bits X))) (ds_pending (tr_flush_bits X))) as [Hl|Hl];
    cbv iota; lia.
Qed.

(** deflate()'s precondition, the facts the front reads (dliveh / dlivex share their conjunct positions) *)
Lemma safega_liveI : forall CSAFE gzh ds f, SAFEGA CSAFE gzh ds f ->
  DflA6a_2.dstat_anyA (ds_status ds) /\ 0 < cs_avail_out (ds_strm ds) < 2 ^ 31
  /\ 0 <= cs_avail_in (ds_strm ds) < 2 ^ 31 /\ 0 <= ds_pending ds < 2 ^ 31 /\ cs_next_in (ds_strm ds) = 0
  /\ - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30 /\ 0 <= arr_len (cs_input (ds_strm ds))
  /\ (ds_pending ds <> 0 ->
        Defl6_M_free.fp_pre6 (ds_lit_bufsize ds * 4) (set_last_flush ds f)
        /\ 0 <= cs_avail_out (ds_strm (flush_pending (set_last_flush ds f))) < 2 ^ 31
        /\ 0 <= ds_status (flush_pending (set_last_flush ds f)) < 2 ^ 31
        /\ cs_avail_in (ds_strm (flush_pending (set_last_flush ds f))) = cs_avail_in (ds_strm ds)).
Proof.
  intros CSAFE gzh ds f (_ & HH & HN).
  destruct (Defl6x_T0.hcase_dec ds) as [Hc|Hc].
  - destruct (HH Hc) as [HS _]. destruct HS as (HL & Hf2 & _ & Hlf & _ & Hlen).
    destruct HL as (_ & Hst & Hao & Hai & _ & _ & _ & _ & _ & _ & _ & Hp & Hni & _).
    split; [unfold Defl6x_G.hstat, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in Hst;
            unfold DflA6a_2.dstat_anyA; lia|].
    do 6 (split; [assumption|]).
    intros Hp0. destruct (Hf2 Hp0) as (F1 & F2 & F3 & _ & F5). exact (conj F1 (conj F2 (conj F3 F5))).
  - destruct (HN Hc) as (HS & Hlf & _).
    pose proof HS as HS'. unfold Defl6h_M.dsafe6h in HS'. cbv zeta in HS'.
    repeat match type of HS' with _ /\ _ => destruct HS' as [_ HS'] end.
    destruct HS as (HL & Hf2 & _).
    destruct HL as (_ & Hst & Hao & Hai & _ & _ & _ & _ & _ & _ & _ & Hp & Hni & _).
    split; [unfold Defl6h_M.dstat_liveh, Defl6_1_free.dstat_live in Hst; unfold DflA6a_2.dstat_anyA; lia|].
    do 6 (split; [assumption|]).
    intros Hp0. destruct (Hf2 Hp0) as (F1 & F2 & F3 & _ & F5). exact (conj F1 (conj F2 (conj F3 F5))).
Qed.

Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Section Inst.
Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
(* the fake region's geometry from the heap (FrameShA.frame_geo_AI_of at the instance) *)
Hypothesis FGEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_geo_a AI.
Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
Local Notation FBS := TFB6u_1.FBSAFE6u.

Lemma hframeI : FrameHeapA.aheap_frame_a AHEAPa CI.
Proof. exact (FrameHeapA.aheap_frame_of_AI AI). Qed.

(** _tr_flush_block at FBSAFE6u, with its callees *)
Lemma tfb9I : DeflCallFbF6a.tfb_run9 AHEAPa FBS.
Proof.
  exact (TfA_26.tr_flush_block_run6aF_ok AHEAPa CI hframeI (BtA_28.build_tree_run6aF_ok AHEAPa CI hframeI)
           CompressBlk6a_6.compress_block_run6aF_ok SendTree6a_7.send_tree_run6aF_ok InitBlk6a.init_block_run6aF_ok
           TrStored6aB.tr_stored_block_run6aF_ok).
Qed.

(** the block functions' SAFE, dispatched as deflate() does (level 0 stored; strategy 2 huff, 3 rle; level <= 3
    fast; slow) *)
Definition CSAFEA : deflate_state -> Z -> Prop :=
  DflA6a_F.strat_safeA DStA6a_Y.DSTORED_SAFEA (DHuA6a_Y.DHUF_SAFEA FBS) (DRlA6a_Y.DRLE_SAFEA FBS)
    (DFsA6a_Y.DFAST_SAFEA FBS) (DSlA6a_Y.DSLOW_SAFEA FBS).

(** * The five arms at their frames *)
Section Arms.
Variable K : Z.
Hypothesis HK : 32768 <= K.

Lemma arm_stI : DflA6a_F.lz_armA ROM6aI K AHEAPa AddrA.f_deflate_stored deflate_stored DStA6a_Y.DSTORED_SAFEA.
Proof.
  unfold DflA6a_F.lz_armA. exists DStA6a_1.DSTORED_FRAME6a. unfold DStA6a_1.DSTORED_FRAME6a.
  split; [lia|]. split; [reflexivity|]. split; [lia|].
  exact (DStA6a_Y.deflate_stored_run6aF_ok AHEAPa CI hframeI TrSmallF6a.tr_flush_bits_run6aF_ok
           AsanCalleeFk6a.asan_memcpy_run6aFk_ok CkBridgeA.adler32_run6aF_okD CkBridgeA.crc32_run6aF_okD ROM6aI).
Qed.

Lemma arm_huI : DflA6a_F.lz_armA ROM6aI K AHEAPa AddrA.f_deflate_huff deflate_huff (DHuA6a_Y.DHUF_SAFEA FBS).
Proof.
  unfold DflA6a_F.lz_armA. exists DHuA6a_1.DHUF_FRAME6a. unfold DHuA6a_1.DHUF_FRAME6a.
  split; [lia|]. split; [reflexivity|]. split; [lia|].
  exact (DHuA6a_Y.deflate_huff_run6aF_ok AHEAPa CI hframeI TrSmallF6a.tr_flush_bits_run6aF_ok
           AsanCalleeFk6a.asan_memcpy_run6aFk_ok AsanCalleeFk6a.asan_memset_run6aFk_ok FBS tfb9I ROM6aI).
Qed.

Lemma arm_rlI : DflA6a_F.lz_armA ROM6aI K AHEAPa AddrA.f_deflate_rle deflate_rle (DRlA6a_Y.DRLE_SAFEA FBS).
Proof.
  unfold DflA6a_F.lz_armA. exists DRlA6a_1.DRLE_FRAME6a. unfold DRlA6a_1.DRLE_FRAME6a.
  split; [lia|]. split; [reflexivity|]. split; [lia|].
  exact (DRlA6a_Y.deflate_rle_run6aF_ok AHEAPa CI hframeI TrSmallF6a.tr_flush_bits_run6aF_ok
           AsanCalleeFk6a.asan_memcpy_run6aFk_ok AsanCalleeFk6a.asan_memset_run6aFk_ok FBS tfb9I ROM6aI).
Qed.

Lemma arm_faI : DflA6a_F.lz_armA ROM6aI K AHEAPa AddrA.f_deflate_fast deflate_fast (DFsA6a_Y.DFAST_SAFEA FBS).
Proof.
  unfold DflA6a_F.lz_armA. exists DFsA6a_1.DFAST_FRAME6a. unfold DFsA6a_1.DFAST_FRAME6a.
  split; [lia|]. split; [reflexivity|]. split; [lia|].
  exact (DFsA6a_Y.deflate_fast_run6aF_ok AHEAPa CI hframeI TrSmallF6a.tr_flush_bits_run6aF_ok
           AsanCalleeFk6a.asan_memcpy_run6aFk_ok AsanCalleeFk6a.asan_memset_run6aFk_ok FBS tfb9I
           Lmatch6aD.longest_match_run6aF_proof ROM6aI).
Qed.

Lemma arm_slI : DflA6a_F.lz_armA ROM6aI K AHEAPa AddrA.f_deflate_slow deflate_slow (DSlA6a_Y.DSLOW_SAFEA FBS).
Proof.
  unfold DflA6a_F.lz_armA. exists DSlA6a_1.DSLOW_FRAME6a. unfold DSlA6a_1.DSLOW_FRAME6a.
  split; [lia|]. split; [reflexivity|]. split; [lia|].
  exact (DSlA6a_Y.deflate_slow_run6aF_ok AHEAPa CI hframeI TrSmallF6a.tr_flush_bits_run6aF_ok
           AsanCalleeFk6a.asan_memcpy_run6aFk_ok AsanCalleeFk6a.asan_memset_run6aFk_ok FBS tfb9I
           Lmatch6aD.longest_match_run6aF_proof ROM6aI).
Qed.
End Arms.

(** next_out is a heap address when there is room: lz_live puts the output range in a live block *)
Lemma out_pos_ofI : forall L RNG st LB mem S p zp ds,
  AHEAPa L RNG st LB mem -> DeflBlkApiF6a.lz_live LB S p zp ds -> 0 < cs_avail_out (ds_strm ds) -> 0 < zp_out zp.
Proof.
  intros L RNG st LB mem S p zp ds HH [HL _] Ha.
  unfold DeflBlkApiF6a.lz_wregions in HL.
  do 6 apply Forall_inv_tail in HL. apply Forall_inv in HL. cbn [fst snd] in HL.
  destruct HL as [HL|(b & Hb & B1 & B2)]; [lia|].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LB mem b HH Hb)
    as (B3 & _ & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B3. lia.
Qed.

(** the front's premise *)
Lemma dfpre_ofI : forall CSAFE gzh RNG L st LB mem S p zp ds flush ra sp K,
  SAFEGA CSAFE gzh ds flush -> DKHA ROM6aI mem S p zp ds flush ra sp K 0 -> 32768 <= K ->
  DPTRSA S p zp -> (0 < zp_in zp \/ cs_avail_in (ds_strm ds) = 0) ->
  zp_msg zp (MSG_ERR Z_STREAM_ERROR) = ZMSG_SE_A -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = ZMSG_BE_A ->
  DeflPremA.dcfg_okA mem -> AHEAPa L RNG st LB mem -> RunConst.ATOP + 4096 + K <= sp ->
  DeflBlkApiF6a.lz_live LB S p zp ds ->
  DflA6a_7.DFPRE mem S p zp ds flush sp RNG K AHEAPa L st LB.
Proof.
  intros CSAFE gzh RNG L st LB mem S p zp ds flush ra sp K HS HA HK DP HIN MSE MBE (HRO & _) HHP HAT HLV.
  pose proof (safega_liveI CSAFE gzh ds flush HS) as (Hst & Hao & Hai & Hp & Hni & Hlf & Hlen & Hfp).
  pose proof (out_pos_ofI L RNG st LB mem S p zp ds HHP HLV ltac:(lia)) as Hout.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA))
    as (_ & _ & _ & _ & _ & _ & _ & _ & HINR).
  destruct DP as [HS0 Hstrm Hin0 Hza Hzf].
  unfold DflA6a_7.DFPRE.
  split; [exact Hst|]. split; [exact HS0|]. split; [exact Hstrm|]. split; [exact Hza|]. split; [exact Hzf|].
  split.
  { unfold DflA6a_3.FBPRE. rewrite Hni.
    split; [lia|]. split; [exact Hout|]. split; [lia|]. split; [clear - HIN; lia|].
    unfold DflA6a_2.dstat_anyA in Hst. lia. }
  split; [unfold DflA6a_3.FB3P; lia|]. split; [lia|].
  split.
  { intros Hp0 _. destruct (Hfp Hp0) as (F1 & F2 & F3 & F5).
    split; [exact (fpf_of_pre6I ds _ F1)|]. split; [exact F2|]. split; [exact F3|]. rewrite F5. exact Hai. }
  split; [exact HRO|].
  split; [exact (GlobRelroA.zerrmsg_shz_artA mem
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_rtcells AI L RNG st LB mem HHP))|].
  split; [exact MSE|]. split; [exact MBE|].
  split; [unfold TrApi6a.FB_FRAME6a; lia|]. split; [unfold Callee6a.AM_STK; lia|].
  split; [exact HHP|]. split; [exact HAT | exact HLV].
Qed.

(** the heap kept by every write inside the call's regions ZRF *)
Lemma hkm_ofI : forall L RNG st LB mem S p zp ds sp K,
  AHEAPa L RNG st LB mem -> RunConst.ATOP + 4096 + K <= sp -> sp <= 2 ^ 47 ->
  0 <= Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds) ->
  DeflBlkApiF6a.lz_live LB S p zp ds ->
  forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
  AHEAPa L RNG st LB m'.
Proof.
  intros L RNG st LB mem S p zp ds sp K HHP HAT HSP HOL HLV m' Hag Hgr.
  apply (hframeI L RNG st LB mem m' (DStA6a_Y.lz_ivlsA (ZRF K S sp p zp ds)) HHP).
  - exact (DStA6a_Y.munch_of_agreeA _ _ _ Hag).
  - exact (ShadowKitA.wmono_grow s6a_segs mem m' Hgr).
  - apply (DStA6a_Y.forall_ivlsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range CI LB
                                    (RunConst.ATOP + 4096))).
    exact (DStA6a_Y.lz_client_rngA CI LB K S sp p zp ds
             (Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds)) HAT HSP ltac:(lia) HLV).
Qed.

(** deflate()'s stack window's writable shadow restricts to each callee window below the frame *)
Lemma gsw_ofI : forall mem sp K, ShadowWrA.stk_shw s6a_segs mem sp K -> 336 <= K -> K <= sp -> sp <= 2 ^ 47 ->
  forall Kc, 0 < Kc <= K - 336 -> ShadowWrA.stk_shw s6a_segs mem (sp - 336) Kc.
Proof.
  intros mem sp K H HK1 HK2 HSP Kc HKc. unfold ShadowWrA.stk_shw in *.
  apply (ShadowKitA.shw_sub s6a_segs mem (sp - K) K (sp - 336 - Kc) Kc); [lia | lia | lia | lia | lia | exact H].
Qed.

(** * deflate() on the dsl ASan image at AHEAP AI *)
Theorem deflate_run6agF_AI : forall K, 32768 <= K ->
  deflate_run6agF AHEAPa ROM6aI K (SAFEGA CSAFEA).
Proof.
  intros K HK.
  apply (deflate_run6agF_of AHEAPa ROM6aI K CSAFEA); [unfold DEFL_FR6a; lia|].
  intros RNG L st LB mem S p zp ds flush ra sp regs gzh E N C SMALLOC FREL HA0 HF DP HIN MSE MBE HTT HCFG HSW HHP
    HAFR P4 HAT HTOP HLAF HLV GF GR GS GW HREC HSAFE P10 P11 P2 P1.
  assert (HA : DKHA ROM6aI mem S p zp ds flush ra sp K DEFL_FR6a)
    by (apply dkha_widenT; [exact HA0 | unfold DEFL_FR6a; lia | reflexivity]).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA0) as (HHI & HSP).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA0) as HK0.
  pose proof HCFG as (GRO & GCFG).
  pose proof (dsh_rom _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0)) as HROM.
  pose proof (trees_rod_clear_ofI mem HROM GRO) as GRCA.
  pose proof (FGEO L RNG st LB mem HHP) as GGEO.
  pose proof (safega_liveI CSAFEA gzh ds flush HSAFE) as (_ & Hao & _).
  assert (HKM : forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
                           AHEAPa L RNG st LB m')
    by (apply (hkm_ofI L RNG st LB mem S p zp ds sp K HHP HAT HSP); [lia | exact HLV]).
  assert (HROMI : forall m, ROM6aI m -> Mem.mem_inv s6a_segs m) by (intros m Hm; exact Hm).
  assert (HKW : DEFL_FR6a + 96 + 4096 <= K) by (unfold DEFL_FR6a; lia).
  assert (GSW : forall Kc, 0 < Kc <= K - 336 -> ShadowWrA.stk_shw s6a_segs mem (sp - 336) Kc)
    by (apply (gsw_ofI mem sp K HSW); [lia | unfold HIGHMEM_LO in HHI; lia | exact HSP]).
  assert (GW2 : zp_in zp + arr_len (cs_input (ds_strm ds)) <= ABase.al_fake L
                \/ ABase.al_fake L + AFake_iface.FAKESZ <= zp_in zp).
  { pose proof GF as (_ & _ & _ & GZ & _). unfold zr_regions_ns in GZ.
    do 7 apply Forall_inv_tail in GZ. apply Forall_inv in GZ. exact GZ. }
  pose proof TrSmallF6a.tr_flush_bits_run6aF_ok as TFBITS.
  pose proof AsanCalleeFk6a.asan_memcpy_run6aFk_ok as AMEMCPY.
  pose proof CkNullPfA.crc32_null_run6aF_ok as CRCNF.
  (* zlib 1.4: the four gzip header stages call crc32_z directly (DGzA_8, DGzA_U, DnmA6a_5, DnmA6a_B take
     CkZF6a.crc32_z_run6aF since mmap-port's D28 and s6's D4) *)
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CkZF6a.crc32_z_run6aF_ok as CRCZF.
  unfold dparts_at.
  exists (DflA6a_7.DFPRE mem S p zp ds flush sp RNG K AHEAPa L st LB).
  split; [exact (dfpre_ofI CSAFEA gzh RNG L st LB mem S p zp ds flush ra sp K HSAFE HA0 HK DP HIN MSE MBE HCFG HHP
                   HAT HLV)|].
  split; [exact (DflA6a_7.dfront_okA ROM6aI mem S p zp ds flush ra sp RNG K HA HF TFBITS AMEMCPY AHEAPa L st LB CI
                   hframeI)|].
  split; [exact (DflA6a_7.depi_okA ROM6aI mem S p zp ds flush ra sp RNG K HA HF)|].
  (* D_INIT *)
  split; [exact (DflA6a_M.st_init0A ROM6aI mem S p zp ds flush ra sp RNG K HA HF AHEAPa L st LB CI hframeI HAT HLV)|].
  split; [exact (DflA6a_P.st_init1A ROM6aI mem S p zp ds flush ra sp RNG K HA HF AHEAPa L st LB TFBITS AMEMCPY
                   CkNullPfA.adler32_null_run6aF_ok CI hframeI HAT HLV HKW)|].
  (* D_GZ *)
  split; [exact (DGzA_1.gz0_stg ROM6aI mem S p zp ds flush ra sp RNG K AHEAPa L st LB HA HF HKM HKW)|].
  split; [exact (DGzA_3.gzn_stg ROM6aI mem S p zp ds flush ra sp RNG K AHEAPa L st LB HA HF HKM CRCNF TFBITS AMEMCPY
                   HROMI HKW gzh)|].
  split.
  { intros regs1 regs0 m1 m X HDI HAFD HREG (E57 & G0 & HP).
    assert (G0' : ds_gzhead ds <> 0) by (pose proof HP as (HG & _); rewrite <- HG; exact G0).
    destruct (HREC G0') as (HGX & HGA & HGS).
    exact (DGzA_8.gzr_stg ROM6aI mem S p zp ds flush ra sp RNG K AHEAPa L st LB HA HF HKM CRCNF HROMI HKW
             (ds_gzhead ds) E N C gzh HGX HGA HGS CRCZF eq_refl regs1 regs0 m1 m X HDI HAFD HREG (conj E57 (conj G0 HP))). }
  (* D_EX, D_EXB *)
  split; [exact (DExHtA.ex0_stg ROM6aI mem S p zp ds flush ra sp RNG K AHEAPa L st LB HA HF)|].
  split; [exact (DExHtA.ext_stg ROM6aI mem S p zp ds flush ra sp RNG K AHEAPa L st LB HA)|].
  split.
  { intros regs1 regs0 m1 m X HDI HAFD HREG (E69 & HP & G0).
    destruct (HREC G0) as (HGX & HGA & HGS).
    exact (DGzA_U.ex_stgA ROM6aI mem S p zp ds flush ra sp RNG K AHEAPa L st LB HA HF HKM TFBITS AMEMCPY HROMI HKW
             (ds_gzhead ds) E N C gzh HGX HGA HGS eq_refl CRCZF CI hframeI HAT HLV regs1 regs0 m1 m X HDI HAFD HREG
             (conj E69 HP)). }
  (* D_HT, NAME, COMMENT, HCRC *)
  split; [exact (DExHtA.ht_stg ROM6aI mem S p zp ds flush ra sp RNG K AHEAPa L st LB HA HF)|].
  split.
  { intros regs1 regs0 m1 m X HDI HAFD HREG (E73 & HP & G0).
    destruct (HREC G0) as (HGX & HGA & HGS).
    exact (DnmA6a_5.st_nameA ROM6aI mem S p zp ds flush ra sp RNG K HA HF TFBITS AMEMCPY AHEAPa L st LB CI hframeI
             HAT HLV HKW HROMI CRCZF (ds_gzhead ds) E N C gzh HGX HGA HGS eq_refl regs1 regs0 m1 m X HDI HAFD HREG
             (conj E73 HP)). }
  split.
  { intros regs1 regs0 m1 m X HDI HAFD HREG (E91 & HP & G0).
    destruct (HREC G0) as (HGX & HGA & HGS).
    exact (DnmA6a_B.st_comA ROM6aI mem S p zp ds flush ra sp RNG K HA HF TFBITS AMEMCPY AHEAPa L st LB CI hframeI
             HAT HLV HKW HROMI CRCZF (ds_gzhead ds) E N C gzh HGX HGA HGS eq_refl regs1 regs0 m1 m X HDI HAFD HREG
             (conj E91 HP)). }
  split.
  { intros regs1 regs0 m1 m X HDI HAFD HREG (E103 & HP & G0).
    destruct (HREC G0) as (HGX & HGA & HGS).
    exact (DflA6a_S.st_hcrcA ROM6aI mem S p zp ds flush ra sp RNG K HA HF AHEAPa L st LB TFBITS AMEMCPY CI hframeI
             HAT HLV HKW (ds_gzhead ds) E N C gzh HGX HGA HGS eq_refl CRCNF regs1 regs0 m1 m X HDI HAFD HREG
             (conj E103 HP)). }
  (* D_BLK, D_BLKF *)
  split; [exact (DflA6a_G.st_blkH ROM6aI mem S p zp ds flush ra sp RNG K HA HF AHEAPa SMALLOC FREL L st LB
                   DStA6a_Y.DSTORED_SAFEA (DHuA6a_Y.DHUF_SAFEA FBS) (DRlA6a_Y.DRLE_SAFEA FBS) (DFsA6a_Y.DFAST_SAFEA FBS)
                   (DSlA6a_Y.DSLOW_SAFEA FBS) (arm_stI K HK) (arm_huI K HK) (arm_rlI K HK) (arm_faI K HK)
                   (arm_slI K HK) TFBITS AMEMCPY TrAlign6a.tr_align_run6aF_ok AsanCalleeFk6a.asan_memset_run6aFk_ok
                   CI hframeI HAT HLV HKW GF HTT GRO GSW GCFG GR GS HAFR GW2 GW GRCA GGEO HTOP HLAF
                   CSAFEA (fun X f H => H))|].
  split; [exact (DflA6a_G.st_blkfH ROM6aI mem S p zp ds flush ra sp RNG K HA HF AHEAPa SMALLOC FREL L st LB
                   DStA6a_Y.DSTORED_SAFEA (DHuA6a_Y.DHUF_SAFEA FBS) (DRlA6a_Y.DRLE_SAFEA FBS) (DFsA6a_Y.DFAST_SAFEA FBS)
                   (DSlA6a_Y.DSLOW_SAFEA FBS) (arm_stI K HK) (arm_huI K HK) (arm_rlI K HK) (arm_faI K HK)
                   (arm_slI K HK) TFBITS AMEMCPY TrAlign6a.tr_align_run6aF_ok AsanCalleeFk6a.asan_memset_run6aFk_ok
                   CI hframeI HAT HLV HKW GF HTT GRO GSW GCFG GR GS HAFR GW2 GW GRCA GGEO HTOP HLAF
                   CSAFEA (fun X f H => H))|].
  (* the trailer at every anchor *)
  split; [intros m0 HA1;
          exact (DflA6a_J.st_trlA ROM6aI m0 S p zp ds flush ra sp RNG K HA1 HF AHEAPa L st LB TFBITS AMEMCPY CI hframeI
                   HAT HLV HKW)|].
  (* AFN *)
  exact (DAfnA.afn_okA ROM6aI mem S p zp ds flush ra sp K L LB HA0 GF ltac:(unfold DEFL_FR6a; lia)).
Qed.

(** at compress2's window (ZcDeflStmtA.DEFL_STACK_A = 32768) *)
Corollary deflate_run6agF_AI32k : deflate_run6agF AHEAPa ROM6aI 32768 (SAFEGA CSAFEA).
Proof. exact (deflate_run6agF_AI 32768 ltac:(lia)). Qed.

End Inst.
End FXG.
