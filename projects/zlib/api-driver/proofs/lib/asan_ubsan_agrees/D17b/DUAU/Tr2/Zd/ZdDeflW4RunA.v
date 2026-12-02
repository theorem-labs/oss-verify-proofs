(*            (shared C5               , rules                ):                                ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*          (               ),           ,             helper (                                  ; owner          ;
                          row Zd/ZdDeflW4 + star, the 7 W4 texts): the WRITER of this AU text. Both route, bundle
                            
   (          b06fdb61): port_r4 +             of the       11-15 Both source 68c14a254a57075d087dbb79514f1d89 (guard 0), retarget_r5
   +              SPEED edition carried from the placed ASan r2 twin                                                                 (3-way merge over the
           template                                 , my copies of          's p1carry tools): nothing to carry (relabel only).
   Closed arity: 2 Section lemmas carry `Proof using <list>`, each list = the lemma's used Section variables in the Both port + its numeral fixes alone (Set Suggest Proof Using,            ), so the closed arity is the Both port's; a kernel compare against that reference (w4/chk/W4K.v: kc_ types + kb_ eq_refl bodies of every name) passes, and its negative control rejects the unpinned carry. Numeral decisions (decscan r17 0 after the carry): none.
   Statements: the Both port's (paths / names / AddrAU forms only). *)
(* BOTH-image text Both/DUA/Zd/ZdDeflW4RunA.v (b5 (                ), seat of             ,           ), handed in in
                           NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*              (W4a, ASan deflate() at the stream, the run,           ): deflate(strm, flush) on the ASan image from
   deflate_run6agF r4 (Section hypothesis DRG; its two callee contracts SMALLOC / FREL too), given the run's premises
   (ZdDeflW4PreA.RUNPRE) at a run state X0 with gzhead 0 and no header status: back at ra with a0 = deflate_core's
   code, the frame registers kept, and the run's memory facts (ZR6a of the result, AF6a, agree_out over ZRFo and the
   fake region, the fake-frame keep, rod6a, the ROM, growth, lzk, the heap). deflate_core_g is deflate_core there
   (DU/Zd/ZdDeflGzU.deflate_core_g_null). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require GzHeader DeflateGz Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout ZSLayout SymEx2Expr SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4PreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflGzU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require RegsFull.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation K := ZcDeflStmtA.DEFL_STACK_A.
Local Notation wz z := (Z_to_bv 64 z).

(** the registers deflate() keeps: all but LZ_CLOB (DU/Zd/ZdDeflRepU.keep_lz_mkR, word for word) *)
Lemma keep_lz_mkRA : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                           y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word,
  (forall r : reg, SymEx2Tac.reg_in r DeflBlkApi6_free.LZ_CLOB = false ->
     OP.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) r
     = OP.getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) r) ->
  y2 = x2 /\ y3 = x3 /\ y4 = x4 /\ y8 = x8 /\ y9 = x9
  /\ y18 = x18 /\ y19 = x19 /\ y20 = x20 /\ y21 = x21 /\ y22 = x22 /\ y23 = x23 /\ y24 = x24 /\ y25 = x25 /\ y26 = x26 /\ y27 = x27.
Proof.
  intros. repeat split;
  [ exact (H (Z_to_bv 5 2) eq_refl) | exact (H (Z_to_bv 5 3) eq_refl) | exact (H (Z_to_bv 5 4) eq_refl)
  | exact (H (Z_to_bv 5 8) eq_refl) | exact (H (Z_to_bv 5 9) eq_refl)
  | exact (H (Z_to_bv 5 18) eq_refl) | exact (H (Z_to_bv 5 19) eq_refl) | exact (H (Z_to_bv 5 20) eq_refl)
  | exact (H (Z_to_bv 5 21) eq_refl) | exact (H (Z_to_bv 5 22) eq_refl) | exact (H (Z_to_bv 5 23) eq_refl)
  | exact (H (Z_to_bv 5 24) eq_refl) | exact (H (Z_to_bv 5 25) eq_refl) | exact (H (Z_to_bv 5 26) eq_refl)
  | exact (H (Z_to_bv 5 27) eq_refl) ].
Qed.

Lemma ret_pc_wA : forall ra : word, bv_unsigned ra mod 2 = 0 -> ret_pc ra = ra.
Proof.
  intros ra H. pose proof (bv_unsigned_in_range _ ra) as RR. unfold bv_modulus in RR. change (Z.of_N 64) with 64 in RR.
  rewrite <- (Z_to_bv_bv_unsigned ra). apply ret_pc_even; [exact RR| exact H].
Qed.

Section Run.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
Variable SAFEG : GzHeader.gz_header -> deflate_state -> Z -> Prop.
Hypothesis DRG : forall fx : OP.FPState, DeflApiF6a.deflate_run6agF (fx := fx) AHEAPa ZdLiftKit2A.ROMA K SAFEG.
Hypothesis SMALLOC : forall fx : OP.FPState, BtFrameFk6a.stack_malloc_run6aPFk (fx := fx) AHEAPa 1.
Hypothesis FREL : FrameA.fake_release_a AHEAPa.

(** the run's post at the run state [X0] *)
Definition run_postA (L : ABase.alayout) (RNG : footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LBk : list ABase.ablock) (m : mem)
    (S : Z) (p : DSLayout.ds_ptrs) (zp : ZSLayout.zs_ptrs) (X0 : deflate_state) (flush : Z) (FR : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (snd (Deflate.deflate_core X0 flush))) a1 a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR (ret_pc ra) fc None m' (seg_rom psegs)
    /\ DeflBlkApi6a.ZR6a m' S p zp (fst (Deflate.deflate_core X0 flush))
    /\ DeflKitA6a.AF6a S p zp X0 (bv_unsigned sp) K 0 m'
    /\ MemRel.agree_out (DeflBlkApi6_free.ZRFo K S (bv_unsigned sp) p zp X0
                           (Z.of_nat (length (cs_out_rev (ds_strm (fst (Deflate.deflate_core X0 flush))))))
                         ++ FrameA.fake_out L) m m'
    /\ DeflBlkApi6a.rod6a m' /\ ZdLiftKit2A.ROMA m'
    /\ (forall x, m x <> None -> m' x <> None)
    /\ DeflBlkApi6_free.lzk X0 (fst (Deflate.deflate_core X0 flush))
    /\ AHEAPa L RNG st LBk m'
    /\ FrameA.fk_keep_out (DeflBlkApi6_free.ZRFo K S (bv_unsigned sp) p zp X0
                             (Z.of_nat (length (cs_out_rev (ds_strm (fst (Deflate.deflate_core X0 flush)))))))
                          LBk m m'.

Lemma deflate_evtA : forall L RNG st LBk (m : mem) S p zp X0 flush gzh (FR : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  ZdDeflW4PreA.RUNPRE RNG L LBk m S p zp X0 flush ra (bv_unsigned sp) ->
  ds_gzhead X0 = 0 ->
  ds_status X0 <> EXTRA_STATE -> ds_status X0 <> NAME_STATE -> ds_status X0 <> COMMENT_STATE ->
  ds_status X0 <> HCRC_STATE ->
  0 < ZSLayout.zp_in zp \/ cs_avail_in (ds_strm X0) = 0 ->
  ZSLayout.zp_msg zp (MSG_ERR Z_STREAM_ERROR) = DeflApiF6a.ZMSG_SE_A ->
  ZSLayout.zp_msg zp (MSG_ERR Z_BUF_ERROR) = DeflApiF6a.ZMSG_BE_A ->
  TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> ShadowWrA.stk_shw psegs m (bv_unsigned sp) K ->
  AHEAPa L RNG st LBk m -> AFake_iface.afake_rng L RNG -> tp = wz RATP_A ->
  ATOP + 4096 + K <= bv_unsigned sp -> bv_unsigned sp <= ABase.al_top L ->
  SAFEG gzh X0 flush -> bv_unsigned ra mod 2 = 0 ->
  evtF psegs RNG (run_postA L RNG st LBk m S p zp X0 flush FR fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (DSLayout.p_strm p)) (wz flush) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (wz AddrAU.f_deflate) fc None m (seg_rom psegs)).
Proof using DRG FREL SMALLOC.
  intros L RNG st LBk m S p zp X0 flush gzh FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         PRE G0 N1 N2 N3 N4 INZ MSE MBE TT DC SW HP AFR ETP SPL SPT SG RA2.
  destruct PRE as (DK & DF & DP & LAF & LL & FKA & RWH & RWS & SHR).
  pose proof (ZdDeflGzU.deflate_core_g_null gzh X0 flush G0 N1 N2 N3 N4) as CG.
  set (regs := mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (DSLayout.p_strm p)) (wz flush) a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  destruct (DRG (OP.mkFP FR fc) RNG L st LBk m S p zp X0 flush ra (bv_unsigned sp) regs gzh 0 0 0
              (SMALLOC _) FREL DK DF DP INZ MSE MBE TT DC SW HP AFR ETP SPL SPT LAF LL FKA RWH RWS SHR
              (fun H => False_ind _ (H G0)) SG eq_refl eq_refl
              ltac:(unfold SymEx2Expr.zw; rewrite Z_to_bv_bv_unsigned; reflexivity) eq_refl)
    as (R & m' & RUN & ZR' & AF' & R10 & R2 & KEEP & AG & ROD & ROM' & GR & LZK & HP' & R1 & FKK).
  rewrite CG in ZR', R10, AG, LZK, FKK.
  eapply (A_ckitF.evtF_of_mstepsF_mkR psegs RNG _ regs FR _ _ fc m m' (seg_rom psegs) R); [apply RF.rfull_mkR | exact RUN |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29
         y30 y31 ER.
  subst R. unfold regs in KEEP. apply keep_lz_mkRA in KEEP.
  destruct KEEP as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
  change (y1 = ra) in R1. change (y10 = SymEx2Expr.zw (snd (Deflate.deflate_core X0 flush))) in R10. subst y1 y10.
  apply evtF_done.
  exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m'.
  split; [rewrite (ret_pc_wA ra RA2); reflexivity|].
  split; [exact ZR'|]. split; [exact AF'|]. split; [exact AG|]. split; [exact ROD|]. split; [exact ROM'|].
  split; [exact GR|]. split; [exact LZK|]. split; [exact HP'| exact FKK].
Qed.

(** * the header form: any gzhead, the run's model deflate_core_g gzh, the record's premise passed through *)
Definition run_postGA (gzh : GzHeader.gz_header) (L : ABase.alayout) (RNG : footprint)
    (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LBk : list ABase.ablock) (m : mem)
    (S : Z) (p : DSLayout.ds_ptrs) (zp : ZSLayout.zs_ptrs) (X0 : deflate_state) (flush : Z) (FR : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (snd (DeflateGz.deflate_core_g gzh X0 flush))) a1 a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR (ret_pc ra) fc None m' (seg_rom psegs)
    /\ DeflBlkApi6a.ZR6a m' S p zp (fst (DeflateGz.deflate_core_g gzh X0 flush))
    /\ DeflKitA6a.AF6a S p zp X0 (bv_unsigned sp) K 0 m'
    /\ MemRel.agree_out (DeflBlkApi6_free.ZRFo K S (bv_unsigned sp) p zp X0
                           (Z.of_nat (length (cs_out_rev (ds_strm (fst (DeflateGz.deflate_core_g gzh X0 flush))))))
                         ++ FrameA.fake_out L) m m'
    /\ DeflBlkApi6a.rod6a m' /\ ZdLiftKit2A.ROMA m'
    /\ (forall x, m x <> None -> m' x <> None)
    /\ DeflBlkApi6_free.lzk X0 (fst (DeflateGz.deflate_core_g gzh X0 flush))
    /\ AHEAPa L RNG st LBk m'
    /\ FrameA.fk_keep_out (DeflBlkApi6_free.ZRFo K S (bv_unsigned sp) p zp X0
                             (Z.of_nat (length (cs_out_rev (ds_strm (fst (DeflateGz.deflate_core_g gzh X0 flush)))))))
                          LBk m m'.

Lemma deflate_evtGA : forall L RNG st LBk (m : mem) S p zp X0 flush gzh E N C (FR : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  ZdDeflW4PreA.RUNPRE RNG L LBk m S p zp X0 flush ra (bv_unsigned sp) ->
  0 < ZSLayout.zp_in zp \/ cs_avail_in (ds_strm X0) = 0 ->
  ZSLayout.zp_msg zp (MSG_ERR Z_STREAM_ERROR) = DeflApiF6a.ZMSG_SE_A ->
  ZSLayout.zp_msg zp (MSG_ERR Z_BUF_ERROR) = DeflApiF6a.ZMSG_BE_A ->
  TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> ShadowWrA.stk_shw psegs m (bv_unsigned sp) K ->
  AHEAPa L RNG st LBk m -> AFake_iface.afake_rng L RNG -> tp = wz RATP_A ->
  ATOP + 4096 + K <= bv_unsigned sp -> bv_unsigned sp <= ABase.al_top L ->
  (ds_gzhead X0 <> 0 -> DeflApiF6a.gzx_cellsA m (ds_gzhead X0) E N C gzh
                        /\ DeflApiF6a.gzx_apartA S p zp X0 (bv_unsigned sp) K L (ds_gzhead X0) E N C gzh
                        /\ DeflPremA.gzx_shA m RNG (ds_gzhead X0) E N C gzh) ->
  SAFEG gzh X0 flush -> bv_unsigned ra mod 2 = 0 ->
  evtF psegs RNG (run_postGA gzh L RNG st LBk m S p zp X0 flush FR fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (DSLayout.p_strm p)) (wz flush) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (wz AddrAU.f_deflate) fc None m (seg_rom psegs)).
Proof using DRG FREL SMALLOC.
  intros L RNG st LBk m S p zp X0 flush gzh E N C FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         PRE INZ MSE MBE TT DC SW HP AFR ETP SPL SPT GZX SG RA2.
  destruct PRE as (DK & DF & DP & LAF & LL & FKA & RWH & RWS & SHR).
  set (regs := mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (DSLayout.p_strm p)) (wz flush) a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  destruct (DRG (OP.mkFP FR fc) RNG L st LBk m S p zp X0 flush ra (bv_unsigned sp) regs gzh E N C
              (SMALLOC _) FREL DK DF DP INZ MSE MBE TT DC SW HP AFR ETP SPL SPT LAF LL FKA RWH RWS SHR
              GZX SG eq_refl eq_refl
              ltac:(unfold SymEx2Expr.zw; rewrite Z_to_bv_bv_unsigned; reflexivity) eq_refl)
    as (R & m' & RUN & ZR' & AF' & R10 & R2 & KEEP & AG & ROD & ROM' & GR & LZK & HP' & R1 & FKK).
  eapply (A_ckitF.evtF_of_mstepsF_mkR psegs RNG _ regs FR _ _ fc m m' (seg_rom psegs) R); [apply RF.rfull_mkR | exact RUN |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29
         y30 y31 ER.
  subst R. unfold regs in KEEP. apply keep_lz_mkRA in KEEP.
  destruct KEEP as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
  change (y1 = ra) in R1. change (y10 = SymEx2Expr.zw (snd (DeflateGz.deflate_core_g gzh X0 flush))) in R10.
  subst y1 y10.
  apply evtF_done.
  exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m'.
  split; [rewrite (ret_pc_wA ra RA2); reflexivity|].
  split; [exact ZR'|]. split; [exact AF'|]. split; [exact AG|]. split; [exact ROD|]. split; [exact ROM'|].
  split; [exact GR|]. split; [exact LZK|]. split; [exact HP'| exact FKK].
Qed.

End Run.
