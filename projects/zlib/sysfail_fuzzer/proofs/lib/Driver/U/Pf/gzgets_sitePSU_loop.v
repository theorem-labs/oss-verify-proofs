(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step Frame ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun
  GzRunFacts GzRunS SysState GzBoundS GzGetsM GzReadRunL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzLocaleP GzReadPW2 ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzReadSUW GzCallConcU GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadSkipWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require gzgets_sitePSU_kit gzgets_sitePSU_facts gzgets_sitePSU_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require gzgets_siteP_modelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_memchr F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require gzgets_siteP_runWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.



Local Ltac gzk_is_ar T :=
  lazymatch T with
  | @eq Z _ _ => idtac
  | @eq nat _ _ => idtac
  | @eq N _ _ => idtac
  | @eq bool _ _ => idtac
  | ?A <-> ?B => gzk_is_ar A; gzk_is_ar B
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  | le _ _ => idtac
  | lt _ _ => idtac
  | ge _ _ => idtac
  | gt _ _ => idtac
  | N.le _ _ => idtac
  | N.lt _ _ => idtac
  | False => idtac
  | not ?A => gzk_is_ar A
  | ?A /\ ?B => gzk_is_ar A; gzk_is_ar B
  | ?A \/ ?B => gzk_is_ar A; gzk_is_ar B
  end.
Local Ltac gzk_arith :=
  repeat match goal with
  | H : ?T |- _ => lazymatch type of T with Prop => tryif gzk_is_ar T then fail else clear H end
  end.
Local Ltac gzk_ar_goal G :=
  lazymatch G with
  | ?A -> ?B => gzk_is_ar A; gzk_ar_goal B
  | _ => gzk_is_ar G
  end.
Local Ltac klia := lazymatch goal with |- ?G => gzk_ar_goal G end; gzk_arith; lia.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

 
Lemma zliftS_congr : forall {A} (m1 m2 : GH -> SMG A) (d : DS) st Q ms,
  m1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = m2 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m2 d) st Q ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q ms.
Proof.
  intros A m1 m2 d st Q ms E H.
  rewrite (@ZliftSKitP.zliftS_gs0 PState bptr raw_malloc raw_free A ZHooksD.G0 m1 d).
  rewrite (@ZliftSKitP.zliftS_gs0 PState bptr raw_malloc raw_free A ZHooksD.G0 m2 d) in H.
  rewrite E. exact H.
Qed.

 
Section LoopModel.
  Variable f : nat.
  Definition gl (fuel : nat) (left : Z) (acc : list Z) (g : gzst) : GH -> SMG (list Z * gzst) :=
    fun hk => GzGetsM.gzgets_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                fuel f left acc g.
   
  Definition gtail (len : Z) (r : list Z * gzst) : GH -> SMG (option (list Z) * gzst) :=
    fun _ => let '(bytes, g) := r in
      if (length bytes =? 0)%nat && (1 <? len) then ZIface.sret (None, g) else ZIface.sret (Some (bytes ++ [0]), g).
  Definition LM (len : Z) (fuel : nat) (left : Z) (acc : list Z) (g : gzst) : GH -> SMG (option (list Z) * gzst) :=
    fun hk => ZIface.sbind (gl fuel left acc g hk) (fun r => gtail len r hk).
                                                                                         
  Definition kround (len : Z) (fu : nat) (left : Z) (acc : list Z) (g : gzst) (a : Z * gzst) : GH -> SMG (option (list Z) * gzst) :=
    fun hk => ZIface.sbind
      (let '(r, g1) := a in
       if (gz_have g =? 0) && (r =? -1) && (gz_have g1 =? 0) then ZIface.sret (acc, g1)
       else if gz_have g1 =? 0 then ZIface.sret (acc, gz_set_past 1 g1)
       else
         let n0 := Z.min (gz_have g1) left in
         let chunk := firstn (Z.to_nat n0) (GzGetsM.gz_x_avail g1) in
         let '(n, found) := match GzGetsM.eol_index chunk 0 with Some i => (i + 1, true) | None => (n0, false) end in
         let g2 := GzGetsM.gz_x_consume n g1 in
         let acc2 := acc ++ firstn (Z.to_nat n) chunk in
         if (left - n =? 0) || found then ZIface.sret (acc2, g2) else gl fu (left - n) acc2 g2 hk)
      (fun r => gtail len r hk).

                                                       
  Lemma LM_fetch : forall len fu left acc g gh a gh',
    gz_have g = 0 ->
    gzgets_sitePSU_kit.fetch_m f g (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh') ->
    LM len (S fu) left acc g (ZHooksS.hooksS ZHooksD.G0) gh
    = ZIface.sbind (gzgets_sitePSU_kit.fetch_m f g (ZHooksS.hooksS ZHooksD.G0))
        (fun a => kround len fu left acc g a (ZHooksS.hooksS ZHooksD.G0)) gh.
  Proof.
    intros len fu left acc g gh a gh' H0 E. unfold LM, gl, kround. cbn [GzGetsM.gzgets_loop].
    rewrite H0. cbn [Z.eqb]. unfold ZIface.sbind. unfold gzgets_sitePSU_kit.fetch_m in E |- *. rewrite E.
    cbn [Prog.mbind]. destruct a as [r g1]. reflexivity.
  Qed.

                                              
  Lemma LM_have : forall len fu left acc g gh,
    gz_have g <> 0 ->
    LM len (S fu) left acc g (ZHooksS.hooksS ZHooksD.G0) gh = kround len fu left acc g (0, g) (ZHooksS.hooksS ZHooksD.G0) gh.
  Proof.
    intros len fu left acc g gh H0. unfold LM, gl, kround. cbn [GzGetsM.gzgets_loop].
    destruct (gz_have g =? 0) eqn:E; [apply Z.eqb_eq in E; contradiction|].
    unfold ZIface.sbind, ZIface.sret. cbn [Prog.mbind andb fst snd]. rewrite ?E. reflexivity.
  Qed.
End LoopModel.

#[local] Abbreviation drC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation irC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation wz := (Z_to_bv 64).

Section Loop.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZFETCH_DEPTH_SU : Z.
  Hypothesis GZF : @GzReadSUW.gz_fetch_stmtSUW2 rc GzCallConcU.gzc_RHEAPU
    GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU
    drC irC GZFETCH_DEPTH_SU.
  Hypothesis GZFD : 0 <= GZFETCH_DEPTH_SU.
   
  Variables (F : actxSU) (c : vmc) (LA : list block) (p len : Z) (f : nat).
  Variables (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word).
   
  Variable TMAX : Z.
   
  Variable POST : (option (list Z) * gzst) * DS -> PState -> machine_state -> Prop.
  Variable AG : DS -> PState -> mem -> list block -> gzst -> Prop.
   
  Variable M0 : mem.


   
  Hypothesis CREP : gzgets_sitePSU_facts.consume_rep_stmt.
  Hypothesis OUTB : gzgets_sitePSU_facts.out_bytes_stmt.
  Hypothesis EOLF : gzgets_sitePSU_facts.eol_find_stmt.
  Hypothesis IOMINV : gzgets_sitePSU_facts.io_minv_stmt hp.
  Hypothesis IOREP : gzgets_sitePSU_facts.io_rep_stmt hp.
  Hypothesis STMINV : gzgets_sitePSU_facts.state_minv_stmt hp.
  Hypothesis LOCK : gzgets_sitePSU_facts.locale_keep_stmt hp.
  Hypothesis AOK : suactx_ok F.
  Hypothesis LEN : 2 <= len <= 32769.
  Hypothesis PR : 0 < p /\ p + 248 <= ATOP.
   
  Hypothesis PTRU : GzHandleSU.gz_ptrU p.
  Hypothesis ERRA : (bv_unsigned (Z_to_bv 64 RATP) + (-164)) mod 4 = 0.

  #[local] Abbreviation SPD := (ac_sp F - SU_DS_FRAME).
  #[local] Abbreviation SP := (ac_sp F - SU_DS_FRAME + -96).
  Definition frame12 : list cell :=
    [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

   
  Definition LI0 (acc : list Z) (g : gzst) (d : DS) (st : PState) (m : mem) (LBL : list block) (fc : bv 32) : Prop :=
    MemInvSUcNL hp F d st m c LA LBL (wz (DslZlibS.zt_errno (d_t d)))
    /\ LibBlkMap.lbl_rel (d_blocks d) LBL /\ List.NoDup (map fst (d_blocks d)) /\ ids_ok (d_blocks d) (d_alloc_n d)
    /\ rw_cells psegsUS m SP frame12
    /\ GzLocaleP.LOCALE_OK psegsUS m (wz RATP)
    /\ GzStateP.gzrep psegsUS drC irC m (gzgets_sitePSU_kit.Lmap d LBL) p g
    /\ GzStateP.gz_in_heap (gzgets_sitePSU_kit.Lmap d LBL) g ((ac_lb F ++ LA) ++ LBL)
    /\ gz_mode g = GZ_READ /\ GzReadSkipWS.INVW g /\ (gz_how g = COPY -> gz_avail_in g = 0)
    /\ GzBoundS.gz_lowU g
    /\ gz_pos g + gz_skip g + (len - 1 - Z.of_nat (length acc)) + 2^17 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
    /\ GzReadPW2.rd_f2s g d
    /\ (exists junk, rw_cells psegsUS m SU_SC_IO [CB (length acc) (to_bytes acc); CB (32769 - length acc) junk])
    /\ (acc = [] -> forall a, SU_SC_IO <= a < SU_SC_IO + 32769 -> m (wa a) = M0 (wa a))
    /\ Forall (fun b => 0 <= b < 256) acc
    /\ frm0 fc
    /\ OIdef.WQ g
    /\ (gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0)
    /\ AG d st m LBL g.
  Definition LI (acc : list Z) (g : gzst) (d : DS) (st : PState) (m : mem) (LBL : list block) (fc : bv 32) : Prop :=
    LI0 acc g d st m LBL fc /\ d_alloc_n d + GzReadRunL.gz_psiL g + 1 <= TMAX.


   
  Hypothesis AG_io : forall d st m m' LBL g lo hi,
    AG d st m LBL g -> SU_SC_IO <= lo -> lo <= hi -> hi <= SU_SC_IO + 32769 ->
    Frame.munch [(lo, hi)] m m' -> Frame.wmono psegsUS m m' -> AG d st m' LBL g.
  Hypothesis AG_state : forall d st m m' LBL g g',
    AG d st m LBL g -> Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsUS m m' ->
    GzStateP.gzrep psegsUS drC irC m' (gzgets_sitePSU_kit.Lmap d LBL) p g' ->
    gz_blks g' = gz_blks g -> gz_self g' = gz_self g -> AG d st m' LBL g'.

   
  Hypothesis AG_fetch : forall acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept,
    LI0 acc g d st m LBL fc ->
    gzgets_sitePSU_kit.fetch_post hp F d st m c LA LBL SP p g n rcv g' d' st' m' LBL' fc' ->
    GzReadRun.rrelW g (rcv, g') kept ->
    AG d' st' m' LBL' g'.

   
  Hypothesis EX_SOME : forall acc g d st m LBL fc (FR : bvmap 5 word) (y1 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y23 y24 y25 y26
                                                     y28 y29 y30 y31 x5 x6 x7 : word),
    LI0 acc g d st m LBL fc -> Z.of_nat (length acc) <= len - 1 ->
    ((0 < length acc)%nat \/ len < 2) ->
    evt psegsUS (POST ((Some (acc ++ [0]), g), d) st)
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz SU_SC_IO) y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 (wz (SU_SC_IO + Z.of_nat (length acc))) y22 y23 y24 y25 y26 x27 y28 y29 y30 y31)
          FR (wz gzgets_sitePSU_walk.U_GG_1C8) fc None m (seg_rom psegsUS)).
  Hypothesis EX_NULL : forall g d st m LBL fc (FR : bvmap 5 word) (y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 x5 x6 x7 : word),
    LI0 [] g d st m LBL fc ->
    POST ((None, g), d) st
      (MS (mkR x1 (wz SPD) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) FR (ret_pc x1) fc None m (seg_rom psegsUS)).



                                                                                                                          
  Hypothesis LICC : forall acc g d st m m1 m2 m3 LBL fc n (pa ma ia oa nx st0 jk hw ef rs fn ni no ao nx' : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    LI0 acc g d st m LBL fc ->
    rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    GzStateP.gzrest psegsUS drC irC m (gzgets_sitePSU_kit.Lmap d LBL) p g pa ma ia oa ->
    0 < n <= gz_have g -> Z.of_nat (length acc) + n <= len - 1 ->
    Frame.munch [] m m1 -> Frame.wmono psegsUS m m1 -> mem_inv psegsUS m1 ->
    Frame.munch [(SU_SC_IO + Z.of_nat (length acc), SU_SC_IO + Z.of_nat (length acc) + n)] m1 m2 ->
    Frame.wmono psegsUS m1 m2 -> mem_inv psegsUS m2 ->
    rw_cells psegsUS m2 (SU_SC_IO + Z.of_nat (length acc))
      [CB (Z.to_nat n) (to_bytes (firstn (Z.to_nat n) (GzGetsM.gz_x_avail g)))] ->
    Frame.munch [(p, p + 248)] m2 m3 -> Frame.wmono psegsUS m2 m3 -> mem_inv psegsUS m3 ->
    rw_cells psegsUS m3 p
      (GzStateP.gz_cells (GzGetsM.gz_x_consume n g) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    LI0 (acc ++ firstn (Z.to_nat n) (GzGetsM.gz_x_avail g)) (GzGetsM.gz_x_consume n g) d st m3 LBL fc.
                                                                                                                    
  Hypothesis LIRD : forall acc g d st m m1 m2 LBL fc n (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    LI0 acc g d st m LBL fc ->
    rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    GzStateP.gzrest psegsUS drC irC m (gzgets_sitePSU_kit.Lmap d LBL) p g pa ma ia oa ->
    0 < gz_have g -> 0 < n <= gz_have g -> Z.of_nat (length acc) + n <= len - 1 ->
     
    bytes_at psegsUS m (oa + gz_next g) (to_bytes (GzGetsM.gz_x_avail g))
    /\ Forall (fun b => 0 <= b < 256) (GzGetsM.gz_x_avail g)
    /\ Z.of_nat (length (GzGetsM.gz_x_avail g)) = gz_have g
    /\ 0 < oa + gz_next g /\ oa + gz_next g + gz_have g < 2^64
     
    /\ (Frame.munch [] m m1 -> Frame.wmono psegsUS m m1 ->
        bytes_at psegsUS m1 (oa + gz_next g) (to_bytes (firstn (Z.to_nat n) (GzGetsM.gz_x_avail g)))
        /\ (exists junk, rw_cells psegsUS m1 (SU_SC_IO + Z.of_nat (length acc)) [CB (Z.to_nat n) junk])
        /\ (oa + gz_next g + n <= SU_SC_IO + Z.of_nat (length acc) \/ SU_SC_IO + Z.of_nat (length acc) + n <= oa + gz_next g)
         
        /\ (Frame.munch [(SU_SC_IO + Z.of_nat (length acc), SU_SC_IO + Z.of_nat (length acc) + n)] m1 m2 ->
            Frame.wmono psegsUS m1 m2 ->
            rw_cells psegsUS m2 p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))).

   
  Definition LOOPS (fuel : nat) : Prop :=
    forall left acc g d st m LBL fc (FR : bvmap 5 word)
      (y1 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y26 y28 y29 y30 y31 x5 x6 x7 : word),
    LI acc g d st m LBL fc -> 0 < left -> left + Z.of_nat (length acc) = len - 1 -> (Z.to_nat left <= fuel)%nat ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (LM f len fuel left acc g) d) st POST
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz SU_SC_IO) (wz len) y10 y11 y12 y13 y14 y15 y16 y17
               (wz p) (wz (SU_SC_IO + Z.of_nat (length acc))) y20 y21 y22 (wz left) (wz (-1)) (wz (gz_have g))
               y26 x27 y28 y29 y30 y31) FR (wz gzgets_sitePSU_walk.U_GG_D0) fc None m (seg_rom psegsUS)).



   
  Lemma gzs_stop : forall acc g d st m LBL fc (FR : bvmap 5 word)
      (y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y23 y24 y25 y26 y28 y29 y30 y31 : word),
    LI0 acc g d st m LBL fc -> (0 < length acc)%nat -> Z.of_nat (length acc) <= len - 1 ->
    evt psegsUS (fun ms' => implM psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind (ZIface.sret (acc, g)) (fun r => gtail len r hk)) d) st POST ms')
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz SU_SC_IO) (wz len) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 (wz (SU_SC_IO + Z.of_nat (length acc))) y22 y23 y24 y25 y26 x27 y28 y29 y30 y31)
          FR (wz gzgets_sitePSU_walk.U_GG_19C) fc None m (seg_rom psegsUS)).
  Proof using AOK LEN EX_SOME.
    intros acc g d st m LBL fc FR y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y23 y24 y25 y26 y28
      y29 y30 y31 HI L0 LL.
    pose proof HI as (MI & _ & _ & _ & FRC & _).
    pose proof MI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPR : 2^40 <= SPD < 2^47) by (gzk_arith; unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *; lia).
    eapply (gzgets_sitePSU_walk.gzw9_19c _ SPD (SU_SC_IO + Z.of_nat (length acc)) SU_SC_IO len m FR fc
              x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26); try exact SPR; try exact MEMI; try exact FRC;
      try (gzk_arith; unfold SU_SC_IO; lia).
    - intros _ a0'. apply evt_done.
      apply (zliftS_congr _ (fun _ => ZIface.sret (Some (acc ++ [0]), g))).
      { unfold ZIface.sbind, ZIface.sret, gtail. cbn [Prog.mbind fst snd].
        replace (length acc =? 0)%nat with false by (symmetry; apply Nat.eqb_neq; lia). cbn [andb]. reflexivity. }
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (Some (acc ++ [0]), g) d st _ _)).
      unfold retD. apply Monad.implM_ret.
      apply (EX_SOME acc g d st m LBL fc FR); [exact HI | exact LL | left; lia].
    all: try (intros _ E; exfalso; unfold SU_SC_IO in E; lia).
  Qed.

                                                                                                 
  Lemma gzs_copy : forall fu, LOOPS fu ->
    forall left acc g d st m m1 LBL fc (FR : bvmap 5 word) (n r A : Z) (found : bool)
      (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    LI acc g d st m LBL fc -> 0 < left -> left + Z.of_nat (length acc) = len - 1 -> (Z.to_nat left <= S fu)%nat ->
    rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    GzStateP.gzrest psegsUS drC irC m (gzgets_sitePSU_kit.Lmap d LBL) p g pa ma ia oa ->
    A = oa + gz_next g ->
    0 < gz_have g < 2^31 -> 0 < n <= Z.min (gz_have g) left ->
    (found = true <-> r <> 0) -> 0 <= r < 2^64 ->
    Frame.munch [] m m1 -> Frame.wmono psegsUS m m1 -> mem_inv psegsUS m1 ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
      (fun hk => ZIface.sbind
         (if (left - n =? 0) || found
          then ZIface.sret (acc ++ firstn (Z.to_nat n) (firstn (Z.to_nat (Z.min (gz_have g) left)) (GzGetsM.gz_x_avail g)),
                            GzGetsM.gz_x_consume n g)
          else gl f fu (left - n)
                 (acc ++ firstn (Z.to_nat n) (firstn (Z.to_nat (Z.min (gz_have g) left)) (GzGetsM.gz_x_avail g)))
                 (GzGetsM.gz_x_consume n g) hk)
         (fun r => gtail len r hk)) d) st POST
      (MS (mkR (wz gzgets_sitePSU_walk.U_GG_13C) (wz SP) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (wz SU_SC_IO) (wz len)
               (wz (SU_SC_IO + Z.of_nat (length acc))) (wz A) (wz n) a3 a4 a5 a6 a7
               (wz p) (wz (SU_SC_IO + Z.of_nat (length acc))) (wz r) (wz n) (wz A) (wz left) (wz (-1))
               (wz (Z.min (gz_have g) left)) (wz n) x27 t3 t4 t5 t6)
          FR (wz gzgets_sitePSU_walk.U_GG_MEMCPY) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros fu IH left acc g d st m m1 LBL fc FR n r A found t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 [HI TK] LP LA0 FU Hc Lp1 Lp2 Lp3 Lp4 REST EA HR NR FD RR
      MU1 WM1 MI1.
    rewrite firstn_firstn, Nat.min_l by klia.
    set (cur := SU_SC_IO + Z.of_nat (length acc)).
    set (piece := firstn (Z.to_nat n) (GzGetsM.gz_x_avail g)).
    destruct (LIRD acc g d st m m1 m1 LBL fc n pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                HI Hc REST ltac:(klia) ltac:(klia) ltac:(klia))
      as (OB & OBR & OBL & OA0 & OA1 & AFT).
    destruct (AFT MU1 WM1) as (OB1 & (junk & DST1) & DISJ & AFT2).
    pose proof HI as (MI & LBR & NDB & IDS & FRC & LOC & REP & INH & MR & INV & CP0 & LOW & SUM & F2S & IO & IO0 & ACCB & FC & WQ0 & SZ0 & AGH).
    assert (CUR0 : 0 < cur /\ cur + n < 2^64).
    { unfold cur, SU_SC_IO. pose proof (Nat2Z.is_nonneg (length acc)). lia. }
     
    pose proof REP as (pa_ & ma_ & ia_ & oa_ & nx_ & st0_ & jk_ & hw_ & ef_ & rs_ & fn_ & ni_ & no_ & ao_ & pad1_ & pad2_
                       & zr1_ & zr2_ & _ & _ & _ & _ & _ & _ & RG & _).
    pose proof RG as (_ & PS64 & _). unfold gz_s64 in PS64.
    assert (PS1 : gz_pos g + n < 2^63)
      by (unfold GzBoundS.gz_lowU, GzBoundS.GZ_BND, GzBoundS.GZ_STEP in *; lia).
    assert (LPC : length piece = Z.to_nat n).
    { unfold piece. rewrite firstn_length. klia. }
    assert (LPZ : Z.of_nat (length piece) = n) by klia.
     
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply evt_cut.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_memcpy.memcpy_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m1 (to_bytes piece) junk).
      - rewrite unsigned_lit by klia. subst A. exact OB1.
      - rewrite unsigned_lit by klia. unfold to_bytes. rewrite length_map. exact LPC.
      - rewrite !unsigned_lit by klia. exact DST1.
      - rewrite !unsigned_lit by klia. subst A. lia.
      - exact MI1. }
    intros ms2 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2
                & DST2 & SRC2).
    rewrite !unsigned_lit in MU2, DST2 by klia.
    replace (ret_pc (wz gzgets_sitePSU_walk.U_GG_13C)) with (wz gzgets_sitePSU_walk.U_GG_13C)
      by (apply bv_eq; vm_compute; reflexivity).
    destruct (LIRD acc g d st m m1 m2 LBL fc n pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                HI Hc REST ltac:(klia) ltac:(klia) ltac:(klia)) as (_ & _ & _ & _ & _ & AFTb).
    destruct (AFTb MU1 WM1) as (_ & _ & _ & AFT2b).
    pose proof (AFT2b ltac:(unfold cur in MU2; exact MU2) WM2) as Hc2.
    assert (RR' : 0 <= r < 2^64) by exact RR.
    eapply (gzgets_sitePSU_walk.gzw8_13c _ p n r left cur m2 FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
              pad1 pad2 zr1 zr2).
    all: try assumption.
    1-3: try klia.
    1-3: try klia.
    1-3: try klia.
    all: try klia.
    all: pose proof (@ATOP_hi rc); pose proof (@ATOP_lo rc); try klia.
    -  
      intros Hr m3 nx' a0' a1'' a2'' a3'' MU3 WM3 MI3 Hc3.
      assert (Ef : found = true) by (apply FD; exact Hr). rewrite Ef, orb_true_r.
      pose proof (LICC acc g d st m m1 m2 m3 LBL fc n pa ma ia oa nx st0 jk hw ef rs fn ni no ao nx' pad1 pad2 zr1 zr2
                    HI Hc REST ltac:(klia) ltac:(klia) MU1 WM1 MI1 ltac:(unfold cur in MU2; exact MU2) WM2 MI2
                    ltac:(unfold cur in DST2; exact DST2) MU3 WM3 MI3 Hc3) as HI3.
      replace (cur + n) with (SU_SC_IO + Z.of_nat (length (acc ++ piece)))
        by (unfold cur; rewrite length_app, Nat2Z.inj_add; klia).
      apply (gzs_stop (acc ++ piece) (GzGetsM.gz_x_consume n g) d st m3 LBL fc); [exact HI3 | rewrite length_app; klia | rewrite length_app, Nat2Z.inj_add; klia].
    -                                           
      intros Hr Hl m3 nx' a0' a1'' a2'' a3'' MU3 WM3 MI3 Hc3.
      assert (Ef : found = false) by (destruct found; [exfalso; apply (proj1 FD eq_refl); exact Hr | reflexivity]).
      rewrite Ef, orb_false_r, (proj2 (Z.eqb_neq (left - n) 0) Hl).
      pose proof (LICC acc g d st m m1 m2 m3 LBL fc n pa ma ia oa nx st0 jk hw ef rs fn ni no ao nx' pad1 pad2 zr1 zr2
                    HI Hc REST ltac:(klia) ltac:(klia) MU1 WM1 MI1 ltac:(unfold cur in MU2; exact MU2) WM2 MI2
                    ltac:(unfold cur in DST2; exact DST2) MU3 WM3 MI3 Hc3) as HI3.
      replace (cur + n) with (SU_SC_IO + Z.of_nat (length (acc ++ piece)))
        by (unfold cur; rewrite length_app, Nat2Z.inj_add; klia).
      apply evt_done.
      refine (IH (left - n) (acc ++ piece) (GzGetsM.gz_x_consume n g) d st m3 LBL fc FR
                 (wz gzgets_sitePSU_walk.U_GG_13C) a0' a1'' a2'' a3'' a4' a5' a6' a7' (wz r) _ (wz A) (wz n) t3' t4' t5' t6'
                 t0' t1' t2' _ _ _ _).
      + split; [exact HI3|]. rewrite gzgets_siteP_runWS.gzs43_psiL_consume. exact TK.
      + klia.
      + rewrite length_app, Nat2Z.inj_add. klia.
      + klia.
    -  
      intros Hr Hl m3 nx' a0' a1'' a2'' a3'' MU3 WM3 MI3 Hc3.
      rewrite Hl. cbn [Z.eqb orb].
      pose proof (LICC acc g d st m m1 m2 m3 LBL fc n pa ma ia oa nx st0 jk hw ef rs fn ni no ao nx' pad1 pad2 zr1 zr2
                    HI Hc REST ltac:(klia) ltac:(klia) MU1 WM1 MI1 ltac:(unfold cur in MU2; exact MU2) WM2 MI2
                    ltac:(unfold cur in DST2; exact DST2) MU3 WM3 MI3 Hc3) as HI3.
      replace (cur + n) with (SU_SC_IO + Z.of_nat (length (acc ++ piece)))
        by (unfold cur; rewrite length_app, Nat2Z.inj_add; klia).
      apply (gzs_stop (acc ++ piece) (GzGetsM.gz_x_consume n g) d st m3 LBL fc); [exact HI3 | rewrite length_app; klia | rewrite length_app, Nat2Z.inj_add; klia].
  Qed.

                                                                                                         
  Lemma gzs_round : forall fu, LOOPS fu ->
    forall left acc g0 rv g d st m LBL fc (FR : bvmap 5 word)
      (y1 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y26 y28 y29 y30 y31 x5 x6 x7 : word),
    LI acc g d st m LBL fc -> 0 < left -> left + Z.of_nat (length acc) = len - 1 -> (Z.to_nat left <= S fu)%nat ->
    gz_have g <> 0 -> y19 = wz (SU_SC_IO + Z.of_nat (length acc)) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (kround f len fu left acc g0 (rv, g)) d) st POST
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz SU_SC_IO) (wz len) y10 y11 y12 y13 y14 y15 y16 y17
               (wz p) y19 y20 y21 y22 (wz left) (wz (-1)) (wz (gz_have g))
               y26 x27 y28 y29 y30 y31) FR (wz gzgets_sitePSU_walk.U_GG_F0) fc None m (seg_rom psegsUS)).
  Proof.
    intros fu IH left acc g0 rv g d st m LBL fc FR y1 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y26 y28 y29
      y30 y31 x5 x6 x7 [HI TK] LP LA0 FU HV ->.
    pose proof HI as (MI & LBR & NDB & IDS & FRC & LOC & REP & INH & MR & INV & CP0 & LOW & SUM & F2S & IO & IO0 & ACCB & FC & WQ0 & SZ0 & AGH).
    pose proof REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BIS & Hc & Lp1 & Lp2 & Lp3 & Lp4 & RG & REST & BUFS & HMODE & APART).
    pose proof RG as (RHv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
    unfold gz_u32 in RHv.
    assert (HP : 0 < gz_have g) by klia.
    pose proof INV as [[RH _] _].
    pose proof (GzReadM.gz_rhinv_want g RH) as [_ SZ].
    pose proof RH as (_ & _ & _ & _ & NX & _). specialize (NX HP).
    set (n0 := Z.min (gz_have g) left).
    set (chunk := firstn (Z.to_nat n0) (GzGetsM.gz_x_avail g)).
     
    unfold kround.
    rewrite (proj2 (Z.eqb_neq (gz_have g) 0) HV), andb_false_r. cbv iota.
    fold n0. fold chunk.
    destruct (LIRD acc g d st m m m LBL fc (Z.min n0 n0) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                HI Hc REST HP ltac:(unfold n0; lia) ltac:(unfold n0; lia))
      as (OB & OBR & OBL & OA0 & OA1 & _).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    apply gzgets_sitePSU_walk.gzw8_f0 with (pa := pa) (ma := ma) (ia := ia) (oa := oa) (nx := nx) (st0 := st0) (jk := jk)
      (hw := hw) (ef := ef) (rs := rs) (fn := fn) (ni := ni) (no := no) (ao := ao) (pad1 := pad1) (pad2 := pad2)
      (zr1 := zr1) (zr2 := zr2); try assumption; try klia.
    all: pose proof (@ATOP_hi rc); pose proof (@ATOP_lo rc); try klia.
    all: try klia.
     
    pose proof MI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & STK & _).
    set (A := oa + gz_next g).
    set (buf := to_bytes (GzGetsM.gz_x_avail g)).
    assert (BL : Z.of_nat (length buf) = gz_have g) by (unfold buf, to_bytes; rewrite length_map; exact OBL).
    assert (N0L : 0 < n0 <= gz_have g) by (unfold n0; lia).
    assert (MOK : StrFun.memchr_ok A 10 n0 buf).
    { unfold StrFun.memchr_ok. destruct (StrFun.find_byte 10 (firstn (Z.to_nat n0) buf)); lia. }
    eapply evt_cut.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_memchr.memchr_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m buf).
      - unfold A in *. rewrite unsigned_lit by klia. exact OB.
      - rewrite !unsigned_lit by (unfold n0, A in *; lia). rewrite (Z.mod_small 10 256) by klia. exact MOK.
      - exact MEMI. }
    intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & OB1).
    replace (ret_pc (wz gzgets_sitePSU_walk.U_GG_110)) with (wz gzgets_sitePSU_walk.U_GG_110)
      by (apply bv_eq; vm_compute; reflexivity).
    rewrite !unsigned_lit by (unfold A, n0 in *; lia). rewrite (Z.mod_small 10 256) by klia.
    assert (CHB : Forall (fun b => 0 <= b < 256) chunk).
    { unfold chunk. pose proof OBR as O. rewrite <- (firstn_skipn (Z.to_nat n0) (GzGetsM.gz_x_avail g)) in O.
      apply Forall_app in O. exact (proj1 O). }
    assert (CHL : Z.of_nat (length chunk) = n0) by (unfold chunk; rewrite firstn_length; lia).
    assert (FB : StrFun.find_byte 10 (firstn (Z.to_nat n0) buf) = option_map Z.to_nat (GzGetsM.eol_index chunk 0)).
    { unfold buf, to_bytes, chunk. rewrite firstn_map. exact (EOLF _ CHB). }
    unfold StrFun.memchr_res. rewrite FB.
    destruct (GzGetsM.eol_index chunk 0) as [i|] eqn:EI; cbn [option_map].
    -  
      pose proof (gzgets_siteP_runWS.gzs43_eol_range chunk 0 i EI) as IR.
      rewrite Z2Nat.id by klia.
      eapply (gzgets_sitePSU_walk.gzw8_found _ A i n0 m1 FR fc); try (unfold A, n0 in *; lia).
      apply evt_done.
      eapply (gzs_copy fu IH left acc g d st m m1 LBL fc FR (i + 1) (A + i) A true
                t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2); try (split; [exact HI | exact TK]); try assumption; try reflexivity; try klia.
      all: try (split; intros; [unfold A in *; lia | reflexivity]).
    -  
      eapply (gzgets_sitePSU_walk.gzw8_nf _ n0 m1 FR fc); [unfold n0; lia|].
      apply evt_done.
      eapply (gzs_copy fu IH left acc g d st m m1 LBL fc FR n0 0 A false
                t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2); try (split; [exact HI | exact TK]); try assumption; try reflexivity; try klia.
      all: try (split; intros H; [discriminate H | lia]).
  Qed.



   
  Definition PDR (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
    GzReadRun.rrelW g r kept
    /\ (GzReadRun.gz_exitR r = false -> GzReadRunL.gz_psiL (snd r) <= GzReadRunL.gz_psiL g)
    /\ (GzReadRun.gz_atE g = true -> gz_how g <> COPY -> gz_have (snd r) = 0)
    /\ (fst r = 0 -> GzReadM.gz_serious (snd r) = true ->
          GzReadM.gz_serious g = true \/ (gz_err (snd r) = Z_MEM_ERROR /\ GzReadRun.gz_atE (snd r) = true)).
  Definition nF (g : gzst) (r : Z * gzst) : Z := Z.max 0 (GzReadRunL.gz_fetch_nL g r).

  Hypothesis TMAXR : 0 <= TMAX /\ TMAX + 8 < 2^31.
  Hypothesis FU0 : (GzReadM.GZ_RD_FUEL <= f)%nat.
  Hypothesis STK_ROOM : ac_lo F + GZFETCH_DEPTH_SU <= ac_sp F - SU_DS_FRAME + -96.

                                                                   

   
  Definition FK (g g' : gzst) (m m' : mem) : Prop :=
    gz_pos g' = gz_pos g /\ gz_skip g' = gz_skip g /\ (forall a, SU_SC_IO <= a < SU_SC_IO + 32769 -> m' (wa a) = m (wa a)).
  Hypothesis FKH : forall acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept,
    LI0 acc g d st m LBL fc -> gz_have g = 0 -> gzgets_sitePSU_kit.fetch_post hp F d st m c LA LBL SP p g n rcv g' d' st' m' LBL' fc' ->
    PDR g (rcv, g') kept -> FK g g' m m'.

   
  Hypothesis LIFETCH : forall acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept,
    LI0 acc g d st m LBL fc -> Z.of_nat (length acc) <= len - 1 -> gz_have g = 0 ->
    gzgets_sitePSU_kit.fetch_post hp F d st m c LA LBL SP p g n rcv g' d' st' m' LBL' fc' ->
    PDR g (rcv, g') kept -> FK g g' m m' ->
    LI0 acc g' d' st' m' LBL' fc'.
   
  Hypothesis LIPAST : forall acc g d st m m' LBL fc (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    LI0 acc g d st m LBL fc -> Z.of_nat (length acc) <= len - 1 ->
    rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
    rw_cells psegsUS m' p (GzStateP.gz_cells (gz_set_past 1 g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    LI0 acc (gz_set_past 1 g) d st m' LBL fc.

   
  Lemma gzs_stop_any : forall acc g d st m LBL fc (FR : bvmap 5 word)
      (y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31 : word),
    LI0 acc g d st m LBL fc -> Z.of_nat (length acc) <= len - 1 ->
    evt psegsUS (fun ms' => implM psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind (ZIface.sret (acc, g)) (fun r => gtail len r hk)) d) st POST ms')
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz SU_SC_IO) (wz len) y10 y11 y12 y13 y14 y15 y16 y17
               y18 (wz (SU_SC_IO + Z.of_nat (length acc))) y20 y21 y22 y23 y24 y25 y26 x27 y28 y29 y30 y31)
          FR (wz gzgets_sitePSU_walk.U_GG_1B0) fc None m (seg_rom psegsUS)).
  Proof using AOK LEN EX_SOME EX_NULL TMAXR FU0.
    intros acc g d st m LBL fc FR y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y28
      y29 y30 y31 HI LL.
    pose proof HI as (MI & _ & _ & _ & FRC & _).
    pose proof MI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPR : 2^40 <= SPD < 2^47) by (gzk_arith; unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *; lia).
     
    eapply (gzgets_sitePSU_walk.gzw9_1b0 _ SPD (SU_SC_IO + Z.of_nat (length acc)) SU_SC_IO len m FR fc
              x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26); try exact SPR; try exact MEMI; try exact FRC;
      try (gzk_arith; unfold SU_SC_IO; lia).
    -  
      intros CB a0'. destruct acc as [|b acc'].
      { exfalso. destruct CB as [CB|CB]; [lia | apply CB; cbn [length Z.of_nat]; lia]. }
      apply evt_done.
      apply (zliftS_congr _ (fun _ => ZIface.sret (Some ((b :: acc') ++ [0]), g))).
      { unfold ZIface.sbind, ZIface.sret, gtail. cbn [Prog.mbind fst snd].
        replace (length (b :: acc') =? 0)%nat with false by (symmetry; apply Nat.eqb_neq; cbn; lia).
        cbn [andb]. reflexivity. }
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (Some ((b :: acc') ++ [0]), g) d st _ _)).
      unfold retD. apply Monad.implM_ret.
      apply (EX_SOME (b :: acc') g d st m LBL fc FR); [exact HI | exact LL | left; cbn; lia].
    -  
      intros _ CE0. destruct acc as [|b acc'].
      2: { exfalso. cbn [length Z.of_nat] in CE0. unfold SU_SC_IO in CE0. lia. }
      apply evt_done.
      apply (zliftS_congr _ (fun _ => ZIface.sret (@None (list Z), g))).
      { unfold ZIface.sbind, ZIface.sret, gtail. cbn [Prog.mbind fst snd length Nat.eqb andb].
        replace (1 <? len) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (@None (list Z), g) d st _ _)).
      unfold retD. apply Monad.implM_ret.
      apply evt_done. apply (EX_NULL g d st m LBL fc FR). exact HI.
  Qed.

                                                                                   
  Lemma gzs_fetch_branch : forall fu, LOOPS fu ->
    forall left acc g d st m LBL fc (FR : bvmap 5 word)
      (y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y26 y28 y29 y30 y31 x5 x6 x7 : word),
    LI acc g d st m LBL fc -> 0 < left -> left + Z.of_nat (length acc) = len - 1 -> (Z.to_nat left <= S fu)%nat ->
    gz_have g = 0 ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (LM f len (S fu) left acc g) d) st POST
      (MS (mkR (wz gzgets_sitePSU_walk.U_GG_DC) (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz SU_SC_IO) (wz len) (wz p)
               y11 y12 y13 y14 y15 y16 y17
               (wz p) (wz (SU_SC_IO + Z.of_nat (length acc))) y20 y21 y22 (wz left) (wz (-1)) (wz 0)
               y26 x27 y28 y29 y30 y31) FR (wz gzgets_sitePSU_walk.U_GG_FETCH) fc None m (seg_rom psegsUS)).
  Proof.
    intros fu IH left acc g d st m LBL fc FR y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y26 y28 y29 y30 y31 x5 x6 x7
      [HI TK] LP LA0 FUL H0.
    pose proof HI as (MI & LBR & NDB & IDS & FRC & LOC & REP & INH & MR & INV & CP0 & LOW & SUM & F2S & IO & IO0 & ACCB & FC & WQ0 & SZ0 & AGH).
    pose proof INV as [[RH MSG] RDW].
    pose proof F2S as (_ & SW & _).
    pose proof MI as (_ & _ & WF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & STK & _).
    pose proof (vw_alloc_n _ WF) as WA.
    pose proof (GzReadSkipWS.psiL_range g) as PRg.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
     
    assert (RUNd : GzRunFacts.gz_runLd (nF g) 5 ZHooksD.G0 (gzgets_sitePSU_kit.fetch_m f g) (gz_blks g) (PDR g)).
    { pose proof (GzReadRunPd.gz_fetch_runPdL g f (conj (conj RH H0) MSG) RDW) as RP.
      eapply GzRunFacts.gz_runLd_weaken; [| apply Z.le_refl | intros a k Hk; exact Hk | exact RP].
      intros a. unfold nF. lia. }
    destruct (RUNd (ZHooksS.gs0 d) SW) as (a0 & gh0 & es0 & E0 & _).
    apply (zliftS_congr _ (fun hk => ZIface.sbind (gzgets_sitePSU_kit.fetch_m f g hk)
                                       (fun a => kround f len fu left acc g a hk))).
    { exact (LM_fetch f len fu left acc g (ZHooksS.gs0 d) a0 gh0 H0 E0). }
    unfold gzgets_sitePSU_walk.U_GG_FETCH.
    eapply (gzgets_sitePSU_kit.gzs_fetch_call hp GZFETCH_DEPTH_SU GZF GZFD F d st m c LA LBL SP p g f
              (kround f len fu left acc g) (nF g) 9 5 (PDR g) 8 8 (fun a => gz_blks (snd a)) (fun _ _ _ => True) POST
              (wz gzgets_sitePSU_walk.U_GG_DC) (wz (ac_gp F)) x5 x6 x7 (wz SU_SC_IO) (wz len) y11 y12 y13 y14 y15 y16 y17
              (wz p) (wz (SU_SC_IO + Z.of_nat (length acc))) y20 y21 y22 (wz left) (wz (-1)) (wz 0) y26 x27
              y28 y29 y30 y31 FR fc AOK MI LBR NDB IDS).
    1-9: try (lazymatch goal with |- ?G => gzk_ar_goal G end; gzk_arith;
              unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, GzArmCallSU.gzarm_spU, GzReadPW2.GZFETCH_TICKS_W in *; lia).
    all: try (lazymatch goal with |- ?G => gzk_ar_goal G end; gzk_arith;
              unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, GzArmCallSU.gzarm_spU, GzReadPW2.GZFETCH_TICKS_W in *; lia).
    all: try assumption.
    all: try (lazymatch goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end).
    - intros a. unfold nF, GzReadRunL.gz_fetch_nL. pose proof (GzReadSkipWS.psiL_range (snd a)).
      pose proof (GzReadRunPd.chg_range g). destruct (GzReadRun.gz_exitR a); lia.
    - unfold GzArmCallSU.gzarm_spU. lia.
    - split; [split; [exact RH | exact H0] |].
      split; [exact (proj1 (proj2 RDW)) |]. split; [exact (proj2 (proj2 RDW)) |]. split; [exact MSG |].
      split; [exact (proj1 RDW) |]. split; [exact CP0 |]. split; [exact LOW |].
      split; [| exact SZ0].
      unfold GzBoundS.gz_sum. rewrite H0. unfold GzBoundS.GZ_BND, GzBoundS.GZ_STEP in *. lia.
    - intros a kept (((_ & P & _) & _) & _) b Hb. exact (Permutation_in _ P Hb).
    - intros a kept HK. exact (gzgets_siteP_modelS.gm_krun f len fu left acc g a kept HK).
    - intros a. exact (gzgets_siteP_modelS.gm_klfr f len fu left acc g a).
    -  
      intros rcv g' d' st' m' LBL' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' FP (kept & PK).
      replace (ret_pc (wz gzgets_sitePSU_walk.U_GG_DC)) with (wz gzgets_sitePSU_walk.U_GG_DC)
        by (apply bv_eq; vm_compute; reflexivity).
      pose proof (LIFETCH acc g d st m LBL fc (nF g (rcv, g')) rcv g' d' st' m' LBL' fc' kept HI ltac:(klia) H0 FP PK
                    (FKH acc g d st m LBL fc (nF g (rcv, g')) rcv g' d' st' m' LBL' fc' kept HI H0 FP PK)) as HI'.
      pose proof HI' as (MI' & _ & _ & _ & _ & _ & REP' & _ & MR' & INV' & _).
      pose proof INV' as [[RH' _] _].
      pose proof FP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ALB & _).
      pose proof (GzReadM.gz_rhinv_want g' RH') as [_ SZ'].
      pose proof RH' as (_ & _ & _ & HV0 & NX' & _).
      assert (HVR : 0 <= gz_have g' < 2^31) by (destruct (Z.eq_dec (gz_have g') 0); [lia | specialize (NX' ltac:(klia)); lia]).
      pose proof REP' as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & BIS & Hc & Lp1 & Lp2 & Lp3 & Lp4 & RG & REST & BUFS & HMODE & APART).
      pose proof FP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (fx & ghx & RE) & _).
      assert (RV : rcv = 0 \/ rcv = -1)
        by (unfold gzgets_sitePSU_kit.fetch_m in RE; exact (gzgets_siteP_modelS.gm_fetch_res _ _ _ _ _ _ _ RE)).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (gzgets_sitePSU_walk.gzw8_dc _ p rcv m' FR' fc' g' pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
        try assumption; try klia.
      +  
        intros Hr Hh.
        assert (KE : kround f len fu left acc g (rcv, g')
                     = fun hk => ZIface.sbind (ZIface.sret (acc, g')) (fun r => gtail len r hk)).
        { unfold kround. cbv beta iota. rewrite H0, Hr, Hh. reflexivity. }
        rewrite KE.
        eapply (gzs_stop_any acc g' d' st' m' LBL' fc' FR'); [exact HI' | lia].
      +  
        intros Hr Hh.
        assert (KE : kround f len fu left acc g (rcv, g')
                     = fun hk => ZIface.sbind (ZIface.sret (acc, gz_set_past 1 g')) (fun r => gtail len r hk)).
        { unfold kround. cbv beta iota. rewrite (proj2 (Z.eqb_neq rcv (-1)) Hr), andb_false_r, Hh. reflexivity. }
        rewrite KE.
        pose proof HI' as (MI2 & _ & _ & _ & FRC2 & _).
        pose proof MI2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI2 & _).
        assert (SPR : 2^40 <= SPD < 2^47) by (gzk_arith; unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *; lia).
         
        eapply (gzgets_sitePSU_walk.gzw9_1a8 _ SPD p (SU_SC_IO + Z.of_nat (length acc)) SU_SC_IO len m' FR' fc' g'
                  pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26);
          idtac.
        all: try exact SPR.
        all: try exact MEMI2.
        all: try exact FRC2.
        all: try assumption.
        1-2: try (lazymatch goal with |- ?G => gzk_ar_goal G end; gzk_arith; unfold SU_SC_IO; lia).
        1-2: try (lazymatch goal with |- ?G => gzk_ar_goal G end; gzk_arith; unfold SU_SC_IO; lia).
        1-2: try (lazymatch goal with |- ?G => gzk_ar_goal G end; gzk_arith; unfold SU_SC_IO; lia).
        all: try (lazymatch goal with |- ?G => gzk_ar_goal G end; gzk_arith; unfold SU_SC_IO; lia).
        all: try (lazymatch goal with |- ?G => gzk_ar_goal G end; gzk_arith; unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *; lia).
        intros m'' MU'' WM'' MI'' Hc'' FR''.
        pose proof (LIPAST acc g' d' st' m' m'' LBL' fc' pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                      HI' ltac:(klia) Hc MU'' WM'' MI'' Hc'') as HI''.
        split.
        * intros NE0 a0'. apply evt_done.
          assert (NE : SU_SC_IO + Z.of_nat (length acc) <> SU_SC_IO) by (destruct NE0 as [NE0|NE0]; [lia | exact NE0]).
          apply (zliftS_congr _ (fun _ => ZIface.sret (Some (acc ++ [0]), gz_set_past 1 g'))).
          { unfold ZIface.sbind, ZIface.sret, gtail. cbn [Prog.mbind fst snd].
            replace (length acc =? 0)%nat with false
              by (symmetry; apply Nat.eqb_neq; intro EL0; apply NE; rewrite EL0; cbn; lia).
            cbn [andb]. reflexivity. }
          apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0
                          (Some (acc ++ [0]), gz_set_past 1 g') d' st' _ _)).
          unfold retD. apply Monad.implM_ret.
          apply (EX_SOME acc (gz_set_past 1 g') d' st' m'' LBL' fc' FR'); [exact HI'' | klia |].
          left. destruct acc; [exfalso; apply NE; cbn; klia | cbn; klia].
        * intros _ EQ. apply evt_done.
          assert (AE : acc = []) by (destruct acc; [reflexivity | exfalso; cbn [length] in EQ; lia]). subst acc.
          apply (zliftS_congr _ (fun _ => ZIface.sret (@None (list Z), gz_set_past 1 g'))).
          { unfold ZIface.sbind, ZIface.sret, gtail. cbn [Prog.mbind fst snd length Nat.eqb andb].
            replace (1 <? len) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
          apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0
                          (@None (list Z), gz_set_past 1 g') d' st' _ _)).
          unfold retD. apply Monad.implM_ret. apply evt_done.
          eapply (EX_NULL (gz_set_past 1 g') d' st' m'' LBL' fc' FR'). exact HI''.
      +                                   
        intros Hh. apply evt_done.
        pose proof PK as (_ & PSI & ATE & _).
        assert (EX : GzReadRun.gz_exitR (rcv, g') = false)
          by (unfold GzReadRun.gz_exitR; cbn [fst snd]; rewrite (proj2 (Z.eqb_neq _ 0) Hh), andb_false_r; reflexivity).
        assert (CHG0 : GzReadRun.gz_chg g = 0).
        { unfold GzReadRun.gz_chg.
          destruct (GzReadRun.gz_atE g) eqn:EA; [| rewrite andb_false_r; reflexivity].
          destruct (gz_how g =? GZIP) eqn:EG; [| rewrite andb_false_r; reflexivity].
          exfalso. apply Z.eqb_eq in EG. apply Hh. apply (ATE eq_refl). rewrite EG. unfold GZIP, COPY. lia. }
        pose proof (PSI EX) as PSI'. cbn [snd] in PSI'.
        assert (TK' : d_alloc_n d' + GzReadRunL.gz_psiL g' + 1 <= TMAX).
        { unfold nF, GzReadRunL.gz_fetch_nL in ALB. rewrite EX, CHG0 in ALB. cbn [snd] in ALB. lia. }
        exact (gzs_round fu IH left acc g rcv g' d' st' m' LBL' fc' FR' (wz gzgets_sitePSU_walk.U_GG_DC) (wz rcv)
                 a1' a2' a3' a4' a5' a6' a7' (wz (SU_SC_IO + Z.of_nat (length acc))) y20 y21 y22 y26 t3' t4' t5' t6'
                 t0' t1' t2' (conj HI' TK') LP LA0 FUL Hh eq_refl).
  Qed.


   
  Lemma gzs_loop : forall fuel, LOOPS fuel.
  Proof.
    induction fuel as [|fu IH]; intros left acc g d st m LBL fc FR y1 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y26
      y28 y29 y30 y31 x5 x6 x7 HI LP LA0 FU.
    - exfalso. lia.
    - pose proof HI as [(_ & _ & _ & _ & _ & _ & REP & _ & _ & INV & _) _].
      pose proof INV as [[RH _] _].
      pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RG & _).
      pose proof RG as (RHv & _). unfold gz_u32 in RHv.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      apply (gzgets_sitePSU_walk.gzw8_head _ p (gz_have g) m FR fc); [lia | |].
      + intros HV. apply evt_done.
        apply (zliftS_congr _ (fun hk => kround f len fu left acc g (0, g) hk)).
        { apply LM_have. exact HV. }
        apply (gzs_round fu IH left acc g 0 g d st m LBL fc FR y1 y10 y11 y12 y13 y14 y15 y16 y17
                 (wz (SU_SC_IO + Z.of_nat (length acc))) y20 y21 y22 y26 y28 y29 y30 y31 x5 x6 x7 HI LP LA0 FU HV eq_refl).
      + intros H0. apply evt_done.
        rewrite H0.
        exact (gzs_fetch_branch fu IH left acc g d st m LBL fc FR y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y26 y28
                 y29 y30 y31 x5 x6 x7 HI LP LA0 FU H0).
  Qed.
End Loop.
