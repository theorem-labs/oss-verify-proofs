(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzRdOpsM GzErrorS StrError ZHooksS GzipBufferedUngetc GzipUngetcTail GzipUngetcOperation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzCallInstSA GzFreeRouteKitA GzStateA GzRdOpsKSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrPfA GzUngetcFrameA GzUngetcWalkA GzUngetcWalkSeekA GzUngetcCutsA
  GzipUngetcInputsA GzipUngetcPushA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation heap := (C.gzc_AHEAPA AI).
#[local] Abbreviation wz := (Z_to_bv 64).

Local Lemma field m p cs n cell : rw_cells psegsAS m p cs -> cell_at cs n = Some cell ->
  rw_cells psegsAS m (p+Z.of_nat n) [cell].
Proof.
  intros whole part. destruct (cell_at_split _ _ _ cell part) as (prefix & suffix & -> & len & _).
  rewrite <- len. apply GzUngetcFrameA.gzua_cells_take with (cs2:=suffix).
  exact (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ whole).
Qed.

Section Call.
  Context {rc : runConstT}.
  Variables (resv : list (Z*Z)) (depth : Z).
  #[local] Abbreviation pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi heap
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun l => AMalloc_iface.aresv_ok l resv) depth).
  #[local] Abbreviation post := (@GzCallA.gz_call_postA rc psegsAS heap (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA
    C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA depth).
  Local Lemma call_post L R m m' st d lb lib fk ra sp tp fc lo B ticks X W :
    pre ticks L R m st d lb lib fk ra sp tp fc lo B ->
    munch W m m' -> wmono psegsAS m m' ->
    GzCallA.gz_wr_okA (GzCallA.gz_blocksA lb lib fk) lo (bv_unsigned sp) W ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp) \/ (forall x, fst iv <= x < snd iv -> X x)) W ->
    mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned sp) ->
    post sp tp L R lb lib fk X lo m st d m' lib fc B R.
  Proof.
    intros [(allocated & lbl & ids & aux & ceiling & sys & errno & sched & floor & _ & rt & glob &
      shzero & shwrite & _ & _) (thread & _ & _ & csr & sp_max & _ & _ & _ & _ & _ & acount & _ & _ & _)]
      update write wr coverage inv stack.
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (sc & _ & room).
    assert (sp47 : bv_unsigned sp <= 2^47) by lia.
    assert (above : ATOP <= lo) by (unfold GzCallA.GZA_PAGE in floor; lia).
    destruct (C.gzc_stksh_wrA AI L R _ _ m m' lo (bv_unsigned sp) W depth shzero shwrite allocated
       floor sp47 room update write wr) as (zero & writable).
    unfold GzCallA.gz_call_postA, GzCallA.gz_xpostA, GzCallA.gz_dpostA.
    split; [|exact (conj csr (conj ids acount))].
    split; [apply AFpZone.fpk_refl|]. split; [exact inv|]. split; [exact stack|].
    split; [eapply C.gzc_rauxv_wrA; eassumption|]. split; [eapply C.gzc_aheap_wrA; eassumption|]. split; [exact lbl|].
    split.
    { eapply C.gzc_apres_wrA; [exact above| |exact update|exact write|].
      - intros b member. exact (proj2 (proj2 (C.gzc_aheap_below_lawA AI _ _ _ _ _ b allocated member))).
      - eapply Forall_impl; [|exact coverage]. intros iv [stack_iv|inside]; [now left|right; intros x hx; left; exact (inside x hx)]. }
    split; [eapply C.gzc_sys_wrA; eassumption|].
    split; [eapply C.gzc_errno_wrA; first [eassumption|eapply C.gzc_errno_cell_lawA; exact errno]|].
    split; [eapply C.gzc_sched_wrA; eassumption|]. split; [intros k member; now left|].
    split; [eapply C.gzc_rt_wrA; eassumption|]. split; [eapply C.gzc_glob_wrA; eassumption|]. exact (conj zero writable).
  Qed.

  Theorem storage L R m st d lb lib fk lo B g c p low
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (xra t0 t1 t2 u0 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 : word)
      (F : bvmap 5 word) (fc : bv 32) :
    192 <= depth -> 0 < p -> 0 <= c < 2^31 ->
    pre GzRdOpsP.GZUNGETC_TICKS_W L R m st d lb lib fk ra sp tp fc lo B ->
    let map := bmapA (DState.d_blocks d) lib in
    GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m map p g ->
    gz_in_heapA map g (lb ++ lib) -> GzRdOpsKSA.rdo_hpreKA g ->
    GzipUngetcTail.space g -> (0 < gz_have g -> 0 < gz_next g) ->
    rw_cells psegsAS m (bv_unsigned sp + -192)
      (GzUngetcWalkA.gzua_frame0 low ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    rw_cells psegsAS m (bv_unsigned sp + -112) [C8 (wz (p+120))] ->
    evtF psegsAS R (fun ms => let res:=GzipBufferedUngetc.result c g in
        exists v0 v1 v2 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6 m',
          ms = MS (mkR ra sp gp tp v0 v1 v2 s0 s1 (wz (fst res)) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 v3 v4 v5 v6) F (ret_pc ra) fc None m' (seg_rom psegsAS)
          /\ post sp tp L R lb lib fk (fun x => gzfpA map p g x \/ GzReadP.no_buf x) lo m st d m' lib fc B R
          /\ GzCallA.gz_lkeepA d d lib lib
          /\ GzRdOpsKSA.rdo_hpostWRKA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA snd p res m map m' (bmapA (DState.d_blocks d) lib)
          /\ (gz_size (snd res) = 0 -> gz_how (snd res) = LOOK /\ gz_again (snd res) = 0))
      (MS (mkR xra (wz (bv_unsigned sp + -192)) gp tp t0 t1 t2 u0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7
            (wz SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 (wz c))
          F (wz GzUngetcCutsA.GZUA_MAIN) fc None m (seg_rom psegsAS)).
  Proof.
    intros fits nonnull character entry map represented owned hpre space next saved spill.
    destruct (GzRdOpsNrPfA.nr_entryA heap C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA
      C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
      (fun l => AMalloc_iface.aresv_ok l resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
      ltac:(apply C.gzc_sys_pre_lawA) ltac:(apply C.gzc_aheap_below_lawA)
      ltac:(apply C.gzc_aheap_fp_lawA) ltac:(apply C.gzc_rt_shbase_lawA)
      depth GzRdOpsP.GZUNGETC_TICKS_W 192 L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) entry represented owned)
      as (valid & stack & geometry & footprint & handle_stack & [null|(_ & handle_footprint)] &
          hp_range & floor & room & heap_bounds); [lia|].
    set (spz:=bv_unsigned sp) in *.
    assert (sp_range : 0 <= spz < 2^64) by exact (bv_unsigned_in_range _ sp).
    assert (st_cut : stk psegsAS m lo (spz + -192))
      by (eapply (proj1 (stk_split psegsAS m lo (spz + -192) spz stack ltac:(lia)))).
    destruct represented as (pa & ma & ia & oa & nx & stream & junk & how & eof & rs & fn & ni & no & ao &
      pad1 & pad2 & zr1 & zr2 & self & cells & pd1 & pd2 & z1 & z2 & ranges & rest & _ & _ & apart & block).
    pose proof (proj1 hpre) as read. destruct read as (_ & _ & storage & _ & extent & _ & _ & _ & _ & _ & _ & _ & _ & _ & sz & _).
    pose proof space as (_ & allocated & _).
    destruct storage as [(zero & _)|(positive & bi & buf & bid & data & _ & _ & out & width)]; [lia|].
    assert (active : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)); reflexivity).
    pose proof rest as (_ & _ & _ & _ & buffers & _). destruct (buffers active) as [_ out_buffer].
    pose proof (proj1 (proj1 entry)) as heap0.
    destruct (GzipUngetcInputsA.output_slot_with_space L R (ModelA.psa_m st) (lb++lib) fk m map p g oa bid data spz
      heap0 owned apart ltac:(lia) space out width next out_buffer)
      as (out_low & out_high & out_handle & out_stack & other & bounds & dest_client & dest_fp & shadow_fp &
          old & k & dest_cell & dest_shadow & dest_ok).
    set (dst:=GzipUngetcPushA.destination g oa) in *.
    assert (count : rw_cells psegsAS m p [C4 (wz (gz_have g))]).
    { replace p with (p + Z.of_nat 0) by lia. eapply field; [exact cells|reflexivity]. }
    assert (size : rw_cells psegsAS m (p+40) [C4 (wz (gz_size g))])
      by (eapply (field m p _ 40%nat _ cells); reflexivity).
    assert (cursor : 0 < gz_have g -> 0 < gz_next g <= 2*gz_size g)
      by (intros positive_have; specialize (extent positive_have); specialize (next positive_have); lia).
    assert (dest_handle : dst+1 <= p \/ p+248 <= dst).
    { unfold dst, GzipUngetcPushA.destination. destruct (Z.eqb_spec (gz_have g) 0); [lia|].
      pose proof space as (_ & _ & cnt). specialize (cursor ltac:(lia)). lia. }
    pose proof (GzipUngetcPushA.public_tail R spz lo p c g m pa ma ia oa nx stream junk how eof rs fn ni no ao pad1 pad2 zr1 zr2
      ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp low F fc sp_range nonnull valid st_cut saved geometry footprint
      handle_stack block handle_footprint cells dest_client dest_handle (or_introl out_stack) old k dest_cell dest_fp
      dest_shadow dest_ok shadow_fp ranges ltac:(lia) character space map bid data xra t0 t1 t2 u0
      a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 cursor out_low out_high count size spill rest apart
      hpre self out width out_handle other bounds pd1 pd2 z1 z2) as run.
    eapply evtF_mono; [exact run|].
    intros ms ((v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 &
      m' & -> & changes & writable & inv & released & _ & _) & handle_result & stationary).
    cbn [ms_mem MS] in handle_result. exists v0,v1,v2,b1,b2,b3,b4,b5,b6,b7,v3,v4,v5,v6,m'.
    split; [unfold spz; now rewrite Z_to_bv_bv_unsigned|]. split; [|split; [intros x e chunk _ _ at_block; exact (bmapA_In _ _ _ _ at_block)|exact (conj handle_result stationary)]].
    eapply call_post; [exact entry|exact changes|exact writable| | |exact inv|exact released].
    - destruct self as (h & at_h & hb & hsize). rewrite out in out_buffer.
      destruct out_buffer as ((ob & at_o & obase & osize) & _).
      assert (in_heap : forall b block, In b (gz_blks g) -> map b = Some block ->
          In (GzCallA.to_ablockS block) (GzCallA.gz_blocksA lb lib fk)).
      { intros b chunk member at_block. destruct (proj1 (proj2 owned) b member) as (b' & found & listed).
        rewrite found in at_block. injection at_block as <-. apply in_or_app. left. now apply in_map. }
      assert (listed_h := in_heap _ _ (or_introl eq_refl) at_h).
      assert (listed_o := in_heap bid ob (GzUngetcRepP.owned_blks g bid (GzStateP.in_owned_out g bid data out)) at_o).
      unfold GzCallA.gz_wr_okA. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; right.
      + exists h. split; [exact listed_h|lia].
      + exists h. split; [exact listed_h|lia].
      + exists ob. split; [exact listed_o|]. unfold dst, GzipUngetcPushA.destination.
        destruct (Z.eqb_spec (gz_have g) 0); [lia|]. pose proof space as (_ & _ & cnt).
        specialize (extent ltac:(lia)). specialize (next ltac:(lia)). lia.
      + exists h. split; [exact listed_h|lia].
    - rewrite out in out_buffer. destruct out_buffer as ((ob & at_o & obase & osize) & _).
      assert (owned_o := GzStateP.in_owned_out g bid data out).
      pose proof space as (_ & _ & cnt).
      assert (range : oa <= dst < oa+2*gz_size g).
      { unfold dst, GzipUngetcPushA.destination. destruct (Z.eqb_spec (gz_have g) 0); [lia|].
        specialize (extent ltac:(lia)). specialize (next ltac:(lia)). lia. }
      fold dst. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; right; intros x in_iv; left.
      + left. lia.
      + left. lia.
      + right. exists bid, ob. split; [exact (GzUngetcRepP.owned_blks g bid owned_o)|].
        split; [exact (GzStateA.owned_not_selfA map g p bid apart self owned_o)|]. split; [exact at_o|lia].
      + left. lia.
  Qed.

  Theorem main L R m st d lb lib fk lo B g c p sf f low
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (xra t0 t1 t2 u0 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 : word)
      (F : bvmap 5 word) (fc : bv 32) :
    192 <= depth -> 0 < p -> 0 <= c < 2^31 ->
    pre GzRdOpsP.GZUNGETC_TICKS_W L R m st d lb lib fk ra sp tp fc lo B ->
    let map := bmapA (DState.d_blocks d) lib in
    GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m map p g ->
    gz_in_heapA map g (lb ++ lib) -> GzRdOpsKSA.rdo_hpreKA g ->
    GzipBufferedUngetc.initialized g -> (0 < gz_have g -> 0 < gz_next g) ->
    rw_cells psegsAS m (bv_unsigned sp + -192)
      (GzUngetcWalkA.gzua_frame0 low ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    rw_cells psegsAS m (bv_unsigned sp + -112) [C8 (wz (p+120))] ->
    ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
      (fun hk => GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h)
           (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk sf f c g) d) st
      (fun r st' R' ms => let '(res,d') := r in
        exists v0 v1 v2 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6 m',
          ms = MS (mkR ra sp gp tp v0 v1 v2 s0 s1 (wz (fst res)) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 v3 v4 v5 v6) F (ret_pc ra) fc None m' (seg_rom psegsAS)
          /\ post sp tp L R lb lib fk (fun x => gzfpA map p g x \/ GzReadP.no_buf x) lo m st' d' m' lib fc B R'
          /\ GzCallA.gz_lkeepA d d' lib lib
          /\ GzRdOpsKSA.rdo_hpostWRKA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA snd p res m map m' (bmapA (DState.d_blocks d') lib)
          /\ (gz_size (snd res) = 0 -> gz_how (snd res) = LOOK /\ gz_again (snd res) = 0))
      (MS (mkR xra (wz (bv_unsigned sp + -192)) gp tp t0 t1 t2 u0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7
            (wz SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 (wz c))
          F (wz GzUngetcCutsA.GZUA_MAIN) fc None m (seg_rom psegsAS)).
  Proof.
    intros fits nonnull character entry map represented owned hpre ready next saved spill.
    unfold ImplA.implMDA. rewrite GzipUngetcOperation.lifted by exact ready.
    apply ITreeAU2.implF_ret_ok.
    eapply storage; try eassumption. exact (GzipUngetcTail.space_at_entry g ready).
  Qed.
End Call.
