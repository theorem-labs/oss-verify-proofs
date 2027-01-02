(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcTail.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzRdOpsM GzErrorS StrError ZHooksS GzipBufferedUngetc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA LayoutA.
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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcWalkMainA GzUngetcCellsA GzUngetcShadowA
  GzipUngetcCallA GzipUngetcSlideA GzipUngetcSlideInputsA GzipUngetcSlideHandleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
Section Call.
  Context {rc : runConstT}.
  Variables (resv : list (Z*Z)) (depth : Z).
  #[local] Abbreviation pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi heap
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun l => AMalloc_iface.aresv_ok l resv) depth).
  #[local] Abbreviation post := (@GzCallA.gz_call_postA rc psegsAS heap (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA
    C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA depth).
  Theorem storage L R m st d lb lib fk lo B g c p low
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (xra t0 t1 t2 u0 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 : word)
      (F : bvmap 5 word) (fc : bv 32) :
    192 <= depth -> 0 < p -> 0 <= c < 2^31 ->
    pre GzRdOpsP.GZUNGETC_TICKS_W L R m st d lb lib fk ra sp tp fc lo B ->
    let map := bmapA (DState.d_blocks d) lib in
    GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m map p g ->
    gz_in_heapA map g (lb ++ lib) -> GzRdOpsKSA.rdo_hpreKA g ->
    GzipUngetcTail.space g -> 0<gz_have g -> gz_next g=0 ->
    rw_cells psegsAS m (bv_unsigned sp + -192)
      (GzUngetcWalkA.gzua_frame0 low ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    rw_cells psegsAS m (bv_unsigned sp + -112) [C8 (wz (p+120))] ->
    ExecF.evtF psegsAS R (fun ms => let res:=GzipBufferedUngetc.result c g in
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
    intros fits nonnull character entry map represented owned hpre space positive_have next saved spill.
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
    pose proof (GzipUngetcSlideInputsA.source_with_space L R (ModelA.psa_m st) (lb++lib) fk m map p g oa bid data spz heap0
      owned apart ltac:(lia) space positive_have next out width out_buffer) as input.
    set (w:=length data) in *. set (n:=Z.to_nat (gz_have g)) in *.
    change (Z.of_nat w=2*gz_size g) in width.
    destruct input as (out_low & out_high & out_handle & out_stack & other & bounds & client & range & sh_range &
      r & bytes & last & shadow & len & whole_bytes & live).
    assert (have:gz_have g=Z.of_nat n) by (unfold n;lia).
    pose proof space as (mode & _ & counts).
    assert (room_nat:(0<n<w)%nat) by lia.
    assert (count:rw_cells psegsAS m p [C4 (wz (gz_have g))]).
    { replace p with (p+Z.of_nat 0) at 1 by lia;exact (GzipUngetcCallA.field m p _ 0%nat _ cells eq_refl). }
    assert (size:rw_cells psegsAS m (p+40) [C4 (wz (gz_size g))]) by exact (GzipUngetcCallA.field m p _ 40%nat _ cells eq_refl).
    eapply GzUngetcWalkMainA.gzua_main with (hv:=gz_have g)(sz:=gz_size g)(lo:=lo);
      [exact sp_range|exact nonnull|lia|lia|exact valid|exact geometry|exact footprint|exact block|exact handle_footprint|
       exact count|exact size|exact spill|intros;lia| |intros;lia].
    intros _ _ v0 v1. eapply GzipUngetcSlideA.shift with (g:=g)(lo:=lo)(w:=w)(n:=n)(oa:=oa);
      [exact mode|exact next|exact have|lia|exact room_nat|lia|exact len|exact sp_range|exact nonnull|exact out_low|
       exact client|exact out_handle|left;exact out_stack|exact valid|exact st_cut|exact (GzUngetcCellsA.gzua_cells_flat _ _ _ _ saved)|
       exact geometry|exact footprint|exact handle_stack|exact block|exact handle_footprint|exact cells|exact whole_bytes|exact range|
       exact last|exact shadow|exact sh_range|].
    intros ms u1 b3 b4 b5 moved wms mis sts frs blks cellss bufs shs.
    set (gs:=GzRdOpsM.gz_slide g) in *.
    destruct (GzipUngetcSlideHandleA.represented_in_space m ms map p g pa ma ia oa bid data bytes space positive_have next out
      ltac:(lia) rest apart block blks client out_handle other bounds wms moved len live bufs shs hpre ranges)
      as (rest_s & apart_s & pre_s & ranges_s & ready_s & next_s & same).
    assert (hs:gz_have gs=gz_have g) by reflexivity. assert (ss:gz_size gs=gz_size g) by reflexivity.
    assert (ns:gz_next gs=Z.of_nat w-Z.of_nat n) by (unfold gs;rewrite GzUngetcRepP.slide_next;lia).
    set (ds:=GzUngetcInvP.slide_list (2*gz_size g) (gz_have g) data).
    assert (data_s:gz_out gs=Some (bid,ds)) by (unfold gs,ds;rewrite GzUngetcInvP.slide_out,out;reflexivity).
    assert (width_s:Z.of_nat (length ds)=2*gz_size gs) by (unfold ds;rewrite ss;apply GzUngetcInvP.slide_list_len;lia).
    set (dst:=GzipUngetcPushA.destination gs oa).
    assert (dest:dst=oa+Z.of_nat w-Z.of_nat n-1).
    { unfold dst,GzipUngetcPushA.destination. rewrite hs,(proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)),ns;lia. }
    assert (inside:oa<=dst<oa+Z.of_nat w) by lia.
    assert (dest_client:amem_rng dst 1) by (unfold amem_rng in *;destruct client;[left|right];lia).
    assert (dest_fp:ExecF.rng R dst 1) by (eapply ExecF.rng_sub;[exact range|lia|lia]).
    assert (dest_shfp:ExecF.rng R (shadow_of dst) 1).
    { eapply ExecF.rng_sub;[exact sh_range| |];unfold nshz,shadow_of;rewrite !Z.shiftr_div_pow2 by lia;
        change (2^3) with 8;Z.div_mod_to_equations;lia. }
    destruct (GzUngetcShadowA.gzua_shz_one psegsAS ms oa (Z.of_nat w) dst ltac:(lia) ltac:(lia) ltac:(lia)
      (proj1 shs) inside) as (k & dest_shadow & dest_ok).
    destruct (GzUngetcCellsA.gzua_cells_three _ _ _ _ _ (Z.to_nat (dst-oa)) bufs ltac:(lia)) as (_ & dest_cell & _).
    replace (oa+Z.of_nat (Z.to_nat (dst-oa))) with dst in dest_cell by lia.
    assert (saves:rw_cells psegsAS ms (spz + -192) (GzUngetcWalkA.gzua_frame0 low ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { eapply GzUngetcCellsA.gzua_cells_rebytes;[exact frs|exact (proj1 (proj1 saved))|]. cbn [cells_bytes cbytes];now rewrite app_nil_r. }
    assert (eqresult:GzipBufferedUngetc.result c g=GzipBufferedUngetc.result c gs).
    { unfold GzipBufferedUngetc.result,GzipBufferedUngetc.pushed. rewrite (proj2 (Z.ltb_ge c 0) ltac:(lia)),hs,
       (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)),next,Z.eqb_refl,(proj2 (Z.eqb_neq (gz_next gs) 0) ltac:(lia));reflexivity. }
    rewrite eqresult. eapply ExecF.evtF_mono.
    { eapply GzipUngetcPushA.insert_with_space with (g:=gs)(lo:=lo)(oa:=oa)(p:=p)(c:=c);
        try fold dst;try solve [eassumption|lia|rewrite ss;lia].
    }
    intros final run.
    assert (other_s:gz_wr_apartA map (gz_ownedA (gz_set_out None gs)) dst 1).
    { intros id chunk member at_chunk. change (In id (gz_ownedA (gz_set_out None g))) in member.
      destruct (Z_le_dec (ab3_addr chunk+ab3_size chunk) dst);[now right|left].
      destruct (Z_le_dec (dst+1) (ab3_addr chunk));[assumption|]. pose proof (other id chunk dst member at_chunk ltac:(lia));lia. }
    assert (bounds_s:forall b chunk,In b (gz_ownedA gs) -> map b=Some chunk ->
      0<=ab3_addr chunk<2^47 /\ 0<=ab3_size chunk /\ ab3_addr chunk+ab3_size chunk<=2^47).
    { unfold gz_ownedA;rewrite same;exact bounds. }
    assert (result_ok:GzRdOpsKSA.rdo_hpostWRKA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA snd p
        (GzipBufferedUngetc.result c gs) ms map (ms_mem final) map /\
      (gz_size (snd (GzipBufferedUngetc.result c gs))=0 -> gz_how (snd (GzipBufferedUngetc.result c gs))=LOOK /\
       gz_again (snd (GzipBufferedUngetc.result c gs))=0)).
    { eapply GzipUngetcPushA.represented_with_space with (g:=gs)(oa:=oa)(bid:=bid)(data:=ds)(pad1:=pad1)(pad2:=pad2)(zr1:=zr1)(zr2:=zr2);
        try fold dst;try solve [eassumption|lia|intro;exact next_s|rewrite ss;lia].
    }
    destruct result_ok as (hresult & still).
    destruct run as (i0 & i1 & i2 & a1r & a2r & a3r & a4r & a5r & a6r & a7r & it3 & it4 & it5 & it6 & mf &
      -> & changes & mono & invf & released & fieldsf & bytef).
    exists i0,i1,i2,a1r,a2r,a3r,a4r,a5r,a6r,a7r,it3,it4,it5,it6,mf.
    split;[unfold spz;now rewrite Z_to_bv_bv_unsigned|]. split;[|split;[intros x e chunk _ _ lookup;exact (bmapA_In _ _ _ _ lookup)|exact (conj hresult still)]].
    eapply GzipUngetcCallA.call_post with (W:=[(p,p+248);(oa,oa+Z.of_nat w)]);[exact entry| |eapply wmono_trans;eassumption| | |exact invf|exact released].
    - intros x outside. cbn [Frame.outside fst snd] in outside. destruct outside as (nohandle & nobuf & _).
      rewrite (changes x);[apply moved|];fold dst;cbn [Frame.outside fst snd];repeat split;lia.
    - destruct self as (h & at_h & hb & hsize). rewrite out in out_buffer. destruct out_buffer as ((ob & at_o & base & capacity) & _).
      assert (listed:forall b chunk,In b (gz_blks g) -> map b=Some chunk -> In (GzCallA.to_ablockS chunk) (GzCallA.gz_blocksA lb lib fk)).
      { intros b chunk member lookup. destruct (proj1 (proj2 owned) b member) as (chunk' & found & in_heap).
        rewrite found in lookup;injection lookup as <-. apply in_or_app;left;now apply in_map. }
      unfold GzCallA.gz_wr_okA;repeat apply Forall_cons;try apply Forall_nil;cbn [fst snd];right.
      + exists h;split;[eapply listed;[now left|exact at_h]|lia].
      + exists ob;split;[eapply listed;[apply GzUngetcRepP.owned_blks;eapply GzStateP.in_owned_out;exact out|exact at_o]|unfold w;lia].
    - rewrite out in out_buffer;destruct out_buffer as ((ob & at_o & base & capacity) & _).
      pose proof (GzStateP.in_owned_out g bid data out) as owned_o.
      repeat apply Forall_cons;try apply Forall_nil;cbn [fst snd];right;intros x in_iv;left.
      + left;lia.
      + right;exists bid,ob;split;[exact (GzUngetcRepP.owned_blks g bid owned_o)|].
        split;[exact (GzStateA.owned_not_selfA map g p bid apart self owned_o)|]. split;[exact at_o|unfold w in *;lia].
  Qed.
  Theorem slide L R m st d lb lib fk lo B g c p sf f low
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) :
    192 <= depth -> 0 < p -> 0 <= c < 2^31 ->
    pre GzRdOpsP.GZUNGETC_TICKS_W L R m st d lb lib fk ra sp tp fc lo B ->
    let map := bmapA (DState.d_blocks d) lib in
    GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m map p g ->
    gz_in_heapA map g (lb ++ lib) -> GzRdOpsKSA.rdo_hpreKA g ->
    GzipBufferedUngetc.initialized g -> 0<gz_have g -> gz_next g=0 ->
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
      (MS (mkR xra (wz (bv_unsigned sp + -192)) gp tp t0 t1 t2 (wz c) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
            (wz SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6)
          F (wz GzUngetcCutsA.GZUA_SEEKT) fc None m (seg_rom psegsAS)).
  Proof.
    intros fits nonnull character entry map represented owned hpre ready positive_have next saved spill.
    destruct (GzRdOpsNrPfA.nr_entryA heap C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA
      C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
      (fun l => AMalloc_iface.aresv_ok l resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
      ltac:(apply C.gzc_sys_pre_lawA) ltac:(apply C.gzc_aheap_below_lawA)
      ltac:(apply C.gzc_aheap_fp_lawA) ltac:(apply C.gzc_rt_shbase_lawA)
      depth GzRdOpsP.GZUNGETC_TICKS_W 192 L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) entry represented owned)
      as (valid & stack & geometry & footprint & handle_stack & [null|(_ & handle_footprint)] &
          hp_range & floor & room & heap_bounds); [lia|].
    pose proof represented as (pa & ma & ia & oa & nx & stream & junk & how & eof & rs & fn & ni & no & ao &
      pad1 & pad2 & zr1 & zr2 & self & cells & pd1 & pd2 & z1 & z2 & ranges & rest & _ & _ & apart & block).
    assert (skip_cell : rw_cells psegsAS m (p+112) [C8 (wz (gz_skip g))])
      by (eapply (GzipUngetcCallA.field m p _ 112%nat _ cells); reflexivity).
    pose proof ready as (_ & _ & zero_skip & _). rewrite zero_skip in skip_cell.
    unfold ImplA.implMDA;rewrite GzipUngetcOperation.lifted by exact ready. apply ITreeAU2.implF_ret_ok.
    eapply GzUngetcWalkSeekA.gzua_seekt with (sk:=0); [exact nonnull|lia|exact valid|exact (proj1 footprint)|
      exact block|exact handle_footprint|exact skip_cell| |intros; contradiction].
    intros _. eapply GzUngetcWalkSeekA.gzua_noseek with (c:=c); [lia| |lia].
    intros _. eapply storage;try eassumption. exact (GzipUngetcTail.space_at_entry g ready).
  Qed.
  Theorem buffered L R m st d lb lib fk lo B g c p sf f low
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) :
    192 <= depth -> 0 < p -> 0 <= c < 2^31 ->
    pre GzRdOpsP.GZUNGETC_TICKS_W L R m st d lb lib fk ra sp tp fc lo B ->
    let map := bmapA (DState.d_blocks d) lib in
    GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m map p g ->
    gz_in_heapA map g (lb ++ lib) -> GzRdOpsKSA.rdo_hpreKA g ->
    GzipBufferedUngetc.initialized g ->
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
      (MS (mkR xra (wz (bv_unsigned sp + -192)) gp tp t0 t1 t2 (wz c) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
            (wz SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6)
          F (wz GzUngetcCutsA.GZUA_SEEKT) fc None m (seg_rom psegsAS)).
  Proof.
    intros fits nonnull character entry map represented owned hpre ready saved spill.
    pose proof (proj1 hpre) as (_ & _ & _ & hv & cursor & _).
    destruct (Z_lt_dec 0 (gz_have g)) as [positive|empty].
    - destruct (Z.eq_dec (gz_next g) 0) as [zero|direct].
      + eapply slide;eassumption.
      + eapply GzipUngetcCallA.buffered;try eassumption. intro hv0;specialize (cursor hv0);lia.
    - eapply GzipUngetcCallA.buffered;try eassumption. intros;lia.
  Qed.
End Call.
