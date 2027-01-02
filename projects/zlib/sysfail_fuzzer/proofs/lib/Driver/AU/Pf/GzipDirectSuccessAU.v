(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU
  GzLeafKeepAU GzWriteSAU GzWriteAtSAU TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzLocpinXsysTopAU GzipCompEntryAU GzipCompGuardAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg ShadowA GzCallInstRtSAU F_tramp_sys_write.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCombinedLoopAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobShzTopSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Step Mem ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzStateBlkA LibBlkMapA GzWrite_m ZHooksS GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU ZliftSKitA LocPin0SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU GzCompPf5AU GzipDirectFrameAU GzipDirectLiftAU
  GzipPositiveGuardAU GzipDirectStartAU GzipDirectInputAU GzipDirectMemoryAU GzipCombinedWritesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipStrerrorCallAU GzipErrorDeniedAU GzipCompressionReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipCompressErrorStateAU GzipDirectFailureStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipDirectErrorCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipInitializeAU GzipInitNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrNullAU Gz_initKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunSPf GzipInitialResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
Module NativeHeap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module NativeFrame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Import ListNotations.
Local Open Scope Z_scope.

Section Branch.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv)).
  #[local] Abbreviation write_spec f := (base f AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  #[local] Abbreviation bind_depth f := (f GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
      StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA).
  #[local] Abbreviation compression f := (write_spec f (GzCallInstSAU.gzc_aclientA AI) (bind_depth GzWriteSAU.GZCOMP_DEPTH_AU)).
  Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Local Ltac boundary :=
    first [exact AInstanceIshzSAU.AI_SA_free_ishz |exact GlobalShadowAU.gs_frame_AI_SA |solve [region] |solve [split; region]
      |solve [lazymatch goal with |- _ <= _ => apply Z.leb_le | |- _ < _ => apply Z.ltb_lt
                                | |- _ = _ => idtac end; reflexivity]
      |exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU
      |solve [split; apply Z.leb_le; reflexivity]].
  #[local] Abbreviation depth := (bind_depth GzWriteSAU.GZCOMP_DEPTH_AU).
  #[local] Abbreviation entry f := (f (GzCallInstSAU.gzc_AHEAPA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv) GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
    GzCallInstSAU.gzc_sys_pre_lawA (GzCallInstSAU.gzc_aheap_below_lawA AI) (GzCallInstSAU.gzc_aheap_fp_lawA AI)
    GzCallInstSAU.gzc_rt_shbase_lawA (GzCallInstSAU.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation initial_post := (@GzipCompEntryAU.gzcm_cpost_chgAU rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv) ltac:(apply GzCallInstSAU.gzc_pre_frameA; boundary)
    GzCallInstSAU.gzc_sys_pre_lawA GzCallInstSAU.gzc_errno_cell_lawA (GzCallInstSAU.gzc_aheap_below_lawA AI) (GzCallInstSAU.gzc_apres_stk_lawA AI)).

  Definition accepts (wanted : bool) g ext (d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) : Prop :=
    gz_size g <> 0 /\ gz_direct g <> 0 /\ 0 < gz_avail_in g /\
    exists result rest gh, GzWrite_m.wr_direct (ZHooksS.hooksS ZHooksD.G0) (S (Z.to_nat (gz_avail_in g))) g ext (ZHooksS.gs0 d) =
        Prog.MRet ((wanted,result,rest),gh).

  Definition completes := accepts true.
  Theorem execute T (wanted : bool) : (wanted = false -> GzOpenS.GZERROR_TICKS <= T) ->
    compression (@GzipPositiveGuardAU.guarded rc) T (accepts wanted).
  Proof.
    intros budget. intros until B. intros (size & direct & positive & result & rest & gh & model) input flush_word flush_ok handle bytes external allowed origin locale pre.
    pose proof handle as (_ & rep & _ & ((relaxed & _) & _) & ownership).
    pose proof relaxed as (_ & _ & _ & kind & _).
    assert (kind1 : gz_direct g = 1) by (destruct kind; congruence).
    assert (space : 272 <= depth) by (apply Z.leb_le; reflexivity).
    set (SP := bv_unsigned sp) in *.
    destruct (entry (@GzipCompEntryAU.gzcm_entryAU rc) depth T 272 AL RNG m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) pre rep ownership)
      as (inv & stack & (floor & align & high & low & imglo) & (image & stack_rng) & sep & base_sh & fp & (pos & top) & below & depth_floor & listed).
    pose proof (proj1 (proj1 pre)) as heap.
    pose proof (proj1 (proj2 pre)) as tls.
    destruct (GzipDirectInputAU.at_entry AI _ _ m d LB LBL FK p g lo sp tp ext AL RNG _ handle size positive heap below ltac:(clear - floor; lia) tls bytes)
       as (bi & buf & k & found & lookup & mapped & ptr_offset & ptr_pos & bound & outside_stack & outside_state & off_sys & len & vals & next & data & window).
    destruct (GzipDirectInputAU.write_fields _ _ _ _ _ _ rep) as (fd_cell & again_cell & fd_range).
    destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep) as (_ & direct_cell & avail_cell & _ & block).
    rewrite kind1 in direct_cell.
    eapply (entry (@GzipCompEntryAU.gzcm_entry_szAU rc) _ _ depth T); [exact space|exact input|exact handle|exact pre|exact size|].
    intros m1 orig1 orig2 y10 moved mono inv1 stack1 frame1.
    unfold GzWriteSAU.gz_comp_zAU.
    eapply (GzipDirectLiftAU.direct_outcome (ModelA.amallocD resv) ModelA.afreeD RNG d g ext flush wanted result rest gh st);
      [exact size|exact direct|exact model|].
    pose proof (GzipCompEntryAU.gzcm_chg_of_munchAU m m1 272 lo SP ltac:(lia) moved mono) as change1.
    assert (keep_cells : forall a cs, rw_cells psegsAUS m a cs -> 0 <= a -> a + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsAUS m1 a cs).
    { intros a cs cells start stop. apply (GzStateP.rw_cells_agree psegsAUS m m1 _ _ cells mono).
      intros x hx. apply (GzipCompEntryAU.gzcm_heap_keep_chgAU m m1 lo SP x); [lia|exact below|exact change1]. }
    assert (block1 : gz_blkA m1 p).
    { apply (gz_blkA_munch [(SP - 272, SP)] m m1 p ltac:(lia)); [|exact block|exact moved].
      intros x hx. cbn [Frame.outside]. split; [lia|exact I]. }
    eapply (GzipDirectStartAU.positive RNG _ p (gz_avail_in g) SP m1 F fc);
      [exact image|exact stack_rng|exact inv1|exact high|exact low|exact pos|exact block1|exact fp|exact sep|exact frame1|
       subst tp; split; apply Z.ltb_lt; reflexivity|subst tp; reflexivity|apply keep_cells; [exact direct_cell|lia|cbn; lia]|
       apply keep_cells; [exact avail_cell|lia|cbn; lia]|lia|].
    intros mk junk2 b10 b11 b24 mask1 mask2 setup mono1 invk blockk framek.
    set (map0 := LibBlkMapA.bmapA (DState.d_blocks d) LBL) in *.
    set (X := GzStateBlkA.gzfpA map0 p g).
    set (ia := LibBlkMapA.ab3_addr k) in *.
    set (src := GzStateP.gz_ptr_val ia (gz_next_in g)) in *.
    pose proof (Frame.munch_trans _ _ _ _ moved setup) as changed.
    pose proof (Frame.wmono_trans psegsAUS _ _ _ mono mono1) as monok.
    pose proof (GzipCompEntryAU.gzcm_chg_of_munchAU m mk 272 lo SP ltac:(lia) changed monok) as changek.
    assert (stackk : Frame.stk psegsAUS mk lo (SP - 272)).
    { eapply Frame.stk_transport_disjoint; [exact stack1|exact setup|exact mono1|].
      cbn [Frame.disjoint_from]. split; [lia|exact I]. }
    pose proof (Frame.stk_of_rw_cells psegsAUS _ _ _ framek) as upper.
    change (Frame.stk psegsAUS mk (SP - 272) (SP - 272 + 272)) in upper.
    replace (SP - 272 + 272) with SP in upper by ring.
    pose proof (Frame.stk_merge psegsAUS _ _ _ _ stackk upper ltac:(lia)) as allstack.
    pose proof (initial_post depth T AL RNG m mk st d LB LBL FK ra sp tp fc lo B X pre changek invk allstack) as postk.
    assert (own : forall x, X x -> exists b, In b (LB ++ LBL) /\ LibBlkMapA.ab3_addr b <= x < LibBlkMapA.ab3_addr b + LibBlkMapA.ab3_size b).
    { intros x hx. destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
      destruct (GzipDirectMemoryAU.footprint_block _ _ _ _ _ self ownership hx) as (b & live & ok). exists b. split; [apply in_or_app; right; exact live|exact ok]. }
    assert (cells_k : forall a cs, rw_cells psegsAUS m a cs -> p <= a -> a + Z.of_nat (cells_size cs) <= p+248 ->
                               rw_cells psegsAUS mk a cs).
    { intros a cs cells from to_. apply (GzStateP.rw_cells_agree psegsAUS m mk _ _ cells monok).
      intros x hx. apply (GzipCompEntryAU.gzcm_heap_keep_chgAU m mk lo SP x); [lia|exact below|exact changek]. }
    destruct (GzipDirectInputAU.frame_input m mk RNG src (gz_avail_in g) lo SP _ changek below ptr_pos positive outside_stack
                ltac:(unfold GzStateP.zbytes; rewrite length_map, len, Z2Nat.id; lia) window data) as [windowk datak].
    destruct (GzipDirectFrameAU.saved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ framek) as [err_slot _].
    set (fd := gz_fd g) in *.
    eapply (GzipCombinedWritesAU.direct_loop resv T (S (Z.to_nat (gz_avail_in g))) _ ra sp tp fc m st d AL RNG RNG LB LBL FK lo B X p ia fd ltac:(lazymatch type of framek with rw_cells _ _ _ ?cs => exact cs end) F ext g mk d (wa (gz_again g)));
      [exact pre|exact own|intros x hx; left; exact hx|exact pos|exact top|exact fd_range|reflexivity|reflexivity|
       exact ptr_offset|exact ptr_pos|exact off_sys|exact outside_stack|exact outside_state|lia|lia|exact len|exact vals|
       exact postk|reflexivity|reflexivity|reflexivity|symmetry; apply ZliftSKitP.zexit_gs0|exact blockk|exact fp|
       exact framek|exact stackk|exact err_slot|
       eapply cells_k; [exact next|lia|cbn; lia]|eapply cells_k; [exact avail_cell|lia|cbn; lia]|
       eapply cells_k; [exact fd_cell|lia|cbn; lia]|eapply cells_k; [exact again_cell|lia|cbn; lia]|
       exact datak|exact windowk| |].
    - intros gh3 m3 d3 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
        success ghost d_exit post3 sched cfg alloc fr3 stack3 inv3 mono3 blk3 next3 empty3 again3 kept3.
      rewrite model in success. injection success as flag result_eq rest_eq gh_eq. subst wanted. cbn [GzipDirectLiftAU.direct_post].
      assert (d3eq : ZliftSKitP.zexit gh d = d3) by (rewrite gh_eq, ghost; symmetry; exact d_exit).
      destruct (GzipDirectFrameAU.saved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fr3) as [_ [junk saved]].
      eapply GzCompPfAU.gzc_p1804AU; [exact image|].
      eapply (GzCompPfAU.gzc_epiAU RNG _ SP lo m3 F fc junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact image|exact stack_rng|exact inv3|exact stack3|lia|exact high|exact saved|].
      intros restored. unfold SP. rewrite GzipCompEntryAU.gzcm_wz_unsignedAU. apply evtF_done.
      rewrite d3eq, result_eq. unfold GzWriteSAU.gz_c_post_cAU, GzWriteSAU.gz_w_postAU.
      cbv beta iota. exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m3, LBL.
      split; [reflexivity|]. split; [exact post3|].
      assert (db : DState.d_blocks d3 = DState.d_blocks d) by (rewrite d_exit; reflexivity).
      split; [intros x e hx; left; now rewrite db|].
      split; [intros x e b h1 h2 h3; exact (LibBlkMapA.bmapA_In _ _ _ _ h3)|].
      assert (finalheap := proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post3)))))).
      assert (kept : GzipDirectMemoryAU.write_kept LB LBL p m m3).
      { intros x member off1 off2. rewrite (kept3 x member off1 off2). apply (proj2 changek).
        destruct member as (b & member & interior). destruct (listed b member) as (_ & _ & limit). lia. }
      pose proof (GzipDirectMemoryAU.handle_after_write AI _ _ _ _ _ _ _ _ LB LBL FK m m3 d g p bi buf k (gz_avail_in g) ext false
                     heap finalheap handle size direct positive ltac:(lia) found lookup
                     (Frame.wmono_trans psegsAUS _ _ _ monok mono3) kept again3 next3
                     ltac:(rewrite Z.sub_diag; exact empty3)) as finished.
      unfold GzWriteSAU.gz_whandle_cAU, GzWriteSAU.gz_whandleAU in *. rewrite db. exact finished.
    - intros count errghost errmem errstate e0 e1 e2 e11 e12 e13 e14 e15 e16 e17 e28 e29 e30 e31 bound_count failed.
      rewrite model in failed. injection failed as flag result_eq rest_eq gh_eq. subst wanted.
      intros ghost exit errno post2 sched cfg alloc fr2 stack2 slot2 inv2 mono2 blk2 next2 avail2 again2 kept2.
      cbn [GzipDirectLiftAU.direct_post]. rewrite result_eq,rest_eq,gh_eq,ghost,<-exit.
      eapply (GzipDirectErrorCallAU.direct_error resv T _ ra sp tp fc m st d AL RNG RNG LB LBL FK lo B X p
        ltac:(lazymatch type of fr2 with rw_cells _ _ _ ?cs => exact cs end) errmem errstate F);
        [exact pre|exact (GzipRuntimePinAU.zero_pin _ _ _ _ locale)|exact (proj2 (proj1 (proj2 locale)))|exact post2|exact own|intros x hx; left; exact hx|
         exact sched|exact cfg|exact alloc|exact pos|exact top|exact blk2|exact fp|exact fr2|reflexivity|
         exact stack2|exact inv2|exact slot2|exact again2|exact errno|].
      intros m3 text u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 mono3 inv3 blk3 post3 fr3 stack3 again3 kept3 lowtext hitext textbytes.
      set (code := DslZlibS.zt_errno (DState.d_t errstate)) in *.
      set (partial := fst (GzWrite_m.in_adv (gz_set_again 0 g) ext count)) in *.
      set (updated := if code =? 11 then gz_set_again 1 partial else partial).
      assert (db : DState.d_blocks errstate = DState.d_blocks d) by (rewrite exit; reflexivity).
      assert (room : 272 + GzStackDepthsSA.GZERROR_STACK_SA <= depth) by (apply Z.leb_le; reflexivity).
      set (ret := wa (GzipStrerrorCallAU.return_pc true)).
      destruct (GzipErrorDeniedAU.nested_error resv depth T 272 AL RNG RNG m m3 st st d errstate LB LBL FK ra ret sp tp fc lo B X
        room ltac:(lia) eq_refl (budget eq_refl) ltac:(unfold SP in *; lia) eq_refl pre locale post3 own sched cfg alloc stack3)
        as (inner & pinned & current).
      destruct (GzipDirectFrameAU.saved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fr3) as [_ [junk saved]].
      assert (slot : rw_cells psegsAUS m3 (SP-144) [C8 (wa p)]).
      { pose proof (GzipCompEntryAU.gzcm_cells_nthAU psegsAUS m3 _ _ 2 fr3 ltac:(cbn; lia)) as cell.
        replace (SP-144) with (SP-272+128) by ring. exact cell. }
      assert (form : GzipDirectFailureStateAU.advanced g ext count (code =? 11) = updated)
        by apply GzipDirectFailureStateAU.model_form.
      assert (kept : GzipDirectMemoryAU.write_kept LB LBL p m errmem).
      { intros x member off1 off2. rewrite (kept2 x member off1 off2). apply (proj2 changek).
        destruct member as (b & member & interior). destruct (listed b member) as (_ & _ & limit). lia. }
      pose proof (GzipDirectFailureStateAU.state_after_errno AI _ _ _ _ _ _ LB LBL FK m errmem m3 d errstate g p bi buf k count ext (code =? 11)
        heap (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post3)))))) db handle size direct positive ltac:(lia) found lookup
        (Frame.wmono_trans psegsAUS _ _ _ monok mono2) mono3 kept kept3 again3 next2 avail2) as before.
      rewrite form in before.
      assert (sub : forall a, GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks errstate) LBL) p updated a -> X a).
      { rewrite <-form. intros a hit. exact (GzipDirectFailureStateAU.window _ _ _ _ _ _ _ _ _ db ownership hit). }
      assert (above : forall a, GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks errstate) LBL) p updated a -> AddrAUS.img_hi <= a).
      { rewrite <-form. intros a hit. exact (GzipDirectFailureStateAU.above_image AI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heap db handle hit). }
      pose proof (proj1 before) as (_ & rep3 & _ & ((wf3 & extension) & _) & owned3).
      pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & shadows) & _) _].
      apply evtF_done.
      eapply (GzipCompressionReturnAU.finish resv true depth T) with (junk:=junk) (m:=m3) (g:=updated);
        [exact current|exact post3|exact sub|exact own|exact db|exact before|unfold updated; destruct (code =? 11); reflexivity|
         exact room|exact image|exact stack_rng|exact saved|].
      eapply (GzipStrerrorCallAU.report resv true); [exact image|exact shadows|split; [eapply rng_sub; [exact stack_rng|lia|lia]|exact slot]|
        pose proof (@ATOP_hi rc); lia|exact (proj2 (proj2 extension))|exact rep3|exact owned3|exact above|
        exact lowtext|exact hitext|exact textbytes|exact pinned|exact inner].
  Qed.

  Theorem success T : compression (@GzipPositiveGuardAU.guarded rc) T completes.
  Proof. apply execute. discriminate. Qed.
  #[local] Abbreviation init_depth := (GzWriteSAU.GZINIT_DEPTH_AU GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
    GzStackDepthsSA.FREE_STACK_SA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA).
  Definition fresh g (_ : list Z) (_ : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) := gz_size g = 0 /\ gz_direct g <> 0.
  Theorem first_exit : compression (@GzipPositiveGuardAU.guarded rc) 8
    (fun g _ d => gz_size g = 0 /\ (gz_direct g <> 0 \/ GzipInitialResult.returned (-1) g (ZHooksS.gs0 d))).
  Proof.
    intros until B. intros [zero path] arg flush_word flush_ok handle bytes external allowed origin locale pre.
    pose proof handle as (mode & rep & have & ((relaxed & extra) & ptrcell) & owned).
    pose proof (GzCompRunSPf.wok_of_wokc0 g relaxed zero) as strict.
    pose proof relaxed as (_ & _ & _ & _ & _ & _ & _ & _ & buffers & _).
    destruct (buffers zero) as (noin & noout & nostr & empty).
    assert (room : 272 + init_depth <= depth) by (apply Z.leb_le; reflexivity).
    assert (ipos : 0 < init_depth) by (apply Z.ltb_lt; reflexivity).
    destruct (entry (@GzipCompEntryAU.gzcm_entryAU rc) depth 8 272 AL RNG m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) pre rep owned)
      as (inv & stack & (floor & align & high & low & imglo) & (image & stack_rng) & sep & base_sh & fp & (pos & top) & below & depth_floor & listed).
    set (SP := bv_unsigned sp) in *.
    destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep) as (size_cell & _ & _ & _ & block).
    set (X := GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g).
    assert (own : forall x, X x -> exists b, In b (LB ++ LBL) /\ LibBlkMapA.ab3_addr b <= x < LibBlkMapA.ab3_addr b + LibBlkMapA.ab3_size b).
    { intros x hit. destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
      destruct (GzipDirectMemoryAU.footprint_block _ _ _ _ _ self owned hit) as (b & live & inside).
      exists b. split; [apply in_or_app; right; exact live|exact inside]. }
    assert (arg' : a0 = wa p) by (rewrite <- arg; symmetry; apply GzipCompEntryAU.gzcm_wz_unsignedAU).
    subst a0. rewrite zero in size_cell.
    apply GzErrNullAU.implMDA_prefixEAU. eapply GzipCompEntryAU.gzcm_evtF_wz_spAU.
    eapply (GzCompPfAU.gzc_headAU RNG _ p 0 SP lo m F fc);
      [exact inv|exact stack|exact floor|exact align|exact high|exact low|exact image|exact stack_rng|
       exact pos|exact size_cell|lia|exact base_sh|exact block|exact fp|exact sep| |intros impossible; contradiction].
    intros _ m1 j1 j2 moved mono inv1 stack1 saved0.
    pose proof (rw_cells_merge psegsAUS m1 (SP-272) [] [CB 120 j1; C8 a1; C8 (wa p); CB 32 j2]
      [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] saved0) as saved.
    cbn [app cells_size csize] in saved. lazymatch type of saved with rw_cells _ _ _ (CB _ ?v :: _) => set (junk:=v) in * end.
    pose proof (GzipCompEntryAU.gzcm_chg_of_munchAU m m1 272 lo SP ltac:(lia) moved mono) as changed.
    assert (whole : Frame.stk psegsAUS m1 lo SP).
    { pose proof (Frame.stk_of_rw_cells psegsAUS _ _ _ saved) as aboveframe.
      change (Frame.stk psegsAUS m1 (SP-272) (SP-272+272)) in aboveframe.
      replace (SP-272+272) with SP in aboveframe by ring. eapply Frame.stk_merge; [exact stack1|exact aboveframe|lia]. }
    pose proof (initial_post depth 8 AL RNG m m1 st d LB LBL FK ra sp tp fc lo B X pre changed inv1 whole) as first.
    set (ret := wa GzCompPfAU.GZC_124).
    destruct (GzipErrorDeniedAU.nested_call resv init_depth 8 ipos depth 8 272 AL RNG RNG m m1 st st d d LB LBL FK ra ret sp tp fc lo B X
      room ltac:(lia) eq_refl (Z.le_refl _) ltac:(unfold SP in *; lia) eq_refl pre locale first own eq_refl eq_refl eq_refl stack1)
      as (inner & pinned & current).
    assert (handle1 : GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m1 d LBL p g).
    { split; [exact mode|]. split.
      - eapply GzipCompEntryAU.gzcm_rep_chgAU; first [exact rep|exact owned|exact below|exact changed|
          solve [apply GzLeafKeepAU.gz_defrep_frame_of_keepA; exact GzRepsCKeepAU.gz_defrepCA_keepA]|
          solve [apply GzLeafKeepAU.gz_infrep_frame_of_keepA; exact GzRepsCKeepAU.gz_infrepCA_keepA]|idtac].
        intros b live. apply listed, in_or_app. now right.
      - split; [exact have|]. split; [|exact owned]. split; [exact (conj strict extra)|congruence]. }
    destruct (GzipInitialResult.first_exit_run g ext flush (ZHooksS.gs0 d) (conj strict extra) zero path)
      as (r & g' & gh & init_model & comp_model & avail' & result).
    apply evtF_done. unfold GzWriteSAU.gz_comp_zAU.
    eapply (GzipDirectLiftAU.same_replay (ModelA.amallocD resv) ModelA.afreeD RNG
      (fun hk => GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g) _ d (r,g') (r,g',ext) gh st);
      [exact init_model|exact comp_model| |].
    - eapply (GzipInitializeAU.initialize resv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzipInitNativeA.initialize resv));
        [apply unsigned_lit; pose proof (@ATOP_hi rc); lia|exact handle1|exact zero|exact (allowed zero)|exact (proj1 pinned)|exact inner].
    - intros d2 st2 R ms (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & bs & -> & second & bk & lk & handle2).
      assert (returned := GzipErrorDeniedAU.caller_return resv depth 8 272 init_depth AL RNG R m1 m2 st st2 d d2 LB LBL bs FK ra sp tp fc fc2 lo B X _
        ipos eq_refl ltac:(lia) eq_refl room current second own saved eq_refl).
      destruct returned as [outer saved2].
      assert (total : GzOpenSAU.cpostA (NativeHeap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA
          GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA
          GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA depth sp tp AL RNG LB LBL FK X lo m st2 d2 m2 bs fc2 B R).
      { eapply GzDpostMonoAU.gz_call_post_monoA with (X:=fun a => X a \/ X a); [apply GzCallInstSAU.gzc_apres_monoA| |tauto].
        eapply GzDpostSeqAU.gz_call_post_transA; first [exact first|exact outer|apply GzCallInstSAU.gzc_apres_transA|
          apply GzCallInstSAU.gzc_apres_monoA|apply GzCallInstSAU.gzc_apres_listA]. }
      pose proof handle2 as (_ & rep2 & _ & _ & owned2).
      pose proof rep2 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self2 & _).
      pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & fp0 & _) _].
      destruct (Gz_initKitSAU.gziA_fp_after _ _ _ _ _ _ _ _ _ _ (GzCallInstSAU.gzc_aheap_below_lawA AI) (GzCallInstSAU.gzc_aheap_fp_lawA AI)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ total fp0 below self2) as (fp2 & span & _ & img2 & _).
      assert (frame2 : rng R (SP-272) 272).
      { eapply NativeFrame.rng_fpk; [exact (proj1 (proj1 total))|exact stack_rng|]. apply NativeFrame.zapart_atop; lia. }
      assert (skval : bv_unsigned (wa (SP-272)) = SP-272) by (apply unsigned_lit; pose proof (@ATOP_lo rc); unfold ATOP_MIN in *; lia).
      pose proof (proj1 (proj2 (proj2 (proj1 second)))) as stack2. rewrite skval in stack2.
      destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep2) as (_ & cell_direct & cell_avail & _ & block2).
      assert (retaddr : MState.ret_pc ret = wa GzCompPfAU.GZC_124) by (apply MState.ret_pc_even; first [split; [apply Z.leb_le|apply Z.ltb_lt]; reflexivity|reflexivity]).
      fold ret. rewrite retaddr. eapply (GzCompPfAU.gzc_p124AU R _ p r SP m2); [exact img2|tauto| |].
      all: intros ->.
      2: assert (d1 : gz_direct g' = 1) by (destruct result as [bad|[_ kept]]; congruence).
      2: rewrite d1 in cell_direct; rewrite avail' in cell_avail.
      2: eapply (GzCompPfAU.gzc_p132AU R _ p 1 SP m2); [exact img2|exact pos|exact block2|exact fp2|exact cell_direct|lia|discriminate|].
      2: intros _ z10 z11; eapply (GzCompPfAU.gzc_p164AU R _ p 0 SP m2); [exact img2|exact pos|exact block2|exact fp2|exact cell_avail|lia| |contradiction].
      2: intros _ z10'; eapply GzCompPfAU.gzc_p1804AU; [exact img2|].
      all: eapply (GzCompPfAU.gzc_epiAU R _ SP lo m2 F2 fc2 junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact img2|exact frame2|exact (proj1 (proj2 (proj1 total)))|exact stack2|lia|exact high|exact saved2|].
      all: intros _; apply evtF_done; unfold SP; rewrite GzipCompEntryAU.gzcm_wz_unsignedAU.
      all: unfold GzWriteSAU.gz_c_post_cAU,GzWriteSAU.gz_w_postAU; cbv beta iota; do 18 eexists;
        split; [reflexivity|]; split; [exact total|]; split; [exact bk|]; split; [exact lk|].
      all: split; [apply GzWriteSAU.gz_whandle_whandle_cAU; exact handle2|]; split;
        [split; intros b v gone; congruence|]; split; [intros _; exact handle2|]; split; [lia|]; split;
        [intros q n nonzero; contradiction|intros b bs0 k a gone; congruence].
  Qed.
  Theorem first_direct : compression (@GzipPositiveGuardAU.guarded rc) 8 fresh.
  Proof.
    intros until B. intros [zero direct] args flush_word flush_ok handle bytes external allowed origin locale pre.
    eapply first_exit; first [eassumption|split; [exact zero|now left]].
  Qed.
End Branch.
