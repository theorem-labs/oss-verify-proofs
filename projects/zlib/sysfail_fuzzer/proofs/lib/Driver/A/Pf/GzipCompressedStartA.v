(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzDeflCvSA GzCallInstSA GzRepsCA GzStateA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPfA GzCompPf2A GzCompPf4A GzipCompEntryA GlobalShadowA
  GzCompPf3A GzCompPf5A GzipStreamWindowA GzipDeflateLandingA GzipLoopFinishA GzipFlagStoreA GzipCompressErrorStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDirectLiftA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m ZHooksS GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Entry.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation cpre := (@GzDeflCvSA.cpreA rc (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSA.cpostA rc (Heap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
  #[local] Abbreviation entry := (GzipCompEntryA.gzcm_entryA (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => Heap.aresv_ok L resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    GzCallInstSA.gzc_sys_pre_lawA (GzCallInstSA.gzc_aheap_below_lawA AI) (GzCallInstSA.gzc_aheap_fp_lawA AI)
    GzCallInstSA.gzc_rt_shbase_lawA (GzCallInstSA.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation handle := (GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  #[local] Abbreviation finished := (@GzWriteSA.gz_c_post_cA rc (Heap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).


  Local Ltac boundary := first [exact AInstanceFSA.AI_SA_tp16|exact GlobalShadowA.gs_frame_AI_SA|
      solve [rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity]|
      solve [split; apply Z.leb_le; reflexivity]|apply Z.leb_le; reflexivity|apply Z.ltb_lt; reflexivity|reflexivity].
  #[local] Abbreviation initial_post := (@GzipCompEntryA.gzcm_cpost_chgA rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => Heap.aresv_ok L resv) ltac:(apply GzCallInstSA.gzc_pre_frameA; boundary)
    GzCallInstSA.gzc_sys_pre_lawA GzCallInstSA.gzc_errno_cell_lawA (GzCallInstSA.gzc_aheap_below_lawA AI) (GzCallInstSA.gzc_apres_stk_lawA AI)).

  Definition setup_frame (j1 j2 extra : list byte) (fl : word) (p : Z) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
    GzCompPf2A.gzc_frame56 j1 (wz (p+108)) j2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.

  Definition next_pc g := if gz_finish g =? 0 then GzCompPf2A.GZC_608 else GzCompPf2A.GZC_516.

  Definition started D L R LB LBL FK lo B m st d g p (fl : word) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ms :=
    let SP := bv_unsigned sp in let X := gzfpA (bmapA (DState.d_blocks d) LBL) p g in
    exists m' j1 j2 extra y10 y11 y12,
      cpost D sp tp L R LB LBL FK X lo m st d m' LBL fc B R /\
      GzipCompressErrorStateA.state m d LBL g m' d LBL g p /\
      rw_cells psegsAS m' (SP-288) (setup_frame j1 j2 extra fl p ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) /\
      munch [(SP-288,SP)] m m' /\ wmono psegsAS m m' /\
      ms = GzCompPfA.gzc_ms1 ra SP gp tp t0 t1 t2 s0 (wz (p+136)) p fl y10 y11 y12 a3 a4 a5 a6 a7 s2 s3 s5
        (wz (shadow_of p+13)) s11 t3 t4 t5 t6 F (next_pc g) fc m'.

  Lemma start D T L R LB LBL FK lo B m st d g p fl ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc :
    288 <= D -> gz_size g <> 0 -> gz_direct g = 0 ->
    cpre D T L R m st d LB LBL FK ra sp tp fc lo B -> handle m d LBL p g ->
    evtF psegsAS R (started D L R LB LBL FK lo B m st d g p fl ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) fl a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAS.f_gz_comp) fc None m (seg_rom psegsAS)).
  Proof.
    intros room size direct pre handle0. set (SP := bv_unsigned sp) in *.
    pose proof handle0 as (mode & rep & _ & (((_ & want_hi & want_lo & _ & _ & _ & _ & finish & _ & init) & _) & _) & own).
    destruct (init size) as (size_eq & _).
    destruct (entry D T 288 L R m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) pre rep own)
      as (inv & stack & (low & align & high & upper & _) & (img & extent) & apart & base_sh & fp & (pos & top) & floor & _).
    fold SP in stack,low,align,high,upper,extent,apart.
    destruct (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ rep) as (size_cell & _ & _ & _ & block).
    set (frame := [(SP-288,SP)]).
    assert (state_of : forall m', munch frame m m' -> wmono psegsAS m m' -> GzipCompressErrorStateA.state m d LBL g m' d LBL g p).
    { intros m' changed mono. eapply GzipDeflateLandingA.stack_only with (sp:=SP) (n:=288);
        [exact (proj1 (proj1 pre))|exact handle0|lia|exact changed|exact mono]. }
    apply GzipCompEntryA.gzcm_evtF_wz_spA.
    eapply (GzCompPfA.gzc_headA R _ p (gz_size g) SP lo m F fc);
      [exact inv|exact stack|lia|exact align|exact high|exact upper|exact img|exact extent|lia|exact size_cell|
       clear -size_eq want_hi want_lo; lia|exact base_sh|exact block|exact fp|exact apart|contradiction|].
    intros _ m1 head_j y10 y12 moved1 mono1 inv1 stack1 frame1.
    pose proof (state_of _ moved1 mono1) as [(mode1 & rep1 & _) _].
    destruct (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ rep1) as (_ & direct_cell & _ & _ & block1).
    destruct (GzipFlagStoreA.fields _ _ _ _ _ _ rep1 mode1) as [_ finish_cell].
    rewrite direct in direct_cell.
    eapply (GzCompPfA.gzc_p120A R _ p 0 SP m1 F fc);
      [exact img|exact pos|exact block1|exact fp|exact direct_cell|lia| |contradiction].
    intros _ a0' a1'. eapply (GzCompPf2A.gzc_p484A R _ p (gz_finish g) SP m1 F fc);
      [exact img|exact extent|exact inv1|exact high|exact upper|exact pos|exact block1|exact fp|exact apart|exact frame1|
       exact finish_cell|clear -finish; lia|].
    intros m2 j1 j2 moved2 mono2 inv2 block2 frame2 finish2.
    pose proof (munch_trans _ _ _ _ moved1 moved2) as changed. pose proof (wmono_trans _ _ _ _ mono1 mono2) as mono.
    pose proof (state_of _ changed mono) as state.
    assert (live : Frame.stk psegsAS m2 lo SP).
    { pose proof (Frame.stk_of_rw_cells psegsAS _ _ _ frame2) as top_frame.
      change (Frame.stk psegsAS m2 (SP-288) (SP-288+288)) in top_frame.
      replace (SP-288+288) with SP in top_frame by ring.
      eapply Frame.stk_merge with (mid:=SP-288); [|exact top_frame|lia].
      eapply Frame.stk_transport_disjoint; [exact stack1|exact moved2|exact mono2|].
      cbn [Frame.disjoint_from fst snd]. intuition lia. }
    pose proof (GzipCompEntryA.gzcm_chg_of_munchA m m2 288 lo SP ltac:(lia) changed mono) as effect.
    pose proof (initial_post D T L R m m2 st d LB LBL FK ra sp tp fc lo B (gzfpA (bmapA (DState.d_blocks d) LBL) p g)
      pre effect inv2 live) as post.
    split; intros branch u v w; apply evtF_done; exists m2,j1,j2,(@nil byte),u,v,w.
    all: split; [exact post|]; split; [exact state|]; split; [exact frame2|]; split; [exact changed|]; split; [exact mono|]; unfold next_pc.
    - rewrite branch. reflexivity.
    - now rewrite (proj2 (Z.eqb_neq _ _) branch).
  Qed.
  Lemma idle D T L R LB LBL FK lo B m st d g p ext ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc :
    288 <= D -> gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g = 0 -> gz_reset g <> 0 -> gz_avail_in g = 0 ->
    cpre D T L R m st d LB LBL FK ra sp tp fc lo B -> handle m d LBL p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (GzWriteSA.gz_comp_zA resv g ext 0 d) st
      (finished D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m R g d)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAS.f_gz_comp) fc None m (seg_rom psegsAS)).
  Proof.
    intros room size direct finish0 reset1 empty pre handle0. unfold GzWriteSA.gz_comp_zA.
    eapply GzipDirectLiftA.updated with (r:=(0,g,ext)) (g:=ZHooksS.gs0 d).
    - unfold GzWrite_m.gz_comp_x. rewrite (proj2 (Z.eqb_neq _ _) size).
      cbn -[GzWrite_m.wr_direct GzWrite_m.gz_comp_tail ZHooksS.hooksS ZHooksS.gs0 GzErrorS.gz_error_h GzWrite_m.werr].
      rewrite direct,finish0. unfold GzWrite_m.gz_comp_tail. rewrite (proj2 (Z.eqb_neq _ _) reset1),empty. reflexivity.
    - reflexivity.
    - rewrite ZliftSKitP.zexit_gs0. eapply evtF_cut; [eapply start; eassumption|].
      intros ms (m' & j1 & j2 & extra & y10 & y11 & y12 & post & state & frame & moved & mono & machine).
      unfold next_pc in machine. rewrite finish0 in machine. subst ms.
      set (SP := bv_unsigned sp) in *.
      pose proof handle0 as (_ & rep & _ & _ & own).
      destruct (entry D T 288 L R m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) pre rep own)
        as (_ & _ & (low & _ & high & _ & _) & (img & extent) & _ & _ & fp & (pos & _) & _).
      fold SP in low,high,extent.
      pose proof (proj1 state) as (mode & rep' & _ & (((_ & _ & _ & _ & _ & _ & reset & _) & _) & _) & _).
      destruct (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ rep') as (_ & _ & avail_cell & _ & block).
      destruct (GzipFlagStoreA.fields _ _ _ _ _ _ rep' mode) as [reset_cell _].
      set (cs := setup_frame j1 j2 extra (wz 0) p ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) in frame.
      pose proof (rw_cells_merge psegsAS m' (SP-288) [] (firstn 3 cs) (skipn 3 cs) frame) as saved.
      rewrite empty in avail_cell.
      eapply (GzCompPf4A.gzc_p608A R _ p (gz_reset g) 0 0 SP m' F fc);
        [exact img|exact pos|exact block|exact fp|exact reset_cell|clear -reset; lia|exact avail_cell|lia|lia|contradiction| |intros _ [h|h]; contradiction].
      intros _ _ _ u v. eapply GzCompPfA.gzc_p1708A; [exact img|].
      eapply GzipLoopFinishA.return_code; first [exact img|exact extent|exact low|exact high|exact saved|exact post|reflexivity|exact state].
  Qed.
  Definition field (cs : list cell) (offset : Z) (word : Z) :=
    let i := Z.to_nat ((288-offset)/8) in
    (i < length cs)%nat /\ Z.of_nat (cells_size (firstn i cs)) = 288-offset /\ nth i cs (CB 0 []) = C8 (wz word).

  Definition fields cs p flush :=
    Forall (fun pair => field cs (fst pair) (snd pair))
       [(152,shadow_of p+21);(168,p+168);(144,flush);(192,shadow_of p+5);(184,p+40);
        (208,shadow_of p+7);(200,p+56);(128,p+28);(120,shadow_of p+9);(112,p+76);(160,p);(232,p+108);(176,SHB);(224,shadow_of p+13);(216,shadow_of p+13);(248,p+104)].

  Lemma read_field m SP cs off value :
    field cs off value -> rw_cells psegsAS m (SP-288) cs -> rw_cells psegsAS m (SP-off) [C8 (wz value)].
  Proof.
    intros (bound & width & word) frame.
    pose proof (GzipCompEntryA.gzcm_cells_nthA psegsAS m (SP-288) cs _ frame bound) as cell_at.
    rewrite width,word in cell_at. replace (SP-off) with (SP-288+(288-off)) by ring. exact cell_at.
  Qed.

  Definition head ra sp gp tp t0 t1 t2 p ao flush a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F fc m :=
    GzCompPfA.gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p+20)) (wz (p+136)) (wz ao) a1 a2 a3 a4 a5 a6 a7
       (wz (shadow_of p+1)) (wz (shadow_of p+3)) (wz (2^31)) scratch (wz (shadow_of p+21)) (wz (p+160))
       (wz (2^31-1)) (wz (p+8)) (wz flush) (wz (p+168)) t3 t4 t5 t6 F GzCompPf3A.GZC_912 fc m.

  Definition structure first last p flush ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
    Z.of_nat (cells_size first) = 152 /\
    forall w, Z.of_nat (cells_size (first ++ C8 w :: last)) = 288 /\
      GzipLoopFinishA.frame_shape (first ++ C8 w :: last) p ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 /\
      fields (first ++ C8 w :: last) p flush.

  Definition layout first last p flush ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
    let valid := fun f => structure f last p flush ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 in
    valid first /\ exists before old tail, first = before ++ old :: tail /\
      ((exists bytes, old = CB 8 bytes) \/ (exists v, old = C8 v)) /\ Z.of_nat (cells_size before) = 48 /\
      forall v, valid (before ++ C8 v :: tail).

  Definition prepared D L R LB LBL FK lo B m st d g p flush ra sp gp tp
      t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a7 t3 t4 t5 t6 F fc ms :=
    let SP := bv_unsigned sp in let X := gzfpA (bmapA (DState.d_blocks d) LBL) p g in
    exists m2 first last a1 a2 a3 a4 a5 a6 scratch,
      cpost D sp tp L R LB LBL FK X lo m st d m2 LBL fc B R /\
      GzipCompressErrorStateA.state m d LBL g m2 d LBL g p /\
      rw_cells psegsAS m2 (SP-288) (first ++ C8 (wz 0) :: last) /\
      munch [(SP-288,SP)] m m2 /\ wmono psegsAS m m2 /\
      layout first last p flush ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 /\
      ms = head ra SP gp tp t0 t1 t2 p (gz_avail_out g) flush a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F fc m2.

  Lemma enter_loop D T L R LB LBL FK lo B m st d g p flush ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc :
    288 <= D -> gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g = 0 -> gz_reset g = 0 ->
    0 <= gz_avail_in g < 2^31 -> 0 <= flush <= 5 ->
    cpre D T L R m st d LB LBL FK ra sp tp fc lo B -> handle m d LBL p g ->
    evtF psegsAS R (prepared D L R LB LBL FK lo B m st d g p flush ra sp gp tp
      t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a7 t3 t4 t5 t6 F fc)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAS.f_gz_comp) fc None m (seg_rom psegsAS)).
  Proof.
    intros room size direct finish0 reset0 in_bound flags pre handle0.
    eapply evtF_cut; [eapply start; eassumption|].
    intros ms (m1 & ja & jb & extra & u & v & w & post1 & state1 & frame1 & moved1 & mono1 & machine).
    unfold next_pc in machine. rewrite finish0 in machine. subst ms.
    set (SP := bv_unsigned sp) in *.
    pose proof handle0 as (_ & rep & _ & _ & own).
    destruct (entry D T 288 L R m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) pre rep own)
      as (inv & stack & (low & _ & high & upper & _) & (img & extent) & apart & _ & fp & (pos & _) & floor & _).
    fold SP in stack,low,high,upper,extent,apart.
    pose proof (proj1 state1) as (mode & rep1 & _).
    destruct (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ rep1) as (_ & _ & avail_cell & _ & block).
    destruct (GzipFlagStoreA.fields _ _ _ _ _ _ rep1 mode) as [reset_cell _].
    destruct (GzipStreamWindowA.buffers _ _ m1 d LB LBL p g (proj1 state1) size direct)
      as (z & ds & b & bs & k & q & source & tail & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ao_bound & cursors & _).
    destruct cursors as (_ & _ & _ & ao_cell).
    replace (p+136+AddrAS.o_z_stream__avail_out) with (p+168) in ao_cell by ring.
    rewrite reset0 in reset_cell.
    eapply (GzCompPf4A.gzc_p608A R _ p 0 (gz_avail_in g) flush SP m1 F fc);
      [exact img|exact pos|exact block|exact fp|exact reset_cell|lia|exact avail_cell|exact in_bound|exact flags| |contradiction|contradiction].
    intros _ y10.
    eapply (GzCompPf5A.gzc_p688A R _ p (gz_avail_out g) SP m1 F fc);
      [exact img|exact extent|exact (proj1 (proj2 (proj1 post1)))|exact high|exact upper|exact pos|exact block|exact fp|
       exact apart|exact frame1|exact ao_cell|exact ao_bound|].
    intros m2. intros until 1. intros mono2 live2 block2 frame2 out2.
    match goal with h : munch _ m1 m2 |- _ => pose proof (munch_trans _ _ _ _ moved1 h) as changed end.
    pose proof (wmono_trans _ _ _ _ mono1 mono2) as mono.
    assert (state : GzipCompressErrorStateA.state m d LBL g m2 d LBL g p).
    { eapply GzipDeflateLandingA.stack_only with (sp:=SP) (n:=288);
        [exact (proj1 (proj1 pre))|exact handle0|lia|exact changed|exact mono]. }
    assert (live : Frame.stk psegsAS m2 lo SP).
    { eapply Frame.stk_merge with (mid:=SP-288); [| |lia].
      - eapply Frame.stk_transport_disjoint; [eapply (proj1 (Frame.stk_split _ _ lo (SP-288) SP stack ltac:(lia)))|exact changed|exact mono|].
        cbn [Frame.disjoint_from fst snd]; intuition lia.
      - pose proof (Frame.stk_of_rw_cells psegsAS _ _ _ frame2) as fr.
        change (Frame.stk psegsAS m2 (SP-288) (SP-288+288)) in fr. replace (SP-288+288) with SP in fr by ring. exact fr. }
    pose proof (GzipCompEntryA.gzcm_chg_of_munchA m m2 288 lo SP ltac:(lia) changed mono) as effect.
    pose proof (initial_post D T L R m m2 st d LB LBL FK ra sp tp fc lo B (gzfpA (bmapA (DState.d_blocks d) LBL) p g)
      pre effect live2 live) as post2.
    apply evtF_done. lazymatch type of frame2 with rw_cells _ _ _ ?cs =>
      exists m2,(firstn 19 cs),(skipn 20 cs) end. do 7 eexists.
    split; [exact post2|]. split; [exact state|]. split; [exact frame2|]. split; [exact changed|]. split; [exact mono|].
    split; [|reflexivity]. unfold layout.
    Ltac structural n :=
      unfold structure; split; [reflexivity|]; intro; split; [reflexivity|]; split;
      [unfold GzipLoopFinishA.frame_shape; split;
        [lazymatch goal with |- exists _, ?all = _ /\ _ => exists (firstn n all); split; reflexivity end|
         repeat split; first [reflexivity|apply Nat.ltb_lt; reflexivity]]|
       unfold fields; repeat constructor; first [reflexivity|apply Nat.ltb_lt; reflexivity]].
    split; [structural 23%nat|].
    lazymatch type of frame2 with rw_cells _ _ _ ?raw =>
      exists (firstn 6 raw),(nth 6 raw (CB 0 [])),(skipn 7 (firstn 19 raw)) end.
    split; [reflexivity|]. split; [first [left; eexists; reflexivity|right; eexists; reflexivity]|].
    split; [reflexivity|]. intros new_word. structural 23%nat.
  Qed.
End Entry.
