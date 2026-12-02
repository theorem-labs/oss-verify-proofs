(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipOutputState GzCompModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzDeflCvSAU GzCallInstSAU GzRepsCAU GzWriteSAU
  GzDpostSeqAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU GzCompPf4AU GzipLoopRoundAU GzipLoopHeadAU
  GzipCompEntryAU GzipCompressedStartAU GzipStreamWindowAU GzipOutputHandleAU GzipCompressErrorStateAU GzipRuntimePinAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition at_test ra SP gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 scratch other old0 old1 t3 t4 t5 t6 F fc m :=
  GzCompPfAU.gzc_any ra SP gp tp t0 t1 t2 (wz (shadow_of p+1)) (wz (p+136)) a0 a1 a2 a3 a4 a5 a6 a7
        (wz (2^31)) (wz SHB) scratch other (wz (shadow_of p+3)) (wz (shadow_of p+20))
        (wz (p+8)) (wz (p+160)) old0 old1 t3 t4 t5 t6 F GzCompPf4AU.GZC_1272 fc m.
Definition stores p := [(p+8,p+16);(p+160,p+168);(p+168,p+172)].

Section Reuse.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation cpre := (@GzDeflCvSAU.cpreA rc (Heap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSAU.cpostA rc (Heap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
  #[local] Abbreviation entry := (GzipCompEntryAU.gzcm_entryAU (Heap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => Heap.aresv_ok L resv) GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
    GzCallInstSAU.gzc_sys_pre_lawA (GzCallInstSAU.gzc_aheap_below_lawA AI) (GzCallInstSAU.gzc_aheap_fp_lawA AI)
    GzCallInstSAU.gzc_rt_shbase_lawA (GzCallInstSAU.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation handle := (GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

  #[local] Abbreviation point := GzipLoopRoundAU.checkpoint.
  Definition ready D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g cfg frame flush
      ra gp t0 t1 t2 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F ms :=
    exists m1 u v,
      point D sp tp L R LB LBL FK lo B m0 st d0 g0 p m1 d (GzCompModelL.comp_g2 g) cfg /\
      rw_cells psegsAUS m1 (bv_unsigned sp-272) frame /\ munch (stores p) m m1 /\ wmono psegsAUS m m1 /\
      ms = GzipLoopHeadAU.after GzipOutputState.Call ra (bv_unsigned sp) gp tp t0 t1 t2 p 0 0 flush u v a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F cfg m1.

  Lemma run D T sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc0 fc cs flush
      caller ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 scratch other old0 old1 t3 t4 t5 t6 F :
    let SP := bv_unsigned sp in
    272 <= D -> gz_size g <> 0 -> gz_direct g = 0 ->
    cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B -> GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m0 tp ->
    handle m0 d0 LBL p g0 -> point D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    rw_cells psegsAUS m (SP-272) cs -> Z.of_nat (cells_size cs) = 272 -> GzipCompressedStartAU.fields cs p flush ->
    evtF psegsAUS R (ready D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc cs flush
      ra gp t0 t1 t2 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F)
      (at_test ra SP gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 scratch other old0 old1 t3 t4 t5 t6 F fc m).
  Proof.
    intros SP room size direct pre pin h0 point0 frame width slots.
    pose proof h0 as (_ & rep0 & _ & _ & owned0).
    destruct (entry D T 272 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(lia) pre rep0 owned0)
      as (_ & _ & (low & _ & high & _ & _) & (img & extent) & apart & _ & fp & (pos & top) & floor & _).
    fold SP in low,high,extent,apart.
    pose proof point0 as (before & saved & sched & cfg & alloc & blocks & size0 & self0 & ids0).
    pose proof (proj1 saved) as h.
    destruct (GzipStreamWindowAU.buffers _ _ m d LB LBL p g h size direct)
      as (z & ds & b & os & k & q & src & tail & stream & _ & _ & _ & output & mapped & _ & next & _ & _ & _ & _ & ao_bound & cursors & c8 & _).
    destruct cursors as (_ & _ & c160 & c168).
    replace (p+136+AddrAUS.o_z_stream__next_out) with (p+160) in c160 by ring.
    replace (p+136+AddrAUS.o_z_stream__avail_out) with (p+168) in c168 by ring.
    destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ (proj1 (proj2 h))) as (c40 & _ & _ & _ & block).
    destruct (GzipOutputHandleAU.output_pointer _ _ _ _ _ _ _ _ h size output mapped) as [c56 size_bound].
    unfold GzipCompressedStartAU.fields in slots. rewrite Forall_forall in slots.
    Ltac load_slot sp cs slots fr := lazymatch goal with
      | |- rw_cells _ _ (sp-?off) [C8 (wz ?v)] =>
        exact (GzipCompressedStartAU.read_field _ sp cs off v (slots (off,v) ltac:(cbn [In]; tauto)) fr)
      end.
    unfold at_test.
    eapply (GzCompPf4AU.gzc_p1272AU R _ p (gz_avail_out g) (gz_size g) (ab3_addr k) SP m F fc (wz flush));
      [exact img|exact extent|exact (proj1 (proj2 (proj1 before)))|exact pos|exact block|exact fp|exact apart|
       load_slot SP cs slots frame|load_slot SP cs slots frame|load_slot SP cs slots frame|
       load_slot SP cs slots frame|load_slot SP cs slots frame|load_slot SP cs slots frame|load_slot SP cs slots frame|
       exact c168|exact ao_bound|exact c40|clear -size_bound; lia|exact c56|exact c160|exact c8| |].
    - intros avail u. apply evtF_done. exists m,u,a1.
      unfold GzCompModelL.comp_g2. rewrite (proj2 (Z.eqb_neq _ _) avail).
      split; [exact point0|]. split; [exact frame|]. split; [apply munch_refl|]. split; [apply wmono_refl|reflexivity].
    - intros empty m1 v changed mono inv1 block1 f168 _ _ f160 f8. apply evtF_done. exists m1,(wz (ab3_addr k)),v.
      unfold GzCompModelL.comp_g2. rewrite empty,Z.eqb_refl.
      pose proof (proj1 (proj2 (proj2 (proj1 before)))) as stack.
      assert (live : Frame.stk psegsAUS m1 lo SP).
      { eapply Frame.stk_transport_disjoint; [exact stack|exact changed|exact mono|].
        cbn [Frame.disjoint_from fst snd]; intuition lia. }
      assert (frame1 : rw_cells psegsAUS m1 (SP-272) cs).
      { eapply Frame.rw_cells_transport; [exact frame|exact changed|exact mono|].
        cbn [Frame.disjoint_from fst snd]. rewrite width. intuition lia. }
      set (X := gzfpA (bmapA (DState.d_blocks d0) LBL) p g0).
      assert (own : forall a, X a -> exists k, In k (LB++LBL) /\ ab3_addr k <= a < ab3_addr k+ab3_size k).
      { intros a hit. exact (proj2 (GzipOutputHandleAU.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) h0 hit)). }
      destruct rep0 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (self & found & addr & span) & _).
      assert (listed : In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA LB LBL FK)).
      { apply in_or_app; left; apply in_map; apply in_or_app; right; eapply bmapA_In; exact found. }
      assert (windows : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) lo SP X (stores p)).
      { unfold stores,GzDpostSeqAU.gz_wfx_okA. repeat match goal with |- Forall _ (_ :: _) => apply Forall_cons | |- Forall _ [] => constructor end.
        all: right; split.
        all: first [exists self; split; [exact listed|cbn [fst snd]; clear -addr span; lia]|
          intros a inside; left; cbn [fst snd] in inside; lia]. }
      pose proof (GzipErrorDeniedAU.stores_after resv D T L R R m0 m m1 st st d0 d LB LBL LBL FK caller sp tp fc0 fc lo B X (stores p)
        pre pin before own sched cfg alloc ltac:(lia) ltac:(lia) changed mono windows inv1 live) as post1.
      pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 before)))))) as heap.
      pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post1)))))) as heap1.
      pose proof (GzipOutputHandleAU.reuse L R _ L R _ LB LBL FK m m1 d g p b os k q z ds
        heap heap1 h size direct stream next output mapped changed mono f8 f160 f168) as rebuilt.
      split; [|split; [exact frame1|]; split; [exact changed|]; split; [exact mono|reflexivity]].
      split; [exact post1|]. split; [eapply GzipCompressErrorStateAU.compose; [exact saved|exact rebuilt|exact size0]|].
      exact (conj sched (conj cfg (conj alloc (conj blocks (conj size0 (conj self0 ids0)))))).
  Qed.
End Reuse.
