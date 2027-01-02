(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWrite_m ZHooksS GzipOutputState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP ZliftSKitP.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLoopFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzDeflCvSA GzCallInstSA GzRepsCA GzWriteSA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDirectInputA GzipWriteDispatchA GzipLoopRoundA GzipLoopSourceA GzipOutputWriteA GzipCompressedStartA GzipRuntimePinA.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeLayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).



Section Traversal.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation cpre := (@GzDeflCvSA.cpreA rc (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation handle := (GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).


  #[local] Abbreviation finished := (@GzWriteSA.gz_c_post_cA rc (Heap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

  #[local] Abbreviation ds := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
  Variables D T lo B p flush : Z.
  Variables (L : NativeLayout.alayout) (R : footprint) (LB LBL : list (AsanCtrl.aptr*Z*Z)) (FK : list NativeLayout.ablock).
  Variables (m0 : word -> option byte) (st : ModelA.PStateA) (d0 : ds) (g0 : gzst).
  Variables caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word.
  Variable fc0 : bv 32.
  Let source := GzipLoopSourceA.baseline L R m0 d0 LB LBL FK sp tp p g0.
  Let result := finished D caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m0 R g0 d0.
  Hypothesis fits : GzipOutputWriteA.needed <= D.
  Hypothesis flags : 0 <= flush <= 5.
  Hypothesis pre : cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B.
  Hypothesis pin : GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp.
  Hypothesis original : handle m0 d0 LBL p g0.
  Section Iteration.
  Variable last : list cell.
  Let shape first := GzipCompressedStartA.layout first last p flush caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
  Let loop := GzipLoopRoundA.loop D L R LB LBL FK lo B m0 st d0 g0 p.
  Let returned := GzipLoopRoundA.returned D L R LB LBL FK lo B m0 st d0 g0 p.

  Definition ending co h tail d1 ms :=
    match co with
    | GzWrite_m.CoOk =>
        result ((0,if flush =? 4 then gz_set_reset 1 h else h,tail),d1) st R ms
    | GzWrite_m.CoCorrupt =>
        exists start ext made first, shape first /\ source h tail /\
          GzWrite_m.defl_step start ext flush=(h,tail,-2,made) /\
          returned d1 start ext flush sp gp tp first last ms
    | GzWrite_m.CoWrite r =>
        exists m fc first F, shape first /\ -2^31 <= r < 2^31 /\
          rw_cells psegsAS m (bv_unsigned sp-288) (first ++ C8 (wz r) :: last) /\
          GzipWriteDispatchA.error_site D lo B p L R LB LBL FK m0 st d0 g0 tail sp gp tp F h d1 m fc ms
    end.

  Definition completed fuel g ext ret (d : ds) ms :=
    exists co h tail d1,
      GzWrite_m.dloop (ZHooksS.hooksS ZHooksD.G0) fuel g ext flush ret (ZHooksS.gs0 d) =
        Prog.MRet ((co,h,tail),ZHooksS.gs0 d1) /\
      d1=ZliftSKitP.zexit (ZHooksS.gs0 d1) d0 /\ ending co h tail d1 ms.

  Lemma traverse fuel : forall g ext ret d first ms,
    GzCompModelL.comp_fl_endsx flush fuel g ext=true ->
    gz_size g <> 0 -> gz_direct g=0 -> -2^31 <= ret < 2^31 ->
    d=ZliftSKitP.zexit (ZHooksS.gs0 d) d0 -> source g ext -> shape first ->
    loop d g flush ret first last sp gp tp ms ->
    evtF psegsAS R (completed fuel g ext ret d) ms.
  Proof.
    induction fuel as [|f ih]; intros g ext ret d first ms ends sz dir signed ex src layout state.
    - discriminate ends.
    - destruct state as (m & fc & ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & scratch & t3 & t4 & t5 & t6 & F & point & frame & ->).
      eapply evtF_cut.
      + exact (GzipWriteDispatchA.step resv D T lo B p flush ret L R LB LBL FK m0 st d0 d g0 g ext
          caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 last F fits flags signed pre pin original sz dir ex src
          m fc first ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 point layout frame).
      + intros ms [(h & d1 & first1 & wr & ex1 & layout1 & src1 & landed)|
                   (h & d1 & m1 & fc1 & first1 & wr & ex1 & layout1 & frame1 & failure)].
        * pose proof (GzipWriteDispatchA.model flush ret d g ext f true h d1 wr) as model.
          unfold GzCompModelL.dl_defl in model.
          destruct (GzWrite_m.defl_step (GzCompModelL.comp_g2 h) ext flush) as [[[next tail] code] made] eqn:step.
          change GzWrite_m.ZW_STREAM_ERROR with (-2) in model.
          destruct (code =? -2) eqn:corrupt.
          -- apply Z.eqb_eq in corrupt. subst code. apply evtF_done.
             exists GzWrite_m.CoCorrupt,next,tail,d1. split; [exact model|]. split; [exact ex1|].
             exists (GzCompModelL.comp_g2 h),ext,made,first1. exact (conj layout1 (conj src1 (conj step landed))).
          -- apply Z.eqb_neq in corrupt. destruct (made =? 0) eqn:stop.
             ++ apply Z.eqb_eq in stop. subst made.
                assert (room : 288 <= D).
                { pose proof fits. assert (288 <= GzipOutputWriteA.needed) by (apply Z.leb_le; reflexivity). lia. }
                eapply evtF_cut.
                ** eapply (GzipLoopRoundA.finish resv D T); first [exact room|exact flags|exact pre|exact pin|exact original|
                     exact step|exact corrupt|exact (proj1 (proj2 (proj2 (proj1 layout1) (wz code))))|exact landed].
                ** intros ms1 back. apply evtF_done. exists GzWrite_m.CoOk,next,tail,d1. exact (conj model (conj ex1 back)).
             ++ apply Z.eqb_neq in stop.
                assert (form : g=h \/ exists n, h=gz_set_next n (gz_set_again 0 g)).
                { unfold GzipWriteDispatchA.written in wr.
                  destruct (GzipOutputState.need (gz_avail_out g) flush ret).
                  - destruct (GzipLoopFuel.write_form _ _ _ _ _ _ wr) as [->|changed]; [now left|now right].
                  - now destruct wr as (_ & -> & _); left. }
                pose proof (GzipLoopFuel.remaining _ _ _ _ _ _ _ _ _ form ends step corrupt stop) as smaller.
                destruct (GzipLoopFuel.next_fields _ _ _ _ _ _ _ _ form step) as [size_next dir_next].
                assert (code_range : -2^31 <= code < 2^31).
                { unfold GzipLoopRoundA.returned in landed. rewrite step in landed.
                  destruct landed as (? & ? & ? & _ & _ & _ & range & _). exact range. }
                pose proof (GzipLoopRoundA.again _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ step corrupt stop landed) as again.
                eapply evtF_cut; [eapply (ih next tail code d1 first1 ms); first [exact smaller|congruence|exact code_range|
                   exact ex1|exact src1|exact layout1|exact again]|].
                intros ms1 (co & h1 & tail1 & d2 & nested & ex2 & terminal).
                apply evtF_done. exists co,h1,tail1,d2. rewrite model. exact (conj nested (conj ex2 terminal)).
        * apply evtF_done. exists (GzWrite_m.CoWrite ret),h,ext,d1.
          split; [exact (GzipWriteDispatchA.model flush ret d g ext f false h d1 wr)|]. split; [exact ex1|].
          exists m1,fc1,first1,F. exact (conj layout1 (conj signed (conj frame1 failure))).
  Qed.
  End Iteration.

  Lemma input_facts ext :
    gz_size g0<>0 -> source g0 ext ->
    0 <= gz_avail_in g0 < 2^31 /\
    length (GzWrite_m.in_src g0 ext)=Z.to_nat (gz_avail_in g0) /\
    GzWrite_m.byte_list (GzWrite_m.in_src g0 ext).
  Proof.
    intros sz src. pose proof (proj1 (proj2 original)) as rep.
    destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
      _ & _ & _ & _ & _ & _ & range & _).
    assert (u32 : gz_u32 (gz_avail_in g0)).
    { unfold gz_ranges in range. tauto. }
    unfold gz_u32 in u32.
    destruct (Z.eq_dec (gz_avail_in g0) 0) as [empty|nz].
    - unfold GzWrite_m.in_src,GzWrite_m.zfirst. rewrite empty. destruct (gz_next_in g0); cbn; repeat split; try lia; constructor.
    - assert (positive : 0 < gz_avail_in g0) by lia.
      destruct (gz_next_in g0) as [q|a] eqn:ptr.
      + destruct (GzipDirectInputA.internal_input _ _ _ _ _ _ g0 q ext original sz ptr positive)
          as (? & ? & ? & _ & _ & _ & _ & _ & bound & _ & len & bytes & _).
        exact (conj (conj (proj1 u32) bound) (conj len bytes)).
      + destruct (src _ ptr positive) as [(_ & bound & enough & bytes & _) _].
        split; [lia|]. unfold GzWrite_m.in_src,GzWrite_m.zfirst. rewrite ptr. split.
        * rewrite length_firstn. lia.
        * apply GzCompModelL.forall_firstn_keep. exact bytes.
  Qed.

  Lemma from_entry ext t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F :
    gz_size g0<>0 -> gz_direct g0=0 -> gz_finish g0=0 -> gz_reset g0=0 -> source g0 ext ->
    evtF psegsAS R (fun ms => exists last, completed last (GzWrite_m.dfuel g0) g0 ext 0 d0 ms)
      (MS (mkR caller sp gp tp t0 t1 t2 s0 s1 (wz p) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAS.f_gz_comp) fc0 None m0 (seg_rom psegsAS)).
  Proof.
    intros sz dir finish0 reset src.
    destruct (input_facts ext sz src) as (bounds & len & bytes).
    pose proof (proj1 (proj1 (proj2 (proj2 (proj2 original))))) as well.
    assert (ends : GzCompModelL.comp_fl_endsx flush (GzWrite_m.dfuel g0) g0 ext=true).
    { eapply GzipLoopFuel.initial; first [exact flags|exact well|exact sz|exact dir|lia|exact reset|exact len|exact bytes]. }
    assert (room : 288 <= D).
    { pose proof fits. assert (288 <= GzipOutputWriteA.needed) by (apply Z.leb_le; reflexivity). lia. }
    eapply evtF_cut; [eapply GzipCompressedStartA.enter_loop; eassumption|].
    intros ms (m & first & last & x1 & x2 & x3 & x4 & x5 & x6 & scratch & post & saved & frame & _ & _ & layout & machine).
    eapply evtF_cut.
    - eapply (traverse last (GzWrite_m.dfuel g0) g0 ext 0 d0 first); first
        [exact ends|exact sz|exact dir|lia|symmetry; apply ZliftSKitP.zexit_gs0|exact src|exact layout|idtac].
      exists m,fc0,caller,t0,t1,t2,x1,x2,x3,x4,x5,x6,a7,scratch,t3,t4,t5,t6,F.
      split; [|exact (conj frame machine)]. split; [exact post|]. split; [exact saved|]. repeat split; reflexivity.
    - intros ms1 done. apply evtF_done. now exists last.
  Qed.
End Traversal.
