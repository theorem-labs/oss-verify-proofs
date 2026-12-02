(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA GzipOutputState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPfA GzCompPf3A GzCompPf6A
  GzipCompEntryA GzipCompressedStartA GzipDirectStartA GzipStreamWindowA.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition after path ra sp gp tp t0 t1 t2 p xn nout flush a0 a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F fc m :=
  let r := match path with Send => wz GzCompPf6A.GZC_972 | _ => ra end in
  let value := match path with Send => wz (bv_unsigned tp-164) | _ => a0 end in
  let pc := match path with Call => GzCompPf3A.GZC_1272 | Drained => GzCompPf6A.GZC_1168 | Send => GzCompPf6A.GZC_972 end in
  GzCompPfA.gzc_any r sp gp tp t0 t1 t2 (wz (shadow_of p+20)) (wz (p+136)) value a1 a2 a3 a4 a5 a6 a7
        (wz (shadow_of p+1)) (wz (shadow_of p+3)) (wz (2^31))
        (match path with Call => scratch | _ => wz xn end) (match path with Call => wz (shadow_of p+21) | _ => wz nout end)
        (wz (p+160)) (wz (2^31-1)) (wz (p+8)) (wz flush) (wz (p+168)) t3 t4 t5 t6 F pc fc m.

Section Head.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation handle := (GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

  Definition routed (d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) lbl g p ret ra SP gp tp t0 t1 t2 flush a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F fc m ms :=
    exists b bs k q u v,
      gz_out g = Some (b,bs) /\ bmapA (DState.d_blocks d) lbl b = Some k /\ gz_next_out g = GpBuf q /\
      ms = after (choose (gz_avail_out g) flush ret (gz_next g) q) ra SP gp tp t0 t1 t2 p
           (ab3_addr k+gz_next g) (ab3_addr k+q) flush u v a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F fc m.

  Lemma route L R st lb lbl fk m d g p ret ra SP gp tp t0 t1 t2 flush a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F fc first last :
    Heap.AHEAP AI L R st (GzCallA.gz_blocksA lb lbl fk) m -> handle m d lbl p g ->
    gz_size g <> 0 -> gz_direct g = 0 -> 0 <= flush <= 5 -> -2^31 <= ret < 2^31 ->
    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> rng R (SP-288) 288 -> gz_fpA R p -> 0 < p ->
    rw_cells psegsAS m (SP-288) (first ++ C8 (wz ret) :: last) -> Z.of_nat (cells_size first) = 152 ->
    evtF psegsAS R (routed d lbl g p ret ra SP gp tp t0 t1 t2 flush a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F fc m)
      (GzipCompressedStartA.head ra SP gp tp t0 t1 t2 p (gz_avail_out g) flush a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F fc m).
  Proof.
    intros heap h size direct flags signed img extent fp pos frame slot.
    destruct (GzipStreamWindowA.buffers _ _ m d lb lbl p g h size direct)
      as (z & ds & b & bs & k & q & src & tail & stream & _ & _ & _ & output & mapped & member & next & start & cap & bound & _ & ao_bound & cursors & c8 & _).
    destruct cursors as (_ & _ & c160 & _).
    replace (p+136+AddrAS.o_z_stream__next_out) with (p+160) in c160 by ring.
    destruct (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ (proj1 (proj2 h))) as (_ & _ & _ & _ & block).
    assert (listed : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lbl fk)).
    { apply in_or_app; left; apply in_map; apply in_or_app; now right. }
    pose proof (GzCallInstSA.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap listed) as limits.
    change (0 <= ab3_addr k /\ 0 <= ab3_size k /\ ab3_addr k+ab3_size k <= ATOP) in limits.
    pose proof (@ATOP_hi rc) as atop.
    destruct (GzipCompEntryA.gzcm_cells_splitA psegsAS _ _ first _ last frame) as (_ & saved & _).
    rewrite slot in saved. replace (SP-288+152) with (SP-136) in saved by ring.
    unfold GzipCompressedStartA.head.
    eapply (GzCompPf6A.gzc_p912A R _ p (gz_avail_out g) flush ret (ab3_addr k+q) (ab3_addr k+gz_next g) SP m F fc);
      [exact img|eapply rng_sub; [exact extent|lia|lia]|exact pos|exact block|exact fp|exact saved|exact signed|
       exact c160|clear -start cap bound limits atop; lia|exact c8|clear -start cap bound limits atop; lia|exact ao_bound|exact flags| | |].
    - intros nz cond u v. apply evtF_done. exists b,bs,k,q,u,v.
      split; [exact output|]. split; [exact mapped|]. split; [exact next|].
      unfold choose. now rewrite (skip _ _ _ nz cond).
    - intros cond drained u v. apply evtF_done. exists b,bs,k,q,u,v.
      split; [exact output|]. split; [exact mapped|]. split; [exact next|].
      unfold choose. rewrite (pending _ _ _ cond),(proj2 (Z.ltb_ge (gz_next g) q) ltac:(clear -drained; lia)). reflexivity.
    - intros cond remaining u v. unfold GzCompPfA.gzc_any.
      eapply GzipDirectStartA.errno_return with (R:=GzCompPf6A.GZC_972);
        [reflexivity|unfold GzCompPf6A.GZC_972; lia|reflexivity|exact img|].
      apply evtF_done. exists b,bs,k,q,u,v.
      split; [exact output|]. split; [exact mapped|]. split; [exact next|].
      unfold choose. rewrite (pending _ _ _ cond),(proj2 (Z.ltb_lt (gz_next g) q) ltac:(clear -remaining; lia)).
      replace (bv_unsigned tp + -164) with (bv_unsigned tp - 164) by ring. reflexivity.
  Qed.
End Head.
