(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallAU GzCallInstSAU GzDpostSeqAU
  GzRepsCAU GzLeafStateAU GzLeafKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookExistingAU LookMallocReturnAU GzipOpenReturnAU
  GzipLookInitBuffersAU GzipAvailFrameAU GzLookWalkPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module Seq:=GzDpostSeqAU.
Module A:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module W:=GzLookWalkPfAU. Module Bank:=GzipLookInitBuffersAU.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation k:=Bank.frame_size.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Definition writes p a:=p+148<=a<p+248.

Theorem frame {rc:runConstT} resv D T L R Rx m st d lb lib fk ra sp tp fc lo B sx dx mx fresh fcx self p saved :
  let top:=bv_unsigned sp in let q:=top-k in let child:=wz q in
  k<D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> In self lib ->
  ab3_addr self=p -> 248<=ab3_size self -> Z.of_nat (cells_size saved)=k -> W.glk_st_preAU p m R top lo saved ->
  F.post (D-k) child tp L R lb lib fk (writes p) lo m sx dx mx (fresh++lib) fcx B Rx ->
  W.glk_st_preAU p mx Rx top lo saved /\ F.post D sp tp L R lb lib fk (writes p) lo m sx dx mx (fresh++lib) fcx B Rx.
Proof.
  intros top q child depth pre member begin extent width ([align [_ band]] & (saved0 & _ & _ & geo & _) & apart & _) result.
  pose proof pre as [(heap & _ & _ & _ & _ & _ & _ & _ & page & _) (thread & stack_align & _ & _ & ceiling & _)].
  pose proof (proj1 result) as (fpk & valid & stack & _ & heap' & _).
  destruct (GzipOpenReturnAU.ranges resv k D T L R Rx m st d lb lib fk ra sp tp fc lo B
    ltac:(unfold Bank.frame_size in *;lia) pre fpk) as (room & upper & _ & text & fp). fold top in room,upper,ceiling,stack_align,fp.
  change (ATOP+4096<=lo) in page. pose proof (@ATOP_lo rc).
  assert (qword:bv_unsigned child=q) by (unfold child;apply wa_unsigned;unfold q;lia).
  rewrite qword in stack.
  assert (listed:forall ls,In self ls -> In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb ls fk))
    by (intros;apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (proj2 (proj2 (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap (listed _ member)))) as limit.
  change (ab3_addr self+ab3_size self<=ATOP) in limit.
  assert (region:forall a,q<=a<top -> mx (wa a)=m (wa a) /\ (wview img m (wa a)<>None -> wview img mx (wa a)<>None)).
  { intros a inside;eapply (Seq.gz_call_post_stk_sameA img (A.AHEAP AI) (C.gzc_apresA AI)
      C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
      C.gzc_rt_cellsA C.gzc_glob_shzA (C.gzc_aclientA AI) (C.gzc_apres_clientA AI) (C.gzc_aclient_aboveA AI)
      (D-k) child tp L R Rx lb lib (fresh++lib) fk (writes p) lo B m mx sx dx fcx a result).
    - rewrite qword;lia.
    - lia.
    - unfold q,writes in *;lia.
    - rewrite thread;intros changed;pose proof (C.gzc_xsys_belowA _ changed);unfold q in *;lia. }
  change (rw_cells img m q saved) in saved0.
  assert (saved':rw_cells img mx q saved).
  { eapply GzLeafKeepAU.rw_cells_agree_wkA;[exact saved0| |];intros a inside;rewrite width in inside.
    - apply (proj2 (region a ltac:(unfold q in *;lia))).
    - apply (proj1 (region a ltac:(unfold q in *;lia))). }
  assert (upper_stack:stk img mx q top).
  { replace top with (q+Z.of_nat (cells_size saved)) by (rewrite width;unfold q;ring). exact (stk_of_rw_cells img mx q saved saved'). }
  destruct (LookMallocReturnAU.block _ _ _ _ mx self p heap' (listed _ (in_or_app _ _ _ (or_intror member))) begin extent band align) as [block cover].
  split.
  - split;[exact block|]. split;[exact (conj saved' (conj stack (conj valid (conj geo (conj text fp)))))|exact (conj apart cover)].
  - assert (off:forall a,q<=a<top -> ~writes p (shadow_of a)).
    { intros a inside changed. eapply (C.gzc_aheap_off_shadowA AI _ _ _ _ _ self a heap (listed _ member)).
      - unfold q in *;lia.
      - unfold writes in changed;lia. }
    eapply (Seq.gz_call_post_seqA img AddrAUS.img_lo AddrAUS.img_hi (A.AHEAP AI) (C.gzc_apresA AI)
      C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
      C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun l=>A.aresv_ok l resv) (C.gzc_aclientA AI)
      (C.gzc_aheap_frameA AI) (C.gzc_aheap_below_lawA AI) (C.gzc_apres_stk_lawA AI) C.gzc_rauxv_frameA C.gzc_sched_frameA
      C.gzc_rt_frameA C.gzc_glob_frameA C.gzc_sys_pre_lawA (C.gzc_sys_wrA AI) (C.gzc_errno_wrA AI) (C.gzc_apres_transA AI)
      (C.gzc_apres_monoA AI) (C.gzc_apres_clientA AI) (C.gzc_aclient_stkshA AI) C.gzc_xsys_off_stkshA
      D (D-k) T L R m st d lb lib fk ra sp child tp fc fcx lo B m mx mx (writes p) (writes p) sx dx (fresh++lib) Rx pre).
    all:rewrite ?qword;try fold top;first [exact result|exact valid|exact upper_stack|tauto|apply off|
      solve [unfold q;lia]|solve [unfold q,Bank.frame_size;Z.div_mod_to_equations;lia]|solve [split;[apply wmono_refl|intros;reflexivity]]].
Qed.

Theorem dispatch p h table m R top lo saved s2 s3 s4 s5 s7 s8 s9 s10 s11 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  W.glk_st_preAU p m R top lo saved -> rep m table p h -> GzReadM.gz_rhinv h ->
  evtF img R (fun ms=>ms=LookExistingAU.dispatch h p gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m top)
    (W.glk_msAU (AddrAUS.f_gz_look+676) p s2 s3 s4 s5 s7 s8 s9 s10 s11 link gp tp t0 t1 t2
       (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros ready represented read;eapply evtF_cut.
  - eapply (W.gz_look_init_ret_ok_walkAU s2 s3 s4 s5 s7 s8 s9 s10 s11 link gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p R top).
    destruct ready as (_ & (_ & _ & _ & _ & footprint) & _);exact footprint.
  - intros body ->;eapply LookExistingAU.choose;[exact ready|exact represented|exact read].
Qed.
