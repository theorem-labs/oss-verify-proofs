(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzCallAU GzDpostSeqAU GzRepsCAU GzLeafStateAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchGzipIssueAU GzipFetchLoopPublicAU GzipFetchLayoutAU
  GzipFetchLoopSetupAU GzipReadFrameAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module Loop:=GzipFetchLoopSetupAU. Module Issue:=GzipFetchGzipIssueAU.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation handle:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation pin:=(GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU).
Definition frame_size:Z:=192.
Lemma push_to {rc:runConstT} resv T child site D L R m st d lb lib fk ra sp tp fc lo B :
  let q:=bv_unsigned sp-frame_size in bv_unsigned site mod 2=0 -> child<=T -> frame_size<D ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  F.pre resv (D-frame_size) child L R m st d lb lib fk site (wz q) tp fc lo B.
Proof.
  intros q aligned budget depth pre0. pose proof pre0 as [(_ & _ & _ & _ & _ & sys & _ & _ & _ & valid & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room).
  eapply (GzDpostSeqAU.gz_call_pre_pushA image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA
      C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
      (fun l=>AMalloc_iface.aresv_ok l resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA
      D T (D-frame_size) child L R m m st d lb lib fk ra site sp tp fc q lo B).
  - exact pre0.
  - lia.
  - unfold q;lia.
  - unfold q,frame_size;lia.
  - unfold q;lia.
  - unfold q;replace (bv_unsigned sp-(bv_unsigned sp-frame_size)) with frame_size by ring;reflexivity.
  - exact budget.
  - exact aligned.
  - split;[apply wmono_refl|reflexivity].
  - exact valid.
  - exact (proj1 (stk_split image m lo q (bv_unsigned sp) stack ltac:(unfold q,frame_size in *;lia))).
Qed.
Lemma push_at {rc:runConstT} resv T D L R m st d lb lib fk ra sp tp fc lo B :
  let q:=bv_unsigned sp-frame_size in GzReadPW2.GZDECOMP_TICKS_W<=T -> frame_size<D ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  F.pre resv (D-frame_size) GzReadPW2.GZDECOMP_TICKS_W L R m st d lb lib fk Issue.link (wz q) tp fc lo B.
Proof. apply push_to;reflexivity. Qed.

Theorem call {rc:runConstT} {A:Type} resv (area:Z->Prop) (inside:forall a,area a -> 0<=a<AddrAUS.img_hi)
   (resource:(word->option byte)->A->Prop) (local:LazyCallRegion.local_to image area resource) (ghost:A)
   D L R m st d lb lib fk ra sp gp tp fc lo B p g t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr :
  let q:=bv_unsigned sp-frame_size in let table:=bmapA (DState.d_blocks d) lib in
  frame_size<D -> bv_unsigned a0=p -> F.pre resv D GzReadPW2.GZFETCH_TICKS_W L R m st d lb lib fk ra sp tp fc lo B ->
  GzipFetchLayoutAU.required L fk -> pin m tp -> handle m d lib p g -> gz_mode g=GZ_READ -> gz_how g=GZIP ->
  (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) -> resource m ghost ->
  evtF image R (fun ms=>exists mf j b1 b2 b3 b4 b5 b6 b7 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 bo oo k,
    ms=MS (mkR Issue.link (wz q) gp tp t0 t1 t2 (wz p) c1 (wz p) b1 b2 b3 b4 b5 b6 b7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6)
       fr (wz AddrAUS.f_gz_decomp) fc None mf (seg_rom image) /\
    F.pre resv (D-frame_size) GzReadPW2.GZDECOMP_TICKS_W L R mf st d lb lib fk Issue.link (wz q) tp fc lo B /\
    GzipFetchLayoutAU.required L fk /\ pin mf tp /\ rep mf table p g /\ gz_in_heapA table g (lb++lib) /\ gz_out g=Some (bo,oo) /\ table bo=Some k /\
    rw_cells image mf (p+160) [C8 (wz (ab3_addr k))] /\ rw_cells image mf (p+168) [C4 (wz (2*gz_size g))] /\
    rw_cells image mf q (CB 88 j::GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
    Loop.registers p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 /\ Loop.locals p q mf /\ resource mf ghost /\
    munch [(q,bv_unsigned sp);(p+160,p+172)] m mf /\ wmono image m mf /\
    exists prior, munch [(q,bv_unsigned sp)] m prior /\ wmono image m prior /\
      rw_cells image prior q (CB 88 j::GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
      F.post (D-frame_size) (wz q) tp L R lb lib fk (fun a=>p+160<=a<p+172) lo prior st d mf lib fc B R)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (wz AddrAUS.f_gz_fetch) fc None m (seg_rom image)).
Proof.
  intros q table depth addr parent layout pinned hand mode gzip good held.
  assert (static:forall a,area a -> 0<=a<HIGHMEM_LO).
  { intros a band;pose proof (inside a band). assert (AddrAUS.img_hi<=HIGHMEM_LO) by (apply Z.leb_le;reflexivity);lia. }
  eapply evtF_cut.
  - eapply (GzipFetchLoopPublicAU.enter resv area static resource local ghost);eassumption.
  - intros mid (mx & j & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & c8 & c9 & c10 & c11 &
        -> & saved & stack_writes & stack_mono & parent1 & pin1 & [[initial read] live] & held1 & regs & locals & geo & foot).
    pose proof (proj1 read mode) as (rh & _). pose proof (push_at resv GzReadPW2.GZFETCH_TICKS_W D L R mx st d lb lib fk ra sp tp fc lo B ltac:(apply Z.leb_le;reflexivity) depth parent1) as child.
    eapply evtF_mono.
    + eapply (Issue.call resv area inside resource local ghost (D-frame_size) GzReadPW2.GZDECOMP_TICKS_W L R mx st d lb lib fk (bv_unsigned sp) tp fc lo B p g ra gp
          t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 v0 v1 v2 v3 v4 v5 v6 v7 t3 t4 t5 t6 fr).
      all:first [eassumption|lia].
    + intros ms (mf & b1 & bo & oo & k & -> & pre2 & pin2 & represented & output & hit & next & capacity & locals' & held' & cursor_writes & cursor_mono & effect).
      assert (owned:gz_in_heapA table g (lb++lib)).
      { destruct live as (ids & members & distinct). split;[exact ids|]. split;[|exact distinct]. intros id present.
        destruct (members _ present) as (obj & found & member);exists obj;split;[exact found|apply in_or_app;now right]. }
      pose proof parent1 as [(hp & _ & _ & _ & _ & _ & _ & _ & higher & _) _]. change (ATOP+4096<=lo) in higher.
      pose proof initial as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (self & mapped & pa & size) & _).
      assert (listed:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lib fk))
        by (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact mapped).
      pose proof (proj2 (proj2 (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp listed))) as upper;change (ab3_addr self+ab3_size self<=ATOP) in upper.
      assert (saved':rw_cells image mf q (CB 88 j::GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
      { eapply rw_cells_transport;[exact saved|exact cursor_writes|exact cursor_mono|].
        assert (bottom:lo+frame_size<=bv_unsigned sp) by exact (proj1 geo).
        change (ab3_addr self=p) in pa. change (248<=ab3_size self) in size.
        assert (apart:p+172<=q) by (unfold q;lia).
        cbn [Issue.Dispatch.writes disjoint_from];split;[right;lia|split;[right;lia|exact I]]. }
      assert (writes:munch [(q,bv_unsigned sp);(p+160,p+172)] m mf).
      { eapply munch_trans;[eapply munch_weaken;[|exact stack_writes]|eapply munch_weaken;[|exact cursor_writes]].
        all:intros a apart;cbn [Issue.Dispatch.writes outside] in *;intuition lia. }
      do 23 eexists;split;[reflexivity|]. exact (conj pre2 (conj layout (conj pin2 (conj represented (conj owned (conj output (conj hit (conj next (conj capacity
        (conj saved' (conj regs (conj locals' (conj held' (conj writes (conj (wmono_trans image m mx mf stack_mono cursor_mono) (ex_intro _ mx (conj stack_writes (conj stack_mono (conj saved effect))))))))))))))))))).
Qed.
