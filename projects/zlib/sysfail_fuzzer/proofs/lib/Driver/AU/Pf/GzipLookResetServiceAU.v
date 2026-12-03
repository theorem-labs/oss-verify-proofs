(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame PropExec MState Cells RunConst Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookResetModel GzReadM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU LookExistingAU GzipLookReturnedAU GzLookWalkPfAU
  GzipLookResetCallAU GzipLookResetReturnedAU GzipLookResetExitAU GzipLookResetKeepAU GzipLookResetFrameAU GzipLookResetRepresentationAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module Model:=GzipLookResetModel. Module Walk:=GzLookWalkPfAU. Module Exit:=GzipLookResetExitAU.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation pre:=GzipAvailFrameAU.pre. Local Notation effects:=GzipLookResetKeepAU.effects.
Local Notation slots:=Exit.saved.
Definition frame_size:Z:=112.
Theorem call_frame {rc:runConstT} resv D T L R m st d lb lib fk p h z ist (sniff:bool) top lo B v4 v7 v8
  ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc pad current9 current10 current11 :
  let q:=top-frame_size in let table:=bmapA (DState.d_blocks d) lib in
  let sh:=wz (shadow_of p+8) in let link:=wz (AddrAUS.f_gz_look+Exit.site sniff) in
  let flag:=Exit.flag sniff (gz_junk h) in let result:=Model.value ist z in
  (112=96 -> current11=s11) -> (if sniff then v8 else v7)=sh -> A_irwStmt.IR_STACK_A<=D -> 1<=T ->
  pre resv D T L R m st d lb lib fk link (wz q) tp fc lo B ->
  rep m table p h -> gz_in_heapA table h (lb++lib) -> GzReadM.gz_rhinv h -> GzReadRun.gz_wq h -> 0<gz_size h -> gz_strm h=GzInf z ist ->
  Walk.glk_st_preAU p m R top lo (slots pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF image R (fun last=>exists u0 u1 u2 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mf,
    last=MS (mkR ra (wz top) gp tp u0 u1 u2 s0 s1 (wz 0) (wz 2) b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
       fr' (ret_pc ra) fc' None mf (seg_rom image) /\ frm0 fc' /\ mem_inv image mf /\ stk image mf lo top /\
    rep mf table p (Model.commit flag h result) /\ munch (effects table p ist lo q) m mf /\ wmono image m mf)
    (Walk.glk_msAU AddrAUS.f_inflateReset p (wz (p+64)) (wz (p+68)) v4 sh v7 v8 current9 current10 current11 link gp tp t0 t1 t2
       (wz (p+136)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros q table sh link flag result kept11 registered deep ticks pre0 original owned rh wq size stream frame.
  pose proof pre0 as [(hp & _ & _ & _ & _ & _ & _ & _ & page & _) _]. change (ATOP+4096<=lo) in page.
  pose proof frame as (block & (saved & stack0 & inv0 & geo & fp) & separate & foot).
  pose proof geo as (floor & align & high & low & _).
  assert (qword:bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q,frame_size,HIGHMEM_LO in *;lia).
  assert (loq:lo<=q) by (unfold q,frame_size in *;lia).
  assert (cap:p+248<=ATOP) by (exact (proj1 (proj2 (proj2 (GzipLookReturnedAU.fields L R m (ModelA.psa_m st) (DState.d_blocks d) lb lib fk p h hp original rh))))).
  assert (above:AddrAUS.img_hi<=p).
  { destruct original as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (k & hit & base & _) & _).
    rewrite <-base. change (AddrAUS.img_hi<=ABase.ab_addr (GzCallAU.to_ablockS k)).
    apply (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp);apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit. }
  assert (p0:0<=p) by (eapply Z.le_trans;[|exact above];apply Z.leb_le;reflexivity).
  assert (apart:gz_apartA table h p).
  { destruct original as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & separated & _);exact separated. }
  destruct (GzipLookResetCallAU.call resv D T L R m st d lb lib fk link (wz q) gp tp fc lo B p h t0 t1 t2 (wz p) (wz (p+136)) a1 a2 a3 a4 a5 a6 a7
    (wz (p+64)) (wz (p+68)) v4 sh (wz SHB) v7 v8 current9 current10 current11 t3 t4 t5 t6 fr deep ticks pre0 original rh wq size)
    as (z0 & ist0 & HA & twin & S & found & called). rewrite stream in found;injection found as <- <-.
  set (answer:=Model.value ist z);destruct answer as [[ist' z'] code] eqn:outcome.
  eapply evtF_cut;[exact called|]. intros next reset.
  destruct (GzipLookResetReturnedAU.project link (wz q) gp tp (wz p) (wz (p+136)) (wz (p+64)) (wz (p+68)) v4 sh (wz SHB) v7 v8 current9 current10 current11
    L R d st lb lib fk HA lo p ist z m twin S ist' z' code next outcome reset)
    as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & -> & fmt & hp' & mi & stack & actual & cursor & inner & wm).
  rewrite qword in stack,inner. fold table in inner.
  assert (larger:munch (effects table p ist lo q) m mx) by (intros a [_ ok];apply inner;exact ok).
  destruct (GzipLookResetKeepAU.preserve L R m mx (ModelA.psa_m st) (DState.d_blocks d) lb lib fk p h z ist lo q hp owned apart stream above cap
    (proj2 (proj2 block)) ltac:(lia) larger wm) as (_ & shade & higher & _).
  assert (block':gz_blkA mx p).
  { destruct block as (al & clean & band);split;[exact al|]. split;[|exact band].
    eapply GzLeafStateAU.shz0_agreeA;[lia|lia|exact clean|intros;apply shade;pose proof (@ATOP_hi rc);lia]. }
  assert (saved':rw_cells image mx q (slots pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { eapply GzStateP.rw_cells_agree;[exact saved|exact wm|]. intros a range;apply higher;[|lia].
    change (q<=a<q+frame_size) in range;unfold q,frame_size in *;lia. }
  assert (framed:Walk.glk_st_preAU p mx R top lo (slots pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) by
    exact (conj block' (conj (conj saved' (conj stack (conj mi (conj geo fp)))) (conj separate foot))).
  pose proof (GzipLookResetFrameAU.before table p h z ist lo q m mx apart stream p0 cap ltac:(lia) inner) as header.
  destruct (LookExistingAU.fields m table p h original rh) as (direct & junk & _ & _ & width & _).
  pose proof (GzipLookReturnedAU.fields L R m (ModelA.psa_m st) (DState.d_blocks d) lb lib fk p h hp original rh) as (_ & _ & _ & how & _).
  assert (even:ret_pc link=link) by (unfold link,Exit.site;destruct sniff;apply bv_eq;reflexivity). rewrite even.
  eapply evtF_mono.
  - eapply (Exit.call_frame sniff p h top lo R mx v4 v7 v8 ra gp tp u0 u1 u2 (wz code) b1 b2 b3 b4 b5 b6 b7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 fr' fc' pad current9 current10 current11 kept11).
    + exact registered.
    + exact framed.
    + eapply GzStateP.rw_cells_agree;[exact how|exact wm|intros a range;apply header;cbn in range;lia].
    + eapply GzStateP.rw_cells_agree;[exact junk|exact wm|intros a range;apply header;cbn in range;lia].
    + eapply GzStateP.rw_cells_agree;[exact direct|exact wm|intros a range;apply header;cbn in range;lia].
    + exact width.
  - intros last (mf & -> & how' & junk' & direct' & stores & writable & valid & outer).
    destruct (GzipLookResetFrameAU.after L R mx mf (ModelA.psa_m st) (DState.d_blocks d) lb lib fk p h z ist z' ist' code hp' apart stream outcome p0 cap
      (proj2 (proj2 block)) actual stores writable) as [returned untouched].
    pose proof (GzipLookResetFrameAU.combine _ _ _ _ _ _ _ _ inner stores) as combined.
    pose proof (wmono_trans image m mx mf wm writable) as total.
    assert (jwidth:gz_s32 flag) by (unfold flag,Exit.flag,gz_s32;destruct sniff,(gz_junk h=? -1);lia).
    do 16 eexists;split;[reflexivity|]. split;[exact fmt|]. split;[exact valid|]. split;[exact outer|]. split;[|exact (conj combined total)].
    unfold result,answer in *;rewrite outcome. eapply GzipLookResetRepresentationAU.rebuild with (L:=L)(R:=R)(st:=ModelA.psa_m st)(lb:=lb)(fk:=fk)(lo:=lo)(q:=q).
    all:first [exact hp|exact original|exact owned|exact (proj1 rh)|exact stream|exact outcome|exact jwidth|exact returned|exact combined|exact total|
      exact direct'|exact junk'|exact how'|solve [lia]|solve [intros a range;rewrite untouched by lia;apply cursor;exact range]].
Qed.

Definition call_saved {rc:runConstT} resv D T L R m st d lb lib fk p h z ist sniff top lo B v4 v7 v8
  ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc pad current9 :=
  @call_frame rc resv D T L R m st d lb lib fk p h z ist sniff top lo B v4 v7 v8
    ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc pad current9 s10 s11 (fun _=>eq_refl).

Definition call {rc:runConstT} resv D T L R m st d lb lib fk p h z ist sniff top lo B v4 v7 v8
  ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc pad :=
  @call_saved rc resv D T L R m st d lb lib fk p h z ist sniff top lo B v4 v7 v8
    ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc pad s9.
