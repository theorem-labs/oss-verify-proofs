(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrint Require Spec Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_defs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfCallAU GzipPrintfEntryAU GzipPrintfInvokeAU
  GzipPrintfLiftAU GzipPrintfWindowAU GzipPrintfWrapperAU GzipPrintfNativeAU GzipPrintfOuterDepthAU
  DriverAstrRepAU DriverAstrGzipAU GzHeapCloseAU GzipRestoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzVprintfSAU GzStateAU GzCallInstSAU GzRepsCAU LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA LibLawsStateA LibRepAP LblNoDupA GzRhinvCAU GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfStrings GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS GzPrintfArmS.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeKit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Leaves := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzSlotLeafSA.
Module Call := GzipPrintfCallAU.
Module D := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module T := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Module StateLaws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module C := GzCallInstSAU.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation depth := GzipPrintfOuterDepthAU.depth.

Theorem site {rc : runConstT} resv :
  GzipPrint.Spec.contract (GzipPrint.Combined.image resv (fun _ _ => True)) -> Call.native resv.
Proof.
  intros linked F FB R d s m c lo mid sv slot hn pv g k n width ptr raw
    t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ctx (fp & mem & df & dk) inv room budget kit frm
    sl selected ptr_slot hp bounds kind nr wr input precision invariant regs.
  apply Inv.MemInvAc_iff in mem as (la & lib & err & mem).
  set (class := Z.to_N k).
  assert (kr : (class<9)%N) by (unfold class;lia).
  pose proof mem as (_ & _ & wf & _ & _ & heap & lr & _).
  assert (errword : err = w44 (zt_errno (d_t d))) by (unfold Inv.MemInvAo in mem; tauto). subst err.
  assert (hand : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by now rewrite selected.
  pose proof (GzipPrintfInvokeAU.Lbl.lbl_ptr_nodupA _ _ _ _ (H.AI_hb_ids AI _ _ _ _ _ heap)) as ids.
  pose proof (GzipPrintfInvokeAU.RepLaws.LR_GZ_REP_LAW_A_ok D.srep_defA I.srep_infA T.trepA T.tfpA gd gi rh
    _ _ _ _ _ _ _ lr sl (proj2 (di_ids _ inv)) ids hand) as handle. rewrite ptr_slot in handle.
  pose proof handle as ((rep & _ & write) & inheap).
  pose proof (Leaves.gzrepA_boundsA gd gi _ _ _ _ rep) as (_ & _ & ranges).
  assert (signed : GzStateS.gz_s32 (GzStateS.gz_err g)) by (unfold GzStateS.gz_ranges in ranges; tauto).
  pose proof (StateLaws.LR_BLKS_lawA_ok D.srep_defA I.srep_infA T.trepA T.tfpA gd gi rh _ _ _ _ _ lr) as [blocks _].
  pose proof (StateLaws.LR_ZTINV_lawA_ok D.srep_defA I.srep_infA T.trepA T.tfpA gd gi rh _ _ _ _ _ lr) as zt.
  assert (errno : ZtInvU.ZT_ERRNO_RANGE d) by (unfold ZtInvU.ztinv in zt; tauto).
  assert (sc : C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold Inv.MemInvAo in mem; tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sc) as sys.
  pose proof input as (_ & _ & _ & data & valid & nul & size).
  destruct (GzipPrintfStrings.arena_bytes _ _ _ _ data valid nul) as (_ & bytes & strlen).
  assert (str255 : (length (GzPutArmsS.cstr_before_nul raw) <= 255)%nat) by (unfold zlength in *; lia).
  pose proof (proj2 room slot g sl hand) as prev.
  pose proof (proj1 (GzipPrintfEntryAU.ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx fp mem inv budget frm kr kit)) as pre.
  eapply NativeKit.implMDA_mono.
  - eapply (GzipPrintfLiftAU.lift resv g class n (GzPutArmsS.cstr_before_nul raw) width d slot s R);
      [exact kr|exact nr|exact bytes|exact str255|exact wr| |exact signed|exact prev|exact inv|exact errno|exact sys|exact sl|exact hand|exact blocks|exact budget|].
    + intro mode. exact (conj (proj1 (proj2 (write mode))) (proj1 (write mode))).
    + pose proof (GzipPrint.Combined.lower resv (fun _ _ => True) linked) as native.
      eapply (GzipPrintfInvokeAU.invoke resv F FB R d s m c la lib _ sv slot pv g k n width ptr raw); eassumption.
  - intros [[r g'] dx] sx Rx mx (post & refile & exit & stdout & ticks & rc_range & mode & low & growth & self & fresh & errno').
    destruct post as (x0 & x1 & x2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & frame' & fc' & m' & lib' & state & union & _ & lkeep & handle').
    destruct handle' as (hi' & _). pose proof hi' as (rep' & _). subst mx.
    pose proof ctx as (ok & stack & fake & saved & _). pose proof ok as (_ & floor & space & ab & addr & _).
    assert (stack_range : ATOP <= bv_unsigned (w44 (ac_s1 F))).
    { pose proof (@ATOP_range rc). unfold SAU_DS_FRAME,ARM_STACK_A in *. rewrite unsigned_lit; lia. }
    pose proof rep as (p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & pad1 & pad2 & z1 & z2 & initial & _).
    pose proof rep' as (p0' & p1' & p2' & p3' & p4' & p5' & p6' & p7' & p8' & p9' & p10' & p11' & p12' & p13' & pad1' & pad2' & z1' & z2' & final & _).
    pose proof (GzipPrintfWindowAU.fold resv depth GzVprintfSAU.GZVPRINTF_TICKS_A (ac_L F) R s d (ac_lb F++la) lib
      (ac_fk (arm_ctxA F FB)) m (w44 (Call.Dispatch.return_address class)) (w44 (ac_s1 F)) (w44 RATP_A) fc (ac_lo F) (ac_ab F) pv g slot sx dx lib' m' fc' Rx g'
      stack_range pre union lkeep refile self fresh final) as post.
    assert (run : GzBoundS.gz_runU (d_steps dx) g').
    { assert (steps : d_steps dx = d_steps d) by (rewrite exit; reflexivity). rewrite steps.
      replace (d_steps d) with (d_steps d-1+1) by lia. eapply GzBoundS_proof.gz_runU_step;
        [pose proof (proj1 room);lia|exact prev|exact low|unfold GzPrintfArmS.ASTR_MAX,GzBoundS.GZ_STEP in *;lia]. }
    assert (alloc' : 0 <= d_alloc_n dx < 2^31) by (pose proof (vw_alloc_n _ wf); lia).
    assert (positive : 0 < depth /\ depth <= ARM_STACK_A-SAU_DS_FRAME) by (split; [apply Z.ltb_lt|apply Z.leb_le];vm_compute;reflexivity).
    assert (scratch : exists junk, rw_cells psegsAUS m' AddrAUS.d_sc_io [CB 0 junk]).
    { exists []. assert (bound : 0 <= AddrAUS.d_sc_io <= 2^64) by (split;apply Z.leb_le;vm_compute;reflexivity).
      split; [split; [repeat split|apply Mem.bytes_at_nil; exact bound]|].
      change (Mem.wr_at psegsAUS m' AddrAUS.d_sc_io 0). unfold Mem.wr_at; split; [lia|]. split; [lia|intros;lia]. }
    pose proof (GzHeapCloseAU.change_rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA DriverAstrRepAU.rep
      _ _ _ _ _ _ _ _ _ mem (conj lr invariant)) as memory.
    pose proof (DriverAstrGzipAU.restore F FB R Rx d dx s sx m m' c la lib lib' slot g g' pv depth fc'
      (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) pv g) 16 0 sv
      ok stack fake fp saved (ex_intro _ lo (ex_intro _ mid df)) dk memory inv sl ltac:(now rewrite selected) hand ptr_slot initial inheap
      refile exit alloc' stdout errno' mode run hi' lkeep (fun _ h => or_introl h) ltac:(lia) scratch (proj1 positive) ltac:(lia)) as restored.
    specialize (restored ltac:(destruct post as [body rest];split;[|exact rest];
      destruct body as (h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & [rt extra] & rest');
      unfold GzCallAU.gz_dpostA;repeat first [assumption|split])).
    destruct restored as (fp' & mem' & (lo' & mid' & frame_ok) & dk' & pres & inv' & invx).
    apply DriverAstrRepAU.cells in mem' as [mem' buffer'].
    assert (hands : d_h dx = d_h d) by (rewrite exit; reflexivity).
    assert (store : Call.stored slot hn g' dx = GzSlotUpdatesA.store dx slot g') by
      (unfold Call.stored,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;now rewrite hands, selected).
    assert (pc : ret_pc (w44 (Call.Dispatch.return_address class)) = w44 (Call.Dispatch.return_address class)).
    { destruct class as [|p]; [apply bv_eq;reflexivity|].
      destruct p as [p|p|]; try (apply bv_eq;reflexivity);
        destruct p as [p|p|]; try (apply bv_eq;reflexivity); destruct p; apply bv_eq;reflexivity. }
    unfold Call.post. split; [exact (proj1 (proj1 post))|]. split; [exact rc_range|].
    exists (w44 (Call.Dispatch.return_address class)),x0,x1,x2,y1,y2,y3,y4,y5,y6,y7,x3,x4,x5,x6,frame',fc',m',c,lo',mid'.
    split; [fold class;now rewrite pc|]. split; [exact (proj1 (proj2 post))|]. rewrite store.
    split; [exact (conj fp' (conj mem' (conj frame_ok dk')))|]. split; [exact inv'|].
    split; [rewrite (GzSlotUpdatesA.get_stored _ _ _ invx sl), hands, selected; reflexivity|].
    split; [exact ptr_slot|]. split; [exact pres|]. split; [|exact buffer'].
    eapply GzipRestoreAU.model_frame; [exact exit|exact ticks| |lia]. destruct wf;lia.
Qed.

Definition native {rc : runConstT} resv (inner : GzipPrintfWrapperAU.inner resv) : Call.native resv :=
  site resv (GzipPrint.Combined.lift resv (fun _ _ => True) (GzipPrintfNativeAU.native resv inner)).
