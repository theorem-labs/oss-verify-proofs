(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A44_write_defs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintfDriverA GzipPrintfEntryA GzipPrintfInvokeA GzipPrintfLiftA
  GzipPrintfFootprintA GzipRestoreA GzSlotUpdatesA SA_A48_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzVprintfSA GzStateA GzCallInstSA GzRepsCA LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA LibLawsStateA LibRepAP LblNoDupA GzRhinvCA GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfStrings GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS GzPrintfArmS.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeKit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module Leaves := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzSlotLeafSA.
Module Driver := GzipPrintfDriverA.
Module Call := GzipPrintfInvokeA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rh := GzRhinvCA.gz_rhinvCA.
Local Notation depth := GzipPrintfEntryA.depth.

Theorem site_fixed {rc : runConstT} resv : Call.fixed_native resv -> Driver.printf_call resv LR HP AI DriverRuntimeKitA.kit.
Proof.
  intros native F FB R d s m c lo mid sv slot hn pv g k n raw str width RET t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
    s7 s8 s11 t3 t4 t5 t6 fr fc ctx (fp & mem & df & dk) inv room budget kit frm sl selected hp bounds ptr
    (id & tail & ledger) base kr nr regs ret data valid nul size first wr.
  subst str RET. apply Inv.MemInvAc_iff in mem as (la & lib & err & mem).
  pose proof mem as (_ & _ & wf & _ & _ & heap & lr & _).
  assert (errword : err = w44 (zt_errno (d_t d))) by (unfold Inv.MemInvAo in mem; tauto). subst err.
  assert (hand : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by now rewrite selected.
  pose proof (Call.Lbl.lbl_ptr_nodupA _ _ _ _ (Call.H.AI_hb_ids AI _ _ _ _ _ heap)) as ids.
  pose proof (Call.RepLaws.LR_GZ_REP_LAW_A_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA gd gi rh
    _ _ _ _ _ _ _ lr sl (proj2 (di_ids _ inv)) ids hand) as handle. rewrite ptr in handle.
  pose proof handle as ((rep & _ & write) & inheap).
  pose proof (Leaves.gzrepA_boundsA gd gi _ _ _ _ rep) as (_ & _ & ranges).
  assert (signed : GzStateS.gz_s32 (GzStateS.gz_err g)) by (unfold GzStateS.gz_ranges in ranges; tauto).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.LR_BLKS_lawA_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA gd gi rh _ _ _ _ _ lr) as [blocks _].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.LR_ZTINV_lawA_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA gd gi rh _ _ _ _ _ lr) as zt.
  assert (errno : ZtInvU.ZT_ERRNO_RANGE d) by (unfold ZtInvU.ztinv in zt; tauto).
  assert (sc : Call.C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold Inv.MemInvAo in mem; tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sc) as sys.
  destruct (GzipPrintfStrings.arena_bytes _ _ _ _ data valid nul) as (_ & bytes & strlen).
  assert (str255 : (length (GzPutArmsS.cstr_before_nul raw) <= 255)%nat) by (unfold zlength in *; lia).
  pose proof (proj2 room slot g sl hand) as prev.
  pose proof (proj1 (GzipPrintfEntryA.ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx fp mem inv budget frm kr kit)) as pre.
  eapply NativeKit.implMDA_mono.
  - eapply (GzipPrintfLiftA.lift resv g k n (GzPutArmsS.cstr_before_nul raw) width d slot s R);
      [exact kr|exact nr|exact bytes|exact str255|exact wr| |exact signed|exact prev|exact inv|exact errno|exact sys|exact sl|exact hand|exact blocks|exact budget|].
    + intro mode. exact (conj (proj1 (proj2 (write mode))) (proj1 (write mode))).
    + eapply (Call.invoke_fixed resv F FB R d s m c la lib _ sv slot pv g id tail (mv_arena c) raw k n width);
        first [eassumption | reflexivity | exact (proj2 size)].
  - intros [[r g'] dx] sx Rx mx (post & refile & exit & stdout & ticks & rc_range & mode & low & growth & self & fresh & errno').
    destruct post as (x0 & x1 & x2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & frame' & fc' & m' & lib' & state & union & _ & lkeep & handle').
    destruct handle' as (hi' & _). pose proof hi' as (rep' & _). subst mx.
    pose proof ctx as (ok & stack & fake & saved & _). pose proof ok as (_ & floor & space & ab & addr & _).
    assert (stack_range : ATOP <= bv_unsigned (w44 (ac_s1 F))).
    { pose proof (@ATOP_range rc). unfold SA_DS_FRAME,ARM_STACK_A in *. rewrite unsigned_lit; lia. }
    pose proof rep as (p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & pad1 & pad2 & z1 & z2 & initial & _).
    pose proof rep' as (p0' & p1' & p2' & p3' & p4' & p5' & p6' & p7' & p8' & p9' & p10' & p11' & p12' & p13' & pad1' & pad2' & z1' & z2' & final & _).
    pose proof (GzipPrintfFootprintA.fold resv depth GzVprintfSA.GZVPRINTF_TICKS_A (ac_L F) R s d (ac_lb F++la) lib
      (ac_fk (arm_ctxA F FB)) m (w44 (Driver.pf_ret48 k)) (w44 (ac_s1 F)) (w44 RATP_A) fc (ac_lo F) (ac_ab F) pv g slot sx dx lib' m' fc' Rx g'
      stack_range pre union lkeep refile self fresh final) as post.
    assert (run : GzBoundS.gz_runU (d_steps dx) g').
    { assert (steps : d_steps dx = d_steps d) by (rewrite exit; reflexivity). rewrite steps.
      replace (d_steps d) with (d_steps d-1+1) by lia. eapply GzBoundS_proof.gz_runU_step;
        [pose proof (proj1 room);lia|exact prev|exact low|unfold GzPrintfArmS.ASTR_MAX,GzBoundS.GZ_STEP in *;lia]. }
    assert (alloc' : 0 <= d_alloc_n dx < 2^31) by (pose proof (vw_alloc_n _ wf); lia).
    assert (positive : 0 < depth /\ depth <= ARM_STACK_A-SA_DS_FRAME) by (split; [apply Z.ltb_lt|apply Z.leb_le];vm_compute;reflexivity).
    assert (scratch : exists junk, rw_cells psegsAS m' AddrAS.d_sc_io [CB 0 junk]).
    { exists []. assert (bound : 0 <= AddrAS.d_sc_io <= 2^64) by (split;apply Z.leb_le;vm_compute;reflexivity).
      split; [split; [repeat split|apply Mem.bytes_at_nil; exact bound]|].
      change (Mem.wr_at psegsAS m' AddrAS.d_sc_io 0). unfold Mem.wr_at; split; [lia|]. split; [lia|intros;lia]. }
    pose proof (GzipRestoreA.restore F FB R Rx d dx s sx m m' c la lib lib' slot g g' pv depth fc'
      (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) pv g) 16 0 sv
      ok stack fake fp saved (ex_intro _ lo (ex_intro _ mid df)) dk mem inv sl ltac:(now rewrite selected) hand ptr initial inheap
      refile exit alloc' stdout errno' mode run hi' lkeep (fun _ h => or_introl h) ltac:(lia) scratch (proj1 positive) ltac:(lia)) as restored.
    specialize (restored ltac:(destruct post as [body rest];split;[|exact rest];
      destruct body as (h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & [rt extra] & rest');
      unfold GzCallA.gz_dpostA;repeat first [assumption|split])).
    destruct restored as (fp' & mem' & (lo' & mid' & frame_ok) & dk' & pres & inv' & invx).
    assert (hands : d_h dx = d_h d) by (rewrite exit; reflexivity).
    assert (store : Driver.hst48 slot hn g' dx = GzSlotUpdatesA.store dx slot g') by
      (unfold Driver.hst48,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;now rewrite hands, selected).
    assert (ret_pc_ok : ret_pc (w44 (Driver.pf_ret48 k)) = w44 (Driver.pf_ret48 k)).
    { assert (cases : k = 0%N \/ k = 1%N \/ k = 2%N \/ k = 3%N \/ k = 4%N \/ k = 5%N \/ k = 6%N \/ k = 7%N \/ k = 8%N) by lia.
      destruct cases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; apply bv_eq; vm_compute; reflexivity. }
    unfold Driver.pf_post48. split; [exact (proj1 (proj1 post))|]. split; [exact rc_range|].
    exists lo',mid',(w44 (Driver.pf_ret48 k)),x0,x1,x2,y1,y2,y3,y4,y5,y6,y7,x3,x4,x5,x6,frame',fc',m',c.
    split; [now rewrite ret_pc_ok|]. split; [exact (proj1 (proj2 post))|]. rewrite store.
    split; [exact (conj fp' (conj mem' (conj frame_ok dk')))|]. split; [exact inv'|].
    split; [rewrite (GzSlotUpdatesA.get_stored _ _ _ invx sl), hands, selected; reflexivity|]. split; [exact ptr|].
    split; [exact bounds|]. split; [exact pres|].
    eapply GzipRestoreA.model_frame; [exact exit|exact ticks| |lia]. destruct wf; lia.
Qed.

Definition site {rc : runConstT} resv (callee : Call.native resv) := site_fixed resv (Call.restrict_native resv callee).
