(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Cells Mem Frame FP Arr SysStep ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets GzipBufferedRead GzBoundS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_runW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetsBufferedModelA GzipFreadFiledA GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzReadSAU GzRepsCAU GzCallAU GzCallInstSAU
  Pf.GzArmCallSAU LibRepFullA ZtRepA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA GzRhinvCAU MinvcIoSA ArmFrameKitSA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsBufferedOperationAU GzipGetsOneContextAU GzipGetsLineAU
  GzipReadBufferEditAU GzipGetcBufferedFrameAU GzHeapWriteAU GzipRestoreAU GlobalShadowAU BufferContractAU.
Import ListNotations.
Local Open Scope Z_scope.
Module W := GzipGetsOneContextAU.
Module Op := SA_A43_proof.
Module M := GzipGetsBufferedModelA.
Module Heap := GzHeapWriteAU.
Module Edit := GzipReadBufferEditAU.
Module Fr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.
Module Io := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.MinvcIoSA.
Module Site := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_io_proof.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module Target := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi rh).
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation X d lib p g n := (fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).

Section Return.
Context {rc:runConstT}.

Lemma call_post D F FB R d s m c la lib er final sv g p fc resv (bs:list Z) :
  let top:=ac_s1 F in let n:=count bs in
  W.ctx resv F FB sv -> fpA F R -> O.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er ->
  dinv d -> frm0 fc -> handle m d lib p g -> 0<D<=ARM_STACK_A-SAU_DS_FRAME -> n<=32769 ->
  rw_cells psegsAUS final io [CB (length bs) (to_bytes bs)] ->
  munch [(io,io+n);(top-D,top);(p,p+4);(p+8,p+24)] m final -> wmono psegsAUS m final ->
  mem_inv psegsAUS final -> stk psegsAUS final (ac_lo F) top ->
  Heap.call_post D (wz top) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
    (X d lib p g n) (ac_lo F) m s d final lib fc (ac_ab F) R.
Proof.
  intros top n (ok & sp & fb & _ & _) fp opened inv form hand depth width prefix changed wm valid frame.
  pose proof (proj1 (Fr.arm_site_ofSA F FB ok fb)) as site.
  pose proof ok as (_ & floor & room & ceiling & high & _).
  unfold SAU_DS_FRAME,ARM_STACK_A in sp,room,depth. fold top in sp.
  pose proof (@ATOP_lo rc) as atop.
  assert (lit:bv_unsigned (wz top)=top) by (apply wa_unsigned;lia).
  assert (wide:munch [(io,io+n);(top-D,top);(p,p+248)] m final).
  { eapply munch_weaken;[|exact changed]. intros a away;cbn [outside] in *;intuition lia. }
  destruct (Edit.split_writes n _ _ _ wide wm) as (only & rest & mono & mono').
  set (mp:=Edit.copied n m final) in *.
  pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & initial & stack & _).
  assert (validp:mem_inv psegsAUS mp) by (apply Site.split_mem_invA;assumption).
  change (stk psegsAUS m (ac_lo F) (ac_sp F)) in stack.
  pose proof (proj1 (stk_split _ _ (ac_lo F) top _ stack ltac:(lia))) as incoming.
  assert (free:stk psegsAUS mp (ac_lo F) top).
  { eapply stk_transport_disjoint;[exact incoming|exact only|exact mono|].
    cbn [disjoint_from];intuition lia. }
  assert (statics:sbufs_cellsA m) by (unfold O.MemInvAo in opened;tauto).
  destruct statics as ((old & full) & _).
  destruct (Edit.whole (length bs) m final (to_bytes bs) old ltac:(apply Nat2Z.inj_le;exact width) full prefix)
    as (data & newdata). change (rw_cells psegsAUS mp io [CB 32769 data]) in newdata.
  assert (at_copy:O.MemInvAo lr hp AI (arm_ctxA F FB) R d s mp c la lib er).
  { eapply (Io.minvo_io_storeA lr hp AI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_frame_sA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full)
      GlobalShadowAU.gs_frame_AI_SA ltac:(rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity)
      (arm_ctxA F FB) R d s m mp c la lib er top 0 data);try eassumption.
    - lia.
    - change (ac_lo F+4096<=top-0);lia.
    - change (top<=ac_sp F);lia.
    - intros x away;apply only;cbn [outside] in *;unfold n in *;intuition lia. }
  pose proof (Heap.make_pre F FB R d s mp c la lib er top D ok sp fp at_copy inv ltac:(lia)
    ltac:(unfold ARM_STACK_A;lia) (Z.le_refl _)) as pre.
  destruct (GzipGetcBufferedFrameAU.block m d lib p g hand) as (self & in_lib & address & size).
  assert (listed:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))))
    by (apply in_or_app;left;apply in_map,in_or_app;right;exact in_lib).
  pose proof (Heap.write_post D _ _ mp final s d _ lib _ (wz top) fc _ _ (X d lib p g n) _
    pre high form (di_ids _ inv) rest mono') as post.
  rewrite lit in post. specialize (post ltac:(constructor;[left;cbn;lia|];constructor;[right;exists self;cbn;auto with zarith|constructor])
    ltac:(constructor;[left;cbn;lia|];constructor;[right;cbn;intros a inside;left;left;exact inside|constructor])
    valid frame).
  destruct post as [(pk & valid' & stack' & aux & heap & layout & kept & sys & err & sched & ids & rt & fields) ext].
  split;[|exact ext]. do 6 (split;[assumption|]). split.
  - intros a range client outside. destruct (kept a range client outside) as (same & _).
    assert (away:~(io<=a<io+n)) by (intro hit;apply outside;left;right;exact hit).
    split;[rewrite same;apply Site.splitmA_out;rewrite wa_unsigned by lia;exact away|exact (wm _)].
  - exact (conj sys (conj err (conj sched (conj ids (conj rt fields))))).
Qed.

Theorem restore resv D F FB R d0 d s m c la lib er final sv i e g p n fc s9 s10 ms :
  let top:=ac_s1 F in let k:=count (M.contents n g) in
  W.ctx resv F FB sv -> W.state F FB R d s m c sv -> Op.room43 d0 0 d ->
  Op.hslot43 d c i e p -> h_kind e=K_GZ -> h_p e=Some (ZO_gz g) -> M.available n g -> 0<=n<=32768 ->
  frm0 fc -> 0<D<=ARM_STACK_A-SAU_DS_FRAME -> O.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er ->
  handle m d lib p g -> handle final d lib p (M.after n g) -> GzReadSAU.buf_bytesA io (M.raw n g) final ->
  munch [(io,io+k+1);(top-D,top);(p,p+4);(p+8,p+24)] m final -> wmono psegsAUS m final ->
  mem_inv psegsAUS final -> stk psegsAUS final (ac_lo F) top ->
  BufferContractAU.ret37 F FB (wz 2) W.SA43_RET_GETS (wz io) (wz n) (wz p) (wz (FB+208)) s9 s10 (wz (V_A F)) fc final ms ->
  GzipGetsBufferedOperationAU.returned F FB R d s m sv i e g p n fc ms.
Proof.
  intros top k ctx (fp & _ & frame & fake) (room & _ & effect & inv)
    (positive & idx & selected & _ & ptr) kind payload (mode & again & skip & have & len & stops) width
    form depth opened hand updated data writes wm valid full ret.
  pose proof ctx as (ok & sp & fb & length_sv & _). pose proof (di_wf _ inv) as wf.
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (Laws.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as [blocks _].
  pose proof (Laws.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as target.
  assert (err_ok:Target.ZT_ERRNO_RANGE d) by (unfold Target.ztinv in target;tauto).
  assert (errno:er=wz (zt_errno (d_t d))) by (unfold O.MemInvAo in opened;tauto). subst er.
  pose proof hand as [(represented & reads & _) in_heap].
  pose proof represented as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & z1 & z2 & z3 & z4 &
    self & _ & _ & _ & _ & _ & ranges & _).
  destruct (GzipBufferedGets.copy_shape g (n-1) (proj1 (reads mode)) have ltac:(lia) stops) as (take & bytes & _).
  change (0<k<=Z.min (gz_have g) (n-1)) in take. change (GzipBufferedRead.bytes g k=M.contents n g) in bytes.
  assert (size:count (M.raw n g)=k+1) by (unfold M.raw,k;rewrite length_app;cbn;lia).
  assert (initial:GzBoundS.gz_runU (d_steps d) g).
  { assert (table:forall j h,(j<16)%N -> h_p (nthN j (d_h d) h_empty)=Some (ZO_gz h) ->
       GzBoundS.gz_runU (d_steps d) h) by (unfold O.MemInvAo in opened;tauto).
    apply (table i g idx). now rewrite selected. }
  assert (bound:GzBoundS.gz_runU (d_steps d) (M.after n g)).
  { unfold M.after;rewrite gzgets_siteP_runW.gzs43_consume_xfer.
    exact (GzipFreadFiledA.bounded _ _ k ranges ltac:(lia) initial). }
  assert (foot:munch [(io,io+count (M.raw n g));(top-D,top);(p,p+4);(p+8,p+24)] m final).
  { rewrite size. replace (io+(k+1)) with (io+k+1) by lia. exact writes. }
  pose proof (call_post D F FB R d s m c la lib _ final sv g p fc resv (M.raw n g)
      ctx fp opened inv form hand depth ltac:(lia) data foot wm valid full) as post.
  rewrite size in post. rewrite <-selected in kind,payload.
  pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect) as used.
  destruct room as ((_ & alloc & _) & _).
  assert (al:0<=d_alloc_n d<2^31) by (pose proof (vw_alloc_n _ wf);unfold ARM_TICKS_MAX in alloc;lia).
  assert (exit:GzArmCallSAU.zlift_exitA d d) by (destruct d;unfold GzArmCallSAU.zlift_exitA;cbn;match goal with z:zt |- _=>destruct z;reflexivity end).
  assert (kept:GzCallAU.gz_lkeepA d d lib lib) by (intros id b kk _ _ found;eapply LibBlkMapA.bmapA_In;exact found).
  assert (prefix:rw_cells psegsAUS final io [CB (Z.to_nat (k+1)) (to_bytes (M.raw n g))]).
  { rewrite <-size,Nat2Z.id. exact data. }
  destruct (GzipRestoreAU.restore F FB R R d d s s m final c la lib lib i g (M.after n g) p D fc
    (X d lib p g (k+1)) 0 (k+1) sv ok sp fb fp length_sv frame fake opened inv idx kind payload ptr self in_heap
    (GzSlotUpdatesA.refile_facts d i g (M.after n g) inv idx payload (gzgets_siteP_runW.gzs43_blks_consume k g) blocks)
    exit al eq_refl err_ok eq_refl bound (proj1 updated) kept (fun a hit=>hit) ltac:(lia)
    ltac:(eexists;exact prefix) (proj1 depth) ltac:(lia) post)
    as (fp' & state' & frame' & fake' & saved & inv' & _).
  assert (same:Op.hs43 d i (M.after n g) (h_n e)=GzSlotUpdatesA.store d i (M.after n g)).
  { unfold Op.hs43,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;now rewrite selected. }
  exists c,final,s9,s10. rewrite same. split;[exact (conj fp' (conj state' (conj frame' fake')))|].
  split;[exact inv'|]. split.
  - unfold Op.gzslot43. split;[exact positive|]. split;[exact idx|]. split;[|exact ptr].
    now rewrite (GzSlotUpdatesA.get_stored d i (M.after n g) inv idx).
  - split;[exact saved|]. split;[|exact ret]. unfold GzipGetsLineAU.line. split;[apply in_or_app;right;now left|]. split.
    + apply Forall_app;split;[rewrite <-bytes;apply GzipFreadFiledA.byte_range;exact ranges|constructor;[lia|constructor]].
    + split;[change (count (M.raw n g)<=32768);lia|].
      apply rw_cells_bytes_at in prefix. cbn [cells_bytes cbytes] in prefix. now rewrite app_nil_r in prefix.
Qed.
End Return.
