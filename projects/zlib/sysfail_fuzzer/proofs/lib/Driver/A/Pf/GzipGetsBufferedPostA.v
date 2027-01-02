(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Walk Frame FP SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets GzipBufferedRead GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA DinvKeepDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_runW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzReadSA GzRepsCA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA DriverDispatchA DriverRuntimeKitA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsBufferedOperationA GzipGetsBufferedModelA GzipGetsLineA
  SA_A43_proof SA_A43_walk GzipFreadFiledA GzipGetcIdleA GzipReadCallFrameA GzipReadBufferPostA.
Import ListNotations.
Local Open Scope Z_scope.
Module Op := SA_A43_proof.
Module M := GzipGetsBufferedModelA.
Module Kit := DriverRuntimeKitA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation count bs := (Z.of_nat (length bs)).

Theorem restore {rc:runConstT} resv F FB R d0 d s m c la lib er final sv i e g p n fc s9 s10 s11 ms :
  let top:=ac_s1 F in let k:=count (M.contents n g) in
  Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R d s m c sv -> Op.room43 d0 0 d ->
  Op.hslot43 d c i e p -> h_kind e=K_GZ -> h_p e=Some (ZO_gz g) -> M.available n g -> 0<=n<=32768 ->
  (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er ->
  handle m d lib p g -> handle final d lib p (M.after n g) -> GzReadSA.buf_bytesA io (M.raw n g) final ->
  munch [(io,io+k+1);(top-4272,top);(p,p+4);(p+8,p+24)] m final -> wmono psegsAS m final ->
  mem_inv psegsAS final -> stk psegsAS final (ac_lo F) top ->
  Op.ret43 F FB (wz 2) SA_A43_walk.SA43_RET_GETS (wz io) (wz p) (wz (FB+208)) (wz n) s9 s10 s11 fc final ms ->
  GzipGetsBufferedOperationA.returned F FB R d s m sv i e g p n fc ms.
Proof.
  intros top k (ok & sp & block & length_sv & _) (fp & _ & frame & fake) (room & _ & effect & inv)
    (positive & idx & selected & _ & ptr) kind payload (mode & again & skip & have & len & stops) width
    (m0 & runtime & previous) frm opened hand updated data written mono valid stack ret.
  pose proof (di_wf _ inv) as wf. pose proof (vw_h_len _ wf) as slots.
  assert (entry:In e (d_h d)).
  { rewrite <-selected. rewrite KitFacts.nthN_nth. apply nth_In. lia. }
  pose proof (vw_h _ wf) as well;rewrite Forall_forall in well.
  assert (src:ShadowGzipHandle.source d c i e g p)
    by (exact (conj positive (conj idx (conj (proj2 (well _ entry)) (conj kind (conj payload (conj selected ptr))))))).
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & _).
  pose proof (proj1 (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 hand)))) as ranges.
  pose proof (GzipBufferedGets.copy_shape g (n-1) rh have ltac:(lia) stops) as (take & bytes & _).
  change (0<k<=Z.min (gz_have g) (n-1)) in take.
  change (GzipBufferedRead.bytes g k=M.contents n g) in bytes.
  assert (initial:GzBoundS.gz_runU (d_steps d) g).
  { assert (table:forall j h,(j<16)%N -> h_p (nthN j (d_h d) h_empty)=Some (ZO_gz h) ->
       GzBoundS.gz_runU (d_steps d) h) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened;tauto).
    apply (table i g idx). now rewrite selected. }
  assert (bounded:GzBoundS.gz_runU (d_steps d) (M.after n g)).
  { unfold M.after;rewrite gzgets_siteP_runW.gzs43_consume_xfer.
    exact (GzipFreadFiledA.bounded _ _ k ranges ltac:(lia) initial). }
  assert (runtime':Kit.kit m).
  { eapply (DriverDispatchA.exit_kit_keep _ _ m0 m runtime previous).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened;tauto. }
  assert (errno:er=wz (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened;tauto).
  subst er.
  assert (size:count (M.raw n g)=k+1) by (unfold M.raw,k;rewrite length_app;cbn;lia).
  assert (writes:munch [(io,io+count (M.raw n g));(top-4448,top);(p,p+4);(p+8,p+24)] m final).
  { eapply munch_weaken;[|exact written]. intros a out. clear -size out;cbn [outside] in *;intuition lia. }
  pose proof (GzipReadBufferPostA.buffered F FB R d s m final c la lib fc p g (length (M.raw n g))
    (to_bytes (M.raw n g)) 4448 ok sp block fp opened inv runtime' frm hand
    ltac:(unfold ARM_STACK_A,SA_DS_FRAME;lia) ltac:(lia) writes mono valid stack data) as post.
  assert (capacity:0<=k+1<=32769) by lia.
  assert (prefix:rw_cells psegsAS final io [CB (Z.to_nat (k+1)) (to_bytes (M.raw n g))]).
  { rewrite <-size,Nat2Z.id. exact data. }
  rewrite size in post. pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect) as used.
  destruct room as ((_ & alloc & _) & _).
  destruct (GzipFreadFiledA.restore F FB R d s m final c la lib sv i e p g (M.after n g) 4448 fc (k+1)
    ok sp block length_sv fp opened frame fake inv (DinvKeepDA.dinv_pcA _ inv) ltac:(lia) src hand updated eq_refl
    (gzgets_siteP_runW.gzs43_blks_consume k g) bounded ltac:(unfold ARM_STACK_A,SA_DS_FRAME;lia) capacity
    ltac:(eexists;exact prefix) (GzipGetcIdleA.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post))
    as (fp' & state' & frame' & fake' & kept & _ & dinv' & filed).
  exists c,final,s9,s10,s11. split;[exact (conj fp' (conj state' (conj frame' fake')))|].
  split;[exact dinv'|]. split;[exact (conj positive (conj idx (conj filed ptr)))|].
  split;[exact kept|]. split;[|exact ret]. unfold GzipGetsLineA.line. split.
  - apply in_or_app;right;now left.
  - split.
    + apply Forall_app;split;[rewrite <-bytes;apply GzipFreadFiledA.byte_range;exact ranges|constructor;[lia|constructor]].
    + split;[change (count (M.raw n g)<=32768);lia|].
      apply rw_cells_bytes_at in prefix. cbn [cells_bytes cbytes] in prefix. now rewrite app_nil_r in prefix.
Qed.
