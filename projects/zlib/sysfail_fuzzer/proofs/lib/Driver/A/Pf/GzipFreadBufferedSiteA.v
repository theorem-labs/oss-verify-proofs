(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFread Require Asan.
From Stdlib Require Import List ZArith Lia Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Walk RunConst MState PropExec ZBridge Image Mem Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame RTlsA ArmStmtSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadFinishA GzipFreadReturnA GzipFreadOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadCallA GzipGetcCallerA GzErrorCallA GzRdOpsNrLeafPfA GzipFreadSetupA GzipFreadOperationA GzipFreadWrongModeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA ArmGzLeafRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Pf Require A_A04_cur.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA ShadowA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import D_DISPATCH_proofSA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAS.f_dsl_step+off)).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation buf := AddrAS.d_sc_io.
Local Notation what := (DslBytes.s "  data"%string).
Local Notation image := psegsAS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Module Finish := GzipFreadFinishA.
Module Continuation := GzipFreadReturnA.
Module Output := GzipFreadOutputA.
Module Call := GzipFreadCallA.
Module Native := GzRdOpsNrLeafPfA.
Module Blocks := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA.
Module Op := GzipFreadOperationA.
Module Setup := GzipFreadSetupA.
Module Slot := Setup.Slot.
Module Driver := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadDriverA GzipFreadBufferedA GzipFreadFiledA GzipFreadInertA
  GzipReadBufferPostA GzipGetcIdleA GzWriteIdlePfA GzipFreadEarlyA GzipFreadZeroA GzipFreadRequestsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead.
Module Public := GzipFreadDriverA.
Definition available g size items := gz_mode g=GZ_READ /\ gz_again g=0 /\ gz_skip g=0 /\
  0<size<=16 /\ 0<items<=4096 /\ size*items<=gz_have g.
Local Lemma can_read g size items : available g size items \/ ~available g size items.
Proof.
  unfold available. destruct (Z.eq_dec (gz_mode g) GZ_READ);[|right;tauto].
  destruct (Z.eq_dec (gz_again g) 0);[|right;tauto]. destruct (Z.eq_dec (gz_skip g) 0);[|right;tauto].
  destruct (Z_lt_dec 0 size),(Z_le_dec size 16),(Z_lt_dec 0 items),(Z_le_dec items 4096),(Z_le_dec (size*items) (gz_have g));intuition lia.
Qed.
Local Lemma stopped g : GzipFreadEarlyA.stopped g \/ ~GzipFreadEarlyA.stopped g.
Proof. unfold GzipFreadEarlyA.stopped. destruct (GzReadM.gz_serious g),(Z.eq_dec (gz_again g) 0),(Z.eq_dec (gz_have g) 0);intuition congruence. Qed.
Section Arm.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem buffered : Public.callee_when resv (fun F d m g size items=>Op.runtime resv F d m g /\ available g size items).
Proof.
  intros F FB R d s m c sv idx e g p ov size items a4 a5 a6 a7 rr re t0 t1 t2 t3 t4 t5 t6 fr fc
    ok sp block fp length_sv mem real fake inv src frm ((reserved & cursor & budget & run & kit) &
      read & again & skip & sw & iw & fits) shape spills.
  destruct ov;[lia|]. cbn in shape. destruct shape as (_ & _ & width).
  set (len:=size*items) in *. assert (take:0<len<=gz_have g) by (unfold len in *;nia).
  pose proof (proj1 src) as ptr_range. pose proof src as (_ & _ & _ & _ & _ & _ & ptr).
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
  pose proof (proj1 ((proj1 (proj2 (proj1 hand))) read)) as rh.
  destruct (GzipFreadInertA.native_frame F FB R d s m c idx e g p ok sp block fp mem inv src)
    as (mapping & rep & _ & _ & geo & _ & below & _ & _ & _ & lit & _).
  pose proof (GzWriteIdlePfA.gzwi_cellsA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m mapping p g rep) as (_ & _ & _ & ranges & _).
  pose proof (GzipFreadFiledA.bounded _ _ len ranges ltac:(lia) run) as bound.
  pose proof (GzipFreadFiledA.byte_range g len ranges) as octets.
  set (depth:=4448). assert (deep:0<depth<=ARM_STACK_A-SA_DS_FRAME) by (unfold depth,ARM_STACK_A,SA_DS_FRAME;lia).
  destruct (GzipGetcCallerA.ready resv F FB R d s m c la lib (pc 0x4afc) fc depth 0 ok sp fp opened inv deep
    ltac:(unfold ARM_TICKS_MAX in budget;lia) frm eq_refl reserved ltac:(exists m;split;[exact kit|apply ASpPresSA.presFA_refl])) as [pre _].
  assert (sbuf:ArmStmtSA.sbufs_cellsA m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened;tauto).
  assert (count:Z.of_nat (Z.to_nat len)=len) by (apply Z2Nat.id;lia).
  pose proof (GzipFreadBufferedA.buffered resv depth 0 F (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
    (ac_lo F) (ac_ab F) p g (Z.to_nat len) size items (pc 0x4afc) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A)
    t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz (FB+256))
    (wz p) (wz 0) (wz size) rr re (wz items) t3 t4 t5 t6 fr fc) as native.
  cbv zeta in native. rewrite count in native.
  specialize (native (Z.le_refl _) pre fp sbuf ltac:(lia) hand read again skip sw iw eq_refl fits width).
  unfold impl. rewrite GzipFreadModel.buffered by (first [eassumption|lia]). fold len. apply IK.implMDA_ret.
  unfold arm_regsSA. eapply ExecF.evtF_mono;[exact native|].
  intros ms (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mf & -> &
    updated & data & writes & writable & mi & stack). rewrite lit in writes,stack.
  pose proof (GzipBufferedRead.bytes_length g len rh take) as blen.
  assert (amount:length (GzipBufferedRead.bytes g len)=Z.to_nat len) by lia.
  assert (prefix:rw_cells image mf buf [CB (Z.to_nat len) (to_bytes (GzipBufferedRead.bytes g len))])
    by (rewrite <-amount;exact data).
  pose proof (GzipReadBufferPostA.buffered F FB R d s m mf c la lib fc p g (Z.to_nat len)
      (to_bytes (GzipBufferedRead.bytes g len)) depth) as post. cbv zeta in post;rewrite count in post.
  specialize (post ok sp block fp opened inv kit frm hand ltac:(unfold depth in *;lia) ltac:(lia) writes writable mi stack prefix).
  pose proof (GzipFreadFiledA.restore F FB R d s m mf c la lib sv idx e p g (GzipBufferedRead.consumed g len) depth fc len
    ok sp block length_sv fp opened real fake inv cursor budget src hand updated eq_refl eq_refl bound deep ltac:(lia)
    ltac:(eexists;exact prefix) (GzipGetcIdleA.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post))
    as (fp' & mem' & frame' & fake' & kept & effect & inv' & slot).
  assert (spill:forall a off, 0<=off<=80 -> rw_cells image m (ac_s1 F+off) [C8 a] -> rw_cells image mf (ac_s1 F+off) [C8 a]).
  { intros a off delta cell. eapply rw_cells_transport;[exact cell|exact writes|exact writable|].
    change (disjoint_from [(buf,buf+len);(ac_s1 F-4448,ac_s1 F);(p,p+4);(p+8,p+24)] (ac_s1 F+off) 8).
    destruct geo as (_ & _ & _ & floor & _). cbn [disjoint_from fst snd]. unfold HIGHMEM_LO in floor;intuition lia. }
  unfold Call.returned. exists 0,c,mf,fc,fr,(pc 0x4afc),y1,y2,y3,y4,y5,y6,y7,rr,re,i0,i1,i2,i3,i4,i5,i6.
  replace (ret_pc (pc 0x4afc)) with (pc 0x4afc) by (apply bv_eq;vm_compute;reflexivity).
  split;[reflexivity|]. split;[exact frm|]. split;[lia|]. split;[apply FP.fpk_refl|].
  split;[exact fp'|]. split;[exact mem'|]. split;[exact frame'|]. split;[exact fake'|]. split;[exact kept|].
  split;[exact effect|]. split;[lia|]. split;[exact inv'|]. split;[exact slot|]. split;[exact ptr|]. split.
  - destruct spills as (old_items & old_size & note). split;[intros z;apply spill;[lia|exact (old_items z)]|].
    split;[intros z;apply spill;[lia|exact (old_size z)]|apply spill;[lia|exact note]].
  - intros normal positive. cbv zeta. replace (items*size) with len by (unfold len;ring). rewrite firstn_all2 by lia.
    split;[exact blen|]. split;[unfold zlength;lia|]. split;[exact octets|]. apply rw_cells_bytes_at in prefix.
    cbn [cells_bytes cbytes] in prefix;now rewrite app_nil_r in prefix.
Qed.
Theorem remaining_scoped scope (other:Public.callee_when resv
    (fun F d m g size items=>Op.read_runtime resv F d m g /\ scope g /\ GzipFreadRequestsA.active g size items /\ ~available g size items)) :
  Op.with_scope resv scope.
Proof.
  apply Op.for_handles_read. eapply Public.site_when.
    { intros F FB d m mx g keep shadow [run tag]. split;[eapply Op.read_runtime_kept;eassumption|exact tag]. }
    apply GzipFread.Asan.lift.
    intros F FB R d s m c sv idx e g p ov size items a4 a5 a6 a7 rr re t0 t1 t2 t3 t4 t5 t6 fr fc
      ok sp block fp length_sv mem real fake inv src frm (runtime & covered) shape spills.
    destruct (Z.eq_dec (gz_mode g) GZ_READ) as [read|wrong];[|eapply GzipFreadWrongModeA.read;eassumption].
    destruct (stopped g) as [(serious & again & have)|active].
    { eapply GzipFreadSeriousA.read;eassumption. }
    assert (sz:0<=size<2^64 /\ 0<=items<2^64) by (destruct ov;lia).
    assert (work:gz_again g<>0 \/ size*items=0 \/ 0<size*items).
    { destruct (Z.eq_dec (gz_again g) 0),(Z.eq_dec (size*items) 0);intuition nia. }
    destruct (Z.eq_dec (gz_again g) 0) as [again|retry].
    { destruct work as [ne|[empty|positive]];[contradiction|eapply GzipFreadZeroA.read;first [eassumption|lia]|].
      destruct (can_read g size items) as [ready|outside].
      - eapply buffered;try eassumption. exact (conj (proj1 runtime) ready).
      - eapply other;try eassumption. exact (conj runtime (conj covered (conj (conj read (conj active (or_intror positive))) outside))). }
    eapply other;try eassumption. split;[exact runtime|]. split;[exact covered|]. split;[exact (conj read (conj active (or_introl retry)))|].
    unfold available;tauto.
Qed.
Theorem remaining_read (other:Public.callee_when resv
    (fun F d m g size items=>Op.read_runtime resv F d m g /\ GzipFreadRequestsA.active g size items /\ ~available g size items)) :
  Driver.operation resv 40%N.
Proof.
  assert (all:Op.with_scope resv (fun _=>True)).
  { apply remaining_scoped. unfold Public.callee_when. intros until fc.
    intros ok stack block fp len mem frame fake inv src frm (runtime & _ & rest) shape spills.
    eapply other;try eassumption. exact (conj runtime rest). }
  unfold Op.with_scope in all. unfold Driver.operation,arm_stmtSAx.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok sp block fp mem len frame fake inv running nbits reserved gp0 tp0 frm cap gzip kit.
  eapply all;try eassumption. split;[exact gzip|intros idx g slot val;exact I].
Qed.
Theorem remaining (other:Public.callee_when resv
    (fun F d m g size items=>Op.runtime resv F d m g /\ GzipFreadRequestsA.active g size items /\ ~available g size items)) :
  Driver.operation resv 40%N.
Proof.
  apply remaining_read. unfold Public.callee_when. intros until fc.
  intros ok stack block fp len mem frame fake inv src frm (run & rest) shape spills.
  eapply other;try eassumption. exact (conj (proj1 run) rest).
Qed.
End Arm.
