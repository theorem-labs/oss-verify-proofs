(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrGzipAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.

From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState FP Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA GzRdOpsKSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzBoundS GzipBufferedUngetc GzipUngetcOperation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrUngetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A42_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzRdOpsM GzRdOpsMF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzRepsCAU GzLeafStateAU GzWriteSAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA GzRhinvCAU LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallSAU GzipRestoreAU GzipGetcIdleAU.
Import ListNotations.
Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Law := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi rh).

Local Lemma pushed ch g : GzipBufferedUngetc.initialized g ->
  let out:=GzipBufferedUngetc.pushed ch g in
  gz_mode out=gz_mode g /\ gz_blks out=gz_blks g /\ gz_strm out=gz_strm g /\ gz_in out=gz_in g.
Proof.
  intros ready. unfold GzipBufferedUngetc.pushed.
  destruct (Z.eqb_spec (gz_have g) 0).
  - split;[reflexivity|]. split;[apply GzUngetcInvP.ungetc_blks_push_empty|]. split;reflexivity.
  - destruct (Z.eqb_spec (gz_next g) 0).
    + split;[reflexivity|]. split;[now rewrite GzUngetcInvP.ungetc_blks_push,GzUngetcInvP.ungetc_blks_slide|]. split;reflexivity.
    + split;[reflexivity|]. split;[apply GzUngetcInvP.ungetc_blks_push|]. split;reflexivity.
Qed.

Local Lemma bounded n ch g : GzipBufferedUngetc.initialized g -> gz_ranges g ->
  GzBoundS.gz_runU n g -> GzBoundS.gz_runU n (GzipBufferedUngetc.pushed ch g).
Proof.
  intros (_ & _ & _ & _ & count & _) (have & pos & _) ((skip & total) & sum).
  unfold gz_u32 in have;unfold gz_s64 in pos. unfold GzBoundS.gz_sum in sum.
  assert (position:SysState.s64 (gz_pos g-1)=gz_pos g-1) by (apply GzRdOpsMF.s64_id;lia).
  unfold GzipBufferedUngetc.pushed,GzBoundS.gz_runU,GzBoundS.gz_lowU,GzBoundS.gz_sum.
  destruct (Z.eqb_spec (gz_have g) 0).
  - cbn;rewrite position;lia.
  - destruct (Z.eqb_spec (gz_next g) 0);cbn;rewrite position;lia.
Qed.

Section Filing.
Context {rc:runConstT}.
Local Notation X d lib p g := (fun x=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g x \/ GzReadP.no_buf x).
Theorem all F FB R d s m mm c la lib sv idx e p g ch D fc
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6:word) fr :
  let out:=GzipBufferedUngetc.pushed ch g in
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d -> d_alloc_n d+ARM_TICKS_MAX<2^31 ->
  ShadowGzipHandle.source d c idx e g p -> handle m d lib p g -> 0<D<=ARM_STACK_A-SAU_DS_FRAME -> frm0 fc -> 0<=ch<2^31 ->
  GzipBufferedUngetc.initialized g -> GzBoundS.gz_runU (d_steps d) g ->
  GzRdOpsKSAU.rdo_hpostWRKA gd gi snd p (ch,out) m (LibBlkMapA.bmapA (d_blocks d) lib) mm (LibBlkMapA.bmapA (d_blocks d) lib) ->
  GzipGetcIdleAU.native_post D (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
     (X d lib p g) (ac_lo F) m s d mm lib fc (ac_ab F) R ->
  DriverAstrUngetcSiteAU.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10 ((ch,out),d) s R
    (MS (arm_regsSAU F FB (wz (FB+224)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz ch) a1 a2 a3 a4 a5 a6 a7
      (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr (wz SAU_A42_walk.SA42_RET_UNG) fc None mm (seg_rom psegsAUS)).
Proof.
  intros out ok stack block len fp opened frame fake inv cursor room source ((rep & read & _) & members)
    fits frm width ready bound (rep' & read' & _ & copy') post.
  destruct source as (pv & slot & number & kind & payload & selected & ptr). rewrite <-selected in kind,payload.
  pose proof rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & z1 & z2 & z3 & z4 &
    self & _ & _ & _ & _ & _ & ranges & _).
  pose proof (pushed ch g ready) as (mode & ids & stream & input). fold out in mode,ids,stream,input.
  pose proof (proj1 ready) as isread. destruct (read isread) as (_ & wq & ui & wb & _).
  assert (updated:GzLeafStateAU.gz_handle_invA gd gi rh (GzCallAU.gz_whinvA psegsAUS) mm
    (LibBlkMapA.bmapA (d_blocks d) lib) p out).
  { split;[exact rep'|]. split;[|rewrite mode,isread;unfold GZ_READ,GZ_WRITE;lia].
    intros _. unfold GzRhinvCAU.gz_rhinvCA. split;[exact read'|].
    split;[unfold OIdef.WQ;rewrite stream;exact wq|]. split;[unfold OIdef.GzUI;rewrite stream;exact ui|].
    split;[unfold OIdef.GzWB;rewrite stream,input;exact wb|exact copy']. }
  pose proof opened as (_ & _ & wf & _ & _ & _ & (library & retained) & _).
  pose proof (Law.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as [blocks _].
  pose proof (Law.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as target.
  assert (errno:ZtInvU.ZT_ERRNO_RANGE d) by (unfold ZtInvU.ztinv in target;tauto).
  assert (exit:GzArmCallSAU.zlift_exitA d d) by (destruct d;unfold GzArmCallSAU.zlift_exitA;cbn;match goal with z:zt |- _=>destruct z;reflexivity end).
  assert (kept:GzCallAU.gz_lkeepA d d lib lib) by (intros x a k _ _ h;eapply LibBlkMapA.bmapA_In;exact h).
  assert (scratch:exists b,rw_cells image mm AddrAUS.d_sc_io [CB 0 b]).
  { exists []. split;[split;[cbn;tauto|apply bytes_at_nil;lia]|]. unfold wr_at;split;[lia|]. split;[cbn;lia|intros j hj;cbn in hj;lia]. }
  pose proof (vw_alloc_n _ wf) as alloc.
  destruct (DriverAstrGzipAU.restore F FB R R d d s s m mm c la lib lib idx g out p D fc (X d lib p g) 0 0 sv
    ok stack block fp len frame fake opened inv slot kind payload ptr self members
    (GzSlotUpdatesA.refile_facts d idx g out inv slot payload ids blocks) exit ltac:(unfold ARM_TICKS_MAX in room;lia)
    eq_refl errno mode (bounded (d_steps d) ch g ready ranges bound) updated kept
    ltac:(intros a [touched|empty];[left;exact touched|contradiction]) ltac:(lia) scratch ltac:(lia) ltac:(lia)
    (GzipGetcIdleAU.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post)) as (fp' & memory & frame' & fake' & preserved & valid & _).
  assert (same:GzipUngetcOperation.filed d idx (DslState.h_n e) out=GzSlotUpdatesA.store d idx out)
    by (unfold GzipUngetcOperation.filed,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;rewrite selected;reflexivity).
  unfold DriverAstrUngetcSiteAU.after. rewrite same. exists 0,c,mm,fc,fr,ra,t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,s8,t3,t4,t5,t6.
  split;[reflexivity|]. split;[exact frm|]. split;[lia|]. split;[apply DriverAstrUngetcSiteAU.FP.fpk_refl|].
  split;[exact fp'|]. split;[exact memory|]. split;[exact frame'|]. split;[exact fake'|]. split;[exact preserved|].
  split;[eapply GzipRestoreAU.model_frame;[exact exit|lia|exact cursor|lia]|]. split;[lia|]. exact (conj valid ptr).
Qed.
Theorem returned F FB R d s m mm c la lib sv idx e p g ch D fc
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6:word) fr :
  let out:=GzipBufferedUngetc.pushed ch g in
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d -> d_alloc_n d+ARM_TICKS_MAX<2^31 ->
  ShadowGzipHandle.source d c idx e g p -> handle m d lib p g -> 0<D<=ARM_STACK_A-SAU_DS_FRAME -> frm0 fc -> 0<=ch<2^31 ->
  GzipBufferedUngetc.initialized g -> (0<gz_have g -> 0<gz_next g) -> GzBoundS.gz_runU (d_steps d) g ->
  GzRdOpsKSAU.rdo_hpostWRKA gd gi snd p (ch,out) m (LibBlkMapA.bmapA (d_blocks d) lib) mm (LibBlkMapA.bmapA (d_blocks d) lib) ->
  GzipGetcIdleAU.native_post D (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
     (X d lib p g) (ac_lo F) m s d mm lib fc (ac_ab F) R ->
  DriverAstrUngetcSiteAU.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10 ((ch,out),d) s R
    (MS (arm_regsSAU F FB (wz (FB+224)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz ch) a1 a2 a3 a4 a5 a6 a7
      (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr (wz SAU_A42_walk.SA42_RET_UNG) fc None mm (seg_rom psegsAUS)).
Proof. intros; eapply all; eassumption. Qed.
End Filing.
