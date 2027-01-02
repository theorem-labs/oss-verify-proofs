(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzBoundS GzipUngetcOperation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrUngetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A42_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzCallAU GzRepsCAU GzLeafStateAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA GzRhinvCAU.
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
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi rh).


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGrowS_proof GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Local Notation X d lib p g := (GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Lemma window (d:dstate AsanCtrl.aptr zt zobj) lib p g a :
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (d_blocks d) lib) g lib ->
  X d lib p g a -> GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a.
Proof.
  intros owned [err|[msg|(b & freed & i & block & [eq|[]] & mapped & inside)]].
  - left;lia.
  - left;lia.
  - subst i. unfold gz_msg_freed in freed. destruct (gz_msg g) as [|j t] eqn:current;[discriminate|].
    destruct (gz_err g =? Z_MEM_ERROR);[discriminate|]. injection freed as <-.
    pose proof (GzStateP.in_owned_msg g j t current) as member.
    assert (distinct:List.NoDup (gz_blks g)) by (apply stdpp.base.NoDup_ListNoDup;exact (proj1 owned)).
    apply List.NoDup_cons_iff in distinct as [apart _]. right. exists j,block.
    split;[right;exact member|]. split;[intro same;apply apart;rewrite <-same;exact member|exact (conj mapped inside)].
Qed.
Section Filing.
Context {rc:runConstT}.
Lemma error_handle m d lib p g mm (dx:dstate AsanCtrl.aptr zt zobj) lib' allocated :
  let out:=gz_error_m g ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) allocated in
  gz_mode g=GZ_READ -> handle m d lib p g ->
  GzOpenSAU.repA gd gi mm (LibBlkMapA.bmapA (d_blocks dx) lib') p out ->
  GzLeafStateAU.gz_handle_invA gd gi rh (GzCallAU.gz_whinvA image) mm (LibBlkMapA.bmapA (d_blocks dx) lib') p out.
Proof.
  intros out mode ((physical & read & _) & owned) represented.
  destruct (GzGrowS_proof.error_m_shape g ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) allocated) as (err & msg & shape & code).
  change (out=gz_set_errmsg err msg g) in shape. rewrite shape in *. destruct (read mode) as (rhi & wq & ui & wb & copy).
  split;[exact represented|]. split;[|intro write;change (gz_mode g=GZ_WRITE) in write;rewrite mode in write;discriminate].
  intros _. split.
  - eapply GzGrowS_proof.rhinv_errmsg;[exact rhi|destruct code as [same | same];rewrite same;unfold GzGrowS_proof.InE;cbn;auto 8].
  - exact (conj wq (conj ui (conj wb copy))).
Qed.
Theorem returned_with (effect:Z->Prop) F FB R d s m c la lib sv idx e g p ch D
    dx sx Rx mm lib' val out (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6:word) fc fr :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d -> d_alloc_n d+ARM_TICKS_MAX<2^31 ->
  ShadowGzipHandle.source d c idx e g p -> handle m d lib p g -> 0<D<=ARM_STACK_A-SAU_DS_FRAME -> -2^31<=val<2^31 ->
  GzBoundS.gz_runU (d_steps d-1) g -> 1<=d_steps d ->
  ZliftSRefileA.gz_refile_facts d dx idx g out 12 -> GzArmCallSAU.zlift_exitA d dx -> psa_so sx=psa_so s ->
  d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+12 -> GzBoundS.gz_lowU out -> GzBoundS.gz_sum out<=GzBoundS.gz_sum g+GzBoundS.GZ_STEP ->
  ZtInvU.ZT_ERRNO_RANGE dx -> gz_mode out=gz_mode g ->
  GzLeafStateAU.gz_handle_invA gd gi rh (GzCallAU.gz_whinvA image) mm (LibBlkMapA.bmapA (d_blocks dx) lib') p out ->
  GzCallAU.gz_lkeepA d dx lib lib' ->
  (forall a,effect a -> GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a) ->
  GzipGetcIdleAU.native_post D (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
     effect (ac_lo F) m sx dx mm lib' fc (ac_ab F) Rx ->
  DriverAstrUngetcSiteAU.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10 ((val,out),dx) sx Rx
    (MS (arm_regsSAU F FB (wz (FB+224)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz val) a1 a2 a3 a4 a5 a6 a7
      (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr (wz SAU_A42_walk.SA42_RET_UNG) fc None mm (seg_rom psegsAUS)).
Proof.
  intros ok stack block len fp opened frame fake inv cursor room src ((rep & read & _) & members) fits width
    budget steps filed exit so alloc low sum errno mode updated kept within post.
  destruct src as (pv & slot & number & kind & payload & selected & ptr). rewrite <-selected in kind,payload.
  pose proof rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & z1 & z2 & z3 & z4 & self & _).
  assert (run:GzBoundS.gz_runU (d_steps dx) out).
  { assert (ds:d_steps dx=d_steps d) by (rewrite exit;reflexivity). rewrite ds.
    replace (d_steps d) with (d_steps d-1+1) by lia. eapply GzBoundS_proof.gz_runU_step;eassumption || lia. }
  assert (scratch:exists b,rw_cells image mm AddrAUS.d_sc_io [CB 0 b]).
  { exists []. split;[split;[cbn;tauto|apply bytes_at_nil;lia]|]. unfold wr_at;split;[lia|]. split;[cbn;lia|intros j hj;cbn in hj;lia]. }
  assert (al:0<=d_alloc_n dx<2^31) by (pose proof (vw_alloc_n _ (di_wf _ inv));unfold ARM_TICKS_MAX in room;lia).
  destruct (DriverAstrGzipAU.restore F FB R Rx d dx s sx m mm c la lib lib' idx g out p D fc effect 12 0 sv
    ok stack block fp len frame fake opened inv slot kind payload ptr self members filed exit al so errno mode run updated kept
    (fun a hit=>or_introl (within a hit)) ltac:(lia) scratch (proj1 fits) ltac:(lia)
    (GzipGetcIdleAU.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post)) as (fp' & memory & frame' & fake' & preserved & valid & _).
  assert (dh:d_h dx=d_h d) by (rewrite exit;reflexivity).
  assert (same:GzipUngetcOperation.filed dx idx (DslState.h_n e) out=GzSlotUpdatesA.store dx idx out)
    by (unfold GzipUngetcOperation.filed,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;rewrite dh,selected;reflexivity).
  unfold DriverAstrUngetcSiteAU.after. rewrite same. exists 12,c,mm,fc,fr,ra,t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,s8,t3,t4,t5,t6.
  split;[reflexivity|]. split;[exact (proj1 (proj2 post))|]. split;[exact width|]. split;[exact (proj1 (proj1 post))|].
  split;[exact fp'|]. split;[exact memory|]. split;[exact frame'|]. split;[exact fake'|]. split;[exact preserved|].
  split;[eapply GzipRestoreAU.model_frame;[exact exit|exact alloc|exact cursor|lia]|]. split;[lia|]. exact (conj valid ptr).
Qed.

Theorem returned F FB R d s m c la lib sv idx e g p ch D
    dx sx Rx mm lib' val out (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6:word) fc fr :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d -> d_alloc_n d+ARM_TICKS_MAX<2^31 ->
  ShadowGzipHandle.source d c idx e g p -> handle m d lib p g -> 0<D<=ARM_STACK_A-SAU_DS_FRAME -> -2^31<=val<2^31 ->
  GzBoundS.gz_runU (d_steps d-1) g -> 1<=d_steps d ->
  ZliftSRefileA.gz_refile_facts d dx idx g out 12 -> GzArmCallSAU.zlift_exitA d dx -> psa_so sx=psa_so s ->
  d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+12 -> GzBoundS.gz_lowU out -> GzBoundS.gz_sum out<=GzBoundS.gz_sum g+GzBoundS.GZ_STEP ->
  ZtInvU.ZT_ERRNO_RANGE dx -> gz_mode out=gz_mode g ->
  GzLeafStateAU.gz_handle_invA gd gi rh (GzCallAU.gz_whinvA image) mm (LibBlkMapA.bmapA (d_blocks dx) lib') p out ->
  GzCallAU.gz_lkeepA d dx lib lib' ->
  GzipGetcIdleAU.native_post D (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
     (X d lib p g) (ac_lo F) m sx dx mm lib' fc (ac_ab F) Rx ->
  DriverAstrUngetcSiteAU.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10 ((val,out),dx) sx Rx
    (MS (arm_regsSAU F FB (wz (FB+224)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz val) a1 a2 a3 a4 a5 a6 a7
      (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr (wz SAU_A42_walk.SA42_RET_UNG) fc None mm (seg_rom psegsAUS)).
Proof.
  intros ok stack block len fp opened frame fake inv cursor room src hand fits width bound steps filed exit so alloc low sum errno mode updated kept post.
  eapply returned_with;try eassumption. exact (fun a=>window d lib p g a (proj2 hand)).
Qed.
End Filing.
