(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcFrameA.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval MState Walk FP RunConst ZBridge Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcNoRoom GzipUngetcOperation GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGzLiftSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA Sp.ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrUngetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A42_walk GzRdOpsNrLeafPfAU GzipUngetcRoomReturnAU DriverAstrCallsAU BufferContractAU GzipFreadInertAU
  GzipGetcCallerAU GzipUngetcRoomWalkAU DriverAstrUngetcRoomModelAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Module Site := DriverAstrUngetcSiteAU.
Local Notation kept F FB := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Section Room.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Lemma field m p cs n cell : rw_cells psegsAUS m p cs -> cell_at cs n = Some cell ->
  rw_cells psegsAUS m (p+Z.of_nat n) [cell].
Proof.
  intros whole part. destruct (cell_at_split _ _ _ cell part) as (prefix & suffix & -> & len & _).
  rewrite <- len. apply GzUngetcFrameA.gzua_cells_take with (cs2:=suffix).
  exact (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ whole).
Qed.

Lemma read_fields F FB R d s m c idx e g p :
  MemInvAc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI (arm_ctxA F FB) R d s m c -> dinv d -> ShadowGzipHandle.source d c idx e g p ->
  gz_mode g=GZ_READ ->
  rw_cells psegsAUS m (p+24) [C4 (wz GZ_READ)] /\ rw_cells psegsAUS m (p+72) [C4 (wz (gz_how g))] /\
  rw_cells psegsAUS m p [C4 (wz (gz_have g))] /\ rw_cells psegsAUS m (p+120) [C4 (wz (gz_err g))] /\
  rw_cells psegsAUS m (p+76) [C4 (wz (gz_again g))] /\ rw_cells psegsAUS m (p+40) [C4 (wz (gz_size g))] /\
  rw_cells psegsAUS m (p+112) [C8 (wz (gz_skip g))] /\ 0<=gz_how g<2^31 /\ 0<=gz_have g<2^31 /\ -2^31<=gz_err g<2^31 /\ 0<=gz_size g<2^31 /\ 0<=gz_again g<=1 /\ 0<=gz_skip g<2^63.
Proof.
  intros memory inv src mode.
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p memory inv src) as (la & lib & opened & ((rep & read & _) & _)).
  destruct (read mode) as ((rm & how & _ & nonnegative & extent & available & _ & skip & again & _ & _ & _ & _ & _ & bound & _) & _).
  assert (positive:0<=gz_size g) by lia.
  assert (have:0<=gz_have g<=2*gz_size g) by (destruct (Z_lt_dec 0 (gz_have g));[specialize (extent l);lia|lia]).
  destruct rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    _ & cells & _ & _ & _ & _ & ranges & _).
  pose proof ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & skipped & err & _).
  assert (live:GzStateP.gz_rd g=true) by (unfold GzStateP.gz_rd;rewrite mode,Z.eqb_refl;reflexivity).
  split;[rewrite <-mode;exact (field m p _ 24%nat _ cells eq_refl)|].
  split.
  { pose proof (field m p _ 72%nat _ cells eq_refl) as phys.
    change (rw_cells psegsAUS m (p+72) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))]) in phys;now rewrite live in phys. }
  split;[replace p with (p+Z.of_nat 0) at 1 by lia;exact (field m p _ 0%nat _ cells eq_refl)|].
  split;[exact (field m p _ 120%nat _ cells eq_refl)|].
  split;[exact (field m p _ 76%nat _ cells eq_refl)|].
  split;[exact (field m p _ 40%nat _ cells eq_refl)|].
  split;[exact (field m p _ 112%nat _ cells eq_refl)|].
  unfold gz_s32 in err;unfold gz_s64 in skipped;unfold LOOK,COPY,GZIP in how;destruct how as [one|[one|one]];lia.
Qed.

Local Lemma fields F FB R d s m c idx e g p :
  MemInvAc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI (arm_ctxA F FB) R d s m c -> dinv d -> ShadowGzipHandle.source d c idx e g p ->
  GzipUngetcNoRoom.positioned g ->
  rw_cells psegsAUS m (p+24) [C4 (wz GZ_READ)] /\ rw_cells psegsAUS m (p+72) [C4 (wz (gz_how g))] /\
  rw_cells psegsAUS m p [C4 (wz (gz_have g))] /\ rw_cells psegsAUS m (p+120) [C4 (wz (gz_err g))] /\
  rw_cells psegsAUS m (p+76) [C4 (wz 0)] /\ rw_cells psegsAUS m (p+40) [C4 (wz (gz_size g))] /\
  rw_cells psegsAUS m (p+112) [C8 (wz 0)] /\ 0<=gz_how g<2^31 /\ 0<=gz_have g<2^31 /\ -2^31<=gz_err g<2^31 /\ 0<gz_size g<2^31.
Proof.
  intros memory inv src (mode & again & skip & positive & _).
  pose proof (read_fields F FB R d s m c idx e g p memory inv src mode) as data.
  rewrite again,skip in data. tauto || intuition lia.
Qed.

Local Lemma after_stack F FB R d m m' sv idx number p ch s9 s10 r sx Rx ms :
  kept F FB m m' -> Site.after F FB R d m' sv idx number p ch s9 s10 r sx Rx ms ->
  Site.after F FB R d m sv idx number p ch s9 s10 r sx Rx ms.
Proof.
  destruct r as [[v out] dx];intros carry (n & c & mm & fc & fr & ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    s8 & t3 & t4 & t5 & t6 & state & frm & width & grows & fp & mem & frame & fake & post & rest).
  exists n,c,mm,fc,fr,ra,t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,s8,t3,t4,t5,t6.
  split;[exact state|]. split;[exact frm|]. split;[exact width|]. split;[exact grows|]. split;[exact fp|].
  split;[exact mem|]. split;[exact frame|]. split;[exact fake|]. split;[eapply BufferContractAU.presFA_trans37;eassumption|exact rest].
Qed.

Local Lemma reject F FB R d s m c sv idx e g p ch low
    (i0 t1 t2 v0 v1 v2 v3 v4 v5 v6 v7 u0 u1 u2 u3 u4 u5 s8 s9 s10 t3 t4 t5 t6:word) fr fc :
  GzipUngetcNoRoom.positioned g -> GzipUngetcNoRoom.unchanged ch g -> ShadowGzipHandle.source d c idx e g p ->
  dinv d -> d_pc d<=d_fe d -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> fpA F R ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> frm0 fc -> 0<=ac_s1 F<2^64 ->
  mem_inv psegsAUS m -> stk psegsAUS m (ac_lo F) (ac_s1 F + -64) ->
  GzRdOpsNrLeafPfAU.nrl_geoA 64 (ac_s1 F) (ac_lo F) -> GzRdOpsNrLeafPfAU.nrl_fpA R 64 (ac_s1 F) ->
  rw_cells psegsAUS m (ac_s1 F + -64) (GzipUngetcRoomReturnAU.saves low ret (wz (ac_sp F)) (wz (ac_s1 F))
    (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+224))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (Site.push resv ch g d) s
    (Site.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10)
    (MS (mkR ret (wz (ac_s1 F + -64)) (wz (ac_gp F)) (wz RATP_A) i0 t1 t2 u0 u1 v0 v1 v2 v3 v4 v5 v6 v7
      u2 u3 u4 u5 (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr
      (wz GzipUngetcRoomReturnAU.rejected) fc None m (seg_rom psegsAUS)).
Proof.
  intros positioned fails src inv cursor memory fp frame fake frm width valid stack geo foot saved.
  pose proof src as (pos & slot & number & kind & payload & selected & ptr).
  assert (ident:GzipUngetcOperation.filed d idx (DslState.h_n e) g=d).
  { unfold GzipUngetcOperation.filed.
    assert (entry:{| DslState.h_kind:=K_GZ;DslState.h_p:=Some (ZO_gz g);DslState.h_n:=DslState.h_n e |}=e)
      by (destruct e;cbn in *;subst;reflexivity).
    rewrite entry,<-selected,MokGzLiftSA.set_nthN_nthN by (rewrite (vw_h_len _ (di_wf _ inv));lia).
    destruct d;reflexivity. }
  eapply (BufferContractAU.implMDA_run37 R _ (fun x=>(((-1)%Z,g),x))).
  { intros;unfold Site.push;apply GzipUngetcNoRoom.lifted;assumption. }
  eapply GzipUngetcRoomReturnAU.rejected_return;try eassumption.
  intros _. apply ExecF.evtF_done.
  replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity).
  unfold Site.after;rewrite ident.
  exists 0,c,m,fc,fr,ret,i0,t1,t2,v1,v2,v3,v4,v5,v6,v7,s8,t3,t4,t5,t6.
  split;[reflexivity|]. split;[exact frm|]. split;[lia|]. split;[apply Site.FP.fpk_refl|].
  split;[exact fp|]. split;[exact memory|]. split;[exact frame|]. split;[exact fake|].
  split;[apply ASpPresSAU.presFA_refl|]. split;[apply ArmKitPA.mf_reflA;lia|]. split;[lia|]. exact (conj inv ptr).
Qed.

Definition diagnostic ch g := GzipUngetcNoRoom.positioned g /\ 0<=ch /\ gz_have g=2*gz_size g /\ (gz_err g=0 \/ gz_err g=(-5)).
Definition covered ch g := GzipUngetcNoRoom.positioned g /\ (ch<0 \/ gz_have g=2*gz_size g).
Definition entered_call (cases:Z->gzst->Prop) := forall F FB R (d:dstate AsanCtrl.aptr zt zobj) s m c sv idx e g p ch low
   (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6:word) fr fc,
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> -1<=ch<=256 -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  cases ch g ->
  0<=ac_s1 F<2^64 -> mem_inv psegsAUS m -> stk psegsAUS m (ac_lo F) (ac_s1 F + -64) ->
  GzRdOpsNrLeafPfAU.nrl_geoA 64 (ac_s1 F) (ac_lo F) -> GzRdOpsNrLeafPfAU.nrl_fpA R 64 (ac_s1 F) ->
  rw_cells psegsAUS m (ac_s1 F + -64) (GzipUngetcRoomReturnAU.saves low ret (wz (ac_sp F)) (wz (ac_s1 F))
    (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+224))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (Site.push resv ch g d) s
    (Site.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10)
    (MS (mkR ret (wz (ac_s1 F + -64)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz(ac_s1 F))
      (wz ch) (wz p) a2 a3 a4 a5 a6 a7 (wz FB) (wz(shadow_of FB)) (wz FB) (wz(FB+224))
      (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6)
      fr (wz (addr! (AddrAUS.f_gzungetc+0x24))) fc None m (seg_rom psegsAUS)).

Definition prepared_call (cases:Z->gzst->Prop) := forall F FB R (d:dstate AsanCtrl.aptr zt zobj) s m c sv idx e g p ch low
   (t0 t1 t2 z1 z2 z3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6:word) fr fc,
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> -1<=ch<=256 -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  cases ch g -> GzipUngetcNoRoom.positioned g ->
  0<=ac_s1 F<2^64 -> mem_inv psegsAUS m -> stk psegsAUS m (ac_lo F) (ac_s1 F + -64) ->
  GzRdOpsNrLeafPfAU.nrl_geoA 64 (ac_s1 F) (ac_lo F) -> GzRdOpsNrLeafPfAU.nrl_fpA R 64 (ac_s1 F) ->
  rw_cells psegsAUS m (ac_s1 F + -64) (GzipUngetcRoomReturnAU.saves low ret (wz (ac_sp F)) (wz (ac_s1 F))
    (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+224))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (Site.push resv ch g d) s
    (Site.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10)
    (MS (mkR ret (wz (ac_s1 F + -64)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz p) (wz (p+120))
      (wz ch) z1 z2 z3 a4 a5 a6 a7 (wz SHB) (wz 0) (wz (shadow_of p+15)) (wz (FB+224))
      (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
      fr (wz (addr! (AddrAUS.f_gzungetc+0x170))) fc None m (seg_rom psegsAUS)).

Ltac with_state condition contract :=
  lazymatch contract with forall F FB R d,@?rest F FB R d =>
    exact (forall F FB R d,condition d -> rest F FB R d)
  end.
Definition entered_for condition cases :=
  ltac:(let T:=eval unfold entered_call in (entered_call cases) in with_state condition T).
Definition call_for condition cases :=
  ltac:(let T:=eval unfold Site.call in (Site.call resv cases) in with_state condition T).

Theorem from_entered_for condition cases : entered_for condition cases -> call_for condition cases.
Proof.
  intros finish F FB R d given s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc
    ok sp block len fp mem (lo & mid & frame) fake inv cursor alloc frm range src steps hand file reserved kit
    selected_case.
  pose proof (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) mem)) as ordinary.
  destruct (GzipFreadInertAU.native_frame F FB R d s m c idx e g p ok sp block fp ordinary inv src)
    as (_ & _ & valid & stack & geo & foot & _ & _ & _ & _ & spword & pword).
  pose proof ok as (_ & _ & deep & _).
  assert (space:ac_lo F+4096<=ac_s1 F-64) by (unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
  pose proof (bv_unsigned_in_range _ (wz (ac_s1 F))) as width;unfold bv_modulus in width;rewrite spword in width.
  pose proof (proj1 src) as ptr.
  apply BufferContractAU.implMDA_prefix37. unfold arm_regsSAU.
  eapply GzipUngetcRoomWalkAU.enter with (lo:=ac_lo F);[exact width|lia|exact valid|exact stack|exact geo|exact foot|].
  intros mm low changed writes valid' lower saved.
  pose proof (stk_release _ _ _ _ _ lower saved ltac:(lia)) as restored.
  change (stk psegsAUS mm (ac_lo F) (ac_s1 F + -64+64)) in restored.
  replace (ac_s1 F + -64+64) with (ac_s1 F) in restored by ring.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.arm_minv_stackSA lr hp AI
    ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
    ltac:(operation_cell) ltac:(operation_cell) F FB R d s m mm c lo mid sv 64 ok sp block len fp mem frame fake
    ltac:(lia) space changed writes valid' restored) as (memory & frame' & fake' & carried).
  apply ExecF.evtF_done. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono
    with (Q:=Site.after F FB R d mm sv idx (DslState.h_n e) p ch s9 s10).
  - eapply finish;first [eassumption|exact (ex_intro _ lo (ex_intro _ mid frame'))|idtac].
    destruct kit as (origin & runtime & k0). exists origin;split;[exact runtime|]. eapply BufferContractAU.presFA_trans37;eassumption.
  - intros r sx Rx ms post. eapply after_stack;eassumption.
Qed.

Theorem from_entered cases : entered_call cases -> Site.call resv cases.
Proof.
  intro stage. assert (ordinary:entered_for (fun _=>True) cases) by (intros F FB R d _;exact (stage F FB R d)).
  intros F FB R d. exact (from_entered_for _ _ ordinary F FB R d I).
Qed.

Theorem from_prepared cases (domain:forall ch g,cases ch g -> GzipUngetcNoRoom.positioned g) :
  prepared_call cases -> Site.call resv cases.
Proof.
  intros finish. apply from_entered.
  intros F FB R d s mm c sv idx e g p ch low t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc
    ok sp block len fp memory frame fake inv cursor alloc frm range src steps hand file reserved kit
    selected_case width valid' lower geo foot saved.
  pose proof (domain ch g selected_case) as positioned. pose proof (proj1 src) as ptr.
  apply BufferContractAU.implMDA_prefix37.
  pose proof (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) memory)) as plain.
  destruct (GzipFreadInertAU.native_frame F FB R d s mm c idx e g p ok sp block fp plain inv src)
    as (_ & _ & _ & _ & _ & _ & _ & shadow & blk & hf & _).
  destruct (fields F FB R d s mm c idx e g p plain inv src positioned) as (md & hw & hv & er & ag & sz & skip & how & have & err & size).
  pose proof positioned as (_ & _ & _ & positive & bypass). pose proof (proj1 foot) as image.
  eapply GzipUngetcRoomWalkAU.mode_ready with (how:=gz_how g)(have:=gz_have g);
    first [exact valid'|exact image|eassumption|solve [unfold LOOK in bypass;lia]|lia|idtac].
  intros y1 y2. eapply GzipUngetcRoomWalkAU.prepared with (err:=gz_err g)(size:=gz_size g);
    first [exact valid'|exact image|eassumption|lia|idtac].
  intros z1 z2 z3.
  apply ExecF.evtF_done. eapply finish;eassumption.
Qed.

Theorem ready_call : Site.call resv covered.
Proof.
  apply (from_prepared covered (fun ch g chosen=>proj1 chosen)).
  intros F FB R d s mm c sv idx e g p ch low t0 t1 t2 z1 z2 z3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc
    ok sp block len fp memory saved_driver fake inv cursor alloc frm range src steps hand file reserved kit
    (_ & selected_case) positioned width valid' lower geo foot saved.
  pose proof (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) memory)) as plain.
  destruct (GzipFreadInertAU.native_frame F FB R d s mm c idx e g p ok sp block fp plain inv src)
    as (_ & _ & _ & _ & _ & _ & _ & _ & blk & hf & _).
  destruct (fields F FB R d s mm c idx e g p plain inv src positioned) as (_ & _ & hv & er & _ & sz & _ & _ & have & err & size).
  pose proof (proj1 foot) as image. pose proof (proj1 src) as ptr.
  apply BufferContractAU.implMDA_prefix37.
  destruct (Z_lt_dec ch 0) as [negative|chpos].
  - eapply GzipUngetcRoomWalkAU.negative;[lia|exact image|]. apply ExecF.evtF_done.
    eapply reject;first [eassumption|now left].
  - assert (full:gz_have g=2*gz_size g) by lia. rewrite full in hv.
    eapply GzipUngetcRoomWalkAU.full with (size:=gz_size g)(err:=gz_err g);
      first [exact valid'|exact image|eassumption|lia|idtac].
    + intros reported i0 v3 v7. apply ExecF.evtF_done.
      eapply DriverAstrUngetcRoomModelAU.call;first [eassumption|lia|idtac].
    + intros err0 errbuf i0 v0 v1 v2 v3 v7. apply ExecF.evtF_done.
      eapply reject;first [eassumption|right;tauto].
Qed.
Theorem call : Site.call resv diagnostic.
Proof. unfold Site.call;intros. eapply ready_call;first [eassumption|unfold covered,diagnostic in *;tauto]. Qed.
End Room.
