(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk FP RunConst ZBridge Frame Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcOperation GzRdOpsM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmGzLeafRetSA ArmReadKitSA DriverOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGzLiftSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipUngetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA GzipGetcCallerA GzErrorCallA
  GzipUngetcDriverA SA_A37_proof SA_A42_walk.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Module Site := GzipUngetcSiteA.
Module Walk := GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzBoundS GzipUngetcNoRoom GzipUngetcPosition.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcFrameA GzUngetcWalkA GzUngetcWalkLookA
  GzUngetcWalkChkA GzipUngetcReadyWalkA GzUngetcCutsA GzipUngetcBufferedSiteA GzipUngetcNegativeA GzipUngetcModeA GzipUngetcCallA GzipUngetcRoomModelA GzUngetcWalkSeekA GzUngetcWalkMainA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA.
Module Driver := GzipUngetcDriverA.
Module Checks := SA_A37_proof.
Local Notation kept F FB := (presFA AI (arm_ctxA F FB) (winArmSA F FB)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcClearDispatchA GzipGetcInvokeA.
Local Notation ret := (wz SA_A42_walk.SA42_RET_UNG).
Local Notation thread := (wz RATP_A).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation saved F FB p ch low s8 s9 s10 s11 := (GzUngetcWalkA.gzua_frame0 low ret (wz(ac_sp F)) (wz(ac_s1 F))
    (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(FB+224)) (wz p) (wz ch) s8 s9 s10 s11).
Inductive service := Look | Retry | Seek.
Definition called tag g :=
  gz_mode g=GZ_READ /\ GzipGetcInvokeA.conditions g /\
  match tag with
  | Look=>gz_how g=LOOK /\ gz_have g=0
  | Retry=>(gz_how g<>LOOK \/ 0<gz_have g) /\ gz_again g=1
  | Seek=>(gz_how g<>LOOK \/ 0<gz_have g) /\ gz_again g=0 /\ 0<gz_size g /\ 0<gz_skip g
  end.
Definition active g := gz_mode g=GZ_READ /\ GzipGetcInvokeA.conditions g /\ ~GzipUngetcNoRoom.positioned g.
Definition link tag := match tag with Look=>wz GzUngetcCutsA.GZUA_RET_LOOK | Retry=>wz GzUngetcCutsA.GZUA_SEEKT | Seek=>ret end.
Definition target tag := match tag with Look=>AddrAS.f_gz_look | Retry=>AddrAS.f_gz_error | Seek=>GzUngetcCutsA.GZUA_SKIP_SETUP end.

Section Services.
Context {rc:runConstT} (resv:list (Z*Z)).
Lemma read_fields F FB R d s m c idx e g p :
  MemInvAc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA hp AI (arm_ctxA F FB) R d s m c -> dinv d -> ShadowGzipHandle.source d c idx e g p ->
  gz_mode g=GZ_READ ->
  rw_cells psegsAS m (p+24) [C4 (wz GZ_READ)] /\ rw_cells psegsAS m (p+72) [C4 (wz (gz_how g))] /\
  rw_cells psegsAS m p [C4 (wz (gz_have g))] /\ rw_cells psegsAS m (p+120) [C4 (wz (gz_err g))] /\
  rw_cells psegsAS m (p+76) [C4 (wz (gz_again g))] /\ rw_cells psegsAS m (p+40) [C4 (wz (gz_size g))] /\
  rw_cells psegsAS m (p+112) [C8 (wz (gz_skip g))] /\ 0<=gz_how g<2^31 /\ 0<=gz_have g<2^31 /\ -2^31<=gz_err g<2^31 /\ 0<=gz_size g<2^31 /\ 0<=gz_again g<=1 /\ 0<=gz_skip g<2^63.
Proof.
  intros memory inv src mode.
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p memory inv src) as (la & lib & opened & ((rep & read & _) & _)).
  destruct (read mode) as ((rm & how & _ & nonnegative & extent & available & _ & skip & again & _ & _ & _ & _ & _ & bound & _) & _).
  assert (positive:0<=gz_size g) by lia.
  assert (have:0<=gz_have g<=2*gz_size g) by (destruct (Z_lt_dec 0 (gz_have g));[specialize (extent l);lia|lia]).
  destruct rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    _ & cells & _ & _ & _ & _ & ranges & _).
  pose proof ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & skipped & err & _).
  assert (live:GzStateP.gz_rd g=true) by (unfold GzStateP.gz_rd;rewrite mode,Z.eqb_refl;reflexivity).
  split;[rewrite <-mode;exact (GzipUngetcCallA.field m p _ 24%nat _ cells eq_refl)|].
  split.
  { pose proof (GzipUngetcCallA.field m p _ 72%nat _ cells eq_refl) as phys.
    change (rw_cells psegsAS m (p+72) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))]) in phys;now rewrite live in phys. }
  split;[replace p with (p+Z.of_nat 0) at 1 by lia;exact (GzipUngetcCallA.field m p _ 0%nat _ cells eq_refl)|].
  split;[exact (GzipUngetcCallA.field m p _ 120%nat _ cells eq_refl)|].
  split;[exact (GzipUngetcCallA.field m p _ 76%nat _ cells eq_refl)|].
  split;[exact (GzipUngetcCallA.field m p _ 40%nat _ cells eq_refl)|].
  split;[exact (GzipUngetcCallA.field m p _ 112%nat _ cells eq_refl)|].
  unfold gz_s32 in err;unfold gz_s64 in skipped;unfold LOOK,COPY,GZIP in how;destruct how as [one|[one|one]];lia.
Qed.

Local Lemma after_stack F FB R d m m' sv idx number p ch s9 s10 s11 r sx Rx ms :
  kept F FB m m' -> Site.after F FB R d m' sv idx number p ch s9 s10 s11 r sx Rx ms ->
  Site.after F FB R d m sv idx number p ch s9 s10 s11 r sx Rx ms.
Proof.
  destruct r as [[v out] dx];intros carry (n & c & mm & fc & fr & ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    s8 & t3 & t4 & t5 & t6 & state & frm & width & grows & fp & mem & frame & fake & post & rest).
  exists n,c,mm,fc,fr,ra,t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,s8,t3,t4,t5,t6.
  split;[exact state|]. split;[exact frm|]. split;[exact width|]. split;[exact grows|]. split;[exact fp|].
  split;[exact mem|]. split;[exact frame|]. split;[exact fake|]. split;[eapply Checks.presFA_trans37;eassumption|exact rest].
Qed.

Definition entry_to tag Q := forall F FB R (d:DS) s m c sv idx e g p ch low
   (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc,
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> -1<=ch<=256 -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX -> SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  called tag g ->
  0<=ac_s1 F<2^64 -> mem_inv psegsAS m -> stk psegsAS m (ac_lo F) (ac_s1 F + -192) ->
  Walk.nrl_geoA 192 (ac_s1 F) (ac_lo F) -> Walk.nrl_fpA R 192 (ac_s1 F) ->
  rw_cells psegsAS m (ac_s1 F + -192) (saved F FB p ch low s8 s9 s10 s11) ->
  (tag<>Look -> rw_cells psegsAS m (ac_s1 F + -112) [C8 (wz(p+120))] /\
    rw_cells psegsAS m (ac_s1 F + -128) [C8 (wz(Z.shiftr p 3+SHB+15))]) ->
  impl R (Site.push resv ch g d) s (Q F FB R d s m c sv idx e g p ch s9 s10 s11)
    (MS (mkR (link tag) (wz(ac_s1 F + -192)) (wz(ac_gp F)) thread t0 t1 t2 (wz ch) (wz p)
      (match tag with Seek=>wz (gz_skip g) | _=>wz p end) (match tag with Look=>a1 | _=>wz 0 end)
      (match tag with Retry=>wz 0 | _=>a2 end) a3 (match tag with Look=>a4 | _=>wz(p+120) end) a5 a6 a7
      (wz SHB) (wz(Z.shiftr p 3)) (match tag with Seek=>wz(p+112) | _=>wz(V_A F) end)
      (wz(p+72)) (wz(Z.shiftr p 3+SHB+9)) (wz ch) s8 (match tag with Seek=>wz(Z.shiftr p 3+SHB+14) | _=>s9 end) s10 s11
      t3 t4 t5 t6) fr (wz(target tag)) fc None m (seg_rom psegsAS)).

Definition arm_post F FB R (d:DS) (s:PStateA) m (c:vmc) sv idx (e:DslState.handle zobj) (g:gzst) p ch s9 s10 s11 :=
  Site.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10 s11.
Definition entry tag := entry_to tag arm_post.

Theorem reach : entry Look -> entry Retry -> entry Seek -> Site.call resv (fun _ g=>active g).
Proof.
  intros look retry seek.
  intros F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok sp block len fp mem (lo & mid & frame) fake inv cursor alloc frm range src steps hand file absent reserved kit
    (mode & conditions & pending).
  pose proof src as (pos & slot & number & kind & payload & selected & ptr).
  assert (point:DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g)) by (rewrite selected;exact payload).
  assert (handles:forall mm, MemInvAc lr hp AI (arm_ctxA F FB) R d s mm c ->
    shbase_ok psegsAS mm /\ gz_blkA mm p /\ gz_fpA R p /\ p+248<=ATOP /\ stk psegsAS mm (ac_lo F) (ac_sp F)).
  { intros mm valid. destruct (GzErrorCallA.handle_cells F FB R d s mm c idx g p block valid inv (proj1 pos) slot point ptr)
      as (_ & shbase & blk & hf & below & _ & _ & stk0). exact (conj shbase (conj blk (conj hf (conj below stk0)))). }
  destruct (handles m mem) as (_ & _ & hfp & below & stack).
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & initial_handle).
  pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & valid & _).
  pose proof ok as (align & low & deep & high & ceil & _ & _ & atop & _).
  pose proof fp as (rstack & _ & image & _). pose proof (@ATOP_lo rc) as floor.
  assert (space:ac_lo F+4096<=ac_s1 F-192) by (unfold ARM_STACK_A,SA_DS_FRAME in *;lia).
  assert (width:0<=ac_s1 F<2^64) by (unfold ATOP_MIN in floor;unfold ARM_STACK_A,SA_DS_FRAME in *;lia).
  assert (st:stk psegsAS m (ac_lo F) (ac_s1 F)) by (eapply ArmGzLeafRetSA.stk_subGL;[exact stack|unfold SA_DS_FRAME in sp;lia]).
  assert (geo:Walk.nrl_geoA 192 (ac_s1 F) (ac_lo F)).
  { unfold Walk.nrl_geoA. unfold SA_DS_FRAME in sp. unfold HIGHMEM_LO,ATOP_MIN in *.
    assert (image_hi:AddrAS.img_hi < 17594333495296) by (vm_compute;congruence).
    Z.div_mod_to_equations;lia. }
  assert (foot:Walk.nrl_fpA R 192 (ac_s1 F)).
  { split;[exact image|]. eapply ExecF.rng_sub';[exact rstack|unfold SA_DS_FRAME in sp;lia]. }
  assert (recover:forall mm, munch [(ac_s1 F + -192,ac_s1 F)] m mm -> wmono psegsAS m mm -> mem_inv psegsAS mm ->
     stk psegsAS mm (ac_lo F) (ac_s1 F + -192) -> forall cs, rw_cells psegsAS mm (ac_s1 F + -192) cs -> cells_size cs=192%nat ->
     MemInvAc lr hp AI (arm_ctxA F FB) R d s mm c /\ dframeA F FB lo mid sv mm /\ dfkA FB mm /\ kept F FB m mm).
  { intros mm changes writes mem' stk0 cs cells size. pose proof (stk_release _ _ _ _ _ stk0 cells ltac:(lia)) as released.
    rewrite size in released. replace (ac_s1 F + -192 + Z.of_nat 192) with (ac_s1 F) in released by lia.
    exact (ArmReadKitSA.arm_minv_stackSA lr hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
      ltac:(operation_frame) ltac:(operation_frame) F FB R d s m mm c lo mid sv 192 ok sp block len fp mem frame fake
      ltac:(lia) space changes writes mem' released). }
  apply Checks.implMDA_prefix37;unfold arm_regsSA. eapply GzUngetcWalkA.gzua_enter with (lo:=ac_lo F);
    [exact width|lia|exact valid|exact st|exact geo|exact foot|].
  intros m1 low1 mu1 wm1 mi1 st1 fr1. destruct (recover m1 mu1 wm1 mi1 st1 _ fr1 eq_refl) as (mc1 & df1 & fk1 & pr1).
  destruct (handles m1 mc1) as (sh1 & blk1 & _).
  destruct (read_fields F FB R d s m1 c idx e g p mc1 inv src mode) as (md & hw & hv & er & ag & sz & sk & how & have & err & size & flag & leftsk).
  eapply GzUngetcWalkLookA.gzua_lookt with (md:=GZ_READ)(hw:=gz_how g)(hv:=gz_have g)(lo:=ac_lo F);
    [exact width|lia|unfold GZ_READ;lia|exact how|exact have|exact mi1|exact geo|exact foot|left;lia|
     exact sh1|exact blk1|exact hfp|exact md|exact hw|exact hv|unfold GZ_READ;congruence| |].
  - intros _ bypass u0 u1.
    assert (pass:gz_how g<>LOOK \/ 0<gz_have g) by (unfold LOOK;lia).
    assert (allocated:0<gz_size g).
    { destruct (Z.eq_dec (gz_size g) 0) as [cold|warm];[|lia].
      destruct (proj2 conditions cold) as [initial _].
      destruct ((proj1 (proj2 (proj1 initial_handle))) mode) as ((rmd & rhw & ins & nonneg & extent & _) & _).
      destruct pass as [wrong|nonempty];[contradiction|destruct (extent nonempty);lia]. }
    eapply GzUngetcWalkChkA.gzua_chk with (er:=gz_err g)(w76:=gz_again g)(sz:=gz_size g)(lo:=ac_lo F);
      [exact width|lia|exact err|lia|lia|exact mi1|exact st1|exact fr1|exact geo|exact foot|left;lia|
       exact sh1|exact blk1|exact hfp|exact er|exact ag|exact sz|intros;lia|].
    intros _ m2 l64 l16 b1 b2 mu12 wm12 mi2 st2 fr2.
    pose proof (munch_trans _ _ _ _ mu1 mu12) as mu2. pose proof (wmono_trans _ _ _ _ wm1 wm12) as wm2.
    destruct (recover m2 mu2 wm2 mi2 st2 _ fr2 eq_refl) as (mc2 & df2 & fk2 & pr2).
    destruct (handles m2 mc2) as (_ & blk2 & _).
    destruct (read_fields F FB R d s m2 c idx e g p mc2 inv src mode) as (_ & _ & _ & _ & again2 & _).
    destruct (Z.eq_dec (gz_again g) 0) as [clear|outstanding].
    + rewrite clear in again2.
      eapply GzipUngetcReadyWalkA.clear_both with (lo:=ac_lo F); [exact width|lia|exact mi2|exact st2|exact fr2|exact geo|exact foot|
        left;lia|exact blk2|exact hfp|exact again2|].
      intros m3 low3 mu23 wm23 mi3 st3 fr3 spill shadow.
      pose proof (munch_trans _ _ _ _ mu2 mu23) as mu3. pose proof (wmono_trans _ _ _ _ wm2 wm23) as wm3.
      destruct (recover m3 mu3 wm3 mi3 st3 _ fr3 eq_refl) as (mc3 & df3 & fk3 & pr3).
      destruct (handles m3 mc3) as (_ & blk3 & _).
      destruct (read_fields F FB R d s m3 c idx e g p mc3 inv src mode) as (_ & _ & _ & _ & _ & _ & skip3 & _).
      eapply GzUngetcWalkSeekA.gzua_seekt with (sk:=gz_skip g);
        [lia|lia|exact mi3|exact (proj1 foot)|exact blk3|exact hfp|exact skip3| |].
      * intros zero. exfalso. apply pending. exact (conj mode (conj clear (conj zero (conj allocated pass)))).
      * intros going. assert (skip_positive:0<gz_skip g) by lia. apply ExecF.evtF_done.
        eapply ImplAKit.implMDA_mono with (Q:=Site.after F FB R d m3 sv idx (DslState.h_n e) p ch s9 s10 s11).
        2: { intros r sx Rx ms result;eapply after_stack;eassumption. }
        assert (chosen:called Seek g) by exact (conj mode (conj conditions (conj pass (conj clear (conj allocated skip_positive))))).
        eapply (seek F FB R d s m3 c sv idx e g p ch low3);try solve [eassumption|exists lo,mid;eassumption|intros;now split].
        { destruct kit as (origin & runtime & original). exists origin;split;[exact runtime|eapply Checks.presFA_trans37;eassumption]. }
    + assert (one:gz_again g=1) by lia. rewrite one in again2.
      eapply GzipUngetcClearDispatchA.retry with (lo:=ac_lo F); [exact width|lia|exact mi2|exact st2|exact fr2|exact geo|exact foot|
        left;lia|exact blk2|exact hfp|exact again2|].
      intros m3 low3 mu23 wm23 mi3 st3 fr3 spill shadow.
      pose proof (munch_trans _ _ _ _ mu2 mu23) as mu3. pose proof (wmono_trans _ _ _ _ wm2 wm23) as wm3.
      destruct (recover m3 mu3 wm3 mi3 st3 _ fr3 eq_refl) as (mc3 & df3 & fk3 & pr3).
      apply ExecF.evtF_done. eapply ImplAKit.implMDA_mono with (Q:=Site.after F FB R d m3 sv idx (DslState.h_n e) p ch s9 s10 s11).
      2: { intros r sx Rx ms result;eapply after_stack;eassumption. }
      assert (chosen:called Retry g) by exact (conj mode (conj conditions (conj pass one))).
        eapply (retry F FB R d s m3 c sv idx e g p ch low3);try solve [eassumption|exists lo,mid;eassumption|intros;now split].
      { destruct kit as (origin & runtime & original). exists origin;split;[exact runtime|eapply Checks.presFA_trans37;eassumption]. }
  - intros _ exposed empty v1. apply ExecF.evtF_done.
    eapply ImplAKit.implMDA_mono with (Q:=Site.after F FB R d m1 sv idx (DslState.h_n e) p ch s9 s10 s11).
    2: { intros r sx Rx ms result;eapply after_stack;eassumption. }
    assert (chosen:called Look g) by exact (conj mode (conj conditions (conj exposed empty))).
        eapply (look F FB R d s m1 c sv idx e g p ch low1);try solve [eassumption|exists lo,mid;eassumption|intros;congruence].
    { destruct kit as (origin & runtime & original). exists origin;split;[exact runtime|eapply Checks.presFA_trans37;eassumption]. }
Unshelve. all:exact (wz 0).
Qed.
End Services.
