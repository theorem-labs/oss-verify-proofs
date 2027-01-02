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
Section Initialized.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Lemma fields F FB R d s m c idx e g p :
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> dinv d -> ShadowGzipHandle.source d c idx e g p ->
  GzipUngetcNoRoom.positioned g ->
  rw_cells psegsAS m (p+24) [C4 (wz GZ_READ)] /\ rw_cells psegsAS m (p+72) [C4 (wz (gz_how g))] /\
  rw_cells psegsAS m p [C4 (wz (gz_have g))] /\ rw_cells psegsAS m (p+120) [C4 (wz (gz_err g))] /\
  rw_cells psegsAS m (p+76) [C4 (wz 0)] /\ rw_cells psegsAS m (p+40) [C4 (wz (gz_size g))] /\
  0<=gz_how g<2^31 /\ 0<=gz_have g<2^31 /\ -2^31<=gz_err g<2^31 /\ 0<gz_size g<2^31.
Proof.
  intros memory inv src (mode & again & _ & positive & _).
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p memory inv src) as (la & lib & opened & ((rep & read & _) & _)).
  destruct (read mode) as ((rm & how & _ & nonnegative & extent & _ & _ & _ & _ & _ & _ & _ & _ & _ & bound & _) & _).
  assert (have:0<=gz_have g<=2*gz_size g) by (destruct (Z_lt_dec 0 (gz_have g));[specialize (extent l);lia|lia]).
  destruct rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    _ & cells & _ & _ & _ & _ & ranges & _).
  pose proof ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & err & _).
  assert (live:GzStateP.gz_rd g=true) by (unfold GzStateP.gz_rd;rewrite mode,Z.eqb_refl;reflexivity).
  split;[rewrite <-mode;exact (GzipUngetcCallA.field m p _ 24%nat _ cells eq_refl)|].
  split.
  { pose proof (GzipUngetcCallA.field m p _ 72%nat _ cells eq_refl) as phys.
    change (rw_cells psegsAS m (p+72) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))]) in phys;now rewrite live in phys. }
  split;[replace p with (p+Z.of_nat 0) at 1 by lia;exact (GzipUngetcCallA.field m p _ 0%nat _ cells eq_refl)|].
  split;[exact (GzipUngetcCallA.field m p _ 120%nat _ cells eq_refl)|].
  split;[rewrite <-again;exact (GzipUngetcCallA.field m p _ 76%nat _ cells eq_refl)|].
  split;[exact (GzipUngetcCallA.field m p _ 40%nat _ cells eq_refl)|].
  unfold gz_s32 in err;unfold LOOK,COPY,GZIP in how;destruct how as [one|[one|one]];lia.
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

Definition supported ch g := 0<=ch /\ GzipBufferedUngetc.initialized g /\ (0<gz_have g -> 0<gz_next g).

Definition covered ch g := GzipBufferedUngetc.initialized g /\ (0<=ch -> 0<gz_have g -> 0<gz_next g).

Definition settled ch g := GzipUngetcNoRoom.positioned g /\ (GzipBufferedUngetc.initialized g \/ GzipUngetcNoRoom.unchanged ch g).
Theorem positioned_call : Site.call resv (fun _ g=>GzipUngetcNoRoom.positioned g).
Proof.
  intros F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok sp block len fp mem (lo & mid & frame) fake inv cursor alloc frm range src steps hand file absent reserved kit
    ready.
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
  intros m1 low1 mu1 wm1 mi1 st1 fr1. destruct (recover m1 mu1 wm1 mi1 st1 _ fr1 eq_refl) as (mc1 & _).
  destruct (handles m1 mc1) as (sh1 & blk1 & _).
  destruct (fields F FB R d s m1 c idx e g p mc1 inv src ready) as (md & hw & hv & er & ag & sz & how & have & err & size).
  pose proof ready as (mode & _ & _ & _ & bypass).
  eapply GzUngetcWalkLookA.gzua_lookt with (md:=GZ_READ)(hw:=gz_how g)(hv:=gz_have g)(lo:=ac_lo F);
    [exact width|lia|unfold GZ_READ;lia|exact how|exact have|exact mi1|exact geo|exact foot|left;lia|
     exact sh1|exact blk1|exact hfp|exact md|exact hw|exact hv|unfold GZ_READ;congruence| |unfold LOOK in bypass;intros;lia].
  intros _ _ u0 u1. eapply GzUngetcWalkChkA.gzua_chk with (er:=gz_err g)(w76:=0)(sz:=gz_size g)(lo:=ac_lo F);
    [exact width|lia|exact err|lia|lia|exact mi1|exact st1|exact fr1|exact geo|exact foot|left;lia|
     exact sh1|exact blk1|exact hfp|exact er|exact ag|exact sz|intros;lia|].
  intros _ m2 l64 l16 b1 b2 mu12 wm12 mi2 st2 fr2.
  pose proof (munch_trans _ _ _ _ mu1 mu12) as mu2. pose proof (wmono_trans _ _ _ _ wm1 wm12) as wm2.
  destruct (recover m2 mu2 wm2 mi2 st2 _ fr2 eq_refl) as (mc2 & _).
  destruct (handles m2 mc2) as (_ & blk2 & _).
  destruct (fields F FB R d s m2 c idx e g p mc2 inv src ready) as (_ & _ & _ & _ & again & _).
  eapply GzipUngetcReadyWalkA.clear_both with (lo:=ac_lo F); [exact width|lia|exact mi2|exact st2|exact fr2|exact geo|exact foot|
     left;lia|exact blk2|exact hfp|exact again|].
  intros m3 low3 mu23 wm23 mi3 st3 fr3 spill err_shadow. pose proof (munch_trans _ _ _ _ mu2 mu23) as mu3.
  pose proof (wmono_trans _ _ _ _ wm2 wm23) as wm3.
  destruct (recover m3 mu3 wm3 mi3 st3 _ fr3 eq_refl) as (mc3 & df3 & fk3 & pr3).
  apply ExecF.evtF_done. eapply ImplAKit.implMDA_mono with (Q:=Site.after F FB R d m3 sv idx (DslState.h_n e) p ch s9 s10 s11).
  2: { intros r sx Rx ms result;eapply after_stack;eassumption. }
  destruct (handles m3 mc3) as (_ & blk3 & _).
  assert (cut_slots:0<=ch -> rw_cells psegsAS m3 (ac_s1 F + -112) [C8 (wz (p+120))] /\
       rw_cells psegsAS m3 (ac_s1 F + -128) [C8 (wz (Z.shiftr p 3+SHB+15))]) by (intros;now split).
  pose proof (GzipUngetcPosition.cases ch g ready (proj1 ((proj1 (proj2 (proj1 initial_handle))) mode))) as cases.
  destruct cases as [ordinary|[failure|(positive & full & prior)]].
  - destruct (Z_lt_dec ch 0) as [negative|nonnegative].
    + eapply GzipUngetcNegativeA.unchanged;try solve [eassumption|lia|exists lo,mid;assumption]. left;lia.
    + eapply (GzipUngetcBufferedSiteA.all resv F FB R d s m3 c sv idx e g p ch);
        try solve [eassumption|lia|exists lo,mid;assumption].
      destruct kit as (original & runtime & kept0). exists original;split;[exact runtime|eapply Checks.presFA_trans37;eassumption].
  - eapply GzipUngetcNegativeA.unchanged;try solve [eassumption|lia|exists lo,mid;assumption].
  - destruct (GzipGetcCallerA.source F FB R d s m3 c idx e g p mc3 inv src)
      as (lx & libx & openedx & representedx).
    destruct (proj1 (proj1 representedx)) as (pa3 & ma3 & ia3 & oa3 & nx3 & st03 & jk3 & hw3 & ef3 & rs3 &
      fn3 & ni3 & no3 & ao3 & pad13 & pad23 & zr13 & zr23 & self3 & cells3 & _).
    pose proof ready as (_ & _ & skipped & _).
    assert (skip:rw_cells psegsAS m3 (p+112) [C8 (wz 0)])
      by (rewrite <-skipped;exact (GzipUngetcCallA.field m3 p _ 112%nat _ cells3 eq_refl)).
    destruct (fields F FB R d s m3 c idx e g p mc3 inv src ready)
      as (_ & _ & count3 & error3 & _ & capacity3 & _ & num3 & signed3 & size3).
    destruct (cut_slots positive) as [addr3 sh3].
    apply Checks.implMDA_prefix37. eapply GzUngetcWalkSeekA.gzua_seekt with (sk:=0);
      [lia|lia|exact mi3|exact (proj1 foot)|exact blk3|exact hfp|exact skip| |intros;lia].
    intros _. eapply GzUngetcWalkSeekA.gzua_noseek with (c:=ch);[lia| |intros;lia].
    intros _. eapply GzUngetcWalkMainA.gzua_main with (hv:=gz_have g)(sz:=gz_size g)(lo:=ac_lo F);
      [exact width|lia|lia|lia|exact mi3|exact geo|exact foot|exact blk3|exact hfp|exact count3|exact capacity3|
       exact addr3|intros;lia|intros;lia|].
    intros _ _ tmp0 tmp1. eapply GzipUngetcReadyWalkA.room_dispatch with (er:=gz_err g)(lo:=ac_lo F);
      [exact width|lia|exact signed3|exact mi3|exact geo|exact foot|exact blk3|exact hfp|exact sh3|exact error3|intros;lia|].
    intros normal. apply ExecF.evtF_done. eapply GzipUngetcRoomModelA.call;
      first [eassumption|solve [exists lo,mid;eassumption]|idtac].
    destruct kit as (origin & runtime & original). exists origin;split;[exact runtime|eapply Checks.presFA_trans37;eassumption].
Qed.

Theorem settled_call : Site.call resv settled.
Proof.
  intros F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok sp block len fp mem frame fake inv cursor alloc frm range src steps hand file absent reserved kit [ready _].
  eapply positioned_call;eassumption.
Qed.

Theorem settled_operation d : Driver.accesses d settled -> Driver.on_input resv d.
Proof. exact (Driver.operation_on resv _ settled_call d). Qed.

Theorem all_call : Site.call resv (fun _ g=>GzipBufferedUngetc.initialized g).
Proof.
  intros F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok sp block len fp mem frame fake inv cursor alloc frm range src steps hand file absent reserved kit ready.
  eapply settled_call;try eassumption. split;[apply GzipUngetcNoRoom.initialized;assumption|now left].
Qed.

Theorem all_operation d : Driver.accesses d (fun _ g=>GzipBufferedUngetc.initialized g) -> Driver.on_input resv d.
Proof. exact (Driver.operation_on resv _ all_call d). Qed.

Theorem covered_call : Site.call resv covered.
Proof.
  intros F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok sp block len fp mem frame fake inv cursor alloc frm range src steps hand file absent reserved kit (ready & _).
  eapply all_call;eassumption.
Qed.

Theorem covered_operation d : Driver.accesses d covered -> Driver.on_input resv d.
Proof. exact (Driver.operation_on resv _ covered_call d). Qed.

Theorem call : Site.call resv supported.
Proof.
  intros F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok sp block len fp mem frame fake inv cursor alloc frm range src steps hand file absent reserved kit (nonnegative & ready & next).
  eapply covered_call;try eassumption. split;[exact ready|intros _;exact next].
Qed.
Theorem operation d : Driver.accesses d supported -> Driver.on_input resv d.
Proof. exact (Driver.operation_on resv _ call d). Qed.
Local Lemma covered_dec ch g : {covered ch g}+{~covered ch g}.
Proof.
  unfold covered,GzipBufferedUngetc.initialized.
  destruct (Z.eq_dec (gz_mode g) GZ_READ); [|right;tauto].
  destruct (Z.eq_dec (gz_again g) 0); [|right;tauto].
  destruct (Z.eq_dec (gz_skip g) 0); [|right;tauto].
  destruct (Z_lt_dec 0 (gz_size g)); [|right;tauto].
  destruct (Z_le_dec 0 (gz_have g)); [|right;tauto].
  destruct (Z_lt_dec (gz_have g) (2*gz_size g)); [|right;tauto].
  destruct (Z.eq_dec (gz_how g) LOOK), (Z_lt_dec 0 (gz_have g)), (Z_lt_dec 0 (gz_next g)), (Z_lt_dec ch 0);
    first [left;intuition lia|right;intuition lia].
Qed.

Theorem remaining (rest:Site.call resv (fun ch g=>gz_mode g=GZ_READ /\ ~covered ch g)) :
  DriverOperationsA.operation resv 42%N.
Proof.
  apply GzipUngetcModeA.read_suffices.
  intros F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok sp block len fp mem frame fake inv cursor alloc frm range src steps hand file absent reserved kit read.
  destruct (covered_dec ch g).
  - eapply covered_call;eassumption.
  - eapply rest;try eassumption;split;assumption.
Qed.
Theorem uninitialized_suffices (rest:Site.call resv (fun _ g=>gz_mode g=GZ_READ /\ ~GzipBufferedUngetc.initialized g)) :
  DriverOperationsA.operation resv 42%N.
Proof.
  apply GzipUngetcModeA.read_suffices.
  intros F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok sp block len fp mem frame fake inv cursor alloc frm range src steps hand file absent reserved kit read.
  destruct (covered_dec (-1) g) as [[ready _]|pending].
  - eapply all_call;eassumption.
  - eapply rest;try eassumption. split;[exact read|]. intros ready. apply pending.
    split;[exact ready|intros;lia].
Qed.
Lemma settled_dec ch g : {settled ch g}+{~settled ch g}.
Proof.
  destruct (covered_dec (-1) g) as [[ready _]|pending].
  { left;split;[now apply GzipUngetcNoRoom.initialized|now left]. }
  assert (outside:~GzipBufferedUngetc.initialized g) by (intro h;apply pending;split;[exact h|intros;lia]).
  unfold settled,GzipUngetcNoRoom.positioned,GzipUngetcNoRoom.unchanged.
  destruct (Z.eq_dec (gz_mode g) GZ_READ);[|right;tauto].
  destruct (Z.eq_dec (gz_again g) 0);[|right;tauto].
  destruct (Z.eq_dec (gz_skip g) 0);[|right;tauto].
  destruct (Z_lt_dec 0 (gz_size g));[|right;tauto].
  destruct (Z.eq_dec (gz_how g) LOOK), (Z_lt_dec 0 (gz_have g));try solve [right;tauto].
  all: destruct (Z_lt_dec ch 0);try solve [left;intuition lia];destruct (Z.eq_dec (gz_have g) (2*gz_size g));
    try solve [right;intuition lia];destruct (Z.eq_dec (gz_err g) 0), (Z.eq_dec (gz_err g) (-5));first [left;intuition lia|right;intuition lia].
Qed.
 
Definition pending ch g :=
  gz_mode g=GZ_READ /\
  match gz_out g with
  | None => gz_size g=0 /\ gz_have g=0 /\ (gz_how g=LOOK \/ gz_how g=COPY)
  | Some (_,bytes) =>
    0<gz_size g /\ Z.of_nat (length bytes)=2*gz_size g /\ 0<=gz_have g<=2*gz_size g /\
    ((gz_how g=LOOK /\ gz_have g=0) \/ gz_again g=1 \/ 0<gz_skip g \/
     (0<=ch /\ gz_have g=2*gz_size g /\ gz_next g=0 /\ (gz_err g=0 \/ gz_err g=(-5))))
  end.

Lemma pending_iff ch g : GzReadM.gz_rhinv g -> (pending ch g <-> ~settled ch g).
Proof.
  intros (mode & how & storage & have & extent & _ & _ & skip & again & _ & _ & gzip & _ & _ & _ & unallocated & _).
  unfold pending,settled,GzipUngetcNoRoom.positioned,GzipUngetcNoRoom.unchanged,GzipBufferedUngetc.initialized.
  assert (bounds:0<=gz_have g<=2*gz_size g).
  { destruct (Z_lt_dec 0 (gz_have g)) as [positive|empty];[specialize (extent positive)|destruct storage as [(zero & _)|(size & _)]];lia. }
  destruct storage as [(size & _ & out)|(size & bi & input & bo & bytes & _ & _ & out & width)];rewrite out.
  - assert (idle:gz_how g=LOOK \/ gz_how g=COPY).
    { destruct how as [look|[copy|compressed]];[now left|now right|].
      destruct (gzip compressed) as (z & state & live);rewrite (unallocated size) in live;discriminate. }
    intuition lia.
  - split.
    + intros (_ & _ & _ & _ & branches) (positioned & handled). destruct branches as [[look empty]|[retry|[seek|full]]];
        intuition lia.
    + intro outside. repeat (split;[assumption|]).
      destruct (Z.eq_dec (gz_how g) LOOK) as [look|how'], (Z.eq_dec (gz_have g) 0) as [empty|available];
        try solve [left;auto].
      all: right;destruct again as [clean|retry];[right|now left].
      all: destruct (Z_lt_dec 0 (gz_skip g)) as [seek|ready];[now left|right].
      all: assert (positioned:gz_mode g=GZ_READ /\ gz_again g=0 /\ gz_skip g=0 /\ 0<gz_size g /\
          (gz_how g<>LOOK \/ 0<gz_have g)) by (intuition lia).
      all: assert (full:gz_have g=2*gz_size g) by (destruct (Z_lt_dec (gz_have g) (2*gz_size g));[exfalso;apply outside;intuition lia|lia]).
      all: specialize (extent ltac:(lia));destruct (Z_lt_dec ch 0);[exfalso;apply outside;intuition lia|].
      all: destruct (Z.eq_dec (gz_err g) 0),(Z.eq_dec (gz_err g) (-5));intuition lia.
Qed.

Theorem remaining_read (rest:Site.call resv pending) :
  DriverOperationsA.operation resv 42%N.
Proof.
  apply GzipUngetcModeA.read_suffices.
  intros F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok sp block len fp mem frame fake inv cursor alloc frm range src steps hand file absent reserved kit read.
  destruct (settled_dec ch g) as [ready|other];[eapply settled_call;eassumption|].
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & represented).
  eapply rest;try eassumption.
  exact (proj2 (pending_iff ch g (proj1 ((proj1 (proj2 (proj1 represented))) read))) other).
Qed.
End Initialized.
