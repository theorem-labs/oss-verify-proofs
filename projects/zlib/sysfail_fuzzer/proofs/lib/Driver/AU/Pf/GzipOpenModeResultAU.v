(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step RunConst Arr Cells Mem Frame Walk PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenScopeAU GzipOpenModeFrameAU GzipOpenModeSetupAU GzipOpenModeEntryAU GzipOpenOutcomeAU GzipOpenReleaseAU BuildModeNativeAU BuildModeAreaAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation wz := (Z_to_bv 64).

#[local] Abbreviation library := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
#[local] Abbreviation live := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo.
#[local] Abbreviation mode_slot := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA.

Section ModeResult.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Context (fd:bool) (F:actxA) (fb:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (sv:list word)
   (la lbl:list (AsanCtrl.aptr*Z*Z)) (err:word) (q:Z) (W:list (Z*Z)).
#[local] Abbreviation j := (GzipOpenReleaseAU.index fd).
#[local] Abbreviation base := (fb+8*j).
#[local] Abbreviation field := (ac_s1 F+GzipOpenOutcomeAU.rw_off fd).
#[local] Abbreviation inner := (ac_s1 F-GzipOpenModeSetupAU.depth).
#[local] Abbreviation zeroes := [Z_to_bv 8 0;Z_to_bv 8 0].
#[local] Abbreviation encode := (map (Z_to_bv 8)).
Definition changes := BuildModeNativeAU.writes (V_A F) base field inner ++ W.
Record ready (mode:list Z) (final:Z) (tail:list byte) (mx:mem) : Prop := Ready {
  decoded:build_mode_siteSU.build_mode_funU (d_fe d) (to_bytes (d_prog d)) q=(mode,ZArmsD.gz_rw mode,final);
  heap:live library HP AI (arm_ctxA F fb) R (sd_pc d final) s mx (set_pc c final) la lbl err;
  slot:mode_slot library HP AI F fb R (sd_pc d final) s mx (set_pc c final) sv (8*j) j
     [CB 16 (encode mode++Z_to_bv 8 0::tail)] zeroes;
  preserved:presFA AI (arm_ctxA F fb) (winArmSAU F fb) m mx;
  invariant:dinv (sd_pc d final);
  model:mfSA 0 d (sd_pc d final);
  terminated:bytes_at psegsAUS mx base (encode mode++[Z_to_bv 8 0]);
  rw:rw_cells psegsAUS mx field [C4 (wz (ZArmsD.gz_rw mode))];
  short:zlength mode+1<=8;
  chars:Forall (fun x=>0<x<256) mode;
  string:GzOpenSAU.str_shA R mx base (Z.of_nat (length (mode++[0]))) (Z.of_nat (length (mode++[0])));
  moved:munch changes m mx;
  monotone:wmono psegsAUS m mx;
  locations:Forall (GzipOpenModeFrameAU.writes F fb j) changes
}.
Context (ok:actx_okA F) (stack:ac_sp F=ac_s1 F+SAU_DS_FRAME) (fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024)) (align:fb mod 64=0)
  (classified:Forall (GzipOpenModeFrameAU.writes F fb j) W).
Lemma boundaries : Forall (GzipOpenModeFrameAU.writes F fb j) changes /\ disjoint_from (BuildModeNativeAU.writes (V_A F) base field inner) (shadow_of fb+j) 2.
Proof.
  pose proof ok as (_ & floor & space & _ & hi & _). pose proof (@ATOP_lo rc).
  pose proof (GzipOpenModeFrameAU.below F fb ok fake) as (vtop & btop & stop).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.fk_bandsLK fb fake).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake) as (_ & l & h & _).
  assert (area:amem_rng (V_A F) SAU_V_SIZE) by (unfold actx_okA in ok;tauto).
  assert (vshadow:shadow_of fb+108<=V_A F \/ V_A F+SAU_V_SIZE<=shadow_of fb).
  { rewrite shadow_of_div. unfold amem_rng,SHB,HIGHMEM_LO in *;Z.div_mod_to_equations;lia. }
  assert (limits:96<=j<=100 /\ 104<=GzipOpenOutcomeAU.rw_off fd<=112) by (unfold GzipOpenReleaseAU.index,GzipOpenOutcomeAU.rw_off;destruct fd;lia).
  unfold changes,BuildModeNativeAU.writes,BuildModeNativeAU.frame_write,BuildModeNativeAU.Store.all_writes,BuildModeNativeAU.Store.writes. cbn [app].
  unfold GzipOpenModeSetupAU.depth,SAU_DS_FRAME,SAU_V_SIZE,ARM_STACK_A in *.
  split;[repeat (apply Forall_cons;[unfold GzipOpenModeFrameAU.writes;cbn [fst snd];unfold SAU_V_SIZE;lia|]);exact classified|].
  cbn [disjoint_from];lia.
Qed.
Lemma finish lo mid me mode final tail mx :
  fpA F R -> live library HP AI (arm_ctxA F fb) R d s m c la lbl err ->
  length sv=13%nat -> dframeA F fb lo mid sv m -> dfkA fb m -> dinv d -> d_pc d<=q<=d_fe d ->
  munch W m me -> wmono psegsAUS m me -> rw_cells psegsAUS me (shadow_of fb+j) (map C1 zeroes) ->
  build_mode_siteSU.build_mode_funU (mv_frame_end (set_pc c q)) (to_bytes (d_prog d)) (mv_pc (set_pc c q))=(mode,ZArmsD.gz_rw mode,final) ->
  BuildModeNativeAU.result (V_A F) base field (ac_lo F) inner (set_pc c q) me mx final (encode mode++Z_to_bv 8 0::tail) (wz (ZArmsD.gz_rw mode)) ->
  ready mode final tail mx.
Proof.
  intros fp inv len frame dk di bound change grow opened decoded' [vm sz buf word stk' move mono good].
  pose proof inv as (_ & (_ & _ & _ & _ & end_ & _) & _).
  change (mv_frame_end c=d_fe d) in end_. change (build_mode_siteSU.build_mode_funU (mv_frame_end c) (to_bytes (d_prog d)) q=(mode,ZArmsD.gz_rw mode,final)) in decoded'.
  rewrite end_ in decoded'. pose proof (SU_A35_proof.bm_fun35 (d_fe d) (to_bytes (d_prog d)) q ltac:(lia)) as bounds.
  rewrite decoded' in bounds;cbn [fst snd] in bounds;destruct bounds as (next & count & ch).
  destruct boundaries as [located apart]. assert (transport:munch changes m mx).
  { unfold changes. eapply munch_trans;[eapply munch_weaken;[|exact change]|eapply munch_weaken;[|exact move]].
    all: unfold sub_fp,BuildModeNativeAU.writes,BuildModeNativeAU.frame_write,BuildModeNativeAU.Store.all_writes,BuildModeNativeAU.Store.writes;cbn [outside app];tauto. }
  assert (grows:wmono psegsAUS m mx) by (eapply wmono_trans;eassumption).
  assert (shade:rw_cells psegsAUS mx (shadow_of fb+j) (map C1 zeroes)) by (eapply rw_cells_transport;[exact opened|exact move|exact mono|exact apart]).
  pose proof (rw_cells_of_u8arr _ _ _ _ buf) as data. replace (length (encode mode++Z_to_bv 8 0::tail)) with 16%nat in data by lia.
  destruct (GzipOpenModeFrameAU.capture F fb j changes ok stack fake (GzipOpenModeEntryAU.indices fd) located R d s m mx c la lbl err final lo mid sv _
    align len fp inv frame dk transport grows ltac:(lia) di good vm data shade) as (heap & slot & pres & di' & model).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_rngA
    library HP AI F fb R d s m c (8*j) 16 j 2 (GzipOpenModeEntryAU.span fd m err) fp
    ltac:(exists la,lbl,err;exact inv)) as [br sr].
  destruct (GzipOpenScopeAU.regions library F fb R (sd_pc d final) s mx (set_pc c final) sv j [CB 16 (encode mode++Z_to_bv 8 0::tail)]
    (GzipOpenModeEntryAU.indices fd) eq_refl slot) as (_ & zero & _).
  pose proof (BuildModeAreaAU.string R mx fb j (d_fe d) (to_bytes (d_prog d)) q align (GzipOpenModeEntryAU.indices fd)
     ltac:(lia) fake br sr zero) as str. rewrite decoded' in str;cbn [fst snd] in str. destruct str as (_ & _ & _ & _ & shadow).
  pose proof (proj1 buf) as body.
  change (bytes_at psegsAUS mx base (encode mode++[Z_to_bv 8 0]++tail)) in body.
  rewrite app_assoc in body. apply bytes_at_app in body as [terminated _].
  constructor; first [eassumption|unfold zlength;lia].
Qed.


Context (link gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word)
  (fr:bvmap 5 word) (fc:bv 32).
Definition returned (ms:machine_state) : Prop :=
  exists mode final tail mx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ready mode final tail mx /\
    ms=MS (mkR link (wz (ac_s1 F)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc link) fc None mx (seg_rom psegsAUS).

Theorem run lo mid me t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  fpA F R -> live library HP AI (arm_ctxA F fb) R d s m c la lbl err ->
  length sv=13%nat -> dframeA F fb lo mid sv m -> dfkA fb m -> dinv d -> 0<zlength (d_prog d) ->
  d_pc d<=q<=d_fe d -> disjoint_from W base 16 -> munch W m me -> wmono psegsAUS m me ->
  mem_inv psegsAUS me -> VAT psegsAUS me (V_A F) (set_pc c q) ->
  rw_cells psegsAUS me (shadow_of fb+j) (map C1 zeroes) ->
  evtF psegsAUS R returned
    (MS (mkR link (wz (ac_s1 F)) gp tp t0 t1 t2 s0 s1 (wz (V_A F)) (wz base) (wz field)
      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_build_mode) fc None me (seg_rom psegsAUS)).
Proof.
  intros fp inv count frame fk di positive bound apart move grow good vm clear.
  destruct (GzipOpenModeEntryAU.start fd F fb R d s m c la lbl err fp inv fk me q W lo mid sv
    ok stack fake align count frame di bound classified apart move grow good vm clear) as (buf & inv' & slot & _).
  destruct (GzipOpenModeSetupAU.geometry fd F fb R (sd_pc d q) s me (set_pc c q) sv buf la lbl err
    ok stack fake align positive inv' slot) as (layout & scalar & va & ba & ra).
  destruct (GzipOpenModeSetupAU.payload fd F fb R (sd_pc d q) s me (set_pc c q) sv buf la lbl err
    ok fake positive inv' slot) as (pr & ps & _).
  destruct (GzipOpenModeSetupAU.ranges fd F fb R (sd_pc d q) s me (set_pc c q) sv buf ok stack align slot)
    as (sr & vr & vs & br & bs & rr & rs).
  destruct (GzipOpenModeSetupAU.input fd F fb R (sd_pc d q) s me (set_pc c q) sv buf la lbl err ok stack fake align positive inv' slot)
    as (prev & vm' & prog & vshadow & pshadow & bytes & cell & mode_sh & rw_sh & shbase & globals & size).
  pose proof ok as (aligned & floor & space & high & top & _). pose proof fp as (_ & _ & image & _).
  pose proof inv' as physical. do 17 (destruct physical as [_ physical]);destruct physical as [stack0 _].
  assert (sp:inner+GzipOpenModeSetupAU.depth=ac_s1 F) by lia.
  pose proof (stk_split psegsAUS me (ac_lo F) (ac_s1 F) (ac_sp F) stack0
    ltac:(unfold SAU_DS_FRAME,ARM_STACK_A in *;lia)) as [stack1 _].
  replace (wz (ac_s1 F)) with (wz (inner+GzipOpenModeSetupAU.depth)) by now rewrite sp.
  eapply (BuildModeNativeAU.run R returned F (V_A F) base field (ac_lo F) inner (set_pc c q)
    (to_bytes (d_prog d)) prev 0 buf fr fc link gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 me).
  - exact layout.
  - exact scalar.
  - constructor;assumption.
  - lia.
  - fold GzipOpenModeSetupAU.depth. rewrite sp. unfold SAU_DS_FRAME in stack;lia.
  - fold GzipOpenModeSetupAU.depth. rewrite sp. unfold SAU_DS_FRAME in stack;Z.div_mod_to_equations;lia.
  - exact fp.
  - exact image.
  - exact sr.
  - exact vr.
  - exact vs.
  - exact pr.
  - exact ps.
  - exact br.
  - exact bs.
  - exact rr.
  - exact rs.
  - exact size.
  - now left.
  - constructor;assumption.
  - exact good.
  - fold GzipOpenModeSetupAU.depth. now rewrite sp.
  - intros mode final tail mx source native rt0 rt1 rt2 ra0 ra1 ra2 ra3 ra4 ra5 ra6 ra7 rt3 rt4 rt5 rt6.
    apply evtF_done. exists mode,final,tail,mx,rt0,rt1,rt2,ra0,ra1,ra2,ra3,ra4,ra5,ra6,ra7,rt3,rt4,rt5,rt6.
    split;[eapply finish;eassumption|fold GzipOpenModeSetupAU.depth;now rewrite sp].
Qed.
End ModeResult.
