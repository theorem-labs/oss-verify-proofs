(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA GzOpenM GzStateS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU
  GzRepsCAU GzStateAU GzMallocCalleeSAU GzRclientInstSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA CalleeF6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenGrantedAU GzipOpenAfterAU GzipOpenFreeAU GzipModeStartAU GzipOpenStateAU
  GzipOpenReturnAU GzipOpenRejectedAU GzipOpenSecondAU GzipOpenStoreAU GzipOpenModeAU GzipModeStepAU GzipOpenDeniedAU GzipInitHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenReplayAU GzipOpenCopyAU GzipOpenCopiedAU GzipOpenFileAU
  GzipOpenTailAU GzipPrintShadowAU GzipOpenAllocateAU GzipOpenSyscallAU GzipOpenPlainAU GzipOpenPathRouteAU GzipOpenFinishAU GzipOpenLayoutAU GzipOpenLengthAU GzipOpenHandleAU GzipOpenSelectAU GzipOpenPrepareAU GzipOpenResetAU GzipOpenFdStoreAU GzipOpenStringAU GzipModeTableAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Ports Granular.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Site Strings Inner Marshal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Resource Factor.

Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Module Grant := GzipOpenGrantedAU.
Module Second := GzipOpenSecondAU.
Module OpenMode := GzipOpenModeAU.
Module U := GzOpenWalkU.
Module Start := GzipModeStartAU.
Module Step := GzipModeStepAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Module Copy := GzipOpenCopyAU.
Module File := GzipOpenFileAU.
Module Store := GzipOpenFdStoreAU.
Module Select := GzipOpenSelectAU.
Module Prepare := GzipOpenPrepareAU.
Module Reset := GzipOpenResetAU.
Section Native.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

#[local] Abbreviation pin := (GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
#[local] Abbreviation result := (@GzOpenSAU.gz_open_post_atA rc (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Lemma core D T L R m st d lb lbl fk lo B path mode pid base capacity c slot room
  ra sp gp tp t0 t1 t2 s0 s1 pathw fd fdw modew a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc :
  let n:=Z.of_nat (length (mode++[0])) in
  32944<=D -> 2<=T -> bv_unsigned pathw<>0 -> bv_unsigned modew<>0 -> bv_unsigned s0<>bv_unsigned sp-176+8 ->
  GzOpenSAU.gz_open_unwA L m sp s0 -> pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  GzipPrintShadowAU.prefix_clean m ->
  In (ABase.HB pid base capacity) (GzCallAU.gz_blocksA lb lbl fk) ->
  base<=bv_unsigned pathw -> bv_unsigned pathw+Z.of_nat (length path)+1<=base+capacity ->
  bytes_at psegsAUS m (bv_unsigned pathw) (map (Z_to_bv 8) path++[Z_to_bv 8 0]) -> Forall (fun x=>0<x<256) path ->
  Z.of_nat (length path)<=GzPathS.GZ_PATH_MAX ->
  In (ABase.mkABlock (ABase.ABFake c) slot room) fk -> (slot+room) mod 8=0 ->
  slot<=bv_unsigned modew -> bv_unsigned modew+n<=slot+room ->
  bytes_at psegsAUS m (bv_unsigned modew) (map (Z_to_bv 8) (mode++[0])) -> Forall (fun x=>0<x<256) mode ->
  GzOpenSAU.str_shA R m (bv_unsigned modew) n n ->
  (forall gm self b f dx sx Rx ms, GzStateS.gz_mode_of mode=Some gm ->
    GzipOpenCopiedAU.copied D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L R m d lb lbl fk lo B fdw pathw gm self path b dx sx Rx ms ->
    ImplA.implMDA Rx (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (GzipOpenReplayAU.after_path self path fd gm (Some (b,f))) dx) sx
      (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d) ms) ->
  ImplA.implMDA R (GzOpenSAU.gz_open_zA resv path fd mode d) st
    (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 pathw fdw modew a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_gz_open) fc None m (seg_rom psegsAUS)).
Proof.
  intros n depth ticks pp mp separate unwind entry locale prefix source start end0 bytes chars size fake alg lb0 hb0 modebytes modechars shadow grant.
  eapply (OpenMode.state resv D T L R m st d lb lbl fk lo B c slot room path fd mode).
  all: first [eassumption|solve [unfold ABase.AMALLOC_STACK,ABase.AFREE_STACK;lia]|idtac].
  intros d1 st1 R1 ms good.
  eapply (GzipOpenReplayAU.path resv D T L R m st d lb lbl fk lo B pid base capacity).
  all: first [eassumption|solve [unfold ABase.AMALLOC_STACK,ABase.AFREE_STACK;lia]|solve [auto]|idtac].
  intros gm b dx sx Rx ms2 eq allocated.
  apply GzipInitHeadAU.gziA_implMDA_prefix. eapply evtF_mono.
  - eapply (GzipOpenCopiedAU.copy resv D T L R m st d lb lbl fk lo B pid base capacity);eassumption.
  - intros ms3 copied. eapply grant; eassumption.
Qed.

Section InnerEntry.
Import Site.ShadowSite.
#[local] Abbreviation caller := (@entry ABase.alayout ABase.ablock).

Definition native : Prop := ltac:(let ty := type of core in exact ty).

Definition input (t : caller) := Inner.open_file (name t) (fd t) (mode t).

Definition valid (t : caller) : Prop.
Proof. let ty := Marshal.Checked.specialize_entry native t in read_pre ty. Defined.

Definition reply (t : caller) (out : @response Spec.result) : Prop.
Proof. let ty := Marshal.Checked.specialize_entry native t in GzipShadow.read_post ty out. Defined.

Definition initial (t : caller) : machine_state.
Proof. let ty := Marshal.Checked.specialize_entry native t in GzipShadow.read_start ty. Defined.

Definition state_bytes (t : caller) :=
  C.gzc_aclientA AI (GzCallAU.gz_blocksA (blocks t) (owned t) (frames t)) (bv_unsigned (x2 (r t))).
Definition changes (t : caller) a :=
  False \/ GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (x4 (r t)) a.

Definition machine : Hooked.layout Inner.request program.
Proof.
  refine (GzipShadow.image DAUSImg.psegsAUS AProto.fstepS
    resv world range process initial (fun t => mem (r t))
    (fun _ (p : program) => p) input
    state_bytes changes valid reply _).
  intros t [[[[value d] st] rng] ms] H.
  hnf in H.
  cbn [fst snd] in H.
  Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
  match goal with K : context [GzOpenSAU.cpostA] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (Keep a Range Client Outside)) end.
Defined.

Definition image : Inner.layout.
Proof.
  refine (Inner.bind machine (fun t => bv_unsigned (x10 (r t)))
    (fun t => bv_unsigned (x12 (r t))) (fun t => Granular.interpret psegsAUS (range t) LayoutA.amem_rng) _).
  intro t.
  Marshal.inputs (valid t) psegsAUS (mem (r t)) (x10 (r t)) (x12 (r t)) (name t) (mode t)
    (Granular.interpret psegsAUS (range t) LayoutA.amem_rng).
  unfold valid. Strings.shadow.
Defined.

Theorem verified : Inner.contract image.
Proof.
  apply Ports.lift. intros t Valid.
  pose proof core as Run. cbv zeta in Run. apply_premises Run Valid.
Qed.

Theorem state : native.
Proof. Marshal.Checked.enter verified. Qed.
End InnerEntry.

Lemma pathname D T L R m st d lb lbl fk lo B path mode pid base capacity c slot room
  ra sp gp tp t0 t1 t2 s0 s1 pathw modew a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc :
  let n:=Z.of_nat (length (mode++[0])) in
  32944<=D -> 2<=T -> bv_unsigned pathw<>0 -> bv_unsigned modew<>0 -> bv_unsigned s0<>bv_unsigned sp-176+8 ->
  GzOpenSAU.gz_open_unwA L m sp s0 -> pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  GzipPrintShadowAU.prefix_clean m ->
  In (ABase.HB pid base capacity) (GzCallAU.gz_blocksA lb lbl fk) ->
  base<=bv_unsigned pathw -> bv_unsigned pathw+Z.of_nat (length path)+1<=base+capacity ->
  bytes_at psegsAUS m (bv_unsigned pathw) (map (Z_to_bv 8) path++[Z_to_bv 8 0]) -> Forall (fun x=>0<x<256) path ->
  Z.of_nat (length path)<=GzPathS.GZ_PATH_MAX ->
  In (ABase.mkABlock (ABase.ABFake c) slot room) fk -> (slot+room) mod 8=0 ->
  slot<=bv_unsigned modew -> bv_unsigned modew+n<=slot+room ->
  bytes_at psegsAUS m (bv_unsigned modew) (map (Z_to_bv 8) (mode++[0])) -> Forall (fun x=>0<x<256) mode ->
  GzOpenSAU.str_shA R m (bv_unsigned modew) n n ->
  ImplA.implMDA R (GzOpenSAU.gz_open_zA resv path (-1) mode d) st
    (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 pathw modew a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_gzopen) fc None m (seg_rom psegsAUS)).
Proof.
  intros n depth ticks pp mp separate unwind entry locale prefix source start end0 bytes chars size fake alg lb0 hb0 modebytes modechars shadow.
  pose proof (GzipOpenAllocateAU.entry_frame resv 176 D T L R st d lb lbl fk lo B ra sp tp fc m ltac:(lia) entry)
    as (_ & _ & _ & _ & _ & image & _).
  apply GzipInitHeadAU.gziA_implMDA_prefix. eapply GzipOpenStateAU.wrapper;[exact image|]. apply evtF_done.
  eapply (state D T L R m st d lb lbl fk lo B path mode pid base capacity c slot room);first [eassumption|idtac].
  intros gm self b f dx sx Rx ms eq copied. eapply (GzipOpenPathRouteAU.pathname resv D T L R m st d lb lbl fk lo B mode).
  all: first [eassumption|solve [auto]|idtac].
  intros fd sy dy Ry my descriptor ready. destruct (GzipOpenPathRouteAU.legal _ _ eq) as [legal scan].
  eapply (GzipOpenTailAU.tail resv D T L R m st d lb lbl fk lo B);first [eassumption|lia].
Qed.
End Native.
