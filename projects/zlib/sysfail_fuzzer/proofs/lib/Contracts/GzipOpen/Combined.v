(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzCallAU GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require GzipPinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Ports Granular.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Site Strings.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA.
Import Site.ShadowSite ListNotations.
Local Open Scope Z_scope.

Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
Section Adapter.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation native_pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation pin := (GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
#[local] Abbreviation native_result := (@GzOpenSAU.gz_open_post_atA rc (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

#[local] Abbreviation caller := (@entry ABase.alayout ABase.ablock).
Definition pathname : Prop :=
  forall D T L R m st d lb lbl fk lo B path mode pid base capacity c slot room
  ra sp gp tp t0 t1 t2 s0 s1 pathw modew a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc,
  32944<=D -> 2<=T -> bv_unsigned pathw<>0 -> bv_unsigned modew<>0 -> bv_unsigned s0<>bv_unsigned sp-176+8 ->
  GzOpenSAU.gz_open_unwA L m sp s0 -> native_pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  GzipPinAU.prefix_clean m ->
  In (ABase.HB pid base capacity) (GzCallAU.gz_blocksA lb lbl fk) ->
  base<=bv_unsigned pathw -> bv_unsigned pathw+Z.of_nat (length path)+1<=base+capacity ->
  bytes_at psegsAUS m (bv_unsigned pathw) (map (Z_to_bv 8) path++[Z_to_bv 8 0]) -> Forall (fun x=>0<x<256) path ->
  Z.of_nat (length path)<=GzPathS.GZ_PATH_MAX ->
  In (ABase.mkABlock (ABase.ABFake c) slot room) fk -> (slot+room) mod 8=0 ->
  slot<=bv_unsigned modew -> bv_unsigned modew+Z.of_nat (length (mode++[0]))<=slot+room ->
  bytes_at psegsAUS m (bv_unsigned modew) (map (Z_to_bv 8) (mode++[0])) -> Forall (fun x=>0<x<256) mode ->
  GzOpenSAU.str_shA R m (bv_unsigned modew) (Z.of_nat (length (mode++[0]))) (Z.of_nat (length (mode++[0]))) ->
  ImplA.implMDA R (GzOpenSAU.gz_open_zA resv path (-1) mode d) st
    (native_result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 pathw modew a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_gzopen) fc None m (seg_rom psegsAUS)).

Definition descriptor : Prop :=
  forall D T L R m st d lb lbl fk lo B fd mode
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fdw modew F fc
    c slot room t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  32976<=D -> 3<=T -> bv_signed fdw=fd -> -2^31<=fd<2^31 -> bv_unsigned modew<>0 ->
  pin m tp -> GzipPinAU.prefix_clean m -> native_pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  In (ABase.mkABlock (ABase.ABFake c) slot room) fk -> (slot+room) mod 8=0 ->
  slot<=bv_unsigned modew -> bv_unsigned modew+Z.of_nat (length (mode++[0]))<=slot+room ->
  bytes_at psegsAUS m (bv_unsigned modew) (map (Z_to_bv 8) (mode++[0])) -> Forall (fun x=>0<x<256) mode ->
  GzOpenSAU.str_shA R m (bv_unsigned modew) (Z.of_nat (length (mode++[0]))) (Z.of_nat (length (mode++[0]))) ->
  ImplA.implMDA R (GzOpenSAU.gzdopen_zA resv fd mode d) st
    (native_result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 fdw modew a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_gzdopen) fc None m (seg_rom psegsAUS)).

Definition native (byfd : bool) := if byfd then descriptor else pathname.
Definition input (byfd : bool) (t : caller) : request :=
  ((if byfd then Descriptor (fd t) else Path (name t)), mode t).

Definition valid (byfd : bool) (t : caller) : Prop.
Proof.
  destruct byfd.
  - let ty := fd_at descriptor t in read_pre ty.
  - let ty := path_at pathname t in read_pre ty.
Defined.

Definition post (t : caller) (out : @response result) : Prop.
Proof. let ty := path_at pathname t in GzipShadow.read_post ty out. Defined.

Definition initial (byfd : bool) (t : caller) : machine_state.
Proof.
  destruct byfd.
  - let ty := fd_at descriptor t in GzipShadow.read_start ty.
  - let ty := path_at pathname t in GzipShadow.read_start ty.
Defined.

Definition state_bytes (t : caller) :=
  C.gzc_aclientA AI (GzCallAU.gz_blocksA (blocks t) (owned t) (frames t)) (bv_unsigned (x2 (r t))).
Definition changes (t : caller) a :=
  False \/ GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (x4 (r t)) a.

Definition machine (k : bool) : Hooked.layout request program.
Proof.
  refine (GzipShadow.image DAUSImg.psegsAUS AProto.fstepS
    resv world range process (initial k) (fun t => mem (r t))
    (fun _ (p : program) => p) (input k)
    state_bytes changes (valid k) post _).
  intros t [[[[value d] st] rng] ms] H.
  hnf in H.
  cbn [fst snd] in H.
  Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
  match goal with K : context [GzOpenSAU.cpostA] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (Keep a Range Client Outside)) end.
Defined.

Definition image (k : bool) : layout.
Proof.
  refine (Spec.bind (machine k) (fun t => bv_unsigned (x10 (r t)))
    (fun t => bv_unsigned (x11 (r t))) (fun t => Granular.interpret psegsAUS (range t) LayoutA.amem_rng) _).
  intro t.
  Strings.inputs k t valid psegsAUS (mem (r t)) (bv_unsigned (x10 (r t)))
    (bv_unsigned (x11 (r t))) (fd t) (name t) (mode t) (Granular.interpret psegsAUS (range t) LayoutA.amem_rng).
  all: Strings.shadow.
Defined.

Theorem lift k : native k -> contract (image k).
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  destruct k; hnf in Run; apply_premises Run Valid.
Qed.

Theorem lower k : contract (image k) -> native k.
Proof.
  intro H. destruct k.
  - intros D T L R m st d lb lbl fk lo B file bits
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fdw modew F fc
      c slot0 size t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
    pack_premises ltac:(fun facts =>
      Leaf.with_registers ltac:(fun rs tag k =>
        exact (Ports.lower _ _ H (@here ABase.alayout ABase.ablock D T L R rs st d lb lbl fk
          0%N 0 0 c slot0 size nil file bits lo B) facts))).
  - intros D T L R m st d lb lbl fk lo B path bits id origin cap c slot0 size
      ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc.
    pack_premises ltac:(fun facts =>
      Leaf.with_registers ltac:(fun rs tag k =>
        exact (Ports.lower _ _ H (@here ABase.alayout ABase.ablock D T L R rs st d lb lbl fk
          id origin cap c slot0 size path 0 bits lo B) facts))).
Qed.
End Adapter.
