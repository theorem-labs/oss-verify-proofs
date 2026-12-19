(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzCallAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAU GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require GzipPinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLayoutBinder.
Import Site.ShadowSite.
Local Open Scope Z_scope.

Module C := GzCallInstSAU.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Variable depth : Z.
Variable retained : (word -> option byte) -> Prop.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation rd := (GzReadSAUW2.rdo_contractBKDHA (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
  C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
  (fun L=>AMalloc_iface.aresv_ok L resv) (C.gzc_aclientA AI)
  resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
#[local] Abbreviation pin := (GzipPinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Definition canonical := @GzReadSAUW2C.gz_fetch_stmtSAUW2K rc
  (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv)
  (C.gzc_aclientA AI) AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA.
Definition machine_fetch : Prop :=
  ltac:(let orig := eval unfold canonical,GzReadSAUW2C.gz_fetch_stmtSAUW2K in (canonical depth) in
    lazymatch orig with context Ctx [GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU] =>
      let runtime := context Ctx [pin] in exact runtime end).
Definition native (k : task) : Prop :=
  forall (p : Z) (g : gzst) (a1 a2 : word),
  match k with
  | Refill => rd depth GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_avail (fun hk=>model Refill g hk)
    fst p g (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rhinv h /\ 0<gz_size h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ gz_how h<>COPY)
    (fun _=>True) (fun m _ tp=>pin m tp) GzReadP.no_buf snd (fun _ _=>True)
    (fun r m L mf Lf=>GzReadSAUW2.rd_hpostW2A GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA snd p r mf Lf /\
       GzReadSAUW2.blk_mkeepA g (snd r) L Lf /\
       (forall a,p+160<=a<p+172 -> mf (Mem.wa a)=m (Mem.wa a)) /\
       (forall bo oo k,gz_out g=Some (bo,oo) -> L bo=Some k -> forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> mf (Mem.wa a)=m (Mem.wa a)))
  | Inspect => rd depth GzReadP.GZLOOK_TICKS_S AddrAUS.f_gz_look (fun hk=>model Inspect g hk) fst p g
    (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rinv h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h /\ gz_how h=LOOK /\
       GzBoundS.gz_sum h<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP)
    (GzReadSAUW2.rd_f2sA g) (fun m _ tp=>pin m tp /\ retained m) GzReadP.no_buf snd
    (fun r dx=>GzReadSAUW2.rd_f2sA (snd r) dx)
    (fun r _ table0 mx table1=>GzReadSAUW2.rd_hpostW2A GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA snd p r mx table1 /\ GzReadSAUW2.blk_mkeepA g (snd r) table0 table1 /\
       GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r) /\ retained mx)
  | Fetch f => ltac:(let ty := at_arguments machine_fetch (p,g,a1,a2,f) in
      lazymatch ty with _ -> ?body => exact body end)
  end.

#[local] Abbreviation caller := (@entry ABase.alayout ABase.ablock).
Section Registers.
Variable arg1 arg2 : word.
Ltac statement_at k t :=
  let rs := constr:(r t) in
  let body := at_arguments (native k) (ptr t,stream t,arg1,arg2) in
  at_arguments body (arena t,range t,world t,process t,blocks t,owned t,frames t,mem rs,rs,low t,budget t).

Definition pre (k : task) (t : caller) : Prop.
Proof.
  destruct k as [| |f].
  - let ty := statement_at Refill t in read_pre ty.
  - let ty := statement_at Inspect t in read_pre ty.
  - let ty := statement_at (Fetch f) t in read_pre ty.
Defined.

Definition post (k : task) (t : caller) (out : @response result) : Prop.
Proof.
  destruct k as [| |f].
  - let ty := statement_at Refill t in GzipShadow.read_post ty out.
  - let ty := statement_at Inspect t in GzipShadow.read_post ty out.
  - let ty := statement_at (Fetch f) t in GzipShadow.read_post ty out.
Defined.

Definition initial (k : task) (t : caller) : machine_state.
Proof.
  destruct k as [| |f].
  - let ty := statement_at Refill t in GzipShadow.read_start ty.
  - let ty := statement_at Inspect t in GzipShadow.read_start ty.
  - let ty := statement_at (Fetch f) t in GzipShadow.read_start ty.
Defined.

Definition state_bytes (t : caller) :=
  C.gzc_aclientA AI (GzCallAU.gz_blocksA (blocks t) (owned t) (frames t)) (bv_unsigned (x2 (r t))).
Definition changes (t : caller) a :=
  (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/ GzReadP.no_buf a) \/
  GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (x4 (r t)) a.

Definition machine (k : task) : Hooked.layout request program.
Proof.
  refine (GzipShadow.image DAUSImg.psegsAUS AProto.fstepS
    resv world range process (initial k) (fun t => mem (r t))
    (fun t (p : program) => p) stream
    state_bytes changes (pre k) (post k) _).
  intros t [[[[[value g] d] st] rng] ms] H.
  destruct k; hnf in H; cbn [fst snd] in H.
  all: Operation.expose_memory H ms; apply Preserve.preserve; intros a Range Client Outside;
  match goal with K : context [GzCallAU.gz_call_postA] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (Keep a Range Client Outside)) end.
Defined.

Definition image (k : task) : layout.
Proof.
  let build k := Fields.checked (fun g : request => g) (machine k) psegsAUS
    (fun t : caller => ptr t) (fun t : caller => stream t) (fun t : caller => r t)
    (pre k) (fun v : result => snd v) in
    destruct k as [| |f]; [build Refill | build Inspect | build (Fetch f)].
  all: first
    [ unfold pre, GzReadSAU.repA; Fields.extract GzStateAU.gzrepA
    | unfold GzReadSAUW2.rd_hpostW2A, GzReadSAU.rd_hpostA, GzReadSAU.repA in *;
      Fields.recover GzStateAU.gzrepA ].
Defined.

End Registers.

Definition stages k := forall a1 a2, contract k (image a1 a2 k).

Theorem lift k : native k -> stages k.
Proof.
  intros Run arg1 arg2. apply Ports.lift. intros t Valid.
  destruct k; hnf in Run; specialize (Run (ptr t) (stream t) arg1 arg2);
    hnf in Run; apply_premises Run Valid.
Qed.

Theorem lower k : stages k -> native k.
Proof.
  intro H. destruct k; intros p g arg1 arg2; intros until B;
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ (H arg1 arg2) (@here ABase.alayout ABase.ablock L RNG rs st d LB LBL FK p g lo B) facts))).
Qed.

Section Registered.
Variable allowed : ABase.alayout -> list ABase.ablock -> Prop.

Definition indexed : Prop :=
  ltac:(GzipLayoutBinder.after_layout machine_fetch ABase.alayout (list ABase.ablock) allowed).
Definition selected f arg1 arg2 :=
  GzipState.Spec.restrict (fun g => g) (image arg1 arg2 (Fetch f))
    (fun t : caller => allowed (arena t) (frames t)).
Definition fetch := forall f, enough f -> forall a1 a2, contract (Fetch f) (selected f a1 a2).

Theorem lift_fetch : indexed -> fetch.
Proof.
  intros Run f F arg1 arg2. apply Ports.lift. intros t [Layout Valid].
  specialize (Run (ptr t) (stream t) arg1 arg2 f F (arena t) (range t)
    (world t) (process t) (blocks t) (owned t) (frames t) (mem (r t)) Layout).
  hnf in Run. apply_premises Run Valid.
Qed.

Theorem lower_fetch : fetch -> indexed.
Proof.
  intros H p g arg1 arg2 f F L R d st lb lib fk m Layout. intros until B.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ (H f F arg1 arg2)
        (@here ABase.alayout ABase.ablock L R rs st d lb lib fk p g lo B)
        (conj Layout facts)))).
Qed.
End Registered.
End Adapter.
