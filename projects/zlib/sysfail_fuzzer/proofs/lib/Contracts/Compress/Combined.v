(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA DeflPremA TreesApiF6a FrameOccA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AKitDefs.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Buffers Effect Factor Mutable Resource Target Transfer Window.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import CompressClientStmtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Caller.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Import Entry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Service.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Allocator.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Spec Model Hooks Execution ShadowExecution.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientWrapAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Width StackWord.

Section Combined.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable RESV : list (Z * Z).

Record call := mk_call {
  mode : operation;
  world : State.Model;
  physical : State.Model;
  allowed : alw;
  budget : nat;
  L : alayout;
  RNG : footprint;
  d : DS;
  st : PStateA;
  LB : list ablk3;
  LBL : list ablk3;
  FK : list ablock;
  m : mem;
  ra : word;
  sp : word;
  gp : word;
  tp : word;
  t0 : word;
  t1 : word;
  t2 : word;
  s0 : word;
  s1 : word;
  a5 : word;
  a6 : word;
  a7 : word;
  s2 : word;
  s3 : word;
  s4 : word;
  s5 : word;
  s6 : word;
  s7 : word;
  s8 : word;
  s9 : word;
  s10 : word;
  s11 : word;
  t3 : word;
  t4 : word;
  t5 : word;
  t6 : word;
  FR : bvmap 5 word;
  fc : bv 32;
  lo : Z;
  dst : Z;
  dlc : Z;
  src : Z;
  dlen : Z;
  level : Z;
  inb : list Z;
  junk : list byte;
  errv : word
}.

Section Widths.
Variable route : Width.route.
Definition depth_for (which : Width.route) := Width.select which ZC_STACK_A CompressClientWrapAU.ZC_STACK_Z.

Definition native_pre_at s :=
  match s with mk_call default_arg mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv => CompressClientWrapAU.zc_preK AI RESV (depth_for route) L RNG d st LB LBL FK m errv ra sp tp fc lo ZC_DMALLOCS D2W_FREE_RAS_SAE ZC_VER_C /\
    TreesApiF6a.trees_tab_shz m /\
    DeflPremA.dcfg_okA m /\
    Ck6aStmt.ck_tabs_shz0 m /\
    Width.select route (zc_cbufsA AI) (CompressClientWrapAU.zc_cbufsZ AI) RNG m LB FK sp dst dlc src dlen inb junk /\
    -1 <= level <= 9 /\
    match default_arg with DefaultLevel _ => Width.select route (level = -1) False | ExplicitLevel => True end end.

Definition start_at s :=
  match s with mk_call default_arg mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv =>
    match default_arg with
    | ExplicitLevel => (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz (zlength inb)) (wz level) a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz (Width.select route A_COMPRESS2 AddrAUS.f_compress2_z)) fc None m (seg_rom psegsAUS))
    | DefaultLevel a4 => (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz (zlength inb)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_COMPRESS) fc None m (seg_rom psegsAUS))
    end end.

Definition post_at s (pair : Z * list Z * Z * DS) (st' : PStateA) (rng' : footprint) (ms' : machine_state) :=
  match s with mk_call default_arg mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv => (        (fun (r : Z * list Z * Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => let '(res, d') := r in let '(rcv, out, dlen') := res in
           CompressClientWrapAU.zc_postK AI (depth_for route) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d st LB LBL FK m
             (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d) then wz 12 else errv) lo dst dlen dlc 0
             rcv out dlen' 0 d' s' RNG' ms')) pair st' rng' ms' end.

Definition req s := Hooks.request_at (d s) (inb s) (dlen s) (level s).
Definition log_call s r := Execution.callbacks (amallocD RESV) afreeD (d s) r (st s).
Definition path s r tr after st' last :=
  tpath nstepA (log_call s r) (world s) tr (Exc.Ok ((tt, after), st')) last.

Definition available s r :=
  tsafeA nstepA (nsafeA (budget s)) AProto.fstepS (budget s)
    (RNG s) (allowed s) (log_call s r) (world s) /\
  exists tr after st' last, path s r tr after st' last.

Definition ready s q :=
  q = req s /\ native_pre_at s /\ m_halted (world s) = None /\ minvA (world s) /\
  mrel (allowed s) (world s) (physical s) /\
  forall r, Spec.run q r -> available s r.

Definition returned s r n :=
  exists tr after st' last ret actual rng' allowed',
    path s r tr after st' last /\
    star_cfg psegsAUS FOCore.alloc_forced_cfg (mkCfg (start_at s) (physical s)) tr (mkCfg ret actual) /\
    mrel allowed' last actual /\ m_halted last = None /\ minvA last /\
    post_at s (Spec.output r, sd_alloc_n after (zg_tick (Spec.final r))) st' rng' ret /\
    ms_mem ret = n.

Definition writes s := zcXA (dst s) (dlen s) (dlc s) 0.
Definition clients s := AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
  (map to_ablock (LB s ++ LBL s) ++ FK s) (bv_unsigned (sp s)).
Definition scratch s := Preserve.footprint (clients s) (writes s).
Definition environment s q :=
  q = req s /\ m_halted (world s) = None /\ minvA (world s) /\
  mrel (allowed s) (world s) (physical s) /\
  forall r, Spec.run q r -> available s r.

Definition source s := Resource.points_to (Window.interpret psegsAUS (RNG s)
  (fun p _ => p) (fun _ n => Z.max 1 n)) (src s) (inb s).
Definition destination s :=
  let access := Window.grant psegsAUS (RNG s) in
  Resource.Build_resource
    (Target.destination psegsAUS (dst s) (dlen s) (dlc s) 0 (junk s) (zlength (inb s)))
    (Resource.both (access (dst s) (Z.max 1 (dlen s)))
      (Resource.both (Width.select route (access (dlc s) 8)
        (StackWord.slot psegsAUS (RNG s) (dlc s))) Spatial.emp)).
Definition stored s (r : Z * list Z * Z) :=
  Target.stored psegsAUS (dst s) (dlen s) (dlc s) 0
    (snd (fst r)) (snd r) 0.

Definition extract s : Factor.factor (native_pre_at s) (Transfer.inputs m source destination s).
Proof.
  destruct s as [default_arg mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv].
  cbn [native_pre_at]. unfold Transfer.inputs, Transfer.monitor, Transfer.writable, destination.
  destruct route; cbn [Width.select].
  - unfold zc_cbufsA.
    Buffers.extract psegsAUS m src inb dst dlen dlc 0 junk
      (slice_okSAE RNG m src (Z.max 1 (zlength inb)) /\
      slice_okSAE RNG m dst (Z.max 1 dlen) /\ slice_okSAE RNG m dlc 8 /\ True).
  - unfold CompressClientWrapAU.zc_cbufsZ.
    let slot := eval unfold StackWord.access in (StackWord.access psegsAUS RNG m dlc) in
    Buffers.extract psegsAUS m src inb dst dlen dlc 0 junk
      (slice_okSAE RNG m src (Z.max 1 (zlength inb)) /\
      slice_okSAE RNG m dst (Z.max 1 dlen) /\ slot /\ True).
Defined.

Lemma covered s x : Spatial.support (Resource.payload (destination s)) x -> scratch s x.
Proof.
  intros [B | [L | U]] [_ N]; apply N; [left | right; left | right; right; left]; assumption.
Qed.

Definition image_at :=
  Transfer.layout m scratch source destination native_pre_at extract covered environment returned
    (fun s r => stored s (Spec.output r)) (fun _ _ _ h => h).

Lemma source_safe s : native_pre_at s ->
  forall a, src s <= a < src s + zlength (inb s) ->
    clients s a /\ ~ writes s a.
Proof.
  destruct s as [default_arg mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv].
  unfold clients, writes; cbn. intros (H0 & H1 & H2 & H3 & H4 & H5 & Choice) a Range.
  change (src <= a < src + zlength inb) in Range.
  destruct route; cbn [Width.select] in H4;
    [unfold zc_cbufsA in H4 | unfold CompressClientWrapAU.zc_cbufsZ in H4]; decompose [and] H4.
  all: split; [right; right; left | unfold zcXA, A_hookStmt.hook_XA, PAEF_BLOCK, RERRNO_A; lia].
  all: match goal with
       | X : ?start <= ?a0 < _,
         H : exists p A n, In (p, A, n) _ /\ A <= ?start - 1 /\ _ |- _ =>
         destruct H as (p & base & size & B & Lo & Hi);
         exists (to_ablock (p, base, size)); split;
         [rewrite map_app; apply in_or_app; left; apply in_or_app; left; now apply in_map
         |change (base <= a0 < base + size); clear - Lo Hi X; cbn in Lo, Hi; lia]
       end.
Qed.

Lemma native_valid s : native_pre_at s -> Spec.valid (req s).
Proof.
  intro Pre.
  change (0 <= dlen s < 2^63 /\ Forall (fun b => 0 <= b < 256) (inb s)).
  destruct s as [default_arg mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv]. cbn in Pre |- *.
  destruct Pre as (H0 & H1 & H2 & H3 & H4 & H5 & Choice).
  destruct route; cbn [Width.select] in H4;
    [unfold zc_cbufsA in H4 | unfold CompressClientWrapAU.zc_cbufsZ in H4]; decompose [and] H4.
  all: (
    split; [lia|assumption]
  ).
Qed.

Lemma site_valid_at q (site : Mutable.site image_at q) : Spec.valid q.
Proof.
  destruct (Transfer.at_site _ _ _ _ _ _ _ _ _ _ _ q site) as [P [Eq _]].
  rewrite Eq. exact (native_valid _ P).
Qed.

Lemma separated s : native_pre_at s ->
    Spatial.apart (scratch s) (Spatial.support (Resource.payload (source s))).
Proof. intros P x W X. exact (W (source_safe s P _ X)). Qed.

Definition framed s q (P : ready s q) :=
  Transfer.framed m scratch source destination native_pre_at extract covered separated
    environment returned (fun s r => stored s (Spec.output r)) (fun _ _ _ h => h)
    s q (proj1 (proj2 P)) (conj (proj1 P) (proj2 (proj2 P))).
Definition standalone s q (P : ready s q) :=
  framed s q P Spatial.emp I (fun _ _ x => x) (fun _ _ x => x).


Lemma provisioned s inv :
  native_pre_at s -> m_halted (world s) = None -> minvA (world s) ->
  mrel (allowed s) (world s) (physical s) ->
  HookService.provider (Service.shadow (budget s) AProto.fstepS) (amallocD RESV) afreeD inv ->
  inv 5%nat (d s) (st s) (RNG s, allowed s) (world s) ->
  ready s (req s).
Proof.
  intros Pre Live Inv Rel Ops Credit.
  split; [reflexivity|]. split; [exact Pre|]. split; [exact Live|].
  split; [exact Inv|]. split; [exact Rel|].
  intros r R.
  destruct (Allocator.log_complete _ _ _ _ _ _ _ _ _ _ Ops Credit (native_valid s Pre) R)
    as (Safe & [[[] after] st'] & p' & last & tr & Path & _).
  split; [exact (Service.shadow_safe _ _ _ _ _ _ _ Safe)|].
  exists tr, after, st', last. exact Path.
Qed.

Lemma denied_ready s :
  native_pre_at s -> m_halted (world s) = None -> minvA (world s) -> mrel (allowed s) (world s) (physical s) -> acct_ok (budget s) (RNG s) (allowed s) (world s) ->
  ZLogCompress.den (d_alloc_n (d s)) (d_sched32 (d s)) (d_cfg (d s)) 0 = true ->
  ready s (req s).
Proof.
  intros Pre Live Inv Rel Account Bad.
  assert (LV : -1 <= level s <= 9).
  { destruct s as [default_arg mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv]. cbn [native_pre_at] in Pre.
    destruct Pre as (H0 & H1 & H2 & H3 & H4 & H5 & Choice). assumption. }
  split; [reflexivity|]. split; [exact Pre|]. split; [exact Live|].
  split; [exact Inv|]. split; [exact Rel|].
  intros r R.
  rewrite (Spec.deterministic _ _ _ R
    (Model.first_denial (req s) (Model.valid_level _ LV) Bad)).
  split; [exact (conj Account I)|].
  exists [], (d s), (st s), (world s). exact (conj eq_refl (conj eq_refl eq_refl)).
Qed.

Definition denied_site s Pre Live Inv Rel Account Bad :=
  standalone s (req s) (denied_ready s Pre Live Inv Rel Account Bad).

Definition response := (Z * list Z * Z * DS * PStateA * footprint * machine_state)%type.

Definition satisfies s (r : response) :=
  let '(payload, st', rng', ret) := r in post_at s payload st' rng' ret.

Definition perform s (Q : response -> Prop) :=
  implMDA (RNG s) (zliftD (amallocD RESV) afreeD req_zc G0
    (fun hk => Deflate.compress2_m hk (dlen s) (inb s) (level s)) (d s)) (st s) (fun pair st' rng' ret => Q (pair, st', rng', ret)) (start_at s).

Lemma perform_mono : Effect.monotone perform.
Proof.
  intros s Q Q' Run Refine. unfold perform in *.
  unfold implMDA in *.
  eapply implF_epost_mono; [exact Run|].
  intros [pair st'] rng' ret. exact (Refine (pair, st', rng', ret)).
Qed.

Definition produced s (r : response) := stored s (fst (fst (fst (fst r)))).

Definition effects_at := Transfer.effects m scratch source destination
  native_pre_at extract perform satisfies (fun r => ms_mem (snd r)) produced.

Lemma post_frame s pair st' rng' ret : post_at s pair st' rng' ret ->
  Spatial.holds (stored s (fst pair)) (ms_mem ret) /\
  Spatial.modifies (scratch s) (m s) (ms_mem ret).
Proof.
  intros Post. destruct pair as [res d'].
  destruct s as [default_arg mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv]. cbn [post_at] in Post.
  destruct res as [[code out] len].
  unfold CompressClientWrapAU.zc_postK in Post.
  repeat match type of Post with
    | ex _ => destruct Post as [? Post]
    | _ /\ _ => destruct Post as [? Post]
  end.
  subst ret. split.
  { split; [assumption|]. split; [assumption|]. split; [eexists; eassumption|].
    split; assumption. }
  apply Preserve.preserve. intros a B C W.
  match goal with H : forall x : Z, _ -> _ -> _ -> _ /\ _ |- _ =>
    exact (proj1 (H a B C W)) end.
Qed.

Lemma lower_at : effects_at -> forall s, native_pre_at s ->
  implMDA (RNG s) (zliftD (amallocD RESV) afreeD req_zc G0
    (fun hk => Deflate.compress2_m hk (dlen s) (inb s) (level s)) (d s)) (st s) (post_at s) (start_at s).
Proof.
  intros H s P. exact (Transfer.lower m scratch source destination native_pre_at extract
    covered separated perform satisfies (fun r => ms_mem (snd r)) produced perform_mono H s P).
Qed.

Theorem from_machine (machine_call : forall s, native_pre_at s ->
  implMDA (RNG s) (zliftD (amallocD RESV) afreeD req_zc G0
    (fun hk => Deflate.compress2_m hk (dlen s) (inb s) (level s)) (d s))
    (st s) (post_at s) (start_at s)) : effects_at.
Proof.
  apply Transfer.lift; [exact perform_mono|exact (fun _ _ _ h => h)| |].
  - intros s [[[pair st'] rng'] ret]. exact (post_frame s pair st' rng' ret).
  - intros s P. exact (machine_call s P).
Qed.

Theorem realize_at (H : effects_at) : Spec.contract image_at.
Proof.
  intros s q V [A (Eq & Live & Inv & Rel & Safe)] Dst Src _.
  pose proof (proj2 (Transfer.split m source destination native_pre_at extract s)
    (conj A (conj Src Dst))) as Pre. subst q.
  destruct (Model.total (req s) V) as (r & R & _).
  destruct (Safe r R) as (S & tr & after & st' & last & Path).
  destruct (ShadowExecution.execution (amallocD RESV) afreeD (d s) (inb s) (dlen s) (level s)
    r psegsAUS AProto.fstepS (budget s) (RNG s) (allowed s) (st s) (post_at s)
    (start_at s) (world s) (physical s) tr after st' last
    R (lower_at H s Pre) Live Inv S Rel Path)
    as (ret & actual & rng' & al' & Steps & Post & M & L' & I').
  assert (Ret : returned s r (ms_mem ret)).
  { exists tr, after, st', last, ret, actual, rng', al'. exact (conj Path (conj Steps (conj M (conj L' (conj I' (conj Post eq_refl)))))). }
  exists r, (ms_mem ret). split; [exact R|]. split; [exact Ret|].
  exact (post_frame s _ st' rng' ret Post).
Qed.
End Widths.

Definition native_pre := native_pre_at Width.Wrapper.
Definition start := start_at Width.Wrapper.
Definition effects := effects_at Width.Wrapper.
Definition realize := realize_at Width.Wrapper.
Definition lower := lower_at Width.Wrapper.
Definition image := image_at Width.Wrapper.
Definition site_valid := site_valid_at Width.Wrapper.
Definition post := post_at Width.Wrapper.

Variable default_impl : compress_stmtSAE AI RESV.
Variable implementation : compress2_stmtSAE AI RESV.

Lemma machine_call s : native_pre s ->
  implMDA (RNG s) (zliftD (amallocD RESV) afreeD req_zc G0
    (fun hk => Deflate.compress2_m hk (dlen s) (inb s) (level s)) (d s))
    (st s) (post s) (start s).
Proof.
  destruct s as [default_arg mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv]. cbn [native_pre native_pre_at].
  intros (H0 & H1 & H2 & H3 & H4 & H5 & Choice).
  destruct default_arg as [a4|].
  - change (level = -1) in Choice. subst level. exact (default_impl L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src dlen inb junk errv H0 H1 H2 H3 H4).
  - exact (implementation L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv H0 H1 H2 H3 H4 H5).
Qed.

Theorem effect_verified : effects.
Proof. exact (from_machine Width.Wrapper machine_call). Qed.

Theorem verified : Spec.contract image.
Proof. exact (realize effect_verified). Qed.
End Combined.
