(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: share the entry conditions and memory model across both source length conventions. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA DeflPremA TreesApiF6a FrameOccA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ImgShKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Buffers Effect Factor Mutable Resource Target Transfer Window.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require Import ZcStmtSAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Spatial Service.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require HookService.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require Import Entry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require Caller Spec Model Execution Denial.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcC2WrapE UncompressWrapE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Width StackWord.

Section Asan.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable RESV : list (Z * Z).
Variable INF_IMG : mem -> Prop.

Record call := mk_call {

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
  a4 : word;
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
  slc : option Z;
  dlen : Z;
  inb : list Z;
  junk : list byte;
  errv : word
}.

Section Widths.
Variable route : Width.route.
Definition depth_for (which : Width.route) := Width.select which ZC_STACK_A ZcC2WrapE.ZC_STACK_Z.

Definition native_pre_at s :=
  match s with mk_call mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk errv =>
    ZcC2WrapE.zc_preK AI RESV (depth_for route) L RNG d st LB LBL FK m errv ra sp tp fc lo UNZ_MALLOCS UNZ_FREE_RAS ZC_VER_U /\
    INF_IMG m /\
    bytes_at psegsAS m src (Stdio.to_bytes inb) /\
    Forall (fun b => 0 <= b < 256) inb /\
    zlength inb + 4 < 2^31 /\
    0 < src /\
    bytes_at psegsAS m (src - 4) (Stdio.to_bytes [0; 0; 0; 0]) /\
    rw_cells psegsAS m dst [CB (Z.to_nat dlen) junk] /\
    0 <= dlen < 2^31 /\
    0 < dst /\
    rw_cells psegsAS m dlc [C8 (wz dlen)] /\
    dlc mod 8 = 0 /\
    zc_clientA AI LB FK (bv_unsigned sp) (src - 4) (zlength inb + 4) /\
    zc_clientA AI LB FK (bv_unsigned sp) dst dlen /\
    zc_clientA AI LB FK (bv_unsigned sp) dlc 8 /\
    in_blocksSAE LB (src - 4) (zlength inb + 4) /\
    (in_blocksSAE LB dst dlen
       \/ in_fake_listSAE FK dst dlen) /\
    (src + zlength inb <= dst \/ dst + dlen <= src - 4) /\
    (dlc + 8 <= dst \/ dst + dlen <= dlc) /\
    (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) /\
    AddrAS.img_hi <= src - 4 /\
    AddrAS.img_hi <= dst /\
    AddrAS.img_hi <= dlc /\
    src + zlength inb <= 2^47 /\
    dst + dlen <= 2^47 /\
    dlc + 8 <= 2^47 /\
    slice_okSAE RNG m (src - 4) (zlength inb + 4) /\
    slice_okSAE RNG m dst (Z.max 1 dlen) /\
    Width.select route (slice_okSAE RNG m dlc 8) (UncompressWrapE.len_cellA RNG m dlc) /\
    Width.select route (in_fake_listSAE FK dlc 8) True /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 /\
    Width.select route (unz_window_sites L slc)
     ((forall ri, In ri [AddrAS.f_uncompress2_z + 0x3a8; AddrAS.f_uncompress2_z + 0x3ec] ->
          In [ABase.AMALLOC_PC; AddrAS.f_updatewindow + 0xd8; ri; bv_unsigned ra] (ABase.al_U L)) /\
      4096 <= bv_unsigned ra /\ bv_unsigned ra <> ABase.AMALLOC_PC /\
      bv_unsigned s0 <= bv_unsigned sp /\ bv_unsigned sp + 16 < ABase.al_top L) /\
    match slc with
    | None => Width.select route True False
    | Some slc => rw_cells psegsAS m slc [C8 (wz (zlength inb))] /\
        slc mod 8 = 0 /\
        0 < slc /\
        zc_clientA AI LB FK (bv_unsigned sp) slc 8 /\
        (slc + 8 <= dst \/ dst + dlen <= slc) /\
        (slc + 8 <= src - 4 \/ src + zlength inb <= slc) /\
        (slc + 8 <= dlc \/ dlc + 8 <= slc) /\
        AddrAS.img_hi <= slc /\
        slc + 8 <= 2^47 /\
        Width.select route (slice_okSAE RNG m slc 8) (UncompressWrapE.len_cellA RNG m slc)
    end end.

Definition start_at s :=
  match s with mk_call mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk errv =>
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz (match slc with Some addr => addr | None => zlength inb end)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz (match slc with Some _ => Width.select route A_UNCOMPRESS2 AddrAS.f_uncompress2_z | None => A_UNCOMPRESS end)) fc None m (seg_rom psegsAS)) end.

Definition post_at s (pair : Z * list Z * Z * Z * DS) (st' : PStateA) (rng' : footprint) (ms' : machine_state) :=
  match s with mk_call mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk errv => (        (fun (r : Z * list Z * Z * Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
           UncompressWrapE.zc_postuK AI (depth_for route) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d st LB LBL FK m
             (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) then wz 12 else errv) lo dst dlen dlc (cell slc)
             rcv out dlen' slen' d' s' RNG' ms')) pair st' rng' ms' end.

Definition req s := Execution.request_at (d s) (inb s) (dlen s).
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
    star_cfg psegsAS FOCore.alloc_forced_cfg (mkCfg (start_at s) (physical s)) tr (mkCfg ret actual) /\
    mrel allowed' last actual /\ m_halted last = None /\ minvA last /\
    post_at s (Spec.output r, sd_alloc_n after (zg_tick (Spec.final r))) st' rng' ret /\
    ms_mem ret = n.

Definition writes s := zcXA (dst s) (dlen s) (dlc s) (cell (slc s)).
Definition clients s := AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
  (map to_ablock (LB s ++ LBL s) ++ FK s) (bv_unsigned (sp s)).
Definition scratch s := Preserve.footprint (clients s) (writes s).
Definition environment s q :=
  q = req s /\ m_halted (world s) = None /\ minvA (world s) /\
  mrel (allowed s) (world s) (physical s) /\
  forall r, Spec.run q r -> available s r.

Definition source s := Resource.points_to (Window.interpret psegsAS (RNG s)
  (fun p _ => p - 4) (fun _ n => n + 4)) (src s) (inb s).
Definition destination s :=
  let access := Window.grant psegsAS (RNG s) in
  let length_at p := Width.select route (access p 8) (StackWord.slot psegsAS (RNG s) p) in
  Resource.Build_resource
    (Target.destination psegsAS (dst s) (dlen s) (dlc s) (cell (slc s)) (junk s) (zlength (inb s)))
    (Resource.both (access (dst s) (Z.max 1 (dlen s)))
      (Resource.both (length_at (dlc s))
        (match slc s with Some a => length_at a | None => Spatial.emp end))).
Definition stored s (r : Z * list Z * Z * Z) :=
  Target.stored psegsAS (dst s) (dlen s) (dlc s) (cell (slc s))
    (snd (fst (fst r))) (snd (fst r)) (snd r).

Definition extract s : Factor.factor (native_pre_at s) (Transfer.inputs m source destination s).
Proof.
  destruct s as [mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk errv].
  cbn [native_pre_at]. unfold Transfer.inputs, Transfer.monitor, Transfer.writable, destination.
  destruct route, slc as [slc|]; cbn [Width.select].
  - Buffers.extract psegsAS m src inb dst dlen dlc slc junk
      (slice_okSAE RNG m (src - 4) (zlength inb + 4) /\
      slice_okSAE RNG m dst (Z.max 1 dlen) /\ slice_okSAE RNG m dlc 8 /\ slice_okSAE RNG m slc 8).
  - Buffers.extract psegsAS m src inb dst dlen dlc 0 junk
      (slice_okSAE RNG m (src - 4) (zlength inb + 4) /\
      slice_okSAE RNG m dst (Z.max 1 dlen) /\ slice_okSAE RNG m dlc 8 /\ True).
  - unfold UncompressWrapE.len_cellA.
    let dslot := eval unfold StackWord.access in (StackWord.access psegsAS RNG m dlc) in
    let sslot := eval unfold StackWord.access in (StackWord.access psegsAS RNG m slc) in
    Buffers.extract psegsAS m src inb dst dlen dlc slc junk
      (slice_okSAE RNG m (src - 4) (zlength inb + 4) /\
      slice_okSAE RNG m dst (Z.max 1 dlen) /\ dslot /\ sslot).
  - unfold UncompressWrapE.len_cellA.
    let dslot := eval unfold StackWord.access in (StackWord.access psegsAS RNG m dlc) in
    Buffers.extract psegsAS m src inb dst dlen dlc 0 junk
      (slice_okSAE RNG m (src - 4) (zlength inb + 4) /\
      slice_okSAE RNG m dst (Z.max 1 dlen) /\ dslot /\ True).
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
  destruct s as [mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk errv].
  unfold clients, writes; cbn. intros (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H15 & H16 & H17 & H19 & H20 & H21 & H22 & H23 & H27 & H28 & H29 & H31 & H32 & H33 & H35 & H36 & H37 & H39 & H40 & H41 & Extra) a Range.
  change (src <= a < src + zlength inb) in Range.

  split.
  - right. right. left.
    match goal with H : in_blocksSAE LB (src - 4) _ |- _ =>
      destruct H as ([[p base] size] & B & Lo & Hi);
      exists (to_ablock (p, base, size)); split end.
    + rewrite map_app. apply in_or_app. left. apply in_or_app. left. now apply in_map.
    + change (base <= a < base + size). clear - Lo Hi Range. cbn in Lo, Hi. lia.
  - clear - Range H21 H23 H27 H31 Extra.
    destruct slc as [slc|]; cbn [cell] in *.
    + destruct Extra as (H12 & H13 & H14 & H18 & H24 & H25 & H26 & H30 & H34 & H38). unfold zcXA, A_hookStmt.hook_XA, PAEF_BLOCK, RERRNO_A. lia.
    + unfold zcXA, A_hookStmt.hook_XA, PAEF_BLOCK, RERRNO_A. lia.
Qed.

Lemma native_valid s : native_pre_at s -> Spec.valid (req s).
Proof.
  intro Pre.
  change (0 <= dlen s < 2^63 /\ Forall (fun b => 0 <= b < 256) (inb s)).
  destruct s as [mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk errv]. cbn in Pre |- *.
  destruct Pre as (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H15 & H16 & H17 & H19 & H20 & H21 & H22 & H23 & H27 & H28 & H29 & H31 & H32 & H33 & H35 & H36 & H37 & H39 & H40 & H41 & Extra).

  split; [lia|assumption].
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
  inv 2%nat (d s) (st s) (RNG s, allowed s) (world s) ->
  ready s (req s).
Proof.
  intros Pre Live Inv Rel Ops Credit.
  split; [reflexivity|]. split; [exact Pre|]. split; [exact Live|].
  split; [exact Inv|]. split; [exact Rel|].
  intros r R.
  destruct (Execution.log_complete _ _ _ _ _ _ _ _ _ _ Ops Credit (native_valid s Pre) R)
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
  split; [reflexivity|]. split; [exact Pre|]. split; [exact Live|].
  split; [exact Inv|]. split; [exact Rel|].
  intros r R.
  rewrite (Spec.deterministic _ _ _ R
    (Denial.first_denial (req s) Bad)).
  split; [exact (conj Account I)|].
  exists [], (d s), (st s), (world s). exact (conj eq_refl (conj eq_refl eq_refl)).
Qed.

Definition denied_site s Pre Live Inv Rel Account Bad :=
  standalone s (req s) (denied_ready s Pre Live Inv Rel Account Bad).

Definition response := (Z * list Z * Z * Z * DS * PStateA * footprint * machine_state)%type.

Definition satisfies s (r : response) :=
  let '(payload, st', rng', ret) := r in post_at s payload st' rng' ret.

Definition perform s (Q : response -> Prop) :=
  implMDA (RNG s) (zliftD (amallocD RESV) afreeD req_zc G0
    (fun hk => InflateHead.uncompress2_hm ivar_16 hk (dlen s) (inb s) (zlength (inb s))) (d s)) (st s) (fun pair st' rng' ret => Q (pair, st', rng', ret)) (start_at s).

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
  destruct s as [mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk errv]. cbn [post_at] in Post.
  destruct res as [[[code out] len] used].
  unfold UncompressWrapE.zc_postuK in Post.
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
    (fun hk => InflateHead.uncompress2_hm ivar_16 hk (dlen s) (inb s) (zlength (inb s))) (d s)) (st s) (post_at s) (start_at s).
Proof.
  intros H s P. exact (Transfer.lower m scratch source destination native_pre_at extract
    covered separated perform satisfies (fun r => ms_mem (snd r)) produced perform_mono H s P).
Qed.

Theorem from_machine (machine_call : forall s, native_pre_at s ->
  implMDA (RNG s) (zliftD (amallocD RESV) afreeD req_zc G0
    (fun hk => InflateHead.uncompress2_hm ivar_16 hk (dlen s) (inb s) (zlength (inb s))) (d s))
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
  destruct (Model.total (req s)) as (r & R & _).
  destruct (Safe r R) as (S & tr & after & st' & last & Path).
  destruct (Execution.shadow (amallocD RESV) afreeD (d s) (inb s) (dlen s)
    r psegsAS AProto.fstepS (budget s) (RNG s) (allowed s) (st s) (post_at s)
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

Variable by_value : uncompress_stmtSAE AI RESV INF_IMG.
Variable implementation : uncompress2_stmtSAE AI RESV INF_IMG.

Lemma machine_call s : native_pre s ->
  implMDA (RNG s) (zliftD (amallocD RESV) afreeD req_zc G0
    (fun hk => InflateHead.uncompress2_hm ivar_16 hk (dlen s) (inb s) (zlength (inb s))) (d s))
    (st s) (post s) (start s).
Proof.
  destruct s as [mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk errv]. cbn [native_pre native_pre_at].
  intros (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H15 & H16 & H17 & H19 & H20 & H21 & H22 & H23 & H27 & H28 & H29 & H31 & H32 & H33 & H35 & H36 & H37 & H39 & H40 & H41 & Extra).
  destruct slc as [slc|].
  - destruct Extra as (H12 & H13 & H14 & H18 & H24 & H25 & H26 & H30 & H34 & H38).
    exact (implementation L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk errv H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41).
  - exact (by_value L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src dlen inb junk errv H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H15 H16 H17 H19 H20 H21 H22 H23 H27 H28 H29 H31 H32 H33 H35 H36 H37 H39 H40 H41).
Qed.

Theorem effect_verified : effects.
Proof. exact (from_machine Width.Wrapper machine_call). Qed.

Theorem verified : Spec.contract image.
Proof. exact (realize effect_verified). Qed.
End Asan.
