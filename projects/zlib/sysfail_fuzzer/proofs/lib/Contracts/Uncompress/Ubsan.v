(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZcStmtDU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Buffers Effect Factor Mutable Resource Target Transfer.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZcStmtDUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Spatial Service.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require HookService.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require Import Entry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require Caller Spec Model Execution Denial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require FOCore.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Width.

Section Ubsan.
Context {rc : runConstT}.

Record call := mk_call {

  world : State.Model;
  d : DS;
  st : PState;
  LB : list block;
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
  ab : Z;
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

Definition native_pre_at s :=
  match s with mk_call mo d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab dst dlc src slc dlen inb junk errv =>
    RHEAP st LB m /\
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d /\
    rw_cells psegsUS m RERRNO [C4 errv] /\
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried /\
    rauxv_ok m ab /\
    mem_inv psegsUS m /\
    stk psegsUS m lo (bv_unsigned sp) /\
    ATOP <= lo /\
    lo + Width.budget route ZC_STACK_U 48 <= bv_unsigned sp /\
    bv_unsigned sp <= ab /\
    ab <= 2^47 /\
    bv_unsigned sp mod 16 = 0 /\
    tp = Z_to_bv 64 RATP /\
    bv_unsigned ra mod 2 = 0 /\
    frm0 fc /\
    0 <= d_sched32 d < 2^32 /\
    0 <= d_alloc_n d /\
    d_alloc_n d + ZC_TICKS < 2^31 /\
    Forall (fun b => 0 <= b < 256) (d_cfg d) /\
    bytes_at psegsUS m src (to_bytes inb) /\
    Forall (fun b => 0 <= b < 256) inb /\
    zlength inb + 4 < 2^31 /\
    0 < src /\
    rw_cells psegsUS m dst [CB (Z.to_nat dlen) junk] /\
    0 <= dlen < 2^31 /\
    0 < dst /\
    rw_cells psegsUS m dlc [C8 (Z_to_bv 64 dlen)] /\
    dlc mod 8 = 0 /\
    rclient_range LB (bv_unsigned sp) (src - 4) (zlength inb + 4) /\
    rclient_range LB (bv_unsigned sp) dst dlen /\
    rclient_range LB (bv_unsigned sp) dlc 8 /\
    (src + zlength inb <= dst \/ dst + dlen <= src - 4) /\
    (dlc + 8 <= dst \/ dst + dlen <= dlc) /\
    (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) /\
    ArmStmtSU.prelro_cells0 m /\
    (dst + dlen <= AddrUS.img_lo \/ AddrUS.img_hi <= dst) /\
    bytes_at psegsUS m (src - 4) (to_bytes [0; 0; 0; 0]) /\
    (dlc + 8 <= AddrUS.img_lo \/ AddrUS.img_hi <= dlc) /\
    (src + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= src - 4) /\
    dst + dlen <= ab /\
    dlc + 8 <= ab /\
    src + zlength inb <= ab /\
    match slc with
    | None => Width.select route True False
    | Some slc => rw_cells psegsUS m slc [C8 (Z_to_bv 64 (zlength inb))] /\
        slc mod 8 = 0 /\
        0 < slc /\
        rclient_range LB (bv_unsigned sp) slc 8 /\
        (slc + 8 <= dst \/ dst + dlen <= slc) /\
        (slc + 8 <= src \/ src + zlength inb <= slc) /\
        (slc + 8 <= dlc \/ dlc + 8 <= slc) /\
        (slc + 8 <= AddrUS.img_lo \/ AddrUS.img_hi <= slc) /\
        slc + 8 <= ab
    end end.

Definition start_at s :=
  match s with mk_call mo d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab dst dlc src slc dlen inb junk errv =>
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 (match slc with Some addr => addr | None => zlength inb end)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 (match slc with Some _ => Width.select route U_UNCOMPRESS2 AddrUS.f_uncompress2_z | None => U_UNCOMPRESS end)) fc None m (seg_rom psegsUS)) end.

Definition native_post s (pair : Z * list Z * Z * Z * DS) (st' : PState) (ms' : machine_state) :=
  match s with mk_call mo d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab dst dlc src slc dlen inb junk errv => (        (fun (r : Z * list Z * Z * Z * DS) (st' : PState) (ms' : machine_state) => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
                          zc_postu_e d st LB m errv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d)) lo ab dst dlen dlc (cell slc) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' slen' d' st' ms')) pair st' ms' end.

Definition req s := Execution.request_at (d s) (inb s) (dlen s).

Definition post s (pair : Z * list Z * Z * Z * DS) st' ms' :=
  exists raw, snd pair = ZHooksSFacts.zc_errno_fix
    (ZHooksSFacts.zlog req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk (dlen s) (inb s) (zlength (inb s))) (d s)) raw /\
    native_post s (fst pair, raw) st' ms'.
Definition log_call s r := Execution.callbacks raw_malloc raw_free (d s) r (st s).
Definition path s r tr after st' last :=
  tpath nstep (log_call s r) (world s) tr (Ok ((tt, after), st')) last.

Definition available s r :=
  tsafe nstep nsafe (log_call s r) (world s) /\
  exists tr after st' last, path s r tr after st' last.

Definition ready s q :=
  q = req s /\ native_pre_at s /\ m_halted (world s) = None /\ minv (world s) /\
  forall r, Spec.run q r -> available s r.

Definition returned s r n :=
  exists tr after st' last ret,
    path s r tr after st' last /\
    star_cfg psegsUS FOCore.alloc_forced_cfg (mkCfg (start_at s) (world s)) tr (mkCfg ret last) /\
    post s (Spec.output r, Execution.exit_state r after) st' ret /\ ms_mem ret = n.

Definition writes s := zcX (dst s) (dlen s) (dlc s) (cell (slc s)).
Definition clients s := rclient_addr (LB s) (bv_unsigned (sp s)).
Definition scratch s := Preserve.footprint (clients s) (writes s).
Definition environment s q :=
  q = req s /\ m_halted (world s) = None /\ minv (world s) /\
  forall r, Spec.run q r -> available s r.

Definition source s := Resource.points_to (Resource.direct (seg_rom psegsUS)) (src s) (inb s).
Definition destination s := Buffers.destination psegsUS Buffers.plain
  (dst s) (dlen s) (dlc s) (slc s) (junk s) (zlength (inb s)).
Definition stored s (r : Z * list Z * Z * Z) :=
  Target.stored psegsUS (dst s) (dlen s) (dlc s) (cell (slc s))
    (snd (fst (fst r))) (snd (fst r)) (snd r).

Definition extract s : Factor.factor (native_pre_at s) (Transfer.inputs m source destination s).
Proof.
  destruct s as [mo d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab dst dlc src slc dlen inb junk errv].
  cbn [native_pre_at]. destruct slc as [slc|].
  - Buffers.extract psegsUS m src inb dst dlen dlc slc junk
      (True /\ True /\ True /\ True).
  - Buffers.extract psegsUS m src inb dst dlen dlc 0 junk
      (True /\ True /\ True /\ True).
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
  destruct s as [mo d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab dst dlc src slc dlen inb junk errv].
  unfold clients, writes; cbn. intros (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H31 & H32 & H33 & H35 & H36 & H37 & H41 & H42 & H43 & H44 & H46 & H47 & H48 & H50 & Extra) a Range.
  change (src <= a < src + zlength inb) in Range.

  split.
  - apply (rclient_range_addr LB (bv_unsigned sp) (src - 4) (zlength inb + 4) a); [eassumption|clear - Range; lia].
  - clear - Range H35 H37 H46 H50 Extra.
    destruct slc as [slc|]; cbn [cell] in *.
    + destruct Extra as (H28 & H29 & H30 & H34 & H38 & H39 & H40 & H45 & H49). unfold zcX, PAEF_BLOCK. lia.
    + unfold zcX, PAEF_BLOCK. lia.
Qed.

Lemma native_valid s : native_pre_at s -> Spec.valid (req s).
Proof.
  intro Pre.
  change (0 <= dlen s < 2^63 /\ Forall (fun b => 0 <= b < 256) (inb s)).
  destruct s as [mo d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab dst dlc src slc dlen inb junk errv]. cbn in Pre |- *.
  destruct Pre as (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H31 & H32 & H33 & H35 & H36 & H37 & H41 & H42 & H43 & H44 & H46 & H47 & H48 & H50 & Extra).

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
  native_pre_at s -> m_halted (world s) = None -> minv (world s) ->

  HookService.provider (Service.direct) raw_malloc raw_free inv ->
  inv 2%nat (d s) (st s) tt (world s) ->
  ready s (req s).
Proof.
  intros Pre Live Inv Ops Credit.
  split; [reflexivity|]. split; [exact Pre|]. split; [exact Live|].
  split; [exact Inv|].
  intros r R.
  destruct (Execution.log_complete _ _ _ _ _ _ _ _ _ _ Ops Credit (native_valid s Pre) R)
    as (Safe & [[[] after] st'] & p' & last & tr & Path & _).
  split; [exact (Service.direct_safe _ _ _ _ Safe)|].
  exists tr, after, st', last. exact Path.
Qed.

Lemma denied_ready s :
  native_pre_at s -> m_halted (world s) = None -> minv (world s) ->
  ZLogCompress.den (d_alloc_n (d s)) (d_sched32 (d s)) (d_cfg (d s)) 0 = true ->
  ready s (req s).
Proof.
  intros Pre Live Inv Bad.
  split; [reflexivity|]. split; [exact Pre|]. split; [exact Live|].
  split; [exact Inv|].
  intros r R.
  rewrite (Spec.deterministic _ _ _ R
    (Denial.first_denial (req s) Bad)).
  split; [exact I|].
  exists [], (d s), (st s), (world s). exact (conj eq_refl (conj eq_refl eq_refl)).
Qed.

Definition denied_site s Pre Live Inv Bad :=
  standalone s (req s) (denied_ready s Pre Live Inv Bad).

Definition response := (Z * list Z * Z * Z * DS * PState * machine_state)%type.

Definition satisfies s (r : response) :=
  let '(payload, st', ret) := r in native_post s payload st' ret.

Definition perform s (Q : response -> Prop) :=
  implM psegsUS (zliftD raw_malloc raw_free req_zc G0
    (fun hk => InflateHead.uncompress2_hm ivar_16 hk (dlen s) (inb s) (zlength (inb s))) (d s)) (st s) (fun pair st' ret => Q (pair, st', ret)) (start_at s).

Lemma perform_mono : Effect.monotone perform.
Proof.
  intros s Q Q' Run Refine. unfold perform in *.
  eapply implM_mono; [exact Run|].
  intros pair st' ret. exact (Refine (pair, st', ret)).
Qed.

Definition produced s (r : response) := stored s (fst (fst (fst r))).

Definition effects_at := Transfer.effects m scratch source destination
  native_pre_at extract perform satisfies (fun r => ms_mem (snd r)) produced.

Lemma post_frame s pair st' ret : native_post s pair st' ret ->
  Spatial.holds (stored s (fst pair)) (ms_mem ret) /\
  Spatial.modifies (scratch s) (m s) (ms_mem ret).
Proof.
  intros Post. destruct pair as [res d'].
  destruct s as [mo d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab dst dlc src slc dlen inb junk errv]. cbn [native_post] in Post.
  destruct res as [[[code out] len] used].
  unfold zc_postu_e in Post.
  repeat match type of Post with
    | ex _ => destruct Post as [? Post]
    | _ /\ _ => destruct Post as [? Post]
  end.
  subst ret. split.
  { split; [assumption|]. split; [assumption|]. split; [eexists; eassumption|].
    split; assumption. }
  Direct.frame_client.
Qed.

Lemma lower_at : effects_at -> forall s, native_pre_at s ->
  implM psegsUS (zliftD raw_malloc raw_free req_zc G0
    (fun hk => InflateHead.uncompress2_hm ivar_16 hk (dlen s) (inb s) (zlength (inb s))) (d s)) (st s) (native_post s) (start_at s).
Proof.
  intros H s P. exact (Transfer.lower m scratch source destination native_pre_at extract
    covered separated perform satisfies (fun r => ms_mem (snd r)) produced perform_mono H s P).
Qed.

Theorem from_machine (machine_call : forall s, native_pre_at s ->
  implM psegsUS (zliftD raw_malloc raw_free req_zc G0
    (fun hk => InflateHead.uncompress2_hm ivar_16 hk (dlen s) (inb s) (zlength (inb s))) (d s))
    (st s) (native_post s) (start_at s)) : effects_at.
Proof.
  apply Transfer.lift; [exact perform_mono|exact (fun _ _ _ h => h)| |].
  - intros s [[pair st'] ret]. exact (post_frame s pair st' ret).
  - intros s P. exact (machine_call s P).
Qed.

Lemma fix_errno (H : effects_at) s : native_pre_at s ->
  implM psegsUS (zliftZC raw_malloc raw_free req_zc G0
    (fun hk => InflateHead.uncompress2_hm ivar_16 hk (dlen s) (inb s) (zlength (inb s))) (d s))
    (st s) (post s) (start_at s).
Proof.
  intro Pre. apply (ZHooksSFacts.zliftZC_implM_of raw_malloc raw_free).
  eapply implM_mono with (Q := native_post s).
  - exact (lower_at H s Pre).
  - intros [a raw] st' ms' E. exists raw. split; [reflexivity|exact E].
Qed.

Theorem realize_at (H : effects_at) : Spec.contract image_at.
Proof.
  intros s q V [A (Eq & Live & Inv & Safe)] Dst Src _.
  pose proof (proj2 (Transfer.split m source destination native_pre_at extract s)
    (conj A (conj Src Dst))) as Pre. subst q.
  destruct (Model.total (req s)) as (r & R & _).
  destruct (Safe r R) as (S & tr & after & st' & last & Path).
  destruct (Execution.direct raw_malloc raw_free (d s) (inb s) (dlen s)
    r psegsUS (st s) (post s) (start_at s) (world s) tr after st' last
    R (fix_errno H s Pre) Live Inv S Path) as (ret & Steps & Post & _).
  assert (Ret : returned s r (ms_mem ret)).
  { exists tr, after, st', last, ret. exact (conj Path (conj Steps (conj Post eq_refl))). }
  exists r, (ms_mem ret). split; [exact R|]. split; [exact Ret|].
  destruct Post as (raw & _ & Post). exact (post_frame s _ st' ret Post).
Qed.
End Widths.

Definition native_pre := native_pre_at Width.Wrapper.
Definition start := start_at Width.Wrapper.
Definition effects := effects_at Width.Wrapper.
Definition realize := realize_at Width.Wrapper.
Definition lower := lower_at Width.Wrapper.
Definition image := image_at Width.Wrapper.
Definition site_valid := site_valid_at Width.Wrapper.

Variable by_value : uncompress_stmtU_e.
Variable implementation : uncompress2_stmtU_e.

Lemma machine_call s : native_pre s ->
  implM psegsUS (zliftD raw_malloc raw_free req_zc G0
    (fun hk => InflateHead.uncompress2_hm ivar_16 hk (dlen s) (inb s) (zlength (inb s))) (d s))
    (st s) (native_post s) (start s).
Proof.

  destruct s as [mo d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab dst dlc src slc dlen inb junk errv]. cbn [native_pre native_pre_at].
  intros (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H31 & H32 & H33 & H35 & H36 & H37 & H41 & H42 & H43 & H44 & H46 & H47 & H48 & H50 & Extra).
  destruct slc as [slc|].
  - destruct Extra as (H28 & H29 & H30 & H34 & H38 & H39 & H40 & H45 & H49).
    exact (implementation d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab dst dlc src slc dlen inb junk errv H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50).
  - exact (by_value d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab dst dlc src dlen inb junk errv H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H31 H32 H33 H35 H36 H37 H41 H42 H43 H44 H46 H47 H48 H50).
Qed.

Theorem effect_verified : effects.
Proof. exact (from_machine Width.Wrapper machine_call). Qed.

Theorem verified : Spec.contract image.
Proof. exact (realize effect_verified). Qed.

End Ubsan.
