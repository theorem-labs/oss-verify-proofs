(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2FsB.v from live ZL2W/RtM2FsA.v, md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*         (G8 of                , N-11-25): the v6 harness frame is 1568 bytes with 196 shadow bytes
   (UB_rt_entry_plan passes a0 = 1568 to __asan_stack_malloc_5; the releases pass 1568 / 196): rta_ff_size and
   rta_ff_sh and the contracts' frame / shadow sizes below follow (were the old frame's).  The three pcs are
   unchanged (equal to the v6 walks' lfb_fake_alloc, lffb_fake_free, lffb_real_free). *)
(** * ZL2W.RtM2FsB — DRAFT (g-residue,           ;       's ASan composition, for           's freeze): ASan's
      fake stack as the round-trip entry uses it, as call contracts the composition takes as Section hypotheses
      (instance obligations, like the callee contracts).  Statements only.

    UB_rt_entry_plan's segment 1 calls __asan_stack_malloc (       ) with a0 = 1568; its two arms are 1f (a nonzero
    fake frame FF) and 1r (0: the frame is carved on the real stack).  The exits (UB_rt_entry_plan Df0, UA_rt_entry_mem
    W13, the file twin's) release the frame by __asan_stack_free (       , a0 = FF, a1 = 1568) on the fake arm, or by
    the shadow clear (       , a0 = shad FR, a1 = 196) on the real arm.
    - [ffr c s FF]: the runtime has handed the fake frame FF out to the call with caller config [c] (abstract).
      r8 (g-residue       ,    /            YES        /       , env-ffr-2136): ffr reads the caller config.  At a
      real instance (      's A world) a call keeps only the HANDED-OUT fake frames, so a state-only ffr (every
      class-5 slot client memory) makes law_client_keep false; the config names this invocation's slot.
      __asan_stack_malloc's post names the config of its pre ([c0]: the call contract's post sees no config).
    - The laws (Section hypotheses of the M3 twin, instance obligations):
      (LF1) [law_ff_place]: a handed-out fake frame and its 196 shadow bytes lie below lo, the shadow below the frame;
      (LF2) [law_ff_client]: a handed-out fake frame (below its last 8 bytes) is client memory of every later call;
      (LF3) [law_ff_frame]: a call keeps the hand-outs;
      (LA6, r5) [law_sha_own]: the code at sp writing its own frame's shadow keeps env, a step with that footprint.
    - Both releases write the shadow of the caller's own frame (stack_free poisons the fake frame's, the shadow clear
      zeroes the real frame's), and that frame is client memory of the call: r2's LA2 (a call keeps the shadow of
      every client byte) is false for them.  Proposal r3: LA2 takes
      [outside X (shad x)], and the shadow clear's footprint X is its 196 bytes (gzio's GzEnvA.gframeA keeps kept
      bytes only outside X; every other call's X is client data, whose shadow lies below lo by LA4).
    - r9 (g-residue envax-laws-2228 / r9-shape-2241,    YES       ; the r8 texts claimed more than the runtime does):
      the shadow clear's pre narrows to what both call sites do (A = shad sp, sp 8-aligned, the 1568 bytes at sp
      client memory); __asan_stack_malloc names the FRESH slot FF0 ([ffresh], a new Variable: the next class-5
      slot, none handed out), its footprint lists its writes in the slot (the real_stack word, the 196 shadow bytes),
      a decline keeps them, a hand-out is FF0, and the caller's range lies apart from the slot by the pre; two laws:
      (LF4) [law_frame_keeps], (LF5) [law_ff_fresh].  __asan_stack_free's text is unchanged.
    - r11 (G2,              ,          ; g-residue r11-form        / erratum       ): the driver's next call needs
      the fake frame released.  A new Variable [ffrel] (no fake frame of the invocation handed out at a memory);
      __asan_stack_free's post gives it (r10's was True); a decline gives it for every state (the real arm reaches
      its exit through callee calls whose frames do not speak of the runtime's frames).  No new law.
    - r12 (                   ,                   /        /       ; g-residue r12-form       , G7       ): the slot
      HELD at the release.  Variables [ffcells] (the slot's runtime cells) and [ffheld] (the slot held at a memory);
      FSM's and FSFREE's footprints name the cells; FSM's hand-out gives ffheld, FSFREE's pre needs it and names its
      config [c0]; LF8 [law_ffheld_frame] carries ffheld across a step whose footprint misses the cells, LF9
      [law_ffcells_apart] places the cells apart from the harness's frame, its shadow, the free stack and every client
      range.  G7: LF1's third conjunct is "apart" (a slot below the low shadow has its shadow above it). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Definition rta_fsm_pc : Z := (symaddr Symbols.AsanUbsan.s___asan_stack_malloc_5).     (* __asan_stack_malloc, the class
  of 1568 bytes *)
Definition rta_fsfree_pc : Z := (symaddr Symbols.AsanUbsan.s___asan_stack_free_5).  (* __asan_stack_free *)
Definition rta_shclr_pc : Z := 0x59460.   (* the real arm's shadow clear: 196 zero bytes at a0 *)
Definition rta_ff_size : Z := 1568.
Definition rta_ff_sh : Z := 196.

Section FsA.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
(** the fake frames the runtime has handed out and not taken back *)
Variable ffr : Cl -> St -> Z -> Prop.
(** the runtime routines' stack use *)
Variable fsstk : Z.
(** r9 (g-residue envax-laws-2228 / r9-shape-2241;    YES       ): slot [FF0] is still FRESH for the call with
    config [c] at memory [m]: it is the slot the runtime's fake stack hands out next and no class-5 frame is handed
    out.  __asan_stack_malloc uses it up; __asan_stack_free does not give it back (the hint does not rewind).  At
    RtEnvBX: FF0 = rcX_ff c and, at a runtime state of m, no frame handed out and the next slot FF0. *)
Variable ffresh : Cl -> St -> mem -> Z -> Prop.
(** r11 (G2, g-residue r11-form        / erratum       ): no fake frame of the invocation is handed out at [m] (the
    fake arm's release gives it; a decline gives it for every state).  At RtEnvBX: at a runtime state of m, no
    class-5 frame is handed out (the driver's next call's ffresh). *)
Variable ffrel : St -> mem -> Prop.
(** r12 (                   ;                   / form (a)       ; g-residue r12-form       ): the runtime's cells
    that record slot FF as handed out to the call with config c (at RtEnvBX: the slot's flag-pointer word at FF + 2040
    and the slot's class-5 flag byte), and the slot HELD at a memory.  __asan_stack_malloc and __asan_stack_free write
    the cells (their footprints name them); __asan_stack_free needs the slot held (on a never-used slot the routine
    writes through a zero pointer); every other step keeps the cells, so the hand-out's ffheld reaches the release *)
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.

Local Notation call := (call_contract psegs env frame).

(** __asan_stack_malloc(1568): 0 (the runtime declines), or a handed-out 32-aligned fake frame, writable, with its
    196 shadow bytes writable *)
(* r9: the call names the fresh slot [FF0] (and [m0], the memory at the call); its footprint is what the runtime
   writes in the slot's client bytes and shadow (FakeFrame's real_stack word at +24; the frame's 196 shadow bytes
   zeroed); a decline keeps those bytes; a hand-out is FF0.  The caller's range [A, A + n) lies apart from the slot
   and its shadow by the PRE (r6 had it in the post: at r8 the slot is always client memory, so only the caller
   knows its range is not the slot); the post's r6 conjuncts stay, now about FF = FF0 *)
Definition rta_fsm_spec : Prop :=
  forall (c0 : Cl) (O : list (ptr * Z)) (A n FF0 : Z) (m0 : mem),
  (* r12: the footprint names the slot's runtime cells (ffcells), which the hand-out writes *)
  call rta_fsm_pc fsstk O (mret tt) ([(FF0 + 24, FF0 + 32); (shad FF0, shad FF0 + rta_ff_sh)] ++ ffcells c0 FF0) []
    (fun _ => O)
    (fun c s m sp a0 _ _ _ _ _ _ _ => c = c0 /\ a0 = wz rta_ff_size /\ client c s sp A n
       /\ m = m0 /\ ffresh c s m FF0 /\ (A + n <= FF0 \/ FF0 + rta_ff_size <= A)
       /\ (A + n <= shad FF0 \/ shad FF0 + rta_ff_sh <= A))
    (fun _ s' m' a0' => exists FF : Z, a0' = wz FF /\ 0 <= FF < 2 ^ 64
       /\ ((FF = 0 /\ keeps psegs ([(FF0 + 24, FF0 + 32); (shad FF0, shad FF0 + rta_ff_sh)] ++ ffcells c0 FF0) m0 m'
            (* r11: a runtime that declines hands no fake frame out: every state is released *)
            /\ (forall s1 m1, ffrel s1 m1))
           \/ (0 < FF /\ FF + rta_ff_size <= 2 ^ 64 /\ FF mod 32 = 0 /\ ffr c0 s' FF
               /\ (exists jf : list byte, rw_cells psegs m' FF [CB 1568 jf])
               /\ (exists jsh : list byte, rw_cells psegs m' (shad FF) [CB 196 jsh])
               (* r9: the hand-out is the fresh slot *)
               /\ FF = FF0
               (* r6 (          's census, g-residue       ): a slot of the runtime's fake stack is not memory the
                  caller already holds (a), lies above the image (b: its writable cells, the shadow offset's GOT
                  cell and value, are read by every later check), and lies outside the shadow of user space (c:
                  the input's, the stack's and the tables' shadow bytes are read after the frame's writes) *)
               /\ (A + n <= FF \/ FF + rta_ff_size <= A)
               (* r6 (g-residue       , the fake arm's composition): nor is its shadow (segment 1f poisons all
                  196 shadow bytes; LF2 makes only the frame's first 1400 bytes client memory, so LA5 separates
                  only the first 175 shadow bytes from the caller's block) *)
               /\ (A + n <= shad FF \/ shad FF + rta_ff_sh <= A)
               /\ (FF + rta_ff_size <= rta_img_lo \/ rta_img_hi <= FF)
               /\ (FF + rta_ff_size <= shad 0 \/ shad UTOP <= FF)
               (* r12: the slot is held at the return *)
               /\ ffheld c0 s' m' FF))).

(** __asan_stack_free(FF, 1568): the fake arm's release; it poisons the frame's 196 shadow bytes (its footprint) *)
(* r11 (G2): the post says the frame is released (ffrel at the return memory; r10's post was True) *)
(* r12: the call names its config [c0] (as FSM's); the footprint names the slot's runtime cells; the slot is held
   at the call (appended last) *)
Definition rta_fsfree_spec : Prop :=
  forall (c0 : Cl) (O : list (ptr * Z)) (FF : Z),
  call rta_fsfree_pc fsstk O (mret tt) ([(shad FF, shad FF + rta_ff_sh)] ++ ffcells c0 FF) [] (fun _ => O)
    (fun c s m _ a0 a1 _ _ _ _ _ _ => c = c0 /\ a0 = wz FF /\ a1 = wz rta_ff_size /\ ffr c s FF /\ ffheld c s m FF)
    (fun _ s' m' _ => ffrel s' m').

(** the real arm's release: 196 zero bytes at the frame's shadow [A] (its footprint); [A] lies in the shadow
    ([shad 0 <= A]), so it is apart from the runtime's own cells in the image *)
Definition rta_shclr_spec : Prop :=
  forall (O : list (ptr * Z)) (A : Z),
  call rta_shclr_pc fsstk O (mret tt) [(A, A + rta_ff_sh)] [] (fun _ => O)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz A /\ a1 = wz rta_ff_sh /\ 0 <= A /\ A + rta_ff_sh <= 2 ^ 64 /\ shad 0 <= A
       (* r9 (g-residue envax-laws-2228): the shadow cleared is the 196 bytes of the 1568-byte frame at the call's
          own (8-aligned) sp, client memory of the call (both call sites: shad FR with sp = FR on the real arm) *)
       /\ A = shad (bv_unsigned sp) /\ bv_unsigned sp mod 8 = 0 /\ client c s sp (bv_unsigned sp) rta_ff_size
       /\ exists j : list byte, rw_cells psegs m A [CB 196 j])
    (fun _ _ m' _ => rw_cells psegs m' A [CB 196 (repeat z8 196)]).

(** (LF1) a handed-out fake frame and its shadow lie below lo, apart from each other *)
(* r12 (G7, g-residue       ,                  ): the fake stack may map below the low shadow (the spec admits every
   layout), where a slot's shadow lies ABOVE it: the third conjunct is "apart", not "below" *)
Definition law_ff_place : Prop :=
  forall c s m O sp tp lo FF, env c s m O sp tp lo -> ffr c s FF ->
  FF + rta_ff_size <= lo /\ shad FF + rta_ff_sh <= lo /\ (shad FF + rta_ff_sh <= FF \/ FF + rta_ff_size <= shad FF).

(** (LF2) a handed-out fake frame, below its last 8 bytes, is client memory of every call *)
Definition law_ff_client : Prop :=
  forall c s sp FF A n, ffr c s FF -> FF <= A -> A + n <= FF + rta_ff_size - 8 -> 0 <= n -> client c s sp A n.

(** (LF3) a call keeps the hand-outs *)
Definition law_ff_frame : Prop :=
  forall c s s' m m' sp X FF, frame c s s' m m' sp X -> ffr c s FF -> ffr c s' FF.

(** r9 (LF4) a step that kept its footprint's bytes is a step with no footprint (the real arm: the runtime declined,
    so __asan_stack_malloc's footprint in the fresh slot was kept) *)
Definition law_frame_keeps : Prop :=
  forall c s s' m m' sp X, frame c s s' m m' sp X -> keeps psegs X m m' -> frame c s s' m m' sp [].

(** r9 (LF5) writes of the free stack keep the slot fresh (segment 1 writes [lo, sp) before __asan_stack_malloc) *)
Definition law_ff_fresh : Prop :=
  forall c s m m' O sp tp lo FF0, env c s m O sp tp lo -> ffresh c s m FF0 ->
  munch [(lo, bv_unsigned sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> ffresh c s m' FF0.

(** r12 (LF8) a step whose footprint misses the slot's runtime cells keeps the slot held (env at the step's end gives
    the runtime state that reads them) *)
Definition law_ffheld_frame : Prop :=
  forall c s s' m m' O sp' tp lo sp X FF, frame c s s' m m' sp X -> env c s' m' O sp' tp lo -> ffheld c s m FF ->
  Forall (fun iv => forall a, fst iv <= a < snd iv -> outside X a) (ffcells c FF) -> ffheld c s' m' FF.

(** r12 (LF9) a handed-out slot's runtime cells lie apart from the slot's frame and its shadow (the harness's own
    footprint), below the free stack, apart from every client range of a call at or above lo, and apart from the
    shadow of user space *)
Definition law_ffcells_apart : Prop :=
  forall c s m O sp tp lo FF, env c s m O sp tp lo -> ffr c s FF ->
  Forall (fun iv => (snd iv <= FF \/ FF + rta_ff_size <= fst iv) /\ (snd iv <= shad FF \/ shad FF + rta_ff_sh <= fst iv)
                    /\ snd iv <= lo
                    /\ (forall sp' A n, lo <= bv_unsigned sp' -> client c s sp' A n -> snd iv <= A \/ A + n <= fst iv)
                    /\ (forall x, 0 <= x < UTOP -> snd iv <= shad x \/ shad x + 1 <= fst iv)) (ffcells c FF).

(** LA2 r3 (a call keeps the shadow of every client byte outside its footprint) is RtM2ShB.law_sha_frame since
    RtM2ShB r3 (           YES       ); the releases' footprints above are their 196 shadow bytes. *)

(** the shadow bytes of the [n] bytes from [A] *)
Definition sha_of (A n : Z) : Z * Z := (shad A, shad (A + n - 1) + 1).

(** (LA6, r5) the code at [sp] writes the shadow of its own frame (stack in [lo, sp), or a handed-out fake frame):
    env holds after, and the write is a frame step whose footprint is the bytes written.  No r4 law let the harness
    write a shadow byte (below lo, neither owned nor client); its entry poisons its frame (UB_rt_entry_plan 1f / 1r),
    the whole-file mode clears the run's 40 bytes (Dwb), every exit re-poisons (Df0, the file exits, W13). *)
Definition law_sha_own : Prop :=
  forall c s m m' O sp tp lo A n W,
  env c s m O sp tp lo -> 0 < n ->
  ((lo <= A /\ A + n <= bv_unsigned sp) \/ (ffr c s A /\ n = rta_ff_size)) ->
  munch W m m' -> sub_fp W [sha_of A n] -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp W.

(** ** r12: the walks' helpers for the held slot (statement-free: lemmas over the section's laws) *)

Lemma outside_app_fs : forall (X Y : list (Z * Z)) a, outside X a -> outside Y a -> outside (X ++ Y) a.
Proof.
  induction X as [|[l h] X IH]; intros Y a HX HY; [exact HY|]. cbn [outside app] in *. destruct HX as [H1 H2].
  split; [exact H1| exact (IH Y a H2 HY)].
Qed.

Lemma outside_app_fs_inv : forall (X Y : list (Z * Z)) a, outside (X ++ Y) a -> outside X a /\ outside Y a.
Proof.
  induction X as [|[l h] X IH]; intros Y a H; [split; [exact I| exact H]|]. cbn [outside app] in *.
  destruct H as [H1 H2]. destruct (IH Y a H2) as [A B]. split; [split; [exact H1| exact A]| exact B].
Qed.

(** by LF9: a byte of the slot's frame or its shadow, at or above lo, of a client range of a call at or above lo, or
    a shadow byte of user space is no byte of the slot's runtime cells *)
Lemma ffcells_out : law_ffcells_apart -> forall c s m O sp tp lo FF a, env c s m O sp tp lo -> ffr c s FF ->
  ((FF <= a < FF + rta_ff_size) \/ (shad FF <= a < shad FF + rta_ff_sh) \/ lo <= a
   \/ (exists (sp' : word) A n, lo <= bv_unsigned sp' /\ client c s sp' A n /\ A <= a < A + n)
   \/ (exists x, 0 <= x < UTOP /\ a = shad x)) ->
  outside (ffcells c FF) a.
Proof.
  intros LF9 c s m O sp tp lo FF a E H Ha.
  pose proof (LF9 c s m O sp tp lo FF E H) as AP.
  remember (ffcells c FF) as L eqn:EL. clear EL.
  induction AP as [|[l h] L (P1 & P2 & P3 & P4 & P5) _ IH]; [exact I|].
  cbn [outside]. split; [| exact IH]. cbn [fst snd] in *. intros [B1 B2].
  destruct Ha as [Hb|[Hb|[Hb|[(sp' & A0 & n & Hs & Hc & Hb)|(x & Hx & ->)]]]].
  - destruct P1; lia.
  - destruct P2; lia.
  - lia.
  - destruct (P4 sp' A0 n Hs Hc); lia.
  - destruct (P5 x Hx); lia.
Qed.

(** by LF9: the cells lie apart from every range at or above lo *)
Lemma ffcells_dj : law_ffcells_apart -> forall c s m O sp tp lo FF a n, env c s m O sp tp lo -> ffr c s FF -> lo <= a ->
  disjoint_from (ffcells c FF) a n.
Proof.
  intros LF9 c s m O sp tp lo FF a n E H Ha.
  pose proof (LF9 c s m O sp tp lo FF E H) as AP.
  remember (ffcells c FF) as L eqn:EL. clear EL.
  induction AP as [|[l h] L (_ & _ & P3 & _) _ IH]; [exact I|].
  cbn [disjoint_from]. cbn [fst snd] in P3. split; [right; lia| exact IH].
Qed.

(** LF8 with LF9's side condition: a step whose footprint lies in the slot's frame and its shadow keeps the slot
    held (the env at the step's start places the cells, the env at its end reads them) *)
Lemma ffheld_carry : law_ffheld_frame -> law_ffcells_apart ->
  forall c s s' m m' O O' (sp sp' sp'' tp tp' : word) lo lo' X FF,
  env c s m O sp tp lo -> env c s' m' O' sp'' tp' lo' -> ffr c s FF -> ffheld c s m FF -> frame c s s' m m' sp' X ->
  (forall x, outside [(FF, FF + rta_ff_size); (shad FF, shad FF + rta_ff_sh)] x -> outside X x) ->
  ffheld c s' m' FF.
Proof.
  intros LF8 LF9 c s s' m m' O O' sp sp' sp'' tp tp' lo lo' X FF E E' H HLD F SUB.
  apply (LF8 c s s' m m' O' sp'' tp' lo' sp' X FF F E' HLD).
  pose proof (LF9 c s m O sp tp lo FF E H) as AP. eapply Forall_impl; [| exact AP].
  intros [l h] (P1 & P2 & _) a Ha. cbn [fst snd] in *. apply SUB. cbn [outside].
  split; [destruct P1; lia| split; [destruct P2; lia| exact I]].
Qed.

End FsA.
