(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtEnvBX.v from live ZL2W/RtEnvAX.v, md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * ZL2W.RtEnvBX — DRAFT r9 (g-residue,           ; r9: conjunct 22 = rt_slot5, ffreshAX;           s2: the real ASan env, "publish its statement as a
      DRAFT with a       first").  NEW.

    The round trip's ASan instance env, the ASan twin of plain RtEnvLX (lx_env over W5P's lx world): the env,
    frame, client and fake-frame relation that             's bridge (the 21 contracts) and       's driver walk
    (the harness call) both state against, and at which I prove RtM3A's laws and re-instantiate the assembly.

    The runtime is       's A world, carried to RtImageB (            's W5A).  It is taken ABSTRACTLY here, as the
    fields of its runtime signature that the env reads (instantiate with the carried W5B.A.RT_iface RT):
      [rts], [ART] (= ART RT), [rt_live], [rt_frames], [rt_sp0], [rt_ceil] (= live A's rt_ceil: the stack's shadow
      is explicit above it, the virtual shadow l_vsh, and ZERO below it; see carry-vsh-2140).
    So this draft builds before the carry does, and does not fix the carry's RT_iface version.

    Shape (r0):
    - [rcX], the caller config: the caller's live blocks (the driver's payload copy and buffer), the stack top [B]
      the callee may not reach (target_run's frame), and [rcX_ff] the class-5 fake-frame slot this harness
      invocation is handed (fixed by the runtime state at the harness entry; env-ffr-2136).
    - [envAX]: ART at some runtime state; the free stack [lo, sp) below the stack ceiling (so its shadow is zero);
      the owned blocks and the caller's blocks are live runtime blocks; at most this invocation's slot is handed
      out; the ASan constants (RtM2ShB's LA1) and RtEnvB5's placement facts, the slot's among them.
    - [frameAX]: a call keeps the client bytes and their shadow bytes outside its footprint, and the zero shadow of
      the free stack's granules outside its footprint (LA1b), and does not lose writability.
    - [clientAX]: the stack above sp (below B), a caller block, or this invocation's slot but its last 8 bytes (the
      runtime's flag word); all inside user space.
    - [ffrAX c s FF := FF = rcX_ff c]: the r8 form (ffr reads the caller config), PENDING the TL's /           's
      ruling on env-ffr-2136; at r7 (ffr : St -> Z -> Prop) a real instance has no ffr (addendum 2).
    The runtime facts the laws will need of ART (the live blocks addressable, the shadow zero below the ceiling,
    ...) become named hypotheses of the laws file, discharged at the carried RT.

    G1 (      's form (b),                     ; g-residue): the caller's image statics.  The config gains a LAST
    field [rcX_st] (the driver's static ranges: IO_FPA, XENV_FPA, LIB_FP), kept by frameAX outside its footprint (a
    new LAST disjunct of keptAX: the bytes only, as W5A's aclient keeps client_static; their shadow is the runtime's,
    read through ART), but NOT client memory (clientAX unchanged).  envAX gains a LAST conjunct (27): each range lies
    in the image and its bytes are the runtime's client statics [rt_cstatic], a new runtime parameter.
    r11 (comment only,              ): instantiate rt_cstatic with W5B.A.RT_iface's client_static AS IT IS; the round
    trip's harness prints nothing and writes none of IO_FPA / XENV_FPA / LIB_FP (G1's first wording excluded them,
    right only for gzio's printing harness).
    r11 (                   ): envAX gains a LAST conjunct (28), tp = TP_AX: every carried RT contract has it as a
    premise (the runtime reaches its state through tp), and RtEnvAXFs's rta_fsm_run gains it as a premise
    (__asan_stack_malloc_5 finds the fake stack through __tls_get_addr).
    r12 (                  /        form (a) /        G7; g-residue): the config gains a LAST field [rcX_flag], the
    class-5 flag byte of its slot; [ffcellsAX c FF] = the slot's flag-pointer word (+2040) and that flag byte, kept by
    frameAX (a new LAST disjunct of keptAX; only __asan_stack_malloc / __asan_stack_free write them, and their
    footprints name them); envAX gains a LAST conjunct (29) tying rcX_flag to the runtime's [rt_flag5], a new
    runtime parameter; [ffheldAX] (RtM2FsB's ffheld): the slot is the one class-5 frame out, flag as the config's.
    G7: conjuncts 19 and 21 take the apart form (the fake stack may map below the low shadow: W5A's grant_ok).
    r13 (          /       , R1 option 2, the Σ half; g-residue): envAX gains a LAST conjunct (30) [rt_allowB Σ], a
    new runtime parameter: the ASan accounting's runtime-state half (RT_B:             's allowB, A_wf of the
    allowance and the allocator's budget; the Model half lives in J's ghost relation, W5D/ImplJA).  Only the runtime's
    own moves change Σ, and each keeps it (rt_sameX, the fake-stack run posts).
    r14 (          s1, route (a); g-residue): envAX and envAXS gain two LAST conjuncts, (31) [LIB_A m] (W5A/A/L_libA:
    the libc constant cells every W5A zlib contract reads) and (32) [rcX_b c + 16 <= rt_sp0 Σ] (the caller's stack
    bound below the stack origin: za_env's sp <= rt_sp0 and sp + 16 <= USTACK_TOP).  Witnessed at the instance: LIB_A
    from the start-up facts, the bound from the stack window. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** A's stack window (W5B.A.RT_iface.STACK_WIN) *)
Definition STACK_WIN_X : Z := 0x800000.

(** r11 (                   ): the main thread's thread pointer (W5A/A/D_defs's TP_A, R_thread.tpA) *)
Definition TP_AX : Z := 0x5fd150.

(** the caller config *)
Record rcX : Type := mkRcX { rcX_live : list (Z * Z); rcX_b : Z; rcX_ff : Z;
  (* r9b (                 ): the free stack's floor lo, fixed for the invocation (frameAX's clause 2 reads it) *)
  rcX_lo : Z;
  (* G1 (appended): the caller's image statics (address, size), kept by a call but not client memory *)
  rcX_st : list (Z * Z);
  (* r12 (appended): the class-5 flag byte of this invocation's slot (a runtime address, fixed once the fake stack is
     mapped:                    , fl_base FSB 5 + slot index); envAX conjunct 29 ties it to the runtime *)
  rcX_flag : Z }.

(** r12: the slot's runtime cells for config c: its flag-pointer word (+2040) and its flag byte *)
Definition ffcellsAX (c : rcX) (FF : Z) : list (Z * Z) := [(FF + 2040, FF + 2048); (rcX_flag c, rcX_flag c + 1)].

(** r9b: the class-5 fake frame's size (__asan_stack_malloc_5 hands out 64 << 5 bytes; the harness uses the first
    1408, rta_ff_size; the runtime writes the frame's 256 shadow bytes and its flag pointer at the last word) *)
Definition rta_ff_cls : Z := 2048.

Section EnvAX.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
(** the runtime, abstractly: the carried W5B.A.RT_iface RT's fields *)
Variable rts : Type.
Variable ART : rts -> mem -> Prop.
Variable rt_live : rts -> list (Z * Z).
Variable rt_frames : rts -> list (Z * nat).
Variable rt_sp0 : rts -> Z.
Variable rt_ceil : rts -> Z.
(** r2 (             , r8 condition 4, the slot's source): the class-5 slot the fake stack hands out next (its hint /
    flags in memory); __asan_stack_malloc_5's contract returns it *)
Variable rt_ff5 : rts -> Z.
(** r9 (r9-shape-2241): [f] is a class-5 slot of the runtime's fake stack (handed out or free; the slots are fixed
    when the fake stack is mapped) *)
Variable rt_slot5 : rts -> Z -> Prop.
(** G1: the image bytes the runtime keeps for its client (W5B.A.RT_iface.client_static as it is:              ) *)
Variable rt_cstatic : Z -> Prop.
(** r12: the class-5 flag byte of a slot (RT_B: fl_base (FSB_B B) 5 + slot index) *)
Variable rt_flag5 : rts -> Z -> Z.
(** r13: the runtime state's half of the ASan accounting (RT_B: allowB,             ) *)
Variable rt_allowB : rts -> Prop.

(** an owned block as a runtime block (address, requested size) *)
Definition oblk (pn : ptr * Z) : Z * Z := (addr (fst pn), snd pn).

Definition envAX (c : rcX) (s : St) (m : mem) (O : list (ptr * Z)) (sp tp : word) (lo : Z) : Prop :=
  exists Σ : rts,
    ART Σ m /\ mem_inv psegs m
    (* the free stack; r3: the ceiling is only placed (lo <= ceiling <= UTOP), NOT above sp.  LA6 lets the code at
       sp poison its own frame's shadow below sp (the harness at S1, its frame [FR, S1)), after which the runtime's
       ceiling sits at FR < sp (the frame's shadow is the explicit virtual shadow above the ceiling).  The zero shadow
       of the free stack at a call is zfree, M3's premise, kept by frameAX's F3 (LA1b), not an env conjunct *)
    /\ stk psegs m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp /\ RTA_SEGTOP <= lo
    /\ rt_sp0 Σ - STACK_WIN_X <= lo /\ lo <= rt_ceil Σ /\ rt_ceil Σ <= UTOP /\ rcX_b c <= UTOP
    (* the owned and the caller's blocks are live runtime blocks; at most this invocation's slot is handed out *)
    /\ incl (map oblk O ++ rcX_live c) (rt_live Σ)
    /\ incl (rt_frames Σ) [(rcX_ff c, 5%nat)]
    (* LA1, RtEnvB5's placement facts, and the slot's (LF1) *)
    /\ sha_consts m /\ rtb_shadow_dyn + 8 <= lo /\ SHTOP <= lo /\ lo mod 8 = 0
    /\ Forall apart_shA (fp_of addr O) /\ Forall (fun pn => apart_shA (chunkA pn)) (rcX_live c)
    /\ Forall (fun pn => 0 <= fst pn /\ fst pn + snd pn <= lo) (rcX_live c)
    (* r12 (G7): conjuncts 19 and 21 are "apart": the fake stack may map below the low shadow *)
    /\ ((RTA_SEGTOP <= rcX_ff c /\ rcX_ff c + rta_ff_cls <= shad 0) \/ SHTOP <= rcX_ff c) /\ rcX_ff c + rta_ff_size <= lo
    /\ (shad (rcX_ff c) + rta_ff_sh <= rcX_ff c \/ rcX_ff c + rta_ff_cls <= shad (rcX_ff c))
    (* r9 (r9-shape-2241): the config's slot is a class-5 slot of the fake stack.  r2's "no frame handed out ->
       the config's slot is the next one" moved to ffreshAX (__asan_stack_free does not rewind the hint, so it
       fails after the release); same position, the conjuncts keep their order *)
    /\ rt_slot5 Σ (rcX_ff c)
    (* r4 (g-residue, the laws' needs; appended): sp below the caller's stack bound (A0's), and the owned and the
       caller's blocks are distinct runtime blocks (with the runtime's disjointness of live blocks, law_client_sep) *)
    /\ bv_unsigned sp <= rcX_b c
    /\ List.NoDup (map oblk O ++ rcX_live c)
    (* r9b (                 ; appended): lo is the config's floor; the slot's whole class-5 frame lies below lo *)
    /\ lo = rcX_lo c /\ rcX_ff c + rta_ff_cls <= lo
    (* G1 (appended, conjunct 27): the caller's statics lie in the image and are the runtime's client statics *)
    /\ Forall (fun pn => 0x10000 <= fst pn /\ fst pn + snd pn <= RTA_SEGTOP
                         /\ forall a, fst pn <= a < fst pn + snd pn -> rt_cstatic a) (rcX_st c)
    (* r11 (                   ; appended, conjunct 28): the call runs on the main thread, whose thread pointer is
       the A world's TP_A (W5A/A/D_defs l.25): the runtime reaches its state (the fake stack, the allocator) via tp *)
    /\ tp = Z_to_bv 64 TP_AX
    (* r12 (appended, conjunct 29): the config's flag byte is the runtime's, for this invocation's slot *)
    /\ rcX_flag c = rt_flag5 Σ (rcX_ff c)
    (* r13 (appended, conjunct 30): the runtime state's half of the ASan accounting *)
    /\ rt_allowB Σ
    (* r14 (appended, conjuncts 31 and 32): the libc constant cells, and the caller's stack bound below the origin *)
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.L_libA.LIB_A m /\ rcX_b c + 16 <= rt_sp0
      Σ.

(** r13 (additive;       's GzCallJ,       ): envAX's body AT a given runtime state Σ, so J's ghost link can name the
    env's runtime state (at AX: gl Σ c s m := exists O sp tp lo, envAXS Σ c s m O sp tp lo).  envAX itself is
    unchanged; [envAX_S] (proved by conversion) keeps the two texts equal. *)
Definition envAXS (Σ : rts) (c : rcX) (s : St) (m : mem) (O : list (ptr * Z)) (sp tp : word) (lo : Z) : Prop :=
    ART Σ m /\ mem_inv psegs m
    /\ stk psegs m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp /\ RTA_SEGTOP <= lo
    /\ rt_sp0 Σ - STACK_WIN_X <= lo /\ lo <= rt_ceil Σ /\ rt_ceil Σ <= UTOP /\ rcX_b c <= UTOP
    /\ incl (map oblk O ++ rcX_live c) (rt_live Σ)
    /\ incl (rt_frames Σ) [(rcX_ff c, 5%nat)]
    /\ sha_consts m /\ rtb_shadow_dyn + 8 <= lo /\ SHTOP <= lo /\ lo mod 8 = 0
    /\ Forall apart_shA (fp_of addr O) /\ Forall (fun pn => apart_shA (chunkA pn)) (rcX_live c)
    /\ Forall (fun pn => 0 <= fst pn /\ fst pn + snd pn <= lo) (rcX_live c)
    /\ ((RTA_SEGTOP <= rcX_ff c /\ rcX_ff c + rta_ff_cls <= shad 0) \/ SHTOP <= rcX_ff c) /\ rcX_ff c + rta_ff_size <= lo
    /\ (shad (rcX_ff c) + rta_ff_sh <= rcX_ff c \/ rcX_ff c + rta_ff_cls <= shad (rcX_ff c))
    /\ rt_slot5 Σ (rcX_ff c)
    /\ bv_unsigned sp <= rcX_b c
    /\ List.NoDup (map oblk O ++ rcX_live c)
    /\ lo = rcX_lo c /\ rcX_ff c + rta_ff_cls <= lo
    /\ Forall (fun pn => 0x10000 <= fst pn /\ fst pn + snd pn <= RTA_SEGTOP
                         /\ forall a, fst pn <= a < fst pn + snd pn -> rt_cstatic a) (rcX_st c)
    /\ tp = Z_to_bv 64 TP_AX
    /\ rcX_flag c = rt_flag5 Σ (rcX_ff c)
    /\ rt_allowB Σ
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.L_libA.LIB_A m /\ rcX_b c + 16 <= rt_sp0
      Σ.

Lemma envAX_S : forall c s m O sp tp lo, envAX c s m O sp tp lo <-> exists Σ, envAXS Σ c s m O sp tp lo.
Proof. intros c s m O sp tp lo. reflexivity. Qed.

(** the bytes a call at [sp] keeps (r5: everything above sp, not only below the caller's bound, as A0's kept and
    A's aclient: law_frame_above reads every byte above sp; above user space both memories hold no byte), the
    caller's blocks, this invocation's slot *)
Definition cbyteX (c : rcX) (sp a : Z) : Prop :=
  (sp <= a) \/ in_liveA (rcX_live c) a \/ (rcX_ff c <= a < rcX_ff c + rta_ff_size - 8).

Definition clientAX (c : rcX) (s : St) (sp : word) (A n : Z) : Prop :=
  ((bv_unsigned sp <= A /\ A + n <= rcX_b c) \/ (exists p k, In (p, k) (rcX_live c) /\ p <= A /\ A + n <= p + k)
   \/ (rcX_ff c <= A /\ A + n <= rcX_ff c + rta_ff_size - 8)
   (* r1 (             ): an EMPTY range in the image (the driver passes its static TR_EMPTY with size 0 for an
      empty payload, A's TCTX), as plain RtEnvLX r3's third case.  It names no byte, and it lies apart from the
      owned blocks (img_outA) and below lo, so law_client_sep / client_stack keep their proofs *)
   \/ (n = 0 /\ 0x10000 <= A < RTA_SEGTOP))
  /\ 0 <= A /\ A + n <= UTOP.

(** a call keeps the client bytes and their shadow bytes outside its footprint, and the zero shadow of the free
    stack's granules outside it (LA1b), without losing writability of what it keeps *)
(* r8: only the shadow of USER-SPACE kept bytes (above user space shad x reaches the stack: a frame keeping it
   would contradict the owner's own writes of its free stack) *)
Definition keptAX (c : rcX) (sp a : Z) : Prop :=
  cbyteX c sp a \/ (exists x, cbyteX c sp x /\ 0 <= x < UTOP /\ a = shad x)
  (* G1 (appended): the caller's image statics, the bytes only *)
  \/ in_liveA (rcX_st c) a
  (* r12 (appended): the slot's runtime cells (only __asan_stack_malloc / __asan_stack_free write them; their
     footprints name them) *)
  \/ (exists iv, In iv (ffcellsAX c (rcX_ff c)) /\ fst iv <= a < snd iv).

Definition frameAX (c : rcX) (s s' : St) (m m' : mem) (sp : word) (X : list (Z * Z)) : Prop :=
  (forall a, 0 <= a < 2 ^ 64 -> keptAX c (bv_unsigned sp) a -> outside X a ->
     m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
  (* r4 / r8: the free-stack granules below sp, in user space (so frame_mono's granule straddling a callee's sp has
     a user-space byte above that sp, whose shadow F1 keeps) *)
  (* r9b: only the free stack's granules (at or above the config's floor), as LA1b reads them; below lo the
     runtime re-poisons legitimately (a fake frame's tail on release, a heap chunk on free) *)
  /\ (forall a, 0 <= a -> rcX_lo c <= a -> a + 8 <= bv_unsigned sp -> a + 8 <= UTOP -> a mod 8 = 0 ->
        outside X (shad a) -> zshR psegs m a 1 -> zshR psegs m' a 1).

(** G1: a call keeps the caller's image statics outside its footprint (the driver reads them after the call) *)
Lemma frameAX_static : forall c s s' m m' sp X a, frameAX c s s' m m' sp X -> in_liveA (rcX_st c) a ->
  0 <= a < 2 ^ 64 -> outside X a -> m' (wa a) = m (wa a).
Proof. intros c s s' m m' sp X a (F1 & _) H Ha Ho. exact (proj1 (F1 a Ha (or_intror (or_intror (or_introl H))) Ho)). Qed.

(** the r8 fake-frame relation (PENDING env-ffr-2136): this invocation's slot *)
Definition ffrAX (c : rcX) (s : St) (FF : Z) : Prop :=
  FF = rcX_ff c
  (* r6: inside user space (LF2 makes the slot client memory, and clientAX's ranges lie in [0, UTOP); LF2 has no
     env to read the bounds from).  FSM's bridge gives them: the fake stack is mapped in user space *)
  /\ 0 <= FF /\ FF + rta_ff_size <= UTOP.

(** r9 (RtM2FsB's ffresh): the config's slot is still fresh: at a runtime state of m no class-5 frame is handed out
    and the fake stack hands out the config's slot next (the driver gives it at target_run's call: A's TCTX) *)
Definition ffreshAX (c : rcX) (s : St) (m : mem) (FF0 : Z) : Prop :=
  FF0 = rcX_ff c /\ exists Σ : rts, ART Σ m /\ rt_frames Σ = [] /\ rt_ff5 Σ = rcX_ff c.

(** r11 (G2, RtM2FsB's ffrel): at a runtime state of m no class-5 frame is handed out (__asan_stack_free's
    post; the driver's next call's ffreshAX, with that state's next slot rt_ff5) *)
Definition ffrelAX (s : St) (m : mem) : Prop := exists Σ : rts, ART Σ m /\ rt_frames Σ = [].

(** r12 (RtM2FsB's ffheld): this invocation's slot is the one class-5 frame out, at a runtime state of m whose flag
    byte for it is the config's *)
Definition ffheldAX (c : rcX) (s : St) (m : mem) (FF : Z) : Prop :=
  FF = rcX_ff c /\ exists Σ : rts, ART Σ m /\ rt_frames Σ = [(FF, 5%nat)] /\ rt_flag5 Σ FF = rcX_flag c.

(** **             facts: the shape fits the laws' first rows *)
Lemma AX_mem_inv : law_mem_inv psegs envAX.
Proof. intros c s m O sp tp lo (Σ & _ & MI & _). exact MI. Qed.

Lemma AX_stk : law_stk psegs envAX.
Proof. intros c s m O sp tp lo (Σ & _ & _ & ST & _). exact ST. Qed.

Lemma AX_frame_refl : law_frame_refl frameAX.
Proof. intros c s m sp X. split; [intros a _ _ _; split; [reflexivity| exact (fun H => H)]| intros; assumption]. Qed.

Lemma AX_frame_trans : law_frame_trans frameAX.
Proof.
  intros c s1 s2 s3 m1 m2 m3 sp X (F1 & Z1) (F2 & Z2). split.
  - intros a Ha Hk Ho. destruct (F1 a Ha Hk Ho) as [E1 W1]. destruct (F2 a Ha Hk Ho) as [E2 W2].
    split; [congruence| auto].
  - intros a H0 HL H1 H2 H3 Ho Z. exact (Z2 a H0 HL H1 H2 H3 Ho (Z1 a H0 HL H1 H2 H3 Ho Z)).
Qed.

Lemma AX_sha_place : law_sha_place envAX clientAX.
Proof.
  intros c s m O sp tp lo a n x (Σ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TOP & _) (_ & H0 & H1) Hx.
  pose proof (shad_lt_top x ltac:(lia)) as (S1 & S2). lia.
Qed.

Lemma AX_ff_client : law_ff_client clientAX ffrAX.
Proof.
  intros c s sp FF A n (-> & H4 & H5) H1 H2 H3. split; [right; right; left; split; lia| unfold rta_ff_size in *; lia].
Qed.
End EnvAX.

(** ** r14 helpers: the env tail after conjunct 23 (sp <= rcX_b c) is
    NoDup /\ lo = rcX_lo c /\ ff + cls <= lo /\ statics /\ tp /\ flag /\ allowB /\ LIB_A m /\ rcX_b c + 16 <= rt_sp0 Σ;
    a law that moves the memory updates its LIB_A conjunct and passes the rest *)
Lemma tail14_upd : forall (P1 P2 P3 P4 P5 P6 P7 L L' P9 : Prop),
  P1 /\ P2 /\ P3 /\ P4 /\ P5 /\ P6 /\ P7 /\ L /\ P9 -> (L -> L') -> P1 /\ P2 /\ P3 /\ P4 /\ P5 /\ P6 /\ P7 /\ L' /\ P9.
Proof. intros P1 P2 P3 P4 P5 P6 P7 L L' P9 H F. tauto. Qed.

Lemma LIB_FP_mid : forall a,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.in_ranges
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_libiface.LIB_FP a ->
  0x10000 < a < RTA_SEGTOP.
Proof.
  intros a (l & h & Hin & Hr). unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_libiface.LIB_FP in Hin. cbn [In] in Hin.
  unfold RTA_SEGTOP. destruct Hin as [E|[E|[E|[E|[E|[E|[E|[]]]]]]]]; injection E as <- <-; lia.
Qed.

(** LIB_A survives a write whose ranges are apart from the image's middle (img_apartA: every user / shadow write) *)
Lemma LIB_A_munchX : forall (W : list (Z * Z)) (m m' : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.L_libA.LIB_A m -> munch W m m' -> Forall
    img_apartA W ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.L_libA.LIB_A m'.
Proof.
  intros W m m' H MU HI. apply
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.L_libA.LIB_A_loc m m' H). intros a Ha.
    apply MU.
  pose proof (LIB_FP_mid _ Ha) as R. clear - HI R. induction HI as [|[l h] W0 Hiv _ IH]; cbn [outside]; [exact I|].
  split; [| exact IH]. unfold img_apartA in Hiv. cbn [fst snd] in Hiv. unfold RTA_SEGTOP in *. lia.
Qed.
