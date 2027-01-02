(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3DefsA — DRAFT d1 (g-residue,           ;       's ASan composition, on asan r5's shape; NOT for
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      lock): the ASan M3 statements, mirroring     's plain RtM3 3419703c with the 2^62 malloc.

    zlib-98kb's LLVMFuzzerTestOneInput on the ASan image (RtImageA, entry        ) refines RtMProg's [rt_fuzz_one]:
    from the entry with the input at [D] ([SZ] bytes), the plan decode (UA_rt_entry_plan's segments; the fake-stack
    call's two arms 1f / 1r), the mode dispatch at LLVMFuzzerTestOneInput + 0x7c0 (m3a_dispatch), then whole-file (one-shot, then the in-memory stream) or
    streaming-file mode, and the return through the frame release: __asan_stack_free on the fake arm, the shadow
    clear (__asan_set_shadow_00) on the real arm.

    r5 shape (         ,                  ):
    - pre: M3's new [zfree m lo sp] (the free stack's shadow is zero at the call; the driver's to give, owner named
      in the r5 lock receipt);
    - post: the harness returns its frame's shadow zero ([zfree m' lo sp] back,           's ask (e)), and its frame
      relation's footprint is its frame's shadow ([sha_of F0 1568], F0 = FR or the fake frame FF).

    Section hypotheses: the callee contracts (ASan forms, RtM2DefsA / RtM2ZDefsA / RtM2MemDefsA / RtM2FileDefsA /
    RtM2DStepFileDefsA), the fake-stack contracts (RtM2FsA), env_laws / client_laws and the ASan laws LA1-LA6, LF1-LF3
    (instance obligations; RtEnvA5 meets them all at once).

    This d1 states the top ([m3A_stmt]) and its post ([m3_postA]); the cuts (the plan's post at the dispatch, the
    file / whole / mem statements) follow UA_rt_plan_chainA's invariant and come in d2.

    r12 (                  /        form (a); g-residue): Variables [ffcells] / [ffheld] (RtM2FsA's); the frame
    footprints of the posts name the slot's runtime cells on the fake arm ([fcellsA c FK FR] in plan_postA / ri_preA;
    an existential [FC] in m3_postA / mm_postA, the slot's cells on the fake arm, none on the real arm), and
    plan_postA / ri_preA append [FK = 0 \/ ffheld c s m FR].  Every premise list unchanged. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtM2DefsA AsanOnly.ZL2W.RtM2MemDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).

(** UA_rt_entry_plan's layout names, restated with the same bodies so that this layer does not wait on the entry
    walks' build (gw's UA_rt_entry_plan.vo is stale against live's U_rt_u16): [m3a_x] is [lfa_x], convertible *)
Definition m3a_dispatch : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x7c0).  (* = lfa_dispatch *)
Definition m3a_desc : Z := symaddr (RtSymsA.sec_rodata + 0xf6d2).                 (* = lfa_desc *)
Definition m3a_entry_pc : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x0).    (* = lfa_entry_pc *)
Definition m3a_ret_ri : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x9bc).    (* = lfa_ret_ri2 = lma_ret_ri *)
Definition m3a_saves (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition m3a_top_end (pad : Z) (jA : list byte) (l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 : word) (jg : list byte)
  (saves : list cell) : list cell :=
  CB 8 jA :: C8 l8 :: C8 l16 :: C8 l24 :: C8 l32 :: C8 l40 :: C8 l48 :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80
  :: CB (Z.to_nat pad) jg :: saves.
Definition m3a_b (x : Z) : byte := Z_to_bv 8 x.
Definition m3a_sh_in : list byte :=
  map m3a_b (repeat 241 4 ++ repeat 248 40 ++ repeat 242 8 ++ [248; 242; 242; 242; 248; 242; 242; 242; 248; 242; 242; 242; 248; 242]
             ++ repeat 248 16 ++ repeat 242 4 ++ repeat 248 40 ++ repeat 242 8 ++ repeat 0 54 ++ repeat 243 8).
Definition m3a_sh_cells : list cell := map C1 m3a_sh_in.
Definition m3a_apart (R W : list (Z * Z)) : Prop :=
  forall r w, In r R -> In w W -> fst r + snd r <= fst w \/ fst w + snd w <= fst r.
Definition m3a_geo (S1 FR : Z) : Prop :=
  0 <= S1 /\ S1 + 88 <= 2 ^ 64 /\ 0 <= FR /\ FR + 1568 <= 2 ^ 64 /\ FR mod 32 = 0 /\
  (FR + 1568 <= S1 \/ S1 + 88 <= FR) /\ m3a_apart [(shad FR, 196)] [(FR, 1568); (S1, 88)].

(** r11: plan_postA's real arm without its release (the walks' own arm invariants keep r10's two conjuncts) *)
Lemma arm_drop : forall (A B C D : Prop), (A /\ B /\ C) \/ D -> (A /\ B) \/ D.
Proof. intros A B C D [(HA & HB & _)|HD]; [left; split; assumption| right; exact HD]. Qed.

Section M3A.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
(** the largest stack any streaming-file callee needs, and the fake-stack routines' *)
Variable fcstk : Z.
Variable fsstk : Z.
(** the fake frames the runtime has handed out (RtM2FsA) *)
Variable ffr : Cl -> St -> Z -> Prop.
(** r9 (g-residue r9-shape-2241,    YES       ): the fresh slot (RtM2FsA's ffresh) *)
Variable ffresh : Cl -> St -> mem -> Z -> Prop.
(** d7 (g-residue       , r8,    /            YES        /       , env-ffr-2136): ffr reads the caller config *)
(** r11 (G2, RtM2FsA's ffrel): no fake frame of the invocation is handed out; the harness returns with it (the
    driver's next call reads it), from __asan_stack_free's post (fake arm) or the decline (real arm) *)
Variable ffrel : St -> mem -> Prop.
(** r12 (                  /        form (a); RtM2FsA's ffcells / ffheld): the slot's runtime cells (FSM and FSFREE
    write them, so the fake arm's frame footprints name them) and the slot held at a memory (FSM's hand-out gives it,
    FSFREE's pre reads it) *)
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.

(** r12: the runtime cells a harness frame [FR] names: none on the real arm (FK = 0), the slot's on the fake arm *)
Definition fcellsA (c : Cl) (FK FR : Z) : list (Z * Z) := if FK =? 0 then [] else ffcells c FR.

(** the harness's return: a0 = 0, sp and the callee-saved registers back, env at sp owning nothing, the free stack's
    shadow zero again, and a frame relation whose footprint is the harness's own frame's shadow *)
(* r12: the footprint also names the cells [FC]: the slot's runtime cells on the fake arm, none on the real arm *)
Definition m3_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    : Z -> St -> machine_state -> Prop :=
  fun r s' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                         (F0 : Z) (FC : list (Z * Z)),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ frm0 fc' /\ env c s' m' [] sp tp lo /\ frame c s s' m m' sp ([sha_of F0 1568; (F0, F0 + 1568)] ++ FC)
    /\ zfree m' lo (bv_unsigned sp)
    (* r11 (G2; appended): the fake frame is released *)
    /\ ffrel s' m'
    (* r11 G5 (             ; appended): the harness frame F0 is placed: the handed-out fake frame, or a
       frame in the free stack below sp.  r12: with the cells the footprint names on each arm *)
    /\ ((ffr c s' F0 /\ FC = ffcells c F0) \/ (lo <= F0 /\ F0 + 1568 <= bv_unsigned sp /\ FC = [])) /\ 0 <= F0.

(** the frame footprint of the whole call: the harness's 1568-byte frame (real, below sp; or the fake frame FF,
    below lo, whose writes are client writes that no law drops) and its shadow *)

(** ** The plan's post at the mode dispatch (UA_rt_entry_plan's lfa_dispatch, m3a_dispatch) *)

(** The state UA_rt_plan_chainA leaves at the dispatch: the registers the dispatch segments read; the frame FR
    (real: FK = 0 and FR = S1 - 1568 on the stack, the callees' sp FR; fake: FK = FR handed out, the callees' sp S1);
    the locals at S1 (lfa_top_end: FR + 448, FR, FK, &plan.d, &plan, FR, the cursor) above the 192-byte save frame;
    the frame's header, the plan at FR + 1072, the frame's 196 shadow bytes (lfa_sh_cells); the cursor's bytes below
    lo, addressable; env at sp0 and the caller's frame with the frame and its shadow as footprint; the free stack's
    shadow zero below the callees' sp. *)
Definition plan_postA (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (bs : list byte) (sv : list cell)
    (pl : rt_plan) (rest : list byte) (s : St) (ms : machine_state) : Prop :=
  exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
         (m : mem) (S1 FR FK P N : Z) (jA jg jf jt : list byte),
    let SP := if FK =? 0 then FR else S1 in
    ms = MS (mkR ra (wz SP) gp tp t0 t1 t2 sp0 (wz S1) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz FK)
                 (wz SHB) (wz (FR + 32)) s7 s8 s9 (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
            Fr (wz m3a_dispatch) fc None m (seg_rom psegs)
    /\ frm0 fc
    /\ plan_decode (map (fun b => bv_unsigned b) bs) = (pl, map (fun b => bv_unsigned b) rest)
    /\ S1 = Z.land (bv_unsigned sp0 - 192) (-32) /\ lo <= S1 - 4096 /\ m3a_geo S1 FR
    (* r11 (G2): the real arm carries the decline's release (every state) to the exit *)
    /\ ((FK = 0 /\ FR = S1 - 1568 /\ (forall s1 m1, ffrel s1 m1))
        \/ (FK = FR /\ 0 < FR /\ ffr c s FR
            (* d3 (g-residue       ): on the fake arm the cursor's bytes lie apart from the frame and its shadow
               (r6's (a) and (d) at the input; the stream writes the run in the frame, the exits poison its shadow) *)
            /\ (P + N <= FR \/ FR + 1568 <= P) /\ (P + N <= shad FR \/ shad FR + 196 <= P)
            (* d5 (             , g-residue       ): fsm's (c), so the stack's shadow misses the whole fake frame *)
            /\ (FR + 1568 <= shad 0 \/ shad UTOP <= FR)))
    /\ rw_cells psegs m S1 (m3a_top_end (bv_unsigned sp0 - 192 - S1) jA (wz (FR + 688)) (wz (FR + 512))
                              (wz (FR + 528)) (wz (FR + 416)) (wz (FR + 480)) (wz (FR + 1072 + 48))
                              (wz (FR + 1072)) (wz FR) (wz P) (wz N) jg sv)
    /\ rw_cells psegs m FR ([C8 (wz 0x41b58ab3); C8 (wz m3a_desc); C8 (wz m3a_entry_pc)] ++ [CB 1048 jf])
    /\ plan_cellsA m (FR + 1072) pl
    /\ rw_cells psegs m (FR + 1504) [CB 56 jt]
    /\ rw_cells psegs m (shad FR) m3a_sh_cells
    (* d6 (g-residue       ): 0 < P, as the plan chain has it (dpostA's D <= P, 0 < D), for M2-file's memchr pre *)
    /\ ro_cells psegs m P (map C1 rest) /\ length rest = Z.to_nat N /\ 0 < P /\ 0 <= N /\ P + N + 8 <= lo
    /\ acc psegs m P N /\ client c s sp0 P N
    /\ env c s m [] sp0 tp lo
    (* r12: the footprint names the slot's runtime cells on the fake arm (FSM wrote them) *)
    /\ frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA c FK FR)
    /\ zfree m lo SP
    /\ stk psegs m lo SP
    /\ mem_inv psegs m
    (* r12 (appended): on the fake arm the slot is held (FSM's hand-out, carried by LF8) *)
    /\ (FK = 0 \/ ffheld c s m FR).

(** ** The harness's return, after the frame release (lfa_arm_df0xf / df0xr), as the M2 cuts give it *)
(* r12: as m3_postA, the footprint names the cells [FC] on the fake arm *)
Definition mm_postA (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z)
    (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (s : St) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 : Z)
         (FC : list (Z * Z)),
    ms = MS (mkR rax sp0 gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7 s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x
                 t3 t4 t5 t6) F (ret_pc rax) fc None m (seg_rom psegs)
    /\ frm0 fc /\ env c s m [] sp0 tp lo /\ frame c s00 s m00 m sp0 ([sha_of F0 1568; (F0, F0 + 1568)] ++ FC)
    /\ zfree m lo (bv_unsigned sp0)
    (* r11 (G2; appended): the fake frame is released *)
    /\ ffrel s m
    (* r11 G5 (             ; appended): the harness frame F0 is placed: the handed-out fake frame, or a
       frame in the free stack below sp.  r12: with the cells the footprint names on each arm *)
    /\ ((ffr c s F0 /\ FC = ffcells c F0) \/ (lo <= F0 /\ F0 + 1568 <= bv_unsigned sp0 /\ FC = [])) /\ 0 <= F0.

(** ** The cut for the ASan M2-file: from the dispatch in streaming-file mode to the return *)
Definition m2_file_stmtA : Prop :=
  forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (bs : list byte) (pl : rt_plan)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (s : St) (ms : machine_state),
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  (* d5 (             ): M3's entry zfree, for mm_postA's zfree at the return *)
  zfree m00 lo (bv_unsigned sp0) ->
  0 <= lo -> lo + 4320 <= bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp0 - 1792) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1792) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp0 - 1792 ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp0 - 1792 ->
  plan_postA c s00 m00 sp0 gp tp lo bs (m3a_saves rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) pl rest s ms ->
  plan_ok pl -> iflush_ok pl -> p_file pl = true ->
  (* r10 (malloc-form-0145): the file name's length within the round trip's input cap (its malloc's bound) *)
  Z.of_nat (length rest) <= 2 ^ 29 ->
  implM psegs (mstream_file e z pl fuel (map (fun b => bv_unsigned b) rest)) s
    (fun _ s' ms' => evt psegs (mm_postA c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    ms.

(** M3 on the ASan image.  The stack: the 192-byte save frame, realigned to 32 (S1 >= sp - 223), the       at
    S1 - 4096 and the real arm's 1568-byte frame below S1: every callee runs at or above sp - 1792.  The input lies
    below lo, addressable (ASan checks every byte the plan decode reads). *)
Definition m3A_stmt : Prop :=
  forall (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo D SZ : Z) (bs : list byte),
  env c s m [] sp tp lo -> frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 4320 <= bv_unsigned sp ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp - 1792) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 1792) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 1792 ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp - 1792 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ -> acc psegs m D SZ ->
  zfree m lo (bv_unsigned sp) ->
  (* r9: the slot __asan_stack_malloc hands out is fresh, and apart from the input and its shadow (the
     driver gives it at target_run's call: A's TCTX hands out no class-5 frame) *)
  (exists FF0, ffresh c s m FF0 /\ (D + SZ <= FF0 \/ FF0 + rta_ff_size <= D)
               /\ (D + SZ <= shad FF0 \/ shad FF0 + rta_ff_sh <= D)) ->
  (* r10 (malloc-form-0145;           's condition 6: the LAST premise): the round trip's own input cap (the
     binary's srl a0,s3,0x1d at        ); the driver discharges it, no top gains a premise *)
  SZ <= 2 ^ 29 ->
  implM psegs (rt_fuzz_one e z fuel (map (fun b => bv_unsigned b) bs)) s
    (m3_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz rta_entry_entry) fc None m (seg_rom psegs)).

(** ** d3: the plan chain's statement (UA_rt_plan_chainA proves it), and the whole-file / memory cuts *)

(** the plan part under implM: the model's plan decode is pure, so the entry refines any continuation of
    [plan_decode] that holds from the dispatch (plain U_rt_plan_chain.pc_plan_implM_let's shape) *)
Definition plan_chain_stmtA : Prop :=
  forall {A : Type} (k : rt_plan -> list Z -> @M St A) (Q : A -> St -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo D SZ : Z) (bs : list byte),
  env c s m [] sp tp lo -> frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 4320 <= bv_unsigned sp ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp - 1632 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ -> acc psegs m D SZ ->
  zfree m lo (bv_unsigned sp) ->
  (* r9: the slot __asan_stack_malloc hands out is fresh, and apart from the input and its shadow (the
     driver gives it at target_run's call: A's TCTX hands out no class-5 frame) *)
  (exists FF0, ffresh c s m FF0 /\ (D + SZ <= FF0 \/ FF0 + rta_ff_size <= D)
               /\ (D + SZ <= shad FF0 \/ shad FF0 + rta_ff_sh <= D)) ->
  (forall s' ms' pl rest, plan_decode (map (fun b => bv_unsigned b) bs) = (pl, map (fun b => bv_unsigned b) rest) ->
     plan_postA c s m sp gp tp lo bs (m3a_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) pl rest s' ms' ->
     implM psegs (k pl (map (fun b => bv_unsigned b) rest)) s' Q ms') ->
  implM psegs (let '(pl, rest) := plan_decode (map (fun b => bv_unsigned b) bs) in k pl rest) s Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz rta_entry_entry) fc None m (seg_rom psegs)).

(** the frame's shadow at run_init's call: lfa_sh_in with the run's 40 granules (FR + 32 .. FR + 352) cleared, as
    both whole-file paths leave it (UA_rt_entry_plan Dwb; UA_rt_entry_mem W8, which re-poisons destLen / dlen / slen
    to 0xf8, lfa_sh_in's own bytes there) *)
Definition m3a_sh_run : list cell :=
  map C1 (firstn 4 m3a_sh_in ++ repeat (Z_to_bv 8 0) 40 ++ skipn 44 m3a_sh_in).

(** At run_init's call (pc rta_run_init_entry, ra m3a_ret_ri), as both whole-file paths leave it *)
Definition ri_preA (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (sv : list cell) (s : St) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s8 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (m : mem)
         (S1 FR FK : Z) (jA jg jf jt : list byte),
    let SP := if FK =? 0 then FR else S1 in
    ms = MS (mkR (wz m3a_ret_ri) (wz SP) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32)) (wz (FR + 1072)) a2 a3 a4 a5 a6 a7
                 s2 (wz (shad FR)) (wz FK) (wz SHB) (wz (FR + 32)) (wz N) s8 (wz P) s10 (wz FR) t3 t4 t5 t6)
            Fr (wz rta_run_init_entry) fc None m (seg_rom psegs)
    /\ frm0 fc
    /\ S1 = Z.land (bv_unsigned sp0 - 192) (-32) /\ lo <= S1 - 4096 /\ m3a_geo S1 FR
    (* r11 (G2): the real arm carries the decline's release (every state) to the exit *)
    /\ ((FK = 0 /\ FR = S1 - 1568 /\ (forall s1 m1, ffrel s1 m1))
        \/ (FK = FR /\ 0 < FR /\ ffr c s FR
            (* d3 (g-residue       ): on the fake arm the cursor's bytes lie apart from the frame and its shadow
               (r6's (a) and (d) at the input; the stream writes the run in the frame, the exits poison its shadow) *)
            /\ (P + N <= FR \/ FR + 1568 <= P) /\ (P + N <= shad FR \/ shad FR + 196 <= P)
            (* d5 (             , g-residue       ): fsm's (c), so the stack's shadow misses the whole fake frame *)
            /\ (FR + 1568 <= shad 0 \/ shad UTOP <= FR)))
    /\ rw_cells psegs m S1 (m3a_top_end (bv_unsigned sp0 - 192 - S1) jA (wz (FR + 688)) (wz (FR + 512))
                              (wz (FR + 528)) (wz (FR + 416)) (wz FR) (wz (FR + 1072 + 48))
                              (wz (FR + 1072)) (wz FR) (wz P) (wz N) jg sv)
    /\ rw_cells psegs m FR ([C8 (wz 0x41b58ab3); C8 (wz m3a_desc); C8 (wz m3a_entry_pc)] ++ [CB 1048 jf])
    /\ plan_cellsA m (FR + 1072) pl
    /\ rw_cells psegs m (FR + 1504) [CB 56 jt]
    (* d4 (g-residue       ): the frame's last shadow byte only on the real arm.  On the fake arm the one-shot
       pass's calls keep the shadow of client bytes only (LA2), and LF2 leaves the frame's last 8 bytes (the runtime's
       flag slot) out of client memory; nothing after run_init's call reads that byte (the release is
       __asan_stack_free, whose pre names no shadow cell) *)
    /\ rw_cells psegs m (shad FR) (firstn 195 m3a_sh_run)
    /\ (FK = 0 -> rw_cells psegs m (shad FR + 195) (skipn 195 m3a_sh_run))
    /\ ro_cells psegs m P (map C1 rest) /\ length rest = Z.to_nat N /\ 0 <= P /\ 0 <= N /\ P + N + 8 <= lo
    /\ acc psegs m P N /\ client c s sp0 P N
    /\ env c s m [] sp0 tp lo
    (* r12: the footprint names the slot's runtime cells on the fake arm *)
    /\ frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA c FK FR)
    /\ zfree m lo SP
    /\ stk psegs m lo SP
    /\ mem_inv psegs m
    (* r12 (appended): on the fake arm the slot is held *)
    /\ (FK = 0 \/ ffheld c s m FR)
    (* v6 (           , appended): the local at S1 holds FK (dw / dwb store s4 there; the stream loop uses s4 as its
       offset, and W10f / W10s reload s4 from S1 for W13, which releases the fake frame when s4 is nonzero) *)
    /\ ro_cells psegs m S1 [C8 (wz FK)].

(** the whole-file mode's one-shot round trip, in continuation form (plain m2_whole's shape): from the dispatch,
    the model's moneshot then any K that holds from run_init's call *)
Definition m2_whole_stmtA : Prop :=
  forall {Bt : Type} (K : @M St Bt) (Q : Bt -> St -> machine_state -> Prop)
    (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (bs : list byte) (pl : rt_plan) (rest : list byte)
    (sv : list cell) (s : St) (ms : machine_state),
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  0 <= lo -> lo + 4320 <= bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp0 - 1792) ->
  plan_postA c s00 m00 sp0 gp tp lo bs sv pl rest s ms ->
  plan_ok pl -> p_file pl = false ->
  (forall s' ms' P N, ri_preA c s00 m00 sp0 gp tp lo pl P N rest sv s' ms' -> implM psegs K s' Q ms') ->
  implM psegs (e_bind e (moneshot e z pl (map (fun b => bv_unsigned b) rest)) (fun _ => K)) s Q ms.

(** the in-memory stream, from run_init's call to the harness's return *)
Definition m2_mem_stmtA : Prop :=
  forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (s : St) (ms : machine_state),
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  (* d5 (             ): M3's entry zfree, for mm_postA's zfree at the return *)
  zfree m00 lo (bv_unsigned sp0) ->
  0 <= lo -> lo + 4320 <= bv_unsigned sp0 ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1792) ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp0 - 1792 ->
  ri_preA c s00 m00 sp0 gp tp lo pl P N rest (m3a_saves rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) s ms ->
  plan_ok pl -> iflush_ok pl ->
  implM psegs (mstream_mem e z pl fuel (map (fun b => bv_unsigned b) rest)) s
    (fun _ s' ms' => evt psegs (mm_postA c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    ms.

End M3A.
