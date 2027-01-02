(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3DefsPB — NEW, STATEMENT ONLY (       ,           ; the RT-both harness chain merge,           s1):
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
      the plan part's statement on the both image (RtImageB), the B form of RtM3DefsA's plan_postA / plan_chain_stmtA.

    Not a rename of RtM3DefsA: image B's harness carves its frame differently (UB_rt_entry_plan), so the post is
    written in B's layout:
    - the save area is SP0 - 256 (A: SP0 - 192), S1 = (SP0 - 256) & -32, the callee-saved registers at SP0 - 104;
    - the frame FB is the fake frame FK, or (S1 - 1568) & -32 on the stack ([lfb_fb]); the stack pointer is FB on the
      real arm and S1 on the fake arm ([lfb_sp]); the frame header is (the ASan frame magic, lfb_desc, rtb_entry_entry);
    - the spill slots at S1 + 24 .. S1 + 152 ([m3b_loc]: UB_rt_entry_plan.lfb_loc as the plan part leaves it: the
      frame addresses and FK at S1 + 24 .. S1 + 56, 4l's two words at S1 + 64, the take-out slot S1 + 128 holding P,
      the cursor at S1 + 136 at its end);
    - the frame's 196 shadow bytes are [lfb_sh1];
    - the mode dispatch is after rt_take at lfb_ret_tk, with a0 = N (the cursor's length).
    Everything else is plan_postA's, conjunct for conjunct: the input's rest at P (below lo, addressable, the
    client's), env at sp0, the frame relation with the frame and its shadow (and the slot's runtime cells on the fake
    arm) as footprint, the free stack's shadow zero below the stack pointer, the arm facts (the decline's release on
    the real arm; the slot handed out, held and apart on the fake arm).

    plan_chain_stmtB is plan_chain_stmtA with the post replaced and two premise bounds at B's layout: [lo + 4384 <=
    sp] (the real arm's 4096-byte       below S1 >= sp - 287; A: 4320) and FSM's fsstk bound unchanged.  The laws and
    the fake-stack contracts are RtM2ShB / RtM2FsB's (          's                ).

    v6 port (         ,                 group G10a): the frame of UB_rt_entry_plan          (1568 bytes, 196 shadow
    bytes, the plan at FB + 1072, the tail FB + 1504 .. FB + 1568); at the dispatch s3 = shad FB, s7 = SHB, s11 = FB
    (FK is in the slot S1 + 56, no longer in s9); m3b_loc follows lfb_loc v6. plan_chain_stmtB is unchanged. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.UB_rt_cur AsanUbsan.ZL2W.UB_rt_entry_plan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_settings_decode
  Core.ZL2W.U_rt_plan_chain.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** a plan's 432 bytes from [PL]: RtM2MemDefsA.plan_cellsA's body at the both image *)
Definition plan_cellsPB (m : mem) (PL : Z) (pl : rt_plan) : Prop :=
  rw_cells psegs m PL (U_rt_settings_decode.settings_cells (p_set pl))
  /\ rw_cells psegs m (PL + 28) [C4 (wz (Z.b2z (p_file pl))); C4 (wz (Z.b2z (p_finlast pl)));
                                 C4 (wz (Z.of_nat (p_nd pl)))]
  /\ rw_cells psegs m (PL + 40) [C4 (wz (Z.of_nat (p_ni pl)))]
  /\ (forall k, (0 <= k < 8)%nat ->
        rw_cells psegs m (PL + 48 + 24 * Z.of_nat k)
          (U_rt_plan_chain.step_cells (nth k (p_d pl) U_rt_plan_chain.dflt_step)))
  /\ (forall k, (0 <= k < 8)%nat ->
        rw_cells psegs m (PL + 240 + 24 * Z.of_nat k)
          (U_rt_plan_chain.step_cells (nth k (p_i pl) U_rt_plan_chain.dflt_step))).

(** the spill slots at S1 + 24 .. S1 + 152 as the plan part leaves them (UB_rt_entry_plan.lfb_loc after segment 4l
    and rt_take): frame addresses, 4l's ~d / d words, the take-out slot (P), the cursor at its end (P + N, 0) *)
Definition m3b_loc (FB FK P N : Z) (j96 : list byte) : list cell :=
  [C8 (wz (FB + 688)); C8 (wz (FB + 528)); C8 (wz (FB + 480)); C8 (wz (FB + 416)); C8 (wz FK);
   C8 (wz (-1 - (FB + 1120))); C8 (wz (FB + 1120)); C8 (wz (FB + 32)); C8 (wz (FB + 1072)); CB 24 j96; C8 (wz FB);
   C8 (wz P); C8 (wz (P + N)); C8 (wz 0)].

(** the frame's header words, which segment 2b of UB_rt_plan_fakeB0 and segment 2a of UB_rt_entry_plan store: the ASan
    frame magic, lfb_desc, rtb_entry_entry *)
Definition m3b_hdr : list cell := [C8 (wz 0x41b58ab3); C8 (wz lfb_desc); C8 (wz rtb_entry_entry)].

Section M3PB.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable fsstk : Z.
Variable ffr : Cl -> St -> Z -> Prop.
Variable ffresh : Cl -> St -> mem -> Z -> Prop.
Variable ffrel : St -> mem -> Prop.
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.

(** the runtime cells a harness frame [FB] names: none on the real arm (FK = 0), the slot's on the fake arm *)
Definition fcellsB (c : Cl) (FK FB : Z) : list (Z * Z) := if FK =? 0 then [] else ffcells c FB.

(** ** The plan's post at the mode dispatch (lfb_ret_tk) *)
(*           (          ;                     ,                  item 3): the dispatch register s10 is
   wz (FB + 448), as the v6 plan code leaves it (segments 2a / 2b set it, the loop carries it); the one-shot
   walk's W4 reads it.  s10 left the exists.      item 6 (        ): s2 = wz (FB + 512) the same way
   (segments 2a / 2b set it, the loop carries it; mf_fileS and m2_fileJKB read it). *)
Definition plan_postB (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (bs : list byte) (sv : list cell)
    (pl : rt_plan) (rest : list byte) (s : St) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 s9 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
         (m : mem) (S1 FB FK P N : Z) (j96 jf jt j0 jg : list byte),
    ms = MS (mkR (wz lfb_ret_tk) (wz (lfb_sp FK S1)) gp tp t0 t1 t2 sp0 (wz S1) (wz N) a1 a2 a3 a4 a5 a6 a7
                 (wz (FB + 512)) (wz (shad FB)) s4 s5 s6 (wz SHB) s8 s9 (wz (FB + 448)) (wz FB) t3 t4 t5 t6)
           Fr (wz lfb_ret_tk) fc None m (seg_rom psegs)
    /\ frm0 fc
    /\ plan_decode (map (fun b => bv_unsigned b) bs) = (pl, map (fun b => bv_unsigned b) rest)
    /\ lfb_ctx m lo (bv_unsigned sp0) S1 FB FK (lfb_sp FK S1)
    /\ lo + 4384 <= bv_unsigned sp0 /\ bv_unsigned sp0 < 2 ^ 62
    (* the arms: the decline's release (every state) on the real arm; the slot handed out on the fake arm, apart
       from the input's rest, its shadow apart too, outside the shadow of user space *)
    /\ ((FK = 0 /\ (forall s1 m1, ffrel s1 m1))
        \/ (FK <> 0 /\ ffr c s FB
            /\ (P + N <= FB \/ FB + 1568 <= P) /\ (P + N <= shad FB \/ shad FB + 196 <= P)
            /\ (FB + 1568 <= shad 0 \/ shad UTOP <= FB)))
    /\ rw_cells psegs m (S1 + 24) (m3b_loc FB FK P N j96)
    (* r2 (          's fit,       ): the rest of the strip S1 .. sp0 - 104, as junk (plan_postA covers its whole
       strip S1 .. sp0 with m3a_top_end) *)
    /\ rw_cells psegs m S1 [CB 24 j0]
    /\ rw_cells psegs m (S1 + 152) [CB (Z.to_nat (bv_unsigned sp0 - 104 - (S1 + 152))) jg]
    /\ rw_cells psegs m (bv_unsigned sp0 - 104) sv
    /\ rw_cells psegs m FB (m3b_hdr ++ [CB 1048 jf])
    /\ plan_cellsPB m (FB + 1072) pl
    /\ rw_cells psegs m (FB + 1504) [CB 64 jt]
    /\ rw_cells psegs m (shad FB) [CB 196 lfb_sh1]
    /\ ro_cells psegs m P (map C1 rest) /\ length rest = Z.to_nat N /\ 0 < P /\ 0 <= N /\ P + N + 8 <= lo
    /\ acc psegs m P N /\ client c s sp0 P N
    /\ env c s m [] sp0 tp lo
    /\ frame c s00 s m00 m sp0 ([sha_of FB 1568; (FB, FB + 1568)] ++ fcellsB c FK FB)
    /\ zfree m lo (lfb_sp FK S1)
    /\ (FK = 0 \/ ffheld c s m FB).

(** ** The plan part under implM: the entry refines any continuation of [plan_decode] that holds from the dispatch *)
Definition plan_chain_stmtB : Prop :=
  forall {A : Type} (k : rt_plan -> list Z -> @M St A) (Q : A -> St -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo D SZ : Z) (bs : list byte),
  env c s m [] sp tp lo -> frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 4384 <= bv_unsigned sp ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp - 1632 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ -> acc psegs m D SZ ->
  zfree m lo (bv_unsigned sp) ->
  (* the slot __asan_stack_malloc hands out is fresh, and apart from the input and its shadow *)
  (exists FF0, ffresh c s m FF0 /\ (D + SZ <= FF0 \/ FF0 + rta_ff_size <= D)
               /\ (D + SZ <= shad FF0 \/ shad FF0 + rta_ff_sh <= D)) ->
  (forall s' ms' pl rest, plan_decode (map (fun b => bv_unsigned b) bs) = (pl, map (fun b => bv_unsigned b) rest) ->
     plan_postB c s m sp gp tp lo bs (lfb_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) pl rest s' ms' ->
     implM psegs (k pl (map (fun b => bv_unsigned b) rest)) s' Q ms') ->
  implM psegs (let '(pl, rest) := plan_decode (map (fun b => bv_unsigned b) bs) in k pl rest) s Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz rtb_entry_entry) fc None m (seg_rom psegs)).

End M3PB.
