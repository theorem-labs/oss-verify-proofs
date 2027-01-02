(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_ireset2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 47 of its 84 lines of code are new or changed and 27 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzI/GiReset2.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 09f2ef0f0a83fa525bd09c6efac9eb1e *)
(** * GzI.GiReset2 — inflateReset(strm) as inflateInit2_(strm, 31) calls it on gzio_fuzzer's 1.4 image

    zlib 1.4's inflateInit2_ no longer calls inflateReset2: it zeroes the fresh state (memset of all but the stream
    back-pointer), stores strm, mode HEAD, wrap = reqwrap = 6 and reqbits = wbits = 15 itself (inflateReset2's
    windowBits arms, inlined: 31 >> 4 = 1 and 31 < 48, so windowBits 15 and wrap 1 + 5), and then calls
    inflateReset (0x20aac).  1.4's inflateReset has a 32-byte frame (ra, s0 - s2); with wbits = reqbits it skips
    the window free, sets wrap := reqwrap, clears wsize / whave / wnext, and runs inflateResetKeep inlined (the
    stream's totals and msg 0, data_type 0, adler = wrap & 1 = 0; the state's total, hold, bits, head 0, mode HEAD,
    last 0, havedict 0, flags -1, dmax 32768, the code pointers at the codes array (state + 1384), sane 1, back -1).
    1.4's struct inflate_state is 7176 bytes: 168 bytes of scalars (reqwrap at 20, reqbits / wbits at 64 / 68,
    the window pointer at 88), lens / work / codes at 168 / 808 / 1384, sane / back / was at 7160.
    - [ireset_pre14 S]: the scalars as inflateInit2_ leaves them at the call;
    - [ireset_post31 S As ..]: the scalars after the reset (the same name and parameters as at 1.3.1; the ten word
      parameters are the fields neither function writes: check, length / offset / extra, lenbits .. have);
    - [ireset14_spec]: the walk. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require Import GiKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** gzio 1.4's inflateReset, and inflateInit2_'s return from it. *)
Definition GI_IRESET14 : Z := 0x20bb0.
Definition PC_GI2_RET3 : Z := 0x20e70.

(** The scalars at the reset call: strm, mode HEAD, last 0, wrap 6, reqwrap 6, reqbits 15, wbits 15, the rest 0. *)
Definition ireset_pre14 (S : Z) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 6); C4 (wz 6); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)].

(** The scalars after inflateReset: mode HEAD / last 0 (one 8-byte cell), wrap 6, reqwrap 6, havedict 0 / flags -1
    (one 8-byte cell), dmax 32768, check [v32], total 0, head NULL, reqbits / wbits 15, wsize / whave / wnext 0,
    window NULL, hold / bits 0, length / offset / extra [v92 v96 v100], lencode / distcode at the codes array,
    lenbits .. have [v120 .. v140], next at the codes array. *)
Definition ireset_post31 (S As : Z) (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 : word) : list cell :=
  [C8 (wz S); C8 (wz 16180); C4 (wz 6); C4 (wz 6); C8 (wz 18446744069414584320); C4 (wz 32768); C4 (wz 0);
   C8 v32; C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 v92; C4 v96; C4 v100; C8 (wz (As + 1384)); C8 (wz (As + 1384));
   C4 v120; C4 v124; C4 v128; C4 v132; C4 v136; C4 v140; C8 (wz (As + 1384))].

Lemma ireset_pre14_size : forall S, Z.of_nat (cells_size (ireset_pre14 S)) = 168.
Proof. intros. reflexivity. Qed.
Lemma ireset_post31_size14 : forall S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140,
  Z.of_nat (cells_size (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140)) = 168.
Proof. intros. reflexivity. Qed.

(** The stream's data_type word (and its padding) after the reset clears data_type. *)
Definition gi_dt14 (jdt : list byte) : list byte := le4 (wz 0) ++ firstn 4 (skipn 4 jdt).

Definition ireset14_post (S As lo : Z) (ni ai no ao : Z) (p1 p2 jdt jrs : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' S (gi_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
                                                            CB 8 (gi_dt14 jdt); C8 (wz 0); CB 8 jrs])
    /\ rw_cells psegs m' As (ireset_post31 S As (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0))
    /\ rw_cells psegs m' (As + 7160) [C8 (wz 18446744069414584321)].

Lemma ireset14_spec : forall (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt jad jrs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> 0x60000 <= lo ->
  rw_cells psegs m S (gi_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 8 jdt; CB 8 jad; CB 8 jrs]) ->
  rw_cells psegs m As (ireset_pre14 S) ->
  rw_cells psegs m (As + 7160) [C8 (wz 0)] ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < As -> As + 7176 <= lo -> (S + 112 <= As \/ As + 7176 <= S) ->
  mem_inv psegs m ->
  evt psegs (ireset14_post S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_IRESET14) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS GA GT SPS S63 LO63 As0 As1 SA MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold gi_pub in ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  apply (rw_cells_split_CB psegs m S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to);
                                      C8 (wz 0); C8 (wz As); C8 (wz 117548); C8 (wz 117564); C8 (wz 0)]
           8 jdt [CB 8 jad; CB 8 jrs] [4; 4]%nat) in ZS; [|reflexivity]. cbn [app mk_CB_cells] in ZS.
  unfold ireset_pre14 in GA.
  unfold GI_IRESET14. carve_frame 32%nat STK.
  (* entry, frame, inflateStateCheck *)
  do 8 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
  do 6 zs. br_false.
  (* wbits = reqbits: no window free *)
  do 3 zs. br_true.
  do 4 zs.
  (* inflateResetKeep: inflateStateCheck again *)
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 4 zs. br_false.
  do 10 zs. br_false.
  do 2 zs.
  do 12 zs.
  apply (rw_cells_merge psegs _ As [C8 (wz S)] [C4 (wz 16180); C4 (wz 0)]) in GA. cbn [cells_size csize cells_bytes cbytes app Nat.add] in GA.
  do 6 zs.
  do 5 zs.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. unfold ireset14_post. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [| split; [exact GA| exact GT]].
  unfold gi_pub, Z_ZCALLOC, Z_ZCFREE, gi_dt14; cbn [app].
  eapply gi_cells_recast; [exact ZS| |].
  - pose proof ZS as Z'. destruct Z' as [[W _] _]. cbn [cells_wf cell_wf] in W |- *.
    repeat match type of W with _ /\ _ => let A := fresh "Wa" in destruct W as [A W] end.
    repeat split; try exact I; try assumption.
    rewrite length_app, length_le4. lia.
  - cbn [cells_bytes cbytes]. rewrite <- !app_assoc. reflexivity.
Qed.
