(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zlib_iface Zh_kit Z_ikit Z_ukit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_ireset2: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* zlib 1.4, UBSan build: inflateReset is the 1.4 function at 0x1ee70 (its prologue; the
   1.3.1 inflateReset2 entry was 0x1ed00). inflateInit_ zeroes the new state (memset of 7168
   bytes at state + 8), stores strm, mode = HEAD, wrap = reqwrap = 5 and reqbits = wbits = 15,
   then calls inflateReset. The head (168 bytes) is concrete as inflateInit_ leaves it. *)
Definition Z_INFLATERESET2 : Z := 0x1eee4.

(* [the head (168 bytes) as inflateInit_ leaves it: strm, mode HEAD, last 0, wrap 5, reqwrap 5, reqbits 15, wbits 15,
    every other byte 0; one cell per access width of inflateReset] *)
Definition ireset14_pre (S : Z) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 5); C4 (wz 5); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)].
(* [after inflateReset: mode + last as one word, havedict 0 + flags -1 as one word, dmax 32768, lencode = distcode =
    next = the codes array] *)
Definition ireset14_post (S As : Z) : list cell :=
  [C8 (wz S); C8 (wz 16180); C4 (wz 5); C4 (wz 5); C8 (wz (-4294967296)); C4 (wz 32768); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz (As + 1384)); C8 (wz (As + 1384));
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz (As + 1384))].

Definition ireset2_post (S As lo : Z) (ni ai no ao : Z) (p1 p2 jdt jrs : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' S (zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); C4 (wz 0); CB 4 jdt; C8 (wz 1); CB 8 jrs])
    /\ rw_cells usegs m' As (ireset14_post S As)
    /\ rw_cells usegs m' (As + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); C4 (wz 0)].

Lemma ireset2_spec : forall (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> 0x5f000 <= lo ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs]) ->
  rw_cells usegs m As (ireset14_pre S) ->
  rw_cells usegs m (As + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)] ->
  bv_unsigned sp <= S -> S + 112 < 2^63 -> 0 < As -> As + 7176 <= lo ->
  mem_inv usegs m ->
  S mod 8 = 0 -> As mod 16 = 0 ->
  evt usegs (ireset2_post S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_INFLATERESET2) fc None m (seg_rom usegs)).
Local Ltac wk X := repeat (tryif at_pc X then fail else zs).
Proof.
  intros until m. intros STK LO1 LO2 ZS GA GT SPS S63 As0 As1 MI S8 A16.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  unfold zs_pub in ZS. cbn [app] in ZS. unfold ireset14_pre in GA. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  unfold Z_INFLATERESET2. carve_frame 32%nat STK.
  wk 0x1ef00. zs. br_false.
  wk 0x1ef08. zs. try al8 S. br_false.
  wk 0x1ef10. zs. br_false.
  wk 0x1ef18. zs. br_false.
  wk 0x1ef20. zs. br_false.
  wk 0x1ef28. zs. try al8 As. br_false.
  wk 0x1ef30. zs. br_true.
  wk 0x1ef60. zs. br_false.
  wk 0x1ef6c. zs. br_true.
  wk 0x1efa4. zs. br_false.
  wk 0x1efac. zs. br_false.
  wk 0x1efb4. zs. br_false.
  wk 0x1efbc. zs. try al8 As. br_false.
  wk 0x1efc4. zs. br_false.
  wk 0x1efd4. zs. br_false.
  wk 0x1effc. zs. br_false.
  wk 0x1f038.
  apply (rw_cells_merge usegs _ As [C8 (wz S)] [C4 (wz 16180); C4 (wz 0)]) in GA. cbn [cells_size csize cells_bytes cbytes app Nat.add] in GA.
  wk 0x1f03c.
  wk 0x1f064.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. unfold ireset2_post. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|]. split; [exact GA| exact GT].
Qed.
