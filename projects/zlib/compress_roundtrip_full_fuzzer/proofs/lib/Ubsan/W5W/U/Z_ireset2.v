(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                   at zlib 1.4 (                  ): the W5W copy of the W5U text below; imports moved to
   W5W/U/Z_ikit and W5V/U/Z_ukit, as the 1.3.1 W5W copy had them. *)
(* W5U/U/Z_ireset2.v at zlib 1.4 (                  ,           s3: the Z_iinit family; DEV draft r0). REWRITTEN.
   The 1.3.1 text (d7 stage; w5u-carry of U/Z_ireset2.v md5                                 ) walked 1.3.1's
   inflateReset2 on the 7160-byte state. At 1.4 the state is 7176 bytes (reqwrap after wrap, reqbits before wbits) and
   inflateInit_ / inflateInit2_ zero it before the reset, so every head cell is concrete, as in unit-d's plain template
   (zl14-small inflateInit_/new P/Z_iinit.v, Module Z_ireset14) and its RT copy W5N/P/Z_ireset2 (plain 1.4).
   Two walks on the U image (ZL2W/RtImageU, objdump                                    ):
   - ireset14_spec: inflateReset at         (inflateResetKeep inlined, frame 32), from the head as inflateInit_ leaves
     it (wrap = reqwrap = 5, reqbits = wbits = 15); inflateInit_ calls it directly (jal at        );
   - ireset2_spec: inflateReset2 at         at windowBits 15, from the head as inflateInit2_ leaves it (strm, mode
     HEAD, every other byte 0); it stores wrap / reqwrap / reqbits / wbits, releases its 48-byte frame and tail-jumps
     to inflateReset (          at        ); same post as ireset14_spec. inflateInit2_ calls it (jal at        ).
   [U] UBSan traps on a misaligned strm or state (unimp         /        ): S mod 8 = 0, As mod 16 = 0, as the 1.3.1
   U text. The file name is kept. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition Z_INFLATERESET : Z := (symaddr Symbols.Ubsan.s_inflateReset).
Definition Z_INFLATERESET2 : Z := (symaddr Symbols.Ubsan.s_inflateReset2).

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
(* [the head as inflateInit2_ leaves it before inflateReset2: strm, mode HEAD, every other byte 0 (the memset)] *)
Definition ireset_pre (S : Z) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)].

Definition ireset14_post_st (S As lo : Z) (ni ai no ao : Z) (p1 p2 jdt jrs : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' S (zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); C4 (wz 0); CB 4 jdt; C8 (wz 1); CB 8 jrs])
    /\ rw_cells usegs m' As (ireset14_post S As)
    /\ rw_cells usegs m' (As + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); C4 (wz 0)].

(* [ireset2_spec's post: ireset14_post_st's body under the 1.3.1 name, so pc-inflate's Zr_iinit keeps its
    `unfold ireset2_post in PO` (pc-inflate         keep ireset2_spec / ireset2_post / ireset_pre)] *)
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

(* The step scripts, shared by both walks here and by W5W/U/Zn_ireset2_wb (one script per stretch of code):
   pc-anchored (r1, after pc-inflate's carry of cv2's walk of the same code: walk to a branch's pc, one zs on the
   branch, then br_false / br_true; r0 counted steps and missed the zs each branch takes):
   - ireset2_check: inflateReset2         ..         (frame 48, saves, inflateStateCheck, the mode range test);
   - ireset2_store:         .. the j to         (wrap, reqwrap, reqbits, wbits; restore; release; j inflateReset);
   - ireset14_check: inflateReset         ..         (frame 32, saves, the first inflateStateCheck through `beq a1, s0`);
   - ireset14_mid:         .. the zs on the `beqz a0` on wrap at        : br_false at a nonzero wrap (the adler store),
     br_true at wrap 0;
   - ireset14_fin: to         (the head's mode + last merged before `sd a3, 8(a1)`), then to the ret at        ; the
     caller does release_frame and the ret's zs. *)
Ltac ir14_wk X := repeat (tryif at_pc X then fail else zs).
Ltac ireset2_check S As :=
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x18)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x20)%Z); zs; try al8 S; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x28)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x30)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x38)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x40)%Z); zs; try al8 As; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x48)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x60)%Z); zs; br_false.
Ltac ireset2_store := ir14_wk (symaddr Symbols.Ubsan.s_inflateReset).
Ltac ireset14_check S As :=
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0x1c)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0x24)%Z); zs; try al8 S; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0x2c)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0x34)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0x3c)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0x44)%Z); zs; try al8 As; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0x4c)%Z); zs; br_true.
Ltac ireset14_mid As :=
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0x7c)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0x88)%Z); zs; br_true;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0xc0)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0xc8)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0xd0)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0xd8)%Z); zs; try al8 As; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0xe0)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0xf0)%Z); zs; br_false;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0x118)%Z); zs.
Ltac ireset14_fin S As GA :=
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0x154)%Z);
  apply (rw_cells_merge usegs _ As [C8 (wz S)] [C4 (wz 16180); C4 (wz 0)]) in GA; cbn [cells_size csize cells_bytes cbytes app Nat.add] in GA;
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset + 0x180)%Z).

Lemma ireset14_spec : forall (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> 0x40000 <= lo ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs]) ->
  rw_cells usegs m As (ireset14_pre S) ->
  rw_cells usegs m (As + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)] ->
  bv_unsigned sp <= S -> S + 112 < 2^63 -> 0 < As -> As + 7176 <= lo ->
  mem_inv usegs m ->
  S mod 8 = 0 -> As mod 16 = 0 ->
  evt usegs (ireset14_post_st S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_INFLATERESET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS GA GT SPS S63 As0 As1 MI SM AM.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold zs_pub in ZS. cbn [app] in ZS. unfold ireset14_pre in GA. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  unfold Z_INFLATERESET. carve_frame 32%nat STK.
  ireset14_check S As. ireset14_mid As. br_false. ireset14_fin S As GA.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. unfold ireset14_post_st. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|]. split; [exact GA| exact GT].
Qed.

Lemma ireset2_spec : forall (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> 0x40000 <= lo ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs]) ->
  rw_cells usegs m As (ireset_pre S) ->
  rw_cells usegs m (As + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)] ->
  bv_unsigned sp <= S -> S + 112 < 2^63 -> 0 < As -> As + 7176 <= lo ->
  mem_inv usegs m ->
  S mod 8 = 0 -> As mod 16 = 0 ->
  evt usegs (ireset2_post S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz 15) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_INFLATERESET2) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS GA GT SPS S63 As0 As1 MI SM AM.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold zs_pub in ZS. cbn [app] in ZS. unfold ireset_pre in GA. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  unfold Z_INFLATERESET2. carve_frame 48%nat STK.
  ireset2_check S As.
  (*        : windowBits 15 >= 0 (bltz not taken); 15 < 48 (       ); wbits := 15 & 15, wrap := (15 >> 4) + 5,          ;
     15 - 8 < 8 (       ); window 0 (beqz at         taken to        ) *)
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x64)%Z). zs. br_false.
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x70)%Z). zs. br_false.
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x98)%Z). zs. br_false.
  ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0xa0)%Z). zs. br_true.
  ireset2_store.
  (*        : inflateReset, inside the 48 bytes carved above *)
  ireset14_check S As. ireset14_mid As. br_false. ireset14_fin S As GA.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. unfold ireset2_post. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|]. split; [exact GA| exact GT].
Qed.
