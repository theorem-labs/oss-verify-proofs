(** * GzI.GiInit2 — inflateInit2_(strm, 31, "1.4", 112) on gzio_fuzzer's 1.4 image: the machine segments
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)

    gz_look zeroes zalloc / zfree / opaque and calls inflateInit2(&state->strm, 15 + 16).  zlib 1.4's inflateInit2_
    (0x1f2f8) checks its arguments before it makes its 32-byte frame (ra, s0 - s2; s1 = strm, s2 = windowBits,
    s0 = the state), sets msg NULL and the default zalloc / zfree (zcalloc / zcfree, computed pc-relative: no GOT
    read), calls zalloc(opaque, 1, 7176) (zcalloc multiplies and tail-calls malloc), zeroes the state but its
    first 8 bytes (memset(state + 8, 0, 7168)), stores strm->state, state->strm, mode HEAD, and (inflateReset2's
    windowBits arms, inlined) wrap = reqwrap = 6, reqbits = wbits = 15, then calls inflateReset
    ([GzI.GiReset2.ireset14_spec]):
    - [gi2_to_malloc]: entry to malloc's entry (through zcalloc);
    - [gi2_null]: malloc returned NULL: inflateInit2_ returns Z_MEM_ERROR;
    - [gi2_block]: malloc returned [A]: memset (P.F_memset's [memset_callZ]), the stores, inflateReset; Z_OK.
      The block afterwards: the reset's 168 bytes of scalars, the arrays zero, sane 1 / back -1, was 0. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import F_memset.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit GiReset2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** gzio 1.4's addresses: inflateInit2_, its returns from zalloc and from memset, malloc, and the "1.4" gz_look
    passes. *)
Definition GI_INFLATEINIT2_ : Z := (symaddr Symbols.Plain.s_inflateInit2_).
Definition PC_GI2_RET : Z := (symaddr (Symbols.Plain.s_inflateInit2_ + 0x80)%Z).
Definition PC_GI2_RET2 : Z := (symaddr (Symbols.Plain.s_inflateInit2_ + 0x9c)%Z).
Definition GI_MALLOC : Z := (symaddr Symbols.Plain.s_default_malloc).
Definition A_ZVERSION_GZ : Z := (symaddr (Symbols.Plain.Sec.s_rodata + 0x260)%Z).

(** The first 152 bytes of a fresh block cut the way 1.3.1's inflate_state fields lie.  Unused at 1.4 (the block
    goes to [gi2_block] whole, as [CB 7176]); kept for the 1.3.1-shaped recast lemmas that still state it
    (GiCalls.gi_recast, IBridge.ib_recast, GiInit2J.gj_recast). *)
Definition gi_rawA (v0 v8 v12 v16 v20 v24 v32 v40 v48 v56 v60 v64 v72 v80 v88 v92 v96 v100 v104 v112 v120 v124 v128 v132 v136 v140 v144 : word)
    : list cell :=
  [C8 v0; C4 v8; C4 v12; C4 v16; C4 v20; C8 v24; C8 v32; C8 v40; C8 v48; C4 v56; C4 v60; C8 v64; C8 v72;
   C8 v80; C4 v88; C4 v92; C4 v96; C4 v100; C8 v104; C8 v112; C4 v120; C4 v124; C4 v128; C4 v132; C4 v136; C4 v140; C8 v144].

(** [Malloc.Malloc_ifaceP.rw_cells_app] (IBridge's [ib_rw_cells_app], which imports this file). *)
Lemma gi2_rw_cells_app : forall m A cs1 cs2,
  rw_cells psegs m A (cs1 ++ cs2) <->
  rw_cells psegs m A cs1 /\ rw_cells psegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split.
  - intros [[[W1 W2] [B1 B2]] WR].
    pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
    destruct WR as (HA & HN & HW).
    split; [split; [split; assumption|] | split; [split; assumption|]].
    + split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply HW. lia.
  - intros [[[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)]].
    pose proof (cells_bytes_length cs1 W1) as L1.
    split; [split; [split; assumption| split; [exact B1| rewrite L1; exact B2]] |].
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

(** The 160 bytes of scalars after the stream back-pointer, all zero (memset), cut the way inflateInit2_ and
    inflateReset read and write them. *)
Definition gi_z160 : list cell :=
  [C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)].

Definition gi_zeros (n : nat) : list byte := repeat (Z_to_bv 8 0) n.

(** The block's two big cells, under names the stepping tactics do not look into (they size every [rw_cells] chunk
    in context, and a 7168- or 6992-byte cell is beyond their literal arithmetic). *)
Definition gi_mid_pre (m : mem) (A : Z) (junk : list byte) : Prop :=
  rw_cells psegs m (A + 8) [CB 7168 (firstn 7168 (skipn 8 junk))].
Definition gi_mid_post (m : mem) (A : Z) : Prop := rw_cells psegs m (A + 168) [CB 6992 (gi_zeros 6992)].

(** memset(state + 8, 0, 7168)'s bytes, cut: the scalars, the arrays, the tail (sane / back, was, padding). *)
Lemma gi_memset_cut : forall m A,
  rw_cells psegs m (A + 8) [CB (Z.to_nat 7168) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 7168))] ->
  rw_cells psegs m (A + 8) gi_z160 /\ rw_cells psegs m (A + 168) [CB 6992 (gi_zeros 6992)]
  /\ rw_cells psegs m (A + 7160) [C8 (wz 0); C4 (wz 0); CB 4 (gi_zeros 4)].
Proof.
  intros m A H.
  assert (H' : rw_cells psegs m (A + 8) (gi_z160 ++ [CB 6992 (gi_zeros 6992)] ++ [C8 (wz 0); C4 (wz 0); CB 4 (gi_zeros 4)])).
  { eapply gi_cells_recast; [exact H| |].
    - unfold gi_z160, gi_zeros. cbn [app cells_wf cell_wf]. repeat split; try exact I; apply repeat_length.
    - vm_compute. reflexivity. }
  apply gi2_rw_cells_app in H'. destruct H' as [H1 H2]. apply gi2_rw_cells_app in H2. destruct H2 as [H2 H3].
  change (Z.of_nat (cells_size gi_z160)) with 160 in H2, H3. change (Z.of_nat (cells_size [CB 6992 (gi_zeros 6992)])) with 6992 in H3.
  replace (A + 8 + 160) with (A + 168) in H2, H3 by lia. replace (A + 168 + 6992) with (A + 7160) in H3 by lia.
  split; [exact H1| split; [exact H2| exact H3]].
Qed.

Definition gi2_at_malloc (S lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate : word) (jrest : list byte)
    (wb ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz PC_GI2_RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 (wz S) (wz 7176) a1 a2 a3 a4 a5 a6 a7
                  wb s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GI_MALLOC) fc None m' (seg_rom psegs)
    /\ rw_cells psegs m' (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk psegs m' lo (bv_unsigned sp + -32)
    /\ rw_cells psegs m' S (gi_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest])
    /\ munch [(lo, bv_unsigned sp); (S, S + 112)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma gi2_to_malloc : forall (S lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells psegs m S (gi_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  0 < S -> (S + 112 <= 0x10000 \/ (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= S) -> S + 112 <= lo -> lo < 2^63 ->
  mem_inv psegs m ->
  evt psegs (gi2_at_malloc S lo ni ai ti no ao to p1 p2 jstate jrest a1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 (wz A_ZVERSION_GZ) (wz GI_ZS_SIZE) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_INFLATEINIT2_) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS S0 SPS S63 LO63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gi_pub in ZS. cbn [app] in ZS.
  unfold GI_INFLATEINIT2_, A_ZVERSION_GZ, GI_ZS_SIZE. carve_frame 32%nat STK.
  (* the argument checks, msg, zalloc *)
  do 2 zs. br_false. do 2 zs. br_false. do 3 zs. br_false. zs. br_false.
  do 3 zs. br_false.
  (* the default zalloc / opaque, the frame *)
  do 9 zs.
  (* windowBits into s2, the default zfree *)
  do 3 zs. br_false.
  (* zalloc(opaque, 1, 7176): zcalloc, then its tail call of malloc *)
  do 9 zs.
  do 4 zs.
  apply evt_done. unfold gi2_at_malloc. do 15 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold gi_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gi2_null : forall (lo : Z) (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s0 s1 x8 x9 x18 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo -> bv_unsigned sp < 2^63 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-4)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp))
    (MS (mkR (wz PC_GI2_RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 x8 x9 (wz 0) a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GI2_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold PC_GI2_RET. zs. br_true. do 2 zs. do 5 zs.
  release_frame FR STK (bv_unsigned sp).
  do 2 zs.
  apply evt_done. do 15 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

Definition gi2_block_post (S A lo : Z) (ni ai no ao : Z) (p1 p2 jrest : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (A, A + 7176)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' S (gi_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
                                                           CB 8 (gi_dt14 (firstn 8 jrest)); C8 (wz 0); CB 8 (firstn 8 (skipn 8 (skipn 8 jrest)))])
    /\ rw_cells psegs m' A (ireset_post31 S A (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0))
    /\ rw_cells psegs m' (A + 168) [CB 6992 (gi_zeros 6992)]
    /\ rw_cells psegs m' (A + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); CB 4 (gi_zeros 4)].

Lemma gi2_block : forall (S A lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate : word) (jrest junk : list byte)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s0 s1 x8 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 128 -> (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells psegs m S (gi_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  rw_cells psegs m A [CB (Z.to_nat 7176) junk] ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < A -> A + 7176 <= lo -> (S + 112 <= A \/ A + 7176 <= S) ->
  mem_inv psegs m ->
  evt psegs (gi2_block_post S A lo ni ai no ao p1 p2 jrest ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GI2_RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 x8 (wz S) (wz A) a1 a2 a3 a4 a5 a6 a7 (wz 31) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GI2_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 ZS GB SPS S63 LO63 A0 A1 SA MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (A, A + 7176)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gi_pub in ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  apply (rw_cells_split_CB psegs m S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to); C8 (wz 0); C8 jstate; C8 (wz (symaddr Symbols.Plain.s_zcalloc)); C8 (wz (symaddr Symbols.Plain.s_zcfree)); C8 (wz 0)]
           24 jrest [] [8; 8; 8]%nat) in ZS; [|reflexivity]. cbn [app mk_CB_cells] in ZS.
  (* the block: its first 8 bytes (state->strm), and the 7168 memset zeroes *)
  apply (rw_cells_split_CB psegs m A [] (Z.to_nat 7176) junk [] [8; 7168]%nat) in GB; [|reflexivity]. cbn [app mk_CB_cells] in GB.
  change [CB 8 (firstn 8 junk); CB 7168 (firstn 7168 (skipn 8 junk))] with ([CB 8 (firstn 8 junk)] ++ [CB 7168 (firstn 7168 (skipn 8 junk))]) in GB.
  apply gi2_rw_cells_app in GB. destruct GB as [G0 GM]. change (Z.of_nat (cells_size [CB 8 (firstn 8 junk)])) with 8 in GM.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  assert (E32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
  (* the big cells stay out of the stepping tactic's sight (it sizes every chunk it sees) *)
  assert (GMh : gi_mid_pre m A junk) by exact GM. clear GM.
  unfold PC_GI2_RET. zs. br_false.
  do 6 zs.
  (* memset(state + 8, 0, 7168) *)
  unfold gi_mid_pre in GMh.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply memset_callZ with (D := A + 8) (C := 0) (N := 7168); [exact GMh| eassumption| lia| lia| lia| lia]
                    | clear GMh; post_call segs mm] end.
  destruct (gi_memset_cut _ A POST) as (GZ & GMid & GT). clear POST. unfold gi_z160 in GZ.
  lazymatch type of GMid with rw_cells _ ?mm _ _ =>
    pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] mm) as MUm;
    pose proof (wmono_refl psegs mm) as WMm end.
  lazymatch type of GMid with rw_cells _ ?mm _ _ => assert (GMh : gi_mid_post mm A) by exact GMid end. clear GMid.
  change [C8 (wz 0); C4 (wz 0); CB 4 (gi_zeros 4)] with ([C8 (wz 0)] ++ [C4 (wz 0); CB 4 (gi_zeros 4)]) in GT.
  apply gi2_rw_cells_app in GT. destruct GT as [GT1 GT2]. change (Z.of_nat (cells_size [C8 (wz 0)])) with 8 in GT2.
  replace (A + 7160 + 8) with (A + 7168) in GT2 by lia.
  (* strm->state, state->strm, mode, the windowBits arms *)
  do 10 zs. br_false. do 2 zs. br_false. do 3 zs. br_false. do 5 zs. br_true.
  do 6 zs.
  (* inflateReset *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (GA : rw_cells psegs mm A (ireset_pre14 S))
      by (unfold ireset_pre14; refine (proj2 (gi2_rw_cells_app mm A [C8 (wz S)] _) _); split; [exact G0|];
          change (Z.of_nat (cells_size [C8 (wz S)])) with 8; exact GZ)
  end.
  eapply evt_cut.
  { eapply (ireset14_spec S A lo ni ai ti no ao to p1 p2 (firstn 8 jrest) (firstn 8 (skipn 8 jrest)) (firstn 8 (skipn 8 (skipn 8 jrest))));
      [rewrite E32; exact STK| rewrite E32; lia| exact LO2| unfold gi_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; eassumption| exact GA| exact GT1
      | exact SPS| exact S63| exact LO63| exact A0| exact A1| exact SA| eassumption]. }
  intros ms' PO. unfold ireset14_post in PO.
  destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUc & WMc & MIc & STK' & ZS' & GA' & GT').
  rewrite E32 in *. clear GA GT1 GZ G0 STK.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m' MUc WMc end. clear MUc WMc.
  replace (ret_pc (wz (symaddr (Symbols.Plain.s_inflateInit2_ + 0x13c)%Z))) with (wz (symaddr (Symbols.Plain.s_inflateInit2_ + 0x13c)%Z)) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  zs. br_true. do 2 zs. do 5 zs.
  release_frame FR STK' (bv_unsigned sp).
  do 2 zs.
  apply evt_done. unfold gi2_block_post. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK'|].
  split; [exact ZS'|]. split; [exact GA'|].
  split; [unfold gi_mid_post in GMh; eapply (rw_cells_transport psegs _ _ _ _ _ GMh MUm WMm);
          change (Z.of_nat (cells_size [CB 6992 (gi_zeros 6992)])) with 6992;
          cbn [disjoint_from]; repeat split; try exact I; lia|].
  change [C8 (wz 18446744069414584321); C4 (wz 0); CB 4 (gi_zeros 4)] with ([C8 (wz 18446744069414584321)] ++ [C4 (wz 0); CB 4 (gi_zeros 4)]).
  apply gi2_rw_cells_app. split; [exact GT'|]. change (Z.of_nat (cells_size [C8 (wz 18446744069414584321)])) with 8.
  replace (A + 7160 + 8) with (A + 7168) by lia. eassumption.
Qed.
