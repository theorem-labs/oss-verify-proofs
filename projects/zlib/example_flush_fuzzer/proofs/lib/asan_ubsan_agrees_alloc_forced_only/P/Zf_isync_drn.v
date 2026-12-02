(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zlib_iface Zh_kit Z_ikit Z_dinit_kit Zg_adler32_loops.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zf_isync_defs Zf_iresetG Zf_isync_srch.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [the state at E: mode SYNC, the bit buffer shifted out, bits 0, have = the count over the k drained bytes] *)
Definition isy_sE (s : inflate_state) (k : nat) (r : Z) : inflate_state :=
  iset_have (iset_bits (iset_hold (iset_mode s SYNC) (shr8n (Z.shiftr (is_hold s) r) k)) 0)
            (fst (syncsearch_loop (drain_bytes (Z.shiftr (is_hold s) r) k) 0 0)).

Lemma isy_sE_enter : forall s (k : nat) r, is_mode s <> SYNC -> is_bits s = 8 * Z.of_nat k + r -> 0 <= r < 8 ->
  sync_enter s = isy_sE s k r.
Proof. intros s k r HM HB Hr. unfold isy_sE. apply sync_enter_run; assumption. Qed.

(* [the k bytes the drain stores, as the stepper leaves them] *)
Fixpoint drain_cells (h : Z) (k : nat) : list byte :=
  match k with O => [] | S k' => Z_to_bv 8 h :: drain_cells (Z.shiftr h 8) k' end.

Lemma drain_cells_bz8 : forall k h, bz8 (drain_cells h k) = drain_bytes h k.
Proof.
  induction k as [|k IH]; intros h; cbn [drain_cells drain_bytes]; [reflexivity|].
  rewrite bz8_cons, bz_byte, IH. reflexivity.
Qed.

Lemma drain_cells_length : forall k h, length (drain_cells h k) = k.
Proof. induction k as [|k IH]; intros h; cbn [drain_cells length]; [reflexivity|]. rewrite IH. reflexivity. Qed.

(* [a byte store from a register] *)
Lemma g_le1_wz : forall v, le1 (wz v) = [Z_to_bv 8 v].
Proof.
  intros v. rewrite le1_Z. unfold le1. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  apply Z_to_le_bytes_mod. cbn; lia.
Qed.

(* [the bytes of buf, from the frame's cells] *)
Lemma isy_buf_bytes : forall (m : mem) A (j0 bs rest : list byte), length j0 = 4%nat ->
  bytes_at psegs m A (j0 ++ bs ++ rest) -> bytes_at psegs m (A + 4) bs.
Proof.
  intros m A j0 bs rest L H. apply bytes_at_app in H. destruct H as [_ H]. rewrite L in H. change (Z.of_nat 4) with 4 in H.
  apply bytes_at_app in H. exact (proj1 H).
Qed.

(* [cut E: s1 = the state, a0 = the stream, s2 = TYPE, a1 = have, a5 = avail_in] *)
Definition isy_at_E (L : ilay) (sE : inflate_state) (lo ain : Z) (strm : list cell) (f5 f4 f3 f2 f1 f0 fra : word)
    (ra sp gp tp s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a6 a7 t3 t4 t5 t6 j0 jb m',
    ms' = MS (mkR ra (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 (wz (il_As L)) (wz (il_S L)) (wz (is_have sE)) a2 a3 a4 (wz ain) a6 a7
                  (wz 16191) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz ZF_ISY_E) fc None m' (seg_rom psegs)
    /\ rw_cells psegs m' (bv_unsigned sp + -64) (isy_frame j0 jb f5 f4 f3 f2 f1 f0 fra)
    /\ stk psegs m' lo (bv_unsigned sp + -64)
    /\ rw_cells psegs m' (il_S L) strm
    /\ isA m' L sE
    /\ munch [(lo, bv_unsigned sp); (il_As L, il_As L + 168)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

(* a byte store from a register into a frame cell *)
Local Ltac zsb := zstep; rewrite g_le1_wz; mem_after_store.
(* one turn of the drain loop up to its bne: add a2 ; sb a4,0(a1) ; add a1 ; srl a4 ; bne a1,a3 *)
Local Ltac drn_turn := zs; zsb; zs; zs; zs.

(* from the bits load at 0x1ef90 to the beqz at 0x1efb0, the bit count being B8 + r *)
Local Ltac drn_head B8 r RB GA :=
  rewrite RB in GA;
  do 4 zs; br_true;
  do 8 zs;
  rewrite ?(bits_low B8 r), ?(land63_id r), ?(bits_high B8 r) in * by (first [lia | reflexivity]);
  zs.

Local Ltac drn_finish FR STK ZS GA MU WM :=
  g_merge_at FR 4%nat 4%nat;
  apply evt_done; unfold isy_at_E; do 15 eexists; split; [reflexivity|];
  split; [unfold isy_frame; exact FR|]; split; [exact STK|];
  split; [unfold irg_strm, zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|];
  split; [unfold isA, isA_cells, isy_sE; ired; cbn [shr8n]; exact GA|];
  split; [exact MU|]; split; [exact WM| eassumption].

(* from the head of the buf search (0x1eff8) on: the loop over the Kn drained bytes, then have and avail_in *)
Local Ltac drn_search s r Kn j0 sp FR STK ZS GA MU WM :=
  let WF := fresh "WF" in let HB := fresh "HB" in let LJ := fresh "LJ" in
  pose proof FR as [[WF HB] _]; cbn [cells_wf cell_wf] in WF; cbn [cells_bytes cbytes] in HB;
  assert (LJ : length j0 = 4%nat) by (destruct WF as [LJ _]; exact LJ);
  apply (isy_buf_bytes _ _ j0 (drain_cells (Z.shiftr (is_hold s) r) Kn) _ LJ) in HB;
  eapply evt_cut;
  [ eapply evt_eq;
    [| eapply (isy_s1_loop (drain_cells (Z.shiftr (is_hold s) r) Kn)) with (p := bv_unsigned sp + -64 + 4) (idx := 0) (n := Z.of_nat Kn) (got := 0);
       [ replace (bv_unsigned sp + -64 + 4 + 0) with (bv_unsigned sp + -64 + 4) by lia; exact HB
       | cbn [drain_cells]; discriminate
       | lia | lia | rewrite drain_cells_length; lia | rewrite drain_cells_length; lia | lia | lia | eassumption ]];
    zreg_eq
  | let ms' := fresh "ms'" in intros ms' (?a6' & ?a7' & ->); clear HB WF;
    rewrite drain_cells_bz8; unfold ZF_ISY_J;
    do 2 zs;
    drn_finish FR STK ZS GA MU WM ].

Lemma isy_drn : forall (L : ilay) (s : inflate_state) (lo : Z) (ni ain ti no ao to : Z) (p1 p2 : list byte)
    (wmsg wopq wdt : word) (p3 : list byte) (wad wrs : word) (k : nat) (r : Z) (j0 jb : list byte) (f5 f4 f3 f2 f1 f0 fra : word)
    (ra sp gp tp t0 t1 t2 s0 a1 a3 a4 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -64) (isy_frame j0 jb f5 f4 f3 f2 f1 f0 fra) ->
  stk psegs m lo (bv_unsigned sp + -64) -> lo <= bv_unsigned sp - 64 -> 0x5c000 <= lo ->
  rw_cells psegs m (il_S L) (irg_strm (il_As L) ni ain ti no ao to p1 p2 wmsg wopq wdt p3 wad wrs) ->
  isA m L s ->
  HEAD <= is_mode s <= SYNC -> is_mode s <> SYNC ->
  is_bits s = 8 * Z.of_nat k + r -> 0 <= r < 8 -> (k <= 4)%nat -> 0 <= is_hold s < 2^64 -> 0 <= ain < 2^31 ->
  bv_unsigned sp <= il_S L -> il_S L + 112 < 2^63 -> 0 < il_As L -> il_As L + 7176 <= lo ->
  mem_inv psegs m ->
  evt psegs (isy_at_E L (isy_sE s k r) lo ain (irg_strm (il_As L) ni ain ti no ao to p1 p2 wmsg wopq wdt p3 wad wrs)
               f5 f4 f3 f2 f1 f0 fra ra sp gp tp s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 (wz (il_As L)) (wz (il_S L)) a1 (wz (is_mode s)) a3 a4 (wz ain) a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZF_ISY_B) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 ZS GA RM NS RB Rr Rk RH RA SPS S63 As0 As1 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (il_As L, il_As L + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold irg_strm, zs_pub in ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  open_isA GA. unfold HEAD, SYNC in RM, NS. unfold isy_frame in FR.
  g_split_at FR 4%nat [1; 1; 1; 1]%nat.
  unfold ZF_ISY_B, ZF_ISY_E.
  destruct k as [|[|[|[|[|k]]]]]; [| | | | | lia].
  - (* no whole byte: 0x1f03c *)
    change (8 * Z.of_nat 0) with 0 in RB.
    drn_head 0 r RB GA. br_true.
    do 3 zs.
    drn_finish FR STK ZS GA MU WM.
  - change (8 * Z.of_nat 1) with 8 in RB.
    drn_head 8 r RB GA. br_false.
    do 6 zs.
    drn_turn. br_false.
    do 6 zs.
    drn_search s r 1%nat j0 sp FR STK ZS GA MU WM.
  - change (8 * Z.of_nat 2) with 16 in RB.
    drn_head 16 r RB GA. br_false.
    do 6 zs.
    drn_turn. br_true. drn_turn. br_false.
    do 6 zs.
    drn_search s r 2%nat j0 sp FR STK ZS GA MU WM.
  - change (8 * Z.of_nat 3) with 24 in RB.
    drn_head 24 r RB GA. br_false.
    do 6 zs.
    drn_turn. br_true. drn_turn. br_true. drn_turn. br_false.
    do 6 zs.
    drn_search s r 3%nat j0 sp FR STK ZS GA MU WM.
  - change (8 * Z.of_nat 4) with 32 in RB.
    drn_head 32 r RB GA. br_false.
    do 6 zs.
    drn_turn. br_true. drn_turn. br_true. drn_turn. br_true. drn_turn. br_false.
    do 6 zs.
    drn_search s r 4%nat j0 sp FR STK ZS GA MU WM.
Qed.
