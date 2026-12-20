(** * MgU.GzI.GiResetWMU — inflateReset on minigzip's UBSan image MU at the cell level, from any state, zlib 1.4
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)

           2026-11-12: the plain 1.4 text GzI/GiResetW (unit-d's restatement, 2026-11-07, in union u5) ported to MU
    as the 1.3.1 text of this file was (       's                       psegs -> usegs, MU's pcs, the image bound
    0x42000), with UBSan's alignment checks by hand (marked MU): the walk is the inflateReset half of
    MgU/GzI/GiReset2MU's (the gz UBSan record's GzU/UGiReset2), with the mode, wrap and reqwrap of any state.
    The plain header:

    gz_look's GZIP arm calls inflateReset(strm).  At zlib 1.4 inflateReset (MU: 0x21650) is no longer a leaf: it
    makes a 32-byte frame (ra, s0 - s2), runs inflateStateCheck, and, when wbits <> reqbits, frees the window; then
    it sets wrap := reqwrap, clears wsize / whave / wnext, and runs inflateResetKeep inlined (inflateStateCheck
    again).  [gir_reset] states the wbits = reqbits arm (the only one gzio's streams reach: inflateInit2_ sets both
    to 15, and only inflate's zlib-header arm changes wbits, from 0) over only the cells it reads and writes, so
    that any full representation reads them out of its relation:
    - the z_stream at [S]: total_in (16), total_out / msg / state / zalloc / zfree (40 .. 80), data_type (88, cleared
      at 1.4), adler (96);
    - the 1.4 state at [As]: strm, mode, last, wrap, reqwrap, havedict / flags, dmax (0 .. 36), total, head, reqbits,
      wbits, wsize / whave, wnext (48 .. 84), hold, bits (96 .. 108), lencode, distcode (120 .. 136), next (160),
      sane / back (7160);
    and, inflateStateCheck passing (zalloc, zfree, state non-NULL, state->strm = strm, mode in HEAD .. SYNC), the
    cells after: totals 0, msg NULL, data_type 0, adler = reqwrap & 1 when reqwrap is nonzero, mode HEAD, last 0,
    wrap = reqwrap, havedict 0, flags -1, dmax 32768, total / head / wsize / whave / wnext / hold / bits 0, the code
    pointers at the codes array, sane 1, back -1; Z_OK. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import GiKitMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** inflateReset in MU's 1.4 link. *)
Definition GI_INFLATERESET : Z := (symaddr Symbols.Ubsan.s_inflateReset).

(** The state's first 36 bytes as inflateReset finds them (strm, mode, last, wrap, reqwrap, havedict / flags,
    dmax), and after. *)
Definition gir_head_pre (S mode wrap rwrap : Z) (vlast v24 v32 : word) : list cell :=
  [C8 (wz S); C4 (wz mode); C4 vlast; C4 (wz wrap); C4 (wz rwrap); C8 v24; C4 v32].
Definition gir_head_post (S rwrap : Z) : list cell :=
  [C8 (wz S); C8 (wz 16180); C4 (wz rwrap); C4 (wz rwrap); C8 (wz 18446744069414584320); C4 (wz 32768)].

(** The state's 48 .. 84: total, head, reqbits, wbits (equal), wsize / whave, wnext; and after. *)
Definition gir_mid_pre (wb : Z) (v48 v56 v72 v80 : word) : list cell :=
  [C8 v48; C8 v56; C4 (wz wb); C4 (wz wb); C8 v72; C4 v80].
Definition gir_mid_post (wb : Z) : list cell :=
  [C8 (wz 0); C8 (wz 0); C4 (wz wb); C4 (wz wb); C8 (wz 0); C4 (wz 0)].

(** One step, then the mode test's subtraction read as an integer (wherever the compiler put it). *)
Local Ltac zsw := zs; try (rewrite (swrap32_sub _ 16180) by (try reflexivity; lia)).

Lemma gir_reset : forall (S As mode wrap rwrap wb za zf lo : Z)
    (vti vto vmsg vdt vad vlast v24 v32 v48 v56 v72 v80 v96 v104 v120 v128 v160 v7160 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells usegs m (S + 16) [C8 vti] ->
  rw_cells usegs m (S + 40) [C8 vto; C8 vmsg; C8 (wz As); C8 (wz za); C8 (wz zf)] ->
  rw_cells usegs m (S + 88) [C4 vdt] ->
  rw_cells usegs m (S + 96) [C8 vad] ->
  rw_cells usegs m As (gir_head_pre S mode wrap rwrap vlast v24 v32) ->
  rw_cells usegs m (As + 48) (gir_mid_pre wb v48 v56 v72 v80) ->
  rw_cells usegs m (As + 96) [C8 v96; C4 v104] -> rw_cells usegs m (As + 120) [C8 v120; C8 v128] ->
  rw_cells usegs m (As + 160) [C8 v160] -> rw_cells usegs m (As + 7160) [C8 v7160] ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < As -> As + 7176 <= lo -> (S + 112 <= As \/ As + 7176 <= S) ->
  0 < za < 2^63 -> 0 < zf < 2^63 -> 16180 <= mode <= 16211 -> 0 <= wrap < 2^31 -> 0 <= rwrap < 2^31 -> 0 <= wb < 2^31 ->
  S mod 8 = 0 -> As mod 8 = 0 -> (* MU: UBSan's alignment traps *)
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp); (S + 16, S + 24); (S + 40, S + 56); (S + 88, S + 92); (S + 96, S + 104);
                         (As + 8, As + 36); (As + 48, As + 64); (As + 72, As + 84); (As + 96, As + 108); (As + 120, As + 136);
                         (As + 160, As + 168); (As + 7160, As + 7168)] m m' /\ wmono usegs m m'
               /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp)
               /\ rw_cells usegs m' (S + 16) [C8 (wz 0)]
               /\ rw_cells usegs m' (S + 40) [C8 (wz 0); C8 (wz 0); C8 (wz As); C8 (wz za); C8 (wz zf)]
               /\ rw_cells usegs m' (S + 88) [C4 (wz 0)]
               /\ (rwrap = 0 -> rw_cells usegs m' (S + 96) [C8 vad])
               /\ (rwrap <> 0 -> rw_cells usegs m' (S + 96) [C8 (wz (Z.land rwrap 1))])
               /\ rw_cells usegs m' As (gir_head_post S rwrap)
               /\ rw_cells usegs m' (As + 48) (gir_mid_post wb)
               /\ rw_cells usegs m' (As + 96) [C8 (wz 0); C4 (wz 0)]
               /\ rw_cells usegs m' (As + 120) [C8 (wz (As + 1384)); C8 (wz (As + 1384))]
               /\ rw_cells usegs m' (As + 160) [C8 (wz (As + 1384))]
               /\ rw_cells usegs m' (As + 7160) [C8 (wz 18446744069414584321)])
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_INFLATERESET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZT ZQ ZD ZA GA GM G96 G120 G160 GT SP0 S63 LO63 As0 As63 SA ZA0 ZF0 RM WR RW WB S8 A8 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S + 16, S + 24); (S + 40, S + 56); (S + 88, S + 92); (S + 96, S + 104);
                          (As + 8, As + 36); (As + 48, As + 64); (As + 72, As + 84); (As + 96, As + 108); (As + 120, As + 136);
                          (As + 160, As + 168); (As + 7160, As + 7168)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  unfold gir_head_pre in GA. unfold gir_mid_pre in GM.
  unfold GI_INFLATERESET. carve_frame 32%nat STK.
  (* entry, frame, inflateStateCheck; MU: strm aligned after strm != NULL, state aligned after state != NULL *)
  do 8 zs. br_false. do 2 zs. br_false.
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
  do 6 zsw. br_false.
  (* wbits = reqbits: no window free *)
  do 3 zs. br_true.
  do 6 zs. br_false.
  (* inflateResetKeep: inflateStateCheck again *)
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 4 zsw. br_false.
  do 10 zs.
  destruct (Z.eq_dec rwrap 0) as [W0|W0]; [br_true| br_false; do 2 zs].
  all: do 12 zs.
  all: apply (rw_cells_merge usegs _ As [C8 (wz S)] [C4 (wz mode); C4 vlast]) in GA;
       cbn [cells_size csize cells_bytes cbytes app Nat.add] in GA.
  all: do 6 zs.
  all: do 5 zs.
  all: release_frame FR STK (bv_unsigned sp).
  all: zs.
  all: apply evt_done; do 15 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK|].
  all: split; [exact ZT|]; split; [exact ZQ|]; split; [exact ZD|].
  all: split; [intros E| split; [intros E|]].
  1: exact ZA. 1: contradiction. 2: contradiction.
  2: exact ZA.
  all: unfold gir_head_post, gir_mid_post.
  all: split; [exact GA|]; split; [exact GM|]; split; [exact G96|]; split; [exact G120|].
  all: split; [exact G160| exact GT].
Qed.
