(** * GzI.GiResetW — inflateReset on gzio_fuzzer's plain 1.4 image at the cell level, from any state (H1d D2p, plain;
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
             , 2026-11-02, for 1.3.1; restated for zlib 1.4 by unit-d, 2026-11-07)

    gz_look's GZIP arm calls inflateReset(strm).  At zlib 1.4 inflateReset (0x1f174) is no longer a leaf: it makes
    a 32-byte frame (ra, s0 - s2), runs inflateStateCheck, and, when wbits <> reqbits, frees the window; then it sets
    wrap := reqwrap, clears wsize / whave / wnext, and runs inflateResetKeep inlined (inflateStateCheck again).
    [gir_reset] states the wbits = reqbits arm (the only one gzio's streams reach: inflateInit2_ sets both to 15, and
    only inflate's zlib-header arm changes wbits, from 0) over only the cells it reads and writes, so that any full
    representation reads them out of its relation:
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** inflateReset in gzio's 1.4 link. *)
Definition GI_INFLATERESET : Z := (symaddr Symbols.Plain.s_inflateReset).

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

Lemma gir_reset : forall (S As mode wrap rwrap wb za zf lo : Z)
    (vti vto vmsg vdt vad vlast v24 v32 v48 v56 v72 v80 v96 v104 v120 v128 v160 v7160 : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells psegs m (S + 16) [C8 vti] ->
  rw_cells psegs m (S + 40) [C8 vto; C8 vmsg; C8 (wz As); C8 (wz za); C8 (wz zf)] ->
  rw_cells psegs m (S + 88) [C4 vdt] ->
  rw_cells psegs m (S + 96) [C8 vad] ->
  rw_cells psegs m As (gir_head_pre S mode wrap rwrap vlast v24 v32) ->
  rw_cells psegs m (As + 48) (gir_mid_pre wb v48 v56 v72 v80) ->
  rw_cells psegs m (As + 96) [C8 v96; C4 v104] -> rw_cells psegs m (As + 120) [C8 v120; C8 v128] ->
  rw_cells psegs m (As + 160) [C8 v160] -> rw_cells psegs m (As + 7160) [C8 v7160] ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < As -> As + 7176 <= lo -> (S + 112 <= As \/ As + 7176 <= S) ->
  0 < za < 2^63 -> 0 < zf < 2^63 -> 16180 <= mode <= 16211 -> 0 <= wrap < 2^31 -> 0 <= rwrap < 2^31 -> 0 <= wb < 2^31 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [(lo, bv_unsigned sp); (S + 16, S + 24); (S + 40, S + 56); (S + 88, S + 92); (S + 96, S + 104);
                         (As + 8, As + 36); (As + 48, As + 64); (As + 72, As + 84); (As + 96, As + 108); (As + 120, As + 136);
                         (As + 160, As + 168); (As + 7160, As + 7168)] m m' /\ wmono psegs m m'
               /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
               /\ rw_cells psegs m' (S + 16) [C8 (wz 0)]
               /\ rw_cells psegs m' (S + 40) [C8 (wz 0); C8 (wz 0); C8 (wz As); C8 (wz za); C8 (wz zf)]
               /\ rw_cells psegs m' (S + 88) [C4 (wz 0)]
               /\ (rwrap = 0 -> rw_cells psegs m' (S + 96) [C8 vad])
               /\ (rwrap <> 0 -> rw_cells psegs m' (S + 96) [C8 (wz (Z.land rwrap 1))])
               /\ rw_cells psegs m' As (gir_head_post S rwrap)
               /\ rw_cells psegs m' (As + 48) (gir_mid_post wb)
               /\ rw_cells psegs m' (As + 96) [C8 (wz 0); C4 (wz 0)]
               /\ rw_cells psegs m' (As + 120) [C8 (wz (As + 1384)); C8 (wz (As + 1384))]
               /\ rw_cells psegs m' (As + 160) [C8 (wz (As + 1384))]
               /\ rw_cells psegs m' (As + 7160) [C8 (wz 18446744069414584321)])
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_INFLATERESET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZT ZQ ZD ZA GA GM G96 G120 G160 GT SP0 S63 LO63 As0 As63 SA ZA0 ZF0 RM WR RW WB MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S + 16, S + 24); (S + 40, S + 56); (S + 88, S + 92); (S + 96, S + 104);
                          (As + 8, As + 36); (As + 48, As + 64); (As + 72, As + 84); (As + 96, As + 108); (As + 120, As + 136);
                          (As + 160, As + 168); (As + 7160, As + 7168)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold gir_head_pre in GA. unfold gir_mid_pre in GM.
  unfold GI_INFLATERESET. carve_frame 32%nat STK.
  (* entry, frame, inflateStateCheck *)
  do 8 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
  do 4 zs. rewrite (swrap32_sub _ 16180) by (try reflexivity; lia). do 2 zs. br_false.
  (* wbits = reqbits: no window free *)
  do 3 zs. br_true.
  do 4 zs.
  (* inflateResetKeep: inflateStateCheck again *)
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false.
  do 2 zs. rewrite (swrap32_sub _ 16180) by (try reflexivity; lia). do 2 zs. br_false.
  do 10 zs.
  destruct (Z.eq_dec rwrap 0) as [W0|W0]; [br_true| br_false; do 2 zs].
  all: do 12 zs.
  all: apply (rw_cells_merge psegs _ As [C8 (wz S)] [C4 (wz mode); C4 vlast]) in GA;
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
