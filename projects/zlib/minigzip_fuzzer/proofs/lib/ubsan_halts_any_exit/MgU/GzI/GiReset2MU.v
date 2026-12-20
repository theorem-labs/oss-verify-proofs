(** * MgU.GzI.GiReset2MU — inflateReset2(strm, 31) on minigzip's UBSan image MU, zlib 1.4
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)

           2026-11-12: the gz UBSan record's 1.4 text GzU/UGiReset2 (       , 2026-11-08: the same function on gzio's
    patched UBSan image) relocated to MU, as the 1.3.1 text of this file was rme's u2t GzU/UGiReset2 relocated.  MU's
    1.4 code has the record's shape (issued minigzip UBSan link: inflateReset 0x21650, 32-byte frame, trap 0x217d4;
    inflateReset2 0x217d8, 48-byte frame; inflateInit2_ 0x218fc: the record's 0x19b3c / 0x19cc4 / 0x19de8 at the same
    distances); MgU/GzI/GiKitMU holds MU's pcs.  The record's header, with GU's addresses:

    GzU.UGiReset2 — U5: inflateReset2(strm, 31) on gzio's UBSan 1.4 image (GzI/GiReset2 at [usegs])

    zlib 1.4.  The UBSan build's inflateInit2_ (0x19de8) zeroes the fresh 7176-byte state (memset), stores strm and
    mode HEAD, and calls inflateReset2(strm, 31) (0x19cc4; 48-byte frame: ra, s0 - s3).  inflateReset2 checks the
    stream (UBSan: strm and state 8-aligned, trap 0x19de4), takes windowBits 31's arms (31 >> 4 = 1 and 31 < 48:
    windowBits 15, wrap 1 + 5), finds the window NULL, stores wrap / reqwrap = 6 and reqbits / wbits = 15 (state + 16
    / 20 / 64 / 68) and TAIL-CALLS inflateReset (0x19b3c; 32-byte frame: ra, s0 - s2; UBSan trap 0x19cc0), which runs
    as plain 1.4's (GzI/GiReset2's [ireset14_spec]): wbits = reqbits (no window free), wrap := reqwrap, wsize / whave
    / wnext 0, and inflateResetKeep inlined (the stream's totals and msg 0, data_type 0, adler = wrap & 1 = 0; the
    state's total, hold, bits, head 0, mode HEAD, last 0, havedict 0, flags -1, dmax 32768, the code pointers at the
    codes array (state + 1384), sane 1, back -1).
    - [ireset2_pre14U S]: the state's scalars at the inflateReset2 call (GzI/GiReset2's [ireset_pre14] with wrap,
      reqwrap, reqbits and wbits still 0: inflateInit2_'s memset);
    - [ireset2_post31]: GzI/GiReset2's [ireset14_post] at [usegs] (the 1.3.1 name kept for its readers);
    - [ireset2_spec31]: the walk, from inflateReset2's entry with windowBits 31 to inflateReset's return. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Mem Cells Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import GiKitMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require GiReset2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** The state's first 168 bytes after the reset are GzI/GiReset2's (image-free cells), so that GzI/GiEnd's
    [gi_stateG] / [gi_repG] (and GzI/IInstance's [zriG]) read them at [usegs] as they are. *)
Notation ireset_post31 := GiReset2.ireset_post31.
Notation gi_dt14 := GiReset2.gi_dt14.

(** The scalars at the inflateReset2 call: strm, mode HEAD, the rest 0 (inflateInit2_'s memset). *)
Definition ireset2_pre14U (S : Z) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)].

Lemma ireset2_pre14U_size : forall S, Z.of_nat (cells_size (ireset2_pre14U S)) = 168.
Proof. intros. reflexivity. Qed.

Definition ireset2_post31 (S As lo : Z) (ni ai no ao : Z) (p1 p2 jdt jrs : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' S (gi_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
                                                            CB 8 (gi_dt14 jdt); C8 (wz 0); CB 8 jrs])
    /\ rw_cells usegs m' As (ireset_post31 S As (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0))
    /\ rw_cells usegs m' (As + 7160) [C8 (wz 18446744069414584321)].

Lemma ireset2_spec31 : forall (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt jad jrs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells usegs m S (gi_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 8 jdt; CB 8 jad; CB 8 jrs]) ->
  rw_cells usegs m As (ireset2_pre14U S) ->
  rw_cells usegs m (As + 7160) [C8 (wz 0)] ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < As -> As + 7176 <= lo -> (S + 112 <= As \/ As + 7176 <= S) ->
  S mod 8 = 0 -> As mod 8 = 0 ->
  mem_inv usegs m ->
  evt usegs (ireset2_post31 S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz 31) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_INFLATERESET2) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS GA GT SPS S63 LO63 As0 As1 SA S8 A8 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  unfold gi_pub in ZS. cbn [app] in ZS.
  apply (rw_cells_split_CB usegs m S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to);
                                      C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)]
           8 jdt [CB 8 jad; CB 8 jrs] [4; 4]%nat) in ZS; [|reflexivity]. cbn [app mk_CB_cells] in ZS.
  unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  unfold ireset2_pre14U in GA.
  unfold GI_INFLATERESET2. carve_frame 48%nat STK.
  (* inflateReset2: the frame; strm != NULL, aligned; zalloc, zfree, state != NULL, aligned, state->strm, mode *)
  do 7 zs. br_false. do 2 zs. br_false.
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false.
  do 6 zs. br_false.
  (* windowBits 31: wrap 6, windowBits 15, in range; the window NULL *)
  zs. br_false. do 3 zs. br_false. do 3 zs. do 3 zs. br_false.
  do 2 zs. br_true.
  (* wrap / reqwrap 6, reqbits / wbits 15; the frame popped; the tail call *)
  do 4 zs. do 6 zs.
  release_frame FR STK (bv_unsigned sp).
  zs.
  (* inflateReset (GzI/GiReset2.ireset14_spec's walk, plus UBSan's alignment checks) *)
  carve_frame 32%nat STK.
  do 8 zs. br_false. do 2 zs. br_false.
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
  do 6 zs. br_false.
  (* wbits = reqbits: no window free *)
  do 3 zs. br_true.
  do 6 zs. br_false.
  (* inflateResetKeep: inflateStateCheck again *)
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 4 zs. br_false.
  do 10 zs. br_false.
  do 2 zs.
  do 12 zs.
  apply (rw_cells_merge usegs _ As [C8 (wz S)] [C4 (wz 16180); C4 (wz 0)]) in GA. cbn [cells_size csize cells_bytes cbytes app Nat.add] in GA.
  do 6 zs.
  do 5 zs.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. unfold ireset2_post31. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [| split; [exact GA| exact GT]].
  unfold gi_pub, Z_ZCALLOC, Z_ZCFREE, GiReset2.gi_dt14; cbn [app].
  eapply gi_cells_recast; [exact ZS| |].
  - pose proof ZS as Z'. destruct Z' as [[W _] _]. cbn [cells_wf cell_wf] in W |- *.
    repeat match type of W with _ /\ _ => let A := fresh "Wa" in destruct W as [A W] end.
    repeat split; try exact I; try assumption.
    rewrite length_app, length_le4. lia.
  - cbn [cells_bytes cbytes]. rewrite <- !app_assoc. reflexivity.
Qed.
