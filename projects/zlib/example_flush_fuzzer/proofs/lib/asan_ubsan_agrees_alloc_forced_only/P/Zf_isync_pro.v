(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zlib_iface Zh_kit Z_ikit Zf_isync_defs Zf_iresetG.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface InflateState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [cut B: the frame holds the seven saves; s1 = the state, a0 = the stream, a2 = the mode, a5 = avail_in] *)
Definition isy_at_B (L : ilay) (s : inflate_state) (lo ain : Z) (strm : list cell)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a3 a4 a6 a7 t3 t4 t5 t6 j0 jb m',
    ms' = MS (mkR ra (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 (wz (il_As L)) (wz (il_S L)) a1 (wz (is_mode s)) a3 a4 (wz ain) a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz ZF_ISY_B) fc None m' (seg_rom psegs)
    /\ rw_cells psegs m' (bv_unsigned sp + -64) (isy_frame j0 jb s5 s4 s3 s2 s1 s0 ra)
    /\ stk psegs m' lo (bv_unsigned sp + -64)
    /\ rw_cells psegs m' (il_S L) strm
    /\ isA m' L s
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma isy_pro : forall (L : ilay) (s : inflate_state) (lo : Z) (ni ain ti no ao to : Z) (p1 p2 : list byte)
    (wmsg wopq wdt : word) (p3 : list byte) (wad wrs : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> 0x5c000 <= lo ->
  rw_cells psegs m (il_S L) (irg_strm (il_As L) ni ain ti no ao to p1 p2 wmsg wopq wdt p3 wad wrs) ->
  isA m L s ->
  HEAD <= is_mode s <= SYNC -> 0 <= is_bits s < 64 -> 0 <= ain < 2^31 ->
  bv_unsigned sp <= il_S L -> il_S L + 112 < 2^63 -> 0 < il_As L -> il_As L + 7176 <= lo ->
  mem_inv psegs m ->
  evt psegs (fun ms' =>
      (ain = 0 /\ is_bits s < 8
       /\ isy_ret (-5) [(lo, bv_unsigned sp)] lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m ms')
      \/ (~ (ain = 0 /\ is_bits s < 8)
          /\ isy_at_B L s lo ain (irg_strm (il_As L) ni ain ti no ao to p1 p2 wmsg wopq wdt p3 wad wrs)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m ms'))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (il_S L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZF_ISY_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS GA RM RB RA SPS S63 As0 As1 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold irg_strm, zs_pub in ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  open_isA GA. unfold HEAD, SYNC in RM.
  unfold ZF_ISY_ENTRY, ZF_ISY_B. carve_frame 64%nat STK.
  apply (rw_cells_split_CB psegs _ _ [] 64%nat junk [] [4; 4; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [|reflexivity].
  cbn [mk_CB_cells app] in FR.
  (* 0x1eefc: a1 = -2; strm, zalloc, zfree *)
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false.
  (* 0x1ef14: the frame and the seven saves *)
  do 8 zs.
  (* 0x1ef34: state, state->strm, the mode range *)
  do 2 zs. br_false. do 2 zs. br_false.
  do 6 zs. rewrite ?(swrap32_sub _ 16180) by (try reflexivity; lia). br_false.
  (* 0x1ef5c: avail_in, bits *)
  do 2 zs. br_cases KA.
  - apply evt_done. right. split; [intros [E1 E2]; lia|]. unfold isy_at_B. do 15 eexists. split; [reflexivity|].
    split; [unfold isy_frame; exact FR|]. split; [exact STK|].
    split; [unfold irg_strm, zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|].
    split; [unfold isA, isA_cells; exact GA|]. split; [exact MU|]. split; [exact WM| eassumption].
  - do 3 zs. br_cases KB.
    + apply evt_done. right. split; [intros [E1 E2]; lia|]. unfold isy_at_B. do 15 eexists. split; [reflexivity|].
      split; [unfold isy_frame; exact FR|]. split; [exact STK|].
      split; [unfold irg_strm, zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|].
      split; [unfold isA, isA_cells; exact GA|]. split; [exact MU|]. split; [exact WM| eassumption].
    + (* 0x1ef70: a1 = -5; the epilogue *)
      do 2 zs. do 8 zs. release_frame FR STK (bv_unsigned sp). do 2 zs.
      apply evt_done. left. split; [lia|]. split; [lia|]. unfold isy_ret, isy_retm. do 16 eexists. split; [reflexivity|].
      split; [apply bv_eq; vm_compute; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.
