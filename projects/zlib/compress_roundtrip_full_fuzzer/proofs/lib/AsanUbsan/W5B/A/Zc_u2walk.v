(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (B = ASan+UBSan 1.4, a re-walk on        's table): W5B/A/Zc_u2walk at zlib 1.4,
   from my ASan 1.4 text (          ,         ) at the B image's pcs (                                    
   l.108627-      ;                        every block but those below has the ASan shape). B against ASan:
     - uncompress2_z checks PS and PL for 8-alignment (`and a1,sN,7; bnez` to the trap        ) before their shadow
       reads (PS8 / PL8, as the ASan text already assumed);
     - B keeps PL in s3 and left in s5 (ASan: left in s3, PL in the slot spa+16), and shad PS in the slot spa+16
       (ASan: in s5); so the slots spa+8 / +16 / +24 hold shad PL / shad PS / dest, and U2ST has no s5v: its s3v
       (left) is B's s5;
     - the code after U2_END goes to s6 (ASan: s5), over U2_MAX;
     - the wrapper traps on a NULL or unaligned destLen / sourceLen (       ), before their shadow reads.
   The ASan header follows.
   (ASan:) W5A/A/Zc_u2walk at zlib 1.4.
   At 1.4, uncompress2 is a WRAPPER (       , frame 64: it copies *destLen / *sourceLen into its own stack cells
   at sp+16 / sp+8, calls uncompress2_z, then copies them back) over uncompress2_z (       , frame 160 + a class-2
   fake frame). Against 1.3.1's uncompress2 (                     223 of 405 lines equal) uncompress2_z
     - has no 1-byte buf: the fake frame's shadow is f1 x4, 00 x14, f3 x6 (u2_sh0);
     - checks sourceLen, destLen, ( *sourceLen && !source) and (!dest && *destLen) for NULL (-2), before any write;
     - keeps shad PL / PL / dest in the slots spa+8 / +16 / +24 and Fr at spa+48;
     - writes *sourceLen -= len + avail_in and *destLen -= left + avail_out (the wrapper's copies) at the end;
     - maps Z_BUF_ERROR to Z_DATA_ERROR iff len + avail_in = 0 (u2rcw; Spec/ZHarnessC.u2_rc's 1.4 rule).
   The walk keeps 1.3.1's units (A0 / A16 entry, B to memset, C to inflateInit_, D to the loop head, HA / HB the two
   loop heads, R1 / R2 after inflate, X to inflateEnd, E0 the code, E1a / E1b / E2 the exit), re-walked at 1.4's
   pcs and registers: s3 = left, s11 = len, s6 = U2_MAX, s4 = PS, s5 = shad PS (err after U2_END), s2 = s9 = Fr.
   Then the wrapper's two units (W0 entry to the call, W1 the return). The PS / PL cells are the wrapper's
   (PL = its sp + 16, PS = its sp + 8), so 1.3.1's K-site variant (Zc_u2walkP.u2_wBp, PS in a frame slot) has no
   1.4 counterpart; u2_wX names both written values (Zc_u2walkP.u2_wXp's job). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC
  ubsan_halts.Spec.ZInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.B.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtSymsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Local Notation bsegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Import ListNotations.
Open Scope Z_scope.

Ltac sb_fix := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store
  end.
Ltac ls := lstep; try sb_fix.

Local Notation wz := (Z_to_bv 64).

Definition u2_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma sx32_wz : forall v, - 2^31 <= v < 2^31 -> sx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold sx32. apply bv_eq. rewrite !Z_to_bv_unsigned. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in Hv. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Lemma zx32_wz : forall v, 0 <= v < 2^32 -> zx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold zx32. f_equal. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  change (2 ^ 32) with 4294967296 in *. rewrite (Z.mod_small v) by lia. apply Z.mod_small. lia.
Qed.
Lemma zx32_mod : forall v, zx32 (wz v) = wz (v mod 4294967296).
Proof.
  intros v. unfold zx32. f_equal. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616.
  symmetry. apply Znumtheory.Zmod_div_mod; [lia| lia| exists 4294967296; reflexivity].
Qed.
Lemma wint_unsigned : forall rc, - 2^63 <= rc < 2^63 -> bv_unsigned (wint rc) = rc mod 2^64.
Proof. intros rc H. unfold wint. apply unsigned_lit. pose proof (Z.mod_pos_bound rc (2^64) ltac:(lia)). lia. Qed.
Lemma wint_nz : forall rc, - 2^63 <= rc < 2^63 -> rc <> 0 -> rc mod 2^64 <> 0.
Proof. intros rc H H0 E. apply H0. change (2^63) with 9223372036854775808 in H. change (2^64) with 18446744073709551616 in E. Z.div_mod_to_equations. lia. Qed.
Lemma wint_0 : wint 0 = wz 0.
Proof. reflexivity. Qed.

(** B 1.4 pcs (                                     l.108627-      ) *)
Definition U2_Z : Z := 0x9f7a8.        (* uncompress2_z *)
Definition U2_RA_SM : Z := 0x9f824.    (* after __asan_stack_malloc_2 *)
Definition U2_RA_MS : Z := 0x9f978.    (* after memset (zalloc / zfree / opaque) *)
Definition U2_RA_II : Z := 0x9f98c.    (* after inflateInit_ *)
Definition U2_RA_I1 : Z := 0x9fb60.    (* after inflate, call 1 (avail_in kept) *)
Definition U2_RA_I2 : Z := 0x9fba4.    (* after inflate, call 2 (avail_in refilled) *)
Definition U2_RA_IE : Z := 0x9fc00.    (* after inflateEnd *)

Definition U2_HA : Z := 0x9fb68.       (* loop head, avail_out = 0: refill out *)
Definition U2_HB : Z := 0x9fb4c.       (* loop head, avail_out <> 0 *)
Definition U2_END : Z := 0x9fbb4.      (* the loop's exit (inflate's code <> Z_OK) *)
Definition U2_EXIT : Z := 0x9f990.     (* the common exit (a0 = the code) *)
Definition U2_FAKE : Z := 0x9fa60.     (* the exit's fake-frame release *)
Definition U2_EPI : Z := 0x9facc.      (* the epilogue *)
Definition U2_MAX : Z := 4294967295.
Definition U2_DESCR : Z := (symaddr (RtSymsB.sec_rodata + 0xbe3e)).

(** inflateInit_ at 1.4 (= the B Zlib_iface's e_inflateInit_) *)
Definition U2_E_IINIT : Z := 0xa0a4c.

(** the wrapper *)
Definition U2W : Z := 0x9fc58.         (* uncompress2 *)
Definition U2W_RA : Z := 0x9fcd8.      (* after uncompress2_z *)

(** uncompress2_z's entry, __asan_option_detect_stack_use_after_return = 1 (client_consts): to the class-2 stack
    malloc. usp mod 32 = 0: the aligned sp is usp - 160 *)
Lemma u2_wA0 : forall (usp lo U PL C PS : Z) (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 160 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' : word) (j1 j2 j3 j4 j5 : list byte),
      ms = entry_st (wz U2_RA_SM) (wz (usp + -160)) gp tp t0 t1 t2 (wz usp) (wz (usp + -160))
             (wz 192) a1' (wz 1) (wz PS) a4 a5 a6 a7 s2 (wz PL) (wz PS) s5 (wz C) (wz U) s8 s9 (wz SHB) s11 t3 t4 t5 t6
             F fc (e_stack_malloc 2) m1
      /\ munch [(usp - 160, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -160)
      /\ rw_cells bsegs m1 (usp + -160) ([C8 (wz 0); CB 8 j1; CB 8 j2; CB 8 j3; CB 16 j4; CB 8 j5] ++ u2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz U) (wz PL) (wz C) (wz PS) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc U2_Z m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, U2_Z, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, u2_saved, U2_RA_SM in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 160, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 160%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 160 _ [] [8; 8; 8; 8; 16; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep.
  lstep. rewrite (land_m32 (usp + -160)) by lia. replace (32 * ((usp + -160) / 32)) with (usp + -160) by (Z.div_mod_to_equations; lia).
  do 9 xstep.
  clear G1 G3 G4.
  xsteps_to 0x4175c%Z.
  apply evt_done. do 7 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** usp mod 32 = 16: the aligned sp is usp - 176 *)
Lemma u2_wA16 : forall (usp lo U PL C PS : Z) (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 176 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' : word) (j0 j1 j3 j4 j5 j6 : list byte),
      ms = entry_st (wz U2_RA_SM) (wz (usp + -176)) gp tp t0 t1 t2 (wz usp) (wz (usp + -176))
             (wz 192) a1' (wz 1) (wz PS) a4 a5 a6 a7 s2 (wz PL) (wz PS) s5 (wz C) (wz U) s8 s9 (wz SHB) s11 t3 t4 t5 t6
             F fc (e_stack_malloc 2) m1
      /\ munch [(usp - 176, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -176)
      /\ rw_cells bsegs m1 (usp + -176) ([CB 8 j0; CB 8 j1; C8 (wz 0); CB 8 j3; CB 16 j4; CB 8 j5; CB 16 j6] ++ u2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz U) (wz PL) (wz C) (wz PS) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc U2_Z m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, U2_Z, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, u2_saved, U2_RA_SM in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 176, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 176%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 176 _ [] [8; 8; 8; 8; 16; 8; 16; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep.
  lstep. rewrite (land_m32 (usp + -160)) by lia. replace (32 * ((usp + -160) / 32)) with (usp + -176) by (Z.div_mod_to_equations; lia).
  do 9 xstep.
  clear G1 G3 G4.
  xsteps_to 0x4175c%Z.
  apply evt_done. do 8 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** the fake frame's shadow after the frame setup: left redzone f1 x4, the z_stream (112 bytes) 00 x14, right
    redzone f3 x6 *)
Definition u2_sh0 : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

(** from the stack malloc's return to memset(&stream.zalloc, 0, 24): the frame header, the shadow, the NULL checks
    (all pass: PS, PL, U, C nonzero), B's alignment checks of PS and PL (both pass), the slots, next_in / avail_in *)
Lemma u2_wB : forall (usp spa Fr U PL C PS dlen slen : Z) (jh j8 j4 js ja jb jc jsl : list byte)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s8 s9 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0x5ff000 <= Fr ->Fr mod 64 = 0 -> (Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 256 < 2^47 -> 0x7fff7f800000 <= spa < 2^63 ->
  0 <= usp < 2^63 -> Fr + 256 <= spa -> 0 < C < 2^64 -> 0 < U < 2^64 ->
  0 < PL -> PL + 8 < 2^47 -> PL mod 8 = 0 -> 0 <= dlen < 2^64 ->
  0 < PS -> PS + 8 < 2^47 -> PS mod 8 = 0 -> 0 <= slen < 2^64 ->
  (* 1.4's geometry: PS and PL are the wrapper's cells, above this frame's locals (PS = usp + 8, PL = usp + 16), and
     their shadow bytes lie below the stack; only their places against the fake frame are cases *)
  spa + 56 <= PS -> PS + 8 <= PL -> shad PL + 1 <= spa -> shad PS + 1 <= shad PL ->
  (shad PS + 1 <= Fr \/ Fr + 256 <= shad PS) -> (shad PL + 1 <= Fr \/ Fr + 256 <= shad PL) ->
  (shad PS + 1 <= shad Fr \/ shad Fr + 32 <= shad PS) -> (shad PL + 1 <= shad Fr \/ shad Fr + 32 <= shad PL) ->
  rw_cells bsegs m Fr [CB 24 jh] -> rw_cells bsegs m (Fr + 32) [CB 8 j8; CB 4 j4] -> rw_cells bsegs m (shad Fr) [CB 24 js] ->
  rw_cells bsegs m (spa + 8) [CB 8 ja; CB 8 jb; CB 8 jc] -> rw_cells bsegs m (spa + 48) [CB 8 jsl] ->
  rw_cells bsegs m PL [C8 (wz dlen)] -> ro_cells bsegs m (shad PL) [C1 (Z_to_bv 8 0)] ->
  rw_cells bsegs m PS [C8 (wz slen)] -> ro_cells bsegs m (shad PS) [C1 (Z_to_bv 8 0)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (h0 h1 h2 : word),
      ms = entry_st (wz U2_RA_MS) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz (Fr + 96)) (wz 0) (wz 24) (wz (shad PS)) a4 a5 a6 a7
             (wz Fr) (wz PL) (wz PS) (wz dlen) (wz C) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) (wz slen) t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(Fr, Fr + 24); (Fr + 32, Fr + 44); (shad Fr, shad Fr + 24); (spa + 8, spa + 32); (spa + 48, spa + 56)] m m'
      /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' Fr [C8 h0; C8 h1; C8 h2] /\ rw_cells bsegs m' (Fr + 32) [C8 (wz C); C4 (wz 0)] /\ rw_cells bsegs m' (shad Fr) u2_sh0
      /\ rw_cells bsegs m' (spa + 8) [C8 (wz (shad PL)); C8 (wz (shad PS)); C8 (wz U)] /\ rw_cells bsegs m' (spa + 48) [C8 (wz Fr)]
      /\ rw_cells bsegs m' PL [C8 (wz dlen)] /\ rw_cells bsegs m' PS [C8 (wz slen)])
    (MS (mkR (wz U2_RA_SM) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz Fr) a1 a2 a3 a4 a5 a6 a7
             s2 (wz PL) (wz PS) s5 (wz C) (wz U) s8 s9 (wz SHB) s11 t3 t4 t5 t6) F (ret_pc (wz U2_RA_SM)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros F0 F64 FSEG FH SPA USP SEPS C0 U0 PL0 PLH PL8 DL PS0 PSH PS8 SL APS2 ASL AQL AQQ AQSF AQLF AQSS AQLS
    HDR SS12 SHF SLOTS SLOT PLC PLS PSC PSS MI.
  unfold e_asan_memset, u2_sh0, U2_RA_SM, U2_RA_MS in *.
  unfold shad, SHB in *.
  pose proof (munch_refl [(Fr, Fr + 24); (Fr + 32, Fr + 44); (Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 24); (spa + 8, spa + 32); (spa + 48, spa + 56)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x9f824)) with (wz 0x9f824) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz PL) = PL) by (apply unsigned_lit; lia).
  assert (EUQ : bv_unsigned (wz PS) = PS) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz U) = U) by (apply unsigned_lit; lia).
  assert (E3 : Fr ≫ 3 = Fr / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E3P : PL ≫ 3 = PL / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E3S : PS ≫ 3 = PS / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (clear - F0 FSEG; Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 32 <= spa) by (clear - F0 FH SPA; Z.div_mod_to_equations; lia).
  assert (SEPD : 6261448 <= Fr / 8 + 2147450880) by (clear - F0; Z.div_mod_to_equations; lia).
  pose proof (land7_mod8 PS PS8) as L7S. pose proof (land7_mod8 PL PL8) as L7P.
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HDR; [| reflexivity]. cbn [mk_CB_cells app] in HDR.
  zhide.
  (* mv s2,a0; mv s9,a0; bnez a0 *)
  lstep. lstep. lstep. if_true.
  (* sd s9,48(s1); lui; auipc; auipc; srl s8,s9,3 *)
  lstep.
  lstep. lstep. lstep. lstep. rewrite E3.
  (* addw; add; add; sd x3 (the header); li a0,-15; add s8,s8,s10 *)
  lstep. lstep. lstep.
  lstep. lstep. lstep.
  lstep. lstep.
  (* sb f1 x4; li a0,-13; sb f3 20..23; sb 0 16,17; sb f3 18,19; sb 0 4..15 *)
  ls. ls. ls. ls.
  lstep.
  ls. ls. ls. ls. ls. ls. ls. ls.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  (* li a0,-2; beqz s4 *)
  lstep. lstep. if_false.
  (* B: and a1,s4,7; bnez a1 (the alignment trap) *)
  lstep. rewrite L7S. lstep. if_false.
  (* srl a1,s4,3; add a3,a1,s10; lbu a1,0(a3); bnez a1 *)
  lstep. rewrite E3S. lstep. lstep. lstep. if_false.
  (* beqz s3 *)
  lstep. if_false.
  (* ld s11,0(s4); snez; seqz; and; bnez a1 *)
  lstep. lstep. lstep. lstep. lstep.
  (* the branch reads wz (Z.land (Z.b2z (C <? 1)) (Z.b2z (0 <? slen))): source <> 0, so the left factor is 0 *)
  replace (C <? 1) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.b2z false) with 0. rewrite Z.land_0_l.
  if_false.
  (* B: and a1,s3,7; bnez a1 (the alignment trap); sd a3,16(s1) *)
  lstep. rewrite L7P. lstep. if_false. lstep.
  (* srl a1,s3,3; add a1,a1,s10; sd a1,8(s1); lbu a1,0(a1); bnez a1 *)
  lstep. rewrite E3P. lstep. lstep. lstep. lstep. if_false.
  (* B: ld s5,0(s3); sd s7,24(s1); bnez s7 *)
  lstep. lstep. lstep. if_true.
  (* add s7,s9,32; sd s6,0(s7); sw zero,8(s7); then add a0; li a2; li a1; jal memset *)
  lstep. lstep. lstep.
  xsteps_to 0x56a3c%Z.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450904) with (Fr / 8 + 2147450880 + 24) by lia; exact MU|].
  split; [exact WM|]. split; [assumption|]. split; [eassumption|]. split; [assumption|]. split; [assumption|].
  split; [assumption|]. split; [assumption|]. split; assumption.
Qed.

Section Mid.
Variables (usp spa Fr PL PS U : Z) (gp tp : word).
Hypothesis F0 : 0x5ff000 <= Fr.
Hypothesis F64 : Fr mod 64 = 0.
Hypothesis FSEG : Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr.
Hypothesis FH : Fr + 256 < 2^47.
Hypothesis SPA : 0x7fff7f800000 <= spa < 2^63.
Hypothesis USP : 0 <= usp < 2^63.
Hypothesis SEPS : Fr + 256 <= spa.
Hypothesis PL0 : 0 < PL.
Hypothesis PLH : PL + 8 < 2^47.
Hypothesis PS0 : 0 < PS.
Hypothesis PSH : PS + 8 < 2^47.
Hypothesis UR : 0 < U < 2^64.

(** uncompress2_z's state from memset's return on (B): s0 = usp, s1 = spa, s2 = s9 = Fr, s3 = PL, s4 = PS, s5 =
    left (s3v, the ASan name kept; *destLen until the slot stores), s6 = source, then U2_MAX, then the code after
    U2_END (s6v), s7 = &stream = Fr + 32, s8 = shad Fr, s10 = SHB, s11 = len (s11v) *)
Notation U2ST pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s6v s11v t3 t4 t5 t6 F fc m :=
  (MS (mkR x1 (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) a0 a1 a2 a3 a4 a5 a6 a7
           (wz Fr) (wz PL) (wz PS) s3v s6v (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) s11v t3 t4 t5 t6) F pc fc None m (seg_rom bsegs)).

Lemma u2_wC : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s6v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = U2ST (wz U2_E_IINIT) (wz U2_RA_II) t0 t1 t2 (wz (Fr + 32)) (wz A_ZVERSION) (wz ZS_SIZEOF) a3 a4 a5 a6 a7
                               s3v s6v s11v t3 t4 t5 t6 F fc m)
    (U2ST (ret_pc (wz U2_RA_MS)) (wz U2_RA_MS) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s6v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH PS0 PSH UR.
  intros. unfold U2_E_IINIT, A_ZVERSION, ZS_SIZEOF, U2_RA_MS, U2_RA_II.
  replace (ret_pc (wz 0x9f978)) with (wz 0x9f978) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  xsteps_to 0xa0a4c%Z. apply evt_done. reflexivity.
Qed.

(** dest | left <> 0 since dest <> 0 (the branch reads wz (Z.lor U (bv_unsigned s3))) *)
Lemma u2_lor_nz : forall (x : Z), 0 < U < 2^64 -> bv_eqb (wz (Z.lor U x)) (wz 0) = false.
Proof.
  intros x HU. unfold bv_eqb. apply Z.eqb_neq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite <- !Z.land_ones by lia. rewrite Z.land_0_l. rewrite Z.land_lor_distr_l.
  rewrite (Z.land_ones U 64) by lia. rewrite (Z.mod_small U) by lia.
  intros E. apply Z.lor_eq_0_iff in E. lia.
Qed.

(** from inflateInit_'s return (Z_OK) to the loop head U2_HA: next_out = dest, avail_out = 0, s6 = U2_MAX *)
Lemma u2_wD : forall (ni ai ti no ao to : Z) (p1 p2 : list byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3v s6v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (Fr + 32) (zs_pub ni ai ti no ao to p1 p2) -> rw_cells bsegs m (shad Fr) u2_sh0 ->
  rw_cells bsegs m (spa + 8) [C8 (wz (shad PL)); C8 (wz (shad PS)); C8 (wz U)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (a0' a1' : word),
      ms = U2ST (wz U2_HA) (wz U2_RA_II) t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7 s3v (wz U2_MAX) s11v t3 t4 t5 t6 F fc m'
      /\ munch [(Fr + 56, Fr + 68)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (Fr + 32) (zs_pub ni ai ti U 0 to p1 p2) /\ rw_cells bsegs m' (shad Fr) u2_sh0)
    (U2ST (ret_pc (wz U2_RA_II)) (wz U2_RA_II) t0 t1 t2 (wint Z_OK) a1 a2 a3 a4 a5 a6 a7 s3v s6v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH PS0 PSH UR.
  intros until m. intros PUB SHF SLOTS MI. unfold zs_pub, u2_sh0, U2_RA_II, U2_HA, U2_MAX in *. unfold shad, SHB in *.
  pose proof (munch_refl [(Fr + 56, Fr + 68)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x9f98c)) with (wz 0x9f98c) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  change (wint Z_OK) with (wz 0).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  assert (E3 : (Fr + 56) ≫ 3 = Fr / 8 + 7) by (rewrite Z.shiftr_div_pow2 by lia; clear - F64 F0; Z.div_mod_to_equations; lia).
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (clear - F0 FSEG; Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 32 <= spa) by (clear - F0 FH SPA; Z.div_mod_to_equations; lia).
  pose proof (u2_lor_nz (bv_unsigned s3v) UR) as ORN.
  zhide.
  (* beqz a0 *)
  lstep. if_true.
  (* ld a0,24(s1); or a0,a0,s5 (B: left in s5); bnez a0 *)
  lstep. lstep. lstep. rewrite ORN. if_true.
  (* add a0,s7,24; srl a1,a0,3; add a1,a1,s10; lbu a1,0(a1); bnez a1 *)
  lstep. lstep. rewrite E3. lstep. lstep. lstep. if_false.
  (* ld a1,24(s1); sd a1,24(s7); sw zero,32(s7); li a1,-1; srl s6,a1,32; beqz zero *)
  lstep. lstep. lstep. lstep. lstep. lstep. if_true.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; assumption.
Qed.

(** loop head A (avail_out = 0): avail_out := left (< U2_MAX), left := 0; then call 1 (avail_in <> 0, so len = 0)
    or refill avail_in := len, len := 0 and call 2 *)
Lemma u2_wHA : forall (len left : Z) (ni ain ti no to : Z) (p1 p2 : list byte) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= len < U2_MAX -> 0 <= left < U2_MAX -> 0 <= ain < 2^31 -> (ain <> 0 -> len = 0) ->
  rw_cells bsegs m (Fr + 32) (zs_pub ni ain ti no 0 to p1 p2) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      munch [(Fr + 32, Fr + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ ((ain <> 0 /\ ms = U2ST (wz e_inflate) (wz U2_RA_I1) t0 t1 t2 (wz (Fr + 32)) (wz Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 (wz 0) (wz U2_MAX) (wz 0) t3 t4 t5 t6 F fc m'
             /\ rw_cells bsegs m' (Fr + 32) (zs_pub ni ain ti no left to p1 p2))
          \/ (ain = 0 /\ ms = U2ST (wz e_inflate) (wz U2_RA_I2) t0 t1 t2 (wz (Fr + 32)) (wz Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 (wz 0) (wz U2_MAX) (wz 0) t3 t4 t5 t6 F fc m'
             /\ rw_cells bsegs m' (Fr + 32) (zs_pub ni len ti no left to p1 p2))))
    (U2ST (wz U2_HA) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz left) (wz U2_MAX) (wz len) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH PS0 PSH UR.
  intros until m. intros LN LF AI CT PUB MI. unfold zs_pub, U2_HA, U2_MAX, U2_RA_I1, U2_RA_I2, e_inflate, Z_NO_FLUSH in *.
  pose proof (munch_refl [(Fr + 32, Fr + 80)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  zhide.
  (* mv a0,s3; bltu s3,s6 *)
  lstep. lstep. if_cases KL; zify_cond KL; try rewrite !unsigned_lit in KL by lia; [| exfalso; clear - KL LF; lia].
  (* sw a0,32(s7); sub s3,s3,a0 *)
  lstep. lstep. try replace (left + - left) with 0 by lia. try replace (left - left) with 0 by lia.
  (* lw a0,8(s7); bnez a0 *)
  lstep. rewrite (sx32_wz ain) by lia.
  destruct (Z.eq_dec ain 0) as [A0|A0].
  - subst ain. lstep. if_false.
    (* mv a0,s11; bltu s11,s6; sw a0,8(s7); sub s11,s11,a0 *)
    lstep. lstep. if_cases KS; zify_cond KS; try rewrite !unsigned_lit in KS by lia; [| exfalso; clear - KS LN; lia]. lstep. lstep.
    try replace (len + - len) with 0 by lia. try replace (len - len) with 0 by lia.
    xsteps_to 0xa0d08%Z.
    apply evt_done. eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    right. split; [reflexivity|]. split; [reflexivity| assumption].
  - pose proof (CT A0) as ->. lstep. if_cases KA; zify_cond KA; [| exfalso; clear - KA A0 AI; try rewrite unsigned_lit in KA by lia; lia].
    xsteps_to 0xa0d08%Z.
    apply evt_done. eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    left. split; [exact A0|]. split; [reflexivity| assumption].
Qed.

(** loop head B (avail_out <> 0): call 1, or refill avail_in := len and call 2 *)
Lemma u2_wHB : forall (len left : Z) (ni ain ti no ao to : Z) (p1 p2 : list byte) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= len < U2_MAX -> 0 <= left < 2^64 -> 0 <= ain < 2^31 -> (ain <> 0 -> len = 0) -> 0 <= ao < 2^32 ->
  rw_cells bsegs m (Fr + 32) (zs_pub ni ain ti no ao to p1 p2) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      munch [(Fr + 32, Fr + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ ((ain <> 0 /\ ms = U2ST (wz e_inflate) (wz U2_RA_I1) t0 t1 t2 (wz (Fr + 32)) (wz Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 (wz left) (wz U2_MAX) (wz 0) t3 t4 t5 t6 F fc m'
             /\ rw_cells bsegs m' (Fr + 32) (zs_pub ni ain ti no ao to p1 p2))
          \/ (ain = 0 /\ ms = U2ST (wz e_inflate) (wz U2_RA_I2) t0 t1 t2 (wz (Fr + 32)) (wz Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 (wz left) (wz U2_MAX) (wz 0) t3 t4 t5 t6 F fc m'
             /\ rw_cells bsegs m' (Fr + 32) (zs_pub ni len ti no ao to p1 p2))))
    (U2ST (wz U2_HB) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz left) (wz U2_MAX) (wz len) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH PS0 PSH UR.
  intros until m. intros LN LF AI CT AO PUB MI. unfold zs_pub, U2_HB, U2_MAX, U2_RA_I1, U2_RA_I2, e_inflate, Z_NO_FLUSH in *.
  pose proof (munch_refl [(Fr + 32, Fr + 80)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  zhide.
  (* lw a0,8(s7); beqz a0 *)
  lstep. rewrite (sx32_wz ain) by lia.
  destruct (Z.eq_dec ain 0) as [A0|A0].
  - subst ain. lstep. if_true.
    lstep. lstep. if_cases KS; zify_cond KS; try rewrite !unsigned_lit in KS by lia; [| exfalso; clear - KS LN; lia]. lstep. lstep.
    try replace (len + - len) with 0 by lia. try replace (len - len) with 0 by lia.
    xsteps_to 0xa0d08%Z.
    apply evt_done. eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    right. split; [reflexivity|]. split; [reflexivity| assumption].
  - pose proof (CT A0) as ->. lstep. if_cases KA; zify_cond KA; [exfalso; clear - KA A0 AI; try rewrite unsigned_lit in KA by lia; lia |].
    xsteps_to 0xa0d08%Z.
    apply evt_done. eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    left. split; [exact A0|]. split; [reflexivity| assumption].
Qed.

(** after call 1: code <> Z_OK -> U2_END; Z_OK -> the loop head by avail_out *)
Lemma u2_wR1 : forall (rc : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (s3v s11v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> 0 <= ao < 2^31 ->
  rw_cells bsegs m (Fr + 32) (zs_pub ni ai ti no ao to p1 p2) -> mem_inv bsegs m ->
  evt bsegs (fun ms =>
      (rc <> 0 /\ ms = U2ST (wz U2_END) (wz U2_RA_I1) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s3v (wz U2_MAX) s11v t3 t4 t5 t6 F fc m)
      \/ (rc = 0 /\ exists a0' : word, ms = U2ST (wz (if ao =? 0 then U2_HA else U2_HB)) (wz U2_RA_I1) t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7 s3v (wz U2_MAX) s11v t3 t4 t5 t6 F fc m))
    (U2ST (ret_pc (wz U2_RA_I1)) (wz U2_RA_I1) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s3v (wz U2_MAX) s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH PS0 PSH UR.
  intros until m. intros RC AO PUB MI. unfold zs_pub, U2_END, U2_HA, U2_HB, U2_MAX, U2_RA_I1 in *.
  replace (ret_pc (wz 0x9fb60)) with (wz 0x9fb60) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  pose proof (wint_unsigned rc ltac:(lia)) as WU.
  zhide.
  destruct (Z.eq_dec rc 0) as [R0|R0].
  - subst rc. rewrite wint_0 in *. lstep. if_true. lstep. rewrite (sx32_wz ao) by lia.
    destruct (Z.eq_dec ao 0) as [O0|O0].
    + subst ao. lstep. if_false. lstep. apply evt_done. right. split; [reflexivity|]. eexists. reflexivity.
    + lstep. if_cases KO; zify_cond KO; [| exfalso; clear - KO O0 AO; try rewrite unsigned_lit in KO by lia; lia].
      replace (ao =? 0) with false by (symmetry; apply Z.eqb_neq; exact O0).
      apply evt_done. right. split; [reflexivity|]. eexists. reflexivity.
  - pose proof (wint_nz rc ltac:(lia) R0) as NZ.
    lstep. if_cases KR; zify_cond KR; [exfalso; clear - KR NZ WU; try rewrite WU in KR; lia |].
    lstep. apply evt_done. left. split; [exact R0| reflexivity].
Qed.

(** after call 2: code <> Z_OK -> U2_END; Z_OK -> the loop head by avail_out *)
Lemma u2_wR2 : forall (rc : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (s3v s11v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> 0 <= ao < 2^31 ->
  rw_cells bsegs m (Fr + 32) (zs_pub ni ai ti no ao to p1 p2) -> mem_inv bsegs m ->
  evt bsegs (fun ms =>
      (rc <> 0 /\ ms = U2ST (wz U2_END) (wz U2_RA_I2) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s3v (wz U2_MAX) s11v t3 t4 t5 t6 F fc m)
      \/ (rc = 0 /\ exists a0' : word, ms = U2ST (wz (if ao =? 0 then U2_HA else U2_HB)) (wz U2_RA_I2) t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7 s3v (wz U2_MAX) s11v t3 t4 t5 t6 F fc m))
    (U2ST (ret_pc (wz U2_RA_I2)) (wz U2_RA_I2) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s3v (wz U2_MAX) s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH PS0 PSH UR.
  intros until m. intros RC AO PUB MI. unfold zs_pub, U2_END, U2_HA, U2_HB, U2_MAX, U2_RA_I2 in *.
  replace (ret_pc (wz 0x9fba4)) with (wz 0x9fba4) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  pose proof (wint_unsigned rc ltac:(lia)) as WU.
  zhide.
  destruct (Z.eq_dec rc 0) as [R0|R0].
  - subst rc. rewrite wint_0 in *. lstep. if_false. lstep. rewrite (sx32_wz ao) by lia.
    destruct (Z.eq_dec ao 0) as [O0|O0].
    + subst ao. lstep. if_false. lstep. apply evt_done. right. split; [reflexivity|]. eexists. reflexivity.
    + lstep. if_cases KO; zify_cond KO; [| exfalso; clear - KO O0 AO; try rewrite unsigned_lit in KO by lia; lia].
      replace (ao =? 0) with false by (symmetry; apply Z.eqb_neq; exact O0).
      apply evt_done. right. split; [reflexivity|]. eexists. reflexivity.
  - pose proof (wint_nz rc ltac:(lia) R0) as NZ.
    lstep. if_cases KR; zify_cond KR; [| exfalso; clear - KR NZ WU; try rewrite WU in KR; lia].
    apply evt_done. left. split; [exact R0| reflexivity].
Qed.

(** U2_END to inflateEnd: s6 := the code (B; ASan s5); *sourceLen := slen - (len + avail_in), *destLen := v - (left +
    avail_out) (both 32-bit fields read zero-extended); s11 := len + avail_in, the rc rule's operand. B reads shad PS
    from the slot spa+16 and PL from s3 *)
Lemma u2_wX : forall (rc v len left slen : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> 0 <= len < 2^32 -> 0 <= slen < 2^64 -> 0 <= left < 2^32 -> 0 <= v < 2^64 ->
  (* 1.4's geometry, as u2_wB's *)
  spa + 56 <= PS -> PS + 8 <= PL -> shad PL + 1 <= spa -> shad PS + 1 <= shad PL ->
  (shad PS + 1 <= Fr \/ Fr + 256 <= shad PS) -> (shad PL + 1 <= Fr \/ Fr + 256 <= shad PL) ->
  rw_cells bsegs m (Fr + 32) (zs_pub ni ai ti no ao to p1 p2) -> rw_cells bsegs m (spa + 8) [C8 (wz (shad PL)); C8 (wz (shad PS)); C8 (wz U)] ->
  rw_cells bsegs m PL [C8 (wz v)] -> ro_cells bsegs m (shad PL) [C1 (Z_to_bv 8 0)] ->
  rw_cells bsegs m PS [C8 (wz slen)] -> ro_cells bsegs m (shad PS) [C1 (Z_to_bv 8 0)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = U2ST (wz e_inflateEnd) (wz U2_RA_IE) t0 t1 t2 (wz (Fr + 32)) (wz (v + - (left + ao mod 4294967296))) (wz slen) a3 a4 a5 a6 a7
             (wz left) (wint rc) (wz (len + ai mod 4294967296)) t3 t4 t5 t6 F fc m'
      /\ munch [(PS, PS + 8); (PL, PL + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' PS [C8 (wz (slen + - (len + ai mod 4294967296)))]
      /\ rw_cells bsegs m' PL [C8 (wz (v + - (left + ao mod 4294967296)))]
      /\ rw_cells bsegs m' (Fr + 32) (zs_pub ni ai ti no ao to p1 p2) /\ rw_cells bsegs m' (spa + 8) [C8 (wz (shad PL)); C8 (wz (shad PS)); C8 (wz U)])
    (U2ST (wz U2_END) x1 t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 (wz left) (wz U2_MAX) (wz len) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH PS0 PSH UR.
  intros until m. intros RC LN SL LF VR APS2 ASL AQL AQQ AQSF AQLF PUB SLOTS PLC PLS PSC PSS MI.
  unfold zs_pub, U2_END, U2_MAX, U2_RA_IE, e_inflateEnd in *. unfold shad, SHB in *.
  pose proof (munch_refl [(PS, PS + 8); (PL, PL + 8)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz PL) = PL) by (apply unsigned_lit; lia).
  assert (EUQ : bv_unsigned (wz PS) = PS) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (clear - F0 FSEG; Z.div_mod_to_equations; lia).
  zhide.
  (* B: ld a1,16(s1); lbu a1,0(a1); bnez a1; mv s6,a0 *)
  lstep. lstep. lstep. if_false. lstep.
  (* lwu a1,8(s7); ld a2,0(s4); lwu a0,32(s7); add s11,s11,a1; sub a1,a2,s11; sd a1,0(s4) *)
  lstep. rewrite (zx32_mod ai). lstep. lstep. rewrite (zx32_mod ao). lstep. lstep. lstep.
  (* ld a1,8(s1); lbu a1,0(a1); bnez a1 *)
  lstep. lstep. lstep. if_false.
  (* B: ld a1,0(s3); add a0,s5,a0; sub a1,a1,a0; sd a1,0(s3); mv a0,s7; jal inflateEnd *)
  lstep. lstep. lstep. lstep.
  xsteps_to 0xa7a20%Z.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [eassumption|]. split; [eassumption|]. split; assumption.
Qed.

(** the return code at 1.4: Z_STREAM_END -> Z_OK, Z_NEED_DICT -> Z_DATA_ERROR, Z_BUF_ERROR with no input left
    (len + avail_in = 0) -> Z_DATA_ERROR, else the code (Spec/ZHarnessC.u2_rc) *)
Definition u2rcw (err rem : Z) : Z :=
  if err =? 1 then 0 else if err =? 2 then (-3) else if (err =? (-5)) && (rem =? 0) then (-3) else err.

Lemma wint_wz : forall z, wint z = wz z.
Proof.
  intros z. unfold wint. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z.mod_mod. lia.
Qed.

(** inflateEnd's return to U2_EXIT with a0 = the code *)
Lemma u2_wE0 : forall (err rem left : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= err < 2^31 -> 0 <= rem < 2^64 ->
  evt bsegs (fun ms => exists (a0' a1' : word),
      ms = U2ST (wz U2_EXIT) (wz U2_RA_IE) t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7 (wz left) (wint err) (wz rem) t3 t4 t5 t6 F fc m
      /\ a0' = wint (u2rcw err rem))
    (U2ST (ret_pc (wz U2_RA_IE)) (wz U2_RA_IE) t0 t1 t2 (wint Z_OK) a1 a2 a3 a4 a5 a6 a7 (wz left) (wint err) (wz rem) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH PS0 PSH UR.
  intros until m. intros RC RM. unfold U2_EXIT, U2_MAX, U2_RA_IE, u2rcw in *.
  replace (ret_pc (wz 0x9fc00)) with (wz 0x9fc00) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  change (wint Z_OK) with (wz 0).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  pose proof (wint_unsigned err ltac:(lia)) as WU.
  assert (WR : 0 <= err mod 2^64 < 2^64) by (apply Z.mod_pos_bound; lia).
  zhide.
  assert (M2 : err mod 18446744073709551616 = 2 <-> err = 2) by (clear - RC; split; intros H; [Z.div_mod_to_equations; nia| subst err; reflexivity]).
  assert (M1 : err mod 18446744073709551616 = 1 <-> err = 1) by (clear - RC; split; intros H; [Z.div_mod_to_equations; nia| subst err; reflexivity]).
  assert (M5 : err mod 18446744073709551616 = 18446744073709551611 <-> err = -5) by (clear - RC; split; intros H; [Z.div_mod_to_equations; nia| subst err; reflexivity]).
  (* li a1,2; beq s6,a1 (B) *)
  lstep. lstep. if_cases K2; zify_cond K2; try rewrite WU in K2; try rewrite !unsigned_lit in K2 by lia.
  - assert (E2 : err = 2) by (apply M2; lia). rewrite E2. cbn [Z.eqb Pos.eqb].
    (* li a0,-3; j exit *)
    lstep. lstep.
    apply evt_done. do 2 eexists. split; [reflexivity|]. rewrite wint_wz. reflexivity.
  - assert (N2 : err <> 2) by (intros E; apply K2; apply M2; exact E).
    replace (err =? 2) with false by (symmetry; apply Z.eqb_neq; exact N2).
    (* mv a0,s6; li a1,1; beq s6,a1 (B) *)
    lstep. lstep. lstep. if_cases K1; zify_cond K1; try rewrite WU in K1; try rewrite !unsigned_lit in K1 by lia.
    + assert (E1 : err = 1) by (apply M1; lia). rewrite E1. cbn [Z.eqb Pos.eqb].
      (* li a0,0; j exit *)
      lstep. lstep.
      apply evt_done. do 2 eexists. split; [reflexivity|]. rewrite wint_wz. reflexivity.
    + assert (N1 : err <> 1) by (intros E; apply K1; apply M1; exact E).
      replace (err =? 1) with false by (symmetry; apply Z.eqb_neq; exact N1).
      (* li a1,-5; bne a0,a1 *)
      lstep. lstep. if_cases K5; zify_cond K5; try rewrite WU in K5; try rewrite !unsigned_lit in K5 by lia.
      * assert (N5 : err <> -5) by (intros E; apply K5; apply M5; exact E).
        replace (err =? -5) with false by (symmetry; apply Z.eqb_neq; exact N5). cbn [andb].
        apply evt_done. do 2 eexists. split; [reflexivity|]. reflexivity.
      * assert (E5 : err = -5) by (apply M5; lia).
        replace (err =? -5) with true by (symmetry; apply Z.eqb_eq; exact E5). cbn [andb].
        (* bnez s11 *)
        lstep. if_cases K0; zify_cond K0; try rewrite !unsigned_lit in K0 by lia.
        -- replace (rem =? 0) with false by (symmetry; apply Z.eqb_neq; clear - K0 RM; lia).
           apply evt_done. do 2 eexists. split; [reflexivity|]. reflexivity.
        -- replace (rem =? 0) with true by (symmetry; apply Z.eqb_eq; clear - K0 RM; lia).
           (* li a0,-3; j exit *)
           lstep. lstep. apply evt_done. do 2 eexists. split; [reflexivity|]. rewrite wint_wz. reflexivity.
Qed.

(** U2_EXIT, fake-frame path: the stream's scope poison (f8 x14), the frame magic retired, the fake frame's
    shadow f5 x32, to U2_FAKE *)
Lemma u2_wE1a : forall (cs : list cell) (js2 : list byte) (h0 : word) (x1 a0v s3v s6v s11v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  cs = u2_sh0 -> rw_cells bsegs m (shad Fr) cs -> rw_cells bsegs m (shad Fr + 24) [CB 8 js2] -> rw_cells bsegs m Fr [C8 h0] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (a1' : word),
      ms = U2ST (wz U2_FAKE) x1 t0 t1 t2 a0v a1' a2 a3 a4 a5 a6 a7 s3v s6v s11v t3 t4 t5 t6 F fc m'
      /\ munch [(shad Fr, shad Fr + 32); (Fr, Fr + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (U2ST (wz U2_EXIT) x1 t0 t1 t2 a0v a1 a2 a3 a4 a5 a6 a7 s3v s6v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH PS0 PSH UR.
  intros until m. intros -> SHF SHF2 HDR MI.
  unfold shad, SHB, u2_sh0, U2_EXIT, U2_FAKE in *. replace (Fr / 8 + 2147450880 + 24) with (Fr / 8 + 2147450904) in SHF2 by lia.
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (clear - F0 FSEG; Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 32 <= spa) by (clear - F0 FH SPA; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 32); (Fr, Fr + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  zhide.
  (* li a1,-8; sb x14 *)
  lstep.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  (* lui; addw; sd a1,0(s9); beqz s2 *)
  lstep. lstep. lstep.
  lstep. if_cases KF; zify_cond KF; try rewrite !unsigned_lit in KF by lia; [exfalso; clear - KF F0; lia|].
  (* li a1,-11; sb x32 *)
  lstep.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450912) with (Fr / 8 + 2147450880 + 32) by lia; exact MU|]. split; [exact WM| assumption].
Qed.

(** U2_FAKE: the fake frame's in-use flag (its pointer at Fr + 248) cleared, to the epilogue *)
Lemma u2_wE1b : forall (fl : Z) (x : byte) (x1 a0v s3v s6v s11v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < fl < 2^47 -> ro_cells bsegs m (Fr + 248) [C8 (wz fl)] -> rw_cells bsegs m fl [C1 x] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = U2ST (wz U2_EPI) x1 t0 t1 t2 a0v (wz fl) a2 a3 a4 a5 a6 a7 s3v s6v s11v t3 t4 t5 t6 F fc m'
      /\ munch [(fl, fl + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' fl [C1 (Z_to_bv 8 0)])
    (U2ST (wz U2_FAKE) x1 t0 t1 t2 a0v a1 a2 a3 a4 a5 a6 a7 s3v s6v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH PS0 PSH UR.
  intros until m. intros FL0 FLP FLC MI. unfold U2_FAKE, U2_EPI in *.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EFL : bv_unsigned (wz fl) = fl) by (apply unsigned_lit; lia).
  zhide.
  (* ld a1,248(s2); sb zero,0(a1); j epilogue *)
  lstep. ls. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| assumption].
Qed.

(** the epilogue: sp := s0 - 160, the 13 saved registers, return *)
Lemma u2_wE2 : forall (x1 s3v s6v s11v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  rw_cells bsegs m (usp + -104) (u2_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) -> mem_inv bsegs m ->
  evt bsegs (fun ms => ret_st cra (wz usp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a0 fc m ms)
    (U2ST (wz U2_EPI) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s6v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH PS0 PSH UR.
  intros until m. intros FR MI. unfold u2_saved, U2_EPI in *.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  zhide.
  lstep. do 13 lstep. lstep. lstep.
  apply evt_done. unfold ret_st. do 15 eexists. reflexivity.
Qed.

End Mid.

(** ** The wrapper uncompress2 (       ) *)

(** entry to the call of uncompress2_z: frame 64 with ra at wsp - 8 and s0 at wsp - 16 (its frame record; s0 :=
    the caller's destLen pointer, so the unwinder's next frame pointer is that pointer); B's NULL and alignment
    checks of destLen and sourceLen (all pass); the shadow checks of destLen and sourceLen (both 0); the copies
    dlen at wsp - 48, slen at wsp - 56 *)
Lemma u2_wW0 : forall (wsp lo U PL0 C PS0 dlen slen : Z) (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo wsp -> lo <= wsp - 64 -> 0x7fff7f800000 <= lo -> wsp < 2^63 -> wsp mod 16 = 0 -> client_consts m -> mem_inv bsegs m ->
  0 < PL0 -> PL0 + 8 < 2^47 -> PL0 mod 8 = 0 -> 0 < PS0 -> PS0 + 8 < 2^47 -> PS0 mod 8 = 0 ->
  (PL0 + 8 <= wsp - 64 \/ wsp <= PL0) -> (PS0 + 8 <= wsp - 64 \/ wsp <= PS0) ->
  (shad PL0 + 1 <= wsp - 64 \/ wsp <= shad PL0) -> (shad PS0 + 1 <= wsp - 64 \/ wsp <= shad PS0) ->
  0 <= dlen < 2^64 -> 0 <= slen < 2^64 ->
  rw_cells bsegs m PL0 [C8 (wz dlen)] -> ro_cells bsegs m (shad PL0) [C1 (Z_to_bv 8 0)] ->
  rw_cells bsegs m PS0 [C8 (wz slen)] -> ro_cells bsegs m (shad PS0) [C1 (Z_to_bv 8 0)] ->
  evt bsegs (fun ms => exists (m1 : mem) (j0 : list byte),
      ms = entry_st (wz U2W_RA) (wz (wsp + -64)) gp tp t0 t1 t2 (wz PL0) (wz PS0) (wz U) (wz (wsp + -48)) (wz C) (wz (wsp + -56)) a4 a5 a6 a7
             (wz (shad PL0)) (wz (shad PS0)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc U2_Z m1
      /\ munch [(wsp - 64, wsp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (wsp + -64)
      /\ rw_cells bsegs m1 (wsp + -64) [CB 8 j0; C8 (wz slen); C8 (wz dlen); C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
    (entry_st ra (wz wsp) gp tp t0 t1 t2 s0 s1 (wz U) (wz PL0) (wz C) (wz PS0) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc U2W m).
Proof.
  intros until m. intros ST LO LOS SPH S16 CC MI PL0P PL0H PL08 PS0P PS0H PS08 APW ASW AQW AUW DL SL PLC PLS PSC PSS.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, U2W, U2W_RA, U2_Z, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *. unfold shad, SHB in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(wsp - 64, wsp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz wsp) = wsp) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz PL0) = PL0) by (apply unsigned_lit; lia).
  assert (EUQ : bv_unsigned (wz PS0) = PS0) by (apply unsigned_lit; lia).
  assert (E3P : PL0 ≫ 3 = PL0 / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E3S : PS0 ≫ 3 = PS0 / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (land7_mod8 PL0 PL08) as L7P. pose proof (land7_mod8 PS0 PS08) as L7S.
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  (* add sp,-64; sd ra,56; sd s0,48; sd s1,40; sd s2,32; sd s3,24 *)
  do 6 lstep.
  (* B: beqz a1 (the NULL trap); mv s0,a1; and a1,a1,7; bnez a1 (the alignment trap) *)
  lstep. if_false. lstep. lstep. rewrite L7P. lstep. if_false.
  (* auipc a1; ld a1 (GOT); ld s3,0(a1) (SHB) *)
  do 3 lstep.
  (* srl s2,s0,3; add s2,s2,s3; lbu a1,0(s2); bnez a1 *)
  lstep. rewrite E3P. lstep. lstep. lstep. if_false.
  (* mv s1,a3; ld a1,0(s0); sd a1,16(sp) *)
  lstep. lstep. lstep.
  (* B: beqz a3 (the NULL trap); and a1,s1,7; bnez a1 (the alignment trap) *)
  lstep. if_false. lstep. rewrite L7S. lstep. if_false.
  (* srl a1,s1,3; add s3,a1,s3; lbu a1,0(s3); bnez a1 *)
  lstep. rewrite E3S. lstep. lstep. lstep. if_false.
  (* ld a1,0(s1); sd a1,8(sp); add a1,sp,16; add a3,sp,8; jal uncompress2_z *)
  lstep. lstep.
  xsteps_to 0x9f7a8%Z.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** uncompress2_z's return to the wrapper's return: the copies written back to *sourceLen and *destLen *)
Lemma u2_wW1 : forall (wsp PL0 PS0 : Z) (v8 v16 : word) (x1 gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (c3 c2 c1 c0 cra : word) (j0 : list byte) F fc (m : mem),
  0x7fff7f800000 <= wsp < 2^63 -> 0 < PL0 -> PL0 + 8 < 2^47 -> 0 < PS0 -> PS0 + 8 < 2^47 ->
  (PL0 + 8 <= wsp - 64 \/ wsp <= PL0) -> (PS0 + 8 <= wsp - 64 \/ wsp <= PS0) -> (PL0 + 8 <= PS0 \/ PS0 + 8 <= PL0) ->
  (shad PL0 + 1 <= PS0 \/ PS0 + 8 <= shad PL0) -> (PS0 + 8 <= shad PS0 \/ shad PS0 + 1 <= PS0) -> (PL0 + 8 <= shad PL0 \/ shad PL0 + 1 <= PL0) ->
  rw_cells bsegs m (wsp + -64) [CB 8 j0; C8 v8; C8 v16; C8 c3; C8 c2; C8 c1; C8 c0; C8 cra] ->
  (exists v, rw_cells bsegs m PL0 [C8 v]) -> ro_cells bsegs m (shad PL0) [C1 (Z_to_bv 8 0)] ->
  (exists v, rw_cells bsegs m PS0 [C8 v]) -> ro_cells bsegs m (shad PS0) [C1 (Z_to_bv 8 0)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ret_st cra (wz wsp) gp tp c0 c1 c2 c3 s4 s5 s6 s7 s8 s9 s10 s11 a0 fc m' ms
      /\ munch [(PS0, PS0 + 8); (PL0, PL0 + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' PS0 [C8 v8] /\ rw_cells bsegs m' PL0 [C8 v16])
    (MS (mkR x1 (wz (wsp + -64)) gp tp t0 t1 t2 (wz PL0) (wz PS0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (shad PL0)) (wz (shad PS0)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz U2W_RA) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros WSP PL0P PL0H PS0P PS0H APW ASW APS AQS BQ8 B8 FR (vl & PLC) PLS (vs & PSC) PSS MI.
  unfold U2W_RA in *. unfold shad, SHB in *.
  pose proof (munch_refl [(PS0, PS0 + 8); (PL0, PL0 + 8)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz (wsp + -64)) = wsp + -64) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz PL0) = PL0) by (apply unsigned_lit; lia).
  assert (EUQ : bv_unsigned (wz PS0) = PS0) by (apply unsigned_lit; lia).
  zhide.
  (* lbu a1,0(s3); bnez a1; ld a1,8(sp); sd a1,0(s1) *)
  lstep. lstep. if_false. lstep. lstep.
  (* lbu a1,0(s2); bnez a1; ld a1,16(sp); sd a1,0(s0) *)
  lstep. lstep. if_false. lstep. lstep.
  (* ld ra; ld s0; ld s1; ld s2; ld s3; add sp,64; ret *)
  do 5 lstep. lstep. lstep.
  replace (wsp + -64 + 64) with wsp by lia.
  apply evt_done. eexists. split; [unfold ret_st; do 15 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; assumption.
Qed.
