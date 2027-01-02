(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    (ASan 1.4,           s3 +        s2; DRAFT r1: -vok green        in my twin of w14a7rw, build tav12):
   W5AD/A/Zc_c2walkL at zlib 1.4. At 1.4, compress2 is
   a WRAPPER (       , frame 32: it copies *destLen into its own stack cell at sp+0, calls compress2_z, copies it
   back) over compress2_z (       , frame 160 + a class-2 fake frame). Against 1.3.1's compress2 (                    
   258 of 322 lines equal) compress2_z
     - keeps the source in s6 until deflateInit_ returns (1.3.1: the slot spa+24) and dest in s8, then in the slot
       spa+24 (1.3.1: s6);
     - checks destLen and (sourceLen && !source) for NULL, and (!dest && *destLen) (-2), before any write;
     - writes *destLen := next_out - dest at the end (1.3.1: total_out).
   The loop (LA / LB, R1 / R2), the code (c2_rc_word) and the exit are 1.3.1's at 1.4's pcs; C2ST is 1.3.1's state.
   Then the wrapper's two units (W0 entry to the call, W1 the return). PL, compress2_z's destLen, is the wrapper's
   cell: compress2_z's own entry sp. 1.3.1's header (              's W5AD clone) widened the level to -1 <= lv <= 9;
   so does this text. *)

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
  ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC ubsan_halts.Spec.ZInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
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

Definition c2_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma sx32_wz : forall v, - 2^31 <= v < 2^31 -> sx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold sx32. apply bv_eq. rewrite !Z_to_bv_unsigned. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in Hv. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma wint_unsigned : forall rc, - 2^63 <= rc < 2^63 -> bv_unsigned (wint rc) = rc mod 2^64.
Proof. intros rc H. unfold wint. apply unsigned_lit. pose proof (Z.mod_pos_bound rc (2^64) ltac:(lia)). lia. Qed.
Lemma wint_nz : forall rc, - 2^63 <= rc < 2^63 -> rc <> 0 -> rc mod 2^64 <> 0.
Proof. intros rc H H0 E. apply H0. change (2^63) with 9223372036854775808 in H. change (2^64) with 18446744073709551616 in E. Z.div_mod_to_equations. lia. Qed.
Lemma wint_0 : wint 0 = wz 0.
Proof. reflexivity. Qed.

Lemma c2_rc_word : forall rc, - 2^31 <= rc < 2^31 ->
  wz (Z.land ((bv_swrap 32 (Z.b2z (((bv_unsigned (wint rc) + -1) mod 18446744073709551616) <? 1) + -1)) mod 18446744073709551616)
              (bv_unsigned (wint rc)))
  = wint (if rc =? 1 then 0 else rc).
Proof.
  intros rc H. rewrite (wint_unsigned rc) by lia.
  destruct (Z.eq_dec rc 1) as [->|NE].
  - apply bv_eq. vm_compute. reflexivity.
  - replace (rc =? 1) with false by (symmetry; apply Z.eqb_neq; exact NE).
    assert (U : 0 <= rc mod 2^64 < 2^64) by (apply Z.mod_pos_bound; lia).
    assert (U1 : rc mod 2^64 <> 1).
    { intros E. apply NE. change (2^31) with 2147483648 in H. change (2^64) with 18446744073709551616 in E. Z.div_mod_to_equations. lia. }
    change (2^64) with 18446744073709551616 in *.
    set (u := rc mod 18446744073709551616) in *.
    assert (L : ((u + -1) mod 18446744073709551616 <? 1) = false).
    { apply Z.ltb_ge. clear - U U1. Z.div_mod_to_equations. lia. }
    rewrite L. change (bv_swrap 32 (Z.b2z false + -1) mod 18446744073709551616) with (Z.ones 64).
    rewrite Z.land_comm, Z.land_ones by lia. change (2 ^ 64) with 18446744073709551616. rewrite (Z.mod_small u) by lia.
    unfold wint. subst u. reflexivity.
Qed.

(** 1.4 pcs (                                   l.84554-     ) *)
Definition C2_Z : Z := (symaddr Symbols.Asan.s_compress2_z).        (* compress2_z *)
Definition C2_RA_SM : Z := (symaddr (Symbols.Asan.s_compress2_z + 0x80)%Z).
Definition C2_RA_MS : Z := (symaddr (Symbols.Asan.s_compress2_z + 0x1a8)%Z).
Definition C2_RA_DI : Z := (symaddr (Symbols.Asan.s_compress2_z + 0x1c0)%Z).
Definition C2_RA_D1 : Z := (symaddr (Symbols.Asan.s_compress2_z + 0x1fc)%Z).
Definition C2_RA_D2 : Z := (symaddr (Symbols.Asan.s_compress2_z + 0x244)%Z).
Definition C2_RA_DE : Z := (symaddr (Symbols.Asan.s_compress2_z + 0x278)%Z).

Definition C2_LA : Z := (symaddr (Symbols.Asan.s_compress2_z + 0x204)%Z).       (* loop head, avail_out = 0 *)
Definition C2_LB : Z := (symaddr (Symbols.Asan.s_compress2_z + 0x1e4)%Z).       (* loop head, avail_out <> 0 *)
Definition C2_EXIT : Z := (symaddr (Symbols.Asan.s_compress2_z + 0x254)%Z).     (* the loop's exit *)
Definition C2_FAKE : Z := (symaddr (Symbols.Asan.s_compress2_z + 0x358)%Z).     (* the exit's fake-frame release *)
Definition C2_EPI : Z := (symaddr (Symbols.Asan.s_compress2_z + 0x3c4)%Z).      (* the epilogue *)
Definition C2_MAX : Z := 4294967295.

(** the wrapper *)
Definition C2W : Z := (symaddr Symbols.Asan.s_compress2).         (* compress2 *)
Definition C2W_RA : Z := (symaddr (Symbols.Asan.s_compress2 + 0x40)%Z).      (* after compress2_z *)

Lemma c2_wA0 : forall (usp lo C PL NI n lv : Z) (ra gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk asegs m lo usp -> lo <= usp - 160 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m1 : mem) (a1' : word) (j1 j2 j3 j4 j5 : list byte),
      ms = entry_st (wz C2_RA_SM) (wz (usp + -160)) gp tp t0 t1 t2 (wz usp) (wz (usp + -160))
             (wz 192) a1' (wz 1) (wz n) (wz lv) a5 a6 a7 s2 (wz PL) (wz n) s5 (wz NI) (wz lv) (wz C) s9 s10 (wz SHB) t3 t4 t5 t6
             F fc (e_stack_malloc 2) m1
      /\ munch [(usp - 160, usp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (usp + -160)
      /\ rw_cells asegs m1 (usp + -160) ([C8 (wz 0); CB 8 j1; CB 8 j2; CB 8 j3; CB 16 j4; CB 8 j5] ++ c2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz C) (wz PL) (wz NI) (wz n) (wz lv) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc C2_Z m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, C2_Z, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, c2_saved, C2_RA_SM in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 160, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 160%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 160 _ [] [8; 8; 8; 8; 16; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep.
  lstep. rewrite (land_m32 (usp + -160)) by lia. replace (32 * ((usp + -160) / 32)) with (usp + -160) by (Z.div_mod_to_equations; lia).
  do 10 xstep.
  clear G1 G3 G4.
  xsteps_to (symaddr Symbols.Asan.s___asan_stack_malloc_2)%Z.
  apply evt_done. do 7 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

Lemma c2_wA16 : forall (usp lo C PL NI n lv : Z) (ra gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk asegs m lo usp -> lo <= usp - 176 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m1 : mem) (a1' : word) (j0 j1 j3 j4 j5 j6 : list byte),
      ms = entry_st (wz C2_RA_SM) (wz (usp + -176)) gp tp t0 t1 t2 (wz usp) (wz (usp + -176))
             (wz 192) a1' (wz 1) (wz n) (wz lv) a5 a6 a7 s2 (wz PL) (wz n) s5 (wz NI) (wz lv) (wz C) s9 s10 (wz SHB) t3 t4 t5 t6
             F fc (e_stack_malloc 2) m1
      /\ munch [(usp - 176, usp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (usp + -176)
      /\ rw_cells asegs m1 (usp + -176) ([CB 8 j0; CB 8 j1; C8 (wz 0); CB 8 j3; CB 16 j4; CB 8 j5; CB 16 j6] ++ c2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz C) (wz PL) (wz NI) (wz n) (wz lv) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc C2_Z m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, C2_Z, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, c2_saved, C2_RA_SM in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 176, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 176%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 176 _ [] [8; 8; 8; 8; 16; 8; 16; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep.
  lstep. rewrite (land_m32 (usp + -160)) by lia. replace (32 * ((usp + -160) / 32)) with (usp + -176) by (Z.div_mod_to_equations; lia).
  do 10 xstep.
  clear G1 G3 G4.
  xsteps_to (symaddr Symbols.Asan.s___asan_stack_malloc_2)%Z.
  apply evt_done. do 8 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

Definition c2_sh0 : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

(** from the stack malloc's return to memset(&stream.zalloc, 0, 24): the frame header, the shadow, the NULL checks,
    dest in the slot spa+24, *destLen := 0 *)
Lemma c2_wB : forall (usp spa Fr C PL NI cl n lv : Z) (jh js jc jsl : list byte)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s9 s10 t3 t4 t5 t6 : word) F fc (m : mem),
  0x5fc000 <= Fr -> Fr mod 64 = 0 -> (Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 256 < 2^47 -> 0x7fff7f800000 <= spa < 2^63 ->
  0 <= usp < 2^63 -> Fr + 256 <= spa -> 0 < PL -> PL + 8 < 2^47 -> PL mod 8 = 0 -> 0 <= cl < 2^64 ->
  0 < C < 2^64 -> 0 <= NI < 2^64 -> (n = 0 \/ 0 < NI) -> 0 <= n < 2^64 ->
  (PL + 8 <= Fr \/ Fr + 256 <= PL) -> (PL + 8 <= shad Fr \/ shad Fr + 32 <= PL) -> (PL + 8 <= spa \/ spa + 56 <= PL) ->
  (shad PL + 1 <= Fr \/ Fr + 256 <= shad PL) -> (shad PL + 1 <= spa \/ spa + 56 <= shad PL) ->
  (shad PL + 1 <= shad Fr \/ shad Fr + 32 <= shad PL) -> (PL + 8 <= shad PL \/ shad PL + 1 <= PL) ->
  rw_cells asegs m Fr [CB 24 jh] -> rw_cells asegs m (shad Fr) [CB 24 js] -> rw_cells asegs m (spa + 24) [CB 8 jc] ->
  rw_cells asegs m (spa + 48) [CB 8 jsl] ->
  rw_cells asegs m PL [C8 (wz cl)] -> ro_cells asegs m (shad PL) [C1 (Z_to_bv 8 0)] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (h0 h1 h2 : word),
      ms = entry_st (wz C2_RA_MS) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz (Fr + 96)) (wz 0) (wz 24) a3 a4 a5 a6 a7
             (wz Fr) (wz PL) (wz n) (wz cl) (wz NI) (wz lv) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz (shad PL)) t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(Fr, Fr + 24); (shad Fr, shad Fr + 24); (spa + 24, spa + 32); (spa + 48, spa + 56); (PL, PL + 8)] m m'
      /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' Fr [C8 h0; C8 h1; C8 h2] /\ rw_cells asegs m' (shad Fr) c2_sh0
      /\ rw_cells asegs m' (spa + 24) [C8 (wz C)] /\ rw_cells asegs m' (spa + 48) [C8 (wz Fr)]
      /\ rw_cells asegs m' PL [C8 (wz 0)])
    (MS (mkR (wz C2_RA_SM) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz Fr) a1 a2 a3 a4 a5 a6 a7
             s2 (wz PL) (wz n) s5 (wz NI) (wz lv) (wz C) s9 s10 (wz SHB) t3 t4 t5 t6) F (ret_pc (wz C2_RA_SM)) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros F0 F64 FSEG FH SPA USP SEPS PL0 PLH PL8 CL0 C0 NI0 NIN N0 APF APS APSP AQF AQSP AQSF B8 HDR SHF SLOTC SLOT PLC PLS MI.
  (* the NULL check's term: a NULL source is allowed only with sourceLen 0 *)
  assert (NC : Z.land (Z.b2z (NI <? 1)) (Z.b2z (0 <? n)) = 0).
  { destruct NIN as [EN|PN].
    - rewrite EN. change (Z.b2z (0 <? 0)) with 0. apply Z.land_0_r.
    - replace (NI <? 1) with false by (symmetry; apply Z.ltb_ge; lia). apply Z.land_0_l. }
  unfold e_asan_memset, c2_sh0, C2_RA_SM, C2_RA_MS in *.
  unfold shad, SHB in *.
  pose proof (munch_refl [(Fr, Fr + 24); (Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 24); (spa + 24, spa + 32); (spa + 48, spa + 56); (PL, PL + 8)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  replace (ret_pc (wz (symaddr (Symbols.Asan.s_compress2_z + 0x80)%Z))) with (wz (symaddr (Symbols.Asan.s_compress2_z + 0x80)%Z)) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz PL) = PL) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  assert (EUC : bv_unsigned (wz C) = C) by (apply unsigned_lit; lia).
  assert (E3 : Fr ≫ 3 = Fr / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E3P : PL ≫ 3 = PL / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 32 <= spa) by (Z.div_mod_to_equations; lia).
  assert (SEPD : 6261448 <= Fr / 8 + 2147450880) by (Z.div_mod_to_equations; lia).
  apply (rw_cells_split_CB asegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HDR; [| reflexivity]. cbn [mk_CB_cells app] in HDR.
  zhide.
  (* mv s2,a0; mv s10,a0; bnez a0 *)
  lstep. lstep. lstep. if_true.
  (* sd s10,48(s1); lui; auipc; auipc; srl s9,s10,3 *)
  lstep.
  lstep. lstep. lstep. lstep. rewrite E3.
  (* addw; add; add; sd x3; li a0,-15; add s9,s9,s11 *)
  lstep. lstep. lstep.
  lstep. lstep. lstep.
  lstep. lstep.
  (* sb f1 x4; li a0,-13; sb f3 20..23; sb 0 16,17; sb f3 18,19; sb 0 4..15 *)
  ls. ls. ls. ls.
  lstep.
  ls. ls. ls. ls. ls. ls. ls. ls.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  (* li a0,-2; beqz s3 *)
  lstep. lstep. if_false.
  (* snez a1,s4; seqz a2,s6; and a1,a2,a1; bnez a1 *)
  lstep. lstep. lstep. lstep.
  (* the branch reads wz (Z.land (Z.b2z (NI <? 1)) (Z.b2z (0 <? n))): source <> 0, so the left factor is 0 *)
  rewrite NC.
  if_false.
  (* srl a1,s3,3; add s11,a1,s11; lbu a1,0(s11); bnez a1 *)
  lstep. rewrite E3P. lstep. lstep. lstep. if_false.
  (* ld s5,0(s3); sd s8,24(s1); bnez s8 *)
  lstep. lstep. lstep. if_true.
  (* lbu a0,0(s11); bnez a0; add s8,s10,32; sd zero,0(s3) *)
  lstep. lstep. if_false. lstep. lstep.
  (* add a0,s8,64; li a2,24; li a1,0; jal memset *)
  xsteps_to (symaddr Symbols.Asan.s___asan_memset)%Z.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450904) with (Fr / 8 + 2147450880 + 24) by lia; exact MU|].
  split; [exact WM|]. split; [assumption|]. split; [eassumption|]. split; [assumption|]. split; [assumption|].
  split; assumption.
Qed.

Section Mid.
Variables (usp spa Fr PL lv : Z) (gp tp : word).
Hypothesis F0 : 0x5fc000 <= Fr.
Hypothesis F64 : Fr mod 64 = 0.
Hypothesis FSEG : Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr.
Hypothesis FH : Fr + 256 < 2^47.
Hypothesis SPA : 0x7fff7f800000 <= spa < 2^63.
Hypothesis USP : 0 <= usp < 2^63.
Hypothesis SEPS : Fr + 256 <= spa.
Hypothesis PL0 : 0 < PL.
Hypothesis PLH : PL + 8 < 2^47.
Hypothesis LV0 : -1 <= lv <= 9.

Notation C2ST pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s6v t3 t4 t5 t6 F fc m :=
  (MS (mkR x1 (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) a0 a1 a2 a3 a4 a5 a6 a7
           (wz Fr) (wz PL) s4v s5v s6v (wz lv) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz (shad PL)) t3 t4 t5 t6) F pc fc None m (seg_rom asegs)).

Lemma c2_wC : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s6v t3 t4 t5 t6 : word) F fc (m : mem),
  evt asegs (fun ms => ms = C2ST (wz e_deflateInit_) (wz C2_RA_DI) t0 t1 t2 (wz (Fr + 32)) (wz lv) (wz ZC_VERSION_C) (wz ZS_SIZEOF) a4 a5 a6 a7
                               s4v s5v s6v t3 t4 t5 t6 F fc m)
    (C2ST (ret_pc (wz C2_RA_MS)) (wz C2_RA_MS) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s6v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH LV0.
  intros. unfold e_deflateInit_, ZC_VERSION_C, ZS_SIZEOF, C2_RA_MS, C2_RA_DI.
  replace (ret_pc (wz (symaddr (Symbols.Asan.s_compress2_z + 0x1a8)%Z))) with (wz (symaddr (Symbols.Asan.s_compress2_z + 0x1a8)%Z)) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  xsteps_to (symaddr Symbols.Asan.s_deflateInit_)%Z. apply evt_done. reflexivity.
Qed.

(** deflateInit_'s return (Z_OK): next_in := source (s6), avail_in := 0, next_out := dest (the slot), avail_out := 0,
    s6 := C2_MAX, to the loop head LA *)
Lemma c2_wD : forall (NI C : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4v s5v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= NI < 2^64 -> 0 <= C < 2^64 ->
  rw_cells asegs m (Fr + 32) (zs_pub ni ai ti no ao to p1 p2) -> rw_cells asegs m (spa + 24) [C8 (wz C)] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (a1' : word),
      ms = C2ST (wz C2_LA) (wz C2_RA_DI) t0 t1 t2 (wz 0) a1' a2 a3 a4 a5 a6 a7 s4v s5v (wz C2_MAX) t3 t4 t5 t6 F fc m'
      /\ munch [(Fr + 32, Fr + 80)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (Fr + 32) (zs_pub NI 0 ti C 0 to p1 p2))
    (C2ST (ret_pc (wz C2_RA_DI)) (wz C2_RA_DI) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s4v s5v (wz NI) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH LV0.
  intros until m. intros NI0 C0 PUB SL MI. unfold zs_pub, C2_RA_DI, C2_LA, C2_MAX in *.
  pose proof (munch_refl [(Fr + 32, Fr + 80)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  replace (ret_pc (wz (symaddr (Symbols.Asan.s_compress2_z + 0x1c0)%Z))) with (wz (symaddr (Symbols.Asan.s_compress2_z + 0x1c0)%Z)) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  zhide.
  (* bnez a0; sd s6,0(s8); sw zero,8(s8); ld a1,24(s1); sd a1,24(s8); sw zero,32(s8); li a1,-1; srl s6,a1,32; beqz a0 *)
  lstep. if_false. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. if_true.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; assumption.
Qed.

Lemma c2_wLA : forall (slen left : Z) (ni ain ti no to : Z) (p1 p2 : list byte) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= slen < C2_MAX -> 0 <= left < C2_MAX -> 0 <= ain < 2^31 -> (ain <> 0 -> slen = 0) ->
  0 <= ni < 2^64 -> 0 <= ti < 2^64 -> 0 <= no < 2^64 -> 0 <= to < 2^64 ->
  rw_cells asegs m (Fr + 32) (zs_pub ni ain ti no 0 to p1 p2) -> mem_inv asegs m ->
  evt asegs (fun ms => exists m' : mem,
      munch [(Fr + 32, Fr + 80)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ ((ain <> 0 /\ ms = C2ST (wz e_deflate) (wz C2_RA_D1) t0 t1 t2 (wz (Fr + 32)) (wz 4) a2 a3 a4 a5 a6 a7 (wz 0) (wz 0) (wz C2_MAX) t3 t4 t5 t6 F fc m'
             /\ rw_cells asegs m' (Fr + 32) (zs_pub ni ain ti no left to p1 p2))
          \/ (ain = 0 /\ ms = C2ST (wz e_deflate) (wz C2_RA_D2) t0 t1 t2 (wz (Fr + 32)) (wz 4) a2 a3 a4 a5 a6 a7 (wz 0) (wz 0) (wz C2_MAX) t3 t4 t5 t6 F fc m'
             /\ rw_cells asegs m' (Fr + 32) (zs_pub ni slen ti no left to p1 p2))))
    (C2ST (wz C2_LA) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz slen) (wz left) (wz C2_MAX) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH LV0.
  intros until m. intros SL LF AI CT NI0 TI0 NO0 TO0 PUB MI. unfold zs_pub, C2_LA, C2_MAX, C2_RA_D1, C2_RA_D2, e_deflate in *.
  pose proof (munch_refl [(Fr + 32, Fr + 80)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  zhide.
  lstep. lstep. if_cases KL; zify_cond KL; [| exfalso; clear - KL LF; lia]. lstep. lstep. try replace (left + - left) with 0 by lia. try replace (left - left) with 0 by lia.
  lstep. rewrite (sx32_wz ain) by lia.
  destruct (Z.eq_dec ain 0) as [A0|A0].
  - subst ain. lstep. if_false.
    lstep. lstep. if_cases KS; zify_cond KS; try (exfalso; clear - KS SL; lia). lstep. lstep.
    try replace (slen + - slen) with 0 by lia. try replace (slen - slen) with 0 by lia. lstep. lstep. try change (Z.b2z (0 <? 1) ≪ 2) with 4. lstep. lstep.
    apply evt_done. eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    right. split; [reflexivity|]. split; [reflexivity| assumption].
  - pose proof (CT A0) as ->. lstep. if_cases KA; zify_cond KA; [| exfalso; clear - KA A0 AI; try rewrite unsigned_lit in KA by lia; lia].
    lstep. lstep. try change (Z.b2z (0 <? 1) ≪ 2) with 4. lstep. lstep.
    apply evt_done. eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    left. split; [exact A0|]. split; [reflexivity| assumption].
Qed.

Lemma c2_wLB : forall (slen left : Z) (ni ain ti no ao to : Z) (p1 p2 : list byte) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= slen < C2_MAX -> 0 <= left < 2^64 -> 0 <= ain < 2^31 -> (ain <> 0 -> slen = 0) ->
  0 <= ni < 2^64 -> 0 <= ti < 2^64 -> 0 <= no < 2^64 -> 0 <= ao < 2^32 -> 0 <= to < 2^64 ->
  rw_cells asegs m (Fr + 32) (zs_pub ni ain ti no ao to p1 p2) -> mem_inv asegs m ->
  evt asegs (fun ms => exists m' : mem,
      munch [(Fr + 32, Fr + 80)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ ((ain <> 0 /\ ms = C2ST (wz e_deflate) (wz C2_RA_D1) t0 t1 t2 (wz (Fr + 32)) (wz 4) a2 a3 a4 a5 a6 a7 (wz 0) (wz left) (wz C2_MAX) t3 t4 t5 t6 F fc m'
             /\ rw_cells asegs m' (Fr + 32) (zs_pub ni ain ti no ao to p1 p2))
          \/ (ain = 0 /\ ms = C2ST (wz e_deflate) (wz C2_RA_D2) t0 t1 t2 (wz (Fr + 32)) (wz 4) a2 a3 a4 a5 a6 a7 (wz 0) (wz left) (wz C2_MAX) t3 t4 t5 t6 F fc m'
             /\ rw_cells asegs m' (Fr + 32) (zs_pub ni slen ti no ao to p1 p2))))
    (C2ST (wz C2_LB) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz slen) (wz left) (wz C2_MAX) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH LV0.
  intros until m. intros SL LF AI CT NI0 TI0 NO0 AO0 TO0 PUB MI. unfold zs_pub, C2_LB, C2_MAX, C2_RA_D1, C2_RA_D2, e_deflate in *.
  pose proof (munch_refl [(Fr + 32, Fr + 80)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  zhide.
  lstep. rewrite (sx32_wz ain) by lia.
  destruct (Z.eq_dec ain 0) as [A0|A0].
  - subst ain. lstep. if_true.
    lstep. lstep. if_cases KS; zify_cond KS; [| exfalso; clear - KS SL; lia]. lstep. lstep.
    try replace (slen + - slen) with 0 by lia. try replace (slen - slen) with 0 by lia. lstep. lstep. try change (Z.b2z (0 <? 1) ≪ 2) with 4. lstep. lstep.
    apply evt_done. eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    right. split; [reflexivity|]. split; [reflexivity| assumption].
  - pose proof (CT A0) as ->. lstep. if_cases KA; zify_cond KA; [exfalso; clear - KA A0 AI; try rewrite unsigned_lit in KA by lia; lia |].
    lstep. lstep. try change (Z.b2z (0 <? 1) ≪ 2) with 4. lstep. lstep.
    apply evt_done. eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    left. split; [exact A0|]. split; [reflexivity| assumption].
Qed.

Lemma c2_wR1 : forall (rc : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (s4v s5v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> 0 <= ao < 2^31 ->
  rw_cells asegs m (Fr + 32) (zs_pub ni ai ti no ao to p1 p2) -> mem_inv asegs m ->
  evt asegs (fun ms =>
      (rc <> 0 /\ ms = C2ST (wz C2_EXIT) (wz C2_RA_D1) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s4v s5v (wz C2_MAX) t3 t4 t5 t6 F fc m)
      \/ (rc = 0 /\ exists a0' : word, ms = C2ST (wz (if ao =? 0 then C2_LA else C2_LB)) (wz C2_RA_D1) t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7 s4v s5v (wz C2_MAX) t3 t4 t5 t6 F fc m))
    (C2ST (ret_pc (wz C2_RA_D1)) (wz C2_RA_D1) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s4v s5v (wz C2_MAX) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH LV0.
  intros until m. intros RC AO PUB MI. unfold zs_pub, C2_EXIT, C2_LA, C2_LB, C2_MAX, C2_RA_D1 in *.
  replace (ret_pc (wz (symaddr (Symbols.Asan.s_compress2_z + 0x1fc)%Z))) with (wz (symaddr (Symbols.Asan.s_compress2_z + 0x1fc)%Z)) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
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

Lemma c2_wR2 : forall (rc : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (s4v s5v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> 0 <= ao < 2^31 ->
  rw_cells asegs m (Fr + 32) (zs_pub ni ai ti no ao to p1 p2) -> mem_inv asegs m ->
  evt asegs (fun ms =>
      (rc <> 0 /\ ms = C2ST (wz C2_EXIT) (wz C2_RA_D2) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s4v s5v (wz C2_MAX) t3 t4 t5 t6 F fc m)
      \/ (rc = 0 /\ exists a0' : word, ms = C2ST (wz (if ao =? 0 then C2_LA else C2_LB)) (wz C2_RA_D2) t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7 s4v s5v (wz C2_MAX) t3 t4 t5 t6 F fc m))
    (C2ST (ret_pc (wz C2_RA_D2)) (wz C2_RA_D2) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s4v s5v (wz C2_MAX) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH LV0.
  intros until m. intros RC AO PUB MI. unfold zs_pub, C2_EXIT, C2_LA, C2_LB, C2_MAX, C2_RA_D2 in *.
  replace (ret_pc (wz (symaddr (Symbols.Asan.s_compress2_z + 0x244)%Z))) with (wz (symaddr (Symbols.Asan.s_compress2_z + 0x244)%Z)) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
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

(** the loop's exit to deflateEnd: s4 := the code; *destLen := next_out - dest (dest from the slot spa+24) *)
Lemma c2_wX : forall (rc C : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (x1 s4v s5v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> 0 <= C <= no -> no < 2^64 ->
  (PL + 8 <= Fr \/ Fr + 256 <= PL) -> (shad PL + 1 <= Fr \/ Fr + 256 <= shad PL) -> (PL + 8 <= spa \/ spa + 56 <= PL) ->
  rw_cells asegs m (Fr + 32) (zs_pub ni ai ti no ao to p1 p2) -> rw_cells asegs m (spa + 24) [C8 (wz C)] ->
  (exists v, rw_cells asegs m PL [C8 v]) -> ro_cells asegs m (shad PL) [C1 (Z_to_bv 8 0)] ->
  mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (a1' : word),
      ms = C2ST (wz e_deflateEnd) (wz C2_RA_DE) t0 t1 t2 (wz (Fr + 32)) a1' a2 a3 a4 a5 a6 a7 (wint rc) s5v (wz C2_MAX) t3 t4 t5 t6 F fc m'
      /\ munch [(PL, PL + 8)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' PL [C8 (wz (no - C))] /\ rw_cells asegs m' (Fr + 32) (zs_pub ni ai ti no ao to p1 p2)
      /\ rw_cells asegs m' (spa + 24) [C8 (wz C)])
    (C2ST (wz C2_EXIT) x1 t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s4v s5v (wz C2_MAX) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH LV0.
  intros until m. intros RC CN NO APF AQF APSP PUB SLOTC (v & PLC) PLS MI. unfold zs_pub, C2_EXIT, C2_MAX, C2_RA_DE, e_deflateEnd in *.
  unfold shad, SHB in *.
  pose proof (munch_refl [(PL, PL + 8)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz PL) = PL) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (Z.div_mod_to_equations; lia).
  zhide.
  (* mv s4,a0; lbu a0,0(s11); bnez a0 *)
  lstep. lstep. lstep. if_false.
  (* ld a0,24(s8); ld a1,24(s1); sub a0,a0,a1; sd a0,0(s3); mv a0,s8; jal deflateEnd *)
  lstep. lstep. lstep. try replace (no + - C) with (no - C) by lia. lstep. lstep. lstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [eassumption|]. split; assumption.
Qed.

(** deflateEnd's return: the code (Z_STREAM_END -> Z_OK, c2_rc_word), then the exit's stream scope poison, the
    frame magic retired and the fake frame's shadow f5 x32, to C2_FAKE *)
Lemma c2_wE1a : forall (rc : Z) (cs : list cell) (js2 : list byte) (h0 : word) (s5v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 ->
  cs = c2_sh0 -> rw_cells asegs m (shad Fr) cs -> rw_cells asegs m (shad Fr + 24) [CB 8 js2] -> rw_cells asegs m Fr [C8 h0] ->
  mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (a0' a1' : word),
      ms = C2ST (wz C2_FAKE) (wz C2_RA_DE) t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7 (wint rc) s5v (wz C2_MAX) t3 t4 t5 t6 F fc m'
      /\ a0' = wint (if rc =? 1 then 0 else rc)
      /\ munch [(shad Fr, shad Fr + 32); (Fr, Fr + 8)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (C2ST (ret_pc (wz C2_RA_DE)) (wz C2_RA_DE) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wint rc) s5v (wz C2_MAX) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH LV0.
  intros until m. intros RC -> SHF SHF2 HDR MI.
  unfold shad, SHB, c2_sh0, C2_RA_DE, C2_MAX, C2_FAKE in *. replace (Fr / 8 + 2147450880 + 24) with (Fr / 8 + 2147450904) in SHF2 by lia.
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 32); (Fr, Fr + 8)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  replace (ret_pc (wz (symaddr (Symbols.Asan.s_compress2_z + 0x278)%Z))) with (wz (symaddr (Symbols.Asan.s_compress2_z + 0x278)%Z)) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  pose proof (wint_unsigned rc ltac:(lia)) as WU.
  zhide.
  (* add a0,s4,-1; seqz; addw; and *)
  lstep. lstep. lstep. lstep.
  (* li a1,-8; sb x14 *)
  lstep.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  (* lui; addw; sd a1,0(s10); beqz s2; li a1,-11 *)
  lstep. lstep. lstep. lstep. if_false. lstep.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [apply c2_rc_word; lia|].
  split; [replace (Fr / 8 + 2147450912) with (Fr / 8 + 2147450880 + 32) by lia; exact MU|]. split; [exact WM| assumption].
Qed.

Lemma c2_wE1b : forall (fl : Z) (x : byte) (s4v s5v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < fl < 2^47 -> ro_cells asegs m (Fr + 248) [C8 (wz fl)] -> rw_cells asegs m fl [C1 x] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem),
      ms = C2ST (wz C2_EPI) (wz C2_RA_DE) t0 t1 t2 a0 (wz fl) a2 a3 a4 a5 a6 a7 s4v s5v (wz C2_MAX) t3 t4 t5 t6 F fc m'
      /\ munch [(fl, fl + 1)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ rw_cells asegs m' fl [C1 (Z_to_bv 8 0)])
    (C2ST (wz C2_FAKE) (wz C2_RA_DE) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v (wz C2_MAX) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH LV0.
  intros until m. intros FL0 FLP FLC MI. unfold C2_RA_DE, C2_MAX, C2_FAKE, C2_EPI in *.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EFL : bv_unsigned (wz fl) = fl) by (apply unsigned_lit; lia).
  zhide.
  (* ld a1,248(s2); sb zero,0(a1); j epilogue *)
  lstep. ls. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| assumption].
Qed.

Lemma c2_wE2 : forall (x1 s4v s5v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  rw_cells asegs m (usp + -104) (c2_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) -> mem_inv asegs m ->
  evt asegs (fun ms => ret_st cra (wz usp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a0 fc m ms)
    (C2ST (wz C2_EPI) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v (wz C2_MAX) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PL0 PLH LV0.
  intros until m. intros FR MI. unfold c2_saved, C2_MAX, C2_EPI in *.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  zhide.
  lstep. do 13 lstep. lstep. lstep.
  apply evt_done. unfold ret_st. do 15 eexists. reflexivity.
Qed.

End Mid.

(** ** The wrapper compress2 (       ) *)

(** entry to the call of compress2_z: frame 32 (ra at wsp - 8, s0 at wsp - 16: s0 := the caller's destLen pointer,
    s1 := its shadow byte's address); the shadow check of destLen; the copy cl at wsp - 32, which is compress2_z's
    destLen and its entry sp *)
Lemma c2_wW0 : forall (wsp lo C PL0 NI n lv cl : Z) (ra gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk asegs m lo wsp -> lo <= wsp - 32 -> 0x7fff7f800000 <= lo -> wsp < 2^63 -> wsp mod 16 = 0 -> client_consts m -> mem_inv asegs m ->
  0 < PL0 -> PL0 + 8 < 2^47 -> PL0 mod 8 = 0 -> (PL0 + 8 <= wsp - 32 \/ wsp <= PL0) -> (shad PL0 + 1 <= wsp - 32 \/ wsp <= shad PL0) ->
  0 <= cl < 2^64 ->
  rw_cells asegs m PL0 [C8 (wz cl)] -> ro_cells asegs m (shad PL0) [C1 (Z_to_bv 8 0)] ->
  evt asegs (fun ms => exists (m1 : mem) (a5' : word),
      ms = entry_st (wz C2W_RA) (wz (wsp + -32)) gp tp t0 t1 t2 (wz PL0) (wz (shad PL0)) (wz C) (wz (wsp + -32)) (wz NI) (wz n) (wz lv) a5' a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc C2_Z m1
      /\ munch [(wsp - 32, wsp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (wsp + -32)
      /\ rw_cells asegs m1 (wsp + -32) [C8 (wz cl); C8 s1; C8 s0; C8 ra])
    (entry_st ra (wz wsp) gp tp t0 t1 t2 s0 s1 (wz C) (wz PL0) (wz NI) (wz n) (wz lv) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc C2W m).
Proof.
  intros until m. intros ST LO LOS SPH S16 CC MI PL0P PL0H PL08 APW AQW CL PLC PLS.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, C2W, C2W_RA, C2_Z, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *. unfold shad, SHB in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(wsp - 32, wsp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz wsp) = wsp) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz PL0) = PL0) by (apply unsigned_lit; lia).
  assert (E3P : PL0 ≫ 3 = PL0 / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  carve_frame 32%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 32 _ [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  (* add sp,-32; sd ra,24; sd s0,16; sd s1,8 *)
  do 4 lstep.
  (* auipc a5; ld a5 (GOT); ld s1,0(a5) (SHB); mv s0,a1; srl a1,a1,3; add s1,a1,s1 *)
  lstep. lstep. lstep. lstep. lstep. rewrite E3P. lstep.
  (* lbu a1,0(s1); bnez a1 *)
  lstep. lstep. if_false.
  (* ld a1,0(s0); sd a1,0(sp); mv a1,sp; jal compress2_z *)
  lstep. lstep.
  xsteps_to (symaddr Symbols.Asan.s_compress2_z)%Z.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** compress2_z's return to the wrapper's return: the copy written back to *destLen *)
Lemma c2_wW1 : forall (wsp PL0 : Z) (v0 : word) (x1 gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (c1 c0 cra : word) F fc (m : mem),
  0x7fff7f800000 <= wsp < 2^63 -> 0 < PL0 -> PL0 + 8 < 2^47 -> (PL0 + 8 <= wsp - 32 \/ wsp <= PL0) -> (PL0 + 8 <= shad PL0 \/ shad PL0 + 1 <= PL0) ->
  rw_cells asegs m (wsp + -32) [C8 v0; C8 c1; C8 c0; C8 cra] ->
  (exists v, rw_cells asegs m PL0 [C8 v]) -> ro_cells asegs m (shad PL0) [C1 (Z_to_bv 8 0)] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem),
      ret_st cra (wz wsp) gp tp c0 c1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 fc m' ms
      /\ munch [(PL0, PL0 + 8)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ rw_cells asegs m' PL0 [C8 v0])
    (MS (mkR x1 (wz (wsp + -32)) gp tp t0 t1 t2 (wz PL0) (wz (shad PL0)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz C2W_RA) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros WSP PL0P PL0H APW B8 FR (vl & PLC) PLS MI.
  unfold C2W_RA in *. unfold shad, SHB in *.
  pose proof (munch_refl [(PL0, PL0 + 8)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz (wsp + -32)) = wsp + -32) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz PL0) = PL0) by (apply unsigned_lit; lia).
  zhide.
  (* lbu a1,0(s1); bnez a1; ld a1,0(sp); sd a1,0(s0) *)
  lstep. lstep. if_false. lstep. lstep.
  (* ld ra; ld s0; ld s1; add sp,32; ret *)
  do 3 lstep. lstep. lstep.
  replace (wsp + -32 + 32) with wsp by lia.
  apply evt_done. eexists. split; [unfold ret_st; do 15 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; assumption.
Qed.
