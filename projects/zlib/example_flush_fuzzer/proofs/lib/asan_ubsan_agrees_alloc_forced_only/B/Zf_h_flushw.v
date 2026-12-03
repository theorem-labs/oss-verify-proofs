(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface I_lift X_atexit Zlib_iface Zh_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Import ListNotations.
Open Scope Z_scope.

Local Ltac sb_fix := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store
  end.
Local Ltac ls := lstep; try sb_fix.

Local Notation wz := (Z_to_bv 64).

Definition TF_Z : Z := 0x84c74.        (* test_flush *)
Definition TF_RA_SM : Z := 0x84ce8.    (* after __asan_stack_malloc_2 *)
Definition TF_RA_MS : Z := 0x84dcc.    (* after __asan_memset(&c_stream.zalloc, 0, 24) *)
Definition TF_RA_DI : Z := 0x84de4.    (* after deflateInit_ *)
Definition TF_RA_D1 : Z := 0x84e34.    (* after deflate(Z_FULL_FLUSH) *)
Definition TF_RA_D2 : Z := 0x84e70.    (* after deflate(Z_FINISH) *)
Definition TF_RA_DE : Z := 0x84e80.    (* after deflateEnd *)
Definition TF_EXIT : Z := 0x84f68.     (* the common exit; also fprintf's return *)
Definition TF_FAKE : Z := 0x85038.     (* the exit's fake-frame release *)
Definition TF_EPI : Z := 0x850a4.      (* the epilogue *)

(** flush 1.4 ASan data *)
Definition TF_ZVERSION : Z := 0x20f60. (* .str, ZLIB_VERSION *)
Definition TF_DATALEN : Z := 0x5f9cc0. (* the harness global dataLen *)
Definition TF_DATA : Z := 0x5f9ce0.    (* the harness global data *)
Definition TF_GOT_STDERR : Z := 0xbf250. (* the GOT slot holding &stderr *)
Definition TF_STDERR : Z := 0xbe4e8.   (* libc's stderr (a FILE * ) *)
Definition TF_FMT : Z := 0x20f80.      (* .str.1, "%s error: %d\n" *)
Definition TF_MSG_DI : Z := 0x20fa0.   (* .str.2, CHECK_ERR after deflateInit *)
Definition TF_MSG_D1 : Z := 0x20fc0.   (* .str.3, after deflate(Z_FULL_FLUSH) *)
Definition TF_MSG_D2 : Z := 0x20fe0.   (* .str.4, after deflate(Z_FINISH) *)
Definition TF_MSG_DE : Z := 0x21000.   (* .str.5, after deflateEnd *)

Lemma tf_wint_unsigned : forall rc, - 2^63 <= rc < 2^63 -> bv_unsigned (wint rc) = rc mod 2^64.
Proof. intros rc H. unfold wint. apply unsigned_lit. pose proof (Z.mod_pos_bound rc (2^64) ltac:(lia)). lia. Qed.
Lemma tf_wint_nz : forall rc, - 2^63 <= rc < 2^63 -> rc <> 0 -> rc mod 2^64 <> 0.
Proof. intros rc H H0 E. apply H0. change (2^63) with 9223372036854775808 in H. change (2^64) with 18446744073709551616 in E. Z.div_mod_to_equations. lia. Qed.
Lemma tf_rc2 : forall rc, - 2^31 <= rc < 2^31 -> rc <> 0 -> rc <> 1 -> 2 <= rc mod 2^64.
Proof. intros rc H H0 H1. change (2^31) with 2147483648 in H. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia. Qed.

(* B: s11 is saved too (24(sp)), below s10 *)
Definition tf_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition tf_sh0 : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

(** entry to __asan_stack_malloc_2(192): the 128-byte frame (sp 32-aligned), s3 := comprLen, s4 := compr,
    s8 := the shadow base; usp mod 32 = 0 *)
Lemma tf_wA0 : forall (usp lo C CL : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 128 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' : word) (j1 j2 : list byte),
      ms = entry_st (wz TF_RA_SM) (wz (usp + -128)) gp tp t0 t1 t2 (wz usp) (wz (usp + -128))
             (wz 192) a1' (wz 1) a3 a4 a5 a6 a7 s2 (wz CL) (wz C) s5 s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 2) m1
      /\ munch [(usp - 128, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -128)
      /\ rw_cells bsegs m1 (usp + -128) ([C8 (wz 0); CB 8 j1; CB 8 j2] ++ tf_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz C) (wz CL) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc TF_Z m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, TF_Z, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, tf_saved, TF_RA_SM in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 128, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 128%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 128 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 16 lstep. (* B: + sd s11,24(sp) *)
  lstep. rewrite (land_m32 (usp + -128)) by lia. replace (32 * ((usp + -128) / 32)) with (usp + -128) by (Z.div_mod_to_equations; lia).
  (* mv s1,sp; mv s3,a1 *)
  lstep.
  lstep.
  (* auipc a1; auipc a2 *)
  lstep.
  lstep.
  (* ld a2 (GOT detect_uar); ld a1 (GOT shadow offset); lw a2 *)
  lstep.
  lstep.
  lstep.
  (* ld s8,0(a1): on flush's image the GOT cells lie within 64 KiB of __asan_shadow_memory_dynamic_address, so the
     load solver would try them (a 36 KB nat split, stack overflow): only G2 may stay *)
  clear G1 G3 G4.
  lstep.
  (* mv s4,a0; beqz a2 *)
  lstep.
  lstep. if_false.
  xsteps_to 0x41358%Z.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** the same, usp mod 32 = 16: the aligned sp is usp - 144 *)
Lemma tf_wA16 : forall (usp lo C CL : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 144 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' : word) (j0 j0' j1 j2 : list byte),
      ms = entry_st (wz TF_RA_SM) (wz (usp + -144)) gp tp t0 t1 t2 (wz usp) (wz (usp + -144))
             (wz 192) a1' (wz 1) a3 a4 a5 a6 a7 s2 (wz CL) (wz C) s5 s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 2) m1
      /\ munch [(usp - 144, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -144)
      /\ rw_cells bsegs m1 (usp + -144) ([CB 8 j0; CB 8 j0'; C8 (wz 0); CB 8 j1; CB 8 j2] ++ tf_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz C) (wz CL) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc TF_Z m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, TF_Z, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, tf_saved, TF_RA_SM in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 144, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 144%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 144 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 16 lstep. (* B: + sd s11,24(sp) *)
  lstep. rewrite (land_m32 (usp + -128)) by lia. replace (32 * ((usp + -128) / 32)) with (usp + -144) by (Z.div_mod_to_equations; lia).
  (* mv s1,sp; mv s3,a1; auipc a1; auipc a2; ld a2; ld a1; lw a2 *)
  do 7 lstep.
  (* ld s8,0(a1): only G2 may stay (see tf_wA0) *)
  clear G1 G3 G4.
  lstep.
  (* mv s4,a0; beqz a2 *)
  lstep.
  lstep. if_false.
  xsteps_to 0x41358%Z.
  apply evt_done. do 6 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** from the stack malloc's return to __asan_memset(&c_stream.zalloc, 0, 24): the frame header, the shadow,
    dataLen into s9, the fake frame in the slot spa+24 *)
Lemma tf_wB : forall (usp spa Fr C CL DL : Z) (jh js jc : list byte)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0x61c000 <= Fr -> Fr mod 64 = 0 -> (Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 256 < 2^47 -> 0x7fff7f800000 <= spa < 2^63 ->
  0 <= usp < 2^63 -> Fr + 256 <= spa -> 0 <= DL < 2^64 ->
  rw_cells bsegs m Fr [CB 24 jh] -> rw_cells bsegs m (shad Fr) [CB 24 js] -> rw_cells bsegs m (spa + 16) [CB 8 jc] ->
  rw_cells bsegs m TF_DATALEN [C8 (wz DL)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (a3' a4' h0 h1 h2 : word),
      ms = entry_st (wz TF_RA_MS) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz (Fr + 96)) (wz 0) (wz 24) a3' a4' a5 a6 a7
             (wz Fr) (wz CL) (wz C) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) (wz DL) s10 s11 t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(Fr, Fr + 24); (shad Fr, shad Fr + 24); (spa + 16, spa + 24)] m m'
      /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' Fr [C8 h0; C8 h1; C8 h2] /\ rw_cells bsegs m' (shad Fr) tf_sh0
      /\ rw_cells bsegs m' (spa + 16) [C8 (wz Fr)])
    (MS (mkR (wz TF_RA_SM) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz Fr) a1 a2 a3 a4 a5 a6 a7
             s2 (wz CL) (wz C) s5 s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6) F (ret_pc (wz TF_RA_SM)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros F0 F64 FSEG FH SPA USP SEPS DL0 HDR SHF SLOTC DLC MI.
  unfold e_asan_memset, tf_sh0, TF_RA_SM, TF_RA_MS, TF_DATALEN in *.
  unfold shad, SHB in *.
  pose proof (munch_refl [(Fr, Fr + 24); (Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 24); (spa + 16, spa + 24)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x84ce8)) with (wz 0x84ce8) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  assert (E3 : Fr ≫ 3 = Fr / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 32 <= spa) by (Z.div_mod_to_equations; lia).
  assert (SEPD : 6252808 <= Fr / 8 + 2147450880) by (Z.div_mod_to_equations; lia).
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HDR; [| reflexivity]. cbn [mk_CB_cells app] in HDR.
  zhide.
  (* mv s2,a0; j; mv s7,s2; bnez s2 *)
  lstep. lstep. lstep. lstep. if_true.
  (* lui a0; auipc a1; auipc a2; srl s6,s7,3 *)
  lstep. lstep. lstep. lstep. rewrite E3.
  (* li a3,-15; li a4,-13; addw a0; add a1; add a2; add s6,s6,s8 *)
  lstep. lstep. lstep. lstep. lstep. lstep.
  (* sd a0,0(s7); sd a1,8(s7); sd a2,16(s7) *)
  lstep. lstep. lstep.
  (* sb f1 x4; sb f3 20..23; sb 0 16,17; sb f3 18,19; sb 0 4..15 *)
  ls. ls. ls. ls.
  ls. ls. ls. ls. ls. ls. ls. ls.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  (* auipc a0; ld s9,dataLen; sd s7,16(s1) [B: 16, not 24]; add s5,s7,32; add a0,s7,96; li a2,24; li a1,0; jal __asan_memset *)
  xsteps_to 0x55cbc%Z.
  apply evt_done. do 6 eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450904) with (Fr / 8 + 2147450880 + 24) by lia; exact MU|].
  split; [exact WM|]. split; [assumption|]. split; [eassumption|]. split; assumption.
Qed.

Section Mid.
Variables (usp spa Fr C CL : Z) (gp tp : word).
Hypothesis F0 : 0x61c000 <= Fr.
Hypothesis F64 : Fr mod 64 = 0.
Hypothesis FSEG : Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr.
Hypothesis FH : Fr + 256 < 2^47.
Hypothesis SPA : 0x7fff7f800000 <= spa < 2^63.
Hypothesis USP : 0 <= usp < 2^63.
Hypothesis SEPS : Fr + 256 <= spa.
Hypothesis C0 : 0 <= C < 2^64.
Hypothesis CL0 : 0 < CL.
Hypothesis CLH : CL + 8 <= 2^47.

(* test_flush's registers from memset's return on: s0 = usp, s1 = spa, s2 = s7 = Fr (the fake frame), s3 = comprLen,
   s4 = compr, s5 = &c_stream = Fr + 32, s6 = shad Fr, s8 = SHB; s9 = dataLen (then dataLen - 3), s10 = shad comprLen *)
Notation TFST pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m :=
  (MS (mkR x1 (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) a0 a1 a2 a3 a4 a5 a6 a7
           (wz Fr) (wz CL) (wz C) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) s9v s10v s11v t3 t4 t5 t6) F pc fc None m (seg_rom bsegs)).

(** memset's return to deflateInit_(&c_stream, Z_DEFAULT_COMPRESSION, ZLIB_VERSION, 112) *)
Lemma tf_wC : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => exists a1' : word,
      ms = TFST (wz e_deflateInit_) (wz TF_RA_DI) t0 t1 t2 (wz (Fr + 32)) a1' (wz TF_ZVERSION) (wz ZS_SIZEOF) a4 a5 a6 a7
                s9v s10v s11v t3 t4 t5 t6 F fc m
      /\ a1' = wint (-1))
    (TFST (ret_pc (wz TF_RA_MS)) (wz TF_RA_MS) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 CL0 CLH.
  intros. unfold e_deflateInit_, TF_ZVERSION, ZS_SIZEOF, TF_RA_MS, TF_RA_DI.
  replace (ret_pc (wz 0x84dcc)) with (wz 0x84dcc) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  xsteps_to 0x856ec%Z. apply evt_done. eexists. split; [reflexivity | apply bv_eq; vm_compute; reflexivity].
Qed.

(** deflateInit_'s return, Z_OK: next_in := data, avail_in := 3, next_out := compr, avail_out := *comprLen,
    s10 := shad comprLen; to deflate(&c_stream, Z_FULL_FLUSH) *)
Lemma tf_wD : forall (D cl : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= D < 2^64 -> 0 <= cl < 2^64 -> CL mod 8 = 0 ->
  (CL + 8 <= Fr + 32 \/ Fr + 80 <= CL) -> (shad CL + 1 <= Fr + 32 \/ Fr + 80 <= shad CL) ->
  rw_cells bsegs m (Fr + 32) (zs_pub ni ai ti no ao to p1 p2) -> rw_cells bsegs m TF_DATA [C8 (wz D)] ->
  rw_cells bsegs m CL [C8 (wz cl)] -> ro_cells bsegs m (shad CL) [C1 (Z_to_bv 8 0)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = TFST (wz e_deflate) (wz TF_RA_D1) t0 t1 t2 (wz (Fr + 32)) (wz 3) a2 a3 a4 a5 a6 a7 s9v (wz (shad CL)) (wz 3) t3 t4 t5 t6 F fc m'
      /\ munch [(Fr + 32, Fr + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (Fr + 32) (zs_pub D 3 ti C cl to p1 p2))
    (TFST (ret_pc (wz TF_RA_DI)) (wz TF_RA_DI) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 CL0 CLH.
  intros until m. intros D0 CLV CL8 APF AQF PUB DC CLC CLS MI. unfold zs_pub, TF_RA_DI, TF_RA_D1, TF_DATA, e_deflate in *.
  unfold shad, SHB in *.
  pose proof (munch_refl [(Fr + 32, Fr + 80)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x84de4)) with (wz 0x84de4) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUC : bv_unsigned (wz C) = C) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz CL) = CL) by (apply unsigned_lit; lia).
  assert (E3P : CL ≫ 3 = CL / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  zhide.
  assert (EA7 : Z.land CL 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact CL8).
  (* bnez a0 *)
  lstep. if_false.
  (* auipc a0; ld a0,data; li a1,3 *)
  lstep. lstep. lstep.
  (* sd a0,0(s5); sw a1,8(s5); sd s4,24(s5) *)
  lstep. lstep. lstep.
  (* B, UBSan on comprLen: beqz s3 (null); and a0,s3,7; bnez a0 (alignment) *)
  lstep. if_false.
  lstep. rewrite ?EA7. lstep. if_false.
  (* srl s10,s3,3; add s10,s10,s8 *)
  lstep. rewrite E3P. lstep.
  (* lbu a0,0(s10); bnez a0 *)
  lstep. lstep. if_false.
  (* ld a0,0(s3); sw a0,32(s5); li a1,3; li s11,3 [B]; mv a0,s5; jal deflate *)
  xsteps_to 0x879c4%Z.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; assumption.
Qed.

(** deflate(Z_FULL_FLUSH)'s Z_OK return: compr[3]++ (after its shadow check), avail_in := dataLen - 3,
    s9 := dataLen - 3; to deflate(&c_stream, Z_FINISH) *)
Lemma tf_wE : forall (DL xv : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= DL < 2^64 -> 0 <= xv < 256 -> C + 4 < 2^47 -> 0 < C ->
  (C + 4 <= Fr + 32 \/ Fr + 80 <= C + 3) ->
  rw_cells bsegs m (Fr + 32) (zs_pub ni ai ti no ao to p1 p2) ->
  rw_cells bsegs m (C + 3) [C1 (Z_to_bv 8 xv)] -> ro_cells bsegs m (shad (C + 3)) [C1 (Z_to_bv 8 0)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = TFST (wz e_deflate) (wz TF_RA_D2) t0 t1 t2 (wz (Fr + 32)) (wz 4) a2 a3 a4 a5 a6 a7 (wz (DL - 3)) s10v (wz 3) t3 t4 t5 t6 F fc m'
      /\ munch [(Fr + 32, Fr + 80); (C + 3, C + 4)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (Fr + 32) (zs_pub ni (DL - 3) ti no ao to p1 p2)
      /\ rw_cells bsegs m' (C + 3) [C1 (Z_to_bv 8 (xv + 1))])
    (TFST (ret_pc (wz TF_RA_D1)) (wz TF_RA_D1) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz DL) s10v (wz 3) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 CL0 CLH.
  intros until m. intros DL0 XV CH CP APC PUB CX CXS MI. unfold zs_pub, TF_RA_D1, TF_RA_D2, e_deflate in *.
  unfold shad, SHB in *.
  pose proof (munch_refl [(Fr + 32, Fr + 80); (C + 3, C + 4)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x84e34)) with (wz 0x84e34) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUC : bv_unsigned (wz C) = C) by (apply unsigned_lit; lia).
  assert (EUD : bv_unsigned (wz DL) = DL) by (apply unsigned_lit; lia).
  assert (EUX : bv_unsigned (Z_to_bv 8 xv) = xv).
  { rewrite Z_to_bv_small; [reflexivity|]. unfold bv_modulus. cbn. lia. }
  assert (E3C : (C + 3) ≫ 3 = (C + 3) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (EUC3 : bv_unsigned (wz (C + 3)) = C + 3) by (apply unsigned_lit; lia).
  zhide.
  (* bnez a0 *)
  lstep. if_false.
  (* add a0,s4,3; bgeu s11,a0 [B, UBSan: compr + 3 does not wrap]; srl a1,a0,3; add a1,a1,s8; lb a1,0(a1); bnez a1 *)
  lstep. lstep. if_false. lstep. try rewrite E3C. lstep. lstep. lstep. if_false.
  (* lbu a1,0(a0); add s9,s9,-3; add a1,a1,1; sb a1,0(a0) *)
  lstep. lstep. lstep. ls.
  (* sw s9,8(s5); li a1,4; mv a0,s5; jal deflate *)
  xsteps_to 0x879c4%Z.
  rewrite EUX in *.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; assumption.
Qed.

(** deflate(Z_FINISH)'s return, rc in {Z_OK, Z_STREAM_END}: to deflateEnd(&c_stream) *)
Lemma tf_wF : forall (rc : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  rc = 0 \/ rc = 1 ->
  evt bsegs (fun ms => ms = TFST (wz e_deflateEnd) (wz TF_RA_DE) t0 t1 t2 (wz (Fr + 32)) (wz 2) a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m)
    (TFST (ret_pc (wz TF_RA_D2)) (wz TF_RA_D2) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 CL0 CLH.
  intros until m. intros RC. unfold TF_RA_D2, TF_RA_DE, e_deflateEnd.
  replace (ret_pc (wz 0x84e70)) with (wz 0x84e70) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  destruct RC as [-> | ->].
  - change (wint 0) with (wz 0). xsteps_to 0x85fec%Z. apply evt_done. reflexivity.
  - change (wint 1) with (wz 1). xsteps_to 0x85fec%Z. apply evt_done. reflexivity.
Qed.

(** deflateEnd's Z_OK return: *comprLen := c_stream.total_out (after its shadow check); to the exit *)
Lemma tf_wG : forall (to : Z) (v : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= to < 2^64 ->
  (CL + 8 <= Fr + 72 \/ Fr + 80 <= CL) ->
  rw_cells bsegs m (Fr + 72) [C8 (wz to)] -> ro_cells bsegs m (shad CL) [C1 (Z_to_bv 8 0)] -> rw_cells bsegs m CL [C8 v] ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (a0' : word),
      ms = TFST (wz TF_EXIT) (wz TF_RA_DE) t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7 s9v (wz (shad CL)) s11v t3 t4 t5 t6 F fc m'
      /\ munch [(CL, CL + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' CL [C8 (wz to)])
    (TFST (ret_pc (wz TF_RA_DE)) (wz TF_RA_DE) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s9v (wz (shad CL)) s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 CL0 CLH.
  intros until m. intros TO APT TOC CLS CLC MI. unfold TF_RA_DE, TF_EXIT in *.
  unfold shad, SHB in *.
  pose proof (munch_refl [(CL, CL + 8)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x84e80)) with (wz 0x84e80) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz CL) = CL) by (apply unsigned_lit; lia).
  zhide.
  (* bnez a0; lbu a0,0(s10); bnez a0; ld a0,40(s5); sd a0,0(s3); j exit *)
  lstep. if_false. lstep. lstep. if_false. lstep. lstep. lstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. assumption.
Qed.

(** the four CHECK_ERR blocks: rc <> Z_OK (after deflate(Z_FINISH): rc not in {Z_OK, Z_STREAM_END}) to
    fprintf(stderr, "%s error: %d\n", what, rc), returning to the exit *)
Lemma tf_wRDI : forall (rc : Z) (sf : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> rc <> 0 ->
  ro_cells bsegs m TF_STDERR [C8 sf] -> ro_cells bsegs m (shad TF_STDERR) [C1 (Z_to_bv 8 0)] ->
  ro_cells bsegs m TF_GOT_STDERR [C8 (wz TF_STDERR)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TFST (wz e_fprintf) (wz TF_EXIT) t0 t1 t2 sf (wz TF_FMT) (wz TF_MSG_DI) (wint rc) a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m)
    (TFST (ret_pc (wz TF_RA_DI)) (wz TF_RA_DI) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 CL0 CLH.
  intros until m. intros RC NZ0 SFC SFS GOT MI.
  unfold TF_RA_DI, TF_EXIT, TF_FMT, TF_MSG_DI, e_fprintf, TF_STDERR, TF_GOT_STDERR, shad, SHB in *.
  change (779496 / 8 + 2147450880) with 2147548317 in SFS.
  pose proof (tf_wint_unsigned rc ltac:(lia)) as WU. pose proof (tf_wint_nz rc ltac:(lia) NZ0) as NZ.
  replace (ret_pc (wz 0x84de4)) with (wz 0x84de4) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zhide.
  lstep. if_cases KR; zify_cond KR; try (exfalso; clear - KR NZ WU; try unfold zal in *; try rewrite WU in KR; try change (2 ^ 64) with 18446744073709551616 in *; first [lia | (Z.div_mod_to_equations; lia)]).
  xsteps_to 0x4624c%Z. apply evt_done. reflexivity.
Qed.

Lemma tf_wRD1 : forall (rc : Z) (sf : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> rc <> 0 ->
  ro_cells bsegs m TF_STDERR [C8 sf] -> ro_cells bsegs m (shad TF_STDERR) [C1 (Z_to_bv 8 0)] ->
  ro_cells bsegs m TF_GOT_STDERR [C8 (wz TF_STDERR)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TFST (wz e_fprintf) (wz TF_EXIT) t0 t1 t2 sf (wz TF_FMT) (wz TF_MSG_D1) (wint rc) a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m)
    (TFST (ret_pc (wz TF_RA_D1)) (wz TF_RA_D1) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 CL0 CLH.
  intros until m. intros RC NZ0 SFC SFS GOT MI.
  unfold TF_RA_D1, TF_EXIT, TF_FMT, TF_MSG_D1, e_fprintf, TF_STDERR, TF_GOT_STDERR, shad, SHB in *.
  change (779496 / 8 + 2147450880) with 2147548317 in SFS.
  pose proof (tf_wint_unsigned rc ltac:(lia)) as WU. pose proof (tf_wint_nz rc ltac:(lia) NZ0) as NZ.
  replace (ret_pc (wz 0x84e34)) with (wz 0x84e34) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zhide.
  lstep. if_cases KR; zify_cond KR; try (exfalso; clear - KR NZ WU; try unfold zal in *; try rewrite WU in KR; try change (2 ^ 64) with 18446744073709551616 in *; first [lia | (Z.div_mod_to_equations; lia)]).
  xsteps_to 0x4624c%Z. apply evt_done. reflexivity.
Qed.

Lemma tf_wRD2 : forall (rc : Z) (sf : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> rc <> 0 -> rc <> 1 ->
  ro_cells bsegs m TF_STDERR [C8 sf] -> ro_cells bsegs m (shad TF_STDERR) [C1 (Z_to_bv 8 0)] ->
  ro_cells bsegs m TF_GOT_STDERR [C8 (wz TF_STDERR)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TFST (wz e_fprintf) (wz TF_EXIT) t0 t1 t2 sf (wz TF_FMT) (wz TF_MSG_D2) (wint rc) a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m)
    (TFST (ret_pc (wz TF_RA_D2)) (wz TF_RA_D2) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 CL0 CLH.
  intros until m. intros RC NZ0 NZ1 SFC SFS GOT MI.
  unfold TF_RA_D2, TF_EXIT, TF_FMT, TF_MSG_D2, e_fprintf, TF_STDERR, TF_GOT_STDERR, shad, SHB in *.
  change (779496 / 8 + 2147450880) with 2147548317 in SFS.
  pose proof (tf_wint_unsigned rc ltac:(lia)) as WU. pose proof (tf_rc2 rc ltac:(lia) NZ0 NZ1) as NZ.
  replace (ret_pc (wz 0x84e70)) with (wz 0x84e70) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zhide.
  (* li a1,2; bgeu a0,a1 *)
  lstep. lstep. if_cases KR; zify_cond KR;
  try (exfalso; clear - KR NZ WU; try unfold zal in *; try rewrite WU in KR; try change (2 ^ 64) with 18446744073709551616 in *; first [lia | (Z.div_mod_to_equations; lia)]).
  xsteps_to 0x4624c%Z. apply evt_done. reflexivity.
Qed.

Lemma tf_wRDE : forall (rc : Z) (sf : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> rc <> 0 ->
  ro_cells bsegs m TF_STDERR [C8 sf] -> ro_cells bsegs m (shad TF_STDERR) [C1 (Z_to_bv 8 0)] ->
  ro_cells bsegs m TF_GOT_STDERR [C8 (wz TF_STDERR)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TFST (wz e_fprintf) (wz TF_EXIT) t0 t1 t2 sf (wz TF_FMT) (wz TF_MSG_DE) (wint rc) a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m)
    (TFST (ret_pc (wz TF_RA_DE)) (wz TF_RA_DE) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 CL0 CLH.
  intros until m. intros RC NZ0 SFC SFS GOT MI.
  unfold TF_RA_DE, TF_EXIT, TF_FMT, TF_MSG_DE, e_fprintf, TF_STDERR, TF_GOT_STDERR, shad, SHB in *.
  change (779496 / 8 + 2147450880) with 2147548317 in SFS.
  pose proof (tf_wint_unsigned rc ltac:(lia)) as WU. pose proof (tf_wint_nz rc ltac:(lia) NZ0) as NZ.
  replace (ret_pc (wz 0x84e80)) with (wz 0x84e80) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zhide.
  lstep. if_cases KR; zify_cond KR; try (exfalso; clear - KR NZ WU; try unfold zal in *; try rewrite WU in KR; try change (2 ^ 64) with 18446744073709551616 in *; first [lia | (Z.div_mod_to_equations; lia)]).
  xsteps_to 0x4624c%Z. apply evt_done. reflexivity.
Qed.

(** the exit: c_stream's scope poison (f8 x14), the frame magic retired, the fake frame's shadow f5 x32; to the
    fake-frame release *)
Lemma tf_wX1 : forall (cs : list cell) (js2 : list byte) (h0 : word) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  cs = tf_sh0 -> rw_cells bsegs m (shad Fr) cs -> rw_cells bsegs m (shad Fr + 24) [CB 8 js2] -> rw_cells bsegs m Fr [C8 h0] ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (a0' : word),
      ms = TFST (wz TF_FAKE) x1 t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m'
      /\ munch [(shad Fr, shad Fr + 32); (Fr, Fr + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (TFST (wz TF_EXIT) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 CL0 CLH.
  intros until m. intros -> SHF SHF2 HDR MI.
  unfold shad, SHB, tf_sh0, TF_EXIT, TF_FAKE in *. replace (Fr / 8 + 2147450880 + 24) with (Fr / 8 + 2147450904) in SHF2 by lia.
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 32); (Fr, Fr + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  zhide.
  (* li a0,-8; sb x14 *)
  lstep.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  (* lui; addw; sd a0,0(s7); beqz s2; li a0,-11 *)
  lstep. lstep. lstep. lstep. if_false. lstep.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450912) with (Fr / 8 + 2147450880 + 32) by lia; exact MU|]. split; [exact WM| assumption].
Qed.

(** the fake-frame release: *(Fr + 248) := 0 at the byte it points to; to the epilogue *)
Lemma tf_wX2 : forall (fl : Z) (x : byte) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < fl < 2^47 -> ro_cells bsegs m (Fr + 248) [C8 (wz fl)] -> rw_cells bsegs m fl [C1 x] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = TFST (wz TF_EPI) x1 t0 t1 t2 (wz fl) a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m'
      /\ munch [(fl, fl + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' fl [C1 (Z_to_bv 8 0)])
    (TFST (wz TF_FAKE) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 CL0 CLH.
  intros until m. intros FL0 FLP FLC MI. unfold TF_FAKE, TF_EPI in *.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EFL : bv_unsigned (wz fl) = fl) by (apply unsigned_lit; lia).
  zhide.
  (* ld a0,248(s2); sb zero,0(a0); j epilogue *)
  lstep. ls. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| assumption].
Qed.

(** the epilogue: return 0, the saved registers restored, sp := usp *)
Lemma tf_wX3 : forall (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  rw_cells bsegs m (usp + -104) (tf_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) -> mem_inv bsegs m ->
  evt bsegs (fun ms => ret_st cra (wz usp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m ms)
    (TFST (wz TF_EPI) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v s10v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 CL0 CLH.
  intros until m. intros FR MI. unfold tf_saved, TF_EPI in *.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  zhide.
  (* li a0,0; add sp,s0,-128; ld ra .. s10 (12); ld s11 [B]; add sp,sp,128; ret *)
  lstep. lstep. do 13 lstep. lstep. lstep.
  try replace (usp + -128 + 128) with usp by lia.
  apply evt_done. unfold ret_st. repeat eexists; try reflexivity.
Qed.

End Mid.
