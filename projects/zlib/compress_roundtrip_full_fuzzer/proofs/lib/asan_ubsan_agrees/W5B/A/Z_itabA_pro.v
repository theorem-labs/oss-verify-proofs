(* [N4a]                     c14 W5B/A/Z_itabA_pro.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (0) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5b-carry P4 (          ): W5B/A/Z_itabA_pro.v from cmpb:B/Z_itabA_pro.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb e42f636c6c2e3fe5d7891c4677a20147 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Ltac sb_fix := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store
  end.
Ltac ls := lstep; try sb_fix.

Local Notation wz := (Z_to_bv 64).

Definition ZA_INFLATE_TABLE : Z := 0xa7c38.

Definition itA_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition itA_j14 (j : list byte) : list cell := mk_CB_cells [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat j.

Lemma itA_wA0 : forall (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : mem),
  stk bsegs m lo usp -> lo <= usp - 256 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j16 j17 j18 : list byte),
      ms = entry_st (wz 0xa7cbc) (wz (usp + -256)) gp tp t0 t1 t2 (wz usp) (wz (usp + -256))
             (wz 160) a1' a2' a3 a4 a5 a6 a7 s2 a4 (wz SHB) a5 a1 a0 s8 a2 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 2) m1
      /\ munch [(usp - 256, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -256)
      /\ rw_cells bsegs m1 (usp + -256) ([C8 (wz 0); CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; CB 8 j5; CB 8 j6; CB 8 j7; CB 8 j8; CB 8 j9; CB 8 j10; CB 8 j11; CB 8 j12; CB 8 j13; CB 8 j14; C8 a3; CB 8 j16; CB 8 j17; CB 8 j18]
                                        ++ itA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc ZA_INFLATE_TABLE m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, ZA_INFLATE_TABLE, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, itA_saved in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 256, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 256%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 256 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -256)) by lia. replace (32 * ((usp + -256) / 32)) with (usp + -256) by (Z.div_mod_to_equations; lia).
  do 6 lstep.
  do 4 xstep.

  clear G1 G3. xstep. clear G4.
  xsteps_to 0x4175c%Z.
  apply evt_done. do 20 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

Lemma itA_wA16 : forall (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : mem),
  stk bsegs m lo usp -> lo <= usp - 272 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (j0 j1 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j16 j17 j18 j19 j20 : list byte),
      ms = entry_st (wz 0xa7cbc) (wz (usp + -272)) gp tp t0 t1 t2 (wz usp) (wz (usp + -272))
             (wz 160) a1' a2' a3 a4 a5 a6 a7 s2 a4 (wz SHB) a5 a1 a0 s8 a2 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 2) m1
      /\ munch [(usp - 272, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -272)
      /\ rw_cells bsegs m1 (usp + -272) ([CB 8 j0; CB 8 j1; C8 (wz 0); CB 8 j3; CB 8 j4; CB 8 j5; CB 8 j6; CB 8 j7; CB 8 j8; CB 8 j9; CB 8 j10; CB 8 j11; CB 8 j12; CB 8 j13; CB 8 j14; C8 a3;
                                         CB 8 j16; CB 8 j17; CB 8 j18; CB 8 j19; CB 8 j20]
                                        ++ itA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc ZA_INFLATE_TABLE m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, ZA_INFLATE_TABLE, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, itA_saved in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 272, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 272%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 272 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -256)) by lia. replace (32 * ((usp + -256) / 32)) with (usp + -272) by (Z.div_mod_to_equations; lia).
  do 6 lstep.
  do 4 xstep.
  clear G1 G3. xstep. clear G4.
  xsteps_to 0x4175c%Z.
  apply evt_done. do 22 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

Definition itA_sh0 : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14));
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

Lemma itA_wB : forall (usp spa Fr : Z) (jh js jsl : list byte)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F (fc : fcsr0) (m : mem),
  0x5ff000 <= Fr -> Fr mod 64 = 0 -> (Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 256 < 2^47 -> 0x7fff7f800000 <= spa < 2^63 ->
  0 <= usp < 2^63 -> Fr + 256 <= spa ->
  rw_cells bsegs m Fr [CB 24 jh] -> rw_cells bsegs m (shad Fr) [CB 32 js] -> rw_cells bsegs m (spa + 144) [CB 8 jsl] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (h0 h1 h2 : word) (js2 : list byte),
      ms = entry_st (wz 0xa7d94) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz (Fr + 32)) (wz 0) (wz 32) a3 a4 a5 a6 a7
             (wz Fr) s3 (wz SHB) s5 s6 s7 (wz (Fr + 32)) s9 (wz (shad Fr)) (wz Fr) t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(Fr, Fr + 24); (shad Fr, shad Fr + 20); (spa + 144, spa + 152)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' Fr [C8 h0; C8 h1; C8 h2] /\ rw_cells bsegs m' (shad Fr) (itA_sh0 ++ [CB 12 js2]) /\ rw_cells bsegs m' (spa + 144) [C8 (wz Fr)])
    (MS (mkR (wz 0xa7cbc) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz Fr) a1 a2 a3 a4 a5 a6 a7
             s2 s3 (wz SHB) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc (wz 0xa7cbc)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros F0 F64 FSEG FH SPA USP SEPS HDR SHF SLOT MI.
  unfold entry_st, e_asan_memset, itA_sh0 in *.
  unfold shad, SHB in *.
  pose proof (munch_refl [(Fr, Fr + 24); (Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 20); (spa + 144, spa + 152)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  (* [B14]                       (          's method at B): the internal return pcs of the changed inflate_table move
     with the function, +0x760 in the prologue (stack-malloc return         ->        , memset return         ->        ;
     objdump of both B binaries); the entry ZA_INFLATE_TABLE         and the callees         /         were already 1.4 *)
  replace (ret_pc (wz 0xa7cbc)) with (wz 0xa7cbc) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (E3 : Fr ≫ 3 = Fr / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 32 <= spa) by (Z.div_mod_to_equations; lia).
  assert (SEPD : 6267208 <= Fr / 8 + 2147450880) by (Z.div_mod_to_equations; lia).
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HDR; [| reflexivity]. cbn [mk_CB_cells app] in HDR.
  apply (rw_cells_split_CB bsegs _ _ [] 32 _ [] [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 12]%nat) in SHF; [| reflexivity]. cbn [mk_CB_cells app] in SHF.
  zhide.
  lstep. lstep. lstep. if_true.
  lstep. lstep. lstep. lstep. lstep. lstep. rewrite E3. lstep. lstep. lstep.
  lstep. lstep. lstep.
  lstep. lstep.
  ls. ls. ls. ls. lstep. ls. ls. ls. ls. lstep. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  lstep. lstep. lstep.
  xsteps_to 0x56a3c%Z.
  apply evt_done. do 5 eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450900) with (Fr / 8 + 2147450880 + 20) by lia; exact MU|].
  split; [exact WM|]. split; [assumption|]. split; [eassumption|]. split; [cbn [app]; eassumption| assumption].
Qed.
