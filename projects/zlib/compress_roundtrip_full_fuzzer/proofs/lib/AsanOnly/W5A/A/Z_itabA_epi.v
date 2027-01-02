(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, NO register permutation (inflate_fast frames), the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* w5a-carry (            ): A/Z_itabA_epi.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta a27edd7269c2ee6c48c750f69448fb13 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_itabA_pro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

Definition ITE (usp spa Fr : Z) (gp tp : word) (pc : word) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR x1 (wz spa) gp tp x5 x6 x7 (wz usp) (wz spa) x10 x11 x12 x13 x14 x15 x16 x17 (wz Fr) x19 x20 x21 x22 x23 x24 x25 (wz (shad Fr)) (wz Fr) x28 x29 x30 x31)
     F pc fc None m (seg_rom asegs).

Definition itA_shF : list cell :=
  [C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11));
   C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11));
   C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11));
   C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11))].

Section Epi.
Variables (usp spa Fr : Z) (gp tp : word).
Hypothesis F0 : 0x5fc000 <= Fr.
Hypothesis F64 : Fr mod 64 = 0.
Hypothesis FSEG : Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr.
Hypothesis FH : Fr + 256 < 2^47.
Hypothesis SPA : 0x7fff7f800000 <= spa < 2^63.
Hypothesis USP : 224 <= usp < 2^63.
Hypothesis SEPS : Fr + 256 <= spa.

Lemma itE_1a : forall (js2 : list byte) (h0 : word) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  rw_cells asegs m (shad Fr) (itA_sh0 ++ [CB 12 js2]) -> rw_cells asegs m Fr [C8 h0] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (x11' : word),
      ms = ITE usp spa Fr gp tp (wz 0xa5f20) x1 x5 x6 x7 x10 x11' x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 F fc m'
      /\ munch [(shad Fr, shad Fr + 32); (Fr, Fr + 8)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ rw_cells asegs m' (shad Fr) itA_shF)
    (ITE usp spa Fr gp tp (wz 0xa5e68) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS.
  intros until m. intros SHF HDR MI. unfold ITE, itA_sh0, itA_shF in *.
  apply (rw_cells_split_CB asegs _ _ _ 12 _ [] [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1]%nat) in SHF; [| reflexivity]. cbn [mk_CB_cells app] in SHF.
  unfold shad, SHB in *.
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 32); (Fr, Fr + 8)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  zhide.
  lstep. ls. ls. ls. ls. ls. ls. ls. ls.
  lstep. lstep. lstep. lstep. if_false. lstep.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450912) with (Fr / 8 + 2147450880 + 32) by lia; exact MU|]. split; [exact WM|]. split; [assumption| assumption].
Qed.

Lemma itE_1b : forall (fl : Z) (x : byte) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  0 < fl < 2^47 -> ro_cells asegs m (Fr + 248) [C8 (wz fl)] -> rw_cells asegs m fl [C1 x] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem),
      ms = ITE usp spa Fr gp tp (wz 0xa5f7c) x1 x5 x6 x7 x10 (wz fl) x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 F fc m'
      /\ munch [(fl, fl + 1)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ rw_cells asegs m' fl [C1 (Z_to_bv 8 0)])
    (ITE usp spa Fr gp tp (wz 0xa5f20) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS.
  intros until m. intros FL0 FLP FLC MI. unfold ITE in *.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EFL : bv_unsigned (wz fl) = fl) by (apply unsigned_lit; lia).
  zhide.
  lstep. ls. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| assumption].
Qed.

Lemma itE_2 : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word)
    (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) F (fc : fcsr0) (m : mem),
  rw_cells asegs m (usp + -104) (itA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) -> mem_inv asegs m ->
  evt asegs (fun ms => ret_stF ra (wz usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x10 m ms)
    (ITE usp spa Fr gp tp (wz 0xa5f7c) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS.
  intros until m. intros FR MI. unfold ITE, itA_saved in *.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  zhide.
  lstep. do 13 lstep. lstep. lstep.
  apply evt_done. unfold ret_stF. do 16 eexists. reflexivity.
Qed.
End Epi.
