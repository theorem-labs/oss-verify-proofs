(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA21.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA21.v from live:BOBB/Z_trbtA21.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 6f3d5a04e9f3608e1709bb15a4266574 *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA11.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA18.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA19.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA20.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.

Local Notation wz := (Z_to_bv 64).

Definition BT_FLAG : Z := 0x9baa0.
Definition BT_EPI : Z := 0x9badc.

Section REL.
Variable L : dlay.
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.

Lemma btA_rel1 : forall (T Fr mc stp : Z) (js j352 : list byte) (h1 h2 : word)
    (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells bosegs m (Z.shiftr Fr 3 + SHB) (btF_sh1 js) -> rw_cells bosegs m Fr [C8 (wz 0x41b58ab3); C8 h1; C8 h2] ->
  rw_cells bosegs m (bv_unsigned x9) (btB_slots L T Fr stp mc j352) -> mem_inv bosegs m ->
  0 < Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 -> 0xc3928 <= Z.shiftr Fr 3 + SHB -> (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> Fr + 128 <= bv_unsigned x9 -> Z.shiftr Fr 3 + SHB + 16 <= bv_unsigned x9 -> 0 < dl_As L ->
  evt bosegs (fun ms' => exists x10' m',
      ms' = MS (mkR x1 x9 gp tp x5 x6 x7 x8 x9 x10' (wz Fr) x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (dl_As L + 2976)) x22 x23 x24 x25 x26 (wz SHB) (wz (Z.shiftr Fr 3 + SHB)) x29 x30 x31)
               F (wz BT_FLAG) fc None m' (seg_rom bosegs)
      /\ munch [(Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (Fr, Fr + 8)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
      /\ rw_cells bosegs m' (bv_unsigned x9) (btB_slots L T Fr stp mc j352))
    (MS (mkR x1 x9 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (dl_As L + 2976)) x22 x23 x24 x25 x26 (wz SHB) (wz (Z.shiftr Fr 3 + SHB)) x29 x30 x31)
        F (wz GC_EXIT) fc None m (seg_rom bosegs)).
Proof.
  intros until m. intros SHF HDR SL MI F0 F64 FH SH0 SEPfs SP9 SPH SEPf9 SEPs9 Rs0.
  pose proof (munch_refl [(Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (Fr, Fr + 8)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  unfold btF_sh1 in SHF. unfold btB_slots, shl in SL. cbv zeta in SL. unfold GC_EXIT.
  zhide.
  zstep. sbz. sbz. sbz. sbz.
  zstep. zs2. zstep. zs.
  zstep. zstep. br_cases K; [exfalso; lia|].
  zstep. remember (Z.shiftr Fr 3 + SHB) as SF eqn:ESF. do 16 sbz. subst SF.
  apply evt_done. unfold BT_FLAG. exn_2. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
  unfold btB_slots, shl. cbv zeta. exact SL.
Qed.

Lemma btA_rel2 : forall (fl : Z) (x : byte) (T Fr : Z)
    (x1 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  ro_cells bosegs m (Fr + 120) [C8 (wz fl)] -> rw_cells bosegs m fl [C1 x] -> mem_inv bosegs m -> 0 < fl < 2^47 -> 0 < Fr -> Fr + 128 < 2^47 ->
  evt bosegs (fun ms' => exists m',
      ms' = MS (mkR x1 x9 gp tp x5 x6 x7 x8 x9 (wz fl) (wz Fr) x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (dl_As L + 2976)) x22 x23 x24 x25 x26 (wz SHB) (wz (Z.shiftr Fr 3 + SHB)) x29 x30 x31)
               F (wz BT_EPI) fc None m' (seg_rom bosegs)
      /\ munch [(fl, fl + 1)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m' /\ rw_cells bosegs m' fl [C1 (Z_to_bv 8 0)])
    (MS (mkR x1 x9 gp tp x5 x6 x7 x8 x9 x10 (wz Fr) x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (dl_As L + 2976)) x22 x23 x24 x25 x26 (wz SHB) (wz (Z.shiftr Fr 3 + SHB)) x29 x30 x31)
        F (wz BT_FLAG) fc None m (seg_rom bosegs)).
Proof.
  intros until m. intros FLP FLC MI FL0 F0 FH.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  unfold BT_FLAG.
  zhide.
  zstep. sbz. zstep.
  apply evt_done. unfold BT_EPI. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| assumption].
Qed.

Lemma btA_epi : forall (usp : Z) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (x1 x2 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells bosegs m (usp + -104) (btA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) -> mem_inv bosegs m -> 480 <= usp -> usp < 2^63 ->
  evt bosegs (fun ms' => ret_stF ra (wz usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x10 m ms')
    (MS (mkR x1 x2 gp tp x5 x6 x7 (wz usp) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz BT_EPI) fc None m (seg_rom bosegs)).
Proof.
  intros until m. intros SAV MI U0 UH. unfold btA_saved in SAV. unfold BT_EPI.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  zstep. do 13 zstep. zstep. zstep.
  apply evt_done. unfold ret_stF. exn_16. reflexivity.
Qed.
End REL.
