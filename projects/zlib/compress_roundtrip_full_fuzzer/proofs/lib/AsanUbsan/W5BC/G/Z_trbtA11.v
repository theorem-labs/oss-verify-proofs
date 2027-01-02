(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA11.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA11.v from live:BOBB/Z_trbtA11.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb c733117202a991408dff782960abdecc *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.TreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.BuildTreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefBuildTree1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefBuildTree3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.GenBitlenModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trcbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trcbA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtSymsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.

Definition BT_PRO2 : Z := 0x9a318.

Definition btF_sh0 (js : list byte) : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-8));
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); CB 4 js].
Definition btF_hdr : list cell := [C8 (wz 0x41b58ab3); C8 (wz (symaddr (RtSymsB.sec_rodata + 0xa269))); C8 (wz 0x9a200)].

Ltac sbz := zstep; try (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store end).

Section PROB.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma bt_proB1 : forall (Fr dsc : Z) (jh js js4 j176 j184 : list byte)
    (x1 sp x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells bosegs m Fr [CB 24 jh] -> rw_cells bosegs m (Z.shiftr Fr 3 + SHB) [CB 12 js; CB 4 js4] -> rw_cells bosegs m (bv_unsigned x9 + 176) [CB 8 j176; CB 8 j184] ->
  mem_inv bosegs m ->
  (forall m', munch [(Fr, Fr + 24); (Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (bv_unsigned x9 + 176, bv_unsigned x9 + 192)] m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  0 < Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 -> Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr ->
  dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L -> Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> bv_unsigned x9 mod 8 = 0 -> Fr + 128 <= bv_unsigned x9 -> Z.shiftr Fr 3 + SHB + 16 <= bv_unsigned x9 ->
  dl_As L + 2904 <= dsc -> dsc + 24 <= dl_As L + 2976 -> dsc mod 8 = 0 ->
  evt bosegs (fun ms' => exists x10' x11' x12' m',
      ms' = MS (mkR x1 sp gp tp x5 x6 x7 x8 x9 x10' x11' x12' (wz (Z.shiftr Fr 3 + SHB)) (wz Fr) x15 x16 x17 (wz dsc) x19 x20 x21 x22 x23 x24 x25 x26
                    (wz SHB) x28 x29 x30 x31) F (wz BT_PRO2) fc None m' (seg_rom bosegs)
      /\ munch [(Fr, Fr + 24); (Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (bv_unsigned x9 + 176, bv_unsigned x9 + 192)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
      /\ rw_cells bosegs m' Fr btF_hdr /\ rw_cells bosegs m' (Z.shiftr Fr 3 + SHB) (btF_sh0 js4) /\ rw_cells bosegs m' (bv_unsigned x9 + 176) [C8 (wz Fr); C8 (wz (Z.shiftr Fr 3 + SHB))])
    (MS (mkR x1 sp gp tp x5 x6 x7 x8 x9 (wz Fr) x11 x12 x13 x14 x15 x16 x17 (wz dsc) x19 x20 x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31) F (wz BT_RETSM) fc None m (seg_rom bosegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros HDR SHF S176 MI AM F0 F64 FH SEPfs SEPsA SEPfA SP9 SPH SP8 SEPf9 SEPs9 D1 D2 D8. unfold BT_RETSM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (munch_refl [(Fr, Fr + 24); (Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (bv_unsigned x9 + 176, bv_unsigned x9 + 192)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  apply (rw_cells_split_CB bosegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HDR; [| reflexivity]. cbn [mk_CB_cells app] in HDR.

  zstep. try reg_as (Fr + 0) Fr. zstep. br_cases K; [|exfalso; lia].
  zs.
  zstep. zstep. zstep. zstep. zs2. zstep. zstep.
  zs. zs. zs.
  zstep. zstep.

  remember (Z.shiftr Fr 3 + SHB) as SF eqn:ESF.
  sbz. sbz. sbz. sbz. zstep. sbz. sbz. sbz. sbz. zstep. sbz. sbz. sbz.
  zs. sbz.
  subst SF.
  apply evt_done. unfold BT_PRO2, btF_hdr, btF_sh0. exn_4.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_cells HDR|]. split; [close_cells SHF| close_cells S176].
Qed.

Lemma bt_proB2 : forall (Fr dsc sda T mc0 stp xp xb E ml : Z) (hh pad j216 j288 j296 j304 j312 j368 : list byte) (hl0 hm0 : word)
    (x1 sp x5 x6 x7 x8 x9 x10 x11 x12 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells bosegs m dsc [C8 (wz T); C4 (wz mc0); CB 4 hh; C8 (wz sda)] -> ro_cells bosegs m sda [C8 (wz stp); C8 (wz xp); C4 (wz xb); C4 (wz E); C4 (wz ml); CB 4 pad] ->
  rw_cells bosegs m (dl_As L + 5300) [C4 hl0; C4 hm0] ->
  rw_cells bosegs m (bv_unsigned x9 + 216) [CB 64 j216] -> rw_cells bosegs m (bv_unsigned x9 + 280) [C8 (wz (dl_As L)); CB 8 j288; CB 8 j296; CB 8 j304] ->
  rw_cells bosegs m (bv_unsigned x9 + 312) [CB 40 j312] -> rw_cells bosegs m (bv_unsigned x9 + 368) [CB 8 j368] ->
  mem_inv bosegs m -> shz_or RT Σ sda 32 ->
  (forall m', munch [(dl_As L + 5300, dl_As L + 5308); (bv_unsigned x9 + 216, bv_unsigned x9 + 280); (bv_unsigned x9 + 312, bv_unsigned x9 + 352); (bv_unsigned x9 + 368, bv_unsigned x9 + 376)] m m' ->
              wmono bosegs m m' -> ART RT Σ m') ->
  dl_As L + 2904 <= dsc -> dsc + 24 <= dl_As L + 2976 -> dsc mod 8 = 0 -> 0 < sda -> sda + 32 <= bv_unsigned x9 -> (dl_As L + 5968 <= sda \/ sda + 32 <= dl_As L) -> sda mod 8 = 0 -> 0 <= stp < 2^47 -> 0 < E < 2^31 ->
  dl_As L + 212 <= T -> T + 8 <= dl_As L + 2904 -> T mod 4 = 0 ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> bv_unsigned x9 mod 8 = 0 -> 0 < Fr -> Fr + 128 < 2^47 ->
  evt bosegs (fun ms' => exists x11' j328 m',
      ms' = MS (mkR (wz T) sp gp tp (wz (dl_As L + 3008)) (wz (T + 2)) (wz 2) x8 x9 (wz T) x11' (wz 4096) (wz stp) (wz (-1)) (wz E) (wz 0) (wz 0)
                    (wz (ONES - (dl_As L + 5308))) (wz 572) (wz (dl_As L + 2047)) x21 x22 x23 x24 (wz (Z.land (dl_As L + 5300) 7)) x26
                    (wz SHB) (wz (Z.land (dl_As L + 5300) 7 + 3)) (wz 573) (wz (ONES - (dl_As L + 3008))) (wz (dl_As L + 5308))) F (wz BT_L1) fc None m' (seg_rom bosegs)
      /\ munch [(dl_As L + 5300, dl_As L + 5308); (bv_unsigned x9 + 216, bv_unsigned x9 + 280); (bv_unsigned x9 + 312, bv_unsigned x9 + 352); (bv_unsigned x9 + 368, bv_unsigned x9 + 376)] m m'
      /\ wmono bosegs m m' /\ mem_inv bosegs m'
      /\ rw_cells bosegs m' (dl_As L + 5300) [C4 (wz 0); C4 (wz 573)]
      /\ rw_cells bosegs m' (bv_unsigned x9 + 216) [C8 (wz (Z.shiftr dsc 3 + SHB)); C8 (wz (Z.shiftr (dsc + 16) 3 + SHB)); C8 (wz (dsc + 16)); C8 (wz Fr); C8 (wz dsc);
                                              C8 (wz 0); C8 (wz E); C8 (wz (ONES - T))]
      /\ rw_cells bosegs m' (bv_unsigned x9 + 312) [C8 (wz (dl_As L + 5304)); C8 (wz (dl_As L + 5300)); CB 8 j328;
                                              C8 (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)); C8 (wz (Z.shiftr (dl_As L + 5304) 3 + SHB))]
      /\ rw_cells bosegs m' (bv_unsigned x9 + 368) [C8 (wz Fr)])
    (MS (mkR x1 sp gp tp x5 x6 x7 x8 x9 x10 x11 x12 (wz (Z.shiftr Fr 3 + SHB)) (wz Fr) x15 x16 x17 (wz dsc) x19 x20 x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31) F (wz BT_PRO2) fc None m (seg_rom bosegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros DSC SD GC S216 S280 S312 S368 MI ORd AM D1 D2 D8 A1 AH A2 A8 Rstp RE RT1 RT2 AL4 SP9 SPH SP8 F0 FH. unfold BT_PRO2.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(dl_As L + 5300, dl_As L + 5308); (bv_unsigned x9 + 216, bv_unsigned x9 + 280); (bv_unsigned x9 + 312, bv_unsigned x9 + 352); (bv_unsigned x9 + 368, bv_unsigned x9 + 376)] mm) as MU end.
  pose proof (wmono_refl bosegs m) as WM.
  apply (rw_cells_split_CB bosegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in S216; [| reflexivity]. cbn [mk_CB_cells app] in S216.
  apply (rw_cells_split_CB bosegs _ _ [] 40 _ [] [8; 8; 8; 8; 8]%nat) in S312; [| reflexivity]. cbn [mk_CB_cells app] in S312.

  zs. zstep. zs. zs. gTi.
  zstep. zstep. zstep. zstep. gTi. zs.
  zstep. zstep. zstep. zs. zstep. gTi. zs.

  zs. gTi. zstep. gTi. zstep. zstep. zstep. gTi.
  zstep. zs. zstep. ck3. zs. zstep. gTi.
  zstep. gTi.

  zstep. zs2. try reg_as (4096 + 1204) 5300. zstep. zstep. try reg_as (dl_As L + (4096 + 1204)) (dl_As L + 5300). zstep. zstep. zs. zstep. zs2. zstep. gTi.
  zs. zstep. try reg_as (dl_As L + 5300 + 4) (dl_As L + 5304). zstep. zstep. zs. zstep. gTi.
  zs.

  zstep. zs2. try reg_as (E + 0) E. zstep. zstep. al2 T. zs. zs. zs. zstep. rewrite (zb_lxor_ones T) by lia. zs. zs.
  zstep. br_cases K; [exfalso; lia|].
  gTi.

  zstep. zstep. zstep. reg_as (dl_As L + 2047 + 961) (dl_As L + 3008). zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. rewrite (zb_lxor_ones (dl_As L + 3008)) by lia.
  zs2. try reg_as (4096 + 1212) 5308. zstep. zstep. try reg_as (dl_As L + (4096 + 1212)) (dl_As L + 5308).
  zstep. rewrite (zb_lxor_ones (dl_As L + 5308)) by lia.
  zstep. zstep. try reg_as (T + 0) T. zstep.
  apply evt_done. unfold BT_L1. exn_3.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_cells GC|]. split; [close_cells S216|]. split; [close_cells S312| close_cells S368].
Qed.
End PROB.
