(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA11.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trbtA11.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta a0b3f188e6040a6bfa648d111f969071 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreeModel ubsan_halts.Z.BuildTreeModel
  ubsan_halts.Z.RefBuildTree1 ubsan_halts.Z.RefBuildTree3 ubsan_halts.Z.GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation symaddr x := ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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

Definition BT_RETSM : Z := (symaddr (Symbols.Asan.s_build_tree + 0x74)%Z).
Definition BT_PRO2 : Z := (symaddr (Symbols.Asan.s_build_tree + 0x12c)%Z).

Definition btF_sh0 (js : list byte) : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-8));
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); CB 4 js].
Definition btF_hdr : list cell := [C8 (wz 0x41b58ab3); C8 (wz (symaddr (RtSymsA.sec_rodata + 0xa269))); C8 (wz (symaddr Symbols.Asan.s_build_tree))].

Ltac sbz := zstep; try (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store end).

Section PROB.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma bt_proB1 : forall (Fr dsc : Z) (jh js js4 j176 : list byte)
    (x1 sp x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells asegs m Fr [CB 24 jh] -> rw_cells asegs m (Z.shiftr Fr 3 + SHB) [CB 12 js; CB 4 js4] -> rw_cells asegs m (bv_unsigned x9 + 176) [CB 8 j176] ->
  mem_inv asegs m ->
  (forall m', munch [(Fr, Fr + 24); (Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (bv_unsigned x9 + 176, bv_unsigned x9 + 184)] m m' -> wmono asegs m m' -> ART RT Σ m') ->
  0 < Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 -> Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr ->
  dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L -> Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 -> bv_unsigned x9 mod 8 = 0 -> Fr + 128 <= bv_unsigned x9 -> Z.shiftr Fr 3 + SHB + 16 <= bv_unsigned x9 ->
  dl_As L + 2904 <= dsc -> dsc + 24 <= dl_As L + 2976 -> dsc mod 8 = 0 ->
  evt asegs (fun ms' => exists x10' x11' x12' x14' m',
      ms' = MS (mkR x1 sp gp tp (wz (Z.shiftr dsc 3 + SHB)) x6 x7 x8 x9 x10' x11' x12' (wz (Z.shiftr Fr 3 + SHB)) x14' (wz Fr) x16 x17 (wz dsc) x19 x20 x21 x22 x23 x24 (wz Fr)
                    (wz SHB) x27 x28 x29 x30 x31) F (wz BT_PRO2) fc None m' (seg_rom asegs)
      /\ munch [(Fr, Fr + 24); (Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (bv_unsigned x9 + 176, bv_unsigned x9 + 184)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' Fr btF_hdr /\ rw_cells asegs m' (Z.shiftr Fr 3 + SHB) (btF_sh0 js4) /\ rw_cells asegs m' (bv_unsigned x9 + 176) [C8 (wz Fr)])
    (MS (mkR x1 sp gp tp x5 x6 x7 x8 x9 (wz Fr) x11 x12 x13 x14 x15 x16 x17 (wz dsc) x19 x20 x21 x22 x23 x24 x25 (wz SHB) x27 x28 x29 x30 x31) F (wz BT_RETSM) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros HDR SHF S176 MI AM F0 F64 FH SEPfs SEPsA SEPfA SP9 SPH SP8 SEPf9 SEPs9 D1 D2 D8. unfold BT_RETSM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (munch_refl [(Fr, Fr + 24); (Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (bv_unsigned x9 + 176, bv_unsigned x9 + 184)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  apply (rw_cells_split_CB asegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HDR; [| reflexivity]. cbn [mk_CB_cells app] in HDR.
  zstep. zstep. zstep. br_cases K; [|exfalso; lia].
  zstep. zstep. zstep. zstep. zstep. zs2. zstep. zstep.
  zs. zs. zs.
  zstep. zstep.

  remember (Z.shiftr Fr 3 + SHB) as SF eqn:ESF.
  sbz. sbz. sbz. sbz. zstep. sbz. sbz. sbz. sbz. zstep. sbz. sbz. sbz. sbz.
  subst SF.
  zstep. zstep. zs. zstep. if_true.
  apply evt_done. unfold BT_PRO2, btF_hdr, btF_sh0. do 5 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_cells HDR|]. split; [close_cells SHF| close_cells S176].
Qed.

Lemma bt_proB2 : forall (Fr dsc sda T mc0 stp xp xb E ml : Z) (hh pad j56 j88 j120 j144 : list byte) (hl0 hm0 : word)
    (x1 sp x6 x7 x8 x9 x10 x11 x12 x14 x16 x17 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells asegs m dsc [C8 (wz T); C4 (wz mc0); CB 4 hh; C8 (wz sda)] -> ro_cells asegs m sda [C8 (wz stp); C8 (wz xp); C4 (wz xb); C4 (wz E); C4 (wz ml); CB 4 pad] ->
  rw_cells asegs m (dl_As L + 5300) [C4 hl0; C4 hm0] ->
  rw_cells asegs m (bv_unsigned x9 + 56) [CB 16 j56] -> rw_cells asegs m (bv_unsigned x9 + 88) [CB 24 j88] -> rw_cells asegs m (bv_unsigned x9 + 120) [CB 16 j120] -> rw_cells asegs m (bv_unsigned x9 + 144) [CB 16 j144] ->
  mem_inv asegs m -> shz_or RT Σ sda 32 ->
  (forall m', munch [(dl_As L + 5300, dl_As L + 5308); (bv_unsigned x9 + 56, bv_unsigned x9 + 72); (bv_unsigned x9 + 88, bv_unsigned x9 + 112); (bv_unsigned x9 + 120, bv_unsigned x9 + 136); (bv_unsigned x9 + 144, bv_unsigned x9 + 160)] m m' ->
              wmono asegs m m' -> ART RT Σ m') ->
  dl_As L + 2904 <= dsc -> dsc + 24 <= dl_As L + 2976 -> dsc mod 8 = 0 -> 0 < sda -> sda + 32 <= bv_unsigned x9 -> (dl_As L + 5968 <= sda \/ sda + 32 <= dl_As L) -> sda mod 8 = 0 -> 0 <= stp < 2^47 -> 0 < E < 2^31 ->
  dl_As L + 212 <= T -> T + 8 <= dl_As L + 2904 ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 -> bv_unsigned x9 mod 8 = 0 -> 0 < Fr -> Fr + 128 < 2^47 ->
  evt asegs (fun ms' => exists x10' x14' m',
      ms' = MS (mkR x1 sp gp tp (wz 0) (wz (dl_As L + 3008)) (wz (dl_As L + 5308)) x8 x9 x10' (wz (dl_As L + 5300)) (wz (dl_As L + 5308)) (wz T) x14'
                    (wz (Z.land (dl_As L + 5300) 7)) (wz stp) (wz (Z.land (dl_As L + 5304) 7)) (wz T) (wz E) (wz (dl_As L + 5912)) x21 x22 x23 (wz (dl_As L + 5304)) (wz Fr)
                    (wz SHB) (wz (-1)) (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)) (wz E) (wz (Z.shiftr (dl_As L + 5304) 3 + SHB)) (wz (T + 2))) F (wz BT_L1) fc None m' (seg_rom asegs)
      /\ munch [(dl_As L + 5300, dl_As L + 5308); (bv_unsigned x9 + 56, bv_unsigned x9 + 72); (bv_unsigned x9 + 88, bv_unsigned x9 + 112); (bv_unsigned x9 + 120, bv_unsigned x9 + 136); (bv_unsigned x9 + 144, bv_unsigned x9 + 160)] m m'
      /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz 0); C4 (wz 573)]
      /\ rw_cells asegs m' (bv_unsigned x9 + 56) [C8 (wz (Z.shiftr Fr 3 + SHB)); C8 (wz Fr)]
      /\ rw_cells asegs m' (bv_unsigned x9 + 88) [C8 (wz (Z.shiftr dsc 3 + SHB)); C8 (wz (Z.shiftr (dsc + 16) 3 + SHB)); C8 (wz (dsc + 16))]
      /\ rw_cells asegs m' (bv_unsigned x9 + 120) [C8 (wz (dl_As L + 2047)); C8 (wz dsc)]
      /\ rw_cells asegs m' (bv_unsigned x9 + 144) [C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))])
    (MS (mkR x1 sp gp tp (wz (Z.shiftr dsc 3 + SHB)) x6 x7 x8 x9 x10 x11 x12 (wz (Z.shiftr Fr 3 + SHB)) x14 (wz Fr) x16 x17 (wz dsc) (wz (dl_As L)) x20 x21 x22 x23 x24 (wz Fr)
             (wz SHB) x27 x28 x29 x30 x31) F (wz BT_PRO2) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros DSC SD GC S56 S88 S120 S144 MI ORd AM D1 D2 D8 A1 AH A2 A8 Rstp RE RT1 RT2 SP9 SPH SP8 F0 FH. unfold BT_PRO2.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(dl_As L + 5300, dl_As L + 5308); (bv_unsigned x9 + 56, bv_unsigned x9 + 72); (bv_unsigned x9 + 88, bv_unsigned x9 + 112); (bv_unsigned x9 + 120, bv_unsigned x9 + 136); (bv_unsigned x9 + 144, bv_unsigned x9 + 160)] mm) as MU end.
  pose proof (wmono_refl asegs m) as WM.

  zstep. zstep. zstep. zstep. zstep. if_true.
  zstep. ck3. zstep. if_true.

  zs. zs. zstep. zstep. ck3. zstep. zstep. if_true.

  zstep. zs2. zstep. zstep. zstep. zstep. zs2. zstep. zstep. if_true.
  zs. zs. zs. zstep. zstep. zstep. zstep. zstep. zstep. if_true.

  zs. zs. zstep. zstep. zstep. zs. zstep. zs. zs. zs.
  zstep. br_cases K; [|exfalso; lia].
  zstep. zstep. zstep. zstep. zstep. zs2. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. unfold BT_L1. do 3 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_cells GC|]. split; [close_cells S56|]. split; [close_cells S88|]. split; [close_cells S120| close_cells S144].
Qed.
End PROB.
