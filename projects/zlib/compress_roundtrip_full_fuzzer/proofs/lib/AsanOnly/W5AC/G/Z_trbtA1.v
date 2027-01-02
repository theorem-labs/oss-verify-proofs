(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA1.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trbtA1.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta baa5ff2fa416d49d8ac4d5c1513a2e16 *)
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
  ubsan_halts.Z.RefBuildTree1 ubsan_halts.Z.GenBitlenModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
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

Definition BT_L1 : Z := (symaddr (Symbols.Asan.s_build_tree + 0x254)%Z).
Definition BT_L1X : Z := (symaddr (Symbols.Asan.s_build_tree + 0x318)%Z).

Ltac h32_store ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u32arr_store_ok asegs _ A (av32 a n) idx (wa (A + 4 * idx)) ARR ltac:(rewrite av32_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le4 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av32_write asegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      replace (A + 4 * idx) with E in ARR' by lia;
      let LN := fresh "L32" in pose proof (av32_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNH" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Definition abt1R (L : dlay) (T E n mc : Z) (x1 sp x8 x9 x10 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x29 x30 : word) (gp tp : word) :=
  mkR x1 sp gp tp (wz n) (wz (dl_As L + 3008)) (wz (dl_As L + 5308 + n)) x8 x9 x10 (wz (dl_As L + 5300)) (wz (dl_As L + 5308 + n)) (wz (T + 4 * n))
      x14 x15 x16 x17 x18 (wz (E - n)) x20 x21 x22 x23 x24 x25 (wz SHB) (wz mc) (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)) x29 x30 (wz (T + 4 * n + 2)).

Notation Wbt1 L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 3008, dl_As L + 5881)] (only parsing).

Definition bt_loop1A_post (L : dlay) (s : deflate_state) (t : tree_id) (T N : Z) (FC BC : arr) (HM OL SL MC : Z) (R : deflate_state * Z)
    (x1 sp x8 x9 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x14 DL' HP' HL' DP' mc' m',
    ms' = MS (abt1R L T (sd_elems t) (sd_elems t) mc' x1 sp x8 x9 x10 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x29 x30 gp tp) F (wz BT_L1X) fc None m' (seg_rom asegs)
    /\ munch (Wbt1 L T N) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC DL' N)) /\ u32arr asegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr asegs m' (dl_As L + 5308) (av8 DP' 573)
    /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz HL'); C4 (wz HM)]
    /\ R = (bt_upd s t FC DL' HP' HL' HM DP' BC OL SL MC, mc')
    /\ arr_len DL' = N /\ arr_len HP' = 573 /\ arr_len DP' = 573 /\ 0 <= HL' <= sd_elems t /\ -1 <= mc' < sd_elems t.

Section BT1.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma bt_loop1A : forall (f : nat) (s : deflate_state) (t : tree_id) (T N : Z) (FC BC : arr) (HM OL SL MC : Z) (R : deflate_state * Z) (m0 : mem)
    (DL HP : arr) (HL : Z) (DP : arr) (n mc : Z)
    (x1 sp x8 x9 x10 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> u8arr asegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells asegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  mem_inv asegs m -> munch (Wbt1 L T N) m0 m -> wmono asegs m0 m -> (forall m', munch (Wbt1 L T N) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> sd_elems t < N -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 -> arr_len DP = 573 ->
  (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) ->
  0 <= HL <= n -> 0 <= n -> Z.of_nat (S f) = sd_elems t - n -> -1 <= mc < sd_elems t ->
  R = L1 t (bt_upd s t FC DL HP HL HM DP BC OL SL MC) n mc ->
  evt asegs (bt_loop1A_post L s t T N FC BC HM OL SL MC R x1 sp x8 x9 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x29 x30 gp tp F fc m0)
      (MS (abt1R L T (sd_elems t) n mc x1 sp x8 x9 x10 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x29 x30 gp tp) F (wz BT_L1) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  induction f as [|f IH]; intros until m; intros ARR HPA DPA GC MI MU WM AM RT1 RT2 REN LFC LDL LHP LDP RFC RHL Rn Ef Rmc ER.
  all: pose proof (RefBuildTree1.elems_range t) as RE.
  all: pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  all: rewrite RefBuildTree1.L1_step in ER by lia.
  all: pose proof (RFC n ltac:(lia)) as Rf.
  all: pose proof (u16arr_read asegs m T (avct FC DL N) (2 * n) _ (wa (T + 4 * n + 2 + -2)) ARR (avct_nth_fc FC DL N n ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDf.
  all: pose proof (avct_zlength FC DL N ltac:(lia)) as LCT; pose proof (av32_zlength HP 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  all: unfold abt1R, BT_L1; ck3; sl; zs; rewrite zx16_small by lia.
  all: zstep; br_cases_s K.
  -
    rewrite (proj2 (Z.eqb_eq _ _) K) in ER. cbn [negb] in ER.
    zstep. ck3. sl.
    ct_store_dl ARR FC DL N T n (wrap16 0) ltac:(reflexivity).
    zstep.
    zs2. zstep. zstep. zstep. zstep. zstep.
    reg_as (T + 4 * n + 4) (T + 4 * (n + 1)). reg_as (T + 4 * n + 6) (T + 4 * (n + 1) + 2). reg_as (dl_As L + 5308 + n + 1) (dl_As L + 5308 + (n + 1)). reg_as (sd_elems t - n + -1) (sd_elems t - (n + 1)).
    zstep. br_cases_s K2; [|exfalso; lia].
    replace (n + 1) with (sd_elems t) in * by lia. rewrite RefBuildTree1.L1_end in ER.
    apply evt_done. unfold bt_loop1A_post, abt1R. do 8 eexists.
    split; [reg_as (sd_elems t - sd_elems t) 0; reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR|]. split; [exact HPA|]. split; [exact DPA|]. split; [exact GC|].
    split; [exact ER|]. rewrite ?arr_len_set. repeat split; lia.
  -
    rewrite (proj2 (Z.eqb_neq _ _) K) in ER. cbn [negb] in ER.
    zstep. sl. zs2. zstep. zstep. shl_norm. zs. zstep. zstep.
    ck3. sl.
    h32_store HPA HP 573 (dl_As L + 3008) (HL + 1) n ltac:(reflexivity).
    ck3. zstep. if_true.
    pb_store DPA DP 573 (dl_As L + 5308) n (wrap8 0) ltac:(reflexivity).
    zstep.
    zs2. zstep. zstep. zstep. zstep. zstep.
    reg_as (T + 4 * n + 4) (T + 4 * (n + 1)). reg_as (T + 4 * n + 6) (T + 4 * (n + 1) + 2). reg_as (dl_As L + 5308 + n + 1) (dl_As L + 5308 + (n + 1)). reg_as (sd_elems t - n + -1) (sd_elems t - (n + 1)).
    zstep. br_cases_s K2; [|exfalso; lia].
    replace (n + 1) with (sd_elems t) in * by lia. rewrite RefBuildTree1.L1_end in ER.
    apply evt_done. unfold bt_loop1A_post, abt1R. do 8 eexists.
    split; [reg_as (sd_elems t - sd_elems t) 0; reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR|]. split; [exact HPA|]. split; [exact DPA|]. split; [exact GC|].
    split; [exact ER|]. rewrite ?arr_len_set. repeat split; lia.
  -
    rewrite (proj2 (Z.eqb_eq _ _) K) in ER. cbn [negb] in ER.
    zstep. ck3. sl.
    ct_store_dl ARR FC DL N T n (wrap16 0) ltac:(reflexivity).
    zstep.
    zs2. zstep. zstep. zstep. zstep. zstep.
    reg_as (T + 4 * n + 4) (T + 4 * (n + 1)). reg_as (T + 4 * n + 6) (T + 4 * (n + 1) + 2). reg_as (dl_As L + 5308 + n + 1) (dl_As L + 5308 + (n + 1)). reg_as (sd_elems t - n + -1) (sd_elems t - (n + 1)).
    zstep. br_cases_s K2; [exfalso; lia|].
    try clear RDf.
    eapply (IH s t T N FC BC HM OL SL MC R m0 (arr_set DL n (wrap16 0)) HP HL DP (n + 1) mc);
      [exact ARR| exact HPA| exact DPA| exact GC| eassumption| exact MU| exact WM| exact AM| exact RT1| exact RT2| exact REN| exact LFC| rewrite arr_len_set; exact LDL
      | exact LHP| exact LDP| exact RFC| lia| lia| lia| exact Rmc| exact ER].
  -
    rewrite (proj2 (Z.eqb_neq _ _) K) in ER. cbn [negb] in ER.
    zstep. sl. zs2. zstep. zstep. shl_norm. zs. zstep. zstep.
    ck3. sl.
    h32_store HPA HP 573 (dl_As L + 3008) (HL + 1) n ltac:(reflexivity).
    ck3. zstep. if_true.
    pb_store DPA DP 573 (dl_As L + 5308) n (wrap8 0) ltac:(reflexivity).
    zstep.
    zs2. zstep. zstep. zstep. zstep. zstep.
    reg_as (T + 4 * n + 4) (T + 4 * (n + 1)). reg_as (T + 4 * n + 6) (T + 4 * (n + 1) + 2). reg_as (dl_As L + 5308 + n + 1) (dl_As L + 5308 + (n + 1)). reg_as (sd_elems t - n + -1) (sd_elems t - (n + 1)).
    zstep. br_cases_s K2; [exfalso; lia|].
    try clear RDf.
    eapply (IH s t T N FC BC HM OL SL MC R m0 DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0)) (n + 1) n);
      [exact ARR| exact HPA| exact DPA| exact GC| eassumption| exact MU| exact WM| exact AM| exact RT1| exact RT2| exact REN| exact LFC| exact LDL
      | rewrite arr_len_set; exact LHP| rewrite arr_len_set; exact LDP| exact RFC| lia| lia| lia| lia| exact ER].
Qed.
End BT1.
