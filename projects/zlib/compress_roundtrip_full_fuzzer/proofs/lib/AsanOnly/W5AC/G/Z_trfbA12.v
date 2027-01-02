(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 _tr_flush_block 1.4: registers permuted; shz_sc also sees the hidden room premise; source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trfbA12.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trfbA12.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta c6d75b5e4a5ce00618ac57b024f716ff *)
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
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_tr_fb5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreesTab ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel
  ubsan_halts.Z.FlushBlockModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA1.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] | solve [ unfold hid in *; lia ] ].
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
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section BLO.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Lemma blo_shadowA : forall (mm : mem) (E : Z) (a : word), ART RT Σ mm -> Z_BL_ORDER <= E < Z_BL_ORDER + 19 -> a = wz (Z.shiftr E 3 + SHB) ->
  exists b : byte, ov_read_bytes asegs mm a 1 = Some [b] /\ (bv_unsigned b = 0 \/ (0 < bv_unsigned b < 8 /\ E mod 8 < bv_unsigned b)).
Proof using AF.
  intros mm E a HA HE ->.
  pose proof (proj1 (List.Forall_forall _ _) (af_acc_lits RT AF Σ mm HA) _ acc_lits_bl_order) as ACC. cbn [fst snd] in ACC.
  destruct (ACC (E - Z_BL_ORDER) ltac:(lia)) as (b & HB & OK). clear ACC.
  replace (Z_BL_ORDER + (E - Z_BL_ORDER)) with E in HB, OK by lia.
  exists b. split.
  - apply (u8ro_read asegs mm (shad E) [b] 0 b); [exact HB| reflexivity| lia| unfold wa, shad; rewrite Z.shiftr_div_pow2 by lia; f_equal; change (2 ^ 3) with 8; unfold Z_BL_ORDER in HE; lia].
  - unfold sh_ok in OK. exact OK.
Qed.

Definition bloR (last lmax dmax r trips BV : Z) (x1 x15 x26 x27 sp gp tp : word) : bvmap 5 word :=
  mkR x1 sp gp tp (wz trips) (wz (dl_As L + 2750)) (wz 14) (wz (dl_As L + 5912)) (wz (dl_As L)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz lmax) (wz (dl_As L + 40))
      (wz (Z_BL_ORDER + r)) x15 (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 7) (wz last) (wz dmax) (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz 16)
      (wz (dl_As L + 5940)) (wz SHB) (wz (dl_As L + 2047)) (wz BV) x26 x27 (wz (Z_BL_ORDER + r)) (wz (Z.shiftr (dl_As L + 5936) 3 + SHB)) (wz 1)
      (wz (Z.shiftr (dl_As L + 16) 3 + SHB)).

Lemma tfb_bloA_init : forall (Q : machine_state -> Prop) (last lmax dmax mb BV : Z)
    (x1 x6 x7 x10 x11 x13 x14 x26 x27 x28 x29 x30 x31 x20 x21 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  evt asegs Q (MS (bloR last lmax dmax 0 (mb + 1) BV x1 (wz mb) x26 x27 sp gp tp) F (wz (symaddr (Symbols.Asan.s__tr_flush_block + 0x1218)%Z)) fc None m (seg_rom asegs)) ->
  evt asegs Q (MS (mkR x1 sp gp tp (wz (mb + 1)) x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 (wz lmax) x13 x14 (wz mb)
                        (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4) (wz last) (wz dmax) x20 x21 (wz (dl_As L + 5940)) (wz SHB) (wz (dl_As L + 2047))
                        (wz BV) x26 x27 x28 x29 x30 x31) F (wz 0x999b8) fc None m (seg_rom asegs)).
Proof using ALLOC LAY.
  intros until m. intros K. pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (E30 : Z.land (dl_As L + 5936) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  do 18 zstep. replace (Z.land (dl_As L + 5936) 7 + 1) with 1 by (rewrite E30; reflexivity).
  unfold bloR, Z_BL_ORDER in K. replace (145696 + 0) with 145696 in K by lia. exact K.
Qed.

Definition tfb_bloA_iter_post (s : deflate_state) (last lmax dmax r trips : Z) (PB : arr) (PD BB BV : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x15 x26 x27 wbb pcx m',
    ms' = MS (bloR last lmax dmax (r + 1) (trips - 1) BV x1 x15 x26 x27 sp gp tp) F (wz pcx) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16
    /\ ((pcx = 0x99a00 /\ trips - 1 <> 0) \/ (pcx = 0x99b54 /\ trips - 1 = 0)).

Ltac blo_fin MU WM GA GD Gpend LOW SIDE RW :=
  apply evt_done; unfold tfb_bloA_iter_post, bloR, sbF_PB, sbF_PD, sbF_BB, sbF_BV; RW; do 7 eexists;
  split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [close_EM GA GD Gpend|]; split; [LOW|];
  SIDE; split; [reflexivity| lia].

Lemma tfb_bloA_body : forall (s : deflate_state) (bfc bdl : arr) (last lmax dmax r trips V : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 x15 x26 x27 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  V = arr_get bdl (arr_get bl_order_a r) ->
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wem L lbG) m0 (dl_As L + 2748) bfc bdl 39 -> 0 <= r <= 18 -> 1 <= trips < 2^32 ->
  0 <= V < 65536 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= 4 * lbG) ->
  evt asegs (tfb_bloA_iter_post s last lmax dmax r trips (sbF_PB PB PD BB BV V 3) (sbF_PD PD BV 3) (sbF_BB BB BV V 3) (sbF_BV BV 3) sp gp tp F fc m0)
      (MS (bloR last lmax dmax r trips BV x1 x15 x26 x27 sp gp tp) F (wz (symaddr (Symbols.Asan.s__tr_flush_block + 0x1228)%Z)) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EV EMH HBB MI MU WM AM RDB Rr Rtr RV RBV RPD ROOM. unfold bloR.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  pose proof (bl_order_bound r) as Ro.
  open_EM EMH.
  destruct (RDB m MU WM MI (arr_get bl_order_a r) ltac:(lia)) as [_ RDl]. rewrite <- EV in RDl.
  pose proof (u8ro_read asegs m Z_BL_ORDER (av8 bl_order_a 19) r _ (wa (Z_BL_ORDER + r)) (rod_bl_order m MI) (av8_nth bl_order_a 19 r ltac:(lia)) ltac:(lia) eq_refl) as RDo.
  unfold Z_BL_ORDER in *.
  replace (dl_As L + 2748 + 4 * arr_get bl_order_a r + 2) with (dl_As L + 2750 + arr_get bl_order_a r * 4) in RDl by lia.
  zsb. rewrite (bv8_small (arr_get bl_order_a r)) by lia.
  zs2. shl_norm. zstep. ck3. sl. zstep. zs2. rewrite (zx16_small V) by lia. clear EV. sl.
  zs2. zstep. zs2. sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
  zs. zstep. br_cases K.
  -
    zs2. zstep. sl. zs. zstep. zstep. zstep. replace (145696 + r + 1) with (145696 + (r + 1)) by lia.
    zstep. br_cases_s K2.
    + blo_fin MU WM GA GD Gpend ltac:(exact LO) ltac:(left) ltac:(rewrite !(proj2 (Z.ltb_ge _ _)) by lia).
    + zstep. blo_fin MU WM GA GD Gpend ltac:(exact LO) ltac:(right) ltac:(rewrite !(proj2 (Z.ltb_ge _ _)) by lia).
  -
    zstep. sl. zstep. sl.
    zs. zs. zs. zs. zs.
    ck3. sl.
    pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl.
    zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs.
    zs2. zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs. zs2. zstep.
    zstep. sl. reg_as (BV + -13) (BV + 3 - 16). zs. zstep. zstep. zstep. replace (145696 + r + 1) with (145696 + (r + 1)) by lia.
    zstep. br_cases_s K2.
    + blo_fin MU WM GA GD Gpend ltac:(apply lo16_unsigned_wz) ltac:(left) ltac:(rewrite !(proj2 (Z.ltb_lt _ _)) by lia).
    + zstep. blo_fin MU WM GA GD Gpend ltac:(apply lo16_unsigned_wz) ltac:(right) ltac:(rewrite !(proj2 (Z.ltb_lt _ _)) by lia).
Qed.

Lemma tfb_bloA_iter : forall (s : deflate_state) (bfc bdl : arr) (last lmax dmax r trips V : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 x15 x26 x27 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  V = arr_get bdl (arr_get bl_order_a r) ->
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wem L lbG) m0 (dl_As L + 2748) bfc bdl 39 -> 0 <= r <= 18 -> 1 <= trips < 2^32 ->
  0 <= V < 65536 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= 4 * lbG) ->
  evt asegs (tfb_bloA_iter_post s last lmax dmax r trips (sbF_PB PB PD BB BV V 3) (sbF_PD PD BV 3) (sbF_BB BB BV V 3) (sbF_BV BV 3) sp gp tp F fc m0)
      (MS (bloR last lmax dmax r trips BV x1 x15 x26 x27 sp gp tp) F (wz (symaddr (Symbols.Asan.s__tr_flush_block + 0x1218)%Z)) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EV EMH HBB MI MU WM AM RDB Rr Rtr RV RBV RPD ROOM.
  destruct (blo_shadowA m (Z_BL_ORDER + r) _ (AM m MU WM) ltac:(unfold Z_BL_ORDER; lia) eq_refl) as (b & HR & OK).
  pose proof (bv_unsigned_in_range 8 b) as Rb8. unfold bv_modulus in Rb8.
  unfold bloR. unfold Z_BL_ORDER in *.
  zstep. zstep. zstep. rewrite (sxb_small b) by lia.
  zstep. destruct OK as [H0|(H1 & H2)].
  - rewrite H0. if_false. fold Z_BL_ORDER. eapply (tfb_bloA_body s bfc bdl last lmax dmax r trips V PB PD BB BV wbb m0); eassumption.
  - replace (negb (bv_eqb (wz (bv_unsigned b)) (wz 0))) with true by (symmetry; apply Bool.negb_true_iff; unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia).
    cbv iota. zstep. rewrite land7 by lia. zstep. ifT_s.
    fold Z_BL_ORDER. eapply (tfb_bloA_body s bfc bdl last lmax dmax r trips V PB PD BB BV wbb m0); eassumption.
Qed.

Lemma bl_calls_S : forall s r k, bl_calls s r (S k) = (arr_get (ds_bl_tree_dl s) (arr_get bl_order_a r), 3) :: bl_calls s (r + 1) k.
Proof. reflexivity. Qed.

Definition tfb_bloA_post (s : deflate_state) (last lmax dmax : Z) (R : deflate_state)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x15 x26 x27 r' wbb PB' PD' BB' BV' m',
    ms' = MS (bloR last lmax dmax r' 0 BV' x1 x15 x26 x27 sp gp tp) F (wz (symaddr (Symbols.Asan.s__tr_flush_block + 0x136c)%Z)) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB' PD' wbb (wz BV') /\ bv_unsigned wbb mod 2^16 = BB' mod 2^16
    /\ R = upd4 s PB' PD' BB' BV' /\ 0 <= BV' <= 16 /\ 0 <= PD'.

Lemma tfb_bloA_loop : forall (k : nat) (s : deflate_state) (bfc bdl : arr) (last lmax dmax r : Z) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV : Z) (wbb : word) (x1 x15 x26 x27 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  bdl = ds_bl_tree_dl s ->
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wem L lbG) m0 (dl_As L + 2748) bfc bdl 39 -> 0 <= r -> r + Z.of_nat (S k) <= 19 ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get bdl i < 65536) ->
  0 <= BV <= 16 -> 0 <= PD ->
  sbs_ok (4 * lbG) (upd4 s PB PD BB BV) (bl_calls s r (S k)) ->
  R = sbs_run (upd4 s PB PD BB BV) (bl_calls s r (S k)) ->
  evt asegs (tfb_bloA_post s last lmax dmax R sp gp tp F fc m0)
      (MS (bloR last lmax dmax r (Z.of_nat (S k)) BV x1 x15 x26 x27 sp gp tp) F (wz (symaddr (Symbols.Asan.s__tr_flush_block + 0x1218)%Z)) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  induction k as [|k IH]; intros until m; intros Ebdl EMH HBB MI MU WM AM RDB Rr Rk RBd RBV RPD HSB ER.
  all: pose proof (bl_order_bound r) as Ro.
  all: rewrite bl_calls_S in HSB, ER; rewrite <- Ebdl in HSB, ER.
  all: apply sbs_ok_cons_flat in HSB; destruct HSB as (_ & ROOM & HSB2); rewrite sbs_run_cons_flat in ER.
  - eapply evt_cut; [eapply (tfb_bloA_iter s bfc bdl last lmax dmax r _ (arr_get bdl (arr_get bl_order_a r)) PB PD BB BV wbb m0);
      [reflexivity| exact EMH| exact HBB| exact MI| exact MU| exact WM| exact AM| exact RDB| lia| lia| apply RBd; lia| exact RBV| exact RPD| intros; apply ROOM; lia]|].
    intros ms' (y1 & y15 & y26 & y27 & wbb' & pcx & m' & -> & MU' & WM' & MI' & EM' & HBB' & EX).
    destruct EX as [[-> X]|[-> X]]; [exfalso; lia|].
    cbn [bl_calls sbs_run] in ER.
    apply evt_done. unfold tfb_bloA_post. replace (Z.of_nat 1 - 1) with 0 by lia. do 11 eexists.
    split; [reflexivity|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact EM'|]. split; [exact HBB'|].
    split; [exact ER|]. split; [apply sbF_BV_range; [exact RBV| lia]| pose proof (sbF_PD_range PD BV 3 RPD); lia].
  - eapply evt_cut; [eapply (tfb_bloA_iter s bfc bdl last lmax dmax r _ (arr_get bdl (arr_get bl_order_a r)) PB PD BB BV wbb m0);
      [reflexivity| exact EMH| exact HBB| exact MI| exact MU| exact WM| exact AM| exact RDB| lia| lia| apply RBd; lia| exact RBV| exact RPD| intros; apply ROOM; lia]|].
    intros ms' (y1 & y15 & y26 & y27 & wbb' & pcx & m' & -> & MU' & WM' & MI' & EM' & HBB' & EX).
    destruct EX as [[-> X]|[-> X]]; [|exfalso; lia].
    replace (Z.of_nat (S (S k)) - 1) with (Z.of_nat (S k)) by lia.
    eapply (IH s bfc bdl last lmax dmax (r + 1) R m0); [exact Ebdl| exact EM'| exact HBB'| exact MI'| exact MU'| exact WM'| exact AM| exact RDB| lia| lia| exact RBd
      | apply sbF_BV_range; [exact RBV| lia]| pose proof (sbF_PD_range PD BV 3 RPD); lia| exact HSB2| exact ER].
Qed.
End BLO.
Arguments tfb_bloA_iter_post : clear implicits.
Arguments tfb_bloA_post : clear implicits.
