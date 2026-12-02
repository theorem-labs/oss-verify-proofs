(* W5BD clone (                  ,                     , the W5BR -> W5BD rule of b7's pairs): W5BR/G/Z_trbtA20.v md5                                 , its W5BR.G Requires to W5BD.G and haR to haI *)
(*                   , combined (B) 1.4 DEV prep (                         +                        ) of        's
   d5 stage copy: the build_tree bD_cells family's 1.4 model edits, as my ASan        twin: deflate_state 5968,
   dsD tail with bi_used h3 + pad and slid h4 + pad, five junk lists h0 .. h4. Hand items follow the build. *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA20.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA20.v from live:BOBB/Z_trbtA20.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 09eaca967b6c6f36af7d810dbe2f2f1c *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_tr_bt17.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BuildTreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefBuildTree1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.GenBitlenModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.GenCodesModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_trrod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA9.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA10.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA11.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_mid.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_trbtA_pbk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA15.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA16.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA17.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA18.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA19.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA19b.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.
Import Z_tr_bt17 (zseq_16).

Definition GB_MSET : Z := (symaddr (Symbols.Asan.s_build_tree + 0x98c)%Z).
Definition GB_PRE2 : Z := (symaddr (Symbols.Asan.s_build_tree + 0xc1c)%Z).

Definition btA1_slots (L : dlay) (T E Fr dsc mc stp : Z) (j8 j352 : list byte) : list cell :=
  [C8 (wz (Z.land (dl_As L + 5304) 7 + 3)); CB 136 j8; C8 (wz (Z.land (dl_As L + 5300) 7 + 3)); C8 (wz (Z.land (dl_As L + 3012) 7 + 3));
   C8 (wz (Fr + 32)); C8 (wz mc); C8 (wz Fr); C8 (wz (Z.shiftr Fr 3 + SHB)); C8 (wz (Z.shiftr (dsc + 8) 3 + SHB)); C8 (wz (dsc + 8)); C8 (wz (dl_As L + 2976))]
  ++ g216_slots Fr dsc
  ++ [C8 (wz 0); C8 (wz E); C8 (wz (ONES - T)); C8 (wz (Z.shiftr (dl_As L + 2976) 3 + SHB)); C8 (wz (dl_As L + 5912)); C8 (wz (ONES - (dl_As L + 5308))); C8 (wz T);
      C8 (wz (dl_As L + 5304)); C8 (wz (dl_As L + 5300)); C8 (wz (ONES - (dl_As L + 3008))); C8 (wz stp); C8 (wz (Z.shiftr (dl_As L + 5304) 3 + SHB))]
  ++ [CB 16 j352; C8 (wz Fr)].

Section PRE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Definition gbA_pre1_post (L : dlay) (t : tree_id) (T N HM dsc mc Fr : Z) (HP' : arr) (hh j8 j352 : list byte)
    (x6 x7 x8 x9 x16 x17 x18 x19 x20 x22 x23 x26 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x13 m',
    ms' = MS (mkR (wz T) x9 gp tp (wz (sd_extra_base t)) x6 x7 x8 x9 x10 (wz (SDA_A t + 24)) (wz (XP_A t)) x13 (wz (sd_max_length t)) (wz (dl_As L + 5304)) x16 x17 x18 x19 x20
                  (wz (dl_As L + 2976)) x22 x23 (wz T) (wz mc) x26 (wz SHB) x28 x29 x30 x31) F (wz GB_MSET) fc None m' (seg_rom bosegs)
    /\ munch [(dl_As L + 3008, dl_As L + 5308); (bv_unsigned x9 + 280, bv_unsigned x9 + 288); (bv_unsigned x9 + 336, bv_unsigned x9 + 344)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ u32arr bosegs m' (dl_As L + 3008) (av32 HP' 573) /\ rw_cells bosegs m' (dl_As L + 5300) [C4 (wz 1); C4 (wz (HM - 1))]
    /\ rw_cells bosegs m' (bv_unsigned x9) (btA1_slots L T (sd_elems t) Fr dsc mc (STP_A t) j8 j352)
    /\ rw_cells bosegs m' dsc [C8 (wz T); C4 (wz mc); CB 4 hh; C8 (wz (SDA_A t))].

Lemma gbA_pre1 : forall (t : tree_id) (T N HM dsc mc Fr node : Z) (HP DP : arr) (hh j8 j352 : list byte)
    (x5 x6 x7 x8 x9 x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u32arr bosegs m (dl_As L + 3008) (av32 HP 573) -> u8arr bosegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells bosegs m (dl_As L + 5300) [C4 (wz 1); C4 (wz HM)] ->
  rw_cells bosegs m dsc [C8 (wz T); C4 (wz mc); CB 4 hh; C8 (wz (SDA_A t))] -> ro_cells bosegs m (SDA_A t) (sdA_cells t) ->
  rw_cells bosegs m (bv_unsigned x9) (btA_slots L T (sd_elems t) Fr dsc mc j8 j352) ->
  mem_inv bosegs m -> shz_or RT Σ (SDA_A t) 32 ->
  (forall m', munch [(dl_As L + 3008, dl_As L + 5308); (bv_unsigned x9 + 280, bv_unsigned x9 + 288); (bv_unsigned x9 + 336, bv_unsigned x9 + 344)] m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len HP = 573 ->
  1 <= HM <= 571 -> 0 <= arr_get HP 1 < N -> -1 <= mc < 2^31 ->
  dl_As L + 2904 <= dsc -> dsc + 24 <= dl_As L + 2976 -> dsc mod 8 = 0 -> SDA_A t + 32 <= bv_unsigned x9 -> (dl_As L + 5968 <= SDA_A t \/ SDA_A t + 32 <= dl_As L) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 ->
  evt bosegs (gbA_pre1_post L t T N HM dsc mc Fr (arr_set HP (HM - 1) (arr_get HP 1)) hh j8 j352 x6 x7 x8 x9 x16 x17 (wz (dl_As L + 3012)) (wz (T + node * 4)) (wz (dl_As L + 3008)) (wz node) x23 (wz node) x28 x29 x30 x31 gp tp F fc m)
      (MS (al4R L T 1 node x5 x6 x7 x8 x9 (wz (dl_As L + 5304)) (wz 1) x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp) F (wz ZA_BT_PARTB) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros HPA DPA GC DSC SD FRS MI ORd AM RT1 RT2 RN LHP RHM Rh1 Rmc D1 D2 D8 AH A2 SP9 SPH.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(dl_As L + 3008, dl_As L + 5308); (bv_unsigned x9 + 280, bv_unsigned x9 + 288); (bv_unsigned x9 + 336, bv_unsigned x9 + 344)] mm) as MU end.
  pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (SDA_A_range t) as RSDA. pose proof (SDA_A_al32 t) as ASDA. pose proof (STP_A_range t) as RSTP. pose proof (XP_A_range t) as RXP. pose proof (sd_ml_range t) as RML. pose proof (RefBuildTree1.elems_range t) as RE.
  assert (A8 : SDA_A t mod 8 = 0) by (clear - ASDA; Z.div_mod_to_equations; lia).
  pose proof (av32_zlength HP 573 ltac:(lia)) as L32. pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  pose proof (u32arr_read bosegs m _ (av32 HP 573) 1 _ (wa (dl_As L + 3012)) HPA (av32_nth HP 573 1 ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDn.
  unfold btA_slots, g216_slots, bt4_slots in FRS. cbn [app] in FRS. unfold sdA_cells in SD. unfold al4R, ZA_BT_PARTB.

  zstep. sl.
  zstep. zstep. zs2. sl.
  zs2. zs2. reg_as (HM + -1) (HM - 1). gTi.
  zstep. zstep. sl. zstep. zs. gTi.
  zstep. shl_norm. zstep. gTi. zstep. shl_norm. zstep. ck3. sl.
  h32_store HPA HP 573 (dl_As L + 3008) (HM - 1) (arr_get HP 1) ltac:(reflexivity).

  zstep. zstep. zstep. zstep. gTi.
  zstep. zstep. zstep. zs. zstep. sl.
  zstep. zstep. gTi. zstep. zs. gTi. zstep. gTi. zstep. zstep. zstep. gTi. zstep. zstep. zstep. zstep. gTi.
  zs2. zstep. zstep. zstep. zstep. zs. zs. zs. sl.
  zstep. zstep. zstep. zstep. zs2. sl.
  zstep. zstep. zs. zstep. zs2. sl.
  apply evt_done. unfold gbA_pre1_post, GB_MSET. exn_3.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact HPA|]. split; [close_cells GC|].
  split; [unfold btA1_slots, g216_slots; cbn [app]; close_cells FRS| close_cells DSC].
Qed.

Definition gbA_mset_post (L : dlay) (t : tree_id) (T Fr mc : Z) (j352 : list byte)
    (x6 x7 x8 x9 x13 x16 x17 x18 x19 x20 x22 x23 x26 x28 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x10 m',
    ms' = MS (mkR (wz T) x9 gp tp (wz (sd_extra_base t)) x6 x7 x8 x9 x10 (wz (SDA_A t + 24)) (wz (XP_A t)) x13 (wz (sd_max_length t)) (wz (dl_As L + 5304)) x16 x17 x18 x19 x20
                  (wz (dl_As L + 2976)) x22 x23 (wz T) (wz mc) x26 (wz SHB) x28 x29 x30 (wz (dl_As L + 3006))) F (wz GB_PRE2) fc None m' (seg_rom bosegs)
    /\ munch [(dl_As L + 2976, dl_As L + 3008); (bv_unsigned x9 + 8, bv_unsigned x9 + 328)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ rw_cells bosegs m' (dl_As L + 2976) (c2s (repeat (wz 0) 16))
    /\ rw_cells bosegs m' (bv_unsigned x9) (btB_slots L T Fr (STP_A t) mc j352).

Lemma gbA_mset : forall (t : tree_id) (T Fr dsc mc : Z) (BC : arr) (j8 j352 : list byte)
    (x6 x7 x8 x9 x10 x13 x16 x17 x18 x19 x20 x22 x23 x26 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m (dl_As L + 2976) (u16s (av16 BC 16)) -> rw_cells bosegs m (bv_unsigned x9) (btA1_slots L T (sd_elems t) Fr dsc mc (STP_A t) j8 j352) ->
  mem_inv bosegs m ->
  (forall m', munch [(dl_As L + 2976, dl_As L + 3008); (bv_unsigned x9 + 8, bv_unsigned x9 + 328)] m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  arr_len BC = 16 -> dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 ->
  evt bosegs (gbA_mset_post L t T Fr mc j352 x6 x7 x8 x9 x13 x16 x17 x18 x19 x20 x22 x23 x26 x28 x29 x30 gp tp F fc m)
      (MS (mkR (wz T) x9 gp tp (wz (sd_extra_base t)) x6 x7 x8 x9 x10 (wz (SDA_A t + 24)) (wz (XP_A t)) x13 (wz (sd_max_length t)) (wz (dl_As L + 5304)) x16 x17 x18 x19 x20
               (wz (dl_As L + 2976)) x22 x23 (wz T) (wz mc) x26 (wz SHB) x28 x29 x30 x31) F (wz GB_MSET) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros BLC FRS MI AM LBC SP9 SPH.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (munch_refl [(dl_As L + 2976, dl_As L + 3008); (bv_unsigned x9 + 8, bv_unsigned x9 + 328)] mm) as MU end.
  pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  apply u16arr_to_cells in BLC. unfold av16 in BLC. rewrite zseq_16 in BLC. cbn [map c2s] in BLC.
  unfold btA1_slots, g216_slots in FRS. cbn [app] in FRS.
  lazymatch type of FRS with rw_cells _ _ _ (?c0 :: CB 136 ?j :: ?rest) =>
    apply (rw_cells_split_CB bosegs _ _ [c0] 136 j rest [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FRS; [| reflexivity]; cbn [mk_CB_cells app] in FRS end.
  unfold GB_MSET.

  do 14 (zstep; zs; gTi; zstep; zs; zstep; zstep; zs; zstep; sl).

  zstep. zs. gTi. zstep. zstep. zstep. zstep. sl. zs.
  apply evt_done. unfold gbA_mset_post, GB_PRE2. exn_2.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [cbn [repeat c2s map]; close_cells BLC|].
  unfold btB_slots, shl. cbv zeta.
  repeat match goal with |- context [dl_As L + 2976 + ?k] => let v := eval cbv in (2976 + k) in replace (dl_As L + 2976 + k) with (dl_As L + v) by lia end.
  close_cells FRS.
Qed.

Lemma shr30 : forall x, 0 <= x -> Z.shiftr (x * 4294967296) 30 = 4 * x.
Proof. intros. rewrite Z.shiftr_div_pow2 by lia. change (2^30) with 1073741824. replace (x * 4294967296) with (4 * x * 1073741824) by lia. apply Z.div_mul. lia. Qed.
Lemma av16_fill0 : forall BC, arr_len BC = 16 -> av16 (arr_fill BC 0 16 0) 16 = repeat (wz 0) 16.
Proof.
  intros BC LBC. unfold av16. rewrite zseq_16. cbn [map]. rewrite !arr_get_fill. unfold arr_inb. rewrite !LBC. cbn. reflexivity.
Qed.

Definition gbA_pre2_post (L : dlay) (t : tree_id) (T N HM mc Fr : Z) (FC DL' : arr) (j352 : list byte)
    (x8 x9 x16 x17 x18 x19 x22 x23 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x11 m',
    ms' = MS (agbR L T HM 0 (sd_extra_base t) mc (sd_max_length t) (XP_A t) x8 x9 x10 x11 x16 x17 x18 x19 x22 x23 x29 x30 gp tp) F (wz GB_HEAD) fc None m' (seg_rom bosegs)
    /\ munch [(T, T + 4 * N)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' T (u16s (avct FC DL' N)) /\ rw_cells bosegs m' (bv_unsigned x9) (btB_slots L T Fr (STP_A t) mc j352).

Lemma gbA_pre2 : forall (t : tree_id) (T N HM mc Fr n1 : Z) (FC DL HP : arr) (j352 : list byte)
    (x6 x7 x8 x9 x10 x13 x16 x17 x18 x19 x22 x23 x26 x28 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m T (u16s (avct FC DL N)) -> u32arr bosegs m (dl_As L + 3008) (av32 HP 573) -> rw_cells bosegs m (dl_As L + 5300) [C4 (wz 1); C4 (wz (HM - 1))] ->
  rw_cells bosegs m (bv_unsigned x9) (btB_slots L T Fr (STP_A t) mc j352) ->
  mem_inv bosegs m -> (forall m', munch [(T, T + 4 * N)] m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 ->
  1 <= HM <= 571 -> n1 = arr_get HP (HM - 1) -> 0 <= n1 < N -> -1 <= mc < 2^31 ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> T mod 4 = 0 ->
  evt bosegs (gbA_pre2_post L t T N HM mc Fr FC (arr_set DL n1 (wrap16 0)) j352 x8 x9 x16 x17 x18 x19 x22 x23 x29 x30 gp tp F fc m)
      (MS (mkR (wz T) x9 gp tp (wz (sd_extra_base t)) x6 x7 x8 x9 x10 (wz (SDA_A t + 24)) (wz (XP_A t)) x13 (wz (sd_max_length t)) (wz (dl_As L + 5304)) x16 x17 x18 x19
               (wz (dl_As L + 3008)) (wz (dl_As L + 2976)) x22 x23 (wz T) (wz mc) x26 (wz SHB) x28 x29 x30 (wz (dl_As L + 3006))) F (wz GB_PRE2) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros ARR HPA GC FRS MI AM RT1 RT2 RN LFC LDL LHP RHM En1 Rn1 Rmc SP9 SPH AL4.
  pose proof (munch_refl [(T, T + 4 * N)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (sd_ml_range t) as RML. pose proof (RefBuildTree1.elems_range t) as RE. pose proof (STP_A_range t) as RSTP. pose proof (XP_A_range t) as RXP. pose proof (SDA_A_range t) as RSDA.
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (av32_zlength HP 573 ltac:(lia)) as L32.
  pose proof (u32arr_read bosegs m _ (av32 HP 573) (HM - 1) _ (wa (dl_As L + 3008 + (HM - 1) * 4)) HPA (av32_nth HP 573 (HM - 1) ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDh.
  rewrite <- En1 in RDh.
  unfold btB_slots, shl in FRS. cbv zeta in FRS. unfold GB_PRE2.

  zstep. zstep. sl.
  zs2. zstep. gTi.
  zstep. shl_norm. zstep. gTi.
  zstep. try reg_as ((HM - 1) * 4 + (dl_As L + 3008)) (dl_As L + 3008 + (HM - 1) * 4). try reg_as (dl_As L + 3008 + (HM + -1) * 4) (dl_As L + 3008 + (HM - 1) * 4).
  ck3. sl. zs2.

  zstep. shl_norm. zstep.
  do 11 (ustep GB_TRAP).
  zstep. ck3. sl.
  ct_store_dl ARR FC DL N T n1 (wrap16 0) ltac:(reflexivity).

  zstep. zstep. sl. zs2. zs2. try reg_as (HM - 1 + 1) HM. try reg_as (HM + -1 + 1) HM.
  ustep GB_TRAP. zstep. zstep. br_false.
  zstep. try rewrite (Z.shiftl_mul_pow2 HM 32) by lia. try change (2 ^ 32) with 4294967296. try rewrite (Z.mod_small (HM * 4294967296) 18446744073709551616) by lia.
  zstep. rewrite shr32 by lia.
  zstep. zstep. zstep. br_false. zstep. zstep.
  zstep. rewrite (zb_lxor_ones (dl_As L + 2976)) by lia. zstep. rewrite (zb_lxor_ones T) by lia.
  zstep. zstep. try reg_as (dl_As L + 5912 + 8) (dl_As L + 5920). zstep. zstep. rewrite shr30 by lia. zstep. reg_as (573 + - HM) (573 - HM).
  apply evt_done. unfold gbA_pre2_post, agbR, GB_HEAD. exn_3. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR|]. unfold btB_slots, shl. cbv zeta. exact FRS.
Qed.
End PRE.

Definition gb_tail (t : tree_id) (mc : Z) (R1 : deflate_state * Z) : deflate_state :=
  let (X10, ovf) := R1 in
  if ovf =? 0 then X10
  else gen_bitlen_loop3 (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 X10 (sd_max_length t) ovf) t mc (sd_max_length t) HEAP_SIZE.
Lemma gb_tail_0 : forall t mc X, gb_tail t mc (X, 0) = X.
Proof. intros. reflexivity. Qed.
Lemma gb_tail_nz : forall t mc X ovf, ovf <> 0 ->
  gb_tail t mc (X, ovf) = gen_bitlen_loop3 (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 X (sd_max_length t) ovf) t mc (sd_max_length t) 573.
Proof. intros t mc X ovf H. unfold gb_tail. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.
Lemma gen_bitlen_flat : forall s t FC DL HP HL hm DP BC OL SL mc,
  gen_bitlen (bt_upd s t FC DL HP HL hm DP BC OL SL mc) t
  = gb_tail t mc (gen_bitlen_loop1 573 (bt_upd s t FC (arr_set DL (arr_get HP hm) (wrap16 0)) HP HL hm DP (arr_fill BC 0 16 0) OL SL mc) t mc
                    (sd_extra_base t) (sd_max_length t) (hm + 1) 0).
Proof.
  intros. unfold gen_bitlen, gb_tail. rewrite bt_max_code, bt_bl_count, bt_set_bl_count, bt_heap_max, bt_heap_get, bt_set_Len, bt_heap_max.
  change (MAX_BITS + 1) with 16.
  destruct (gen_bitlen_loop1 573 _ t mc _ _ (hm + 1) 0) as [X10 ovf]. reflexivity.
Qed.
Lemma blc_zero_range : forall BC i, arr_len BC = 16 -> 0 <= i < 16 -> 0 <= arr_get (arr_fill BC 0 16 0) i < 65536.
Proof.
  intros BC i LBC Hi. rewrite arr_get_fill. unfold arr_inb. rewrite LBC.
  replace ((0 <=? i) && (i <? 0 + Z.max 0 16) && ((0 <=? i) && (i <? 16))) with true; [lia|].
  symmetry. rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
Qed.

Notation WpB2 L T N Fr := [(T%Z, (T + 4 * N)%Z); (dl_As L + 2976, dl_As L + 3008); (dl_As L + 5881, dl_As L + 5968);
                           ((Z.shiftr Fr 3 + SHB + 4)%Z, (Z.shiftr Fr 3 + SHB + 8)%Z); ((Fr + 32)%Z, (Fr + 64)%Z)] (only parsing).

Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_bt segs m m' MU WM.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.disjoint_goal ::=
  cbv [disjoint_from fst snd]; simpl_sizes_goal; repeat match goal with |- _ /\ _ => split end; first [exact I | tlia].

Section PB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Definition gbA_main_post (L : dlay) (s : deflate_state) (t : tree_id) (T N hm mc Fr stp : Z) (FC HP : arr) (HL : Z) (DP : arr) (R : deflate_state)
    (w296 w304 w312 w320 : word) (x8 x9 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x26 x28 x29 x30 x31 : word) DL' BC' OL' SL' g0 g1 g2 g3 g4 m',
    ms' = MS (mkR x1 x9 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (dl_As L + 3008)) (wz (dl_As L + 2976)) x22 x23 (wz T) (wz mc) x26 (wz SHB) x28 x29 x30 x31)
             F (wz GC_ENTRY) fc None m' (seg_rom bosegs)
    /\ munch (Wgb L T N) m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' T (u16s (avct FC DL' N)) /\ u8arr bosegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ rw_cells bosegs m' (dl_As L + 5881) (bD_cells L s OL' SL' g0 g1 g2 g3 g4)
    /\ rw_cells bosegs m' (bv_unsigned x9 + 288) (gb_slots L stp w296 w304 w312 w320)
    /\ R = bt_upd s t FC DL' HP HL hm DP BC' OL' SL' mc
    /\ arr_len DL' = N /\ arr_len BC' = 16 /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC' i < 65536) /\ (forall i, 0 <= i < N -> 0 <= arr_get DL' i < 65536)
    /\ 0 <= OL' < 2^64 /\ 0 <= SL' < 2^64.

Lemma gbA_main : forall (s : deflate_state) (t : tree_id) (T N hm mc Fr OL SL : Z) (FC DL HP : arr) (HL : Z) (DP BC : arr) (h0 h1 h2 h3 h4 : list byte)
    (R1 : deflate_state * Z) (R : deflate_state)
    (w296 w304 w312 w320 : word) (x8 x9 x10 x11 x16 x17 x18 x19 x22 x23 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m T (u16s (avct FC DL N)) -> u32arr bosegs m (dl_As L + 3008) (av32 HP 573) -> u8arr bosegs m (dl_As L + 2976) (u16s (av16 BC 16)) ->
  rw_cells bosegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  rw_cells bosegs m (bv_unsigned x9 + 288) (gb_slots L (STP_A t) w296 w304 w312 w320) ->
  mem_inv bosegs m -> (forall m', munch (Wgb L T N) m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N = tsize t -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 -> arr_len BC = 16 ->
  0 <= hm <= 570 -> -1 <= mc < sd_elems t -> (forall k, hm + 1 <= k < 573 -> 0 <= arr_get HP k < N) ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) ->
  (forall i, 0 <= i < N -> 0 <= arr_get DL i < 65536) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> 0 <= OL < 2^64 -> 0 <= SL < 2^64 ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> T mod 4 = 0 ->
  R1 = gen_bitlen_loop1 573 (bt_upd s t FC DL HP HL hm DP BC OL SL mc) t mc (sd_extra_base t) (sd_max_length t) (hm + 1) 0 ->
  gb1_ok t mc 573 (bt_upd s t FC DL HP HL hm DP BC OL SL mc) (hm + 1) 0 ->
  (forall X10 ovf, R1 = (X10, ovf) -> ovf <> 0 ->
     gb2_ok (sd_max_length t) 573 X10 ovf /\ gb3_ok t mc (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 X10 (sd_max_length t) ovf) (sd_max_length t) 573) ->
  R = gb_tail t mc R1 ->
  evt bosegs (gbA_main_post L s t T N hm mc Fr (STP_A t) FC HP HL DP R w296 w304 w312 w320 x8 x9 gp tp F fc m)
      (MS (agbR L T (hm + 1) 0 (sd_extra_base t) mc (sd_max_length t) (XP_A t) x8 x9 x10 x11 x16 x17 x18 x19 x22 x23 x29 x30 gp tp) F (wz GB_HEAD) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros ARR HPA BLC GD FR MI AM RT1 RT2 EN LFC LDL LHP LBC Rhm Rmc RHP RBC RDL RFC ROL RSL SP9 SPH AL4 ER1 OK1 OK23 ER.
  pose proof (munch_refl (Wgb L T N) m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  assert (RE : sd_extra_base t <= 257 /\ 0 <= sd_extra_base t /\ 19 <= sd_elems t <= 286 /\ 7 <= sd_max_length t <= 15 /\ N = 2 * sd_elems t + 1)
    by (subst N; destruct t; cbn [sd_extra_base sd_elems sd_max_length tsize]; unfold LITERALS, L_CODES, D_CODES, BL_CODES, MAX_BITS, MAX_BL_BITS; lia).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (av32_zlength HP 573 ltac:(lia)) as L32. pose proof (av16_zlength BC 16 ltac:(lia)) as L16.
  pose proof (bt_sub_fp_refl (Wgb L T N)) as SUBr.
  assert (SUB2 : sub_fp (Wg2 L) (Wgb L T N)) by sub_fp_tac.
  assert (SUB3 : sub_fp (Wg3 L T N) (Wgb L T N)) by sub_fp_tac.
  assert (SUB0 : sub_fp [] (Wgb L T N)) by (intros xx Hxx; exact I).
  unfold bD_cells in GD.
  callx (gbA_loop RT AF Σ L LAY INs 573 s t T N (hm + 1) 0 mc (STP_A t) (XP_A t) Fr OL SL FC DL HP HL hm DP BC h0 h1 h2 h3 h4 R1 m) drop ARR BLC GD FR.
  1:{ exact ARR. } 1:{ exact HPA. } 1:{ exact BLC. } 1:{ unfold bD_cells; exact GD. } 1:{ exact FR. } 1:{ exact MI. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM. }
  1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact EN. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LHP. } 1:{ exact LBC. }
  1:{ exact (xbits_viewA_of RT AF Σ t). } 1:{ exact (stree_viewnA_of RT AF Σ t). }
  1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact Rmc. } 1:{ exact RHP. } 1:{ exact RBC. } 1:{ exact RDL. } 1:{ exact RFC. } 1:{ exact ROL. } 1:{ exact RSL. }
  1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact AL4. } 1:{ exact ER1. } 1:{ exact OK1. }
  match goal with H : R1 = (bt_upd _ _ _ ?dl' _ _ _ _ ?bc' ?ol' ?sl' _, ?ovf') |- _ => rename H into ER1'; clear ER1 end.
  unfold agbR, GB_EXIT. zstep. br_cases K.
  -
    lazymatch type of ER1' with R1 = (?X, ?o) => rewrite ER1' in ER; replace o with 0 in ER by lia; rewrite gb_tail_0 in ER end.
    apply evt_done. unfold gbA_main_post, GC_ENTRY. exn_21.
    match goal with HT : u8arr bosegs ?mm T (u16s (avct FC ?dl' N)), HB : u8arr bosegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)),
                     HG : rw_cells bosegs ?mm (dl_As L + 5881) (bD_cells L s ?ol' ?sl' ?g0 ?g1 ?g2 ?g3 ?g4) |- _ =>
      exists dl', bc', ol', sl', g0, g1, g2, g3, g4; eexists;
      split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact HT|]; split; [exact HB|]; split; [exact HG|];
      split; [eassumption|]; split; [exact ER|] end.
    repeat (split; [assumption|]). assumption.
  -
    lazymatch type of ER1' with R1 = (?X, ?o) => destruct (OK23 X o ER1' ltac:(lia)) as [OK2 OK3]; rewrite ER1' in ER; rewrite (gb_tail_nz t mc X o) in ER by lia end.
    unfold GL2_SETUP.
    lazymatch type of ER1' with R1 = (?X, ?o) => name_term R2 ER2 (gen_bitlen_loop2 573 X (sd_max_length t) o) end.
    match goal with HB : u8arr bosegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)), HT : u8arr bosegs ?mm T (u16s (avct FC ?dl' N)) |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (av16_zlength bc' 16 ltac:(lia)) as L16'; pose proof (avct_zlength FC dl' N ltac:(lia)) as LCT' end.
    lazymatch type of ER1' with R1 = (_, ?o) =>
      callx (gl2A_setup L LAY T o (sd_extra_base t) mc (sd_max_length t) (XP_A t)) drop SUB0 end.
    1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    lazymatch type of ER1' with R1 = (bt_upd _ _ _ ?dl' _ _ _ _ ?bc' ?ol' ?sl' _, ?o) =>
    lazymatch goal with HB : u8arr bosegs ?mm (dl_As L + 2976) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      callx (gl2A_loop RT AF Σ L LAY INs 573 s t T o mc (sd_max_length t) FC dl' HP HL hm DP bc' ol' sl' R2 mm) drop HB end end.
    1:{ eassumption. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
    1:{ match goal with MUx : munch _ m ?mm, WMx : wmono bosegs m ?mm |- _ => exact (AM_shift RT Σ _ _ _ _ SUB2 MUx WMx AM) end. }
    1:{ assumption. } 1:{ assumption. } 1:{ reflexivity. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact ER2. } 1:{ exact OK2. }
    match goal with H : R2 = bt_upd _ _ _ _ _ _ _ _ _ _ _ _ |- _ => rewrite H in ER, OK3; clear H ER2 end.
    match goal with HB : u8arr bosegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)) |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (av16_zlength bc' 16 ltac:(lia)) as L16'' end.
    lazymatch type of ER1' with R1 = (_, ?o) =>
    lazymatch goal with HF : rw_cells bosegs ?mm (bv_unsigned x9 + 288) (gb_slots _ _ _ _ _ _) |- _ =>
      callx (g3A_setup L LAY T _ mc (sd_max_length t) (STP_A t) w296 w304 w312 w320) drop SUB2 end end.
    1:{ eassumption. } 1:{ eassumption. } 1:{ lia. } 1:{ exact SP9. } 1:{ exact SPH. }
    lazymatch type of ER1' with R1 = (bt_upd _ _ _ ?dl' _ _ _ _ _ ?ol' ?sl' _, _) =>
    lazymatch goal with HB : u8arr bosegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)), HG : rw_cells bosegs ?mm' (dl_As L + 5881) (bD_cells L s _ _ ?g0 ?g1 ?g2 ?g3 ?g4),
      HT : u8arr bosegs ?mm'' T _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      callx (g3A_loop RT AF Σ L LAY INs (Z.to_nat (sd_max_length t)) s t T N (sd_max_length t) (sd_max_length t) 573 mc ol' sl' FC dl' HP HL hm DP bc' g0 g1 g2 g3 g4 R mm) drop HT HG end end.
    1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
    1:{ match goal with MUx : munch _ m ?mm, WMx : wmono bosegs m ?mm |- _ => exact (AM_shift RT Σ _ _ _ _ SUB3 MUx WMx AM) end. }
    1:{ exact RT1. } 1:{ exact RT2. } 1:{ lia. } 1:{ exact LFC. } 1:{ assumption. } 1:{ exact LHP. } 1:{ assumption. }
    1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ assumption. } 1:{ assumption. } 1:{ exact RFC. } 1:{ assumption. } 1:{ exact AL4. } 1:{ exact ER. } 1:{ exact OK3. }
    unfold ag3R. apply evt_done. unfold gbA_main_post. exn_21.
    match goal with HT : u8arr bosegs ?mm T (u16s (avct FC ?dl'' N)), HB : u8arr bosegs ?mm (dl_As L + 2976) (u16s (av16 ?bc'' 16)),
                     HG : rw_cells bosegs ?mm (dl_As L + 5881) (bD_cells L s ?ol'' ?sl'' ?g0 ?g1 ?g2 ?g3 ?g4) |- _ =>
      exists dl'', bc'', ol'', sl'', g0, g1, g2, g3, g4; eexists;
      split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact HT|]; split; [exact HB|]; split; [exact HG|];
      split; [eassumption|]; split; [assumption|] end.
    repeat (split; [assumption|]). all: lia.
Qed.

Ltac join2 H1 H2 :=
  let J := fresh "J" in
  lazymatch type of H1 with rw_cells _ ?m ?A ?l1 => lazymatch type of H2 with rw_cells _ _ ?B ?l2 =>
    assert (J : rw_cells bosegs m A (l1 ++ l2))
      by (apply (proj2 (rw_cells_app m A l1 l2)); split; [exact H1| replace (A + Z.of_nat (cells_size l1)) with B by (cbn [cells_size csize Nat.add]; lia); exact H2]);
    clear H1 H2; cbn [app] in J; rename J into H1 end end.
Ltac split_at H k H2 :=
  lazymatch type of H with rw_cells _ ?m ?A ?l =>
    let l1 := eval cbn [firstn skipn] in (firstn k l) in let l2 := eval cbn [firstn skipn] in (skipn k l) in
    let J := fresh "J" in
    pose proof (proj1 (rw_cells_app m A l1 l2) H) as [J H2]; clear H; rename J into H; cbn [cells_size csize Nat.add] in H2 end.

Definition bt_partB2A_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HM mc Fr : Z) (HP7 DP : arr) (R : deflate_state) (js j352 : list byte)
    (x8 x9 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 : word) FC' DL' BC' OL' SL' g0 g1 g2 g3 g4 junk' m',
    ms' = MS (mkR x1 x9 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (dl_As L + 2976)) x22 x23 x24 x25 x26 (wz SHB) (wz (Z.shiftr Fr 3 + SHB)) (wz T) (wz mc) (wz (Fr + 32)))
             F (wz GC_EXIT) fc None m' (seg_rom bosegs)
    /\ munch (WpB2 L T N Fr) m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' T (u16s (avct FC' DL' N)) /\ u32arr bosegs m' (dl_As L + 3008) (av32 HP7 573) /\ u8arr bosegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ rw_cells bosegs m' (dl_As L + 5300) [C4 (wz 1); C4 (wz (HM - 1))] /\ rw_cells bosegs m' (dl_As L + 5881) (bD_cells L s OL' SL' g0 g1 g2 g3 g4)
    /\ rw_cells bosegs m' (bv_unsigned x9) (btB_slots L T Fr (STP_A t) mc j352)
    /\ rw_cells bosegs m' (Fr + 32) [CB 32 junk'] /\ rw_cells bosegs m' (Z.shiftr Fr 3 + SHB) (btF_sh1 js)
    /\ R = bt_upd s t FC' DL' HP7 1 (HM - 1) DP BC' OL' SL' mc /\ arr_len FC' = N /\ arr_len DL' = N /\ arr_len BC' = 16.

Lemma bt_partB2A : forall (s : deflate_state) (t : tree_id) (T N HM mc Fr OL SL : Z) (FC DL HP DP BC : arr) (h0 h1 h2 h3 h4 js junk j352 : list byte) (R : deflate_state)
    (x6 x7 x8 x9 x10 x13 x16 x17 x18 x19 x22 x23 x26 x28 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  let HP7 := arr_set HP (HM - 1) (arr_get HP 1) in
  let X7 := bt_upd s t FC DL HP7 1 (HM - 1) DP BC OL SL mc in
  let X9 := bt_upd s t FC (arr_set DL (arr_get HP 1) (wrap16 0)) HP7 1 (HM - 1) DP (arr_fill BC 0 16 0) OL SL mc in
  u8arr bosegs m T (u16s (avct FC DL N)) -> u32arr bosegs m (dl_As L + 3008) (av32 HP7 573) -> rw_cells bosegs m (dl_As L + 2976) (c2s (repeat (wz 0) 16)) ->
  rw_cells bosegs m (dl_As L + 5300) [C4 (wz 1); C4 (wz (HM - 1))] -> rw_cells bosegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  rw_cells bosegs m (bv_unsigned x9) (btB_slots L T Fr (STP_A t) mc j352) ->
  rw_cells bosegs m (Fr + 32) [CB 32 junk] -> rw_cells bosegs m (Z.shiftr Fr 3 + SHB) (btF_sh0 js) ->
  mem_inv bosegs m -> (forall m', munch (WpB2 L T N Fr) m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N = tsize t -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 -> arr_len BC = 16 ->
  1 <= HM <= 571 -> 0 <= arr_get HP 1 < N -> -1 <= mc < sd_elems t ->
  (forall k, HM - 1 + 1 <= k < 573 -> 0 <= arr_get HP7 k < N) ->
  (forall i, 0 <= i < N -> 0 <= arr_get DL i < 65536) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> 0 <= OL < 2^64 -> 0 <= SL < 2^64 ->
  0 < Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 -> 0xc3928 <= Z.shiftr Fr 3 + SHB ->
  (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) -> (dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) ->
  (Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> Fr + 128 <= bv_unsigned x9 -> Z.shiftr Fr 3 + SHB + 16 <= bv_unsigned x9 -> T mod 4 = 0 ->
  gb1_ok t mc 573 X9 (HM - 1 + 1) 0 ->
  (forall X10 ovf, gen_bitlen_loop1 573 X9 t mc (sd_extra_base t) (sd_max_length t) (HM - 1 + 1) 0 = (X10, ovf) -> ovf <> 0 ->
     gb2_ok (sd_max_length t) 573 X10 ovf /\ gb3_ok t mc (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 X10 (sd_max_length t) ovf) (sd_max_length t) 573) ->
  (forall i, 0 <= i <= mc -> 0 <= Len (gen_bitlen X7 t) t i <= 15) ->
  R = gen_codes (gen_bitlen X7 t) t mc ->
  evt bosegs (bt_partB2A_post L s t T N HM mc Fr HP7 DP R js j352 x8 x9 gp tp F fc m)
      (MS (mkR (wz T) x9 gp tp (wz (sd_extra_base t)) x6 x7 x8 x9 x10 (wz (SDA_A t + 24)) (wz (XP_A t)) x13 (wz (sd_max_length t)) (wz (dl_As L + 5304)) x16 x17 x18 x19
               (wz (dl_As L + 3008)) (wz (dl_As L + 2976)) x22 x23 (wz T) (wz mc) x26 (wz SHB) x28 x29 x30 (wz (dl_As L + 3006))) F (wz GB_PRE2) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros HP7 X7 X9 ARR HPA BLC GC GD FRS NCJ SHF MI AM RT1 RT2 EN LFC LDL LHP LBC RHM Rh1 Rmc RHP RDL RFC ROL RSL F0 F64 FH SH0 SEPfs SEPsA SEPfA SP9 SPH SEPf9 SEPs9 AL4
    OK1 OK23 LEN ER. subst X7 X9.
  pose proof (munch_refl (WpB2 L T N Fr) m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  assert (RE : sd_extra_base t <= 257 /\ 0 <= sd_extra_base t /\ 19 <= sd_elems t <= 286 /\ 7 <= sd_max_length t <= 15 /\ N = 2 * sd_elems t + 1)
    by (subst N; destruct t; cbn [sd_extra_base sd_elems sd_max_length tsize]; unfold LITERALS, L_CODES, D_CODES, BL_CODES, MAX_BITS, MAX_BL_BITS; lia).
  assert (LHP7 : arr_len HP7 = 573) by (subst HP7; rewrite arr_len_set; exact LHP).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (av32_zlength HP7 573 ltac:(lia)) as L32. pose proof (av16_zlength (arr_fill BC 0 16 0) 16 ltac:(lia)) as L16.

  apply u16arr_of_cells in BLC. change (u8arr bosegs m (dl_As L + 2976) (u16s (repeat (wz 0) 16))) in BLC. rewrite <- (av16_fill0 BC LBC) in BLC.

  rewrite (gen_bitlen_flat s t FC DL HP7 1 (HM - 1) DP BC OL SL mc) in ER, LEN.
  assert (EH1 : arr_get HP7 (HM - 1) = arr_get HP 1) by (subst HP7; apply arr_get_set_same; lia). rewrite EH1 in ER, LEN.
  name_term R1 ER1 (gen_bitlen_loop1 573 (bt_upd s t FC (arr_set DL (arr_get HP 1) (wrap16 0)) HP7 1 (HM - 1) DP (arr_fill BC 0 16 0) OL SL mc) t mc
                       (sd_extra_base t) (sd_max_length t) (HM - 1 + 1) 0).
  name_term RB ERB (gb_tail t mc R1).
  assert (SUBp2 : sub_fp [(T, T + 4 * N)] (WpB2 L T N Fr)) by sub_fp_tac.
  assert (SUBm : sub_fp (Wgb L T N) (WpB2 L T N Fr)) by sub_fp_tac.
  assert (SUBg : sub_fp (WgcsA T N Fr) (WpB2 L T N Fr)) by sub_fp_tac.
  hide SEPfs. hide SEPsA. hide SEPfA.
  unfold bD_cells in GD. unfold btF_sh0 in SHF.

  pose proof (conj NCJ SHF) as PKF. clear NCJ SHF. pose proof (munch_refl (Wgb L T N) m) as MUf.
  callx (gbA_pre2 RT AF Σ L LAY INs t T N HM mc Fr (arr_get HP 1) FC DL HP7 j352) drop ARR FRS.
  1:{ exact ARR. } 1:{ exact HPA. } 1:{ exact GC. } 1:{ exact FRS. } 1:{ exact MI. } 1:{ exact (AM_shift RT Σ _ _ _ _ SUBp2 MU WM AM). }
  1:{ exact RT1. } 1:{ exact RT2. } 1:{ qlia. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LHP7. }
  1:{ exact RHM. } 1:{ symmetry; exact EH1. } 1:{ exact Rh1. } 1:{ qlia. } 1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact AL4. }

  match goal with H : rw_cells bosegs ?mm (bv_unsigned x9) (btB_slots _ _ _ _ _ _) |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    rename H into FRS1; unfold btB_slots, shl in FRS1; cbv zeta in FRS1;
    pose proof (munch_refl (Wgb L T N) mm) as MUs; pose proof (wmono_refl bosegs mm) as WMs end.
  split_at FRS1 36%nat FRg. split_at FRg 7%nat FRr.
  replace (bv_unsigned x9 + 288 + 56) with (bv_unsigned x9 + 344) in FRr by lia.
  pose proof (conj FRS1 FRr) as PKS. clear FRS1 FRr.
  pose proof (avct_zlength FC (arr_set DL (arr_get HP 1) (wrap16 0)) N ltac:(qlia)) as LCT'.
  unfold agbR. reg_as (573 - HM) (573 - (HM - 1 + 1)). reg_as (4 * HM) (4 * (HM - 1 + 1)).
  lazymatch goal with HT : u8arr bosegs ?mm T _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    callx (gbA_main s t T N (HM - 1) mc Fr OL SL FC (arr_set DL (arr_get HP 1) (wrap16 0)) HP7 1 DP (arr_fill BC 0 16 0) h0 h1 h2 h3 h4 R1 RB
             (wz (dl_As L + 2976 + 4)) (wz T) (wz (dl_As L + 5304)) (wz (dl_As L + 2976 + 2))) drop HT BLC GD FRg end.
  1:{ eassumption. } 1:{ eassumption. } 1:{ exact BLC. } 1:{ unfold bD_cells; exact GD. } 1:{ unfold gb_slots; exact FRg. } 1:{ eassumption. }
  1:{ match goal with MUx : munch _ m ?mm, WMx : wmono bosegs m ?mm |- _ => exact (AM_shift RT Σ _ _ _ _ SUBm MUx WMx AM) end. }
  1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact EN. } 1:{ exact LFC. } 1:{ rewrite arr_len_set; exact LDL. } 1:{ exact LHP7. } 1:{ rewrite arr_len_fill; exact LBC. }
  1:{ qlia. } 1:{ exact Rmc. } 1:{ exact RHP. } 1:{ intros i Hi; apply blc_zero_range; [exact LBC| exact Hi]. }
  1:{ apply arr_set_range16; exact RDL. } 1:{ exact RFC. } 1:{ exact ROL. } 1:{ exact RSL. } 1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact AL4. }
  1:{ exact ER1. } 1:{ exact OK1. } 1:{ exact OK23. } 1:{ exact ERB. }
  match goal with H : RB = bt_upd _ _ _ ?dl' _ _ _ _ ?bc' _ _ _ |- _ => rewrite H in ER, LEN; clear H ERB;
    pose proof (avct_zlength FC dl' N ltac:(qlia)) as LCT''; pose proof (av16_zlength bc' 16 ltac:(qlia)) as L16'' end.
  match goal with HG : rw_cells bosegs _ (dl_As L + 5881) (bD_cells _ _ _ _ _ _ _ _ _) |- _ => unfold bD_cells in HG end.
  destruct PKF as [NCJ SHF]. destruct PKS as [FRS1 FRr].
  lazymatch type of MUf with munch ?W ?ma ?mb =>
    apply (rw_cells_transport bosegs W ma mb) in NCJ; [| exact MUf| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPfA RT1 RT2 RE Rs; unfold hideP in *; lia];
    apply (rw_cells_transport bosegs W ma mb) in SHF; [| exact MUf| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPsA RT1 RT2 RE Rs; unfold hideP in *; lia] end.
  lazymatch type of MUs with munch ?W ?ma ?mb =>
    apply (rw_cells_transport bosegs W ma mb) in FRS1; [| exact MUs| exact WMs| cbn [disjoint_from cells_size csize Nat.add length]; clear - SP9 RT1 RT2 RE Rs; lia];
    apply (rw_cells_transport bosegs W ma mb) in FRr; [| exact MUs| exact WMs| cbn [disjoint_from cells_size csize Nat.add length]; clear - SP9 RT1 RT2 RE Rs; lia] end.
  clear MUf MUs WMs.

  match goal with H : rw_cells bosegs _ (bv_unsigned x9 + 288) (gb_slots _ _ _ _ _ _) |- _ => rename H into FRg2; unfold gb_slots in FRg2 end.
  join2 FRS1 FRg2. join2 FRS1 FRr.

  lazymatch goal with HB : u8arr bosegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)), HG : rw_cells bosegs ?mm (dl_As L + 5881) _,
                      HP' : u32arr bosegs ?mm (dl_As L + 3008) _, HC : rw_cells bosegs ?mm (dl_As L + 5300) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (av16_zlength bc' 16 ltac:(qlia)) as L16g;
    pose proof (conj HP' (conj HC (conj HG HB))) as PKS2; clear HP' HC HG; pose proof (munch_refl (WgcsA T N Fr) mm) as MUg; pose proof (wmono_refl bosegs mm) as WMg end.
  lazymatch goal with HT : u8arr bosegs ?mm T (u16s (avct FC ?dl' N)), HB : u8arr bosegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)),
                      HN : rw_cells bosegs ?mm (Fr + 32) _, HS : rw_cells bosegs ?mm (Z.shiftr Fr 3 + SHB) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
  lazymatch type of ER with R = gen_codes (bt_upd _ _ _ _ _ _ _ _ _ ?ol' ?sl' _) _ _ =>
    callx (gcsA_phase RT AF Σ L LAY INs s t T N mc Fr (STP_A t) FC dl' HP7 1 (HM - 1) DP bc' ol' sl' mc R js junk j352) drop HT HB HN HS FRS1 end end.
  1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ unfold btF_sh0; eassumption. } 1:{ unfold btB_slots, shl; cbv zeta; exact FRS1. } 1:{ eassumption. }
  1:{ match goal with MUx : munch _ m ?mm, WMx : wmono bosegs m ?mm |- _ => exact (AM_shift RT Σ _ _ _ _ SUBg MUx WMx AM) end. }
  1:{ exact RT1. } 1:{ exact RT2. } 1:{ qlia. } 1:{ exact LFC. } 1:{ assumption. } 1:{ assumption. } 1:{ assumption. } 1:{ exact RFC. }
  1:{ exact F0. } 1:{ exact F64. } 1:{ exact FH. } 1:{ exact SH0. } 1:{ exact SEPfs. } 1:{ exact SEPsA. } 1:{ exact SEPfA. }
  1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SEPf9. } 1:{ exact SEPs9. } 1:{ exact AL4. } 1:{ qlia. }
  1:{ intros i Hi. specialize (LEN i Hi). rewrite bt_Len in LEN. exact LEN. } 1:{ exact ER. }
  destruct PKS2 as (HPA & GC & GD2 & BLC2).
  lazymatch type of MUg with munch ?W ?ma ?mb =>
    apply (u32arr_transport bosegs W ma mb) in HPA; [| exact MUg| exact WMg| cbn [disjoint_from]; clear - L32 SEPfA SEPsA RT1 RT2 RE Rs F0; unfold hideP in *; lia];
    apply (rw_cells_transport bosegs W ma mb) in GC; [| exact MUg| exact WMg| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPfA SEPsA RT1 RT2 RE Rs F0; unfold hideP in *; lia];
    apply (rw_cells_transport bosegs W ma mb) in GD2; [| exact MUg| exact WMg| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPfA SEPsA RT1 RT2 RE Rs F0; unfold hideP in *; lia];
    apply (u8arr_transport bosegs W ma mb) in BLC2; [| exact MUg| exact WMg| cbn [disjoint_from]; clear - L16g SEPfA SEPsA RT1 RT2 RE Rs F0; unfold hideP in *; lia] end.
  clear MUg WMg.
  apply evt_done. unfold bt_partB2A_post. exn_20.
  match goal with HT : u8arr bosegs ?mm T (u16s (avct ?fc' ?dl' N)), HB : u8arr bosegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)),
                   HG : rw_cells bosegs ?mm (dl_As L + 5881) [CB 7 ?g0; _; _; _; _; CB 4 ?g1; _; _; _; _; _; CB 2 ?g2; _; CB 4 ?g3; _; _; CB 4 ?g4; _], HN : rw_cells bosegs ?mm (Fr + 32) [CB 32 ?jk],
                   E : R = bt_upd _ _ _ _ _ _ _ _ _ ?ol' ?sl' _ |- _ =>
    exists fc', dl', bc', ol', sl', g0, g1, g2, g3, g4, jk; eexists;
    split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact HT|]; split; [eassumption|]; split; [exact HB|];
    split; [eassumption|]; split; [unfold bD_cells; exact HG|]; split; [eassumption|]; split; [exact HN|]; split; [eassumption|]; split; [exact E|] end.
  repeat (split; [first [assumption | rewrite arr_len_set; assumption]|]). assumption.
Qed.
End PB.
