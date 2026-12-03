(* unit-d            B 1.4 (b7 pre-pin view bytes): shz_sc also tries unfold hid in *; lia (HIDIMPL: the shadow side condition of the pending-buffer store needs the hid-wrapped ROOM), as the A 1.4 editions; source md5                                  *)
(* W5BD clone (                         ,                       ): W5BR/G/Z_trfbA12.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trfbA12.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trfbA12.v from live:BOBB/Z_trfbA12.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 99f32aa3f596c1313451ca7e00d9239d *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_tr_fb5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreesTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BitsModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BitsModel2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TrSmallModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FlushBlockModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_trrod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trfbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trfbA11.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] | solve [ unfold hid in *; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)


(* w5b-carry P4: the RT text's asegs notation dropped *)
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
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Definition TFB_BLH : Z := 0x99980.
Definition TFB_BLB : Z := 0x99990.
Definition TFB_BLJ : Z := 0x99b0c.
Definition TFB_BLX : Z := 0x99bc4.

Section BLO.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Lemma blo_shadowA : forall (mm : mem) (E : Z) (a : word), ART RT Σ mm -> Z_BL_ORDER <= E < Z_BL_ORDER + 19 -> a = wz (Z.shiftr E 3 + SHB) ->
  exists b : byte, ov_read_bytes bosegs mm a 1 = Some [b] /\ (bv_unsigned b = 0 \/ (0 < bv_unsigned b < 8 /\ E mod 8 < bv_unsigned b)).
Proof using AF.
  intros mm E a HA HE ->.
  pose proof (proj1 (List.Forall_forall _ _) (af_acc_lits RT AF Σ mm HA) _ acc_lits_bl_order) as ACC. cbn [fst snd] in ACC.
  destruct (ACC (E - Z_BL_ORDER) ltac:(lia)) as (b & HB & OK). clear ACC.
  replace (Z_BL_ORDER + (E - Z_BL_ORDER)) with E in HB, OK by lia.
  exists b. split.
  - apply (u8ro_read bosegs mm (shad E) [b] 0 b); [exact HB| reflexivity| lia| unfold wa, shad; rewrite Z.shiftr_div_pow2 by lia; f_equal; change (2 ^ 3) with 8; unfold Z_BL_ORDER in HE; lia].
  - unfold sh_ok in OK. exact OK.
Qed.

Definition bloR (last lcodes dmax r trips BV spb : Z) (x1 x15 x18 x20 x27 gp tp : word) : bvmap 5 word :=
  mkR x1 (wz spb) gp tp (wz trips) (wz (dl_As L + 2748)) (wz 14) (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40))
      (wz (Z_BL_ORDER + r)) x15 (wz (gsh (dl_As L + 5940))) (wz lcodes) x18 (wz dmax) x20 (wz (gsh (dl_As L + 16))) (wz SHB) (wz (dl_As L + 2047))
      (wz (gsh (dl_As L + 40))) (wz 16) (wz BV) x27 (wz 31) (wz (18446744073709551615 - (dl_As L + 2748))) (wz (Z_BL_ORDER + r)) (wz (gsh (dl_As L + 5936))).

Definition tfb_bloA_init_post (s : deflate_state) (last lcodes dmax mb BV spb : Z) (PB : arr) (PD : Z) (wbb : word) (j0 : list byte) (c16 : cell)
    (x1 x20 x27 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists m',
    ms' = MS (bloR last lcodes dmax 0 (mb + 1) BV spb x1 (wz mb) (wz 1) x20 x27 gp tp) F (wz TFB_BLH) fc None m' (seg_rom bosegs)
    /\ munch [(spb + 8, spb + 16)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ rw_cells bosegs m' spb [CB 8 j0; C8 (wz 1); c16].

Lemma tfb_bloA_init : forall (s : deflate_state) (last lcodes dmax mb BV spb : Z) (PB : arr) (PD : Z) (wbb : word) (j0 j8 : list byte) (c16 : cell)
    (x1 x6 x7 x14 x18 x20 x21 x24 x25 x27 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> mem_inv bosegs m -> rw_cells bosegs m spb [CB 8 j0; CB 8 j8; c16] -> csize c16 = 8%nat ->
  0 <= spb -> spb + 128 <= 2^47 -> dl_As L + 5968 <= spb -> dl_Ab L + 4 * lbG <= spb ->
  evt bosegs (tfb_bloA_init_post s last lcodes dmax mb BV spb PB PD wbb j0 c16 x1 x20 x27 gp tp F fc m)
      (MS (mkR x1 (wz spb) gp tp (wz (mb + 1)) x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
               (wz (gsh (dl_As L + 5940))) (wz lcodes) x18 (wz dmax) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 (wz BV) x27 x28 x29 x30 x31)
          F (wz TFB_BLO) fc None m (seg_rom bosegs)).
Proof using LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH MI FR SZ16 Rsp0 Rsp1 Bs Bb. unfold TFB_BLO.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  pose proof (munch_refl [(spb + 8, spb + 16)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (ESP : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  assert (E30 : Z.land (dl_As L + 5936) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  open_EM EMH.
  zstep. try reg_as (dl_As L + 2047 + 701) (dl_As L + 2748). zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. rewrite (zb_lxor_ones (dl_As L + 2748)) by lia. zstep. zstep. zstep.
  replace (Z.land (dl_As L + 5936) 7 + 1) with 1 by (rewrite E30; reflexivity).
  zs.
  zstep. zstep. zstep. zstep.
  apply evt_done. unfold tfb_bloA_init_post, bloR, TFB_BLH, Z_BL_ORDER. replace (145696 + 0) with 145696 by lia. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact FR].
Qed.

Definition tfb_bloA_iter_post (s : deflate_state) (last lcodes dmax r trips spb : Z) (PB : arr) (PD BB BV : Z)
    (gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x15 x18 x20 x27 wbb pcx m',
    ms' = MS (bloR last lcodes dmax (r + 1) (trips - 1) BV spb x1 x15 x18 x20 x27 gp tp) F (wz pcx) fc None m' (seg_rom bosegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16
    /\ ((pcx = TFB_BLH /\ trips - 1 <> 0) \/ (pcx = TFB_BLX /\ trips - 1 = 0)).

Ltac blo_fin MU WM GA GD Gpend LOW SIDE RW :=
  apply evt_done; unfold tfb_bloA_iter_post, bloR, sbF_PB, sbF_PD, sbF_BB, sbF_BV; RW; exn_8;
  split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [close_EM GA GD Gpend|]; split; [LOW|];
  SIDE; split; [reflexivity| lia].

Lemma tfb_bloA_body : forall (s : deflate_state) (bfc bdl : arr) (last lcodes dmax r trips V spb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 x15 x18 x20 x27 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  V = arr_get bdl (arr_get bl_order_a r) ->
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bosegs m ->
  munch (Wem L lbG) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wem L lbG) m0 (dl_As L + 2748) bfc bdl 39 -> 0 <= r <= 18 -> 1 <= trips < 2^32 -> 0 <= spb < 2^47 ->
  0 <= V < 16 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= 4 * lbG) ->
  evt bosegs (tfb_bloA_iter_post s last lcodes dmax r trips spb (sbF_PB PB PD BB BV V 3) (sbF_PD PD BV 3) (sbF_BB BB BV V 3) (sbF_BV BV 3) gp tp F fc m0)
      (MS (bloR last lcodes dmax r trips BV spb x1 x15 x18 x20 x27 gp tp) F (wz TFB_BLB) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EV EMH HBB MI MU WM AM RDB Rr Rtr Rspb RV RBV RPD ROOM. unfold bloR, TFB_BLB.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  pose proof (bl_order_bound r) as Ro.
  assert (ESP : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  open_EM EMH.
  destruct (RDB m MU WM MI (arr_get bl_order_a r) ltac:(lia)) as [_ RDl]. rewrite <- EV in RDl.
  pose proof (u8ro_read bosegs m Z_BL_ORDER (av8 bl_order_a 19) r _ (wa (Z_BL_ORDER + r)) (rod_bl_order m MI) (av8_nth bl_order_a 19 r ltac:(lia)) ltac:(lia) eq_refl) as RDo.
  unfold Z_BL_ORDER in *.
  zsb. rewrite (bv8_small (arr_get bl_order_a r)) by lia.
  zs2. shl_norm.
  zstep. br_cases K.
  -
    ustep TFB_TRAP. gF.
    zstep. zstep. try reg_as (dl_As L + 2748 + arr_get bl_order_a r * 4 + 2) (dl_As L + 2748 + 4 * arr_get bl_order_a r + 2).
    ck3. sl.
    zstep. zs. rewrite (zx16_small V) by lia. clear EV. sl.
    zs. zs. zstep. sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zs. zstep. zstep. zstep. replace (145696 + r + 1) with (145696 + (r + 1)) by lia.
    zstep. br_cases_s K2.
    + blo_fin MU WM GA GD Gpend ltac:(exact LO) ltac:(left) ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 3) BV)) by lia).
    + zstep. blo_fin MU WM GA GD Gpend ltac:(exact LO) ltac:(right) ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 3) BV)) by lia).
  -
    ustep TFB_TRAP.
    zstep. zstep. try reg_as (dl_As L + 2748 + arr_get bl_order_a r * 4 + 2) (dl_As L + 2748 + 4 * arr_get bl_order_a r + 2).
    ck3. sl.
    gF.
    zs. rewrite (zx16_small V) by lia. clear EV.
    zstep. zstep. shl_g0. gF.
    zstep. sl.
    zs. zs. zstep. sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs.
    zstep. sl. zstep. sl.
    zstep. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TFB_TRAP. gF.
    ck3. sl.
    pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zstep. sl. zstep. sl.
    zstep. zstep. rd_c2 GD 55%nat 1. zsb. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TFB_TRAP. gF.
    ck3. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs.
    zstep. zs2. gF. zs2. gF.
    zstep. sl.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs2. zs. zstep. br_true.
    reg_as (BV + -13) (BV + 3 - 16).
    zstep. sl. zs. zstep. zstep. zstep. replace (145696 + r + 1) with (145696 + (r + 1)) by lia.
    zstep. br_cases_s K2.
    + blo_fin MU WM GA GD Gpend ltac:(apply lo16_unsigned_wz) ltac:(left) ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 3) BV)) by lia).
    + zstep. blo_fin MU WM GA GD Gpend ltac:(apply lo16_unsigned_wz) ltac:(right) ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 3) BV)) by lia).
Qed.

Lemma tfb_bloA_iter : forall (s : deflate_state) (bfc bdl : arr) (last lcodes dmax r trips V spb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 x15 x18 x20 x27 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  V = arr_get bdl (arr_get bl_order_a r) ->
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bosegs m ->
  munch (Wem L lbG) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wem L lbG) m0 (dl_As L + 2748) bfc bdl 39 -> 0 <= r <= 18 -> 1 <= trips < 2^32 -> 0 <= spb < 2^47 ->
  0 <= V < 16 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= 4 * lbG) ->
  evt bosegs (tfb_bloA_iter_post s last lcodes dmax r trips spb (sbF_PB PB PD BB BV V 3) (sbF_PD PD BV 3) (sbF_BB BB BV V 3) (sbF_BV BV 3) gp tp F fc m0)
      (MS (bloR last lcodes dmax r trips BV spb x1 x15 x18 x20 x27 gp tp) F (wz TFB_BLH) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EV EMH HBB MI MU WM AM RDB Rr Rtr Rspb RV RBV RPD ROOM.
  destruct (blo_shadowA m (Z_BL_ORDER + r) _ (AM m MU WM) ltac:(unfold Z_BL_ORDER; lia) eq_refl) as (b & HR & OK).
  pose proof (bv_unsigned_in_range 8 b) as Rb8. unfold bv_modulus in Rb8.
  unfold bloR, TFB_BLH. unfold Z_BL_ORDER in *.
  zstep. zstep. zstep. rewrite (sxb_small b) by lia.
  zstep. destruct OK as [H0|(H1 & H2)].
  - rewrite H0. if_false. fold Z_BL_ORDER. eapply (tfb_bloA_body s bfc bdl last lcodes dmax r trips V spb PB PD BB BV wbb m0); eassumption.
  - replace (negb (bv_eqb (wz (bv_unsigned b)) (wz 0))) with true by (symmetry; apply Bool.negb_true_iff; unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia).
    cbv iota. zstep. rewrite land7 by lia. zstep. ifT_s.
    fold Z_BL_ORDER. eapply (tfb_bloA_body s bfc bdl last lcodes dmax r trips V spb PB PD BB BV wbb m0); eassumption.
Qed.

Lemma bl_calls_S : forall s r k, bl_calls s r (S k) = (arr_get (ds_bl_tree_dl s) (arr_get bl_order_a r), 3) :: bl_calls s (r + 1) k.
Proof. reflexivity. Qed.

Definition tfb_bloA_post (s : deflate_state) (last lcodes dmax spb : Z) (R : deflate_state)
    (gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x15 x18 x20 x27 r' wbb PB' PD' BB' BV' m',
    ms' = MS (bloR last lcodes dmax r' 0 BV' spb x1 x15 x18 x20 x27 gp tp) F (wz TFB_BLX) fc None m' (seg_rom bosegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ EM m' L wsG hsG lbG s PB' PD' wbb (wz BV') /\ bv_unsigned wbb mod 2^16 = BB' mod 2^16
    /\ R = upd4 s PB' PD' BB' BV' /\ 0 <= BV' <= 16 /\ 0 <= PD'.

Lemma tfb_bloA_loop : forall (k : nat) (s : deflate_state) (bfc bdl : arr) (last lcodes dmax r spb : Z) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV : Z) (wbb : word) (x1 x15 x18 x20 x27 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  bdl = ds_bl_tree_dl s ->
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bosegs m ->
  munch (Wem L lbG) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wem L lbG) m0 (dl_As L + 2748) bfc bdl 39 -> 0 <= r -> r + Z.of_nat (S k) <= 19 -> 0 <= spb < 2^47 ->
  (forall i, 0 <= i < 19 -> 0 <= arr_get bdl i < 16) ->
  0 <= BV <= 16 -> 0 <= PD ->
  sbs_ok (4 * lbG) (upd4 s PB PD BB BV) (bl_calls s r (S k)) ->
  R = sbs_run (upd4 s PB PD BB BV) (bl_calls s r (S k)) ->
  evt bosegs (tfb_bloA_post s last lcodes dmax spb R gp tp F fc m0)
      (MS (bloR last lcodes dmax r (Z.of_nat (S k)) BV spb x1 x15 x18 x20 x27 gp tp) F (wz TFB_BLH) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  induction k as [|k IH]; intros until m; intros Ebdl EMH HBB MI MU WM AM RDB Rr Rk Rspb RBd RBV RPD HSB ER.
  all: pose proof (bl_order_bound r) as Ro.
  all: rewrite bl_calls_S in HSB, ER; rewrite <- Ebdl in HSB, ER.
  all: apply sbs_ok_cons_flat in HSB; destruct HSB as (_ & ROOM & HSB2); rewrite sbs_run_cons_flat in ER.
  - eapply evt_cut; [eapply (tfb_bloA_iter s bfc bdl last lcodes dmax r _ (arr_get bdl (arr_get bl_order_a r)) spb PB PD BB BV wbb m0);
      [reflexivity| exact EMH| exact HBB| exact MI| exact MU| exact WM| exact AM| exact RDB| lia| lia| exact Rspb| apply RBd; lia| exact RBV| exact RPD| intros; apply ROOM; lia]|].
    intros ms' (y1 & y15 & y18 & y20 & y27 & wbb' & pcx & m' & -> & MU' & WM' & MI' & EM' & HBB' & EX).
    destruct EX as [[-> X]|[-> X]]; [exfalso; lia|].
    cbn [bl_calls sbs_run] in ER.
    apply evt_done. unfold tfb_bloA_post. replace (Z.of_nat 1 - 1) with 0 by lia. exn_12.
    split; [reflexivity|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact EM'|]. split; [exact HBB'|].
    split; [exact ER|]. split; [apply sbF_BV_range; [exact RBV| lia]| pose proof (sbF_PD_range PD BV 3 RPD); lia].
  - eapply evt_cut; [eapply (tfb_bloA_iter s bfc bdl last lcodes dmax r _ (arr_get bdl (arr_get bl_order_a r)) spb PB PD BB BV wbb m0);
      [reflexivity| exact EMH| exact HBB| exact MI| exact MU| exact WM| exact AM| exact RDB| lia| lia| exact Rspb| apply RBd; lia| exact RBV| exact RPD| intros; apply ROOM; lia]|].
    intros ms' (y1 & y15 & y18 & y20 & y27 & wbb' & pcx & m' & -> & MU' & WM' & MI' & EM' & HBB' & EX).
    destruct EX as [[-> X]|[-> X]]; [|exfalso; lia].
    replace (Z.of_nat (S (S k)) - 1) with (Z.of_nat (S k)) by lia.
    eapply (IH s bfc bdl last lcodes dmax (r + 1) spb R m0); [exact Ebdl| exact EM'| exact HBB'| exact MI'| exact MU'| exact WM'| exact AM| exact RDB| lia| lia| exact Rspb| exact RBd
      | apply sbF_BV_range; [exact RBV| lia]| pose proof (sbF_PD_range PD BV 3 RPD); lia| exact HSB2| exact ER].
Qed.
End BLO.
Arguments tfb_bloA_init_post : clear implicits.
Arguments tfb_bloA_iter_post : clear implicits.
Arguments tfb_bloA_post : clear implicits.
