(* unit-d            B 1.4 (b7 pre-pin view bytes): shz_sc also tries unfold hid in *; lia (HIDIMPL: the shadow side condition of the pending-buffer store needs the hid-wrapped ROOM), as the A 1.4 editions; source md5                                  *)
(* W5BD clone (                         ,                       ): W5BR/G/Z_trfbA11.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trfbA11.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trfbA11.v from live:BOBB/Z_trfbA11.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 8a212ecb4e1e93fafa053d72bec4544b *)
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_tr_cb3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreesTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BitsModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BitsModel2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TrSmallModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.CompressModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FlushBlockModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefFlushBlk13.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trinitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trfbA1.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] | solve [ unfold hid in *; lia ] ].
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
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Local Ltac shpc := lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac pc | |- _ => idtac "no-evt" end.
Local Ltac shregs := lazymatch goal with |- evt _ _ (MS ?R _ ?pc _ _ _ _) => idtac pc R | |- _ => idtac "no-evt" end.

Definition TFB_D2 : Z := 0x99460.
Definition TFB_D3 : Z := 0x9962c.
Definition TFB_D4 : Z := 0x997bc.
Definition TFB_BLO : Z := 0x9993c.

Section SITES.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Definition tfb_d1A_post (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x21 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x14 x17 x20 x28 x30 x31 wbb m',
    ms' = MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
                  (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
                  (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 (wz BV) x30 x31) F (wz TFB_D2) fc None m' (seg_rom bosegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_d1A : forall (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 sp gp tp x5 x6 x11 x12 x13 x14 x17 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bosegs m ->
  munch (Wem L lbG) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  0 <= last <= 1 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= 4 * lbG) ->
  evt bosegs (tfb_d1A_post s last mb (sbF_PB PB PD BB BV (last + 4) 3) (sbF_PD PD BV 3) (sbF_BB BB BV (last + 4) 3) (sbF_BV BV 3)
                x1 sp gp tp x21 x24 x25 x26 x27 F fc m0)
      (MS (mkR x1 sp gp tp x5 x6 (wz BV) (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) x11 x12 x13 x14 (wz mb) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
               (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31) F (wz TFB_DYN) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HBB MI MU WM AM Rl RBV RPD ROOM. unfold TFB_DYN.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  assert (EV : Z.land (last + 4) 65535 = last + 4) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).

  zstep. zs2. zstep. zstep. try reg_as (dl_As L + 5912 + 24) (dl_As L + 5936). zstep. zstep. zstep. zstep.
  zstep. br_cases K.
  -
    ustep TFB_TRAP. zstep. gF.
    ck3. sl. zs. zs. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zs.
    apply evt_done. unfold tfb_d1A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - 3) BV)) by lia. exn_10.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    ustep TFB_TRAP. zstep. gF.
    zstep. rewrite EV. zstep. zstep. shl_g0. gF.
    ck3. sl.
    zs. zs. zstep. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zstep. zstep. sl.
    ck3. sl.
    zstep. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TFB_TRAP. gF.
    ck3. sl.
    pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (last + 4)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zstep. sl. zstep. sl.
    zstep. zstep. rd_c2 GD 55%nat 1. zsb. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TFB_TRAP. gF.
    ck3. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (last + 4)) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (last + 4))) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs.
    zstep. zstep. zs2. gF. zs2. zstep. gF.
    zstep. sl.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (last + 4) (16 - BV) ltac:(lia)) as RSH.
    zs2. zs. zstep. br_true.
    reg_as (BV + -13) (BV + 3 - 16).
    zstep. sl. zs.
    apply evt_done. unfold tfb_d1A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - 3) BV)) by lia. exn_10.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition tfb_d2A_post (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x7 x14 x19 x20 x21 x28 x30 x31 wbb m',
    ms' = MS (mkR x1 sp gp tp (wz 65535) (wz (ds_d_max_code s + 1)) x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
                  (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz (ds_l_max_code s + 1))
                  (wz (dl_As L + 5912)) x19 x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 (wz BV) x30 x31) F (wz TFB_D3) fc None m' (seg_rom bosegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_d2A : forall (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (hB1 hB2 hB3 : list byte) (m0 : mem)
    (x1 sp gp tp x6 x7 x14 x17 x20 x21 x24 x25 x26 x27 x28 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bosegs m ->
  rw_cells bosegs m (dl_As L + 2904) (dsB_cells haI L s hB1 hB2 hB3) ->
  munch (Wem L lbG) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  256 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 16 -> 0 <= PD -> (11 < BV -> PD + 2 <= 4 * lbG) ->
  evt bosegs (tfb_d2A_post s last mb (sbF_PB PB PD BB BV (ds_l_max_code s - 256) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_l_max_code s - 256) 5) (sbF_BV BV 5)
                x1 sp gp tp x24 x25 x26 x27 F fc m0)
      (MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
               (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
               (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 (wz BV) x30 x31) F (wz TFB_D2) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HBB MI GB MU WM AM Rlm Rdm RBV RPD ROOM. unfold TFB_D2.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH. unfold dsB_cells in GB.
  set (V := ds_l_max_code s - 256).
  assert (EV : Z.land V 65535 = V) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).

  zstep. try reg_as (dl_As L + 2750 + 162) (dl_As L + 2912). ck3. sl. zs. zs2. gF.
  zstep. try reg_as (dl_As L + 2750 + 186) (dl_As L + 2936). ck3. sl. zs. zs2. gF.
  zs2. try reg_as (ds_l_max_code s + 1 + -257) V. try reg_as (ds_l_max_code s + 1 - 257) V. try reg_as (ds_l_max_code s + -256) V.

  zstep. zstep. zstep.
  zstep. br_cases K.
  -
    ustep TFB_TRAP. zstep. gF.
    ck3. sl. zs. zs. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zs.
    apply evt_done. unfold tfb_d2A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - 5) BV)) by lia. exn_10.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    ustep TFB_TRAP. zstep. gF.
    zstep. rewrite EV. zstep. zstep. shl_g0. gF.
    ck3. sl.
    zs. zs. zstep. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zstep. zstep. sl.
    ck3. sl.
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
    zstep. zstep. zs2. gF. zs2. zstep. gF.
    zstep. sl.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs2. zs. zstep. br_true.
    reg_as (BV + -11) (BV + 5 - 16).
    zstep. sl. zs.
    apply evt_done. unfold tfb_d2A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - 5) BV)) by lia. exn_10.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition tfb_d3A_post (s : deflate_state) (last mb spb : Z) (PB : arr) (PD BB BV : Z) (j0 j8 : list byte)
    (x1 gp tp x20 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x14 x21 x24 x28 x30 x31 wbb m',
    ms' = MS (mkR x1 (wz spb) gp tp (wz 65535) x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
                  (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz (ds_l_max_code s + 1))
                  (wz (dl_As L + 5912)) (wz (ds_d_max_code s)) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 (wz BV) x30 x31) F (wz TFB_D4) fc None m' (seg_rom bosegs)
    /\ munch ((spb + 16, spb + 24) :: Wem L lbG) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16
    /\ rw_cells bosegs m' spb [CB 8 j0; CB 8 j8; C8 (wz 0)].

Lemma tfb_d3A : forall (s : deflate_state) (last mb spb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (j0 j8 j16 : list byte) (m0 : mem)
    (x1 gp tp x7 x14 x19 x20 x21 x24 x25 x26 x27 x28 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bosegs m ->
  rw_cells bosegs m spb [CB 8 j0; CB 8 j8; CB 8 j16] -> 0 < spb -> spb + 128 < 2^47 -> spb mod 16 = 0 -> dl_As L + 5968 <= spb -> dl_Ab L + 4 * lbG <= spb ->
  munch ((spb + 16, spb + 24) :: Wem L lbG) m0 m -> wmono bosegs m0 m -> (forall m', munch ((spb + 16, spb + 24) :: Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  256 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 16 -> 0 <= PD -> (11 < BV -> PD + 2 <= 4 * lbG) ->
  evt bosegs (tfb_d3A_post s last mb spb (sbF_PB PB PD BB BV (ds_d_max_code s) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_d_max_code s) 5) (sbF_BV BV 5) j0 j8
                x1 gp tp x20 x25 x26 x27 F fc m0)
      (MS (mkR x1 (wz spb) gp tp (wz 65535) (wz (ds_d_max_code s + 1)) x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
               (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz (ds_l_max_code s + 1))
               (wz (dl_As L + 5912)) x19 x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 (wz BV) x30 x31) F (wz TFB_D3) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HBB MI FR SP0 SPH SPA BELs BELb MU WM AM Rlm Rdm RBV RPD ROOM. unfold TFB_D3.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  set (V := ds_d_max_code s) in *.
  assert (EV : Z.land V 65535 = V) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).

  zs2. try reg_as (V + 1 + -1) V. try reg_as (V + 1 - 1) V.
  zstep. zstep. zstep.
  rewrite (slt_lxor V (V + 1)) by lia. rewrite (proj2 (Z.ltb_lt V (V + 1))) by lia. change (Z.lxor (Z.b2z true) 1) with 0.
  zs.
  zstep. br_cases K.
  -
    ustep TFB_TRAP. zstep. gF.
    ck3. sl. zs. zs. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zs.
    apply evt_done. unfold tfb_d3A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - 5) BV)) by lia. exn_10.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend|]. split; [exact LO|].
    lazymatch goal with H : rw_cells bosegs _ spb _ |- _ => close_cells H end.
  -
    ustep TFB_TRAP. zstep. gF.
    zstep. rewrite EV. zstep. zstep. shl_g0. gF.
    ck3. sl.
    zs. zs. zstep. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zstep. zstep. sl.
    ck3. sl.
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
    zstep. zstep. zs2. gF. zs2. zstep. gF.
    zstep. sl.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs2. zs. zstep. br_true.
    reg_as (BV + -11) (BV + 5 - 16).
    zstep. sl. zs.
    apply evt_done. unfold tfb_d3A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - 5) BV)) by lia. exn_10.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend|]. split; [apply lo16_unsigned_wz|].
    lazymatch goal with H : rw_cells bosegs _ spb _ |- _ => close_cells H end.
Qed.

Definition tfb_d4A_post (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x20 x24 x25 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x14 x21 x28 x29 x30 x31 wbb m',
    ms' = MS (mkR x1 sp gp tp (wz (mb + 1)) x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
                  (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz (ds_l_max_code s + 1))
                  (wz (dl_As L + 5912)) (wz (ds_d_max_code s)) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 (wz BV) x27 x28 x29 x30 x31) F (wz TFB_BLO) fc None m' (seg_rom bosegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_d4A : forall (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 sp gp tp x6 x7 x14 x20 x21 x24 x25 x26 x27 x28 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bosegs m ->
  munch (Wem L lbG) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  3 <= mb <= 18 -> 256 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 16 -> 0 <= PD -> (12 < BV -> PD + 2 <= 4 * lbG) ->
  evt bosegs (tfb_d4A_post s last mb (sbF_PB PB PD BB BV (mb - 3) 4) (sbF_PD PD BV 4) (sbF_BB BB BV (mb - 3) 4) (sbF_BV BV 4)
                x1 sp gp tp x20 x24 x25 x27 F fc m0)
      (MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
               (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz (ds_l_max_code s + 1))
               (wz (dl_As L + 5912)) (wz (ds_d_max_code s)) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 (wz BV) x30 x31) F (wz TFB_D4) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HBB MI MU WM AM Rmb Rlm Rdm RBV RPD ROOM. unfold TFB_D4.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  set (V := mb - 3).
  assert (EV : Z.land V 65535 = V) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).

  zstep. zstep. try reg_as (mb + -3) V. try reg_as (mb - 3) V.
  zstep. br_cases K.
  -
    zstep. gF.
    ck3. sl. zs. zs. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zstep. try reg_as (dl_As L + 5912 + 28) (dl_As L + 5940). zs.
    apply evt_done. unfold tfb_d4A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - 4) BV)) by lia. exn_10.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    zstep. gF.
    zstep. rewrite EV. zstep. zstep. shl_g0. gF.
    ck3. sl.
    zs. zs. zstep. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zstep. zstep. sl.
    ck3. sl.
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
    zstep. zstep. zs2. gF. zs2. zstep. gF.
    zstep. sl.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs2. zs. zstep. br_true.
    reg_as (BV + -12) (BV + 4 - 16).
    zstep. sl. zstep. try reg_as (dl_As L + 5912 + 28) (dl_As L + 5940). zs.
    apply evt_done. unfold tfb_d4A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - 4) BV)) by lia. exn_10.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.
End SITES.
Arguments tfb_d1A_post : clear implicits.
Arguments tfb_d2A_post : clear implicits.
Arguments tfb_d3A_post : clear implicits.
Arguments tfb_d4A_post : clear implicits.
