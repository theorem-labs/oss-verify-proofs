(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Frame.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast ZBridge.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_c_tab Zg_infl_defs Zg_infl_iface Zg_inffast_defs.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem RefInffast17 RefInffast_run RefInflateOkb.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_bkit ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Zg_infl_defsA Zg_infl_ifaceA Zg_inffastA_defs Zg_inffastA_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV).
Import Z_infl_c_pure.

Ltac trapdec :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if _ then Z_to_bv 64 687812 else _) _ _ _ _) => gdecide_false
  | |- evt _ _ (MS _ _ (if _ then _ else Z_to_bv 64 687812) _ _ _ _) => br_true
  end.
Ltac fs := zs; rewrite ?Zg_inffast_defs.zext32_swrap, ?Zg_inffast_defs.zext32_land; try (first [trapdec | if_true | if_false]).
Ltac at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
Ltac fs_to p := repeat (tryif at_pc p then fail else fs).
Local Ltac plia_nf :=
  first [ solve [ OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.StoreFast.trg_prune_nm; lia ]
        | OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.StoreFast.trg_lia_d1 ].
Local Ltac plia := first [ plia_nf | lia ].
Local Ltac isep_winP XO f :=
  lazymatch goal with
  | HASW : ix_hasw _ = true |- _ =>
      let H := fresh "SEP" in let H2 := fresh "SEPW" in
      pose proof (f _ XO HASW) as H; pose proof (xo_win _ XO HASW) as (H2 & _ & ? & _); unfold apart, sh_apart in H; plia_nf
  end.
Local Ltac isep_withP XO f := let H := fresh "SEP" in pose proof (f _ XO) as H; unfold apart in H; plia_nf.
Local Ltac isepP :=
  lazymatch goal with
  | XO : ix_ok ?X |- _ =>
      lazymatch goal with
      | |- context [il_Aw (ix_L X)] =>
          lazymatch goal with
          | |- context [il_NO (ix_L X)] => isep_winP XO xo_ow
          | |- context [il_NI (ix_L X)] => isep_winP XO xo_iw
          | |- context [il_As (ix_L X)] => isep_winP XO xo_sw
          | |- _ => isep_winP XO xo_sw
          end
      | |- context [il_NO (ix_L X)] =>
          lazymatch goal with
          | |- context [il_NI (ix_L X)] => isep_withP XO xo_io
          | |- context [il_As (ix_L X)] => isep_withP XO xo_os
          end
      | |- context [il_NI (ix_L X)] =>
          lazymatch goal with
          | |- context [il_As (ix_L X)] => isep_withP XO xo_is
          end
      end
  end.
Local Ltac islia ::=
  first [ exact I
        | plia_nf
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | plia_nf | isepP ] ]
        | lia
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia | zsepA | isep ] ] ].
Local Ltac ffregP :=
  first [ reflexivity | solve [ f_equal; rewrite ?Z.add_assoc; reflexivity ] | f_equal; plia
        | f_equal; rewrite ?Zg_inffast_defs.zext32_swrap, ?Zg_inffast_defs.zext32_land, ?Zg_inffast_defs.wrap32_swrap; rewrite ?wrap32_id, ?wrap64_id by plia; plia
        | f_equal; rewrite ?Zg_inffast_defs.zext32_swrap, ?Zg_inffast_defs.zext32_land, ?Zg_inffast_defs.wrap32_swrap, ?Zg_inffast_defs.wrap32_modl, ?Zg_inffast_defs.wrap64_modl; Z.div_mod_to_equations; lia
        | apply Z_to_bv_eqm; rewrite ?Zg_inffast_defs.zext32_swrap, ?Zg_inffast_defs.zext32_land, ?Zg_inffast_defs.wrap32_swrap, ?Zg_inffast_defs.wrap32_modl, ?Zg_inffast_defs.wrap64_modl, ?Z.mod_mod by lia;
          first [ reflexivity | Z.div_mod_to_equations; lia ] ].
Local Ltac fs_round p := do 12 (try (tryif at_pc p then fail else fs)).

Lemma land_M64 : forall a, 0 <= a -> Z.land a 18446744073709551615 = a mod 2^64.
Proof. intros a Ha. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma wz_notM : forall a, 0 <= a -> wz (Z.lxor (Z.land a 18446744073709551615) 18446744073709551615) = wz (18446744073709551615 - a).
Proof.
  intros a Ha. rewrite (land_M64 a Ha). pose proof (Z.mod_pos_bound a (2^64) ltac:(lia)) as HM.
  rewrite zb_lxor_ones by lia. apply Z_to_bv_eqm.
  replace (18446744073709551615 - a) with ((18446744073709551615 - a mod 2 ^ 64) + (- (a / 2 ^ 64)) * 2 ^ 64) by (pose proof (Z.div_mod a (2^64) ltac:(lia)); lia).
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Section PRO.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition ff_proB_post (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 m',
    ms' = FFLB X s c r F fc (ff0_of s c) PB_FF_LOOP (wz 14) x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 m'
    /\ munch [(ff_spB X, ff_spB X + 272)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ FFMB X s c r sv (ff0_of s c) m' /\ FSTATB X s r m'.

Lemma ff_prologueB : forall (X : ictx) (Σ : rts RT) s c r (ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) m,
  IMEMK X (mkW s c r) m -> ART RT Σ m -> ix_ok X -> IΣ RT X Σ -> ff_restored s c r -> ff_typed (ixP X) s c r ->
  0 < ctab_size (is_lencode s) ->
  evt bsegs (ff_proB_post X s c r (mkFS ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) F fc m)
    (MS (mkR ra (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 (wz (il_S (ix_L X))) (wz (ir_out r)) x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ZA_INFFAST) fc None m (seg_rom bsegs)).
Proof.
  intros X Σ s c r ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m HMEM HA XO HS HRS HT Hct.
  pose proof HMEM as (FRK & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  cbn [w_s w_c w_r] in *.
  pose proof HRS as HRS0. pose proof HT as HT0. Zg_inffast_defs.ffx_pose HRS0 HT0. clear HRS0 HT0.
  destruct HRS as (E1 & E2 & E3 & E4 & E5 & E6).
  destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas).
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite <- E1, <- E2, <- E3, <- E4 in *. clear E1 E2 E3 E4.
  ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). pose proof HS as (LV & FRS & SP0). unfold ZA_INFFAST.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 Rhold)|]. apply Z.pow_le_mono_r; lia. }
  rewrite <- E5, <- E6 in *. clear E5 E6.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ic_next_out c) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (wrap32_range (ir_out r - ic_avail_out c)) as RW1. pose proof (wrap32_range (ic_avail_in c + -5)) as RW2. pose proof (wrap32_range (ic_avail_out c + -257)) as RW3.
  pose proof (wrap32_range (ir_out r + - ic_avail_out c)) as RW4.
  assert (CPP : 0 < cp_addr haII (ix_L X) (is_lencode s) /\ 0 < cp_addr haII (ix_L X) (is_distcode s)).
  { clear - CPL CPD XAs. split; [destruct (is_lencode s)| destruct (is_distcode s)]; cbn [cp_addr Z_infl_c_tab.cp_ofs_ok haII ii_lenfix ii_distfix] in *; unfold ZA_LENFIX, ZA_DISTFIX in *; lia. }
  pose proof (cp_addr_bnd (ix_L X) (is_lencode s) 0 CPL ltac:(lia) ltac:(lia)) as CPB1.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS. cbn [app] in ZS.
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  destruct (af_client_consts RT AF Σ m HA) as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  pose proof (munch_refl [(ff_spB X, ff_spB X + 272)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(ff_spB X, ff_spB X + 272)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' [(ff_spB X, ff_spB X + 272)] (ix_lo X) HA); [lia| exact MU'| exact WM'|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold ff_spB, USTACK_TOP in *. clear - Hx XS1 XS2 XS3 XS4 XS5 XS6 XS7 XS8; lia. }
  unfold ff_spB in *.
  assert (ESP : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; clear - XS1 XS2 XS3 XS4 XS5 XS6 XS7 XS8; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(clear - XLay XAs XS1 XS2 XS3 XS4 XS5 XS6 XS7 XS8; lia)) as SR. pose proof (shad_range (il_As (ix_L X)) ltac:(clear - XLay XAs XS1 XS2 XS3 XS4 XS5 XS6 XS7 XS8; lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SR, SRA.

  apply (id : _ -> hide _) in FRK. apply (id : _ -> hide _) in SAV. apply (id : _ -> hide _) in FAK. apply (id : _ -> hide _) in IN.
  apply (id : _ -> hide _) in OUT. apply (id : _ -> hide _) in GT. apply (id : _ -> hide _) in Gl. apply (id : _ -> hide _) in Gw.
  apply (id : _ -> hide _) in Gc. apply (id : _ -> hide _) in GW. apply (id : _ -> hide _) in CPA.

  destruct XLay as (S0 & S8 & SLO & STOP & XLay). apply (id : _ -> hide _) in XLay. apply (id : _ -> hide _) in XFr.
  apply (id : _ -> hide _) in Rhold. apply (id : _ -> hide _) in RH64. apply (id : _ -> hide _) in Bin. apply (id : _ -> hide _) in Bout. apply (id : _ -> hide _) in Bwin.
  apply (id : _ -> hide _) in CPL. apply (id : _ -> hide _) in CPD. apply (id : _ -> hide _) in Wnone. apply (id : _ -> hide _) in Wz. apply (id : _ -> hide _) in Whas.
  apply (id : _ -> hide _) in LV. apply (id : _ -> hide _) in FRS. apply (id : _ -> hide _) in LAY. apply (id : _ -> hide _) in ARR.
  zhide.
  carve_frame 272%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 272 _ [] [8;8;8;8;8;8;8;8;8;8;8;8;8;8;8;8;8;8;8;8;8; 8;8;8;8;8;8;8;8;8;8;8;8;8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.

  do 4 lstep.
  do 3 lstep.
  do 4 lstep.
  do 3 lstep.

  fs. fs. fs. al8 (il_S (ix_L X)). fs.
  lstep. lstep. clear G1. lstep.

  fs_round 0xa7254.
  fs_round 0xa7254.
  fs_round 0xa7254.
  fs_round 0xa7254.
  fs_round 0xa7254.
  fs_round 0xa7254.
  fs_round 0xa7254.
  fs_round 0xa7254.
  fs_round 0xa7254.
  fs_round 0xa7254.
  fs_round 0xa7254.
  fs_round 0xa7254.
  fs_round 0xa7254.
  fs_round 0xa7254.
  fs_to 0xa7254.

  rewrite !clang_mask32 by lia. rewrite !clang_mask32 in FR by lia.
  rewrite <- !(Zg_inffast_defs.zmask_ones (is_lenbits s)) by lia. rewrite <- !(Zg_inffast_defs.zmask_ones (is_distbits s)) by lia.
  rewrite <- !(Zg_inffast_defs.zmask_ones (is_lenbits s)) in FR by lia. rewrite <- !(Zg_inffast_defs.zmask_ones (is_distbits s)) in FR by lia.
  rewrite ?wz_notM by lia. rewrite ?zb_lxor_ones by lia.
  rewrite ?(land_M64 (cp_addr haII (ix_L X) (is_lencode s))) in FR by lia.
  rewrite ?(Z.mod_small (cp_addr haII (ix_L X) (is_lencode s)) (2^64)) in FR by lia.
  replace (Z.b2z (0 <? cp_addr haII (ix_L X) (is_lencode s))) with 1 in FR by (symmetry; replace (0 <? cp_addr haII (ix_L X) (is_lencode s)) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
  replace (is_wnext s + is_wsize s) with (is_wsize s + is_wnext s) in FR by lia.
  replace (il_NO (ix_L X) + ic_next_out c + - wrap32 (ir_out r - ic_avail_out c)) with (il_NO (ix_L X) + x_beg (ffx_of s c r)) in FR by (rewrite EBEG; lia).
  unfold hide in *. unfold PB_FF_LOOP.

  itr_groupsA MU WM.
  apply evt_done. unfold ff_proB_post. do 11 eexists. split.
  { eapply FFLB_intro; unfold ff_spB; cbn [ffx_of x_last x_end x_beg x_lmask x_dmask ff0_of f_hold f_in f_out f_bits]; ffregP. }
  split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split.
  { unfold FFMB, FFMBg. split; [| split; [| assumption]].
    - unfold FFMsBg.
      split. { unfold ff_frame_cellsB, ff_spB. cbn [fs_ra fs_x8 fs_x9 fs_x18 fs_x19 fs_x20 fs_x21 fs_x22 fs_x23 fs_x24 fs_x25 fs_x26 fs_x27]. close_cells FR. }
      split; [unfold isA, isA_cells; exact GA|].
      split; [exact GT|].
      split; [eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells; cbn [app]; exact ZS|].
      split; [exact Gc|]. split; [exact GW|]. split; [unfold iin; exact IN|].
      split; [exact ARR|]. split; [exact LAY| exact ZSH].
    - unfold FOUTB. cbn [ff0_of f_ob f_out]. unfold iout in OUT.
      rewrite (Z_infl_defs2.iout_bytes_ext _ (icset_outbuf c (ic_outbuf c)) c) by reflexivity. exact OUT. }
  unfold FSTATB. split.
  { destruct FRK as (r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & EQS & FRK). exists r0, j0, j8, j16, j232, j320, j544, j552. split; [exact EQS|].
    eapply rw_cells_transport; [exact FRK| exact MU| exact WM|]. unfold iframe_cells, islots. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ app length disjoint_from]. split; [lia| exact I]. }
  split; [eapply isaved_munch; [exact SAV| exact MU| exact WM| intros lo hi [E|[]]; injection E as <- <-; left; lia| clear - XS5; lia]|].
  split.
  { pose proof (shad_range (ix_Fr X) ltac:(lia)) as SRF. unfold SHB, K_HIGH_SHADOW_hi in SRF.
    eapply ifake_munch; [exact FAK| exact MU| exact WM|]. intros lo hi [E|[]]; injection E as <- <-. destruct XFr as (F0 & F32 & FLO & _). split; [right; lia| right; lia]. }
  split; [exact STK|]. split; [exact Gl| exact Gw].
Qed.
End PRO.
