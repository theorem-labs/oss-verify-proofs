(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                           md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                         md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_pro.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (9) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_pro.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (9) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_pro.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_pro.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 1b1da492007bf40afdb5f69be61c9f67 *)
(* [comment removed for export] *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_tab.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastCtx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInffast17.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInffast_run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateOkb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_ienv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV).
Import Z_infl_c_pure.

Ltac trapdec :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if _ then Z_to_bv 64 695440 else _) _ _ _ _) => gdecide_false
  | |- evt _ _ (MS _ _ (if _ then _ else Z_to_bv 64 695440) _ _ _ _) => br_true
  end.
Ltac fs := zs; rewrite ?Zg_inffast_defs.zext32_swrap, ?Zg_inffast_defs.zext32_land; try (first [trapdec | if_true | if_false]).
Ltac at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
Ltac fs_to p := repeat (tryif at_pc p then fail else fs).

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

Definition ff_proB_post (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 m',
    ms' = FFLB X s c r F fc (ff0_of s c) PB_FF_LOOP (wz 14) x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 m'
    /\ munch [(ff_spB X, ff_spB X + 272)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ FFMB X s c r sv (ff0_of s c) m' /\ FSTATB X s r m'.

Lemma ff_prologueB : forall (X : ictx) (Σ : rts RT) s c r (ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) m,
  IMEMK X (mkW s c r) m -> ART RT Σ m -> ix_ok X -> IΣ RT X Σ -> ff_restored s c r -> ff_typed (ixP X) s c r ->
  0 < ctab_size (is_lencode s) -> 6 <= ir_have r ->   (* [N4a]         P4: the caller's have >= 6 *)
  evt bsegs (ff_proB_post X s c r (mkFS ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) F fc m)
    (MS (mkR ra (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 (wz (il_S (ix_L X))) (wz (ir_out r)) x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ZA_INFFAST) fc None m (seg_rom bsegs)).
Proof.
  intros X Σ s c r ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m HMEM HA XO HS HRS HT Hct Hav6.
  pose proof HMEM as (FRK & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  cbn [w_s w_c w_r] in *.
  pose proof HRS as HRS0. pose proof HT as HT0. Zg_inffast_defs.ffx_pose HRS0 HT0. clear HRS0 HT0.
  destruct HRS as (E1 & E2 & E3 & E4 & E5 & E6).
  destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb).
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite <- E1, <- E2, <- E3, <- E4 in *. clear E1 E2 E3 E4.
  ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). pose proof HS as (LV & FRS & SP0). unfold ZA_INFFAST.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 Rhold)|]. apply Z.pow_le_mono_r; lia. }
  rewrite <- E5, <- E6 in *. clear E5 E6.
  apply (id : _ -> hide _) in Hav6.   (* [N4a]         P4: kept out of the walk's automation (see XNiP) *)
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
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold ff_spB, USTACK_TOP in *. lia. }
  unfold ff_spB in *.
  assert (ESP : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SR, SRA.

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

  do 14 lstep.

  fs. fs. fs. al8 (il_S (ix_L X)). fs.
  lstep. lstep. clear G1. lstep.

  fs_to 0xa9020.
  (* [N4a]         P4: the UBSan check on last = in + (avail_in - 5) reads 0 < in, which r9b's NULL next_in no longer gives; have >= 6 rules out the empty input, so in > 0 and the guard is 1 *)
  assert (XNiP : 0 < il_NI (ix_L X)) by (clear - XNi Rnh Rn Pin Hav6; unfold hide in Hav6; destruct XNi as [[XN|[_ XN1]] _]; [exact XN| rewrite Pin in Rnh; lia]).
  assert (GUARD : Z.lxor (Z.b2z (0 <? il_NI (ix_L X) + ic_next_in c)) (Z.b2z (il_NI (ix_L X) + ic_next_in c + wrap32 (ic_avail_in c + -5) <? 1)) = 1)
    by (clear - XNiP Rn RW2; replace (0 <? il_NI (ix_L X) + ic_next_in c) with true by (symmetry; apply Z.ltb_lt; lia);
        replace (il_NI (ix_L X) + ic_next_in c + wrap32 (ic_avail_in c + -5) <? 1) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
  try (rewrite GUARD; if_false; fs_to 0xa9020).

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
  { eapply FFLB_intro; unfold ff_spB; cbn [ffx_of x_last x_end x_beg x_lmask x_dmask ff0_of f_hold f_in f_out f_bits]; Zg_inffast_defs.ffreg. }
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
