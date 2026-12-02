(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                           md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                         md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_brk.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (10) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_brk.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (10) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_brk.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_brk.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 582cecc7cba75004f13adebda10e98e0 *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_exit.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV).
Import Z_infl_c_pure.

Ltac fs := zs; try (first [if_true | if_false]).
Ltac at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
Ltac fs_to p := repeat (tryif at_pc p then fail else fs).

Section BRK.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).

Local Ltac brk_pre HRS HT FI HSM :=
  destruct HRS as (E1 & E2 & E3 & E4 & E5 & E6);
  pose proof HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb);
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *;
  rewrite <- E1, <- E2, <- E3, <- E4 in *; clear E1 E2 E3 E4;
  destruct FI as (Fb & Fh & Fin & Fout & Fob & Fbytes);
  destruct HSM as (FR & GA & GT & ZS & Gc & Gwin & IN & ARRS & LAY & ZSH); apply (id : _ -> hide _) in FR;
  apply (id : _ -> hide _) in Rhold;
  apply (id : _ -> hide _) in Bin; apply (id : _ -> hide _) in Bout; apply (id : _ -> hide _) in Bwin; apply (id : _ -> hide _) in CPL; apply (id : _ -> hide _) in CPD;
  apply (id : _ -> hide _) in Wnone; apply (id : _ -> hide _) in Wz; apply (id : _ -> hide _) in Whas;
  apply (id : _ -> hide _) in LAY; apply (id : _ -> hide _) in ARRS; apply (id : _ -> hide _) in Fbytes; apply (id : _ -> hide _) in Fh;
  apply (id : _ -> hide _) in IN; apply (id : _ -> hide _) in GT; apply (id : _ -> hide _) in Gc; apply (id : _ -> hide _) in Gwin;
  unfold isA, isA_cells in GA;
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS); unfold izs_call_cells, izs_priv_cells in ZS; cbn [app] in ZS.

Local Ltac brk_open XO HA XAs XLay XFr LV FRS f m0 :=
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN;
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f) ltac:(cbn [ic_outbuf icset_outbuf]; lia)) as LOB;
  apply (f_equal Z.of_nat) in LOB;
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs))));
  pose proof (munch_refl [(il_S (ix_L X) + 48, il_S (ix_L X) + 56); (il_As (ix_L X) + 8, il_As (ix_L X) + 12)] m0) as MU;
  pose proof (wmono_refl bsegs m0) as WM;
  assert (AM : forall m', munch [(il_S (ix_L X) + 48, il_S (ix_L X) + 56); (il_As (ix_L X) + 8, il_As (ix_L X) + 12)] m0 m' -> wmono bsegs m0 m' -> ART RT Σ m');
  [ intros m' MU' WM'; apply (ART_of_munch RT AF Σ m0 m' _ (ix_lo X) HA (ltac:(lia)) MU' WM');
    apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]]; intros x Hx;
    [ right; right; right; left; destruct (xo_sf _ XO) as (INf & F1 & F2); exists (ix_sf X), (ix_sk X); split; [rewrite FRS; right; exact INf| lia]
    | right; right; left; exists (il_As (ix_L X)), ZI_SIZE; split; [exact INs| lia] ]
  | ];
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR; pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA; unfold SHB, K_HIGH_SHADOW_hi in SR, SRA;
  destruct XLay as (S0 & S8 & SLO & STOP & SA & SHA & SHS);
  apply (id : _ -> hide _) in XFr; apply (id : _ -> hide _) in LV; apply (id : _ -> hide _) in FRS;
  zhide.

Local Ltac brk_close XO HS HA MU WM FR OUT GA GT ZS Gc Gwin IN ARRS LAY ZSH Emsg :=
  unfold hide in *; pose proof (ix_strm_apart RT AF X Σ _ XO HS HA) as (SNI & SNO);
  itr_groupsA MU WM;
  apply evt_done; unfold ff_brk_postB; do 21 eexists; split; [eapply FFXB_intro; unfold ff_spB; first [reflexivity| f_equal; lia]|];
  split; [eapply munch_weaken; [| exact MU]; unfold sub_fp, ffWbB, ff_spB; cbn [outside]; intros x (O1 & O2 & O3 & _); split; [exact O2| split; [exact O3| exact I]]|];
  split; [exact WM|]; split; [assumption|];
  eapply ffmbg_of_parts; cbn [Zg_inffast_exit.brk_s Zg_inffast_exit.brk_c];
  [ unfold ff_spB in *; first [exact FR| eapply rw_cells_transport; [exact FR| exact MU| exact WM| unfold ff_frame_cellsB; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ app length disjoint_from]; lia]]
  | unfold isA, isA_cells; inorm; close_cells GA
  | exact GT
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells; cbn [app]; inorm; rewrite ?Emsg; close_cells ZS
  | exact Gc | exact Gwin | exact IN | exact ARRS | exact LAY | exact ZSH
  | unfold FOUTB; eapply u8arr_transport; [exact OUT| exact MU| exact WM| rewrite Z_infl_defs.iout_bytes_length by lia; cbn [disjoint_from]; slia]
  | assumption ].

Lemma ff_brk1B : forall f here g (x5 x6 x7 x10 x14 x15 x24 x28 x29 x30 : word) (m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsB X s c r sv m -> FOUTB X c (f_ob f) (f_out f) m -> mem_inv bsegs m ->
  imsg_ptr haII g = (symaddr (Symbols.Plain.s_printf_core + 0xb20)%Z) ->
  evt bsegs (ff_brk_postB X s c r sv F fc f (if negb (Z.land (code_op here) 32 =? 0) then Some (TYPE, None) else Some (BAD, Some g)) m)
    (FFLB X s c r F fc f PB_FF_BRK1 x5 x6 x7 x10 (wz (code_op here)) x14 x15 x24 x28 x29 x30 m).
Proof.
  intros f here g x5 x6 x7 x10 x14 x15 x24 x28 x29 x30 m XO HS HA HRS HT FI HSM OUT MI Emsg.
  brk_pre HRS HT FI HSM. ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). pose proof HS as (LV & FRS & SP0).
  brk_open XO HA XAs XLay XFr LV FRS f m.
  apply (id : _ -> hide _) in OUT.
  pose proof (code_op_range here) as ROP.
  unfold FFLB, PB_FF_BRK1, ff_spB. zs. zs. br_cases K.
  -
    replace (Z.land (code_op here) 32 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    fs_to 0xa9bfc.
    brk_close XO HS HA MU WM FR OUT GA GT ZS Gc Gwin IN ARRS LAY ZSH Emsg.
  -
    replace (Z.land (code_op here) 32 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb].
    fs_to 0xa9bfc.
    brk_close XO HS HA MU WM FR OUT GA GT ZS Gc Gwin IN ARRS LAY ZSH Emsg.
Qed.

Lemma ff_brk2B : forall f g (x5 x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 : word) (m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsB X s c r sv m -> FOUTB X c (f_ob f) (f_out f) m -> mem_inv bsegs m ->
  imsg_ptr haII g = (symaddr (Symbols.Plain.s_printf_core + 0xae0)%Z) ->
  evt bsegs (ff_brk_postB X s c r sv F fc f (Some (BAD, Some g)) m)
    (FFLB X s c r F fc f PB_FF_BRK2 x5 x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 m).
Proof.
  intros f g x5 x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 m XO HS HA HRS HT FI HSM OUT MI Emsg.
  brk_pre HRS HT FI HSM. ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). pose proof HS as (LV & FRS & SP0).
  brk_open XO HA XAs XLay XFr LV FRS f m.
  apply (id : _ -> hide _) in OUT.
  unfold FFLB, PB_FF_BRK2, ff_spB in *.
  fs_to 0xa9bfc.
  brk_close XO HS HA MU WM FR OUT GA GT ZS Gc Gwin IN ARRS LAY ZSH Emsg.
Qed.

Lemma ff_brk3B : forall f g (x5 x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 : word) (m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsB X s c r sv m -> FOUTB X c (f_ob f) (f_out f) m -> mem_inv bsegs m ->
  imsg_ptr haII g = (symaddr (Symbols.Plain.s_printf_core + 0xaa0)%Z) ->
  evt bsegs (ff_brk_postB X s c r sv F fc f (Some (BAD, Some g)) m)
    (FFLB X s c r F fc f PB_FF_BRK3 x5 x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 m).
Proof.
  intros f g x5 x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 m XO HS HA HRS HT FI HSM OUT MI Emsg.
  brk_pre HRS HT FI HSM. ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). pose proof HS as (LV & FRS & SP0).
  brk_open XO HA XAs XLay XFr LV FRS f m.
  apply (id : _ -> hide _) in OUT.
  unfold FFLB, PB_FF_BRK3, ff_spB in *.
  fs_to 0xa9bfc.
  brk_close XO HS HA MU WM FR OUT GA GT ZS Gc Gwin IN ARRS LAY ZSH Emsg.
Qed.
End BRK.
