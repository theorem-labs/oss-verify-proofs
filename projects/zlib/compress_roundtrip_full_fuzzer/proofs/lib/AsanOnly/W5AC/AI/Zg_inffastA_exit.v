(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [K504]                         (          s3,        s1; g-residue's handover       ): over g-residue's ff-r63
   head start (9992d7fc).  (1) [A14] the exit's footprint on the state is 1.4's hold / bits, [As + 96, As + 108)
   (1.3.1's [As + 80, As + 92); the 1.4 exit stores at As + 96: g-residue's a12ff63a l.174), as Zg_inffastA's SUB3
   already reads.  (2) the exit is generic in the caller's frame slot 504 (Zg_inffastA_pro's iframeKv / iframeFv /
   FSTATv); ff_exitA (the K frame) is its home instance. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_exit.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (10) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_exit.v, source md5
  , mover md5                                  *)
(* reloc-w5rta aec9dc9653309c92352c234b816943e7 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_tab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.InflateFast
  ubsan_halts.Z.InffastModel ubsan_halts.Z.InffastCtx ubsan_halts.Z.InffastSafe ubsan_halts.Z.InffastMem
  ubsan_halts.Z.RefInffast17 ubsan_halts.Z.RefInffast_run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_pro.   (*
  [K504] iframeKv / iframeFv / FSTATv *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV).
Import Z_infl_c_pure.
Notation brk_s := Zg_inffast_exit.brk_s.
Notation brk_c := Zg_inffast_exit.brk_c.

Ltac fs := zs; try (first [if_true | if_false]).
Ltac at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
Ltac fs_to p := repeat (tryif at_pc p then fail else fs).

Ltac cell_eq_fast := first [ rewrite Zg_inffast_defs.le4_swrap32_add; do 3 f_equal; lia | reflexivity | f_equal; lia ].
Ltac cells_sim_fast :=
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.cells_sim
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.cells_sim
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.cell_sim
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.cell_sim];
  repeat match goal with
  | |- _ /\ _ => split
  | |- True => exact I
  | |- _ => solve [cell_eq_fast]
  end.
Ltac close_cells_fast H := eapply rw_cells_sim; [exact H| cells_sim_fast].

Definition brk_mode (s : inflate_state) (mm : option (Z * option Z)) : Z := match mm with Some (md, _) => md | None => is_mode s end.
Definition brk_msg (c : icall) (mm : option (Z * option Z)) : Z := match mm with Some (_, Some g) => g | _ => ic_msg c end.
Lemma brk_s_eq : forall s mm, brk_s s mm = iset_mode s (brk_mode s mm).
Proof. intros s [[md g]|]; [reflexivity| destruct s; reflexivity]. Qed.
Lemma brk_c_eq : forall c mm, brk_c c mm = icset_msg c (brk_msg c mm).
Proof. intros c [[md [g|]]|]; [reflexivity| destruct c; reflexivity| destruct c; reflexivity]. Qed.
Lemma ff_post_brk : forall s c r x f mm,
  ff_post s c r x f mm
  = mkW (iset_mode (iset_bits (iset_hold s (f_hold f)) (f_bits f)) (brk_mode s mm))
        (icset_msg (icset_avail_out (icset_avail_in (icset_next_out (icset_next_in (icset_outbuf c (f_ob f)) (f_in f)) (f_out f))
                      (wrap32 (if f_in f <? x_last x then 5 + (x_last x - f_in f) else 5 - (f_in f - x_last x))))
                      (wrap32 (if f_out f <? x_end x then 257 + (x_end x - f_out f) else 257 - (f_out f - x_end x))))
                   (brk_msg c mm)) r.
Proof. intros s c r x f [[md [g|]]|]; reflexivity. Qed.

Section EXIT.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition ff_exitA_postv (v504 : word) (X : ictx) (w : iw) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 m',
    ms' = MS (mkR (fs_ra sv) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (fs_x8 sv) (fs_x9 sv) x10 x11 x12 x13 x14 x15 x16 x17
                 (fs_x18 sv) (fs_x19 sv) (fs_x20 sv) (fs_x21 sv) (fs_x22 sv) (fs_x23 sv) (fs_x24 sv) (fs_x25 sv) (fs_x26 sv) (fs_x27 sv) x28 x29 x30 x31)
             F (ret_pc (fs_ra sv)) fc None m' (seg_rom asegs)
    /\ munch [(il_S (ix_L X), il_S (ix_L X) + 40); (il_As (ix_L X) + 96, il_As (ix_L X) + 108)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'   (* [A14] 96 / 108 *)
    /\ IMEMg (iframeFv v504) X (LOAD w) m'.   (* [K504] *)
Definition ff_exitA_post (X : ictx) := ff_exitA_postv (v504_home X) X.

Lemma ff_exitAv : forall (v504 : word) (X : ictx) (Σ : rts RT) s c r sv f mm (x1 x5 x6 x9 x10 x11 x13 x15 x16 x19 x20 x21 x24 x25 x31 : word) (F : bvmap 5 word) (fc : fcsr0) m,
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f -> exit_ok f = true ->
  FFMAg X s c r sv (brk_s s mm) (brk_c c mm) f m -> FSTATv v504 X s r m ->
  agree_on (CP X) (ix_m0 X) m -> wmono asegs (ix_m0 X) m ->
  evt asegs (ff_exitA_postv v504 X (LOAD (ff_post s c r (ffx_of s c r) (ff_fin f) mm)) sv F fc m)
    (FFXA X s c r F fc f x1 x5 x6 x9 x10 x11 x13 x15 x16 x19 x20 x21 x24 x25 x31 m).
Proof.
  intros v504 X Σ s c r sv f mm x1 x5 x6 x9 x10 x11 x13 x15 x16 x19 x20 x21 x24 x25 x31 F fc m XO HS HA HRS HT FI XOK HM HST CPA WM0.
  pose proof HRS as HRS0. pose proof HT as HT0. Zg_inffast_defs.ffx_pose HRS0 HT0. clear HRS0 HT0.
  destruct HRS as (E1 & E2 & E3 & E4 & E5 & E6).
  destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb).
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite <- E1, <- E2, <- E3, <- E4 in *. clear E1 E2 E3 E4.
  destruct FI as (Fb & Fh & Fin & Fout & Fob & Fbytes).
  unfold exit_ok in XOK. apply Z.leb_le in XOK. rewrite Zg_inffast_exit.shiftr3_div8 in XOK by lia.
  destruct HM as ((j0 & j24 & j48 & j56 & FR) & GA & GT & ZS & Gc & Gwin & IN & OUT & MI & ARRS & LAY & ZSH).
  destruct HST as (FRK & SAV & FAK & STK & Gl & Gw).
  ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). pose proof HS as (LV & FRS & SP0).
  unfold FFXA, PA_FF_EXIT, ff_spA in *. unfold ff_frame_cellsA in FR.
  assert (RH64 : 0 <= f_hold f < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 Fh)|]. apply Z.pow_le_mono_r; lia. }
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f) ltac:(cbn [ic_outbuf icset_outbuf]; lia)) as LOB.
  apply (f_equal Z.of_nat) in LOB.
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (munch_refl [(il_S (ix_L X), il_S (ix_L X) + 40); (il_As (ix_L X) + 96, il_As (ix_L X) + 108)] m) as MU.   (* [A14] *)
  pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(il_S (ix_L X), il_S (ix_L X) + 40); (il_As (ix_L X) + 96, il_As (ix_L X) + 108)] m m' -> wmono asegs m m' -> ART RT Σ m').   (* [A14] *)
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ (ix_lo X) HA (ltac:(lia)) MU' WM').
    apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]]; intros x Hx.
    - right; right; right; left. destruct (xo_sf _ XO) as (INf & F1 & F2). exists (ix_sf X), (ix_sk X). split; [rewrite FRS; right; exact INf| lia].
    - right; right; left. exists (il_As (ix_L X)), ZI_SIZE. split; [exact INs| lia]. }
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SR, SRA.
  destruct XLay as (S0 & S8 & SLO & STOP & SA & SHA & SHS).

  apply (id : _ -> hide _) in XFr. apply (id : _ -> hide _) in Rhold. apply (id : _ -> hide _) in RH64.
  apply (id : _ -> hide _) in Bin. apply (id : _ -> hide _) in Bout. apply (id : _ -> hide _) in Bwin. apply (id : _ -> hide _) in CPL. apply (id : _ -> hide _) in CPD.
  apply (id : _ -> hide _) in Wnone. apply (id : _ -> hide _) in Wz. apply (id : _ -> hide _) in Whas. apply (id : _ -> hide _) in LV. apply (id : _ -> hide _) in FRS.
  apply (id : _ -> hide _) in LAY. apply (id : _ -> hide _) in ARRS. apply (id : _ -> hide _) in Fbytes. apply (id : _ -> hide _) in Fh.
  apply (id : _ -> hide _) in FRK. apply (id : _ -> hide _) in SAV. apply (id : _ -> hide _) in FAK. apply (id : _ -> hide _) in IN.
  apply (id : _ -> hide _) in OUT. apply (id : _ -> hide _) in GT. apply (id : _ -> hide _) in Gl. apply (id : _ -> hide _) in Gw.
  apply (id : _ -> hide _) in Gc. apply (id : _ -> hide _) in Gwin. apply (id : _ -> hide _) in CPA.
  zhide.

  rewrite (brk_s_eq s mm) in GA. rewrite (brk_c_eq c mm) in ZS.
  remember (brk_mode s mm) as md1 eqn:Emd in GA. remember (brk_msg c mm) as g1 eqn:Eg in ZS.
  set (s1 := iset_mode s md1) in GA. set (c1 := icset_msg c g1) in ZS. unfold isA, isA_cells in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS); unfold izs_call_cells, izs_priv_cells in ZS; cbn [app] in ZS.
  fs. fs. zs. rewrite Zg_inffast_defs.srliw3_small by lia.
  pose proof (conj (Z.div_pos (f_bits f) 8 ltac:(lia) ltac:(lia)) (Z.div_lt_upper_bound (f_bits f) 8 8 ltac:(lia) ltac:(lia))) as RQ.
  set (q := f_bits f / 8) in *.
  fs_to 0xa70a8.
  rewrite clang_mask32 by (rewrite Zg_inffast_exit.land7_mod8 by lia; Z.div_mod_to_equations; lia).
  fs_to 0xa70c0.
  do 13 lstep. release_frame FR STK (ix_spb X). lstep. lstep.
  unfold hide in *. pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as (SNI & SNO). itr_groupsA MU WM.
  apply evt_done. unfold ff_exitA_postv. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FA1 & FA2 & _ & _). destruct XFr as (F0 & F32 & FLO & _ & FAs & FS &
    _). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in FAs, FS.
  (* [A14] g-residue 11-11: at 1.4 the frame quantifies 4 junk lists after r0 (j0 j112 j512 j520) *)
  destruct FRK as (r0 & k0 & k112 & k512 & k520 & (Q1 & Q2 & Q3 & Q4) & FRK).
  subst s1 c1.

  rewrite ff_post_brk, <- Emd, <- Eg; unfold LOAD; cbn [w_s w_c w_r];
       unfold ff_fin; cbn [f_in f_out f_hold f_bits f_ob fset_in fset_bits fset_hold];
       rewrite Zg_inffast_exit.ff_giveback_bits, Zg_inffast_defs.zmask_ones, Zg_inffast_exit.shiftr3_div8, !Zg_inffast_exit.ff_avail_if
         by (rewrite ?Zg_inffast_exit.land7_mod8 by lia; Z.div_mod_to_equations; lia); fold q.
  apply (IMEMg_intro (iframeFv v504)); inorm;   (* [K504] *)
     [ exists r0, k0, k112, k512, k520; cbn [ir_in ir_out ir_ret]; split; [split; [exact Q1| split; [exact Q2| exact Q4]]|];
       eapply rw_cells_transport; [exact FRK| exact MU| exact WM|];
       clear - SLO XS1 XAs;
       unfold islots; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ app length disjoint_from]; repeat split; try exact I; lia
     | eapply isaved_munch; [exact SAV| exact MU| exact WM| clear - SLO XS1 XS5 XAs; intros lo hi [E|[E|[]]]; injection E as <- <-; left; lia| clear - XS5; lia]
     | eapply ifake_munch; [exact FAK| exact MU| exact WM|]; intros lo hi [E|[E|[]]]; injection E as <- <-; (split; [lia| lia])
     | exact STK
     | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells; cbn [app]; inorm; clear - ZS; clearbody q; close_cells_fast ZS
     | constructor; inorm;
       [ unfold isA, isA_cells; inorm; close_cells GA
       | unfold isT in *; inorm; exact GT
       | unfold ilens; inorm; exact Gl | unfold iwork; inorm; exact Gw | unfold icodes; inorm; exact Gc
       | unfold iwin; inorm; unfold iwin in Gwin; exact Gwin
       | unfold iarrs; inorm; exact ARRS | unfold ilay_okA; inorm; exact LAY ]
     | exact ZSH
     | exact IN
     | unfold iout; erewrite Z_infl_defs2.iout_bytes_ext by reflexivity; exact OUT
     | assumption
     | eapply (CP_agree RT AF X Σ (ix_m0 X) m); [exact XO| exact HS| exact HA| exact CPA| exact MU|];
       unfold ix_W; intros lo hi x [E|[E|[]]] R; injection E as <- <-; right; cbn [outside];
       [intros (H & _); apply H; lia| intros (_ & H & _); apply H; lia]
     | assumption ].
Qed.

(* [K504] the K frame's exit, the home instance *)
Lemma ff_exitA : forall (X : ictx) (Σ : rts RT) s c r sv f mm (x1 x5 x6 x9 x10 x11 x13 x15 x16 x19 x20 x21 x24 x25 x31 : word) (F : bvmap 5 word) (fc : fcsr0) m,
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f -> exit_ok f = true ->
  FFMAg X s c r sv (brk_s s mm) (brk_c c mm) f m -> FSTAT X s r m ->
  agree_on (CP X) (ix_m0 X) m -> wmono asegs (ix_m0 X) m ->
  evt asegs (ff_exitA_post X (LOAD (ff_post s c r (ffx_of s c r) (ff_fin f) mm)) sv F fc m)
    (FFXA X s c r F fc f x1 x5 x6 x9 x10 x11 x13 x15 x16 x19 x20 x21 x24 x25 x31 m).
Proof. intros X. exact (ff_exitAv (v504_home X) X). Qed.
End EXIT.
