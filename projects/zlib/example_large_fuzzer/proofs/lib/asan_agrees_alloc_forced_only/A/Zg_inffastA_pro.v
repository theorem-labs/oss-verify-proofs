(* reloc-zl14c 1509d092fb4911756e365e6034420717 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_c_tab Zg_infl_defs Zg_infl_iface Zg_inffast_defs.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem RefInffast17 RefInffast_run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Zg_infl_defsA Zg_infl_ifaceA Zg_inffastA_defs.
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
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV).
Import Z_infl_c_pure.

Ltac fs := zs; try (first [if_true | if_false]).
Ltac at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
Ltac fs_to p := repeat (tryif at_pc p then fail else fs).

(* [K504] the caller's frame, generic in slot 504 (slot 488 at its home); the K frame is v504 := v504_home X *)
Definition v504_home (X : ictx) : word := wz (Z.shiftr (il_As (ix_L X) + 56) 3).
Definition iframeKv (v504 : word) (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 j0 j112 j512 j520, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_put r0 = ir_put r /\ ir_ret r0 = ir_ret r)
    /\ rw_cells asegs m (ix_spb X) (islots (ix_L X) (ix_flush X) (ix_Fr X) r0 (wz (ir_ret r0)) (wz (Z.shiftr (il_As (ix_L X) + 108) 3)) v504 j0 j112 j512 j520).
Definition iframeFv (v504 : word) (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 j0 j112 j512 j520, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_ret r0 = ir_ret r)
    /\ rw_cells asegs m (ix_spb X) (islots (ix_L X) (ix_flush X) (ix_Fr X) r0 (wz (ir_ret r0)) (wz (Z.shiftr (il_As (ix_L X) + 108) 3)) v504 j0 j112 j512 j520).
Definition FSTATv (v504 : word) (X : ictx) (s : inflate_state) (r : iregs) (m : mem) : Prop :=
  iframeKv v504 X r m /\ isaved X m /\ ifake X m /\ stk asegs m (ix_lo X) (ff_spA X)
  /\ ilens asegs m (ix_L X) s /\ iwork asegs m (ix_L X) s.

(* the K forms are the home instances, by their text *)
Lemma IMEMK_v : forall X w m, IMEMK X w m -> IMEMg (iframeKv (v504_home X)) X w m.
Proof. intros X w m H. exact H. Qed.
Lemma IMEMFv_home : forall X w m, IMEMg (iframeFv (v504_home X)) X w m -> IMEMF X w m.
Proof. intros X w m H. exact H. Qed.
Lemma FSTATv_home : forall X s r m, FSTATv (v504_home X) X s r m -> FSTAT X s r m.
Proof. intros X s r m H. exact H. Qed.
Lemma FSTAT_v : forall X s r m, FSTAT X s r m -> FSTATv (v504_home X) X s r m.
Proof. intros X s r m H. exact H. Qed.

Section PRO.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition ff_proA_postv (v504 : word) (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x6 x10 x11 x13 x15 x16 x21 m',
    ms' = FFLA X s c r F fc (ff0_of s c) PA_FF_LOOP x1 x6 x10 x11 x13 x15 x16 x21 m'
    /\ munch [(ff_spA X, ff_spA X + 240)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ FFMA X s c r sv (ff0_of s c) m' /\ FSTATv v504 X s r m'.
Definition ff_proA_post (X : ictx) := ff_proA_postv (v504_home X) X.

Lemma ff_prologueAv : forall (v504 : word) (X : ictx) (Σ : rts RT) s c r (ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) m,
  IMEMg (iframeKv v504) X (mkW s c r) m -> ART RT Σ m -> ix_ok X -> IΣ RT X Σ -> ff_restored s c r -> ff_typed (ixP X) s c r ->
  evt asegs (ff_proA_postv v504 X s c r (mkFS ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) F fc m)
    (MS (mkR ra (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 (wz (il_S (ix_L X))) (wz (ir_out r)) x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ZA_INFFAST) fc None m (seg_rom asegs)).
Proof.
  intros v504 X Σ s c r ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m HMEM HA XO HS HRS HT.
  pose proof HMEM as (FRK & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  cbn [w_s w_c w_r] in *.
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
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS. cbn [app] in ZS.
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  destruct (af_client_consts RT AF Σ m HA) as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  pose proof (munch_refl [(ff_spA X, ff_spA X + 240)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(ff_spA X, ff_spA X + 240)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' [(ff_spA X, ff_spA X + 240)] (ix_lo X) HA); [lia| exact MU'| exact WM'|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold ff_spA, USTACK_TOP in *. lia. }
  unfold ff_spA in *.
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
  carve_frame 240%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 240 _ [] [8;8;8;8;8;8;8;8;8;8;8;8;8;8;8;8;8; 8;8;8;8;8;8;8;8;8;8;8;8;8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.

  do 14 lstep. lstep. lstep. clear G1. lstep.

  fs_to 0xa3b90.
  rewrite !clang_mask32 by lia. rewrite !clang_mask32 in FR by lia.
  rewrite <- !(Zg_inffast_defs.zmask_ones (is_lenbits s)) by lia. rewrite <- !(Zg_inffast_defs.zmask_ones (is_distbits s)) by lia.
  rewrite <- !(Zg_inffast_defs.zmask_ones (is_distbits s)) in FR by lia.
  rewrite ?Zg_inffast_defs.zext32_swrap, ?Zg_inffast_defs.zext32_land in FR |- *.
  unfold hide in *. unfold PA_FF_LOOP.

  itr_groupsA MU WM.
  apply evt_done. unfold ff_proA_postv. do 9 eexists. split.
  { eapply FFLA_intro; unfold ff_spA; cbn [ffx_of x_last x_end x_beg x_lmask x_dmask ff0_of f_hold f_in f_out f_bits]; Zg_inffast_defs.ffreg. }
  split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split.
  { unfold FFMA, FFMAg. cbn [ff0_of f_ob f_out].
    split. { eapply (ff_frame_J2A X s c r _ _ (mkFS ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)).
             unfold ff_spA, ff_frame_cellsJ. cbn [fs_ra fs_x8 fs_x9 fs_x18 fs_x19 fs_x20 fs_x21 fs_x22 fs_x23 fs_x24 fs_x25 fs_x26 fs_x27 ffx_of x_beg x_dmask].
             close_cells FR. }
    split; [unfold isA, isA_cells; exact GA|].
    split; [exact GT|].
    split; [eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells; cbn [app]; exact ZS|].
    split; [exact Gc|]. split; [exact GW|]. split; [unfold iin; exact IN|].
    split; [unfold iout; rewrite (Z_infl_defs2.iout_bytes_ext _ (icset_outbuf c (ic_outbuf c)) c) by reflexivity; exact OUT|].
    split; [assumption|]. split; [exact ARR|]. split; [exact LAY| exact ZSH]. }
  unfold FSTATv. split.   (* [K504] *)
  { (* at 1.4 iframeK quantifies 4 junk lists after r0 (j0 j112 j512 j520) *)
    destruct FRK as (r0 & j0 & j112 & j512 & j520 & EQS & FRK). exists r0, j0, j112, j512, j520. split; [exact EQS|].
    eapply rw_cells_transport; [exact FRK| exact MU| exact WM|]. unfold islots. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ app length disjoint_from]. split; [lia| exact I]. }
  split; [eapply isaved_munch; [exact SAV| exact MU| exact WM| intros lo hi [E|[]]; injection E as <- <-; left; lia| clear - XS5; lia]|].
  split.
  { unfold hide in XFr. pose proof (shad_range (ix_Fr X) ltac:(lia)) as SRF. unfold SHB, K_HIGH_SHADOW_hi in SRF.
    eapply ifake_munch; [exact FAK| exact MU| exact WM|]. intros lo hi [E|[]]; injection E as <- <-. destruct XFr as (F0 & F32 & FLO & _). split; [right; lia| right; lia]. }
  split; [exact STK|]. split; [exact Gl| exact Gw].
Qed.

(* [K504] the K frame's prologue, the home instance *)
Lemma ff_prologueA : forall (X : ictx) (Σ : rts RT) s c r (ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : (bv 32)) m,
  IMEMK X (mkW s c r) m -> ART RT Σ m -> ix_ok X -> IΣ RT X Σ -> ff_restored s c r -> ff_typed (ixP X) s c r ->
  evt asegs (ff_proA_post X s c r (mkFS ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) F fc m)
    (MS (mkR ra (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 (wz (il_S (ix_L X))) (wz (ir_out r)) x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ZA_INFFAST) fc None m (seg_rom asegs)).
Proof. intros X. exact (ff_prologueAv (v504_home X) X). Qed.
End PRO.
