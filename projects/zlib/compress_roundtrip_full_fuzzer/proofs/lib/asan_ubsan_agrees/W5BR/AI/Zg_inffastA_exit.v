(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                            md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                          md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_exit.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (10) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_exit.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (10) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_exit.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_exit.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 066064637fec2408023461c6d7ff0e7b *)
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dkit.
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

Notation brk_s := Zg_inffast_exit.brk_s.
Notation brk_c := Zg_inffast_exit.brk_c.

Ltac trapdec :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if _ then Z_to_bv 64 695440 else _) _ _ _ _) => gdecide_false
  | |- evt _ _ (MS _ _ (if _ then _ else Z_to_bv 64 695440) _ _ _ _) => br_true
  end.
Ltac fs := zs; rewrite ?Zg_inffast_defs.zext32_swrap, ?Zg_inffast_defs.zext32_land; try (first [trapdec | if_true | if_false]).
Ltac at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
Ltac fs_to p := repeat (tryif at_pc p then fail else fs).

Lemma slx_val : forall v, - 2^63 <= v < 2^63 -> Z.lxor (v mod 18446744073709551616) 9223372036854775808 = v + 9223372036854775808.
Proof.
  intros v Hv. change 9223372036854775808 with (2^63). change 18446744073709551616 with (2^64).
  rewrite zb_lxor_sign by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.
Lemma slx_pos : forall v, 0 <= v < 2^63 -> Z.lxor v 9223372036854775808 = v + 9223372036854775808.
Proof. intros v Hv. change 9223372036854775808 with (2^63). rewrite zb_lxor_pow2_small by lia. reflexivity. Qed.
Lemma exit_sgn0 : forall d, 0 <= d < 2^63 -> (9223372036854775808 <? Z.lxor d 9223372036854775808) = (0 <? d).
Proof. intros d Hd. rewrite slx_pos by lia. destruct (Z.ltb_spec 0 d); [apply Z.ltb_lt; lia| apply Z.ltb_ge; lia]. Qed.
Lemma exit_slt_land : forall k d, 0 <= k < 2^32 -> 0 <= d < 2^62 ->
  (Z.lxor (Z.land (k + - d) 18446744073709551615) 9223372036854775808 <? k + 9223372036854775808) = (0 <? d).
Proof.
  intros k d Hk Hd. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2^64) with 18446744073709551616.
  replace (k + - d) with (k - d) by lia. rewrite slx_val by lia.
  destruct (Z.ltb_spec 0 d); [apply Z.ltb_lt; lia| apply Z.ltb_ge; lia].
Qed.
Lemma ones_range : forall k, 0 <= k <= 63 -> 0 <= Z.ones k < 18446744073709551616.
Proof.
  intros k Hk. unfold Z.ones. rewrite Z.shiftl_1_l. change 18446744073709551616 with (2^64).
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)). pose proof (Z.pow_le_mono_r 2 k 63 ltac:(lia) ltac:(lia)).
  change (2^64) with (2 * 2^63). lia.
Qed.
Lemma land_mask64 : forall h k, 0 <= k <= 63 -> Z.land h (Z.land (Z.ones k) 18446744073709551615) = Z.land h (Z.ones k).
Proof.
  intros h k Hk. f_equal. change 18446744073709551615 with (Z.ones 64). pose proof (ones_range k Hk).
  rewrite Z.land_ones by lia. apply Z.mod_small. change (2^64) with 18446744073709551616. lia.
Qed.

Lemma le4_wz_wrap32 : forall e, le4 (wz e) = le4 (wz (wrap32 e)).
Proof.
  intros e. apply le4_wz_mod. rewrite Z_to_bv_unsigned. rewrite wrap32_mod.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2^32) with 4294967296. Z.div_mod_to_equations. lia.
Qed.

Ltac cell_eq_fast := first [ apply le4_wz_wrap32 | symmetry; apply le4_wz_wrap32 | reflexivity | f_equal; lia ].
Ltac cells_sim_fast :=
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.cells_sim OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.cells_sim OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.cell_sim OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.cell_sim];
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
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section Joins.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (F : bvmap 5 word) (fc : fcsr0) (f : ffs).
Let L := ix_L X.
Let xx := ffx_of s c r.
Definition JX1 (v : Z) (x1 x5 x7 x8 x9 x10 x11 x12 x14 x15 x17 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word) (m : mem) : machine_state :=
  MS (mkR x1 (wz (ix_spb X + -272)) (ix_gp X) (ix_tp X) x5 (wz (il_NO L + f_out f)) x7 x8 x9 x10 x11 x12 (wz v) x14 x15 (wz (il_NO L + x_end xx))
          x17 x18 x19 x20 x21 x22 x23 x24 (wz (f_hold f)) (wz (f_bits f)) x27 x28 x29 x30 x31)
     F (wz 695404) fc None m (seg_rom bsegs).
Definition JX2 (v : Z) (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word) (m : mem) : machine_state :=
  MS (mkR x1 (wz (ix_spb X + -272)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 (wz v) x11 x12 x13 x14 x15 x16
          x17 x18 x19 x20 x21 x22 x23 x24 (wz (f_hold f)) (wz (f_bits f)) x27 x28 x29 x30 x31)
     F (wz 695468) fc None m (seg_rom bsegs).
Lemma JX1_intro : forall v y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 pc m,
  y2 = wz (ix_spb X + -272) -> y3 = ix_gp X -> y4 = ix_tp X -> y6 = wz (il_NO L + f_out f) -> y13 = wz v -> y16 = wz (il_NO L + x_end xx) ->
  y25 = wz (f_hold f) -> y26 = wz (f_bits f) -> pc = 695404 ->
  MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (wz pc) fc None m (seg_rom bsegs)
  = JX1 v y1 y5 y7 y8 y9 y10 y11 y12 y14 y15 y17 y18 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31 m.
Proof. intros. subst. reflexivity. Qed.
Lemma JX2_intro : forall v y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 pc m,
  y2 = wz (ix_spb X + -272) -> y3 = ix_gp X -> y4 = ix_tp X -> y10 = wz v -> y25 = wz (f_hold f) -> y26 = wz (f_bits f) -> pc = 695468 ->
  MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (wz pc) fc None m (seg_rom bsegs)
  = JX2 v y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31 m.
Proof. intros. subst. reflexivity. Qed.
End Joins.

Definition ff_exitB_post (X : ictx) (w : iw) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 m',
    ms' = MS (mkR (fs_ra sv) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (fs_x8 sv) (fs_x9 sv) x10 x11 x12 x13 x14 x15 x16 x17
                 (fs_x18 sv) (fs_x19 sv) (fs_x20 sv) (fs_x21 sv) (fs_x22 sv) (fs_x23 sv) (fs_x24 sv) (fs_x25 sv) (fs_x26 sv) (fs_x27 sv) x28 x29 x30 x31)
             F (ret_pc (fs_ra sv)) fc None m' (seg_rom bsegs)
    /\ munch [(il_S (ix_L X), il_S (ix_L X) + 40); (il_As (ix_L X) + 96, il_As (ix_L X) + 108)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ IMEMF X (LOAD w) m'.

Lemma ff_exitB : forall (X : ictx) (Σ : rts RT) s c r sv f mm (x1 x5 x7 x8 x9 x10 x11 x14 x15 x17 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) m,
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f -> exit_ok f = true ->
  FFMBg X s c r sv (brk_s s mm) (brk_c c mm) f m -> FSTATB X s r m ->
  agree_on (CP X) (ix_m0 X) m -> wmono bsegs (ix_m0 X) m ->
  evt bsegs (ff_exitB_post X (LOAD (ff_post s c r (ffx_of s c r) (ff_fin f) mm)) sv F fc m)
    (FFXB X s c r F fc f x1 x5 x7 x8 x9 x10 x11 x14 x15 x17 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31 m).
Proof.
  intros X Σ s c r sv f mm x1 x5 x7 x8 x9 x10 x11 x14 x15 x17 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31 F fc m XO HS HA HRS HT FI XOK HM HST CPA WM0.
  pose proof HRS as HRS0. pose proof HT as HT0. Zg_inffast_defs.ffx_pose HRS0 HT0. clear HRS0 HT0.
  destruct HRS as (E1 & E2 & E3 & E4 & E5 & E6).
  destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb).
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite <- E1, <- E2, <- E3, <- E4 in *. clear E1 E2 E3 E4.
  destruct FI as (Fb & Fh & Fin & Fout & Fob & Fbytes).
  unfold exit_ok in XOK. apply Z.leb_le in XOK. rewrite Zg_inffast_exit.shiftr3_div8 in XOK by lia.
  destruct HM as ((FR & GA & GT & ZS & Gc & Gwin & IN & ARRS & LAY & ZSH) & OUT & MI).
  destruct HST as (FRK & SAV & FAK & STK & Gl & Gw).
  ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). pose proof HS as (LV & FRS & SP0).
  unfold FFXB, PB_FF_EXIT, ff_spB in *. unfold ff_frame_cellsB in FR.
  change (iout m (ix_L X) (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f)) in OUT.
  assert (RH64 : 0 <= f_hold f < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 Fh)|]. apply Z.pow_le_mono_r; lia. }
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f) ltac:(cbn [ic_outbuf icset_outbuf]; lia)) as LOB.
  apply (f_equal Z.of_nat) in LOB.
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (munch_refl [(il_S (ix_L X), il_S (ix_L X) + 40); (il_As (ix_L X) + 96, il_As (ix_L X) + 108)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(il_S (ix_L X), il_S (ix_L X) + 40); (il_As (ix_L X) + 96, il_As (ix_L X) + 108)] m m' -> wmono bsegs m m' -> ART RT Σ m').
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

  zs. rewrite Zg_inffast_defs.srliw3_small by lia.
  pose proof (conj (Z.div_pos (f_bits f) 8 ltac:(lia) ltac:(lia)) (Z.div_lt_upper_bound (f_bits f) 8 8 ltac:(lia) ltac:(lia))) as RQ.
  set (q := f_bits f / 8) in *.
  (* [N4a]         P4: the UBSan check at         reads 0 < in, which r9b's NULL next_in no longer gives; it is 1 either way *)
  assert (GUARD : Z.lxor (Z.b2z (0 <? il_NI (ix_L X) + f_in f)) (Z.b2z (Z.lxor (il_NI (ix_L X) + f_in f) q <? 1)) = 1).
  { assert (Eqv : q = f_bits f / 8) by reflexivity.
    unfold hide in *. clear - XNi Fin XOK RQ Pin Eqv.
    rewrite Pin in Fin.
    destruct XNi as [[XN|[XN0 XN1]] _].
    - replace (0 <? il_NI (ix_L X) + f_in f) with true by (symmetry; apply Z.ltb_lt; lia).
      assert (NZ : Z.lxor (il_NI (ix_L X) + f_in f) q <> 0) by (intros E0; apply (proj1 (Z.lxor_eq_0_iff _ _)) in E0; lia).
      assert (NN : 0 <= Z.lxor (il_NI (ix_L X) + f_in f) q) by (apply Z.lxor_nonneg; split; intros; lia).
      replace (Z.lxor (il_NI (ix_L X) + f_in f) q <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
    - assert (Ef : f_in f = 0) by lia. assert (Eq : q = 0) by lia. rewrite XN0, Ef, Eq. reflexivity. }
  fs_to 0xa9c40. try (rewrite GUARD; if_false; fs_to 0xa9c40).   (* with GUARD in context fs_to decides the check itself (REPL p4r/r5 seq 21) *)

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    apply (evt_cut bsegs (fun ms => exists v y1 y5 y7 y8 y9 y10 y11 y12 y14 y15 y17 y18 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31,
                              ms = JX1 X s c r F fc f v y1 y5 y7 y8 y9 y10 y11 y12 y14 y15 y17 y18 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31 mc
                              /\ v = x_last (ffx_of s c r) - (f_in f - q) + 5)) end.
  { zstep; if_cases KIN; zify_cond KIN; rewrite ?unsigned_lit in KIN by lia.
    all: zs; zs; zstep.

    all: first [ if_cases KB; zify_cond KB; rewrite ?Z_dkit.signed_wz, ?unsigned_lit in KB by lia; [| exfalso; lia]
               | zstep; zstep; rewrite exit_sgn0 by lia; rewrite exit_slt_land by lia; zstep; rewrite bv_eqb_refl; change (negb true) with false; cbv iota ].
    all: apply evt_done; do 24 eexists; split; [eapply JX1_intro; first [reflexivity | Zg_inffast_defs.ffreg] | lia]. }
  intros ms1 (v1 & y1 & y5 & y7 & y8 & y9 & y10 & y11 & y12 & y14 & y15 & y17 & y18 & y19 & y20 & y21 & y22 & y23 & y24 & y27 & y28 & y29 & y30 & y31 & -> & Ev1).
  unfold JX1. subst v1.
  clear x1 x5 x7 x8 x9 x10 x11 x14 x15 x17 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31.
  fs_to 0xa9c80.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    apply (evt_cut bsegs (fun ms => exists v z1 z5 z6 z7 z8 z9 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z27 z28 z29 z30 z31,
                              ms = JX2 X F fc f v z1 z5 z6 z7 z8 z9 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z27 z28 z29 z30 z31 mc
                              /\ v = x_end (ffx_of s c r) - f_out f + 257)) end.
  { zstep; if_cases KOUT; zify_cond KOUT; rewrite ?unsigned_lit in KOUT by lia.
    all: zs; zs; zstep.
    all: first [ if_cases KB2; zify_cond KB2; rewrite ?Z_dkit.signed_wz, ?unsigned_lit in KB2 by lia; [| exfalso; lia]
               | zstep; zstep; rewrite exit_sgn0 by lia; rewrite exit_slt_land by lia; zstep; rewrite bv_eqb_refl; change (negb true) with false; cbv iota ].
    all: apply evt_done; do 26 eexists; split; [eapply JX2_intro; first [reflexivity | Zg_inffast_defs.ffreg] | lia]. }
  intros ms2 (v2 & z1 & z5 & z6 & z7 & z8 & z9 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z19 & z20 & z21 & z22 & z23 & z24 & z27 & z28 & z29 & z30 & z31 & -> & Ev2).
  unfold JX2. subst v2.
  clear y1 y5 y7 y8 y9 y10 y11 y12 y14 y15 y17 y18 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31.
  fs_to 0xa9cd8.

  fs. fs. fs. fs. rewrite clang_mask32 by (rewrite Zg_inffast_exit.land7_mod8 by lia; Z.div_mod_to_equations; lia).
  fs_to 0xa9cfc.
  do 13 lstep. release_frame FR STK (ix_spb X). lstep. lstep.
  all: unfold hide in *; pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as (SNI & SNO); itr_groupsA MU WM.
  all: apply evt_done; unfold ff_exitB_post; do 16 eexists; split; [reflexivity|];
       split; [exact MU|]; split; [exact WM|]; split; [assumption|].
  all: pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FA1 & FA2 & _ & _); destruct XFr as (F0 & F32 & FLO & _ & FAs & FS & _); unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in FAs, FS.
  all: destruct FRK as (r0 & k0 & k8 & k16 & k232 & k320 & k544 & k552 & (Q1 & Q2 & Q3 & Q4 & Q5) & FRK).   (* [B14] the 1.4 frame's 7 junk lists *)
  all: subst s1 c1.

  all: rewrite ff_post_brk, <- Emd, <- Eg; unfold LOAD; cbn [w_s w_c w_r];
       unfold ff_fin; cbn [f_in f_out f_hold f_bits f_ob fset_in fset_bits fset_hold];
       rewrite Zg_inffast_exit.ff_giveback_bits, Zg_inffast_defs.zmask_ones, Zg_inffast_exit.shiftr3_div8, !Zg_inffast_exit.ff_avail_if
         by (rewrite ?Zg_inffast_exit.land7_mod8 by lia; Z.div_mod_to_equations; lia); fold q.
  all: apply (IMEMg_intro iframeF); inorm;
     [ exists r0, k0, k8, k16, k232, k320, k544, k552; cbn [ir_in ir_out ir_ret]; split; [split; [exact Q1| split; [exact Q2| exact Q4]]|];
       eapply rw_cells_transport; [exact FRK| exact MU| exact WM|];
       clear - SLO XS1 XAs;
       unfold iframe_cells, islots; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ app length disjoint_from]; repeat split; try exact I; lia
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
  all: try (rewrite land_mask64 by (rewrite Zg_inffast_exit.land7_mod8 by lia; Z.div_mod_to_equations; lia); reflexivity).
  all: try (rewrite le4_wz_wrap32; do 3 f_equal; lia).
  all: try (rewrite le4_wz_wrap32; reflexivity).
Qed.
End EXIT.
