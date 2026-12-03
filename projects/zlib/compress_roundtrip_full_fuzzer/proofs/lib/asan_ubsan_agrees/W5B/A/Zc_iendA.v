(* w5b-carry P4 (          ): W5B/A/Zc_iendA.v from cmpb:B/Zc_iendA.v, source md5                                 , moved md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* reloc-p4cfb 9ebfc290f702272f937949f1667fbce6 *)
(* [N4a]                     c14 W5A/A/Zc_iendA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (1) *)
(* [w5n-merge]                        the live W5A edits ([N4a] / [N6a]) carried onto this W5B text by a 3-way merge (base c14 W5A, theirs live W5A, both renamed W5A -> W5B),                        +                            *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg ZIface InflateState RefInflateSafeTY RefInflateSafeS2 ZApiInst. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG Require Import ZTaintI.   (* [N6a] ZG, as W5N.P.Z_irep *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import ZApi ZInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A Require Import RetF.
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

Local Notation wz := (Z_to_bv 64).
Notation za := the_zapi.

Definition ZA_INFLATE_END : Z := 0xa7a20.
Definition IEND_WIN : Z := 0xa7b34.
Definition IEND_ST : Z := 0xa7b58.

Definition IEND_RA1 : Z := 0xa7b58.
Definition IEND_RA2 : Z := 0xa7b88.

Definition iend_saved (j : list byte) (s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section StmtX.
Variable RT : rt_sig.
Variable R : zrepsA.
Definition inflateEnd_cpsX : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S As : Z) (w : option Z) (base : list (Z * Z)) (is : IS za) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  Zlib_iface.zr_iA R m S (i_chunks w As) is -> rt_live RT Σ = i_chunks w As ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> ZA_END_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflateEnd m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) fc m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ (exists j : list byte, rw_cells bsegs m' S (zs_pub ni ai ti no ao to p1 p2 ++ [CB 64 j]))) c
       /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZA_END_COST <= rt_credit RT Σ').
End StmtX.

Section IEND.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis FREE : free_contract RT.

Lemma sx32_wz : forall v, - 2^31 <= v < 2^31 -> sx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold sx32. apply bv_eq. rewrite !Z_to_bv_unsigned. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in Hv. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma swrap32_sub : forall x k c, c = 18446744073709551616 - k -> 0 <= k < 2^31 -> - 2^31 <= x - k < 2^31 -> bv_swrap 32 (x + c) = x - k.
Proof.
  intros x k c -> Hk H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in H, Hk. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Ltac br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Ltac br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; br_norm; solve_cond_rec] end.
Ltac br_true := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; br_norm; solve_cond_rec] end.

Section Mid.
Variables (sp lo S : Z) (gp tp s6 s7 s8 s9 s10 s11 : word) (L : ilay) (sa : inflate_state) (z : zstrm).
Variables (p1 p2 p3 : list byte) (dt resv : word) (ni ai ti no ao to : Z).
Hypothesis LO : lo + 0x20000 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : ilay_okA haII L sa.
Hypothesis ES : il_S L = S.
Hypothesis SLO : S + 112 <= lo.
Hypothesis AsLO : il_As L + 7176 <= lo.
Hypothesis AwLO : is_window_blk sa <> None -> il_Aw L + 32768 <= lo.
Hypothesis MODE : 16180 <= is_mode sa <= 16211.

Definition strm_cells (stp : Z) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz (imsg_ptr haII (zs_msg z))); C8 (wz stp); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
                                      C4 dt; CB 4 p3; C8 (wz (zs_adler z)); C8 resv].

Definition IR (x1 t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 x18 t3 t4 t5 t6 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -64)) gp tp t0 t1 t2 (wz (S + 56)) (wz (S + 72)) x10 x11 x12 x13 x14 a5 a6 a7
      x18 (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Lemma M_EU : bv_unsigned (wz sp) = sp. Proof. apply unsigned_lit. lia. Qed.

Lemma M_EUS : bv_unsigned (wz S) = S. Proof. pose proof (ilayA_ranges haII L sa LAY). apply unsigned_lit. lia. Qed.

Lemma iend_w1 : forall (Σ : rts RT) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word) F fc (m : mem),
  stk bsegs m lo sp -> client_consts m -> mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m S (strm_cells (il_As L)) -> zsh bsegs m S 14 -> isA haII bsegs m L sa ->
  evt bsegs (fun ms => exists (m1 : mem) (x12 x13 : word) (j : list byte),
      ms = MS (IR ra t0 t1 t2 (wz S) (wz (win_addr L (is_window_blk sa))) x12 x13 a4 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F
              (wz (match is_window_blk sa with Some _ => IEND_WIN | None => IEND_ST end)) fc None m1 (seg_rom bsegs)
      /\ munch [(sp - 64, sp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -64)
      /\ rw_cells bsegs m1 (sp + -64) (iend_saved j s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bsegs m1 S (strm_cells (il_As L)) /\ zsh bsegs m1 S 14 /\ isA haII bsegs m1 L sa)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_INFLATE_END) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO AwLO MODE.
  intros until m. intros ST CC MI HA LOW INs CELLS ZS GA. unfold ZA_INFLATE_END, IR, iend_saved.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _). pose proof (ilayA_ranges haII L sa LAY) as (Rs & RS & Rw).
  pose proof M_EU as EU. pose proof M_EUS as EUS. pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(sp - 64, sp)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold strm_cells, zs_pub in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA, isA_cells in GA. rewrite ES in GA.
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  do 8 lstep. lstep. lstep. if_false.
  zstep. al8 S. zstep. if_false.

  lstep. lstep. clear G1. lstep.

  xsteps_to 0xa7a68. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7a84. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7aa0. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. al8 (il_As L). zstep. if_false.

  xsteps_to 0xa7ac0. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7adc. zstep. zstep. if_false. zstep. rewrite (sx32_wz (is_mode sa)) by lia.
  zstep. zstep. zstep. rewrite (swrap32_sub (is_mode sa) 16180 _ eq_refl) by lia. zstep. zstep. br_false.

  zstep. zstep. if_false. zstep.
  zstep. if_false. zstep. al8 (il_As L). zstep. if_false.
  xsteps_to 0xa7b20. zstep. zstep. if_false. zstep. zstep.
  unfold IEND_WIN, IEND_ST. zstep. destruct (is_window_blk sa) as [wb|] eqn:EW; cbn [win_addr].
  - specialize (Rw ltac:(discriminate)). pose proof (iwsz_nonneg sa) as IWN.   (* [N4a] the window size is iwsz now *)
    br_false.
    apply evt_done. eexists. eexists (wz 0), (wz 32), _. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
    split; [| split; [exact ZS| unfold isA, isA_cells; rewrite ES, EW; exact GA]].
    unfold strm_cells, zs_pub. cbn [app]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
  - br_true.
    apply evt_done. eexists. eexists (wz 0), (wz 32), _. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
    split; [| split; [exact ZS| unfold isA, isA_cells; rewrite ES, EW; exact GA]].
    unfold strm_cells, zs_pub. cbn [app]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
Qed.

Lemma iend_ww : forall (x1 t0 t1 t2 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) (Aw : Z) F fc (m : mem),
  mem_inv bsegs m -> rw_cells bsegs m S (strm_cells (il_As L)) -> zsh bsegs m S 14 -> 0 < Aw < 2^47 ->
  evt bsegs (fun ms =>
      ms = MS (IR (wz IEND_RA1) t0 t1 t2 (wz Aw) (wz Aw) (wz ZA_ZCFREE) x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom bsegs))
    (MS (IR x1 t0 t1 t2 (wz S) (wz Aw) x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F (wz IEND_WIN) fc None m (seg_rom bsegs)).
Proof using LO LOS SPH LAY ES SLO AsLO.
  intros until m. intros MI CELLS ZS RAw. unfold IR, IEND_WIN, IEND_RA1, e_free, ZA_ZCFREE.
  pose proof (ilayA_ranges haII L sa LAY) as (Rs & RS & Rw). pose proof M_EUS as EUS.
  assert (EUW : bv_unsigned (wz Aw) = Aw) by (apply unsigned_lit; lia).
  unfold strm_cells, zs_pub in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  zhide.
  zstep. zstep. if_false. xsteps_to 0xa7b44. zstep. zstep. if_false.
  zstep. zstep. zstep.

  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

Lemma iend_w2 : forall (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bsegs m ->
  evt bsegs (fun ms =>
      ms = MS (IR (wz IEND_RA1) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F (wz IEND_ST) fc None m (seg_rom bsegs))
    (MS (IR (wz IEND_RA1) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F (ret_pc (wz IEND_RA1)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros MI. rewrite (ret_pc_even IEND_RA1) by (unfold IEND_RA1; lia). unfold IR, IEND_RA1, IEND_ST.
  apply evt_done. reflexivity.
Qed.

Lemma iend_w3 : forall (x1 t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bsegs m -> rw_cells bsegs m S (strm_cells (il_As L)) -> zsh bsegs m S 14 ->
  evt bsegs (fun ms => exists x11' : word,
      ms = MS (IR (wz IEND_RA2) t0 t1 t2 (wz (il_As L)) (wz (il_As L)) (wz ZA_ZCFREE) x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom bsegs) /\ x11' = x11')
    (MS (IR x1 t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F (wz IEND_ST) fc None m (seg_rom bsegs)).
Proof using LO LOS SPH LAY ES SLO AsLO.
  intros until m. intros MI CELLS ZS. unfold IR, IEND_ST, IEND_RA2, e_free, ZA_ZCFREE.
  pose proof (ilayA_ranges haII L sa LAY) as (Rs & RS & Rw). pose proof M_EUS as EUS.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  unfold strm_cells, zs_pub in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  zhide.
  zstep. zstep. if_false. xsteps_to 0xa7b68. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep.
  zstep. zstep.
  apply evt_done. exists x11. split; reflexivity.
Qed.

Lemma iend_w4 : forall (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte) (c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  mem_inv bsegs m -> stk bsegs m lo (sp + -64) ->
  rw_cells bsegs m (sp + -64) (iend_saved j c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bsegs m S (strm_cells (il_As L)) -> zsh bsegs m S 14 ->
  evt bsegs (fun ms => exists m' : mem, ret_st cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 s6 s7 s8 s9 s10 s11 (wz 0) fc m' ms
      /\ munch [(sp - 64, sp); (S + 56, S + 64)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo sp
      /\ rw_cells bsegs m' S (strm_cells 0))
    (MS (IR (wz IEND_RA2) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F (ret_pc (wz IEND_RA2)) fc None m (seg_rom bsegs)).
Proof using LO LOS SPH LAY ES SLO AsLO.
  intros until m. intros MI ST FR CELLS ZS. rewrite (ret_pc_even IEND_RA2) by (unfold IEND_RA2; lia).
  unfold IR, IEND_RA2, iend_saved in *.
  pose proof (ilayA_ranges haII L sa LAY) as (Rs & RS & Rw). pose proof M_EUS as EUS. pose proof M_EU as EU.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 64, sp); (S + 56, S + 64)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold strm_cells, zs_pub in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  zhide.
  zstep. zstep. if_false. clear ZS.
  zstep. lstep.
  zstep. do 7 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. eexists. split; [unfold ret_st; do 15 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  unfold strm_cells, zs_pub. cbn [app]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
Qed.
End Mid.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Local Transparent the_zapi.

(* [N4a] the zapi's chunk list has the harness window size (z_wsize = 32768), r9b's ichunks the stream's iwsz: so when
   they are equal and a window exists, iwsz = 32768 (the EWZ of Z_zriA.ichunks_eq_inv) *)
Lemma ichunks_eq_wsz : forall L sa (w : option Z) As, ichunks L sa = i_chunks w As -> is_window_blk sa <> None -> iwsz sa = 32768.
Proof.
  intros L sa w As E NE. unfold ichunks, i_chunks in E. cbv [z_wsize z_isize the_zapi zinst] in E.
  destruct (is_window_blk sa) eqn:EW; [| contradiction]. destruct w as [Aw|]; cbn [app] in E; [| discriminate E].
  injection E as E1 EWZ E2. exact EWZ.
Qed.
Theorem inflateEnd_proofX : forall R : zrepsA, Zlib_iface.zr_iA R = Z_zriA.zr_iA -> inflateEnd_cpsX RT R.
Proof.
  intros R RD. unfold inflateEnd_cpsX.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S As w base is ni ai ti no ao to p1 p2 lo.
  intros FDO MST -> -> PUB ZR LV SOK ENV CRED. intros T c Hc Hk.
  rewrite RD in ZR. destruct ZR as (L & sa & EQ & ES & IQ & IR & TY & PT).
  destruct (ichunks_eq_inv L sa w As (eq_sym EQ)) as (EAs & HW). subst As.

  assert (MODE : 16180 <= is_mode sa <= 16211).
  { destruct IR as (_ & _ & HINV & _). destruct HINV as (_ & _ & HMF). pose proof (MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM in RM. lia. }
  clear IR TY PT RD.
  destruct IQ as ((dt & p3 & resv & ZQ) & ISTm). destruct ENV as (ART0 & MI0 & ST0 & LOW & LOR & SPT & SPA & SP0 & FRM & CEIL).
  destruct SOK as (S8 & (f & k & INf & Hf1 & Hf2) & ACC). unfold ZS_SIZEOF in Hf2, ACC. unfold ZA_STACK in LOR.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (ist_lay _ _ _ _ _ ISTm) as LAY. pose proof (ilayA_ranges haII L sa LAY) as (Rs & RS & Rw).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (af_frames_range RT AF Σ m f k ART0 INf) as (FR0 & FR1 & _ & _). pose proof (fs_size_nonneg k) as FSZ.
  assert (INs : In (il_As L, 7176) (rt_live RT Σ)) by (rewrite LV, EQ; apply in_or_app; left; apply ichunks_state).
  pose proof (af_live_range RT AF Σ m (il_As L) 7176 ART0 INs) as (_ & AsR & _).
  assert (G_LO : lo + 0x20000 <= sp_) by (unfold STACK_WIN in *; lia).
  assert (G_LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in *; lia).
  assert (G_SPH : sp_ + 16 <= 2^47) by (unfold USTACK_TOP in SPT; lia).
  assert (G_SLO : S + 112 <= lo) by (unfold STACK_WIN in *; lia).
  assert (G_AsLO : il_As L + 7176 <= lo) by (unfold STACK_WIN in *; lia).
  assert (G_AwLO : is_window_blk sa <> None -> il_Aw L + 32768 <= lo).
  { intros NE. assert (INw : In (il_Aw L, 32768) (rt_live RT Σ))
      by (rewrite LV, EQ; apply in_or_app; left; rewrite <- (ichunks_eq_wsz L sa w (il_As L) (eq_sym EQ) NE); apply ichunks_window; exact NE).   (* [N4a] *)
    pose proof (af_live_range RT AF Σ m (il_Aw L) 32768 ART0 INw) as (_ & AwR & _). unfold STACK_WIN in *; lia. }

  assert (CELLS : rw_cells bsegs m S (strm_cells (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to (il_As L))).
  { unfold strm_cells. apply (rw_cells_app m S). split; [exact PUB|]. cbn [cells_size csize Nat.add zs_pub]. rewrite <- ES. exact ZQ. }
  assert (ZS : zsh bsegs m S 14) by (apply (zsh_of_acc m S 14 S8); [lia| lia| exact ACC]).
  pose proof (ist_A _ _ _ _ _ ISTm) as GA.

  pose proof (iend_w1 sp_ lo S gp (wz TP_A) s6 s7 s8 s9 s10 s11 L sa (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO G_AwLO MODE
                Σ ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 F fc m
                ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs CELLS ZS GA) as W.
  rewrite <- ESP in W. unfold e_inflateEnd in Hc. change 686624 with ZA_INFLATE_END in Hc.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & x12 & x13 & j & -> & MU1 & WM1 & MI1 & ST1 & FRc1 & CELLS1 & ZS1 & GA1) & Hc1'). clear Hc1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }

  set (FRC := iend_saved j s5 s4 s3 s2 s1 s0 ra) in FRc1.
  set (SC := strm_cells (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to (il_As L)) in *.
  assert (EU64 : bv_unsigned (wz (sp_ + -64)) = sp_ + -64) by (apply unsigned_lit; lia).
  assert (SH14 : shad S + 14 <= shad (f + fs_size k)).
  { rewrite <- (shad_add8 S 14 S8). apply shad_mono. lia. }
  pose proof (shad_mono f S Hf1) as SHf.
  assert (KEEPT : forall live' (ma mb : mem), rt_pres live' (rt_frames RT Σ) (sp_ + -64) ma mb ->
    (rw_cells bsegs ma (sp_ + -64) FRC -> rw_cells bsegs mb (sp_ + -64) FRC)
    /\ (rw_cells bsegs ma S SC -> rw_cells bsegs mb S SC)
    /\ (zsh bsegs ma S 14 -> zsh bsegs mb S 14)).
  { intros live' ma mb PR. split; [| split].
    - intros H. apply (rw_cells_agree bsegs ma mb _ _ H). apply (agree_iv_of_pw _ ma mb _ _ PR); [lia| |].
      + subst FRC. unfold iend_saved. cbn [cells_size csize Nat.add]. lia.
      + intros x Hx. left. subst FRC. unfold iend_saved in Hx. cbn [cells_size csize Nat.add] in Hx. unfold USTACK_TOP. lia.
    - intros H. apply (rw_cells_agree bsegs ma mb _ _ H). apply (agree_iv_of_pw _ ma mb _ _ PR); [lia| |].
      + subst SC. unfold strm_cells, zs_pub. cbn [cells_size csize Nat.add app]. lia.
      + intros x Hx. subst SC. unfold strm_cells, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
        right; right; right; left. exists f, k. split; [exact INf| lia].
    - intros H. apply (zsh_agree bsegs ma mb S 14 H). intros a Ha. apply PR. unfold wa. rewrite unsigned_lit by (unfold shad, SHB in *; lia).
      right; right; right; right. exists f, k. split; [exact INf|]. change (Z.of_nat 14) with 14 in Ha. lia. }

  assert (HB : forall (a : word) live', aclient base (rt_frames RT Σ) sp_ (bv_unsigned a) -> (forall e, In e base -> In e live') ->
               aclient live' (rt_frames RT Σ) (sp_ + -64) (bv_unsigned a)).
  { intros a live' Ha HL. apply (aclient_mono base (rt_frames RT Σ) sp_); [exact Ha| exact HL| auto| lia]. }
  destruct w as [Aw|].
  -
    destruct HW as (NEW & ->). destruct (is_window_blk sa) as [wb|] eqn:EW; [| exfalso; apply NEW; reflexivity].
    cbn [win_addr] in Hc1'. specialize (G_AwLO ltac:(discriminate)). specialize (Rw ltac:(discriminate)).
    pose proof (iwsz_nonneg sa) as IWN.   (* [N4a] the window size is iwsz now *)
    cbn [i_chunks z_wsize z_isize the_zapi zinst app] in LV.

    pose proof (iend_ww sp_ lo S gp (wz TP_A) s6 s7 s8 s9 s10 s11 L sa (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO
                  ra t0 t1 t2 x12 x13 a4 a5 a6 a7 t3 t4 t5 t6 (il_Aw L) F fc m1 MI1 CELLS1 ZS1 ltac:(lia)) as W.
    walk_cps W c1 Hc1' Σ MST. intros c2 Hc2. clear Hc1'.
    destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & -> & Hc2'). clear Hc2.
    eapply (cps_realizes bsegs _ _ T c2).
    { apply (FREE Σ PMc (wz IEND_RA1) (wz (sp_ + -64)) gp (wz TP_A) t0 t1 t2 (wz (S + 56)) (wz (S + 72)) (wz (il_Aw L)) (wz (il_Aw L)) (wz ZA_ZCFREE) x13 a4 a5 a6 a7
               (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
               (il_Aw L) 32768 lo FDO MST).
      - rewrite LV. left. reflexivity.
      - reflexivity.
      - reflexivity.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EU64. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
        clear - SPA G_LO. Z.div_mod_to_equations. lia.
      - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
        rewrite unsigned_lit by (unfold IEND_RA1; lia). unfold IEND_RA1, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
    { exact Hc2'. }
    clear Hc2'. intros c3 (Σ1 & v1 & Hc3 & LV1 & FRS1 & SP1 & VS1 & CR1).
    destruct (ASTA_unpack RT Σ1 _ _ c3 Hc3) as (ms3 & (m2 & RS3 & (ART2 & MI2 & ST2) & PRES2) & Hc3'). clear Hc3.
    destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU64 in ST2, PRES2.
    rewrite LV in LV1. rewrite (live_remove_hd (il_Aw L) 32768) in LV1 by (exact (xf_live_nodup RT AXF Σ m [] (il_Aw L) 32768 _ ART0 LV)).
    destruct (KEEPT _ m1 m2 PRES2) as (K1 & K2 & K3).
    pose proof (K1 FRc1) as FRc2. pose proof (K2 CELLS1) as CELLS2. pose proof (K3 ZS1) as ZS2. clear K1 K2 K3 FRc1 CELLS1 ZS1 GA1.
    assert (INs1 : In (il_As L, 7176) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).

    pose proof (iend_w2 sp_ S gp (wz TP_A) s6 s7 s8 s9 s10 s11 u0 u1 u2 v1 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc m2 MI2) as W.
    walk_cps W c3 Hc3' Σ1 MST. intros c4 Hc4. clear Hc3'.
    destruct (ASTA_unpack RT Σ1 _ _ c4 Hc4) as (ms4 & -> & Hc4'). clear Hc4.
    subst SC.
    pose proof (iend_w3 sp_ lo S gp (wz TP_A) s6 s7 s8 s9 s10 s11 L sa (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO
                  (wz IEND_RA1) u0 u1 u2 v1 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc m2 MI2 CELLS2 ZS2) as W.
    walk_cps W c4 Hc4' Σ1 MST. intros c5 Hc5. clear Hc4'.
    destruct (ASTA_unpack RT Σ1 _ _ c5 Hc5) as (ms5 & (x11f & -> & _) & Hc5'). clear Hc5.
    eapply (cps_realizes bsegs _ _ T c5).
    { apply (FREE Σ1 PMc (wz IEND_RA2) (wz (sp_ + -64)) gp (wz TP_A) u0 u1 u2 (wz (S + 56)) (wz (S + 72)) (wz (il_As L)) (wz (il_As L)) (wz ZA_ZCFREE) b3 b4 b5 b6 b7
               (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc m2
               (il_As L) 7176 lo FDO MST).
      - exact INs1.
      - reflexivity.
      - reflexivity.
      - exact ART2.
      - exact MI2.
      - unfold call_ok. rewrite EU64, SP1. split; [exact ST2|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
        clear - SPA G_LO. Z.div_mod_to_equations. lia.
      - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
        rewrite unsigned_lit by (unfold IEND_RA2; lia). unfold IEND_RA2, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
    { exact Hc5'. }
    clear Hc5'. intros c6 (Σ2 & v2 & Hc6 & LV2 & FRS2 & SP2 & VS2 & CR2).
    destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m3 & RS6 & (ART3 & MI3 & ST3) & PRES3) & Hc6'). clear Hc6.
    destruct RS6 as (v0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & ->).
    rewrite EU64 in ST3, PRES3. rewrite FRS1 in PRES3. rewrite FRS1 in FRS2. rewrite SP1 in SP2. rewrite CR1 in CR2.
    rewrite LV1 in LV2. rewrite (live_remove_hd (il_As L) 7176) in LV2 by (exact (xf_live_nodup RT AXF Σ1 m2 [] (il_As L) 7176 _ ART2 LV1)).
    destruct (KEEPT _ m2 m3 PRES3) as (K1 & K2 & K3).
    pose proof (K1 FRc2) as FRc3. pose proof (K2 CELLS2) as CELLS3. pose proof (K3 ZS2) as ZS3. clear K1 K2 K3 FRc2 CELLS2 ZS2.

    subst FRC.
    pose proof (iend_w4 sp_ lo S gp (wz TP_A) s6 s7 s8 s9 s10 s11 L sa (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO
                  v0 w1 w2 v2 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 j s5 s4 s3 s2 s1 s0 ra F3 fc m3 MI3 ST3 FRc3 CELLS3 ZS3) as W.
    walk_cps W c6 Hc6' Σ2 MST. intros c7 Hc7. clear Hc6'.

    apply Hk. exists Σ2. split; [| split; [exact LV2| split; [exact FRS2| split; [exact SP2| rewrite CR2; unfold ZA_END_COST; lia]]]].
    eapply ASTA_conseq; [exact Hc7|]. intros ms (m4 & RS4 & MU4 & WM4 & MI4 & ST4 & CELLS4).
    exists m4. split; [rewrite ESP; exact RS4|].
    split.
    { split; [| split; [exact MI4| exact ST4]].
      apply (ART_of_munch RT AF Σ2 m3 m4 [(sp_ - 64, sp_); (S + 56, S + 64)] lo ART3); [rewrite SP2; exact LOW| exact MU4| exact WM4|].
      apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists f, k. rewrite FRS2. split; [exact INf| lia]. }
    split.
    { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _). unfold ZS_SIZEOF in Ho.
      pose proof (aclient_low' RT AF Σ m base (rt_frames RT Σ) sp_ lo (bv_unsigned a) ART0 LOW ltac:(intros e He; rewrite LV; do 2 right; exact He) ltac:(auto) Ha) as AL.
      rewrite (MU4 a) by (cbn [outside]; split; [lia| split; [lia| exact Logic.I]]).
      rewrite (PRES3 a) by (apply (HB a); [exact Ha| intros e He; rewrite LV2; exact He]).
      rewrite (PRES2 a) by (apply (HB a); [exact Ha| intros e He; rewrite LV1; right; exact He]).
      apply MU1. cbn [outside]. split; [lia| exact Logic.I]. }
    unfold strm_cells in CELLS4. apply rw_cells_app in CELLS4 as [PUB4 REST4].
    destruct (rw_cells_forget bsegs m4 _ _ REST4) as (jj & Hj). exists jj. apply rw_cells_app. split; [exact PUB4|].
    cbn [cells_size csize Nat.add app length] in Hj |- *. exact Hj.
  -
    rewrite HW in Hc1'. cbn [win_addr] in Hc1'. cbn [i_chunks z_wsize z_isize the_zapi zinst app] in LV.

    subst SC.
    pose proof (iend_w3 sp_ lo S gp (wz TP_A) s6 s7 s8 s9 s10 s11 L sa (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO
                  ra t0 t1 t2 (wz S) (wz 0) x12 x13 a4 a5 a6 a7 t3 t4 t5 t6 F fc m1 MI1 CELLS1 ZS1) as W.
    walk_cps W c1 Hc1' Σ MST. intros c5 Hc5. clear Hc1'.
    destruct (ASTA_unpack RT Σ _ _ c5 Hc5) as (ms5 & (x11f & -> & _) & Hc5'). clear Hc5.
    eapply (cps_realizes bsegs _ _ T c5).
    { apply (FREE Σ PMc (wz IEND_RA2) (wz (sp_ + -64)) gp (wz TP_A) t0 t1 t2 (wz (S + 56)) (wz (S + 72)) (wz (il_As L)) (wz (il_As L)) (wz ZA_ZCFREE) x13 a4 a5 a6 a7
               (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
               (il_As L) 7176 lo FDO MST).
      - exact INs.
      - reflexivity.
      - reflexivity.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EU64. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
        clear - SPA G_LO. Z.div_mod_to_equations. lia.
      - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
        rewrite unsigned_lit by (unfold IEND_RA2; lia). unfold IEND_RA2, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
    { exact Hc5'. }
    clear Hc5'. intros c6 (Σ2 & v2 & Hc6 & LV2 & FRS2 & SP2 & VS2 & CR2).
    destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m3 & RS6 & (ART3 & MI3 & ST3) & PRES3) & Hc6'). clear Hc6.
    destruct RS6 as (v0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & ->).
    rewrite EU64 in ST3, PRES3.
    rewrite LV in LV2. rewrite (live_remove_hd (il_As L) 7176) in LV2 by (exact (xf_live_nodup RT AXF Σ m [] (il_As L) 7176 _ ART0 LV)).
    destruct (KEEPT _ m1 m3 PRES3) as (K1 & K2 & K3).
    pose proof (K1 FRc1) as FRc3. pose proof (K2 CELLS1) as CELLS3. pose proof (K3 ZS1) as ZS3. clear K1 K2 K3 FRc1 CELLS1 ZS1 GA1.

    subst FRC.
    pose proof (iend_w4 sp_ lo S gp (wz TP_A) s6 s7 s8 s9 s10 s11 L sa (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO
                  v0 w1 w2 v2 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 j s5 s4 s3 s2 s1 s0 ra F3 fc m3 MI3 ST3 FRc3 CELLS3 ZS3) as W.
    walk_cps W c6 Hc6' Σ2 MST. intros c7 Hc7. clear Hc6'.

    apply Hk. exists Σ2. split; [| split; [exact LV2| split; [exact FRS2| split; [exact SP2| rewrite CR2; unfold ZA_END_COST; lia]]]].
    eapply ASTA_conseq; [exact Hc7|]. intros ms (m4 & RS4 & MU4 & WM4 & MI4 & ST4 & CELLS4).
    exists m4. split; [rewrite ESP; exact RS4|].
    split.
    { split; [| split; [exact MI4| exact ST4]].
      apply (ART_of_munch RT AF Σ2 m3 m4 [(sp_ - 64, sp_); (S + 56, S + 64)] lo ART3); [rewrite SP2; exact LOW| exact MU4| exact WM4|].
      apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists f, k. rewrite FRS2. split; [exact INf| lia]. }
    split.
    { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _). unfold ZS_SIZEOF in Ho.
      pose proof (aclient_low' RT AF Σ m base (rt_frames RT Σ) sp_ lo (bv_unsigned a) ART0 LOW ltac:(intros e He; rewrite LV; right; exact He) ltac:(auto) Ha) as AL.
      rewrite (MU4 a) by (cbn [outside]; split; [lia| split; [lia| exact Logic.I]]).
      rewrite (PRES3 a) by (apply (HB a); [exact Ha| intros e He; rewrite LV2; exact He]).
      apply MU1. cbn [outside]. split; [lia| exact Logic.I]. }
    unfold strm_cells in CELLS4. apply rw_cells_app in CELLS4 as [PUB4 REST4].
    destruct (rw_cells_forget bsegs m4 _ _ REST4) as (jj & Hj). exists jj. apply rw_cells_app. split; [exact PUB4|].
    cbn [cells_size csize Nat.add app length] in Hj |- *. exact Hj.
Qed.
End IEND.
