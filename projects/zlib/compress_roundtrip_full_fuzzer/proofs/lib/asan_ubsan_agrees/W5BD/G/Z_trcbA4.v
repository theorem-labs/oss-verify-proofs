(* W5BD clone (                         ,                       ): W5BR/G/Z_trcbA4.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trcbA4.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trcbA4.v from live:BOBB/Z_trcbA4.v, source md5                                  *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_trrod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA3.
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

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition byt (a : arr) : Prop := forall i, 0 <= i < arr_len a -> 0 <= arr_get a i < 256.

Lemma byt_set : forall a i v, byt a -> 0 <= v < 256 -> byt (arr_set a i v).
Proof.
  intros a i v H Hv j Hj. rewrite arr_len_set in Hj. rewrite arr_get_set. destruct ((i =? j) && arr_inb a i); [exact Hv| apply H; exact Hj].
Qed.
Lemma wrap8_range : forall z, 0 <= wrap8 z < 256.
Proof. intros. rewrite wrap8_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma byt_sbF : forall PB PD BB BV V l, byt PB -> byt (sbF_PB PB PD BB BV V l).
Proof. intros. unfold sbF_PB. destruct (16 - l <? BV); [|assumption]. apply byt_set; [apply byt_set; [assumption|]|]; apply wrap8_range. Qed.

Lemma sbF_BV_range : forall BV l, 0 <= BV <= 16 -> 0 <= l <= 16 -> 0 <= sbF_BV BV l <= 16.
Proof. intros BV l H1 H2. unfold sbF_BV. destruct (Z.ltb_spec (16 - l) BV); lia. Qed.
Lemma sbF_PD_range : forall PD BV l, 0 <= PD -> PD <= sbF_PD PD BV l <= PD + 2.
Proof. intros PD BV l H. unfold sbF_PD. destruct (16 - l <? BV); lia. Qed.
Lemma sbF_PB_len : forall PB PD BB BV V l, arr_len (sbF_PB PB PD BB BV V l) = arr_len PB.
Proof. intros. unfold sbF_PB. destruct (16 - l <? BV); rewrite ?arr_len_set; reflexivity. Qed.

Lemma upd4_sym_buf_get : forall s PB PD BB BV i, sym_buf_get (upd4 s PB PD BB BV) i = arr_get PB (ds_lit_bufsize s + i).
Proof. reflexivity. Qed.
Lemma upd4_sym_next : forall s PB PD BB BV, ds_sym_next (upd4 s PB PD BB BV) = ds_sym_next s.
Proof. reflexivity. Qed.
Lemma upd4_lit_bufsize : forall s PB PD BB BV, ds_lit_bufsize (upd4 s PB PD BB BV) = ds_lit_bufsize s.
Proof. reflexivity. Qed.

Lemma land255_small : forall x, 0 <= x < 256 -> Z.land x 255 = x.
Proof. intros x H. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma lor_shl8_add : forall a b, 0 <= a < 256 -> 0 <= b < 256 -> Z.lor (Z.shiftl b 8) a = a + Z.shiftl b 8.
Proof.
  intros a b Ha Hb. rewrite Z.add_comm. symmetry. apply Z.add_nocarry_lor.
  apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0, Z.shiftl_spec by lia.
  destruct (Z.ltb_spec n 8).
  - rewrite (Z.testbit_neg_r b (n - 8)) by lia. reflexivity.
  - rewrite (Z.bits_above_log2 a n); [apply andb_false_r| lia|].
    destruct (Z.eq_dec a 0) as [->|NE]; [cbn; lia|]. apply Z.log2_lt_pow2; [lia|]. eapply Z.lt_le_trans; [apply Ha|]. apply (Z.pow_le_mono_r 2 8 n); lia.
Qed.

Lemma sub_fp_refl : forall W, sub_fp W W.
Proof. intros W x H. exact H. Qed.

Lemma sbs_ok_cons_flat : forall P s PB PD BB BV v l r, sbs_ok P (upd4 s PB PD BB BV) ((v, l) :: r) ->
  0 <= l <= 16 /\ (16 - l < BV -> PD + 2 <= P) /\ sbs_ok P (upd4 s (sbF_PB PB PD BB BV v l) (sbF_PD PD BV l) (sbF_BB BB BV v l) (sbF_BV BV l)) r.
Proof.
  intros P s PB PD BB BV v l r H. cbn [sbs_ok] in H. destruct H as (H1 & H2 & H3). rewrite send_bits_sbF in H3.
  unfold sb_room, Buf_size in H2. rewrite upd4_bi_valid, upd4_pending in H2. auto.
Qed.
Lemma sbs_run_cons_flat : forall s PB PD BB BV v l r,
  sbs_run (upd4 s PB PD BB BV) ((v, l) :: r) = sbs_run (upd4 s (sbF_PB PB PD BB BV v l) (sbF_PD PD BV l) (sbF_BB BB BV v l) (sbF_BV BV l)) r.
Proof. intros. cbn [sbs_run]. rewrite send_bits_sbF. reflexivity. Qed.

Definition dist_calls (dfc ddl : arr) (dist : Z) : list (Z * Z) :=
  let dcode := d_code (dist - 1) in
  [(arr_get dfc dcode, arr_get ddl dcode)]
  ++ (if negb (arr_get extra_dbits_a dcode =? 0) then [(wrap32 (dist - 1 - arr_get base_dist_a dcode), arr_get extra_dbits_a dcode)] else []).

Lemma wrap32_small : forall z, 0 <= z < 2^32 -> wrap32 z = z.
Proof. intros z H. rewrite wrap32_mod. apply Z.mod_small. exact H. Qed.

Lemma sym_calls_lit : forall X lfc ldl dfc ddl sx, sym_dist X sx = 0 ->
  sym_calls X lfc ldl dfc ddl sx = [(arr_get lfc (sym_lc X sx), arr_get ldl (sym_lc X sx))].
Proof. intros X lfc ldl dfc ddl sx Hd. unfold sym_calls. cbv zeta. rewrite (proj2 (Z.eqb_eq _ _) Hd). reflexivity. Qed.

Lemma sym_calls_match : forall X lfc ldl dfc ddl sx, sym_dist X sx <> 0 -> 0 <= sym_lc X sx < 256 ->
  sym_calls X lfc ldl dfc ddl sx =
  (arr_get lfc (arr_get length_code_a (sym_lc X sx) + 257), arr_get ldl (arr_get length_code_a (sym_lc X sx) + 257))
  :: (if (8 <=? arr_get length_code_a (sym_lc X sx)) && (arr_get length_code_a (sym_lc X sx) <=? 27)
      then [(sym_lc X sx - arr_get base_length_a (arr_get length_code_a (sym_lc X sx)), arr_get extra_lbits_a (arr_get length_code_a (sym_lc X sx)))] else [])
     ++ dist_calls dfc ddl (sym_dist X sx).
Proof.
  intros X lfc ldl dfc ddl sx Hd Hlc. unfold sym_calls, dist_calls. cbv zeta. rewrite (proj2 (Z.eqb_neq _ _) Hd).
  destruct (extra_lbits_facts _ (length_code_range _ Hlc)) as (_ & _ & E). rewrite E.
  replace (arr_get length_code_a (sym_lc X sx) + LITERALS + 1) with (arr_get length_code_a (sym_lc X sx) + 257) by (unfold LITERALS; lia).
  reflexivity.
Qed.

Ltac post_callA :=
  let ms' := fresh "ms'" in let PO := fresh "POST" in
  intros ms' PO; destruct_exs PO;
  let E := fresh "E" in destruct PO as [E PO]; subst ms'; destruct_ands PO.
Tactic Notation "callA" uconstr(SPEC) := eapply evt_cut; [ eapply SPEC | post_callA ].

Definition cbA_part_post (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV : Z) (cs : list (Z * Z))
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x6 x7 x9 x10 x14 x18 x20 x21 x24 x25 x26 x27 x28 wbb PB' PD' BB' BV' m',
    ms' = MS (acbR L LT DT sx x1 x6 x7 x9 x10 x14 x18 x20 x21 x24 x25 x26 x27 x28 sp gp tp) F (wz CB_LATCH2) fc None m' (seg_rom bosegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ EM m' L wsG hsG lbG s PB' PD' wbb (wz BV') /\ bv_unsigned wbb mod 2^16 = BB' mod 2^16
    /\ sbs_run (upd4 s PB PD BB BV) cs = upd4 s PB' PD' BB' BV'
    /\ 0 <= BV' <= 16 /\ 0 <= PD' /\ byt PB'
    /\ cb_frame L m' sp.

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac bstep := ustep CB_TRAP; try (lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => if_false end).

Section CB4.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).
Hypothesis ORlc : shz_or RT Σ Z_LENGTH_CODE 256.
Hypothesis ORxl : shz_or RT Σ Z_EXTRA_LBITS 112.
Hypothesis ORbl : shz_or RT Σ Z_BASE_LENGTH 112.
Hypothesis ORdc : shz_or RT Σ Z_DIST_CODE 512.
Hypothesis ORxd : shz_or RT Σ Z_EXTRA_DBITS 120.
Hypothesis ORbd : shz_or RT Σ Z_BASE_DIST 120.

Lemma cbA_dist : forall (s : deflate_state) (dfc ddl : arr) (LT DT sx dist pD nD : Z) (PB : arr) (PD BB BV : Z) (w : word) (m0 : mem)
    (x1 x6 x7 x9 x10 x14 x18 x20 x21 x24 x25 x27 x28 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD w (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv bosegs m ->
  munch (Wem L lbG) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  cb_frame L m sp -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 4 * lbG <= bv_unsigned sp -> bv_unsigned sp + 144 <= 2^47 ->
  ct_readable (Wem L lbG) m0 DT dfc ddl 30 -> 1 <= dist <= 32768 -> 0 < DT -> DT + 4 * 30 < 2^63 -> DT mod 2 = 0 ->
  shz_or RT Σ pD nD -> pD <= DT -> DT + 4 * 30 <= pD + nD ->
  (forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 32768) ->
  0 <= BV <= 16 -> 0 <= PD -> byt PB ->
  sbs_ok (4 * lbG) (upd4 s PB PD BB BV) (dist_calls dfc ddl dist) ->
  evt bosegs (cbA_part_post L wsG hsG lbG s LT DT sx PB PD BB BV (dist_calls dfc ddl dist) sp gp tp F fc m0)
      (MS (acbR L LT DT sx x1 x6 x7 x9 x10 x14 x18 x20 x21 x24 x25 (wz dist) x27 x28 sp gp tp) F (wz CB_S4) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY ORdc ORxd ORbd GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HW MI MU WM AM FRS SPs SPb SPH RDD Rdist RDT1 RDT2 ADT ORD RD1 RD2 RDf RBV RPD BYT HSB.
  unfold dist_calls in HSB. cbv zeta in HSB.
  remember (d_code (dist - 1)) as dcode eqn:Edc.
  pose proof (dist_base_le (dist - 1) ltac:(lia)) as (Rdc & RVlo). rewrite <- Edc in Rdc, RVlo.
  pose proof (extra_dbits_facts dcode Rdc) as (Rex & Rbase & EXB).
  cbn [app] in HSB. apply sbs_ok_cons_flat in HSB. destruct HSB as (Rl & ROOM & HSB2).
  callA (cbA_S4 RT AF Σ L LAY INs INb ORdc s dfc ddl LT DT sx dist dcode (arr_get dfc dcode) (arr_get ddl dcode) pD nD PB PD BB BV w m0).
  1:{ exact Edc. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HW. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
  1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. }
  1:{ eapply ct_readable_rebase; [exact RDD| exact MU| exact WM| apply sub_fp_refl]. }
  1:{ exact Rdist. } 1:{ exact RDT1. } 1:{ exact RDT2. } 1:{ exact ADT. } 1:{ exact ORD. } 1:{ exact RD1. } 1:{ exact RD2. }
  1:{ apply RDf. lia. } 1:{ exact Rl. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. }
  set (V1 := arr_get dfc dcode) in *. set (l1 := arr_get ddl dcode) in *.
  pose proof (sbF_BV_range BV l1 RBV Rl) as RBV1. pose proof (sbF_PD_range PD BV l1 RPD) as RPD1. pose proof (byt_sbF PB PD BB BV V1 l1 BYT) as BYT1.
  match goal with H : EM ?mm _ _ _ _ _ _ _ ?wr _, HWr : bv_unsigned ?wr mod _ = _, MUr : munch _ m0 ?mm, WMr : wmono bosegs m0 ?mm, FRr : cb_frame L ?mm sp |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    callA (cbA_S5 RT AF Σ L LAY INs INb ORxd ORbd s LT DT sx dist dcode (dist - 1 - arr_get base_dist_a dcode) (arr_get extra_dbits_a dcode) (4 <=? dcode) _ _ _ _ wr m0);
    [exact Edc| reflexivity| reflexivity| reflexivity| exact H| exact HWr| eassumption| exact MUr| exact WMr| exact AM| exact FRr| exact SPs| exact SPb| exact SPH| exact Rdist| exact RBV1| lia| |]
  end.
  1:{ intros X4. rewrite EXB, X4 in HSB2. cbn [negb app] in HSB2. rewrite wrap32_small in HSB2 by lia.
      apply sbs_ok_cons_flat in HSB2. destruct HSB2 as (_ & ROOM2 & _). exact ROOM2. }
  apply evt_done. unfold cbA_part_post. exn_20.
  split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [eassumption|]. split; [eassumption|].
  split. { unfold dist_calls. cbv zeta. rewrite <- Edc. rewrite EXB.
           destruct (4 <=? dcode); cbn [negb app]; rewrite ?wrap32_small by lia; rewrite !sbs_run_cons_flat; reflexivity. }
  destruct (4 <=? dcode).
  - split; [apply sbF_BV_range; lia|]. split; [|split; [apply byt_sbF; exact BYT1| assumption]].
    match goal with |- 0 <= sbF_PD ?p ?b ?l => pose proof (sbF_PD_range p b l ltac:(lia)); lia end.
  - split; [exact RBV1|]. split; [lia|]. split; [exact BYT1| assumption].
Qed.

Lemma cbA_body : forall (s : deflate_state) (lfc ldl dfc ddl : arr) (LT DT sx pT nT pD nD : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 x6 x7 x9 x10 x14 x18 x20 x21 x24 x25 x26 x27 x28 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bosegs m ->
  munch (Wem L lbG) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  cb_frame L m sp -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 4 * lbG <= bv_unsigned sp -> bv_unsigned sp + 144 <= 2^47 ->
  ct_readable (Wem L lbG) m0 LT lfc ldl 286 -> ct_readable (Wem L lbG) m0 DT dfc ddl 30 ->
  0 < LT -> LT + 4 * 286 < 2^63 -> 0 < DT -> DT + 4 * 30 < 2^63 -> LT mod 2 = 0 -> DT mod 2 = 0 ->
  shz_or RT Σ pT nT -> pT <= LT -> LT + 4 * 286 <= pT + nT -> shz_or RT Σ pD nD -> pD <= DT -> DT + 4 * 30 <= pD + nD ->
  (forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 32768) -> (forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 32768) ->
  0 <= BV <= 16 -> 0 <= PD -> byt PB -> 0 <= ds_lit_bufsize s -> sx < 2^31 ->
  sym_ok (4 * lbG) (upd4 s PB PD BB BV) lfc ldl dfc ddl sx ->
  evt bosegs (cbA_part_post L wsG hsG lbG s LT DT sx PB PD BB BV (sym_calls (upd4 s PB PD BB BV) lfc ldl dfc ddl sx) sp gp tp F fc m0)
      (MS (acbR L LT DT sx x1 x6 x7 x9 x10 x14 x18 x20 x21 x24 x25 x26 x27 x28 sp gp tp) F (wz CB_HEAD) fc None m (seg_rom bosegs)).
Proof using AF INs INb LAY ORlc ORxl ORbl ORdc ORxd ORbd GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HBB MI MU WM AM FRS SPs SPb SPH RDL RDD RLT1 RLT2 RDT1 RDT2 ALT ADT ORT RT1 RT2 ORD RD1 RD2 RLf RDf RBV RPD BYT Rlb Rsx (Hsx & Hlb & Hdist & HSB).
  unfold acbR, gsh, CB_HEAD.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  rewrite upd4_lit_bufsize in Hlb.
  pose proof EMH as (_ & _ & _ & LNPB).
  set (lb := ds_lit_bufsize s) in *.
  remember (arr_get PB (lb + sx)) as b0 eqn:Eb0. remember (arr_get PB (lb + (sx + 1))) as b1 eqn:Eb1. remember (arr_get PB (lb + (sx + 1 + 1))) as lc eqn:Elc.
  assert (Rb0 : 0 <= b0 < 256) by (rewrite Eb0; apply BYT; lia).
  assert (Rb1 : 0 <= b1 < 256) by (rewrite Eb1; apply BYT; lia).
  assert (Rlc : 0 <= lc < 256) by (rewrite Elc; apply BYT; lia).
  assert (Edist : sym_dist (upd4 s PB PD BB BV) sx = b0 + Z.shiftl b1 8).
  { unfold sym_dist, sym_d0, sym_d1. rewrite !upd4_sym_buf_get. fold lb. rewrite <- Eb0, <- Eb1, !land255_small by lia. reflexivity. }
  assert (Elc' : sym_lc (upd4 s PB PD BB BV) sx = lc) by (unfold sym_lc; rewrite upd4_sym_buf_get; fold lb; rewrite <- Elc; reflexivity).
  assert (Rsh : 0 <= Z.shiftl b1 8 <= 65280) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  rewrite Edist in Hdist.
  set (dist := b0 + Z.shiftl b1 8) in *.

  pose proof EMH as EMH'. open_EM EMH'.
  pose proof (u8arr_read bosegs m (dl_Ab L) (av8 PB (4 * lbG)) (lb + sx) _ (wa (dl_Ab L + (lb + sx))) Gpend (av8_nth PB (4 * lbG) (lb + sx) ltac:(lia)) ltac:(lia) eq_refl) as RB0.
  pose proof (u8arr_read bosegs m (dl_Ab L) (av8 PB (4 * lbG)) (lb + (sx + 1)) _ (wa (dl_Ab L + (lb + (sx + 1)))) Gpend (av8_nth PB (4 * lbG) (lb + (sx + 1)) ltac:(lia)) ltac:(lia) eq_refl) as RB1.
  pose proof (u8arr_read bosegs m (dl_Ab L) (av8 PB (4 * lbG)) (lb + (sx + 1 + 1)) _ (wa (dl_Ab L + (lb + (sx + 1 + 1)))) Gpend (av8_nth PB (4 * lbG) (lb + (sx + 1 + 1)) ltac:(lia)) ltac:(lia) eq_refl) as RB2.
  rewrite <- Eb0 in RB0. rewrite <- Eb1 in RB1. rewrite <- Elc in RB2.

  zstep. zstep. if_true.
  zstep. zs2. zs2. rewrite ?Z.mod_small by lia. zstep.
  gF. zstep. zstep. zstep. bstep. gF.

  zstep. zs2. zs2. rewrite ?Z.mod_small by lia. zstep. bstep.
  ck3. sl. zstep.
  ck3. zsb. rewrite (bv8_small b0) by lia. sl.

  zstep. zs2. zs2. rewrite ?Z.mod_small by lia. bstep. zstep.
  ck3. zsb. rewrite (bv8_small b1) by lia. sl.
  zsb. rewrite (bv8_small lc) by lia.
  zs2. zs2. rewrite (lor_shl8_add b0 b1) by lia. fold dist.
  clear RB0 RB1 RB2.
  assert (Rdist : 0 <= dist < 65536) by (unfold dist; lia).
  zstep. br_cases K.
  -
    assert (SC := sym_calls_lit (upd4 s PB PD BB BV) lfc ldl dfc ddl sx ltac:(rewrite Edist; exact K)). rewrite Elc' in SC.
    rewrite SC in HSB. apply sbs_ok_cons_flat in HSB. destruct HSB as (Rl & ROOM & _).
    clear GA GD Gpend LPB LNP.
    callA (cbA_S1 RT AF Σ L LAY INs INb s lfc ldl LT DT sx lc pT nT PB PD BB BV wbb m0).
    1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
    1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. }
    1:{ eapply ct_readable_rebase; [exact RDL| exact MU| exact WM| apply sub_fp_refl]. }
    1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact ALT. } 1:{ exact ORT. } 1:{ exact RT1. } 1:{ exact RT2. }
    1:{ apply RLf. lia. } 1:{ exact Rl. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. }
    apply evt_done. unfold cbA_part_post. exn_20.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|].
    split. { rewrite SC. rewrite sbs_run_cons_flat. reflexivity. }
    split; [apply sbF_BV_range; assumption|]. split; [pose proof (sbF_PD_range PD BV (arr_get ldl lc) RPD); lia|]. split; [apply byt_sbF; exact BYT| assumption].
  -
    assert (SC := sym_calls_match (upd4 s PB PD BB BV) lfc ldl dfc ddl sx ltac:(rewrite Edist; exact K) ltac:(rewrite Elc'; exact Rlc)).
    rewrite Edist, Elc' in SC. fold dist in SC.
    pose proof HSB as HSB'. rewrite SC in HSB'. clear HSB.
    remember (arr_get length_code_a lc) as code eqn:Ecode.
    pose proof (length_code_range lc Rlc) as Rcode. rewrite <- Ecode in Rcode.
    remember ((8 <=? code) && (code <=? 27)) as X eqn:EX.
    apply sbs_ok_cons_flat in HSB'. destruct HSB' as (Rl & ROOM & HSB2).
    clear GA GD Gpend LPB LNP.
    callA (cbA_S2 RT AF Σ L LAY INs INb ORlc s lfc ldl LT DT sx lc dist code (arr_get lfc (code + 257)) (arr_get ldl (code + 257)) pT nT PB PD BB BV wbb m0).
    1:{ exact Ecode. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
    1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. }
    1:{ eapply ct_readable_rebase; [exact RDL| exact MU| exact WM| apply sub_fp_refl]. }
    1:{ exact Rlc. } 1:{ lia. } 1:{ lia. } 1:{ exact ALT. } 1:{ exact ORT. } 1:{ exact RT1. } 1:{ exact RT2. }
    1:{ apply RLf. lia. } 1:{ exact Rl. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. }
    set (V1 := arr_get lfc (code + 257)) in *. set (l1 := arr_get ldl (code + 257)) in *.
    pose proof (sbF_BV_range BV l1 RBV Rl) as RBV1. pose proof (sbF_PD_range PD BV l1 RPD) as RPD1. pose proof (byt_sbF PB PD BB BV V1 l1 BYT) as BYT1.
    assert (Rd2 : 1 <= dist <= 32768) by lia.

    match goal with H : EM ?mm _ _ _ _ _ _ _ ?wr _, HWr : bv_unsigned ?wr mod _ = _, MUr : munch _ m0 ?mm, WMr : wmono bosegs m0 ?mm, FRr : cb_frame L ?mm sp |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      callA (cbA_S3a RT AF Σ L LAY INs INb s LT DT sx lc dist code _ _ _ (sbF_BV BV l1) BV wr m0);
      [exact H| exact HWr| eassumption| exact MUr| exact WMr| exact AM| exact FRr| exact SPs| exact SPb| exact SPH| exact ORxl| lia| lia|]
    end.

    match goal with H : EM ?mm _ _ _ _ _ _ _ ?wr _, HWr : bv_unsigned ?wr mod _ = _, MUr : munch _ m0 ?mm, WMr : wmono bosegs m0 ?mm, FRr : cb_frame L ?mm sp |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      callA (cbA_S3b RT AF Σ L LAY INs INb s LT DT sx lc dist code (lc - arr_get base_length_a code) (arr_get extra_lbits_a code) X _ _ _ _ wr m0);
      [exact Ecode| reflexivity| reflexivity| exact EX| exact H| exact HWr| eassumption| exact MUr| exact WMr| exact AM| exact FRr| exact SPs| exact SPb| exact SPH| exact ORbl| exact Rlc| exact RBV1| lia| |]
    end.
    1:{ intros X3. rewrite X3 in HSB2. cbn [app] in HSB2. apply sbs_ok_cons_flat in HSB2. destruct HSB2 as (_ & ROOM2 & _). exact ROOM2. }
    set (V2 := lc - arr_get base_length_a code) in *. set (l2 := arr_get extra_lbits_a code) in *.
    match goal with H : EM ?mm _ _ _ _ _ _ _ ?wr _, HWr : bv_unsigned ?wr mod _ = _, MUr : munch _ m0 ?mm, WMr : wmono bosegs m0 ?mm, FRr : cb_frame L ?mm sp |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      callA (cbA_dist s dfc ddl LT DT sx dist pD nD _ _ _ _ wr m0);
      [exact H| exact HWr| eassumption| exact MUr| exact WMr| exact AM| exact FRr| exact SPs| exact SPb| exact SPH| exact RDD| exact Rd2| exact RDT1| exact RDT2| exact ADT| exact ORD| exact RD1| exact RD2| exact RDf| | | | |]
    end.
    1:{ destruct X; [apply sbF_BV_range; [exact RBV1|]| exact RBV1].
        pose proof (extra_lbits_facts code Rcode) as (Rex & _); subst l2; lia. }
    1:{ destruct X; [pose proof (sbF_PD_range (sbF_PD PD BV l1) (sbF_BV BV l1) l2 ltac:(lia)); lia| lia]. }
    1:{ destruct X; [apply byt_sbF|]; exact BYT1. }
    1:{ destruct X; cbn [app] in HSB2; [apply sbs_ok_cons_flat in HSB2; destruct HSB2 as (_ & _ & HSB3); exact HSB3| exact HSB2]. }
    apply evt_done. unfold cbA_part_post. exn_20.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|].
    split. { rewrite SC. rewrite sbs_run_cons_flat. match goal with H : sbs_run _ (dist_calls _ _ _) = _ |- _ => rewrite <- H end.
             destruct X; cbn [app]; [apply sbs_run_cons_flat| reflexivity]. }
    split; [assumption|]. split; [assumption|]. split; assumption.
Qed.
End CB4.
