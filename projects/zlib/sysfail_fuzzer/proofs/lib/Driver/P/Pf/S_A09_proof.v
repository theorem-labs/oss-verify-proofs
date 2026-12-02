(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_convs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface P_fr_lib Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_hnO PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require H_hsetS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require want_def_site_stmtOS deflateReset_siteOS note_siteGS minvc_reframe_hS
     LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LR_DBLK_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A13_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A13.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudKS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14 Deflate Trees DeflateLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef BlkWantS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A9_zlines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require deflatePending_siteOS deflatePrime_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A09.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A09_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_hnO PA_model P_u16_u64.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_stage P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiSymLoU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP.
 
Lemma udigits_aux_lengthS : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthS : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthS 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthS : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthS (- v)). pose proof (udecZ_lengthS v). destruct (v <? 0); cbn [length]; lia. Qed.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma rw_cells_nil9S : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma cells_size_map_C8_9S : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.
Definition al16S9 (x : Z) : Prop := x mod 16 = 0.
Definition al8S9 (x : Z) : Prop := x mod 8 = 0.

 
Lemma junk4_C4S9 : forall bs : list byte, length bs = 4%nat -> cells_bytes [C4 (Z_to_bv 64 (bytes_le_to_Z bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. rewrite app_nil_r. unfold le4.
  assert (R : 0 <= bytes_le_to_Z bs < 2^64).
  { pose proof (bytes_le_to_Z_nonneg bs) as N. rewrite bytes_le_to_Z_le_val in *.
    pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R. rewrite length_map, L in R. cbn in R. lia. }
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.
Lemma cb4_c4S9 : forall m A (bs : list byte), rw_cells psegsS m A [CB 4 bs] -> rw_cells psegsS m A [C4 (Z_to_bv 64 (bytes_le_to_Z bs))].
Proof.
  intros m A bs H.
  assert (L : length bs = 4%nat) by (destruct H as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
  eapply rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  rewrite (junk4_C4S9 bs L). cbn [cells_bytes cbytes app]. rewrite app_nil_r. reflexivity.
Qed.

 

 
Lemma pend_check14S9 : forall ds rc p b, DeflateApi2.deflatePending14_m ds = (rc, p, b) -> Deflate.deflateStateCheck ds = false ->
  p = 0 -> ds_pending ds = 0.
Proof.
  intros ds rc p b E C P0. unfold DeflateApi2.deflatePending14_m in E. rewrite C in E. cbv beta iota in E.
  lazymatch type of E with (if ?cnd then _ else _) = _ => destruct cnd end; injection E as _ E0 _;
    [rewrite <- E0 in P0; discriminate P0| rewrite E0; exact P0].
Qed.
Lemma tr_init_pendingS9 : forall s, ds_pending (Trees.tr_init s) = ds_pending s.
Proof.
  intros s. cbn [ds_pending Trees.tr_init Trees.init_block set_dyn_ltree_fc set_dyn_dtree_fc set_bl_tree_fc set_Freq set_opt_len
                 set_static_len set_sym_next set_matches set_bi_buf set_bi_valid]. reflexivity.
Qed.
Lemma clear_hash_pendingS9 : forall s, ds_pending (DeflateLz.clear_hash s) = ds_pending s.
Proof. intros s. unfold DeflateLz.clear_hash. cbn [ds_pending set_slid set_head]. reflexivity. Qed.
Lemma lm_init14_pendingS9 : forall s, ds_pending (Api14.lm_init14 s) = ds_pending s.
Proof.
  intros s. unfold Api14.lm_init14, Api14.lm_init14_c. destruct (DeflateLz.configuration_table (ds_level s)) as [[[g l] n] c].
  cbv beta iota zeta.
  generalize (clear_hash_pendingS9 (set_window_size s (2 * ds_w_size s))).
  generalize (DeflateLz.clear_hash (set_window_size s (2 * ds_w_size s))). intros ch Hc.
  cbn [ds_pending set_ins_h set_match_available set_match_length set_prev_length set_insert set_lookahead set_block_start
       set_strstart set_max_chain_length set_nice_match set_good_match set_max_lazy_match set_matches].
  rewrite Hc. reflexivity.
Qed.
Lemma rk_prefix_pendingS9 : forall s, ds_pending (Api14.rk_prefix s) = 0.
Proof. intros s. unfold Api14.rk_prefix. cbv zeta. destruct (_ <? 0); reflexivity. Qed.
Lemma resetkeep14_pendingS9 : forall s, Deflate.deflateStateCheck s = false -> ds_pending (fst (Api14.deflateResetKeep14 s)) = 0.
Proof.
  intros s C. unfold Api14.deflateResetKeep14. rewrite C. cbv zeta. cbn [fst].
  

  pose proof (rk_prefix_pendingS9 s) as RP. revert RP. generalize (Api14.rk_prefix s). intros R RP.
  pose proof (tr_init_pendingS9 (set_gzhead R 0)) as TP. revert TP. generalize (Trees.tr_init (set_gzhead R 0)). intros T TP.
  cbn [ds_pending set_match_available set_prev_length set_match_length set_lookahead set_block_start set_matches set_gzhead] in TP |- *.
  rewrite TP. exact RP.
Qed.
Lemma reset14_pending0S9 : forall ds zc dsr zr, Api14.deflateReset14_m ds zc = (dsr, zr) -> zr_rc zr = Z_OK -> ds_pending dsr = 0.
Proof.
  intros ds zc dsr zr E R. unfold Api14.deflateReset14_m, Api14.deflateReset14 in E.
  pose proof (resetkeep14_pendingS9 (set_strm ds (cstrm_of_call zc))) as KP.
  pose proof (Api14.deflateResetKeep14_ret (set_strm ds (cstrm_of_call zc))) as KR.
  destruct (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) as [s1 rcv]. cbn [fst snd] in KP, KR. cbv beta iota in E.
  destruct (Deflate.deflateStateCheck (set_strm ds (cstrm_of_call zc))); subst rcv.
  - change (Z_STREAM_ERROR =? Z_OK) with false in E. cbv beta iota in E. injection E as _ <-.
    unfold zret_of_cs in R. cbn [zr_rc] in R. unfold Z_OK, Z_STREAM_ERROR in R. discriminate R.
  - change (Z_OK =? Z_OK) with true in E. cbv beta iota in E. injection E as <- _.
    rewrite lm_init14_pendingS9. exact (KP eq_refl).
Qed.

 
Lemma set_nthN_twiceS9 : forall {A} n (l : list A) a b, set_nthN n (set_nthN n l a) b = set_nthN n l b.
Proof.
  intros A n l. revert n. induction l as [|x l IH]; intros n a b; cbn; [reflexivity|].
  destruct (n =? 0)%N eqn:E; cbn; rewrite E; [reflexivity| f_equal; apply IH].
Qed.
Lemma sd_h_twiceS9 : forall (d : DS) x y, sd_h (sd_h d x) y = sd_h d y.
Proof. intros d x y. destruct d. reflexivity. Qed.
Lemma d_h_sd_hS9 : forall (d : DS) h, d_h (sd_h d h) = h.
Proof. intros [] h. reflexivity. Qed.
Lemma def_slot_set_twiceS9 : forall (d : DS) slot z ds n z' ds' n',
  LibRepDef_r2.def_slot_set (LibRepDef_r2.def_slot_set d slot z ds n) slot z' ds' n' = LibRepDef_r2.def_slot_set d slot z' ds' n'.
Proof. intros. unfold LibRepDef_r2.def_slot_set. rewrite d_h_sd_hS9. rewrite set_nthN_twiceS9. apply sd_h_twiceS9. Qed.
Lemma set_nthN_nthNS9 : forall {A} n (l : list A) d, (N.to_nat n < length l)%nat -> set_nthN n l (nthN n l d) = l.
Proof.
  intros A n l. revert n. induction l as [|x l IH]; intros n d H; cbn in *; [lia|].
  destruct (N.eqb_spec n 0) as [->|NE]; cbn; [reflexivity|]. try rewrite (proj2 (N.eqb_neq _ _) NE). f_equal. apply IH. lia.
Qed.
Lemma sd_h_sameS9 : forall (d : DS), sd_h d (d_h d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma nthN_set_nthN_sameS9 : forall {A} i (l : list A) v dflt, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) dflt = v.
Proof. intros A i l v dflt H. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact H. Qed.
 
Lemma def_slot_set_sameS9 : forall (d : DS) slot z ds n, (N.to_nat slot < length (d_h d))%nat ->
  nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} -> LibRepDef_r2.def_slot_set d slot z ds n = d.
Proof. intros d slot z ds n L E. unfold LibRepDef_r2.def_slot_set. rewrite <- E, set_nthN_nthNS9 by exact L. apply sd_h_sameS9. Qed.
 
Lemma dblk_refileS9 : forall (d : DS) (slot : N) (e : handle DslZlibS.zobj) (z : zstrm) (ds : deflate_state),
  (N.to_nat slot < length (d_h d))%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d ->
  h_p e = Some (ZO_def z ds) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk (sd_h d (set_nthN slot (d_h d) e)).
Proof.
  intros d slot e z ds L KD Ee BLK i z' ds' Hs. rewrite d_h_sd_hS9 in Hs. rewrite nthN_nth, set_nthN_set_nth in Hs.
  destruct (N.eq_dec i slot) as [->|NE].
  - rewrite nth_set_nth_same in Hs by exact L. rewrite Ee in Hs. injection Hs as -> ->. exact BLK.
  - rewrite nth_set_nth_other in Hs by lia. rewrite <- nthN_nth in Hs. exact (KD i z' ds' Hs).
Qed.
 
Lemma implMD_bind_and9 : forall {A B} (mm : DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (f : A -> DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q1 (P : A * DS -> Prop) Q ms,
  implM psegsS (mm d) st Q1 ms ->
  Keeps.tall (fun p : (A * DS) * PState => P (fst p)) (mm d st) ->
  (forall a d' s' ms', Q1 (a, d') s' ms' -> P (a, d') -> implM psegsS (f a d') s' Q ms') ->
  implM psegsS (bindD mm f d) st Q ms.
Proof.
  intros A B mm f d st Q1 P Q ms H T K.
  eapply implMD_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.implM_tall_and psegsS _ st Q1 (fun p => P (fst p)) ms H T)|].
  intros a d' s' ms' [H1 H2]. exact (K a d' s' ms' H1 H2).
Qed.

 
Definition dprime_line9S (bits value rcz pend pbits : Z) : list Z :=
  s"def_prime bits=" ++ sdecZ bits ++ s" val=" ++ sdecZ value ++ s" rc=" ++ sdecZ rcz ++ s" pend=" ++ udecZ pend
  ++ s" pbits=" ++ sdecZ pbits ++ DslZlib.nl.
Lemma dprime_line9U_len : forall bits value rcz pend pbits, 1 <= zlength (dprime_line9S bits value rcz pend pbits) <= 239.
Proof.
  intros. unfold dprime_line9S, zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_lengthS bits) as L1. pose proof (sdecZ_lengthS value) as L2.
  pose proof (sdecZ_lengthS rcz) as L3. pose proof (udecZ_lengthS pend) as L4.
  pose proof (sdecZ_lengthS pbits) as L5.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ bits). generalize dependent (sdecZ value). generalize dependent (sdecZ rcz).
  generalize dependent (udecZ pend). generalize dependent (sdecZ pbits). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma dprime_line9U_bytes : forall bits value rcz pend pbits, Forall (fun ch => 0 <= ch < 256) (dprime_line9S bits value rcz pend pbits).
Proof.
  intros. unfold dprime_line9S, DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma rc_okZ_eq9S : forall r, ZArmsD.rc_okZ r = (if r =? 0 then 0 else 1).
Proof. intros r. unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.
 
Lemma mod64_32S9 : forall i, (i mod 18446744073709551616) mod 4294967296 = i mod 4294967296.
Proof. intros i. Z.div_mod_to_equations. lia. Qed.
Lemma lit_i32S9 : forall i, bv_unsigned (Z_to_bv 64 i) mod 2^32 = i mod 2^32.
Proof. intros i. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616. apply mod64_32S9. Qed.
Lemma sx32_lit32S9 : forall p, bv_unsigned (sx32 (Z_to_bv 64 p)) mod 2^32 = p mod 2^32.
Proof.
  intros p. unfold sx32. rewrite lit_i32S9. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^32) with 4294967296. Z.div_mod_to_equations. lia.
Qed.

 
Lemma bits18S9 : forall b, 0 <= b < 256 -> b mod 18 = Z.of_N (Z.to_N b mod 18).
Proof. intros b Hb. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

 
Lemma c8_cb8S9 : forall m A (w : word), rw_cells psegsS m A [C8 w] -> rw_cells psegsS m A [CB 8 (le8 w)].
Proof.
  intros m A w H. eapply rw_cells_recast; [exact H| cbn; split; [reflexivity| exact I]| cbn; reflexivity| reflexivity].
Qed.
Lemma pend_err14S9 : forall ds rc p b, DeflateApi2.deflatePending14_m ds = (rc, p, b) -> rc = Z_STREAM_ERROR -> p = 0 /\ b = 0.
Proof.
  intros ds rc p b E R. unfold DeflateApi2.deflatePending14_m in E.
  destruct (Deflate.deflateStateCheck ds); [injection E as _ <- <-; split; reflexivity|].
  lazymatch type of E with (if ?cnd then _ else _) = _ => destruct cnd end; injection E as E1 _ _; subst rc;
    unfold Z_BUF_ERROR, Z_STREAM_ERROR, Z_OK in *; discriminate.
Qed.

 
Lemma locals_close9S : forall m A l0 w1 l1 w l2 w2,
  rw_cells psegsS m A [CB 64 l0] -> rw_cells psegsS m (A + 64) [C4 w1] -> rw_cells psegsS m (A + 68) [CB 44 l1] ->
  rw_cells psegsS m (A + 112) [C8 w] -> rw_cells psegsS m (A + 120) [CB 108 l2] -> rw_cells psegsS m (A + 228) [C4 w2] ->
  exists loc', rw_cells psegsS m A [CB 232 loc'].
Proof.
  intros m A l0 w1 l1 w l2 w2 H0 H1 H2 H3 H4 H5.
  assert (H45 : rw_cells psegsS m (A + 120) ([CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m (A + 120) [CB 108 l2] [C4 w2])). split; [exact H4|].
    cbn [cells_size csize]. replace (A + 120 + Z.of_nat 108) with (A + 228) by lia. exact H5. }
  assert (H345 : rw_cells psegsS m (A + 112) ([C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m (A + 112) [C8 w] _)). split; [exact H3|].
    cbn [cells_size csize]. replace (A + 112 + Z.of_nat 8) with (A + 120) by lia. exact H45. }
  assert (H2345 : rw_cells psegsS m (A + 68) ([CB 44 l1] ++ [C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m (A + 68) [CB 44 l1] _)). split; [exact H2|].
    cbn [cells_size csize]. replace (A + 68 + Z.of_nat 44) with (A + 112) by lia. exact H345. }
  assert (H12345 : rw_cells psegsS m (A + 64) ([C4 w1] ++ [CB 44 l1] ++ [C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m (A + 64) [C4 w1] _)). split; [exact H1|].
    cbn [cells_size csize]. replace (A + 64 + Z.of_nat 4) with (A + 68) by lia. exact H2345. }
  assert (H012345 : rw_cells psegsS m A ([CB 64 l0] ++ [C4 w1] ++ [CB 44 l1] ++ [C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m A [CB 64 l0] _)). split; [exact H0|].
    cbn [cells_size csize]. replace (A + Z.of_nat 64) with (A + 64) by lia. exact H12345. }
  destruct (rw_cells_forget psegsS m A _ H012345) as (junk & J). exists junk. exact J.
Qed.

Section Pres9.
  Context {rc : runConstT}.
   
  Lemma presS_store2S9 : forall F st (L : list block) m m' (W : Z -> Prop) l h l2 h2,
    RHEAP st (ac_lb F ++ L) m -> sactx_ok F -> ac_sp F - S_DS_FRAME <= l -> ATOP <= l2 -> h2 <= ac_sp F - S_DS_FRAME ->
    munch [(l, h); (l2, h2)] m m' -> wmono psegsS m m' -> (forall a, l <= a < h -> W a) ->
    presS F W m m'.
  Proof.
    intros F st L m m' W l h l2 h2 HP AOK SPL L2 H2B MU WM HW a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_S in ALO.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn.
    unfold pclientS, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - split; [intros Hin; exact (H2 (HW a Hin))| split; [lia| exact I]].
    - destruct HC as (b & Hb & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      split; [lia| split; [lia| exact I]].
    - split; [lia| split; [lia| exact I]].
  Qed.
   
  Lemma presS_store2bS9 : forall F st (L : list block) m m' (W : Z -> Prop) l h l2 h2,
    RHEAP st (ac_lb F ++ L) m -> sactx_ok F -> ac_sp F - S_DS_FRAME <= l -> ac_sp F - S_DS_FRAME <= l2 ->
    munch [(l, h); (l2, h2)] m m' -> wmono psegsS m m' -> (forall a, l <= a < h -> W a) -> (forall a, l2 <= a < h2 -> W a) ->
    presS F W m m'.
  Proof.
    intros F st L m m' W l h l2 h2 HP AOK SPL SPL2 MU WM HW HW2 a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_S in ALO.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn.
    unfold pclientS, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - split; [intros Hin; exact (H2 (HW a Hin))| split; [intros Hin; exact (H2 (HW2 a Hin))| exact I]].
    - destruct HC as (b & Hb & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      split; [lia| split; [lia| exact I]].
    - split; [lia| split; [lia| exact I]].
  Qed.
End Pres9.


 
Lemma set_pc_pc9S : forall v x, mv_pc (set_pc v x) = x.
Proof. intros v x. destruct v; reflexivity. Qed.
Lemma set_pc_fe9S : forall v x, mv_frame_end (set_pc v x) = mv_frame_end v.
Proof. intros v x. destruct v; reflexivity. Qed.
Lemma set_pc_set_pc9S : forall v x y, set_pc (set_pc v x) y = set_pc v y.
Proof. intros v x y. destruct v; reflexivity. Qed.
Lemma set_pc_same9S : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v; reflexivity. Qed.

 
Lemma obyte_at9S : forall c payload pc,
  P_u16_u64.obyte (mv_frame_end c) payload pc = (P_aflag.u8_val (set_pc c pc) payload, P_aflag.u8_pc (set_pc c pc)).
Proof.
  intros c payload pc. unfold P_u16_u64.obyte, P_aflag.u8_val, P_aflag.u8_pc. rewrite set_pc_fe9S, set_pc_pc9S. destruct (pc <? mv_frame_end c); reflexivity.
Qed.

 
Lemma u16D_eq9S : forall d : DS,
  A26D.u16D d = (fst (A26D.u8D d) + 256 * fst (A26D.u8D (snd (A26D.u8D d))), snd (A26D.u8D (snd (A26D.u8D d)))).
Proof.
  intros d. unfold A26D.u16D. destruct (A26D.u8D d) as [a d1]. cbn [fst snd]. destruct (A26D.u8D d1) as [b d2]. reflexivity.
Qed.
Lemma u16_fun_eq9S : forall fe payload pc,
  P_u16_u64.u16_fun fe payload pc = (fst (P_u16_u64.obyte fe payload pc) + 256 * fst (P_u16_u64.obyte fe payload (snd (P_u16_u64.obyte fe payload pc))),
                           snd (P_u16_u64.obyte fe payload (snd (P_u16_u64.obyte fe payload pc)))).
Proof.
  intros fe payload pc. unfold P_u16_u64.u16_fun. destruct (P_u16_u64.obyte fe payload pc) as [a pc1]. cbn [fst snd].
  destruct (P_u16_u64.obyte fe payload pc1) as [b pc2]. reflexivity.
Qed.

 
Section Sim9S.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).

   
  Lemma u16_simS9 : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (A26D.u16D d) = fst (P_u16_u64.u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))
    /\ REL (snd (A26D.u16D d)) (set_pc c (snd (P_u16_u64.u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))))
    /\ vm_wf (snd (A26D.u16D d)) /\ PA_model.dkeep d (snd (A26D.u16D d)).
  Proof using Type.
    intros d c R WF.
    destruct (PA_model.u8_sim hp PAY CFG d c R WF) as (V1 & R1 & W1 & K1). pose proof K1 as (K1P & _).
    destruct (PA_model.u8_sim hp PAY CFG _ _ R1 W1) as (V2 & R2 & W2 & K2).
    rewrite K1P in V2. rewrite set_pc_set_pc9S in R2.
    rewrite u16D_eq9S, u16_fun_eq9S. rewrite !obyte_at9S. rewrite set_pc_same9S. cbn [fst snd].
    rewrite V2, V1.
    split; [reflexivity|]. split; [exact R2|]. split; [exact W2|]. eapply PA_model.dkeep_trans; [exact K1| exact K2].
  Qed.
End Sim9S.

 
Lemma sp9_entry_arm : S9_ENTRY = S_ARM_ENTRY 9.
Proof. vm_compute. reflexivity. Qed.



Lemma obyte9_u8S : forall (v : vmc) P, obyte9 (mv_frame_end v) P (mv_pc v) = (P_aflag.u8_val v P, P_aflag.u8_pc v).
Proof. intros v P. unfold P_aflag.u8_val, P_aflag.u8_pc, obyte9. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.
Section Arm9P.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> dstate bptr DslZlibS.zt DslZlibS.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable srep_def  : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.
  Hypothesis LR_SLOT_DEF : LR_SLOT_DEF_lawS librep srep_def.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawS librep.
  Hypothesis LR_DEF_UNUSED : LibRepDef_r2.LR_DEF_UNUSED_stmt librep.
  Hypothesis LR_DEF_HN_CLEAR : LibRepDef_r2.LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LibRepDef_r2.LR_WORDS_APART_stmt librep.
  Hypothesis LibRepCur_def_cnt_r2 : LibRepCurDef_r2.LibRepCur_def_cnt_r2_stmt librep hp.
  Hypothesis LR_DBLK : LR_DBLK_S.LR_DBLK_lawS librep.
  Hypothesis Z9S : zstepS 9%N = ZArmsGen.op_def_prime raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK9S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 9%N.
  Hypothesis BKK9S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 9%N.
  Hypothesis KILL_S : kill_stmtS.KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT_S : hput_siteS.hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_iface.towrite_stmt.
  Hypothesis want_def_site_stmtOS : want_def_site_stmtOS.want_def_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis deflatePending_siteOS : deflatePending_siteOS.deflatePending_siteOS_stmt librep hp.
  Hypothesis deflateReset_siteOS : deflateReset_siteOS.deflateReset_siteOS_body librep hp.
  Hypothesis deflatePrime_siteOS : deflatePrime_siteOS.deflatePrime_siteOS_stmt librep hp srep_def.
  Hypothesis minvc_reframe_hS : minvc_reframe_hS.minvc_reframe_hS_stmt librep hp.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.
  

  Lemma prime_tail9S : forall F (d : DS) (m : mem) (sv : list word) (st : PState) (k : Z) (dM dR : DS) (mJ : mem) (cJ : vmc)
      (slot : N) (z1 : zstrm) (ds1 : deflate_state) (hn1 b0 value pv : Z)
      (l0 : list byte) (j1 : word) (l1 : list byte) (hw : word) (l2 : list byte) (j2 : word) (FRJ : bvmap 5 word) (fcJ : bv 32)
      (y1 v0 v1 v2 y10 u1 u2 u3 u4 u5 u6 u7 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6 : word),
    sactx_ok F -> arm_room d -> mf k d dM -> 0 <= k -> 239 * (k + 1) <= ARM_OUT_MAX -> length sv = 13%nat ->
    dR = LibRepDef_r2.def_slot_set dM slot z1 ds1 hn1 -> length (d_h dM) = 16%nat ->
    MemInvSc librep hp F dR st mJ cJ -> dinv dR -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk dR -> (slot < 16)%N ->
    nthN slot (d_h dR) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} -> 0 <= hn1 < 2^64 ->
    nthN slot (pws cJ) 0 = pv -> 0 < pv < 2^64 ->
    (Deflate.deflateStateCheck ds1 = false -> ds_pending ds1 = 0) ->
    (Deflate.deflateStateCheck ds1 = false -> ds_status ds1 = INIT_STATE \/ ds_status ds1 = GZIP_STATE) ->
    0 <= b0 < 256 -> 0 <= value < 2^16 ->
    rw_cells psegsS mJ (ac_sp F - 336) [CB 64 l0] -> rw_cells psegsS mJ (ac_sp F - 336 + 64) [C4 j1] ->
    rw_cells psegsS mJ (ac_sp F - 336 + 68) [CB 44 l1] -> rw_cells psegsS mJ (ac_sp F - 336 + 112) [C8 hw] ->
    rw_cells psegsS mJ (ac_sp F - 336 + 120) [CB 108 l2] -> rw_cells psegsS mJ (ac_sp F - 336 + 228) [C4 j2] ->
    rw_cells psegsS mJ (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv) ->
    presS F (winArmS F) m mJ -> frm0 fcJ ->
    implM psegsS
      ((let '(ds2, rc) := Api14.deflatePrime14_m ds1 (Z.of_N (Z.to_N b0 mod 18)) value in
        let '(_, pending, pbits) := DeflateApi2.deflatePending14_m ds2 in
        ZArmsGen.hstore slot K_DEF (ZO_def z1 ds2) hn1;;;
        znote ps_so set_so_ps
          (s "def_prime bits=" ++ sdecZ (Z.of_N (Z.to_N b0 mod 18)) ++ s " val=" ++ sdecZ value ++ s " rc=" ++ sdecZ rc ++
           s " pend=" ++ udecZ pending ++ s " pbits=" ++ sdecZ pbits ++ DslZlib.nl);;;
        ret (ZArmsD.rc_okZ rc)) dM)
      st (arm_postS librep hp F 9%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F - 336)) (wz (ac_gp F)) (wz RATP) v0 v1 v2 (Z_to_bv 64 (ac_sp F + S_V_OFF))
               (Z_to_bv 64 2) y10 u1 u2 u3 u4 u5 u6 u7 (Z_to_bv 64 pv) (Z_to_bv 64 (b0 mod 18)) (Z_to_bv 64 value)
               s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6)
          FRJ (Z_to_bv 64 S9_JOIN) fcJ None mJ (seg_rom psegsS)).
  Proof using rc librep hp LR_FRAME LR_VM LR_HP_SOME LR_HP_NZ LR_SLOT_DEF LR_BLKS LR_ZTINV LR_ZSTRM TW deflatePending_siteOS
              deflatePrime_siteOS note_siteGS.
    intros F d m sv st k dM dR mJ cJ slot z1 ds1 hn1 b0 value pv l0 j1 l1 hw l2 j2 FRJ fcJ
      y1 v0 v1 v2 y10 u1 u2 u3 u4 u5 u6 u7 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6
      AOK ROOM MFM K0 KB LSV EDR HLM MCJ DIJ KDR SLT NTHJ HNR PWSJ PVP PEND1 STAT1 B0R VB LC0H PCH LC1H NH LC2H BCH SVH PR0H FRMJ.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3, KB.
    pose proof PA_fr_lib.S_V_OFF_val as EVO.
    assert (PD0 : (deflatePrime_siteOS.DEFLATEPRIME_DEPTH_S <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in PD0.
    assert (ND : (S_VNOTE_DEPTH <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : al16S9 (ac_sp F - 336)) by (unfold al16S9; rewrite Zminus_mod, A16; reflexivity).
    assert (SPD8 : al8S9 (ac_sp F - 336)) by (unfold al8S9; clear - A16; Z.div_mod_to_equations; lia).
    clear A16.
    pose proof MCJ as (LAH & LBLH & VH & RELH & WFH & CHH & SCRH & HPH & CBKH & LRH & AEFH & SOH & PAYH & CFGH & IB1H & IB2H & IB3H
                       & ERRH & UPH & URH & SYSH & SBH & MEMIH & STH & AUXH & GZBH).
    apply PA_fr_lib.implM_prefix'.
    eapply (sp9_c0 _ (ac_sp F - 336) pv _ _ _ _ mJ); [lia| lia| exact SPD8| exact MEMIH| exact PCH| exact BCH|].
    intros m8 MU8 WM8 MI8 P808 P2448.
    assert (T8 : forall A cs, rw_cells psegsS mJ A cs -> (A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 64 \/
                   (ac_sp F - 336 + 68 <= A /\ A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 228) \/ ac_sp F - 336 + 232 <= A) ->
                   rw_cells psegsS m8 A cs).
    { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU8| exact WM8| cbn; split; [lia| split; [lia| exact I]]]. }
    pose proof (T8 _ _ LC0H ltac:(cbn; lia)) as LC08. pose proof (T8 _ _ LC1H ltac:(cbn; lia)) as LC18.
    pose proof (T8 _ _ NH ltac:(cbn; lia)) as N8. pose proof (T8 _ _ LC2H ltac:(cbn; lia)) as LC28.
    pose proof (T8 _ _ SVH ltac:(rewrite cells_size_map_C8_9S, LSV; unfold S_DS_SAVES_OFF; lia)) as SV8.
    assert (V8' : VAT psegsS m8 (ac_sp F + S_V_OFF) cJ).
    { unfold VAT in *. eapply rw_cells_transport; [exact VH| exact MU8| exact WM8| rewrite vcells_size; cbn; split; [unfold S_V_OFF; lia| split; [unfold S_V_OFF; lia| exact I]]]. }
    clear T8.
    destruct (locals_close9S m8 (ac_sp F - 336) l0 _ l1 _ l2 _ LC08 P808 LC18 N8 LC28 P2448) as (loc8 & LOC8).
    assert (ST8 : stk psegsS m8 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsS mJ (ac_lo F) (ac_sp F - 336) (ac_sp F) STH ltac:(lia)) as [XSA XSB].
      destruct (stk_split psegsS mJ (ac_sp F - 336) (ac_sp F - 336 + 232) (ac_sp F) XSB ltac:(lia)) as [_ XSC].
      eapply stk_merge; [eapply stk_transport_disjoint; [exact XSA| exact MU8| exact WM8| cbn; split; [lia| split; [lia| exact I]]]| |lia].
      eapply stk_merge; [apply stk_of_rw_cells; exact LOC8| eapply stk_transport_disjoint; [exact XSC| exact MU8| exact WM8| cbn; split; [lia| split; [lia| exact I]]]| cbn; lia]. }
    clear loc8 LOC8.
    assert (MC8 : MemInvSc librep hp F dR st m8 cJ).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F dR dR st mJ m8
                [(ac_sp F - 336 + 64, ac_sp F - 336 + 68); (ac_sp F - 336 + 228, ac_sp F - 336 + 232)] cJ cJ);
        try eassumption; try reflexivity; try (apply Z.eq_le_incl; first [reflexivity | eassumption | (symmetry; eassumption)]).
      unfold PA_fr_lib.wbelow. repeat constructor; cbn; unfold S_V_OFF in *; lia. }
    assert (PRH8 : presS F (winArmS F) mJ m8).
    { eapply (presS_store2bS9 F st (LAH ++ LBLH) mJ m8 (winArmS F) (ac_sp F - 336 + 64) (ac_sp F - 336 + 68)
                (ac_sp F - 336 + 228) (ac_sp F - 336 + 232));
        [exact HPH| exact AOK| unfold S_DS_FRAME; lia| unfold S_DS_FRAME; lia| exact MU8| exact WM8| |];
        intros a Ha; right; unfold winDS, S_DS_FRAME, S_DS_SAVES_OFF; lia. }
    assert (PR08 : presS F (winArmS F) m m8) by (eapply PA_fr_lib.presS_trans; [exact PR0H| exact PRH8]).
    clear PRH8.
    rewrite <- (bits18S9 _ B0R).
    destruct (Api14.deflatePrime14_m ds1 (b0 mod 18) value) as [ds2 prc] eqn:EPR.
    destruct (DeflateApi2.deflatePending14_m ds2) as [[prc2 pend2] pb2] eqn:EPD2.
    cbv beta iota zeta.
    rewrite <- PWSJ.
    eapply evt_cut.
    { eapply (deflatePrime_siteOS F dR st m8 cJ slot z1 ds1 hn1 (b0 mod 18) value (ac_sp F - 336) []).
      - exact LR_SLOT_DEF.
      - exact LR_BLKS.
      - exact LR_ZTINV.
      - exact LR_HP_SOME.
      - exact LR_HP_NZ.
      - exact LR_ZSTRM.
      - exact AOK.
      - exact MC8.
      - exact DIJ.
      - exact KDR.
      - apply rw_cells_nil9S; lia.
      - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - unfold S_DS_FRAME; lia.
      - lia.
      - exact SLT.
      - exact NTHJ.
      - pose proof (Z.mod_pos_bound b0 18); lia.
      - lia.
      - exact PEND1.
      - exact STAT1.
      - unfold S9_RET_PRIME. vm_compute. reflexivity.
      - exact FRMJ. }
    intros ms9 PO9. unfold deflatePrime_siteOS.dprime_postOS in PO9. rewrite EPR in PO9.
    destruct PO9 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc9 & m9 & -> & FRM9 & RCR9
                     & MC9 & DI9 & PR89 & FR9).
    rewrite (ret_pc_even S9_RET_PRIME) by (unfold S9_RET_PRIME; cbn; lia).
    set (dK := LibRepDef_r2.def_slot_set dM slot z1 ds2 hn1) in *.
    assert (EK : LibRepDef_r2.def_slot_set dR slot z1 ds2 hn1 = dK) by (rewrite EDR; apply def_slot_set_twiceS9).
    rewrite EK in MC9, DI9.
    assert (KEEP9 : forall A cs, rw_cells psegsS m8 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                      rw_cells psegsS m9 A cs).
    { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR89| unfold S_DS_FRAME; lia| lia|].
      intros a Ha X. unfold winVS in X. lia. }
    pose proof (KEEP9 _ _ LC08 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as LC09.
    pose proof (KEEP9 _ _ P808 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as P809.
    pose proof (KEEP9 _ _ LC18 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as LC19.
    pose proof (KEEP9 _ _ N8 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as N9.
    pose proof (KEEP9 _ _ LC28 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as LC29.
    pose proof (KEEP9 _ _ P2448 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as P2449.
    pose proof (KEEP9 _ _ SV8 ltac:(unfold S_DS_SAVES_OFF; lia) ltac:(rewrite cells_size_map_C8_9S, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia)) as SV9.
    clear KEEP9.
    assert (PR09 : presS F (winArmS F) m m9).
    { eapply PA_fr_lib.presS_trans; [exact PR08|]. eapply P_fr_lib.presS_mono; [| exact PR89]. intros a X. left. exact X. }
    assert (NTHK : nthN slot (d_h dK) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |}).
    { unfold dK, LibRepDef_r2.def_slot_set. rewrite d_h_sd_hS9. apply nthN_set_nthN_sameS9. rewrite HLM. lia. }
    eapply sp9_c1.
    eapply evt_cut.
    { eapply (deflatePending_siteOS F (ac_sp F - 336) dK st m9 cJ [] slot z1 ds2 hn1 (Z_to_bv 64 0) (Z_to_bv 64 0)).
      - exact AOK.
      - exact MC9.
      - apply rw_cells_nil9S; lia.
      - cbn; unfold deflatePending_siteOS.DPD_PEND_OFF_S; lia.
      - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - unfold deflatePending_siteOS.DPD_BITS_OFF_S; lia.
      - exact SPD16.
      - unfold S_DS_FRAME; lia.
      - unfold deflatePending_siteOS.DPD_DEPTH_S; lia.
      - exact SLT.
      - exact NTHK.
      - unfold deflatePending_siteOS.DPD_PEND_OFF_S; exact P809.
      - unfold deflatePending_siteOS.DPD_BITS_OFF_S; exact P2449.
      - unfold S9_RET_PEND2. vm_compute. reflexivity.
      - exact FRM9. }
    intros ms10 PO10. unfold deflatePending_siteOS.dpd_postOS in PO10. rewrite EPD2 in PO10.
    destruct PO10 as (e0 & e1' & e2' & g1 & g2 & g3 & g4 & g5 & g6 & g7 & e3' & e4' & e5' & e6' & fc10 & m10 & -> & FRM10 & RCR10 & PDR2
                      & PBR2 & MC10 & PC10 & BC10 & PR910 & MU10 & WM10 & FR10).
    rewrite (ret_pc_even S9_RET_PEND2) by (unfold S9_RET_PEND2; cbn; lia).
    unfold deflatePending_siteOS.DPD_PEND_OFF_S, deflatePending_siteOS.DPD_BITS_OFF_S in PC10, BC10, PR910, MU10.
    assert (PC10' : rw_cells psegsS m10 (ac_sp F - 336 + 64) [C4 (Z_to_bv 64 pend2)]).
    { revert PC10. destruct (prc2 =? Z_STREAM_ERROR) eqn:EQ; intros PC10; [| exact PC10].
      apply Z.eqb_eq in EQ. destruct (pend_err14S9 ds2 prc2 pend2 pb2 EPD2 EQ) as [E1 _]. rewrite E1. exact PC10. }
    assert (BC10' : rw_cells psegsS m10 (ac_sp F - 336 + 228) [C4 (Z_to_bv 64 pb2)]).
    { revert BC10. destruct (prc2 =? Z_STREAM_ERROR) eqn:EQ; intros BC10; [| exact BC10].
      apply Z.eqb_eq in EQ. destruct (pend_err14S9 ds2 prc2 pend2 pb2 EPD2 EQ) as [_ E2]. rewrite E2. exact BC10. }
    clear PC10 BC10.
    assert (T10 : forall A cs, rw_cells psegsS m9 A cs -> (A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 64 \/
                   (ac_sp F - 336 + 68 <= A /\ A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 228) \/ ac_sp F - 336 + 232 <= A) ->
                   ac_sp F - 336 <= A -> rw_cells psegsS m10 A cs).
    { intros A cs H HD HA. eapply rw_cells_transport; [exact H| exact MU10| exact WM10| cbn; split; [lia| split; [lia| split; [lia| exact I]]]]. }
    pose proof (T10 _ _ LC09 ltac:(cbn; lia) ltac:(lia)) as LC010. pose proof (T10 _ _ LC19 ltac:(cbn; lia) ltac:(lia)) as LC110.
    pose proof (T10 _ _ N9 ltac:(cbn; lia) ltac:(lia)) as N10. pose proof (T10 _ _ LC29 ltac:(cbn; lia) ltac:(lia)) as LC210.
    pose proof (T10 _ _ SV9 ltac:(unfold S_DS_SAVES_OFF; lia) ltac:(unfold S_DS_SAVES_OFF; lia)) as SV10.
    clear T10.
    assert (PR010 : presS F (winArmS F) m m10).
    { eapply PA_fr_lib.presS_trans; [exact PR09|]. eapply P_fr_lib.presS_mono; [| exact PR910].
      intros a Ha. right. unfold winDS, S_DS_FRAME, S_DS_SAVES_OFF in *. lia. }
    apply evt_done.
    unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbn beta.
    change (sd_h dM (set_nthN slot (d_h dM) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |})) with dK.
    apply PA_fr_lib.implM_prefix'.
    eapply (sp9_c2 _ (ac_sp F - 336) pend2 pb2 (Z_to_bv 64 (b0 mod 18)) (Z_to_bv 64 value) (Z_to_bv 64 prc) m10);
      [lia| lia| exact PDR2| exact PBR2| exact PC10'| exact BC10'|].
    apply evt_done.
    assert (OBK : d_out_bytes dK + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MFM) as OBH. unfold dK, LibRepDef_r2.def_slot_set. cbn [d_out_bytes sd_h]. clear -OBH RM3 KB K0; lia. }
    eapply implMD_bind.
    { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) dK st m10 cJ Printf_zfmts.ZF_def_prime_bits _
                [PA_i (b0 mod 18); PA_i value; PA_i prc; PA_u pend2; PA_i pb2] S9_FMT [] []).
      - exact AOK.
      - exact MC10.
      - apply rw_cells_nil9S; lia.
      - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - unfold S_DS_FRAME; lia.
      - lia.
      - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil9S; lia.
      - vm_compute; reflexivity.
      - cbn [Pf_iface.args_static app].
        split; [apply S_A15_lib.arg_i_ofS; pose proof (Z.mod_pos_bound b0 18); lia|].
        split; [apply S_A15_lib.arg_i_ofS; lia|].
        split; [apply S_A15_lib.arg_i_ofS; exact RCR9|].
        split; [split; [exact PDR2| rewrite sx32_lit32S9; apply Z.mod_small; lia]|].
        split; [split; [exact PBR2| apply sx32_lit32S9]| exact I].
      - apply A9_zlines.zline_def_prime; [pose proof (Z.mod_pos_bound b0 18); lia| lia| exact RCR9| exact PDR2| exact PBR2].
      - vm_compute; reflexivity.
      - exact (dprime_line9U_len (b0 mod 18) value prc pend2 pb2).
      - exact (dprime_line9U_bytes (b0 mod 18) value prc pend2 pb2).
      - match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia.
      - exact OBK.
      - exact FRM10. }
    cbv beta. intros [] d11 st11 ms11 PO11.
    destruct PO11 as (o0 & o1 & o2 & h0 & h1' & h2' & h3' & h4' & h5' & h6' & h7' & o3 & o4 & o5 & o6 & FR11 & fc11 & m11 & -> & FRM11 & Ed11
                      & MC11 & FC11 & PR11 & MU11 & WM11).
    cbn [snd] in Ed11, MC11. subst d11.
    set (L9 := s"def_prime bits=" ++ _ ++ _) in *.
    pose proof (mf_trans _ _ _ _ _ MFM (S_A15_lib.hstore_mf0S _ _ _
                  (set_nthN slot (d_h dM) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |}) MFM)
                  K0 ltac:(lia)) as MF0K.
    assert (PCK : d_pc dK <= d_fe dK).
    { pose proof (mf_pc _ _ _ MFM) as Q1. pose proof (mf_fe _ _ _ MFM) as Q2. unfold dK, LibRepDef_r2.def_slot_set.
      cbn [d_pc d_fe sd_h]. clear - Q1 Q2; lia. }
    assert (MFN : mf 1 dK (PA_model.vnote_d true L9 dK)).
    { apply PA_model.vnote_d_mf; [subst L9; exact (proj2 (dprime_line9U_len (b0 mod 18) value prc pend2 pb2))| exact PCK]. }
    pose proof (mf_trans _ _ _ _ _ MF0K MFN ltac:(lia) ltac:(lia)) as MF11.
    apply implMD_ret.
    rewrite (ret_pc_even S9_RET_NOTE) by (unfold S9_RET_NOTE; cbn; lia).
    eapply (sp9_c3 _ prc m11 FR11 fc11); [exact RCR9|].
    assert (KEEP11 : forall A cs, rw_cells psegsS m10 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                       rw_cells psegsS m11 A cs).
    { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR11| unfold S_DS_FRAME; lia| lia|].
      intros a Ha X. unfold winVS in X. lia. }
    destruct (locals_close9S m11 (ac_sp F - 336) l0 _ l1 _ l2 _
                (KEEP11 _ _ LC010 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia))
                (KEEP11 _ _ PC10' ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia))
                (KEEP11 _ _ LC110 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia))
                (KEEP11 _ _ N10 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia))
                (KEEP11 _ _ LC210 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia))
                (KEEP11 _ _ BC10' ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)))
      as (loc11 & LOC11).
    assert (SV11 : rw_cells psegsS m11 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
      by (apply KEEP11; [exact SV10| unfold S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_9S, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia]).
    apply evt_done. unfold arm_postS. cbv beta iota. rewrite rc_okZ_eq9S.
    do 31 eexists. split; [reflexivity|].
    split; [exact FRM11|]. split; [destruct (prc =? 0); lia|].
    split; [eexists; exact MC11|].
    split; [exact SV11|].
    split; [exact LOC11|].
    split.
    { eapply PA_fr_lib.presS_trans; [exact PR010|]. eapply P_fr_lib.presS_mono; [| exact PR11]. intros a X. left. exact X. }
    eapply mf_arm_frame; [exact MF11| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
  Qed.

  Theorem s9_core : ArmBudKS.arm_stmtSxK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 9%N.
  Proof.
    unfold ArmBudKS.arm_stmtSxK.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM _ GZR XK KD0.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (WD : (want_def_site_stmtOS.WD_DEPTH_S <=? 20608) = true) by (vm_compute; reflexivity). apply Z.leb_le in WD.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 9%N d) with (zstepS 9%N d).
    rewrite Z9S. unfold ZArmsGen.op_def_prime.
    change (ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps) with want_def_site_stmtOS.want_def_mPS.
    rewrite <- sp9_entry_arm. unfold wz in *.
    pose proof PA_fr_lib.S_V_OFF_val as EVO.
    assert (RD0 : (deflateReset_siteOS.DEFLATERESET_DEPTH_S <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in RD0.
    assert (PD0 : (deflatePrime_siteOS.DEFLATEPRIME_DEPTH_S <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in PD0.
    assert (ND : (S_VNOTE_DEPTH <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : al16S9 (ac_sp F - 336)) by (unfold al16S9; rewrite Zminus_mod, A16; reflexivity).
    assert (SPD8 : al8S9 (ac_sp F - 336)) by (unfold al8S9; clear - A16; Z.div_mod_to_equations; lia).
    assert (HN8 : al8S9 (ac_sp F - 336 + 112)) by (unfold al8S9; clear - A16; Z.div_mod_to_equations; lia).
    assert (V8 : al8S9 (ac_sp F + S_V_OFF)) by (unfold al8S9, S_V_OFF; clear - A16; Z.div_mod_to_equations; lia).
    clear A16.
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZB).
    

    pose proof (rw_cells_split_CB psegsS m (ac_sp F - 336) [] 232 loc [] [64; 4; 44; 8; 108; 4]%nat LOC eq_refl) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (CB 64 ?a :: CB 4 ?b :: CB 44 ?c :: CB 8 ?e :: CB 108 ?f :: CB 4 ?g :: _) =>
      set (l0 := a) in LS; set (lp := b) in LS; set (l1 := c) in LS; set (lh := e) in LS; set (l2 := f) in LS; set (lb := g) in LS end.
    pose proof (rw_cells_cb_wordsS m (ac_sp F - 336) [CB 64 l0; CB 4 lp; CB 44 l1] 1 lh [CB 108 l2; CB 4 lb] LS) as LW.
    cbn [zcells zjunks app map firstn skipn] in LW.
    set (w128 := zjunk _) in LW.
    pose proof (proj1 (rw_cells_app psegsS _ _ [CB 64 l0] _) LW) as [LC0 LW1]. cbn [cells_size csize Nat.add] in LW1.
    pose proof (proj1 (rw_cells_app psegsS _ _ [CB 4 lp] _) LW1) as [P80 LW2]. cbn [cells_size csize Nat.add] in P80, LW2.
    pose proof (proj1 (rw_cells_app psegsS _ _ [CB 44 l1] _) LW2) as [LC1 LW3]. cbn [cells_size csize Nat.add] in LC1, LW3.
    pose proof (proj1 (rw_cells_app psegsS _ _ [C8 (Z_to_bv 64 w128)] _) LW3) as [N0 LW4]. cbn [cells_size csize Nat.add] in N0, LW4.
    pose proof (proj1 (rw_cells_app psegsS _ _ [CB 108 l2] _) LW4) as [LC2 P244]. cbn [cells_size csize Nat.add] in LC2, P244.
    change (Z.of_nat 64) with 64 in P80, LC1, N0, LC2, P244.
    change (Z.of_nat 4) with 4 in LC1, N0, LC2, P244.
    change (Z.of_nat 44) with 44 in N0, LC2, P244.
    change (Z.of_nat 8) with 8 in LC2, P244.
    change (Z.of_nat 108) with 108 in P244.
    replace (ac_sp F - 336 + 64 + 4) with (ac_sp F - 336 + 68) in LC1 by lia.
    replace (ac_sp F - 336 + 64 + 4 + 44) with (ac_sp F - 336 + 112) in N0 by lia.
    replace (ac_sp F - 336 + 64 + 4 + 44 + 8) with (ac_sp F - 336 + 120) in LC2 by lia.
    replace (ac_sp F - 336 + 64 + 4 + 44 + 8 + 108) with (ac_sp F - 336 + 228) in P244 by lia.
    apply cb4_c4S9 in P80. apply cb4_c4S9 in P244.
    clear LS LW LW1 LW2 LW3 LW4.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (sp9_s0 _ (ac_sp F - 336) (Z_to_bv 64 w128) m FR fc); [lia| lia| exact SPD8| exact MEMI| exact N0|].
    intros m1 MU1 WM1 MI1 N1. apply evt_done.
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply (S_A15_lib.stk_store_cellS m m1 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 0)]
                [(ac_sp F - 336 + 112, ac_sp F - 336 + 120)]);
        [exact ST| lia| cbn; lia| exact MU1| exact WM1| cbn; split; [lia| exact I]| cbn; split; [lia| exact I]| exact N1]. }
    assert (V1 : VAT psegsS m1 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V0| exact MU1| exact WM1| rewrite vcells_size; cbn; split; [lia| exact I]]. }
    destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d d st m m1 c c (ac_sp F - 336 + 112) (ac_sp F - 336 + 120)
                AOK MC MU1 WM1 MI1 ST1 ltac:(unfold S_DS_FRAME; lia) ltac:(lia) V1 REL WF eq_refl eq_refl
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [MC1 PR01].
    assert (T1 : forall A cs, rw_cells psegsS m A cs -> (A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 112 \/ ac_sp F - 336 + 120 <= A) ->
                   rw_cells psegsS m1 A cs).
    { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    pose proof (T1 _ _ LC0 ltac:(cbn; lia)) as LC01. pose proof (T1 _ _ P80 ltac:(cbn; lia)) as P801.
    pose proof (T1 _ _ LC1 ltac:(cbn; lia)) as LC11. pose proof (T1 _ _ LC2 ltac:(cbn; lia)) as LC21.
    pose proof (T1 _ _ P244 ltac:(cbn; lia)) as P2441.
    pose proof (T1 _ _ SV ltac:(rewrite cells_size_map_C8_9S, LSV; unfold S_DS_SAVES_OFF; lia)) as SV1.
    clear T1.
     
    eapply (implMD_bind_and9 _ _ _ _ _ (fun r => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk (snd r) /\ BlkWantS.WK (fst r))).
    { eapply (want_def_site_stmtOS LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_FA_READY KILL_S HPUT_S F (ac_sp F - 336) [] d st m1 c (ac_sp F - 336 + 112)).
      - exact AOK.
      - exact MC1.
      - apply rw_cells_nil9S; lia.
      - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - unfold S_DS_FRAME; lia.
      - lia.
      - exact DI.
      - lia.
      - unfold want_def_site_stmtOS.ZD_TICKS_S; lia.
      - lia.
      - right. unfold S_DS_FRAME, S_DS_SAVES_OFF. cbn [cells_size Z.of_nat].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [exact HN8|]. eexists; exact N1.
      - exact FRM.
      - assert (XK1 : ExitKitP.exit_kitP m1).
        { apply (ExitKitP.exit_kitP_munch _ m m1 MU1 WM1); [| exact XK].
          intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (HI1 & _).
          cbn [outside]. split; [| exact I]. intros R. clear - HI1 R AL ALO ARS. lia. }
        exact (proj2 (proj2 XK1)).
      - gzt. clear - RM2. lia. }
    {  
      exact (BlkWantS.dT_want_def_blk raw_malloc raw_free ps_so set_so_ps d st KD0). }
    cbv beta. intros w d2 st2 ms2 PO2 [KD2 _]. cbn [fst snd] in KD2.
    destruct PO2 as (q0 & q1 & q2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FRM2 & MC2 & FC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even S9_RET_WD) by (unfold S9_RET_WD; cbn; lia).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    assert (KEEP2 : forall A cs, rw_cells psegsS m1 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
                      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ want_def_site_stmtOS.hnWinOS F (ac_sp F - 336 + 112) a) ->
                      rw_cells psegsS m2 A cs).
    { intros A cs H HA HB HW. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR2| unfold S_DS_FRAME; lia| exact HB| exact HW]. }
    assert (LC02 : rw_cells psegsS m2 (ac_sp F - 336) [CB 64 l0]).
    { apply KEEP2; [exact LC01| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (P802 : rw_cells psegsS m2 (ac_sp F - 336 + 64) [C4 (Z_to_bv 64 (bytes_le_to_Z lp))]).
    { apply KEEP2; [exact P801| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (LC12 : rw_cells psegsS m2 (ac_sp F - 336 + 68) [CB 44 l1]).
    { apply KEEP2; [exact LC11| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (LC22 : rw_cells psegsS m2 (ac_sp F - 336 + 120) [CB 108 l2]).
    { apply KEEP2; [exact LC21| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (P2442 : rw_cells psegsS m2 (ac_sp F - 336 + 228) [C4 (Z_to_bv 64 (bytes_le_to_Z lb))]).
    { apply KEEP2; [exact P2441| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { apply KEEP2; [exact SV1| unfold S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_9S, LSV; unfold S_DS_SAVES_OFF; lia|].
      intros a Ha [X|[_ X]]; rewrite cells_size_map_C8_9S, LSV in Ha; unfold S_DS_SAVES_OFF in Ha; unfold winVS in X; lia. }
    assert (PR02 : presS F (S_A15_lib.W15S F) m m2).
    { eapply PA_fr_lib.presS_trans.
      - eapply P_fr_lib.presS_mono; [| exact PR01]. intros a Ha. right. unfold S_DS_FRAME. cbv beta in Ha. lia.
      - eapply P_fr_lib.presS_mono; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; unfold S_DS_FRAME; lia]. }
    clear LC01 P801 LC11 LC21 P2441 SV1 KEEP2.
     
    eapply (S_A15_lib.implMD_run_bindS (DslPrimD.dsl_choice 18) (A26D.choiceD 18)); [intros st0; apply A26D.dsl_choice_run|].
    cbv beta.
    eapply (S_A15_lib.implMD_run_bindS DslPrimD.dsl_u16 A26D.u16D); [intros st0; apply A26D.dsl_u16_run|].
    cbv beta.
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
    pose proof (S_A15_lib.u8_pre_ofS hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (F1 & F2 & F3 & F4 & F5 & Frest).
    pose proof (mf_prog _ _ _ MF2) as EP2. rewrite EP2 in PRE2.
    set (P := to_bytes (d_prog d)) in *.
    assert (PB2 : u8ro psegsS m2 (mv_prog c2) P) by (rewrite F1; unfold u8ro; subst P; rewrite <- EP2; exact PAY2).
    apply PA_fr_lib.implM_prefix'.
     
    pose proof PRE2 as (_ & _ & _ & _ & PL2 & PCFE2 & FEPL2 & _ & _).
    assert (PLO2 : mv_prog c2 + mv_prog_len c2 <= ac_lo F).
    { rewrite F1, <- PL2. subst P. rewrite PA_fr_lib.to_bytes_length. rewrite EP2 in PTOP2. unfold zlength in PTOP2. lia. }
    eapply (sp9_s1 _ (ac_sp F - 336) (ac_sp F + S_V_OFF) pv c2 P m2);
      [lia| lia| exact V2| exact WFC2| exact MEMI2| exact PB2| exact PL2| lia| unfold S_V_OFF; lia| exact PCFE2| exact FEPL2| exact PVR|].
    intros m3 y11 y12. rewrite obyte9_u8S. cbv beta iota. intros V3 MU3 WM3 MI3.
     
    pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (UB3 & REL3 & WF3 & K3). rewrite EP2 in UB3. fold P in UB3.
    pose proof (PA_model.u8D_prstep d2) as PS3.
    pose proof (S_A15_lib.u8D_stepsS d2) as EST3.
    assert (CH3 : A26D.choiceD 18 d2 = ((Z.to_N (fst (A26D.u8D d2)) mod 18)%N, snd (A26D.u8D d2))).
    { unfold A26D.choiceD. destruct (A26D.u8D d2) as [b0 dd]. reflexivity. }
    rewrite CH3. cbn [fst snd].
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    pose proof (PA_model.prstep_mf _ _ PS3 PC2) as MF3.
    pose proof (PA_model.prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    pose proof K3 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    set (d3 := snd (A26D.u8D d2)) in *.
    set (c3 := set_pc c2 (P_aflag.u8_pc c2)) in *.
    assert (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; split; [unfold S_V_OFF; lia| exact I]]. }
    destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d2 d3 st2 m2 m3 c2 c3
                (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24) AOK MC2 MU3 WM3 MI3 ST3
                ltac:(unfold S_DS_FRAME, S_V_OFF; lia) ltac:(lia) V3 REL3 WF3 eq_refl eq_refl
                E3A E3H E3T E3B E3P E3C E3S E3N EST3) as [MC3 PR23].
    assert (T3 : forall A cs, rw_cells psegsS m2 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF + 16 ->
                   rw_cells psegsS m3 A cs).
    { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU3| exact WM3| cbn; split; [lia| exact I]]. }
    pose proof (T3 _ _ LC02 ltac:(cbn; unfold S_V_OFF; lia)) as LC03. pose proof (T3 _ _ P802 ltac:(cbn; unfold S_V_OFF; lia)) as P803.
    pose proof (T3 _ _ LC12 ltac:(cbn; unfold S_V_OFF; lia)) as LC13. pose proof (T3 _ _ N2 ltac:(cbn; unfold S_V_OFF; lia)) as N3.
    pose proof (T3 _ _ LC22 ltac:(cbn; unfold S_V_OFF; lia)) as LC23. pose proof (T3 _ _ P2442 ltac:(cbn; unfold S_V_OFF; lia)) as P2443.
    pose proof (T3 _ _ SV2 ltac:(rewrite cells_size_map_C8_9S, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia)) as SV3.
    clear T3.
    assert (PR03 : presS F (S_A15_lib.W15S F) m m3).
    { eapply PA_fr_lib.presS_trans; [exact PR02|]. eapply P_fr_lib.presS_mono; [| exact PR23].
      intros a Ha. left. unfold winVS, S_V_OFF in *. lia. }
     
    assert (PB3 : u8ro psegsS m3 (mv_prog c3) P).
    { pose proof MC3 as (LA3 & LBL3 & V3q & REL3q & WF3q & CH3q & SCR3 & HP3 & CBK3 & LR3 & AEF3 & SO3 & PAY3 & PAYrest).
      pose proof REL3q as (G1 & _). rewrite G1. unfold u8ro. subst P. rewrite <- EP2, <- E3P. exact PAY3. }
     
    pose proof (P_aflag.u8_pre_next _ _ _ PRE2) as PRE3. fold c3 in PRE3.
    eapply evt_cut; [eapply (P_u16_u64.P_dsl_u16_spec (ac_sp F + S_V_OFF) c3 P m3);
                     [exact V3| exact PB3| exact MI3| exact (P_stage.opnd_of_u8_pre' _ _ _ PRE3)]|].
    intros ms4 PO4. unfold P_u16_u64.P_dsl_u16_post in PO4.
    destruct PO4 as (z11 & z12 & z13 & z14 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4).
    rewrite (ret_pc_even S9_RET_U16) by (unfold S9_RET_U16; cbn; lia).
     
    pose proof (u16_simS9 hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (UV4 & REL4 & WF4 & K4).
    assert (EP3 : d_prog d3 = d_prog d) by (rewrite E3P; exact EP2).
    rewrite EP3 in UV4, REL4. fold P in UV4, REL4.
    pose proof K4 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
    assert (EST4 : d_steps (snd (A26D.u16D d3)) = d_steps d3).
    { unfold A26D.u16D. pose proof (S_A15_lib.u8D_stepsS d3) as X1. destruct (A26D.u8D d3) as [ub1 ue1]. cbn [snd] in X1.
      pose proof (S_A15_lib.u8D_stepsS ue1) as X2. destruct (A26D.u8D ue1) as [ub2 ue2]. cbn [snd] in X2 |- *. congruence. }
    assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF3); pose proof (mf_fe _ _ _ MF3); lia).
    assert (MD4 : mf 0 d3 (snd (A26D.u16D d3)) /\ dinv (snd (A26D.u16D d3))).
    { unfold A26D.u16D. pose proof (PA_model.u8D_prstep d3) as S1. destruct (A26D.u8D d3) as [ub1 ue1]. cbn [snd] in S1.
      pose proof (PA_model.prstep_mf _ _ S1 PC3) as M1. pose proof (PA_model.prstep_dinv _ _ S1 PC3 DI3) as D1.
      assert (PE1 : d_pc ue1 <= d_fe ue1) by (pose proof (mf_pc _ _ _ M1); pose proof (mf_fe _ _ _ M1); lia).
      pose proof (PA_model.u8D_prstep ue1) as S2. destruct (A26D.u8D ue1) as [ub2 ue2]. cbn [snd] in S2 |- *.
      split; [replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact M1| exact (PA_model.prstep_mf _ _ S2 PE1)| lia| lia]|].
      exact (PA_model.prstep_dinv _ _ S2 PE1 D1). }
    destruct MD4 as [MF4 DI4].
    set (d4 := snd (A26D.u16D d3)) in *.
    set (c4 := set_pc c3 (snd (P_u16_u64.u16_fun (mv_frame_end c3) P (mv_pc c3)))) in *.
     
    assert (KD4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d4) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk_eqh; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk_eqh; [exact KD2| exact E3H]| exact E4H]).
    assert (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; split; [unfold S_V_OFF; lia| exact I]]. }
    destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d3 d4 st2 m3 m4 c3 c4
                (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24) AOK MC3 MU4 WM4 MI4 ST4
                ltac:(unfold S_DS_FRAME, S_V_OFF; lia) ltac:(lia) V4 REL4 WF4 eq_refl eq_refl
                E4A E4H E4T E4B E4P E4C E4S E4N EST4) as [MC4 PR34].
    assert (PR04 : presS F (winArmS F) m m4).
    { eapply PA_fr_lib.presS_trans.
      - eapply P_fr_lib.presS_mono; [exact (S_A15_lib.W15S_arm F)| exact PR03].
      - eapply P_fr_lib.presS_mono; [| exact PR34]. intros a Ha. left. unfold winVS, S_V_OFF in *. lia. }
    assert (T4 : forall A cs, rw_cells psegsS m3 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF + 16 ->
                   rw_cells psegsS m4 A cs).
    { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU4| exact WM4| cbn; split; [lia| exact I]]. }
    pose proof (T4 _ _ LC03 ltac:(cbn; unfold S_V_OFF; lia)) as LC04. pose proof (T4 _ _ P803 ltac:(cbn; unfold S_V_OFF; lia)) as P804.
    pose proof (T4 _ _ LC13 ltac:(cbn; unfold S_V_OFF; lia)) as LC14. pose proof (T4 _ _ N3 ltac:(cbn; unfold S_V_OFF; lia)) as N4.
    pose proof (T4 _ _ LC23 ltac:(cbn; unfold S_V_OFF; lia)) as LC24. pose proof (T4 _ _ P2443 ltac:(cbn; unfold S_V_OFF; lia)) as P2444.
    pose proof (T4 _ _ SV3 ltac:(rewrite cells_size_map_C8_9S, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia)) as SV4.
    clear T4.
    pose proof (mf_trans _ _ _ _ _ MF2 MF3 ltac:(gzt; lia) ltac:(lia)) as MF03.
    pose proof (mf_trans _ _ _ _ _ MF03 MF4 ltac:(gzt; lia) ltac:(lia)) as MF04.
     
    eapply (sp9_s2 _ (ac_sp F - 336) pv _ _ m4); [lia| lia| exact SPD8| exact PVR| exact MI4| exact P804| exact P2444| |].
    -  
      intros m5 PV0 MU5 WM5 MI5 P805 P2445.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done. cbn beta iota zeta.
      apply implMD_ret. apply evt_done.
      assert (T5 : forall A cs, rw_cells psegsS m4 A cs -> (A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 64 \/
                     (ac_sp F - 336 + 68 <= A /\ A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 228) \/ ac_sp F - 336 + 232 <= A) ->
                     rw_cells psegsS m5 A cs).
      { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU5| exact WM5| cbn; split; [lia| split; [lia| exact I]]]. }
      pose proof (T5 _ _ LC04 ltac:(cbn; lia)) as LC05. pose proof (T5 _ _ LC14 ltac:(cbn; lia)) as LC15.
      pose proof (T5 _ _ N4 ltac:(cbn; lia)) as N5. pose proof (T5 _ _ LC24 ltac:(cbn; lia)) as LC25.
      pose proof (T5 _ _ SV4 ltac:(unfold S_DS_SAVES_OFF; lia)) as SV5.
      clear T5.
      destruct (locals_close9S m5 (ac_sp F - 336) l0 _ l1 _ l2 _ LC05 P805 LC15 N5 LC25 P2445) as (loc5 & LOC5).
      assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsS m4 (ac_lo F) (ac_sp F - 336) (ac_sp F) ST4 ltac:(lia)) as [XSA XSB].
        destruct (stk_split psegsS m4 (ac_sp F - 336) (ac_sp F - 336 + 232) (ac_sp F) XSB ltac:(lia)) as [_ XSC].
        eapply stk_merge; [eapply stk_transport_disjoint; [exact XSA| exact MU5| exact WM5| cbn; split; [lia| split; [lia| exact I]]]| |lia].
        eapply stk_merge; [apply stk_of_rw_cells; exact LOC5| eapply stk_transport_disjoint; [exact XSC| exact MU5| exact WM5| cbn; split; [lia| split; [lia| exact I]]]| cbn; lia]. }
      assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c4).
      { unfold VAT in *. eapply rw_cells_transport; [exact V4| exact MU5| exact WM5| rewrite vcells_size; cbn; split; [unfold S_V_OFF; lia| split; [unfold S_V_OFF; lia| exact I]]]. }
      assert (MC5 : MemInvSc librep hp F d4 st2 m5 c4).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d4 st2 m4 m5
                  [(ac_sp F - 336 + 64, ac_sp F - 336 + 68); (ac_sp F - 336 + 228, ac_sp F - 336 + 232)] c4 c4);
          try eassumption; try reflexivity; try (apply Z.eq_le_incl; first [reflexivity | eassumption | (symmetry; eassumption)]).
        unfold PA_fr_lib.wbelow. repeat constructor; cbn; unfold S_V_OFF in *; lia. }
      assert (PR45 : presS F (winArmS F) m4 m5).
      { pose proof MC4 as (LA4 & LBL4 & _ & _ & _ & _ & _ & HP4 & _).
        eapply (presS_store2bS9 F st2 (LA4 ++ LBL4) m4 m5 (winArmS F) (ac_sp F - 336 + 64) (ac_sp F - 336 + 68)
                  (ac_sp F - 336 + 228) (ac_sp F - 336 + 232));
          [exact HP4| exact AOK| unfold S_DS_FRAME; lia| unfold S_DS_FRAME; lia| exact MU5| exact WM5| |];
          intros a Ha; right; unfold winDS, S_DS_FRAME, S_DS_SAVES_OFF; lia. }
      assert (PR05 : presS F (winArmS F) m m5) by (eapply PA_fr_lib.presS_trans; [exact PR04| exact PR45]).
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM2|]. split; [unfold DSL_SKIP; lia|]. split; [exists c4; exact MC5|].
      split; [exact SV5|]. split; [exact LOC5|]. split; [exact PR05|].
      eapply mf_arm_frame; [exact MF04| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
    -  
      intros m5 PNZ MU5 WM5 MI5 P805 P2445.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in W'E. unfold wz in W'E. subst w'. subst pv.
      apply evt_done. cbn beta iota zeta.
      destruct (DeflateApi2.deflatePending14_m ds) as [[prc0 pend0] pb0] eqn:EPD0.
      destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:ER.
      cbn beta iota zeta.
      assert (T5 : forall A cs, rw_cells psegsS m4 A cs -> (A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 64 \/
                     (ac_sp F - 336 + 68 <= A /\ A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 228) \/ ac_sp F - 336 + 232 <= A) ->
                     rw_cells psegsS m5 A cs).
      { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU5| exact WM5| cbn; split; [lia| split; [lia| exact I]]]. }
      pose proof (T5 _ _ LC04 ltac:(cbn; lia)) as LC05. pose proof (T5 _ _ LC14 ltac:(cbn; lia)) as LC15.
      pose proof (T5 _ _ N4 ltac:(cbn; lia)) as N5. pose proof (T5 _ _ LC24 ltac:(cbn; lia)) as LC25.
      pose proof (T5 _ _ SV4 ltac:(unfold S_DS_SAVES_OFF; lia)) as SV5.
      clear T5.
      destruct (locals_close9S m5 (ac_sp F - 336) l0 _ l1 _ l2 _ LC05 P805 LC15 N5 LC25 P2445) as (loc5 & LOC5).
      assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsS m4 (ac_lo F) (ac_sp F - 336) (ac_sp F) ST4 ltac:(lia)) as [XSA XSB].
        destruct (stk_split psegsS m4 (ac_sp F - 336) (ac_sp F - 336 + 232) (ac_sp F) XSB ltac:(lia)) as [_ XSC].
        eapply stk_merge; [eapply stk_transport_disjoint; [exact XSA| exact MU5| exact WM5| cbn; split; [lia| split; [lia| exact I]]]| |lia].
        eapply stk_merge; [apply stk_of_rw_cells; exact LOC5| eapply stk_transport_disjoint; [exact XSC| exact MU5| exact WM5| cbn; split; [lia| split; [lia| exact I]]]| cbn; lia]. }
      clear loc5 LOC5.
      assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c4).
      { unfold VAT in *. eapply rw_cells_transport; [exact V4| exact MU5| exact WM5| rewrite vcells_size; cbn; split; [unfold S_V_OFF; lia| split; [unfold S_V_OFF; lia| exact I]]]. }
      assert (MC5 : MemInvSc librep hp F d4 st2 m5 c4).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d4 st2 m4 m5
                  [(ac_sp F - 336 + 64, ac_sp F - 336 + 68); (ac_sp F - 336 + 228, ac_sp F - 336 + 232)] c4 c4);
          try eassumption; try reflexivity; try (apply Z.eq_le_incl; first [reflexivity | eassumption | (symmetry; eassumption)]).
        unfold PA_fr_lib.wbelow. repeat constructor; cbn; unfold S_V_OFF in *; lia. }
      assert (PR45 : presS F (winArmS F) m4 m5).
      { pose proof MC4 as (LA4 & LBL4 & _ & _ & _ & _ & _ & HP4 & _).
        eapply (presS_store2bS9 F st2 (LA4 ++ LBL4) m4 m5 (winArmS F) (ac_sp F - 336 + 64) (ac_sp F - 336 + 68)
                  (ac_sp F - 336 + 228) (ac_sp F - 336 + 232));
          [exact HP4| exact AOK| unfold S_DS_FRAME; lia| unfold S_DS_FRAME; lia| exact MU5| exact WM5| |];
          intros a Ha; right; unfold winDS, S_DS_FRAME, S_DS_SAVES_OFF; lia. }
      assert (PR05 : presS F (winArmS F) m m5) by (eapply PA_fr_lib.presS_trans; [exact PR04| exact PR45]).
      clear PR45 PR04.
      assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
        by (rewrite E4H, E3H; exact NTH).
       
      apply PA_fr_lib.implM_prefix'. eapply evt_cut.
      { eapply (deflatePending_siteOS F (ac_sp F - 336) d4 st2 m5 c4 [] slot z ds hnv (Z_to_bv 64 0) (Z_to_bv 64 0)).
        - exact AOK.
        - exact MC5.
        - apply rw_cells_nil9S; lia.
        - cbn; unfold deflatePending_siteOS.DPD_PEND_OFF_S; lia.
        - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        - unfold deflatePending_siteOS.DPD_BITS_OFF_S; lia.
        - exact SPD16.
        - unfold S_DS_FRAME; lia.
        - unfold deflatePending_siteOS.DPD_DEPTH_S; lia.
        - exact SLT.
        - exact NTH4.
        - unfold deflatePending_siteOS.DPD_PEND_OFF_S; exact P805.
        - unfold deflatePending_siteOS.DPD_BITS_OFF_S; exact P2445.
        - unfold S9_RET_PEND. vm_compute. reflexivity.
        - exact FRM2. }
      intros ms6 PO6. unfold deflatePending_siteOS.dpd_postOS in PO6. rewrite EPD0 in PO6.
      destruct PO6 as (v0 & v1 & v2 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & v3 & v4 & v5 & v6 & fc6 & m6 & -> & FRM6 & RCR0 & PDR0 & PBR0
                       & MC6 & PC6 & BC6 & PR56 & MU6 & WM6 & FR6).
      rewrite (ret_pc_even S9_RET_PEND) by (unfold S9_RET_PEND; cbn; lia).
      unfold deflatePending_siteOS.DPD_PEND_OFF_S, deflatePending_siteOS.DPD_BITS_OFF_S in PC6, BC6, PR56, MU6.
      assert (PC6' : rw_cells psegsS m6 (ac_sp F - 336 + 64) [C4 (Z_to_bv 64 pend0)]).
      { revert PC6. destruct (prc0 =? Z_STREAM_ERROR) eqn:EQ; intros PC6; [| exact PC6].
        apply Z.eqb_eq in EQ. destruct (pend_err14S9 ds prc0 pend0 pb0 EPD0 EQ) as [E1 _]. rewrite E1. exact PC6. }
      clear PC6.
      assert (T6 : forall A cs, rw_cells psegsS m5 A cs -> ac_sp F - 336 <= A ->
                     (A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 64 \/
                      (ac_sp F - 336 + 68 <= A /\ A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 228) \/ ac_sp F - 336 + 232 <= A) ->
                     rw_cells psegsS m6 A cs).
      { intros A cs H HA HD. eapply rw_cells_transport; [exact H| exact MU6| exact WM6| cbn; split; [lia| split; [lia| split; [lia| exact I]]]]. }
      pose proof (T6 _ _ LC05 ltac:(lia) ltac:(cbn; lia)) as LC06. pose proof (T6 _ _ LC15 ltac:(lia) ltac:(cbn; lia)) as LC16.
      pose proof (T6 _ _ N5 ltac:(lia) ltac:(cbn; lia)) as N6. pose proof (T6 _ _ LC25 ltac:(lia) ltac:(cbn; lia)) as LC26.
      pose proof (T6 _ _ SV5 ltac:(unfold S_DS_SAVES_OFF; lia) ltac:(unfold S_DS_SAVES_OFF; lia)) as SV6.
      clear T6.
      assert (PR06 : presS F (winArmS F) m m6).
      { eapply PA_fr_lib.presS_trans; [exact PR05|]. eapply P_fr_lib.presS_mono; [| exact PR56].
        intros a Ha. right. unfold winDS, S_DS_FRAME, S_DS_SAVES_OFF in *. lia. }
       
      eapply (sp9_b0 _ (ac_sp F - 336) hnv pend0 m6); [lia| lia| exact HNR| exact PDR0| apply c8_cb8S9; exact N6| exact PC6'| |].
      +  
        intros NT y10r. cbv zeta in NT. change 256 with DEF_USED in NT.
        apply evt_done. rewrite NT. cbv beta iota zeta.
        apply PA_fr_lib.implM_prefix'. eapply sp9_r0. eapply evt_cut.
        { eapply (deflateReset_siteOS F (ac_sp F - 336) [] d4 st2 m6 c4 slot z ds hnv).
          - exact AOK.
          - exact MC6.
          - apply rw_cells_nil9S; lia.
          - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
          - exact SPD16.
          - unfold S_DS_FRAME; lia.
          - lia.
          - exact DI4.
          - exact KD4.
          - exact SLT.
          - exact NTH4.
          - unfold S9_RET_RESET. vm_compute. reflexivity.
          - exact FRM6. }
        intros ms7 PO7. unfold deflateReset_siteOS.dreset_postOS in PO7. rewrite ER in PO7.
        destruct PO7 as (r0 & r1' & r2' & p1 & p2 & p3 & p4 & p5 & p6 & p7 & r3' & r4' & r5' & r6' & fc7 & m7 & -> & FRM7 & RCR & MC7 & DI7
                         & FC7 & PR67).
        rewrite (ret_pc_even S9_RET_RESET) by (unfold S9_RET_RESET; cbn; lia).
        set (d7 := LibRepDef_r2.def_slot_set d4 slot (zr_strm zr) dsr hnv) in *.
        assert (KEEP7 : forall A cs, rw_cells psegsS m6 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                          rw_cells psegsS m7 A cs).
        { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR67| unfold S_DS_FRAME; lia| lia|].
          intros a Ha X. unfold winVS in X. lia. }
        pose proof (KEEP7 _ _ LC06 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as LC07.
        pose proof (KEEP7 _ _ PC6' ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as PC7.
        pose proof (KEEP7 _ _ LC16 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as LC17.
        pose proof (KEEP7 _ _ N6 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as N7.
        pose proof (KEEP7 _ _ LC26 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as LC27.
        pose proof (KEEP7 _ _ BC6 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as BC7.
        pose proof (KEEP7 _ _ SV6 ltac:(unfold S_DS_SAVES_OFF; lia) ltac:(rewrite cells_size_map_C8_9S, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia)) as SV7.
        clear KEEP7.
        assert (PR07 : presS F (winArmS F) m m7).
        { eapply PA_fr_lib.presS_trans; [exact PR06|]. eapply P_fr_lib.presS_mono; [| exact PR67]. intros a X. left. exact X. }
        pose proof (mf_trans _ _ _ _ _ MF04 (S_A15_lib.hstore_mf0S _ _ _
                      (set_nthN slot (d_h d4) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hnv |}) MF04)
                      ltac:(gzt; lia) ltac:(lia)) as MF07.
         
        pose proof MC7 as (LA7q & LBL7q & V7q & REL7q & WF7q & CH7q & SCR7q & HP7q & CBK7q & LR7q & AEF7q & SO7q & PAY7q & CFG7q & IB17q & IB27q & IB37q & ERR7q & UP7q & UR7q & SYS7q & SB7q & MEMI7q & MC7rest).
        eapply (sp9_r1 _ (ac_sp F - 336) (ac_sp F + S_V_OFF) (zr_rc zr) hnv m7);
          [lia| lia| unfold S_V_OFF; lia| unfold S_V_OFF; lia| exact RCR| exact HNR| exact MEMI7q| exact N7| |].
        *  
          intros RNZ. apply evt_done.
          destruct (Z.eqb_spec (zr_rc zr) Z_OK) as [E|_]; [exfalso; unfold Z_OK in E; rewrite E in RNZ; cbn in RNZ; lia|].
          cbn [negb]. cbv beta iota.
          unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbn beta.
          change (sd_h d4 (set_nthN slot (d_h d4) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hnv |})) with d7.
          apply implMD_ret. apply evt_done.
          destruct (locals_close9S m7 (ac_sp F - 336) l0 _ l1 _ l2 _ LC07 PC7 LC17 N7 LC27 BC7) as (loc7 & LOC7).
          unfold arm_postS.
          do 31 eexists. split; [reflexivity|].
          split; [exact FRM7|]. split; [unfold DSL_SKIP; lia|]. split; [exists c4; exact MC7|].
          split; [exact SV7|]. split; [exact LOC7|]. split; [exact PR07|].
          eapply mf_arm_frame; [exact MF07| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
        *  
          intros RC0.
          assert (RCZ : zr_rc zr = 0) by (clear - RC0 RCR; Z.div_mod_to_equations; lia).
          apply evt_done. rewrite RCZ. change (0 =? Z_OK) with true. cbn [negb]. cbv beta iota zeta.
          set (n4 := Z.land hnv (Z.lnot DEF_USED)) in *.
          set (e4 := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := n4 |}).
          assert (N4R : 0 <= n4 < 2^64).
          { unfold n4. change (Z.lnot DEF_USED) with (-257).
            assert (E : Z.land hnv (-257) = Z.land hnv (-257) mod 2^64).
            { rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc, (Z.land_comm (-257) (Z.ones 64)), Z.land_assoc.
              rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity. }
            rewrite E. apply Z.mod_pos_bound. lia. }
          pose proof MC7 as (LA7 & LBL7 & V7 & REL7 & WF7 & CH7 & SCR7 & HP7 & CBK7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37
                             & ERR7 & UP7 & UR7 & SYS7 & SB7 & MEMI7 & ST7 & AUX7 & GZB7).
           
          lazymatch type of GZB7 with | _ /\ _ => destruct GZB7 as [GZB7 AST7] | _ => idtac end.
          pose proof (S_A15_lib.u8_pre_ofS hp F d7 st2 m7 c4 LA7 LBL7 AOK V7 REL7 WF7 CH7 HP7 IB17 IB27 IB37) as (WFC7 & _ & _ & _).
          assert (HL4 : length (d_h d4) = 16%nat) by exact (vw_h_len _ (di_wf _ DI4)).
          assert (NTH7 : nthN slot (d_h d7) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hnv |}).
          { unfold d7, LibRepDef_r2.def_slot_set. rewrite d_h_sd_hS9. apply nthN_set_nthN_sameS9. rewrite HL4. lia. }
          assert (PVP4 : 0 < nthN slot (pws c4) 0 < 2^64) by exact PVP.
          assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d7) h_empty) = h_kind e4 -> nthN j (pws c4) 0 <> nthN slot (pws c4) 0).
          { intros j Hj Kj.
            assert (INj : In (nthN j (d_h d7) h_empty) (d_h d7)).
            { rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF7). lia. }
            pose proof (proj1 (LR_KINDS m7 d7 (pws c4) LA7 LBL7 LR7) _ INj) as ((KDj & _) & _).
            destruct (KDj Kj) as (zj & dsj & Ej).
            eapply (LR_WORDS_APART m7 d7 (pws c4) LA7 LBL7 j slot LR7).
            

            all: lazymatch goal with
                 | |- h_p _ <> None => first [rewrite Ej; discriminate | rewrite NTH7; discriminate]
                 | |- ~ ((exists _, _) /\ (exists _, _)) =>
                     intros (_ & (fd & Efd)); rewrite NTH7 in Efd; first [discriminate Efd | congruence]
                 | |- (_ < 16)%N => first [exact SLT | lia]
                 | |- _ => lia
                 end. }
          

          destruct (H_hsetS.hsetS_rel hp (ac_pay F) (ac_cfg F) d7 c4 slot e4 (nthN slot (pws c4) 0) n4 REL7 WF7 WFC7 SLT eq_refl
                      ltac:(rewrite NTH7; reflexivity) FIRST eq_refl ltac:(apply LR_HP_SOME; lia) ltac:(lia) N4R
                      ltac:(unfold e4; cbn; unfold K_DEF; lia)) as (EHS & RELH & WFCH & PWSH0).
          change (h_kind e4) with 3 in EHS, RELH, WFCH, PWSH0.
          set (cH := H_hsetS.hset_cS c4 slot 3 (nthN slot (pws c4) 0) n4) in *.
          assert (PWSH : pws cH = pws c4) by exact PWSH0. clear PWSH0.
          destruct (proj1 (VAT_hsplit psegsS m7 (ac_sp F + S_V_OFF) c4 (wf_h_len c4 WFC7)) V7) as (VLO & VHh & VHI).
          change (Z.land hnv (-257)) with n4.
          replace (ac_sp F + S_V_OFF + 208) with (ac_sp F + S_V_OFF + 208 + 24 * Z.of_nat 0) by lia.
          change (Z_to_bv 64 16) with (Z_to_bv 64 (16 - Z.of_nat 0)).
          apply PA_fr_lib.implM_prefix'.
          eapply (sp9_hset_loop 16 0 _ (ac_sp F + S_V_OFF) c4 (nthN slot (pws c4) 0) n4 m7);
            [reflexivity| lia| exact WFC7| reflexivity| exact VLO| exact VHh| exact VHI| exact MEMI7| lia| exact N4R| lia| unfold VSIZE; lia|].
          intros y10h y12h y14h mH MUH WMH MEMIH VH.
          rewrite EHS in VH.
          assert (EDH : sd_h d7 (set_nthN slot (d_h d7) e4) = sd_h d4 (set_nthN slot (d_h d4) e4)).
          { unfold d7, LibRepDef_r2.def_slot_set. rewrite sd_h_twiceS9, d_h_sd_hS9, set_nthN_twiceS9. reflexivity. }
          rewrite EDH in RELH.
          set (dH := sd_h d4 (set_nthN slot (d_h d4) e4)) in *.
          assert (STS : ds_status dsr = INIT_STATE \/ ds_status dsr = GZIP_STATE).
          { pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as RS. rewrite ER in RS. cbn in RS. apply RS. unfold Z_OK. lia. }
          assert (LRH : librep m7 dH (pws cH) LA7 LBL7).
          { rewrite PWSH. rewrite <- EDH.
            exact (LR_DEF_HN_CLEAR m7 d7 (pws c4) LA7 LBL7 slot (zr_strm zr) dsr hnv LR7 SLT NTH7 HNR STS). }
          assert (DIH : dinv dH) by (unfold dH, e4; apply S_A15_lib.hstore_dinvS; [exact DI4| reflexivity| unfold K_DEF; lia| exact N4R]).
          assert (STH : stk psegsS mH (ac_lo F) (ac_sp F))
            by (eapply stk_transport_disjoint; [exact ST7| exact MUH| exact WMH| cbn; split; [unfold S_V_OFF; lia| exact I]]).
          assert (GZBH : forall i g, (i < 16)%N -> h_p (nthN i (d_h dH) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps dH) g).
          { unfold dH. rewrite d_h_sd_hS9. intros i g Hi Hg.
            change (d_steps (sd_h d4 (set_nthN slot (d_h d4) e4))) with (d_steps d7).
            eapply (S_A15_lib.gz_bound_refileS d4 slot _ e4 (d_steps d7) GzBoundS.gz_runU);
              [rewrite HL4; lia| unfold e4; cbn; intros g' X; discriminate X| | exact Hi| exact Hg].
            intros i' g' Hi' Hg'. apply (GZB7 i' g' Hi'). unfold d7, LibRepDef_r2.def_slot_set. rewrite d_h_sd_hS9. exact Hg'. }
          assert (MCH : MemInvSc librep hp F dH st2 mH cH).
          { eapply (minvc_reframe_hS LR_FRAME LR_VM F d7 dH st2 m7 mH [(ac_sp F + S_V_OFF + 192, ac_sp F + S_V_OFF + 576)] c4 cH LA7 LBL7);
              try first [exact V7| exact REL7| exact WF7| exact CH7| exact SCR7| exact HP7| exact CBK7| exact LRH| exact AEF7| exact SO7
                        | exact PAY7| exact CFG7| exact IB17| exact IB27| exact IB37| exact ERR7| exact UP7| exact UR7| exact SYS7| exact SB7
                        | exact AUX7| exact GZBH| exact AOK| exact MUH| exact WMH| exact MEMIH| exact STH| exact VH| exact RELH
                        | exact (di_wf _ DIH)| reflexivity].
            all: lazymatch goal with | |- (forall _ _, _) /\ _ => exact (conj GZBH AST7) | |- _ => idtac end.
            all: try (repeat constructor; cbn; unfold S_V_OFF; lia). }
          assert (PR7H : presS F (winVS F) m7 mH).
          { eapply (PA_hnO.presS_storeO F st2 (LA7 ++ LBL7) m7 mH (winVS F) (ac_sp F + S_V_OFF + 192) (ac_sp F + S_V_OFF + 576));
              [exact HP7| exact AOK| unfold S_DS_FRAME, S_V_OFF; lia| exact MUH| exact WMH| intros a Ha; unfold winVS; lia]. }
          assert (KEEPH : forall A cs, rw_cells psegsS m7 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                            rw_cells psegsS mH A cs).
          { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR7H| unfold S_DS_FRAME; lia| lia|].
            intros a Ha X. unfold winVS in X. lia. }
          pose proof (KEEPH _ _ LC07 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as LC0H.
          pose proof (KEEPH _ _ PC7 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as PCH.
          pose proof (KEEPH _ _ LC17 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as LC1H.
          pose proof (KEEPH _ _ N7 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as NH.
          pose proof (KEEPH _ _ LC27 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as LC2H.
          pose proof (KEEPH _ _ BC7 ltac:(clear - F; lia) ltac:(cbn; unfold S_V_OFF; clear - F; lia)) as BCH.
          pose proof (KEEPH _ _ SV7 ltac:(unfold S_DS_SAVES_OFF; lia) ltac:(rewrite cells_size_map_C8_9S, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia)) as SVH.
          clear KEEPH.
          assert (PR0H : presS F (winArmS F) m mH).
          { eapply PA_fr_lib.presS_trans; [exact PR07|]. eapply P_fr_lib.presS_mono; [| exact PR7H]. intros a X. left. exact X. }
          assert (NTHH : nthN slot (d_h dH) h_empty = e4).
          { unfold dH. rewrite d_h_sd_hS9. apply nthN_set_nthN_sameS9. rewrite HL4. lia. }
          assert (PWSH' : nthN slot (pws cH) 0 = nthN slot (pws c2) 0) by (rewrite PWSH; reflexivity).
           
          assert (PEND1 : Deflate.deflateStateCheck dsr = false -> ds_pending dsr = 0)
            by (intros _; exact (reset14_pending0S9 ds (mkZCall [] 0 z) dsr zr ER RCZ)).
          assert (STAT1 : Deflate.deflateStateCheck dsr = false -> ds_status dsr = INIT_STATE \/ ds_status dsr = GZIP_STATE)
            by (intros _; exact STS).
          pose proof (P_aflag.u8_val_range c2 P) as B0R.
          pose proof PRE3 as (_ & _ & _ & _ & _ & PCFE3 & _).
          pose proof (P_u16_u64.u16_bounds (mv_frame_end c3) P (mv_pc c3) PCFE3) as [VB _].
          apply evt_done. rewrite UB3, UV4.
           
          assert (KDH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk dH).
          { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk_slot d4 slot z ds KD4 ltac:(rewrite NTH4; reflexivity)) as BLK4.
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiSymLoU.blk_reset14 ds (mkZCall [] 0 z) BLK4) as BLKR. rewrite ER in BLKR. cbn [fst] in BLKR.
            exact (dblk_refileS9 d4 slot e4 (zr_strm zr) dsr ltac:(rewrite HL4; lia) KD4 eq_refl BLKR). }
          eapply (prime_tail9S F d m sv st2 _ d4 dH mH cH slot (zr_strm zr) dsr n4 (P_aflag.u8_val c2 P) (fst (P_u16_u64.u16_fun (mv_frame_end c3) P (mv_pc c3)))
                    (nthN slot (pws c2) 0));
            [exact AOK| exact ROOM| exact MF04| gzt; lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia| exact LSV| reflexivity| exact HL4
            | exact MCH| exact DIH| exact KDH| exact SLT| exact NTHH| exact N4R| exact PWSH'| exact PVP| exact PEND1| exact STAT1| exact B0R| exact VB
            | exact LC0H| exact PCH| exact LC1H| exact NH| exact LC2H| exact BCH| exact SVH| exact PR0H| exact FRM7].
      +  
        intros NF y10. cbv zeta in NF. change 256 with DEF_USED in NF.
        apply evt_done. rewrite NF. cbv beta iota zeta. rewrite Z.eqb_refl. cbn [negb]. cbv beta iota zeta.
        change DEF_USED with 256 in NF.
        apply orb_false_iff in NF as [UZ PZ0]. apply negb_false_iff in UZ. apply negb_false_iff in PZ0.
        apply Z.eqb_eq in UZ. apply Z.eqb_eq in PZ0.
        pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & CB6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36
                           & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & GZB6).
        assert (PEND0 : Deflate.deflateStateCheck ds = false -> ds_pending ds = 0)
          by (intros CHK; exact (pend_check14S9 ds prc0 pend0 pb0 EPD0 CHK PZ0)).
        assert (STAT0 : Deflate.deflateStateCheck ds = false -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE)
          by (intros _; exact (LR_DEF_UNUSED m6 d4 (pws c4) LA6 LBL6 slot z ds hnv LR6 SLT NTH4 UZ)).
        pose proof (P_aflag.u8_val_range c2 P) as B0R.
        pose proof PRE3 as (_ & _ & _ & _ & _ & PCFE3 & _).
        pose proof (P_u16_u64.u16_bounds (mv_frame_end c3) P (mv_pc c3) PCFE3) as [VB _].
        assert (HL4 : length (d_h d4) = 16%nat) by exact (vw_h_len _ (di_wf _ DI4)).
        rewrite UB3, UV4.
        eapply (prime_tail9S F d m sv st2 _ d4 d4 m6 c4 slot z ds hnv (P_aflag.u8_val c2 P) (fst (P_u16_u64.u16_fun (mv_frame_end c3) P (mv_pc c3)))
                  (nthN slot (pws c2) 0));
          [exact AOK| exact ROOM| exact MF04| gzt; lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia| exact LSV
          | symmetry; apply def_slot_set_sameS9; [rewrite HL4; lia| exact NTH4]| exact HL4
          | exact MC6| exact DI4| exact KD4| exact SLT| exact NTH4| exact HNR| reflexivity| exact PVP| exact PEND0| exact STAT0| exact B0R| exact VB
          | exact LC06| exact PC6'| exact LC16| exact N6| exact LC26| exact BC6| exact SV6| exact PR06| exact FRM6].
  Qed.

   
  Theorem S_A09_proof : S_A09.S_A09_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A09.S_A09_stmt.
    exact (ArmBudKS.arm_stmtSxB_ofK0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 9%N
             s9_core BK9S BKK9S).
  Qed.
End Arm9P.
