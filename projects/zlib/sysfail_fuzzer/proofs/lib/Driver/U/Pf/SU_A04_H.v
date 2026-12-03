(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Deflate GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model U_u8 U_u32 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_msg_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma rw_cells_nil4U : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

Lemma cells_size_map_C8_4U : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.

 
Lemma junk4_C4U4 : forall bs : list byte, length bs = 4%nat -> cells_bytes [C4 (Z_to_bv 64 (bytes_le_to_Z bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. rewrite app_nil_r. unfold le4.
  assert (R : 0 <= bytes_le_to_Z bs < 2^64).
  { pose proof (bytes_le_to_Z_nonneg bs) as N. rewrite bytes_le_to_Z_le_val in *.
    pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R. rewrite length_map, L in R. cbn in R. lia. }
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.
Lemma cb4_c4U4 : forall m A (bs : list byte), rw_cells psegsUS m A [CB 4 bs] -> rw_cells psegsUS m A [C4 (Z_to_bv 64 (bytes_le_to_Z bs))].
Proof.
  intros m A bs H.
  assert (L : length bs = 4%nat) by (destruct H as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
  eapply rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  rewrite (junk4_C4U4 bs L). cbn [cells_bytes cbytes app]. rewrite app_nil_r. reflexivity.
Qed.

 
Lemma locals_close4U : forall m A l0 w1 l1 w l2 w2,
  rw_cells psegsUS m A [CB 80 l0] -> rw_cells psegsUS m (A + 80) [C4 w1] -> rw_cells psegsUS m (A + 84) [CB 44 l1] ->
  rw_cells psegsUS m (A + 128) [C8 w] -> rw_cells psegsUS m (A + 136) [CB 108 l2] -> rw_cells psegsUS m (A + 244) [C4 w2] ->
  exists loc', rw_cells psegsUS m A [CB 248 loc'].
Proof.
  intros m A l0 w1 l1 w l2 w2 H0 H1 H2 H3 H4 H5.
  assert (H45 : rw_cells psegsUS m (A + 136) ([CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsUS m (A + 136) [CB 108 l2] [C4 w2])). split; [exact H4|].
    cbn [cells_size csize]. replace (A + 136 + Z.of_nat 108) with (A + 244) by lia. exact H5. }
  assert (H345 : rw_cells psegsUS m (A + 128) ([C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsUS m (A + 128) [C8 w] _)). split; [exact H3|].
    cbn [cells_size csize]. replace (A + 128 + Z.of_nat 8) with (A + 136) by lia. exact H45. }
  assert (H2345 : rw_cells psegsUS m (A + 84) ([CB 44 l1] ++ [C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsUS m (A + 84) [CB 44 l1] _)). split; [exact H2|].
    cbn [cells_size csize]. replace (A + 84 + Z.of_nat 44) with (A + 128) by lia. exact H345. }
  assert (H12345 : rw_cells psegsUS m (A + 80) ([C4 w1] ++ [CB 44 l1] ++ [C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsUS m (A + 80) [C4 w1] _)). split; [exact H1|].
    cbn [cells_size csize]. replace (A + 80 + Z.of_nat 4) with (A + 84) by lia. exact H2345. }
  assert (H012345 : rw_cells psegsUS m A ([CB 80 l0] ++ [C4 w1] ++ [CB 44 l1] ++ [C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsUS m A [CB 80 l0] _)). split; [exact H0|].
    cbn [cells_size csize]. replace (A + Z.of_nat 80) with (A + 80) by lia. exact H12345. }
  destruct (rw_cells_forget psegsUS m A _ H012345) as (junk & J). exists junk. exact J.
Qed.

 
 
 
 
Lemma pend_err14U4 : forall ds rc p b, DeflateApi2.deflatePending14_m ds = (rc, p, b) -> rc = Z_STREAM_ERROR -> p = 0 /\ b = 0.
Proof.
  intros ds rc p b E R. unfold DeflateApi2.deflatePending14_m in E.
  destruct (Deflate.deflateStateCheck ds); [injection E as _ <- <-; split; reflexivity|].
  lazymatch type of E with (if ?cnd then _ else _) = _ => destruct cnd end; injection E as E1 _ _; subst rc;
    unfold Z_BUF_ERROR, Z_STREAM_ERROR, Z_OK in *; discriminate.
Qed.

 
Definition dparams_line4U (lvl st rcz pend bits : Z) : list Z :=
  s"def_params lvl=" ++ sdecZ lvl ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ rcz ++ s" pend=" ++ udecZ pend
  ++ s" bits=" ++ sdecZ bits ++ nl.
Lemma zline_dparams4U : forall lvl st rcz pend bits,
  -2^31 <= lvl < 2^31 -> -2^31 <= st < 2^31 -> -2^31 <= rcz < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
  renders ZF_def_params_lvl [PA_i lvl; PA_i st; PA_i rcz; PA_u pend; PA_i bits]
    (s"def_params lvl=" ++ sdecZ lvl ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ rcz ++ s" pend=" ++ udecZ pend
     ++ s" bits=" ++ sdecZ bits ++ [10]).
Proof. intros. pp_zline. Qed.
Lemma dparams_line4U_len : forall lvl st rcz pend bits, 1 <= zlength (dparams_line4U lvl st rcz pend bits) <= 239.
Proof.
  intros lvl st rcz pend bits. unfold dparams_line4U, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length lvl) as L1. pose proof (PA_model.sdecZ_length st) as L2. pose proof (PA_model.sdecZ_length rcz) as L3.
  pose proof (PA_model.udecZ_length pend) as L4. pose proof (PA_model.sdecZ_length bits) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ lvl). generalize dependent (sdecZ st). generalize dependent (sdecZ rcz). generalize dependent (udecZ pend).
  generalize dependent (sdecZ bits). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma dparams_line4U_bytes : forall lvl st rcz pend bits, Forall (fun ch => 0 <= ch < 256) (dparams_line4U lvl st rcz pend bits).
Proof.
  intros lvl st rcz pend bits. unfold dparams_line4U, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Lemma nm_line4U_len : forall z, zlength (note_msg_siteOSU.nm_linePSU z) <= 239.
Proof.
  intros z. unfold note_msg_siteOSU.nm_linePSU. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - unfold zlength. rewrite length_firstn. lia.
Qed.

 
Lemma mod64_32U4 : forall i, (i mod 18446744073709551616) mod 4294967296 = i mod 4294967296.
Proof. intros i. Z.div_mod_to_equations. lia. Qed.
Lemma lit_i32U4 : forall i, bv_unsigned (Z_to_bv 64 i) mod 2^32 = i mod 2^32.
Proof. intros i. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616. apply mod64_32U4. Qed.
Lemma sx32_lit32U4 : forall p, bv_unsigned (sx32 (Z_to_bv 64 p)) mod 2^32 = p mod 2^32.
Proof.
  intros p. unfold sx32. rewrite lit_i32U4. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^32) with 4294967296. Z.div_mod_to_equations. lia.
Qed.

Lemma rc_okZ_eq4U : forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ r = (if r =? 0 then 0 else 1).
Proof. intros r. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.

 
Lemma lor_u64U4 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> 0 <= Z.lor a b < 2^64.
Proof.
  intros a b Ha Hb.
  assert (NN : 0 <= Z.lor a b) by (apply (proj2 (Z.lor_nonneg a b)); lia).
  split; [exact NN|].
  destruct (Z.eq_dec (Z.lor a b) 0) as [E|NE]; [rewrite E; lia|].
  assert (P : 0 < Z.lor a b) by lia.
  apply (proj2 (Z.log2_lt_pow2 _ _ P)). rewrite Z.log2_lor by lia. apply Z.max_lub_lt.
  - destruct (Z.eq_dec a 0) as [->|NA]; [cbn; lia| apply (proj1 (Z.log2_lt_pow2 a 64 ltac:(lia))); lia].
  - destruct (Z.eq_dec b 0) as [->|NB]; [cbn; lia| apply (proj1 (Z.log2_lt_pow2 b 64 ltac:(lia))); lia].
Qed.
Lemma land_lor_selfU4 : forall a b, Z.land (Z.lor a b) b = b.
Proof. intros a b. apply Z.bits_inj. intros i. rewrite Z.land_spec, Z.lor_spec. destruct (Z.testbit a i), (Z.testbit b i); reflexivity. Qed.

 
 
 
 
Lemma lvl11U4 : forall b, 0 <= b < 256 -> -1 + Z.of_N (Z.to_N b mod 11) = b mod 11 - 1.
Proof. intros b Hb. rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 11) with 11. lia. Qed.
Lemma strat5U4 : forall b, 0 <= b < 256 -> Z.of_N (Z.to_N b mod 5) = b mod 5.
Proof. intros b Hb. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.
Lemma choice_eqU4 : forall n (d : DS), (n <> 0)%N -> A26D.choiceD n d = ((Z.to_N (fst (A26D.u8D d)) mod n)%N, snd (A26D.u8D d)).
Proof.
  intros n d Hn. unfold A26D.choiceD. destruct (A26D.u8D d) as [b dd]. cbn [fst snd].
  destruct (N.eqb_spec n 0) as [E|_]; [contradiction| reflexivity].
Qed.

Lemma bounded_val4U : forall cap (d : DS), (cap <= 65536)%N ->
  A26D.boundedD cap d = ((Z.to_N (fst (A26D.u16D d)) mod (cap + 1))%N, snd (A26D.u16D d)).
Proof.
  intros cap d H. unfold A26D.boundedD. destruct (A26D.u16D d) as [x d1]. cbn [fst snd].
  assert (E : (DSL_BUF_MAX DslZlib.Lz <? cap)%N = false) by (apply N.ltb_ge; change (DSL_BUF_MAX DslZlib.Lz) with 65536%N; exact H).
  rewrite E. reflexivity.
Qed.

Lemma cap_clamp4U : forall cap, 0 <= cap <= 65536 -> H_bounded.cap_clamp cap = cap.
Proof.
  intros cap H. unfold H_bounded.cap_clamp.
  destruct (Z.ltb_spec H_bounded.DSL_BUF_MAX cap) as [X|X]; [| reflexivity].
  exfalso. unfold H_bounded.DSL_BUF_MAX in X. lia.
Qed.

Lemma N_mod_toU4 : forall u (k : N), 0 <= u -> (0 < k)%N -> (Z.to_N u mod k)%N = Z.to_N (u mod Z.of_N k).
Proof. intros u k Hu Hk. rewrite Z2N.inj_mod by lia. rewrite N2Z.id. reflexivity. Qed.

 
Lemma upd_pr_updU4 : forall (d : DS) p1 r1 p2 r2, PA_model.upd_pr (PA_model.upd_pr d p1 r1) p2 r2 = PA_model.upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_pcU4 : forall (d : DS) p r, d_pc (PA_model.upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rngU4 : forall (d : DS) p r, d_rng (PA_model.upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_feU4 : forall (d : DS) p r, d_fe (PA_model.upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_transU4 : forall d1 d2 d3, PA_model.prstep d1 d2 -> PA_model.prstep d2 d3 -> PA_model.prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_updU4.
  rewrite upd_pr_pcU4, upd_pr_feU4 in B2. rewrite upd_pr_rngU4 in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.
Lemma set_pc2U4 : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros v a b. destruct v; reflexivity. Qed.

 
Lemma u16_simU4 : forall (hp : option DslZlibS.zobj -> Z -> Prop) PAY CFG (d : DS) c,
  vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (A26D.u16D d) = H_u16.u16_val c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (A26D.u16D d)) (set_pc c (H_u16.u16_pc c (to_bytes (d_prog d))))
  /\ vm_wf (snd (A26D.u16D d)) /\ PA_model.dkeep d (snd (A26D.u16D d)) /\ PA_model.prstep d (snd (A26D.u16D d)).
Proof.
  intros hp PAY CFG d c R WF.
  pose proof (PA_model.u8_sim hp PAY CFG d c R WF) as (U1 & R1 & W1 & K1).
  pose proof (PA_model.u8D_prstep d) as S1.
  unfold A26D.u16D. destruct (A26D.u8D d) as [a d1] eqn:E1. cbn [fst snd] in U1, R1, W1, K1, S1.
  pose proof (PA_model.u8_sim hp PAY CFG d1 _ R1 W1) as (U2 & R2 & W2 & K2).
  pose proof (PA_model.u8D_prstep d1) as S2.
  destruct (A26D.u8D d1) as [b d2] eqn:E2. cbn [fst snd] in U2, R2, W2, K2, S2 |- *.
  pose proof K1 as (P1 & _). rewrite P1 in U2.
  set (P := to_bytes (d_prog d)) in *.
  assert (OB : forall (c0 : vmc), U_u32.obyte (mv_frame_end c0) P (mv_pc c0) = (U_u8.u8_val c0 P, U_u8.u8_pc c0)).
  { intros c0. rewrite (U_u32.u8_val_obyte c0 P), (U_u32.u8_pc_obyte c0 P). destruct (U_u32.obyte _ _ _); reflexivity. }
  assert (FE : forall (c0 : vmc) p, mv_frame_end (set_pc c0 p) = mv_frame_end c0) by (intros [] p; reflexivity).
  assert (PC : forall (c0 : vmc) p, mv_pc (set_pc c0 p) = p) by (intros [] p; reflexivity).
  pose proof (OB c) as O1. rewrite <- U1 in O1.
  pose proof (OB (set_pc c (U_u8.u8_pc c))) as O2. rewrite <- U2, FE, PC in O2.
  rewrite set_pc2U4 in R2.
  unfold H_u16.u16_val, H_u16.u16_pc, H_u16.u16_fun.
  rewrite O1. cbn beta iota. rewrite O2. cbn [fst snd].
  split; [reflexivity|]. split; [exact R2|]. split; [exact W2|]. split.
  - eapply PA_model.dkeep_trans; [exact K1| exact K2].
  - eapply prstep_transU4; [exact S1| exact S2].
Qed.

 
 
 
Lemma set_nth_twiceU4 : forall {A} (l : list A) i a b, set_nth i (set_nth i l a) b = set_nth i l b.
Proof. intros A l. induction l as [|x l IH]; intros i a b; [destruct i; reflexivity|]. destruct i; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma set_nthN_twiceU4 : forall {A} n (l : list A) a b, set_nthN n (set_nthN n l a) b = set_nthN n l b.
Proof. intros. rewrite !set_nthN_set_nth. apply set_nth_twiceU4. Qed.
Lemma sd_h_twiceU4 : forall (d : DS) x y, sd_h (sd_h d x) y = sd_h d y.
Proof. intros [] x y. reflexivity. Qed.
Lemma d_h_sd_hU4 : forall (d : DS) h, d_h (sd_h d h) = h.
Proof. intros [] h. reflexivity. Qed.
Lemma def_slot_set_twiceU4 : forall (d : DS) slot z ds n z' ds' n',
  LibRepDef_r2.def_slot_set (LibRepDef_r2.def_slot_set d slot z ds n) slot z' ds' n' = LibRepDef_r2.def_slot_set d slot z' ds' n'.
Proof. intros. unfold LibRepDef_r2.def_slot_set. rewrite sd_h_twiceU4, d_h_sd_hU4, set_nthN_twiceU4. reflexivity. Qed.
Lemma nthN_set_nthN_sameU4 : forall {A} i (l : list A) v dflt, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) dflt = v.
Proof. intros A i l v dflt H. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact H. Qed.
Lemma def_slot_set_nthU4 : forall (d : DS) slot z ds n, (N.to_nat slot < length (d_h d))%nat ->
  nthN slot (d_h (LibRepDef_r2.def_slot_set d slot z ds n)) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |}.
Proof. intros d slot z ds n L. unfold LibRepDef_r2.def_slot_set. rewrite d_h_sd_hU4. apply nthN_set_nthN_sameU4. exact L. Qed.

 
Lemma hstore_mf0U4 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
 
 
 
Definition al16U4 (x : Z) : Prop := x mod 16 = 0.
Definition al8U4 (x : Z) : Prop := x mod 8 = 0.

Section Pres4.
  Context {rc : runConstT}.
   
  Lemma presSU_store2U4 : forall F st (L : list block) m m' (W : Z -> Prop) l h l2 h2,
    RHEAP st (ac_lb F ++ L) m -> suactx_ok F -> ac_sp F - SU_DS_FRAME <= l -> ATOP <= l2 -> h2 <= ac_sp F - SU_DS_FRAME ->
    munch [(l, h); (l2, h2)] m m' -> wmono psegsUS m m' -> (forall a, l <= a < h -> W a) ->
    presSU F W m m'.
  Proof.
    intros F st L m m' W l h l2 h2 HP AOK SPL L2 H2B MU WM HW a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_SU in ALO.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn.
    unfold pclientSU, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - split; [intros Hin; exact (H2 (HW a Hin))| split; [lia| exact I]].
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      split; [lia| split; [lia| exact I]].
    - split; [lia| split; [lia| exact I]].
  Qed.
  Lemma presSU_store2bU4 : forall F st (L : list block) m m' (W : Z -> Prop) l h l2 h2,
    RHEAP st (ac_lb F ++ L) m -> suactx_ok F -> ac_sp F - SU_DS_FRAME <= l -> ac_sp F - SU_DS_FRAME <= l2 ->
    munch [(l, h); (l2, h2)] m m' -> wmono psegsUS m m' -> (forall a, l <= a < h -> W a) -> (forall a, l2 <= a < h2 -> W a) ->
    presSU F W m m'.
  Proof.
    intros F st L m m' W l h l2 h2 HP AOK SPL SPL2 MU WM HW HW2 a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_SU in ALO.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn.
    unfold pclientSU, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - split; [intros Hin; exact (H2 (HW a Hin))| split; [intros Hin; exact (H2 (HW2 a Hin))| exact I]].
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      split; [lia| split; [lia| exact I]].
    - split; [lia| split; [lia| exact I]].
  Qed.
End Pres4.
