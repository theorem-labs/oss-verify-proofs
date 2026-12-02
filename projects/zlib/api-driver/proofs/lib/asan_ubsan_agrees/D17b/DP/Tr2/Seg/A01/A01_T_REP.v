(*                          (helper of          ,                       ;                     ): arm 1's SHARED report tail
   T_REP (         's seam statement A01Seams.T_REP_stmt): the report "  out" (report_siteGP_r2), keep(K_ZBUF, sc_out, dlen')
   (keep_siteO_stmt_r2), the accounting (acct_from_tailK_r2) and the shared tail (tail_generic_r2), from the report's call
   to the arm exit. Proof body = P_A01_core.v's report branch (the lines after "intros R0 DLE. subst rcv."), the 11-15
   P_compressO.v route; the Section header is the core's, verbatim (          calls T_REP_proof with all Section objects).
   Assembled by                  from A01Seams.v and P_A01_core.v (md5s in            ). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateHead Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs Printf_zlines12.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D A12D.   (* before the Sp libraries: PA_model's flagD must win *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.   (*      the one r2 copy *)
(*                   's Tr2 retargets (    paths), same module names as 11-15 *)
(* the modules whose names arm 1 uses (                         over the 11-15 text): P_arm_lib (implMD_bind_cps), PA_fr_lib,
   PA_hnO, PA_lib, PA_minv, PA_minvR, PA_minvRS, PA_model, PA_mut (u16_pre_next), PA_a26 (bounded_sim ...); P_infO_lib's small helpers are local (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag
     PA_fr_lib PA_lib PA_minv PA_model PA_hnO PA_minvR PA_minvRS.   (* P_arm_lib / PA_mut / PA_a26 / P_infO_lib names: local (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.A01 Require Import P_A01_walk.   (* the r2 walk and its verbatim kit (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zc_libDP_r2 compressBound_seg_r2 stage_consts_r2 stage_siteP_stmt_r2 keep_siteO_stmt_r2 acct_tailK_r2 note_siteG_r2 report_siteGP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.A01 Require Import A01Seams.


(** an address the library call may write (zc_libDP_r2's zcX at slc = 0): the destination, the dlen word, the tick counter *)
Ltac zcx_outC := unfold zcX, PAEF_BLOCK; intros aZ HaZ HXZ; destruct HXZ as [HXZ|[HXZ|[[HXZ0 HXZ]|HXZ]]];
  [ | | exfalso; exact (HXZ0 eq_refl) | ].

(** the line band [SPF+280, SPF+520) from the dlen word at its head and the 232 bytes after it (r2 twin of 11-15
    PA_minvRS.hn_band_of_partsU, whose band was the 248-byte hn + S band at SPF+288;              a pure lemma of a few lines,
    proved locally under its own name) *)
Lemma line_band_of_partsA01 : forall (SPF : Z) m (w : word) (h2 : list byte),
  rw_cells psegs m (SPF + 280) [C8 w] -> rw_cells psegs m (SPF + 288) [CB 232 h2] -> exists hl, rw_cells psegs m (SPF + 280) [CB 240 hl].
Proof.
  intros SPF m w h2 W R.
  assert (X : rw_cells psegs m (SPF + 280) ([] ++ [C8 w; CB 232 h2] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact W|]. cbn [cells_size csize Nat.add].
    replace (SPF + 280 + Z.of_nat 8) with (SPF + 288) by lia. exact R. }
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. exact Y.
Qed.

(* ===================================================================== *)
(** ** small pure facts proved locally under their 11-15 names (           )                                               *)
(* ===================================================================== *)
(** 11-15 D17b/DP/Sp/A_stageO.v:60-90 *)
Lemma bytes_le_to_Z_of_le : forall n z, bytes_le_to_Z (Z_to_le_bytes n z) = z mod 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|n IH]; intros z.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH.
    rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
    assert (P : 0 < 2 ^ (8 * Z.of_nat n)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mod_pos_bound z 256 ltac:(lia)) as M1.
    pose proof (Z.mod_pos_bound (z ≫ 8) (2 ^ (8 * Z.of_nat n)) P) as M2.
    rewrite lor_shiftl8_add by lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    rewrite Z.rem_mul_r by lia. reflexivity.
Qed.
Lemma rw_cells_C8_lit_eq : forall m A x y, rw_cells psegs m A [C8 (Z_to_bv 64 x)] -> rw_cells psegs m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y H1 H2 Rx Ry.
  pose proof (rw_cells_bytes_at _ _ _ _ H1) as (_ & _ & B1). pose proof (rw_cells_bytes_at _ _ _ _ H2) as (_ & _ & B2).
  cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
  assert (E : le8 (Z_to_bv 64 x) = le8 (Z_to_bv 64 y)).
  { apply nth_error_ext. intros k. destruct (Nat.lt_ge_cases k 8) as [Hk|Hk].
    - rewrite <- (B1 k ltac:(rewrite length_le8; exact Hk)), <- (B2 k ltac:(rewrite length_le8; exact Hk)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 x)) k)) by (rewrite length_le8; exact Hk).
      rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 y)) k)) by (rewrite length_le8; exact Hk). reflexivity. }
  apply (f_equal bytes_le_to_Z) in E. unfold le8, word_to_le_bytes in E. rewrite !bytes_le_to_Z_of_le in E.
  rewrite !unsigned_lit in E by lia. change (8 * Z.of_nat 8) with 64 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.
(** 11-15 D17b/DP/Sp/P_infO_lib.v:85-99, 102-103, 111-116, 125-139 *)
Lemma rw_cells_C8_eqO : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.
Lemma cs8192O : forall (j : list byte), Z.of_nat (cells_size [CB 8192 j]) = 8192.
Proof. intros j. vm_compute. reflexivity. Qed.
Lemma cs16384O : forall (j : list byte), Z.of_nat (cells_size [CB 16384 j]) = 16384.
Proof. intros j. vm_compute. reflexivity. Qed.
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
(** stated over       's note_siteG_r2.vnote_d_r2 (the 11-15 PA_model.vnote_d body word for word), whose post the arm reads *)
Lemma vnote_d_pcfeO : forall fold l (d : DS), d_pc (vnote_d_r2 fold l d) = d_pc d /\ d_fe (vnote_d_r2 fold l d) = d_fe d /\ d_out_bytes (vnote_d_r2 fold l d) = d_out_bytes d + zlength l.
Proof.
  intros fold l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.
Lemma implMD_ret_bind17 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k a d) st Q ms -> implM psegs (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
Lemma implMD_bind_assoc17 : forall {A B C} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (f : B -> MD PState bptr DslZlib.zt DslZlib.zobj C) (d : DS) st Q ms,
  implM psegs (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegs (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].
(** 11-15 D17b/DP/Sp/P_arm_lib.v:75-77 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
(** 11-15 D17b/DP/Sp/PA_mut.v:217-227, 230-234 (A26_model) and :135-156 (u16_two_u8, u16_sim); 11-15 D17b/DP/Sp/PA_a26.v:40-43,
    66-80, 194-195 (H_bounded / A26_sim): the bounded u16 of the flag-clear branch. Local (   ) until       's Tr2/Sp/PA_mut and
    Tr2/Sp/PA_a26 are built; the same names and texts. *)
Lemma upd_pr_upd : forall (d : DS) p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros d p1 r1 p2 r2. destruct d. reflexivity. Qed.
Lemma upd_pr_pc : forall (d : DS) p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rng : forall (d : DS) p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_fe : forall (d : DS) p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_trans : forall (d1 d2 d3 : DS), prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd.
  rewrite upd_pr_pc, upd_pr_fe in B2. rewrite upd_pr_rng in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.
Lemma u16D_prstep : forall (d : DS), prstep d (snd (u16D d)).
Proof.
  intros d. unfold u16D. pose proof (u8D_prstep d) as A. destruct (u8D d) as [a d1]. cbn [snd] in A.
  pose proof (u8D_prstep d1) as B. destruct (u8D d1) as [b d2]. cbn [snd] in B |- *. eapply prstep_trans; eauto.
Qed.
Definition DSL_BUF_MAX : Z := 65536.
Definition cap_clamp (cap : Z) : Z := if DSL_BUF_MAX <? cap then DSL_BUF_MAX else cap.
Definition bounded_val (v : vmc) (payload : list byte) (cap : Z) : Z := (u16_val v payload) mod (cap_clamp cap + 1).
Lemma boundedD_prstep : forall cap (d : DS), prstep d (snd (boundedD cap d)).
Proof. intros cap d. unfold boundedD. pose proof (u16D_prstep d) as A. destruct (u16D d) as [x d1]. exact A. Qed.
(** 11-15 D17b/DP/Sp/PA_a26.v:476-488 (Ltac line_bytes / line_len), the hex8 alternatives dropped (arm 1's two lines print
    only sdecZ / udecZ numbers) *)
Ltac line_bytes := unfold nl; repeat first [apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil
                                            | apply bytes_ok_app| apply bytes_ok_cons; [Lia.lia|]].
Ltac line_len :=
  unfold zlength, nl; cbv delta [DslBytes.byte];
  repeat match goal with
  | |- context [udecZ ?v] =>
      let X := fresh "L" in pose proof (udecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (udecZ v); intros
  | |- context [sdecZ ?v] =>
      let X := fresh "L" in pose proof (sdecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (sdecZ v); intros
  end;
  repeat rewrite length_app; cbn [DslBytes.s Datatypes.length Nat.add]; Lia.lia.

(** the two note lines of arm 1 (Printf_zlines12.zline_compress / zline_rc_dlen's renders): length and bytes, proved once
    (     line_len over the arm's context took 8 s to 80 s) *)
Lemma zline_compress_len : forall lvl n, 1 <= zlength (s"compress lvl=" ++ sdecZ lvl ++ s" in=" ++ udecZ n ++ [10]) <= 239.
Proof. intros lvl n. line_len. Qed.
Lemma zline_compress_bytes : forall lvl n, Forall (fun ch => 0 <= ch < 256) (s"compress lvl=" ++ sdecZ lvl ++ s" in=" ++ udecZ n ++ [10]).
Proof. intros lvl n. line_bytes. Qed.
Lemma zline_rc_len : forall rc dl, 1 <= zlength (s"  rc=" ++ sdecZ rc ++ s" dlen=" ++ udecZ dl ++ [10]) <= 239.
Proof. intros rc dl. line_len. Qed.
Lemma zline_rc_bytes : forall rc dl, Forall (fun ch => 0 <= ch < 256) (s"  rc=" ++ sdecZ rc ++ s" dlen=" ++ udecZ dl ++ [10]).
Proof. intros rc dl. line_bytes. Qed.

Section SimA01.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).
  Lemma u16_two_u8 : forall c P,
    u16_val c P = u8_val c P + 256 * u8_val (set_pc c (u8_pc c)) P /\ u16_pc c P = u8_pc (set_pc c (u8_pc c)).
  Proof.
    intros c P. unfold u16_val, u16_pc, u16_fun. rewrite !(u8_val_obyte _ P), !(u8_pc_obyte _ P). vmcbn.
    destruct (obyte (mv_frame_end c) P (mv_pc c)) as [a pc1]. cbn [fst snd].
    destruct (obyte (mv_frame_end c) P pc1) as [b pc2]. cbn [fst snd]. split; reflexivity.
  Qed.
  Lemma u16_sim : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (u16D d) = u16_val c (to_bytes (d_prog d)) /\ REL (snd (u16D d)) (set_pc c (u16_pc c (to_bytes (d_prog d))))
    /\ vm_wf (snd (u16D d)) /\ dkeep d (snd (u16D d)).
  Proof.
    intros d c R WF. unfold u16D.
    pose proof (u8_sim hp PAY CFG d c R WF) as (A1 & R1 & W1 & K1). destruct (u8D d) as [a d1]. cbn [fst snd] in *.
    pose proof (u8_sim hp PAY CFG d1 _ R1 W1) as (A2 & R2 & W2 & K2). destruct (u8D d1) as [b d2]. cbn [fst snd] in *.
    pose proof (u16_two_u8 c (to_bytes (d_prog d))) as [EV EP].
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    rewrite EPG in A2. subst a b.
    split; [rewrite EV; reflexivity|]. split; [| split; [exact W2| eapply dkeep_trans; [exact K1| exact K2]]].
    rewrite EP. replace (set_pc c (u8_pc (set_pc c (u8_pc c)))) with (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) by reflexivity.
    exact R2.
  Qed.
  Lemma bounded_sim : forall (cap : N) (d : DS) c, REL d c -> vm_wf d ->
    Z.of_N (fst (boundedD cap d)) = bounded_val c (to_bytes (d_prog d)) (Z.of_N cap)
    /\ REL (snd (boundedD cap d)) (set_pc c (u16_pc c (to_bytes (d_prog d)))) /\ vm_wf (snd (boundedD cap d)) /\ dkeep d (snd (boundedD cap d)).
  Proof.
    intros cap d c R WF. unfold boundedD, bounded_val, cap_clamp.
    pose proof (u16_sim d c R WF) as (A & R1 & W1 & K1). destruct (u16D d) as [x d1]. cbn [fst snd] in *. subst x.
    pose proof (vw_cur _ WF) as CUR. pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (u16_bounds (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c) ltac:(rewrite E3, E5; lia)) as [B _]. fold (u16_val c (to_bytes (d_prog d))) in B.
    split; [| split; [exact R1| split; [exact W1| exact K1]]].
    unfold DSL_BUF_MAX. change (DslState.DSL_BUF_MAX Lz) with 65536%N.
    destruct (N.ltb_spec 65536 cap); [replace (65536 <? Z.of_N cap) with true by (symmetry; apply Z.ltb_lt; lia)
                                     | replace (65536 <? Z.of_N cap) with false by (symmetry; apply Z.ltb_ge; lia)];
      rewrite N2Z.inj_mod, Z2N.id, ?N2Z.inj_add by lia; cbn [Z.of_N]; reflexivity.
  Qed.
End SimA01.

Section Arm1O.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the librep laws this arm uses, in Tr2/ArmStmtP.arm_machP's field shapes (lr_frame, lr_frame_s, lr_vm) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).
  (** rl's stdio (__towrite) for the notes and the report (   ) *)
  Hypothesis TW : towrite_stmt.
  (** the one-shot compress entry points (callee level): the r2 site zc_libDP_r2 *)
  Hypothesis zc_libDP_r2 : zc_libDP.
  (** the stage site and the keep site (      's r2 sites) *)
  Hypothesis STAGE : stage_siteP_stmt librep hp.
  Hypothesis keep_siteO_stmt_r2 : keep_siteO_stmt_r2_stmt librep hp.
  (** the two notes and the report (      's r2 sites; 11-15 lemmas A_noteGO.note_siteG / A_reportGO.report_siteGP from TW) *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  (** the callee walk of compressBound (        's r2 site) *)
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.
  (** the arm family has gs's op_compress at index 1 *)
  Hypothesis Z1 : zstepD 1%N = ZArmsGen.op_compress raw_malloc raw_free ps_so set_so_ps.
  (** the accounting tail, row P_H1_ACCT:       's site acct_tailK_r2 (11-15 P_tails.tail_generic, P_infO_lib.acct_from_tailK) *)
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.

  Lemma T_REP_proof : T_REP_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof using All.
    cbv delta [T_REP_stmt] beta.   (* no zeta: the statement's lets (h0, d7, ...) stay local definitions *)
    intros.   (* the statement's own binder names (488 binders, the core's local names at the seam) *)
            destruct ((0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
            2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND.
                change (Z.of_N SC_OUT) with 16384 in CND. clear - CND DLE. lia. }
            apply evt_done. unfold P_C1_OUT.
            apply implMD_bind_assoc17.
            subst dlen'.
            assert (OLR : 0 <= zlength out <= 16384) by (clear - DLR6 DLR; lia).
            eapply implMD_bind.
            { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ (s"  out") out AddrP.a_target_run_54 (A2 + 16) 0 []);
                [ exact AOK | exact MC7 | apply rw_cells_nil17; first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ] | cbn; first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ] | exact A16 | unfold P_VNOTE_DEPTH_r2; first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ]
                | vm_compute; reflexivity
                | cbn; first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ]
                | first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ]
                | exact OB | exact OUTB7 | clear - G1; lia | clear - G1 G4 G5 AH OLR; zlen; lia
                | exact OB7
                | exact FRM7 ]. }
            cbv beta. intros [] d8 st8 ms8 PO8.
            destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8 & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
            cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
            rewrite (ret_pc_even P_C1_RET_REP) by (unfold P_C1_RET_REP; cbn; lia).
            set (ln2 := firstn 239 (report_line (s"  out") 0 out)) in *.
            assert (LL2 : zlength ln2 <= 239) by (subst ln2; zlen; rewrite length_firstn; clear; lia).
            set (d8 := vnote_d_r2 true ln2 d7) in *.
            pose proof (vnote_d_pcfeO true ln2 d7) as (P8 & F8 & O8). fold d8 in P8, F8, O8.
            assert (DI8 : dinv d8) by (subst d8; apply vnote_d_dinv; [exact LL2| exact OB7| exact DI7]).
            assert (MF78 : mf 1 d7 d8) by (subst d8; apply vnote_d_mf; [exact LL2| subst d7; rewrite P7, F7, E6pc, E6fe; exact PC5]).
            assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
            assert (DL8 : rw_cells psegs m8 (ac_sp F + 280) [C8 (Z_to_bv 64 (zlength out))]).
            { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SH08 : rw_cells psegs m8 (ac_sp F + 264) [CB 8 h0]).
            { eapply rw_cells_transport; [exact SH07| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SH28 : rw_cells psegs m8 (ac_sp F + 288) [CB 232 h2]).
            { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (LOC8 : rw_cells psegs m8 (ac_sp F + 1168) [CB 56 loc]).
            { eapply rw_cells_transport; [exact LOC7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SOU8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
            { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (OUTB8 : bytes_at psegs m8 (A2 + 16) (to_bytes out)).
            { eapply bytes_at_transport; [exact OUTB7| exact MU8|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
              clear - G1 G4 G5 CE AL ALO OLR. lia. }
            pose proof MC8 as (LA8 & LBL8 & errv8 & V8 & REL8 & WF8 & BAND8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8 & UP8 & UR8 & MEMI8 & ST8 & AUX8).
            (* ==== + 0x3134: keep(V, K_ZBUF, sc_out, dlen') ==== *)
            apply implM_prefix'. unfold wz.
            eapply (oc1_s4 _ (ac_sp F) (zlength out) (A2 + 16) m8 FR8 fc8); [first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ]| first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ]| clear - OLR; lia| clear - G1 G4 AH; lia| exact MEMI8| exact DL8| exact SOU8|].
            apply evt_done. unfold P_C1_RET_KEEP.
            (* sc_out's block at m8 *)
            pose proof SCR8 as (_ & _ & _ & _ & LA0'' & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA8 & SCC8 & _ & _ & _).
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8) as [_ SCC8r]. cbn [cells_size csize Nat.add] in SCC8r.
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8r) as [SO8' _].
            replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO8' by lia.
            assert (IN2L8 : In (pp2, A2'', 16400) (ac_lb F ++ LA8 ++ LBL8)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 IN2L8) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
            assert (EA2 : A2'' = A2).
            { pose proof (rw_cells_C8_eqO _ _ _ _ SOU8 SO8') as E. apply (f_equal bv_unsigned) in E.
              rewrite !unsigned_lit in E by (clear - X1 X4 G1 G4 AH; lia). clear - E; lia. }
            subst A2''. clear X5.
            eapply implMD_bind.
            { eapply (keep_siteO_stmt_r2 F d8 st8 m8 _ LA8 LBL8 errv8 K_ZBUF out (A2 + 16) (pp2, A2, 16400));
                [ exact AOK | exact V8 | exact REL8 | exact WF8 | exact BAND8 | exact CH8 | exact SCR8 | exact HP8 | exact LR8 | exact AEF8 | exact SO8 | exact PAY8 | exact CFG8
                | exact IB18 | exact IB28 | exact IB38 | exact ERR8 | exact UP8 | exact UR8 | exact MEMI8 | exact AUX8 | exact ST8 | exact DI8
                | subst d8 d7; rewrite P8, F8, P7, F7, E6pc, E6fe; exact PC5
                | right; reflexivity | exact OB | clear - OLR; lia | exact OUTB8
                | apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst
                | cbn [blk_addr fst snd]; lia
                | cbn [blk_addr blk_size fst snd]; clear - OLR; zlen; lia
                | vm_compute; reflexivity
                | exact FRM8 ]. }
            cbv beta. intros [] d9 st9 ms9 PO9.
            destruct PO9 as (ra9 & u0'' & u1'' & u2'' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3'' & u4'' & u5'' & u6'' & FR9 & fc9 & m9 & c9 & -> & FRM9 & MC9 & PR9 & DI9 & MF9 & _).
            cbn [snd] in MC9, DI9, MF9.
            apply implMD_ret. apply evt_done. cbn [fst snd].
            assert (PR09 : presP F (W2u F) m m9) by (eapply presP_trans; [exact PR08| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR9]]).
            destruct (line_band_of_partsA01 (ac_sp F) m8 (Z_to_bv 64 (zlength out)) h2 DL8 SH28) as [hl8 HN8].
            assert (SH09 : rw_cells psegs m9 (ac_sp F + 264) [CB 8 h0]).
            { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact SH08| exact PR9| clear - AAB AB47; lia| cbn; clear - AAB AB47; lia|].
              intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X; lia. }
            assert (HN9 : rw_cells psegs m9 (ac_sp F + 280) [CB 240 hl8]).
            { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact HN8| exact PR9| clear - AAB AB47; lia| cbn; clear - AAB AB47; lia|].
              intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X; lia. }
            assert (LC9 : rw_cells psegs m9 (ac_sp F + 1168) [CB 56 loc]).
            { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact LOC8| exact PR9| clear - AAB AB47; lia| cbn; clear - AAB AB47; lia|].
              intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X; lia. }
            pose proof (pscratch_W2u F m m9 scr AOK SB0 PR09 (ex_intro _ h0 SH09) (ex_intro _ hl8 HN9) (ex_intro _ loc LC9)) as PSCR9.   (*             L4's 4-band shape *)
            assert (PRA9 : presP F (winArmP F) m m9) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR09]).
            assert (MF79 : mf 1 d7 d9) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF78| exact MF9| lia| lia]).
            assert (MF09 : mf 7 d d9) by (replace 7 with (6 + 1) by reflexivity; eapply mf_trans; [exact MF7| exact MF79| lia| lia]).
            assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
            assert (RCB0 : 0 <= rc_okZ 0 <= 2) by (unfold rc_okZ, Z_OK, DSL_OK; cbn; lia).
            rewrite accountD_eq. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. apply implMD_modify.
            destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 1%N d d9 m m9 st9 c9 (rc_okZ 0) AOK NOK NLE NSK RCB0 MC9 PSCR9 PRA9 DI9 AF9)
              as (WFC9 & V9' & MEMI9' & SP0 & SPB & PRM9 & TK).
            rewrite (ret_pc_even P_C1_RET_KEEP) by (unfold P_C1_RET_KEEP; cbn; lia).
            eapply (oc1_s5k _ 0 m9 FR9 fc9); [first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ]|].
            eapply (tail_generic_r2 _ (ac_sp F) _ _ c9 FR9 fc9 WFC9 m9 1 (rc_okZ 0)); [lia| exact RCB0| exact V9'| exact PRM9| exact MEMI9'|].
            eapply TK. exact FRM9.
  Qed.
End Arm1O.
