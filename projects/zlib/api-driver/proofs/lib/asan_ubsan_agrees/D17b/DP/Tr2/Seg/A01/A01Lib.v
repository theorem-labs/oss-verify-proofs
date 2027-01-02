(* A01Lib: the shared local helpers (   ) of arm 1's core and seam lemmas (         ).
                        (api r2          PLAIN, pin            , lps         ): the CORE LEMMA of target_run segment P_A01 =
   ARM 1 (OP_COMPRESS): Tr2/ArmStmtP.arm_stmtP 1 (the arm_stmtP-shaped core of            ; P_A01_proof.v lifts it to the fixed
   statement P_A01_stmt = arm_stmtPxB 1 through the shared ArmBud_r2 lift with BK1 / BKK1).
   PORT of the 11-15 D17b/DP/Sp/P_compressO.v (       r1, Theorem compress_O), the same steps in the same order, over the r2
   vocabulary (Tr2/PSpFrame, Tr2/ArmStmtP: V @520, frame 1328, saves @1224, locals @1168, FOUR pscratch bands: scratch CB 80
   @SPF, hn CB 8 @264, line CB 240 @280, locals CB 56 @1168) and the r2 machine walk src/P_A01_walk.v (oc1_s0 .. oc1_s5k).
   r2 frame changes in the proof text: the dlen word SPF+296 -> SPF+280 = the head of the line band (11-15: the middle word of
   the 248-byte hn + S band @288); the hn word @264 is a separate band the arm never writes (carried like the locals band).
   DRAFT: written against the shared names of                       (sites in D17b.DP.Tr2.Sites, frame libraries in
   D17b.DP.Tr2.Sp, P_fr_lib in D17b.DP.Tr2.Pf); it compiles once those exist. Every            marks a name whose r2 shape
   is not published yet.
   SECTION HYPOTHESES (R1,    , R3,    ,    ), each with its 11-15 source (D17b/DP/Sp/P_compressO.v):
     LR_FRAME, LR_FRAME_S, LR_VM (     arm_machP fields lr_frame / lr_frame_s / lr_vm; 11-15 :87-93 srep_def_frame,
       srep_inf_frame, trep_frame, trep_fp through LibRepP.lr_frame_ok / lr_frame_s_ok / lr_vm_ok, :106-107, :827);
     TW : towrite_stmt (:97;    );
     zc_libDP_r2 : zc_libDP (:99 ZC; site                            );
     STAGE : stage_siteP_stmt librep hp (:101; site                                    ,       );
     keep_siteO_stmt_r2 : keep_siteO_stmt_r2_stmt librep hp (:102 KEEP; site                                   ,       );
     note_siteG_r2, report_siteGP_r2 (11-15 lemmas A_noteGO.v:74 / A_reportGO.v proved from TW, used at :498, :609;
       sites                              , report_siteGP_r2.v,       );
     compressBound_seg_r2 : compressBound_seg_r2_stmt (11-15 lemma P_zmisc.compressBound_seg used at P_compressO_head.v:385;
       site                                     ,         );
     tail_generic_r2, acct_from_tailK_r2 : the accounting tail, row P_H1_ACCT (11-15 lemmas P_tails.tail_generic and
       P_infO_lib.acct_from_tailK, :108; site                              ,       );
     Z1 : zstepD 1 = ZArmsGen.op_compress ... (:104; R4: r2 dsl.c op_compress = the 11-15 model, unchanged).
   Closed proofs only (no open goal, no assumed constant). *)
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

(** three adjacent byte runs read as one (generic sizes: nothing for the kernel to compute) *)
Lemma rw_cells_merge3A01 : forall (m : mem) A (a b c : nat) (x y z : list byte),
  rw_cells psegs m A [CB a x; CB b y; CB c z] -> rw_cells psegs m A [CB (a + (b + (c + 0))) (x ++ y ++ z ++ [])].
Proof.
  intros m A a b c x y z H.
  pose proof (rw_cells_merge psegs m A [] [CB a x; CB b y; CB c z] [] H) as X.
  cbn [cells_size csize cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes app] in X. exact X.
Qed.
Lemma rw_cells_resizeA01 : forall (m : mem) A (n n' : nat) (bs : list byte), rw_cells psegs m A [CB n bs] -> n = n' -> rw_cells psegs m A [CB n' bs].
Proof. intros m A n n' bs H E. subst n'. exact H. Qed.

(** sc_out's 16384 payload bytes after a one-shot library call (         ,      the merge SCR6 did inline, now closed lemmas
    whose small statements the kernel checks once) *)
Lemma scr_dst_merge : forall (m : mem) (A2 dl : Z) (out : list Z) (junk j2 : list byte),
  0 <= dl <= 16384 -> zlength out <= dl ->
  rw_cells psegs m (A2 + 16) [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk] ->
  rw_cells psegs m (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2)]))
    [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2))] ->
  rw_cells psegs m (A2 + 16) [CB 16384 (to_bytes out ++ junk ++ firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2))].
Proof.
  intros m A2 dl out junk j2 DLR OL DST6 DSThi6.
  set (rest := firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2)) in *.
  set (k := (Z.to_nat 16384 - Z.to_nat dl)%nat) in *.
  assert (P3 : rw_cells psegs m (A2 + 16) [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk; CB k rest]).
  { apply (proj2 (rw_cells_app psegs _ _ [_; _] [_])). split; [exact DST6|].
    replace (A2 + 16 + Z.of_nat (cells_size [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk]))
      with (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2)])).
    - exact DSThi6.
    - cbn [cells_size csize Nat.add]. zlen. clear - DLR OL.
      rewrite !Nat.add_0_r, Nat2Z.inj_add, !Z2Nat.id by lia. lia. }
  pose proof (rw_cells_merge3A01 m (A2 + 16) _ _ _ _ _ _ P3) as X. rewrite app_nil_r in X.
  eapply rw_cells_resizeA01; [exact X|].
  subst k. zlen. clear - DLR OL.
  rewrite Nat.add_0_r, <- Z2Nat.inj_sub by lia. apply Nat2Z.inj. rewrite !Nat2Z.inj_add, !Z2Nat.id by lia.
  change (Z.of_nat 16384) with 16384. lia.
Qed.
