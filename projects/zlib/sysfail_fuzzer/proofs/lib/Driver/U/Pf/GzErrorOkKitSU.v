(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ITree Exec RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS ZliftSKitP GzLocaleP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzErrorWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require snprintf_c_proof_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
Import ListNotations.
Local Notation zlength := Prelim.zlength (only parsing).
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Lemma ge_jal88 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
  evt psegsUS Q (MS (mkR (wz GZE_98) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
         F (wz AddrUS.f_strlen) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz GZE_94) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold GZE_94, GZE_98 in *. zstep. exact K. Qed.

Lemma ge_jal94 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
  evt psegsUS Q (MS (mkR (wz GZE_a4) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
         F (wz AddrUS.f_strlen) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz GZE_a0) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold GZE_a0, GZE_a4 in *. zstep. exact K. Qed.

Lemma ge_ret_8c : ret_pc (wz GZE_98) = wz GZE_98.
Proof. unfold GZE_98. apply ret_pc_even; [lia| reflexivity]. Qed.
Lemma ge_ret_98 : ret_pc (wz GZE_a4) = wz GZE_a4.
Proof. unfold GZE_a4. apply ret_pc_even; [lia| reflexivity]. Qed.

Definition ge_g2 (d : DS) (n : Z) : ZHooksS.zgS :=
  ZHooksS.gs_with (ZHooksS.gs0 d) (DslBytes.m32 (DState.d_alloc_n d + 1)) (DslZlibS.zt_sys (DState.d_t d))
    (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZA (Z.to_N (DState.d_alloc_n d)) n].

Lemma ge_d2_blocks : forall (d : DS) n X, DState.d_blocks (ZliftSKitP.zexit (ge_g2 d n) (DState.sd_blocks d X)) = X.
Proof. intros d n X. destruct d. reflexivity. Qed.
Lemma ge_d2_sys : forall (d : DS) n X,
  DslZlibS.zt_sys (DState.d_t (ZliftSKitP.zexit (ge_g2 d n) (DState.sd_blocks d X))) = DslZlibS.zt_sys (DState.d_t d).
Proof. intros d n X. destruct d. destruct d_t. reflexivity. Qed.
Lemma ge_d2_errno : forall (d : DS) n X,
  DslZlibS.zt_errno (DState.d_t (ZliftSKitP.zexit (ge_g2 d n) (DState.sd_blocks d X))) = DslZlibS.zt_errno (DState.d_t d).
Proof. intros d n X. destruct d. destruct d_t. reflexivity. Qed.
Lemma ge_d2_alloc : forall (d : DS) n X,
  DState.d_alloc_n (ZliftSKitP.zexit (ge_g2 d n) (DState.sd_blocks d X)) = DslBytes.m32 (DState.d_alloc_n d + 1).
Proof. intros d n X. destruct d. reflexivity. Qed.
Lemma ge_d2_sched : forall (d : DS) n X,
  DState.d_sched32 (ZliftSKitP.zexit (ge_g2 d n) (DState.sd_blocks d X)) = DState.d_sched32 d
  /\ DState.d_cfg (ZliftSKitP.zexit (ge_g2 d n) (DState.sd_blocks d X)) = DState.d_cfg d.
Proof. intros d n X. destruct d. split; reflexivity. Qed.

Lemma gzerr_run_Cok : forall garb g err s (d : DS),
  gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
  DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d) = false ->
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err (Some s) (ZHooksS.gs0 d)
  = Prog.MRet (gz_error_m g err (Some s) (Some (Z.to_N (DState.d_alloc_n d))), ge_g2 d (gz_msg_size g s)).
Proof.
  intros garb g err s d Em Hne AB. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h, gz_msg_freed. rewrite Em.
  unfold ZIface.sbind, ZIface.sret. cbn [Prog.mbind fst snd].
  destruct (Z.eqb_spec err Z_MEM_ERROR) as [E|_]; [contradiction|].
  cbn [ZHooksS.hooksS ZHooksS.gh_malloc]. unfold ZHooksS.tramp_alloc.
  cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log].
  rewrite AB. reflexivity.
Qed.

Lemma gzerr_Cok_implM : forall (g : gzst) err s (d : DS) st (Q : gzst * DS -> PState -> machine_state -> Prop) ms,
  gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
  DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d) = false ->
  implM psegsUS (bindD (ZHooksD.replayD raw_malloc raw_free [ZHooksD.ZA (Z.to_N (DState.d_alloc_n d)) (gz_msg_size g s)])
                  (fun _ => bindD (modifyD (ZliftSKitP.zexit (ge_g2 d (gz_msg_size g s))))
                              (fun _ => retD (gz_error_m g err (Some s) (Some (Z.to_N (DState.d_alloc_n d)))))) d) st Q ms ->
  implM psegsUS (GzOpenS.gz_error_z g err (Some s) d) st Q ms.
Proof.
  intros g err s d st Q ms Em Hne AB H. unfold GzOpenS.gz_error_z.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzErrorS.gz_error_h hk g err (Some s)) d
                  (gz_error_m g err (Some s) (Some (Z.to_N (DState.d_alloc_n d)))) (ge_g2 d (gz_msg_size g s)) st Q ms
                  (gzerr_run_Cok ZHooksD.G0 g err s d Em Hne AB))).
  exact H.
Qed.

Lemma gzerr_m_Cok : forall g err s b, err <> Z_MEM_ERROR ->
  gz_error_m g err (Some s) (Some b) = gz_set_msg (GzMsg b (gz_path g ++ [58; 32] ++ s)) (gz_set_err err g).
Proof.
  intros g err s b Hne. unfold gz_error_m. destruct (Z.eqb_spec err Z_MEM_ERROR) as [E|_]; [contradiction|].
  reflexivity.
Qed.

Lemma ge_firstn_zl : forall l : list Z, firstn (Z.to_nat (Z.of_nat (length l))) l = l.
Proof. intros l. rewrite Nat2Z.id. apply firstn_all. Qed.

Ltac ge_cmp_step :=
  match goal with
  | |- context [Z.ltb ?x ?y] => first [rewrite (proj2 (Z.ltb_ge x y)) by lia | rewrite (proj2 (Z.ltb_lt x y)) by lia]
  | |- context [Z.leb ?x ?y] => first [rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia]
  | |- context [Z.max ?x ?y] => first [rewrite (Z.max_l x y) by lia | rewrite (Z.max_r x y) by lia]
  end.

Lemma ge_tail_s : forall cnt (x : list Z), 0 <= cnt -> cnt + Z.of_nat (length x) < 2147483647 ->
  tail_pieces cnt (Z.land (if Z.land 0 FmtFp.LEFT_ADJ =? 0 then 0 else Z.land 0 (Z.lnot FmtFp.ZERO_PAD))
                     (Z.lnot FmtFp.ZERO_PAD)) 0 (Z.of_nat (length x)) [] x
  = Some ([[]; x], cnt + Z.of_nat (length x)).
Proof.
  intros cnt x H0 H1. unfold tail_pieces, pad_pieces, Prelim.zlength, FmtFp.INT_MAX, FmtFp.LEFT_ADJ, FmtFp.ZERO_PAD.
  cbn [length]. change (Z.of_nat 0) with 0. cbn.
  repeat (ge_cmp_step; cbn).
  reflexivity.
Qed.

Definition ge_pieces_max : Z := 1000 * 1000.

Lemma ge_pieces3 : forall a b c : list Z, zlength a + zlength b + zlength c <= ge_pieces_max ->
  exists r, printf_pieces [37; 115; 37; 115; 37; 115; 0] [PA_s a; PA_s b; PA_s c]
            = Some ([[]; []; a; []; []; b; []; []; c], r) /\ r = zlength a + zlength b + zlength c.
Proof.
  intros a b c H. unfold ge_pieces_max in H. unfold zlength in *. eexists. split; [| reflexivity].
  unfold printf_pieces. cbn -[firstn tail_pieces].
  unfold zlength, FmtFp.INT_MAX. cbn [length Z.of_nat].
  change (Z.of_nat 0) with 0.
  repeat (first [rewrite ge_firstn_zl | ge_cmp_step]; cbn -[firstn tail_pieces]).
  do 3 (rewrite ge_tail_s by lia; cbn -[tail_pieces]).
  all: f_equal; f_equal; lia.
Qed.

Lemma ge_sep_slack : forall m : mem, mem_inv psegsUS m ->
  GzLocaleP.STRSLACK_OK psegsUS m GZE_SEP (F_fmt_fp_lib.zb [58; 32]).
Proof.
  intros m MI.
  assert (HS : snprintf_c_proof_r2.str_static GZE_SEP [58; 32] = true) by (vm_compute; reflexivity).
  unfold snprintf_c_proof_r2.str_static in HS.
  destruct (image_bytes psegsUS (GZE_SEP + zlength [58; 32] + 1) (Z.to_nat (snprintf_c_proof_r2.str_pad GZE_SEP [58; 32])))
    as [slack|] eqn:Ei; [| discriminate HS].
  apply andb_true_iff in HS. destruct HS as [HS _]. apply andb_true_iff in HS. destruct HS as [HS _].
  apply andb_true_iff in HS. destruct HS as [HR _].
  exists slack. split.
  - apply (ro_bytes_at psegsUS m GZE_SEP _ MI); [unfold GZE_SEP; lia| |exact (ro_bytes_b_sound psegsUS _ _ HR)].
    pose proof (image_bytes_length _ _ _ _ Ei) as L. rewrite length_app. cbn [length F_fmt_fp_lib.zb map].
    rewrite L. vm_compute. discriminate.
  - pose proof (image_bytes_length _ _ _ _ Ei) as L. rewrite L. vm_compute. discriminate.
Qed.

Lemma ge_rw_cells_recast : forall (m : mem) A cs cs', rw_cells psegsUS m A cs -> cells_wf cs' ->
  cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs -> rw_cells psegsUS m A cs'.
Proof.
  intros m A cs cs' [[Hwf B] W] Hwf' EB ES. split; [split; [exact Hwf'| rewrite EB; exact B]| rewrite ES; exact W].
Qed.

Section RpresM.
Context {rc : runConstT}.
Lemma ge_rpres_of_munch : forall LB SP (X : Z -> Prop) W (m m' : mem),
  munch W m m' -> Frame.wmono psegsUS m m' ->
  (forall a, 0 <= a < 2^64 -> RMalloc_iface.rclient_addr LB SP a -> ~ X a -> outside W a) ->
  USpPres.rpres LB SP X m m'.
Proof.
  intros LB SP X W m m' MU WM HO. unfold USpPres.rpres. intros a Ha Hc Hx. split.
  - apply MU. rewrite wa_unsigned by lia. exact (HO a Ha Hc Hx).
  - intros Hv. exact (WM _ Hv).
Qed.
End RpresM.
