(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Exec Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require Import RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Port Require Import RehostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzBoundS GzRunFacts GzRunS GzReadRunPd GzEAKeepLoad GzReadSkipNx GzRdPreFetch GzReadFuelSPf GzReadRunW2
  GzReadLfrS GzReadCP0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 ZliftSExitP ZliftSKitP GzLoopAccP
  GzDpostSeqP GzBmapLawsP GzReadRunW2Pf GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzLiftDropP GzWalkKitP GzWalkKitFrameP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzReadSUW GzWriteDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSkipWalkU GzSkipInvU GzSkipLoopU GzSkipPfU GzAvailPfU
  GzReadBridgeU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadSzPf.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).

 

 
Definition skl_eofm (g : gzst) : GH -> SMG (Z * gzst) :=
  fun hk => ZIface.sbind
    (if (gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK)
     then GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) else ZIface.sret g)
    (fun g1 => ZIface.sret (0, gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1) 0 g1))).

 
Definition skl_kf (n f : nat) (a : Z * gzst) (hk : GH) : SMG (Z * gzst) :=
  let '(rc, g1) := a in
  if (rc =? -1) && (gz_have g1 =? 0) then ZIface.sret (-1, g1)
  else if gz_skip g1 =? 0 then ZIface.sret (0, g1) else GzSkipInvU.skl_m n f g1 hk.

Lemma skm_more : forall n f g gh, gz_have g <> 0 -> gz_skip (GzReadM.gz_skip_have_m g) <> 0 ->
  GzSkipInvU.skl_m (S n) f g hk0 gh = GzSkipInvU.skl_m n f (GzReadM.gz_skip_have_m g) hk0 gh.
Proof.
  intros n f g gh H1 H2. unfold GzSkipInvU.skl_m. cbn [GzReadM.gz_skip_loop].
  rewrite (proj2 (Z.eqb_neq _ _) H1), (proj2 (Z.eqb_neq _ _) H2). reflexivity.
Qed.

Lemma skm_done : forall n f g gh, gz_have g <> 0 -> gz_skip (GzReadM.gz_skip_have_m g) = 0 ->
  GzSkipInvU.skl_m (S n) f g hk0 gh = Prog.MRet ((0, GzReadM.gz_skip_have_m g), gh).
Proof.
  intros n f g gh H1 H2. unfold GzSkipInvU.skl_m. cbn [GzReadM.gz_skip_loop].
  rewrite (proj2 (Z.eqb_neq _ _) H1), (proj2 (Z.eqb_eq _ _) H2). reflexivity.
Qed.

Lemma skm_eof : forall n f g gh, gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
  GzSkipInvU.skl_m (S n) f g hk0 gh = skl_eofm g hk0 gh.
Proof.
  intros n f g gh H1 H2 H3. unfold GzSkipInvU.skl_m. cbn [GzReadM.gz_skip_loop].
  rewrite (proj2 (Z.eqb_eq _ _) H1), (proj2 (Z.eqb_neq _ _) H2), (proj2 (Z.eqb_eq _ _) H3). reflexivity.
Qed.

Lemma skm_fetch : forall n f g gh, gz_have g = 0 -> ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) ->
  GzSkipInvU.skl_m (S n) f g hk0 gh
  = ZIface.sbind (GzSkipLoopU.skf_m f g hk0) (fun a => skl_kf n f a hk0) gh.
Proof.
  intros n f g gh H1 H2. unfold GzSkipInvU.skl_m. cbn [GzReadM.gz_skip_loop].
  assert (X : negb (gz_eof g =? 0) && (gz_avail_in g =? 0) = false).
  { destruct (gz_eof g =? 0) eqn:E1; [reflexivity|]. destruct (gz_avail_in g =? 0) eqn:E2; [|reflexivity].
    exfalso. apply H2. split; [apply Z.eqb_neq; exact E1 | apply Z.eqb_eq; exact E2]. }
  rewrite (proj2 (Z.eqb_eq _ _) H1), X. reflexivity.
Qed.

 
Lemma fetch_loop_rc : forall (G : Type) (hk : ZHooksS.gzhooks G) c fuel g gh rc g1 gh1,
  GzReadM.gz_fetch_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g gh = Prog.MRet ((rc, g1), gh1) ->
  rc = 0 \/ rc = -1.
Proof.
  intros G hk c fuel. induction fuel as [|fu IH]; intros g gh rc g1 gh1 H; cbn [GzReadM.gz_fetch_loop] in H.
  - apply GzReadCP0.sret_mret in H as (E & _). injection E as <- _. right. reflexivity.
  - destruct (gz_how g =? LOOK).
    + apply GzReadCP0.sbind_mret in H as ([r0 g0] & gh0 & _ & H). cbv beta iota in H.
      destruct (r0 =? -1); [apply GzReadCP0.sret_mret in H as (E & _); injection E as <- _; right; reflexivity|].
      destruct (gz_how g0 =? LOOK); [apply GzReadCP0.sret_mret in H as (E & _); injection E as <- _; left; reflexivity|].
      destruct ((gz_have g0 =? 0) && ((gz_eof g0 =? 0) || (0 <? gz_avail_in g0))); [exact (IH _ _ _ _ _ H)|].
      apply GzReadCP0.sret_mret in H as (E & _). injection E as <- _. left. reflexivity.
    + destruct (gz_how g =? COPY).
      * destruct (gz_out g) as [[bo oo]|].
        -- apply GzReadCP0.sbind_mret in H as ([[r0 bs] g0] & gh0 & _ & H). cbv beta iota in H.
           destruct (r0 =? -1); apply GzReadCP0.sret_mret in H as (E & _); injection E as <- _; [right | left];
             reflexivity.
        -- apply GzReadCP0.sret_mret in H as (E & _). injection E as <- _. right. reflexivity.
      * destruct (gz_how g =? GZIP).
        -- apply GzReadCP0.sbind_mret in H as ([[r0 bs] g0] & gh0 & _ & H). cbv beta iota in H.
           destruct (r0 =? -1); [apply GzReadCP0.sret_mret in H as (E & _); injection E as <- _; right; reflexivity|].
           destruct ((gz_have g0 =? 0) && ((gz_eof g0 =? 0) || (0 <? gz_avail_in g0))); [exact (IH _ _ _ _ _ H)|].
           apply GzReadCP0.sret_mret in H as (E & _). injection E as <- _. left. reflexivity.
        -- apply GzReadCP0.sbind_mret in H as (g0 & gh0 & _ & H).
           apply GzReadCP0.sret_mret in H as (E & _). injection E as <- _. right. reflexivity.
Qed.

Lemma fetch_rc : forall f g gh rc g1 gh1,
  GzSkipLoopU.skf_m f g hk0 gh = Prog.MRet ((rc, g1), gh1) -> rc = 0 \/ rc = -1.
Proof.
  intros f g gh rc g1 gh1 H. unfold GzSkipLoopU.skf_m, GzReadM.gz_fetch_m in H.
  destruct (GzReadM.gz_serious g && (gz_again g =? 0)).
  - apply GzReadCP0.sret_mret in H as (E & _). injection E as <- _. right. reflexivity.
  - exact (fetch_loop_rc _ _ _ _ _ _ _ _ _ H).
Qed.

 
Lemma zl_transfer : forall (A : Type) (m1 m2 : GH -> SMG A) (d : DS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  m1 hk0 (ZHooksS.gs0 d) = m2 hk0 (ZHooksS.gs0 d) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m2 d) st Q ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q ms.
Proof.
  intros A m1 m2 d st Q ms E H.
  rewrite (ZliftSKitP.zliftS_gs0 raw_malloc raw_free A ZHooksD.G0 m1 d), E.
  rewrite <- (ZliftSKitP.zliftS_gs0 raw_malloc raw_free A ZHooksD.G0 m2 d). exact H.
Qed.



Definition skl_leaf {A : Type} (a : A) (gh : ZHooksS.zgS) (d : DS) (own : list N) (r : A) (d' : DS) : Prop :=
  (r = a /\ DState.d_sched32 d' = DState.d_sched32 d /\ DState.d_cfg d' = DState.d_cfg d
   /\ DState.d_alloc_n d' = ZHooksS.gs_tick gh /\ DslZlibS.zt_sys (DState.d_t d') = ZHooksS.gs_sys gh
   /\ DslZlibS.zt_errno (DState.d_t d') = ZHooksS.gs_errno gh)
  /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d') = Some e ->
        ZHooksD.blk_lookup x (DState.d_blocks d) = Some e \/ DState.d_alloc_n d <= Z.of_N x)
  /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
        ZHooksD.blk_lookup x (DState.d_blocks d') = Some e \/ In x own).

Lemma skl_leaves : forall (A : Type) (m : GH -> SMG A) (d : DS) (a : A) (gh : ZHooksS.zgS) (own : list N)
    (st : PState) (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  m hk0 (ZHooksS.gs0 d) = Prog.MRet (a, gh) ->
  GzRunS.gz_events_ok (DState.d_alloc_n d) own [] (rev (ZHooksS.gs_log gh)) -> 0 <= DState.d_alloc_n d ->
  DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh))) < 2 ^ 31 ->
  GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st Q ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st
    (fun r s' ms' => Q r s' ms' /\ skl_leaf a gh d own (fst r) (snd r)) ms.
Proof.
  intros A m d a gh own st Q ms E EV T0 TB (IDF & ND) H.
  assert (IDS : forall y, In y (DState.d_blocks d) -> Z.of_N (fst y) < DState.d_alloc_n d).
  { intros y Hy. rewrite Forall_forall in IDF. exact (IDF y Hy). }
  pose proof (GzLiftSeqP.gzl_implM_leaves psegsUS _ _ d st _ _ _ H
                (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 m d a gh E)) as H1.
  pose proof (GzLiftSeqP.gzl_implM_leaves psegsUS _ _ d st _ _ _ H1
                (GzLiftSeqP.gzl_fresh raw_malloc raw_free _ ZHooksD.G0 m d a gh own E EV T0 TB ND)) as H2.
  pose proof (GzLiftSeqP.gzl_implM_leaves psegsUS _ _ d st _ _ _ H2
                (GzLiftDropP.gzl_dropped raw_malloc raw_free _ ZHooksD.G0 m d a gh own E EV T0 TB ND IDS)) as H3.
  apply (GzLiftSeqP.gzl_post_evt psegsUS _ _ st _ _ ms H3).
  intros r s' ms' (((HQ & L1) & L2) & L3). apply evt_done.
  split; [exact HQ|]. split; [exact L1|]. split; [exact L2 | exact L3].
Qed.

 
Lemma gs_app_gs0 : forall (gh : ZHooksS.zgS) (d d' : DS),
  ZHooksS.gs_sched32 gh = DState.d_sched32 d -> ZHooksS.gs_cfg gh = DState.d_cfg d ->
  DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
  DState.d_alloc_n d' = ZHooksS.gs_tick gh -> DslZlibS.zt_sys (DState.d_t d') = ZHooksS.gs_sys gh ->
  DslZlibS.zt_errno (DState.d_t d') = ZHooksS.gs_errno gh ->
  gh = GzRunFacts.gs_app (ZHooksS.gs0 d') (ZHooksS.gs_log gh).
Proof.
  intros [t sc cf sy er lg] d d' S C S' C' T Y R. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys
    ZHooksS.gs_errno ZHooksS.gs_log] in *.
  unfold GzRunFacts.gs_app, ZHooksS.gs_with, ZHooksS.gs0. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick
    ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log app].
  rewrite S', C', T, Y, R, <- S, <- C. reflexivity.
Qed.

Lemma gs_app_app : forall gh l1 l2,
  GzRunFacts.gs_app (GzRunFacts.gs_app gh l1) l2 = GzRunFacts.gs_app gh (l1 ++ l2).
Proof.
  intros [t sc cf sy er lg] l1 l2. unfold GzRunFacts.gs_app, ZHooksS.gs_with. cbn. rewrite app_assoc. reflexivity.
Qed.


 
Lemma zs_cur_head : forall (m : mem) (A ni ai no ao : Z) (zr1 zr2 : list byte),
  length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m A (GzReadBridgeU.zs_cur ni ai no ao zr1 zr2) ->
  rw_cells psegsUS m A (zs_head ni ai (bv_unsigned (le_bytes_to_word (skipn 4 zr1))) no ao
                          (bv_unsigned (le_bytes_to_word (firstn 8 (skipn 4 zr2)))) (firstn 4 zr1) (firstn 4 zr2)).
Proof.
  intros m A ni ai no ao zr1 zr2 L1 L2 H.
  assert (K1 : length (skipn 4 zr1) = 8%nat) by (rewrite length_skipn; lia).
  assert (K2 : length (firstn 8 (skipn 4 zr2)) = 8%nat) by (rewrite length_firstn, length_skipn; lia).
  assert (H' : rw_cells psegsUS m A
                 (zs_head ni ai (bv_unsigned (le_bytes_to_word (skipn 4 zr1))) no ao
                    (bv_unsigned (le_bytes_to_word (firstn 8 (skipn 4 zr2)))) (firstn 4 zr1) (firstn 4 zr2)
                  ++ [CB 64 (skipn 12 zr2)])).
  { apply (GzAvailPfU.rw_cells_rebytes m A _ _ H).
    - unfold zs_head. cbn [app cells_wf cell_wf]. rewrite !length_firstn, !length_skipn, L1, L2. cbn. repeat split.
    - unfold zs_head, GzReadBridgeU.zs_cur, GzStateP.c8, GzStateP.c4. cbn [app cells_bytes cbytes].
      rewrite !Z_to_bv_bv_unsigned, (GzAvailPfU.avail_le8_inv _ K1), (GzAvailPfU.avail_le8_inv _ K2).
      rewrite !app_nil_r. symmetry.
      rewrite <- (firstn_skipn 4 zr1) at 1. rewrite <- (firstn_skipn 4 zr2) at 1.
      rewrite <- (firstn_skipn 8 (skipn 4 zr2)) at 1. rewrite skipn_skipn. cbn [Nat.add].
      rewrite <- ?app_assoc. reflexivity. }
  exact (proj1 (GzAvailPfU.rw_cells_split2 m A _ _ H')).
Qed.

 
Lemma skip_nx_fetch : forall f n g gh rc g1 gh1, GzReadSkipNx.skip_nx f (S n) g gh -> gz_have g = 0 ->
  ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) ->
  GzReadM.gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) hk0 f g gh = Prog.MRet ((rc, g1), gh1) ->
  ~ (rc = -1 /\ gz_have g1 = 0) -> gz_skip g1 <> 0 -> GzReadSkipNx.skip_nx f n g1 gh1.
Proof.
  intros f n g gh rc g1 gh1 H HV NE E RE S1.
  inversion H as [n0 g0 gh0 Hn C2 C3]. exact (C3 HV NE rc g1 gh1 E RE S1).
Qed.

Lemma skip_nx_zero : forall f g gh, ~ GzReadSkipNx.skip_nx f O g gh.
Proof. intros f g gh H. inversion H as [n0 g0 gh0 Hn C2 C3]. exact (Hn eq_refl). Qed.

 
Section SkipWalkX.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct how start level strategy reset seek msg : Z).
Variables (pad0 pad1 : list byte).

Local Notation hd have nxt pos eof past skip err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg pad0 pad1).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : AddrUS.img_hi <= lo.
Hypothesis HAal : A mod 8 = 0.

Lemma gsk_fetch_m1_none_m : forall (nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  GzSkipWalkU.gsk_frame m sp ra s0 s1 -> stk DUSImg.psegsUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 ->
  bv_unsigned sp < 2^63 ->
  rw_cells DUSImg.psegsUS m A (hd 0 nxt pos eof past skip err) -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word,
          ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (-1)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3' t4' t5' t6') F (ret_pc ra) fc None m (seg_rom DUSImg.psegsUS)
          /\ stk DUSImg.psegsUS m lo (bv_unsigned sp))
    (MS (mkR (wz GzSkipWalkU.PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) (wz (-1)) a1 a2 a3
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GzSkipWalkU.PC_GSK_FRET) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HAal.
  intros until m. intros [j FR] STK LO1 SP63 GH MI.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GzSkipWalkU.PC_GSK_FRET. zs. br_false. do 2 zs. br_false.
  do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 14 eexists. split; [reflexivity| exact STK].
Qed.
End SkipWalkX.

Lemma skl_kf_more : forall n f rc g1 hk, ~ (rc = -1 /\ gz_have g1 = 0) -> gz_skip g1 <> 0 ->
  skl_kf n f (rc, g1) hk = GzSkipInvU.skl_m n f g1 hk.
Proof.
  intros n f rc g1 hk RE S1. unfold skl_kf. cbv beta iota.
  destruct (rc =? -1) eqn:E1; destruct (gz_have g1 =? 0) eqn:E2; cbn [andb];
    try (exfalso; apply RE; split; [apply Z.eqb_eq; exact E1 | apply Z.eqb_eq; exact E2]);
    rewrite (proj2 (Z.eqb_neq _ _) S1); reflexivity.
Qed.

Lemma z06 : 0 <= 6.
Proof. lia. Qed.

 
Section SkipLoopInd.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZFETCH_DEPTH_SU : Z.
   
  Hypothesis FETCH : @GzReadSUW.gz_fetch_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       rclientS bmapS gz_defrep gz_infrep GZFETCH_DEPTH_SU.
   
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
   
  Variables (LB LBL0 : list block) (d0 : DS) (mp : mem) (p : Z) (g0 : gzst).
  Variables (ra sp gp tp s0 s1 : word) (lo B : Z) (f : nat) (DK TS : Z).

  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                               prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                rauxv_okS).
  #[local] Abbreviation repU := (GzReadP.rep psegsUS gz_defrep gz_infrep).
  #[local] Abbreviation hpostW2U := (@GzReadPW2.rd_hpostW2 psegsUS gz_defrep gz_infrep _).
  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

   
  Definition skl_eof_stmt : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem) (p : Z) (g : gzst)
      (ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
    let spk := Z_to_bv 64 (bv_unsigned sp - 32) in
    let L := bmapS (DState.d_blocks d) LBL in
    (forall ra2 : word, bv_unsigned ra2 mod 2 = 0 ->
       cpre GzWriteDSU.GZERROR_DEPTH_U GzOpenS.GZERROR_TICKS m st d LB LBL ra2 spk tp fc lo B) ->
    GzSkipWalkU.gsk_frame m sp ra s0 s1 ->
    (forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) ->
    stk psegsUS m lo (bv_unsigned sp + -32) ->
    lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 -> bv_unsigned ra mod 2 = 0 ->
    0 < p -> p mod 8 = 0 -> p + 248 <= lo -> AddrUS.img_hi <= lo ->
    repU m L p g -> GzStateP.gz_in_heap L g (LB ++ LBL) ->
    GzHandleSU.gz_ptrU p -> GzReadM.gz_rhinv g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g ->
    GzReadRun.gz_msgok g -> GzReadRun.gz_rdWB g -> (gz_how g = COPY -> gz_avail_in g = 0) ->
    GzReadPW2.rd_f2s g d ->
    gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
    implM psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind
            (if (gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK)
             then GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) else ZIface.sret g)
            (fun g1 => ZIface.sret (0, gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1) 0 g1))))
         d) st
      (fun r st' ms' => let '(res, d') := r in
         exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                (m' : mem) (LBL' : list block),
           ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (fst res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
                         s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc' None m' (seg_rom psegsUS)
           /\ cpost spk tp LB LBL (fun a => GzStateP.gzfp L p g a \/ GzReadP.no_buf a) lo m st' d' m' LBL' fc' B
           /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
           /\ GzStateP.gz_in_heap (bmapS (DState.d_blocks d') LBL') (snd res) (LB ++ LBL')
           /\ GzReadPW2.rd_f2s (snd res) d'
           /\ hpostW2U snd p res m' (bmapS (DState.d_blocks d') LBL')
           /\ GzReadPW2.blk_mkeep g (snd res) L (bmapS (DState.d_blocks d') LBL')
           /\ GzReadRun.gz_msgok (snd res) /\ GzReadRun.gz_rdWB (snd res))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) a0 a1 a2 a3 a4 a5
               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 GzSkipWalkU.PC_GSK_LOOP) fc None m (seg_rom psegsUS)).

   
  Hypothesis MORE : @GzSkipInvU.skl_more_stmt rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
                      gz_defrep gz_infrep LB LBL0 d0 mp p g0 ra sp gp tp s0 s1 lo B f DK TS.
  Hypothesis DONE : @GzSkipInvU.skl_done_stmt rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
                      gz_defrep gz_infrep LB LBL0 d0 mp p g0 ra sp gp tp s0 s1 lo B f DK TS.
  Hypothesis STEP : @GzSkipInvU.skl_step_stmt rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
                      gz_defrep gz_infrep LB LBL0 d0 mp p g0 sp tp lo B DK.
  Hypothesis EOF_ARM : skl_eof_stmt.
   
  Hypothesis DK_FETCH : GZFETCH_DEPTH_SU <= DK.
  Hypothesis DK_ERR : GzWriteDSU.GZERROR_DEPTH_U <= DK.
  Hypothesis DF0 : 0 <= GZFETCH_DEPTH_SU.
  Hypothesis ALLOC0 : DState.d_alloc_n d0 + TS < 2 ^ 31.
  Hypothesis SKIP_TICKS : 6 + GzReadPW2.GZFETCH_TICKS_W <= TS /\ 6 + GzOpenS.GZERROR_TICKS <= TS.
  Hypothesis FUEL : (GzReadM.GZ_RD_FUEL <= f)%nat.
  Hypothesis ENTRY_LO : ATOP <= lo <= bv_unsigned sp - 32.
  Hypothesis P_PTR : GzHandleSU.gz_ptrU p.
  Hypothesis RA_EVEN : bv_unsigned ra mod 2 = 0.
  Hypothesis TP_ERRNO : errno_addr tp mod 4 = 0.
  Hypothesis FRAME_X : forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp ->
    ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a.

  Ltac clr_entry := try clear DK_FETCH; try clear DK_ERR; try clear DF0; try clear ALLOC0; try clear SKIP_TICKS;
    try clear FUEL; try clear ENTRY_LO; try clear RA_EVEN; try clear TP_ERRNO.
  Ltac liaw := clr_entry; lia.

  #[local] Abbreviation INV n st d m LBL fc g :=
    (@GzSkipInvU.skl_inv rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep
       LB LBL0 d0 mp p g0 ra sp tp s0 s1 lo B f DK TS n st d m LBL fc g).
  #[local] Abbreviation ACC st d m LBL fc g :=
    (GzSkipInvU.skl_acc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS LB LBL0 d0 mp p g0 sp tp lo B
       st d m LBL fc g).
  #[local] Abbreviation CPR st d m LBL fc :=
    (@GzSkipInvU.skl_cpre rc RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S LB sp tp lo B DK st d m LBL fc).
  #[local] Abbreviation POST := (GzSkipInvU.skl_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
                               gz_infrep LB LBL0 d0 mp p g0 ra sp gp tp s0 s1 lo B).
  #[local] Abbreviation MSL := (GzSkipInvU.skl_ms p sp gp tp).
  #[local] Abbreviation SPK := (GzSkipInvU.spk sp).
  #[local] Abbreviation LIFT m d := (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d).

  Lemma spk_val : bv_unsigned SPK = bv_unsigned sp - 32.
  Proof using ENTRY_LO.
    pose proof ENTRY_LO as EL. pose proof (@ATOP_lo rc) as HA0. pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    unfold GzSkipInvU.spk. rewrite unsigned_lit by liaw. reflexivity.
  Qed.

   
  Lemma inv_alloc : forall n st d m LBL fc g, INV n st d m LBL fc g -> DState.d_alloc_n d + (TS - 6) < 2 ^ 31.
  Proof using ALLOC0.
    pose proof ALLOC0 as A0.
    intros n st d m LBL fc g (_ & _ & _ & _ & _ & (r & gh & _ & AL1 & AL2)). liaw.
  Qed.

  Lemma inv_cpre : forall n st d m LBL fc g (D T : Z) (ra2 : word), INV n st d m LBL fc g ->
    0 <= D <= DK -> 0 <= T <= TS - 6 -> bv_unsigned ra2 mod 2 = 0 -> cpre D T m st d LB LBL ra2 SPK tp fc lo B.
  Proof using ALLOC0.
    intros n st d m LBL fc g D T ra2 I HD HT HR. pose proof (inv_alloc n st d m LBL fc g I) as AL.
    destruct I as (_ & CP & _). apply CP; [exact HD| liaw| liaw| exact HR].
  Qed.

   
  Lemma inv_ids : forall n st d m LBL fc g, INV n st d m LBL fc g ->
    0 <= DState.d_alloc_n d /\ GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d)
    /\ RHEAP st (LB ++ LBL) m /\ tp = Z_to_bv 64 RATPS /\ bv_unsigned sp < 2 ^ 63.
  Proof using ALLOC0 SKIP_TICKS ENTRY_LO DK_FETCH DF0.
    pose proof SKIP_TICKS as SKT. unfold GzReadPW2.GZFETCH_TICKS_W, GzOpenS.GZERROR_TICKS in SKT. pose proof ENTRY_LO as EL. pose proof DK_FETCH. pose proof DF0.
    intros n st d m LBL fc g I.
    assert (E0 : bv_unsigned (Z_to_bv 64 0) mod 2 = 0) by reflexivity.
    pose proof (spk_val) as USP.
    destruct (inv_cpre n st d m LBL fc g 0 0 _ I ltac:(liaw) ltac:(liaw) E0)
      as ((HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK)
          & (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS)).
    split; [exact HAN0|]. split; [exact HIDS|]. split; [exact HR|]. split; [exact HTPE| liaw].
  Qed.

   
  Lemma hnd_below : forall (st : PState) (d : DS) (m : mem) (LBL : list block) (g : gzst), RHEAP st (LB ++ LBL) m ->
    repU m (Lof d LBL) p g -> gz_in_heap (Lof d LBL) g (LB ++ LBL) ->
    p + 248 <= ATOP /\ (forall a, gzfp (Lof d LBL) p g a -> a < ATOP).
  Proof using GZ_RHEAP_BELOW.
    intros st d m LBL g HR Hrep Hheap.
    unfold GzReadP.rep, gzrep in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & _).
    destruct Hheap as (_ & HIN & _).
    assert (HPB : p + 248 <= ATOP).
    { destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz'). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin) as (_ & _ & HBk). liaw. }
    split; [exact HPB|].
    intros a [Ha | (b & k & Hb & _ & Hk & Ha)]; [liaw|].
    destruct (HIN b Hb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
    pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin') as (_ & _ & HB0). liaw.
  Qed.

   
  Lemma skl_frame_after : forall (X : Z -> Prop) (LBL LBL' : list block) (m m' : mem) (st' : PState) (d' : DS)
      (fc' : bv 32),
    cpost SPK tp LB LBL X lo m st' d' m' LBL' fc' B -> (forall a, X a -> a < bv_unsigned sp - 32) ->
    GzSkipWalkU.gsk_frame m sp ra s0 s1 ->
    GzSkipWalkU.gsk_frame m' sp ra s0 s1 /\ stk psegsUS m' lo (bv_unsigned sp + -32)
    /\ stk psegsUS m' lo (bv_unsigned sp) /\ mem_inv psegsUS m'.
  Proof using GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE ENTRY_LO FRAME_X.
    pose proof ENTRY_LO as EL. intros X LBL LBL' m m' st' d' fc' ((MI & ST & _ & _ & _ & RP & _) & _) HX [j FR].
    pose proof spk_val as USP. rewrite USP in ST, RP.
    pose proof (GzWalkKitP.gzk_magree_of_rpres psegsUS rpresS rclientS GZ_RPRES_CLIENT _ _ _ m m' RP) as MG.
    assert (FR' : rw_cells psegsUS m' (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]).
    { apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MG FR). cbn [cells_size csize].
      intros a Ha. split.
      - apply GZ_RCLIENT_ABOVE. liaw.
      - intros [Hx | Hx]; [specialize (HX a Hx); liaw| exact (FRAME_X a ltac:(liaw) Hx)]. }
    replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in ST by liaw.
    split; [exists j; exact FR'|]. split; [exact ST|]. split; [| exact MI].
    replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) in ST, FR' by liaw.
    exact (GzWalkKitFrameP.gzk_frame_stk psegsUS m' lo (bv_unsigned sp) 32 _ ltac:(liaw) ltac:(liaw) ST FR' eq_refl).
  Qed.

   
  Lemma skl_step_run : forall (n : nat) (st : PState) (d : DS) (m : mem) (LBL : list block) (fc : bv 32) (g : gzst)
      (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (g' : gzst) (es : list ZHooksD.zev),
    INV n st d m LBL fc g ->
    cpost SPK tp LB LBL (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.no_buf a) lo m st' d' m' LBL' fc' B ->
    GzCallP.gz_lkeep bmapS d d' LBL LBL' ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' ->
    GzReadPW2.blk_mkeep g g' (Lof d LBL) (Lof d' LBL') -> gz_in_heap (Lof d' LBL') g' (LB ++ LBL') ->
    gz_self g' = gz_self g ->
    GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es -> Z.of_nat (GzRunS.gz_ntick es) <= 6 ->
    Permutation (gz_blks g') (GzRunS.gz_kept (gz_blks g) es) ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d') = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d) = Some e \/ DState.d_alloc_n d <= Z.of_N x) ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d') = Some e \/ In x (gz_blks g)) ->
    ACC st' d' m' LBL' fc' g' /\ CPR st' d' m' LBL' fc'.
  Proof using STEP LOOKUP ALLOC0 SKIP_TICKS ENTRY_LO DK_FETCH DF0.
    pose proof SKIP_TICKS as SKT. unfold GzReadPW2.GZFETCH_TICKS_W, GzOpenS.GZERROR_TICKS in SKT. intros n st d m LBL fc g st' d' m' LBL' fc' g' es I CP LK S C A MK INH SELF EV NT PM TBL DRP.
    destruct (inv_ids n st d m LBL fc g I) as (A0 & (IDF & _) & _).
    pose proof (inv_alloc n st d m LBL fc g I) as AL.
    pose proof I as (ACC0 & CPR0 & _ & HND0 & _).
    assert (GR : forall b, In b (gz_blks g') -> ~ In b (gz_blks g) -> DState.d_alloc_n d <= Z.of_N b).
    { intros b Hb Hn. apply (Permutation_in _ PM) in Hb.
      destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b Hb) as [H|H]; [contradiction|].
      exact (GzLiftSeqP.gzl_granted_ge es (DState.d_alloc_n d) (gz_blks g) [] EV A0 ltac:(liaw) b H). }
    assert (DR : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
               ZHooksD.blk_lookup x (DState.d_blocks d') = Some e \/ (In x (gz_blks g) /\ x <> gz_self g)).
    { intros x e Hx. destruct (DRP x e Hx) as [K|Hown]; [left; exact K|].
      destruct (N.eq_dec x (gz_self g)) as [->|NE]; [left| right; split; assumption].
      destruct INH as (_ & HIN & _).
      destruct (HIN (gz_self g') ltac:(unfold gz_blks; left; reflexivity)) as (k & Hk & _).
      rewrite SELF in Hk.
      pose proof CP as ((_ & _ & _ & _ & LR' & _) & _).
      pose proof (LOOKUP _ _ _ _ LR' Hk) as LK'.
      destruct (TBL _ _ LK') as [LK0|GE].
      - rewrite LK0 in Hx. injection Hx as <-. exact LK'.
      - exfalso. rewrite Forall_forall in IDF.
        pose proof (IDF _ (GzLiftSeqP.gzl_lookup_in _ _ _ Hx)) as LT. cbn [fst] in LT. liaw. }
    destruct (STEP st d m LBL fc g st' d' m' LBL' fc' g' ACC0 HND0 CP LK S C A MK INH SELF GR TBL DR) as [H1 H2].
    split; [exact H1 | exact (H2 CPR0)].
  Qed.

   

   
  Lemma skl_case_more : forall (n : nat) (st : PState) (d : DS) (m : mem) (LBL : list block) (fc : bv 32) (g : gzst)
      (F : bvmap 5 word)
      (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    INV (S n) st d m LBL fc g -> gz_have g <> 0 -> gz_have g < gz_skip g ->
    (forall (m' : mem) (ra2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
       INV n st d m' LBL fc (GzReadM.gz_skip_have_m g) ->
       implM psegsUS (LIFT (GzSkipInvU.skl_m n f (GzReadM.gz_skip_have_m g)) d) st
         (POST s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
         (MSL m' F fc ra2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)) ->
    implM psegsUS (LIFT (GzSkipInvU.skl_m (S n) f g) d) st (POST s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
      (MSL m F fc ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  Proof using MORE.
    intros n st d m LBL fc g F ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 I H1 H2 K.
    apply (zl_transfer _ _ (GzSkipInvU.skl_m n f (GzReadM.gz_skip_have_m g))).
    { apply skm_more; [exact H1|]. rewrite GzSkipPfU.skh_skip. liaw. }
    apply (implM_evt psegsUS _ st _ (fun ms1 => implM psegsUS (LIFT (GzSkipInvU.skl_m n f (GzReadM.gz_skip_have_m g)) d)
                                                 st (POST s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms1));
      [| intros ms1 H; exact H].
    apply (MORE n st d m LBL fc g _ F ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             I H1 H2).
    intros m' ra2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 I'. apply evt_done.
    exact (K m' ra2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 I').
  Qed.

   
  Lemma skl_case_done : forall (n : nat) (st : PState) (d : DS) (m : mem) (LBL : list block) (fc : bv 32) (g : gzst)
      (F : bvmap 5 word)
      (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    INV (S n) st d m LBL fc g -> gz_have g <> 0 -> 0 < gz_skip g <= gz_have g ->
    implM psegsUS (LIFT (GzSkipInvU.skl_m (S n) f g) d) st (POST s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
      (MSL m F fc ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  Proof using DONE.
    intros n st d m LBL fc g F ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 I H1 H2.
    assert (SK0 : gz_skip (GzReadM.gz_skip_have_m g) = 0) by (rewrite GzSkipPfU.skh_skip; liaw).
    apply (GzAvailPfU.avail_implMU _ _ (0, GzReadM.gz_skip_have_m g) d st _ _
             (skm_done n f g (ZHooksS.gs0 d) H1 SK0)).
    exact (DONE n st d m LBL fc g F ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             I H1 H2).
  Qed.


   
  Lemma hnd_win_below : forall n st d m LBL fc g, INV n st d m LBL fc g ->
    forall a, (gzfp (Lof d LBL) p g a \/ GzReadP.no_buf a) -> a < bv_unsigned sp - 32.
  Proof using GZ_RHEAP_BELOW ALLOC0 SKIP_TICKS ENTRY_LO DK_FETCH DF0.
    intros n st d m LBL fc g I a Ha. pose proof ENTRY_LO as EL.
    destruct (inv_ids n st d m LBL fc g I) as (_ & _ & HR & _).
    pose proof I as (_ & _ & _ & (REP & INH & _) & _).
    destruct (hnd_below st d m LBL g HR REP INH) as (_ & FPB).
    destruct Ha as [Ha|[]]. pose proof (FPB a Ha). liaw.
  Qed.

   
  Lemma skl_case_eof : forall (n : nat) (st : PState) (d : DS) (m : mem) (LBL : list block) (fc : bv 32) (g : gzst)
      (F : bvmap 5 word)
      (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    INV (S n) st d m LBL fc g -> gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
    implM psegsUS (LIFT (GzSkipInvU.skl_m (S n) f g) d) st (POST s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
      (MSL m F fc ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  Proof using EOF_ARM STEP LOOKUP GZ_RHEAP_BELOW GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE ALLOC0 SKIP_TICKS ENTRY_LO DK_FETCH
    DF0 DK_ERR P_PTR RA_EVEN FRAME_X.
    intros n st d m LBL fc g F ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 I H0 E0 V0.
    pose proof ENTRY_LO as EL. pose proof SKIP_TICKS as SKT.
    unfold GzReadPW2.GZFETCH_TICKS_W, GzOpenS.GZERROR_TICKS in SKT.
    pose proof DK_ERR as DKE. pose proof P_PTR as (PP0 & PP8). pose proof (@ATOP_lo rc) as HA0.
    pose proof I as (ACC0 & CPR0 & (FR0 & STK0 & MI0) & HND0 & _).
    destruct HND0 as (REP & INH & RH & WQ & UI & MO & WB & CP & EA & LOW & PB & F2S & SZ0).
    destruct (inv_ids (S n) st d m LBL fc g I) as (A0 & IDS & HR & HTP & SP63).
    pose proof (inv_alloc (S n) st d m LBL fc g I) as AL.
    destruct (hnd_below st d m LBL g HR REP INH) as (PB248 & _).
    pose proof F2S as (_ & SW & _).
    destruct (GzReadRunW2Pf.gz_skip_runW2 g f (S n) (conj RH MO) (conj WB (conj WQ UI)) (ZHooksS.gs0 d) SW)
      as (a & gh & es & E & L & SC0 & CF0 & EV & TK & NTK & _ & _ & _ & HR1).
    cbn [ZHooksS.gs_log ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg] in L, SC0, CF0, EV, TK.
    rewrite app_nil_r in L.
    assert (E1 : skl_eofm g hk0 (ZHooksS.gs0 d) = Prog.MRet (a, gh))
      by (rewrite <- (skm_eof n f g _ H0 E0 V0); exact E).
    assert (EV' : GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] (rev (ZHooksS.gs_log gh)))
      by (rewrite L, rev_involutive; exact EV).
    assert (TB : DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh))) < 2 ^ 31)
      by (rewrite L, rev_involutive; liaw).
    apply (zl_transfer _ _ (skl_eofm g)); [exact (skm_eof n f g _ H0 E0 V0)|].
    assert (DE : 0 <= GzWriteDSU.GZERROR_DEPTH_U <= DK)
      by (split; [change GzWriteDSU.GZERROR_DEPTH_U with 8240; liaw| exact DKE]).
    pose proof EOF_ARM as EA'. unfold skl_eof_stmt in EA'.
    pose proof (EA' d st LB LBL m p g ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                  s11 t3 t4 t5 t6 F fc lo B
                  (fun ra2 Hr => inv_cpre (S n) st d m LBL fc g GzWriteDSU.GZERROR_DEPTH_U GzOpenS.GZERROR_TICKS ra2 I DE ltac:(unfold GzOpenS.GZERROR_TICKS; liaw) Hr)
                  FR0 FRAME_X STK0 ltac:(liaw) SP63 RA_EVEN PP0 PP8 ltac:(liaw) ltac:(liaw) REP INH P_PTR RH WQ UI MO WB CP F2S
                  H0 E0 V0) as H.
    cbv zeta in H.
    apply (skl_leaves _ (skl_eofm g) d a gh (gz_blks g) st _ _ E1 EV' A0 TB IDS) in H.
    apply (GzLiftSeqP.gzl_post_evt psegsUS _ _ st _ _ _ H).
    intros [[rv g'] d'] st' ms' (HQ & LF). cbv beta iota in HQ. cbn [fst snd] in LF.
    destruct HQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m'
                    & LBL' & -> & CPo & LK & INH' & F2S' & HP & MK & MSG' & WB').
    destruct LF as ((Ea & S' & C' & A' & _ & _) & TBL & DRP). subst a.
    destruct HR1 as ((_ & PM & SELF) & _). cbn [snd] in PM, SELF, INH', F2S', HP, MK, MSG', WB'.
    assert (ALE : DState.d_alloc_n d <= DState.d_alloc_n d').
    { rewrite A', TK. unfold GzRunFacts.gz_tick_end.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by liaw. liaw. }
    destruct (skl_step_run (S n) st d m LBL fc g st' d' m' LBL' fc' g' es I CPo LK S' C' ALE MK INH' SELF EV
                ltac:(liaw) PM TBL DRP) as [ACC' _].
    destruct (skl_frame_after _ LBL LBL' m m' st' d' fc' CPo (hnd_win_below (S n) st d m LBL fc g I) FR0)
      as (_ & _ & STK' & _).
    unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost in HP. destruct HP as ((REP' & RH') & WQ' & UI' & CP').
    apply evt_done. unfold GzSkipInvU.skl_post.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m', LBL'.
    split; [reflexivity|]. split; [exact ACC'|]. split; [exact STK'|]. split; [exact INH'|]. split; [exact F2S'|].
    split; [exact REP'|]. split; [exact RH'|]. split; [exact WQ'|]. split; [exact UI'|]. split; [exact CP'|].
    split; [exact MSG'| exact WB'].
  Qed.


   

   
  Definition skf_extra (d : DS) (g : gzst) (f : nat) (rcv : Z) (g' : gzst) (d' : DS) : Prop :=
    exists (gh : ZHooksS.zgS) (es : list ZHooksD.zev),
      GzSkipLoopU.skf_m f g hk0 (ZHooksS.gs0 d) = Prog.MRet ((rcv, g'), gh)
      /\ ZHooksS.gs_log gh = rev es
      /\ GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es /\ Z.of_nat (GzRunS.gz_ntick es) <= 5
      /\ GzReadRun.rrelW g (rcv, g') (GzRunS.gz_kept (gz_blks g) es)
      /\ ZHooksS.gs_sched32 gh = DState.d_sched32 d /\ ZHooksS.gs_cfg gh = DState.d_cfg d
      /\ skl_leaf (rcv, g') gh d (gz_blks g) (rcv, g') d'.

  

  Lemma skf_call2 : forall {Bt : Type} (d : DS) (st : PState) (LB LBL : list block) (m : mem) (p : Z) (g : gzst)
      (f : nat) (k : Z * gzst -> GH -> SMG Bt) (n2 j2 : Z) (own2 : Z * gzst -> list N)
      (R2 : Z * gzst -> Bt -> list N -> Prop) (Q : Bt * DS -> PState -> machine_state -> Prop)
      (spk gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
    (GzReadM.GZ_RD_FUEL <= f)%nat ->
    cpre GZFETCH_DEPTH_SU GzReadPW2.GZFETCH_TICKS_W m st d LB LBL (wz GzSkipWalkU.PC_GSK_FRET) spk tp fc lo B ->
    repU m (Lof d LBL) p g -> gz_in_heap (Lof d LBL) g (LB ++ LBL) ->
    GzHandleSU.gz_ptrU p -> GzReadM.gz_rinv g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g ->
    GzReadRun.gz_msgok g -> GzReadRun.gz_rdWB g -> (gz_how g = COPY -> gz_avail_in g = 0) ->
    GzBoundS.gz_lowU g -> GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP ->
    GzReadPW2.rd_f2s g d -> (gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0) ->
    errno_addr tp mod 4 = 0 -> p < 2 ^ 64 ->
    (forall a kept, GzReadRun.rrelW g a kept -> GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (k a) (own2 a) (R2 a)) ->
    (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (k a)) ->
    (forall rcv g' d' st' m' LBL' fc' (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
       GzSkipLoopU.skf_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
         d m LB LBL spk tp lo B p g f rcv g' d' st' m' LBL' fc'
       /\ skf_extra d g f rcv g' d' ->
       implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (rcv, g')) d') st' Q
         (MS (mkR (wz GzSkipWalkU.PC_GSK_FRET) spk gp tp t0' t1' t2' (wz p) (wz (-1)) (wz rcv) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F' (ret_pc (wz GzSkipWalkU.PC_GSK_FRET)) fc' None m' (seg_rom psegsUS))) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (GzSkipLoopU.skf_m f g hk) (fun a => k a hk)) d) st Q
      (MS (mkR (wz GzSkipWalkU.PC_GSK_FRET) spk gp tp t0 t1 t2 (wz p) (wz (-1)) (wz p) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrUS.f_gz_fetch) fc None m (seg_rom psegsUS)).
  Proof using FETCH.
    intros Bt d st LB1 LBL m p1 g f1 k n2 j2 own2 R2 Q spk gp1 tp1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 F fc lo1 B1 FU PRE REP INH PTR RI WQ UI MO WB CP LOW SUM F2S SZ0 EA P64 RUN2 LF2 K.
    pose proof (GzReadRunPd.gz_fetch_runW g f1 (conj RI MO) (conj WB (conj WQ UI))) as RUN1.
    pose proof F2S as (_ & SW & _).
    destruct (RUN1 (ZHooksS.gs0 d) SW) as (a & gh' & es & E & L & SC & CF & EV & TK & NTK & _ & _ & _ & HR1).
    destruct a as [rcv g'].
    pose proof PRE as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & AN0 & ANT & _ & IDS)).
    cbn [ZHooksS.gs_log ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg] in L, SC, CF, EV, TK.
    rewrite app_nil_r in L.
    assert (EV' : GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] (rev (ZHooksS.gs_log gh')))
      by (rewrite L, rev_involutive; exact EV).
    assert (TB : DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh'))) < 2 ^ 31).
    { rewrite L, rev_involutive. clear - ANT NTK. unfold GzReadPW2.GZFETCH_TICKS_W in ANT. lia. }
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free psegsUS _ _ ZHooksD.G0 (GzSkipLoopU.skf_m f1 g) k d 5 5 n2 j2 (gz_blks g)
              (GzReadRun.rrelW g) own2 R2 st _ Q _ SW RUN1 RUN2 LF2).
    - refine (skl_leaves _ (GzSkipLoopU.skf_m f1 g) d (rcv, g') gh' (gz_blks g) st _ _ E EV' AN0 TB IDS _).
      refine (ZliftSExitP.zliftS_exit_implM psegsUS _ ZHooksD.G0 _ d (rcv, g') gh' st _ _ E _).
      refine (FETCH p1 g a1 a2 f1 FU d st LB1 LBL m (wz GzSkipWalkU.PC_GSK_FRET) spk gp1 tp1
                t0 t1 t2 (wz p1) (wz (-1)) (wz p1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc lo1 B1 _ PRE REP INH _ F2S EA _ _).
      + split; [| split; reflexivity]. destruct PTR as (HP0 & _). apply unsigned_lit. clear - HP0 P64. lia.
      + exact (conj PTR (conj RI (conj WQ (conj UI (conj MO (conj WB (conj CP (conj LOW (conj SUM SZ0))))))))).
      + intros a0 [].
      + intros a0 [].
    - intros [rcv0 gx0] d1 s1' ms1 ((POST & FA & ZX & TKD & SO') & LF).
      cbn [fst snd] in FA, LF. injection FA as -> ->.
      cbv beta iota in POST.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m'
                        & LBL' & -> & GPOST & LK & INH' & F2S' & HQ).
      unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost in HQ.
      destruct HQ as (((REP' & RH') & WQ' & UI' & CP0') & MK & MSG' & WB').
      cbn [fst snd] in *.
      apply (K rcv g' d1 s1' m' LBL' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F').
      assert (ALB : DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 5).
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end.
        clear - AN0 ANT NTK. unfold GzReadPW2.GZFETCH_TICKS_W in ANT.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      split.
      + refine (conj GPOST (conj LK (conj INH' (conj F2S' (conj REP' (conj RH' (conj WQ' (conj UI' (conj CP0' (conj MK
                 (conj MSG' (conj WB' (conj ZX (conj ALB (conj _ _))))))))))))))).
        * exists gh'. split; [exact E| exact TKD].
        * exists (GzRunS.gz_kept (gz_blks g) es). exact HR1.
      + exists gh', es. split; [exact E|]. split; [exact L|]. split; [exact EV|]. split; [exact NTK|].
        split; [exact HR1|]. split; [exact SC|]. split; [exact CF| exact LF].
  Qed.

   
  Lemma skl_case_fetch : forall (n : nat) (st : PState) (d : DS) (m : mem) (LBL : list block) (fc : bv 32) (g : gzst)
      (F : bvmap 5 word)
      (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    INV (S n) st d m LBL fc g -> 0 < gz_skip g -> gz_have g = 0 -> ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) ->
    (forall (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (g' : gzst) (F' : bvmap 5 word)
            (ra2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
       INV n st' d' m' LBL' fc' g' -> 0 < gz_skip g' ->
       implM psegsUS (LIFT (GzSkipInvU.skl_m n f g') d') st' (POST s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
         (MSL m' F' fc' ra2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)) ->
    implM psegsUS (LIFT (GzSkipInvU.skl_m (S n) f g) d) st (POST s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
      (MSL m F fc ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  Proof using FETCH STEP LOOKUP GZ_RHEAP_BELOW GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE ALLOC0 SKIP_TICKS ENTRY_LO DK_FETCH DF0
    FUEL P_PTR TP_ERRNO FRAME_X.
    intros n st d m LBL fc g F ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      I SK0 H0 NE IH.
    pose proof ENTRY_LO as EL. pose proof SKIP_TICKS as SKT.
    unfold GzReadPW2.GZFETCH_TICKS_W, GzOpenS.GZERROR_TICKS in SKT.
    pose proof P_PTR as (PP0 & PP8). pose proof (@ATOP_lo rc) as HA0. pose proof DK_FETCH as DKF. pose proof DF0 as DF.
    pose proof I as (ACC0 & CPR0 & (FR0 & STK0 & MI0) & HND0 & (NXI & MD)).
    destruct HND0 as (REP & INH & RH & WQ & UI & MO & WB & CP & EA & LOW & PB & F2S & SZ0).
    destruct (inv_ids (S n) st d m LBL fc g I) as (A0 & IDS & HR & HTP & SP63).
    pose proof (inv_alloc (S n) st d m LBL fc g I) as AL.
    destruct (hnd_below st d m LBL g HR REP INH) as (PB248 & _).
    pose proof RH as RH0.
    destruct RH0 as (HMODE & HHOW & HSZC & HHV & HHN & HAI & HNI & HSK & HAG & HEOF & HPAST & HGZ & HSI & HWANT & HSZM
                     & HS0 & HCAR & HERR & HPATH).
    unfold GzBoundS.GZ_BND, GzBoundS.GZ_STEP in PB.
    assert (HAlo' : p + GZ_STATE_SIZE <= lo) by (unfold GZ_STATE_SIZE; clear - PB248 EL; lia).
    assert (Hlo' : AddrUS.img_hi <= lo) by (clear - EL HA0; lia).
    assert (EFR : - 2 ^ 31 <= gz_eof g < 2 ^ 31) by (clear - HEOF; lia).
    assert (AIR : 0 <= gz_avail_in g < 2 ^ 31) by (clear - HAI HSZM; lia).
    assert (P64 : p < 2 ^ 64) by (clear - PB248 EL SP63; lia).
    assert (SUM : GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP)
      by (unfold GzBoundS.gz_sum, GzBoundS.GZ_BND, GzBoundS.GZ_STEP; clear - PB H0; lia).
    assert (RD : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite HMODE; apply Z.eqb_refl).
    destruct (GzSkipPfU.sk_view gz_defrep gz_infrep m _ p g REP RD)
      as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
          & _ & L1 & L2 & L3 & L4 & HC1 & HC2).
    rewrite H0 in HC1.
    pose proof (zs_cur_head m (p + 136) _ _ _ _ zr1 zr2 L3 L4 HC2) as ZH.
    apply (zl_transfer _ _ (fun hk => ZIface.sbind (GzSkipLoopU.skf_m f g hk) (fun a => skl_kf n f a hk)));
      [exact (skm_fetch n f g _ H0 NE)|].
    unfold GzSkipInvU.skl_ms.
    assert (HE : gz_eof g = 0 \/ gz_avail_in g <> 0).
    { destruct (Z.eq_dec (gz_eof g) 0) as [Ee|Ee]; [left; exact Ee| right; intros Ea; apply NE; split; assumption]. }
    eapply implM_evt.
    { exact (GzSkipWalkU.gsk_to_fetch p lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PP0 HAlo' Hlo' PP8
               _ _ _ _ _ _ _ _ _ ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m HC1 ZH HE EFR AIR MI0). }
    intros ms1 (a1x & ->).
    change (Z_to_bv 64 GZ_FETCH) with (Z_to_bv 64 AddrUS.f_gz_fetch).
    assert (CPF : cpre GZFETCH_DEPTH_SU GzReadPW2.GZFETCH_TICKS_W m st d LB LBL (Z_to_bv 64 GzSkipWalkU.PC_GSK_FRET) SPK tp fc
                    lo B).
    { apply (inv_cpre (S n) st d m LBL fc g); [exact I | clear - DKF DF; lia | unfold GzReadPW2.GZFETCH_TICKS_W; clear - SKT; lia
                                              | reflexivity]. }
    refine (skf_call2 d st LB LBL m p g f (skl_kf n f) 6 6 (fun a => gz_blks (snd a)) (fun _ _ _ => True)
              (POST s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 a1x a2 a3 a4 a5
              a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B FUEL CPF REP INH P_PTR (conj RH H0) WQ UI MO WB CP
              LOW SUM F2S SZ0 TP_ERRNO P64 _ _ _).
    -  
      intros [rc1 g1] kept HRW. unfold skl_kf. cbv beta iota.
      destruct ((rc1 =? -1) && (gz_have g1 =? 0)); [exact (GzRunFacts.gz_runL_ret 6 6 _ _ _ _ z06 z06 Logic.I)|].
      destruct (gz_skip g1 =? 0); [exact (GzRunFacts.gz_runL_ret 6 6 _ _ _ _ z06 z06 Logic.I)|].
      destruct HRW as ((RHE1 & _ & _) & RDW1). cbn [snd] in RHE1, RDW1.
      apply (GzRunFacts.gz_runL_weaken 6 6 6 6 _ _ _ (GzReadRun.rrelW g1) _
               (Z.le_refl 6) (Z.le_refl 6) (fun _ _ _ => Logic.I)).
      exact (GzReadRunW2Pf.gz_skip_runW2 g1 f n RHE1 RDW1).
    -  
      intros [rc1 g1]. unfold skl_kf. cbv beta iota.
      destruct ((rc1 =? -1) && (gz_have g1 =? 0)); [apply GzRunFacts.gz_lfr_ret|].
      destruct (gz_skip g1 =? 0); [apply GzRunFacts.gz_lfr_ret|].
      exact (GzReadLfrS.gz_skip_m_lfr_rd StrError.strerror_m f ZHooksD.G0 n f g1).
    -  
      intros rcv g' d' st' m' LBL' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' (SP & EX).
      destruct SP as (CPo & LK & INH' & F2S' & REP' & RH' & WQ' & UI' & CP' & MK & MSG' & WB' & _ & ALB & _ & _).
      destruct EX as (gh & es & E & L & EV & NT & HR1 & SC & CF & LF).
      destruct LF as ((_ & S' & C' & A' & Y' & R') & TBL & DRP).
      pose proof HR1 as ((RHE' & PM & SELF) & RDW'). cbn [snd] in RHE', PM, SELF, RDW'.
      destruct (skl_step_run (S n) st d m LBL fc g st' d' m' LBL' fc' g' es I CPo LK S' C' (proj1 ALB) MK INH' SELF EV
                  ltac:(clear - NT; lia) PM TBL DRP) as [ACC' CPR'].
      destruct (skl_frame_after _ LBL LBL' m m' st' d' fc' CPo (hnd_win_below (S n) st d m LBL fc g I) FR0)
        as (FR' & STK1 & STK2 & MI').
      assert (SKP : gz_skip g' = gz_skip g) by exact (GzReadFuelSPf.gz_fetch_m_skip ZHooksD.G0 f f g _ (rcv, g') gh E).
      assert (POS : gz_pos g' = gz_pos g) by exact (GzRdPreFetch.gz_fetch_m_pos hk0 f f g _ (rcv, g') gh E).
      pose proof (GzEAKeepLoad.gz_fetch_m_ea StrError.strerror_m f hk0 f g _ (rcv, g') gh EA E) as EA'.
      cbn [snd] in EA'.
      pose proof (proj1 (GzReadSzPf.fetch_sz ZHooksD.G0 f f g SZ0 (GzReadSzPf.rhinv_want g RH) _ (rcv, g') gh E))
      as SZ0'.
      pose proof (fetch_rc f g _ rcv g' gh E) as RC.
      pose proof RH' as RH1.
      destruct RH1 as (HMODE' & _ & _ & HHV' & HHN' & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSZM' & _).
      assert (RD' : GzStateP.gz_rd g' = true) by (unfold GzStateP.gz_rd; rewrite HMODE'; apply Z.eqb_refl).
      destruct (GzSkipPfU.sk_view gz_defrep gz_infrep m' _ p g' REP' RD')
        as (pa' & ma' & ia' & oa' & nx' & st1 & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & q1 & q2 & q3 & q4
            & _ & _ & _ & _ & _ & HC1' & _).
      assert (FRV : ret_pc (Z_to_bv 64 GzSkipWalkU.PC_GSK_FRET) = Z_to_bv 64 GzSkipWalkU.PC_GSK_FRET)
        by (apply ret_pc_even; unfold GzSkipWalkU.PC_GSK_FRET; [clear; lia | reflexivity]).
      rewrite FRV.
      assert (SKNZ : gz_skip g' <> 0) by (rewrite SKP; clear - SK0; lia).
      assert (SKR : 0 < gz_skip g' < 2 ^ 63) by (rewrite SKP; clear - SK0 PB LOW H0; unfold GzBoundS.gz_lowU in LOW; lia).
       
      assert (INVN : ~ (rcv = -1 /\ gz_have g' = 0) -> INV n st' d' m' LBL' fc' g').
      { intros RE.
        split; [exact ACC'|]. split; [exact CPR'|]. split; [exact (conj FR' (conj STK1 MI'))|]. split.
        - refine (conj REP' (conj INH' (conj RH' (conj WQ' (conj UI' (conj MSG' (conj WB' (conj CP' (conj EA'
                    (conj _ (conj _ (conj F2S' SZ0')))))))))))).
          + unfold GzBoundS.gz_lowU in LOW |- *. rewrite SKP, POS. clear - LOW H0 HHV'. lia.
          + rewrite SKP, POS. unfold GzBoundS.GZ_BND, GzBoundS.GZ_STEP. exact PB.
        - split.
          + destruct NXI as (l & NX).
            pose proof (GzReadLfrS.gz_fetch_m_lfr_rd StrError.strerror_m f ZHooksD.G0 f g _ _ _ E l) as El.
            pose proof (skip_nx_fetch f n g _ rcv g' _ NX H0 NE El RE SKNZ) as NX'.
            pose proof (gs_app_gs0 gh d d' SC CF S' C' A' Y' R') as GH.
            exists (ZHooksS.gs_log gh ++ l). rewrite <- gs_app_app, <- GH. exact NX'.
          + destruct MD as (r & gh2 & R2 & T1 & T2).
            rewrite (skm_fetch n f g _ H0 NE) in R2. rewrite (GzReadFuelSPf.sbind_ret _ _ _ _ _ E) in R2.
            rewrite (skl_kf_more n f rcv g' hk0 RE SKNZ) in R2.
            pose proof F2S' as (_ & SW' & _).
            destruct (GzReadRunW2Pf.gz_skip_runW2 g' f n (conj RH' MSG') (conj WB' (conj WQ' UI')) (ZHooksS.gs0 d') SW')
              as (a3x & gh3 & es3 & E3 & _ & _ & _ & _ & TK3 & NTK3 & _).
            pose proof (gs_app_gs0 gh d d' SC CF S' C' A' Y' R') as GH.
            pose proof (GzReadLfrS.gz_skip_m_lfr_rd StrError.strerror_m f ZHooksD.G0 n f g' _ _ _ E3 (ZHooksS.gs_log gh))
              as E4.
            rewrite <- GH in E4.
            assert (EQ : Prog.MRet (r, gh2) = Prog.MRet (a3x, GzRunFacts.gs_app gh3 (ZHooksS.gs_log gh)))
              by (rewrite <- R2, <- E4; reflexivity).
            injection EQ as _ GT.
            assert (TT : ZHooksS.gs_tick gh2 = ZHooksS.gs_tick gh3) by (rewrite GT; reflexivity).
            exists a3x, gh3. split; [exact E3|].
            cbn [ZHooksS.gs_tick ZHooksS.gs0] in TK3. unfold GzRunFacts.gz_tick_end in TK3.
            rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in TK3
              by (clear - ALB A0 AL SKT NTK3; lia).
            clear - TK3 TT T2. lia. }
      assert (COMMON : ~ (rcv = -1 /\ gz_have g' = 0) -> forall a0x : word,
        implM psegsUS (LIFT (skl_kf n f (rcv, g')) d') st' (POST s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
          (MS (mkR (wz GzSkipWalkU.PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0' t1' t2' (wz p) (wz (-1)) a0x
                   a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
              F' (wz GzSkipWalkU.PC_GSK_TEST) fc' None m' (seg_rom psegsUS))).
      { intros RE a0x.
        apply (zl_transfer _ _ (GzSkipInvU.skl_m n f g')); [rewrite (skl_kf_more n f rcv g' hk0 RE SKNZ); reflexivity|].
        eapply implM_evt.
        { exact (GzSkipWalkU.gsk_test_more p lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PP0 HAlo' Hlo' PP8 _ _ _ _ _ _ _
                   (wz GzSkipWalkU.PC_GSK_FRET) sp gp tp t0' t1' t2' a0x a1' a2' a3' a4' a5' a6' a7'
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m' HC1' SKR MI'). }
        intros ms2 (a1y & ->).
        exact (IH st' d' m' LBL' fc' g' F' (wz GzSkipWalkU.PC_GSK_FRET) t0' t1' t2' a0x a1y a2' a3' a4' a5' a6' a7'
                 t3' t4' t5' t6' (INVN RE) (proj1 SKR)). }
      destruct (Z.eq_dec rcv (-1)) as [Em1|Nm1];
        [destruct (Z.eq_dec (gz_have g') 0) as [Hz|Hnz]|].
      +  
        subst rcv.
        apply (GzAvailPfU.avail_implMU _ _ (-1, g') d' st' _ _).
        { unfold skl_kf. cbv beta iota. rewrite Hz. reflexivity. }
        rewrite Hz in HC1'.
        eapply evt_cut.
        { exact (gsk_fetch_m1_none_m p lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PP0 HAlo' Hlo' PP8 _ _ _ _ _ _
                   ra sp gp tp t0' t1' t2' s0 s1 a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
                   F' fc' m' FR' STK1 ltac:(clear - EL; lia) SP63 HC1' MI'). }
        intros ms2 (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & -> & STK3).
        apply evt_done. unfold GzSkipInvU.skl_post.
        exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m', LBL'.
        split; [reflexivity|]. split; [exact ACC'|]. split; [exact STK3|]. split; [exact INH'|]. split; [exact F2S'|].
        split; [exact REP'|]. split; [exact RH'|]. split; [exact WQ'|]. split; [exact UI'|]. split; [exact CP'|].
        split; [exact MSG'| exact WB'].
      +  
        subst rcv.
        assert (HVR : 0 < gz_have g' < 2 ^ 31) by (clear - Hnz HHV' HHN' HSZM'; lia).
        eapply implM_evt.
        { exact (GzSkipWalkU.gsk_fetch_m1_have p lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PP0 HAlo' Hlo' PP8 _ _ _ _ _ _ _
                   sp gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
                   F' fc' m' HC1' HVR MI'). }
        intros ms2 (a0y & ->).
        apply COMMON. intros (_ & Hz). exact (Hnz Hz).
      +  
        assert (R0 : rcv = 0) by (destruct RC as [R|R]; [exact R| exfalso; exact (Nm1 R)]).
        subst rcv.
        eapply implM_evt.
        { exact (GzSkipWalkU.gsk_fetch_ok p lo PP0 HAlo' Hlo' PP8 sp gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7'
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m'). }
        intros ms2 ->.
        apply COMMON. intros (R & _). discriminate R.
  Qed.

   
  Lemma skl_loop : @GzSkipInvU.skl_loop_stmt rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
                     gz_defrep gz_infrep LB LBL0 d0 mp p g0 ra sp gp tp s0 s1 lo B f DK TS.
  Proof using FETCH MORE DONE STEP EOF_ARM LOOKUP GZ_RHEAP_BELOW GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE ALLOC0 SKIP_TICKS
    ENTRY_LO DK_FETCH DK_ERR DF0 FUEL P_PTR RA_EVEN TP_ERRNO FRAME_X.
    unfold GzSkipInvU.skl_loop_stmt.
    intros n. induction n as [|n IH];
      intros st d m LBL fc g F ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 I SK.
    - exfalso. destruct I as (_ & _ & _ & _ & ((l & NX) & _)). exact (skip_nx_zero f g _ NX).
    - destruct (Z.eq_dec (gz_have g) 0) as [H0|H0].
      + destruct (Z.eq_dec (gz_eof g) 0) as [E0|E0];
          [| destruct (Z.eq_dec (gz_avail_in g) 0) as [V0|V0]].
        * apply (skl_case_fetch n st d m LBL fc g F ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   t3 t4 t5 t6 I SK H0); [intros (X & _); exact (X E0)|].
          intros st' d' m' LBL' fc' g' F' ra2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6.
          exact (IH st' d' m' LBL' fc' g' F' ra2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   u3 u4 u5 u6).
        * exact (skl_case_eof n st d m LBL fc g F ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   t3 t4 t5 t6 I H0 E0 V0).
        * apply (skl_case_fetch n st d m LBL fc g F ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   t3 t4 t5 t6 I SK H0); [intros (_ & X); exact (V0 X)|].
          intros st' d' m' LBL' fc' g' F' ra2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6.
          exact (IH st' d' m' LBL' fc' g' F' ra2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   u3 u4 u5 u6).
      + destruct (Z_lt_le_dec (gz_have g) (gz_skip g)) as [HL|HL].
        * apply (skl_case_more n st d m LBL fc g F ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   t3 t4 t5 t6 I H0 HL).
          intros m' ra2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 I'.
          apply (IH st d m' LBL fc _ F ra2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 I').
          rewrite GzSkipPfU.skh_skip. clear - HL. lia.
        * exact (skl_case_done n st d m LBL fc g F ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   t3 t4 t5 t6 I H0 (conj SK HL)).
  Qed.
End SkipLoopInd.
