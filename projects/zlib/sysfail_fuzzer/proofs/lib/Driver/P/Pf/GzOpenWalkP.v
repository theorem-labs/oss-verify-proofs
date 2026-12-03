(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzOpenM GzPathS GzMallocCalleeS GzCloseCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCalleeFS GzBmapHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS GzOpenSB TrampSysStmt SysCellsP GzDpostSeqP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzHeapRdLaws GzRpresFreshP GzBmapLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2 snprintf_c_proof_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapSsp GzRheapApart GzCstoreP StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_snprintf3L ArgsOkD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_pieces.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzOpenKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzOpenTailP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzBmapLawsInstP RHeapTailP F_tramp_sys_lseek.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2_proof.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP.



Lemma rw_cells_mid : forall (m : word -> option byte) a pre mid mid' post,
  rw_cells psegsS m a (pre ++ mid ++ post) -> cells_wf mid' -> cells_bytes mid' = cells_bytes mid ->
  cells_size mid' = cells_size mid -> rw_cells psegsS m a (pre ++ mid' ++ post).
Proof.
  intros m a pre mid mid' post H W' B' S'. pose proof H as H0. destruct H0 as [[WF _] _].
  apply (rw_cells_rebytes _ _ _ _ H).
  - apply Cells.cells_wf_app in WF. apply Cells.cells_wf_app. destruct WF as [W1 W2]. apply Cells.cells_wf_app in W2.
    split; [exact W1|]. apply Cells.cells_wf_app. split; [exact W'| exact (proj2 W2)].
  - rewrite !Cells.cells_bytes_app, B'. reflexivity.
  - rewrite !Cells.cells_size_app, S'. reflexivity.
Qed.
 
Lemma rt_le8 : forall J : list byte, length J = 8%nat -> Mem.le8 (Z_to_bv 64 (bytes_le_to_Z J)) = J.
Proof. intros J HJ. rewrite CellBridge.le8_Z_to_bv, <- HJ. apply ExitKitP.Z_to_le_bytes_bytes_le_to_ZP. Qed.
Lemma rt_le4 : forall J : list byte, length J = 4%nat -> Mem.le4 (Z_to_bv 64 (bytes_le_to_Z J)) = J.
Proof. intros J HJ. rewrite CellBridge.le4_Z_to_bv, <- HJ. apply ExitKitP.Z_to_le_bytes_bytes_le_to_ZP. Qed.
Lemma rw_cells_cb8 : forall (m : word -> option byte) a pre J post,
  rw_cells psegsS m a (pre ++ CB 8 J :: post) -> rw_cells psegsS m a (pre ++ C8 (Z_to_bv 64 (bytes_le_to_Z J)) :: post).
Proof.
  intros m a pre J post H. pose proof H as H0. destruct H0 as [[WF _] _].
  apply Cells.cells_wf_app in WF. destruct WF as [_ [LJ _]]. cbn in LJ.
  exact (rw_cells_mid m a pre [CB 8 J] [C8 (Z_to_bv 64 (bytes_le_to_Z J))] post H (conj I I)
           ltac:(cbn [Cells.cells_bytes Cells.cbytes]; rewrite rt_le8 by exact LJ; reflexivity) eq_refl).
Qed.
Lemma rw_cells_cb4 : forall (m : word -> option byte) a pre J post,
  rw_cells psegsS m a (pre ++ CB 4 J :: post) -> rw_cells psegsS m a (pre ++ C4 (Z_to_bv 64 (bytes_le_to_Z J)) :: post).
Proof.
  intros m a pre J post H. pose proof H as H0. destruct H0 as [[WF _] _].
  apply Cells.cells_wf_app in WF. destruct WF as [_ [LJ _]]. cbn in LJ.
  exact (rw_cells_mid m a pre [CB 4 J] [C4 (Z_to_bv 64 (bytes_le_to_Z J))] post H (conj I I)
           ltac:(cbn [Cells.cells_bytes Cells.cbytes]; rewrite rt_le4 by exact LJ; reflexivity) eq_refl).
Qed.
 
Lemma rw_cells_sizewant : forall (m : word -> option byte) a pre post,
  rw_cells psegsS m a (pre ++ C8 (Z_to_bv 64 35184372088832) :: post) ->
  rw_cells psegsS m a (pre ++ C4 (Z_to_bv 64 0) :: C4 (Z_to_bv 64 GZBUFSIZE) :: post).
Proof.
  intros m a pre post H.
  exact (rw_cells_mid m a pre [C8 (Z_to_bv 64 35184372088832)] [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 GZBUFSIZE)] post H
           (conj I (conj I I)) ltac:(apply bytes_eq_unsigned; vm_compute; reflexivity) eq_refl).
Qed.
 
Ltac lsplit k l :=
  lazymatch k with
  | O => constr:((@nil cell, l))
  | S ?k' => lazymatch l with
            | ?x :: ?l' => let r := lsplit k' l' in
                           lazymatch r with (?p, ?q) => constr:((x :: p, q)) end
            end
  end.
 
Ltac at_cell H k lem :=
  lazymatch type of H with rw_cells ?segs ?m ?a ?cs =>
    let r := lsplit k cs in
    lazymatch r with (?pre, _ :: ?post) =>
      let H' := fresh "HC" in
      pose proof (lem m a pre _ post ltac:(exact H)) as H'; clear H; rename H' into H; cbn [app] in H
    end
  end.
 
Ltac at_cell0 H k lem :=
  lazymatch type of H with rw_cells ?segs ?m ?a ?cs =>
    let r := lsplit k cs in
    lazymatch r with (?pre, _ :: ?post) =>
      let H' := fresh "HC" in
      pose proof (lem m a pre post ltac:(exact H)) as H'; clear H; rename H' into H; cbn [app] in H
    end
  end.
 
Ltac split_cb H k sizes :=
  lazymatch type of H with rw_cells ?segs ?m ?a ?cs =>
    let r := lsplit k cs in
    lazymatch r with (?pre, CB ?n ?j :: ?post) =>
      let H' := fresh "HS" in
      pose proof (rw_cells_split_CB segs m a pre n j post sizes ltac:(exact H) ltac:(reflexivity)) as H';
      clear H; rename H' into H; cbn [mk_CB_cells app] in H
    end
  end.

 
Lemma bv_eqb_s32_ne : forall x y, -2^31 <= x < 2^31 -> -2^31 <= y < 2^31 -> x <> y ->
  bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 y) = false.
Proof.
  intros x y Hx Hy Hn. unfold bv_eqb. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). apply Z.eqb_neq. intros E. apply Hn. Z.div_mod_to_equations. lia.
Qed.

 
Lemma dsys_sched : forall d s e, DState.d_sched32 (dsys d s e) = DState.d_sched32 d.
Proof. intros d s e. destruct d. reflexivity. Qed.
Lemma dsys_cfg : forall d s e, DState.d_cfg (dsys d s e) = DState.d_cfg d.
Proof. intros d s e. destruct d. reflexivity. Qed.
Lemma dsys_alloc : forall d s e, DState.d_alloc_n (dsys d s e) = DState.d_alloc_n d.
Proof. intros d s e. destruct d. reflexivity. Qed.
Lemma dsys_sys : forall d s e, DslZlibS.zt_sys (DState.d_t (dsys d s e)) = s.
Proof. intros d s e. destruct d. reflexivity. Qed.
Lemma dsys_errno : forall d s e, DslZlibS.zt_errno (DState.d_t (dsys d s e)) = e.
Proof. intros d s e. destruct d. reflexivity. Qed.

 
Lemma land_low32 : forall a b M, 0 <= M < 2^32 -> a mod 2^32 = b mod 2^32 -> Z.land a M = Z.land b M.
Proof.
  intros a b M HM E. apply Z.bits_inj'. intros i Hi. rewrite !Z.land_spec. destruct (Z.lt_ge_cases i 32) as [Hl|Hg].
  - rewrite <- (Z.mod_pow2_bits_low a 32 i Hl), <- (Z.mod_pow2_bits_low b 32 i Hl), E. reflexivity.
  - rewrite <- (Z.mod_small M (2^32)) by lia. rewrite Z.mod_pow2_bits_high by lia. rewrite !Bool.andb_false_r. reflexivity.
Qed.
Lemma int_of_mod : forall w, TrampSysStmt.int_of w mod 2^32 = bv_unsigned w mod 2^32.
Proof.
  intros w. unfold TrampSysStmt.int_of. destruct (bv_unsigned w mod 2 ^ 32 <? 2 ^ 31).
  - apply Z.mod_mod. lia.
  - rewrite <- (Z.mod_add _ 1 (2^32)) by lia.
    replace (bv_unsigned w mod 2 ^ 32 - 2 ^ 32 + 1 * 2 ^ 32) with (bv_unsigned w mod 2 ^ 32) by ring.
    apply Z.mod_mod. lia.
Qed.
Lemma land_int_of_lor : forall r k M, 0 <= M < 2^32 ->
  Z.land (TrampSysStmt.int_of (Z_to_bv 64 (Z.lor (Z.land r 18446744073709551615) k))) M = Z.land (Z.lor r k) M.
Proof.
  intros r k M HM. apply land_low32; [exact HM|]. rewrite int_of_mod, Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  apply Z.bits_inj'. intros i Hi. destruct (Z.lt_ge_cases i 32).
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.lor_spec, Z.land_spec.
    change 18446744073709551615 with (Z.ones 64). rewrite Z.ones_spec_low by lia. rewrite Bool.andb_true_r. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma fcntl_get_arg : forall s e fd cmd a b, cmd = SysState.F_GETFL \/ cmd = SysState.F_GETFD ->
  SysState.sys_fcntl s e fd cmd a = SysState.sys_fcntl s e fd cmd b.
Proof.
  intros s e fd cmd a b [-> | ->]; unfold SysState.sys_fcntl; destruct (SysState.tick s SysState.K_FCNTL) as [x s0];
    destruct (SysState.desc_of s0 fd); reflexivity.
Qed.
Lemma fcntl_setfl_or : forall s e fd r,
  SysState.sys_fcntl s e fd GzOpenM.F_SETFL (Z.lor r O_NONBLOCK)
  = SysState.sys_fcntl s e fd 4 (TrampSysStmt.int_of (Z_to_bv 64 (Z.lor (Z.land r 18446744073709551615) 2048))).
Proof.
  intros s e fd r. unfold SysState.sys_fcntl. destruct (SysState.tick s SysState.K_FCNTL) as [x s0].
  destruct (SysState.desc_of s0 fd); [| reflexivity].
  rewrite (land_int_of_lor r 2048 SysState.SETFL_BITS)
    by (split; [apply (proj1 (Z.leb_le _ _))| apply (proj1 (Z.ltb_lt _ _))]; vm_compute; reflexivity).
  reflexivity.
Qed.
Lemma fcntl_setfd_or : forall s e fd r,
  SysState.sys_fcntl s e fd GzOpenM.F_SETFD (Z.lor r GzOpenM.FD_CLOEXEC)
  = SysState.sys_fcntl s e fd 2 (TrampSysStmt.int_of (Z_to_bv 64 (Z.lor (Z.land r 18446744073709551615) 1))).
Proof.
  intros s e fd r. unfold SysState.sys_fcntl. destruct (SysState.tick s SysState.K_FCNTL) as [x s0].
  destruct (SysState.desc_of s0 fd); [| reflexivity].
  rewrite (land_int_of_lor r 1 SysState.FD_CLOEXEC)
    by (split; [apply (proj1 (Z.leb_le _ _))| apply (proj1 (Z.ltb_lt _ _))]; vm_compute; reflexivity).
  reflexivity.
Qed.

 
Lemma first_free_range : forall l k i, SysState.first_free l k = Some i -> k <= i < k + Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; intros k i H; cbn in H; [discriminate|].
  destruct (SysState.d_used x =? 0); [injection H as <-; cbn [length]; lia|].
  apply IH in H. cbn [length]. lia.
Qed.
Lemma sys_open_range : forall s e fl r e' s', SysState.sys_open s e fl = (r, e', s') -> r = -1 \/ 0 <= r < 2^31.
Proof.
  intros s e fl r e' s' H. unfold SysState.sys_open in H. destruct (SysState.tick s SysState.K_OPEN) as [en s0].
  repeat match type of H with context [if ?c then _ else _] => destruct c end;
    try (injection H as <- _ _; left; reflexivity).
  unfold SysState.open_commit in H.
  match type of H with context [SysState.first_free ?l 0] => destruct (SysState.first_free l 0) as [i|] eqn:FF end;
    cbn in H; injection H as <- _ _; [right| left; reflexivity].
  apply first_free_range in FF. rewrite firstn_length in FF. unfold SysState.FD_BASE, SysState.NFD in *. lia.
Qed.


 
Lemma dsys_blocks : forall d s e, DState.d_blocks (dsys d s e) = DState.d_blocks d.
Proof. intros d s e. destruct d. reflexivity. Qed.
 
Lemma zseq_nolog : forall {A B} (m1 : GH -> ZIface.SM ZHooksS.zgS A) (m2 : A -> GH -> ZIface.SM ZHooksS.zgS B)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z)
    (a2 : B) (t2 : Z) (s2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev) (st : PState) Q ms,
  m1 HK0 (ZHooksS.gs0 d) = Prog.MRet (a1, ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) ->
  (forall l, m2 a1 HK0 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
             = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))) ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 a1)
                  (ZliftSKitP.zexit (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) d)) st Q ms ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d)
    st Q ms.
Proof.
  intros A B m1 m2 d a1 t1 s1 e1 a2 t2 s2 e2 l2 st Q ms H1 H2 H3.
  apply (zseq m1 m2 d a1 t1 s1 e1 [] a2 t2 s2 e2 l2 st
           (fun r s ms' => r = (a1, ZliftSKitP.zexit (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) d)
                           /\ s = st /\ ms' = ms) Q ms H1 H2).
  - apply (GzWalkKitP.gzk_zlift_nolog raw_malloc raw_free psegsS A ZHooksD.G0 m1 d a1 _ st _ ms H1 eq_refl).
    apply evt_done. split; [reflexivity| split; reflexivity].
  - intros d1 s1' ms1 (E & -> & ->). inversion E; subst. exact H3.
Qed.

 
Definition fin_ok (g : gzmode) : Prop :=
  (gm_mode g = GZ_READ \/ gm_mode g = GZ_WRITE \/ gm_mode g = GZ_APPEND)
  /\ -2^31 <= gm_direct g < 2^31 /\ -2^31 <= gm_level g < 2^31 /\ -2^31 <= gm_strategy g < 2^31.
Lemma fin_okP : forall g gm, scan_ok g -> gz_mode_fin g = Some gm -> fin_ok gm.
Proof.
  intros g gm (HM & HD & HL & HS) H. unfold gz_mode_fin in H. unfold fin_ok.
  destruct (gm_mode g =? GZ_NONE) eqn:E0; [discriminate|].
  destruct (gm_mode g =? GZ_READ) eqn:E1.
  - destruct (gm_direct g =? 1); [discriminate|].
    apply Z.eqb_eq in E1.
    destruct (gm_direct g =? 0); injection H as <-; cbn [gm_mode gm_direct gm_level gm_strategy];
      unfold GZ_READ, GZ_WRITE, GZ_APPEND in *; lia.
  - destruct (gm_direct g =? -1); [discriminate|]. injection H as <-.
    apply Z.eqb_neq in E0, E1. unfold GZ_NONE, GZ_READ, GZ_WRITE, GZ_APPEND in *. lia.
Qed.

 
Lemma dsys_dsys : forall d s1 e1 s2 e2, dsys (dsys d s1 e1) s2 e2 = dsys d s2 e2.
Proof. intros d s1 e1 s2 e2. destruct d. reflexivity. Qed.
Lemma dsys_id : forall d, dsys d (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) = d.
Proof.
  intros d. destruct d. unfold dsys, ZliftSKitP.zexit. cbn. f_equal.
  match goal with t : DslZlibS.zt |- _ => destruct t end. reflexivity.
Qed.


Section GzOpenWalkP.
  Context {rc : runConstT}.
   
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> (word -> option byte) -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> (word -> option byte) -> (word -> option byte) -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : (word -> option byte) -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : (word -> option byte) -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : (word -> option byte) -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZOPEN_STACK_S : Z.
   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsS prelro0S.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsS rpresS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
   
  Hypothesis BMAP_IN0 : GzCallP.BMAP_IN bmapS.
   
  Hypothesis GZ_RHEAP_POS0 : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis GZ_AL16 : GzHeapRdLaws.GZ_RHEAP_AL16 RHEAP.
  

  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc psegsS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_RESTRICT : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis GZ_RCLIENT_FRESH : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
  

  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis GZ_RHEAP_DISJ : @GzCallP.GZ_RHEAP_DISJ RHEAP.
   
  Hypothesis GZ_RHEAP_TLS0 : GzCallP.GZ_RHEAP_TLS RHEAP RATPS.
  

  Hypothesis GZ_BMAP_KEEP0 : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_HEAD0 : GzBmapHead.GZ_BMAP_HEAD bmapS.
  

  Hypothesis GZ_RCLIENT_BLK0 : GzCstoreP.GZ_RCLIENT_BLK rclientS.
   
  Variables (TMALLOC_STACK_S FREE_STACK_S : Z).
  Hypothesis HDM : 0 <= TMALLOC_STACK_S /\ TMALLOC_STACK_S + 80 <= GZOPEN_STACK_S.
  Hypothesis HDF : 0 <= FREE_STACK_S /\ FREE_STACK_S + 80 <= GZOPEN_STACK_S.
  Hypothesis HMALLOC : @GzCalleeFS.malloc_spec_zS_stmtF rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S AddrPS.f_tramp_malloc TMALLOC_STACK_S.
  Hypothesis HFREE : @GzCalleeFS.free_spec_zS_stmtF rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S bmapS AddrPS.f_free FREE_STACK_S.
  

  Hypothesis HSTRLEN : strlen_spec_r2.strlen_spec_r2_stmt.
  Hypothesis GZ_RD8 : GzHeapRdLaws.GZ_RHEAP_RD_UPTO8 psegsS RHEAP.
  Hypothesis GZ_RHEAP_SSP0 : GzRheapSsp.GZ_RHEAP_SSP RHEAP.
  Hypothesis GZ_RHEAP_IMG0 : GzRheapApart.GZ_RHEAP_IMG AddrPS.img_lo AddrPS.img_hi RHEAP.
  Hypothesis HDSNP : 80 + snprintf_c_proof_r2.SNP_DEPTH <= GZOPEN_STACK_S.
   
  Hypothesis HOPEN : TrampSysStmt.tramp_sys_open_stmt psegsS SYS_B AddrPS.f_tramp_sys_open.
  Hypothesis HFCNTL : TrampSysStmt.tramp_sys_fcntl_stmt psegsS SYS_B AddrPS.f_tramp_sys_fcntl.
  Hypothesis HLSEEK : TrampSysStmt.tramp_sys_lseek_stmt psegsS SYS_B AddrPS.f_tramp_sys_lseek.
  Hypothesis GZ_RHEAP_TSYS0 : GzCallP.GZ_RHEAP_TSYS psegsS SYS_B RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS0 : GzCallP.GZ_RAUXV_TSYS psegsS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_SCHED_APART_TSYS0 : GzCallP.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE0 : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW0 : @GzCallP.GZ_TSYS_BELOW rc SYS_B RATPS.

  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Let TLSB := @GzOpenKitP.TLSB rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let cpre_lower := @GzOpenKitP.cpre_lower rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let magree_of_rpres := @GzOpenKitP.magree_of_rpres rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let keep_frame := @GzOpenKitP.keep_frame rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let frame_not_xsys := @GzOpenKitP.frame_not_xsys rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let inv_init := @GzOpenKitP.inv_init rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let inv_extend := @GzOpenKitP.inv_extend rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let cpost_weaken := @GzOpenKitP.cpost_weaken rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let cpost_hstore := @GzOpenKitP.cpost_hstore rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let cpost_hstore2 := @GzOpenKitP.cpost_hstore2 rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let cpost_fc := @GzOpenKitP.cpost_fc rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let fresh_apart := @GzOpenKitP.fresh_apart rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let kept_bytes := @GzOpenKitP.kept_bytes rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let mode_charP := @GzOpenKitP.mode_charP rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let bytes_at_munch1 := @GzOpenKitP.bytes_at_munch1 rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let mode_loopP := @GzOpenKitP.mode_loopP rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let mode_decideP := @GzOpenKitP.mode_decideP rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let GZ_RHEAP_TLS := @GzOpenKitP.GZ_RHEAP_TLS rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let pre_k := @GzOpenKitP.pre_k rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let cpost_drop_fresh := @GzOpenKitP.cpost_drop_fresh rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let keep_blk := @GzOpenKitP.keep_blk rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let tsys_pre := @GzOpenKitP.tsys_pre rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let tsys_post := @GzOpenKitP.tsys_post rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let tsys_outside_blk := @GzOpenKitP.tsys_outside_blk rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let tsys_outside_frame := @GzOpenKitP.tsys_outside_frame rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let fcntl_call := @GzOpenKitP.fcntl_call rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let lseek_call := @GzOpenKitP.lseek_call rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let open_call := @GzOpenKitP.open_call rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let free_tail := @GzOpenKitP.free_tail rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.

   
  Let OPEN_TAIL := @GzOpenTailP.open_tail rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.

  

  Lemma succ_end : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z) (path : list Z)
      (prog : GH -> ZIface.SM ZHooksS.zgS (option gzst)) (d1 d2 : DS) (st2 : PState)
      (dF : DS) (mF : mem) (fcF : bv 32) (FX : bvmap 5 word) (kS kP : block) (pa pb : Z) (gm : gzmode)
      (fd start : Z) (sF : SysState.sysS) (eF : Z) (J : list byte)
      (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 : list byte)
      (RA T0 T1 T2 S0' S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' S7' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    Forall (fun c => 0 < c < 256) path -> Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
    cpost sp tp LB LBL (fun _ => False) lo m st2 dF mF (kP :: kS :: LBL) fcF B ->
    lbl_relS (DState.d_blocks d1) (kS :: LBL) ->
    DState.d_blocks d1 = (Z.to_N (DState.d_alloc_n d), (blk_id kS, 248)) :: DState.d_blocks d ->
    DState.d_blocks d2
      = (Z.to_N (DState.d_alloc_n d + 1), (blk_id kP, Z.of_nat (length path) + 1)) :: DState.d_blocks d1 ->
    dF = dsys d2 sF eF ->
    prog HK0 (ZHooksS.gs0 d2)
      = Prog.MRet (Some (gz_opened (Z.to_N (DState.d_alloc_n d)) (Z.to_N (DState.d_alloc_n d + 1)) path gm fd start),
                   ZHooksS.mkGS (DState.d_alloc_n d2) (DState.d_sched32 d2) (DState.d_cfg d2) sF eF []) ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pb -> blk_size kP = Z.of_nat (length path) + 1 ->
    pb + (Z.of_nat (length path) + 1) <= pa \/ pa + 248 <= pb ->
    fin_ok gm -> -2^31 <= fd < 2^31 -> 0 <= start < 2^63 ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get FX k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    rw_cells psegsS mF (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsS mF pa (tail_out gm fd pb start j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16) ->
    rw_cells psegsS mF pb [CB (length path + 1) (zbytes (path ++ [0]))] ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 prog d2) st2
      (GzOpenS.gz_open_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0' S1' (Z_to_bv 64 pa) A1 A2 A3 A4 A5 A6 A7 S2' S3'
               S4' S5' S6' S7' s8 s9 s10 s11 T3 T4 T5 T6)
          FX (Z_to_bv 64 (AddrPS.f_gz_open + 612)) fcF None mF (seg_rom psegsS)).
  Proof using All.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path prog d1 d2 st2 dF mF fcF FX
      kS kP pa pb gm fd start sF eF J j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
      RA T0 T1 T2 S0' S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' S7' T3 T4 T5 T6
      CP PF PL INV LR1 EB1 EB2 EDF RUN AkS SkS AkP SkP PAD FOK HFD HST FXF FR CS PS.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & _ & HT164) & _ & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    apply (GzWalkKitP.gzk_zlift_nolog raw_malloc raw_free psegsS _ ZHooksD.G0 prog d2 _ _ st2 _ _ RUN eq_refl).
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done.
    unfold GzOpenS.gz_open_post. cbv beta iota.
    change (GzWalkKitP.ZK.zexit _ d2) with (dsys d2 sF eF). rewrite <- EDF.
    exists T0, T1, T2, A1, A2, A3, A4, A5, A6, A7, T3, T4, T5, T6, mF, (kP :: kS :: LBL), pa, FX, fcF.
    split; [reflexivity|].
    split; [exact INV|].
    assert (BF : DState.d_blocks dF = DState.d_blocks d2) by (rewrite EDF; destruct d2; reflexivity).
    assert (SP : Z.to_N (DState.d_alloc_n d) <> Z.to_N (DState.d_alloc_n d + 1)).
    { intros E. apply (f_equal Z.of_N) in E. rewrite !Z2N.id in E by lia. lia. }
    split.
    { intros x e H. left. rewrite BF, EB2, EB1.
      assert (NS : x <> Z.to_N (DState.d_alloc_n d)) by exact (fresh_id _ _ x e (proj1 HIDS) HAN H).
      assert (NP : x <> Z.to_N (DState.d_alloc_n d + 1)).
      { apply (fresh_id (DState.d_blocks d) (DState.d_alloc_n d + 1) x e); [| lia| exact H].
        eapply Forall_impl; [| exact (proj1 HIDS)]. intros y Hy. cbn in Hy |- *. lia. }
      rewrite (blk_lookup_cons_ne _ _ _ _ NP), (blk_lookup_cons_ne _ _ _ _ NS). exact H. }
    split; [intros x e k _ _ H; right; right; exact (BMAP_IN0 _ _ _ _ H)|].
    split; [| exact FXF].
    pose proof INV as INV'. destruct INV' as ((MIF & STF & RXF & RHF & LRF & _) & _).
    assert (ND : List.NoDup (map blk_id (kP :: kS :: LBL))).
    { pose proof (GZ_RHEAP_NODUP _ _ _ RHF) as N0. rewrite map_app in N0. exact (nodup_app_r' _ _ N0). }
    set (L := bmapS (DState.d_blocks dF) (kP :: kS :: LBL)).
    assert (LP : L (Z.to_N (DState.d_alloc_n d + 1)) = Some kP) by (unfold L; rewrite BF, EB2; apply GZ_BMAP_HEAD0).
    assert (LS : L (Z.to_N (DState.d_alloc_n d)) = Some kS).
    { unfold L. apply (GZ_BMAP_KEEP0 (DState.d_blocks d1) (kS :: LBL) _ _ _ kS LR1 LRF ND).
      - rewrite EB1. apply GZ_BMAP_HEAD0.
      - rewrite BF, EB2. apply blk_lookup_cons_ne. exact SP.
      - right; left; reflexivity. }
    clearbody L.
    pose proof CS as CSW. destruct CSW as [[WFC _] _]. unfold tail_out in WFC. cbv zeta in WFC.
    destruct FOK as (FM & FD & FL & FS).
    unfold gz_opened. unfold tail_out in CS. cbv zeta in CS.
    revert CS WFC. destruct (gm_mode gm =? GZ_READ) eqn:RD; intros CS WFC; cbn [cells_wf cell_wf] in WFC;
      decompose [and] WFC; clear WFC.
    -  
      split_cb CS 1%nat [4%nat; 8%nat]. at_cell CS 2%nat rw_cells_cb8.
      split_cb CS 9%nat [8%nat; 8%nat]. at_cell CS 9%nat rw_cells_cb8. at_cell CS 10%nat rw_cells_cb8.
      at_cell CS 20%nat rw_cells_cb4. at_cell CS 21%nat rw_cells_cb4. at_cell CS 26%nat rw_cells_cb8.
      split_cb CS 28%nat [12%nat; 8%nat; 4%nat; 76%nat]. at_cell CS 29%nat rw_cells_cb8. at_cell CS 30%nat rw_cells_cb4.
      split; [|split].
      + exists pb, 0, (bytes_le_to_Z (firstn 8 j3)), (bytes_le_to_Z (firstn 8 (skipn 8 j3))),
          (bytes_le_to_Z (firstn 8 (skipn 4 j1))), 0, 0, 0, 0, (bytes_le_to_Z j10), (bytes_le_to_Z j11),
          (bytes_le_to_Z j14), (bytes_le_to_Z (firstn 8 (skipn 12 j16))),
          (bytes_le_to_Z (firstn 4 (skipn 8 (skipn 12 j16)))), (firstn 4 j1), j13, (firstn 12 j16),
          (firstn 76 (skipn 4 (skipn 8 (skipn 12 j16)))).
        split; [exists kS; split; [exact LS| split; [exact AkS| lia]]|].
        split; [exact CS|].
        split; [rewrite firstn_length; match goal with H : length j1 = _ |- _ => rewrite H end; reflexivity|].
        split; [match goal with H : length j13 = _ |- _ => exact H end|].
        split; [rewrite firstn_length; match goal with H : length j16 = _ |- _ => rewrite H end; reflexivity|].
        split; [rewrite firstn_length, !skipn_length; match goal with H : length j16 = _ |- _ => rewrite H end; reflexivity|].
        split.
        { unfold gz_ranges, gz_u32, gz_s32, gz_s64, gz_bytes_ok, gz_posbound, GZ_OFF_MAX.
          cbn [gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past
               gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_path gz_msg gz_in gz_out].
          unfold GZ_READ, GZ_WRITE, GZBUFSIZE, LOOK, ZIface.Z_OK.
          repeat split; first [clear - FD FL FS HFD HST; lia | exact PF | idtac]. }
        split.
        { split; [exists kP; split; [exact LP| split; [exact AkP| cbn [gz_path]; lia]]|].
          split; [cbn [gz_path]; exact PS|].
          split; [reflexivity|].
          split; [intros HB0; cbn in HB0; discriminate HB0| exact I]. }
        split; [intros _; split; reflexivity|].
        split; [left; reflexivity|].
        intros b k Hb Hk. cbn in Hb. destruct Hb as [<-|[]]. rewrite LP in Hk. injection Hk as <-.
        rewrite AkP, SkP. lia.
      + cbn [gz_blks gz_self gz_path_blk gz_in gz_out gz_msg gz_strm gz_strm_blks app].
        split; [apply NoDup_ListNoDup; constructor; [intros [E|[]]; exact (SP (eq_sym E))| constructor; [intros []| constructor]]|].
        split.
        * intros b [<-|[<-|[]]]; [exists kS; split; [exact LS| right; left; reflexivity]|
                                   exists kP; split; [exact LP| left; reflexivity]].
        * assert (NI : blk_id kS <> blk_id kP).
          { intros E. apply NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI. left. exact E. }
          intros b1 b2 k1 k2 Hb1 Hb2 HL1 HL2 Hid.
          destruct Hb1 as [<-|[<-|[]]]; destruct Hb2 as [<-|[<-|[]]]; try reflexivity; exfalso.
          -- rewrite LS in HL1. rewrite LP in HL2. injection HL1 as <-. injection HL2 as <-. exact (NI Hid).
          -- rewrite LP in HL1. rewrite LS in HL2. injection HL1 as <-. injection HL2 as <-. exact (NI (eq_sym Hid)).
      + unfold GzPathS.gz_path_ok. cbn [gz_path]. exact PL.
    -  
      split_cb CS 1%nat [4%nat; 8%nat]. at_cell CS 2%nat rw_cells_cb8.
      split_cb CS 9%nat [8%nat; 8%nat]. at_cell CS 9%nat rw_cells_cb8. at_cell CS 10%nat rw_cells_cb8.
      at_cell CS 12%nat rw_cells_cb4. at_cell CS 13%nat rw_cells_cb4. at_cell CS 15%nat rw_cells_cb8.
      at_cell CS 16%nat rw_cells_cb4. at_cell CS 26%nat rw_cells_cb8.
      split_cb CS 28%nat [12%nat; 8%nat; 4%nat; 76%nat]. at_cell CS 29%nat rw_cells_cb8. at_cell CS 30%nat rw_cells_cb4.
      split; [|split].
      + exists pb, 0, (bytes_le_to_Z (firstn 8 j3)), (bytes_le_to_Z (firstn 8 (skipn 8 j3))),
          (bytes_le_to_Z (firstn 8 (skipn 4 j1))), (bytes_le_to_Z j7), (bytes_le_to_Z j4), (bytes_le_to_Z j5),
          (bytes_le_to_Z j8), 0, 0,
          (bytes_le_to_Z j14), (bytes_le_to_Z (firstn 8 (skipn 12 j16))),
          (bytes_le_to_Z (firstn 4 (skipn 8 (skipn 12 j16)))), (firstn 4 j1), j13, (firstn 12 j16),
          (firstn 76 (skipn 4 (skipn 8 (skipn 12 j16)))).
        split; [exists kS; split; [exact LS| split; [exact AkS| lia]]|].
        split; [exact CS|].
        split; [rewrite firstn_length; match goal with H : length j1 = _ |- _ => rewrite H end; reflexivity|].
        split; [match goal with H : length j13 = _ |- _ => exact H end|].
        split; [rewrite firstn_length; match goal with H : length j16 = _ |- _ => rewrite H end; reflexivity|].
        split; [rewrite firstn_length, !skipn_length; match goal with H : length j16 = _ |- _ => rewrite H end; reflexivity|].
        split.
        { unfold gz_ranges, gz_u32, gz_s32, gz_s64, gz_bytes_ok, gz_posbound, GZ_OFF_MAX.
          cbn [gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past
               gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_path gz_msg gz_in gz_out].
          unfold GZ_READ, GZ_WRITE, GZBUFSIZE, LOOK, ZIface.Z_OK.
          repeat split; first [clear - FD FL FS HFD HST; lia | exact PF | idtac]. }
        split.
        { split; [exists kP; split; [exact LP| split; [exact AkP| cbn [gz_path]; lia]]|].
          split; [cbn [gz_path]; exact PS|].
          split; [reflexivity|].
          split; [intros HB0; cbn in HB0; discriminate HB0| exact I]. }
        split; [intros _; split; reflexivity|].
        split; [right; reflexivity|].
        intros b k Hb Hk. cbn in Hb. destruct Hb as [<-|[]]. rewrite LP in Hk. injection Hk as <-.
        rewrite AkP, SkP. lia.
      + cbn [gz_blks gz_self gz_path_blk gz_in gz_out gz_msg gz_strm gz_strm_blks app].
        split; [apply NoDup_ListNoDup; constructor; [intros [E|[]]; exact (SP (eq_sym E))| constructor; [intros []| constructor]]|].
        split.
        * intros b [<-|[<-|[]]]; [exists kS; split; [exact LS| right; left; reflexivity]|
                                   exists kP; split; [exact LP| left; reflexivity]].
        * assert (NI : blk_id kS <> blk_id kP).
          { intros E. apply NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI. left. exact E. }
          intros b1 b2 k1 k2 Hb1 Hb2 HL1 HL2 Hid.
          destruct Hb1 as [<-|[<-|[]]]; destruct Hb2 as [<-|[<-|[]]]; try reflexivity; exfalso.
          -- rewrite LS in HL1. rewrite LP in HL2. injection HL1 as <-. injection HL2 as <-. exact (NI Hid).
          -- rewrite LP in HL1. rewrite LS in HL2. injection HL1 as <-. injection HL2 as <-. exact (NI (eq_sym Hid)).
      + unfold GzPathS.gz_path_ok. cbn [gz_path]. exact PL.
  Qed.

  

  Lemma join_end : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z) (path : list Z)
      (prog : GH -> ZIface.SM ZHooksS.zgS (option gzst)) (d1 d2 : DS) (st2 : PState)
      (mX : mem) (fcX : bv 32) (FX : bvmap 5 word) (kS kP : block) (pa pb : Z) (gm : gzmode) (fd : Z)
      (sX : SysState.sysS) (eX : Z) (J : list byte)
      (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 : list byte)
      (RA T0 T1 T2 S0 S1 A2 A3 A4 A5 A6 A7 S3 S4 S5 S7 T3 T4 T5 T6 : word),
    rw_cells psegsS mX pa (tail_in gm fd pb j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16) ->
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    Forall (fun c => 0 < c < 256) path -> Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
    cpost sp tp LB LBL (fun _ => False) lo m st2 (dsys d2 sX eX) mX (kP :: kS :: LBL) fcX B ->
    lbl_relS (DState.d_blocks d1) (kS :: LBL) ->
    DState.d_blocks d1 = (Z.to_N (DState.d_alloc_n d), (blk_id kS, 248)) :: DState.d_blocks d ->
    DState.d_blocks d2
      = (Z.to_N (DState.d_alloc_n d + 1), (blk_id kP, Z.of_nat (length path) + 1)) :: DState.d_blocks d1 ->
    DState.d_sched32 d2 = DState.d_sched32 d -> DState.d_cfg d2 = DState.d_cfg d ->
    DState.d_alloc_n d2 = DState.d_alloc_n d + 2 ->
    (forall (res : option gzst) (sF : SysState.sysS) (eF : Z),
       (forall t sc cf lg, GzOpenM.gz_open_tail HK0 (Z.to_N (DState.d_alloc_n d)) (Z.to_N (DState.d_alloc_n d + 1)) path gm
                             fd (ZHooksS.mkGS t sc cf sX eX lg) = Prog.MRet (res, ZHooksS.mkGS t sc cf sF eF lg)) ->
       prog HK0 (ZHooksS.gs0 d2)
         = Prog.MRet (res, ZHooksS.mkGS (DState.d_alloc_n d2) (DState.d_sched32 d2) (DState.d_cfg d2) sF eF [])) ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pb -> blk_size kP = Z.of_nat (length path) + 1 ->
    In kS (LB ++ kP :: kS :: LBL) -> In kP (LB ++ kP :: kS :: LBL) ->
    (forall a, pa <= a < pa + 248 -> GzCallP.gz_in_blks (kP :: kS :: LBL) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    0 < pa -> pa + 248 <= bv_unsigned sp + -80 -> 0 < pb -> pb + (Z.of_nat (length path) + 1) <= bv_unsigned sp + -80 ->
    pb + (Z.of_nat (length path) + 1) <= pa \/ pa + 248 <= pb ->
    fin_ok gm -> -2^31 <= fd < 2^31 ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get FX k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    rw_cells psegsS mX (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsS mX pb [CB (length path + 1) (zbytes (path ++ [0]))] ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 prog d2) st2
      (GzOpenS.gz_open_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0 S1 (Z_to_bv 64 pa) (Z_to_bv 64 fd) A2 A3 A4 A5
               A6 A7 (Z_to_bv 64 31153) S3 S4 S5 (Z_to_bv 64 pa) S7 s8 s9 s10 s11 T3 T4 T5 T6)
          FX (Z_to_bv 64 (AddrPS.f_gz_open + 740)) fcX None mX (seg_rom psegsS)).
  Proof using All.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path prog d1 d2 st2 mX fcX FX
      kS kP pa pb gm fd sX eX J j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
      RA T0 T1 T2 S0 S1 A2 A3 A4 A5 A6 A7 S3 S4 S5 S7 T3 T4 T5 T6
      CS CP PF PL INV LR1 EB1 EB2 EDS2 EDC2 A2d PRE AkS SkS AkP SkP IkS IkP WKS PA0 PAF PB0 PBF PAD FOK HFD FXF FR PS.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & _ & HT164) & _ & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof CS as CSW. destruct CSW as [[WFC _] _]. unfold tail_in in WFC. cbn [cells_wf cell_wf] in WFC.
    decompose [and] WFC. clear WFC.
    assert (AX : DState.d_alloc_n (dsys d2 sX eX) = DState.d_alloc_n d2) by (destruct d2; reflexivity).
    to_evtP.
    eapply (OPEN_TAIL _ m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B st2 (dsys d2 sX eX) mX
              (kP :: kS :: LBL) fcX FX RA T0 T1 T2 S0 S1 A2 A3 A4 A5 A6 A7 S3 S4 S5 S7 s8 s9 s10 s11 T3 T4 T5 T6 gm fd pa pb
              (Z.to_N (DState.d_alloc_n d)) (Z.to_N (DState.d_alloc_n d + 1)) path J
              [CB (length path + 1) (zbytes (path ++ [0]))]
              j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 CP INV).
    all: try assumption.
    all: try (rewrite AX; unfold GzOpenS.GZOPEN_TICKS in HAT; lia).
    all: try (destruct FOK as (FM & _); exact FM).
    all: try (cbn [cells_size csize]; lia).
    all: try (intros a Ha; cbn [cells_size csize] in Ha;
              first [exists kS; split; [exact IkS| rewrite AkS, SkS; lia]
                    | exists kP; split; [exact IkP| rewrite AkP, SkP; lia]]).
    - intros dY m' s' e' start ra' t0 t1 t2 s0' a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HDY HRUN HST INVY FRY CSY PSY.
      apply evt_done.
      assert (EDY : dY = dsys d2 s' e').
      { destruct HDY as [(-> & -> & ->)| ->]; [destruct d2; reflexivity| apply dsys_dsys]. }
      eapply (succ_end ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path prog d1 d2 st2 dY
                m' fcX FX kS kP pa pb gm fd start s' e' J j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16);
        try eassumption.
      apply PRE. exact HRUN.
  Qed.

  

  Lemma free_tail2 : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (LBLX : list block) (fcX : bv 32) (FX : bvmap 5 word) (kS : block) (pa : Z)
      (J : list byte)
      (RA T0 T1 T2 S0' S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' S7' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX LBLX fcX B ->
    In kS LBLX -> bmapS (DState.d_blocks dX) LBLX (Z.to_N (DState.d_alloc_n d)) = Some kS ->
    ZHooksD.blk_lookup (Z.to_N (DState.d_alloc_n d)) (DState.d_blocks dX) <> None ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> ZHooksD.blk_lookup x (DState.d_blocks dX) = Some e) ->
    (forall x e k, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> bmapS (DState.d_blocks d) LBL x = Some k ->
       bmapS (DState.d_blocks dX) LBLX x = Some k) ->
    (forall a, pa <= a < pa + 248 -> ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    blk_addr kS = pa -> blk_size kS = 248 ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get FX k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    rw_cells psegsS mX (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (DState.d_alloc_n d))) (fun _ => ZIface.sret None)) dX)
      stX
      (GzOpenS.gz_open_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0' S1' (Z_to_bv 64 pa) A1 A2 A3 A4 A5 A6 A7 S2' S3' S4'
               S5' S6' S7' s8 s9 s10 s11 T3 T4 T5 T6)
          FX (Z_to_bv 64 (AddrPS.f_gz_open + 604)) fcX None mX (seg_rom psegsS)).
  Proof using All.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX LBLX fcX FX kS pa J
      RA T0 T1 T2 S0' S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' S7' T3 T4 T5 T6 CP INV IKS BH LKS KEEPB KEEPL FRESH
      EDS EDC EDA EDT AkS SkS FXF FR.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof INV as INV'. destruct INV' as ((MIX & STX & _ & RHX & LRX & _) & _).
    set (self := Z.to_N (DState.d_alloc_n d)) in *.
    assert (IkS : In kS (LB ++ LBLX)) by (apply in_or_app; right; exact IKS).
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkS) as (PS0 & _ & PSB). rewrite AkS, SkS in PSB. rewrite AkS in PS0.
    assert (IL : GzCloseCalleeS.ids_listed bmapS dX LBLX [self]).
    { split; [constructor; [intros Hn; inversion Hn| constructor]|].
      intros b [<-|[]]. split; [exact LKS|]. exists kS. split; [exact BH| exact IKS]. }
    assert (USP : bv_unsigned sp + -80 = bv_unsigned sp - 80) by lia.
    assert (DP80 : 80 <= GZOPEN_STACK_S) by lia.
    destruct (Frame.stk_split psegsS mX lo (bv_unsigned sp - 80) (bv_unsigned sp) STX ltac:(lia)) as [STK _].
     
    to_evtP. pcv. zstep. apply evt_done.
    eapply zseq with (l2 := []).
    { reflexivity. }
    { intros l. cbn. reflexivity. }
    { eapply HFREE with (LB := LB) (LBL := LBLX) (lo := lo) (B := B) (b := self) (k := kS).
      - exact IL.
      - exact BH.
      - rewrite unsigned_lit by lia. symmetry. exact AkS.
      - rewrite USP.
        eapply (pre_k FREE_STACK_S 0 m st d LB LBL ra _ sp tp fc lo B _ stX dX mX LBLX fcX);
          [exact (proj1 HDF)| exact (proj2 HDF)| exact CP| exact INV| intros a []| exact EDS| exact EDC| exact EDA| lia|
           exact STK| rewrite unsigned_lit by lia; reflexivity]. }
    intros d' st' ms' ((t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b
                        & F' & fc' & m' & LBL' & E' & CP2 & FP2 & _) & FRG).
    subst ms'. cbn in FRG.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite USP in CP2, FR.
    assert (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 80)) = bv_unsigned sp - 80) by (rewrite unsigned_lit by lia; reflexivity).
     
    assert (WK : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) LBLX) [self] a -> pa <= a < pa + 248).
    { intros a (b & k & [<-|[]] & Lk & Hk). rewrite BH in Lk. injection Lk as <-. rewrite AkS, SkS in Hk. exact Hk. }
    assert (FR2 : rw_cells psegsS m' (bv_unsigned sp - 80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP2 USP'); [| exact FR]. intros a Ha. cbn [cells_size csize] in Ha.
      split; [intros Hw; pose proof (WK a Hw); lia| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP80 CP a ltac:(lia))]. }
    assert (STK2 : stk psegsS m' (bv_unsigned sp - 80) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsS m' _ _ FR2) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 80 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))))) with (bv_unsigned sp)
        in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP80 CP INV (fun a H => False_ind _ H)
                  (fun i _ H => H) EDS EDC EDA ltac:(lia) CP2 STK2) as INV2.
    assert (WC : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) LBLX) [self] a ->
                   ~ rclientS (LB ++ LBL) (bv_unsigned sp) a).
    { intros a Hw Hc. pose proof (WK a Hw) as Ha.
      assert (Hka : blk_addr kS <= a < blk_addr kS + blk_size kS) by (rewrite AkS, SkS; lia).
      exact (GZ_RCLIENT_FRESH stX (LB ++ LBL) (LB ++ LBLX) mX (bv_unsigned sp) a RHX
               (ex_intro _ kS (conj (in_or_app _ _ _ (or_intror IKS)) Hka)) (FRESH a Ha) ltac:(lia) Hc). }
    assert (WB : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) LBLX) [self] a ->
                   ~ GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Hw. exact (FRESH a (WK a Hw)). }
    pose proof (cpost_drop_fresh _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ _ INV2 WC WB) as INV3.
    rewrite <- USP in FR2.
    to_evtP.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done.
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS (option gzst) ZHooksD.G0 None d' st' _ _)).
    apply evt_done.
     
    unfold GzOpenS.gz_open_post. cbv beta iota.
    exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, m', LBL', 0, F', fc'.
    split; [reflexivity|].
    split; [exact INV3|].
    destruct FP2 as (FPa & FPb & FPc & FPd).
    destruct HIDS as (HIDF & _).
    split.
    { intros x e Hx. left. pose proof (fresh_id _ _ _ _ HIDF HAN Hx) as Nx. rewrite FPb. cbn [existsb].
      rewrite (proj2 (N.eqb_neq x self) Nx). cbn [orb]. exact (KEEPB x e Hx). }
    split.
    { intros x e k Hx _ Hb. pose proof (fresh_id _ _ _ _ HIDF HAN Hx) as Nx.
      apply (BMAP_IN0 (DState.d_blocks d') LBL' x k). apply FPd.
      - intros [E|[]]. exact (Nx (eq_sym E)).
      - exact (KEEPL x e k Hx Hb). }
    split; [reflexivity|].
    intros k Hk. rewrite FRG. exact (FXF k Hk).
  Qed.

  

  Lemma free_path : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z)
      (d1 : DS) (stX : PState) (dX : DS) (mX : mem) (fcX : bv 32) (FX : bvmap 5 word) (kS kP : block) (pa pb n : Z)
      (J : list byte) (RA T0 T1 T2 S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' S7' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX (kP :: kS :: LBL) fcX B ->
    lbl_relS (DState.d_blocks d1) (kS :: LBL) ->
    DState.d_blocks d1 = (Z.to_N (DState.d_alloc_n d), (blk_id kS, 248)) :: DState.d_blocks d ->
    DState.d_blocks dX = (Z.to_N (DState.d_alloc_n d + 1), (blk_id kP, n)) :: DState.d_blocks d1 ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pb -> blk_size kP = n ->
    (forall a, pa <= a < pa + 248 -> ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get FX k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    rw_cells psegsS mX (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (DState.d_alloc_n d + 1)))
                                  (fun _ => ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (DState.d_alloc_n d)))
                                              (fun _ => ZIface.sret None))) dX)
      stX
      (GzOpenS.gz_open_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 (Z_to_bv 64 pa) S1' (Z_to_bv 64 pb) A1 A2 A3 A4 A5 A6
               A7 S2' S3' S4' S5' S6' S7' s8 s9 s10 s11 T3 T4 T5 T6)
          FX (Z_to_bv 64 (AddrPS.f_gz_open + 1000)) fcX None mX (seg_rom psegsS)).
  Proof using All.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B d1 stX dX mX fcX FX kS kP pa pb n J
      RA T0 T1 T2 S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' S7' T3 T4 T5 T6 CP INV LR1 EB1 EBX EDS EDC EDA EDT
      AkS SkS AkP SkP FRESH FXF FR.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof INV as INV'. destruct INV' as ((MIX & STX & _ & RHX & LRX & _) & _).
    set (self := Z.to_N (DState.d_alloc_n d)) in *.
    set (pblk := Z.to_N (DState.d_alloc_n d + 1)) in *.
    assert (SP : self <> pblk).
    { unfold self, pblk. intros E. apply (f_equal Z.of_N) in E. rewrite !Z2N.id in E by lia. lia. }
    assert (ND : List.NoDup (map blk_id (kP :: kS :: LBL))).
    { pose proof (GZ_RHEAP_NODUP _ _ _ RHX) as N0. rewrite map_app in N0. exact (nodup_app_r' _ _ N0). }
    assert (NE : blk_id kP <> blk_id kS).
    { intros E. pose proof ND as ND'. apply NoDup_cons_iff in ND'. destruct ND' as [NI _]. apply NI. left. exact (eq_sym E). }
    assert (BHP : bmapS (DState.d_blocks dX) (kP :: kS :: LBL) pblk = Some kP) by (rewrite EBX; apply GZ_BMAP_HEAD0).
    assert (BHS : bmapS (DState.d_blocks dX) (kP :: kS :: LBL) self = Some kS).
    { apply (GZ_BMAP_KEEP0 (DState.d_blocks d1) (kS :: LBL) _ _ _ kS LR1 LRX ND).
      - rewrite EB1. apply GZ_BMAP_HEAD0.
      - rewrite EBX. apply blk_lookup_cons_ne. exact SP.
      - right; left; reflexivity. }
    assert (IkP : In kP (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; left; reflexivity).
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkP) as (PB0 & PBS & PBB). rewrite AkP, SkP in PBB. rewrite AkP in PB0.
    assert (IL : GzCloseCalleeS.ids_listed bmapS dX (kP :: kS :: LBL) [pblk]).
    { split; [constructor; [intros Hn; inversion Hn| constructor]|].
      intros b [<-|[]]. split.
      - rewrite EBX. cbn. rewrite N.eqb_refl. discriminate.
      - exists kP. split; [exact BHP| left; reflexivity]. }
    assert (USP : bv_unsigned sp + -80 = bv_unsigned sp - 80) by lia.
    assert (DP80 : 80 <= GZOPEN_STACK_S) by lia.
    destruct (Frame.stk_split psegsS mX lo (bv_unsigned sp - 80) (bv_unsigned sp) STX ltac:(lia)) as [STK _].
     
    to_evtP. pcv. zstep. apply evt_done.
    eapply zseq with (l2 := [ZHooksD.ZF self]).
    { reflexivity. }
    { intros l. cbn. reflexivity. }
    { eapply HFREE with (LB := LB) (LBL := kP :: kS :: LBL) (lo := lo) (B := B) (b := pblk) (k := kP).
      - exact IL.
      - exact BHP.
      - rewrite unsigned_lit by lia. symmetry. exact AkP.
      - rewrite USP.
        eapply (pre_k FREE_STACK_S 0 m st d LB LBL ra _ sp tp fc lo B _ stX dX mX (kP :: kS :: LBL) fcX);
          [exact (proj1 HDF)| exact (proj2 HDF)| exact CP| exact INV| intros a []| exact EDS| exact EDC| exact EDA| lia|
           exact STK| rewrite unsigned_lit by lia; reflexivity]. }
    intros d' st' ms' ((t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b
                        & F' & fc' & m' & LBL' & E' & CP2 & FP2 & _) & FRG).
    subst ms'. cbn in FRG.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite USP in CP2, FR.
    assert (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 80)) = bv_unsigned sp - 80) by (rewrite unsigned_lit by lia; reflexivity).
     
    assert (WK : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) (kP :: kS :: LBL)) [pblk] a -> pb <= a < pb + n).
    { intros a (b & k & [<-|[]] & Lk & Hk). rewrite BHP in Lk. injection Lk as <-. rewrite AkP, SkP in Hk. exact Hk. }
    assert (FR2 : rw_cells psegsS m' (bv_unsigned sp - 80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP2 USP'); [| exact FR]. intros a Ha. cbn [cells_size csize] in Ha.
      split; [intros Hw; pose proof (WK a Hw); lia| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP80 CP a ltac:(lia))]. }
    assert (STK2 : stk psegsS m' (bv_unsigned sp - 80) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsS m' _ _ FR2) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 80 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))))) with (bv_unsigned sp)
        in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP80 CP INV (fun a H => False_ind _ H)
                  (fun i _ H => H) EDS EDC EDA ltac:(lia) CP2 STK2) as INV2.
    assert (WB : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) (kP :: kS :: LBL)) [pblk] a ->
                   ~ GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Hw Hin. pose proof (WK a Hw) as Ha.
      destruct (fresh_apart _ _ _ _ _ a RHX ltac:(rewrite AkP, SkP; lia)) as [_ Hn]. apply Hn.
      destruct Hin as (k & Hk & Hka). exists k. split; [| exact Hka].
      apply in_app_or in Hk. apply in_or_app. destruct Hk as [Hk|Hk]; [left; exact Hk| right; right; exact Hk]. }
    assert (WC : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) (kP :: kS :: LBL)) [pblk] a ->
                   ~ rclientS (LB ++ LBL) (bv_unsigned sp) a).
    { intros a Hw Hc. pose proof (WK a Hw) as Ha.
      assert (Hka : blk_addr kP <= a < blk_addr kP + blk_size kP) by (rewrite AkP, SkP; lia).
      exact (GZ_RCLIENT_FRESH stX (LB ++ LBL) (LB ++ kP :: kS :: LBL) mX (bv_unsigned sp) a RHX
               (ex_intro _ kP (conj IkP Hka)) (WB a Hw) ltac:(lia) Hc). }
    pose proof (cpost_drop_fresh _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ _ INV2 WC WB) as INV3.
    rewrite <- USP in FR2.
    destruct FP2 as (FPa & FPb & FPc & FPd).
    destruct HIDS as (HIDF & _).
     
    to_evtP. zstep. zstep. apply evt_done.
    assert (Nself : ~ In self [pblk]) by (intros [E|[]]; exact (SP (eq_sym E))).
    assert (D'S : DState.d_sched32 d' = DState.d_sched32 d) by (rewrite FPa; cbn; exact EDS).
    assert (D'C : DState.d_cfg d' = DState.d_cfg d) by (rewrite FPa; cbn; exact EDC).
    assert (D'A : DState.d_alloc_n d' = DState.d_alloc_n dX) by (rewrite FPa; reflexivity).
    eapply (free_tail2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B st' d' m' LBL' fc' F' kS pa J);
      [exact CP| exact INV3| | | | | | exact FRESH| exact D'S| exact D'C| rewrite D'A; exact EDA| rewrite D'A; exact EDT|
       exact AkS| exact SkS| | exact FR2].
    - apply FPc; [right; left; reflexivity|]. intros b [<-|[]] E. rewrite BHP in E. injection E as E. exact (NE (f_equal blk_id E)).
    - exact (FPd self kS Nself BHS).
    - rewrite FPb. cbn [existsb]. rewrite (proj2 (N.eqb_neq self pblk) SP). cbn [orb].
      rewrite EBX, (blk_lookup_cons_ne _ _ _ _ SP), EB1. cbn. rewrite N.eqb_refl. discriminate.
    - intros x e Hx.
      pose proof (fresh_id _ _ _ _ HIDF HAN Hx) as Nx.
      assert (Nxp : x <> pblk).
      { apply (fresh_id (DState.d_blocks d) (DState.d_alloc_n d + 1) x e); [| lia| exact Hx].
        eapply Forall_impl; [| exact HIDF]. intros y Hy. cbn in Hy |- *. lia. }
      rewrite FPb. cbn [existsb]. rewrite (proj2 (N.eqb_neq x pblk) Nxp). cbn [orb].
      rewrite EBX, (blk_lookup_cons_ne _ _ _ _ Nxp), EB1, (blk_lookup_cons_ne _ _ _ _ Nx). exact Hx.
    - intros x e k Hx Hb.
      pose proof (fresh_id _ _ _ _ HIDF HAN Hx) as Nx.
      assert (Nxp : x <> pblk).
      { apply (fresh_id (DState.d_blocks d) (DState.d_alloc_n d + 1) x e); [| lia| exact Hx].
        eapply Forall_impl; [| exact HIDF]. intros y Hy. cbn in Hy |- *. lia. }
      apply FPd; [intros [E|[]]; exact (Nxp (eq_sym E))|].
      apply (GZ_BMAP_KEEP0 (DState.d_blocks d) LBL (DState.d_blocks dX) (kP :: kS :: LBL) x k HLR LRX ND Hb).
      + rewrite EBX, (blk_lookup_cons_ne _ _ _ _ Nxp), EB1, (blk_lookup_cons_ne _ _ _ _ Nx). reflexivity.
      + right; right. exact (BMAP_IN0 _ _ _ _ Hb).
    - intros k Hk. rewrite FRG. exact (FXF k Hk).
  Qed.

   
  Lemma gzopen_rd : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z) (path : list Z) (fd : Z) (gm : gzmode)
      (d1 d2 : DS) (st2 : PState) (m8 : mem) (fc3 : bv 32) (Ft : bvmap 5 word) (kS kP : block) (pa pb : Z)
      (J X1 X2 X3 X4 X5 X6 X7 : list byte)
      (RA T0 T1 T2 S0 S1 A0 A1R A2 A3 A4 A5 A6 A7 T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    Forall (fun c => 0 < c < 256) path -> Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
    cpost sp tp LB LBL (fun _ => False) lo m st2 d2 m8 (kP :: kS :: LBL) fc3 B ->
    lbl_relS (DState.d_blocks d1) (kS :: LBL) ->
    DState.d_blocks d1 = (Z.to_N (DState.d_alloc_n d), (blk_id kS, 248)) :: DState.d_blocks d ->
    DState.d_blocks d2
      = (Z.to_N (DState.d_alloc_n d + 1), (blk_id kP, Z.of_nat (length path) + 1)) :: DState.d_blocks d1 ->
    DState.d_sched32 d2 = DState.d_sched32 d -> DState.d_cfg d2 = DState.d_cfg d ->
    DState.d_alloc_n d1 = DState.d_alloc_n d + 1 -> DState.d_alloc_n d2 = DState.d_alloc_n d + 2 ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pb -> blk_size kP = Z.of_nat (length path) + 1 ->
    In kS (LB ++ kP :: kS :: LBL) -> In kP (LB ++ kP :: kS :: LBL) ->
    (forall a, pa <= a < pa + 248 -> GzCallP.gz_in_blks (kP :: kS :: LBL) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    0 < pa -> pa + 248 <= bv_unsigned sp + -80 -> 0 < pb -> pb + (Z.of_nat (length path) + 1) <= bv_unsigned sp + -80 ->
    pb + (Z.of_nat (length path) + 1) <= pa \/ pa + 248 <= pb ->
    fin_ok gm -> -2^31 <= fd < 2^31 -> fd = -1 -> gm_mode gm = GZ_READ ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get Ft k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    (forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP) ->
    rw_cells psegsS m8 (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsS m8 pa
      [CB 24 X1; C4 (Z_to_bv 64 (gm_mode gm)); CB 4 X2; C8 (Z_to_bv 64 pb); C8 (Z_to_bv 64 35184372088832); CB 16 X3;
       C4 (Z_to_bv 64 (gm_direct gm)); CB 28 X4; C4 (Z_to_bv 64 (gm_level gm)); C4 (Z_to_bv 64 (gm_strategy gm)); CB 16 X5;
       C4 (Z_to_bv 64 0); CB 4 X6; C8 (Z_to_bv 64 0); CB 112 X7] ->
    rw_cells psegsS m8 pb [CB (length path + 1) (zbytes (path ++ [0]))] ->
    evt psegsS
      (fun ms => implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
          (fun hk => ZIface.sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM)
                        (fun fd' => if fd' =? -1
                                    then ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1))))
                                           (fun _ => ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))))
                                                       (fun _ => ZIface.sret None))
                                    else GzOpenM.gz_open_tail hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)))
                                           (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1))) path gm fd')) d2) st2
          (GzOpenS.gz_open_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
             gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d) ms)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0 S1 A0 A1R A2 A3 A4 A5 A6 A7 (Z_to_bv 64 31153)
               (Z_to_bv 64 fd) (Z_to_bv 64 (gm_flags gm)) (Z_to_bv 64 2048) (Z_to_bv 64 pa) (Z_to_bv 64 (oflag_base gm))
               s8 s9 s10 s11 T3 T4 T5 T6)
          Ft (Z_to_bv 64 (AddrPS.f_gz_open + 656)) fc3 None m8 (seg_rom psegsS)).
  Proof using All.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path fd gm d1 d2 st2 m8 fc3 Ft kS kP
      pa pb J X1 X2 X3 X4 X5 X6 X7 RA T0 T1 T2 S0 S1 A0 A1R A2 A3 A4 A5 A6 A7 T3 T4 T5 T6
      CP PFb HPL INV9 LR1 EBL1 EBL2 EDS2 EDC2 A1 A2d AkS SkS AkP SkP IkS9 IkP WkS PS0 PAF PB0 PBF PAD FOK HFS FD1 FM FXF
      BLW0 FR8 CS8 PS.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & _ & HT164) & _ & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    assert (EQB : bv_eqb (Z_to_bv 64 (-1)) (Z_to_bv 64 (-1)) = true) by (unfold bv_eqb; apply Z.eqb_refl).
    unfold GzOpenS.GZOPEN_TICKS in HAT.
    zstep. rewrite FM. walk_until 716 716. zstep.
    eapply (open_call _ m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B st2 d2 m8 (kP :: kS :: LBL) fc3 Ft);
      [exact CP| exact INV9| exact EDS2| exact EDC2| lia| lia| reflexivity| | exact FR8| exact CS8| | exact PS| |].
    { match goal with |- -2^31 <= bv_swrap 32 ?x < 2^31 =>
        pose proof (bv_swrap_in_range 32 x ltac:(discriminate)) as HR end.
      change (bv_half_modulus 32) with (2^31) in HR. lia. }
    { intros a Ha. cbn [cells_size csize] in Ha. exists kS. split; [exact IkS9| rewrite AkS, SkS; lia]. }
    { intros a Ha. cbn [cells_size csize] in Ha. exists kP. split; [exact IkP| rewrite AkP, SkP; lia]. }
    intros r e' s' m9 qo0 qo1 qo2 qoa1 qoa2 qoa3 qoa4 qoa5 qoa6 qoa7 qo3 qo4 qo5 qo6 EQO INVo FRo CSo PSo.
    rpc.
    match type of EQO with SysState.sys_open _ _ ?X = _ =>
      assert (EF0 : X = gz_oflag gm)
        by (unfold gz_oflag, gm_flags, oflag_base; rewrite FM;
            destruct (gm_cloexec gm), (gm_nonblock gm), (gm_excl gm); vm_compute; reflexivity);
      rewrite EF0 in EQO; clear EF0
    end.
    pose proof INVo as INVq. destruct INVq as ((MIq & _) & _).
     
    walk_until 732 732.
    change (rw_cells psegsS m9 pb [CB (length path + 1) (zbytes (path ++ [0]))])
      with ((fun mm => rw_cells psegsS mm pb [CB (length path + 1) (zbytes (path ++ [0]))]) m9) in PSo.
    pose proof (munch_refl [(pa, pa + 248)] m9) as MUNX.
    pose proof (wmono_refl psegsS m9) as WMNX.
    zstep.
    cbv beta in PSo.
    match type of MUNX with _ _ _ ?mn =>
      assert (PS1 : rw_cells psegsS mn pb [CB (length path + 1) (zbytes (path ++ [0]))])
        by (apply (rw_cells_transport psegsS [(pa, pa + 248)] m9 mn pb _ PSo MUNX WMNX);
            cbn [Frame.disjoint_from cells_size csize]; rewrite Nat.add_0_r; split; [lia| exact I])
    end.
    pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INVo HTP HATOP
                  ltac:(lia) ltac:(lia) BLW0 WkS
                  (fun x Hx => munch1w _ _ _ _ x MUNX ltac:(cbv beta in Hx; lia)) WMNX MIq) as INV10.
    clear PSo MUNX WMNX INVo.
    zstep.
    destruct (sys_open_range _ _ _ _ _ _ EQO) as [R1|R0].
    {  
      subst r. rewrite EQB. if_lit.
       
      walk_until 1000 1000.
      apply evt_done.
      try rewrite FD1. try rewrite Z.eqb_refl. cbv beta iota.
      eapply (zseq_nolog _ _ d2 (-1) (DState.d_alloc_n d2) s' e') with
        (l2 := [ZHooksD.ZF (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)));
                ZHooksD.ZF (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1)))]).
      { unfold ZHooksS.gs0. cbn -[SysState.sys_open gz_oflag GZ_OPEN_PERM]. unfold ZHooksS.sys_step.
        cbn -[SysState.sys_open gz_oflag GZ_OPEN_PERM]. rewrite EQO. reflexivity. }
      { intros l. cbn. reflexivity. }
      change (ZliftSKitP.zexit _ d2) with (dsys d2 s' e').
      rewrite Z.eqb_refl. cbv beta iota.
      change (ZHooksS.gs_tick (ZHooksS.gs0 d)) with (DState.d_alloc_n d).
      change (ZHooksS.gs_tick (ZHooksS.gs0 d1)) with (DState.d_alloc_n d1). rewrite A1.
      eapply (free_path ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B d1 st2
                (dsys d2 s' e') _ fc3 Ft kS kP pa pb (Z.of_nat (length path) + 1));
        [exact CP| exact INV10| exact LR1| exact EBL1| rewrite dsys_blocks; exact EBL2|
         rewrite dsys_sched; exact EDS2| rewrite dsys_cfg; exact EDC2| rewrite dsys_alloc; lia|
         rewrite dsys_alloc; lia| exact AkS| exact SkS| exact AkP| exact SkP|
         exact (fun a Ha => proj2 (WkS a Ha))| exact FXF| eassumption]. }
    assert (RNE : (r =? -1) = false) by (apply Z.eqb_neq; lia).
    rewrite (bv_eqb_s32_ne r (-1) ltac:(lia) ltac:(lia) ltac:(lia)). if_lit.
    split_cb CSo 0%nat [4%nat; 12%nat; 8%nat].
    at_cell0 CSo 6%nat rw_cells_sizewant.
    split_cb CSo 10%nat [4%nat; 4%nat; 4%nat; 8%nat; 4%nat; 4%nat].
    split_cb CSo 18%nat [4%nat; 4%nat; 8%nat].
    split_cb CSo 24%nat [8%nat; 4%nat; 100%nat].
    apply evt_done.
    eapply (join_end ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path _ d1
              d2 st2 _ fc3 Ft kS kP pa pb gm r
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              CSo CP PFb HPL INV10 LR1 EBL1 EBL2 EDS2 EDC2 A2d); try eassumption; try lia.
    intros res sF eF HT. try rewrite FD1.
    unfold ZIface.sbind, ZIface.sret, ZHooksS.gs0.
    repeat first [rewrite EQO| rewrite RNE| progress unfold ZHooksS.sys_step|
                  progress cbn -[GzOpenM.gz_open_tail SysState.sys_open gz_oflag GZ_OPEN_PERM]].
    rewrite A1. apply HT.

  Qed.

   
  Lemma gzopen_wr : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z) (path : list Z) (fd : Z) (gm : gzmode)
      (d1 d2 : DS) (st2 : PState) (m8 : mem) (fc3 : bv 32) (Ft : bvmap 5 word) (kS kP : block) (pa pb : Z)
      (J X1 X2 X3 X4 X5 X6 X7 : list byte)
      (RA T0 T1 T2 S0 S1 A0 A1R A2 A3 A4 A5 A6 A7 T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    Forall (fun c => 0 < c < 256) path -> Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
    cpost sp tp LB LBL (fun _ => False) lo m st2 d2 m8 (kP :: kS :: LBL) fc3 B ->
    lbl_relS (DState.d_blocks d1) (kS :: LBL) ->
    DState.d_blocks d1 = (Z.to_N (DState.d_alloc_n d), (blk_id kS, 248)) :: DState.d_blocks d ->
    DState.d_blocks d2
      = (Z.to_N (DState.d_alloc_n d + 1), (blk_id kP, Z.of_nat (length path) + 1)) :: DState.d_blocks d1 ->
    DState.d_sched32 d2 = DState.d_sched32 d -> DState.d_cfg d2 = DState.d_cfg d ->
    DState.d_alloc_n d1 = DState.d_alloc_n d + 1 -> DState.d_alloc_n d2 = DState.d_alloc_n d + 2 ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pb -> blk_size kP = Z.of_nat (length path) + 1 ->
    In kS (LB ++ kP :: kS :: LBL) -> In kP (LB ++ kP :: kS :: LBL) ->
    (forall a, pa <= a < pa + 248 -> GzCallP.gz_in_blks (kP :: kS :: LBL) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    0 < pa -> pa + 248 <= bv_unsigned sp + -80 -> 0 < pb -> pb + (Z.of_nat (length path) + 1) <= bv_unsigned sp + -80 ->
    pb + (Z.of_nat (length path) + 1) <= pa \/ pa + 248 <= pb ->
    fin_ok gm -> -2^31 <= fd < 2^31 -> fd = -1 -> gm_mode gm = GZ_WRITE ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get Ft k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    (forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP) ->
    rw_cells psegsS m8 (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsS m8 pa
      [CB 24 X1; C4 (Z_to_bv 64 (gm_mode gm)); CB 4 X2; C8 (Z_to_bv 64 pb); C8 (Z_to_bv 64 35184372088832); CB 16 X3;
       C4 (Z_to_bv 64 (gm_direct gm)); CB 28 X4; C4 (Z_to_bv 64 (gm_level gm)); C4 (Z_to_bv 64 (gm_strategy gm)); CB 16 X5;
       C4 (Z_to_bv 64 0); CB 4 X6; C8 (Z_to_bv 64 0); CB 112 X7] ->
    rw_cells psegsS m8 pb [CB (length path + 1) (zbytes (path ++ [0]))] ->
    evt psegsS
      (fun ms => implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
          (fun hk => ZIface.sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM)
                        (fun fd' => if fd' =? -1
                                    then ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1))))
                                           (fun _ => ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))))
                                                       (fun _ => ZIface.sret None))
                                    else GzOpenM.gz_open_tail hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)))
                                           (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1))) path gm fd')) d2) st2
          (GzOpenS.gz_open_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
             gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d) ms)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0 S1 A0 A1R A2 A3 A4 A5 A6 A7 (Z_to_bv 64 31153)
               (Z_to_bv 64 fd) (Z_to_bv 64 (gm_flags gm)) (Z_to_bv 64 2048) (Z_to_bv 64 pa) (Z_to_bv 64 (oflag_base gm))
               s8 s9 s10 s11 T3 T4 T5 T6)
          Ft (Z_to_bv 64 (AddrPS.f_gz_open + 656)) fc3 None m8 (seg_rom psegsS)).
  Proof using All.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path fd gm d1 d2 st2 m8 fc3 Ft kS kP
      pa pb J X1 X2 X3 X4 X5 X6 X7 RA T0 T1 T2 S0 S1 A0 A1R A2 A3 A4 A5 A6 A7 T3 T4 T5 T6
      CP PFb HPL INV9 LR1 EBL1 EBL2 EDS2 EDC2 A1 A2d AkS SkS AkP SkP IkS9 IkP WkS PS0 PAF PB0 PBF PAD FOK HFS FD1 FM FXF
      BLW0 FR8 CS8 PS.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & _ & HT164) & _ & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    assert (EQB : bv_eqb (Z_to_bv 64 (-1)) (Z_to_bv 64 (-1)) = true) by (unfold bv_eqb; apply Z.eqb_refl).
    unfold GzOpenS.GZOPEN_TICKS in HAT.
    zstep. rewrite FM. walk_until 716 716. zstep.
    eapply (open_call _ m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B st2 d2 m8 (kP :: kS :: LBL) fc3 Ft);
      [exact CP| exact INV9| exact EDS2| exact EDC2| lia| lia| reflexivity| | exact FR8| exact CS8| | exact PS| |].
    { match goal with |- -2^31 <= bv_swrap 32 ?x < 2^31 =>
        pose proof (bv_swrap_in_range 32 x ltac:(discriminate)) as HR end.
      change (bv_half_modulus 32) with (2^31) in HR. lia. }
    { intros a Ha. cbn [cells_size csize] in Ha. exists kS. split; [exact IkS9| rewrite AkS, SkS; lia]. }
    { intros a Ha. cbn [cells_size csize] in Ha. exists kP. split; [exact IkP| rewrite AkP, SkP; lia]. }
    intros r e' s' m9 qo0 qo1 qo2 qoa1 qoa2 qoa3 qoa4 qoa5 qoa6 qoa7 qo3 qo4 qo5 qo6 EQO INVo FRo CSo PSo.
    rpc.
    match type of EQO with SysState.sys_open _ _ ?X = _ =>
      assert (EF0 : X = gz_oflag gm)
        by (unfold gz_oflag, gm_flags, oflag_base; rewrite FM;
            destruct (gm_cloexec gm), (gm_nonblock gm), (gm_excl gm); vm_compute; reflexivity);
      rewrite EF0 in EQO; clear EF0
    end.
    pose proof INVo as INVq. destruct INVq as ((MIq & _) & _).
     
    walk_until 732 732.
    change (rw_cells psegsS m9 pb [CB (length path + 1) (zbytes (path ++ [0]))])
      with ((fun mm => rw_cells psegsS mm pb [CB (length path + 1) (zbytes (path ++ [0]))]) m9) in PSo.
    pose proof (munch_refl [(pa, pa + 248)] m9) as MUNX.
    pose proof (wmono_refl psegsS m9) as WMNX.
    zstep.
    cbv beta in PSo.
    match type of MUNX with _ _ _ ?mn =>
      assert (PS1 : rw_cells psegsS mn pb [CB (length path + 1) (zbytes (path ++ [0]))])
        by (apply (rw_cells_transport psegsS [(pa, pa + 248)] m9 mn pb _ PSo MUNX WMNX);
            cbn [Frame.disjoint_from cells_size csize]; rewrite Nat.add_0_r; split; [lia| exact I])
    end.
    pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INVo HTP HATOP
                  ltac:(lia) ltac:(lia) BLW0 WkS
                  (fun x Hx => munch1w _ _ _ _ x MUNX ltac:(cbv beta in Hx; lia)) WMNX MIq) as INV10.
    clear PSo MUNX WMNX INVo.
    zstep.
    destruct (sys_open_range _ _ _ _ _ _ EQO) as [R1|R0].
    {  
      subst r. rewrite EQB. if_lit.
       
      walk_until 1000 1000.
      apply evt_done.
      try rewrite FD1. try rewrite Z.eqb_refl. cbv beta iota.
      eapply (zseq_nolog _ _ d2 (-1) (DState.d_alloc_n d2) s' e') with
        (l2 := [ZHooksD.ZF (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)));
                ZHooksD.ZF (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1)))]).
      { unfold ZHooksS.gs0. cbn -[SysState.sys_open gz_oflag GZ_OPEN_PERM]. unfold ZHooksS.sys_step.
        cbn -[SysState.sys_open gz_oflag GZ_OPEN_PERM]. rewrite EQO. reflexivity. }
      { intros l. cbn. reflexivity. }
      change (ZliftSKitP.zexit _ d2) with (dsys d2 s' e').
      rewrite Z.eqb_refl. cbv beta iota.
      change (ZHooksS.gs_tick (ZHooksS.gs0 d)) with (DState.d_alloc_n d).
      change (ZHooksS.gs_tick (ZHooksS.gs0 d1)) with (DState.d_alloc_n d1). rewrite A1.
      eapply (free_path ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B d1 st2
                (dsys d2 s' e') _ fc3 Ft kS kP pa pb (Z.of_nat (length path) + 1));
        [exact CP| exact INV10| exact LR1| exact EBL1| rewrite dsys_blocks; exact EBL2|
         rewrite dsys_sched; exact EDS2| rewrite dsys_cfg; exact EDC2| rewrite dsys_alloc; lia|
         rewrite dsys_alloc; lia| exact AkS| exact SkS| exact AkP| exact SkP|
         exact (fun a Ha => proj2 (WkS a Ha))| exact FXF| eassumption]. }
    assert (RNE : (r =? -1) = false) by (apply Z.eqb_neq; lia).
    rewrite (bv_eqb_s32_ne r (-1) ltac:(lia) ltac:(lia) ltac:(lia)). if_lit.
    split_cb CSo 0%nat [4%nat; 12%nat; 8%nat].
    at_cell0 CSo 6%nat rw_cells_sizewant.
    split_cb CSo 10%nat [4%nat; 4%nat; 4%nat; 8%nat; 4%nat; 4%nat].
    split_cb CSo 18%nat [4%nat; 4%nat; 8%nat].
    split_cb CSo 24%nat [8%nat; 4%nat; 100%nat].
    apply evt_done.
    eapply (join_end ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path _ d1
              d2 st2 _ fc3 Ft kS kP pa pb gm r
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              CSo CP PFb HPL INV10 LR1 EBL1 EBL2 EDS2 EDC2 A2d); try eassumption; try lia.
    intros res sF eF HT. try rewrite FD1.
    unfold ZIface.sbind, ZIface.sret, ZHooksS.gs0.
    repeat first [rewrite EQO| rewrite RNE| progress unfold ZHooksS.sys_step|
                  progress cbn -[GzOpenM.gz_open_tail SysState.sys_open gz_oflag GZ_OPEN_PERM]].
    rewrite A1. apply HT.

  Qed.

   
  Lemma gzopen_ap : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z) (path : list Z) (fd : Z) (gm : gzmode)
      (d1 d2 : DS) (st2 : PState) (m8 : mem) (fc3 : bv 32) (Ft : bvmap 5 word) (kS kP : block) (pa pb : Z)
      (J X1 X2 X3 X4 X5 X6 X7 : list byte)
      (RA T0 T1 T2 S0 S1 A0 A1R A2 A3 A4 A5 A6 A7 T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    Forall (fun c => 0 < c < 256) path -> Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
    cpost sp tp LB LBL (fun _ => False) lo m st2 d2 m8 (kP :: kS :: LBL) fc3 B ->
    lbl_relS (DState.d_blocks d1) (kS :: LBL) ->
    DState.d_blocks d1 = (Z.to_N (DState.d_alloc_n d), (blk_id kS, 248)) :: DState.d_blocks d ->
    DState.d_blocks d2
      = (Z.to_N (DState.d_alloc_n d + 1), (blk_id kP, Z.of_nat (length path) + 1)) :: DState.d_blocks d1 ->
    DState.d_sched32 d2 = DState.d_sched32 d -> DState.d_cfg d2 = DState.d_cfg d ->
    DState.d_alloc_n d1 = DState.d_alloc_n d + 1 -> DState.d_alloc_n d2 = DState.d_alloc_n d + 2 ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pb -> blk_size kP = Z.of_nat (length path) + 1 ->
    In kS (LB ++ kP :: kS :: LBL) -> In kP (LB ++ kP :: kS :: LBL) ->
    (forall a, pa <= a < pa + 248 -> GzCallP.gz_in_blks (kP :: kS :: LBL) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    0 < pa -> pa + 248 <= bv_unsigned sp + -80 -> 0 < pb -> pb + (Z.of_nat (length path) + 1) <= bv_unsigned sp + -80 ->
    pb + (Z.of_nat (length path) + 1) <= pa \/ pa + 248 <= pb ->
    fin_ok gm -> -2^31 <= fd < 2^31 -> fd = -1 -> gm_mode gm = GZ_APPEND ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get Ft k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    (forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP) ->
    rw_cells psegsS m8 (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsS m8 pa
      [CB 24 X1; C4 (Z_to_bv 64 (gm_mode gm)); CB 4 X2; C8 (Z_to_bv 64 pb); C8 (Z_to_bv 64 35184372088832); CB 16 X3;
       C4 (Z_to_bv 64 (gm_direct gm)); CB 28 X4; C4 (Z_to_bv 64 (gm_level gm)); C4 (Z_to_bv 64 (gm_strategy gm)); CB 16 X5;
       C4 (Z_to_bv 64 0); CB 4 X6; C8 (Z_to_bv 64 0); CB 112 X7] ->
    rw_cells psegsS m8 pb [CB (length path + 1) (zbytes (path ++ [0]))] ->
    evt psegsS
      (fun ms => implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
          (fun hk => ZIface.sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM)
                        (fun fd' => if fd' =? -1
                                    then ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1))))
                                           (fun _ => ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))))
                                                       (fun _ => ZIface.sret None))
                                    else GzOpenM.gz_open_tail hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)))
                                           (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1))) path gm fd')) d2) st2
          (GzOpenS.gz_open_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
             gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d) ms)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0 S1 A0 A1R A2 A3 A4 A5 A6 A7 (Z_to_bv 64 31153)
               (Z_to_bv 64 fd) (Z_to_bv 64 (gm_flags gm)) (Z_to_bv 64 2048) (Z_to_bv 64 pa) (Z_to_bv 64 (oflag_base gm))
               s8 s9 s10 s11 T3 T4 T5 T6)
          Ft (Z_to_bv 64 (AddrPS.f_gz_open + 656)) fc3 None m8 (seg_rom psegsS)).
  Proof using All.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path fd gm d1 d2 st2 m8 fc3 Ft kS kP
      pa pb J X1 X2 X3 X4 X5 X6 X7 RA T0 T1 T2 S0 S1 A0 A1R A2 A3 A4 A5 A6 A7 T3 T4 T5 T6
      CP PFb HPL INV9 LR1 EBL1 EBL2 EDS2 EDC2 A1 A2d AkS SkS AkP SkP IkS9 IkP WkS PS0 PAF PB0 PBF PAD FOK HFS FD1 FM FXF
      BLW0 FR8 CS8 PS.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & _ & HT164) & _ & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    assert (EQB : bv_eqb (Z_to_bv 64 (-1)) (Z_to_bv 64 (-1)) = true) by (unfold bv_eqb; apply Z.eqb_refl).
    unfold GzOpenS.GZOPEN_TICKS in HAT.
    zstep. rewrite FM. walk_until 716 716. zstep.
    eapply (open_call _ m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B st2 d2 m8 (kP :: kS :: LBL) fc3 Ft);
      [exact CP| exact INV9| exact EDS2| exact EDC2| lia| lia| reflexivity| | exact FR8| exact CS8| | exact PS| |].
    { match goal with |- -2^31 <= bv_swrap 32 ?x < 2^31 =>
        pose proof (bv_swrap_in_range 32 x ltac:(discriminate)) as HR end.
      change (bv_half_modulus 32) with (2^31) in HR. lia. }
    { intros a Ha. cbn [cells_size csize] in Ha. exists kS. split; [exact IkS9| rewrite AkS, SkS; lia]. }
    { intros a Ha. cbn [cells_size csize] in Ha. exists kP. split; [exact IkP| rewrite AkP, SkP; lia]. }
    intros r e' s' m9 qo0 qo1 qo2 qoa1 qoa2 qoa3 qoa4 qoa5 qoa6 qoa7 qo3 qo4 qo5 qo6 EQO INVo FRo CSo PSo.
    rpc.
    match type of EQO with SysState.sys_open _ _ ?X = _ =>
      assert (EF0 : X = gz_oflag gm)
        by (unfold gz_oflag, gm_flags, oflag_base; rewrite FM;
            destruct (gm_cloexec gm), (gm_nonblock gm), (gm_excl gm); vm_compute; reflexivity);
      rewrite EF0 in EQO; clear EF0
    end.
    pose proof INVo as INVq. destruct INVq as ((MIq & _) & _).
     
    walk_until 732 732.
    change (rw_cells psegsS m9 pb [CB (length path + 1) (zbytes (path ++ [0]))])
      with ((fun mm => rw_cells psegsS mm pb [CB (length path + 1) (zbytes (path ++ [0]))]) m9) in PSo.
    pose proof (munch_refl [(pa, pa + 248)] m9) as MUNX.
    pose proof (wmono_refl psegsS m9) as WMNX.
    zstep.
    cbv beta in PSo.
    match type of MUNX with _ _ _ ?mn =>
      assert (PS1 : rw_cells psegsS mn pb [CB (length path + 1) (zbytes (path ++ [0]))])
        by (apply (rw_cells_transport psegsS [(pa, pa + 248)] m9 mn pb _ PSo MUNX WMNX);
            cbn [Frame.disjoint_from cells_size csize]; rewrite Nat.add_0_r; split; [lia| exact I])
    end.
    pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INVo HTP HATOP
                  ltac:(lia) ltac:(lia) BLW0 WkS
                  (fun x Hx => munch1w _ _ _ _ x MUNX ltac:(cbv beta in Hx; lia)) WMNX MIq) as INV10.
    clear PSo MUNX WMNX INVo.
    zstep.
    destruct (sys_open_range _ _ _ _ _ _ EQO) as [R1|R0].
    {  
      subst r. rewrite EQB. if_lit.
       
      walk_until 1000 1000.
      apply evt_done.
      try rewrite FD1. try rewrite Z.eqb_refl. cbv beta iota.
      eapply (zseq_nolog _ _ d2 (-1) (DState.d_alloc_n d2) s' e') with
        (l2 := [ZHooksD.ZF (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)));
                ZHooksD.ZF (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1)))]).
      { unfold ZHooksS.gs0. cbn -[SysState.sys_open gz_oflag GZ_OPEN_PERM]. unfold ZHooksS.sys_step.
        cbn -[SysState.sys_open gz_oflag GZ_OPEN_PERM]. rewrite EQO. reflexivity. }
      { intros l. cbn. reflexivity. }
      change (ZliftSKitP.zexit _ d2) with (dsys d2 s' e').
      rewrite Z.eqb_refl. cbv beta iota.
      change (ZHooksS.gs_tick (ZHooksS.gs0 d)) with (DState.d_alloc_n d).
      change (ZHooksS.gs_tick (ZHooksS.gs0 d1)) with (DState.d_alloc_n d1). rewrite A1.
      eapply (free_path ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B d1 st2
                (dsys d2 s' e') _ fc3 Ft kS kP pa pb (Z.of_nat (length path) + 1));
        [exact CP| exact INV10| exact LR1| exact EBL1| rewrite dsys_blocks; exact EBL2|
         rewrite dsys_sched; exact EDS2| rewrite dsys_cfg; exact EDC2| rewrite dsys_alloc; lia|
         rewrite dsys_alloc; lia| exact AkS| exact SkS| exact AkP| exact SkP|
         exact (fun a Ha => proj2 (WkS a Ha))| exact FXF| eassumption]. }
    assert (RNE : (r =? -1) = false) by (apply Z.eqb_neq; lia).
    rewrite (bv_eqb_s32_ne r (-1) ltac:(lia) ltac:(lia) ltac:(lia)). if_lit.
    split_cb CSo 0%nat [4%nat; 12%nat; 8%nat].
    at_cell0 CSo 6%nat rw_cells_sizewant.
    split_cb CSo 10%nat [4%nat; 4%nat; 4%nat; 8%nat; 4%nat; 4%nat].
    split_cb CSo 18%nat [4%nat; 4%nat; 8%nat].
    split_cb CSo 24%nat [8%nat; 4%nat; 100%nat].
    apply evt_done.
    eapply (join_end ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path _ d1
              d2 st2 _ fc3 Ft kS kP pa pb gm r
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              CSo CP PFb HPL INV10 LR1 EBL1 EBL2 EDS2 EDC2 A2d); try eassumption; try lia.
    intros res sF eF HT. try rewrite FD1.
    unfold ZIface.sbind, ZIface.sret, ZHooksS.gs0.
    repeat first [rewrite EQO| rewrite RNE| progress unfold ZHooksS.sys_step|
                  progress cbn -[GzOpenM.gz_open_tail SysState.sys_open gz_oflag GZ_OPEN_PERM]].
    rewrite A1. apply HT.
  Qed.

   
  Lemma gzdopen_br : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z) (path : list Z) (fd : Z) (gm : gzmode)
      (d1 d2 : DS) (st2 : PState) (m8 : mem) (fc3 : bv 32) (Ft : bvmap 5 word) (kS kP : block) (pa pb : Z)
      (J X1 X2 X3 X4 X5 X6 X7 : list byte)
      (RA T0 T1 T2 S0 S1 A0 A1R A2 A3 A4 A5 A6 A7 T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    Forall (fun c => 0 < c < 256) path -> Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
    cpost sp tp LB LBL (fun _ => False) lo m st2 d2 m8 (kP :: kS :: LBL) fc3 B ->
    lbl_relS (DState.d_blocks d1) (kS :: LBL) ->
    DState.d_blocks d1 = (Z.to_N (DState.d_alloc_n d), (blk_id kS, 248)) :: DState.d_blocks d ->
    DState.d_blocks d2
      = (Z.to_N (DState.d_alloc_n d + 1), (blk_id kP, Z.of_nat (length path) + 1)) :: DState.d_blocks d1 ->
    DState.d_sched32 d2 = DState.d_sched32 d -> DState.d_cfg d2 = DState.d_cfg d ->
    DState.d_alloc_n d1 = DState.d_alloc_n d + 1 -> DState.d_alloc_n d2 = DState.d_alloc_n d + 2 ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pb -> blk_size kP = Z.of_nat (length path) + 1 ->
    In kS (LB ++ kP :: kS :: LBL) -> In kP (LB ++ kP :: kS :: LBL) ->
    (forall a, pa <= a < pa + 248 -> GzCallP.gz_in_blks (kP :: kS :: LBL) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    0 < pa -> pa + 248 <= bv_unsigned sp + -80 -> 0 < pb -> pb + (Z.of_nat (length path) + 1) <= bv_unsigned sp + -80 ->
    pb + (Z.of_nat (length path) + 1) <= pa \/ pa + 248 <= pb ->
    fin_ok gm -> -2^31 <= fd < 2^31 -> fd <> -1 ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get Ft k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    (forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP) ->
    rw_cells psegsS m8 (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsS m8 pa
      [CB 24 X1; C4 (Z_to_bv 64 (gm_mode gm)); CB 4 X2; C8 (Z_to_bv 64 pb); C8 (Z_to_bv 64 35184372088832); CB 16 X3;
       C4 (Z_to_bv 64 (gm_direct gm)); CB 28 X4; C4 (Z_to_bv 64 (gm_level gm)); C4 (Z_to_bv 64 (gm_strategy gm)); CB 16 X5;
       C4 (Z_to_bv 64 0); CB 4 X6; C8 (Z_to_bv 64 0); CB 112 X7] ->
    rw_cells psegsS m8 pb [CB (length path + 1) (zbytes (path ++ [0]))] ->
    evt psegsS
      (fun ms => implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
          (fun hk => ZIface.sbind (GzOpenM.gz_fd_flags hk gm fd)
                        (fun _ => GzOpenM.gz_open_tail hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)))
                                    (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1))) path gm fd)) d2) st2
          (GzOpenS.gz_open_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
             gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d) ms)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0 S1 A0 A1R A2 A3 A4 A5 A6 A7 (Z_to_bv 64 31153)
               (Z_to_bv 64 fd) (Z_to_bv 64 (gm_flags gm)) (Z_to_bv 64 2048) (Z_to_bv 64 pa) (Z_to_bv 64 (oflag_base gm))
               s8 s9 s10 s11 T3 T4 T5 T6)
          Ft (Z_to_bv 64 (AddrPS.f_gz_open + 512)) fc3 None m8 (seg_rom psegsS)).
  Proof using All.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path fd gm d1 d2 st2 m8 fc3 Ft kS kP
      pa pb J X1 X2 X3 X4 X5 X6 X7 RA T0 T1 T2 S0 S1 A0 A1R A2 A3 A4 A5 A6 A7 T3 T4 T5 T6
      CP PFb HPL INV9 LR1 EBL1 EBL2 EDS2 EDC2 A1 A2d AkS SkS AkP SkP IkS9 IkP WkS PS0 PAF PB0 PBF PAD FOK HFS FD1 FXF
      BLW0 FR8 CS8 PS.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & _ & HT164) & _ & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    assert (FDNE : (fd =? -1) = false) by (apply Z.eqb_neq; exact FD1).
    unfold gm_flags.
    destruct (gm_nonblock gm) eqn:NB; destruct (gm_cloexec gm) eqn:CX.
    ---  
        unfold GzOpenS.GZOPEN_TICKS in HAT.
        walk_until 528 528. zstep.
        eapply (fcntl_call _ m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B st2 (d2) m8
                  (kP :: kS :: LBL) fc3 Ft);
          [exact CP| exact INV9| rewrite ?dsys_sched; exact EDS2| rewrite ?dsys_cfg; exact EDC2|
           rewrite ?dsys_alloc; lia| rewrite ?dsys_alloc; lia| reflexivity| lia| reflexivity| lia|
           exact FR8| exact CS8| | exact PS| |].
        { intros a Ha. cbn [cells_size csize] in Ha. exists kS. split; [exact IkS9| rewrite AkS, SkS; lia]. }
        { intros a Ha. cbn [cells_size csize] in Ha. exists kP. split; [exact IkP| rewrite AkP, SkP; lia]. }
        intros r1 e1 s1' m9 q0_1 q1_1 q2_1 qa1_1 qa2_1 qa3_1 qa4_1 qa5_1 qa6_1 qa7_1 q3_1 q4_1 q5_1 q6_1 EQ1 INVa FRa CSa PSa.
        rpc. rewrite ?dsys_dsys in INVa. rewrite ?dsys_sys, ?dsys_errno in EQ1.
        clear INV9 FR8 CS8 PS.
        assert (EQ1m : SysState.sys_fcntl (DslZlibS.zt_sys (DState.d_t d2)) (DslZlibS.zt_errno (DState.d_t d2)) fd GzOpenM.F_GETFL 0 = (r1, e1, s1'))
          by (rewrite <- EQ1; apply fcntl_get_arg; left; reflexivity).
        walk_until 544 544. zstep.
        eapply (fcntl_call _ m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B st2 (dsys d2 s1' e1) m9
                  (kP :: kS :: LBL) fc3 Ft);
          [exact CP| exact INVa| rewrite ?dsys_sched; exact EDS2| rewrite ?dsys_cfg; exact EDC2|
           rewrite ?dsys_alloc; lia| rewrite ?dsys_alloc; lia| reflexivity| lia| reflexivity| lia|
           exact FRa| exact CSa| | exact PSa| |].
        { intros a Ha. cbn [cells_size csize] in Ha. exists kS. split; [exact IkS9| rewrite AkS, SkS; lia]. }
        { intros a Ha. cbn [cells_size csize] in Ha. exists kP. split; [exact IkP| rewrite AkP, SkP; lia]. }
        intros r2 e2 s2' m10 q0_2 q1_2 q2_2 qa1_2 qa2_2 qa3_2 qa4_2 qa5_2 qa6_2 qa7_2 q3_2 q4_2 q5_2 q6_2 EQ2 INVb FRb CSb PSb.
        rpc. rewrite ?dsys_dsys in INVb. rewrite ?dsys_sys, ?dsys_errno in EQ2.
        clear INVa FRa CSa PSa.
        assert (EQ2m : SysState.sys_fcntl s1' e1 fd GzOpenM.F_SETFL (Z.lor r1 O_NONBLOCK) = (r2, e2, s2'))
          by (rewrite fcntl_setfl_or; exact EQ2).
        walk_until 564 564. zstep.
        eapply (fcntl_call _ m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B st2 (dsys d2 s2' e2) m10
                  (kP :: kS :: LBL) fc3 Ft);
          [exact CP| exact INVb| rewrite ?dsys_sched; exact EDS2| rewrite ?dsys_cfg; exact EDC2|
           rewrite ?dsys_alloc; lia| rewrite ?dsys_alloc; lia| reflexivity| lia| reflexivity| lia|
           exact FRb| exact CSb| | exact PSb| |].
        { intros a Ha. cbn [cells_size csize] in Ha. exists kS. split; [exact IkS9| rewrite AkS, SkS; lia]. }
        { intros a Ha. cbn [cells_size csize] in Ha. exists kP. split; [exact IkP| rewrite AkP, SkP; lia]. }
        intros r3 e3 s3' m11 q0_3 q1_3 q2_3 qa1_3 qa2_3 qa3_3 qa4_3 qa5_3 qa6_3 qa7_3 q3_3 q4_3 q5_3 q6_3 EQ3 INVc FRc CSc PSc.
        rpc. rewrite ?dsys_dsys in INVc. rewrite ?dsys_sys, ?dsys_errno in EQ3.
        clear INVb FRb CSb PSb.
        assert (EQ3m : SysState.sys_fcntl (s2') (e2) fd GzOpenM.F_GETFD 0 = (r3, e3, s3'))
          by (rewrite <- EQ3; apply fcntl_get_arg; right; reflexivity).
        walk_until 580 580. zstep.
        eapply (fcntl_call _ m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B st2 (dsys d2 s3' e3) m11
                  (kP :: kS :: LBL) fc3 Ft);
          [exact CP| exact INVc| rewrite ?dsys_sched; exact EDS2| rewrite ?dsys_cfg; exact EDC2|
           rewrite ?dsys_alloc; lia| rewrite ?dsys_alloc; lia| reflexivity| lia| reflexivity| lia|
           exact FRc| exact CSc| | exact PSc| |].
        { intros a Ha. cbn [cells_size csize] in Ha. exists kS. split; [exact IkS9| rewrite AkS, SkS; lia]. }
        { intros a Ha. cbn [cells_size csize] in Ha. exists kP. split; [exact IkP| rewrite AkP, SkP; lia]. }
        intros r4 e4 s4' m12 q0_4 q1_4 q2_4 qa1_4 qa2_4 qa3_4 qa4_4 qa5_4 qa6_4 qa7_4 q3_4 q4_4 q5_4 q6_4 EQ4 INVd FRd CSd PSd.
        rpc. rewrite ?dsys_dsys in INVd. rewrite ?dsys_sys, ?dsys_errno in EQ4.
        clear INVc FRc CSc PSc.
        assert (EQ4m : SysState.sys_fcntl s3' e3 fd GzOpenM.F_SETFD (Z.lor r3 GzOpenM.FD_CLOEXEC) = (r4, e4, s4'))
          by (rewrite fcntl_setfd_or; exact EQ4).
        pose proof INVd as INVq. destruct INVq as ((MIq & _) & _).
         
        walk_until 592 592.
        change (rw_cells psegsS m12 pb [CB (length path + 1) (zbytes (path ++ [0]))])
          with ((fun mm => rw_cells psegsS mm pb [CB (length path + 1) (zbytes (path ++ [0]))]) m12) in PSd.
        pose proof (munch_refl [(pa, pa + 248)] m12) as MUNX.
        pose proof (wmono_refl psegsS m12) as WMNX.
        zstep.
        cbv beta in PSd.
        match type of MUNX with _ _ _ ?mn =>
          assert (PS1 : rw_cells psegsS mn pb [CB (length path + 1) (zbytes (path ++ [0]))])
            by (apply (rw_cells_transport psegsS [(pa, pa + 248)] m12 mn pb _ PSd MUNX WMNX);
                cbn [Frame.disjoint_from cells_size csize]; rewrite Nat.add_0_r; split; [lia| exact I])
        end.
        pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INVd HTP HATOP
                      ltac:(lia) ltac:(lia) BLW0 WkS
                      (fun x Hx => munch1w _ _ _ _ x MUNX ltac:(cbv beta in Hx; lia)) WMNX MIq) as INV10.
        clear PSd MUNX WMNX INVd.
        walk_until 740 740.
         
        split_cb CSd 0%nat [4%nat; 12%nat; 8%nat].
        at_cell0 CSd 6%nat rw_cells_sizewant.
        split_cb CSd 10%nat [4%nat; 4%nat; 4%nat; 8%nat; 4%nat; 4%nat].
        split_cb CSd 18%nat [4%nat; 4%nat; 8%nat].
        split_cb CSd 24%nat [8%nat; 4%nat; 100%nat].
        rename INV10 into INV11.
        apply evt_done.
        eapply (join_end ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path _ d1
                  d2 st2 _ fc3 Ft kS kP pa pb gm fd
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  CSd CP PFb HPL INV11 LR1 EBL1 EBL2 EDS2 EDC2 A2d); try eassumption.
        intros res sF eF HT. unfold GzOpenM.gz_fd_flags. rewrite NB, CX.
        unfold ZIface.sbind, ZIface.sret, ZHooksS.gs0, ZHooksS.sys_step.
        repeat first [rewrite FDNE| rewrite EQ1m| rewrite EQ2m| rewrite EQ3m| rewrite EQ4m| progress unfold ZHooksS.sys_step|
                      progress cbn -[GzOpenM.gz_open_tail SysState.sys_fcntl GzOpenM.F_GETFL GzOpenM.F_SETFL
                                     GzOpenM.F_GETFD GzOpenM.F_SETFD O_NONBLOCK GzOpenM.FD_CLOEXEC]].
        rewrite A1. apply HT.
    ---  
        unfold GzOpenS.GZOPEN_TICKS in HAT.
        walk_until 528 528. zstep.
        eapply (fcntl_call _ m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B st2 (d2) m8
                  (kP :: kS :: LBL) fc3 Ft);
          [exact CP| exact INV9| rewrite ?dsys_sched; exact EDS2| rewrite ?dsys_cfg; exact EDC2|
           rewrite ?dsys_alloc; lia| rewrite ?dsys_alloc; lia| reflexivity| lia| reflexivity| lia|
           exact FR8| exact CS8| | exact PS| |].
        { intros a Ha. cbn [cells_size csize] in Ha. exists kS. split; [exact IkS9| rewrite AkS, SkS; lia]. }
        { intros a Ha. cbn [cells_size csize] in Ha. exists kP. split; [exact IkP| rewrite AkP, SkP; lia]. }
        intros r1 e1 s1' m9 q0_1 q1_1 q2_1 qa1_1 qa2_1 qa3_1 qa4_1 qa5_1 qa6_1 qa7_1 q3_1 q4_1 q5_1 q6_1 EQ1 INVa FRa CSa PSa.
        rpc. rewrite ?dsys_dsys in INVa. rewrite ?dsys_sys, ?dsys_errno in EQ1.
        clear INV9 FR8 CS8 PS.
        assert (EQ1m : SysState.sys_fcntl (DslZlibS.zt_sys (DState.d_t d2)) (DslZlibS.zt_errno (DState.d_t d2)) fd GzOpenM.F_GETFL 0 = (r1, e1, s1'))
          by (rewrite <- EQ1; apply fcntl_get_arg; left; reflexivity).
        walk_until 544 544. zstep.
        eapply (fcntl_call _ m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B st2 (dsys d2 s1' e1) m9
                  (kP :: kS :: LBL) fc3 Ft);
          [exact CP| exact INVa| rewrite ?dsys_sched; exact EDS2| rewrite ?dsys_cfg; exact EDC2|
           rewrite ?dsys_alloc; lia| rewrite ?dsys_alloc; lia| reflexivity| lia| reflexivity| lia|
           exact FRa| exact CSa| | exact PSa| |].
        { intros a Ha. cbn [cells_size csize] in Ha. exists kS. split; [exact IkS9| rewrite AkS, SkS; lia]. }
        { intros a Ha. cbn [cells_size csize] in Ha. exists kP. split; [exact IkP| rewrite AkP, SkP; lia]. }
        intros r2 e2 s2' m10 q0_2 q1_2 q2_2 qa1_2 qa2_2 qa3_2 qa4_2 qa5_2 qa6_2 qa7_2 q3_2 q4_2 q5_2 q6_2 EQ2 INVb FRb CSb PSb.
        rpc. rewrite ?dsys_dsys in INVb. rewrite ?dsys_sys, ?dsys_errno in EQ2.
        clear INVa FRa CSa PSa.
        assert (EQ2m : SysState.sys_fcntl s1' e1 fd GzOpenM.F_SETFL (Z.lor r1 O_NONBLOCK) = (r2, e2, s2'))
          by (rewrite fcntl_setfl_or; exact EQ2).
        pose proof INVb as INVq. destruct INVq as ((MIq & _) & _).
         
        walk_until 592 592.
        change (rw_cells psegsS m10 pb [CB (length path + 1) (zbytes (path ++ [0]))])
          with ((fun mm => rw_cells psegsS mm pb [CB (length path + 1) (zbytes (path ++ [0]))]) m10) in PSb.
        pose proof (munch_refl [(pa, pa + 248)] m10) as MUNX.
        pose proof (wmono_refl psegsS m10) as WMNX.
        zstep.
        cbv beta in PSb.
        match type of MUNX with _ _ _ ?mn =>
          assert (PS1 : rw_cells psegsS mn pb [CB (length path + 1) (zbytes (path ++ [0]))])
            by (apply (rw_cells_transport psegsS [(pa, pa + 248)] m10 mn pb _ PSb MUNX WMNX);
                cbn [Frame.disjoint_from cells_size csize]; rewrite Nat.add_0_r; split; [lia| exact I])
        end.
        pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INVb HTP HATOP
                      ltac:(lia) ltac:(lia) BLW0 WkS
                      (fun x Hx => munch1w _ _ _ _ x MUNX ltac:(cbv beta in Hx; lia)) WMNX MIq) as INV10.
        clear PSb MUNX WMNX INVb.
        walk_until 740 740.
         
        split_cb CSb 0%nat [4%nat; 12%nat; 8%nat].
        at_cell0 CSb 6%nat rw_cells_sizewant.
        split_cb CSb 10%nat [4%nat; 4%nat; 4%nat; 8%nat; 4%nat; 4%nat].
        split_cb CSb 18%nat [4%nat; 4%nat; 8%nat].
        split_cb CSb 24%nat [8%nat; 4%nat; 100%nat].
        rename INV10 into INV11.
        apply evt_done.
        eapply (join_end ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path _ d1
                  d2 st2 _ fc3 Ft kS kP pa pb gm fd
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  CSb CP PFb HPL INV11 LR1 EBL1 EBL2 EDS2 EDC2 A2d); try eassumption.
        intros res sF eF HT. unfold GzOpenM.gz_fd_flags. rewrite NB, CX.
        unfold ZIface.sbind, ZIface.sret, ZHooksS.gs0, ZHooksS.sys_step.
        repeat first [rewrite FDNE| rewrite EQ1m| rewrite EQ2m| rewrite EQ3m| rewrite EQ4m| progress unfold ZHooksS.sys_step|
                      progress cbn -[GzOpenM.gz_open_tail SysState.sys_fcntl GzOpenM.F_GETFL GzOpenM.F_SETFL
                                     GzOpenM.F_GETFD GzOpenM.F_SETFD O_NONBLOCK GzOpenM.FD_CLOEXEC]].
        rewrite A1. apply HT.
    ---  
        unfold GzOpenS.GZOPEN_TICKS in HAT.
        walk_until 564 564. zstep.
        eapply (fcntl_call _ m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B st2 (d2) m8
                  (kP :: kS :: LBL) fc3 Ft);
          [exact CP| exact INV9| rewrite ?dsys_sched; exact EDS2| rewrite ?dsys_cfg; exact EDC2|
           rewrite ?dsys_alloc; lia| rewrite ?dsys_alloc; lia| reflexivity| lia| reflexivity| lia|
           exact FR8| exact CS8| | exact PS| |].
        { intros a Ha. cbn [cells_size csize] in Ha. exists kS. split; [exact IkS9| rewrite AkS, SkS; lia]. }
        { intros a Ha. cbn [cells_size csize] in Ha. exists kP. split; [exact IkP| rewrite AkP, SkP; lia]. }
        intros r3 e3 s3' m11 q0_3 q1_3 q2_3 qa1_3 qa2_3 qa3_3 qa4_3 qa5_3 qa6_3 qa7_3 q3_3 q4_3 q5_3 q6_3 EQ3 INVc FRc CSc PSc.
        rpc. rewrite ?dsys_dsys in INVc. rewrite ?dsys_sys, ?dsys_errno in EQ3.
        clear INV9 FR8 CS8 PS.
        assert (EQ3m : SysState.sys_fcntl (DslZlibS.zt_sys (DState.d_t d2)) (DslZlibS.zt_errno (DState.d_t d2)) fd GzOpenM.F_GETFD 0 = (r3, e3, s3'))
          by (rewrite <- EQ3; apply fcntl_get_arg; right; reflexivity).
        walk_until 580 580. zstep.
        eapply (fcntl_call _ m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B st2 (dsys d2 s3' e3) m11
                  (kP :: kS :: LBL) fc3 Ft);
          [exact CP| exact INVc| rewrite ?dsys_sched; exact EDS2| rewrite ?dsys_cfg; exact EDC2|
           rewrite ?dsys_alloc; lia| rewrite ?dsys_alloc; lia| reflexivity| lia| reflexivity| lia|
           exact FRc| exact CSc| | exact PSc| |].
        { intros a Ha. cbn [cells_size csize] in Ha. exists kS. split; [exact IkS9| rewrite AkS, SkS; lia]. }
        { intros a Ha. cbn [cells_size csize] in Ha. exists kP. split; [exact IkP| rewrite AkP, SkP; lia]. }
        intros r4 e4 s4' m12 q0_4 q1_4 q2_4 qa1_4 qa2_4 qa3_4 qa4_4 qa5_4 qa6_4 qa7_4 q3_4 q4_4 q5_4 q6_4 EQ4 INVd FRd CSd PSd.
        rpc. rewrite ?dsys_dsys in INVd. rewrite ?dsys_sys, ?dsys_errno in EQ4.
        clear INVc FRc CSc PSc.
        assert (EQ4m : SysState.sys_fcntl s3' e3 fd GzOpenM.F_SETFD (Z.lor r3 GzOpenM.FD_CLOEXEC) = (r4, e4, s4'))
          by (rewrite fcntl_setfd_or; exact EQ4).
        pose proof INVd as INVq. destruct INVq as ((MIq & _) & _).
         
        walk_until 592 592.
        change (rw_cells psegsS m12 pb [CB (length path + 1) (zbytes (path ++ [0]))])
          with ((fun mm => rw_cells psegsS mm pb [CB (length path + 1) (zbytes (path ++ [0]))]) m12) in PSd.
        pose proof (munch_refl [(pa, pa + 248)] m12) as MUNX.
        pose proof (wmono_refl psegsS m12) as WMNX.
        zstep.
        cbv beta in PSd.
        match type of MUNX with _ _ _ ?mn =>
          assert (PS1 : rw_cells psegsS mn pb [CB (length path + 1) (zbytes (path ++ [0]))])
            by (apply (rw_cells_transport psegsS [(pa, pa + 248)] m12 mn pb _ PSd MUNX WMNX);
                cbn [Frame.disjoint_from cells_size csize]; rewrite Nat.add_0_r; split; [lia| exact I])
        end.
        pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INVd HTP HATOP
                      ltac:(lia) ltac:(lia) BLW0 WkS
                      (fun x Hx => munch1w _ _ _ _ x MUNX ltac:(cbv beta in Hx; lia)) WMNX MIq) as INV10.
        clear PSd MUNX WMNX INVd.
        walk_until 740 740.
         
        split_cb CSd 0%nat [4%nat; 12%nat; 8%nat].
        at_cell0 CSd 6%nat rw_cells_sizewant.
        split_cb CSd 10%nat [4%nat; 4%nat; 4%nat; 8%nat; 4%nat; 4%nat].
        split_cb CSd 18%nat [4%nat; 4%nat; 8%nat].
        split_cb CSd 24%nat [8%nat; 4%nat; 100%nat].
        rename INV10 into INV11.
        apply evt_done.
        eapply (join_end ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path _ d1
                  d2 st2 _ fc3 Ft kS kP pa pb gm fd
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  CSd CP PFb HPL INV11 LR1 EBL1 EBL2 EDS2 EDC2 A2d); try eassumption.
        intros res sF eF HT. unfold GzOpenM.gz_fd_flags. rewrite NB, CX.
        unfold ZIface.sbind, ZIface.sret, ZHooksS.gs0, ZHooksS.sys_step.
        repeat first [rewrite FDNE| rewrite EQ1m| rewrite EQ2m| rewrite EQ3m| rewrite EQ4m| progress unfold ZHooksS.sys_step|
                      progress cbn -[GzOpenM.gz_open_tail SysState.sys_fcntl GzOpenM.F_GETFL GzOpenM.F_SETFL
                                     GzOpenM.F_GETFD GzOpenM.F_SETFD O_NONBLOCK GzOpenM.FD_CLOEXEC]].
        rewrite A1. apply HT.
    ---  
        unfold GzOpenS.GZOPEN_TICKS in HAT.
        pose proof INV9 as INVq. destruct INVq as ((MIq & _) & _).
         
        walk_until 592 592.
        change (rw_cells psegsS m8 pb [CB (length path + 1) (zbytes (path ++ [0]))])
          with ((fun mm => rw_cells psegsS mm pb [CB (length path + 1) (zbytes (path ++ [0]))]) m8) in PS.
        pose proof (munch_refl [(pa, pa + 248)] m8) as MUNX.
        pose proof (wmono_refl psegsS m8) as WMNX.
        zstep.
        cbv beta in PS.
        match type of MUNX with _ _ _ ?mn =>
          assert (PS1 : rw_cells psegsS mn pb [CB (length path + 1) (zbytes (path ++ [0]))])
            by (apply (rw_cells_transport psegsS [(pa, pa + 248)] m8 mn pb _ PS MUNX WMNX);
                cbn [Frame.disjoint_from cells_size csize]; rewrite Nat.add_0_r; split; [lia| exact I])
        end.
        pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV9 HTP HATOP
                      ltac:(lia) ltac:(lia) BLW0 WkS
                      (fun x Hx => munch1w _ _ _ _ x MUNX ltac:(cbv beta in Hx; lia)) WMNX MIq) as INV10.
        clear PS MUNX WMNX INV9.
        walk_until 740 740.
         
        split_cb CS8 0%nat [4%nat; 12%nat; 8%nat].
        at_cell0 CS8 6%nat rw_cells_sizewant.
        split_cb CS8 10%nat [4%nat; 4%nat; 4%nat; 8%nat; 4%nat; 4%nat].
        split_cb CS8 18%nat [4%nat; 4%nat; 8%nat].
        split_cb CS8 24%nat [8%nat; 4%nat; 100%nat].
        assert (INV11 : cpost sp tp LB LBL (fun _ => False) lo m st2
                          (dsys d2 (DslZlibS.zt_sys (DState.d_t d2)) (DslZlibS.zt_errno (DState.d_t d2)))
                          _ (kP :: kS :: LBL) fc3 B) by (rewrite dsys_id; exact INV10).
        apply evt_done.
        eapply (join_end ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path _ d1
                  d2 st2 _ fc3 Ft kS kP pa pb gm fd
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  CS8 CP PFb HPL INV11 LR1 EBL1 EBL2 EDS2 EDC2 A2d); try eassumption.
        intros res sF eF HT. unfold GzOpenM.gz_fd_flags. rewrite NB, CX.
        unfold ZIface.sbind, ZIface.sret, ZHooksS.gs0, ZHooksS.sys_step.
        repeat first [rewrite FDNE| rewrite EQ1m| rewrite EQ2m| rewrite EQ3m| rewrite EQ4m| progress unfold ZHooksS.sys_step|
                      progress cbn -[GzOpenM.gz_open_tail SysState.sys_fcntl GzOpenM.F_GETFL GzOpenM.F_SETFL
                                     GzOpenM.F_GETFD GzOpenM.F_SETFD O_NONBLOCK GzOpenM.FD_CLOEXEC]].
        rewrite A1. apply HT.
  Qed.

   
  Lemma pblk_branch :
    forall (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a0 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (F : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (st : PState)
      (d : DS)
      (LB : list block)
      (LBL : list block)
      (path : list Z)
      (c0 : Z)
      (rest : list Z)
      (fd : Z)
      (lo : Z)
      (B : Z)
      (HPC : GzOpenS.cstr psegsS str_out m (bv_unsigned a0) path)
      (HP0 : 0 < bv_unsigned a0)
      (HPK : GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) path)
      (HPS : GzOpenSB.path_slackB psegsS SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) path)
      (HPL : Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX)
      (HFD : bv_signed a1 = fd)
      (HFS : gz_s32 fd)
      (MB : bytes_at psegsS m (bv_unsigned a2) (zbytes ((c0 :: rest) ++ [0])))
      (MF : Forall (λ c : Z, 0 < c < 256) (c0 :: rest))
      (HM0 : 0 < bv_unsigned a2)
      (HMK : GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2) (c0 :: rest))
      (CP : GzOpenS.cpre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B)
      (HRH : RHEAP st (LB ++ LBL) m)
      (HLR : lbl_relS (DState.d_blocks d) LBL)
      (HND : List.NoDup (map fst (DState.d_blocks d)))
      (HAUX : rauxv_okS m B)
      (HSPB : bv_unsigned sp <= B)
      (HSYS : TrampSysStmt.sys_cells psegsS SYS_B m (DslZlibS.zt_sys (DState.d_t d)))
      (m0 : mem)
      (ST : stk psegsS m0 lo (bv_unsigned sp))
      (LOD : lo <= bv_unsigned sp - GZOPEN_STACK_S)
      (MI : mem_inv psegsS m0)
      (HT164 : 164 <= bv_unsigned tp)
      (HSCH : sched_rep m d)
      (HATOP : ATOP <= lo)
      (HBRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)
      (HTP : tp = Z_to_bv 64 RATPS)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (HRA : bv_unsigned ra mod 2 = 0)
      (HFRM : frm0 fc)
      (HB47 : B <= 2 ^ 47)
      (HPRL : prelro0S m)
      (HLOC : GzCallP.gz_locale_ok psegsS m tp)
      (HS32 : 0 <= DState.d_sched32 d < 2 ^ 32)
      (HAN : 0 <= DState.d_alloc_n d)
      (HAT : DState.d_alloc_n d + GzOpenS.GZOPEN_TICKS < 2 ^ 31)
      (HCFG : Forall (λ b : Z, 0 <= b < 256) (DState.d_cfg d))
      (HIDS : GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d))
      (SPR : 0 <= bv_unsigned sp < 2 ^ Z.of_N 64)
      (HA0 : 140735332483072 <= ATOP)
      (HA1 : ATOP <= 140737479966720)
      (C80 : lo <= bv_unsigned sp - Z.of_nat 80)
      (junk : list byte)
      (FR : rw_cells psegsS m0 (bv_unsigned sp - 80) [CB 8 (firstn 8 junk); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (Bp : bv_unsigned a0 ≠ 0)
      (Bm : bv_unsigned a2 ≠ 0)
      (USP : bv_unsigned sp + -80 = bv_unsigned sp - 80)
      (S16 : (bv_unsigned sp - 80) mod 16 = 0)
      (DP80 : 80 <= GZOPEN_STACK_S)
      (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 80)) = bv_unsigned sp - 80)
      (DEN1 : DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d) = false)
      (a2r : option gzst)
      (g2r : ZHooksS.zgS)
      (L2 : ∀ l : list ZHooksD.zev, match gz_mode_of (c0 :: rest) with | Some gm => ZIface.sbind (ZHooksS.gh_malloc HK0 (Z.of_nat (length path) + 1)) (λ r2 : option (Prog.blk * (Z → Z)), match r2 with | Some (pblk, _) => if fd =? -1 then ZIface.sbind (ZHooksS.gh_open HK0 path (gz_oflag gm) GZ_OPEN_PERM) (λ fd' : Z, if fd' =? -1 then ZIface.sbind (ZHooksS.gh_free HK0 pblk) (λ _ : (), ZIface.sbind (ZHooksS.gh_free HK0 (Z.to_N (DState.d_alloc_n d))) (λ _ : (), ZIface.sret None)) else GzOpenM.gz_open_tail HK0 (Z.to_N (DState.d_alloc_n d)) pblk path gm fd') else ZIface.sbind (GzOpenM.gz_fd_flags HK0 gm fd) (λ _ : (), GzOpenM.gz_open_tail HK0 (Z.to_N (DState.d_alloc_n d)) pblk path gm fd) | None => ZIface.sbind (ZHooksS.gh_free HK0 (Z.to_N (DState.d_alloc_n d))) (λ _ : (), ZIface.sret None) end) | None => ZIface.sbind (ZHooksS.gh_free HK0 (Z.to_N (DState.d_alloc_n d))) (λ _ : (), ZIface.sret None) end {| GzWalkKitP.ZH.gs_tick := DslBytes.m32 (DState.d_alloc_n d + 1); GzWalkKitP.ZH.gs_sched32 := DState.d_sched32 d; GzWalkKitP.ZH.gs_cfg := DState.d_cfg d; GzWalkKitP.ZH.gs_sys := DslZlibS.zt_sys (DState.d_t d); GzWalkKitP.ZH.gs_errno := DslZlibS.zt_errno (DState.d_t d); GzWalkKitP.ZH.gs_log := l |} = Prog.MRet (a2r, {| GzWalkKitP.ZH.gs_tick := ZHooksS.gs_tick g2r; GzWalkKitP.ZH.gs_sched32 := DState.d_sched32 d; GzWalkKitP.ZH.gs_cfg := DState.d_cfg d; GzWalkKitP.ZH.gs_sys := ZHooksS.gs_sys g2r; GzWalkKitP.ZH.gs_errno := ZHooksS.gs_errno g2r; GzWalkKitP.ZH.gs_log := ZHooksS.gs_log g2r ++ l |}))
      (d1 : DS)
      (st1 : PState)
      (t0a : word)
      (t1a : word)
      (t2a : word)
      (a1a : word)
      (a2a : word)
      (a3a : word)
      (a4a : word)
      (a5a : word)
      (a6a : word)
      (a7a : word)
      (t3a : word)
      (t4a : word)
      (t5a : word)
      (t6a : word)
      (F1 : bvmap 5 word)
      (fc1 : bv 32)
      (m2 : mem)
      (pa : Z)
      (kS : block)
      (CP1 : cpost (Z_to_bv 64 (bv_unsigned sp - 80)) tp LB LBL (λ _ : Z, False) lo m0 st1 d1 m2 (kS :: LBL) fc1 B)
      (EB : Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)) = Z.to_N (DState.d_alloc_n d))
      (junkS : list byte)
      (AkS : blk_addr kS = pa)
      (SkS : blk_size kS = 248)
      (ED1 : d1 = DState.sd_alloc_n (DState.sd_t (DState.sd_blocks d ((Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)), (blk_id kS, 248)) :: DState.d_blocks d)) (GzMallocCalleeS.malloc_t d (DslZlibS.zt_errno (DState.d_t d)))) (DslBytes.m32 (DState.d_alloc_n d + 1)))
      (FR1 : F1 = F)
      (m3 : mem)
      (FR2 : rw_cells psegsS m3 (bv_unsigned sp + -80) [CB 8 (firstn 8 junk); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (STK2 : stk psegsS m3 (bv_unsigned sp - 80) (bv_unsigned sp))
      (A1 : DState.d_alloc_n d1 = DState.d_alloc_n d + 1)
      (RH2 : RHEAP st1 (LB ++ kS :: LBL) m2)
      (IkS : In kS (LB ++ kS :: LBL))
      (PS0 : 0 < pa)
      (PSB : pa + 248 <= ATOP)
      (Bs : pa ≠ 0)
      (MI2 : mem_inv psegsS m3)
      (BLW0 : ∀ k : block, In k (LB ++ LBL) → blk_addr k + blk_size k <= ATOP)
      (MF0 : Forall (λ c : Z, 0 < c < 256) (c0 :: rest))
      (Hc0 : 0 < c0 < 256)
      (Hrest : Forall (λ c : Z, 0 < c < 256) rest)
      (Bc0 : c0 ≠ 0)
      (g' : gzmode)
      (m4 : mem)
      (T5' : word)
      (T6' : word)
      (E1 : gz_scan (c0 :: rest) gm_init = Some g')
      (OK4 : scan_ok g')
      (gm : gzmode)
      (m5 : mem)
      (A2 : word)
      (EF : gz_mode_fin g' = Some gm)
      (PB : bytes_at psegsS m (bv_unsigned a0) (zbytes (path ++ [0])))
      (PF : Forall (λ c : Z, 0 < c < 256) path)
      (bP : block)
      (IbP : In bP (LB ++ LBL))
      (BP0 : blk_addr bP <= bv_unsigned a0)
      (BP1 : bv_unsigned a0 + Z.of_nat (length path) + 1 <= blk_addr bP + blk_size bP)
      (IbP' : In bP (LB ++ kS :: LBL))
      (x0 : word)
      (x1 : word)
      (x2 : word)
      (xa1 : word)
      (xa2 : word)
      (xa3 : word)
      (xa4 : word)
      (xa5 : word)
      (xa6 : word)
      (xa7 : word)
      (x3 : word)
      (x4 : word)
      (x5 : word)
      (x6 : word)
      (mS : mem)
      (INVS : cpost sp tp LB LBL (λ _ : Z, False) lo m st1 d1 mS (kS :: LBL) fc1 B)
      (FRS : rw_cells psegsS mS (bv_unsigned sp - 80) [CB 8 (firstn 8 junk); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (CSS : rw_cells psegsS mS pa [CB 24 (firstn 24 (firstn 120 junkS)); C4 (Z_to_bv 64 (gm_mode gm)); CB 12 (firstn 12 (skipn 28 (firstn 120 junkS))); C8 (Z_to_bv 64 35184372088832); CB 16 (firstn 16 (skipn 20 (skipn 28 (firstn 120 junkS)))); C4 (Z_to_bv 64 (gm_direct gm)); CB 28 (firstn 28 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS))))); C4 (Z_to_bv 64 (gm_level gm)); C4 (Z_to_bv 64 (gm_strategy gm)); CB 16 (skipn 36 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS))))); C4 (Z_to_bv 64 0); CB 4 (firstn 4 (skipn 124 junkS)); C8 (Z_to_bv 64 0); CB 112 (skipn 12 (skipn 124 junkS))])
      (EDS1 : DState.d_sched32 d1 = DState.d_sched32 d)
      (EDC1 : DState.d_cfg d1 = DState.d_cfg d)
      (NLEN : bv_unsigned (Z_to_bv 64 (Z.of_nat (length (zbytes path)) + 1)) = Z.of_nat (length path) + 1)
      (DEN2 : DslState.aef_bit (DState.d_sched32 d1) (DslState.sched_ext (DState.d_cfg d1)) (DState.d_alloc_n d1) = false)
      (a3r : option gzst)
      (g3r : ZHooksS.zgS)
      (L3 : ∀ l : list ZHooksD.zev, (if fd =? -1 then ZIface.sbind (ZHooksS.gh_open HK0 path (gz_oflag gm) GZ_OPEN_PERM) (λ fd' : Z, if fd' =? -1 then ZIface.sbind (ZHooksS.gh_free HK0 (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1)))) (λ _ : (), ZIface.sbind (ZHooksS.gh_free HK0 (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)))) (λ _ : (), ZIface.sret None)) else GzOpenM.gz_open_tail HK0 (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))) (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1))) path gm fd') else ZIface.sbind (GzOpenM.gz_fd_flags HK0 gm fd) (λ _ : (), GzOpenM.gz_open_tail HK0 (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))) (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1))) path gm fd)) {| GzWalkKitP.ZH.gs_tick := DslBytes.m32 (ZHooksS.gs_tick (ZHooksS.gs0 d1) + 1); GzWalkKitP.ZH.gs_sched32 := DState.d_sched32 d1; GzWalkKitP.ZH.gs_cfg := DState.d_cfg d1; GzWalkKitP.ZH.gs_sys := ZHooksS.gs_sys (ZHooksS.gs0 d1); GzWalkKitP.ZH.gs_errno := ZHooksS.gs_errno (ZHooksS.gs0 d1); GzWalkKitP.ZH.gs_log := l |} = Prog.MRet (a3r, {| GzWalkKitP.ZH.gs_tick := ZHooksS.gs_tick g3r; GzWalkKitP.ZH.gs_sched32 := DState.d_sched32 d1; GzWalkKitP.ZH.gs_cfg := DState.d_cfg d1; GzWalkKitP.ZH.gs_sys := ZHooksS.gs_sys g3r; GzWalkKitP.ZH.gs_errno := ZHooksS.gs_errno g3r; GzWalkKitP.ZH.gs_log := ZHooksS.gs_log g3r ++ l |}))
      (d2 : DS)
      (st2 : PState)
      (t0c : word)
      (t1c : word)
      (t2c : word)
      (a1c : word)
      (a2c : word)
      (a3c : word)
      (a4c : word)
      (a5c : word)
      (a6c : word)
      (a7c : word)
      (t3c : word)
      (t4c : word)
      (t5c : word)
      (t6c : word)
      (F2 : bvmap 5 word)
      (fc2 : bv 32)
      (m6 : mem)
      (pb : Z)
      (kP : block)
      (CP2 : cpost (Z_to_bv 64 (bv_unsigned sp - 80)) tp LB (kS :: LBL) (λ _ : Z, False) lo mS st2 d2 m6 (kP :: kS :: LBL) fc2 B)
      (EB2 : Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1)) = Z.to_N (DState.d_alloc_n d1))
      (junkP : list byte)
      (AkP : blk_addr kP = pb)
      (SkP : blk_size kP = Z.of_nat (length path) + 1)
      (ED2 : d2 = DState.sd_alloc_n (DState.sd_t (DState.sd_blocks d1 ((Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1)), (blk_id kP, Z.of_nat (length path) + 1)) :: DState.d_blocks d1)) (GzMallocCalleeS.malloc_t d1 (DslZlibS.zt_errno (DState.d_t d1)))) (DslBytes.m32 (DState.d_alloc_n d1 + 1)))
      (CSP : rw_cells psegsS m6 pb [CB (Z.to_nat (Z.of_nat (length path) + 1)) junkP])
      (FR2' : F2 = F1),
    implM psegsS
    (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
    (λ hk : GH,
    if fd =? -1
    then
    ZIface.sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM)
    (λ fd' : Z,
    if fd' =? -1
    then
    ZIface.sbind
    (ZHooksS.gh_free hk
    (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1))))
    (λ _ : (),
    ZIface.sbind
    (ZHooksS.gh_free hk
    (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))))
    (λ _ : (), ZIface.sret None))
    else
    GzOpenM.gz_open_tail hk
    (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)))
    (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1))) path gm fd')
    else
    ZIface.sbind (GzOpenM.gz_fd_flags hk gm fd)
    (λ _ : (),
    GzOpenM.gz_open_tail hk
    (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)))
    (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1))) path gm fd))
    d2)
    st2
    (GzOpenS.gz_open_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS bmapS gz_defrep gz_infrep ra sp gp tp s0 s1 s2 s3
    s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
    (MS
    (mkR (Z_to_bv 64 (AddrPS.f_gz_open + 476)) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0c
    t1c t2c a0 (Z_to_bv 64 (Z.of_nat (length (zbytes path)) + 1))
    (Z_to_bv 64 pb) a1c a2c a3c a4c a5c a6c a7c
    (Z_to_bv 64 31153) a1 (Z_to_bv 64 (gm_flags gm))
    (Z_to_bv 64 2048) (Z_to_bv 64 pa) (Z_to_bv 64 (oflag_base gm)) s8
    s9 s10 s11 t3c t4c t5c t6c)
    F2 (Z_to_bv 64 (AddrPS.f_gz_open + 476)) fc2 None m6 (seg_rom psegsS)).
  Proof using All.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL path c0 rest fd lo B HPC HP0 HPK HPS HPL HFD HFS MB MF HM0 HMK CP HRH HLR HND HAUX HSPB HSYS m0 ST LOD MI HT164 HSCH HATOP HBRK HTP SP16 HRA HFRM HB47 HPRL HLOC HS32 HAN HAT HCFG HIDS SPR HA0 HA1 C80 junk FR Bp Bm USP S16 DP80 USP' DEN1 a2r g2r L2 d1 st1 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a F1 fc1 m2 pa kS CP1 EB junkS AkS SkS ED1 FR1 m3 FR2 STK2 A1 RH2 IkS PS0 PSB Bs MI2 BLW0 MF0 Hc0 Hrest Bc0 g' m4 T5' T6' E1 OK4 gm m5 A2 EF PB PF bP IbP BP0 BP1 IbP' x0 x1 x2 xa1 xa2 xa3 xa4 xa5 xa6 xa7 x3 x4 x5 x6 mS INVS FRS CSS EDS1 EDC1 NLEN DEN2 a3r g3r L3 d2 st2 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c F2 fc2 m6 pb kP CP2 EB2 junkP AkP SkP ED2 CSP FR2'.
     
    assert (FR6 : rw_cells psegsS m6 (bv_unsigned sp - 80)
                    [CB 8 (firstn 8 junk); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP2 USP'); [| exact FRS]. intros a Ha.
      cbn [cells_size csize] in Ha.
      split; [tauto| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP80 CP a ltac:(lia))]. }
    pose proof INVS as INVS''. destruct INVS'' as ((_ & _ & _ & RHS & _) & _).
    assert (CS6 : rw_cells psegsS m6 pa
      [CB 24 (firstn 24 (firstn 120 junkS)); C4 (Z_to_bv 64 (gm_mode gm));
       CB 12 (firstn 12 (skipn 28 (firstn 120 junkS))); C8 (Z_to_bv 64 35184372088832);
       CB 16 (firstn 16 (skipn 20 (skipn 28 (firstn 120 junkS)))); C4 (Z_to_bv 64 (gm_direct gm));
       CB 28 (firstn 28 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS)))));
       C4 (Z_to_bv 64 (gm_level gm)); C4 (Z_to_bv 64 (gm_strategy gm));
       CB 16 (skipn 36 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS)))));
       C4 (Z_to_bv 64 0); CB 4 (firstn 4 (skipn 124 junkS));
       C8 (Z_to_bv 64 0); CB 112 (skipn 12 (skipn 124 junkS))]).
    { assert (HkS : forall x, pa <= x < pa + 248 -> GzCallP.gz_in_blks (LB ++ kS :: LBL) x)
        by (intros x Hx; exists kS; split; [exact IkS| lia]).
      apply (keep_blk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kS CP2 IkS); [lia| cbn [cells_size csize]; lia| | exact CSS].
      intros a Ha. cbn [cells_size csize] in Ha. split; [tauto|]. rewrite HTP.
      exact (GZ_HEAP_APART_XSYS _ _ _ a RHS (HkS a ltac:(lia))). }
    assert (STK6 : stk psegsS m6 (bv_unsigned sp - 80) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsS m6 _ _ FR6) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 80 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0)))))))))))
        with (bv_unsigned sp) in SK by lia. exact SK. }
    assert (A2d : DState.d_alloc_n d2 = DState.d_alloc_n d + 2).
    { rewrite ED2. cbn. rewrite A1, m32_small by (unfold GzOpenS.GZOPEN_TICKS in HAT; lia). lia. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP80 CP INVS (fun a H => False_ind _ H)
                  (fun i _ H => H) EDS1 EDC1 ltac:(lia) ltac:(unfold GzOpenS.GZOPEN_TICKS in HAT; lia) CP2 STK6)
      as INV6.
     
    pose proof CP2 as CP2'. destruct CP2' as ((MI6 & _ & _ & RH6 & _) & _).
    assert (IkP : In kP (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; left; reflexivity).
    pose proof (GZ_RHEAP_POS0 _ _ _ _ RH6 IkP) as PB0.
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RH6 IkP) as (_ & _ & PBB).
    rewrite AkP in PB0, PBB. rewrite SkP in PBB.
    rewrite <- USP in FR6.
    clear INVS FRS CSS RHS.
     
    assert (PAD : pb + (Z.of_nat (length path) + 1) <= pa \/ pa + 248 <= pb).
    { assert (AP : blk_addr kP + blk_size kP <= blk_addr kS \/ blk_addr kS + blk_size kS <= blk_addr kP).
      { apply ivl_apart; [rewrite SkP; lia| rewrite SkS; lia|]. intros x Hx Hb.
        destruct (fresh_apart _ _ _ _ _ x RH6 Hx) as [_ Hn]. apply Hn. exists kS. split; [exact IkS| exact Hb]. }
      rewrite AkP, SkP, AkS, SkS in AP. exact AP. }
    pose proof CSP as CSP0.
    change (rw_cells psegsS m6 pb [CB (Z.to_nat (Z.of_nat (length path) + 1)) junkP])
      with ((fun mm => rw_cells psegsS mm pb [CB (Z.to_nat (Z.of_nat (length path) + 1)) junkP]) m6) in CSP0.
    pose proof (munch_refl [(pa, pa + 248)] m6) as MUN6.
    pose proof (wmono_refl psegsS m6) as WMN6.
    to_evtP.
     
    zstep.
    cbv beta in CSP0.
    assert (CSP1 : rw_cells psegsS m1 pb [CB (Z.to_nat (Z.of_nat (length path) + 1)) junkP]).
    { apply (rw_cells_transport psegsS [(pa, pa + 248)] m6 m1 pb _ CSP0 MUN6 WMN6).
      cbn [Frame.disjoint_from cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. split; [lia| exact I]. }
    clear PAD CSP0.
    zstep.
    rewrite (bv_eqb_lits_ne pb 0 ltac:(clear - PB0 PBB HA1; lia) ltac:(lia) ltac:(clear - PB0; lia)). if_lit.
    

    zstep. zstep. zstep. zstep. zstep.
    

    assert (WkS : forall a, pa <= a < pa + 248 ->
              GzCallP.gz_in_blks (kP :: kS :: LBL) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct (fresh_apart _ _ _ _ _ a RH2 ltac:(rewrite AkS, SkS; lia)) as [(k & Hk & Hka) Hn].
      split; [exists k; split; [right; exact Hk| exact Hka]| exact Hn]. }
    pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV6 HTP HATOP ltac:(lia)
                  ltac:(lia) BLW0 WkS
                  (fun x Hx => munch1w _ _ _ _ x MUN6 ltac:(cbv beta in Hx; lia)) WMN6 MI6) as INV7.
    pose proof INV7 as INV7'. destruct INV7' as ((_ & ST7 & _ & RH7 & _) & (FRM7 & _) & _).
    pose proof (kept_bytes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV7
                  (fun x _ H => match H with or_introl h => h | or_intror h => h end) HPK PB) as PB7.
    assert (IbP2 : In bP (LB ++ kP :: kS :: LBL)).
    { apply in_app_or in IbP. apply in_or_app. destruct IbP as [H|H]; [left; exact H| right; right; right; exact H]. }
    destruct (GZ_RD8 _ _ _ bP (bv_unsigned a0 + Z.of_nat (length path) + 1) RH7 IbP2 ltac:(lia))
      as (slk & SB & SL1 & SL2).
    assert (PBS : bytes_at psegsS m1 (bv_unsigned a0) (zbytes path ++ Z_to_bv 8 0 :: slk)).
    { replace (zbytes path ++ Z_to_bv 8 0 :: slk) with (zbytes (path ++ [0]) ++ slk)
        by (unfold zbytes; rewrite map_app, <- app_assoc; reflexivity).
      apply (proj2 (Mem.bytes_at_app psegsS m1 _ _ _)). split; [exact PB7|].
      unfold zbytes. rewrite length_map, length_app. cbn [length].
      replace (bv_unsigned a0 + Z.of_nat (length path + 1)) with (bv_unsigned a0 + Z.of_nat (length path) + 1)
        by lia.
      exact SB. }
    destruct (GZ_RHEAP_SSP0 _ _ _ RH7) as [canary SSP7].
    pose proof (bv_unsigned_in_range _ a0) as A0R. unfold bv_modulus in A0R.
    

    eapply evt_cut.
    { refine (F_snprintf3L.snprintf3L_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F2 fc2 m1
                pb (Z.of_nat (length path) + 1) fmt_addr junkP [37; 115; 0] []
                [Printf_model.PA_s path] [[]; []; path] (Prelim.zlength path)
                (bv_unsigned sp - 80 - snprintf_c_proof_r2.SNP_DEPTH) canary
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
      - reflexivity.
      - unfold zbytes. rewrite length_map. reflexivity.
      - reflexivity.
      - exact CSP1.
      - apply (Mem.ro_bytes_at psegsS m1 _ _ MI6); [| | exact fmt_ro];
          apply (proj1 (Z.leb_le _ _)); vm_compute; reflexivity.
      - repeat constructor; lia.
      - vm_compute. reflexivity.
      - cbn [u64s]. apply Mem.bytes_at_nil. rewrite unsigned_lit by lia. lia.
      - cbn [ArgsOkD.args_okd app]. split; [| exact I]. unfold ArgsOkD.arg_okd.
        exists slk. unfold Prelim.zlength.
        split; [exact PBS|]. split; [exact PF|].
        split; [exact (pad8_le _ _ _ BP1 SL1)|]. split; [lia|].
        split; [left; unfold snprintf_c_proof_r2.SNP_DEPTH in *; lia|]. split; [lia|].
         
        assert (AP : blk_addr kP + blk_size kP <= blk_addr bP \/ blk_addr bP + blk_size bP <= blk_addr kP).
        { apply ivl_apart; [rewrite SkP; lia| lia|]. intros x Hx Hb.
          destruct (fresh_apart _ _ _ _ _ x RH7 Hx) as [_ Hn]. apply Hn. exists bP. split; [| exact Hb].
          apply in_app_or in IbP. apply in_or_app. destruct IbP as [H|H]; [left; exact H| right; right; exact H]. }
        rewrite AkP, SkP in AP. destruct AP as [AP|AP]; [right; lia| left].
        pose proof (GZ_AL16 _ _ _ _ RH7 IkP) as A16. rewrite AkP in A16.
        pose proof (ceil8_le _ _ AP A16). lia.
      - apply printf_pieces_s1. unfold Prelim.zlength, FmtFp.INT_MAX, GzPathS.GZ_PATH_MAX in *. lia.
      - reflexivity.
      - rewrite unsigned_lit by lia.
        destruct (Frame.stk_split psegsS m1 lo (bv_unsigned sp - 80) (bv_unsigned sp) ST7 ltac:(lia)) as [STa _].
        replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia.
        destruct (Frame.stk_split psegsS m1 lo (bv_unsigned sp - 80 - snprintf_c_proof_r2.SNP_DEPTH)
                    (bv_unsigned sp - 80) STa ltac:(unfold snprintf_c_proof_r2.SNP_DEPTH in *; lia)) as [_ STb].
        exact STb.
      - rewrite unsigned_lit by lia.
        unfold snprintf_c_proof_r2.SNP_DEPTH, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_snprintf.SNP_DEPTH in *.
        lia.
      - unfold StdioFiles.GLOBALS_TOP, snprintf_c_proof_r2.SNP_DEPTH in *. lia.
      - exact SSP7.
      - exact MI6.
      - exact FRM7.
      - apply (proj1 (Z.leb_le _ _)). vm_compute. reflexivity.
      - apply (proj1 (Z.leb_le _ _)). vm_compute. reflexivity.
      - lia.
      - pose proof (GZ_RHEAP_IMG0 _ _ _ _ RH7 IkP) as PBI. rewrite AkP, SkP in PBI.
        destruct PBI as [H|H]; [right; split; [lia| exact H]| left; exact H].
      - unfold snprintf_c_proof_r2.SNP_DEPTH in *. lia.
      - rewrite unsigned_lit by lia. lia. }
    intros msF (z0 & z1 & z2 & za1 & za2 & za3 & za4 & za5 & za6 & za7 & z3 & z4 & z5 & z6 & Ft & fc3 & junk3 & m8
                & EF8 & MU8 & WM8 & MI8 & FRM8 & FT8 & ST8 & SSP8 & CB8).
    subst msF. rpc.
    rewrite unsigned_lit in MU8, ST8 by (clear - SPR LOD HATOP HA0 DP80; lia).
    set (lo' := bv_unsigned sp - 80 - snprintf_c_proof_r2.SNP_DEPTH) in *.
    assert (LO' : bv_unsigned sp - GZOPEN_STACK_S <= lo' /\ lo' + 80 <= bv_unsigned sp)
      by (clear - HDSNP; unfold lo', snprintf_c_proof_r2.SNP_DEPTH in *; lia).
     
    destruct (Frame.stk_split psegsS m1 lo (bv_unsigned sp - 80) (bv_unsigned sp) ST7
                ltac:(clear - LOD DP80; lia)) as [STa _].
    destruct (Frame.stk_split psegsS m1 lo lo' (bv_unsigned sp - 80) STa ltac:(clear - LOD LO'; lia)) as [STl _].
    assert (STl8 : stk psegsS m8 lo lo').
    { apply (Frame.stk_transport_disjoint psegsS _ m1 m8 lo lo' STl MU8 WM8).
      cbn [Frame.disjoint_from]. clear - PBB HATOP. split; [lia| split; [lia| exact I]]. }
    assert (FR8 : rw_cells psegsS m8 (bv_unsigned sp + -80)
                    [CB 8 (firstn 8 junk); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_transport psegsS _ m1 m8 _ _ FR6 MU8 WM8).
      cbn [Frame.disjoint_from cells_size csize]. clear - PBB HATOP LOD DP80. split; [lia| split; [lia| exact I]]. }
    assert (STK8 : stk psegsS m8 lo (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsS m8 _ _ FR8) as SKF. cbn [cells_size csize] in SKF.
      replace (bv_unsigned sp + -80 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0)))))))))))
        with (bv_unsigned sp) in SKF by (clear; lia).
      apply (Frame.stk_merge psegsS m8 lo (bv_unsigned sp + -80) (bv_unsigned sp)); [| exact SKF|
        clear - LOD DP80; lia].
      exact (Frame.stk_merge psegsS m8 lo lo' (bv_unsigned sp + -80) STl8 ST8 ltac:(clear - LOD LO'; lia)). }
     
    assert (WkP : forall a, pb <= a < pb + (Z.of_nat (length path) + 1) ->
              GzCallP.gz_in_blks (kP :: kS :: LBL) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct (fresh_apart _ _ _ _ _ a RH7 ltac:(rewrite AkP, SkP; lia)) as [Hin Hn].
      split; [exact Hin|]. intros (k & Hk & Hka). apply Hn. exists k. split; [| exact Hka].
      apply in_app_or in Hk. apply in_or_app. destruct Hk as [H|H]; [left; exact H| right; right; exact H]. }
    pose proof (cpost_hstore2 GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS _ _ _ _ _ sp tp LB LBL _ lo m st2 d2 m1
                  (kP :: kS :: LBL) fc2 B m8 (fun a => pb <= a < pb + (Z.of_nat (length path) + 1))
                  ltac:(lia) CP INV7 BLW0 WkP) as INV8.
    assert (EQ8 : forall x : word, ~ (pb <= bv_unsigned x < pb + (Z.of_nat (length path) + 1)) ->
                    ~ (bv_unsigned sp - GZOPEN_STACK_S <= bv_unsigned x < bv_unsigned sp) -> m8 x = m1 x).
    { intros x Hn Hs. apply MU8. cbn [Frame.outside]. clear - Hn Hs LO'. split; [lia| split; [lia| exact I]]. }
    specialize (INV8 EQ8 WM8 MI8 STK8).
    pose proof (cpost_fc _ _ _ _ _ _ _ _ _ _ _ _ fc3 _ INV8 FRM8) as INV8f.
    clear INV8 STa STl STl8 EQ8.
     
    assert (PAD : pb + (Z.of_nat (length path) + 1) <= pa \/ pa + 248 <= pb).
    { assert (AP : blk_addr kP + blk_size kP <= blk_addr kS \/ blk_addr kS + blk_size kS <= blk_addr kP).
      { apply ivl_apart; [rewrite SkP; lia| rewrite SkS; lia|]. intros x Hx Hb.
        destruct (fresh_apart _ _ _ _ _ x RH7 Hx) as [_ Hn]. apply Hn. exists kS. split; [exact IkS| exact Hb]. }
      rewrite AkP, SkP, AkS, SkS in AP. exact AP. }
    assert (DJ8 : Frame.disjoint_from [(lo', bv_unsigned sp + -80); (pb, pb + (Z.of_nat (length path) + 1))] pa 248).
    { cbn [Frame.disjoint_from]. clear - PAD PSB HATOP LOD LO'. split; [lia| split; [lia| exact I]]. }
    pose proof (rw_cells_transport psegsS _ m1 m8 pa _ CS6 MU8 WM8 DJ8) as CS8.
    clear PAD DJ8 MU8 ST8 SSP7 SSP8 canary PBS SB SL1 SL2 slk PB7 IbP2 A0R FRM7 ST7 INV7 WkS WkP CSP1 MUN6 WMN6
      MI6 INV6 FR6 STK6 CP2 L3 CS6 STK8 RH6 RH7.
     
    assert (A1W : a1 = Z_to_bv 64 fd) by (rewrite <- HFD; symmetry; apply bv_eq_signed; rewrite Z_to_bv_signed; apply bv_swrap_bv_signed).
    unfold gz_s32 in HFS.
    

    pose proof (cpost_weaken _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV8f
                  (fun a H => match H with or_introl h => h | or_intror h => h end)) as INV9.
    clear INV8f.
    assert (EDS2 : DState.d_sched32 d2 = DState.d_sched32 d) by (rewrite ED2; cbn; exact EDS1).
    assert (EDC2 : DState.d_cfg d2 = DState.d_cfg d) by (rewrite ED2; cbn; exact EDC1).
    assert (EBL1 : DState.d_blocks d1
                  = (Z.to_N (DState.d_alloc_n d), (blk_id kS, 248)) :: DState.d_blocks d)
      by (rewrite ED1; reflexivity).
    assert (EBL2 : DState.d_blocks d2
                  = (Z.to_N (DState.d_alloc_n d + 1), (blk_id kP, Z.of_nat (length path) + 1))
                    :: DState.d_blocks d1)
      by (rewrite ED2; cbn; rewrite A1; reflexivity).
    pose proof CP1 as CP1'. destruct CP1' as ((_ & _ & _ & _ & LR1 & _) & _).
    pose proof INV9 as INV9'. destruct INV9' as ((_ & _ & _ & RH9 & _) & _).
    assert (IkS9 : In kS (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; right; left; reflexivity).
    assert (ND9 : List.NoDup (map blk_id (kP :: kS :: LBL))).
    { pose proof (GZ_RHEAP_NODUP _ _ _ RH9) as N0. rewrite map_app in N0. exact (nodup_app_r' _ _ N0). }
    assert (NE9 : blk_id kP <> blk_id kS).
    { intros E. apply NoDup_cons_iff in ND9. destruct ND9 as [NI _]. apply NI. left. exact (eq_sym E). }
    assert (PAD : pb + (Z.of_nat (length path) + 1) <= pa \/ pa + 248 <= pb).
    { destruct (GZ_RHEAP_DISJ _ _ _ kP kS RH9 IkP IkS9 NE9) as [HD|HD];
        rewrite ?AkP, ?SkP, ?AkS, ?SkS in HD; [left| right]; lia. }
    assert (EC : concat [[]; []; path] = path) by (cbn; apply app_nil_r).
    rewrite EC in CB8. unfold Prelim.zlength in CB8.
    replace (Z.min (Z.of_nat (length path)) (Z.of_nat (length path) + 1 - 1)) with (Z.of_nat (length path))
      in CB8 by lia.
    replace (Z.to_nat (Z.of_nat (length path) + 1 - 1 - Z.of_nat (length path))) with 0%nat in CB8 by lia.
    rewrite Nat2Z.id, firstn_all in CB8.
    assert (PS : rw_cells psegsS m8 pb [CB (length path + 1) (zbytes (path ++ [0]))]).
    { pose proof CB8 as W8. destruct W8 as [[WF8 _] _]. cbn [cells_wf cell_wf] in WF8.
      destruct WF8 as (_ & _ & LJ3 & _). destruct junk3; [| discriminate LJ3].
      apply (rw_cells_rebytes _ _ _ _ CB8).
      - cbn [cells_wf cell_wf]. unfold zbytes. rewrite length_map, length_app. cbn [length]. split; [lia| exact I].
      - cbn [cells_bytes cbytes]. unfold zbytes, F_fmt_fp_lib.zb. rewrite map_app, !app_nil_r. reflexivity.
      - cbn [cells_size csize]. lia. }
    clear CB8.
    pose proof (fin_okP g' gm OK4 EF) as FOK.
    assert (PFb : Forall (fun c => 0 < c < 256) path).
    { unfold GzOpenS.cstr, GzCallP.cstr_at in HPC. exact (proj1 (proj2 HPC)). }
    assert (FXF : forall k, bv_unsigned k <> 10 ->
              LinuxProcessSemantics.Riscv.Sem.reg_get Ft k = LinuxProcessSemantics.Riscv.Sem.reg_get F k).
    { intros k Hk. rewrite (FT8 k Hk), FR2', FR1. reflexivity. }
    assert (PAF : pa + 248 <= bv_unsigned sp + -80) by lia.
    assert (PBF : pb + (Z.of_nat (length path) + 1) <= bv_unsigned sp + -80) by lia.
    assert (WkS : forall a, pa <= a < pa + 248 ->
              GzCallP.gz_in_blks (kP :: kS :: LBL) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct (fresh_apart _ _ _ _ _ a RH2 ltac:(rewrite AkS, SkS; lia)) as [_ Hn].
      split; [exists kS; split; [right; left; reflexivity| rewrite AkS, SkS; lia]| exact Hn]. }
     
    zstep. zstep.
    destruct (Z.eqb_spec fd (-1)) as [FD1|FD1].
    **  
       rewrite A1W.
       replace (bv_eqb (Z_to_bv 64 fd) (Z_to_bv 64 (-1))) with true
         by (rewrite FD1; symmetry; unfold bv_eqb; apply Z.eqb_refl).
       if_lit.
       pose proof FOK as FOK'. destruct FOK' as ([FM|[FM|FM]] & _).
       --- eapply gzopen_rd; try eassumption; lia.
       --- eapply gzopen_wr; try eassumption; lia.
       --- eapply gzopen_ap; try eassumption; lia.
    **  
       rewrite A1W, (bv_eqb_s32_ne fd (-1) HFS ltac:(lia) FD1). if_lit.
       eapply gzdopen_br; try eassumption; lia.
  Qed.

   
  Lemma accept_branch :
    forall (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a0 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (F : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (st : PState)
      (d : DS)
      (LB : list block)
      (LBL : list block)
      (path : list Z)
      (c0 : Z)
      (rest : list Z)
      (fd : Z)
      (lo : Z)
      (B : Z)
      (HPC : GzOpenS.cstr psegsS str_out m (bv_unsigned a0) path)
      (HP0 : 0 < bv_unsigned a0)
      (HPK : GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) path)
      (HPS : GzOpenSB.path_slackB psegsS SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) path)
      (HPL : Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX)
      (HFD : bv_signed a1 = fd)
      (HFS : gz_s32 fd)
      (MB : bytes_at psegsS m (bv_unsigned a2) (zbytes ((c0 :: rest) ++ [0])))
      (MF : Forall (λ c : Z, 0 < c < 256) (c0 :: rest))
      (HM0 : 0 < bv_unsigned a2)
      (HMK : GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2) (c0 :: rest))
      (CP : GzOpenS.cpre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B)
      (HRH : RHEAP st (LB ++ LBL) m)
      (HLR : lbl_relS (DState.d_blocks d) LBL)
      (HND : List.NoDup (map fst (DState.d_blocks d)))
      (HAUX : rauxv_okS m B)
      (HSPB : bv_unsigned sp <= B)
      (HSYS : TrampSysStmt.sys_cells psegsS SYS_B m (DslZlibS.zt_sys (DState.d_t d)))
      (m0 : mem)
      (ST : stk psegsS m0 lo (bv_unsigned sp))
      (LOD : lo <= bv_unsigned sp - GZOPEN_STACK_S)
      (MI : mem_inv psegsS m0)
      (HT164 : 164 <= bv_unsigned tp)
      (HSCH : sched_rep m d)
      (HATOP : ATOP <= lo)
      (HBRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)
      (HTP : tp = Z_to_bv 64 RATPS)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (HRA : bv_unsigned ra mod 2 = 0)
      (HFRM : frm0 fc)
      (HB47 : B <= 2 ^ 47)
      (HPRL : prelro0S m)
      (HLOC : GzCallP.gz_locale_ok psegsS m tp)
      (HS32 : 0 <= DState.d_sched32 d < 2 ^ 32)
      (HAN : 0 <= DState.d_alloc_n d)
      (HAT : DState.d_alloc_n d + GzOpenS.GZOPEN_TICKS < 2 ^ 31)
      (HCFG : Forall (λ b : Z, 0 <= b < 256) (DState.d_cfg d))
      (HIDS : GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d))
      (SPR : 0 <= bv_unsigned sp < 2 ^ Z.of_N 64)
      (HA0 : 140735332483072 <= ATOP)
      (HA1 : ATOP <= 140737479966720)
      (C80 : lo <= bv_unsigned sp - Z.of_nat 80)
      (ST80 : stk psegsS m0 lo (bv_unsigned sp - 80))
      (junk : list byte)
      (MUN : munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m0)
      (WM : wmono psegsS m m0)
      (FR : rw_cells psegsS m0 (bv_unsigned sp - 80) [CB 8 (firstn 8 junk); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (Bp : bv_unsigned a0 ≠ 0)
      (Bm : bv_unsigned a2 ≠ 0)
      (USP : bv_unsigned sp + -80 = bv_unsigned sp - 80)
      (S16 : (bv_unsigned sp - 80) mod 16 = 0)
      (DP80 : 80 <= GZOPEN_STACK_S)
      (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 80)) = bv_unsigned sp - 80)
      (INV0 : cpost sp tp LB LBL (λ _ : Z, False) lo m st d m0 LBL fc B)
      (CPM : ∀ ra2 : word, bv_unsigned ra2 mod 2 = 0 → cpre TMALLOC_STACK_S 1 m0 st d LB LBL ra2 (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B)
      (DEN1 : DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d) = false)
      (a2r : option gzst)
      (g2r : ZHooksS.zgS)
      (L2 : ∀ l : list ZHooksD.zev, match gz_mode_of (c0 :: rest) with | Some gm => ZIface.sbind (ZHooksS.gh_malloc HK0 (Z.of_nat (length path) + 1)) (λ r2 : option (Prog.blk * (Z → Z)), match r2 with | Some (pblk, _) => if fd =? -1 then ZIface.sbind (ZHooksS.gh_open HK0 path (gz_oflag gm) GZ_OPEN_PERM) (λ fd' : Z, if fd' =? -1 then ZIface.sbind (ZHooksS.gh_free HK0 pblk) (λ _ : (), ZIface.sbind (ZHooksS.gh_free HK0 (Z.to_N (DState.d_alloc_n d))) (λ _ : (), ZIface.sret None)) else GzOpenM.gz_open_tail HK0 (Z.to_N (DState.d_alloc_n d)) pblk path gm fd') else ZIface.sbind (GzOpenM.gz_fd_flags HK0 gm fd) (λ _ : (), GzOpenM.gz_open_tail HK0 (Z.to_N (DState.d_alloc_n d)) pblk path gm fd) | None => ZIface.sbind (ZHooksS.gh_free HK0 (Z.to_N (DState.d_alloc_n d))) (λ _ : (), ZIface.sret None) end) | None => ZIface.sbind (ZHooksS.gh_free HK0 (Z.to_N (DState.d_alloc_n d))) (λ _ : (), ZIface.sret None) end {| GzWalkKitP.ZH.gs_tick := DslBytes.m32 (DState.d_alloc_n d + 1); GzWalkKitP.ZH.gs_sched32 := DState.d_sched32 d; GzWalkKitP.ZH.gs_cfg := DState.d_cfg d; GzWalkKitP.ZH.gs_sys := DslZlibS.zt_sys (DState.d_t d); GzWalkKitP.ZH.gs_errno := DslZlibS.zt_errno (DState.d_t d); GzWalkKitP.ZH.gs_log := l |} = Prog.MRet (a2r, {| GzWalkKitP.ZH.gs_tick := ZHooksS.gs_tick g2r; GzWalkKitP.ZH.gs_sched32 := DState.d_sched32 d; GzWalkKitP.ZH.gs_cfg := DState.d_cfg d; GzWalkKitP.ZH.gs_sys := ZHooksS.gs_sys g2r; GzWalkKitP.ZH.gs_errno := ZHooksS.gs_errno g2r; GzWalkKitP.ZH.gs_log := ZHooksS.gs_log g2r ++ l |}))
      (d1 : DS)
      (st1 : PState)
      (t0a : word)
      (t1a : word)
      (t2a : word)
      (a1a : word)
      (a2a : word)
      (a3a : word)
      (a4a : word)
      (a5a : word)
      (a6a : word)
      (a7a : word)
      (t3a : word)
      (t4a : word)
      (t5a : word)
      (t6a : word)
      (F1 : bvmap 5 word)
      (fc1 : bv 32)
      (m2 : mem)
      (pa : Z)
      (kS : block)
      (CP1 : cpost (Z_to_bv 64 (bv_unsigned sp - 80)) tp LB LBL (λ _ : Z, False) lo m0 st1 d1 m2 (kS :: LBL) fc1 B)
      (EB : Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)) = Z.to_N (DState.d_alloc_n d))
      (junkS : list byte)
      (AkS : blk_addr kS = pa)
      (SkS : blk_size kS = 248)
      (ED1 : d1 = DState.sd_alloc_n (DState.sd_t (DState.sd_blocks d ((Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)), (blk_id kS, 248)) :: DState.d_blocks d)) (GzMallocCalleeS.malloc_t d (DslZlibS.zt_errno (DState.d_t d)))) (DslBytes.m32 (DState.d_alloc_n d + 1)))
      (FR1 : F1 = F)
      (m3 : mem)
      (FR2 : rw_cells psegsS m3 (bv_unsigned sp + -80) [CB 8 (firstn 8 junk); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (STK2 : stk psegsS m3 (bv_unsigned sp - 80) (bv_unsigned sp))
      (A1 : DState.d_alloc_n d1 = DState.d_alloc_n d + 1)
      (INV1 : cpost sp tp LB LBL (λ _ : Z, False ∨ False) lo m st1 d1 m2 (kS :: LBL) fc1 B)
      (RH2 : RHEAP st1 (LB ++ kS :: LBL) m2)
      (IkS : In kS (LB ++ kS :: LBL))
      (PS0 : 0 < pa)
      (PSB : pa + 248 <= ATOP)
      (Bs : pa ≠ 0)
      (MUNS : munch [(pa, pa + 248)] m2 m3)
      (WMS : wmono psegsS m2 m3)
      (MI2 : mem_inv psegsS m3)
      (CS : rw_cells psegsS m3 pa [CB 24 (firstn 24 (firstn 120 junkS)); C4 (Z_to_bv 64 0); CB 12 (firstn 12 (skipn 28 (firstn 120 junkS))); C8 (Z_to_bv 64 35184372088832); CB 16 (firstn 16 (skipn 20 (skipn 28 (firstn 120 junkS)))); C4 (Z_to_bv 64 0); CB 28 (firstn 28 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS))))); C8 (Z_to_bv 64 4294967295); CB 16 (skipn 36 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS))))); C4 (Z_to_bv 64 0); CB 4 (firstn 4 (skipn 124 junkS)); C8 (Z_to_bv 64 0); CB 112 (skipn 12 (skipn 124 junkS))])
      (BLW0 : ∀ k : block, In k (LB ++ LBL) → blk_addr k + blk_size k <= ATOP)
      (INV2 : cpost sp tp LB LBL (λ _ : Z, False ∨ False) lo m st1 d1 m3 (kS :: LBL) fc1 B)
      (MB3 : bytes_at psegsS m3 (bv_unsigned a2) (zbytes ((c0 :: rest) ++ [0])))
      (INVat : ∀ mY : mem, munch [(pa, pa + 248)] m3 mY → wmono psegsS m3 mY → mem_inv psegsS mY → cpost sp tp LB LBL (λ _ : Z, False) lo m st1 d1 mY (kS :: LBL) fc1 B ∧ rw_cells psegsS mY (bv_unsigned sp + -80) [CB 8 (firstn 8 junk); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (HR0 : ov_read_bytes psegsS m3 a2 1 = Some [Z_to_bv 8 c0])
      (MF0 : Forall (λ c : Z, 0 < c < 256) (c0 :: rest))
      (Hc0 : 0 < c0 < 256)
      (Hrest : Forall (λ c : Z, 0 < c < 256) rest)
      (Bc0 : c0 ≠ 0)
      (CSi : rw_cells psegsS m3 pa (scells gm_init (firstn 24 (firstn 120 junkS)) (firstn 12 (skipn 28 (firstn 120 junkS))) (firstn 16 (skipn 20 (skipn 28 (firstn 120 junkS)))) (firstn 28 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS))))) (skipn 36 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS))))) (firstn 4 (skipn 124 junkS)) (skipn 12 (skipn 124 junkS))))
      (MBr : bytes_at psegsS m3 (bv_unsigned a2 + 1) (zbytes (rest ++ [0])))
      (APm : ∀ x : Z, bv_unsigned a2 <= x < bv_unsigned a2 + Z.of_nat (length (c0 :: rest)) + 1 → x < pa ∨ pa + 248 <= x)
      (g' : gzmode)
      (m4 : mem)
      (T5' : word)
      (T6' : word)
      (E1 : gz_scan (c0 :: rest) gm_init = Some g')
      (MI4 : mem_inv psegsS m4)
      (CS4 : rw_cells psegsS m4 pa (scells g' (firstn 24 (firstn 120 junkS)) (firstn 12 (skipn 28 (firstn 120 junkS))) (firstn 16 (skipn 20 (skipn 28 (firstn 120 junkS)))) (firstn 28 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS))))) (skipn 36 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS))))) (firstn 4 (skipn 124 junkS)) (skipn 12 (skipn 124 junkS))))
      (MU4 : munch [(pa, pa + 248)] m3 m4)
      (WM4 : wmono psegsS m3 m4)
      (OK4 : scan_ok g')
      (gm : gzmode)
      (m5 : mem)
      (A2 : word)
      (EF : gz_mode_fin g' = Some gm)
      (MI5 : mem_inv psegsS m5)
      (CS5 : rw_cells psegsS m5 pa (scells gm (firstn 24 (firstn 120 junkS)) (firstn 12 (skipn 28 (firstn 120 junkS))) (firstn 16 (skipn 20 (skipn 28 (firstn 120 junkS)))) (firstn 28 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS))))) (skipn 36 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS))))) (firstn 4 (skipn 124 junkS)) (skipn 12 (skipn 124 junkS))))
      (MU5 : munch [(pa, pa + 248)] m3 m5)
      (WM5 : wmono psegsS m3 m5),
    evt psegsS
    (λ ms : machine_state,
    implM psegsS
    (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
    (λ hk : GH,
    match gz_mode_of (c0 :: rest) with
    | Some gm0 =>
    ZIface.sbind
    (ZHooksS.gh_malloc hk (Z.of_nat (length path) + 1))
    (λ r2 : option (Prog.blk * (Z → Z)),
    match r2 with
    | Some (pblk, _) =>
    if fd =? -1
    then
    ZIface.sbind
    (ZHooksS.gh_open hk path
    (gz_oflag gm0) GZ_OPEN_PERM)
    (λ fd' : Z,
    if fd' =? -1
    then
    ZIface.sbind (ZHooksS.gh_free hk pblk)
    (λ _ : (),
    ZIface.sbind
    (ZHooksS.gh_free hk
    (Z.to_N
    (ZHooksS.gs_tick
    (ZHooksS.gs0 d))))
    (λ _ : (), ZIface.sret None))
    else
    GzOpenM.gz_open_tail hk
    (Z.to_N
    (ZHooksS.gs_tick (ZHooksS.gs0 d)))
    pblk path gm0 fd')
    else
    ZIface.sbind (GzOpenM.gz_fd_flags hk gm0 fd)
    (λ _ : (),
    GzOpenM.gz_open_tail hk
    (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)))
    pblk path gm0 fd)
    | None =>
    ZIface.sbind
    (ZHooksS.gh_free hk
    (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))))
    (λ _ : (), ZIface.sret None)
    end)
    | None =>
    ZIface.sbind
    (ZHooksS.gh_free hk
    (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))))
    (λ _ : (), ZIface.sret None)
    end)
    d1)
    st1
    (GzOpenS.gz_open_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS bmapS gz_defrep gz_infrep ra sp gp tp s0 s1 s2
    s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
    ms)
    (MS
    (dregs (Z_to_bv 64 (AddrPS.f_gz_open + 72)) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
    a0 a1 s6 (Z_to_bv 64 (oflag_base gm)) s8 s9 s10 s11
    (bv_unsigned a2 + 1 + Z.of_nat (length rest) + 1) pa gm A2 T5' T6')
    F1 (Z_to_bv 64 (AddrPS.f_gz_open + 452)) fc1 None m5
    (seg_rom psegsS)).
  Proof using All.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL path c0 rest fd lo B HPC HP0 HPK HPS HPL HFD HFS MB MF HM0 HMK CP HRH HLR HND HAUX HSPB HSYS m0 ST LOD MI HT164 HSCH HATOP HBRK HTP SP16 HRA HFRM HB47 HPRL HLOC HS32 HAN HAT HCFG HIDS SPR HA0 HA1 C80 ST80 junk MUN WM FR Bp Bm USP S16 DP80 USP' INV0 CPM DEN1 a2r g2r L2 d1 st1 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a F1 fc1 m2 pa kS CP1 EB junkS AkS SkS ED1 FR1 m3 FR2 STK2 A1 INV1 RH2 IkS PS0 PSB Bs MUNS WMS MI2 CS BLW0 INV2 MB3 INVat HR0 MF0 Hc0 Hrest Bc0 CSi MBr APm g' m4 T5' T6' E1 MI4 CS4 MU4 WM4 OK4 gm m5 A2 EF MI5 CS5 MU5 WM5.
    destruct (INVat m5 MU5 WM5 MI5) as [INV5 FR5].
    

    pose proof HPC as HPC'. destruct HPC' as (PB & PF & _).
    pose proof (kept_bytes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV5 (fun x _ H => H) HPK PB) as PB5.
    pose proof HPS as HPS'. destruct HPS' as (bP & IbP & BP0 & BP1 & _).
    pose proof INV5 as INV5'. destruct INV5' as ((_ & _ & _ & RH5 & _) & _).
    assert (IbP' : In bP (LB ++ kS :: LBL)).
    { apply in_app_or in IbP. apply in_or_app. destruct IbP as [H|H]; [left; exact H| right; right; exact H]. }
    destruct (GZ_RD8 _ _ _ bP (bv_unsigned a0 + Z.of_nat (length path) + 1) RH5 IbP' ltac:(lia))
      as (slk & SB & SL1 & SL2).
    assert (PBS : bytes_at psegsS m5 (bv_unsigned a0) (zbytes path ++ Z_to_bv 8 0 :: slk)).
    { replace (zbytes path ++ Z_to_bv 8 0 :: slk) with (zbytes (path ++ [0]) ++ slk)
        by (unfold zbytes; rewrite map_app, <- app_assoc; reflexivity).
      apply (proj2 (Mem.bytes_at_app psegsS m5 _ _ _)). split; [exact PB5|].
      unfold zbytes. rewrite length_map, length_app. cbn [length].
      replace (bv_unsigned a0 + Z.of_nat (length path + 1)) with (bv_unsigned a0 + Z.of_nat (length path) + 1)
        by lia.
      exact SB. }
    apply evt_done. rewrite gz_mode_of_fin, E1. cbv beta iota. rewrite EF. cbv beta iota.
    to_evtP. unfold dregs.
     
    zstep. zstep. zstep.
    eapply evt_cut.
    { refine (HSTRLEN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 fc1 m5 (zbytes path) slk
                PBS (zbytes_nonul path PF) _ MI5).
      unfold zbytes. rewrite length_map. exact (pad8_le _ _ _ BP1 SL1). }
    intros msS (x0 & x1 & x2 & xa1 & xa2 & xa3 & xa4 & xa5 & xa6 & xa7 & x3 & x4 & x5 & x6 & mS & ES & MUS & WMSS
                & MIS & PBSS).
    subst msS. rpc.
     
    assert (MU5S : Frame.munch [(pa, pa + 248)] m3 mS).
    { apply (munch_trans _ _ _ _ MU5). intros x _. exact (MUS x I). }
    pose proof (wmono_trans psegsS _ _ _ WM5 WMSS) as WM5S.
    destruct (INVat mS MU5S WM5S MIS) as [INVS FRS].
    pose proof (rw_cells_transport psegsS [] m5 mS pa _ CS5 MUS WMSS I) as CSS.
    unfold scells in CSS.
     
    zstep. zstep. zstep.
    apply evt_done.
     
    pose proof INVS as INVS'. destruct INVS' as ((_ & STS & _) & _).
    destruct (Frame.stk_split psegsS mS lo (bv_unsigned sp - 80) (bv_unsigned sp) STS ltac:(lia)) as [STKS _].
    assert (EDS1 : DState.d_sched32 d1 = DState.d_sched32 d) by (rewrite ED1; reflexivity).
    assert (EDC1 : DState.d_cfg d1 = DState.d_cfg d) by (rewrite ED1; reflexivity).
    assert (CPM2 : forall ra2 : word, bv_unsigned ra2 mod 2 = 0 ->
              cpre TMALLOC_STACK_S 1 mS st1 d1 LB (kS :: LBL) ra2 (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc1 lo B).
    { intros ra2 R2.
      exact (pre_k TMALLOC_STACK_S 1 m st d LB LBL ra ra2 sp tp fc lo B _ st1 d1 mS (kS :: LBL) fc1
               (proj1 HDM) (proj2 HDM) CP INVS (fun a H => False_ind _ H) EDS1 EDC1 ltac:(lia)
               ltac:(unfold GzOpenS.GZOPEN_TICKS in HAT; lia) STKS R2). }
    assert (NLEN : bv_unsigned (Z_to_bv 64 (Z.of_nat (length (zbytes path)) + 1)) = Z.of_nat (length path) + 1).
    { unfold zbytes. rewrite length_map. unfold GzPathS.GZ_PATH_MAX in HPL. rewrite unsigned_lit by lia. reflexivity. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.aef_bit (DState.d_sched32 d1)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.sched_ext (DState.d_cfg d1))
                (DState.d_alloc_n d1)) eqn:DEN2.
    ++  
       destruct (lf_k2 path fd (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))) gm None
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32 (ZHooksS.gs_tick (ZHooksS.gs0 d1) + 1))
                   (DState.d_sched32 d1) (DState.d_cfg d1) (ZHooksS.gs_sys (ZHooksS.gs0 d1)) DslZlibS.ENOMEM)
         as (a3r & g3r & _ & L3).
       eapply zseq.
       { exact (run_malloc_deny _ (ZHooksS.gs0 d1) DEN2). }
       { exact L3. }
       { eapply HMALLOC with (LB := LB) (LBL := kS :: LBL) (lo := lo) (B := B).
         - exact NLEN.
         - unfold GzPathS.GZ_PATH_MAX in HPL. lia.
         - rewrite USP. apply CPM2. rewrite unsigned_lit by lia. reflexivity. }
       intros d2 st2 ms2 ((t0c & t1c & t2c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c
                            & F2 & fc2 & m6 & LBL2 & pc2 & E2 & CP2 & MR2) & FR2').
       subst ms2. cbn in FR2'. cbn [GzMallocCalleeS.malloc_res] in MR2. destruct MR2 as (-> & -> & ED2).
       rpc. rewrite USP in CP2, FRS.
        
       assert (FR6 : rw_cells psegsS m6 (bv_unsigned sp - 80)
                       [CB 8 (firstn 8 junk); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
       { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP2 USP'); [| exact FRS]. intros a Ha.
         cbn [cells_size csize] in Ha.
         split; [tauto| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP80 CP a ltac:(lia))]. }
       pose proof INVS as INVS''. destruct INVS'' as ((_ & _ & _ & RHS & _) & _).
       assert (CS6 : rw_cells psegsS m6 pa
         [CB 24 (firstn 24 (firstn 120 junkS)); C4 (Z_to_bv 64 (gm_mode gm));
          CB 12 (firstn 12 (skipn 28 (firstn 120 junkS))); C8 (Z_to_bv 64 35184372088832);
          CB 16 (firstn 16 (skipn 20 (skipn 28 (firstn 120 junkS)))); C4 (Z_to_bv 64 (gm_direct gm));
          CB 28 (firstn 28 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS)))));
          C4 (Z_to_bv 64 (gm_level gm)); C4 (Z_to_bv 64 (gm_strategy gm));
          CB 16 (skipn 36 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS)))));
          C4 (Z_to_bv 64 0); CB 4 (firstn 4 (skipn 124 junkS));
          C8 (Z_to_bv 64 0); CB 112 (skipn 12 (skipn 124 junkS))]).
       { assert (HkS : forall x, pa <= x < pa + 248 -> GzCallP.gz_in_blks (LB ++ kS :: LBL) x)
           by (intros x Hx; exists kS; split; [exact IkS| lia]).
         apply (keep_blk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kS CP2 IkS); [lia| cbn [cells_size csize]; lia| | exact CSS].
         intros a Ha. cbn [cells_size csize] in Ha. split; [tauto|]. rewrite HTP.
         exact (GZ_HEAP_APART_XSYS _ _ _ a RHS (HkS a ltac:(lia))). }
       assert (STK6 : stk psegsS m6 (bv_unsigned sp - 80) (bv_unsigned sp)).
       { pose proof (Frame.stk_of_rw_cells psegsS m6 _ _ FR6) as SK. cbn [cells_size csize] in SK.
         replace (bv_unsigned sp - 80 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0)))))))))))
           with (bv_unsigned sp) in SK by lia. exact SK. }
       assert (A2d : DState.d_alloc_n d2 = DState.d_alloc_n d + 2).
       { rewrite ED2. cbn. rewrite A1, m32_small by (unfold GzOpenS.GZOPEN_TICKS in HAT; lia). lia. }
       pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP80 CP INVS (fun a H => False_ind _ H)
                     (fun i _ H => H) EDS1 EDC1 ltac:(lia) ltac:(unfold GzOpenS.GZOPEN_TICKS in HAT; lia) CP2 STK6)
         as INV6.
       rewrite <- USP in FR6.
       pose proof (munch_refl [(pa, pa + 248)] m6) as MUN6.
       pose proof (wmono_refl psegsS m6) as WMN6.
       pose proof CP2 as CP2'. destruct CP2' as ((MI6 & _) & _).
       to_evtP.
        
       zstep. zstep. br_t B0'. zstep.
       pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV6 HTP HATOP ltac:(lia)
                     ltac:(lia) BLW0 (fun a Ha => fresh_apart _ _ _ _ _ a RH2 ltac:(rewrite AkS, SkS; cbv beta in Ha; exact Ha))
                     (fun x Hx => munch1w _ _ _ _ x MUN6 ltac:(cbv beta in Hx; lia)) WMN6 MI6) as INV7.
       pose proof (cpost_weaken _ _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ INV7
                     (fun a H => match H with or_introl h => h | or_intror h => h end)) as INV7w.
       apply evt_done.
       eapply (free_tail ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B st2 d2 _ fc2 F2 kS pa);
         [exact CP| exact INV7w| rewrite ED2, ED1; reflexivity| rewrite ED2; exact EDS1| rewrite ED2; exact EDC1|
          lia| unfold GzOpenS.GZOPEN_TICKS in HAT; lia| exact AkS| exact SkS|
          intros k _; rewrite FR2', FR1; reflexivity| exact FR6].
    ++  
       destruct (lf_k2 path fd (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))) gm
                   (Some (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1)), ZHooksD.G0 (ZHooksS.gs_tick (ZHooksS.gs0 d1))))
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32 (ZHooksS.gs_tick (ZHooksS.gs0 d1) + 1))
                   (DState.d_sched32 d1) (DState.d_cfg d1) (ZHooksS.gs_sys (ZHooksS.gs0 d1))
                   (ZHooksS.gs_errno (ZHooksS.gs0 d1)))
         as (a3r & g3r & _ & L3).
       eapply zseq.
       { exact (run_malloc_ok _ (ZHooksS.gs0 d1) DEN2). }
       { exact L3. }
       { eapply HMALLOC with (LB := LB) (LBL := kS :: LBL) (lo := lo) (B := B).
         - exact NLEN.
         - unfold GzPathS.GZ_PATH_MAX in HPL. lia.
         - rewrite USP. apply CPM2. rewrite unsigned_lit by lia. reflexivity. }
       intros d2 st2 ms2 ((t0c & t1c & t2c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c
                            & F2 & fc2 & m6 & LBL2 & pb & E2 & CP2 & MR2) & FR2').
       subst ms2. cbn in FR2'. cbn [GzMallocCalleeS.malloc_res] in MR2.
       destruct MR2 as (EB2 & kP & junkP & -> & AkP & SkP & ED2 & CSP).
       cbv beta iota.
       rpc. rewrite USP in CP2, FRS.
        
       clear INVat CPM CPM2 MUN WM ST80 INV0 INV1 INV2 MUNS WMS MB3 HR0 CS CSi MBr APm CS4 MU4 WM4 MI4 CS5 MU5 WM5
         MI5 INV5 FR5 PB5 RH5 SB SL1 SL2 PBS MUS WMSS MIS PBSS MU5S WM5S STS STKS.
       clear slk.
       exact (pblk_branch ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL path c0 rest fd lo B HPC HP0 HPK HPS HPL HFD HFS MB MF HM0 HMK CP HRH HLR HND HAUX HSPB HSYS m0 ST LOD MI HT164 HSCH HATOP HBRK HTP SP16 HRA HFRM HB47 HPRL HLOC HS32 HAN HAT HCFG HIDS SPR HA0 HA1 C80 junk FR Bp Bm USP S16 DP80 USP' DEN1 a2r g2r L2 d1 st1 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a F1 fc1 m2 pa kS CP1 EB junkS AkS SkS ED1 FR1 m3 FR2 STK2 A1 RH2 IkS PS0 PSB Bs MI2 BLW0 MF0 Hc0 Hrest Bc0 g' m4 T5' T6' E1 OK4 gm m5 A2 EF PB PF bP IbP BP0 BP1 IbP' x0 x1 x2 xa1 xa2 xa3 xa4 xa5 xa6 xa7 x3 x4 x5 x6 mS INVS FRS CSS EDS1 EDC1 NLEN DEN2 a3r g3r L3 d2 st2 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c F2 fc2 m6 pb kP CP2 EB2 junkP AkP SkP ED2 CSP FR2').
  Qed.

   
  Lemma grant_branch :
    forall (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a0 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (F : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (st : PState)
      (d : DS)
      (LB : list block)
      (LBL : list block)
      (path : list Z)
      (mode : list Z)
      (fd : Z)
      (lo : Z)
      (B : Z)
      (HPC : GzOpenS.cstr psegsS str_out m (bv_unsigned a0) path)
      (HP0 : 0 < bv_unsigned a0)
      (HPK : GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) path)
      (HPS : GzOpenSB.path_slackB psegsS SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) path)
      (HPL : Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX)
      (HFD : bv_signed a1 = fd)
      (HFS : gz_s32 fd)
      (HMC : GzOpenS.cstr psegsS str_out m (bv_unsigned a2) mode)
      (HM0 : 0 < bv_unsigned a2)
      (HMK : GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2) mode)
      (CP : GzOpenS.cpre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B)
      (HRH : RHEAP st (LB ++ LBL) m)
      (HLR : lbl_relS (DState.d_blocks d) LBL)
      (HND : List.NoDup (map fst (DState.d_blocks d)))
      (HAUX : rauxv_okS m B)
      (HSPB : bv_unsigned sp <= B)
      (HSYS : TrampSysStmt.sys_cells psegsS SYS_B m (DslZlibS.zt_sys (DState.d_t d)))
      (m0 : mem)
      (ST : stk psegsS m0 lo (bv_unsigned sp))
      (LOD : lo <= bv_unsigned sp - GZOPEN_STACK_S)
      (MI : mem_inv psegsS m0)
      (HT164 : 164 <= bv_unsigned tp)
      (HSCH : sched_rep m d)
      (HATOP : ATOP <= lo)
      (HBRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)
      (HTP : tp = Z_to_bv 64 RATPS)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (HRA : bv_unsigned ra mod 2 = 0)
      (HFRM : frm0 fc)
      (HB47 : B <= 2 ^ 47)
      (HPRL : prelro0S m)
      (HLOC : GzCallP.gz_locale_ok psegsS m tp)
      (HS32 : 0 <= DState.d_sched32 d < 2 ^ 32)
      (HAN : 0 <= DState.d_alloc_n d)
      (HAT : DState.d_alloc_n d + GzOpenS.GZOPEN_TICKS < 2 ^ 31)
      (HCFG : Forall (λ b : Z, 0 <= b < 256) (DState.d_cfg d))
      (HIDS : GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d))
      (SPR : 0 <= bv_unsigned sp < 2 ^ Z.of_N 64)
      (HA0 : 140735332483072 <= ATOP)
      (HA1 : ATOP <= 140737479966720)
      (C80 : lo <= bv_unsigned sp - Z.of_nat 80)
      (ST80 : stk psegsS m0 lo (bv_unsigned sp - 80))
      (junk : list byte)
      (MUN : munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m0)
      (WM : wmono psegsS m m0)
      (FR : rw_cells psegsS m0 (bv_unsigned sp - 80) [CB 8 (firstn 8 junk); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (Bp : bv_unsigned a0 ≠ 0)
      (Bm : bv_unsigned a2 ≠ 0)
      (USP : bv_unsigned sp + -80 = bv_unsigned sp - 80)
      (S16 : (bv_unsigned sp - 80) mod 16 = 0)
      (DP80 : 80 <= GZOPEN_STACK_S)
      (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 80)) = bv_unsigned sp - 80)
      (INV0 : cpost sp tp LB LBL (λ _ : Z, False) lo m st d m0 LBL fc B)
      (CPM : ∀ ra2 : word, bv_unsigned ra2 mod 2 = 0 → cpre TMALLOC_STACK_S 1 m0 st d LB LBL ra2 (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B)
      (DEN1 : DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d) = false),
    implM psegsS
    (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
    (λ hk : GH,
    ZIface.sbind (ZHooksS.gh_malloc hk GzOpenM.GZ_STATE_SIZE)
    (λ r : option (Prog.blk * (Z → Z)),
    match r with
    | Some (self, _) =>
    match gz_mode_of mode with
    | Some gm =>
    ZIface.sbind
    (ZHooksS.gh_malloc hk (Z.of_nat (length path) + 1))
    (λ r2 : option (Prog.blk * (Z → Z)),
    match r2 with
    | Some (pblk, _) =>
    if fd =? -1
    then
    ZIface.sbind
    (ZHooksS.gh_open hk path
    (gz_oflag gm) GZ_OPEN_PERM)
    (λ fd' : Z,
    if fd' =? -1
    then
    ZIface.sbind
    (ZHooksS.gh_free hk pblk)
    (λ _ : (),
    ZIface.sbind
    (ZHooksS.gh_free hk self)
    (λ _ : (), ZIface.sret None))
    else
    GzOpenM.gz_open_tail hk self pblk path
    gm fd')
    else
    ZIface.sbind (GzOpenM.gz_fd_flags hk gm fd)
    (λ _ : (),
    GzOpenM.gz_open_tail hk self pblk path
    gm fd)
    | None =>
    ZIface.sbind (ZHooksS.gh_free hk self)
    (λ _ : (), ZIface.sret None)
    end)
    | None =>
    ZIface.sbind (ZHooksS.gh_free hk self)
    (λ _ : (), ZIface.sret None)
    end
    | None => ZIface.sret None
    end))
    d)
    st
    (GzOpenS.gz_open_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS bmapS gz_defrep gz_infrep ra sp gp tp s0 s1 s2 s3
    s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
    (MS
    (TNode
    (TNode
    (TNode
    (TNode
    (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty)
    (Some t2) (TNode TEmpty (Some s7) TEmpty))
    (Some gp)
    (TNode (TNode TEmpty (Some a1) TEmpty)
    (Some a1) (TNode TEmpty (Some s11) TEmpty)))
    (Some (Z_to_bv 64 (AddrPS.f_gz_open + 72)))
    (TNode
    (TNode (TNode TEmpty (Some a7) TEmpty)
    (Some a2) (TNode TEmpty (Some s9) TEmpty))
    (Some t0)
    (TNode (TNode TEmpty (Some s5) TEmpty)
    (Some a3) (TNode TEmpty (Some t4) TEmpty))))
    None
    (TNode
    (TNode
    (TNode (TNode TEmpty (Some a6) TEmpty)
    (Some a0) (TNode TEmpty (Some s8) TEmpty))
    (Some tp)
    (TNode (TNode TEmpty (Some s4) TEmpty)
    (Some a2) (TNode TEmpty (Some t3) TEmpty)))
    (Some (Z_to_bv 64 (bv_unsigned sp + -80)))
    (TNode
    (TNode (TNode TEmpty (Some s2) TEmpty)
    (Some (Z_to_bv 64 248)) (TNode TEmpty (Some s10) TEmpty))
    (Some t1)
    (TNode (TNode TEmpty (Some s6) TEmpty)
    (Some a4) (TNode TEmpty (Some t5) TEmpty)))))
    F (Z_to_bv 64 AddrPS.f_tramp_malloc) fc None m0 (seg_rom psegsS)).
  Proof using All.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL path mode fd lo B HPC HP0 HPK HPS HPL HFD HFS HMC HM0 HMK CP HRH HLR HND HAUX HSPB HSYS m0 ST LOD MI HT164 HSCH HATOP HBRK HTP SP16 HRA HFRM HB47 HPRL HLOC HS32 HAN HAT HCFG HIDS SPR HA0 HA1 C80 ST80 junk MUN WM FR Bp Bm USP S16 DP80 USP' INV0 CPM DEN1.
    destruct (lf_k1 path fd mode (Some (Z.to_N (DState.d_alloc_n d), ZHooksD.G0 (DState.d_alloc_n d)))
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32 (DState.d_alloc_n d + 1))
                (DState.d_sched32 d) (DState.d_cfg d) (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)))
      as (a2r & g2r & _ & L2).
    eapply zseq.
    { exact (run_malloc_ok _ (ZHooksS.gs0 d) DEN1). }
    { exact L2. }
    { eapply HMALLOC with (LB := LB) (LBL := LBL) (lo := lo) (B := B).
      - rewrite unsigned_lit by lia. reflexivity.
      - unfold GzOpenM.GZ_STATE_SIZE. lia.
      - rewrite USP. apply CPM. rewrite unsigned_lit by lia. reflexivity. }
    intros d1 st1 ms1 ((t0a & t1a & t2a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a
                         & F1 & fc1 & m2 & LBL1 & pa & E1 & CP1 & MR1) & FR1).
    subst ms1. cbn in FR1. cbn [GzMallocCalleeS.malloc_res] in MR1.
    destruct MR1 as (EB & kS & junkS & -> & AkS & SkS & ED1 & CS).
    cbv beta iota.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite USP in CP1.
    assert (FR2 : rw_cells psegsS m2 (bv_unsigned sp - 80) [CB 8 (firstn 8 junk); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP1 USP'); [| exact FR]. intros a Ha. cbn [cells_size csize] in Ha.
      split; [tauto| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP80 CP a ltac:(lia))]. }
    assert (STK2 : stk psegsS m2 (bv_unsigned sp - 80) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsS m2 _ _ FR2) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 80 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    assert (A1 : DState.d_alloc_n d1 = DState.d_alloc_n d + 1).
    { subst d1. cbn. apply m32_small. unfold GzOpenS.GZOPEN_TICKS in HAT. lia. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP80 CP INV0 (fun a H => False_ind _ H)
                  (fun i _ H => H) eq_refl eq_refl ltac:(lia) ltac:(unfold GzOpenS.GZOPEN_TICKS in HAT; lia) CP1 STK2) as INV1.
    pose proof CP1 as CP1'. destruct CP1' as ((_ & _ & _ & RH2 & _) & _).
    assert (IkS : In kS (LB ++ kS :: LBL)) by (apply in_or_app; right; left; reflexivity).
    pose proof (GZ_RHEAP_POS0 _ _ _ _ RH2 IkS) as PS0.
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RH2 IkS) as (_ & _ & PSB).
    rewrite AkS in PS0. rewrite AkS, SkS in PSB. unfold GzOpenM.GZ_STATE_SIZE in *.
    change (Z.to_nat 248) with 248%nat in CS.
    rewrite <- USP in FR2.
    to_evtP.
     
    zstep. br_f Bs.
    pose proof (munch_refl [(pa, pa + 248)] m2) as MUNS.
    pose proof (wmono_refl psegsS m2) as WMS.
    pose proof CP1 as CP1''. destruct CP1'' as ((MI2 & _) & _).
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    assert (BLW0 : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HRH Hk)))).
    pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV1 HTP HATOP ltac:(lia)
                  ltac:(lia) BLW0 (fun a Ha => fresh_apart _ _ _ _ _ a RH2 ltac:(rewrite AkS, SkS; cbv beta in Ha; exact Ha))
                  (fun x Hx => munch1w _ _ _ _ x MUNS ltac:(cbv beta in Hx; lia)) WMS MI2) as INV2.
     
    destruct HMC as (MB & MF & _).
    pose proof (kept_bytes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV2
                  (fun x _ H => match H with or_introl h => h | or_intror h => h end) HMK MB) as MB3.
     
    assert (INVat : forall mY, Frame.munch [(pa, pa + 248)] m3 mY -> Frame.wmono psegsS m3 mY -> mem_inv psegsS mY ->
              cpost sp tp LB LBL (fun _ => False) lo m st1 d1 mY (kS :: LBL) fc1 B /\
              rw_cells psegsS mY (bv_unsigned sp + -80)
                [CB 8 (firstn 8 junk); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { intros mY MUY WMY MIY. split.
      - pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV1 HTP HATOP ltac:(lia)
                      ltac:(lia) BLW0 (fun a Ha => fresh_apart _ _ _ _ _ a RH2 ltac:(rewrite AkS, SkS; cbv beta in Ha; exact Ha))
                      (fun x Hx => munch1w _ _ _ _ x (munch_trans _ _ _ _ MUNS MUY) ltac:(cbv beta in Hx; lia))
                      (wmono_trans psegsS _ _ _ WMS WMY) MIY) as INVY.
        exact (cpost_weaken _ _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ INVY
                      (fun a H => match H with or_introl h => h | or_intror h => h end)).
      - apply (DrvAgree.rw_cells_magree psegsS _ m3 mY _ _ (magree1 _ _ _ _ MUY WMY) FR2).
        intros a Ha. cbn [cells_size csize] in Ha. right. lia. }
    destruct mode as [|c0 rest].
    {  
      pose proof (Mem.bytes_at_ov_read psegsS m3 _ _ 0 1 MB3 ltac:(cbn; lia)) as HR0.
      cbn [firstn skipn zbytes map app] in HR0.
      change (Z.of_nat 0) with 0 in HR0. rewrite Z.add_0_r in HR0. unfold wa in HR0. rewrite Z_to_bv_bv_unsigned in HR0.
      zstep. zstep. rewrite ?(unsigned_lit8 0 ltac:(lia)). br_t B0.
      destruct (INVat m3 (munch_refl _ _) (wmono_refl psegsS _) MI2) as [INV3w FR3].
      apply evt_done.
      replace (gz_mode_of []) with (@None gzmode) by reflexivity. cbv beta iota. rewrite FR1.
      eapply (free_tail ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B st1 d1 m3 fc1 F kS pa);
        [exact CP| exact INV3w| rewrite ED1; reflexivity| rewrite ED1; reflexivity| rewrite ED1; reflexivity| lia|
         unfold GzOpenS.GZOPEN_TICKS in HAT; lia| exact AkS| exact SkS| intros k _; reflexivity| exact FR3]. }
    +  
      pose proof (Mem.bytes_at_ov_read psegsS m3 _ _ 0 1 MB3 ltac:(unfold zbytes; rewrite length_map; cbn; lia)) as HR0.
      cbn [firstn skipn zbytes map app] in HR0. change (firstn 0 ?l) with (@nil byte) in HR0.
      change (Z.of_nat 0) with 0 in HR0. rewrite Z.add_0_r in HR0. unfold wa in HR0. rewrite Z_to_bv_bv_unsigned in HR0.
      pose proof MF as MF0. inversion MF0 as [|c0' rest' Hc0 Hrest]; subst c0' rest'.
      zstep. zstep. rewrite !(unsigned_lit8 c0 ltac:(lia)). br_f Bc0.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      zstep. zstep. zstep. zstep.
       
      assert (CSi : rw_cells psegsS m3 pa (scells gm_init (firstn 24 (firstn 120 junkS))
                      (firstn 12 (skipn 28 (firstn 120 junkS))) (firstn 16 (skipn 20 (skipn 28 (firstn 120 junkS))))
                      (firstn 28 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS)))))
                      (skipn 36 (skipn 20 (skipn 20 (skipn 28 (firstn 120 junkS))))) (firstn 4 (skipn 124 junkS))
                      (skipn 12 (skipn 124 junkS)))).
      { apply (rw_cells_rebytes _ _ _ _ CS).
        - destruct CS as [[Hwf _] _]. cbn [cells_wf cell_wf scells] in Hwf |- *.
          destruct Hwf as (H0 & _ & H1 & _ & H2 & _ & H3 & _ & H4 & _ & H5 & _ & H6 & _).
          repeat split; assumption.
        - cbn [scells cells_bytes cbytes].
          assert (E8 : le8 (Z_to_bv 64 4294967295)
                       = le4 (Z_to_bv 64 (gm_level gm_init)) ++ le4 (Z_to_bv 64 (gm_strategy gm_init)))
            by (apply bytes_eq_unsigned; vm_compute; reflexivity).
          rewrite E8, <- app_assoc. reflexivity.
        - reflexivity. }
       
      assert (MBr : bytes_at psegsS m3 (bv_unsigned a2 + 1) (zbytes (rest ++ [0]))).
      { pose proof MB3 as MBx. cbn [zbytes map app] in MBx.
        change (Z_to_bv 8 c0 :: map (Z_to_bv 8) (rest ++ [0])) with ([Z_to_bv 8 c0] ++ zbytes (rest ++ [0])) in MBx.
        apply (proj1 (Mem.bytes_at_app psegsS m3 _ _ _)) in MBx. destruct MBx as [_ MBx]. exact MBx. }
      assert (APm : forall x, bv_unsigned a2 <= x < bv_unsigned a2 + Z.of_nat (length (c0 :: rest)) + 1 ->
                              x < pa \/ pa + 248 <= x).
      { intros x Hx. destruct (Z.lt_ge_cases x pa) as [H|H]; [left; exact H|].
        destruct (Z.lt_ge_cases x (pa + 248)) as [H'|H']; [|right; exact H'].
        exfalso. unfold GzOpenS.kept, GzCallP.gz_str_kept in HMK. destruct (HMK x ltac:(lia)) as [Hc _].
        refine (GZ_RCLIENT_FRESH st1 (LB ++ LBL) (LB ++ kS :: LBL) m2 (bv_unsigned sp) x RH2 _ _ _ Hc).
        - exists kS. split; [exact IkS| rewrite AkS, SkS; lia].
        - exact (proj2 (fresh_apart _ _ _ _ _ x RH2 ltac:(rewrite AkS, SkS; lia))).
        - lia. }
      eapply (mode_loopP rest c0 (bv_unsigned a2 + 1) pa gm_init);
        [exact Hc0| exact Hrest| lia| lia| exact MBr| | exact MI2| exact CSi| apply Frame.munch_refl|
         apply Frame.wmono_refl| |].
      { intros i Hi. apply APm. cbn [length]. lia. }
      *  
        intros g' m4 T5' T6' E1 MI4 CS4 MU4 WM4.
        pose proof (scan_ok_scan _ _ _ scan_ok_init E1) as OK4.
        eapply (mode_decideP _ pa g'); [exact OK4| lia| lia| exact MI4| exact CS4| exact MU4| exact WM4| |].
        --  
           intros gm m5 A2 EF MI5 CS5 MU5 WM5.
           exact (accept_branch ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL path c0 rest fd lo B HPC HP0 HPK HPS HPL HFD HFS MB MF HM0 HMK CP HRH HLR HND HAUX HSPB HSYS m0 ST LOD MI HT164 HSCH HATOP HBRK HTP SP16 HRA HFRM HB47 HPRL HLOC HS32 HAN HAT HCFG HIDS SPR HA0 HA1 C80 ST80 junk MUN WM FR Bp Bm USP S16 DP80 USP' INV0 CPM DEN1 a2r g2r L2 d1 st1 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a F1 fc1 m2 pa kS CP1 EB junkS AkS SkS ED1 FR1 m3 FR2 STK2 A1 INV1 RH2 IkS PS0 PSB Bs MUNS WMS MI2 CS BLW0 INV2 MB3 INVat HR0 MF0 Hc0 Hrest Bc0 CSi MBr APm g' m4 T5' T6' E1 MI4 CS4 MU4 WM4 OK4 gm m5 A2 EF MI5 CS5 MU5 WM5).
        --  
           intros EF S7' A2.
           destruct (INVat m4 MU4 WM4 MI4) as [INV4w FR4].
           apply evt_done.
           rewrite gz_mode_of_fin, E1. cbv beta iota. rewrite EF. cbv beta iota. rewrite FR1.
           unfold dregs.
           eapply (free_tail ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B st1 d1 m4 fc1 F kS pa);
             [exact CP| exact INV4w| rewrite ED1; reflexivity| rewrite ED1; reflexivity| rewrite ED1; reflexivity| lia|
              unfold GzOpenS.GZOPEN_TICKS in HAT; lia| exact AkS| exact SkS| intros k _; reflexivity| exact FR4].
      *  
        intros SC g1 m4 p' T5' T6' MI4 CS4 MU4 WM4.
        destruct (INVat m4 MU4 WM4 MI4) as [INV4w FR4].
        apply evt_done.
        unfold gz_mode_of. rewrite SC. cbv beta iota. rewrite FR1.
        unfold sregs.
        eapply (free_tail ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B st1 d1 m4 fc1 F kS pa);
          [exact CP| exact INV4w| rewrite ED1; reflexivity| rewrite ED1; reflexivity| rewrite ED1; reflexivity| lia|
           unfold GzOpenS.GZOPEN_TICKS in HAT; lia| exact AkS| exact SkS| intros k _; reflexivity| exact FR4].
  Qed.

  Theorem gz_open_walkP :
    @GzOpenSB.gz_open_spec_s_stmtB rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S
      rclientS AddrPS.f_gz_open bmapS gz_defrep gz_infrep GZOPEN_STACK_S.
  Proof.
    unfold GzOpenSB.gz_open_spec_s_stmtB.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL path mode fd lo B HPC HP0 HPK HPS HPL HFD HFS HMC HM0 HMK CP.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & _ & HT164) & _ & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
     
    assert (C80 : lo <= bv_unsigned sp - Z.of_nat 80) by (change (Z.of_nat 80) with 80; lia).
    destruct (stk_carve psegsS m lo (bv_unsigned sp) 80 ST C80) as [ST80 (junk & FRJ)].
    change (Z.of_nat 80) with 80 in ST80, FRJ.
    replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) in ST80, FRJ by lia.
    pose proof (rw_cells_split_CB psegsS m (bv_unsigned sp + -80) [] 80 junk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat FRJ
                  ltac:(reflexivity)) as FR.
    cbn [mk_CB_cells app] in FR. clear FRJ.
    pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)] m) as MUN.
    pose proof (wmono_refl psegsS m) as WM.
    to_evtP.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. br_f Bp.
     
    zstep. zstep. br_f Bm.
     
    zstep. zstep. zstep.
    apply evt_done.
    unfold GzOpenS.gz_open_z, GzOpenM.gz_open_m.
    assert (USP : bv_unsigned sp + -80 = bv_unsigned sp - 80) by lia.
    rewrite USP in ST80, FR.
    assert (S16 : (bv_unsigned sp - 80) mod 16 = 0).
    { rewrite <- (Z.mod_add (bv_unsigned sp - 80) 5 16) by lia.
      replace (bv_unsigned sp - 80 + 5 * 16) with (bv_unsigned sp) by lia. exact SP16. }
    assert (DP80 : 80 <= GZOPEN_STACK_S) by lia.
    assert (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 80)) = bv_unsigned sp - 80) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof (inv_init _ _ _ _ _ _ _ _ _ _ _ _ _ m0 DP80 CP MUN WM MI ST) as INV0.
    assert (CPM : forall ra2 : word, bv_unsigned ra2 mod 2 = 0 ->
              cpre TMALLOC_STACK_S 1 m0 st d LB LBL ra2 (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B).
    { intros ra2 R2.
      exact (cpre_lower GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS 80 TMALLOC_STACK_S 1 m m0 st d LB LBL ra ra2 sp tp fc lo B
               ltac:(lia) (proj1 HDM) (proj2 HDM) ltac:(unfold GzOpenS.GZOPEN_TICKS; lia) CP
               (fun x H => munch1w m m0 _ _ x MUN H) (magree1 _ _ _ _ MUN WM) WM MI ST80 S16 R2). }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.aef_bit (DState.d_sched32 d)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d))
      eqn:DEN1.
    -  
      eapply zseq with (l2 := []).
      { exact (run_malloc_deny _ (ZHooksS.gs0 d) DEN1). }
      { intros l. cbn. reflexivity. }
      { eapply HMALLOC with (LB := LB) (LBL := LBL) (lo := lo) (B := B).
        - rewrite unsigned_lit by lia. reflexivity.
        - unfold GzOpenM.GZ_STATE_SIZE. lia.
        - rewrite USP. apply CPM. rewrite unsigned_lit by lia. reflexivity. }
      intros d1 st1 ms1 ((t0a & t1a & t2a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a
                           & F1 & fc1 & m2 & LBL1 & pa & E1 & CP1 & MR1) & FR1).
      subst ms1. cbn in FR1. cbn [GzMallocCalleeS.malloc_res] in MR1. destruct MR1 as (-> & -> & ED1).
      match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
        replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      rewrite USP in CP1.
      assert (FR2 : rw_cells psegsS m2 (bv_unsigned sp - 80) [CB 8 (firstn 8 junk); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP1 USP'); [| exact FR]. intros a Ha. cbn [cells_size csize] in Ha.
        split; [tauto| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP80 CP a ltac:(lia))]. }
      assert (STK2 : stk psegsS m2 (bv_unsigned sp - 80) (bv_unsigned sp)).
      { pose proof (Frame.stk_of_rw_cells psegsS m2 _ _ FR2) as SK. cbn [cells_size csize] in SK.
        replace (bv_unsigned sp - 80 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))))) with (bv_unsigned sp) in SK by lia. exact SK. }
      assert (A1 : DState.d_alloc_n d1 = DState.d_alloc_n d + 1).
      { subst d1. cbn. apply m32_small. unfold GzOpenS.GZOPEN_TICKS in HAT. lia. }
      pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP80 CP INV0 (fun a H => False_ind _ H)
                    (fun i _ H => H) eq_refl eq_refl ltac:(lia) ltac:(unfold GzOpenS.GZOPEN_TICKS in HAT; lia) CP1 STK2) as INV1.
      rewrite <- USP in FR2.
      to_evtP.
       
      zstep. br_t B0.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      apply evt_done.
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS (option gzst) ZHooksD.G0 None d1 st1 _ _)).
      apply evt_done.
      unfold GzOpenS.gz_open_post. cbv beta iota.
      exists t0a, t1a, t2a, a1a, a2a, a3a, a4a, a5a, a6a, a7a, t3a, t4a, t5a, t6a, m2, LBL, 0, F1, fc1.
      split; [reflexivity|].
      split; [exact (cpost_weaken _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV1
                       (fun a H => match H with or_introl h => h | or_intror h => h end))|].
      split; [intros x e H; left; subst d1; exact H|].
      split; [intros x e k _ _ H; exact (BMAP_IN0 _ _ _ _ H)|].
      split; [reflexivity|].
      intros k _. rewrite FR1. reflexivity.
    -  
      exact (grant_branch ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL path mode fd lo B HPC HP0 HPK HPS HPL HFD HFS HMC HM0 HMK CP HRH HLR HND HAUX HSPB HSYS m0 ST LOD MI HT164 HSCH HATOP HBRK HTP SP16 HRA HFRM HB47 HPRL HLOC HS32 HAN HAT HCFG HIDS SPR HA0 HA1 C80 ST80 junk MUN WM FR Bp Bm USP S16 DP80 USP' INV0 CPM DEN1).
  Qed.
End GzOpenWalkP.



Section GzOpenWalkConc.
  Context {rc : runConstT}.
  Variable str_out : Z -> Z -> Prop.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZOPEN_STACK_S : Z.
  Hypothesis HD8272 : 8272 <= GZOPEN_STACK_S.
  Hypothesis HMALLOC : @GzCalleeFS.malloc_spec_zS_stmtF rc psegsS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
    GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
    GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 AddrPS.f_tramp_malloc 8192.
  Hypothesis HFREE : @GzCalleeFS.free_spec_zS_stmtF rc psegsS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
    GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
    GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap AddrPS.f_free 8192.
  Hypothesis GZ_AL16 : GzHeapRdLaws.GZ_RHEAP_AL16 GzCallConcP.gzc_RHEAP.
  Hypothesis GZ_RHEAP_IMG0 : GzRheapApart.GZ_RHEAP_IMG AddrPS.img_lo AddrPS.img_hi GzCallConcP.gzc_RHEAP.
  Hypothesis HOPEN : TrampSysStmt.tramp_sys_open_stmt psegsS GzCallConcP.gzc_SYS_B AddrPS.f_tramp_sys_open.
  Hypothesis HFCNTL : TrampSysStmt.tramp_sys_fcntl_stmt psegsS GzCallConcP.gzc_SYS_B AddrPS.f_tramp_sys_fcntl.

  Theorem gz_open_walkP_conc :
    @GzOpenSB.gz_open_spec_s_stmtB rc psegsS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok str_out
      GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient AddrPS.f_gz_open GzCallConcP.gzc_bmap
      gz_defrep gz_infrep GZOPEN_STACK_S.
  Proof.
    eapply (@gz_open_walkP rc GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel
              GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok str_out GzCallConcP.gzc_RATP
              GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap gz_defrep gz_infrep GZOPEN_STACK_S).
    all: try first
      [ exact GzCallConcP.gzc_rheap_frame | exact GzCallConcP.gzc_rheap_below | exact GzCallConcP.gzc_rauxv_frame
      | exact GzCallConcP.gzc_sched_frame | exact GzCallConcP.gzc_sched_below | exact GzCallConcP.gzc_prelro_frame
      | exact GzRpresLawsP.gz_tls_belowP | exact GzCallConcP.gzc_rpres_stk | exact GzCallConcP.gzc_rpres_trans
      | exact GzCallConcP.gzc_rpres_weaken | exact GzCallConcP.gzc_rpres_list | exact GzCallConcP.gzc_rpres_client
      | exact GzCallConcP.gzc_rclient_above | exact GzCallConcP.gzc_prelro_rpres | exact GzCallConcP.gzc_tls_client
      | exact LibBlkMap.bmap_In | exact GzCallConcP.gzc_rheap_pos | exact GZ_AL16
      | exact GzCallConcP.gzc_rheap_hstore | exact GzCallConcP.gzc_rauxv_hstore | exact GzCallConcP.gzc_rpres_x
      | exact GzCallConcP.gzc_heap_apart_xsys | exact GzRpresFreshP.gz_rpres_restrictP | exact GzRpresFreshP.gz_rclient_freshP
      | exact GzBmapLawsInstP.rheap_nodup_P | exact GzCallConcP.gzc_rheap_disj | exact GzRpresLawsP.gz_rheap_tls_P
      | exact GzCallConcP.gzc_bmap_keep | exact GzBmapHead.gz_bmap_head_bmap | exact GzCstoreP.gz_rclient_blkP
      | exact HMALLOC | exact HFREE | exact strlen_spec_r2_proof.strlen_spec_r2 | exact RHeapTailP.RHEAP_rd_upto8
      | exact GzRheapSsp.gz_rheap_sspP | exact GZ_RHEAP_IMG0 | exact HOPEN | exact HFCNTL
      | exact F_tramp_sys_lseek.tramp_sys_lseek_spec | exact GzCallConcP.gzc_rheap_tsys | exact GzCallConcP.gzc_rauxv_tsys
      | exact GzCallConcP.gzc_sched_apart_tsys | exact GzCallConcP.gzc_sched_dstate | exact GzCallConcP.gzc_tsys_below ].
    all: unfold snprintf_c_proof_r2.SNP_DEPTH; lia.
  Qed.
End GzOpenWalkConc.
