(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzOpenWalkU to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_ca_sound/MrP0/S0TrTail.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzOpenSU GzOpenSUB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require WStr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require MoveBytesS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_snprintf F_snprintf3L Pf_iface ArgsOkD GzSspLawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_pieces.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapApart.
Import ListNotations.
Open Scope Z_scope.

Local Ltac to_evtU :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).

 
Lemma munch1w : forall (m m' : word -> option byte) l h (x : word), Frame.munch [(l, h)] m m' ->
  (bv_unsigned x < l \/ h <= bv_unsigned x) -> m' x = m x.
Proof. intros m m' l h x MU Hx. apply MU. cbn [Frame.outside]. split; [lia | exact I]. Qed.
Lemma magree1 : forall (m m' : word -> option byte) l h,
  Frame.munch [(l, h)] m m' -> Frame.wmono psegsUS m m' ->
  DrvAgree.magree psegsUS (fun a => a < l \/ h <= a) m m'.
Proof.
  intros m m' l h MU WM a Ha Hp. split.
  - apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I].
  - apply WM.
Qed.



Lemma zseq : forall {A B} (m1 : GH -> ZIface.SM ZHooksS.zgS A) (m2 : A -> GH -> ZIface.SM ZHooksS.zgS B)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev)
    (a2 : B) (t2 : Z) (s2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev) (st : PState) Q1 Q ms,
  m1 HK0 (ZHooksS.gs0 d) = Prog.MRet (a1, ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) ->
  (forall l, m2 a1 HK0 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
             = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q1 ms ->
  (forall d1 s1' ms1, Q1 (a1, d1) s1' ms1 ->
     implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 a1) d1) s1' Q ms1) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) st Q ms.
Proof.
  intros A B m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q1 Q ms H1 H2 H3 H4.
  exact (ZliftSKitP.zliftS_seq raw_malloc raw_free psegsUS A B ZHooksD.G0 m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q1 Q ms
           H1 H2 H3 H4).
Qed.

 
Lemma zseq_cps : forall {A B} (m1 : GH -> ZIface.SM ZHooksS.zgS A) (m2 : A -> GH -> ZIface.SM ZHooksS.zgS B)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev)
    (a2 : B) (t2 : Z) (s2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev) (st : PState) Q ms,
  m1 HK0 (ZHooksS.gs0 d) = Prog.MRet (a1, ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) ->
  (forall l, m2 a1 HK0 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
             = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st
    (fun r s' ms' => implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 (fst r)) (snd r)) s' Q ms') ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) st Q ms.
Proof.
  intros A B m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q ms H1 H2 H3.
  apply (ZliftSKitP.zliftS_seq raw_malloc raw_free psegsUS A B ZHooksD.G0 m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st
           (fun r s' ms' => implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 (fst r)) (snd r)) s' Q ms')
           Q ms H1 H2 H3).
  intros d1 s1' ms1 H. exact H.
Qed.

 
Lemma sys_lseek_e : forall s e1 e2 fd off wh r1 x1 s1 r2 x2 s2,
  SysState.sys_lseek s e1 fd off wh = (r1, x1, s1) -> SysState.sys_lseek s e2 fd off wh = (r2, x2, s2) ->
  r1 = r2 /\ s1 = s2 /\ (x1 = x2 \/ (x1 = e1 /\ x2 = e2)).
Proof.
  intros s e1 e2 fd off wh r1 x1 s1 r2 x2 s2 H1 H2. unfold SysState.sys_lseek in H1, H2. cbv zeta in H1, H2.
  destruct (SysState.tick s SysState.K_LSEEK) as [en s0].
  destruct (SysState.desc_of s0 fd) as [dd|]; [| injection H1 as <- <- <-; injection H2 as <- <- <-; auto].
  repeat match type of H1 with
         | context [if ?b then _ else _] => destruct b
         | context [match ?o with Some _ => _ | None => _ end] => destruct o
         end; injection H1 as <- <- <-; injection H2 as <- <- <-; auto.
Qed.
Lemma s64_lt : forall x, SysState.s64 x < 2^63.
Proof.
  intros x. unfold SysState.s64, SysState.m64. pose proof (Z.mod_pos_bound x (2^64) ltac:(lia)) as B.
  destruct (x mod 2 ^ 64 <? 2 ^ 63) eqn:E; [apply Z.ltb_lt in E| apply Z.ltb_ge in E]; lia.
Qed.
Lemma sys_lseek_r : forall s e fd off wh r x s', SysState.sys_lseek s e fd off wh = (r, x, s') -> r = -1 \/ 0 <= r < 2^63.
Proof.
  intros s e fd off wh r x s' H. unfold SysState.sys_lseek in H. cbv zeta in H.
  destruct (SysState.tick s SysState.K_LSEEK) as [en s0].
  destruct (SysState.desc_of s0 fd) as [dd|]; [| injection H as <- _ _; left; reflexivity].
  repeat match type of H with
         | context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E
         | context [match ?o with Some _ => _ | None => _ end] => destruct o
         end; injection H as <- _ _;
    first [ left; reflexivity
          | right; match goal with Hn : (SysState.s64 _ <? 0) = false |- _ =>
                     apply Z.ltb_ge in Hn; split; [exact Hn| apply s64_lt] end ].
Qed.

 
Lemma first_free_range : forall fds i j, SysState.first_free fds i = Some j -> i <= j < i + Z.of_nat (length fds).
Proof.
  induction fds as [|x fds IH]; intros i j H; cbn [SysState.first_free] in H; [discriminate H|].
  destruct (SysState.d_used x =? 0); [injection H as <-; cbn [length]; lia|].
  apply IH in H. cbn [length]. lia.
Qed.
Lemma open_commit_r : forall s fl fd s', SysState.open_commit s fl = (fd, s') -> fd = -1 \/ 3 <= fd < 67.
Proof.
  intros s fl fd s' H. unfold SysState.open_commit in H. cbv zeta in H.
  match type of H with context [SysState.first_free ?l 0] => destruct (SysState.first_free l 0) as [j|] eqn:E end;
    injection H as <- _; [right| left; reflexivity].
  apply first_free_range in E. rewrite length_firstn in E. unfold SysState.FD_BASE, SysState.NFD in *. lia.
Qed.
Lemma sys_open_r : forall s e fl r x s', SysState.sys_open s e fl = (r, x, s') -> r = -1 \/ 3 <= r < 67.
Proof.
  intros s e fl r x s' H. unfold SysState.sys_open in H. destruct (SysState.tick s SysState.K_OPEN) as [en s0].
  cbv beta iota zeta in H.
  repeat match type of H with
         | context [if ?b then _ else _] => destruct b
         end; try (injection H as <- _ _; left; reflexivity).
  destruct (SysState.open_commit s0 fl) as [fd s3] eqn:OC. injection H as <- _ _. exact (open_commit_r _ _ _ _ OC).
Qed.
Lemma sys_open_e : forall s e1 e2 fl r1 x1 s1 r2 x2 s2,
  SysState.sys_open s e1 fl = (r1, x1, s1) -> SysState.sys_open s e2 fl = (r2, x2, s2) ->
  r1 = r2 /\ s1 = s2 /\ (x1 = x2 \/ (x1 = e1 /\ x2 = e2)).
Proof.
  intros s e1 e2 fl r1 x1 s1 r2 x2 s2 H1 H2. unfold SysState.sys_open in H1, H2.
  destruct (SysState.tick s SysState.K_OPEN) as [en s0]. cbv beta iota zeta in H1, H2.
  repeat match type of H1 with
         | context [if ?b then _ else _] => destruct b
         end; try (injection H1 as <- <- <-; injection H2 as <- <- <-; auto; fail).
  destruct (SysState.open_commit s0 fl) as [fd s3].
  injection H1 as <- <- <-; injection H2 as <- <- <-; auto.
Qed.

 
Lemma sys_fcntl_e : forall s e1 e2 fd cmd arg r1 x1 s1 r2 x2 s2,
  SysState.sys_fcntl s e1 fd cmd arg = (r1, x1, s1) -> SysState.sys_fcntl s e2 fd cmd arg = (r2, x2, s2) ->
  r1 = r2 /\ s1 = s2 /\ (x1 = x2 \/ (x1 = e1 /\ x2 = e2)).
Proof.
  intros s e1 e2 fd cmd arg r1 x1 s1 r2 x2 s2 H1 H2. unfold SysState.sys_fcntl in H1, H2.
  destruct (SysState.tick s SysState.K_FCNTL) as [en s0]. cbv beta iota zeta in H1, H2.
  destruct (SysState.desc_of s0 fd) as [dd|]; [| injection H1 as <- <- <-; injection H2 as <- <- <-; auto].
  repeat match type of H1 with
         | context [if ?b then _ else _] => destruct b
         end; injection H1 as <- <- <-; injection H2 as <- <- <-; auto.
Qed.

 
Lemma fcntl_get_arg : forall s e fd cmd x y, (cmd = SysState.F_GETFL \/ cmd = SysState.F_GETFD) ->
  SysState.sys_fcntl s e fd cmd x = SysState.sys_fcntl s e fd cmd y.
Proof.
  intros s e fd cmd x y HC. unfold SysState.sys_fcntl. destruct (SysState.tick s SysState.K_FCNTL) as [en s0].
  cbv beta iota zeta. destruct (SysState.desc_of s0 fd) as [dd|]; [| reflexivity].
  destruct HC as [-> | ->]; reflexivity.
Qed.
Lemma land_mod32 : forall x y b, 0 <= b < 2^32 -> x mod 2^32 = y mod 2^32 -> Z.land x b = Z.land y b.
Proof.
  intros x y b Hb E. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  destruct (Z_lt_dec n 32) as [L|L].
  - rewrite <- (Z.mod_pow2_bits_low x 32 n L), <- (Z.mod_pow2_bits_low y 32 n L), E. reflexivity.
  - replace (Z.testbit b n) with false; [rewrite !andb_false_r; reflexivity|].
    symmetry. rewrite <- (Z.mod_small b (2^32)) by lia. apply Z.mod_pow2_bits_high. lia.
Qed.
Lemma int_of_mod32 : forall w, TrampSysStmt.int_of w mod 2^32 = bv_unsigned w mod 2^32.
Proof.
  intros w. unfold TrampSysStmt.int_of. pose proof (Z.mod_pos_bound (bv_unsigned w) (2^32) ltac:(lia)) as B.
  destruct (bv_unsigned w mod 2 ^ 32 <? 2 ^ 31); [apply Z.mod_mod; lia|].
  rewrite <- (Z.mod_add _ 1 (2^32)) by lia. replace (bv_unsigned w mod 2 ^ 32 - 2 ^ 32 + 1 * 2 ^ 32) with
    (bv_unsigned w mod 2 ^ 32) by lia. apply Z.mod_mod. lia.
Qed.
Lemma fcntl_set_arg : forall s e fd cmd w v, (cmd = SysState.F_SETFL \/ cmd = SysState.F_SETFD) ->
  bv_unsigned w mod 2^32 = v mod 2^32 ->
  SysState.sys_fcntl s e fd cmd (TrampSysStmt.int_of w) = SysState.sys_fcntl s e fd cmd v.
Proof.
  intros s e fd cmd w v HC E. unfold SysState.sys_fcntl. destruct (SysState.tick s SysState.K_FCNTL) as [en s0].
  cbv beta iota zeta. destruct (SysState.desc_of s0 fd) as [dd|]; [| reflexivity].
  assert (EM : TrampSysStmt.int_of w mod 2^32 = v mod 2^32) by (rewrite int_of_mod32; exact E).
  destruct HC as [-> | ->]; cbn -[Z.land SysState.set_slot].
  - rewrite (land_mod32 _ _ SysState.SETFL_BITS ltac:(vm_compute; split; [discriminate| reflexivity]) EM). reflexivity.
  - rewrite (land_mod32 _ _ SysState.FD_CLOEXEC ltac:(vm_compute; split; [discriminate| reflexivity]) EM). reflexivity.
Qed.
 
Lemma lor_mask_mod32 : forall r c, 0 <= c < 2^32 ->
  (Z.lor (Z.land r 18_446_744_073_709_551_615) (Z.land c 18_446_744_073_709_551_615)) mod 2^32 = (Z.lor r c) mod 2^32.
Proof.
  intros r c Hc. apply Z.bits_inj'. intros n Hn.
  destruct (Z_lt_dec n 32) as [L|L].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.lor_spec, !Z.land_spec.
    change 18_446_744_073_709_551_615 with (Z.ones 64). rewrite !Z.ones_spec_low by lia. rewrite !andb_true_r. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

 
Lemma setarg_word : forall r c, 0 <= c < 2^32 ->
  bv_unsigned (Z_to_bv 64 (Z.lor (Z.land r 18_446_744_073_709_551_615) c)) mod 2^32 = (Z.lor r c) mod 2^32.
Proof.
  intros r c Hc. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  apply Z.bits_inj'. intros n Hn. destruct (Z_lt_dec n 32) as [L|L].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.lor_spec, Z.land_spec.
    change 18_446_744_073_709_551_615 with (Z.ones 64). rewrite Z.ones_spec_low by lia. rewrite andb_true_r. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

 
Lemma sys_step_ret : forall {A} (f : SysState.sysS -> Z -> A * Z * SysState.sysS) (g : ZHooksS.zgS),
  exists a g', ZHooksS.sys_step f g = Prog.MRet (a, g').
Proof.
  intros A f g. unfold ZHooksS.sys_step. destruct (f (ZHooksS.gs_sys g) (ZHooksS.gs_errno g)) as [[r e'] s'].
  eexists _, _. reflexivity.
Qed.
Ltac run_steps :=
  cbn [ZHooksS.gh_fcntl ZHooksS.hooksS]; unfold ZIface.sbind, ZIface.sret; cbv beta; cbn [Prog.mbind fst snd]; cbv beta;
  repeat (match goal with |- context [ZHooksS.sys_step ?f ?g] =>
            let r := fresh "r" in let g' := fresh "g" in let E := fresh "E" in
            destruct (sys_step_ret f g) as (r & g' & E); rewrite E end;
          cbn [Prog.mbind fst snd]; cbv beta).

 
Lemma go_firstn_zl : forall l : list Z, firstn (Z.to_nat (Z.of_nat (length l))) l = l.
Proof. intros l. rewrite Nat2Z.id. apply firstn_all. Qed.
Ltac go_cmp_step :=
  match goal with
  | |- context [Z.ltb ?x ?y] => first [rewrite (proj2 (Z.ltb_ge x y)) by lia | rewrite (proj2 (Z.ltb_lt x y)) by lia]
  | |- context [Z.leb ?x ?y] => first [rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia]
  | |- context [Z.max ?x ?y] => first [rewrite (Z.max_l x y) by lia | rewrite (Z.max_r x y) by lia]
  end.
Lemma go_tail_s : forall cnt (x : list Z), 0 <= cnt -> cnt + Z.of_nat (length x) < 2_147_483_647 ->
  Printf_model.tail_pieces cnt (Z.land (if Z.land 0 FmtFp.LEFT_ADJ =? 0 then 0 else Z.land 0 (Z.lnot FmtFp.ZERO_PAD))
                     (Z.lnot FmtFp.ZERO_PAD)) 0 (Z.of_nat (length x)) [] x
  = Some ([[]; x], cnt + Z.of_nat (length x)).
Proof.
  intros cnt x H0 H1.
  unfold Printf_model.tail_pieces, Printf_model.pad_pieces, Prelim.zlength, FmtFp.INT_MAX, FmtFp.LEFT_ADJ, FmtFp.ZERO_PAD.
  cbn [length]. change (Z.of_nat 0) with 0. cbn.
  repeat (go_cmp_step; cbn).
  reflexivity.
Qed.
Lemma go_pieces1 : forall a : list Z, Prelim.zlength a <= 10^6 ->
  exists r, Printf_model.printf_pieces [37; 115; 0] [Printf_model.PA_s a] = Some ([[]; []; a], r)
            /\ r = Prelim.zlength a.
Proof.
  intros a H. unfold Prelim.zlength in *. eexists. split; [| reflexivity].
  unfold Printf_model.printf_pieces. cbn -[firstn Printf_model.tail_pieces].
  unfold Prelim.zlength, FmtFp.INT_MAX. cbn [length Z.of_nat].
  change (Z.of_nat 0) with 0.
  repeat (first [rewrite go_firstn_zl | go_cmp_step]; cbn -[firstn Printf_model.tail_pieces]).
  rewrite go_tail_s by lia; cbn -[Printf_model.tail_pieces].
  all: f_equal; f_equal; lia.
Qed.

 
Lemma zliftS_run_eq : forall {A} (mm mm' : GH -> ZIface.SM ZHooksS.zgS A)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st : PState) Q ms,
  mm HK0 (ZHooksS.gs0 d) = mm' HK0 (ZHooksS.gs0 d) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 mm' d) st Q ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 mm d) st Q ms.
Proof.
  intros A mm mm' d st Q ms E H. unfold ZHooksS.zliftS in *.
  apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in *. rewrite E. exact H.
Qed.

 
Lemma elem_in : forall {A} (x : A) (l : list A), x ∈ l -> In x l.
Proof.
  intros A x l. induction l as [|y l IH]; intros H; [inversion H|].
  inversion H; subst; [left; reflexivity| right; apply IH; assumption].
Qed.

 
Lemma zsys1 : forall (m1 : GH -> ZIface.SM ZHooksS.zgS Z) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (r : Z)
    (g : ZHooksS.zgS) (st : PState) Q ms,
  m1 HK0 (ZHooksS.gs0 d) = Prog.MRet (r, g) -> ZHooksS.gs_log g = [] ->
  implM psegsUS (DslMonad.retD r (ZliftSKitP.zexit g d)) st Q ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q ms.
Proof.
  intros m1 d r g st Q ms H1 HL H.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS Z ZHooksD.G0 m1 d r g st Q ms H1)).
  rewrite HL. cbn [rev ZHooksD.replayD].
  change (implM psegsUS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit g)) (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. exact H.
Qed.



Lemma blk_lookup_cons_ne : forall {P} (x b : N) (e : P * Z) (l : list (N * (P * Z))), x <> b ->
  ZHooksD.blk_lookup x ((b, e) :: l) = ZHooksD.blk_lookup x l.
Proof. intros P x b e l H. cbn. destruct (N.eqb_spec b x); [congruence| reflexivity]. Qed.
Lemma blk_lookup_in : forall {P} (x : N) (l : list (N * (P * Z))) e, ZHooksD.blk_lookup x l = Some e -> In x (map fst l).
Proof.
  intros P x l. induction l as [|[b e'] l IH]; cbn; intros e H; [discriminate|].
  destruct (N.eqb_spec b x) as [E|E]; [left; exact E| right; exact (IH e H)].
Qed.
Lemma fresh_id : forall {P} (bl : list (N * (P * Z))) n x e, Forall (fun y => Z.of_N (fst y) < n) bl -> 0 <= n ->
  ZHooksD.blk_lookup x bl = Some e -> x <> Z.to_N n.
Proof.
  intros P bl n x e HF Hn HL Ex. apply blk_lookup_in in HL. apply in_map_iff in HL. destruct HL as ([y ey] & Ey & Hy).
  cbn in Ey. subst y. rewrite Forall_forall in HF. specialize (HF _ Hy). cbn in HF. subst x. rewrite Z2N.id in HF by lia. lia.
Qed.

 
Lemma nodup_app_r' : forall {A} (l l' : list A), List.NoDup (l ++ l') -> List.NoDup l'.
Proof. intros A l l' H. induction l as [|x l IH]; [exact H|]. inversion H; subst. apply IH. assumption. Qed.

 
Lemma magree_all : forall (m m' : word -> option byte),
  Frame.munch [] m m' -> Frame.wmono psegsUS m m' -> DrvAgree.magree psegsUS (fun _ => True) m m'.
Proof. intros m m' MU WM a Ha _. split; [apply MU; exact I| apply WM]. Qed.

 
Lemma roundup8_mono : forall x e, x <= e -> x + (- x) mod 8 <= e + (- e) mod 8.
Proof. intros x e H. Z.div_mod_to_equations. lia. Qed.

 
Lemma zbytes_no_nul : forall s, Forall (fun c => 0 < c < 256) s -> ~ In (Z_to_bv 8 0) (zbytes s).
Proof.
  intros s HF H. unfold zbytes in H. apply in_map_iff in H. destruct H as (c & E & Hc).
  rewrite Forall_forall in HF. specialize (HF c Hc).
  apply (f_equal (@bv_unsigned 8)) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E.
  change (2 ^ Z.of_N 8) with 256 in E. rewrite Z.mod_small in E by lia. rewrite Z.mod_0_l in E by lia. lia.
Qed.

 
Lemma ivl_apart : forall a n b k, 0 < n -> 0 < k -> (forall x, a <= x < a + n -> ~ (b <= x < b + k)) ->
  a + n <= b \/ b + k <= a.
Proof.
  intros a n b k Hn Hk H. destruct (Z_le_dec (a + n) b) as [H1|H1]; [left; exact H1|].
  destruct (Z_le_dec (b + k) a) as [H2|H2]; [right; exact H2|]. exfalso. apply (H (Z.max a b)); lia.
Qed.

 
Lemma m32_small : forall x, 0 <= x < 2^32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32 x = x.
Proof.
  intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32.
  replace OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.ones32 with (Z.ones 32) by reflexivity.
  rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

 
Lemma run_malloc_deny : forall n (g : ZHooksS.zgS),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.aef_bit (ZHooksS.gs_sched32 g)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.sched_ext (ZHooksS.gs_cfg g)) (ZHooksS.gs_tick g) = true ->
  ZHooksS.gh_malloc HK0 n g
  = Prog.MRet (None, ZHooksS.mkGS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32 (ZHooksS.gs_tick g + 1))
                       (ZHooksS.gs_sched32 g) (ZHooksS.gs_cfg g) (ZHooksS.gs_sys g) DslZlibS.ENOMEM
                       (ZHooksD.ZD (ZHooksS.gs_tick g) :: ZHooksS.gs_log g)).
Proof. intros n g H. cbn [ZHooksS.hooksS ZHooksS.gh_malloc]. unfold ZHooksS.tramp_alloc. rewrite H. reflexivity. Qed.
Lemma run_malloc_ok : forall n (g : ZHooksS.zgS),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.aef_bit (ZHooksS.gs_sched32 g)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.sched_ext (ZHooksS.gs_cfg g)) (ZHooksS.gs_tick g) = false ->
  ZHooksS.gh_malloc HK0 n g
  = Prog.MRet (Some (Z.to_N (ZHooksS.gs_tick g), ZHooksD.G0 (ZHooksS.gs_tick g)),
               ZHooksS.mkGS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32 (ZHooksS.gs_tick g + 1))
                 (ZHooksS.gs_sched32 g) (ZHooksS.gs_cfg g) (ZHooksS.gs_sys g) (ZHooksS.gs_errno g)
                 (ZHooksD.ZA (Z.to_N (ZHooksS.gs_tick g)) n :: ZHooksS.gs_log g)).
Proof. intros n g H. cbn [ZHooksS.hooksS ZHooksS.gh_malloc]. unfold ZHooksS.tramp_alloc. rewrite H. reflexivity. Qed.

 
Lemma bv_ltu_lit : forall a x, 0 <= a < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 x) = (a <? x mod 2^64).
Proof.
  intros a x Ha. unfold bv_ltu. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). rewrite (Z.mod_small a) by lia. reflexivity.
Qed.
 
Ltac if_lit :=
  repeat match goal with
         | |- context [if true then ?x else ?y] => change (if true then x else y) with x
         | |- context [if false then ?x else ?y] => change (if false then x else y) with y
         end.

 
Lemma bv_eqb_m1 : forall p, 0 <= p < 2^64 - 1 -> bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 (-1)) = false.
Proof.
  intros p Hp. unfold bv_eqb. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). rewrite (Z.mod_small p) by lia.
  replace ((-1) mod 2^64) with (2^64 - 1) by reflexivity. apply Z.eqb_neq. lia.
Qed.
 
Lemma bv_eqb_fd : forall fd, - 2^31 <= fd < 2^31 -> fd <> -1 -> bv_eqb (Z_to_bv 64 fd) (Z_to_bv 64 (-1)) = false.
Proof.
  intros fd Hr Hn. unfold bv_eqb. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). replace ((-1) mod 2^64) with (2^64 - 1) by reflexivity.
  apply Z.eqb_neq. intros E. Z.div_mod_to_equations. lia.
Qed.

 
Ltac pcv :=
  match goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?X) _ _ _ _) =>
    let v := eval vm_compute in X in change (Z_to_bv 64 X) with (Z_to_bv 64 v) end.

 
Ltac br_lit :=
  match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    let v := eval vm_compute in c in
    lazymatch v with
    | true => change c with true
    | false => change c with false
    end; if_lit
  end.
 
Ltac at_pc off :=
  match goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?x) _ _ _ _) =>
    let a := eval vm_compute in x in let b := eval vm_compute in (AddrUS.f_gz_open + off) in constr_eq a b end.
 
Ltac walk_until off1 off2 := repeat (first [at_pc off1; fail 1 | at_pc off2; fail 1 | br_lit | zstep]).



Ltac rpc :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
    let v := eval vm_compute in X in
    replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 v) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.



Definition jt_base : Z := AddrUS.f_gz_open - 74172.
Definition jt_byte (i : Z) : byte :=
  match seg_rom psegsUS (wa (jt_base + i)) with Some b => b | None => Z_to_bv 8 0 end.
Definition jt_ro_at (i : nat) : bool :=
  match seg_rom psegsUS (wa (jt_base + Z.of_nat i)) with
  | Some _ => Mem.ro_addr psegsUS (wa (jt_base + Z.of_nat i))
  | None => false
  end.
Definition jt_bytes : list byte := map (fun i => jt_byte (Z.of_nat i)) (seq 0 312).

Lemma jt_chk : forallb jt_ro_at (seq 0 312) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma jt_ro_gen : forall n k, forallb jt_ro_at (seq k n) = true ->
  Mem.ro_bytes psegsUS (jt_base + Z.of_nat k) (map (fun i => jt_byte (Z.of_nat i)) (seq k n)).
Proof.
  intros n. induction n as [|n IH]; intros k H; [exact I|].
  cbn [seq map forallb] in H |- *. apply andb_true_iff in H as [H1 H2]. split.
  - unfold Mem.ro_byte, jt_byte, jt_ro_at in *.
    destruct (seg_rom psegsUS (wa (jt_base + Z.of_nat k))) eqn:E; [split; [reflexivity| exact H1]| discriminate].
  - replace (jt_base + Z.of_nat k + 1) with (jt_base + Z.of_nat (S k)) by lia. apply IH. exact H2.
Qed.

Lemma jt_ro : Mem.ro_bytes psegsUS jt_base jt_bytes.
Proof. pose proof (jt_ro_gen 312 0 jt_chk) as H. rewrite Z.add_0_r in H. exact H. Qed.

 
Definition jt_tgt (c : Z) : Z :=
  bv_signed (bv_extract 0 32 (le_bytes_to_word (firstn 4 (skipn (Z.to_nat (4 * (c - 43))) jt_bytes)))) + jt_base.


Definition hoff (c : Z) : Z :=
  if c =? 43 then 644 else if c =? 70 then 264 else if c =? 71 then 340 else if c =? 78 then 296
  else if c =? 82 then 320 else if c =? 84 then 304 else if c =? 97 then 352 else if c =? 101 then 288
  else if c =? 102 then 312 else if c =? 104 then 280 else if c =? 114 then 328 else if c =? 119 then 364
  else if c =? 120 then 272 else 216.

Lemma jt_tgt_ok : forall c, 43 <= c <= 120 -> jt_tgt c = AddrUS.f_gz_open + hoff c.
Proof.
  intros c Hc.
  assert (H : forallb (fun i => jt_tgt (43 + Z.of_nat i) =? AddrUS.f_gz_open + hoff (43 + Z.of_nat i)) (seq 0 78) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat (c - 43)) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. replace (43 + (c - 43)) with c in H by lia. apply Z.eqb_eq. exact H.
Qed.

 
Definition scan1 (c : Z) (g : gzmode) : option gzmode :=
  if (48 <=? c) && (c <=? 57) then Some (mkMode (gm_mode g) (c - 48) (gm_strategy g) (gm_direct g)
                                            (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 114 then Some (mkMode GZ_READ (gm_level g) (gm_strategy g) (gm_direct g)
                                (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 119 then Some (mkMode GZ_WRITE (gm_level g) (gm_strategy g) (gm_direct g)
                                (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 97 then Some (mkMode GZ_APPEND (gm_level g) (gm_strategy g) (gm_direct g)
                               (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 43 then None
  else if c =? 101 then Some (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g)
                                (gm_excl g) true (gm_nonblock g))
  else if c =? 120 then Some (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g)
                                true (gm_cloexec g) (gm_nonblock g))
  else if c =? 102 then Some (mkMode (gm_mode g) (gm_level g) Z_FILTERED (gm_direct g)
                                (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 104 then Some (mkMode (gm_mode g) (gm_level g) Z_HUFFMAN_ONLY (gm_direct g)
                                (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 82 then Some (mkMode (gm_mode g) (gm_level g) Z_RLE (gm_direct g)
                               (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 70 then Some (mkMode (gm_mode g) (gm_level g) Z_FIXED (gm_direct g)
                               (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 71 then Some (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (-1)
                               (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 78 then Some (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g)
                               (gm_excl g) (gm_cloexec g) true)
  else if c =? 84 then Some (mkMode (gm_mode g) (gm_level g) (gm_strategy g) 1
                               (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else Some g.

Lemma gz_scan_cons : forall c r g,
  gz_scan (c :: r) g = match scan1 c g with Some g' => gz_scan r g' | None => None end.
Proof.
  intros c r g. cbn [gz_scan]. unfold scan1.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

 
Definition gz_mode_fin (g : gzmode) : option gzmode :=
  if gm_mode g =? GZ_NONE then None
  else if gm_mode g =? GZ_READ then
    (if gm_direct g =? 1 then None
     else if gm_direct g =? 0 then Some (mkMode GZ_READ (gm_level g) (gm_strategy g) 1 (gm_excl g)
                                                (gm_cloexec g) (gm_nonblock g))
     else Some g)
  else if gm_direct g =? -1 then None
  else Some g.
Lemma gz_mode_of_fin : forall s, gz_mode_of s = match gz_scan s gm_init with None => None | Some g => gz_mode_fin g end.
Proof. intros s. reflexivity. Qed.

 
Definition scan_ok (g : gzmode) : Prop :=
  (gm_mode g = 0 \/ gm_mode g = 7247 \/ gm_mode g = 31153 \/ gm_mode g = 1) /\
  (gm_direct g = 0 \/ gm_direct g = 1 \/ gm_direct g = -1) /\
  (gm_level g = -1 \/ 0 <= gm_level g <= 9) /\ (0 <= gm_strategy g <= 4).
Lemma scan_ok_init : scan_ok gm_init.
Proof.
  unfold scan_ok, gm_init. cbn [gm_mode gm_direct gm_level gm_strategy].
  unfold GZ_NONE, Z_DEFAULT_COMPRESSION, Z_DEFAULT_STRATEGY. lia.
Qed.
Lemma scan1_ok : forall c g g', scan_ok g -> scan1 c g = Some g' -> scan_ok g'.
Proof.
  intros c g g' Hg H. unfold scan1 in H.
  destruct ((48 <=? c) && (c <=? 57)) eqn:HC.
  { injection H as <-. apply andb_true_iff in HC. destruct HC as [H1 H2]. apply Z.leb_le in H1, H2.
    unfold scan_ok in *. cbn [gm_mode gm_direct gm_level gm_strategy]. lia. }
  repeat (destruct (c =? _); [first [discriminate H| injection H as <-; unfold scan_ok in *;
            cbn [gm_mode gm_direct gm_level gm_strategy];
            unfold GZ_READ, GZ_WRITE, GZ_APPEND, Z_FILTERED, Z_HUFFMAN_ONLY, Z_RLE, Z_FIXED; lia]|]).
  injection H as <-. exact Hg.
Qed.
Lemma scan_ok_scan : forall s g g', scan_ok g -> gz_scan s g = Some g' -> scan_ok g'.
Proof.
  induction s as [|c s IH]; intros g g' Hg H.
  - cbn [gz_scan] in H. injection H as <-. exact Hg.
  - rewrite gz_scan_cons in H. destruct (scan1 c g) as [g1|] eqn:E; [|discriminate H].
    exact (IH g1 g' (scan1_ok c g g1 Hg E) H).
Qed.



Definition oflag_base (g : gzmode) : Z := if gm_excl g then 32961 else 32833.

 
Definition gm_flags (g : gzmode) : Z :=
  Z.lor (if gm_cloexec g then O_CLOEXEC else 0) (if gm_nonblock g then O_NONBLOCK else 0).

 
Lemma flags_or_e : forall g, Z.lor (Z.land (gm_flags g) 18_446_744_073_709_551_615) 524288
  = gm_flags (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g) (gm_excl g) true (gm_nonblock g)).
Proof. intros g. unfold gm_flags. cbn [gm_cloexec gm_nonblock]. destruct (gm_cloexec g), (gm_nonblock g); reflexivity. Qed.
Lemma flags_or_N : forall g, Z.lor (Z.land (gm_flags g) 18_446_744_073_709_551_615) 2048
  = gm_flags (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g) (gm_excl g) (gm_cloexec g) true).
Proof. intros g. unfold gm_flags. cbn [gm_cloexec gm_nonblock]. destruct (gm_cloexec g), (gm_nonblock g); reflexivity. Qed.



Definition scells (g : gzmode) (j0 j1 j2 j3 j4 j5 j6 : list byte) : list cell :=
  [CB 24 j0; C4 (Z_to_bv 64 (gm_mode g)); CB 12 j1; C8 (Z_to_bv 64 35_184_372_088_832); CB 16 j2;
   C4 (Z_to_bv 64 (gm_direct g)); CB 28 j3; C4 (Z_to_bv 64 (gm_level g)); C4 (Z_to_bv 64 (gm_strategy g)); CB 16 j4;
   C4 (Z_to_bv 64 0); CB 4 j5; C8 (Z_to_bv 64 0); CB 112 j6].

 
Lemma bytes_eq_unsigned : forall l1 l2 : list byte, map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|a l1 IH]; destruct l2 as [|b l2]; cbn [map]; intros H; try discriminate; [reflexivity|].
  injection H as Hab Hl. f_equal; [apply bv_eq; exact Hab| exact (IH _ Hl)].
Qed.
Lemma le_cut96 : le8 (Z_to_bv 64 4_294_967_295) = le4 (Z_to_bv 64 (-1)) ++ le4 (Z_to_bv 64 0).
Proof. apply bytes_eq_unsigned. vm_compute. reflexivity. Qed.
Lemma cells_bytes_cut : forall pre post v w1 w2, le8 v = le4 w1 ++ le4 w2 ->
  cells_bytes (pre ++ C8 v :: post) = cells_bytes (pre ++ C4 w1 :: C4 w2 :: post).
Proof.
  intros pre post v w1 w2 H. induction pre as [|c pre IH]; cbn [app cells_bytes cbytes].
  - rewrite H, <- app_assoc. reflexivity.
  - f_equal. exact IH.
Qed.



Definition jsl (a n : nat) (J : list byte) : list byte := firstn n (skipn a J).
Definition ocells (g : gzmode) (fd pp : Z) (J : list byte) : list cell :=
  [CB 4 (jsl 0 4 J); CB 4 (jsl 4 4 J); CB 8 (jsl 8 8 J); CB 8 (jsl 16 8 J);
   C4 (Z_to_bv 64 (gm_mode g)); C4 (Z_to_bv 64 fd); C8 (Z_to_bv 64 pp); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192);
   CB 8 (jsl 48 8 J); CB 8 (jsl 56 8 J); C4 (Z_to_bv 64 (gm_direct g));
   CB 4 (jsl 68 4 J); CB 4 (jsl 72 4 J); CB 4 (jsl 76 4 J); CB 8 (jsl 80 8 J); CB 4 (jsl 88 4 J); CB 4 (jsl 92 4 J);
   C4 (Z_to_bv 64 (gm_level g)); C4 (Z_to_bv 64 (gm_strategy g));
   CB 4 (jsl 104 4 J); CB 4 (jsl 108 4 J); CB 8 (jsl 112 8 J); C4 (Z_to_bv 64 0); CB 4 (jsl 124 4 J);
   C8 (Z_to_bv 64 0);
   CB 8 (jsl 136 8 J); CB 4 (jsl 144 4 J); CB 12 (jsl 148 12 J); CB 8 (jsl 160 8 J); CB 4 (jsl 168 4 J);
   CB 76 (jsl 172 76 J)].
 
Definition pcells (g : gzmode) (pp : Z) (J : list byte) : list cell :=
  [CB 4 (jsl 0 4 J); CB 4 (jsl 4 4 J); CB 8 (jsl 8 8 J); CB 8 (jsl 16 8 J);
   C4 (Z_to_bv 64 (gm_mode g)); CB 4 (jsl 28 4 J); C8 (Z_to_bv 64 pp); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192);
   CB 8 (jsl 48 8 J); CB 8 (jsl 56 8 J); C4 (Z_to_bv 64 (gm_direct g));
   CB 4 (jsl 68 4 J); CB 4 (jsl 72 4 J); CB 4 (jsl 76 4 J); CB 8 (jsl 80 8 J); CB 4 (jsl 88 4 J); CB 4 (jsl 92 4 J);
   C4 (Z_to_bv 64 (gm_level g)); C4 (Z_to_bv 64 (gm_strategy g));
   CB 4 (jsl 104 4 J); CB 4 (jsl 108 4 J); CB 8 (jsl 112 8 J); C4 (Z_to_bv 64 0); CB 4 (jsl 124 4 J);
   C8 (Z_to_bv 64 0);
   CB 8 (jsl 136 8 J); CB 4 (jsl 144 4 J); CB 12 (jsl 148 12 J); CB 8 (jsl 160 8 J); CB 4 (jsl 168 4 J);
   CB 76 (jsl 172 76 J)].
Lemma jsl_length : forall a n J, (a + n <= length J)%nat -> length (jsl a n J) = n.
Proof. intros a n J H. unfold jsl. rewrite length_firstn, length_skipn. lia. Qed.
 
Definition jv (a n : nat) (J : list byte) : Z := bv_unsigned (le_bytes_to_word (jsl a n J)).

 
Lemma firstn_add' : forall {X} n k (l : list X), firstn (n + k) l = firstn n l ++ firstn k (skipn n l).
Proof.
  induction n as [|n IH]; intros k l; [reflexivity|].
  destruct l as [|x l]; cbn; [rewrite firstn_nil; reflexivity| f_equal; apply IH].
Qed.
Lemma jsl_cat : forall a n b k c J, b = (a + n)%nat -> c = (n + k)%nat -> jsl a n J ++ jsl b k J = jsl a c J.
Proof.
  intros a n b k c J -> ->. unfold jsl. rewrite (firstn_add' n k (skipn a J)), skipn_skipn.
  replace (n + a)%nat with (a + n)%nat by lia. reflexivity.
Qed.
Lemma jsl_head : forall n (l1 l2 : list byte), length l1 = n -> jsl 0 n (l1 ++ l2) = l1.
Proof. intros n l1 l2 H. unfold jsl. cbn [skipn]. rewrite <- H. apply firstn_app_exact. Qed.
Lemma jsl_app_r : forall a n (l1 l2 : list byte) k, length l1 = k -> (k <= a)%nat -> jsl a n (l1 ++ l2) = jsl (a - k) n l2.
Proof.
  intros a n l1 l2 k H Hk. unfold jsl. rewrite skipn_app. rewrite (skipn_all2 l1) by lia. rewrite H. reflexivity.
Qed.
 
Lemma pcells_bytes : forall gm pp J, length J = 248%nat ->
  jsl 24 4 J = le4 (Z_to_bv 64 (gm_mode gm)) -> jsl 32 8 J = le8 (Z_to_bv 64 pp) ->
  jsl 40 4 J = le4 (Z_to_bv 64 0) -> jsl 44 4 J = le4 (Z_to_bv 64 8192) -> jsl 64 4 J = le4 (Z_to_bv 64 (gm_direct gm)) ->
  jsl 96 4 J = le4 (Z_to_bv 64 (gm_level gm)) -> jsl 100 4 J = le4 (Z_to_bv 64 (gm_strategy gm)) ->
  jsl 120 4 J = le4 (Z_to_bv 64 0) -> jsl 128 8 J = le8 (Z_to_bv 64 0) ->
  cells_bytes (pcells gm pp J) = J.
Proof.
  intros gm pp J LJ E24 E32 E40 E44 E64 E96 E100 E120 E128.
  unfold pcells. cbn [cells_bytes cbytes]. rewrite <- E24, <- E32. rewrite <- E40 at 1.
  rewrite <- E44, <- E64, <- E96, <- E100, <- E120, <- E128.
  rewrite app_nil_r.
  rewrite (jsl_cat 168 4 172 76 80) by reflexivity. rewrite (jsl_cat 160 8 168 80 88) by reflexivity.
  rewrite (jsl_cat 148 12 160 88 100) by reflexivity. rewrite (jsl_cat 144 4 148 100 104) by reflexivity.
  rewrite (jsl_cat 136 8 144 104 112) by reflexivity. rewrite (jsl_cat 128 8 136 112 120) by reflexivity.
  rewrite (jsl_cat 124 4 128 120 124) by reflexivity. rewrite (jsl_cat 120 4 124 124 128) by reflexivity.
  rewrite (jsl_cat 112 8 120 128 136) by reflexivity. rewrite (jsl_cat 108 4 112 136 140) by reflexivity.
  rewrite (jsl_cat 104 4 108 140 144) by reflexivity. rewrite (jsl_cat 100 4 104 144 148) by reflexivity.
  rewrite (jsl_cat 96 4 100 148 152) by reflexivity. rewrite (jsl_cat 92 4 96 152 156) by reflexivity.
  rewrite (jsl_cat 88 4 92 156 160) by reflexivity. rewrite (jsl_cat 80 8 88 160 168) by reflexivity.
  rewrite (jsl_cat 76 4 80 168 172) by reflexivity. rewrite (jsl_cat 72 4 76 172 176) by reflexivity.
  rewrite (jsl_cat 68 4 72 176 180) by reflexivity. rewrite (jsl_cat 64 4 68 180 184) by reflexivity.
  rewrite (jsl_cat 56 8 64 184 192) by reflexivity. rewrite (jsl_cat 48 8 56 192 200) by reflexivity.
  rewrite (jsl_cat 44 4 48 200 204) by reflexivity. rewrite (jsl_cat 40 4 44 204 208) by reflexivity.
  rewrite (jsl_cat 32 8 40 208 216) by reflexivity. rewrite (jsl_cat 28 4 32 216 220) by reflexivity.
  rewrite (jsl_cat 24 4 28 220 224) by reflexivity. rewrite (jsl_cat 16 8 24 224 232) by reflexivity.
  rewrite (jsl_cat 8 8 16 232 240) by reflexivity. rewrite (jsl_cat 4 4 8 240 244) by reflexivity.
  rewrite (jsl_cat 0 4 4 244 248) by reflexivity.
  unfold jsl. cbn [skipn]. rewrite <- LJ. apply firstn_all.
Qed.
 
Lemma le8_size_want : le8 (Z_to_bv 64 35_184_372_088_832) = le4 (Z_to_bv 64 0) ++ le4 (Z_to_bv 64 8192).
Proof. apply bytes_eq_unsigned. vm_compute. reflexivity. Qed.

 
Ltac jlen := apply jsl_length; match goal with L : length _ = 248%nat |- _ => rewrite L end;
             apply Nat.leb_le; reflexivity.
 
Ltac zlit := split; vm_compute; first [reflexivity| discriminate].

 
Lemma start_word : forall r, (r = -1 \/ 0 <= r < 2^63) ->
  Z.land (Z.land (Z.b2z (Z.land (r + 1) 18_446_744_073_709_551_615 <? 1) + -1) 18_446_744_073_709_551_615)
    (Z.land r 18_446_744_073_709_551_615)
  = (if r =? -1 then 0 else r).
Proof.
  intros r [-> | H]; [reflexivity|].
  change 18_446_744_073_709_551_615 with (Z.ones 64).
  rewrite (Z.land_ones (r + 1)) by lia. rewrite Z.mod_small by lia.
  replace (r + 1 <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (r =? -1) with false by (symmetry; apply Z.eqb_neq; lia).
  change (Z.b2z false + -1) with (-1).
  rewrite Z.land_m1_l, Z.land_comm, <- Z.land_assoc, Z.land_diag, Z.land_ones by lia.
  apply Z.mod_small. lia.
Qed.

 
Lemma oflag_range : forall g, - 2^31 <= gz_oflag g < 2^31.
Proof.
  intros g. unfold gz_oflag.
  destruct (gm_cloexec g), (gm_nonblock g), (gm_mode g =? GZ_READ), (gm_excl g), (gm_mode g =? GZ_WRITE); zlit.
Qed.

 
Lemma oflag_word_w : forall g, gm_mode g = GZ_WRITE ->
  Z.lor (Z.lor (Z.land (oflag_base g) 18_446_744_073_709_551_615) 512) (Z.land (gm_flags g) 18_446_744_073_709_551_615) = gz_oflag g.
Proof.
  intros [mo lv sg dr ex ce nb] MD. cbn [gm_mode] in MD. subst mo.
  unfold oflag_base, gm_flags, gz_oflag. cbn [gm_mode gm_excl gm_cloexec gm_nonblock].
  destruct ex, ce, nb; vm_compute; reflexivity.
Qed.
Lemma oflag_word_a : forall g, gm_mode g = GZ_APPEND ->
  Z.lor (Z.lor (Z.land (oflag_base g) 18_446_744_073_709_551_615) 1024) (Z.land (gm_flags g) 18_446_744_073_709_551_615) = gz_oflag g.
Proof.
  intros [mo lv sg dr ex ce nb] MD. cbn [gm_mode] in MD. subst mo.
  unfold oflag_base, gm_flags, gz_oflag. cbn [gm_mode gm_excl gm_cloexec gm_nonblock].
  destruct ex, ce, nb; vm_compute; reflexivity.
Qed.
Lemma oflag_word_r : forall g, gm_mode g = GZ_READ ->
  Z.lor 32768 (Z.land (gm_flags g) 18_446_744_073_709_551_615) = gz_oflag g.
Proof.
  intros [mo lv sg dr ex ce nb] MD. cbn [gm_mode] in MD. subst mo.
  unfold gm_flags, gz_oflag. cbn [gm_mode gm_excl gm_cloexec gm_nonblock].
  destruct ex, ce, nb; vm_compute; reflexivity.
Qed.

 
Lemma cells_bytes_pw : forall cs cs', Forall2 (fun c c' => cbytes c = cbytes c') cs cs' -> cells_bytes cs = cells_bytes cs'.
Proof. intros cs cs' H. induction H as [|c c' cs cs' Hc _ IH]; [reflexivity|]. cbn [cells_bytes]. rewrite Hc, IH. reflexivity. Qed.
Lemma c4_of_bytes : forall bs, length bs = 4%nat ->
  cbytes (C4 (Z_to_bv 64 (bv_unsigned (le_bytes_to_word bs)))) = cbytes (CB 4 bs).
Proof. intros bs H. cbn [cbytes]. rewrite Z_to_bv_bv_unsigned. exact (WStr.le4_of_bytes bs H). Qed.
Lemma c8_of_bytes : forall bs, length bs = 8%nat ->
  cbytes (C8 (Z_to_bv 64 (bv_unsigned (le_bytes_to_word bs)))) = cbytes (CB 8 bs).
Proof. intros bs H. cbn [cbytes]. rewrite Z_to_bv_bv_unsigned. exact (MoveBytesS.mvb_le8_word bs H). Qed.

 
Lemma rw_cells_rebytes : forall (m : word -> option byte) A cs cs',
  rw_cells psegsUS m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs ->
  rw_cells psegsUS m A cs'.
Proof.
  intros m A cs cs' [[Hwf HB] HW] Hwf' HE HS. split; [split; [exact Hwf'| rewrite HE; exact HB]| rewrite HS; exact HW].
Qed.

 
Ltac seglen := first [ apply length_le4 | apply length_le8 | eassumption | rewrite length_firstn; lia ].
Ltac jslv := repeat (first [ apply jsl_head; seglen
                            | erewrite jsl_app_r; [| seglen | lia]; cbn [Nat.sub] ]).

 
Lemma scs_pcells : forall (m : word -> option byte) A gm pp (j0 j1 j2 j3 j4 j5 j6 : list byte),
  length j0 = 24%nat -> length j1 = 12%nat -> length j2 = 16%nat -> length j3 = 28%nat -> length j4 = 16%nat ->
  length j5 = 4%nat -> length j6 = 112%nat ->
  rw_cells psegsUS m A [CB 24 j0; C4 (Z_to_bv 64 (gm_mode gm)); CB 4 (firstn 4 j1); C8 (Z_to_bv 64 pp);
                        C8 (Z_to_bv 64 35_184_372_088_832); CB 16 j2; C4 (Z_to_bv 64 (gm_direct gm)); CB 28 j3;
                        C4 (Z_to_bv 64 (gm_level gm)); C4 (Z_to_bv 64 (gm_strategy gm)); CB 16 j4; C4 (Z_to_bv 64 0);
                        CB 4 j5; C8 (Z_to_bv 64 0); CB 112 j6] ->
  exists J, length J = 248%nat /\ rw_cells psegsUS m A (pcells gm pp J).
Proof.
  intros m A gm pp j0 j1 j2 j3 j4 j5 j6 L0 L1 L2 L3 L4 L5 L6 CS.
  assert (L1' : length (firstn 4 j1) = 4%nat) by (rewrite length_firstn, L1; reflexivity).
  set (J :=j0 ++ le4 (Z_to_bv 64 (gm_mode gm)) ++ firstn 4 j1 ++ le8 (Z_to_bv 64 pp) ++ le4 (Z_to_bv 64 0)
            ++ le4 (Z_to_bv 64 8192) ++ j2 ++ le4 (Z_to_bv 64 (gm_direct gm)) ++ j3 ++ le4 (Z_to_bv 64 (gm_level gm))
            ++ le4 (Z_to_bv 64 (gm_strategy gm)) ++ j4 ++ le4 (Z_to_bv 64 0) ++ j5 ++ le8 (Z_to_bv 64 0) ++ j6).
  assert (LJ : length J = 248%nat).
  { unfold J. rewrite !length_app, L0, L2, L3, L4, L5, L6, !length_le4, !length_le8, length_firstn, L1. reflexivity. }
  exists J. split; [exact LJ|].
  apply (rw_cells_rebytes _ _ _ _ CS).
  - cbn [pcells cells_wf cell_wf]. repeat split; first [exact I| apply jsl_length; rewrite LJ; apply Nat.leb_le; reflexivity].
  - assert (EJ : cells_bytes [CB 24 j0; C4 (Z_to_bv 64 (gm_mode gm)); CB 4 (firstn 4 j1); C8 (Z_to_bv 64 pp);
                        C8 (Z_to_bv 64 35_184_372_088_832); CB 16 j2; C4 (Z_to_bv 64 (gm_direct gm)); CB 28 j3;
                        C4 (Z_to_bv 64 (gm_level gm)); C4 (Z_to_bv 64 (gm_strategy gm)); CB 16 j4; C4 (Z_to_bv 64 0);
                        CB 4 j5; C8 (Z_to_bv 64 0); CB 112 j6] = J).
    { cbn [cells_bytes cbytes]. rewrite le8_size_want, app_nil_r, <- !app_assoc. reflexivity. }
    rewrite EJ. apply pcells_bytes; [exact LJ| unfold J; jslv ..].
  - reflexivity.
Qed.

 
Definition opq (P : Prop) : Prop := P.

 
Lemma roundup8_le : forall x p, x <= p -> p mod 8 = 0 -> x + (- x) mod 8 <= p.
Proof. intros x p H Hp. Z.div_mod_to_equations. lia. Qed.

 
Lemma fd_word : forall (w : word) fd, bv_signed w = fd -> - 2^31 <= fd < 2^31 -> w = Z_to_bv 64 fd.
Proof.
  intros w fd H R. apply bv_eq_signed. rewrite Z_to_bv_signed, bv_swrap_small; [exact H|].
  assert (HM : bv_half_modulus 64 = 2^63) by reflexivity. rewrite HM. lia.
Qed.

 
Lemma snp_pcells : forall (m : word -> option byte) A (path o : list Z) (n : Z) (junk : list byte),
  o = path -> n = Z.of_nat (length path) + 1 ->
  rw_cells psegsUS m A [CB (Z.to_nat (Z.min (Prelim.zlength o) (n - 1)))
                          (F_fmt_fp_lib.zb (firstn (Z.to_nat (Z.min (Prelim.zlength o) (n - 1))) o));
                        CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n - 1 - Z.min (Prelim.zlength o) (n - 1))) junk] ->
  rw_cells psegsUS m A [CB (length path + 1) (zbytes (path ++ [0]))].
Proof.
  intros m A path o n junk -> -> CS.
  assert (EK : Z.min (Prelim.zlength path) (Z.of_nat (length path) + 1 - 1) = Z.of_nat (length path))
    by (unfold Prelim.zlength; lia).
  rewrite EK, Nat2Z.id, firstn_all in CS.
  replace (Z.of_nat (length path) + 1 - 1 - Z.of_nat (length path)) with 0 in CS by lia.
  change (Z.to_nat 0) with 0%nat in CS.
  pose proof CS as CSW. destruct CSW as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (_ & _ & HJ & _).
  destruct junk as [|b junk]; [| cbn in HJ; discriminate HJ].
  apply (rw_cells_rebytes _ _ _ _ CS).
  - cbn [cells_wf cell_wf]. split; [unfold zbytes; rewrite length_map, length_app; reflexivity| exact I].
  - cbn [cells_bytes cbytes]. unfold zbytes, F_fmt_fp_lib.zb. rewrite map_app, !app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

 
Lemma fin_facts : forall g gm, scan_ok g -> gz_mode_fin g = Some gm ->
  (gm_mode gm = GZ_WRITE \/ gm_mode gm = GZ_READ \/ gm_mode gm = GZ_APPEND) /\ scan_ok gm.
Proof.
  intros [mo lv sg dr ex ce nb] gm OK H. unfold gz_mode_fin in H. unfold scan_ok in *.
  cbn [gm_mode gm_direct gm_level gm_strategy] in *. unfold GZ_NONE, GZ_READ, GZ_WRITE, GZ_APPEND in *.
  destruct (Z.eqb_spec mo 0); [discriminate H|].
  destruct (Z.eqb_spec mo 7247).
  - destruct (Z.eqb_spec dr 1); [discriminate H|].
    destruct (Z.eqb_spec dr 0); injection H as <-; cbn [gm_mode gm_direct gm_level gm_strategy]; lia.
  - destruct (Z.eqb_spec dr (-1)); [discriminate H|]. injection H as <-. cbn [gm_mode gm_direct gm_level gm_strategy].
    lia.
Qed.



Definition lf_ok {A} (mm : GH -> ZIface.SM ZHooksS.zgS A) : Prop :=
  forall t sc cf sy e, exists a g, mm HK0 (ZHooksS.mkGS t sc cf sy e []) = Prog.MRet (a, g)
    /\ forall l, mm HK0 (ZHooksS.mkGS t sc cf sy e l)
                 = Prog.MRet (a, ZHooksS.mkGS (ZHooksS.gs_tick g) sc cf (ZHooksS.gs_sys g) (ZHooksS.gs_errno g)
                                   (ZHooksS.gs_log g ++ l)).

Lemma lf_ret : forall A (a : A), lf_ok (fun _ => ZIface.sret a).
Proof. intros A a t sc cf sy e. exists a, (ZHooksS.mkGS t sc cf sy e []). split; [reflexivity|]. intros l. reflexivity. Qed.
Lemma lf_malloc : forall n, lf_ok (fun hk => ZHooksS.gh_malloc hk n).
Proof.
  intros n t sc cf sy e. cbn [ZHooksS.hooksS ZHooksS.gh_malloc]. unfold ZHooksS.tramp_alloc. cbn.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.aef_bit sc
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.sched_ext cf) t);
    (eexists _, _; split; [reflexivity| intros l; reflexivity]).
Qed.
Lemma lf_free : forall b, lf_ok (fun hk => ZHooksS.gh_free hk b).
Proof. intros b t sc cf sy e. eexists _, _. split; [reflexivity| intros l; reflexivity]. Qed.
Lemma lf_open : forall p fl md, lf_ok (fun hk => ZHooksS.gh_open hk p fl md).
Proof.
  intros p fl md t sc cf sy e. cbn [ZHooksS.hooksS ZHooksS.gh_open]. unfold ZHooksS.sys_step.
  cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  destruct (SysState.sys_open sy e fl) as [[r e'] s']. eexists _, _. split; [reflexivity| intros l; reflexivity].
Qed.
Lemma lf_lseek : forall fd off wh, lf_ok (fun hk => ZHooksS.gh_lseek hk fd off wh).
Proof.
  intros fd off wh t sc cf sy e. cbn [ZHooksS.hooksS ZHooksS.gh_lseek]. unfold ZHooksS.sys_step.
  cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  destruct (SysState.sys_lseek sy e fd off wh) as [[r e'] s']. eexists _, _. split; [reflexivity| intros l; reflexivity].
Qed.
Lemma lf_fcntl : forall fd c a, lf_ok (fun hk => ZHooksS.gh_fcntl hk fd c a).
Proof.
  intros fd c a t sc cf sy e. cbn [ZHooksS.hooksS ZHooksS.gh_fcntl]. unfold ZHooksS.sys_step.
  cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  destruct (SysState.sys_fcntl sy e fd c a) as [[r e'] s']. eexists _, _. split; [reflexivity| intros l; reflexivity].
Qed.
Lemma lf_bind : forall A B (mm : GH -> ZIface.SM ZHooksS.zgS A) (k : A -> GH -> ZIface.SM ZHooksS.zgS B),
  lf_ok mm -> (forall a, lf_ok (k a)) -> lf_ok (fun hk => ZIface.sbind (mm hk) (fun a => k a hk)).
Proof.
  intros A B mm k Hm Hk t sc cf sy e. destruct (Hm t sc cf sy e) as (a1 & g1 & _ & L1).
  destruct (Hk a1 (ZHooksS.gs_tick g1) sc cf (ZHooksS.gs_sys g1) (ZHooksS.gs_errno g1)) as (a2 & g2 & R2 & L2).
  exists a2, (ZHooksS.mkGS (ZHooksS.gs_tick g2) sc cf (ZHooksS.gs_sys g2) (ZHooksS.gs_errno g2)
                (ZHooksS.gs_log g2 ++ ZHooksS.gs_log g1)).
  unfold ZIface.sbind. split.
  - rewrite (L1 []). cbn [Prog.mbind fst snd]. rewrite app_nil_r. rewrite (L2 (ZHooksS.gs_log g1)). reflexivity.
  - intros l. rewrite (L1 l). cbn [Prog.mbind fst snd]. rewrite (L2 (ZHooksS.gs_log g1 ++ l)). cbn [ZHooksS.gs_tick
      ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log]. rewrite app_assoc. reflexivity.
Qed.

 
Ltac lf_auto :=
  repeat first
    [ apply lf_ret
    | apply lf_malloc | apply lf_free | apply lf_open | apply lf_lseek | apply lf_fcntl
    | apply lf_bind
    | match goal with |- forall _, _ => intros ? end
    | match goal with |- lf_ok _ => progress (cbv beta iota) end
    | match goal with |- lf_ok (fun _ => if ?c then _ else _) => destruct c end
    | match goal with |- lf_ok (fun _ => match ?x with _ => _ end) => destruct x end
    | progress unfold GzOpenM.gz_open_tail, GzOpenM.gz_fd_flags ].

 
Lemma lf_k1 : forall (path : list Z) (fd : Z) (mode : list Z) (r : option (Prog.blk * (Z -> Z))),
  lf_ok (fun hk : GH => match r with
                        | None => ZIface.sret None
                        | Some (self, _) =>
                            match gz_mode_of mode with
                            | None => ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None)
                            | Some gm =>
                                ZIface.sbind (ZHooksS.gh_malloc hk (Z.of_nat (length path) + 1)) (fun r2 =>
                                match r2 with
                                | None => ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None)
                                | Some (pblk, _) =>
                                    if fd =? -1
                                    then ZIface.sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM) (fun fd' =>
                                           if fd' =? -1
                                           then ZIface.sbind (ZHooksS.gh_free hk pblk) (fun _ =>
                                                  ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None))
                                           else GzOpenM.gz_open_tail hk self pblk path gm fd')
                                    else ZIface.sbind (GzOpenM.gz_fd_flags hk gm fd)
                                           (fun _ => GzOpenM.gz_open_tail hk self pblk path gm fd)
                                end)
                            end
                        end).
Proof. intros path fd mode r. destruct r as [[self g]|]; lf_auto. Qed.

 
Lemma lf_k2 : forall (self : N) (path : list Z) (fd : Z) (gm : gzmode) (r2 : option (Prog.blk * (Z -> Z))),
  lf_ok (fun hk : GH => match r2 with
                        | None => ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None)
                        | Some (pblk, _) =>
                            if fd =? -1
                            then ZIface.sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM) (fun fd' =>
                                   if fd' =? -1
                                   then ZIface.sbind (ZHooksS.gh_free hk pblk) (fun _ =>
                                          ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None))
                                   else GzOpenM.gz_open_tail hk self pblk path gm fd')
                            else ZIface.sbind (GzOpenM.gz_fd_flags hk gm fd)
                                   (fun _ => GzOpenM.gz_open_tail hk self pblk path gm fd)
                        end).
Proof. intros self path fd gm r2. destruct r2 as [[pb g]|]; lf_auto. Qed.
 
Lemma lf_k3 : forall (self pblk : N) (path : list Z) (gm : gzmode) (fd' : Z),
  lf_ok (fun hk : GH => if fd' =? -1
                        then ZIface.sbind (ZHooksS.gh_free hk pblk) (fun _ =>
                               ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None))
                        else GzOpenM.gz_open_tail hk self pblk path gm fd').
Proof. intros self pblk path gm fd'. lf_auto. Qed.

Section GzOpenWalk.
  Context {rc : runConstT}.
   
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

  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Lemma TLSB : forall i, 0 <= i < 8 -> bv_unsigned (Z_to_bv 64 RATPS) - 48 + i < ATOP.
  Proof using TLSB0. intros i Hi. unfold GzCallP.GZ_TLS_BELOW in TLSB0. lia. Qed.

   
  Lemma cpre_lower : forall (D TICKS k D' TICKS' : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 sp tp : word) (fc : bv 32) (lo B : Z),
    0 <= k -> 0 <= D' -> D' + k <= D -> TICKS' <= TICKS ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    (forall x : word, (bv_unsigned x < bv_unsigned sp - k \/ bv_unsigned sp <= bv_unsigned x) -> m1 x = m x) ->
    DrvAgree.magree psegsUS (fun a => a < bv_unsigned sp - k \/ bv_unsigned sp <= a) m m1 ->
    Frame.wmono psegsUS m m1 -> mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp - k) ->
    (bv_unsigned sp - k) mod 16 = 0 -> bv_unsigned ra2 mod 2 = 0 ->
    cpre D' TICKS' m1 st d LB LBL ra2 (Z_to_bv 64 (bv_unsigned sp - k)) tp fc lo B.
  Proof using GZ_PRELRO_FRAME GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_SCHED_BELOW GZ_SCHED_FRAME TLSB0.
    intros D TICKS k D' TICKS' m m1 st d LB LBL ra ra2 sp tp fc lo B Hk HD' HDk HT Hpre Uq MA WM MI1 ST1 S16 RA2.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HERRP as (HERR & HEAP1 & HEAP2).
    destruct Hxpre as (HTPe & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (HA0 : 0 <= ATOP) by (pose proof (@ATOP_lo rc); lia).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - k)) = bv_unsigned sp - k) by (rewrite unsigned_lit by lia; reflexivity).
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre. rewrite USP.
    split; [split|].
    - apply (GZ_RHEAP_FRAME st (LB ++ LBL) m m1 HR WM). intros x Hx. apply Uq. lia.
    - split; [exact HL|]. split; [exact HND|].
      split; [apply (GZ_RAUXV_FRAME m m1 B HAUX WM); intros x Hx; apply Uq; lia|].
      split; [lia|].
      split.
      { unfold TrampSysStmt.sys_pre. rewrite USP.
        split; [apply (SysCellsP.sys_cells_magree psegsUS AddrUS.d_fabsent _ m m1 _ MA); [| exact HSYS];
                intros a Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; lia|].
        split; [exact ST1|]. split; [lia|]. split; [exact MI1|]. split; [lia| exact HTP]. }
      split.
      { unfold TrampSysStmt.errno_pre. rewrite USP.
        split; [apply (DrvAgree.rw_cells_magree psegsUS _ m m1 _ _ MA HERR); cbn [cells_size csize]; intros a Ha; lia|].
        split; lia. }
      split; [apply (GZ_SCHED_FRAME m m1 d HSCH WM); intros x Hx; apply Uq; pose proof (GZ_SCHED_BELOW _ Hx); lia|].
      split; [exact HATOP| exact HBRK].
    - split; [exact HTPe|]. split; [exact S16|]. split; [exact RA2|]. split; [exact HFRM|]. split; [exact HB47|].
      split; [apply (GZ_PRELRO_FRAME m m1 HPRL WM); intros x Hx; apply Uq; lia|].
      split.
      { destruct HLOC as (H48 & L & c & RL & RC & ROM). split; [exact H48|].
        destruct RC as (RCw & RC0 & RC8 & _).
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length [C8 c] RCw) in RC8.
        cbn [cells_size csize] in RC8.
        destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsUS m1 (bv_unsigned L + 40) ltac:(lia) ltac:(lia) ROM) as [c' RC'].
        exists L, c'. split; [| split; [exact RC'| exact ROM]].
        apply (GzDpostSeqP.gzpn_ro_cells_agree psegsUS m m1 (bv_unsigned tp - 48) [C8 L] RL).
        intros i Hi. cbn [cells_size csize] in Hi. apply Uq.
        pose proof (TLSB (Z.of_nat i) ltac:(lia)) as TB. rewrite <- HTPe in TB.
        rewrite Mem.wa_unsigned by lia. lia. }
      split; [exact HS32|]. split; [exact HAN|]. split; [lia|]. split; [exact HCFG| exact HIDS].
  Qed.

  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.

   
  Lemma magree_of_rpres : forall LB sp X m m', rpresS LB sp X m m' ->
    DrvAgree.magree psegsUS (fun a => rclientS LB sp a /\ ~ X a) m m'.
  Proof using GZ_RPRES_CLIENT. intros LB sp X m m' RP a Ha [Hc Hx]. exact (GZ_RPRES_CLIENT LB sp X m m' a RP Ha Hc Hx). Qed.

   
  Lemma keep_frame : forall (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem) (st2 : PState)
      (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B S : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> bv_unsigned sp' = S ->
    (forall a, S <= a < S + Z.of_nat (cells_size cs) -> ~ X a /\ ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) ->
    rw_cells psegsUS m1 S cs -> rw_cells psegsUS m2 S cs.
  Proof using GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT.
    intros LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B S cs ((_ & _ & _ & _ & _ & RP & _) & _) HS HX C.
    apply (DrvAgree.rw_cells_magree psegsUS _ m1 m2 S cs (magree_of_rpres _ _ _ _ _ RP) C).
    intros a Ha. rewrite HS. split; [apply GZ_RCLIENT_ABOVE; lia|].
    intros [H|H]; [exact (proj1 (HX a Ha) H)| exact (proj2 (HX a Ha) H)].
  Qed.

   
  Lemma frame_not_xsys : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z), 64 <= D ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    forall a, bv_unsigned sp - 64 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a.
  Proof using GZ_SCHED_BELOW.
    intros D TICKS m st d LB LBL ra sp tp fc lo B HD ((_ & _ & _ & _ & _ & (_ & _ & LOD & _ & SAP & _) & (_ & EAP & _) & _ & HATOP & _) & _) a Ha.
    pose proof (@ATOP_lo rc) as HA0. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *.
    intros [H|[H|H]]; [lia| lia|]. pose proof (GZ_SCHED_BELOW _ H). lia.
  Qed.

   
  Lemma inv_init : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) (m1 : mem),
    64 <= D -> cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    Frame.munch [(bv_unsigned sp - 64, bv_unsigned sp)] m m1 -> Frame.wmono psegsUS m m1 -> mem_inv psegsUS m1 ->
    stk psegsUS m1 lo (bv_unsigned sp) ->
    cpost sp tp LB LBL (fun _ => False) lo m st d m1 LBL fc B.
  Proof using GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_STK GZ_SCHED_BELOW GZ_SCHED_FRAME.
    intros D TICKS m st d LB LBL ra sp tp fc lo B m1 HD PRE MU WM MI ST.
    exact (GzDpostSeqP.gz_call_post_frame psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
             D TICKS m st d LB LBL ra sp tp fc lo B (bv_unsigned sp - 64) m1 (fun _ => False) PRE ltac:(lia) MU WM MI ST).
  Qed.

   
  Lemma inv_extend : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) (X1 Xk : Z -> Prop) (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32),
    64 <= D ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    (forall a, X1 a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall i, 0 <= i < 8 -> ~ X1 (bv_unsigned tp - 48 + i)) ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 -> DState.d_alloc_n d1 + 0 < 2^31 ->
    cpost (Z_to_bv 64 (bv_unsigned sp - 64)) tp LB LBL1 Xk lo m1 st2 d2 m2 LBL2 fc2 B ->
    stk psegsUS m2 (bv_unsigned sp - 64) (bv_unsigned sp) ->
    cpost sp tp LB LBL (fun a => X1 a \/ Xk a) lo m st2 d2 m2 LBL2 fc2 B.
  Proof using GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW GZ_SCHED_FRAME GZ_TLS_CLIENT.
    intros D TICKS m st d LB LBL ra sp tp fc lo B X1 Xk st1 d1 m1 LBL1 fc1 st2 d2 m2 LBL2 fc2 HD PRE P1 X1B X1T S1 C1 A1 A1T P2 STK2.
    pose proof PRE as PRE'. destruct PRE' as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _) & _ & _ & HATOP & _) &
                                             (_ & _ & HRA & _ & _ & _ & _ & _ & _ & HAT & _ & _)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 64)) = bv_unsigned sp - 64) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                  D TICKS D 0 m st d LB LBL ra ra sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 PRE P1 X1B X1T
                  ltac:(lia) HRA S1 C1 A1 A1T) as PRE1.
    pose proof P2 as P2'. destruct P2' as ((MI2 & _) & _).
    pose proof (GzDpostSeqP.gz_call_post_seq psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS
                  GZ_RPRES_WEAKEN D m1 st1 d1 LB LBL1 sp (Z_to_bv 64 (bv_unsigned sp - 64)) tp lo B m1 m2 m2 Xk Xk st2 d2 LBL2
                  fc2 (proj1 PRE1) ltac:(rewrite USP; lia) (Frame.munch_refl _ _) (Frame.wmono_refl _ _) P2
                  (Frame.munch_refl _ _) (Frame.wmono_refl _ _) MI2 ltac:(rewrite USP; exact STK2) (fun a H => H)) as P2S.
    destruct P1 as (DP1 & _). destruct P2S as (DP2 & XP2).
    split; [| exact XP2].
    apply (GzDpostSeqP.gz_dpost_trans psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL2 X1 Xk lo B m m1 m2 st1 st2 d1 d2 DP1 DP2).
    destruct DP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & KP1). exact KP1.
  Qed.

   
  Lemma cpost_weaken : forall (sp tp : word) (LB LBL : list block) (X X' : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B -> (forall a, X a -> X' a) ->
    cpost sp tp LB LBL X' lo m st' d' m' LBL' fc' B.
  Proof using GZ_RPRES_WEAKEN.
    intros sp tp LB LBL X X' lo m st' d' m' LBL' fc' B ((MI & ST & RA & RH & LR & RP & SC & EC & SR & LS) & XP) XX.
    assert (RP' : rpresS (LB ++ LBL) (bv_unsigned sp) (fun a => X' a \/ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) m m').
    { apply (GZ_RPRES_WEAKEN _ _ _ _ _ _ _ _ RP); [lia| intros b Hb; exact Hb|].
      intros a [H|H]; [left; exact (XX a H)| right; exact H]. }
    assert (LS' : forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X' a)).
    { intros k Hk. destruct (LS k Hk) as [H|H]; [left; exact H| right; intros a Ha; exact (XX a (H a Ha))]. }
    exact (conj (conj MI (conj ST (conj RA (conj RH (conj LR (conj RP' (conj SC (conj EC (conj SR LS'))))))))) XP).
  Qed.

   
  Hypothesis BMAP_IN0 : GzCallP.BMAP_IN bmapS.
   
  Hypothesis GZ_RHEAP_POS0 : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis GZ_AL16 : GzHeapRdLaws.GZ_RHEAP_AL16 RHEAP.

  

  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc psegsUS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_RESTRICT : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis GZ_RCLIENT_FRESH : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.

  Lemma cpost_hstore : forall (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m1 : mem) (LBL' : list block) (fc' : bv 32) (B : Z) (m2 : mem) (W : Z -> Prop),
    cpost sp tp LB LBL X lo m st' d' m1 LBL' fc' B -> tp = Z_to_bv 64 RATPS -> ATOP <= lo -> ATOP <= B ->
    ATOP <= bv_unsigned sp ->
    (forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP) ->
    (forall a, W a -> GzCallP.gz_in_blks LBL' a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall x : word, ~ W (bv_unsigned x) -> m2 x = m1 x) ->
    Frame.wmono psegsUS m1 m2 -> mem_inv psegsUS m2 ->
    cpost sp tp LB LBL X lo m st' d' m2 LBL' fc' B.
  Proof using GZ_HEAP_APART_XSYS GZ_RAUXV_HSTORE GZ_RCLIENT_FRESH GZ_RHEAP_BELOW GZ_RHEAP_HSTORE GZ_RPRES_RESTRICT
      GZ_RPRES_TRANS GZ_RPRES_X GZ_SCHED_BELOW GZ_SCHED_FRAME.
    intros sp tp LB LBL X lo m st' d' m1 LBL' fc' B m2 W
      ((MI1 & STK1 & RX1 & RH1 & LR1 & RP1 & SC1 & EC1 & SR1 & KP1) & XP1) TP HAL HAB HAS BLW HW EQ WM MI2.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (WIN : forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL') a).
    { intros a Ha. destruct (proj1 (HW a Ha)) as (k & Hk & Hka). exists k. split; [apply in_or_app; right; exact Hk| exact Hka]. }
    assert (WAT : forall a, W a -> 0 <= a < ATOP).
    { intros a Ha. destruct (WIN a Ha) as (k & Hk & Hka). pose proof (GZ_RHEAP_BELOW _ _ _ _ RH1 Hk). lia. }
    assert (WXS : forall a, W a -> ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a).
    { intros a Ha. rewrite TP. exact (GZ_HEAP_APART_XSYS _ _ _ a RH1 (WIN a Ha)). }
    assert (EQa : forall a, 0 <= a < 2^64 -> ~ W a -> m2 (Mem.wa a) = m1 (Mem.wa a)).
    { intros a Ha Hn. apply EQ. rewrite Mem.wa_unsigned by lia. exact Hn. }
    assert (MAG : DrvAgree.magree psegsUS (fun a => ~ W a) m1 m2).
    { intros a Ha Hn. split; [exact (EQa a Ha Hn)| apply WM]. }
    destruct STK1 as (S0 & S1 & S2).
    split; [split|].
    - exact MI2.
    - split.
      { split; [exact S0|]. split; [exact S1|]. intros a Ha. destruct (S2 a Ha) as [Hw (b & Hb)].
        split; [apply WM; exact Hw|]. exists b. unfold mrd in *.
        rewrite (EQa a ltac:(lia)); [exact Hb| intros HWa; pose proof (WAT a HWa); lia]. }
      split.
      { apply (GZ_RAUXV_HSTORE st' (LB ++ LBL') m1 m2 B RX1 RH1 WM). intros x [[Hx Hnb]|Hx]; apply EQ.
        - intros HWa. exact (Hnb (WIN _ HWa)).
        - intros HWa. pose proof (WAT _ HWa). lia. }
      split.
      { apply (GZ_RHEAP_HSTORE st' (LB ++ LBL') m1 m2 RH1 WM). intros x _ Hnb. apply EQ. intros HWa. exact (Hnb (WIN _ HWa)). }
      split; [exact LR1|].
      split.
      { apply (GZ_RPRES_TRANS _ _ _ m m1 m2 RP1).
        apply (GZ_RPRES_RESTRICT _ _ W).
        - apply (GZ_RPRES_X (LB ++ LBL) lo (bv_unsigned sp) W m1 m2); [| exact BLW| exact WM|].
          + exact HAL.
          + intros x _ Hx. exact (EQ x Hx).
        - intros a HWa Hc. exfalso. destruct (HW a HWa) as [Hin Hnin].
          refine (GZ_RCLIENT_FRESH st' (LB ++ LBL) (LB ++ LBL') m1 (bv_unsigned sp) a RH1 (WIN a HWa) Hnin _ Hc).
          pose proof (WAT a HWa). lia. }
      split.
      { apply (SysCellsP.sys_cells_magree psegsUS AddrUS.d_fabsent _ m1 m2 _ MAG); [| exact SC1].
        intros a Ha HWa. apply (WXS a HWa). unfold GzCallP.gz_xsys. left. exact Ha. }
      split.
      { apply (DrvAgree.rw_cells_magree psegsUS _ m1 m2 _ _ MAG EC1).
        intros a Ha HWa. cbn [cells_size csize] in Ha. apply (WXS a HWa). unfold GzCallP.gz_xsys. right. left. lia. }
      split.
      { apply (GZ_SCHED_FRAME m1 m2 d' SR1 WM). intros x Hx. apply EQ. intros HWa.
        apply (WXS _ HWa). unfold GzCallP.gz_xsys. right. right. exact Hx. }
      exact KP1.
    - exact XP1.
  Qed.

  

  Lemma cpost_pcall : forall (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m1 : mem) (LBL' : list block) (fc' : bv 32) (B : Z) (m2 : mem) (W : Z -> Prop) (fc2 : bv 32),
    cpost sp tp LB LBL X lo m st' d' m1 LBL' fc' B -> tp = Z_to_bv 64 RATPS -> ATOP <= lo -> ATOP <= B ->
    ATOP <= bv_unsigned sp -> bv_unsigned sp <= B ->
    (forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP) ->
    (forall a, W a -> GzCallP.gz_in_blks LBL' a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall x : word, ~ W (bv_unsigned x) -> ~ (lo <= bv_unsigned x < bv_unsigned sp - 64) -> m2 x = m1 x) ->
    Frame.wmono psegsUS m1 m2 -> mem_inv psegsUS m2 -> stk psegsUS m2 lo (bv_unsigned sp) -> frm0 fc2 ->
    cpost sp tp LB LBL X lo m st' d' m2 LBL' fc2 B.
  Proof using GZ_HEAP_APART_XSYS GZ_RAUXV_HSTORE GZ_RCLIENT_FRESH GZ_RHEAP_BELOW GZ_RHEAP_HSTORE GZ_RPRES_RESTRICT
      GZ_RPRES_TRANS GZ_RPRES_X GZ_SCHED_BELOW GZ_SCHED_FRAME TLSB0.
    intros sp tp LB LBL X lo m st' d' m1 LBL' fc' B m2 W fc2
      ((MI1 & STK1 & RX1 & RH1 & LR1 & RP1 & SC1 & EC1 & SR1 & KP1) & XP1) TP HAL HAB HAS HSB BLW HW EQ WM MI2 ST2 FRM2.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (WIN : forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL') a).
    { intros a Ha. destruct (proj1 (HW a Ha)) as (k & Hk & Hka). exists k. split; [apply in_or_app; right; exact Hk| exact Hka]. }
    assert (WAT : forall a, W a -> 0 <= a < ATOP).
    { intros a Ha. destruct (WIN a Ha) as (k & Hk & Hka). pose proof (GZ_RHEAP_BELOW _ _ _ _ RH1 Hk). lia. }
    assert (WXS : forall a, W a -> ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a).
    { intros a Ha. rewrite TP. exact (GZ_HEAP_APART_XSYS _ _ _ a RH1 (WIN a Ha)). }
    assert (EQa : forall a, 0 <= a < 2^64 -> ~ W a -> a < ATOP -> m2 (Mem.wa a) = m1 (Mem.wa a)).
    { intros a Ha Hn Hl. apply EQ; rewrite Mem.wa_unsigned by lia; [exact Hn| lia]. }
    assert (MAG : DrvAgree.magree psegsUS (fun a => ~ W a /\ a < ATOP) m1 m2).
    { intros a Ha [Hn Hl]. split; [exact (EQa a Ha Hn Hl)| apply WM]. }
    pose proof (TLSB 0 ltac:(lia)) as TL. rewrite <- TP in TL.
    split; [split|].
    - exact MI2.
    - split; [exact ST2|].
      split.
      { apply (GZ_RAUXV_HSTORE st' (LB ++ LBL') m1 m2 B RX1 RH1 WM). intros x [[Hx Hnb]|Hx]; apply EQ.
        - intros HWa. exact (Hnb (WIN _ HWa)).
        - lia.
        - intros HWa. pose proof (WAT _ HWa). lia.
        - lia. }
      split.
      { apply (GZ_RHEAP_HSTORE st' (LB ++ LBL') m1 m2 RH1 WM). intros x Hx Hnb. apply EQ; [| lia].
        intros HWa. exact (Hnb (WIN _ HWa)). }
      split; [exact LR1|].
      split.
      { apply (GZ_RPRES_TRANS _ _ _ m m1 m2 RP1).
        apply (GZ_RPRES_RESTRICT _ _ W).
        - apply (GZ_RPRES_X (LB ++ LBL) lo (bv_unsigned sp) W m1 m2); [exact HAL| exact BLW| exact WM|].
          intros x Hs Hx. apply EQ; [exact Hx| lia].
        - intros a HWa Hc. exfalso. destruct (HW a HWa) as [Hin Hnin].
          refine (GZ_RCLIENT_FRESH st' (LB ++ LBL) (LB ++ LBL') m1 (bv_unsigned sp) a RH1 (WIN a HWa) Hnin _ Hc).
          pose proof (WAT a HWa). lia. }
      split.
      { apply (SysCellsP.sys_cells_magree psegsUS AddrUS.d_fabsent _ m1 m2 _ MAG); [| exact SC1].
        intros a Ha. split.
        - intros HWa. apply (WXS a HWa). unfold GzCallP.gz_xsys. left. exact Ha.
        - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. lia. }
      split.
      { apply (DrvAgree.rw_cells_magree psegsUS _ m1 m2 _ _ MAG EC1).
        intros a Ha. cbn [cells_size csize] in Ha. split; [| lia].
        intros HWa. apply (WXS a HWa). unfold GzCallP.gz_xsys. right. left. lia. }
      split.
      { apply (GZ_SCHED_FRAME m1 m2 d' SR1 WM). intros x Hx. apply EQ.
        - intros HWa. apply (WXS _ HWa). unfold GzCallP.gz_xsys. right. right. exact Hx.
        - pose proof (GZ_SCHED_BELOW _ Hx). lia. }
      exact KP1.
    - destruct XP1 as ((_ & XB) & XR). exact (conj (conj FRM2 XB) XR).
  Qed.

  

  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis GZ_RHEAP_DISJ : @GzCallP.GZ_RHEAP_DISJ RHEAP.

   
  Lemma fresh_apart : forall (st : PState) (LB LBL : list block) (mm : mem) (k : block) (a : Z),
    RHEAP st (LB ++ k :: LBL) mm -> blk_addr k <= a < blk_addr k + blk_size k ->
    GzCallP.gz_in_blks (k :: LBL) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a.
  Proof using GZ_RHEAP_DISJ GZ_RHEAP_NODUP.
    intros st LB LBL mm k a RH Ha. split; [exists k; split; [left; reflexivity| exact Ha]|].
    intros (k' & Hk' & Ha').
    pose proof (GZ_RHEAP_NODUP _ _ _ RH) as ND. rewrite map_app in ND. cbn [map] in ND.
    apply NoDup_remove_2 in ND. rewrite <- map_app in ND.
    assert (NE : blk_id k' <> blk_id k) by (intros E; apply ND; rewrite <- E; apply in_map; exact Hk').
    assert (I' : In k' (LB ++ k :: LBL)).
    { apply in_app_or in Hk'. apply in_or_app. destruct Hk' as [H|H]; [left; exact H| right; right; exact H]. }
    assert (Ik : In k (LB ++ k :: LBL)) by (apply in_or_app; right; left; reflexivity).
    destruct (GZ_RHEAP_DISJ _ _ _ k' k RH I' Ik NE); lia.
  Qed.
   
  Lemma fresh_apart2 : forall (st : PState) (LB LBL : list block) (mm : mem) (k1 k : block) (a : Z),
    RHEAP st (LB ++ k1 :: k :: LBL) mm -> blk_addr k <= a < blk_addr k + blk_size k ->
    GzCallP.gz_in_blks (k1 :: k :: LBL) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a.
  Proof using GZ_RHEAP_DISJ GZ_RHEAP_NODUP.
    intros st LB LBL mm k1 k a RH Ha. split; [exists k; split; [right; left; reflexivity| exact Ha]|].
    replace (LB ++ k1 :: k :: LBL) with ((LB ++ [k1]) ++ k :: LBL) in RH by (rewrite <- app_assoc; reflexivity).
    destruct (fresh_apart st (LB ++ [k1]) LBL mm k a RH Ha) as [_ H].
    intros (k' & Hk' & Ha'). apply H. exists k'. split; [| exact Ha'].
    apply in_app_or in Hk'. apply in_or_app.
    destruct Hk' as [H'|H']; [left; apply in_or_app; left; exact H'| right; exact H'].
  Qed.

   
  Lemma kept_bytes : forall (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B a : Z) (s : list Z),
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B ->
    (forall x, a <= x < a + Z.of_nat (length s) + 1 -> ~ X x) ->
    GzOpenS.kept AddrUS.d_fabsent sched_fp rclientS (LB ++ LBL) sp tp a s ->
    bytes_at psegsUS m a (zbytes (s ++ [0])) -> bytes_at psegsUS m' a (zbytes (s ++ [0])).
  Proof using GZ_RPRES_CLIENT.
    intros sp tp LB LBL X lo m st' d' m' LBL' fc' B a s ((_ & _ & _ & _ & _ & RP & _) & _) NX KP (H0 & H1 & HB).
    assert (LEN : length (zbytes (s ++ [0])) = (length s + 1)%nat) by (unfold zbytes; rewrite length_map, length_app; reflexivity).
    split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    rewrite LEN in Hi.
    destruct (KP (a + Z.of_nat i) ltac:(lia)) as [Hc Hx].
    destruct (GZ_RPRES_CLIENT _ _ _ m m' (a + Z.of_nat i) RP ltac:(rewrite LEN in H1; lia) Hc) as [E _].
    - intros [H|H]; [exact (NX (a + Z.of_nat i) ltac:(lia) H)| exact (Hx H)].
    - rewrite E. reflexivity.
  Qed.

  

  Lemma mode_char : forall (c p pa : Z) (g : gzmode) (Q : machine_state -> Prop)
      (RA SPw GP TP S0 S1 S6 S7 S8 S9 S10 S11 : word) (F : bvmap 5 word) (fc : bv 32) (m m0 : mem)
      (j0 j1 j2 j3 j4 j5 j6 : list byte),
    0 < c < 256 -> 0 <= pa -> pa + 248 <= 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m pa (scells g j0 j1 j2 j3 j4 j5 j6) ->
    Frame.munch [(pa, pa + 248)] m0 m -> Frame.wmono psegsUS m0 m ->
    (forall (g' : gzmode) (m' : mem) (S5' : word), scan1 c g = Some g' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' pa (scells g' j0 j1 j2 j3 j4 j5 j6) ->
       Frame.munch [(pa, pa + 248)] m0 m' -> Frame.wmono psegsUS m0 m' ->
       evt psegsUS Q (MS (mkR RA SPw GP TP (Z_to_bv 64 9) (Z_to_bv 64 77) (Z_to_bv 64 4) S0 S1 (Z_to_bv 64 pa)
                            (Z_to_bv 64 (gm_direct g')) (Z_to_bv 64 (gm_mode g')) (Z_to_bv 64 1) (Z_to_bv 64 (-1))
                            (Z_to_bv 64 (Z.b2z (gm_excl g'))) (Z_to_bv 64 31153) (Z_to_bv 64 2048) (Z_to_bv 64 p)
                            (Z_to_bv 64 (gm_flags g')) (Z_to_bv 64 7247) S5' (Z_to_bv 64 (c + -48)) S7 S8 S9 S10 S11
                            (Z_to_bv 64 3) (Z_to_bv 64 524288) (Z_to_bv 64 2) (Z_to_bv 64 jt_base))
                         F (Z_to_bv 64 (AddrUS.f_gz_open + 216)) fc None m' (seg_rom psegsUS))) ->
    (scan1 c g = None -> forall S5' S6' : word,
       evt psegsUS Q (MS (mkR RA SPw GP TP (Z_to_bv 64 9) (Z_to_bv 64 77) (Z_to_bv 64 4) S0 S1 (Z_to_bv 64 pa)
                            (Z_to_bv 64 (gm_direct g)) (Z_to_bv 64 (gm_mode g)) (Z_to_bv 64 1) (Z_to_bv 64 (-1))
                            (Z_to_bv 64 (Z.b2z (gm_excl g))) (Z_to_bv 64 31153) (Z_to_bv 64 2048) (Z_to_bv 64 p)
                            (Z_to_bv 64 (gm_flags g)) (Z_to_bv 64 7247) S5' S6' S7 S8 S9 S10 S11
                            (Z_to_bv 64 3) (Z_to_bv 64 524288) (Z_to_bv 64 2) (Z_to_bv 64 jt_base))
                         F (Z_to_bv 64 (AddrUS.f_gz_open + 644)) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR RA SPw GP TP (Z_to_bv 64 9) (Z_to_bv 64 77) (Z_to_bv 64 4) S0 S1 (Z_to_bv 64 pa)
                          (Z_to_bv 64 (gm_direct g)) (Z_to_bv 64 (gm_mode g)) (Z_to_bv 64 1) (Z_to_bv 64 (-1))
                          (Z_to_bv 64 (Z.b2z (gm_excl g))) (Z_to_bv 64 31153) (Z_to_bv 64 2048) (Z_to_bv 64 p)
                          (Z_to_bv 64 (gm_flags g)) (Z_to_bv 64 7247) (Z_to_bv 64 c) S6 S7 S8 S9 S10 S11
                          (Z_to_bv 64 3) (Z_to_bv 64 524288) (Z_to_bv 64 2) (Z_to_bv 64 jt_base))
                       F (Z_to_bv 64 (AddrUS.f_gz_open + 196)) fc None m (seg_rom psegsUS)).
  Proof.
    intros c p pa g Q RA SPw GP TP S0 S1 S6 S7 S8 S9 S10 S11 F fc m m0 j0 j1 j2 j3 j4 j5 j6 Hc HP0 HP1 MI CS MU WM KOK KPL.
    unfold scells in CS.
     
    zstep. zstep.
    rewrite (bv_ltu_lit 9 (c + -48) ltac:(lia)).
     
    assert (SKIP : ((48 <=? c) && (c <=? 57)) = false -> c <> 114 -> c <> 119 -> c <> 97 -> c <> 43 -> c <> 101 ->
                   c <> 120 -> c <> 102 -> c <> 104 -> c <> 82 -> c <> 70 -> c <> 71 -> c <> 78 -> c <> 84 ->
                   scan1 c g = Some g).
    { intros HD N114 N119 N97 N43 N101 N120 N102 N104 N82 N70 N71 N78 N84. unfold scan1. rewrite HD.
      repeat match goal with |- context [if c =? ?k then _ else _] =>
        replace (c =? k) with false by (symmetry; apply Z.eqb_neq; assumption) end.
      reflexivity. }
    destruct ((48 <=? c) && (c <=? 57)) eqn:HD.
    -  
      apply andb_true_iff in HD. destruct HD as [HD1 HD2]. apply Z.leb_le in HD1, HD2.
      replace (9 <? (c + -48) mod 2^64) with false by (symmetry; apply Z.ltb_ge; rewrite Z.mod_small by lia; lia).
      if_lit.
       
      zstep. zstep. zstep.
      replace (Z.land c 255) with c in *
        by (change 255 with (Z.ones 8); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
      eapply KOK with (g' := mkMode (gm_mode g) (c - 48) (gm_strategy g) (gm_direct g) (gm_excl g) (gm_cloexec g)
                               (gm_nonblock g)); [| exact MI| exact CS| exact MU| exact WM].
      unfold scan1. replace ((48 <=? c) && (c <=? 57)) with true
        by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia). reflexivity.
    -  
      assert (Bd : (9 <? (c + -48) mod 2^64) = true).
      { apply Z.ltb_lt. apply andb_false_iff in HD. destruct HD as [HD|HD]; apply Z.leb_gt in HD.
        - rewrite <- (Z.mod_add (c + -48) 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
        - rewrite Z.mod_small by lia. lia. }
      rewrite Bd. if_lit.
      zstep. zstep. rewrite (bv_ltu_lit 77 (c + -43) ltac:(lia)).
      destruct ((43 <=? c) && (c <=? 120)) eqn:HR.
      +  
        apply andb_true_iff in HR. destruct HR as [HR1 HR2]. apply Z.leb_le in HR1, HR2.
        replace (77 <? (c + -43) mod 2^64) with false by (symmetry; apply Z.ltb_ge; rewrite Z.mod_small by lia; lia).
        if_lit.
        pose proof (Mem.ro_bytes_at psegsUS m jt_base jt_bytes MI ltac:(unfold jt_base; lia)
                      ltac:(unfold jt_bytes, jt_base; rewrite length_map, length_seq; lia) jt_ro) as JTB.
        pose proof (Mem.bytes_at_ov_read psegsUS m _ _ (Z.to_nat (4 * (c - 43))) 4 JTB
                      ltac:(unfold jt_bytes; rewrite length_map, length_seq; lia)) as HT.
        rewrite Z2Nat.id in HT by lia.
        replace (wa (jt_base + 4 * (c - 43))) with (Z_to_bv 64 (Z.shiftl (c + -43) 2 + jt_base)) in HT
          by (unfold wa; f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
        zstep. zstep. zstep. zstep. zstep. clear JTB HT.
        change (bv_signed (bv_extract 0 32 (le_bytes_to_word (firstn 4 (skipn (Z.to_nat (4 * (c - 43))) jt_bytes))))
                + jt_base) with (jt_tgt c).
        rewrite (jt_tgt_ok c ltac:(lia)).
        destruct (Z.eqb_spec c 43) as [->|N43].
        {  
          replace (hoff 43) with 644 by reflexivity. rpc. exact (KPL eq_refl _ _). }
        destruct (Z.eqb_spec c 70) as [->|N70].
        {  
          replace (hoff 70) with 264 by reflexivity. rpc. zstep. zstep.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) Z_FIXED (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 71) as [->|N71].
        {  
          replace (hoff 71) with 340 by reflexivity. rpc. zstep. zstep. zstep.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) (gm_strategy g) (-1) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 78) as [->|N78].
        {  
          replace (hoff 78) with 296 by reflexivity. rpc. zstep. zstep. rewrite flags_or_N.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   true); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 82) as [->|N82].
        {  
          replace (hoff 82) with 320 by reflexivity. rpc. zstep. zstep.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) Z_RLE (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 84) as [->|N84].
        {  
          replace (hoff 84) with 304 by reflexivity. rpc. zstep. zstep. zstep. zstep.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) (gm_strategy g) 1 (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 97) as [->|N97].
        {  
          replace (hoff 97) with 352 by reflexivity. rpc. zstep. zstep. zstep.
          eapply KOK with (g' := mkMode GZ_APPEND (gm_level g) (gm_strategy g) (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 101) as [->|N101].
        {  
          replace (hoff 101) with 288 by reflexivity. rpc. zstep. zstep. rewrite flags_or_e.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g) (gm_excl g) true
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 102) as [->|N102].
        {  
          replace (hoff 102) with 312 by reflexivity. rpc. zstep. zstep.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) Z_FILTERED (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 104) as [->|N104].
        {  
          replace (hoff 104) with 280 by reflexivity. rpc. zstep. zstep.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) Z_HUFFMAN_ONLY (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 114) as [->|N114].
        {  
          replace (hoff 114) with 328 by reflexivity. rpc. zstep. zstep. zstep.
          eapply KOK with (g' := mkMode GZ_READ (gm_level g) (gm_strategy g) (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 119) as [->|N119].
        {  
          replace (hoff 119) with 364 by reflexivity. rpc. zstep. zstep. zstep.
          eapply KOK with (g' := mkMode GZ_WRITE (gm_level g) (gm_strategy g) (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 120) as [->|N120].
        {  
          replace (hoff 120) with 272 by reflexivity. rpc. zstep. zstep.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g) true (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
         
        replace (hoff c) with 216.
        2:{ unfold hoff. repeat match goal with |- context [if c =? ?k then _ else _] =>
              replace (c =? k) with false by (symmetry; apply Z.eqb_neq; assumption) end. reflexivity. }
        rpc.
        eapply KOK with (g' := g); [| exact MI| exact CS| exact MU| exact WM].
        apply SKIP; first [reflexivity| assumption].
      +  
        replace (77 <? (c + -43) mod 2^64) with true.
        2:{ symmetry. apply Z.ltb_lt. apply andb_false_iff in HR. destruct HR as [HR|HR]; apply Z.leb_gt in HR.
            - rewrite <- (Z.mod_add (c + -43) 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
            - rewrite Z.mod_small by lia. lia. }
        if_lit.
        apply andb_false_iff in HR.
        eapply KOK with (g' := g); [| exact MI| exact CS| exact MU| exact WM].
        apply SKIP; [reflexivity| ..]; destruct HR as [HR|HR]; apply Z.leb_gt in HR; lia.
  Qed.

  

  Lemma mode_tail : forall (p pa : Z) (g : gzmode) (c' : Z) (Q : machine_state -> Prop)
      (RA SPw GP TP S0 S1 S5 S6 S7 S8 S9 S10 S11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= p -> p + 1 <= 2^64 - 1 -> 0 <= c' < 256 ->
    ov_read_bytes psegsUS m (wa (p + 1)) 1 = Some [Z_to_bv 8 c'] ->
    (c' <> 0 ->
       evt psegsUS Q (MS (mkR RA SPw GP TP (Z_to_bv 64 9) (Z_to_bv 64 77) (Z_to_bv 64 4) S0 S1 (Z_to_bv 64 pa)
                            (Z_to_bv 64 (gm_direct g)) (Z_to_bv 64 (gm_mode g)) (Z_to_bv 64 1) (Z_to_bv 64 (-1))
                            (Z_to_bv 64 (Z.b2z (gm_excl g))) (Z_to_bv 64 31153) (Z_to_bv 64 2048) (Z_to_bv 64 (p + 1))
                            (Z_to_bv 64 (gm_flags g)) (Z_to_bv 64 7247) (Z_to_bv 64 c') S6 S7 S8 S9 S10 S11
                            (Z_to_bv 64 3) (Z_to_bv 64 524288) (Z_to_bv 64 2) (Z_to_bv 64 jt_base))
                         F (Z_to_bv 64 (AddrUS.f_gz_open + 196)) fc None m (seg_rom psegsUS))) ->
    (c' = 0 ->
       evt psegsUS Q (MS (mkR RA SPw GP TP (Z_to_bv 64 9) (Z_to_bv 64 77) (Z_to_bv 64 4) S0 S1 (Z_to_bv 64 pa)
                            (Z_to_bv 64 (gm_direct g)) (Z_to_bv 64 (gm_mode g)) (Z_to_bv 64 1) (Z_to_bv 64 (-1))
                            (Z_to_bv 64 (Z.b2z (gm_excl g))) (Z_to_bv 64 31153) (Z_to_bv 64 2048) (Z_to_bv 64 (p + 1))
                            (Z_to_bv 64 (gm_flags g)) (Z_to_bv 64 7247) (Z_to_bv 64 0) S6 S7 S8 S9 S10 S11
                            (Z_to_bv 64 3) (Z_to_bv 64 524288) (Z_to_bv 64 2) (Z_to_bv 64 jt_base))
                         F (Z_to_bv 64 (AddrUS.f_gz_open + 376)) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR RA SPw GP TP (Z_to_bv 64 9) (Z_to_bv 64 77) (Z_to_bv 64 4) S0 S1 (Z_to_bv 64 pa)
                          (Z_to_bv 64 (gm_direct g)) (Z_to_bv 64 (gm_mode g)) (Z_to_bv 64 1) (Z_to_bv 64 (-1))
                          (Z_to_bv 64 (Z.b2z (gm_excl g))) (Z_to_bv 64 31153) (Z_to_bv 64 2048) (Z_to_bv 64 p)
                          (Z_to_bv 64 (gm_flags g)) (Z_to_bv 64 7247) S5 S6 S7 S8 S9 S10 S11
                          (Z_to_bv 64 3) (Z_to_bv 64 524288) (Z_to_bv 64 2) (Z_to_bv 64 jt_base))
                       F (Z_to_bv 64 (AddrUS.f_gz_open + 216)) fc None m (seg_rom psegsUS)).
  Proof using.
    intros p pa g c' Q RA SPw GP TP S0 S1 S5 S6 S7 S8 S9 S10 S11 F fc m Hp0 Hp1 Hc HR KL KE.
    pcv.
     
    zstep. rewrite (bv_eqb_m1 p ltac:(lia)). if_lit.
     
    zstep. zstep. zstep. rewrite !(unsigned_lit8 c' ltac:(lia)).
    destruct (Z.eq_dec c' 0) as [->|Hn].
    -  
      replace (negb (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0))) with false by reflexivity. if_lit.
      zstep. exact (KE eq_refl).
    -  
      br_t Bz. exact (KL Hn).
  Qed.

   
  Lemma bytes_at_munch_apart : forall (m0 m m' : mem) pa a bs, bytes_at psegsUS m a bs ->
    Frame.munch [(pa, pa + 248)] m0 m -> Frame.munch [(pa, pa + 248)] m0 m' ->
    (a + Z.of_nat (length bs) <= pa \/ pa + 248 <= a) -> bytes_at psegsUS m' a bs.
  Proof using.
    intros m0 m m' pa a bs (H0 & H1 & HB) MU MU' HD. split; [exact H0|]. split; [exact H1|].
    intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    rewrite (munch1w _ _ _ _ _ MU') by (rewrite wa_unsigned by lia; lia).
    rewrite (munch1w _ _ _ _ _ MU) by (rewrite wa_unsigned by lia; lia). reflexivity.
  Qed.

  

  Lemma mode_loop : forall (rs : list Z) (c p pa : Z) (g : gzmode) (Q : machine_state -> Prop)
      (RA SPw GP TP S0 S1 S6 S7 S8 S9 S10 S11 : word) (F : bvmap 5 word) (fc : bv 32) (m m0 : mem)
      (j0 j1 j2 j3 j4 j5 j6 : list byte),
    0 < c < 256 -> Forall (fun x => 0 < x < 256) rs -> 0 <= p -> p + Z.of_nat (length rs) + 1 <= 2^64 - 1 ->
    0 <= pa -> pa + 248 <= 2^64 ->
    bytes_at psegsUS m p (zbytes ((c :: rs) ++ [0])) ->
    (p + Z.of_nat (length rs) + 2 <= pa \/ pa + 248 <= p) ->
    mem_inv psegsUS m -> rw_cells psegsUS m pa (scells g j0 j1 j2 j3 j4 j5 j6) ->
    Frame.munch [(pa, pa + 248)] m0 m -> Frame.wmono psegsUS m0 m ->
    (forall (g' : gzmode) (m' : mem) (S6' : word), gz_scan (c :: rs) g = Some g' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' pa (scells g' j0 j1 j2 j3 j4 j5 j6) -> Frame.munch [(pa, pa + 248)] m0 m' ->
       Frame.wmono psegsUS m0 m' ->
       evt psegsUS Q (MS (mkR RA SPw GP TP (Z_to_bv 64 9) (Z_to_bv 64 77) (Z_to_bv 64 4) S0 S1 (Z_to_bv 64 pa)
                            (Z_to_bv 64 (gm_direct g')) (Z_to_bv 64 (gm_mode g')) (Z_to_bv 64 1) (Z_to_bv 64 (-1))
                            (Z_to_bv 64 (Z.b2z (gm_excl g'))) (Z_to_bv 64 31153) (Z_to_bv 64 2048)
                            (Z_to_bv 64 (p + Z.of_nat (length rs) + 1))
                            (Z_to_bv 64 (gm_flags g')) (Z_to_bv 64 7247) (Z_to_bv 64 0) S6' S7 S8 S9 S10 S11
                            (Z_to_bv 64 3) (Z_to_bv 64 524288) (Z_to_bv 64 2) (Z_to_bv 64 jt_base))
                         F (Z_to_bv 64 (AddrUS.f_gz_open + 376)) fc None m' (seg_rom psegsUS))) ->
    (forall (g1 : gzmode) (m' : mem) (p' : Z) (S5' S6' : word), gz_scan (c :: rs) g = None -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' pa (scells g1 j0 j1 j2 j3 j4 j5 j6) -> Frame.munch [(pa, pa + 248)] m0 m' ->
       Frame.wmono psegsUS m0 m' ->
       evt psegsUS Q (MS (mkR RA SPw GP TP (Z_to_bv 64 9) (Z_to_bv 64 77) (Z_to_bv 64 4) S0 S1 (Z_to_bv 64 pa)
                            (Z_to_bv 64 (gm_direct g1)) (Z_to_bv 64 (gm_mode g1)) (Z_to_bv 64 1) (Z_to_bv 64 (-1))
                            (Z_to_bv 64 (Z.b2z (gm_excl g1))) (Z_to_bv 64 31153) (Z_to_bv 64 2048) (Z_to_bv 64 p')
                            (Z_to_bv 64 (gm_flags g1)) (Z_to_bv 64 7247) S5' S6' S7 S8 S9 S10 S11
                            (Z_to_bv 64 3) (Z_to_bv 64 524288) (Z_to_bv 64 2) (Z_to_bv 64 jt_base))
                         F (Z_to_bv 64 (AddrUS.f_gz_open + 644)) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR RA SPw GP TP (Z_to_bv 64 9) (Z_to_bv 64 77) (Z_to_bv 64 4) S0 S1 (Z_to_bv 64 pa)
                          (Z_to_bv 64 (gm_direct g)) (Z_to_bv 64 (gm_mode g)) (Z_to_bv 64 1) (Z_to_bv 64 (-1))
                          (Z_to_bv 64 (Z.b2z (gm_excl g))) (Z_to_bv 64 31153) (Z_to_bv 64 2048) (Z_to_bv 64 p)
                          (Z_to_bv 64 (gm_flags g)) (Z_to_bv 64 7247) (Z_to_bv 64 c) S6 S7 S8 S9 S10 S11
                          (Z_to_bv 64 3) (Z_to_bv 64 524288) (Z_to_bv 64 2) (Z_to_bv 64 jt_base))
                       F (Z_to_bv 64 (AddrUS.f_gz_open + 196)) fc None m (seg_rom psegsUS)).
  Proof using.
    induction rs as [|c' rs IH];
      intros c p pa g Q RA SPw GP TP S0 S1 S6 S7 S8 S9 S10 S11 F fc m m0 j0 j1 j2 j3 j4 j5 j6
        Hc HF Hp0 Hp1 Ha0 Ha1 BY HD MI CS MU WM KEX KPL.
    -  
      cbn [length Z.of_nat] in Hp1, HD, KEX. replace (p + 0 + 1) with (p + 1) in KEX by lia.
      apply (mode_char c p pa g Q RA SPw GP TP S0 S1 S6 S7 S8 S9 S10 S11 F fc m m0 j0 j1 j2 j3 j4 j5 j6 Hc Ha0 Ha1 MI CS MU WM).
      + intros g' m' S5' SC MI' CS' MU' WM'.
        assert (BY' : bytes_at psegsUS m' p (zbytes ([c] ++ [0])))
          by (apply (bytes_at_munch_apart m0 m m' pa p _ BY MU MU'); unfold zbytes; cbn [length map app]; lia).
        pose proof (Mem.bytes_at_ov_read psegsUS m' _ _ 1 1 BY' ltac:(cbn; lia)) as HR.
        cbn [firstn skipn zbytes map app] in HR. change (Z.of_nat 1) with 1 in HR.
        apply (mode_tail p pa g' 0 Q RA SPw GP TP S0 S1 S5' (Z_to_bv 64 (c + -48)) S7 S8 S9 S10 S11 F fc m' Hp0
                 ltac:(lia) ltac:(lia) HR); [intros E; exfalso; exact (E eq_refl)|].
        intros _. apply (KEX g' m' (Z_to_bv 64 (c + -48))); [| exact MI'| exact CS'| exact MU'| exact WM'].
        rewrite gz_scan_cons, SC. reflexivity.
      + intros SC S5' S6'. apply (KPL g m p S5' S6'); [rewrite gz_scan_cons, SC; reflexivity| exact MI| exact CS| exact MU| exact WM].
    -  
      inversion HF as [|c'' rs'' Hc' HF']; subst c'' rs''.
      cbn [length] in Hp1, HD, KEX. rewrite Nat2Z.inj_succ in Hp1, HD, KEX.
      apply (mode_char c p pa g Q RA SPw GP TP S0 S1 S6 S7 S8 S9 S10 S11 F fc m m0 j0 j1 j2 j3 j4 j5 j6 Hc Ha0 Ha1 MI CS MU WM).
      + intros g' m' S5' SC MI' CS' MU' WM'.
        assert (BY' : bytes_at psegsUS m' p (zbytes ((c :: c' :: rs) ++ [0]))).
        { apply (bytes_at_munch_apart m0 m m' pa p _ BY MU MU').
          unfold zbytes. rewrite length_map, length_app. cbn [length]. lia. }
        assert (BY1 : bytes_at psegsUS m' (p + 1) (zbytes ((c' :: rs) ++ [0]))).
        { unfold zbytes in BY' |- *. cbn [app map] in BY'. change (Z_to_bv 8 c :: ?l) with ([Z_to_bv 8 c] ++ l) in BY'.
          apply Mem.bytes_at_app in BY'. destruct BY' as [_ BY2]. cbn [length Z.of_nat] in BY2.
          replace (p + 1) with (p + Z.pos 1) by reflexivity. exact BY2. }
        pose proof (Mem.bytes_at_ov_read psegsUS m' _ _ 0 1 BY1 ltac:(unfold zbytes; rewrite length_map; cbn; lia)) as HR.
        cbn [firstn skipn zbytes map app] in HR. change (firstn 0 ?l) with (@nil byte) in HR.
        change (Z.of_nat 0) with 0 in HR. rewrite Z.add_0_r in HR.
        apply (mode_tail p pa g' c' Q RA SPw GP TP S0 S1 S5' (Z_to_bv 64 (c + -48)) S7 S8 S9 S10 S11 F fc m' Hp0
                 ltac:(lia) ltac:(lia) HR); [| intros E; lia].
        intros _.
        apply (IH c' (p + 1) pa g' Q RA SPw GP TP S0 S1 (Z_to_bv 64 (c + -48)) S7 S8 S9 S10 S11 F fc m' m0
                 j0 j1 j2 j3 j4 j5 j6 Hc' HF' ltac:(lia) ltac:(lia) Ha0 Ha1 BY1 ltac:(lia) MI' CS' MU' WM').
        * intros g'' m'' S6' SC' MI'' CS'' MU'' WM''.
          replace (p + 1 + Z.of_nat (length rs) + 1) with (p + Z.succ (Z.of_nat (length rs)) + 1) by lia.
          apply (KEX g'' m'' S6'); [| exact MI''| exact CS''| exact MU''| exact WM''].
          rewrite gz_scan_cons, SC. exact SC'.
        * intros g1 m'' p' S5'' S6' SC' MI'' CS'' MU'' WM''.
          apply (KPL g1 m'' p' S5'' S6'); [| exact MI''| exact CS''| exact MU''| exact WM''].
          rewrite gz_scan_cons, SC. exact SC'.
      + intros SC S5' S6'. apply (KPL g m p S5' S6'); [rewrite gz_scan_cons, SC; reflexivity| exact MI| exact CS| exact MU| exact WM].
  Qed.

  

  Lemma mode_decide : forall (p pa : Z) (g : gzmode) (Q : machine_state -> Prop)
      (RA SPw GP TP S0 S1 S6 S7 S8 S9 S10 S11 : word) (F : bvmap 5 word) (fc : bv 32) (m m0 : mem)
      (j0 j1 j2 j3 j4 j5 j6 : list byte),
    scan_ok g -> 0 <= pa -> pa + 248 <= 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m pa (scells g j0 j1 j2 j3 j4 j5 j6) ->
    Frame.munch [(pa, pa + 248)] m0 m -> Frame.wmono psegsUS m0 m ->
    (forall (gm : gzmode) (m' : mem) (A2 A3 : word), gz_mode_fin g = Some gm -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' pa (scells gm j0 j1 j2 j3 j4 j5 j6) ->
       Frame.munch [(pa, pa + 248)] m0 m' -> Frame.wmono psegsUS m0 m' ->
       evt psegsUS Q (MS (mkR RA SPw GP TP (Z_to_bv 64 9) (Z_to_bv 64 77) (Z_to_bv 64 4) S0 S1 (Z_to_bv 64 pa)
                            (Z_to_bv 64 (gm_direct gm)) A2 A3 (Z_to_bv 64 (-1))
                            (Z_to_bv 64 (Z.b2z (gm_excl gm))) (Z_to_bv 64 31153) (Z_to_bv 64 2048) (Z_to_bv 64 p)
                            (Z_to_bv 64 (gm_flags gm)) (Z_to_bv 64 7247) (Z_to_bv 64 (oflag_base gm)) S6 S7 S8 S9 S10 S11
                            (Z_to_bv 64 3) (Z_to_bv 64 524288) (Z_to_bv 64 2) (Z_to_bv 64 jt_base))
                         F (Z_to_bv 64 (AddrUS.f_gz_open + 488)) fc None m' (seg_rom psegsUS))) ->
    (gz_mode_fin g = None -> forall A2 A3 S5' : word,
       evt psegsUS Q (MS (mkR RA SPw GP TP (Z_to_bv 64 9) (Z_to_bv 64 77) (Z_to_bv 64 4) S0 S1 (Z_to_bv 64 pa)
                            (Z_to_bv 64 (gm_direct g)) A2 A3 (Z_to_bv 64 (-1))
                            (Z_to_bv 64 (Z.b2z (gm_excl g))) (Z_to_bv 64 31153) (Z_to_bv 64 2048) (Z_to_bv 64 p)
                            (Z_to_bv 64 (gm_flags g)) (Z_to_bv 64 7247) S5' S6 S7 S8 S9 S10 S11
                            (Z_to_bv 64 3) (Z_to_bv 64 524288) (Z_to_bv 64 2) (Z_to_bv 64 jt_base))
                         F (Z_to_bv 64 (AddrUS.f_gz_open + 644)) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR RA SPw GP TP (Z_to_bv 64 9) (Z_to_bv 64 77) (Z_to_bv 64 4) S0 S1 (Z_to_bv 64 pa)
                          (Z_to_bv 64 (gm_direct g)) (Z_to_bv 64 (gm_mode g)) (Z_to_bv 64 1) (Z_to_bv 64 (-1))
                          (Z_to_bv 64 (Z.b2z (gm_excl g))) (Z_to_bv 64 31153) (Z_to_bv 64 2048) (Z_to_bv 64 p)
                          (Z_to_bv 64 (gm_flags g)) (Z_to_bv 64 7247) (Z_to_bv 64 0) S6 S7 S8 S9 S10 S11
                          (Z_to_bv 64 3) (Z_to_bv 64 524288) (Z_to_bv 64 2) (Z_to_bv 64 jt_base))
                       F (Z_to_bv 64 (AddrUS.f_gz_open + 376)) fc None m (seg_rom psegsUS)).
  Proof using.
    intros p pa g Q RA SPw GP TP S0 S1 S6 S7 S8 S9 S10 S11 F fc m m0 j0 j1 j2 j3 j4 j5 j6 Hok HP0 HP1 MI CS MU WM
      KACC KREF.
    destruct g as [md lv st dr ex ce nb]. destruct Hok as (HM & HD & _ & _). cbn [gm_mode gm_direct] in HM, HD.
    unfold scells in CS. pcv.
    destruct ex; destruct HM as [ -> | [ -> | [ -> | -> ] ] ]; destruct HD as [ -> | [ -> | -> ] ].
    1-8: walk_until 488 644.
    9-16: walk_until 488 644.
    17-24: walk_until 488 644.
    all: first [ eapply (KACC (mkMode 7247 lv st 1 true ce nb)); [reflexivity| exact MI| exact CS| exact MU| exact WM]
               | eapply (KACC (mkMode 7247 lv st 1 false ce nb)); [reflexivity| exact MI| exact CS| exact MU| exact WM]
               | eapply (KACC (mkMode _ lv st _ true ce nb)); [reflexivity| exact MI| exact CS| exact MU| exact WM]
               | eapply (KACC (mkMode _ lv st _ false ce nb)); [reflexivity| exact MI| exact CS| exact MU| exact WM]
               | apply KREF; reflexivity ].
  Qed.

   
  Hypothesis GZ_RHEAP_TLS0 : GzCallP.GZ_RHEAP_TLS RHEAP RATPS.
  Lemma GZ_RHEAP_TLS : forall st LB m i, RHEAP st LB m -> 0 <= i < 8 ->
    ~ GzCallP.gz_in_blks LB (bv_unsigned (Z_to_bv 64 RATPS) - 48 + i).
  Proof using GZ_RHEAP_TLS0. intros st LB m i HR Hi HB. exact (GZ_RHEAP_TLS0 st LB m _ HR HB ltac:(lia)). Qed.

   
  Lemma pre_k : forall (D' TICKS' : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra RA2 sp tp : word) (fc : bv 32)
      (lo B : Z) (X1 : Z -> Prop) (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32),
    0 <= D' -> D' + 64 <= GZOPEN_STACK_S ->
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    (forall a, X1 a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 -> DState.d_alloc_n d1 + TICKS' < 2^31 ->
    stk psegsUS m1 lo (bv_unsigned sp - 64) -> bv_unsigned RA2 mod 2 = 0 ->
    cpre D' TICKS' m1 st1 d1 LB LBL1 RA2 (Z_to_bv 64 (bv_unsigned sp - 64)) tp fc1 lo B.
  Proof using GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_RHEAP_TLS0 GZ_RPRES_CLIENT GZ_SCHED_BELOW
      GZ_SCHED_FRAME GZ_TLS_CLIENT TLSB0.
    intros D' TICKS' m st d LB LBL ra RA2 sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 HD0 HD1 PRE P1 X1B S1 C1 A1 A1T STK RA2E.
    pose proof PRE as PRE'. destruct PRE' as ((HR & _) & (HTP & HSP16 & HRA & _ & _ & _ & _ & _ & _ & HAT & _)).
    assert (X1T : forall i, 0 <= i < 8 -> ~ X1 (bv_unsigned tp - 48 + i)).
    { intros i Hi HX. pose proof (X1B _ HX) as HB. subst tp. exact (GZ_RHEAP_TLS st _ m i HR Hi HB). }
    pose proof (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                  GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS GZOPEN_STACK_S TICKS'
                  m st d LB LBL ra ra sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 PRE P1 X1B X1T
                  ltac:(lia) HRA S1 C1 A1 A1T) as PRE1.
    destruct P1 as ((MI1 & _) & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (S16 : (bv_unsigned sp - 64) mod 16 = 0).
    { rewrite <- (Z.mod_add (bv_unsigned sp - 64) 4 16) by lia.
      replace (bv_unsigned sp - 64 + 4 * 16) with (bv_unsigned sp) by lia. exact HSP16. }
    apply (cpre_lower GZOPEN_STACK_S TICKS' 64 D' TICKS' m1 m1 st1 d1 LB LBL1 ra RA2 sp tp fc1 lo B);
      [lia| exact HD0| lia| lia| exact PRE1| intros x _; reflexivity|
       intros a Ha _; split; [reflexivity| exact (fun H => H)]| apply Frame.wmono_refl| exact MI1| exact STK| exact S16| exact RA2E].
  Qed.

   
  Lemma cpost_drop_fresh : forall (sp tp : word) (LB LBL : list block) (X W : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
    cpost sp tp LB LBL (fun a => X a \/ W a) lo m st' d' m' LBL' fc' B ->
    (forall a, W a -> ~ rclientS (LB ++ LBL) (bv_unsigned sp) a) ->
    (forall a, W a -> ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B.
  Proof using GZ_RPRES_RESTRICT.
    intros sp tp LB LBL X W lo m st' d' m' LBL' fc' B ((MI & ST & RA & RH & LR & RP & SC & EC & SR & LS) & XP) WC WB.
    assert (RP' : rpresS (LB ++ LBL) (bv_unsigned sp) (fun a => X a \/ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) m m').
    { apply (GZ_RPRES_RESTRICT _ _ _ _ _ _ RP). intros a [[H|H]|H] Hc; [left; exact H| exfalso; exact (WC a H Hc)| right; exact H]. }
    assert (LS' : forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)).
    { intros k Hk. destruct (LS k Hk) as [H|H]; [left; exact H| right]. intros a Ha.
      destruct (H a Ha) as [Hx|Hw]; [exact Hx| exfalso].
      apply (WB a Hw). exists k. split; [apply in_or_app; right; exact Hk| exact Ha]. }
    exact (conj (conj MI (conj ST (conj RA (conj RH (conj LR (conj RP' (conj SC (conj EC (conj SR LS'))))))))) XP).
  Qed.

   
  Hypothesis GZ_RPRES_BLK : GzCallP.GZ_RPRES_BLK psegsUS rpresS.
  Lemma keep_blk : forall (st : PState) (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B A : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> RHEAP st (LB ++ LBL) m1 -> tp = Z_to_bv 64 RATPS ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GzCallP.gz_in_blks (LB ++ LBL) a /\ ~ X a) ->
    rw_cells psegsUS m1 A cs -> rw_cells psegsUS m2 A cs.
  Proof using GZ_HEAP_APART_XSYS GZ_RPRES_BLK.
    intros st LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B A cs ((_ & _ & _ & _ & _ & RP & _) & _) RH HTP HX C.
    apply (DrvAgree.rw_cells_magree psegsUS (fun a => GzCallP.gz_in_blks (LB ++ LBL) a /\ ~ X a) m1 m2 A cs); [| exact C| exact HX].
    intros a Ha [Hb Hx]. apply (GZ_RPRES_BLK _ _ _ m1 m2 a RP Ha Hb).
    intros [H|H]; [exact (Hx H)|]. subst tp. exact (GZ_HEAP_APART_XSYS st _ m1 a RH Hb H).
  Qed.

  

  Hypothesis GZ_BMAP_KEEP0 : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_HEAD0 : GzBmapHead.GZ_BMAP_HEAD bmapS.

   
  Variables (TMALLOC_STACK_SU FREE_STACK_SU : Z).
  Hypothesis HDM : 0 <= TMALLOC_STACK_SU /\ TMALLOC_STACK_SU + 64 <= GZOPEN_STACK_S.
  Hypothesis HDF : 0 <= FREE_STACK_SU /\ FREE_STACK_SU + 64 <= GZOPEN_STACK_S.
  Hypothesis HDS : 96 + 64 <= GZOPEN_STACK_S.
  Hypothesis HMALLOC : @GzCalleeFS.malloc_spec_zS_stmtF rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S AddrUS.f_tramp_malloc TMALLOC_STACK_SU.
  Hypothesis HFREE : @GzCalleeFS.free_spec_zS_stmtF rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S bmapS AddrUS.f_free FREE_STACK_SU.
  Hypothesis HSTRLEN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.strlen_spec_r2.strlen_spec_r2_stmt.
   
  Hypothesis GZ_RD8 : @GzHeapRdLaws.GZ_RHEAP_RD_UPTO8 rc psegsUS RHEAP.

  

  Hypothesis HOPEN : TrampSysStmtSU.tramp_sys_openSU_stmt.
  Hypothesis HFCNTL : TrampSysStmtSU.tramp_sys_fcntlSU_stmt.
  Hypothesis HLSEEK : TrampSysStmtSU.tramp_sys_lseekSU_stmt.
  Hypothesis GZ_RHEAP_TSYS : GzCallP.GZ_RHEAP_TSYS psegsUS AddrUS.d_fabsent RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GzCallP.GZ_RAUXV_TSYS psegsUS AddrUS.d_fabsent RHEAP rauxv_okS RATPS.
  Hypothesis GZ_SCHED_APART_TSYS : GzCallP.GZ_SCHED_APART_TSYS AddrUS.d_fabsent sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GzCallP.GZ_TSYS_BELOW rc AddrUS.d_fabsent RATPS.

  

  Lemma tsys_cpostD : forall (D : Z) (m m' : mem) (st : PState) (d d' : DS) (LB LBL : list block) (ra sp' tp : word)
      (fc : bv 32) (lo B : Z),
    0 <= D -> cpre D 0 m st d LB LBL ra sp' tp fc lo B ->
    Frame.munch ([(bv_unsigned sp' - D, bv_unsigned sp');
                  (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)]
                 ++ [TrampSysStmt.errno_ivl tp]) m m' ->
    Frame.wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp') ->
    TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m' (DslZlibS.zt_sys (DState.d_t d')) ->
    rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d')))] ->
    DState.d_blocks d' = DState.d_blocks d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d ->
    cpost sp' tp LB LBL (fun _ => False) lo m st d' m' LBL fc B.
  Proof using GZ_RAUXV_TSYS GZ_RHEAP_BELOW GZ_RHEAP_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_BELOW GZ_SCHED_DSTATE GZ_SCHED_FRAME GZ_TSYS_BELOW.
    intros D m m' st d d' LB LBL ra sp' tp fc lo B HD0 PRE MU WM MI' ST' SC' EC' DB DS DA DC.
    destruct PRE as ((HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK) &
                     (HTP & _ & _ & HFRM & _ & _ & _ & _ & _ & _ & _ & HIDS)).
    destruct HSYSP as (_ & _ & LOD & _ & SAP & _). destruct HERRP as (_ & EAP & EAP2).
    pose proof (@ATOP_lo rc) as HA0.
    assert (OUT : forall x : word, ~ (bv_unsigned sp' - D <= bv_unsigned x < bv_unsigned sp') ->
                    ~ GzCallP.gz_tsys AddrUS.d_fabsent tp (bv_unsigned x) -> m' x = m x).
    { intros x H1 H2. apply MU. cbn [Frame.outside TrampSysStmt.errno_ivl app fst snd].
      unfold GzCallP.gz_tsys in H2. repeat split; try lia; try exact I. }
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HR Hk)))).
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost. rewrite DB, DA.
    split; [split|].
    - exact MI'.
    - split; [exact ST'|].
      split.
      { apply (GZ_RAUXV_TSYS st (LB ++ LBL) m m' B HAUX HR WM). intros x [(Hx & _ & Ht)|Hx]; [apply OUT; [lia| subst tp; exact Ht]|].
        apply OUT; [lia|]. subst tp. intros Ht. pose proof (GZ_TSYS_BELOW _ Ht). lia. }
      split.
      { apply (GZ_RHEAP_TSYS st (LB ++ LBL) m m' HR WM). intros x Hx _ Ht. apply OUT; [lia| subst tp; exact Ht]. }
      split; [exact HL|].
      split.
      { apply (GZ_RPRES_X (LB ++ LBL) lo (bv_unsigned sp') _ m m' HATOP BLW WM).
        intros x Hx HX. apply OUT; [lia|]. intros Ht. apply HX. right. unfold GzCallP.gz_xsys, GzCallP.gz_tsys in *.
        destruct Ht as [Ht|Ht]; [left; exact Ht| right; left; exact Ht]. }
      split; [exact SC'|]. split; [exact EC'|].
      split.
      { apply (GZ_SCHED_DSTATE m' d d'); [| exact DS| exact DA| exact DC].
        apply (GZ_SCHED_FRAME m m' d HSCH WM). intros x Hx. apply OUT.
        - pose proof (GZ_SCHED_BELOW _ Hx). lia.
        - subst tp. exact (GZ_SCHED_APART_TSYS _ Hx). }
      intros k Hk. left. exact Hk.
    - split; [exact (conj HFRM HBRK)|]. split; [exact HND| exact HIDS].
  Qed.

   
  Lemma open_evt :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : SysState.sysS) (errv : word) (flags lo r e' : Z)
      (s' : SysState.sysS),
    TrampSysStmt.sys_pre psegsUS AddrUS.d_fabsent 96 m s sp tp lo ->
    TrampSysStmt.errno_pre psegsUS AddrUS.d_fabsent 96 m sp tp errv ->
    a1 = Z_to_bv 64 flags -> - 2 ^ 31 <= flags < 2 ^ 31 ->
    SysState.sys_open s (bv_unsigned errv) flags = (r, e', s') ->
    evt psegsUS (TrampSysStmt.sys_post psegsUS AddrUS.d_fabsent 96 [TrampSysStmt.errno_ivl tp]
                   (fun m' => TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m' s'
                              /\ rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
                   ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_tramp_sys_open) fc None m (seg_rom psegsUS)).
  Proof using HOPEN.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv
      flags lo r e' s' SP EP A1E FR SX.
    pose proof (HOPEN ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                  m s errv flags lo SP EP A1E FR) as HC.
    rewrite SX in HC. exact HC.
  Qed.

   
  Lemma fcntl_evt :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : SysState.sysS) (errv : word) (fd cmd lo r e' : Z)
      (s' : SysState.sysS),
    TrampSysStmt.sys_pre psegsUS AddrUS.d_fabsent 64 m s sp tp lo ->
    TrampSysStmt.errno_pre psegsUS AddrUS.d_fabsent 64 m sp tp errv ->
    a0 = Z_to_bv 64 fd -> - 2 ^ 31 <= fd < 2 ^ 31 -> a1 = Z_to_bv 64 cmd -> - 2 ^ 31 <= cmd < 2 ^ 31 ->
    SysState.sys_fcntl s (bv_unsigned errv) fd cmd (TrampSysStmt.int_of a2) = (r, e', s') ->
    evt psegsUS (TrampSysStmt.sys_post psegsUS AddrUS.d_fabsent 64 [TrampSysStmt.errno_ivl tp]
                   (fun m' => TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m' s'
                              /\ rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
                   ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_tramp_sys_fcntl) fc None m (seg_rom psegsUS)).
  Proof using HFCNTL.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv
      fd cmd lo r e' s' SP EP A0E FR A1E CR SX.
    pose proof (HFCNTL ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                  m s errv fd cmd lo SP EP A0E FR A1E CR) as HC.
    rewrite SX in HC. exact HC.
  Qed.

   
  Lemma lseek_evt :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : SysState.sysS) (errv : word) (fd off whence lo r e' : Z)
      (s' : SysState.sysS),
    TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m s -> rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
    stk psegsUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - TrampSysStmt.LSEEK_DEPTH ->
    a0 = Z_to_bv 64 fd -> - 2 ^ 31 <= fd < 2 ^ 31 -> a1 = Z_to_bv 64 off -> - 2 ^ 63 <= off < 2 ^ 63 ->
    a2 = Z_to_bv 64 whence -> - 2 ^ 31 <= whence < 2 ^ 31 -> mem_inv psegsUS m ->
    (errno_addr tp + 4 <= bv_unsigned sp - TrampSysStmt.LSEEK_DEPTH \/ bv_unsigned sp <= errno_addr tp) ->
    (TrampSysStmt.SYS_END AddrUS.d_fabsent <= bv_unsigned sp - TrampSysStmt.LSEEK_DEPTH
     \/ bv_unsigned sp <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent) ->
    (TrampSysStmt.SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent) ->
    164 <= bv_unsigned tp ->
    SysState.sys_lseek s (bv_unsigned errv) fd off whence = (r, e', s') ->
    evt psegsUS (TrampSysStmt.tramp_sys_lseek_post psegsUS AddrUS.d_fabsent ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                   s10 s11 F fc lo m r e' s')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_tramp_sys_lseek) fc None m (seg_rom psegsUS)).
  Proof using HLSEEK.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd
      off whence lo r e' s' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 SX.
    pose proof (HLSEEK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                  m s errv fd off whence lo H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15) as HC.
    rewrite SX in HC. exact HC.
  Qed.

  

  Lemma free_tail : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (fcX : bv 32) (kS : block) (pa : Z)
      (RA T0 T1 T2 S0' S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX (kS :: LBL) fcX B ->
    DState.d_blocks dX = (Z.to_N (DState.d_alloc_n d), (blk_id kS, 248)) :: DState.d_blocks d ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    blk_addr kS = pa -> blk_size kS = 248 ->
    rw_cells psegsUS mX (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (DState.d_alloc_n d))) (fun _ => ZIface.sret None)) dX)
      stX
      (GzOpenSU.gz_open_postU psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp T0 T1 T2 S0' S1' (Z_to_bv 64 pa) A1 A2 A3 A4 A5 A6 A7 S2' S3' S4'
               S5' S6' s7 s8 s9 s10 s11 T3 T4 T5 T6)
          F (Z_to_bv 64 (AddrUS.f_gz_open + 644)) fcX None mX (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX kS pa
      RA T0 T1 T2 S0' S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' T3 T4 T5 T6 CP INV EDB EDS EDC EDA EDT AkS SkS FR.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof INV as INV'. destruct INV' as ((MIX & STX & _ & RHX & LRX & _) & _).
    set (self := Z.to_N (DState.d_alloc_n d)) in *.
    assert (BH : bmapS (DState.d_blocks dX) (kS :: LBL) self = Some kS) by (rewrite EDB; apply GZ_BMAP_HEAD0).
    assert (IkS : In kS (LB ++ kS :: LBL)) by (apply in_or_app; right; left; reflexivity).
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkS) as (PS0 & _ & PSB). rewrite AkS, SkS in PSB. rewrite AkS in PS0.
    assert (IL : GzCloseCalleeS.ids_listed bmapS dX (kS :: LBL) [self]).
    { split; [constructor; [intros Hn; inversion Hn| constructor]|].
      intros b [<-|[]]. split.
      - rewrite EDB. cbn. rewrite N.eqb_refl. discriminate.
      - exists kS. split; [exact BH| left; reflexivity]. }
    assert (USP : bv_unsigned sp + -64 = bv_unsigned sp - 64) by lia.
    assert (DP64 : 64 <= GZOPEN_STACK_S) by lia.
    destruct (Frame.stk_split psegsUS mX lo (bv_unsigned sp - 64) (bv_unsigned sp) STX ltac:(lia)) as [STK _].
     
    to_evtU. pcv. zstep. apply evt_done.
    eapply zseq with (l2 := []).
    { reflexivity. }
    { intros l. reflexivity. }
    { eapply HFREE with (LB := LB) (LBL := kS :: LBL) (lo := lo) (B := B) (b := self) (k := kS).
      - exact IL.
      - exact BH.
      - rewrite unsigned_lit by lia. symmetry. exact AkS.
      - rewrite USP.
        eapply (pre_k FREE_STACK_SU 0 m st d LB LBL ra _ sp tp fc lo B _ stX dX mX (kS :: LBL) fcX);
          [exact (proj1 HDF)| exact (proj2 HDF)| exact CP| exact INV| intros a []| exact EDS| exact EDC| exact EDA| lia|
           exact STK| rewrite unsigned_lit by lia; reflexivity]. }
    intros d' st' ms' ((t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b
                        & F' & fc' & m' & LBL' & E' & CP2 & FP2 & _) & FRG).
    subst ms'. cbn in FRG.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite USP in CP2, FR.
    assert (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 64)) = bv_unsigned sp - 64) by (rewrite unsigned_lit by lia; reflexivity).
     
    assert (WK : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) (kS :: LBL)) [self] a -> pa <= a < pa + 248).
    { intros a (b & k & [<-|[]] & Lk & Hk). rewrite BH in Lk. injection Lk as <-. rewrite AkS, SkS in Hk. exact Hk. }
    assert (FR2 : rw_cells psegsUS m' (bv_unsigned sp - 64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP2 USP'); [| exact FR]. intros a Ha. cbn [cells_size csize] in Ha.
      split; [intros Hw; pose proof (WK a Hw); lia| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP a ltac:(lia))]. }
    assert (STK2 : stk psegsUS m' (bv_unsigned sp - 64) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m' _ _ FR2) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 64 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))) with (bv_unsigned sp)
        in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP INV (fun a H => False_ind _ H)
                  (fun i _ H => H) EDS EDC EDA ltac:(lia) CP2 STK2) as INV2.
    assert (WC : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) (kS :: LBL)) [self] a ->
                   ~ rclientS (LB ++ LBL) (bv_unsigned sp) a).
    { intros a Hw Hc. pose proof (WK a Hw) as Ha.
      destruct (fresh_apart _ _ _ _ _ a RHX ltac:(rewrite AkS, SkS; lia)) as [(k & Hk & Hka) Hnin].
      exact (GZ_RCLIENT_FRESH stX (LB ++ LBL) (LB ++ kS :: LBL) mX (bv_unsigned sp) a RHX
               (ex_intro _ k (conj (in_or_app _ _ _ (or_intror Hk)) Hka)) Hnin ltac:(lia) Hc). }
    assert (WB : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) (kS :: LBL)) [self] a ->
                   ~ GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Hw. pose proof (WK a Hw) as Ha. exact (proj2 (fresh_apart _ _ _ _ _ a RHX ltac:(rewrite AkS, SkS; lia))). }
    pose proof (cpost_drop_fresh _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ _ INV2 WC WB) as INV3.
    rewrite <- USP in FR2.
    to_evtU.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done.
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS (option gzst) ZHooksD.G0 None d' st' _ _)).
    apply evt_done.
     
    unfold GzOpenSU.gz_open_postU. cbv beta iota.
    exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, m', LBL', 0, F', fc'.
    split; [reflexivity|].
    split; [exact INV3|].
    destruct FP2 as (FPa & FPb & FPc & FPd).
    destruct HIDS as (HIDF & _).
    split.
    { intros x e Hx. left. pose proof (fresh_id _ _ _ _ HIDF HAN Hx) as Nx. rewrite FPb. cbn [existsb].
      rewrite (proj2 (N.eqb_neq x self) Nx). cbn [orb]. rewrite EDB, (blk_lookup_cons_ne _ _ _ _ Nx). exact Hx. }
    split.
    { intros x e k Hx _ Hb. pose proof (fresh_id _ _ _ _ HIDF HAN Hx) as Nx.
      apply (BMAP_IN0 (DState.d_blocks d') LBL' x k). apply FPd.
      - intros [E|[]]. exact (Nx (eq_sym E)).
      - apply (GZ_BMAP_KEEP0 (DState.d_blocks d) LBL (DState.d_blocks dX) (kS :: LBL) x k HLR LRX).
        + pose proof (GZ_RHEAP_NODUP _ _ _ RHX) as ND. rewrite map_app in ND. exact (nodup_app_r' _ _ ND).
        + exact Hb.
        + rewrite EDB. exact (blk_lookup_cons_ne _ _ _ _ Nx).
        + right. exact (BMAP_IN0 _ _ _ _ Hb). }
    split; [reflexivity|].
    intros k _. rewrite FRG. reflexivity.
  Qed.

   
  Lemma free_tail_g : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (fcX : bv 32) (FX : bvmap 5 word) (LBLX : list block) (kS : block) (pa : Z)
      (RA T0 T1 T2 S0' S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX LBLX fcX B ->
    bmapS (DState.d_blocks dX) LBLX (Z.to_N (DState.d_alloc_n d)) = Some kS ->
    ZHooksD.blk_lookup (Z.to_N (DState.d_alloc_n d)) (DState.d_blocks dX) <> None -> In kS LBLX ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> ZHooksD.blk_lookup x (DState.d_blocks dX) = Some e) ->
    (forall x k, bmapS (DState.d_blocks d) LBL x = Some k -> In k LBLX) ->
    (forall a, pa <= a < pa + 248 -> GzCallP.gz_in_blks (LB ++ LBLX) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    blk_addr kS = pa -> blk_size kS = 248 ->
    rw_cells psegsUS mX (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get FX k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (DState.d_alloc_n d))) (fun _ => ZIface.sret None)) dX)
      stX
      (GzOpenSU.gz_open_postU psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp T0 T1 T2 S0' S1' (Z_to_bv 64 pa) A1 A2 A3 A4 A5 A6 A7 S2' S3' S4'
               S5' S6' s7 s8 s9 s10 s11 T3 T4 T5 T6)
          FX (Z_to_bv 64 (AddrUS.f_gz_open + 644)) fcX None mX (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX LBLX kS pa
      RA T0 T1 T2 S0' S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' T3 T4 T5 T6 CP INV BH LSX IkSX KEEPX INKX FRESHX
      EDS EDC EDA EDT AkS SkS FR FK.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof INV as INV'. destruct INV' as ((MIX & STX & _ & RHX & LRX & _) & _).
    set (self := Z.to_N (DState.d_alloc_n d)) in *.
    assert (IkS : In kS (LB ++ LBLX)) by (apply in_or_app; right; exact IkSX).
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkS) as (PS0 & _ & PSB). rewrite AkS, SkS in PSB. rewrite AkS in PS0.
    assert (IL : GzCloseCalleeS.ids_listed bmapS dX LBLX [self]).
    { split; [constructor; [intros Hn; inversion Hn| constructor]|].
      intros b [<-|[]]. split; [exact LSX|]. exists kS. split; [exact BH| exact IkSX]. }
    assert (USP : bv_unsigned sp + -64 = bv_unsigned sp - 64) by lia.
    assert (DP64 : 64 <= GZOPEN_STACK_S) by lia.
    clear HSAP.
    destruct (Frame.stk_split psegsUS mX lo (bv_unsigned sp - 64) (bv_unsigned sp) STX ltac:(lia)) as [STK _].
     
    to_evtU. pcv. zstep. apply evt_done.
    eapply zseq with (l2 := []).
    { reflexivity. }
    { intros l. reflexivity. }
    { eapply HFREE with (LB := LB) (LBL := LBLX) (lo := lo) (B := B) (b := self) (k := kS).
      - exact IL.
      - exact BH.
      - rewrite unsigned_lit by lia. symmetry. exact AkS.
      - rewrite USP.
        eapply (pre_k FREE_STACK_SU 0 m st d LB LBL ra _ sp tp fc lo B _ stX dX mX LBLX fcX);
          [exact (proj1 HDF)| exact (proj2 HDF)| exact CP| exact INV| intros a []| exact EDS| exact EDC| exact EDA| lia|
           exact STK| rewrite unsigned_lit by lia; reflexivity]. }
    intros d' st' ms' ((t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b
                        & F' & fc' & m' & LBL' & E' & CP2 & FP2 & _) & FRG).
    subst ms'. cbn in FRG.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite USP in CP2, FR.
    assert (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 64)) = bv_unsigned sp - 64) by (rewrite unsigned_lit by lia; reflexivity).
     
    assert (WK : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) LBLX) [self] a -> pa <= a < pa + 248).
    { intros a (b & k & [<-|[]] & Lk & Hk). rewrite BH in Lk. injection Lk as <-. rewrite AkS, SkS in Hk. exact Hk. }
    assert (FR2 : rw_cells psegsUS m' (bv_unsigned sp - 64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP2 USP'); [| exact FR]. intros a Ha. cbn [cells_size csize] in Ha.
      split; [intros Hw; pose proof (WK a Hw); lia| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP a ltac:(lia))]. }
    assert (STK2 : stk psegsUS m' (bv_unsigned sp - 64) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m' _ _ FR2) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 64 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))) with (bv_unsigned sp)
        in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP INV (fun a H => False_ind _ H)
                  (fun i _ H => H) EDS EDC EDA ltac:(lia) CP2 STK2) as INV2.
    assert (WC : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) LBLX) [self] a ->
                   ~ rclientS (LB ++ LBL) (bv_unsigned sp) a).
    { intros a Hw Hc. pose proof (WK a Hw) as Ha.
      destruct (FRESHX a Ha) as [Hin Hnin].
      exact (GZ_RCLIENT_FRESH stX (LB ++ LBL) (LB ++ LBLX) mX (bv_unsigned sp) a RHX Hin Hnin ltac:(lia) Hc). }
    assert (WB : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) LBLX) [self] a ->
                   ~ GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Hw. exact (proj2 (FRESHX a (WK a Hw))). }
    pose proof (cpost_drop_fresh _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ _ INV2 WC WB) as INV3.
    rewrite <- USP in FR2.
    to_evtU.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done.
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS (option gzst) ZHooksD.G0 None d' st' _ _)).
    apply evt_done.
     
    unfold GzOpenSU.gz_open_postU. cbv beta iota.
    exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, m', LBL', 0, F', fc'.
    split; [reflexivity|].
    split; [exact INV3|].
    destruct FP2 as (FPa & FPb & FPc & FPd).
    destruct HIDS as (HIDF & _).
    split.
    { intros x e Hx. left. pose proof (fresh_id _ _ _ _ HIDF HAN Hx) as Nx. rewrite FPb. cbn [existsb].
      rewrite (proj2 (N.eqb_neq x self) Nx). cbn [orb]. exact (KEEPX x e Hx). }
    split.
    { intros x e k Hx _ Hb. pose proof (fresh_id _ _ _ _ HIDF HAN Hx) as Nx.
      apply (BMAP_IN0 (DState.d_blocks d') LBL' x k). apply FPd.
      - intros [E|[]]. exact (Nx (eq_sym E)).
      - apply (GZ_BMAP_KEEP0 (DState.d_blocks d) LBL (DState.d_blocks dX) LBLX x k HLR LRX).
        + pose proof (GZ_RHEAP_NODUP _ _ _ RHX) as ND. rewrite map_app in ND. exact (nodup_app_r' _ _ ND).
        + exact Hb.
        + rewrite (KEEPX x e Hx), Hx. reflexivity.
        + exact (INKX x k Hb). }
    split; [reflexivity|].
    intros k Hk. rewrite FRG. exact (FK k Hk).
  Qed.

  

  Lemma fcntl_call : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (fcX : bv 32) (FX : bvmap 5 word) (LBLX : list block)
      (pa pp : Z) (cs pcs : list cell) (fd cmd arg : Z) (K : Z -> GH -> ZIface.SM ZHooksS.zgS (option gzst))
      (Q : option gzst * DS -> PState -> machine_state -> Prop)
      (RA T0 T1 T2 S0' S1' A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' S7' S8' S9' S10' S11' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX LBLX fcX B ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    bv_unsigned RA mod 2 = 0 ->
    rw_cells psegsUS mX (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsUS mX pa cs -> (forall a, pa <= a < pa + Z.of_nat (cells_size cs) -> GzCallP.gz_in_blks (LB ++ LBLX) a) ->
    rw_cells psegsUS mX pp pcs -> (forall a, pp <= a < pp + Z.of_nat (cells_size pcs) -> GzCallP.gz_in_blks (LB ++ LBLX) a) ->
    - 2 ^ 31 <= fd < 2 ^ 31 -> - 2 ^ 31 <= cmd < 2 ^ 31 ->
    (forall s e, SysState.sys_fcntl s e fd cmd (TrampSysStmt.int_of A2) = SysState.sys_fcntl s e fd cmd arg) ->
    (forall r, lf_ok (K r)) ->
    (forall r e' s' m' (T0' T1' T2' A1' A2' A3' A4' A5' A6' A7' T3' T4' T5' T6' : word),
       SysState.sys_fcntl (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) fd cmd arg = (r, e', s') ->
       cpost sp tp LB LBL (fun _ => False) lo m stX
         (ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n dX) (DState.d_sched32 dX) (DState.d_cfg dX) s' e' []) dX) m'
         LBLX fcX B ->
       rw_cells psegsUS m' (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsUS m' pa cs -> rw_cells psegsUS m' pp pcs ->
       implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K r)
                        (ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n dX) (DState.d_sched32 dX) (DState.d_cfg dX)
                                             s' e' []) dX)) stX Q
         (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp T0' T1' T2' S0' S1' (Z_to_bv 64 r) A1' A2' A3' A4' A5' A6'
                  A7' S2' S3' S4' S5' S6' S7' S8' S9' S10' S11' T3' T4' T5' T6')
             FX (ret_pc RA) fcX None m' (seg_rom psegsUS))) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (ZHooksS.gh_fcntl hk fd cmd arg) (fun r => K r hk)) dX) stX Q
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp T0 T1 T2 S0' S1' (Z_to_bv 64 fd) (Z_to_bv 64 cmd) A2 A3 A4 A5
               A6 A7 S2' S3' S4' S5' S6' S7' S8' S9' S10' S11' T3 T4 T5 T6)
          FX (Z_to_bv 64 AddrUS.f_tramp_sys_fcntl) fcX None mX (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX LBLX pa pp cs pcs
      fd cmd arg K Q RA T0 T1 T2 S0' S1' A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' S7' S8' S9' S10' S11' T3 T4 T5 T6
      CP INV EDS EDC EDA EDT RAE FR CS CSB PC PCB FDR CMR ARGEQ LFK KONT.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    clear HSAP.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    pose proof INV as INV'. destruct INV' as ((MIX & STX & _ & RHX & LRX & _) & _).
    assert (USP : bv_unsigned sp + -64 = bv_unsigned sp - 64) by lia.
    assert (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 64)) = bv_unsigned sp - 64)
      by (rewrite unsigned_lit by lia; reflexivity).
    assert (DP64 : 64 <= GZOPEN_STACK_S) by lia.
    destruct (Frame.stk_split psegsUS mX lo (bv_unsigned sp - 64) (bv_unsigned sp) STX ltac:(lia)) as [STK _].
    destruct (SysState.sys_fcntl (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) fd cmd arg)
      as [[rF eF] sF] eqn:SF.
    assert (RUNF : ZHooksS.gh_fcntl HK0 fd cmd arg (ZHooksS.gs0 dX)
                   = Prog.MRet (rF, ZHooksS.mkGS (DState.d_alloc_n dX) (DState.d_sched32 dX) (DState.d_cfg dX) sF eF [])).
    { cbn [ZHooksS.gh_fcntl ZHooksS.hooksS]. unfold ZHooksS.sys_step, ZHooksS.gs0.
      cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs_log]. rewrite SF. reflexivity. }
    destruct (LFK rF (DState.d_alloc_n dX) (DState.d_sched32 dX) (DState.d_cfg dX) sF eF) as (a2r & g2r & _ & L2).
    eapply zseq_cps; [exact RUNF| exact L2|].
    eapply zsys1; [exact RUNF| reflexivity|].
    assert (CPF : cpre 64 0 mX stX dX LB LBLX RA (Z_to_bv 64 (bv_unsigned sp - 64)) tp fcX lo B).
    { eapply (pre_k 64 0 m st d LB LBL ra _ sp tp fc lo B _ stX dX mX LBLX fcX);
        [lia| lia| exact CP| exact INV| intros a []| exact EDS| exact EDC| exact EDA| lia| exact STK| exact RAE]. }
    pose proof CPF as CPF'. destruct CPF' as ((_ & _ & _ & _ & _ & SYSP & ERRP & _) & _).
    destruct (SysState.sys_fcntl (DslZlibS.zt_sys (DState.d_t dX))
                (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t dX)))) fd cmd (TrampSysStmt.int_of A2))
      as [[rM eM] sM] eqn:SM0.
    pose proof SM0 as SM. rewrite ARGEQ in SM.
    destruct (sys_fcntl_e _ _ _ _ _ _ _ _ _ _ _ _ SM SF) as (ER & ES & EX). subst rM sM.
    eapply evt_mono.
    { eapply (fcntl_evt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mX _ _ fd cmd lo);
        [exact SYSP| exact ERRP| reflexivity| exact FDR| reflexivity| exact CMR| exact SM0]. }
    intros ms7 (t0f & t1f & t2f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & m7
                & E7 & MU7 & WM7 & MI7 & ST7 & (SC7 & EC7)).
    subst ms7. cbn [ITree.epost fst snd].
    set (d7 := ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n dX) (DState.d_sched32 dX) (DState.d_cfg dX) sF eF []) dX)
      in *.
    assert (DB7 : DState.d_blocks d7 = DState.d_blocks dX) by reflexivity.
    assert (DS7 : DState.d_sched32 d7 = DState.d_sched32 dX) by reflexivity.
    assert (DA7 : DState.d_alloc_n d7 = DState.d_alloc_n dX) by reflexivity.
    assert (DC7 : DState.d_cfg d7 = DState.d_cfg dX) by reflexivity.
    assert (D7S : DslZlibS.zt_sys (DState.d_t d7) = sF) by reflexivity.
    assert (D7E : DslZlibS.zt_errno (DState.d_t d7) = eF) by reflexivity.
    assert (EC7' : rw_cells psegsUS m7 (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d7)))]).
    { rewrite D7E. destruct EX as [<-|(E1 & E2)]; [exact EC7|]. rewrite E1, Z_to_bv_bv_unsigned in EC7.
      rewrite E2. exact EC7. }
    pose proof (tsys_cpostD 64 mX m7 stX dX d7 LB LBLX _ (Z_to_bv 64 (bv_unsigned sp - 64)) tp fcX lo B
                  ltac:(lia) CPF MU7 WM7 MI7 ST7 ltac:(rewrite D7S; exact SC7) EC7' DB7 DS7 DA7 DC7) as CPS.
    clear EX SM SM0 RUNF SYSP ERRP CPF SC7 EC7 EC7' L2 a2r g2r.
    rewrite USP in FR.
    assert (FR7 : rw_cells psegsUS m7 (bv_unsigned sp - 64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CPS USP'); [| exact FR]. intros a Ha. cbn [cells_size csize] in Ha.
      split; [intros []| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP a ltac:(lia))]. }
    pose proof CS as CS7. apply (keep_blk stX LB LBLX _ _ _ _ mX _ _ m7 _ _ B pa _ CPS RHX HTP) in CS7.
    2:{ intros a Ha. split; [exact (CSB a Ha)| intros []]. }
    pose proof PC as PC7. apply (keep_blk stX LB LBLX _ _ _ _ mX _ _ m7 _ _ B pp _ CPS RHX HTP) in PC7.
    2:{ intros a Ha. split; [exact (PCB a Ha)| intros []]. }
    assert (STK7 : stk psegsUS m7 (bv_unsigned sp - 64) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m7 _ _ FR7) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 64 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))) with (bv_unsigned sp)
        in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP INV (fun a H => False_ind _ H)
                  (fun i _ H => H) EDS EDC EDA ltac:(lia) CPS STK7) as INV7.
    pose proof (cpost_weaken _ _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ INV7
                  (fun a H => match H with or_introl h => h | or_intror h => h end)) as INV7w.
    rewrite <- USP in FR7.
    exact (KONT rF eF sF m7 t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f t3f t4f t5f t6f eq_refl INV7w FR7 CS7 PC7).
  Qed.

  

  Lemma tail_post : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (d : DS) (LB LBL : list block) (lo B : Z)
      (stY : PState) (dY : DS) (m0 : mem) (fcY : bv 32) (FX : bvmap 5 word) (kS kP : block) (self pblk : N)
      (pa pp : Z) (path : list Z) (g : gzst) (ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
      (RA T0 T1 T2 S0' S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' T3 T4 T5 T6 : word),
    cpost sp tp LB LBL (fun _ => False) lo m stY dY m0 (kP :: kS :: LBL) fcY B ->
    GzCallP.gz_bkeep d dY LBL (fun _ => False) -> GzCallP.gz_lkeep bmapS d dY LBL (kP :: kS :: LBL) ->
    bmapS (DState.d_blocks dY) (kP :: kS :: LBL) self = Some kS ->
    bmapS (DState.d_blocks dY) (kP :: kS :: LBL) pblk = Some kP -> self <> pblk -> blk_id kP <> blk_id kS ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pp -> blk_size kP = Z.of_nat (length path) + 1 ->
    0 < pa -> pa mod 8 = 0 -> (pp + Z.of_nat (length path) + 1 <= pa \/ pa + 248 <= pp) ->
    rw_cells psegsUS m0 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsUS m0 pa (gz_cells g pp 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat -> gz_ranges g ->
    rw_cells psegsUS m0 pp [CB (length path + 1) (zbytes (path ++ [0]))] ->
    gz_blks g = [self; pblk] -> gz_self g = self -> gz_path_blk g = pblk -> gz_path g = path -> gz_msg g = GzNoMsg ->
    gz_size g = 0 -> gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm ->
    (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) ->
    Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get FX k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    evt psegsUS (fun ms => implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun _ => ZIface.sret (Some g)) dY)
                             stY
                             (GzOpenSU.gz_open_postU psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                rauxv_okS bmapS gz_defrep gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                                LB LBL lo B m d) ms)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp T0 T1 T2 S0' S1' (Z_to_bv 64 pa) A1 A2 A3 A4 A5 A6 A7
               S2' S3' S4' S5' S6' s7 s8 s9 s10 s11 T3 T4 T5 T6)
          FX (Z_to_bv 64 (AddrUS.f_gz_open + 988)) fcY None m0 (seg_rom psegsUS)).
  Proof using BMAP_IN0.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m d LB LBL lo B stY dY m0 fcY FX kS kP self pblk pa pp
      path g ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
      RA T0 T1 T2 S0' S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' T3 T4 T5 T6
      INV BK LK BS BP NSP NEID AkS SkS AkP SkP PSP PA8 AP FR CS L1 L2 L3 L4 RG PC GB GS GPB GPA GMS GSZ GIN GOUT GST GMD
      HPL FK.
     
    pcv. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done.
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS (option gzst) ZHooksD.G0 (Some g) dY stY _ _)).
    apply evt_done.
    unfold GzOpenSU.gz_open_postU. cbv beta iota.
    do 14 eexists. exists m0, (kP :: kS :: LBL), pa, FX, fcY.
    split; [reflexivity|].
    split; [exact INV|].
    split; [exact BK|].
    split; [exact LK|].
    split; [| exact FK].
    split; [| split; [| split; [unfold GzPathS.gz_path_ok; rewrite GPA; exact HPL| split; [exact PSP| exact PA8]]]].
    -  
      unfold gzrep. exists pp, 0, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
      split; [exists kS; rewrite GS; split; [exact BS| split; [exact AkS| lia]]|].
      split; [exact CS|].
      split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
      split; [exact RG|].
      split.
      { unfold gzrest, msg_ok, gz_strm_ok. rewrite GPB, GPA, GMS, GST.
        split; [exists kP; split; [exact BP| split; [exact AkP| lia]]|].
        split; [exact PC|]. split; [reflexivity|].
        split; [unfold gz_bufs; rewrite GSZ; intros H; discriminate H| exact I]. }
      split; [intros _; split; [exact GIN| exact GOUT]|].
      split; [exact GMD|].
      intros b k Hb Lk. unfold gz_owned in Hb. rewrite GB in Hb. destruct Hb as [<-|[]].
      rewrite BP in Lk. injection Lk as <-. rewrite AkP, SkP. lia.
    -  
      unfold gz_in_heap. rewrite GB.
      split; [| split].
      + constructor.
        * intros H. apply elem_in in H. destruct H as [E|[]]. exact (NSP (eq_sym E)).
        * constructor; [intros H; apply elem_in in H; destruct H| constructor].
      + intros b [<-|[<-|[]]].
        * exists kS. split; [exact BS| right; left; reflexivity].
        * exists kP. split; [exact BP| left; reflexivity].
      + intros b1 b2 k1 k2 [<-|[<-|[]]] [<-|[<-|[]]] L1' L2' E; try reflexivity; exfalso.
        * rewrite BS in L1'. rewrite BP in L2'. injection L1' as <-. injection L2' as <-. exact (NEID (eq_sym E)).
        * rewrite BP in L1'. rewrite BS in L2'. injection L1' as <-. injection L2' as <-. exact (NEID E).
  Qed.

  

  Definition open_tail_stmt (MP : Z -> Prop) : Prop :=
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (fcX : bv 32) (FX : bvmap 5 word) (kS kP : block) (self pblk : N)
      (pa pp : Z) (path : list Z) (gm : gzmode) (fdv : Z) (J : list byte)
      (RA T0 T1 T2 S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S5' S6' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX (kP :: kS :: LBL) fcX B ->
    GzCallP.gz_bkeep d dX LBL (fun _ => False) -> GzCallP.gz_lkeep bmapS d dX LBL (kP :: kS :: LBL) ->
    bmapS (DState.d_blocks dX) (kP :: kS :: LBL) self = Some kS ->
    bmapS (DState.d_blocks dX) (kP :: kS :: LBL) pblk = Some kP -> self <> pblk ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pp -> blk_size kP = Z.of_nat (length path) + 1 ->
    pa mod 8 = 0 ->
    rw_cells psegsUS mX (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsUS mX pa (ocells gm fdv pp J) -> length J = 248%nat ->
    rw_cells psegsUS mX pp [CB (length path + 1) (zbytes (path ++ [0]))] ->
    Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX -> Forall (fun c => 0 < c < 256) path ->
    MP (gm_mode gm) -> scan_ok gm ->
    - 2^31 <= fdv < 2^31 ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get FX k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => GzOpenM.gz_open_tail hk self pblk path gm fdv) dX)
      stX
      (GzOpenSU.gz_open_postU psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp T0 T1 T2 (Z_to_bv 64 fdv) S1' (Z_to_bv 64 pa) A1 A2 A3 A4 A5
               A6 A7 S2' S3' (Z_to_bv 64 pa) S5' S6' s7 s8 s9 s10 s11 T3 T4 T5 T6)
          FX (Z_to_bv 64 (AddrUS.f_gz_open + 736)) fcX None mX (seg_rom psegsUS)).

  Lemma open_tail_w : open_tail_stmt (fun x => x = GZ_WRITE).
  Proof.
    unfold open_tail_stmt. intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX kS kP self pblk
      pa pp path gm fdv J RA T0 T1 T2 S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S5' S6' T3 T4 T5 T6
      CP INV BK LK BS BP NSP EDS EDC EDA EDT AkS SkS AkP SkP PA8 FR CS LJ PC HPL PF MODE OKg FDR FK.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof INV as INV'. destruct INV' as ((MIX & STX & _ & RHX & LRX & _) & _).
    assert (IkS : In kS (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; right; left; reflexivity).
    assert (IkP : In kP (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; left; reflexivity).
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkS) as (PS0 & _ & PSB). rewrite AkS, SkS in PSB. rewrite AkS in PS0.
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkP) as (PP0 & _ & PPB). rewrite AkP, SkP in PPB. rewrite AkP in PP0.
    pose proof (GZ_RHEAP_POS0 _ _ _ _ RHX IkS) as PSP. rewrite AkS in PSP.
    assert (NEID : blk_id kP <> blk_id kS).
    { intros E. pose proof (GZ_RHEAP_NODUP _ _ _ RHX) as ND. rewrite map_app in ND. apply nodup_app_r' in ND.
      cbn [map] in ND. inversion ND as [|x l NI _]. apply NI. rewrite E. left. reflexivity. }
    assert (AP : pp + Z.of_nat (length path) + 1 <= pa \/ pa + 248 <= pp).
    { destruct (GZ_RHEAP_DISJ _ _ _ kP kS RHX IkP IkS NEID) as [H|H]; rewrite ?AkP, ?SkP, ?AkS, ?SkS in H; lia. }
    assert (USP : bv_unsigned sp + -64 = bv_unsigned sp - 64) by lia.
    assert (DP64 : 64 <= GZOPEN_STACK_S) by lia.
    unfold ocells in CS.
    pose proof (munch_refl [(pa, pa + 248)] mX) as MUW.
    pose proof (wmono_refl psegsUS mX) as WMW.
    pose proof MIX as MIW.
     
    clear HSAP.
    cbv beta in MODE. rename MODE into MD.
     
      unfold GzOpenM.gz_open_tail. rewrite MD.
      replace (GZ_WRITE =? GZ_APPEND) with false by reflexivity.
      replace (GZ_WRITE =? GZ_READ) with false by reflexivity. cbv beta iota.
      rewrite MD in CS.
      to_evtU. pcv.
      

      walk_until 792 792. walk_until 904 904. walk_until 928 928. walk_until 940 940. walk_until 980 980.
      walk_until 988 988.
       
      assert (BLW0 : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
        by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HRH Hk)))).
      pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV HTP HATOP ltac:(lia)
                    ltac:(lia) BLW0
                    (fun a Ha => fresh_apart2 _ _ _ _ _ _ a RHX ltac:(rewrite AkS, SkS; cbv beta in Ha; exact Ha))
                    (fun x Hx => munch1w _ _ _ _ x MUW ltac:(cbv beta in Hx; lia)) WMW MIW) as INV0.
       
      set (gw := mkGz self 0 0 0 GZ_WRITE fdv pblk path 0 GZBUFSIZE None None (gm_direct gm) 0 0 0 0 0 0
                      (gm_level gm) (gm_strategy gm) 0 0 0 Z_OK GzNoMsg (GpAt 0) 0 (GpAt 0) 0 GzNoStrm).
      assert (GW : gz_opened self pblk path gm fdv 0 = gw) by (unfold gz_opened, gw; rewrite MD; reflexivity).
      rewrite GW.
      destruct OKg as (_ & ODir & OLev & OStr).
      eapply (tail_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m d LB LBL lo B stX dX m0 fcX FX kS kP
                self pblk pa pp path gw (jv 48 8 J) (jv 56 8 J) (jv 8 8 J) (jv 80 8 J) (jv 68 4 J) (jv 72 4 J)
                (jv 88 4 J) 0 0 (jv 136 8 J) (jv 160 8 J) (jv 168 4 J) (jsl 4 4 J) (jsl 124 4 J) (jsl 148 12 J)
                (jsl 172 76 J));
        [exact INV0| exact BK| exact LK| exact BS| exact BP| exact NSP| exact NEID| exact AkS| exact SkS| exact AkP|
         exact SkP| exact PSP| exact PA8| exact AP| exact FR| | jlen| jlen|
         jlen| jlen| | exact PC| reflexivity| reflexivity| reflexivity| reflexivity|
         reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| right; reflexivity| exact HPL| exact FK].
      +  
        apply (rw_cells_rebytes _ _ _ _ CS).
        * cbn [gz_cells cells_wf cell_wf c4 c8]. repeat split; first [exact I| jlen].
        * apply cells_bytes_pw. unfold jv.
          repeat constructor;
            first [ reflexivity | apply c4_of_bytes; jlen | apply c8_of_bytes; jlen ].
        * reflexivity.
      +  
        unfold gz_ranges, gz_u32, gz_s32, gz_s64, gz_bytes_ok, gz_posbound, GZ_OFF_MAX, gw.
        cbn [gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past
             gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_path gz_msg gz_in gz_out].
        unfold GZ_WRITE, GZBUFSIZE. change Z_OK with 0.
        clear - PF ODir OLev OStr FDR. repeat split; try lia; exact PF.
  Qed.

  Lemma open_tail_r : open_tail_stmt (fun x => x = GZ_READ).
  Proof.
    unfold open_tail_stmt. intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX kS kP self pblk
      pa pp path gm fdv J RA T0 T1 T2 S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S5' S6' T3 T4 T5 T6
      CP INV BK LK BS BP NSP EDS EDC EDA EDT AkS SkS AkP SkP PA8 FR CS LJ PC HPL PF MODE OKg FDR FK.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof INV as INV'. destruct INV' as ((MIX & STX & _ & RHX & LRX & _) & _).
    assert (IkS : In kS (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; right; left; reflexivity).
    assert (IkP : In kP (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; left; reflexivity).
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkS) as (PS0 & _ & PSB). rewrite AkS, SkS in PSB. rewrite AkS in PS0.
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkP) as (PP0 & _ & PPB). rewrite AkP, SkP in PPB. rewrite AkP in PP0.
    pose proof (GZ_RHEAP_POS0 _ _ _ _ RHX IkS) as PSP. rewrite AkS in PSP.
    assert (NEID : blk_id kP <> blk_id kS).
    { intros E. pose proof (GZ_RHEAP_NODUP _ _ _ RHX) as ND. rewrite map_app in ND. apply nodup_app_r' in ND.
      cbn [map] in ND. inversion ND as [|x l NI _]. apply NI. rewrite E. left. reflexivity. }
    assert (AP : pp + Z.of_nat (length path) + 1 <= pa \/ pa + 248 <= pp).
    { destruct (GZ_RHEAP_DISJ _ _ _ kP kS RHX IkP IkS NEID) as [H|H]; rewrite ?AkP, ?SkP, ?AkS, ?SkS in H; lia. }
    assert (USP : bv_unsigned sp + -64 = bv_unsigned sp - 64) by lia.
    assert (DP64 : 64 <= GZOPEN_STACK_S) by lia.
    unfold ocells in CS.
    pose proof (munch_refl [(pa, pa + 248)] mX) as MUW.
    pose proof (wmono_refl psegsUS mX) as WMW.
    pose proof MIX as MIW.
     
    clear HSAP.
    cbv beta in MODE. rename MODE into MD.
     
      unfold GzOpenM.gz_open_tail. rewrite MD.
      replace (GZ_READ =? GZ_APPEND) with false by reflexivity.
      replace (GZ_READ =? GZ_READ) with true by reflexivity. cbv beta iota.
      rewrite MD in CS.
      destruct (Frame.stk_split psegsUS mX lo (bv_unsigned sp - 64) (bv_unsigned sp) STX ltac:(lia)) as [STK _].
      to_evtU. pcv.
      walk_until 848 848. zstep. apply evt_done.
      destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) fdv 0
                  GzOpenM.SEEK_CUR) as [[rL eL] sL] eqn:SL.
      pose proof SL as SLk.
      assert (RUNL : ZHooksS.gh_lseek HK0 fdv 0 GzOpenM.SEEK_CUR (ZHooksS.gs0 dX)
                     = Prog.MRet (rL, ZHooksS.mkGS (DState.d_alloc_n dX) (DState.d_sched32 dX) (DState.d_cfg dX) sL eL [])).
      { cbn [ZHooksS.gh_lseek ZHooksS.hooksS]. unfold ZHooksS.sys_step, ZHooksS.gs0.
        cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs_log]. rewrite SL. reflexivity. }
      eapply zseq_cps with (l2 := []).
      { exact RUNL. }
      { intros l. reflexivity. }
      eapply zsys1; [exact RUNL| reflexivity|].
      assert (CPL : cpre 16 0 mX stX dX LB (kP :: kS :: LBL) (Z_to_bv 64 (AddrUS.f_gz_open + 852))
                      (Z_to_bv 64 (bv_unsigned sp - 64)) tp fcX lo B).
      { eapply (pre_k 16 0 m st d LB LBL ra _ sp tp fc lo B _ stX dX mX (kP :: kS :: LBL) fcX);
          [lia| lia| exact CP| exact INV| intros a []| exact EDS| exact EDC| exact EDA| lia| exact STK|
           rewrite unsigned_lit by lia; reflexivity]. }
      pose proof CPL as CPL'. destruct CPL' as ((_ & _ & _ & _ & _ & SYSP & ERRP & _) & _).
      destruct SYSP as (SCL & STL & LOL & MIL & SAL & T164).
      destruct ERRP as (ECL & EAL & EAL2).
      assert (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 64)) = bv_unsigned sp - 64)
        by (rewrite unsigned_lit by lia; reflexivity).
      assert (USPm : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
        by (rewrite unsigned_lit by lia; lia).
      destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t dX))
                  (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t dX)))) fdv 0 GzOpenM.SEEK_CUR)
        as [[rM eM] sM] eqn:SM.
      destruct (sys_lseek_e _ _ _ _ _ _ _ _ _ _ _ _ SM SL) as (ER & ES & EX). subst rM sM.
      eapply evt_mono.
      { eapply (lseek_evt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mX _ _ fdv 0 GzOpenM.SEEK_CUR lo);
          [exact SCL| exact ECL| exact STL| exact LOL| reflexivity| exact FDR| reflexivity| zlit| reflexivity| zlit|
           exact MIL| exact EAL| exact SAL| exact EAL2| exact T164| exact SM]. }
       
      intros ms7 (t0f & t1f & t2f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & m7
                  & E7 & MU7 & WM7 & MI7 & ST7 & SC7 & EC7).
      subst ms7. cbn [ITree.epost fst snd].
      match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
        replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      set (d6 := ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n dX) (DState.d_sched32 dX) (DState.d_cfg dX) sL eL []) dX)
        in *.
      assert (DB6 : DState.d_blocks d6 = DState.d_blocks dX) by reflexivity.
      assert (DS6 : DState.d_sched32 d6 = DState.d_sched32 dX) by reflexivity.
      assert (DA6 : DState.d_alloc_n d6 = DState.d_alloc_n dX) by reflexivity.
      assert (DC6 : DState.d_cfg d6 = DState.d_cfg dX) by reflexivity.
      assert (D6S : DslZlibS.zt_sys (DState.d_t d6) = sL) by reflexivity.
      assert (D6E : DslZlibS.zt_errno (DState.d_t d6) = eL) by reflexivity.
      assert (EC7' : rw_cells psegsUS m7 (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d6)))]).
      { rewrite D6E. destruct EX as [<-|(E1 & E2)]; [exact EC7|]. rewrite E1, Z_to_bv_bv_unsigned in EC7.
        rewrite E2. exact EC7. }
      pose proof (tsys_cpostD 16 mX m7 stX dX d6 LB (kP :: kS :: LBL) _ (Z_to_bv 64 (bv_unsigned sp - 64)) tp fcX lo B
                    ltac:(lia) CPL MU7 WM7 MI7 ST7 ltac:(rewrite D6S; exact SC7) EC7' DB6 DS6 DA6 DC6) as CPS.
      clear EX SM SL RUNL EAL EAL2 SAL SCL ECL STL LOL MIL T164 CPL SC7 EC7 EC7' ST7.
      rewrite USP in FR.
      assert (FR7 : rw_cells psegsUS m7 (bv_unsigned sp - 64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CPS USP'); [| exact FR]. intros a Ha. cbn [cells_size csize] in Ha.
        split; [intros []| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP a ltac:(lia))]. }
      pose proof CS as CS7. apply (keep_blk stX LB (kP :: kS :: LBL) _ _ _ _ mX _ _ m7 _ _ B pa _ CPS RHX HTP) in CS7.
      2:{ intros a Ha. cbn [cells_size csize] in Ha. split; [| intros []].
          exists kS. split; [exact IkS| rewrite AkS, SkS; lia]. }
      pose proof PC as PC7. apply (keep_blk stX LB (kP :: kS :: LBL) _ _ _ _ mX _ _ m7 _ _ B pp _ CPS RHX HTP) in PC7.
      2:{ intros a Ha. cbn [cells_size csize] in Ha. split; [| intros []].
          exists kP. split; [exact IkP| rewrite AkP, SkP; lia]. }
      assert (STK7 : stk psegsUS m7 (bv_unsigned sp - 64) (bv_unsigned sp)).
      { pose proof (Frame.stk_of_rw_cells psegsUS m7 _ _ FR7) as SK. cbn [cells_size csize] in SK.
        replace (bv_unsigned sp - 64 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))) with (bv_unsigned sp)
          in SK by lia. exact SK. }
      pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP INV (fun a H => False_ind _ H)
                    (fun i _ H => H) EDS EDC EDA ltac:(lia) CPS STK7) as INV7.
      pose proof (cpost_weaken _ _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ INV7
                    (fun a H => match H with or_introl h => h | or_intror h => h end)) as INV7w.
      rewrite <- USP in FR7.
      clear CS PC FR MUW WMW MIW MU7 WM7.
      pose proof (munch_refl [(pa, pa + 248)] m7) as MUW7.
      pose proof (wmono_refl psegsUS m7) as WMW7.
      to_evtU.
      

      walk_until 880 880. walk_until 900 900. walk_until 820 820. walk_until 928 928. walk_until 940 940.
      walk_until 980 980. walk_until 988 988.
       
      pose proof (sys_lseek_r _ _ _ _ _ _ _ _ SLk) as RLR.
      rewrite (start_word rL RLR) in CS7.
      assert (SR : - 2^63 <= (if rL =? -1 then 0 else rL) < 2^63).
      { destruct RLR as [-> | H]; [zlit| replace (rL =? -1) with false by (symmetry; apply Z.eqb_neq; lia); lia]. }
      clear RLR SLk.
      cbv beta. set (sv := if rL =? -1 then 0 else rL) in *.
      assert (BLW0 : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
        by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HRH Hk)))).
      pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV7w HTP HATOP ltac:(lia)
                    ltac:(lia) BLW0
                    (fun a Ha => fresh_apart2 _ _ _ _ _ _ a RHX ltac:(rewrite AkS, SkS; cbv beta in Ha; exact Ha))
                    (fun x Hx => munch1w _ _ _ _ x MUW7 ltac:(cbv beta in Hx; lia)) WMW7 MI7) as INV0.
      set (gr := mkGz self 0 0 0 GZ_READ fdv pblk path 0 GZBUFSIZE None None (gm_direct gm) (-1) LOOK 0 sv 0 0
                      (gm_level gm) (gm_strategy gm) 0 0 0 Z_OK GzNoMsg (GpAt 0) 0 (GpAt 0) 0 GzNoStrm).
      assert (GR : gz_opened self pblk path gm fdv sv = gr) by (unfold gz_opened, gr; rewrite MD; reflexivity).
      rewrite GR.
      destruct OKg as (_ & ODir & OLev & OStr).
      eapply (tail_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m d LB LBL lo B stX d6 _ fcX FX kS kP
                self pblk pa pp path gr (jv 48 8 J) (jv 56 8 J) (jv 8 8 J) 0 0 0 0 (jv 104 4 J) (jv 108 4 J)
                (jv 136 8 J) (jv 160 8 J) (jv 168 4 J) (jsl 4 4 J) (jsl 124 4 J) (jsl 148 12 J) (jsl 172 76 J));
        [exact INV0| exact BK| exact LK| exact BS| exact BP| exact NSP| exact NEID| exact AkS| exact SkS| exact AkP|
         exact SkP| exact PSP| exact PA8| exact AP| exact FR7| | jlen| jlen| jlen| jlen| | exact PC7| reflexivity|
         reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
         left; reflexivity| exact HPL| exact FK].
      +  
        apply (rw_cells_rebytes _ _ _ _ CS7).
        * cbn [gz_cells cells_wf cell_wf c4 c8]. repeat split; first [exact I| jlen].
        * apply cells_bytes_pw. unfold jv.
          repeat constructor; first [ reflexivity | apply c4_of_bytes; jlen | apply c8_of_bytes; jlen ].
        * reflexivity.
      +  
        unfold gz_ranges, gz_u32, gz_s32, gz_s64, gz_bytes_ok, gz_posbound, GZ_OFF_MAX, gr.
        cbn [gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past
             gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_path gz_msg gz_in gz_out].
        unfold GZ_READ, GZBUFSIZE, LOOK. change Z_OK with 0.
        clear - PF ODir OLev OStr FDR SR. repeat split; try lia; exact PF.
  Qed.

  Lemma open_tail_a : open_tail_stmt (fun x => x = GZ_APPEND).
  Proof.
    unfold open_tail_stmt. intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX kS kP self pblk
      pa pp path gm fdv J RA T0 T1 T2 S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S5' S6' T3 T4 T5 T6
      CP INV BK LK BS BP NSP EDS EDC EDA EDT AkS SkS AkP SkP PA8 FR CS LJ PC HPL PF MODE OKg FDR FK.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof INV as INV'. destruct INV' as ((MIX & STX & _ & RHX & LRX & _) & _).
    assert (IkS : In kS (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; right; left; reflexivity).
    assert (IkP : In kP (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; left; reflexivity).
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkS) as (PS0 & _ & PSB). rewrite AkS, SkS in PSB. rewrite AkS in PS0.
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkP) as (PP0 & _ & PPB). rewrite AkP, SkP in PPB. rewrite AkP in PP0.
    pose proof (GZ_RHEAP_POS0 _ _ _ _ RHX IkS) as PSP. rewrite AkS in PSP.
    assert (NEID : blk_id kP <> blk_id kS).
    { intros E. pose proof (GZ_RHEAP_NODUP _ _ _ RHX) as ND. rewrite map_app in ND. apply nodup_app_r' in ND.
      cbn [map] in ND. inversion ND as [|x l NI _]. apply NI. rewrite E. left. reflexivity. }
    assert (AP : pp + Z.of_nat (length path) + 1 <= pa \/ pa + 248 <= pp).
    { destruct (GZ_RHEAP_DISJ _ _ _ kP kS RHX IkP IkS NEID) as [H|H]; rewrite ?AkP, ?SkP, ?AkS, ?SkS in H; lia. }
    assert (USP : bv_unsigned sp + -64 = bv_unsigned sp - 64) by lia.
    assert (DP64 : 64 <= GZOPEN_STACK_S) by lia.
    unfold ocells in CS.
    pose proof (munch_refl [(pa, pa + 248)] mX) as MUW.
    pose proof (wmono_refl psegsUS mX) as WMW.
    pose proof MIX as MIW.
     
    clear HSAP.
    cbv beta in MODE. rename MODE into MD.
     
      unfold GzOpenM.gz_open_tail. rewrite MD.
      replace (GZ_APPEND =? GZ_APPEND) with true by reflexivity. cbv beta iota.
      rewrite MD in CS.
      destruct (Frame.stk_split psegsUS mX lo (bv_unsigned sp - 64) (bv_unsigned sp) STX ltac:(lia)) as [STK _].
      to_evtU. pcv.
      walk_until 772 772. zstep. apply evt_done.
      destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) fdv 0
                  GzOpenM.SEEK_END) as [[rL eL] sL] eqn:SL.
      assert (RUNL : ZHooksS.gh_lseek HK0 fdv 0 GzOpenM.SEEK_END (ZHooksS.gs0 dX)
                     = Prog.MRet (rL, ZHooksS.mkGS (DState.d_alloc_n dX) (DState.d_sched32 dX) (DState.d_cfg dX) sL eL [])).
      { cbn [ZHooksS.gh_lseek ZHooksS.hooksS]. unfold ZHooksS.sys_step, ZHooksS.gs0.
        cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs_log]. rewrite SL. reflexivity. }
      eapply zseq_cps with (l2 := []).
      { exact RUNL. }
      { intros l. reflexivity. }
      eapply zsys1; [exact RUNL| reflexivity|].
       
      assert (CPL : cpre 16 0 mX stX dX LB (kP :: kS :: LBL) (Z_to_bv 64 (AddrUS.f_gz_open + 776))
                      (Z_to_bv 64 (bv_unsigned sp - 64)) tp fcX lo B).
      { eapply (pre_k 16 0 m st d LB LBL ra _ sp tp fc lo B _ stX dX mX (kP :: kS :: LBL) fcX);
          [lia| lia| exact CP| exact INV| intros a []| exact EDS| exact EDC| exact EDA| lia| exact STK|
           rewrite unsigned_lit by lia; reflexivity]. }
      pose proof CPL as CPL'. destruct CPL' as ((_ & _ & _ & _ & _ & SYSP & ERRP & _) & _).
      destruct SYSP as (SCL & STL & LOL & MIL & SAL & T164).
      destruct ERRP as (ECL & EAL & EAL2).
      assert (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 64)) = bv_unsigned sp - 64)
        by (rewrite unsigned_lit by lia; reflexivity).
      assert (USPm : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
        by (rewrite unsigned_lit by lia; lia).
      destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t dX))
                  (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t dX)))) fdv 0 GzOpenM.SEEK_END)
        as [[rM eM] sM] eqn:SM.
      destruct (sys_lseek_e _ _ _ _ _ _ _ _ _ _ _ _ SM SL) as (ER & ES & EX). subst rM sM.
      eapply evt_mono.
      { eapply (lseek_evt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mX _ _ fdv 0 GzOpenM.SEEK_END lo);
          [exact SCL| exact ECL| exact STL| exact LOL| reflexivity| exact FDR| reflexivity| zlit| reflexivity| zlit|
           exact MIL| exact EAL| exact SAL| exact EAL2| exact T164| exact SM]. }
       
      intros ms7 (t0f & t1f & t2f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & m7
                  & E7 & MU7 & WM7 & MI7 & ST7 & SC7 & EC7).
      subst ms7. cbn [ITree.epost fst snd].
      match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
        replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      set (d6 := ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n dX) (DState.d_sched32 dX) (DState.d_cfg dX) sL eL []) dX)
        in *.
      assert (DB6 : DState.d_blocks d6 = DState.d_blocks dX) by reflexivity.
      assert (DS6 : DState.d_sched32 d6 = DState.d_sched32 dX) by reflexivity.
      assert (DA6 : DState.d_alloc_n d6 = DState.d_alloc_n dX) by reflexivity.
      assert (DC6 : DState.d_cfg d6 = DState.d_cfg dX) by reflexivity.
      assert (D6S : DslZlibS.zt_sys (DState.d_t d6) = sL) by reflexivity.
      assert (D6E : DslZlibS.zt_errno (DState.d_t d6) = eL) by reflexivity.
      assert (EC7' : rw_cells psegsUS m7 (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d6)))]).
      { rewrite D6E. destruct EX as [<-|(E1 & E2)]; [exact EC7|]. rewrite E1, Z_to_bv_bv_unsigned in EC7.
        rewrite E2. exact EC7. }
      pose proof (tsys_cpostD 16 mX m7 stX dX d6 LB (kP :: kS :: LBL) _ (Z_to_bv 64 (bv_unsigned sp - 64)) tp fcX lo B
                    ltac:(lia) CPL MU7 WM7 MI7 ST7 ltac:(rewrite D6S; exact SC7) EC7' DB6 DS6 DA6 DC6) as CPS.
       
      clear EX SM SL RUNL EAL EAL2 SAL SCL ECL STL LOL MIL T164 CPL SC7 EC7 EC7' ST7.
       
      rewrite USP in FR.
      assert (FR7 : rw_cells psegsUS m7 (bv_unsigned sp - 64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CPS USP'); [| exact FR]. intros a Ha. cbn [cells_size csize] in Ha.
        split; [intros []| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP a ltac:(lia))]. }
      pose proof CS as CS7. apply (keep_blk stX LB (kP :: kS :: LBL) _ _ _ _ mX _ _ m7 _ _ B pa _ CPS RHX HTP) in CS7.
      2:{ intros a Ha. cbn [cells_size csize] in Ha. split; [| intros []].
          exists kS. split; [exact IkS| rewrite AkS, SkS; lia]. }
      pose proof PC as PC7. apply (keep_blk stX LB (kP :: kS :: LBL) _ _ _ _ mX _ _ m7 _ _ B pp _ CPS RHX HTP) in PC7.
      2:{ intros a Ha. cbn [cells_size csize] in Ha. split; [| intros []].
          exists kP. split; [exact IkP| rewrite AkP, SkP; lia]. }
      assert (STK7 : stk psegsUS m7 (bv_unsigned sp - 64) (bv_unsigned sp)).
      { pose proof (Frame.stk_of_rw_cells psegsUS m7 _ _ FR7) as SK. cbn [cells_size csize] in SK.
        replace (bv_unsigned sp - 64 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))) with (bv_unsigned sp)
          in SK by lia. exact SK. }
      pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP INV (fun a H => False_ind _ H)
                    (fun i _ H => H) EDS EDC EDA ltac:(lia) CPS STK7) as INV7.
      pose proof (cpost_weaken _ _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ INV7
                    (fun a H => match H with or_introl h => h | or_intror h => h end)) as INV7w.
      rewrite <- USP in FR7.
      clear CS PC FR MUW WMW MIW MU7 WM7.
      pose proof (munch_refl [(pa, pa + 248)] m7) as MUW7.
      pose proof (wmono_refl psegsUS m7) as WMW7.
      to_evtU.
      

      walk_until 792 792. walk_until 904 904. walk_until 928 928. walk_until 940 940. walk_until 980 980.
      walk_until 988 988.
      assert (BLW0 : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
        by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HRH Hk)))).
      pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV7w HTP HATOP ltac:(lia)
                    ltac:(lia) BLW0
                    (fun a Ha => fresh_apart2 _ _ _ _ _ _ a RHX ltac:(rewrite AkS, SkS; cbv beta in Ha; exact Ha))
                    (fun x Hx => munch1w _ _ _ _ x MUW7 ltac:(cbv beta in Hx; lia)) WMW7 MI7) as INV0.
      set (gw := mkGz self 0 0 0 GZ_WRITE fdv pblk path 0 GZBUFSIZE None None (gm_direct gm) 0 0 0 0 0 0
                      (gm_level gm) (gm_strategy gm) 0 0 0 Z_OK GzNoMsg (GpAt 0) 0 (GpAt 0) 0 GzNoStrm).
      assert (GW : gz_opened self pblk path gm fdv 0 = gw) by (unfold gz_opened, gw; rewrite MD; reflexivity).
      rewrite GW.
      destruct OKg as (_ & ODir & OLev & OStr).
      eapply (tail_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m d LB LBL lo B stX d6 _ fcX FX kS kP
                self pblk pa pp path gw (jv 48 8 J) (jv 56 8 J) (jv 8 8 J) (jv 80 8 J) (jv 68 4 J) (jv 72 4 J)
                (jv 88 4 J) 0 0 (jv 136 8 J) (jv 160 8 J) (jv 168 4 J) (jsl 4 4 J) (jsl 124 4 J) (jsl 148 12 J)
                (jsl 172 76 J));
        [exact INV0| exact BK| exact LK| exact BS| exact BP| exact NSP| exact NEID| exact AkS| exact SkS| exact AkP|
         exact SkP| exact PSP| exact PA8| exact AP| exact FR7| | jlen| jlen|
         jlen| jlen| | exact PC7| reflexivity| reflexivity| reflexivity| reflexivity|
         reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| right; reflexivity| exact HPL| exact FK].
      +  
        apply (rw_cells_rebytes _ _ _ _ CS7).
        * cbn [gz_cells cells_wf cell_wf c4 c8]. repeat split; first [exact I| jlen].
        * apply cells_bytes_pw. unfold jv.
          repeat constructor;
            first [ reflexivity | apply c4_of_bytes; jlen | apply c8_of_bytes; jlen ].
        * reflexivity.
      +  
        unfold gz_ranges, gz_u32, gz_s32, gz_s64, gz_bytes_ok, gz_posbound, GZ_OFF_MAX, gw.
        cbn [gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past
             gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_path gz_msg gz_in gz_out].
        unfold GZ_WRITE, GZBUFSIZE. change Z_OK with 0.
        clear - PF ODir OLev OStr FDR. repeat split; try lia; exact PF.
  Qed.

  Lemma open_tail : open_tail_stmt (fun x => x = GZ_WRITE \/ x = GZ_READ \/ x = GZ_APPEND).
  Proof.
    unfold open_tail_stmt. intros. cbv beta in *. match goal with H : _ \/ _ \/ _ |- _ =>
      destruct H as [MD|[MD|MD]]; [eapply open_tail_w| eapply open_tail_r| eapply open_tail_a]; eassumption end.
  Qed.

  

  Lemma open_m1_k : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (fcX : bv 32) (FX : bvmap 5 word) (kS kP : block) (self pblk : N)
      (pa pp : Z) (path : list Z) (gm : gzmode) (J : list byte)
      (RA T0 T1 T2 S0' S1' A0 A2 A3 A4 A5 A6 A7 S2' S3' S5' S6' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX (kP :: kS :: LBL) fcX B ->
    GzCallP.gz_bkeep d dX LBL (fun _ => False) -> GzCallP.gz_lkeep bmapS d dX LBL (kP :: kS :: LBL) ->
    bmapS (DState.d_blocks dX) (kP :: kS :: LBL) self = Some kS ->
    bmapS (DState.d_blocks dX) (kP :: kS :: LBL) pblk = Some kP -> self <> pblk ->
    ZHooksD.blk_lookup pblk (DState.d_blocks dX) <> None -> ZHooksD.blk_lookup self (DState.d_blocks dX) <> None ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> ZHooksD.blk_lookup x (DState.d_blocks dX) = Some e) ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> x <> pblk) -> self = Z.to_N (DState.d_alloc_n d) ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pp -> blk_size kP = Z.of_nat (length path) + 1 ->
    pa mod 8 = 0 ->
    rw_cells psegsUS mX (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsUS mX pa (pcells gm pp J) -> length J = 248%nat ->
    rw_cells psegsUS mX pp [CB (length path + 1) (zbytes (path ++ [0]))] ->
    Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX -> Forall (fun c => 0 < c < 256) path ->
    (gm_mode gm = GZ_WRITE \/ gm_mode gm = GZ_READ \/ gm_mode gm = GZ_APPEND) -> scan_ok gm ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get FX k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM) (fun fd' =>
                                  if fd' =? -1
                                  then ZIface.sbind (ZHooksS.gh_free hk pblk) (fun _ =>
                                         ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None))
                                  else GzOpenM.gz_open_tail hk self pblk path gm fd')) dX)
      stX
      (GzOpenSU.gz_open_postU psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp T0 T1 T2 S0' S1' A0 (Z_to_bv 64 (gz_oflag gm)) A2 A3 A4 A5 A6 A7
               S2' S3' (Z_to_bv 64 pa) S5' S6' s7 s8 s9 s10 s11
               T3 T4 T5 T6)
          FX (Z_to_bv 64 (AddrUS.f_gz_open + 712)) fcX None mX (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX kS kP self pblk
      pa pp path gm J RA T0 T1 T2 S0' S1' A0 A2 A3 A4 A5 A6 A7 S2' S3' S5' S6' T3 T4 T5 T6
      CP INV BK LK BS BP NSP LP LSf KX0 NPB ESELF EDS EDC EDA EDT AkS SkS AkP SkP PA8 FR CS LJ PC HPL PF MODE OKg FK.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof INV as INV'. destruct INV' as ((MIX & STX & _ & RHX & LRX & _) & _).
    assert (USP : bv_unsigned sp + -64 = bv_unsigned sp - 64) by lia.
    assert (DP64 : 64 <= GZOPEN_STACK_S) by lia.
    clear HSAP.
    unfold pcells in CS.
    destruct (Frame.stk_split psegsUS mX lo (bv_unsigned sp - 64) (bv_unsigned sp) STX ltac:(lia)) as [STK _].
    to_evtU. pcv.
     
      zstep. apply evt_done.
      destruct (SysState.sys_open (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) (gz_oflag gm))
        as [[rO eO] sO] eqn:SO.
      pose proof SO as SOk.
      assert (RUNO : ZHooksS.gh_open HK0 path (gz_oflag gm) GZ_OPEN_PERM (ZHooksS.gs0 dX)
                     = Prog.MRet (rO, ZHooksS.mkGS (DState.d_alloc_n dX) (DState.d_sched32 dX) (DState.d_cfg dX) sO eO [])).
      { cbn [ZHooksS.gh_open ZHooksS.hooksS]. unfold ZHooksS.sys_step, ZHooksS.gs0.
        cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs_log]. rewrite SO. reflexivity. }
      destruct (lf_k3 self pblk path gm rO (DState.d_alloc_n dX) (DState.d_sched32 dX) (DState.d_cfg dX) sO eO)
        as (a3r & g3r & _ & L3).
      eapply zseq_cps.
      { exact RUNO. }
      { exact L3. }
      eapply zsys1; [exact RUNO| reflexivity|].
       
      assert (CPO : cpre 96 0 mX stX dX LB (kP :: kS :: LBL) (Z_to_bv 64 (AddrUS.f_gz_open + 716))
                      (Z_to_bv 64 (bv_unsigned sp - 64)) tp fcX lo B).
      { eapply (pre_k 96 0 m st d LB LBL ra _ sp tp fc lo B _ stX dX mX (kP :: kS :: LBL) fcX);
          [lia| lia| exact CP| exact INV| intros a []| exact EDS| exact EDC| exact EDA| lia| exact STK|
           rewrite unsigned_lit by lia; reflexivity]. }
      pose proof CPO as CPO'. destruct CPO' as ((_ & _ & _ & _ & _ & SYSP & ERRP & _) & _).
      destruct (SysState.sys_open (DslZlibS.zt_sys (DState.d_t dX))
                  (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t dX)))) (gz_oflag gm))
        as [[rM eM] sM] eqn:SM.
      destruct (sys_open_e _ _ _ _ _ _ _ _ _ _ SM SO) as (ER & ES & EX). subst rM sM.
      eapply evt_mono.
      { eapply (open_evt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mX _ _ (gz_oflag gm) lo);
          [exact SYSP| exact ERRP| reflexivity| exact (oflag_range gm)| exact SM]. }
       
      intros ms7 (t0f & t1f & t2f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & m7
                  & E7 & MU7 & WM7 & MI7 & ST7 & (SC7 & EC7)).
      subst ms7. cbn [ITree.epost fst snd].
      match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
        replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      set (d7 := ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n dX) (DState.d_sched32 dX) (DState.d_cfg dX) sO eO []) dX)
        in *.
      assert (DB7 : DState.d_blocks d7 = DState.d_blocks dX) by reflexivity.
      assert (DS7 : DState.d_sched32 d7 = DState.d_sched32 dX) by reflexivity.
      assert (DA7 : DState.d_alloc_n d7 = DState.d_alloc_n dX) by reflexivity.
      assert (DC7 : DState.d_cfg d7 = DState.d_cfg dX) by reflexivity.
      assert (D7S : DslZlibS.zt_sys (DState.d_t d7) = sO) by reflexivity.
      assert (D7E : DslZlibS.zt_errno (DState.d_t d7) = eO) by reflexivity.
      assert (EC7' : rw_cells psegsUS m7 (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d7)))]).
      { rewrite D7E. destruct EX as [<-|(E1 & E2)]; [exact EC7|]. rewrite E1, Z_to_bv_bv_unsigned in EC7.
        rewrite E2. exact EC7. }
      pose proof (tsys_cpostD 96 mX m7 stX dX d7 LB (kP :: kS :: LBL) _ (Z_to_bv 64 (bv_unsigned sp - 64)) tp fcX lo B
                    ltac:(lia) CPO MU7 WM7 MI7 ST7 ltac:(rewrite D7S; exact SC7) EC7' DB7 DS7 DA7 DC7) as CPS.
      pose proof (sys_open_r _ _ _ _ _ _ SOk) as ROR.
      clear EX SM SO RUNO SYSP ERRP CPO SC7 EC7 EC7' ST7 SOk L3 a3r g3r.
      assert (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 64)) = bv_unsigned sp - 64)
        by (rewrite unsigned_lit by lia; reflexivity).
      assert (IkS : In kS (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; right; left; reflexivity).
      assert (IkP : In kP (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; left; reflexivity).
       
      pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkS) as (PS0 & _ & PSB). rewrite AkS, SkS in PSB. rewrite AkS in PS0.
      pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkP) as (PP0 & _ & PPB). rewrite AkP, SkP in PPB. rewrite AkP in PP0.
      assert (NEID : blk_id kP <> blk_id kS).
      { intros E. pose proof (GZ_RHEAP_NODUP _ _ _ RHX) as ND. rewrite map_app in ND. apply nodup_app_r' in ND.
        cbn [map] in ND. inversion ND as [|x l NI _]. apply NI. rewrite E. left. reflexivity. }
      assert (AP : pp + Z.of_nat (length path) + 1 <= pa \/ pa + 248 <= pp).
      { destruct (GZ_RHEAP_DISJ _ _ _ kP kS RHX IkP IkS NEID) as [H|H]; rewrite ?AkP, ?SkP, ?AkS, ?SkS in H; lia. }
      rewrite USP in FR.
      assert (FR7 : rw_cells psegsUS m7 (bv_unsigned sp - 64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CPS USP'); [| exact FR]. intros a Ha. cbn [cells_size csize] in Ha.
        split; [intros []| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP a ltac:(lia))]. }
      pose proof CS as CS7. apply (keep_blk stX LB (kP :: kS :: LBL) _ _ _ _ mX _ _ m7 _ _ B pa _ CPS RHX HTP) in CS7.
      2:{ intros a Ha. cbn [cells_size csize] in Ha. split; [| intros []].
          exists kS. split; [exact IkS| rewrite AkS, SkS; lia]. }
      pose proof PC as PC7. apply (keep_blk stX LB (kP :: kS :: LBL) _ _ _ _ mX _ _ m7 _ _ B pp _ CPS RHX HTP) in PC7.
      2:{ intros a Ha. cbn [cells_size csize] in Ha. split; [| intros []].
          exists kP. split; [exact IkP| rewrite AkP, SkP; lia]. }
      assert (STK7 : stk psegsUS m7 (bv_unsigned sp - 64) (bv_unsigned sp)).
      { pose proof (Frame.stk_of_rw_cells psegsUS m7 _ _ FR7) as SK. cbn [cells_size csize] in SK.
        replace (bv_unsigned sp - 64 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))) with (bv_unsigned sp)
          in SK by lia. exact SK. }
      pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP INV (fun a H => False_ind _ H)
                    (fun i _ H => H) EDS EDC EDA ltac:(lia) CPS STK7) as INV7.
      pose proof (cpost_weaken _ _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ INV7
                    (fun a H => match H with or_introl h => h | or_intror h => h end)) as INV7w.
      rewrite <- USP in FR7.
      clear CS PC FR MU7 WM7.
      pose proof (munch_refl [(pa, pa + 248)] m7) as MUW7.
      pose proof (wmono_refl psegsUS m7) as WMW7.
      to_evtU.
       
      destruct (Z.eqb_spec rO (-1)) as [RM1|RN1].
      +  
        subst rO. clear ROR.
        replace (-1 =? -1) with true by reflexivity. cbv beta iota.
        walk_until 1040 1040.
        assert (BLW0 : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
          by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HRH Hk)))).
        pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV7w HTP HATOP ltac:(lia)
                      ltac:(lia) BLW0
                      (fun a Ha => fresh_apart2 _ _ _ _ _ _ a RHX ltac:(rewrite AkS, SkS; cbv beta in Ha; exact Ha))
                      (fun x Hx => munch1w _ _ _ _ x MUW7 ltac:(cbv beta in Hx; lia)) WMW7 MI7) as INV0.
        pose proof INV0 as INV0'. destruct INV0' as ((_ & ST0 & _) & _).
        destruct (Frame.stk_split psegsUS _ lo (bv_unsigned sp - 64) (bv_unsigned sp) ST0 ltac:(lia)) as [STK0 _].
        zstep. apply evt_done.
        assert (ILP : GzCloseCalleeS.ids_listed bmapS d7 (kP :: kS :: LBL) [pblk]).
        { split; [constructor; [intros Hn; inversion Hn| constructor]|].
          intros b [<-|[]]. split; [exact LP|]. exists kP. split; [exact BP| left; reflexivity]. }
        eapply zseq with (l2 := [ZHooksD.ZF self]).
        { reflexivity. }
        { intros l. cbn. reflexivity. }
        { eapply HFREE with (LB := LB) (LBL := kP :: kS :: LBL) (lo := lo) (B := B) (b := pblk) (k := kP).
          - exact ILP.
          - exact BP.
          - rewrite unsigned_lit by lia. symmetry. exact AkP.
          - rewrite USP.
            eapply (pre_k FREE_STACK_SU 0 m st d LB LBL ra _ sp tp fc lo B _ stX d7 _ (kP :: kS :: LBL) fcX);
              [exact (proj1 HDF)| exact (proj2 HDF)| exact CP| exact INV0| intros a []| exact EDS| exact EDC| exact EDA|
               lia| exact STK0| rewrite unsigned_lit by lia; reflexivity]. }
         
        intros d8 st8 ms8 ((t0g & t1g & t2g & a0g & a1g & a2g & a3g & a4g & a5g & a6g & a7g & t3g & t4g & t5g & t6g
                            & F8 & fc8 & m8 & LBL8 & E8 & CP8 & FP8 & _) & FRG8).
        subst ms8. cbn in FRG8.
        match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
          replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
        rewrite USP in CP8.
        destruct FP8 as (FPa & FPb & FPc & FPd).
        assert (WKP : forall a, gz_blks_fp (bmapS (DState.d_blocks d7) (kP :: kS :: LBL)) [pblk] a ->
                        pp <= a < pp + Z.of_nat (length path) + 1).
        { intros a (b & k & [<-|[]] & Lk & Hk). rewrite BP in Lk. injection Lk as <-. rewrite AkP, SkP in Hk. lia. }
        assert (FR8 : rw_cells psegsUS m8 (bv_unsigned sp - 64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { rewrite USP in FR7. apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP8 USP'); [| eassumption].
          intros a Ha. cbn [cells_size csize] in Ha.
          split; [intros Hw; pose proof (WKP a Hw); lia| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP a ltac:(lia))]. }
        assert (STK8 : stk psegsUS m8 (bv_unsigned sp - 64) (bv_unsigned sp)).
        { pose proof (Frame.stk_of_rw_cells psegsUS m8 _ _ FR8) as SK. cbn [cells_size csize] in SK.
          replace (bv_unsigned sp - 64 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))) with (bv_unsigned sp)
            in SK by lia. exact SK. }
        pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP INV0 (fun a H => False_ind _ H)
                      (fun i _ H => H) EDS EDC EDA ltac:(lia) CP8 STK8) as INV8.
        assert (WC8 : forall a, gz_blks_fp (bmapS (DState.d_blocks d7) (kP :: kS :: LBL)) [pblk] a ->
                        ~ rclientS (LB ++ LBL) (bv_unsigned sp) a).
        { intros a Hw Hc. pose proof (WKP a Hw) as Ha.
          destruct (fresh_apart _ _ _ _ _ a RHX ltac:(rewrite AkP, SkP; lia)) as [(k & Hk & Hka) Hnin].
          refine (GZ_RCLIENT_FRESH stX (LB ++ LBL) (LB ++ kP :: kS :: LBL) mX (bv_unsigned sp) a RHX
                    (ex_intro _ k (conj (in_or_app _ _ _ (or_intror Hk)) Hka)) _ ltac:(lia) Hc).
          intros (k' & Hk' & Hka'). apply Hnin. exists k'. split; [| exact Hka'].
          apply in_app_or in Hk'. apply in_or_app. destruct Hk' as [H|H]; [left; exact H| right; right; exact H]. }
        assert (WB8 : forall a, gz_blks_fp (bmapS (DState.d_blocks d7) (kP :: kS :: LBL)) [pblk] a ->
                        ~ GzCallP.gz_in_blks (LB ++ LBL) a).
        { intros a Hw (k' & Hk' & Hka'). pose proof (WKP a Hw) as Ha.
          destruct (fresh_apart _ _ _ _ _ a RHX ltac:(rewrite AkP, SkP; lia)) as [_ Hnin]. apply Hnin. exists k'.
          split; [| exact Hka']. apply in_app_or in Hk'. apply in_or_app.
          destruct Hk' as [H|H]; [left; exact H| right; right; exact H]. }
        pose proof (cpost_drop_fresh _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ _ INV8 WC8 WB8) as INV9.
        rewrite <- USP in FR8.
         
        assert (NPS : ~ In self [pblk]) by (intros [E|[]]; exact (NSP (eq_sym E))).
        assert (BS8 : bmapS (DState.d_blocks d8) LBL8 self = Some kS) by exact (FPd self kS NPS BS).
        assert (NKK : kP <> kS) by (intros E; apply NEID; rewrite E; reflexivity).
        assert (IkS8 : In kS LBL8).
        { apply (FPc kS (or_intror (or_introl eq_refl))). intros b [<-|[]] Hb. rewrite BP in Hb. injection Hb as E.
          exact (NKK E). }
        assert (LS8 : ZHooksD.blk_lookup self (DState.d_blocks d8) <> None).
        { rewrite FPb. cbn [existsb]. rewrite (proj2 (N.eqb_neq self pblk) NSP). cbn [orb]. exact LSf. }
        assert (KEEP8 : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                          ZHooksD.blk_lookup x (DState.d_blocks d8) = Some e).
        { intros x e Hx. rewrite FPb. cbn [existsb]. rewrite (proj2 (N.eqb_neq x pblk) (NPB x e Hx)). cbn [orb].
          exact (KX0 x e Hx). }
        assert (INK8 : forall x k, bmapS (DState.d_blocks d) LBL x = Some k -> In k LBL8).
        { intros x k Hb. pose proof (BMAP_IN0 _ _ _ _ Hb) as Ik. apply (FPc k (or_intror (or_intror Ik))).
          intros b [<-|[]] Hb'. rewrite BP in Hb'. injection Hb' as E. subst k.
          pose proof (GZ_RHEAP_NODUP _ _ _ RHX) as ND. rewrite map_app in ND. apply nodup_app_r' in ND.
          cbn [map] in ND. inversion ND as [|x' l NI _]. apply NI. right. apply in_map. exact Ik. }
        assert (FRESH8 : forall a, pa <= a < pa + 248 ->
                           GzCallP.gz_in_blks (LB ++ LBL8) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a).
        { intros a Ha. split.
          - exists kS. split; [apply in_or_app; right; exact IkS8| rewrite AkS, SkS; exact Ha].
          - exact (proj2 (fresh_apart2 _ _ _ _ _ _ a RHX ltac:(rewrite AkS, SkS; exact Ha))). }
        to_evtU.
         
        zstep. zstep. apply evt_done.
        rewrite ESELF in *. rewrite FRG8.
        eapply (free_tail_g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B st8 d8 m8 fc8 FX LBL8
                  kS pa);
          [exact CP| exact INV9| exact BS8| exact LS8| exact IkS8| exact KEEP8| exact INK8| exact FRESH8|
           rewrite FPa; exact EDS| rewrite FPa; exact EDC| rewrite FPa; exact EDA| rewrite FPa; exact EDT|
           exact AkS| exact SkS| exact FR8| exact FK].
      +  
        assert (ROR' : 3 <= rO < 67) by (destruct ROR; [contradiction| exact H]).
        clear ROR.
        walk_until 732 732. zstep. rewrite (bv_eqb_m1 rO ltac:(lia)). if_lit.
        replace (rO =? -1) with false by (symmetry; apply Z.eqb_neq; exact RN1). cbv beta iota.
        apply evt_done.
        assert (BLW0 : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
          by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HRH Hk)))).
        pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV7w HTP HATOP ltac:(lia)
                      ltac:(lia) BLW0
                      (fun a Ha => fresh_apart2 _ _ _ _ _ _ a RHX ltac:(rewrite AkS, SkS; cbv beta in Ha; exact Ha))
                      (fun x Hx => munch1w _ _ _ _ x MUW7 ltac:(cbv beta in Hx; lia)) WMW7 MI7) as INV0.
        eapply (open_tail ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX d7 _ fcX FX kS kP
                  self pblk pa pp path gm rO J);
          [exact CP| exact INV0| exact BK| exact LK| exact BS| exact BP| exact NSP| exact EDS| exact EDC| exact EDA|
           exact EDT| exact AkS| exact SkS| exact AkP| exact SkP| exact PA8| eassumption| exact CS7| exact LJ| eassumption|
           exact HPL| exact PF| exact MODE| exact OKg| lia| exact FK].
  Qed.

  Lemma open_m1 : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (fcX : bv 32) (FX : bvmap 5 word) (kS kP : block) (self pblk : N)
      (pa pp : Z) (path : list Z) (gm : gzmode) (J : list byte)
      (RA T0 T1 T2 S0' S1' A0 A1 A2 A3 A4 A5 A6 A7 S2' S6' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX (kP :: kS :: LBL) fcX B ->
    GzCallP.gz_bkeep d dX LBL (fun _ => False) -> GzCallP.gz_lkeep bmapS d dX LBL (kP :: kS :: LBL) ->
    bmapS (DState.d_blocks dX) (kP :: kS :: LBL) self = Some kS ->
    bmapS (DState.d_blocks dX) (kP :: kS :: LBL) pblk = Some kP -> self <> pblk ->
    ZHooksD.blk_lookup pblk (DState.d_blocks dX) <> None -> ZHooksD.blk_lookup self (DState.d_blocks dX) <> None ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> ZHooksD.blk_lookup x (DState.d_blocks dX) = Some e) ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> x <> pblk) -> self = Z.to_N (DState.d_alloc_n d) ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pp -> blk_size kP = Z.of_nat (length path) + 1 ->
    pa mod 8 = 0 ->
    rw_cells psegsUS mX (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsUS mX pa (pcells gm pp J) -> length J = 248%nat ->
    rw_cells psegsUS mX pp [CB (length path + 1) (zbytes (path ++ [0]))] ->
    Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX -> Forall (fun c => 0 < c < 256) path ->
    (gm_mode gm = GZ_WRITE \/ gm_mode gm = GZ_READ \/ gm_mode gm = GZ_APPEND) -> scan_ok gm ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get FX k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM) (fun fd' =>
                                  if fd' =? -1
                                  then ZIface.sbind (ZHooksS.gh_free hk pblk) (fun _ =>
                                         ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None))
                                  else GzOpenM.gz_open_tail hk self pblk path gm fd')) dX)
      stX
      (GzOpenSU.gz_open_postU psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp T0 T1 T2 S0' S1' A0 A1 A2 A3 A4 A5 A6 A7
               S2' (Z_to_bv 64 (gm_flags gm)) (Z_to_bv 64 pa) (Z_to_bv 64 (oflag_base gm)) S6' s7 s8 s9 s10 s11
               T3 T4 T5 T6)
          FX (Z_to_bv 64 (AddrUS.f_gz_open + 656)) fcX None mX (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX kS kP self pblk
      pa pp path gm J RA T0 T1 T2 S0' S1' A0 A1 A2 A3 A4 A5 A6 A7 S2' S6' T3 T4 T5 T6
      CP INV BK LK BS BP NSP LP LSf KX0 NPB ESELF EDS EDC EDA EDT AkS SkS AkP SkP PA8 FR CS LJ PC HPL PF MODE OKg FK.
    pose proof MODE as MODE'.
    unfold pcells in CS.
    to_evtU. pcv.
     
    destruct MODE as [MD|[MD|MD]]; rewrite MD in CS; walk_until 712 712;
      first [rewrite (oflag_word_w gm MD)| rewrite (oflag_word_r gm MD)| rewrite (oflag_word_a gm MD)];
      rewrite <- MD in CS; apply evt_done;
      (eapply open_m1_k;
        [exact CP| exact INV| exact BK| exact LK| exact BS| exact BP| exact NSP| exact LP| exact LSf|
         exact KX0| exact NPB| exact ESELF| exact EDS| exact EDC| exact EDA|
         exact EDT| exact AkS| exact SkS| exact AkP| exact SkP| exact PA8| exact FR| exact CS| exact LJ| exact PC|
         exact HPL| exact PF| exact MODE'| exact OKg| exact FK]).
  Qed.

   
  Lemma fd_tail : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (fcX : bv 32) (FX : bvmap 5 word) (kS kP : block) (self pblk : N)
      (pa pp : Z) (path : list Z) (gm : gzmode) (fd : Z) (J : list byte)
      (RA T0 T1 T2 S1' A0 A1 A2 A3 A4 A5 A6 A7 S2' S3' S5' S6' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX (kP :: kS :: LBL) fcX B ->
    GzCallP.gz_bkeep d dX LBL (fun _ => False) -> GzCallP.gz_lkeep bmapS d dX LBL (kP :: kS :: LBL) ->
    bmapS (DState.d_blocks dX) (kP :: kS :: LBL) self = Some kS ->
    bmapS (DState.d_blocks dX) (kP :: kS :: LBL) pblk = Some kP -> self <> pblk ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pp -> blk_size kP = Z.of_nat (length path) + 1 ->
    pa mod 8 = 0 ->
    rw_cells psegsUS mX (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsUS mX pa (pcells gm pp J) -> length J = 248%nat ->
    rw_cells psegsUS mX pp [CB (length path + 1) (zbytes (path ++ [0]))] ->
    Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX -> Forall (fun c => 0 < c < 256) path ->
    (gm_mode gm = GZ_WRITE \/ gm_mode gm = GZ_READ \/ gm_mode gm = GZ_APPEND) -> scan_ok gm ->
    - 2^31 <= fd < 2^31 ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get FX k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => GzOpenM.gz_open_tail hk self pblk path gm fd) dX)
      stX
      (GzOpenSU.gz_open_postU psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp T0 T1 T2 (Z_to_bv 64 fd) S1' A0 A1 A2 A3 A4 A5 A6 A7
               S2' S3' (Z_to_bv 64 pa) S5' S6' s7 s8 s9 s10 s11 T3 T4 T5 T6)
          FX (Z_to_bv 64 (AddrUS.f_gz_open + 628)) fcX None mX (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX kS kP self pblk
      pa pp path gm fd J RA T0 T1 T2 S1' A0 A1 A2 A3 A4 A5 A6 A7 S2' S3' S5' S6' T3 T4 T5 T6
      CP INV BK LK BS BP NSP EDS EDC EDA EDT AkS SkS AkP SkP PA8 FR CS LJ PC HPL PF MODE OKg FDR FK.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    clear HSAP.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof INV as INV'. destruct INV' as ((MIX & STX & _ & RHX & LRX & _) & _).
    assert (IkS : In kS (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; right; left; reflexivity).
    assert (IkP : In kP (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; left; reflexivity).
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkS) as (PS0 & _ & PSB). rewrite AkS, SkS in PSB. rewrite AkS in PS0.
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkP) as (PP0 & _ & PPB). rewrite AkP, SkP in PPB. rewrite AkP in PP0.
    assert (NEID : blk_id kP <> blk_id kS).
    { intros E. pose proof (GZ_RHEAP_NODUP _ _ _ RHX) as ND. rewrite map_app in ND. apply nodup_app_r' in ND.
      cbn [map] in ND. inversion ND as [|x l NI _]. apply NI. rewrite E. left. reflexivity. }
    assert (AP : pp + Z.of_nat (length path) + 1 <= pa \/ pa + 248 <= pp).
    { destruct (GZ_RHEAP_DISJ _ _ _ kP kS RHX IkP IkS NEID) as [H|H]; rewrite ?AkP, ?SkP, ?AkS, ?SkS in H; lia. }
    unfold pcells in CS.
    pose proof (munch_refl [(pa, pa + 248)] mX) as MUW.
    pose proof (wmono_refl psegsUS mX) as WMW.
    pose proof MIX as MIW.
    to_evtU. pcv.
     
    walk_until 736 736. apply evt_done.
    assert (BLW0 : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HRH Hk)))).
    pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV HTP HATOP ltac:(lia)
                  ltac:(lia) BLW0
                  (fun a Ha => fresh_apart2 _ _ _ _ _ _ a RHX ltac:(rewrite AkS, SkS; cbv beta in Ha; exact Ha))
                  (fun x Hx => munch1w _ _ _ _ x MUW ltac:(cbv beta in Hx; lia)) WMW MIW) as INV0.
    eapply (open_tail ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX _ fcX FX kS kP
              self pblk pa pp path gm fd J);
      [exact CP| exact INV0| exact BK| exact LK| exact BS| exact BP| exact NSP| exact EDS| exact EDC| exact EDA|
       exact EDT| exact AkS| exact SkS| exact AkP| exact SkP| exact PA8| eassumption| eassumption| exact LJ| eassumption|
       exact HPL| exact PF| exact MODE| exact OKg| exact FDR| exact FK].
  Qed.

  

  Lemma open_fd : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (fcX : bv 32) (FX : bvmap 5 word) (kS kP : block) (self pblk : N)
      (pa pp : Z) (path : list Z) (gm : gzmode) (fd : Z) (J : list byte)
      (RA T0 T1 T2 S1' A0 A1 A2 A3 A4 A5 A6 A7 S2' S5' S6' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX (kP :: kS :: LBL) fcX B ->
    GzCallP.gz_bkeep d dX LBL (fun _ => False) -> GzCallP.gz_lkeep bmapS d dX LBL (kP :: kS :: LBL) ->
    bmapS (DState.d_blocks dX) (kP :: kS :: LBL) self = Some kS ->
    bmapS (DState.d_blocks dX) (kP :: kS :: LBL) pblk = Some kP -> self <> pblk ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pp -> blk_size kP = Z.of_nat (length path) + 1 ->
    pa mod 8 = 0 ->
    rw_cells psegsUS mX (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsUS mX pa (pcells gm pp J) -> length J = 248%nat ->
    rw_cells psegsUS mX pp [CB (length path + 1) (zbytes (path ++ [0]))] ->
    Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX -> Forall (fun c => 0 < c < 256) path ->
    (gm_mode gm = GZ_WRITE \/ gm_mode gm = GZ_READ \/ gm_mode gm = GZ_APPEND) -> scan_ok gm ->
    - 2^31 <= fd < 2^31 ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get FX k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (GzOpenM.gz_fd_flags hk gm fd)
                                  (fun _ => GzOpenM.gz_open_tail hk self pblk path gm fd)) dX)
      stX
      (GzOpenSU.gz_open_postU psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp T0 T1 T2 (Z_to_bv 64 fd) S1' A0 A1 A2 A3 A4 A5 A6 A7
               S2' (Z_to_bv 64 (gm_flags gm)) (Z_to_bv 64 pa) S5' S6' s7 s8 s9 s10 s11 T3 T4 T5 T6)
          FX (Z_to_bv 64 (AddrUS.f_gz_open + 548)) fcX None mX (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX kS kP self pblk
      pa pp path gm fd J RA T0 T1 T2 S1' A0 A1 A2 A3 A4 A5 A6 A7 S2' S5' S6' T3 T4 T5 T6
      CP INV BK LK BS BP NSP EDS EDC EDA EDT AkS SkS AkP SkP PA8 FR CS LJ PC HPL PF MODE OKg FDR FK.
    pose proof INV as INV'. destruct INV' as ((MIX & STX & _ & RHX & LRX & _) & _).
    assert (IkS : In kS (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; right; left; reflexivity).
    assert (IkP : In kP (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; left; reflexivity).
    unfold GzOpenM.gz_fd_flags.
    assert (CSB : forall a, pa <= a < pa + Z.of_nat (cells_size (pcells gm pp J)) ->
                    GzCallP.gz_in_blks (LB ++ kP :: kS :: LBL) a).
    { intros a Ha. exists kS. split; [exact IkS| rewrite AkS, SkS; cbn [pcells cells_size csize] in Ha; lia]. }
    assert (PCB : forall a, pp <= a < pp + Z.of_nat (cells_size [CB (length path + 1) (zbytes (path ++ [0]))]) ->
                    GzCallP.gz_in_blks (LB ++ kP :: kS :: LBL) a).
    { intros a Ha. exists kP. split; [exact IkP| rewrite AkP, SkP; cbn [cells_size csize] in Ha; lia]. }
    destruct (gm_nonblock gm) eqn:NB, (gm_cloexec gm) eqn:CE.
    -  
      assert (GF : gm_flags gm = 2048 + 524288) by (unfold gm_flags; rewrite NB, CE; reflexivity).
      rewrite GF.
      eapply (zliftS_run_eq _ (fun hk => ZIface.sbind (ZHooksS.gh_fcntl hk fd GzOpenM.F_GETFL 0) (fun r1 =>
                ZIface.sbind (ZHooksS.gh_fcntl hk fd GzOpenM.F_SETFL (Z.lor r1 O_NONBLOCK)) (fun _ =>
                ZIface.sbind (ZHooksS.gh_fcntl hk fd GzOpenM.F_GETFD 0) (fun r3 =>
                ZIface.sbind (ZHooksS.gh_fcntl hk fd GzOpenM.F_SETFD (Z.lor r3 GzOpenM.FD_CLOEXEC)) (fun _ =>
                GzOpenM.gz_open_tail hk self pblk path gm fd)))))).
      { cbv beta. run_steps. reflexivity. }
      to_evtU. pcv. walk_until 572 572. zstep. apply evt_done.
      eapply (fcntl_call ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX
                (kP :: kS :: LBL) pa pp _ _ fd GzOpenM.F_GETFL 0);
        [exact CP| exact INV| exact EDS| exact EDC| exact EDA| exact EDT| rewrite unsigned_lit by lia; reflexivity|
         exact FR| exact CS| exact CSB| exact PC| exact PCB| exact FDR| zlit|
         intros s e; apply fcntl_get_arg; left; reflexivity| intros r; cbv beta; lf_auto| ].
      intros r1 e1 s1' m1 T0' T1' T2' A1' A2' A3' A4' A5' A6' A7' T3' T4' T5' T6' SF1 INV1 FR1 CS1 PC1.
      to_evtU. rpc. walk_until 588 588. zstep. apply evt_done.
      eapply (fcntl_call ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX _ m1 fcX FX
                (kP :: kS :: LBL) pa pp _ _ fd GzOpenM.F_SETFL (Z.lor r1 O_NONBLOCK));
        [exact CP| exact INV1| exact EDS| exact EDC| exact EDA| exact EDT| rewrite unsigned_lit by lia; reflexivity|
         exact FR1| exact CS1| exact CSB| exact PC1| exact PCB| exact FDR| zlit|
         intros s e; apply fcntl_set_arg; [left; reflexivity| apply setarg_word; zlit]| intros r; cbv beta; lf_auto| ].
      intros r2 e2 s2' m2 T0'' T1'' T2'' A1'' A2'' A3'' A4'' A5'' A6'' A7'' T3'' T4'' T5'' T6'' SF2 INV2 FR2 CS2 PC2.
      to_evtU. rpc. walk_until 608 608. zstep. apply evt_done.
      eapply (fcntl_call ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX _ m2 fcX FX
                (kP :: kS :: LBL) pa pp _ _ fd GzOpenM.F_GETFD 0);
        [exact CP| exact INV2| exact EDS| exact EDC| exact EDA| exact EDT| rewrite unsigned_lit by lia; reflexivity|
         exact FR2| exact CS2| exact CSB| exact PC2| exact PCB| exact FDR| zlit|
         intros s e; apply fcntl_get_arg; right; reflexivity| intros r; cbv beta; lf_auto| ].
      intros r3 e3 s3' m3 U0 U1 U2 B1 B2 B3 B4 B5 B6 B7 U3 U4 U5 U6 SF3 INV3 FR3 CS3 PC3.
      to_evtU. rpc. walk_until 624 624. zstep. apply evt_done.
      eapply (fcntl_call ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX _ m3 fcX FX
                (kP :: kS :: LBL) pa pp _ _ fd GzOpenM.F_SETFD (Z.lor r3 GzOpenM.FD_CLOEXEC));
        [exact CP| exact INV3| exact EDS| exact EDC| exact EDA| exact EDT| rewrite unsigned_lit by lia; reflexivity|
         exact FR3| exact CS3| exact CSB| exact PC3| exact PCB| exact FDR| zlit|
         intros s e; apply fcntl_set_arg; [right; reflexivity| apply setarg_word; zlit]| intros r; cbv beta; lf_auto| ].
      intros r4 e4 s4' m4 V0 V1 V2 W1 W2 W3 W4 W5 W6 W7 V3 V4 V5 V6 SF4 INV4 FR4 CS4 PC4.
      to_evtU. rpc. apply evt_done.
      eapply fd_tail;
        [exact CP| exact INV4| exact BK| exact LK| exact BS| exact BP| exact NSP| exact EDS| exact EDC| exact EDA|
         exact EDT| exact AkS| exact SkS| exact AkP| exact SkP| exact PA8| exact FR4| exact CS4| exact LJ| exact PC4|
         exact HPL| exact PF| exact MODE| exact OKg| exact FDR| exact FK].
    -  
      assert (GF : gm_flags gm = 2048) by (unfold gm_flags; rewrite NB, CE; reflexivity).
      rewrite GF.
      eapply (zliftS_run_eq _ (fun hk => ZIface.sbind (ZHooksS.gh_fcntl hk fd GzOpenM.F_GETFL 0) (fun r1 =>
                ZIface.sbind (ZHooksS.gh_fcntl hk fd GzOpenM.F_SETFL (Z.lor r1 O_NONBLOCK)) (fun _ =>
                GzOpenM.gz_open_tail hk self pblk path gm fd)))).
      { cbv beta. run_steps. reflexivity. }
      to_evtU. pcv. walk_until 572 572. zstep. apply evt_done.
      eapply (fcntl_call ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX
                (kP :: kS :: LBL) pa pp _ _ fd GzOpenM.F_GETFL 0);
        [exact CP| exact INV| exact EDS| exact EDC| exact EDA| exact EDT| rewrite unsigned_lit by lia; reflexivity|
         exact FR| exact CS| exact CSB| exact PC| exact PCB| exact FDR| zlit|
         intros s e; apply fcntl_get_arg; left; reflexivity| intros r; cbv beta; lf_auto| ].
      intros r1 e1 s1' m1 T0' T1' T2' A1' A2' A3' A4' A5' A6' A7' T3' T4' T5' T6' SF1 INV1 FR1 CS1 PC1.
      to_evtU. rpc. walk_until 588 588. zstep. apply evt_done.
      eapply (fcntl_call ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX _ m1 fcX FX
                (kP :: kS :: LBL) pa pp _ _ fd GzOpenM.F_SETFL (Z.lor r1 O_NONBLOCK));
        [exact CP| exact INV1| exact EDS| exact EDC| exact EDA| exact EDT| rewrite unsigned_lit by lia; reflexivity|
         exact FR1| exact CS1| exact CSB| exact PC1| exact PCB| exact FDR| zlit|
         intros s e; apply fcntl_set_arg; [left; reflexivity| apply setarg_word; zlit]| intros r; cbv beta; lf_auto| ].
      intros r2 e2 s2' m2 T0'' T1'' T2'' A1'' A2'' A3'' A4'' A5'' A6'' A7'' T3'' T4'' T5'' T6'' SF2 INV2 FR2 CS2 PC2.
       
      to_evtU. rpc. walk_until 628 628. apply evt_done.
      eapply fd_tail;
        [exact CP| exact INV2| exact BK| exact LK| exact BS| exact BP| exact NSP| exact EDS| exact EDC| exact EDA|
         exact EDT| exact AkS| exact SkS| exact AkP| exact SkP| exact PA8| exact FR2| exact CS2| exact LJ| exact PC2|
         exact HPL| exact PF| exact MODE| exact OKg| exact FDR| exact FK].
    -  
      assert (GF : gm_flags gm = 524288) by (unfold gm_flags; rewrite NB, CE; reflexivity).
      rewrite GF.
      eapply (zliftS_run_eq _ (fun hk => ZIface.sbind (ZHooksS.gh_fcntl hk fd GzOpenM.F_GETFD 0) (fun r3 =>
                ZIface.sbind (ZHooksS.gh_fcntl hk fd GzOpenM.F_SETFD (Z.lor r3 GzOpenM.FD_CLOEXEC)) (fun _ =>
                GzOpenM.gz_open_tail hk self pblk path gm fd)))).
      { cbv beta. run_steps. reflexivity. }
      to_evtU. pcv. walk_until 608 608. zstep. apply evt_done.
      eapply (fcntl_call ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX
                (kP :: kS :: LBL) pa pp _ _ fd GzOpenM.F_GETFD 0);
        [exact CP| exact INV| exact EDS| exact EDC| exact EDA| exact EDT| rewrite unsigned_lit by lia; reflexivity|
         exact FR| exact CS| exact CSB| exact PC| exact PCB| exact FDR| zlit|
         intros s e; apply fcntl_get_arg; right; reflexivity| intros r; cbv beta; lf_auto| ].
      intros r3 e3 s3' m3 U0 U1 U2 B1 B2 B3 B4 B5 B6 B7 U3 U4 U5 U6 SF3 INV3 FR3 CS3 PC3.
      to_evtU. rpc. walk_until 624 624. zstep. apply evt_done.
      eapply (fcntl_call ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX _ m3 fcX FX
                (kP :: kS :: LBL) pa pp _ _ fd GzOpenM.F_SETFD (Z.lor r3 GzOpenM.FD_CLOEXEC));
        [exact CP| exact INV3| exact EDS| exact EDC| exact EDA| exact EDT| rewrite unsigned_lit by lia; reflexivity|
         exact FR3| exact CS3| exact CSB| exact PC3| exact PCB| exact FDR| zlit|
         intros s e; apply fcntl_set_arg; [right; reflexivity| apply setarg_word; zlit]| intros r; cbv beta; lf_auto| ].
      intros r4 e4 s4' m4 V0 V1 V2 W1 W2 W3 W4 W5 W6 W7 V3 V4 V5 V6 SF4 INV4 FR4 CS4 PC4.
      to_evtU. rpc. apply evt_done.
      eapply fd_tail;
        [exact CP| exact INV4| exact BK| exact LK| exact BS| exact BP| exact NSP| exact EDS| exact EDC| exact EDA|
         exact EDT| exact AkS| exact SkS| exact AkP| exact SkP| exact PA8| exact FR4| exact CS4| exact LJ| exact PC4|
         exact HPL| exact PF| exact MODE| exact OKg| exact FDR| exact FK].
    -  
      assert (GF : gm_flags gm = 0) by (unfold gm_flags; rewrite NB, CE; reflexivity).
      rewrite GF.
      eapply (zliftS_run_eq _ (fun hk => GzOpenM.gz_open_tail hk self pblk path gm fd)); [reflexivity|].
      to_evtU. pcv. walk_until 628 628. apply evt_done.
      eapply fd_tail;
        [exact CP| exact INV| exact BK| exact LK| exact BS| exact BP| exact NSP| exact EDS| exact EDC| exact EDA|
         exact EDT| exact AkS| exact SkS| exact AkP| exact SkP| exact PA8| exact FR| exact CS| exact LJ| exact PC|
         exact HPL| exact PF| exact MODE| exact OKg| exact FDR| exact FK].
  Qed.

  

  Lemma tbl2 : forall (d d1 d2 : DS) (LBL : list block) (kS kP : block) (pblk : N) (n : Z),
    Forall (fun y => Z.of_N (fst y) < DState.d_alloc_n d) (DState.d_blocks d) -> 0 <= DState.d_alloc_n d ->
    DState.d_blocks d1 = (Z.to_N (DState.d_alloc_n d), (blk_id kS, 248)) :: DState.d_blocks d ->
    DState.d_blocks d2 = (pblk, (blk_id kP, n)) :: DState.d_blocks d1 -> pblk = Z.to_N (DState.d_alloc_n d + 1) ->
    lbl_relS (DState.d_blocks d1) (kS :: LBL) -> lbl_relS (DState.d_blocks d2) (kP :: kS :: LBL) ->
    List.NoDup (map blk_id (kP :: kS :: LBL)) ->
    GzCallP.gz_bkeep d d2 LBL (fun _ => False) /\ GzCallP.gz_lkeep bmapS d d2 LBL (kP :: kS :: LBL) /\
    bmapS (DState.d_blocks d2) (kP :: kS :: LBL) (Z.to_N (DState.d_alloc_n d)) = Some kS /\
    bmapS (DState.d_blocks d2) (kP :: kS :: LBL) pblk = Some kP /\ Z.to_N (DState.d_alloc_n d) <> pblk /\
    ZHooksD.blk_lookup pblk (DState.d_blocks d2) <> None /\
    ZHooksD.blk_lookup (Z.to_N (DState.d_alloc_n d)) (DState.d_blocks d2) <> None /\
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e) /\
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> x <> pblk).
  Proof.
    intros d d1 d2 LBL kS kP pblk n HF HN E1 E2 EP LR1 LR2 ND.
    set (self := Z.to_N (DState.d_alloc_n d)).
    assert (HF1 : Forall (fun y => Z.of_N (fst y) < DState.d_alloc_n d + 1) (DState.d_blocks d))
      by (rewrite Forall_forall in HF |- *; intros y Hy; specialize (HF y Hy); cbv beta in HF |- *; lia).
    assert (NSP : self <> pblk) by (unfold self; rewrite EP; intros E; apply Z2N.inj in E; lia).
    assert (NPB : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> x <> pblk)
      by (intros x e Hx; rewrite EP; exact (fresh_id _ _ _ _ HF1 ltac:(lia) Hx)).
    assert (KX : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                   ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e).
    { intros x e Hx. pose proof (fresh_id _ _ _ _ HF HN Hx) as N0.
      rewrite E2, (blk_lookup_cons_ne _ _ _ _ (NPB x e Hx)), E1, (blk_lookup_cons_ne _ _ _ _ N0). exact Hx. }
    assert (BH1 : bmapS (DState.d_blocks d1) (kS :: LBL) self = Some kS) by (rewrite E1; apply GZ_BMAP_HEAD0).
    assert (LS1 : ZHooksD.blk_lookup self (DState.d_blocks d2) = ZHooksD.blk_lookup self (DState.d_blocks d1))
      by (rewrite E2; exact (blk_lookup_cons_ne _ _ _ _ NSP)).
    split; [intros x e Hx; left; exact (KX x e Hx)|].
    split; [intros x e k _ _ Hb; right; right; exact (BMAP_IN0 _ _ _ _ Hb)|].
    split; [apply (GZ_BMAP_KEEP0 _ _ _ _ self kS LR1 LR2 ND BH1 LS1); right; left; reflexivity|].
    split; [rewrite E2; apply GZ_BMAP_HEAD0|].
    split; [exact NSP|].
    split; [rewrite E2; cbn; rewrite N.eqb_refl; discriminate|].
    split; [rewrite LS1, E1; cbn; rewrite N.eqb_refl; discriminate|].
    split; [exact KX| exact NPB].
  Qed.

  

  Lemma copy_disp : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (fcX : bv 32) (FX : bvmap 5 word) (kS kP : block) (self pblk : N)
      (pa pp : Z) (path : list Z) (gm : gzmode) (fd : Z) (J : list byte)
      (RA T0 T1 T2 S1' A0 A1 A2 A3 A4 A5 A6 A7 S2' S6' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX (kP :: kS :: LBL) fcX B ->
    GzCallP.gz_bkeep d dX LBL (fun _ => False) -> GzCallP.gz_lkeep bmapS d dX LBL (kP :: kS :: LBL) ->
    bmapS (DState.d_blocks dX) (kP :: kS :: LBL) self = Some kS ->
    bmapS (DState.d_blocks dX) (kP :: kS :: LBL) pblk = Some kP -> self <> pblk ->
    ZHooksD.blk_lookup pblk (DState.d_blocks dX) <> None -> ZHooksD.blk_lookup self (DState.d_blocks dX) <> None ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> ZHooksD.blk_lookup x (DState.d_blocks dX) = Some e) ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> x <> pblk) -> self = Z.to_N (DState.d_alloc_n d) ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pp -> blk_size kP = Z.of_nat (length path) + 1 ->
    pa mod 8 = 0 ->
    rw_cells psegsUS mX (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsUS mX pa (pcells gm pp J) -> length J = 248%nat ->
    rw_cells psegsUS mX pp [CB (length path + 1) (zbytes (path ++ [0]))] ->
    Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX -> Forall (fun c => 0 < c < 256) path ->
    (gm_mode gm = GZ_WRITE \/ gm_mode gm = GZ_READ \/ gm_mode gm = GZ_APPEND) -> scan_ok gm ->
    - 2^31 <= fd < 2^31 ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get FX k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => if fd =? -1
                                then ZIface.sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM) (fun fd' =>
                                       if fd' =? -1
                                       then ZIface.sbind (ZHooksS.gh_free hk pblk) (fun _ =>
                                              ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None))
                                       else GzOpenM.gz_open_tail hk self pblk path gm fd')
                                else ZIface.sbind (GzOpenM.gz_fd_flags hk gm fd)
                                       (fun _ => GzOpenM.gz_open_tail hk self pblk path gm fd)) dX)
      stX
      (GzOpenSU.gz_open_postU psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp T0 T1 T2 (Z_to_bv 64 fd) S1' A0 A1 A2 A3 A4 A5 A6 A7
               S2' (Z_to_bv 64 (gm_flags gm)) (Z_to_bv 64 pa) (Z_to_bv 64 (oflag_base gm)) S6' s7 s8 s9 s10 s11
               T3 T4 T5 T6)
          FX (Z_to_bv 64 (AddrUS.f_gz_open + 540)) fcX None mX (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX kS kP self pblk
      pa pp path gm fd J RA T0 T1 T2 S1' A0 A1 A2 A3 A4 A5 A6 A7 S2' S6' T3 T4 T5 T6
      CP INV BK LK BS BP NSP LP LSf KX0 NPB ESELF EDS EDC EDA EDT AkS SkS AkP SkP PA8 FR CS LJ PC HPL PF MODE OKg FDR FK.
    assert (MODEh : opq (gm_mode gm = GZ_WRITE \/ gm_mode gm = GZ_READ \/ gm_mode gm = GZ_APPEND)) by exact MODE.
    assert (NSPh : opq (self <> pblk)) by exact NSP.
    clear MODE NSP.
    destruct (Z.eqb_spec fd (-1)) as [EF|EF].
    - subst fd.
      to_evtU. pcv.
       
      walk_until 656 656. apply evt_done.
      eapply (open_m1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX kS kP
                self pblk pa pp path gm J);
        [exact CP| exact INV| exact BK| exact LK| exact BS| exact BP| exact NSPh| exact LP| exact LSf| exact KX0|
         exact NPB| exact ESELF| exact EDS| exact EDC| exact EDA| exact EDT| exact AkS| exact SkS| exact AkP| exact SkP|
         exact PA8| exact FR| exact CS| exact LJ| exact PC| exact HPL| exact PF| exact MODEh| exact OKg| exact FK].
    - to_evtU. pcv.
       
      zstep. zstep. rewrite (bv_eqb_fd fd FDR EF). if_lit. apply evt_done.
      eapply (open_fd ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX kS kP
                self pblk pa pp path gm fd J);
        [exact CP| exact INV| exact BK| exact LK| exact BS| exact BP| exact NSPh| exact EDS| exact EDC| exact EDA|
         exact EDT| exact AkS| exact SkS| exact AkP| exact SkP| exact PA8| exact FR| exact CS| exact LJ| exact PC|
         exact HPL| exact PF| exact MODEh| exact OKg| exact FDR| exact FK].
  Qed.

   
  Lemma fresh_apart1 : forall (st : PState) (LB LBL : list block) (mm : mem) (k k2 : block) (a : Z),
    RHEAP st (LB ++ k :: k2 :: LBL) mm -> blk_addr k <= a < blk_addr k + blk_size k ->
    GzCallP.gz_in_blks (k :: k2 :: LBL) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a.
  Proof using GZ_RHEAP_DISJ GZ_RHEAP_NODUP.
    intros st LB LBL mm k k2 a RH Ha. destruct (fresh_apart st LB (k2 :: LBL) mm k a RH Ha) as [H1 H2].
    split; [exact H1|]. intros (k' & Hk' & Ha'). apply H2. exists k'. split; [| exact Ha'].
    apply in_app_or in Hk'. apply in_or_app. destruct Hk' as [H'|H']; [left; exact H'| right; right; exact H'].
  Qed.

  

  Hypothesis GZ_RHEAP_SSP0 : GzSspLawU.GZ_RHEAP_SSPU RHEAP.
  Hypothesis GZ_RHEAP_IMG0 : GzRheapApart.GZ_RHEAP_IMG AddrUS.img_lo AddrUS.img_hi RHEAP.
  Hypothesis HDSNP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_snprintf.SNP_DEPTH + 64 <= GZOPEN_STACK_S.

  

  Lemma copy_glue : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (fcX : bv 32) (FX : bvmap 5 word) (kS kP bp : block) (self pblk : N)
      (pa pp : Z) (path : list Z) (gm : gzmode) (fd : Z) (P0 : word) (junkP q0 q1 q2 q3 q4 q5 q6 : list byte)
      (RA T0 T1 T2 A1 A2 A3 A4 A5 A6 A7 S6' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX (kP :: kS :: LBL) fcX B ->
    GzCallP.gz_bkeep d dX LBL (fun _ => False) -> GzCallP.gz_lkeep bmapS d dX LBL (kP :: kS :: LBL) ->
    bmapS (DState.d_blocks dX) (kP :: kS :: LBL) self = Some kS ->
    bmapS (DState.d_blocks dX) (kP :: kS :: LBL) pblk = Some kP -> self <> pblk ->
    ZHooksD.blk_lookup pblk (DState.d_blocks dX) <> None -> ZHooksD.blk_lookup self (DState.d_blocks dX) <> None ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> ZHooksD.blk_lookup x (DState.d_blocks dX) = Some e) ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> x <> pblk) -> self = Z.to_N (DState.d_alloc_n d) ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    blk_addr kS = pa -> blk_size kS = 248 -> blk_addr kP = pp -> blk_size kP = Z.of_nat (length path) + 1 ->
    pa mod 8 = 0 ->
    rw_cells psegsUS mX (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsUS mX pa (scells gm q0 q1 q2 q3 q4 q5 q6) ->
    rw_cells psegsUS mX pp [CB (Z.to_nat (Z.of_nat (length path) + 1)) junkP] ->
    GzOpenS.kept AddrUS.d_fabsent sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned P0) path ->
    bytes_at psegsUS m (bv_unsigned P0) (zbytes (path ++ [0])) ->
    In bp (LB ++ LBL) -> blk_addr bp <= bv_unsigned P0 ->
    bv_unsigned P0 + Z.of_nat (length path) + 1 <= blk_addr bp + blk_size bp ->
    Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX -> Forall (fun c => 0 < c < 256) path ->
    (gm_mode gm = GZ_WRITE \/ gm_mode gm = GZ_READ \/ gm_mode gm = GZ_APPEND) -> scan_ok gm ->
    - 2^31 <= fd < 2^31 ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get FX k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => if fd =? -1
                                then ZIface.sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM) (fun fd' =>
                                       if fd' =? -1
                                       then ZIface.sbind (ZHooksS.gh_free hk pblk) (fun _ =>
                                              ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None))
                                       else GzOpenM.gz_open_tail hk self pblk path gm fd')
                                else ZIface.sbind (GzOpenM.gz_fd_flags hk gm fd)
                                       (fun _ => GzOpenM.gz_open_tail hk self pblk path gm fd)) dX)
      stX
      (GzOpenSU.gz_open_postU psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp T0 T1 T2 (Z_to_bv 64 fd) P0 (Z_to_bv 64 pp) A1 A2 A3 A4 A5
               A6 A7 (Z_to_bv 64 (Z.of_nat (length path) + 1)) (Z_to_bv 64 (gm_flags gm)) (Z_to_bv 64 pa)
               (Z_to_bv 64 (oflag_base gm)) S6' s7 s8 s9 s10 s11 T3 T4 T5 T6)
          FX (Z_to_bv 64 (AddrUS.f_gz_open + 512)) fcX None mX (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX kS kP bp self pblk
      pa pp path gm fd P0 junkP q0 q1 q2 q3 q4 q5 q6 RA T0 T1 T2 A1 A2 A3 A4 A5 A6 A7 S6' T3 T4 T5 T6
      CP INV BK LK BS BP NSP LP LSf KX0 NPB ESELF EDS EDC EDA EDT AkS SkS AkP SkP PA8 FR CS CSP HPK PB Ibp Hbp0 Hbp1
      HPL PF MODE OKg FDR FK.
    assert (MODEh : opq (gm_mode gm = GZ_WRITE \/ gm_mode gm = GZ_READ \/ gm_mode gm = GZ_APPEND)) by exact MODE.
    assert (NSPh : opq (self <> pblk)) by exact NSP.
    clear MODE NSP.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    clear HSAP.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof INV as INV'. destruct INV' as ((MIX & STX & _ & RHX & LRX & _) & _).
    assert (IkS : In kS (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; right; left; reflexivity).
    assert (IkP : In kP (LB ++ kP :: kS :: LBL)) by (apply in_or_app; right; left; reflexivity).
    assert (Ibp' : In bp (LB ++ kP :: kS :: LBL)).
    { apply in_app_or in Ibp. apply in_or_app. destruct Ibp as [H|H]; [left; exact H| right; right; right; exact H]. }
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkS) as (PS0 & _ & PSB). rewrite AkS, SkS in PSB. rewrite AkS in PS0.
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkP) as (PP0 & _ & PPB). rewrite AkP, SkP in PPB. rewrite AkP in PP0.
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX Ibp') as (_ & _ & PBB).
    pose proof (GZ_RHEAP_POS0 _ _ _ _ RHX IkP) as PPP. rewrite AkP in PPP.
    pose proof (GZ_RHEAP_POS0 _ _ _ _ RHX Ibp') as PBP.
    pose proof (GZ_AL16 _ _ _ _ RHX IkP) as PP16. rewrite AkP in PP16.
    assert (PP8 : pp mod 8 = 0) by (clear - PP16; Z.div_mod_to_equations; lia).
    assert (NEID : blk_id kP <> blk_id kS).
    { intros E. pose proof (GZ_RHEAP_NODUP _ _ _ RHX) as ND. rewrite map_app in ND. apply nodup_app_r' in ND.
      cbn [map] in ND. inversion ND as [|x l NI _]. apply NI. rewrite E. left. reflexivity. }
    assert (AP : pp + Z.of_nat (length path) + 1 <= pa \/ pa + 248 <= pp).
    { destruct (GZ_RHEAP_DISJ _ _ _ kP kS RHX IkP IkS NEID) as [H|H]; rewrite ?AkP, ?SkP, ?AkS, ?SkS in H; lia. }
    assert (NEbp : blk_id bp <> blk_id kP).
    { intros E. pose proof (GZ_RHEAP_NODUP _ _ _ RHX) as ND. rewrite map_app in ND. cbn [map] in ND.
      apply NoDup_remove_2 in ND. apply ND. rewrite <- E. apply in_app_or in Ibp.
      destruct Ibp as [H|H]; apply in_or_app; [left| right; right]; apply in_map; exact H. }
    pose proof CS as CSW. destruct CSW as [[Hwf _] _]. unfold scells in Hwf. cbn [cells_wf cell_wf] in Hwf.
    destruct Hwf as (W0 & _ & W1 & _ & W2 & _ & W3 & _ & _ & W4 & _ & W5 & _ & W6 & _).
    unfold scells in CS.
    pose proof (munch_refl [(pa, pa + 248)] mX) as MUW.
    pose proof (wmono_refl psegsUS mX) as WMW.
    pose proof MIX as MIW.
    to_evtU. pcv.
     
    zstep. zstep. br_f BPZ.
     
    zstep. zstep. zstep. zstep. zstep.
    match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => set (m8 := mm) in * end.
    clear BPZ NEID.
     
    destruct (scs_pcells _ _ _ _ _ _ _ _ _ _ _ W0 W1 W2 W3 W4 W5 W6 CS) as (J & LJ & CSJ).
    clear CS W0 W1 W2 W3 W4 W5 W6.
    assert (BLW0 : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HRH Hk)))).
    pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV HTP HATOP ltac:(lia)
                  ltac:(lia) BLW0
                  (fun a Ha => fresh_apart2 _ _ _ _ _ _ a RHX ltac:(rewrite AkS, SkS; cbv beta in Ha; exact Ha))
                  (fun x Hx => munch1w _ _ _ _ x MUW ltac:(cbv beta in Hx; lia)) WMW MIW) as INV8.
    clear MUW WMW.
     
    pose proof (kept_bytes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV8 (fun x _ H => H) HPK PB) as PB8.
    pose proof INV8 as INV8'. destruct INV8' as ((MI8 & ST8 & _ & RH8 & _) & (FRM8 & _) & _).
    destruct (GZ_RD8 stX _ _ bp (bv_unsigned P0 + Z.of_nat (length path) + 1) RH8 Ibp' ltac:(lia))
      as (slk & SB & SL1 & SL2).
    assert (ARG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.ArgsOkD.arg_okd pp (Z.of_nat (length path) + 1) m8 lo (bv_unsigned sp + -64) P0
                    (Printf_model.PA_s path)).
    { cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.ArgsOkD.arg_okd]. exists slk. unfold Prelim.zlength.
      split.
      { replace (F_fmt_fp_lib.zb path ++ Z_to_bv 8 0 :: slk) with (zbytes (path ++ [0]) ++ slk)
          by (unfold zbytes, F_fmt_fp_lib.zb; rewrite map_app, <- app_assoc; reflexivity).
        apply Mem.bytes_at_app. split; [exact PB8|].
        unfold zbytes. rewrite length_map, length_app. cbn [length].
        replace (bv_unsigned P0 + Z.of_nat (length path + 1)) with (bv_unsigned P0 + Z.of_nat (length path) + 1) by lia.
        exact SB. }
      split; [exact PF|].
      split; [pose proof (roundup8_mono _ _ Hbp1); lia|].
      split; [lia|]. split; [left; lia|]. split; [lia|].
      destruct (GZ_RHEAP_DISJ _ _ _ bp kP RHX Ibp' IkP NEbp) as [H|H]; rewrite ?AkP, ?SkP in H.
      - left. pose proof (roundup8_le _ _ H PP8). lia.
      - right. lia. }
    destruct (GZ_RHEAP_SSP0 _ _ _ RH8) as [canary SSP8].
    destruct (Frame.stk_split psegsUS m8 lo (bv_unsigned sp + -64) (bv_unsigned sp) ST8 ltac:(lia)) as [STK8 _].
    assert (FS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.fmt_static AddrUS.a_gz_open_2 [37; 115; 0] = true) by (vm_compute; reflexivity).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.fmt_static_facts m8 _ _ FS MI8) as (BY & HF & P1 & HAF0 & HAF).
    unfold GzPathS.GZ_PATH_MAX in HPL.
    destruct (go_pieces1 path ltac:(unfold Prelim.zlength; lia)) as (r0 & PP & ER). subst r0.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64)
      by (rewrite unsigned_lit by lia; reflexivity).
     
    epose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_snprintf3L.snprintf3L_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FX fcX m8 pp
                   (Z.of_nat (length path) + 1) AddrUS.a_gz_open_2 junkP [37; 115; 0] [] [Printf_model.PA_s path]
                   [[]; []; path] (Prelim.zlength path) lo canary) as SNP.
    cbv zeta in SNP.
    eapply evt_mono.
    { apply SNP; clear SNP; rewrite ?USP.
      - reflexivity.
      - reflexivity.
      - apply bv_eq. vm_compute. reflexivity.
      - exact CSP.
      - exact BY.
      - exact HF.
      - exact P1.
      - cbn [u64s]. apply bytes_at_nil. lia.
      - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.ArgsOkD.args_okd app]. split; [exact ARG| exact I].
      - exact PP.
      - vm_compute. reflexivity.
      - exact STK8.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_snprintf.SNP_DEPTH in *. lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.GLOBALS_TOP. lia.
      - exact SSP8.
      - exact MI8.
      - exact FRM8.
      - exact HAF0.
      - exact HAF.
      - lia.
      - pose proof (GZ_RHEAP_IMG0 _ _ _ _ RH8 IkP) as KPI. rewrite AkP, SkP in KPI.
        destruct KPI as [KPI|KPI]; [right; split; [exact PPP| lia]| left; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.GLOBALS_TOP; lia].
      - lia.
      - lia. }
    intros ms9 SP9. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_snprintf.snprintf_post in SP9. cbv zeta in SP9.
    destruct SP9 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & Ft & fc9 & junk9 & m9 &
                     EMS9 & MU9 & WM9 & MI9 & FRM9 & FREG9 & ST9 & SSP9 & CELLS9).
    subst ms9. rewrite USP in MU9, ST9.
    cbv beta. rpc.
     
    pose proof (DrvAgree.magree_of_munch psegsUS _ _ _ MU9 WM9) as MA9.
    assert (FR9 : rw_cells psegsUS m9 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (DrvAgree.rw_cells_magree psegsUS _ _ _ _ _ MA9 FR). cbn [cells_size csize]. intros a Ha.
      cbn [Frame.outside]. repeat split; try exact I; lia. }
    assert (CS9 : rw_cells psegsUS m9 pa (pcells gm pp J)).
    { apply (DrvAgree.rw_cells_magree psegsUS _ _ _ _ _ MA9 CSJ). cbn [pcells cells_size csize]. intros a Ha.
      cbn [Frame.outside]. repeat split; try exact I; lia. }
    assert (PC9 : rw_cells psegsUS m9 pp [CB (length path + 1) (zbytes (path ++ [0]))]).
    { apply (snp_pcells m9 pp path (concat [[]; []; path]) (Z.of_nat (length path) + 1) junk9);
        [cbn; apply app_nil_r| reflexivity| exact CELLS9]. }
     
    assert (STF : stk psegsUS m9 (bv_unsigned sp + -64) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m9 _ _ FR9) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp + -64 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))) with (bv_unsigned sp)
        in SK by lia. exact SK. }
    pose proof (Frame.stk_merge psegsUS _ _ _ _ ST9 STF ltac:(lia)) as ST9F.
    assert (EQ9 : forall x : word, ~ (fun a => pp <= a < pp + (Z.of_nat (length path) + 1)) (bv_unsigned x) ->
                    ~ (lo <= bv_unsigned x < bv_unsigned sp - 64) -> m9 x = m8 x).
    { intros x H1 H2. cbv beta in H1. apply MU9. cbn [Frame.outside]. repeat split; try lia; try exact I. }
    pose proof (cpost_pcall _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pp <= a < pp + (Z.of_nat (length path) + 1)) fc9 INV8
                  HTP HATOP ltac:(lia) ltac:(lia) ltac:(lia) BLW0
                  (fun a Ha => fresh_apart1 _ _ _ _ _ _ a RH8 ltac:(rewrite AkP, SkP; cbv beta in Ha; exact Ha))
                  EQ9 WM9 MI9 ST9F FRM9) as INV9.
    eapply (copy_disp ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX m9 fc9 Ft kS kP
              self pblk pa pp path gm fd J);
      [exact CP| exact INV9| exact BK| exact LK| exact BS| exact BP| exact NSPh| exact LP| exact LSf| exact KX0|
       exact NPB| exact ESELF| exact EDS| exact EDC| exact EDA| exact EDT| exact AkS| exact SkS| exact AkP| exact SkP|
       exact PA8| exact FR9| exact CS9| exact LJ| exact PC9| exact HPL| exact PF| exact MODEh| exact OKg| exact FDR|
       intros k Hk; rewrite (FREG9 k Hk); exact (FK k Hk)].
  Qed.

  

  Lemma pmalloc : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z)
      (st1 : PState) (d1 : DS) (m6 : mem) (fc1 : bv 32) (F1 : bvmap 5 word) (kS bp : block) (pa : Z)
      (path : list Z) (gm : gzmode) (fd : Z) (P0 : word) (q0 q1 q2 q3 q4 q5 q6 : list byte)
      (T0 T1 T2 A1' A2' A3' A4' A5' A6' A7' S6' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m st1 d1 m6 (kS :: LBL) fc1 B ->
    DState.d_blocks d1 = (Z.to_N (DState.d_alloc_n d), (blk_id kS, 248)) :: DState.d_blocks d ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d1 = DState.d_alloc_n d + 1 ->
    blk_addr kS = pa -> blk_size kS = 248 -> pa mod 8 = 0 ->
    rw_cells psegsUS m6 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsUS m6 pa (scells gm q0 q1 q2 q3 q4 q5 q6) ->
    GzOpenS.kept AddrUS.d_fabsent sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned P0) path ->
    bytes_at psegsUS m (bv_unsigned P0) (zbytes (path ++ [0])) ->
    In bp (LB ++ LBL) -> blk_addr bp <= bv_unsigned P0 ->
    bv_unsigned P0 + Z.of_nat (length path) + 1 <= blk_addr bp + blk_size bp ->
    Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX -> Forall (fun c => 0 < c < 256) path ->
    (gm_mode gm = GZ_WRITE \/ gm_mode gm = GZ_READ \/ gm_mode gm = GZ_APPEND) -> scan_ok gm ->
    - 2^31 <= fd < 2^31 ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get F1 k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (ZHooksS.gh_malloc hk (Z.of_nat (length path) + 1)) (fun r2 =>
                        match r2 with
                        | Some (pblk, _) =>
                            if fd =? -1
                            then ZIface.sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM) (fun fd' =>
                                   if fd' =? -1
                                   then ZIface.sbind (ZHooksS.gh_free hk pblk) (fun _ =>
                                          ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))))
                                            (fun _ => ZIface.sret None))
                                   else GzOpenM.gz_open_tail hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))) pblk path gm fd')
                            else ZIface.sbind (GzOpenM.gz_fd_flags hk gm fd)
                                   (fun _ => GzOpenM.gz_open_tail hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))) pblk path gm fd)
                        | None => ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))))
                                    (fun _ => ZIface.sret None)
                        end)) d1)
      st1
      (GzOpenSU.gz_open_postU psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR (Z_to_bv 64 (AddrUS.f_gz_open + 512)) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp T0 T1 T2 (Z_to_bv 64 fd) P0
               (Z_to_bv 64 (Z.of_nat (length path) + 1)) A1' A2' A3' A4' A5' A6' A7'
               (Z_to_bv 64 (Z.of_nat (length path) + 1)) (Z_to_bv 64 (gm_flags gm)) (Z_to_bv 64 pa)
               (Z_to_bv 64 (oflag_base gm)) S6' s7 s8 s9 s10 s11 T3 T4 T5 T6)
          F1 (Z_to_bv 64 AddrUS.f_tramp_malloc) fc1 None m6 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B st1 d1 m6 fc1 F1 kS bp pa path gm fd P0
      q0 q1 q2 q3 q4 q5 q6 T0 T1 T2 A1' A2' A3' A4' A5' A6' A7' S6' T3 T4 T5 T6
      CP INV6 EDB1 EDS1 EDC1 A1 AkS SkS PS8 FR6 CS6 HPK PB Ibp Hbp0 Hbp1 HPL PF MODE OKg HFS FR1.
    assert (MODEh : opq (gm_mode gm = GZ_WRITE \/ gm_mode gm = GZ_READ \/ gm_mode gm = GZ_APPEND)) by exact MODE.
    clear MODE.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    clear HSAP.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    assert (USP : bv_unsigned sp + -64 = bv_unsigned sp - 64) by lia.
    assert (DP64 : 64 <= GZOPEN_STACK_S) by lia.
    assert (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 64)) = bv_unsigned sp - 64)
      by (rewrite unsigned_lit by lia; reflexivity).
    assert (IkS : In kS (LB ++ kS :: LBL)) by (apply in_or_app; right; left; reflexivity).
    assert (BLW0 : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HRH Hk)))).
    pose proof INV6 as INV6'. destruct INV6' as ((MI6' & ST6 & _ & RH6 & LR6 & _) & _).
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RH6 IkS) as (PS0 & _ & PSB). rewrite AkS, SkS in PSB. rewrite AkS in PS0.
    destruct (Frame.stk_split psegsUS m6 lo (bv_unsigned sp - 64) (bv_unsigned sp) ST6 ltac:(lia)) as [STK6 _].
    assert (CPM2 : forall ra2 : word, bv_unsigned ra2 mod 2 = 0 ->
              cpre TMALLOC_STACK_SU 1 m6 st1 d1 LB (kS :: LBL) ra2 (Z_to_bv 64 (bv_unsigned sp - 64)) tp fc1 lo B).
    { intros ra2 R2.
      eapply (pre_k TMALLOC_STACK_SU 1 m st d LB LBL ra ra2 sp tp fc lo B _ st1 d1 m6 (kS :: LBL) fc1);
        [exact (proj1 HDM)| exact (proj2 HDM)| exact CP| exact INV6| intros a []| exact EDS1| exact EDC1| clear - A1; lia|
         clear - A1 HAT; unfold GzOpenS.GZOPEN_TICKS in HAT; lia| exact STK6| exact R2]. }
    assert (EDA1 : DState.d_alloc_n d <= DState.d_alloc_n d1) by (clear - A1; lia).
    assert (EDT1 : DState.d_alloc_n d1 + 0 < 2^31) by (unfold GzOpenS.GZOPEN_TICKS in HAT; clear - HAT A1; lia).
    unfold GzPathS.GZ_PATH_MAX in HPL.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.aef_bit (DState.d_sched32 d1)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.sched_ext (DState.d_cfg d1))
                (DState.d_alloc_n d1)) eqn:DEN2.
    -  
      destruct (lf_k2 (Z.to_N (DState.d_alloc_n d)) path fd gm None
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32 (DState.d_alloc_n d1 + 1))
                  (DState.d_sched32 d1) (DState.d_cfg d1) (DslZlibS.zt_sys (DState.d_t d1)) DslZlibS.ENOMEM)
        as (a3r & g3r & _ & L3).
      eapply zseq.
      { exact (run_malloc_deny _ (ZHooksS.gs0 d1) DEN2). }
      { exact L3. }
      { eapply HMALLOC with (LB := LB) (LBL := kS :: LBL) (lo := lo) (B := B).
        - rewrite unsigned_lit by lia. reflexivity.
        - lia.
        - rewrite USP. apply CPM2. rewrite unsigned_lit by lia. reflexivity. }
      intros d2 st2 ms2 ((t0d & t1d & t2d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d
                           & F2 & fc2 & m7 & LBL2 & pa2 & E7 & CP7 & MR7) & FR7').
      subst ms2. cbn in FR7'. cbn [GzMallocCalleeS.malloc_res] in MR7. destruct MR7 as (-> & -> & ED2).
      match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
        replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      rewrite USP in CP7, FR6.
       
      assert (FR7 : rw_cells psegsUS m7 (bv_unsigned sp - 64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP7 USP'); [| exact FR6]. intros a Ha. cbn [cells_size csize] in Ha.
        split; [intros []| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP a ltac:(lia))]. }
      pose proof CS6 as CS7.
      apply (keep_blk st1 LB (kS :: LBL) _ _ _ _ m6 _ _ m7 _ _ B pa _ CP7 RH6 HTP) in CS7.
      2:{ intros a Ha. cbn [scells cells_size csize] in Ha. split; [| intros []].
          exists kS. split; [exact IkS| rewrite AkS, SkS; lia]. }
      assert (STK7 : stk psegsUS m7 (bv_unsigned sp - 64) (bv_unsigned sp)).
      { pose proof (Frame.stk_of_rw_cells psegsUS m7 _ _ FR7) as SK. cbn [cells_size csize] in SK.
        replace (bv_unsigned sp - 64 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))) with (bv_unsigned sp)
          in SK by lia. exact SK. }
      assert (A2 : DState.d_alloc_n d2 = DState.d_alloc_n d1 + 1).
      { subst d2. cbn. apply m32_small. unfold GzOpenS.GZOPEN_TICKS in HAT. clear - HAT A1 HAN. lia. }
      pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP INV6 (fun a H => False_ind _ H)
                    (fun i _ H => H) EDS1 EDC1 EDA1 EDT1 CP7 STK7) as INV7.
      pose proof CP7 as CP7'. destruct CP7' as ((MI7 & _) & _).
      rewrite <- USP in FR7.
      clear CS6 FR6.
      pose proof (munch_refl [(pa, pa + 248)] m7) as MU8.
      pose proof (wmono_refl psegsUS m7) as WM8.
      unfold scells in CS7.
      to_evtU.
       
      zstep. walk_until 644 644.
      pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV7 HTP HATOP ltac:(lia)
                    ltac:(lia) BLW0 (fun a Ha => fresh_apart _ _ _ _ _ a RH6 ltac:(rewrite AkS, SkS; cbv beta in Ha; exact Ha))
                    (fun x Hx => munch1w _ _ _ _ x MU8 ltac:(cbv beta in Hx; lia)) WM8 MI7) as INV8.
      pose proof (cpost_weaken _ _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ INV8
                    (fun a H => match H with or_introl h => h | or_intror h => h end)) as INV8w.
      assert (EDA2 : DState.d_alloc_n d <= DState.d_alloc_n d2) by (clear - A1 A2; lia).
      assert (EDT2 : DState.d_alloc_n d2 < 2^31) by (unfold GzOpenS.GZOPEN_TICKS in HAT; clear - HAT A1 A2; lia).
      assert (DB2 : DState.d_blocks d2 = DState.d_blocks d1) by (rewrite ED2; reflexivity).
      assert (EDS2 : DState.d_sched32 d2 = DState.d_sched32 d) by (rewrite ED2; exact EDS1).
      assert (EDC2 : DState.d_cfg d2 = DState.d_cfg d) by (rewrite ED2; exact EDC1).
      apply evt_done. rewrite FR7'.
      eapply (free_tail_g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B st2 d2 _ fc2 F1
                (kS :: LBL) kS pa).
      all: first [exact CP| exact INV8w| exact EDS2| exact EDC2| exact EDA2| exact EDT2| exact AkS| exact SkS| exact FR7|
                  exact FR1| idtac].
      + rewrite DB2, EDB1. apply GZ_BMAP_HEAD0.
      + rewrite DB2, EDB1. cbn. rewrite N.eqb_refl. discriminate.
      + left. reflexivity.
      + intros x e Hx. pose proof (fresh_id _ _ _ _ (proj1 HIDS) HAN Hx) as Nx.
        rewrite DB2, EDB1, (blk_lookup_cons_ne _ _ _ _ Nx). exact Hx.
      + intros x k Hb. right. exact (BMAP_IN0 _ _ _ _ Hb).
      + intros a Ha. destruct (fresh_apart _ _ _ _ _ a RH6 ltac:(rewrite AkS, SkS; exact Ha)) as [(k' & Hk' & Ha') Hn].
        split; [exists k'; split; [apply in_or_app; right; exact Hk'| exact Ha']| exact Hn].
    -  
      destruct (lf_k2 (Z.to_N (DState.d_alloc_n d)) path fd gm
                  (Some (Z.to_N (DState.d_alloc_n d1), ZHooksD.G0 (DState.d_alloc_n d1)))
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32 (DState.d_alloc_n d1 + 1))
                  (DState.d_sched32 d1) (DState.d_cfg d1) (DslZlibS.zt_sys (DState.d_t d1))
                  (DslZlibS.zt_errno (DState.d_t d1)))
        as (a3r & g3r & _ & L3).
      eapply zseq.
      { exact (run_malloc_ok _ (ZHooksS.gs0 d1) DEN2). }
      { exact L3. }
      { eapply HMALLOC with (LB := LB) (LBL := kS :: LBL) (lo := lo) (B := B).
        - rewrite unsigned_lit by lia. reflexivity.
        - lia.
        - rewrite USP. apply CPM2. rewrite unsigned_lit by lia. reflexivity. }
      intros d2 st2 ms2 ((t0d & t1d & t2d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d
                           & F2 & fc2 & m7 & LBL2 & pp & E7 & CP7 & MR7) & FR7').
      subst ms2. cbn in FR7'. cbn [GzMallocCalleeS.malloc_res] in MR7.
      destruct MR7 as (EB2 & kP & junkP & -> & AkP & SkP & ED2 & CSP).
      cbv beta iota.
      match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
        replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      rewrite USP in CP7, FR6.
       
      assert (FR7 : rw_cells psegsUS m7 (bv_unsigned sp - 64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP7 USP'); [| exact FR6]. intros a Ha. cbn [cells_size csize] in Ha.
        split; [intros []| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP a ltac:(lia))]. }
      pose proof CS6 as CS7.
      apply (keep_blk st1 LB (kS :: LBL) _ _ _ _ m6 _ _ m7 _ _ B pa _ CP7 RH6 HTP) in CS7.
      2:{ intros a Ha. cbn [scells cells_size csize] in Ha. split; [| intros []].
          exists kS. split; [exact IkS| rewrite AkS, SkS; lia]. }
      assert (STK7 : stk psegsUS m7 (bv_unsigned sp - 64) (bv_unsigned sp)).
      { pose proof (Frame.stk_of_rw_cells psegsUS m7 _ _ FR7) as SK. cbn [cells_size csize] in SK.
        replace (bv_unsigned sp - 64 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))) with (bv_unsigned sp)
          in SK by lia. exact SK. }
      assert (A2 : DState.d_alloc_n d2 = DState.d_alloc_n d1 + 1).
      { subst d2. cbn. apply m32_small. unfold GzOpenS.GZOPEN_TICKS in HAT. clear - HAT A1 HAN. lia. }
      pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP INV6 (fun a H => False_ind _ H)
                    (fun i _ H => H) EDS1 EDC1 EDA1 EDT1 CP7 STK7) as INV7.
      pose proof (cpost_weaken _ _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ INV7
                    (fun a H => match H with or_introl h => h | or_intror h => h end)) as INV7w.
      rewrite <- USP in FR7.
      clear CS6 FR6.
       
      pose proof INV7 as INV7'. destruct INV7' as ((_ & _ & _ & RH7 & LR7 & _) & _).
      destruct (tbl2 d d1 d2 LBL kS kP (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d1))) (Z.of_nat (length path) + 1)
                  (proj1 HIDS) HAN EDB1 ltac:(rewrite ED2; reflexivity) (f_equal Z.to_N A1) LR6 LR7
                  ltac:(pose proof (GZ_RHEAP_NODUP _ _ _ RH7) as ND; rewrite map_app in ND;
                        exact (nodup_app_r' _ _ ND)))
        as (BK2 & LK2 & BS2 & BP2 & NSP2 & LP2 & LSf2 & KX2 & NPB2).
      assert (EDS2 : DState.d_sched32 d2 = DState.d_sched32 d) by (rewrite ED2; exact EDS1).
      assert (EDC2 : DState.d_cfg d2 = DState.d_cfg d) by (rewrite ED2; exact EDC1).
      assert (EDA2 : DState.d_alloc_n d <= DState.d_alloc_n d2) by (clear - A1 A2; lia).
      assert (EDT2 : DState.d_alloc_n d2 < 2^31) by (unfold GzOpenS.GZOPEN_TICKS in HAT; clear - HAT A1 A2; lia).
      assert (FK2 : forall k, bv_unsigned k <> 10 ->
                LinuxProcessSemantics.Riscv.Sem.reg_get F2 k = LinuxProcessSemantics.Riscv.Sem.reg_get F k)
        by (intros k Hk; rewrite FR7'; exact (FR1 k Hk)).
       
      eapply (copy_glue ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B st2 d2 m7 fc2 F2
                kS kP bp _ _ pa pp path gm fd P0 junkP).
      all: first [exact CP| exact INV7w| exact BK2| exact LK2| exact BS2| exact BP2| exact NSP2| exact LP2|
                  exact LSf2| exact KX2| exact NPB2| reflexivity| exact EDS2| exact EDC2| exact EDA2| exact EDT2|
                  exact AkS| exact SkS| exact AkP| exact SkP| exact PS8| exact FR7| exact CS7| exact CSP|
                  exact HPK| exact PB| exact Ibp| exact Hbp0| exact Hbp1| exact HPL| exact PF| exact MODEh|
                  exact OKg| exact HFS| exact FK2].
  Qed.

  

  Lemma sgrant : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z) (path mode : list Z) (fd : Z) (a0 a1 a2 : word)
      (m1 : mem) (st1 : PState) (d1 : DS) (m2 : mem) (fc1 : bv 32) (F1 : bvmap 5 word) (kS : block) (pa : Z)
      (junkS : list byte) (T0 T1 T2 A1' A2' A3' A4' A5' A6' A7' T3 T4 T5 T6 : word),
    GzOpenS.cstr psegsUS str_out m (bv_unsigned a0) path -> 0 < bv_unsigned a0 ->
    GzOpenS.kept AddrUS.d_fabsent sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) path ->
    GzOpenSB.path_slackB psegsUS AddrUS.d_fabsent sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) path ->
    Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
    bv_signed a1 = fd -> gz_s32 fd ->
    GzOpenS.cstr psegsUS str_out m (bv_unsigned a2) mode -> 0 < bv_unsigned a2 ->
    GzOpenS.kept AddrUS.d_fabsent sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2) mode ->
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m st d m1 LBL fc B ->
    rw_cells psegsUS m1 (bv_unsigned sp - 64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    cpost (Z_to_bv 64 (bv_unsigned sp - 64)) tp LB LBL (fun _ => False) lo m1 st1 d1 m2 (kS :: LBL) fc1 B ->
    DState.d_blocks d1 = (Z.to_N (DState.d_alloc_n d), (blk_id kS, 248)) :: DState.d_blocks d ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d1 = DState.d_alloc_n d + 1 ->
    blk_addr kS = pa -> blk_size kS = GzOpenM.GZ_STATE_SIZE ->
    rw_cells psegsUS m2 pa [CB (Z.to_nat GzOpenM.GZ_STATE_SIZE) junkS] ->
    F1 = F ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => match gz_mode_of mode with
                                | Some gm =>
                                    ZIface.sbind (ZHooksS.gh_malloc hk (Z.of_nat (length path) + 1)) (fun r2 =>
                                      match r2 with
                                      | Some (pblk, _) =>
                                          if fd =? -1
                                          then ZIface.sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM) (fun fd' =>
                                                 if fd' =? -1
                                                 then ZIface.sbind (ZHooksS.gh_free hk pblk) (fun _ =>
                                                        ZIface.sbind
                                                          (ZHooksS.gh_free hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))))
                                                          (fun _ => ZIface.sret None))
                                                 else GzOpenM.gz_open_tail hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d)))
                                                        pblk path gm fd')
                                          else ZIface.sbind (GzOpenM.gz_fd_flags hk gm fd) (fun _ =>
                                                 GzOpenM.gz_open_tail hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))) pblk path
                                                   gm fd)
                                      | None => ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))))
                                                  (fun _ => ZIface.sret None)
                                      end)
                                | None => ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (ZHooksS.gs_tick (ZHooksS.gs0 d))))
                                            (fun _ => ZIface.sret None)
                                end) d1)
      st1
      (GzOpenSU.gz_open_postU psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR (Z_to_bv 64 (AddrUS.f_gz_open + 68)) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp T0 T1 T2 a1 a0 (Z_to_bv 64 pa)
               A1' A2' A3' A4' A5' A6' A7' a2 s3 s4 s5 s6 s7 s8 s9 s10 s11 T3 T4 T5 T6)
          F1 (Z_to_bv 64 (AddrUS.f_gz_open + 68)) fc1 None m2 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path mode fd a0 a1 a2 m1 st1 d1 m2 fc1
      F1 kS pa junkS t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a
      HPC HP0 HPK HPS HPL HFD HFS HMC HM0 HMK CP INV0 FR CP1 EDB1 EDS1 EDC1 A1 AkS SkS CS FR1.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    clear HSAP.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    assert (USP : bv_unsigned sp + -64 = bv_unsigned sp - 64) by lia.
    assert (DP64 : 64 <= GZOPEN_STACK_S) by lia.
    assert (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 64)) = bv_unsigned sp - 64)
      by (rewrite unsigned_lit by lia; reflexivity).
      assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp - 64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP1 USP'); [| exact FR]. intros a Ha. cbn [cells_size csize] in Ha.
        split; [tauto| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP a ltac:(lia))]. }
      assert (STK2 : stk psegsUS m2 (bv_unsigned sp - 64) (bv_unsigned sp)).
      { pose proof (Frame.stk_of_rw_cells psegsUS m2 _ _ FR2) as SK. cbn [cells_size csize] in SK.
        replace (bv_unsigned sp - 64 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))) with (bv_unsigned sp)
          in SK by lia. exact SK. }
      pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP INV0 (fun a H => False_ind _ H)
                    (fun i _ H => H) eq_refl eq_refl ltac:(lia) ltac:(unfold GzOpenS.GZOPEN_TICKS in HAT; lia) CP1 STK2) as INV1.
       
      pose proof CP1 as CP1'. destruct CP1' as ((_ & _ & _ & RH2 & _) & _).
      assert (IkS : In kS (LB ++ kS :: LBL)) by (apply in_or_app; right; left; reflexivity).
      pose proof (GZ_RHEAP_POS0 _ _ _ _ RH2 IkS) as PS0.
      pose proof (GZ_AL16 _ _ _ _ RH2 IkS) as PS16.
      pose proof (GZ_RHEAP_BELOW _ _ _ _ RH2 IkS) as (_ & _ & PSB).
      rewrite AkS in PS0, PS16. rewrite AkS, SkS in PSB. unfold GzOpenM.GZ_STATE_SIZE in *.
      assert (PS8 : pa mod 8 = 0) by (clear - PS16; Z.div_mod_to_equations; lia).
      change (Z.to_nat 248) with 248%nat in CS.
      rewrite <- USP in FR2.
      to_evtU.
       
      zstep. br_f Bs.
       
      zstep. rewrite (land7_mod8 pa ltac:(lia) PS8). zstep. br_f Bal.
      pose proof (munch_refl [(pa, pa + 248)] m2) as MUNS.
      pose proof (wmono_refl psegsUS m2) as WMS.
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
      destruct mode as [|c0 rest].
      + 

        pose proof (Mem.bytes_at_ov_read psegsUS m3 _ _ 0 1 MB3 ltac:(cbn; lia)) as HR0.
        cbn [firstn skipn zbytes map app] in HR0. change (Z.of_nat 0) with 0 in HR0. rewrite Z.add_0_r in HR0.
        unfold wa in HR0. rewrite Z_to_bv_bv_unsigned in HR0.
        walk_until 644 644.
        pose proof (cpost_weaken _ _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ INV2
                      (fun a H => match H with or_introl h => h | or_intror h => h end)) as INV2w.
        apply evt_done.
        change (gz_mode_of []) with (@None gzmode). cbv beta iota. rewrite FR1.
        eapply (free_tail ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B st1 d1 m3 fc1 kS pa);
          [exact CP| exact INV2w| exact EDB1| exact EDS1| exact EDC1| lia|
           unfold GzOpenS.GZOPEN_TICKS in HAT; lia| exact AkS| exact SkS| exact FR2].
      +  
        pose proof (Mem.bytes_at_ov_read psegsUS m3 _ _ 0 1 MB3 ltac:(unfold zbytes; rewrite length_map; cbn; lia)) as HR0.
        cbn [firstn skipn zbytes map app] in HR0. change (firstn 0 ?l) with (@nil byte) in HR0.
        change (Z.of_nat 0) with 0 in HR0. rewrite Z.add_0_r in HR0. unfold wa in HR0. rewrite Z_to_bv_bv_unsigned in HR0.
        pose proof MF as MF0. inversion MF0 as [|c0' rest' Hc0 Hrest]; subst c0' rest'.
        zstep. zstep. zstep. rewrite !(unsigned_lit8 c0 ltac:(lia)). br_f Bc0.
         
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
         
        lazymatch type of CS with
        | rw_cells _ _ _ [CB 24 ?q0; _; CB 12 ?q1; _; CB 16 ?q2; _; CB 28 ?q3; _; CB 16 ?q4; _; CB 4 ?q5; _; CB 112 ?q6] =>
            assert (CS0 : rw_cells psegsUS m3 pa (scells gm_init q0 q1 q2 q3 q4 q5 q6))
        end.
        { apply (rw_cells_rebytes _ _ _ _ CS).
          - destruct CS as [[Hwf _] _]. unfold scells. cbn [cells_wf cell_wf] in Hwf |- *.
            destruct Hwf as (W0 & _ & W1 & _ & W2 & _ & W3 & _ & W4 & _ & W5 & _ & W6 & _).
            repeat split; first [exact I| assumption].
          - unfold scells. symmetry. apply (cells_bytes_cut [CB 24 _; _; CB 12 _; _; CB 16 _; _; CB 28 _]).
            exact le_cut96.
          - reflexivity. }
        

        assert (HDJ : bv_unsigned a2 + Z.of_nat (length rest) + 2 <= pa \/ pa + 248 <= bv_unsigned a2).
        { replace (bv_unsigned a2 + Z.of_nat (length rest) + 2) with (bv_unsigned a2 + (Z.of_nat (length rest) + 2)) by lia.
          apply (ivl_apart (bv_unsigned a2) (Z.of_nat (length rest) + 2) pa 248); [lia| lia|]. intros x Hx Hk.
          destruct (HMK x ltac:(cbn [length]; lia)) as [Hc _].
          destruct (fresh_apart _ _ _ _ _ x RH2 ltac:(rewrite AkS, SkS; lia)) as [(k & Hk' & Hkx) Hnin].
          apply (GZ_RCLIENT_FRESH st1 (LB ++ LBL) (LB ++ kS :: LBL) m2 (bv_unsigned sp) x RH2
                   (ex_intro _ k (conj (in_or_app _ _ _ (or_intror Hk')) Hkx)) Hnin ltac:(lia) Hc). }
        pose proof (Mem.bytes_at_bound psegsUS m3 _ _ MB3) as MBB. unfold zbytes in MBB.
        rewrite length_map, length_app in MBB. cbn [length] in MBB.
        replace a2 with (Z_to_bv 64 (bv_unsigned a2)) by (apply Z_to_bv_bv_unsigned).
        eapply (mode_loop rest c0 (bv_unsigned a2) pa gm_init); [exact Hc0| exact Hrest| lia| lia| lia| lia| exact MB3|
          exact HDJ| exact MI2| exact CS0| exact (munch_refl _ m3)| exact (wmono_refl psegsUS m3)| |].
        *  
          intros g' m4 S6' SC MI4 CS4 MU4 WM4.
          pose proof (scan_ok_scan _ _ _ scan_ok_init SC) as OK4.
          eapply (mode_decide (bv_unsigned a2 + Z.of_nat (length rest) + 1) pa g');
            [exact OK4| lia| lia| exact MI4| exact CS4| exact MU4| exact WM4| |].
          --  
             intros gm m5 A2' A3' FIN MI5 CS5 MU5 WM5.
              
             clear HDJ Bc0 Bs.
             pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV1 HTP HATOP ltac:(lia)
                           ltac:(lia) BLW0 (fun a Ha => fresh_apart _ _ _ _ _ a RH2 ltac:(rewrite AkS, SkS; cbv beta in Ha; exact Ha))
                           (fun x Hx => munch1w _ _ _ _ x (munch_trans _ _ _ _ MUNS MU5) ltac:(cbv beta in Hx; lia))
                           (wmono_trans psegsUS _ _ _ WMS WM5) MI5) as INV5.
             assert (FR5 : rw_cells psegsUS m5 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
             { apply (DrvAgree.rw_cells_magree psegsUS _ m3 m5 _ _ (magree1 _ _ _ _ MU5 WM5) FR2).
               intros a Ha. cbn [cells_size csize] in Ha. right. lia. }
              
             destruct HPC as (PB & PF & _).
             pose proof (kept_bytes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV5
                           (fun x _ H => match H with or_introl h => h | or_intror h => h end) HPK PB) as PB5.
             destruct HPS as (bp & Ibp & Hbp0 & Hbp1 & _).
             pose proof INV5 as INV5'. destruct INV5' as ((_ & _ & _ & RH5 & _) & _).
             assert (Ibp' : In bp (LB ++ kS :: LBL)).
             { apply in_app_or in Ibp. apply in_or_app. destruct Ibp as [H|H]; [left; exact H| right; right; exact H]. }
             destruct (GZ_RD8 st1 _ m5 bp (bv_unsigned a0 + Z.of_nat (length path) + 1) RH5 Ibp' ltac:(lia))
               as (slk & SB & SL1 & SL2).
             assert (SLK : (- (bv_unsigned a0 + Z.of_nat (length (zbytes path)) + 1)) mod 8 <= Z.of_nat (length slk)).
             { unfold zbytes. rewrite length_map.
               pose proof (roundup8_mono (bv_unsigned a0 + Z.of_nat (length path) + 1) (blk_addr bp + blk_size bp) Hbp1). lia. }
             assert (PS5 : bytes_at psegsUS m5 (bv_unsigned a0) (zbytes path ++ Z_to_bv 8 0 :: slk)).
             { replace (zbytes path ++ Z_to_bv 8 0 :: slk) with (zbytes (path ++ [0]) ++ slk)
                 by (unfold zbytes; rewrite map_app, <- app_assoc; reflexivity).
               apply Mem.bytes_at_app. split; [exact PB5|].
               unfold zbytes. rewrite length_map, length_app. cbn [length].
               replace (bv_unsigned a0 + Z.of_nat (length path + 1)) with (bv_unsigned a0 + Z.of_nat (length path) + 1) by lia.
               exact SB. }
              
             pcv. zstep. zstep. zstep.
             eapply evt_mono.
             { eapply HSTRLEN; [exact PS5| exact (zbytes_no_nul _ PF)| exact SLK| exact MI5]. }
             intros ms6 (t0c & t1c & t2c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & m6
                         & E6 & MU6 & WM6 & MI6 & PS6).
             subst ms6.
             match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
               replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
              
             pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => False) INV5 HTP HATOP ltac:(lia) ltac:(lia) BLW0
                           (fun a Ha => False_ind _ Ha) (fun x _ => MU6 x I) WM6 MI6) as INV6.
             pose proof (DrvAgree.rw_cells_magree psegsUS _ m5 m6 _ _ (magree_all _ _ MU6 WM6) FR5 (fun _ _ => I)) as FR6.
             pose proof (DrvAgree.rw_cells_magree psegsUS _ m5 m6 _ _ (magree_all _ _ MU6 WM6) CS5 (fun _ _ => I)) as CS6.
             unfold zbytes in PS6 |- *. rewrite length_map.
              
             to_evtU. zstep. zstep. zstep.
             apply evt_done.
             rewrite gz_mode_of_fin, SC, FIN. cbv beta iota.
              
             destruct (fin_facts _ _ OK4 FIN) as (MODEg & OKg).
             rewrite (fd_word a1 fd HFD HFS).
             pose proof (cpost_weaken _ _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ INV6
                           (fun a H => match H with or_introl h => h | or_intror h => h end)) as INV6w.
             assert (FK1 : forall k, bv_unsigned k <> 10 ->
                       LinuxProcessSemantics.Riscv.Sem.reg_get F1 k = LinuxProcessSemantics.Riscv.Sem.reg_get F k)
               by (intros k _; rewrite FR1; reflexivity).
             eapply (pmalloc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B st1 d1 m6 fc1 F1 kS bp
                       pa path gm fd a0).
             all: first [exact CP| exact INV6w| exact EDB1| exact EDS1| exact EDC1| exact A1| exact AkS| exact SkS|
                         exact PS8| exact FR6| exact CS6| exact HPK| exact PB| exact Ibp| exact Hbp0| exact Hbp1|
                         exact HPL| exact PF| exact MODEg| exact OKg| exact HFS| exact FK1].
          --  
             intros FIN A2' A3' S5'.
             pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV1 HTP HATOP ltac:(lia)
                           ltac:(lia) BLW0 (fun a Ha => fresh_apart _ _ _ _ _ a RH2 ltac:(rewrite AkS, SkS; cbv beta in Ha; exact Ha))
                           (fun x Hx => munch1w _ _ _ _ x (munch_trans _ _ _ _ MUNS MU4) ltac:(cbv beta in Hx; lia))
                           (wmono_trans psegsUS _ _ _ WMS WM4) MI4) as INV4.
             pose proof (cpost_weaken _ _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ INV4
                           (fun a H => match H with or_introl h => h | or_intror h => h end)) as INV4w.
             assert (FR4 : rw_cells psegsUS m4 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
             { apply (DrvAgree.rw_cells_magree psegsUS _ m3 m4 _ _ (magree1 _ _ _ _ MU4 WM4) FR2).
               intros a Ha. cbn [cells_size csize] in Ha. right. lia. }
             apply evt_done.
             rewrite gz_mode_of_fin, SC, FIN. cbv beta iota. rewrite FR1.
             eapply (free_tail ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B st1 d1 m4 fc1 kS pa);
               [exact CP| exact INV4w| exact EDB1| exact EDS1| exact EDC1| lia|
                unfold GzOpenS.GZOPEN_TICKS in HAT; lia| exact AkS| exact SkS| exact FR4].
        *  
          intros g1 m4 p' S5' S6' SC MI4 CS4 MU4 WM4.
          pose proof (cpost_hstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a => pa <= a < pa + 248) INV1 HTP HATOP ltac:(lia)
                        ltac:(lia) BLW0 (fun a Ha => fresh_apart _ _ _ _ _ a RH2 ltac:(rewrite AkS, SkS; cbv beta in Ha; exact Ha))
                        (fun x Hx => munch1w _ _ _ _ x (munch_trans _ _ _ _ MUNS MU4) ltac:(cbv beta in Hx; lia))
                        (wmono_trans psegsUS _ _ _ WMS WM4) MI4) as INV4.
          pose proof (cpost_weaken _ _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ INV4
                        (fun a H => match H with or_introl h => h | or_intror h => h end)) as INV4w.
          assert (FR4 : rw_cells psegsUS m4 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
          { apply (DrvAgree.rw_cells_magree psegsUS _ m3 m4 _ _ (magree1 _ _ _ _ MU4 WM4) FR2).
            intros a Ha. cbn [cells_size csize] in Ha. right. lia. }
          apply evt_done.
          unfold gz_mode_of. rewrite SC. cbv beta iota. rewrite FR1.
          eapply (free_tail ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B st1 d1 m4 fc1 kS pa);
            [exact CP| exact INV4w| exact EDB1| exact EDS1| exact EDC1| lia|
             unfold GzOpenS.GZOPEN_TICKS in HAT; lia| exact AkS| exact SkS| exact FR4].
  Qed.

  Theorem gz_open_walkU :
    @GzOpenSUB.gz_open_spec_sU_stmtB rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out
      RATPS prelro0S rclientS AddrUS.f_gz_open bmapS gz_defrep gz_infrep GZOPEN_STACK_S.
  Proof.
    unfold GzOpenSUB.gz_open_spec_sU_stmtB.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL path mode fd lo B HPC HP0 HPK HPS HPL HFD HFS HMC HM0 HMK CP.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
     
    assert (C64 : lo <= bv_unsigned sp - Z.of_nat 64) by (change (Z.of_nat 64) with 64; lia).
    destruct (stk_carve psegsUS m lo (bv_unsigned sp) 64 ST C64) as [ST64 (junk & FRJ)].
    change (Z.of_nat 64) with 64 in ST64, FRJ.
    replace (bv_unsigned sp - 64) with (bv_unsigned sp + -64) in ST64, FRJ by lia.
    pose proof (rw_cells_split_CB psegsUS m (bv_unsigned sp + -64) [] 64 junk [] [8; 8; 8; 8; 8; 8; 8; 8]%nat FRJ
                  ltac:(reflexivity)) as FR.
    cbn [mk_CB_cells app] in FR. clear FRJ.
    pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)] m) as MUN.
    pose proof (wmono_refl psegsUS m) as WM.
    to_evtU.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. br_f Bp.
     
    zstep. zstep. br_f Bm.
     
    zstep. zstep. zstep.
    apply evt_done.
    unfold GzOpenS.gz_open_z, GzOpenM.gz_open_m.
    assert (USP : bv_unsigned sp + -64 = bv_unsigned sp - 64) by lia.
    rewrite USP in ST64, FR.
    assert (S16 : (bv_unsigned sp - 64) mod 16 = 0).
    { rewrite <- (Z.mod_add (bv_unsigned sp - 64) 4 16) by lia.
      replace (bv_unsigned sp - 64 + 4 * 16) with (bv_unsigned sp) by lia. exact SP16. }
    assert (DP64 : 64 <= GZOPEN_STACK_S) by lia.
    assert (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 64)) = bv_unsigned sp - 64) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof (inv_init _ _ _ _ _ _ _ _ _ _ _ _ _ m1 DP64 CP MUN WM MI ST) as INV0.
    assert (CPM : forall ra2 : word, bv_unsigned ra2 mod 2 = 0 ->
              cpre TMALLOC_STACK_SU 1 m1 st d LB LBL ra2 (Z_to_bv 64 (bv_unsigned sp - 64)) tp fc lo B).
    { intros ra2 R2.
      exact (cpre_lower GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS 64 TMALLOC_STACK_SU 1 m m1 st d LB LBL ra ra2 sp tp fc lo B
               ltac:(lia) (proj1 HDM) (proj2 HDM) ltac:(unfold GzOpenS.GZOPEN_TICKS; lia) CP
               (fun x H => munch1w m m1 _ _ x MUN H) (magree1 _ _ _ _ MUN WM) WM MI ST64 S16 R2). }
     
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.aef_bit (DState.d_sched32 d)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d))
      eqn:DEN1.
    -  
      eapply zseq with (l2 := []).
      { exact (run_malloc_deny _ (ZHooksS.gs0 d) DEN1). }
      { intros l. reflexivity. }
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
      assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp - 64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP1 USP'); [| exact FR]. intros a Ha. cbn [cells_size csize] in Ha.
        split; [tauto| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP a ltac:(lia))]. }
      assert (STK2 : stk psegsUS m2 (bv_unsigned sp - 64) (bv_unsigned sp)).
      { pose proof (Frame.stk_of_rw_cells psegsUS m2 _ _ FR2) as SK. cbn [cells_size csize] in SK.
        replace (bv_unsigned sp - 64 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))) with (bv_unsigned sp)
          in SK by lia. exact SK. }
      assert (A1 : DState.d_alloc_n d1 = DState.d_alloc_n d + 1).
      { subst d1. cbn. apply m32_small. unfold GzOpenS.GZOPEN_TICKS in HAT. lia. }
      pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP64 CP INV0 (fun a H => False_ind _ H)
                    (fun i _ H => H) eq_refl eq_refl ltac:(lia) ltac:(unfold GzOpenS.GZOPEN_TICKS in HAT; lia) CP1 STK2) as INV1.
      rewrite <- USP in FR2.
      to_evtU.
       
      zstep. br_t B0.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      apply evt_done.
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS (option gzst) ZHooksD.G0 None d1 st1 _ _)).
      apply evt_done.
       
      unfold GzOpenSU.gz_open_postU. cbv beta iota.
      exists t0a, t1a, t2a, a1a, a2a, a3a, a4a, a5a, a6a, a7a, t3a, t4a, t5a, t6a, m2, LBL, 0, F1, fc1.
      split; [reflexivity|].
      split; [exact (cpost_weaken _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV1
                       (fun a H => match H with or_introl h => h | or_intror h => h end))|].
      split; [intros x e H; left; subst d1; exact H|].
      split; [intros x e k _ _ H; exact (BMAP_IN0 _ _ _ _ H)|].
      split; [reflexivity|].
      intros k _. rewrite FR1. reflexivity.
    -  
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
       
      assert (EDB1 : DState.d_blocks d1 = (Z.to_N (DState.d_alloc_n d), (blk_id kS, 248)) :: DState.d_blocks d)
        by (rewrite ED1; reflexivity).
      assert (EDS1 : DState.d_sched32 d1 = DState.d_sched32 d) by (rewrite ED1; reflexivity).
      assert (EDC1 : DState.d_cfg d1 = DState.d_cfg d) by (rewrite ED1; reflexivity).
      assert (A1 : DState.d_alloc_n d1 = DState.d_alloc_n d + 1).
      { subst d1. cbn. apply m32_small. unfold GzOpenS.GZOPEN_TICKS in HAT. clear - HAT HAN. lia. }
      eapply (sgrant ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B path mode fd a0 a1 a2
                m1 st1 d1 m2 fc1 F1 kS pa junkS).
      all: first [exact HPC| exact HP0| exact HPK| exact HPS| exact HPL| exact HFD| exact HFS| exact HMC| exact HM0|
                  exact HMK| exact CP| exact INV0| exact FR| exact CP1| exact EDB1| exact EDS1| exact EDC1| exact A1|
                  exact AkS| exact SkS| exact CS| exact FR1].
  Qed.

End GzOpenWalk.
