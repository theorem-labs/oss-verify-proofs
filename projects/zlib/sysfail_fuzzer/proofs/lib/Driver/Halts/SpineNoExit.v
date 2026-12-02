(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad STree Malloc Stdio PState Driver Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import VmNoExit NoExitDrv.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section StdoutMore.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Lemma nx_stdout_fwritex : forall s, noexitM (stdout_fwritex get_so set_so s).
  Proof.
    intros s. unfold stdout_fwritex, stdout_towrite, rd_so, upd_so. nxM.
    all: first [apply nx_stdout_writefn | idtac].
  Qed.
End StdoutMore.

Create HintDb nx.

Ltac nxD :=
  repeat match goal with
  | |- noexitD (retD _) => apply noexitD_ret
  | |- noexitD (DslPrimD.ret _) => apply noexitD_ret
  | |- noexitD (bindD _ _) => apply noexitD_bind; [| intros ?; cbv beta]
  | |- noexitD (DslPrimD.bind _ _) => apply noexitD_bind; [| intros ?; cbv beta]
  | |- noexitD getD => apply noexitD_get
  | |- noexitD (putD _) => apply noexitD_put
  | |- noexitD (modifyD _) => apply noexitD_modify
  | |- noexitD (DslPrimD.modify _) => apply noexitD_modify
  | |- noexitD (pureD _) => apply noexitD_pure
  | |- noexitD unrD => apply noexitD_unr
  | |- noexitD (liftP _) => apply noexitD_liftP
  | |- noexitD (match ?x with _ => _ end) => destruct x
  | |- noexitD (if ?b then _ else _) => destruct b
  | |- noexitD _ => solve [eauto 3 with nx]
  end.

Section Prims.
  Context {St ptr T H : Type}.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Hypothesis HM : forall n, noexitM (dmalloc n).
  Variable L : dsl_limits.
  Variable kill : Z -> option H -> Z -> MD St ptr T H unit.
  Hypothesis HK : forall k p n, noexitD (kill k p n).
  #[local] Abbreviation MDx := (MD St ptr T H).

  Lemma nx_mrep_aux : forall {A} k i (f : N -> MDx A) acc, (forall j, noexitD (f j)) -> noexitD (mrep_aux k i f acc).
  Proof.
    intros A k. induction k as [|k IH]; intros i f acc Hf; cbn [mrep_aux]; nxD.
    all: first [exact (Hf _) | (apply IH; exact Hf)].
  Qed.
  Lemma nx_mrep : forall {A} n (f : N -> MDx A), (forall j, noexitD (f j)) -> noexitD (mrep n f).
  Proof. intros. unfold mrep. apply nx_mrep_aux. assumption. Qed.

  Lemma nx_dsl_u8 : noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) dsl_u8.  Proof. unfold dsl_u8. nxD. Qed.
  Hint Resolve nx_dsl_u8 : nx.
  Lemma nx_dsl_u16 : noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) dsl_u16. Proof. unfold dsl_u16. nxD. Qed.
  Hint Resolve nx_dsl_u16 : nx.
  Lemma nx_dsl_u32 : noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) dsl_u32. Proof. unfold dsl_u32. nxD. Qed.
  Hint Resolve nx_dsl_u32 : nx.
  Lemma nx_dsl_u64 : noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) dsl_u64. Proof. unfold dsl_u64. nxD. Qed.
  Lemma nx_dsl_flag : noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) dsl_flag. Proof. unfold dsl_flag. nxD. Qed.
  Lemma nx_dsl_choice : forall n, noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) (dsl_choice n). Proof. intros. unfold dsl_choice. nxD. Qed.
  Lemma nx_dsl_bounded : forall c, noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) (dsl_bounded L c). Proof. intros. unfold dsl_bounded. nxD. Qed.
  Hint Resolve nx_dsl_bounded : nx.
  Lemma nx_dsl_take : forall c, noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) (dsl_take L c). Proof. intros. unfold dsl_take. nxD. Qed.
  Lemma nx_dsl_zalloc : forall n, noexitD (T:=T) (H:=H) (dsl_zalloc dmalloc L n).
  Proof. intros. unfold dsl_zalloc. nxD; try apply HM. Qed.
  Hint Resolve nx_dsl_zalloc : nx.
  Lemma nx_dsl_dup : forall p e, noexitD (T:=T) (H:=H) (dsl_dup dmalloc L p e). Proof. intros. unfold dsl_dup. cbv zeta. nxD. Qed.
  Lemma nx_emitD : forall bs, noexitD (ptr:=ptr) (T:=T) (H:=H) (emitD get_so set_so bs).
  Proof. intros. unfold emitD. apply noexitD_liftP. apply nx_stdout_fwritex. Qed.
  Hint Resolve nx_emitD : nx.
  Lemma nx_dsl_vnote_v : forall f l, noexitD (ptr:=ptr) (T:=T) (H:=H) (dsl_vnote_v get_so set_so L f l).
  Proof. intros. unfold dsl_vnote_v. cbv zeta. nxD. Qed.
  Hint Resolve nx_dsl_vnote_v : nx.
  Lemma nx_dsl_vnote : forall l, noexitD (ptr:=ptr) (T:=T) (H:=H) (dsl_vnote get_so set_so L l).
  Proof. intros. apply nx_dsl_vnote_v. Qed.
  Lemma nx_dsl_note : forall l, noexitD (ptr:=ptr) (T:=T) (H:=H) (dsl_note get_so set_so L l).
  Proof. intros. apply nx_dsl_vnote_v. Qed.
  Lemma nx_emit_raw : forall bs, noexitD (ptr:=ptr) (T:=T) (H:=H) (emit_raw get_so set_so bs).
  Proof. intros. unfold emit_raw. nxD. Qed.
  Lemma nx_handle_at : forall i, noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) (handle_at i). Proof. intros. unfold handle_at. nxD. Qed.
  Hint Resolve nx_handle_at : nx.
  Lemma nx_dsl_hclear : forall i, noexitD (dsl_hclear kill i). Proof. intros. unfold dsl_hclear. nxD; try apply HK. Qed.
  Hint Resolve nx_dsl_hclear : nx.
End Prims.

Hint Resolve nx_dsl_u8 nx_dsl_u16 nx_dsl_u32 nx_dsl_u64 nx_dsl_flag nx_dsl_choice nx_dsl_bounded nx_dsl_take nx_dsl_zalloc
  nx_dsl_dup nx_emitD nx_dsl_vnote_v nx_dsl_vnote nx_dsl_note nx_emit_raw nx_handle_at nx_dsl_hclear : nx.

Section Spine.
  Context {St ptr T H : Type}.
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Variable tgt : DslTargetD St ptr T H.
  Hypothesis HF : forall p, noexitM (dfree p).
  Hypothesis HB : noexitD (dtD_begin tgt).
  Hypothesis HE : noexitD (dtD_end tgt).
  Hypothesis HS : forall op, noexitD (dtD_step tgt op).
  Hypothesis HK : forall k p n, noexitD (dtD_kill tgt k p n).
  Hypothesis HZ : forall k p n, noexitD (dtD_serialize tgt k p n).
  Hint Resolve HB HE HS HK HZ : nx.

  Lemma nx_frame_hdrD : noexitD (frame_hdrD (St:=St) (ptr:=ptr) (T:=T) (H:=H)). Proof. unfold frame_hdrD. nxD. Qed.
  Hint Resolve nx_frame_hdrD : nx.
  Lemma nx_snap_slotD : forall i, noexitD (snap_slotD get_so set_so tgt i). Proof. intros. unfold snap_slotD. cbv zeta. nxD. Qed.
  Lemma nx_dsl_snapD : noexitD (dsl_snapD get_so set_so tgt).
  Proof. unfold dsl_snapD. nxD; try (apply nx_mrep; intros j; apply nx_snap_slotD). Qed.
  Hint Resolve nx_dsl_snapD : nx.
  Lemma nx_chk_enter : noexitD (chk_enter (St:=St) (ptr:=ptr) (T:=T) (H:=H)). Proof. unfold chk_enter. nxD. Qed.
  Lemma nx_chk_fail : noexitD (chk_fail (St:=St) (ptr:=ptr) (T:=T) (H:=H)). Proof. unfold chk_fail. nxD. Qed.
  Hint Resolve nx_chk_enter nx_chk_fail : nx.
  Lemma nx_vop_checkD : forall sub, noexitD (vop_checkD get_so set_so tgt sub).
  Proof.
    

    intros sub. unfold vop_checkD. cbv zeta. apply noexitD_bind; [solve [nxD]| intros avail; cbv beta].
    try (lazymatch goal with |- noexitD (if ?b then _ else _) => destruct b; [solve [nxD]|] end).
    try (lazymatch goal with |- noexitD (if ?b then _ else _) => destruct b; [solve [nxD]|] end).
    try (lazymatch goal with |- noexitD (if ?b then _ else _) => destruct b; [solve [nxD]|] end).
    try (lazymatch goal with |- noexitD (if ?b then _ else _) => destruct b; [solve [nxD]|] end).
    try (lazymatch goal with |- noexitD (if ?b then _ else _) => destruct b; [solve [nxD]|] end).
    try (lazymatch goal with |- noexitD (if ?b then _ else _) => destruct b; [solve [nxD]|] end).
    try (lazymatch goal with |- noexitD (if ?b then _ else _) => destruct b; [solve [nxD]|] end).
    nxD.
  Qed.
  Hint Resolve nx_vop_checkD : nx.
  Lemma nx_dsl_vopD : noexitD (dsl_vopD get_so set_so tgt). Proof. unfold dsl_vopD. nxD. Qed.
  Hint Resolve nx_dsl_vopD : nx.
  Lemma nx_unreached_stepD : noexitD (unreached_stepD (St:=St) (ptr:=ptr) (T:=T) (H:=H)). Proof. unfold unreached_stepD. cbv zeta. nxD. Qed.
  Hint Resolve nx_unreached_stepD : nx.
  Lemma nx_unreached_loopD : forall f n, noexitD (unreached_loopD (St:=St) (ptr:=ptr) (T:=T) (H:=H) f n).
  Proof. intros f. induction f as [|f IH]; intros n; cbn [unreached_loopD]; nxD; try apply IH. Qed.
  Hint Resolve nx_unreached_loopD : nx.
  Lemma nx_dsl_unreachedD : noexitD (dsl_unreachedD get_so set_so tgt). Proof. unfold dsl_unreachedD. nxD. Qed.
  Hint Resolve nx_dsl_unreachedD : nx.
  Lemma nx_accountD : forall o r, noexitD (accountD (St:=St) (ptr:=ptr) (T:=T) (H:=H) o r). Proof. intros. unfold accountD. nxD. Qed.
  Hint Resolve nx_accountD : nx.
  Lemma nx_frame_iterD : noexitD (frame_iterD get_so set_so tgt). Proof. unfold frame_iterD. cbv zeta. nxD. Qed.
  Hint Resolve nx_frame_iterD : nx.
  Lemma nx_run_framesD : forall f, noexitD (run_framesD get_so set_so tgt f).
  Proof. intros f. induction f as [|f IH]; cbn [run_framesD]; nxD; try exact IH. Qed.
  Hint Resolve nx_run_framesD : nx.
  Lemma nx_clear_kindD : forall k, noexitD (clear_kindD tgt k).
  Proof. intros. unfold clear_kindD. nxD; try (apply nx_mrep; intros j; nxD). Qed.
  Lemma nx_clear_kinds_descD : forall k, noexitD (clear_kinds_descD tgt k).
  Proof. intros k. induction k as [|k IH]; cbn [clear_kinds_descD]; nxD; try apply nx_clear_kindD; try exact IH. Qed.
  Lemma nx_teardownD : noexitD (teardownD tgt).
  Proof. unfold teardownD. nxD; try apply nx_clear_kinds_descD; try (apply nx_mrep; intros j; apply nx_dsl_hclear; exact HK). Qed.
  Hint Resolve nx_teardownD : nx.
  Lemma nx_free_blocksD : forall bs, noexitD (free_blocksD (T:=T) (H:=H) dfree bs).
  Proof. intros bs. induction bs as [|[p n] bs IH]; cbn [free_blocksD]; nxD; try apply HF; try exact IH. Qed.
  Lemma nx_arena_releaseD : noexitD (arena_releaseD (T:=T) (H:=H) dfree). Proof. unfold arena_releaseD. nxD; try apply nx_free_blocksD. Qed.
  Hint Resolve nx_arena_releaseD : nx.
  Lemma nx_summaryD : forall rep, noexitD (summaryD get_so set_so tgt rep). Proof. intros. unfold summaryD. nxD. Qed.
  Hint Resolve nx_summaryD : nx.
  Lemma nx_rinitD : forall c p r t s, noexitD (rinitD tgt c p r t s). Proof. intros. unfold rinitD. nxD. Qed.
  Hint Resolve nx_rinitD : nx.
  Lemma nx_rbodyD : forall rep, noexitD (rbodyD dfree get_so set_so tgt rep). Proof. intros. unfold rbodyD. nxD. Qed.
  Hint Resolve nx_rbodyD : nx.
  Lemma nx_run_repeatsD : forall k rep c p r t sm st af, noexitD (run_repeatsD dfree get_so set_so tgt k rep c p r t sm st af).
  Proof. intros k. induction k as [|k IH]; intros; cbn [run_repeatsD]; nxD; try apply IH. Qed.

  Theorem nx_target_runD : forall bitmap config payload, noexitM (target_runD dfree get_so set_so tgt bitmap config payload).
  Proof.
    intros. unfold target_runD. cbv zeta. apply noexitM_bind; [| intros; apply noexitM_ret].
    intros s. apply nx_run_repeatsD.
  Qed.
End Spine.
