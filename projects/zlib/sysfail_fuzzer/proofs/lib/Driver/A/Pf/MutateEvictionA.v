(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA kill_stmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A_minvA A_hinsPfA RuntimeRawBufferA
  RuntimeInsertionA DriverGzipSiteA DriverKillA DriverCloseSiteA DriverCloseDepthA DriverRuntimeKitA
  PendingKillA PendingVictimA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MutateArenaA BufferEvictionA BufferPendingA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA ArmStmtSAx.
Import ListNotations.
Open Scope Z_scope.

Section Eviction.
Context {rc : runConstT}.
Variable table : Z -> option Z.
Local Notation rep := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullAH table).
Local Notation pending := (RuntimeRawBufferA.keep_viewA rep).
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).

Local Lemma preserve F R R' s s' m m' c i victim (d d' : DS) LA LBL bs pv :
  MemInvKcA rep hp AI F R i victim d s m c LA LBL ->
  pending bs pv m d (set_nthN i (pws c) victim) LA LBL ->
  MemInvAc rep hp AI F R' d' s' m' c ->
  kill_frame_gz (hclr i d) d' -> presArA LA victim m m' ->
  PendingVictimA.location LA LBL victim -> h_p (nthN i (d_h d) h_empty) <> None ->
  nthN i (set_nthN i (pws c) victim) 0 = victim ->
  MemInvAc (pending bs pv) hp AI F R' d' s' m' c.
Proof.
  intros (_ & _ & _ & _ & chain & _ & heap & _)
    (p & A & n & LA0 & before & -> & grant & handles & target & blocks & old &
      member & address & room & bytes & apart & distinct)
    (la & lb & er & vat & vm & wf & chain' & scratch & heap' & rep' & rest) frame kept loc live ptr.
  set (blk := (p, A, n)) in *.
  pose proof (kg_eq _ _ frame) as state.
  pose proof (f_equal d_arena state) as arena. change (d_arena d' = d_arena d) in arena.
  pose proof (f_equal d_h state) as slots. change (d_h d' = set_nthN i (d_h d) h_empty) in slots.
  pose proof (f_equal d_t state) as tables.
  change (d_t d' = zt_set_errno (zt_set_sys (d_t d) (zt_sys (d_t d'))) (zt_errno (d_t d'))) in tables.
  assert (chain0 : arena_chain psegsAS m' (mv_arena c) (d_arena d) (blk :: LA0)).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hinsPfA.arena_chain_hdr_keepHA; [|exact chain].
    intros b a inside size part. apply kept; [exists b; split; [exact inside|lia]|].
    exact (proj1 (PendingVictimA.geometry AI F R _ m (blk :: LA0) LBL victim heap loc)
      b a inside size part). }
  pose proof chain' as same. rewrite arena in same.
  assert (la = blk :: LA0) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hinsPfA.arena_chain_uniqHA; [exact same|exact chain0]).
  subst la. pose proof old as (_ & _ & _ & _ & _ & _ & count & _).
  assert (index : (i < 16)%N).
  { rewrite <- handles in count. destruct (N.lt_ge_cases i 16) as [yes|no]; [exact yes|].
    exfalso. apply live. rewrite nthN_nth, nth_overflow; [reflexivity|lia]. }
  assert (different : pv <> victim) by (pose proof (distinct i index live); congruence).
  assert (inside : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.in_lib_arenaA (blk :: LA0) pv (zlength bs)).
  { exists blk. exact (conj member (conj address room)). }
  assert (copied : bytes_at psegsAS m' pv (to_bytes bs)).
  { eapply BufferPendingA.bytes_keep; [exact inside|exact bytes|].
    intros x bounds (b & b_in & cell) part. apply kept.
    - exists b. split; [now apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_lib_arenaA|exact cell].
    - exact (BufferEvictionA.separate F R _ m _ LBL victim pv _ heap loc inside different x part). }
  exists (blk :: LA0), lb, er. do 6 (split; [eassumption|]). split; [|exact rest].
  exists p, A, n, LA0, (sd_arena d' (d_arena before)).
  split; [reflexivity|]. split; [now rewrite arena|].
  do 3 (split; [reflexivity|]). split.
  - eapply (MutateArenaA.library_after_eviction table blk LA0 (N.to_nat i)); [exact rep'|exact old| | | |].
    + rewrite tables, <- target. reflexivity.
    + rewrite tables, <- target. reflexivity.
    + rewrite slots, handles, set_nthN_set_nth. reflexivity.
    + intros j other. now rewrite set_nthN_set_nth, nth_set_nth_other by exact other.
  - split; [exact member|]. split; [exact address|]. split; [exact room|].
    split; [exact copied|]. split; [exact apart|].
    intros j bound occupied. rewrite slots in occupied.
    destruct (N.eq_dec j i) as [->|other].
    + exfalso. apply occupied. rewrite nthN_nth, set_nthN_set_nth, nth_set_nth_same;
        [reflexivity|rewrite handles; lia].
    + assert (ne : N.to_nat j <> N.to_nat i) by (intro E; apply other, N2Nat.inj, E).
      rewrite nthN_nth, set_nthN_set_nth, nth_set_nth_other in occupied by exact ne.
      pose proof (distinct j bound ltac:(rewrite nthN_nth; exact occupied)) as kept_word.
      rewrite nthN_nth, set_nthN_set_nth, nth_set_nth_other in kept_word by exact ne.
      now rewrite nthN_nth.
Qed.

Theorem kill resv (close : DriverCloseSiteA.close_spec resv) :
  RuntimeRawBufferA.KILL_VIEW_A DriverRuntimeKitA.kit (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) rep hp AI DriverCloseDepthA.depth resv.
Proof.
  intros bs pv F d i victim. unfold RuntimeInsertionA.kill_at.
  destruct (h_p (nthN i (d_h d) h_empty)) as [[raw|buf|z ds|z iz|g|fd]|] eqn:E; try exact I.
  3: intro reserved; unfold DriverGzipSiteA.kill.
  all: try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.kill_stmtPSA; intros until LBL; intros ctx fp mk di; intros.
  all: pose proof mk as (er & vat & vm & wf & chain & scratch & heap & view & rest).
  all: pose proof (RuntimeRawBufferA.keep_viewA_librep rep hp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsAH_full table)
                    _ _ _ _ _ _ _ view) as current.
  all: assert (entry : MemInvKcA rep hp AI F RNG i victim d s m c LA LBL)
        by (exists er; do 7 (split; [eassumption|]); exact rest).
  all: pose proof (PendingKillA.replaced_word m d (pws c) LA LBL table i victim _ current E) as ptr.
  all: assert (loc : PendingVictimA.location LA LBL victim).
  all: try solve [rewrite <- ptr; eapply PendingVictimA.slot_stream; [exact current|
        first [left; eexists; eexists; exact E|right; eexists; eexists; exact E]]].
  all: try solve [rewrite <- ptr; exact (proj1 (PendingVictimA.slot_gzip m d _ LA LBL table i g current di E))].
  all: eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  all: try solve [first [eapply (DriverKillA.deflate_fixed resv table F d i _ _ victim E)
                         |eapply (DriverKillA.inflate_fixed resv table F d i _ _ victim E)
                         |eapply (DriverCloseSiteA.fixed resv close table F d i _ victim E reserved)]; eassumption].
  all: cbv beta; intros [[] d'] s' rng' ms' [growth ret]; split; [exact growth|].
  all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.kill_postPSA in ret |- *;
       repeat lazymatch type of ret with ex _ => let w := fresh in destruct ret as [w ret]; exists w end.
  all: destruct ret as (pc & flags & inv & keep & arena & stack & di' & frame & write);
       split; [exact pc|]; split; [exact flags|]; split.
  all: first [eapply (preserve F RNG rng' s s' m _ c i victim d d' LA LBL bs pv);
              first [eassumption|now apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hinsPfA.kill_frame_gz_ofA|rewrite E; discriminate]
             |exact (conj keep (conj arena (conj stack (conj di' (conj frame write))))) ].
Qed.
End Eviction.
