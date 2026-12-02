(* SPDX-License-Identifier: MIT *)
(** * GzBDrv.D_modelG — the per-call bridge's model side, [MODEL] of GzBDrv/D_brG

    At a file system [fs0] keeping GzSt's two name premises, and for a payload of bytes:
    - the model state at the harness's entry: warm heap ([MWarmE.warm_exists]'s [cs]), no brk,
      stdout empty, the ghost lps's starting fd table and [fs0];
    - [hinv] holds there at a kernel model [mo'] with the driver's fd table and [fs0], whose address map fits the
      warm ledger ([warm_exists] at [mo_at fs0]); so MHarness's [h_fuzz_one_p] gives that the patched call reaches no
      unreachable leaf from [mo'] under [nstep_fo], and [unr_free_transfer] moves that to [gnstepA] at
      any kernel model with the same fd table and file system (the config's);
    - a path of the call under [gnstepA] from such a model moves to [mo'] ([tpath_gA_obs]), where MUniqHW's
      [ok_fuzz_one_w] (at [ns := gnstepA], from the warm heap with no block live) gives its result [call_abs], lps's
      starting table and [fs_end fs0] (the ghost at the end, which [own_g] ties to the kernel model).
    The allocator's [u_malloc_w] is MUniqW's [u_malloc_w_all] (GzMW/MWarmU).  What is left open are
    [ok_fuzz_one_w]'s and [h_fuzz_one_p]'s other premises at the instance: the rows, the write cap, inflateInit2 from
    the warm heap ([u_iinit_w]), a stream's 5 blocks at most, and the write rows' characterizations in the warm form
    under [gnstepA]; and gzclose's progress from the warm heap ([uc_close_w]).  The model's progress (the kit's
    [ImplMA.prog_free]: each node the call reaches has a [gnstepA] step) is proved here ([prog_free_of_twf]: the
    nodes are guarded by [ok_fuzz_one_w], [nsafe] by [h_fuzz_one_p]), and [model_g] moves it to the config's model
    by [prog_free_obs]; it is no longer a premise (PROG_G in place). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling MState RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness GzioNodesFO GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MStdio MOwn MDriver MSafeFO MApiS MHarnessP MHarness MOkP MOkPP MUniqA MUniqH MUniqW MUniqHW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzMW Require Import MWarm MWarmE.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzObsB GzWarmTB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import D_defs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** A kernel model with the driver's fd table and file system [fs0], nothing else open, nothing mapped lazily:
    [warm_exists] applies there. *)
Definition mo_at (fs0 : Fs) : Model :=
  mkModel fds0 (mkVmMapsFull [] [] [] (Z_to_bv 64 0) (Z_to_bv 64 0) 0 (Z_to_bv 64 0) (Z_to_bv 64 0)) IEof fs0 None None None.

Lemma mo_at_ok : forall fs0, minv (mo_at fs0) /\ m_halted (mo_at fs0) = None /\ m_fds (mo_at fs0) = fds0
  /\ m_fs (mo_at fs0) = fs0.
Proof.
  intros fs0. split; [| split; [reflexivity| split; reflexivity]].
  unfold minv.
  assert (EF : m_fds (mo_at fs0) = fds0) by reflexivity.
  assert (ET : m_tid (mo_at fs0) = None) by reflexivity.
  assert (EL : m_vm_lazy (mo_at fs0) = []) by reflexivity.
  assert (EM : m_vm_materialized (mo_at fs0) = []) by reflexivity.
  rewrite EF, ET, EL, EM.
  assert (NF : forall k e, fd_lookup fds0 k = Some e -> (exists c, e = FdChannel c) /\ bv_unsigned k < 3).
  { intros k e H. unfold fds0 in H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k) eqn:E0.
    { apply bv_eqb_eq in E0. subst k. injection H as <-. split; [eexists; reflexivity| vm_compute; reflexivity]. }
    destruct (bv_eqb (Z_to_bv 64 1) k) eqn:E1.
    { apply bv_eqb_eq in E1. subst k. injection H as <-. split; [eexists; reflexivity| vm_compute; reflexivity]. }
    destruct (bv_eqb (Z_to_bv 64 2) k) eqn:E2.
    { apply bv_eqb_eq in E2. subst k. injection H as <-. split; [eexists; reflexivity| vm_compute; reflexivity]. }
    discriminate H. }
  assert (NC : forall k e, fd_lookup fds0 k = Some e -> forall (P : Prop), (forall c, e <> FdChannel c) -> P).
  { intros k e H P Hn. destruct (NF k e H) as ((c & Ec) & _). exfalso. exact (Hn c Ec). }
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [intros k c H; exact (proj2 (NF k _ H))|].
  split; [intros k p off H; apply (NC k _ H); intros c E; discriminate E|].
  split; [intros k p off H; apply (NC k _ H); intros c E; discriminate E|].
  split; [intros k p off H; apply (NC k _ H); intros c E; discriminate E|].
  split; [intros k p off H; apply (NC k _ H); intros c E; discriminate E|].
  split; [intros t H; discriminate H|].
  split; [intros k sk H; apply (NC k _ H); intros c E; discriminate E|].
  split; [intros k i w H; apply (NC k _ H); intros c E; discriminate E|].
  split; [intros k rd wr H; apply (NC k _ H); intros c E; discriminate E|].
  split; [intros k H; apply (NC k _ H); intros c E; discriminate E|].
  split; [reflexivity|]. split; [reflexivity|]. split; [intros k ? ? ? H; apply (NC k _ H); intros c E; discriminate E|]. split; [intros k ? H; apply (NC k _ H); intros ? E; discriminate E|]. split; [intros k ? H; apply (NC k _ H); intros ? E; discriminate E|]. split; [intros k ? ? H; apply (NC k _ H); intros ? E; discriminate E|]. reflexivity.
Qed.

(** The model state at the harness's entry: the warm heap [cs], no brk, stdout empty, lps's starting fd table and
    [fs0]. *)
Definition s_at (cs : mstate) (fs0 : Fs) : GSt := mkGSt (mkPS cs 0 (0, 0) stdout_init) md_fds0 fs0.

Lemma s_at_gfd : forall cs fs0, gfd_ok (s_at cs fs0).
Proof.
  intros cs fs0. apply gfd_ok_nofile. intros w p off. unfold s_at. cbn [gs_fds]. unfold md_fds0. cbn [fd_lookup].
  repeat split; intros E; repeat match type of E with context [if ?b then _ else _] => destruct b end; discriminate E.
Qed.


(** A guarded node, [nsafe] at a model with lps's invariant, has a [gnstepA] step: a file node at an fd 3 .. 2^32 - 1
    names no channel ([minv_fd_cases]), so lps answers it; an open or unlinkat has a forced-only answer
    ([GzioNodesMF.fo_exists]). *)
Lemma gnodeb_step : forall n mo, gnodeb n = true -> minv mo -> nsafe n mo ->
  exists rsp mo' evs, gnstepA n mo rsp mo' evs.
Proof.
  intros n mo Hg Hm Hs.
  enough (H : exists rsp mo' evs, GzioNodesFO.nstep_fo n mo rsp mo' evs).
  { destruct H as (rsp & mo' & evs & H). exists rsp, mo', evs.
    split; [destruct n; first [reflexivity| discriminate Hg]| split; [exact H| exact Hs]]. }
  destruct (file_nodeb n) eqn:Ef; [exact (fo_exists n mo Ef Hs)|].
  enough (H : exists rsp mo' evs, nstep n mo rsp mo' evs).
  { destruct H as (rsp & mo' & evs & H). exists rsp, mo', evs.
    destruct (fs_node_errnos n) as [es|] eqn:Ees;
      [| apply (GzioNodesFO.nstep_fo_plain n mo rsp mo' evs Ees); exact H].
    (* one answer each
       ([mf_writef_det] / [mf_writer_det]), so no spurious refusal *)
    split; [exact H|]. unfold GzioNodesFO.fs_spurious. rewrite Ees. intros (Hin & rsp2 & mo2 & evs2 & H2 & Hout).
    destruct n; cbn [fs_node_errnos] in Ees; try discriminate Ees; try discriminate Ef.
    all: first [ rewrite (mf_writef_det _ _ _ _ _ _ _ _ _ H H2) in Hin
               | rewrite (mf_writer_det _ _ _ _ _ _ _ _ _ H H2) in Hin ];
         rewrite Hin in Hout; discriminate Hout. }
  assert (Hfd : forall fd e, 3 <= fd < 2 ^ 32 -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some e ->
            e = FdDir \/ (exists p off d, e = FdFile p off /\ fs_lookup (m_fs mo) p = Some d) \/
            (exists p off d, (e = FdFileW p off \/ e = FdFileA p off) /\ fs_lookup (m_fs mo) p = Some d)).
  { intros fd e Hr He. destruct (minv_fd_cases mo _ e Hm He) as [(c & _ & Hc)|H]; [| exact H].
    rewrite unsigned_lit in Hc by lia. lia. }
  destruct n as [fd bufs|path|fd buf cnt|fd|fd req| |code|req|a l p f|a l|a l p|path fl|fd bs|fd off wh|fd|path rm| |fdr nr];
    cbn [gnodeb] in Hg; try discriminate Hg; try discriminate Ef;
    repeat match goal with H : andb _ _ = true |- _ => apply andb_prop in H; destruct H end;
    repeat match goal with
           | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
           | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
           end; cbn [nstep].
  - (* NRead *)
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:He;
      [| exists (efferr EBADF), mo, []; split; [reflexivity| split; reflexivity]].
    destruct (Hfd fd e ltac:(lia) He) as [->|[(p & off & d & -> & Hd)|(p & off & d & [->| ->] & Hd)]].
    + exists (efferr EISDIR), mo, []. split; [reflexivity| split; reflexivity].
    + (* file read has no position test *)
      rewrite Hd. cbv zeta. do 2 eexists. exists []. split; [reflexivity| split; reflexivity].
    + exists (efferr EBADF), mo, []. split; [reflexivity| split; reflexivity].
    + exists (efferr EBADF), mo, []. split; [reflexivity| split; reflexivity].
  - (* NClose *)
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|];
      [exists (eff0 (Z_to_bv 64 0)), (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo), []
      | exists (efferr EBADF), mo, []]; (split; [reflexivity| split; [lia| split; reflexivity]]).
  - (* NWriteF *)
    unfold write_res. cbv zeta.
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:He;
      [| exists (efferr EBADF), mo, []; split; [reflexivity| split; reflexivity]].
    destruct (Hfd fd e ltac:(lia) He) as [->|[(p & off & d & -> & Hd)|(p & off & d & [->| ->] & Hd)]].
    + exists (efferr EBADF), mo, []. split; [reflexivity| split; reflexivity].
    + exists (efferr EBADF), mo, []. split; [reflexivity| split; reflexivity].
    + rewrite Hd. do 2 eexists. exists []. split; [reflexivity| split; reflexivity].
    + rewrite Hd. repeat match goal with |- context [if ?b then _ else _] => destruct b end;
        do 2 eexists; exists []; (split; [reflexivity| split; reflexivity]).
  - (* NLseek *)
    unfold lseek_res. cbv zeta.
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:He;
      [| exists (efferr EBADF), mo, []; split; [reflexivity| split; reflexivity]].
    cbn [nsafe] in Hs. rewrite He in Hs.
    destruct (Hfd fd e ltac:(lia) He) as [->|[(p & off' & d & -> & Hd)|(p & off' & d & [->| ->] & Hd)]];
      [exfalso; exact (Hs eq_refl)| | |]; cbn [fe_file]; rewrite Hd;
      destruct (lseek_base_some wh off' (len_word d) ltac:(lia)) as (base & Eb); rewrite Eb;
      match goal with |- context [match ?x with None => _ | Some _ => _ end] => destruct x end;
      do 2 eexists; exists []; (split; [reflexivity| split; reflexivity]).
  - (* NFcntl *)
    do 2 eexists. exists []. split; [reflexivity| split; reflexivity].
  - (* NCloseNeg *)
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 (2 ^ 32 - 1))) as [e|];
      do 2 eexists; exists []; (split; [reflexivity| split; reflexivity]).
Qed.

(** So a path of guarded, [nsafe] nodes from [minv] has a step at each node. *)
Lemma prog_free_of_twf : forall {R} (t : itree node R) mo (P : R -> Model -> Prop),
  twf_fo t mo P -> minv mo -> m_halted mo = None -> progf gnstepA t mo -> ImplMA.prog_free node gnstepA t mo.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P Ht Hm Hh Hp; cbn [twf_fo progf] in Ht, Hp;
    cbn [ImplMA.prog_free].
  - exact I.
  - destruct Ht as [Hs Hk]. destruct Hp as [Hg Hpk]. split; [exact (gnodeb_step n mo Hg Hm Hs)|].
    intros rsp mo' evs Hst. pose proof (gnstepA_fo _ _ _ _ _ Hst) as Hfo.
    destruct (minv_preserved n mo rsp mo' evs Hm Hh Hs (GzioNodesFO.nstep_fo_sub _ _ _ _ _ Hfo)) as [Hh' Hm'].
    exact (IH rsp mo' P (Hk rsp mo' evs Hfo) Hm' Hh' (Hpk rsp mo' evs Hst)).
  - intros bs. exact (IH bs mo P (Ht bs) Hm Hh (Hp bs)).
Qed.

Section ModelG.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : MHandle.ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Variable out : list Z -> Monad.M GSt unit.
Variable dvalid : Z -> Z -> bool.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation hops := (hzops out).
Local Notation G := (gzst gptr DS IS).

Hypothesis ROWS : api_rows dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                    d_end i_init2 i_inflate i_reset i_end gfuel.
Hypothesis PF80 : pf80 vsnprintf.
Variables OB WMAX : Z.
Hypothesis OB0 : forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= OB.
Hypothesis WC : forall k, 0 <= k <= KMAX -> wcost k <= WMAX.
Hypothesis WMAX_nn : 0 <= WMAX.
Hypothesis CAP : OB + 3 * WMAX < WFILE_MAX.
Hypothesis U_IINIT_W : u_iinit_w iblocks i_init2 gnstepA.
Hypothesis DB_LEN : forall d, (length (dblocks d) <= 5)%nat.
Hypothesis IB_LEN : forall i, (length (iblocks i) <= 5)%nat.
(* (b') GzM layer (b68's MUniqHW): ok_fuzz_one_w also takes inflateReset's block law, met by the instance. *)
Hypothesis IRES_BLK : forall is, MHandle.iblk iblocks (i_reset is) = MHandle.iblk iblocks is.
Local Notation UW f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                          d_end i_init2 i_inflate i_reset i_end gfuel gnstepA dvalid).
Hypothesis UW_PUTC_W : UW uw_putc_w.
Hypothesis UW_PUTS_W : UW uw_puts_w.
Hypothesis UW_FWRITE_W : UW uw_fwrite_w.
Hypothesis UW_FLUSH_W : UW uw_flush_w.
Hypothesis UW_SETPARAMS_W : UW uw_setparams_w.
Hypothesis UW_PRINTF_W : UW uw_printf_w.
Hypothesis UC_CLOSE_W : uc_close_w dblocks iblocks dsinv obound strerror vsnprintf d_init2 d_deflate d_reset d_params
                         d_end i_init2 i_inflate i_reset i_end gfuel gnstepA OB WMAX.

Theorem model_g : forall fs0 (d : list Z), gz_fs_ok fs0 -> Forall (fun x => 0 <= x < 256) d ->
  exists s : GSt, gfd_ok s /\ warm [] (ps_m (gs_p s)) /\ forall mo, m_fds mo = fds0 -> m_fs mo = fs0 ->
    @ImplMA.unr_free node gnstepA (Z * GSt) (fuzz_one_p gops hops gfuel d s) mo
    /\ ImplMA.prog_free node gnstepA (fuzz_one_p gops hops gfuel d s) mo
    /\ forall a s' mo1, tpath gnstepA (fuzz_one_p gops hops gfuel d s) mo [] (Ok (a, s')) mo1 ->
         a = call_abs dvalid vsnprintf d fs0 /\ m_fds mo1 = fds0 /\ m_fs mo1 = fs_end fs0.
Proof using ROWS PF80 OB0 WC WMAX_nn CAP U_IINIT_W DB_LEN IB_LEN IRES_BLK UW_PUTC_W UW_PUTS_W UW_FWRITE_W UW_FLUSH_W
  UW_SETPARAMS_W UW_PRINTF_W UC_CLOSE_W.
  intros fs0 d HFS Hd.
  destruct warm_exists as (cs & L & HW & HCR & HKL).
  destruct (mo_at_ok fs0) as (MI0 & MH0 & MF0 & MS0).
  destruct (HKL CE__ 0 (mo_at fs0) MI0 MH0) as (mo' & EF' & ES' & KL').
  set (s := s_at cs fs0).
  assert (HI : hinv [] s mo').
  { split; [| split; [reflexivity| exact HFS]].
    unfold own_g, OWN. split; [exists L; split; [exact HCR|]; split; [exact KL'| intros x []]|].
    split; [constructor|]. unfold Gg. split; [unfold so_ok, zlength; cbn; unfold STDOUT_BUFSIZ; lia|].
    split; [rewrite EF', MF0; reflexivity| rewrite ES', MS0; reflexivity]. }
  exists s. split; [apply s_at_gfd|]. split; [exact HW|].
  pose proof (h_fuzz_one_p dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                d_end i_init2 i_inflate i_reset i_end gfuel out ROWS PF80 OB WMAX OB0 WC WMAX_nn CAP [] d Hd s mo' HI)
    as HE.
  pose proof (ok_fuzz_one_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                i_init2 i_inflate i_reset i_end gfuel out gnstepA dvalid ROWS PF80 OB WMAX OB0 WC WMAX_nn CAP gnstepA_fo
                (u_malloc_w_all gnstepA) U_IINIT_W DB_LEN IB_LEN IRES_BLK UW_PUTC_W UW_PUTS_W UW_FWRITE_W UW_FLUSH_W UW_SETPARAMS_W
                UW_PRINTF_W UC_CLOSE_W [] d s Hd HW) as OKW.
  intros mo EF ES. split.
  - apply (unr_free_transfer _ _ mo mo'); [rewrite EF', MF0, EF; reflexivity| rewrite ES', MS0, ES; reflexivity|].
    intros tr mo2 Hp. exact (twf_fo_tpath _ _ _ tr Unr mo2 HE Hp).
  - split.
    { apply (prog_free_obs node gnstepA GzContractsB.obsF
               (fun mo1 mo2 '(conj E1 E2) => conj (eq_sym E1) (eq_sym E2)) gA_nstep_obs _ mo' mo);
        [split; [rewrite EF', MF0, EF| rewrite ES', MS0, ES]; reflexivity|].
      destruct (OWN_minv _ _ _ _ (proj1 HI)) as [MI' MH'].
      exact (prog_free_of_twf _ mo' _ HE MI' MH' (proj2 OKW s mo' (conj eq_refl HI))). }
    intros a s' mo1 Hp.
    assert (HO : GzContractsB.obsF mo mo') by (split; [rewrite EF', MF0, EF| rewrite ES', MS0, ES]; reflexivity).
    destruct (tpath_gA_obs _ _ mo mo' [] (Ok (a, s')) mo1 HO Hp) as (mo1' & Hp' & (EO1 & EO2)).
    destruct (proj1 OKW s mo' [] a s' mo1' (conj eq_refl HI) Hp') as (Ea & Efd & Efs & (HO' & _ & _)).
    destruct (own_g_ghost _ _ _ HO') as (G1 & G2).
    split; [exact Ea|]. split; [rewrite EO1, G1, Efd; reflexivity| rewrite EO2, G2, Efs; reflexivity].
Qed.

End ModelG.
