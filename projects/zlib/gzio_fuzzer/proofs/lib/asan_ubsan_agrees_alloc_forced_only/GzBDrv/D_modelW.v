(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Lib.ITree Lib.Nodes Lib.Ceiling Lib.MState Lib.RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Spec.Prelim Spec.Monad Spec.MSafe Spec.STree Spec.Malloc Spec.Stdio Spec.Prog Spec.KInv Spec.KStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioDecode GzH.GzioHarness GzH.GzioNodesFO GzH.GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzM.MStdio GzM.MOwn GzM.MDriver GzM.MSafeFO GzM.MApiS GzM.MHarnessP GzM.MHarness GzM.MOkP GzM.MOkPP GzM.MUniqA GzM.MUniqH GzM.MUniqW GzM.MUniqHW GzM.MHarnessMF GzM.MUniqSegW0 GzM.MUniqSegW1B GzM.MUniqSegW3B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzMW.MWarm GzMW.MWarmE.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzA.ImplMA GzB.GzContractsB GzA.WPathA GzA.ImplMAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzObsB GzBInst.GzWarmTB GzBInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzADrv.NoOUG GzBDrv.D_modelG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** A [gnstepAW] path moves to a model with the same fds and file system (GzWarmTB's [tpath_gA_obs] at [gnstepAW]). *)
Lemma tpath_gAW_obs : forall R (t : itree node R) mo1 mo2 tr r mo1', GzB.GzContractsB.obsF mo1 mo2 ->
  tpath gnstepAW t mo1 tr r mo1' -> exists mo2', tpath gnstepAW t mo2 tr r mo2' /\ GzB.GzContractsB.obsF mo1' mo2'.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo1 mo2 tr r mo1' Ho Hp; cbn in Hp |- *.
  - destruct Hp as (-> & -> & ->). exists mo2. split; [repeat split | exact Ho].
  - destruct Hp as (rsp & m1 & evs & tr' & Hst & Hp & ->).
    destruct (gAW_nstep_obs _ _ _ _ _ _ Ho Hst) as (m2 & Hst2 & Ho2).
    destruct (IH rsp _ _ _ _ _ Ho2 Hp) as (m3 & Hp3 & Ho3).
    exists m3. split; [| exact Ho3]. exists rsp, m2, evs, tr'.
    split; [exact Hst2|]. split; [exact Hp3 | reflexivity].
  - destruct Hp as (bs & Hp). destruct (IH bs _ _ _ _ _ Ho Hp) as (m3 & Hp3 & Ho3).
    exists m3. split; [exists bs; exact Hp3 | exact Ho3].
Qed.

Section ModelW.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM.MHandle.ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Monad.M GSt Z.
Variable i_init2 : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Monad.M GSt Z.
Variable gfuel : nat.
Variable out : list Z -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Monad.M GSt unit.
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
Hypothesis IRES_BLK : forall is, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM.MHandle.iblk iblocks (i_reset is)
                                 = OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM.MHandle.iblk iblocks is.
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
Hypothesis N_DINIT : forall lv sg, noOUM (d_init2 lv sg).
Hypothesis N_DEND : forall d, noOUM (d_end d).
Hypothesis N_IINIT : noOUM i_init2.
Hypothesis N_IEND : forall i, noOUM (i_end i).
Hypothesis N_IINFL : forall i inb ao, noOUM (i_inflate i inb ao).

(** The reference call and SIM_W (E0's SIMW on this root). *)
Variable rcall : list Z -> list (word * FdEntry) -> Fs.Fs -> list bool ->
  option (Z * list (word * FdEntry) * Fs.Fs * list bool).
Hypothesis SIMW : SIM_W gops gfuel gnstepAW rcall.

Definition rc_of_w (d : list Z) (fs0 : Fs.Fs) (w : list bool) : Z :=
  match rcall d fds0 fs0 w with Some (r, _, _, _) => r | None => 0 end.
Definition fs_of_w (d : list Z) (fs0 : Fs.Fs) (w : list bool) : Fs.Fs :=
  match rcall d fds0 fs0 w with Some (_, _, f, _) => f | None => fs0 end.

Theorem model_w_g : forall fs0 (d : list Z), gz_fs_ok fs0 -> Forall (fun x => 0 <= x < 256) d ->
  exists s : GSt, gfd_ok s /\ warm [] (ps_m (gs_p s)) /\ gs_fds s = fds0 /\ gs_fs s = fs0 /\
    forall mo, m_fds mo = fds0 -> m_fs mo = fs0 ->
    @ImplMA.unr_free node gnstepAW (Z * GSt) (fuzz_one_p gops hops gfuel d s) mo
    /\ ImplMA.prog_free node gnstepAW (fuzz_one_p gops hops gfuel d s) mo
    /\ forall (w : list bool) a s' mo1 w',
         wpathA gnstepAW (fuzz_one_p gops hops gfuel d s) mo w [] (Ok (a, s')) mo1 w' ->
         a = rc_of_w d fs0 w /\ m_fds mo1 = fds0 /\ m_fs mo1 = fs_of_w d fs0 w.
Proof.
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
  exists s. split; [apply s_at_gfd|]. split; [exact HW|]. split; [reflexivity|]. split; [reflexivity|].
  pose proof (h_fuzz_one_p_mf dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                d_end i_init2 i_inflate i_reset i_end gfuel out ROWS PF80 OB WMAX OB0 WC WMAX_nn CAP [] d Hd s mo' HI)
    as HE.
  pose proof (ok_fuzz_one_w_mf dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                d_end i_init2 i_inflate i_reset i_end gfuel out dvalid ROWS PF80 OB WMAX OB0 WC WMAX_nn CAP U_IINIT_W
                DB_LEN IB_LEN IRES_BLK UW_PUTC_W UW_PUTS_W UW_FWRITE_W UW_FLUSH_W UW_SETPARAMS_W UW_PRINTF_W UC_CLOSE_W
                N_DINIT N_DEND N_IINIT N_IEND N_IINFL [] d s Hd HW) as OKW.
  destruct (OWN_minv _ _ _ _ (proj1 HI)) as [MI' MH'].
  intros mo EF ES.
  assert (HO : GzB.GzContractsB.obsF mo mo') by (split; [rewrite EF', MF0, EF| rewrite ES', MS0, ES]; reflexivity).
  split.
  - intros tr mo2 Hp.
    destruct (tpath_gAW_obs _ _ mo mo' tr Unr mo2 HO Hp) as (mo2' & Hp' & _).
    exact (twf_tpath _ _ _ tr Unr mo2' HE (tpath_incl gnstepAW nstep gnstepAW_sub _ _ _ _ _ _ Hp')).
  - split.
    { apply (prog_free_obs node gnstepAW GzB.GzContractsB.obsF
               (fun mo1 mo2 '(conj E1 E2) => conj (eq_sym E1) (eq_sym E2)) gAW_nstep_obs _ mo' mo);
        [split; [rewrite EF', MF0, EF| rewrite ES', MS0, ES]; reflexivity|].
      exact (prog_free_of_twf_mf _ mo' _ HE MI' MH' (proj2 OKW s mo' (conj eq_refl HI))). }
    intros w a s' mo1 w' Hp.
    destruct (wpathA_obs gnstepAW GzB.GzContractsB.obsF gAW_nstep_obs gAW_obs_fdfs _ mo mo' w [] (Ok (a, s')) mo1 w' HO Hp)
      as (mo1' & Hp' & (EO1 & EO2)).
    assert (CP : call_pre_gA s mo').
    { destruct (own_g_ghost _ _ _ (proj1 HI)) as (G1 & G2).
      split; [symmetry; exact G1|]. split; [symmetry; exact G2|].
      rewrite ES', MS0. exact HFS. }
    assert (Hd0 : Forall (fun b => 0 <= b < 256) d) by (eapply Forall_impl; [| exact Hd]; intros x Hx; exact Hx).
    destruct (SIMW out d s mo' w [] a s' mo1' w' Hd0 MI' MH' CP Hp') as (_ & _ & Ecall & CP').
    pose proof (twf_tpath _ _ _ [] (Ok (a, s')) mo1' HE
                  (tpath_incl gnstepAW nstep gnstepAW_sub _ _ _ _ _ _ (wpathA_tpath gnstepAW _ _ _ _ _ _ _ Hp')))
      as ((_ & Hfds' & _) & _).
    rewrite EF', MF0, ES', MS0 in Ecall.
    unfold rc_of_w, fs_of_w. rewrite Ecall.
    split; [reflexivity|]. split.
    + rewrite EO1. destruct CP' as (C1 & _). rewrite <- C1, Hfds'. reflexivity.
    + exact EO2.
Qed.

End ModelW.
