(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate Inflate Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzWrite_m GzRdErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuel GzCloseM GzOpenM GzDopenM GzSeekM GzPut_m GzPrintf_m
  GzFlushM GzSetparamsM GzqM.
Import ListNotations.
Open Scope Z_scope.

 
#[local] Ltac erange_c :=
  unfold GzRdErrno.erange;
  cbv [SysState.ENOENT SysState.EINTR SysState.EIO SysState.EBADF SysState.EAGAIN SysState.ENOMEM SysState.EACCES
       SysState.EFAULT SysState.EEXIST SysState.EINVAL SysState.ENFILE SysState.EMFILE SysState.EFBIG SysState.ENOSPC
       SysState.ESPIPE];
  lia.

 
 
 
Lemma sys_write_erange : forall s e fd src n bn,
  GzRdErrno.erange e -> GzRdErrno.erange (snd (fst (SysState.sys_write s e fd src n bn))).
Proof.
  intros s e fd src n bn R. unfold SysState.sys_write.
  destruct (SysState.tick s SysState.K_WRITE) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|]; cbv zeta;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end); cbn [fst snd];
    first [exact R | erange_c].
Qed.

Lemma sys_open_erange : forall s e fl,
  GzRdErrno.erange e -> GzRdErrno.erange (snd (fst (SysState.sys_open s e fl))).
Proof.
  intros s e fl R. unfold SysState.sys_open.
  destruct (SysState.tick s SysState.K_OPEN) as [en s1]. cbv zeta.
  destruct (negb (SysState.open_check s1 fl =? 0)) eqn:OC.
  - cbn [fst snd]. unfold SysState.open_check in *.
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end); first [exact R | erange_c | idtac].
    all: try (cbn in OC; discriminate OC).
  - destruct (SysState.open_commit s1 fl) as [fd s2].
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end); cbn [fst snd];
      first [exact R | erange_c].
Qed.

Lemma sys_lseek_erange : forall s e fd off wh,
  GzRdErrno.erange e -> GzRdErrno.erange (snd (fst (SysState.sys_lseek s e fd off wh))).
Proof.
  intros s e fd off wh R. unfold SysState.sys_lseek.
  destruct (SysState.tick s SysState.K_LSEEK) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|]; cbv zeta; [|cbn [fst snd]; erange_c].
  repeat (match goal with
          | |- context [if ?c then _ else _] => destruct c
          | |- context [match ?b with Some _ => _ | None => _ end] => destruct b
          end); cbn [fst snd]; first [exact R | erange_c].
Qed.

Lemma sys_close_erange : forall s e fd,
  GzRdErrno.erange e -> GzRdErrno.erange (snd (fst (SysState.sys_close s e fd))).
Proof.
  intros s e fd R. unfold SysState.sys_close.
  destruct (SysState.tick s SysState.K_CLOSE) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|]; cbv zeta;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end); cbn [fst snd];
    first [exact R | erange_c].
Qed.

Lemma sys_fcntl_erange : forall s e fd cmd arg,
  GzRdErrno.erange e -> GzRdErrno.erange (snd (fst (SysState.sys_fcntl s e fd cmd arg))).
Proof.
  intros s e fd cmd arg R. unfold SysState.sys_fcntl.
  destruct (SysState.tick s SysState.K_FCNTL) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|]; cbv zeta;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end); cbn [fst snd];
    first [exact R | erange_c].
Qed.

 
Lemma ek_write : forall garb fd bs, GzRdErrno.ekeep (ZHooksS.gh_write (ZHooksS.hooksS garb) fd bs).
Proof.
  intros garb fd bs. cbn [ZHooksS.gh_write ZHooksS.hooksS].
  apply GzRdErrno.ek_sys_step. intros s e R. apply sys_write_erange. exact R.
Qed.

 
 
 
 
Lemma erange_after_set0 : forall {A : Type} garb (k : unit -> ZIface.SM ZHooksS.zgS A),
  (forall u, GzRdErrno.ekeep (k u)) ->
  forall gh a gh', ZIface.sbind (ZHooksS.gh_set_errno (ZHooksS.hooksS garb) 0) k gh = MRet (a, gh') ->
    GzRdErrno.erange (ZHooksS.gs_errno gh').
Proof.
  intros A garb k K gh a gh' E. unfold ZIface.sbind in E. cbn [ZHooksS.gh_set_errno ZHooksS.hooksS Prog.mbind fst snd] in E.
  refine (K tt _ _ _ _ E). cbn [ZHooksS.gs_errno ZHooksS.gs_with]. erange_c.
Qed.

Lemma write0_erange : forall garb g bs gh r gh',
  GzWrite_m.write0 (ZHooksS.hooksS garb) g bs gh = Prog.MRet (r, gh') -> GzRdErrno.erange (ZHooksS.gs_errno gh').
Proof.
  intros garb g bs gh r gh' E. unfold GzWrite_m.write0 in E.
  refine (erange_after_set0 garb _ _ gh r gh' E). intros u.
  apply GzRdErrno.ek_bind; [apply ek_write | intros ?; apply GzRdErrno.ek_ret].
Qed.

Lemma wr_direct_fail_erange : forall garb fuel g ext gh g' ext' gh',
  GzWrite_m.wr_direct (ZHooksS.hooksS garb) fuel g ext gh = Prog.MRet ((false, g', ext'), gh') ->
  GzRdErrno.erange (ZHooksS.gs_errno gh').
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros g ext gh g' ext' gh' E; cbn [GzWrite_m.wr_direct] in E.
  - unfold ZIface.sret in E. discriminate E.
  - destruct (gz_avail_in g =? 0); [unfold ZIface.sret in E; discriminate E|].
    unfold ZIface.sbind in E.
    lazymatch type of E with
    | context [GzWrite_m.write0 ?h ?g0 ?b gh] =>
        destruct (GzWrite_m.write0 h g0 b gh) as [[[r g1] gh1]|bs k|c|k] eqn:W
    end; cbn [Prog.mbind fst snd] in E; try discriminate E.
    destruct (r <? 0).
    + unfold ZIface.sret in E. injection E as _ _ <-. exact (write0_erange _ _ _ _ _ _ W).
    + destruct (GzWrite_m.in_adv g1 ext r) as [g2 ext2]. exact (IH g2 ext2 gh1 g' ext' gh' E).
Qed.

Lemma wr_out_fail_erange : forall garb fuel g gh g' gh',
  GzWrite_m.wr_out (ZHooksS.hooksS garb) fuel g gh = Prog.MRet ((false, g'), gh') ->
  GzRdErrno.erange (ZHooksS.gs_errno gh').
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros g gh g' gh' E; cbn [GzWrite_m.wr_out] in E.
  - unfold ZIface.sret in E. discriminate E.
  - cbv zeta in E.
    destruct (gz_next g <? GzWrite_m.ptr_off (gz_next_out g)); [|unfold ZIface.sret in E; discriminate E].
    unfold ZIface.sbind in E.
    lazymatch type of E with
    | context [GzWrite_m.write0 ?h ?g0 ?b gh] =>
        destruct (GzWrite_m.write0 h g0 b gh) as [[[r g1] gh1]|bs k|c|k] eqn:W
    end; cbn [Prog.mbind fst snd] in E; try discriminate E.
    destruct (r <? 0).
    + unfold ZIface.sret in E. injection E as _ <-. exact (write0_erange _ _ _ _ _ _ W).
    + exact (IH _ gh1 g' gh' E).
Qed.

Lemma dloop_cowrite_erange : forall garb fuel g ext flush ret gh r g' ext' gh',
  GzWrite_m.dloop (ZHooksS.hooksS garb) fuel g ext flush ret gh = Prog.MRet ((GzWrite_m.CoWrite r, g', ext'), gh') ->
  GzRdErrno.erange (ZHooksS.gs_errno gh').
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros g ext flush ret gh r g' ext' gh' E; cbn [GzWrite_m.dloop] in E.
  - unfold ZIface.sret in E. discriminate E.
  - cbv zeta in E. unfold ZIface.sbind in E.
    lazymatch type of E with
    | context [Prog.mbind ((if ?c then _ else _) gh) _] => destruct c
    end.
    + lazymatch type of E with
      | context [GzWrite_m.wr_out ?h ?fu ?g0 gh] =>
          destruct (GzWrite_m.wr_out h fu g0 gh) as [[[ok g1] gh1]|bs k|c|k] eqn:W
      end; cbn [Prog.mbind fst snd] in E; try discriminate E.
      destruct ok; cbn [negb] in E.
      * repeat match type of E with
               | context [match GzWrite_m.defl_step ?a ?b ?c with _ => _ end] =>
                   destruct (GzWrite_m.defl_step a b c) as [[[g2 ext2] rc] made]
               | context [if ?c then _ else _] => destruct c
               end;
          first [ (unfold ZIface.sret in E; discriminate E) | exact (IH _ _ _ _ _ _ _ _ _ E) ].
      * unfold ZIface.sret in E. injection E as _ _ _ <-. exact (wr_out_fail_erange _ _ _ _ _ _ W).
    + unfold ZIface.sret in E. cbn [Prog.mbind fst snd negb] in E.
      repeat match type of E with
             | context [match GzWrite_m.defl_step ?a ?b ?c with _ => _ end] =>
                 destruct (GzWrite_m.defl_step a b c) as [[[g2 ext2] rc] made]
             | context [if ?c then _ else _] => destruct c
             end;
        first [ (unfold ZIface.sret in E; discriminate E) | exact (IH _ _ _ _ _ _ _ _ _ E) ].
Qed.

 
 
 
 
Ltac ek1 :=
  lazymatch goal with
  | |- GzRdErrno.ekeep (ZIface.sret _) => apply GzRdErrno.ek_ret
  | |- GzRdErrno.ekeep (ZIface.sbind _ _) => apply GzRdErrno.ek_bind; [| intros ?]
  | |- GzRdErrno.ekeep (if ?c then _ else _) => destruct c
  | |- GzRdErrno.ekeep (match ?o with Some _ => _ | None => _ end) => destruct o
  | |- GzRdErrno.ekeep (match ?p with (_, _) => _ end) => destruct p
  | |- GzRdErrno.ekeep (match ?c with GzWrite_m.CoOk => _ | GzWrite_m.CoWrite _ => _ | GzWrite_m.CoCorrupt => _ end) =>
      destruct c
  | |- GzRdErrno.ekeep (ZHooksS.gh_malloc _ _) => apply GzRdErrno.ek_malloc
  | |- GzRdErrno.ekeep (ZHooksS.gh_free _ _) => apply GzRdErrno.ek_hfree
  | |- GzRdErrno.ekeep (ZIface.zalloc _ _ _) => apply GzRdErrno.ek_zalloc
  | |- GzRdErrno.ekeep (ZIface.zfree _ _) => apply GzRdErrno.ek_zfree
  | |- GzRdErrno.ekeep (ZHooksS.gh_write _ _ _) => apply ek_write
  | |- GzRdErrno.ekeep (ZHooksS.gh_errno _) => apply GzRdErrno.ek_errno
  | |- GzRdErrno.ekeep (ZHooksS.gh_set_errno _ _) => apply GzRdErrno.ek_set_errno; erange_c
  end.
Ltac ekK tac := repeat (cbv beta iota zeta; first [tac | ek1]).

 
Lemma try_free_ek : forall garb o, GzRdErrno.ekeep (Deflate.try_free (ZHooksS.gh_z (ZHooksS.hooksS garb)) o).
Proof. intros garb o. unfold Deflate.try_free. ekK fail. Qed.

Lemma end_core_ek : forall garb s, GzRdErrno.ekeep (Deflate.deflateEnd_core (ZHooksS.gh_z (ZHooksS.hooksS garb)) s).
Proof. intros garb s. unfold Deflate.deflateEnd_core. ekK ltac:(apply try_free_ek). Qed.

Lemma dinit14_ek : forall garb zc level method wb ml strategy,
  GzRdErrno.ekeep (Api14.deflateInit2_14_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) zc level method wb ml strategy).
Proof.
  intros garb zc level method wb ml strategy.
  unfold Api14.deflateInit2_14_m, Api14.dinit14_body, Api14.dinit14_k1, Api14.dinit14_k2, Api14.dinit14_k3,
    Api14.dinit14_k4, Api14.dinit14_k5.
  ekK ltac:(first [ apply end_core_ek
                  | match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end ]).
Qed.

Section WriteEk.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  Variable gzerr : gzst -> Z -> option (list Z) -> ZIface.SM ZHooksS.zgS gzst.
  Variable strerr : Z -> list Z.
  Hypothesis GE : forall g e m, GzRdErrno.ekeep (gzerr g e m).

  Lemma write0_ek : forall g bs, GzRdErrno.ekeep (GzWrite_m.write0 hk g bs).
  Proof. intros g bs. unfold GzWrite_m.write0. ekK fail. Qed.

  Lemma wr_direct_ek : forall fuel g ext, GzRdErrno.ekeep (GzWrite_m.wr_direct hk fuel g ext).
  Proof.
    intros fuel. induction fuel as [|f IH]; intros g ext; cbn [GzWrite_m.wr_direct];
      ekK ltac:(first [apply write0_ek | apply IH]).
  Qed.

  Lemma wr_out_ek : forall fuel g, GzRdErrno.ekeep (GzWrite_m.wr_out hk fuel g).
  Proof.
    intros fuel. induction fuel as [|f IH]; intros g; cbn [GzWrite_m.wr_out];
      ekK ltac:(first [apply write0_ek | apply IH]).
  Qed.

  Lemma dloop_ek : forall fuel g ext flush ret, GzRdErrno.ekeep (GzWrite_m.dloop hk fuel g ext flush ret).
  Proof.
    intros fuel. induction fuel as [|f IH]; intros g ext flush ret; cbn [GzWrite_m.dloop];
      ekK ltac:(first [apply wr_out_ek | apply IH]).
  Qed.

  Lemma werr_ek : forall g, GzRdErrno.ekeep (GzWrite_m.werr hk gzerr strerr g).
  Proof using GE. intros g. unfold GzWrite_m.werr. ekK ltac:(apply GE). Qed.

  Lemma init_ek : forall g, GzRdErrno.ekeep (GzWrite_m.gz_init_m hk gzerr g).
  Proof using GE. intros g. unfold GzWrite_m.gz_init_m. ekK ltac:(first [apply GE | apply dinit14_ek]). Qed.

  Lemma comp_tail_ek : forall g ext flush, GzRdErrno.ekeep (GzWrite_m.gz_comp_tail hk gzerr strerr g ext flush).
  Proof using GE. intros g ext flush. unfold GzWrite_m.gz_comp_tail. ekK ltac:(first [apply dloop_ek | apply GE]). Qed.

  Lemma comp_x_ek : forall g ext flush, GzRdErrno.ekeep (GzWrite_m.gz_comp_x hk gzerr strerr g ext flush).
  Proof using GE.
    intros g ext flush. unfold GzWrite_m.gz_comp_x, GzWrite_m.werr.
    ekK ltac:(first [apply init_ek | apply wr_direct_ek | apply comp_tail_ek | apply GE]).
  Qed.

  Lemma comp_ek : forall g flush, GzRdErrno.ekeep (GzWrite_m.gz_comp_m hk gzerr strerr g flush).
  Proof using GE. intros g flush. unfold GzWrite_m.gz_comp_m. ekK ltac:(apply comp_x_ek). Qed.

  Lemma zero_loop_ek : forall fuel first g, GzRdErrno.ekeep (GzWrite_m.zero_loop hk gzerr strerr fuel first g).
  Proof using GE.
    intros fuel. induction fuel as [|f IH]; intros first g; cbn [GzWrite_m.zero_loop];
      ekK ltac:(first [apply comp_ek | apply IH]).
  Qed.

  Lemma zero_ek : forall g, GzRdErrno.ekeep (GzWrite_m.gz_zero_m hk gzerr strerr g).
  Proof using GE.
    intros g. unfold GzWrite_m.gz_zero_m. ekK ltac:(first [apply init_ek | apply comp_ek | apply zero_loop_ek]).
  Qed.

  Lemma wbuf_loop_ek : forall fuel g src len put, GzRdErrno.ekeep (GzWrite_m.wbuf_loop hk gzerr strerr fuel g src len put).
  Proof using GE.
    intros fuel. induction fuel as [|f IH]; intros g src len put; cbn [GzWrite_m.wbuf_loop];
      ekK ltac:(first [apply comp_ek | apply IH]).
  Qed.

  Lemma wdir_loop_ek : forall fuel g src len put, GzRdErrno.ekeep (GzWrite_m.wdir_loop hk gzerr strerr fuel g src len put).
  Proof using GE.
    intros fuel. induction fuel as [|f IH]; intros g src len put; cbn [GzWrite_m.wdir_loop];
      ekK ltac:(first [apply comp_x_ek | apply IH]).
  Qed.

  Lemma write_ek : forall g a src len, GzRdErrno.ekeep (GzWrite_m.gz_write_m hk gzerr strerr g a src len).
  Proof using GE.
    intros g a src len. unfold GzWrite_m.gz_write_m.
    ekK ltac:(first [apply init_ek | apply zero_ek | apply comp_ek | apply wbuf_loop_ek | apply wdir_loop_ek]).
  Qed.

  Lemma gzwrite_ek : forall g a src len, GzRdErrno.ekeep (GzWrite_m.gzwrite_m hk gzerr strerr g a src len).
  Proof using GE.
    intros g a src len. unfold GzWrite_m.gzwrite_m. ekK ltac:(first [apply GE | apply write_ek]).
  Qed.
End WriteEk.

 
Lemma gz_comp_m_errno : forall garb g flush,
  GzRdErrno.ekeep (GzWrite_m.gz_comp_m (ZHooksS.hooksS garb) (GzErrorS.gz_error_h (ZHooksS.hooksS garb))
                     StrError.strerror_m g flush).
Proof. intros garb g flush. exact (comp_ek garb _ _ (GzRdErrno.error_ek garb) g flush). Qed.

Lemma gz_zero_m_errno : forall garb g,
  GzRdErrno.ekeep (GzWrite_m.gz_zero_m (ZHooksS.hooksS garb) (GzErrorS.gz_error_h (ZHooksS.hooksS garb))
                     StrError.strerror_m g).
Proof. intros garb g. exact (zero_ek garb _ _ (GzRdErrno.error_ek garb) g). Qed.

Lemma gz_write_m_errno : forall garb g a src len,
  GzRdErrno.ekeep (GzWrite_m.gz_write_m (ZHooksS.hooksS garb) (GzErrorS.gz_error_h (ZHooksS.hooksS garb))
                     StrError.strerror_m g a src len).
Proof. intros garb g a src len. exact (write_ek garb _ _ (GzRdErrno.error_ek garb) g a src len). Qed.

Lemma gzwrite_m_errno : forall garb g a src len,
  GzRdErrno.ekeep (GzWrite_m.gzwrite_m (ZHooksS.hooksS garb) (GzErrorS.gz_error_h (ZHooksS.hooksS garb))
                     StrError.strerror_m g a src len).
Proof. intros garb g a src len. exact (gzwrite_ek garb _ _ (GzRdErrno.error_ek garb) g a src len). Qed.

Lemma gz_init_m_errno : forall garb g,
  GzRdErrno.ekeep (GzWrite_m.gz_init_m (ZHooksS.hooksS garb) (GzErrorS.gz_error_h (ZHooksS.hooksS garb)) g).
Proof. intros garb g. exact (init_ek garb _ (GzRdErrno.error_ek garb) g). Qed.

Lemma gz_comp_x_errno : forall garb g ext flush,
  GzRdErrno.ekeep (GzWrite_m.gz_comp_x (ZHooksS.hooksS garb) (GzErrorS.gz_error_h (ZHooksS.hooksS garb))
                     StrError.strerror_m g ext flush).
Proof. intros garb g ext flush. exact (comp_x_ek garb _ _ (GzRdErrno.error_ek garb) g ext flush). Qed.

 
 
 
Lemma ek_close : forall garb fd, GzRdErrno.ekeep (ZHooksS.gh_close (ZHooksS.hooksS garb) fd).
Proof.
  intros garb fd. cbn [ZHooksS.gh_close ZHooksS.hooksS].
  apply GzRdErrno.ek_sys_step. intros s e R. apply sys_close_erange. exact R.
Qed.
Lemma ek_open : forall garb path fl md, GzRdErrno.ekeep (ZHooksS.gh_open (ZHooksS.hooksS garb) path fl md).
Proof.
  intros garb path fl md. cbn [ZHooksS.gh_open ZHooksS.hooksS].
  apply GzRdErrno.ek_sys_step. intros s e R. apply sys_open_erange. exact R.
Qed.
Lemma ek_lseek : forall garb fd off wh, GzRdErrno.ekeep (ZHooksS.gh_lseek (ZHooksS.hooksS garb) fd off wh).
Proof.
  intros garb fd off wh. cbn [ZHooksS.gh_lseek ZHooksS.hooksS].
  apply GzRdErrno.ek_sys_step. intros s e R. apply sys_lseek_erange. exact R.
Qed.
Lemma ek_fcntl : forall garb fd cmd arg, GzRdErrno.ekeep (ZHooksS.gh_fcntl (ZHooksS.hooksS garb) fd cmd arg).
Proof.
  intros garb fd cmd arg. cbn [ZHooksS.gh_fcntl ZHooksS.hooksS].
  apply GzRdErrno.ek_sys_step. intros s e R. apply sys_fcntl_erange. exact R.
Qed.

 
Ltac ek1b :=
  first
  [ ek1
  | lazymatch goal with
    | |- GzRdErrno.ekeep (ZHooksS.gh_close _ _) => apply ek_close
    | |- GzRdErrno.ekeep (ZHooksS.gh_open _ _ _ _) => apply ek_open
    | |- GzRdErrno.ekeep (ZHooksS.gh_lseek _ _ _ _) => apply ek_lseek
    | |- GzRdErrno.ekeep (ZHooksS.gh_fcntl _ _ _ _) => apply ek_fcntl
    | |- GzRdErrno.ekeep (match ?x with _ => _ end) => destruct x
    end ].
Ltac ekKb tac := repeat (cbv beta iota zeta; first [tac | ek1b]).

Lemma msg_free_ek : forall garb g, GzRdErrno.ekeep (GzErrorS.gz_msg_free_h (ZHooksS.hooksS garb) g).
Proof. intros garb g. unfold GzErrorS.gz_msg_free_h. ekKb fail. Qed.

Lemma dend_ek : forall garb ds zc, GzRdErrno.ekeep (Deflate.deflateEnd_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) ds zc).
Proof. intros garb ds zc. unfold Deflate.deflateEnd_m. ekKb ltac:(first [apply end_core_ek | apply try_free_ek]). Qed.

Lemma iend_ek : forall garb st zc, GzRdErrno.ekeep (Inflate.inflateEnd_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) st zc).
Proof. intros garb st zc. unfold Inflate.inflateEnd_m. ekKb fail. Qed.

Lemma gzclose_r_m_errno : forall garb g, GzRdErrno.ekeep (GzCloseM.gzclose_r_m (ZHooksS.hooksS garb) g).
Proof.
  intros garb g. unfold GzCloseM.gzclose_r_m, GzCloseM.gzc_strm_end, GzCloseM.gzc_free_buf.
  ekKb ltac:(first [apply msg_free_ek | apply dend_ek | apply iend_ek]).
Qed.

Lemma gzclose_w_m_errno : forall garb g, GzRdErrno.ekeep (GzCloseM.gzclose_w_m (ZHooksS.hooksS garb) g).
Proof.
  intros garb g. unfold GzCloseM.gzclose_w_m, GzCloseM.gzc_zero, GzCloseM.gzc_comp, GzCloseM.gzc_strm_end,
    GzCloseM.gzc_free_buf.
  ekKb ltac:(first [apply gz_zero_m_errno | apply gz_comp_m_errno | apply msg_free_ek | apply dend_ek | apply iend_ek]).
Qed.

Lemma gzclose_m_errno : forall garb g, GzRdErrno.ekeep (GzCloseM.gzclose_m (ZHooksS.hooksS garb) g).
Proof.
  intros garb g. unfold GzCloseM.gzclose_m. ekKb ltac:(first [apply gzclose_r_m_errno | apply gzclose_w_m_errno]).
Qed.

Lemma gz_open_m_errno : forall garb path fd mode, GzRdErrno.ekeep (GzOpenM.gz_open_m (ZHooksS.hooksS garb) path fd mode).
Proof.
  intros garb path fd mode. unfold GzOpenM.gz_open_m, GzOpenM.gz_open_tail, GzOpenM.gz_fd_flags. ekKb fail.
Qed.

Lemma gzopen_m_errno : forall garb path mode, GzRdErrno.ekeep (GzOpenM.gzopen_m (ZHooksS.hooksS garb) path mode).
Proof. intros garb path mode. unfold GzOpenM.gzopen_m. apply gz_open_m_errno. Qed.

Lemma gzdopen_m_errno : forall garb fd mode, GzRdErrno.ekeep (GzDopenM.gzdopen_m (ZHooksS.hooksS garb) fd mode).
Proof. intros garb fd mode. unfold GzDopenM.gzdopen_m. ekKb ltac:(apply gz_open_m_errno). Qed.

Lemma gzrewind_m_errno : forall garb g, GzRdErrno.ekeep (GzSeekM.gzrewind_m (ZHooksS.hooksS garb) g).
Proof. intros garb g. unfold GzSeekM.gzrewind_m. ekKb ltac:(apply msg_free_ek). Qed.

Lemma gzseek64_m_errno : forall garb g offset whence,
  GzRdErrno.ekeep (GzSeekM.gzseek64_m (ZHooksS.hooksS garb) g offset whence).
Proof.
  intros garb g offset whence. unfold GzSeekM.gzseek64_m.
  ekKb ltac:(first [apply msg_free_ek | apply gzrewind_m_errno]).
Qed.

Lemma gzflush_m_errno : forall garb g flush, GzRdErrno.ekeep (GzFlushM.gzflush_m (ZHooksS.hooksS garb) g flush).
Proof.
  intros garb g flush. unfold GzFlushM.gzflush_m.
  ekKb ltac:(first [apply GzRdErrno.error_ek | apply gz_zero_m_errno | apply gz_comp_m_errno]).
Qed.

Lemma gzsetparams_m_errno : forall garb g level strategy,
  GzRdErrno.ekeep (GzSetparamsM.gzsetparams_m (ZHooksS.hooksS garb) (GzErrorS.gz_error_h (ZHooksS.hooksS garb))
                     StrError.strerror_m g level strategy).
Proof.
  intros garb g level strategy. unfold GzSetparamsM.gzsetparams_m.
  ekKb ltac:(first [apply GzRdErrno.error_ek | apply gz_zero_m_errno | apply gz_comp_m_errno]).
Qed.

Lemma gzfwrite_m_errno : forall garb g a src size nitems,
  GzRdErrno.ekeep (GzPut_m.gzfwrite_m (ZHooksS.hooksS garb) g a src size nitems).
Proof.
  intros garb g a src size nitems. unfold GzPut_m.gzfwrite_m.
  ekKb ltac:(first [apply GzRdErrno.error_ek | apply gz_write_m_errno]).
Qed.

Lemma gzputc_m_errno : forall garb g a c, GzRdErrno.ekeep (GzPut_m.gzputc_m (ZHooksS.hooksS garb) g a c).
Proof.
  intros garb g a c. unfold GzPut_m.gzputc_m.
  ekKb ltac:(first [apply GzRdErrno.error_ek | apply gz_zero_m_errno | apply gz_write_m_errno]).
Qed.

Lemma gzputs_m_errno : forall garb g a str, GzRdErrno.ekeep (GzPut_m.gzputs_m (ZHooksS.hooksS garb) g a str).
Proof.
  intros garb g a str. unfold GzPut_m.gzputs_m.
  ekKb ltac:(first [apply GzRdErrno.error_ek | apply gz_write_m_errno]).
Qed.

Lemma vacate_x_errno : forall garb g, GzRdErrno.ekeep (GzPrintf_m.vacate_x (ZHooksS.hooksS garb) g).
Proof. intros garb g. unfold GzPrintf_m.vacate_x. ekKb ltac:(apply gz_comp_x_errno). Qed.

Lemma gzv_stall_errno : forall garb g, GzRdErrno.ekeep (GzPrintf_m.gzv_stall (ZHooksS.hooksS garb) g).
Proof. intros garb g. unfold GzPrintf_m.gzv_stall. ekKb ltac:(apply GzRdErrno.error_ek). Qed.

Lemma gzv_tail_errno : forall garb g r, GzRdErrno.ekeep (GzPrintf_m.gzv_tail (ZHooksS.hooksS garb) g r).
Proof.
  intros garb g r. unfold GzPrintf_m.gzv_tail. ekKb ltac:(first [apply vacate_x_errno | apply gzv_stall_errno]).
Qed.

Lemma gzvprintf_x_errno : forall garb g0 out r, GzRdErrno.ekeep (GzPrintf_m.gzvprintf_x (ZHooksS.hooksS garb) g0 out r).
Proof.
  intros garb g0 out r. unfold GzPrintf_m.gzvprintf_x.
  ekKb ltac:(first [ apply GzRdErrno.error_ek | apply gz_init_m_errno | apply gz_zero_m_errno | apply vacate_x_errno
                   | apply gzv_stall_errno | apply gzv_tail_errno ]).
Qed.

Lemma gzprintf_x_errno : forall garb g0 fmt args, GzRdErrno.ekeep (GzPrintf_m.gzprintf_x (ZHooksS.hooksS garb) g0 fmt args).
Proof. intros garb g0 fmt args. unfold GzPrintf_m.gzprintf_x. ekKb ltac:(apply gzvprintf_x_errno). Qed.

Lemma gzclearerr_hm_errno : forall garb g, GzRdErrno.ekeep (GzqM.gzclearerr_hm (ZHooksS.hooksS garb) g).
Proof. intros garb g. unfold GzqM.gzclearerr_hm. ekKb ltac:(apply GzRdErrno.error_ek). Qed.

Lemma gzdirect_hm_errno : forall garb g, GzRdErrno.ekeep (GzqM.gzdirect_hm (ZHooksS.hooksS garb) g).
Proof. intros garb g. unfold GzqM.gzdirect_hm. ekKb ltac:(apply GzRdErrno.look_ek). Qed.
