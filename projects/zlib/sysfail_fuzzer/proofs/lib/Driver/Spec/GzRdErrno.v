(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateSync InflateHead GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzReadFuel GzRdOpsM GzGetsM.
Import ListNotations.
Open Scope Z_scope.

 
Definition erange (e : Z) : Prop := - 2 ^ 31 <= e < 2 ^ 31.
Definition ekeep {A : Type} (m : ZIface.SM ZHooksS.zgS A) : Prop :=
  forall gh a gh', erange (ZHooksS.gs_errno gh) -> m gh = MRet (a, gh') -> erange (ZHooksS.gs_errno gh').

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation err := (@GzErrorS.gz_error_h).

 
Section Stmts.
  #[local] Abbreviation hk garb := (ZHooksS.hooksS garb).
  Definition gz_load_errno_stmt : Prop :=
    forall garb g len, ekeep (GzReadM.gz_load_m strerr err (hk garb) g len).
  Definition gz_avail_errno_stmt : Prop :=
    forall garb g, ekeep (GzReadM.gz_avail_m strerr err (hk garb) g).
  Definition rd_look_errno_stmt : Prop :=
    forall garb g, ekeep (GzReadFuel.rd_look strerr (hk garb) g).
  Definition rd_decomp_errno_stmt : Prop :=
    forall garb c g tgt n, ekeep (GzReadFuel.rd_decomp strerr c (hk garb) g tgt n).
  Definition gz_fetch_errno_stmt : Prop :=
    forall garb c fuel g, ekeep (GzReadM.gz_fetch_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) (hk garb) fuel g).
  Definition gz_skip_errno_stmt : Prop :=
    forall garb c sfuel ffuel g, ekeep (GzReadM.gz_skip_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) (hk garb) sfuel ffuel g).
  Definition gz_read_errno_stmt : Prop :=
    forall garb c fuel sfuel ffuel len g,
      ekeep (GzReadM.gz_read_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) (hk garb) fuel sfuel ffuel len g).
  Definition gzread_errno_stmt : Prop :=
    forall garb c fuel sfuel ffuel len g,
      ekeep (GzReadM.gzread_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) (hk garb) fuel sfuel ffuel len g).
  Definition gzgetc_errno_stmt : Prop :=
    forall garb c fuel sfuel ffuel g, ekeep (GzRdOpsM.gzgetc_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) (hk garb) fuel sfuel ffuel g).
  Definition gzfread_errno_stmt : Prop :=
    forall garb c fuel sfuel ffuel size nitems g,
      ekeep (GzRdOpsM.gzfread_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) (hk garb) fuel sfuel ffuel size nitems g).
  Definition gzungetc_errno_stmt : Prop :=
    forall garb c sfuel ffuel ch g, ekeep (GzRdOpsM.gzungetc_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) (hk garb) sfuel ffuel ch g).
  Definition gzgets_errno_stmt : Prop :=
    forall garb c sfuel ffuel len g, ekeep (GzGetsM.gzgets_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) (hk garb) sfuel ffuel len g).
End Stmts.

 
Lemma ek_ret : forall {A : Type} (a : A), ekeep (ZIface.sret a).
Proof. intros A a gh a' gh' R E. unfold ZIface.sret in E. injection E as _ <-. exact R. Qed.

Lemma ek_bind : forall {A B : Type} (m : ZIface.SM ZHooksS.zgS A) (k : A -> ZIface.SM ZHooksS.zgS B),
  ekeep m -> (forall a, ekeep (k a)) -> ekeep (ZIface.sbind m k).
Proof.
  intros A B m k Hm Hk gh b gh2 R E. unfold ZIface.sbind in E.
  destruct (m gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind fst snd] in E; try discriminate.
  exact (Hk a _ _ _ (Hm _ _ _ R E1) E).
Qed.

#[local] Ltac erange_c :=
  unfold erange; split; vm_compute; first [reflexivity | let X := fresh in intro X; discriminate X].

 
Lemma ek_alloc : forall garb req, ekeep (ZHooksS.tramp_alloc req garb).
Proof.
  intros garb req gh a gh' R E. unfold ZHooksS.tramp_alloc in E. cbv zeta in E.
  match type of E with context [if ?c then _ else _] => destruct c end;
    injection E as _ <-; cbn [ZHooksS.gs_errno ZHooksS.gs_with]; [erange_c | exact R].
Qed.

Lemma ek_free : forall b, ekeep (ZHooksS.tramp_free b).
Proof. intros b gh a gh' R E. unfold ZHooksS.tramp_free in E. injection E as _ <-. exact R. Qed.

 
Lemma sys_read_errno : forall s e fd n bn, erange e -> erange (snd (fst (fst (SysState.sys_read s e fd n bn)))).
Proof.
  intros s e fd n bn R. unfold SysState.sys_read.
  destruct (SysState.tick s SysState.K_READ) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|]; cbv zeta;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end); cbn [fst snd];
    first [exact R | erange_c].
Qed.

Lemma ek_read_step : forall fd n, ekeep (ZHooksS.sys_read_step fd n).
Proof.
  intros fd n gh a gh' R E. unfold ZHooksS.sys_read_step in E.
  pose proof (sys_read_errno (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false R) as X.
  destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false) as [[[r e'] bs] s'].
  cbn [fst snd] in X. injection E as _ <-. exact X.
Qed.

Lemma ek_malloc : forall garb n, ekeep (ZHooksS.gh_malloc (ZHooksS.hooksS garb) n).
Proof. intros garb n. exact (ek_alloc garb n). Qed.
Lemma ek_hfree : forall garb b, ekeep (ZHooksS.gh_free (ZHooksS.hooksS garb) b).
Proof. intros garb b. exact (ek_free b). Qed.
Lemma ek_read : forall garb fd n, ekeep (ZHooksS.gh_read (ZHooksS.hooksS garb) fd n).
Proof. intros garb fd n. exact (ek_read_step fd n). Qed.
Lemma ek_errno : forall garb, ekeep (ZHooksS.gh_errno (ZHooksS.hooksS garb)).
Proof. intros garb gh a gh' R E. cbn in E. injection E as _ <-. exact R. Qed.
Lemma ek_set_errno : forall garb v, erange v -> ekeep (ZHooksS.gh_set_errno (ZHooksS.hooksS garb) v).
Proof. intros garb v V gh a gh' R E. cbn in E. injection E as _ <-. exact V. Qed.
Lemma ek_zalloc : forall garb n s, ekeep (ZIface.zalloc (ZHooksS.gh_z (ZHooksS.hooksS garb)) n s).
Proof. intros garb n s. exact (ek_alloc garb (ZHooksD.req_zc n s)). Qed.
Lemma ek_zfree : forall garb b, ekeep (ZIface.zfree (ZHooksS.gh_z (ZHooksS.hooksS garb)) b).
Proof. intros garb b. exact (ek_free b). Qed.

 
#[local] Ltac ek_go :=
  repeat (cbv beta iota zeta;
    match goal with
    | |- ekeep (ZIface.sret _) => apply ek_ret
    | |- ekeep (ZIface.sbind _ _) => apply ek_bind
    | |- ekeep (ZIface.zalloc _ _ _) => apply ek_zalloc
    | |- ekeep (ZIface.zfree _ _) => apply ek_zfree
    | |- ekeep (ZHooksS.gh_malloc _ _) => apply ek_malloc
    | |- ekeep (ZHooksS.gh_free _ _) => apply ek_hfree
    | |- ekeep (ZHooksS.gh_read _ _ _) => apply ek_read
    | |- ekeep (ZHooksS.gh_errno _) => apply ek_errno
    | |- ekeep (ZHooksS.gh_set_errno _ _) => apply ek_set_errno; erange_c
    | |- ekeep (match ?x with _ => _ end) => destruct x
    | |- forall _, _ => intros ?
    end).

 
Lemma reset2_ek : forall garb s z wb,
  ekeep (Inflate.inflateReset2 InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) s z wb).
Proof. intros garb s z wb. unfold Inflate.inflateReset2. ek_go. Qed.

Lemma init2_ek : forall garb zc wb,
  ekeep (Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) zc wb).
Proof. intros garb zc wb. unfold Inflate.inflateInit2_m. ek_go. all: apply reset2_ek. Qed.

Lemma resetH_ek : forall garb st z, ekeep (InflateSync.inflateResetH_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) st z).
Proof. intros garb st z. unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH. ek_go. Qed.

Lemma updatewindow_ek : forall garb s src e cp,
  ekeep (Inflate.updatewindow (ZHooksS.gh_z (ZHooksS.hooksS garb)) s src e cp).
Proof. intros garb s src e cp. unfold Inflate.updatewindow. ek_go. Qed.

Lemma leave_ek : forall garb fl w, ekeep (InflateHead.inf_leave_h (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl w).
Proof. intros garb fl w. unfold InflateHead.inf_leave_h. ek_go. all: apply updatewindow_ek. Qed.

Lemma hm_ek : forall garb st zc fl hd,
  ekeep (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) st zc fl hd).
Proof. intros garb st zc fl hd. unfold InflateHead.inflate_hm. ek_go. all: apply leave_ek. Qed.



Lemma ek_sys_step : forall {A : Type} (f : SysState.sysS -> Z -> A * Z * SysState.sysS),
  (forall s e, erange e -> erange (snd (fst (f s e)))) -> ekeep (ZHooksS.sys_step f).
Proof.
  intros A f F gh a gh' R E. unfold ZHooksS.sys_step in E.
  pose proof (F (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) R) as X.
  destruct (f (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh)) as [[r e'] s'].
  cbn [fst snd] in X. injection E as _ <-. exact X.
Qed.

 
Section ReadEk.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).

  Lemma error_ek : forall g e m, ekeep (GzErrorS.gz_error_h hk g e m).
  Proof. intros g e m. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h. ek_go. Qed.

   
  Lemma load_loop_ek : forall fuel fd len acc, ekeep (GzReadM.gz_load_loop hk fuel fd len acc).
  Proof. induction fuel as [|f IH]; intros fd len acc; cbn [GzReadM.gz_load_loop]; ek_go; apply IH. Qed.

  Lemma load_ek : forall g len, ekeep (GzReadM.gz_load_m strerr err hk g len).
  Proof. intros g len. unfold GzReadM.gz_load_m. ek_go; first [apply load_loop_ek | apply error_ek]. Qed.

  Lemma avail_ek : forall g, ekeep (GzReadM.gz_avail_m strerr err hk g).
  Proof. intros g. unfold GzReadM.gz_avail_m. ek_go; apply load_ek. Qed.

  Lemma look_ek : forall g, ekeep (GzReadFuel.rd_look strerr hk g).
  Proof.
    intros g. unfold GzReadFuel.rd_look, GzReadM.gz_look_m, GzReadM.gz_look_alloc, GzReadM.gz_inf_reset, GzReadM.gz_free_opt.
    ek_go; first [apply avail_ek | apply error_ek | apply init2_ek | apply resetH_ek].
  Qed.

  Lemma decomp_loop_ek : forall fuel had ret acc g, ekeep (GzReadM.gz_decomp_loop strerr err hk fuel had ret acc g).
  Proof.
    induction fuel as [|f IH]; intros had ret acc g; cbn [GzReadM.gz_decomp_loop];
      ek_go; first [apply IH | apply avail_ek | apply error_ek | apply hm_ek].
  Qed.

  Lemma decomp_ek : forall c g tgt n, ekeep (GzReadFuel.rd_decomp strerr c hk g tgt n).
  Proof. intros c g tgt n. unfold GzReadFuel.rd_decomp, GzReadM.gz_decomp_m. ek_go; apply decomp_loop_ek. Qed.

  Lemma fetch_loop_ek : forall c fuel g,
    ekeep (GzReadM.gz_fetch_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) hk fuel g).
  Proof.
    intros c. induction fuel as [|f IH]; intros g; cbn [GzReadM.gz_fetch_loop];
      ek_go; first [apply IH | apply look_ek | apply decomp_ek | apply load_ek | apply error_ek].
  Qed.

  Lemma fetch_ek : forall c fuel g,
    ekeep (GzReadM.gz_fetch_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) hk fuel g).
  Proof. intros c fuel g. unfold GzReadM.gz_fetch_m. ek_go; apply fetch_loop_ek. Qed.

  Lemma skip_loop_ek : forall c sfuel ffuel g,
    ekeep (GzReadM.gz_skip_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) hk sfuel ffuel g).
  Proof.
    intros c. induction sfuel as [|f IH]; intros ffuel g; cbn [GzReadM.gz_skip_loop];
      ek_go; first [apply IH | apply fetch_ek | apply error_ek].
  Qed.

  Lemma skip_ek : forall c sfuel ffuel g,
    ekeep (GzReadM.gz_skip_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) hk sfuel ffuel g).
  Proof. intros c sfuel ffuel g. unfold GzReadM.gz_skip_m. apply skip_loop_ek. Qed.

  Lemma read_loop_ek : forall c fuel ffuel len acc g,
    ekeep (GzReadM.gz_read_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) hk fuel ffuel
             len acc g).
  Proof.
    intros c. induction fuel as [|f IH]; intros ffuel len acc g; cbn [GzReadM.gz_read_loop];
      ek_go; first [apply IH | apply fetch_ek | apply load_ek | apply decomp_ek | apply error_ek].
  Qed.

  Lemma read_ek : forall c fuel sfuel ffuel len g,
    ekeep (GzReadM.gz_read_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) hk fuel sfuel ffuel
             len g).
  Proof. intros c fuel sfuel ffuel len g. unfold GzReadM.gz_read_m. ek_go; first [apply skip_ek | apply read_loop_ek]. Qed.

  Lemma gzread_ek : forall c fuel sfuel ffuel len g,
    ekeep (GzReadM.gzread_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) hk fuel sfuel ffuel
             len g).
  Proof. intros c fuel sfuel ffuel len g. unfold GzReadM.gzread_m. ek_go; first [apply read_ek | apply error_ek]. Qed.

  Lemma gzgetc_ek : forall c fuel sfuel ffuel g,
    ekeep (GzRdOpsM.gzgetc_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) hk fuel sfuel ffuel g).
  Proof.
    intros c fuel sfuel ffuel g. unfold GzRdOpsM.gzgetc_m, GzRdOpsM.gz_again_clear.
    ek_go; first [apply read_ek | apply error_ek].
  Qed.

  Lemma gzfread_ek : forall c fuel sfuel ffuel size nitems g,
    ekeep (GzRdOpsM.gzfread_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) hk fuel sfuel ffuel
             size nitems g).
  Proof.
    intros c fuel sfuel ffuel size nitems g. unfold GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear.
    ek_go; first [apply read_ek | apply error_ek].
  Qed.

  Lemma gzungetc_ek : forall c sfuel ffuel ch g,
    ekeep (GzRdOpsM.gzungetc_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) hk sfuel ffuel
             ch g).
  Proof.
    intros c sfuel ffuel ch g. unfold GzRdOpsM.gzungetc_m, GzRdOpsM.gz_again_clear.
    ek_go; first [apply look_ek | apply skip_ek | apply error_ek].
  Qed.

  Lemma gets_loop_ek : forall c fuel ffuel left acc g,
    ekeep (GzGetsM.gzgets_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) hk fuel ffuel
             left acc g).
  Proof.
    intros c. induction fuel as [|f IH]; intros ffuel left acc g; cbn [GzGetsM.gzgets_loop];
      ek_go; first [apply IH | apply fetch_ek].
  Qed.

  Lemma gzgets_ek : forall c sfuel ffuel len g,
    ekeep (GzGetsM.gzgets_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) hk sfuel ffuel len g).
  Proof.
    intros c sfuel ffuel len g. unfold GzGetsM.gzgets_m.
    ek_go; first [apply error_ek | apply skip_ek | apply gets_loop_ek].
  Qed.
End ReadEk.

 
Lemma gz_load_errno : gz_load_errno_stmt.
Proof. intros garb g len. exact (load_ek garb g len). Qed.
Lemma gz_avail_errno : gz_avail_errno_stmt.
Proof. intros garb g. exact (avail_ek garb g). Qed.
Lemma rd_look_errno : rd_look_errno_stmt.
Proof. intros garb g. exact (look_ek garb g). Qed.
Lemma rd_decomp_errno : rd_decomp_errno_stmt.
Proof. intros garb c g tgt n. exact (decomp_ek garb c g tgt n). Qed.
Lemma gz_fetch_errno : gz_fetch_errno_stmt.
Proof. intros garb c fuel g. exact (fetch_ek garb c fuel g). Qed.
Lemma gz_skip_errno : gz_skip_errno_stmt.
Proof. intros garb c sfuel ffuel g. exact (skip_ek garb c sfuel ffuel g). Qed.
Lemma gz_read_errno : gz_read_errno_stmt.
Proof. intros garb c fuel sfuel ffuel len g. exact (read_ek garb c fuel sfuel ffuel len g). Qed.
Lemma gzread_errno : gzread_errno_stmt.
Proof. intros garb c fuel sfuel ffuel len g. exact (gzread_ek garb c fuel sfuel ffuel len g). Qed.
Lemma gzgetc_errno : gzgetc_errno_stmt.
Proof. intros garb c fuel sfuel ffuel g. exact (gzgetc_ek garb c fuel sfuel ffuel g). Qed.
Lemma gzfread_errno : gzfread_errno_stmt.
Proof. intros garb c fuel sfuel ffuel size nitems g. exact (gzfread_ek garb c fuel sfuel ffuel size nitems g). Qed.
Lemma gzungetc_errno : gzungetc_errno_stmt.
Proof. intros garb c sfuel ffuel ch g. exact (gzungetc_ek garb c sfuel ffuel ch g). Qed.
Lemma gzgets_errno : gzgets_errno_stmt.
Proof. intros garb c sfuel ffuel len g. exact (gzgets_ek garb c sfuel ffuel len g). Qed.
