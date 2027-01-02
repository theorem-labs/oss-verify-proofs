(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateSync InflateHead GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzErrorS GzReadM GzReadFuel GzRunFacts.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).

 
Definition lf {A : Type} (x : SMG A) : Prop :=
  forall gh a gh', x gh = MRet (a, gh') ->
    forall l, x (GzRunFacts.gs_app gh l) = MRet (a, GzRunFacts.gs_app gh' l).

Lemma lfr_of_lf : forall {A} garb (m : GH -> SMG A), lf (m (ZHooksS.hooksS garb)) -> GzRunFacts.gz_lfr garb m.
Proof. intros A garb m H. exact H. Qed.
Lemma lf_of_lfr : forall {A} garb (m : GH -> SMG A), GzRunFacts.gz_lfr garb m -> lf (m (ZHooksS.hooksS garb)).
Proof. intros A garb m H. exact H. Qed.

Lemma lf_ret : forall {A} (a : A), lf (ZIface.sret a).
Proof. intros A a. exact (GzRunFacts.gz_lfr_ret (fun _ _ => 0) a). Qed.
Lemma lf_bind : forall {A B} (x : SMG A) (k : A -> SMG B), lf x -> (forall a, lf (k a)) -> lf (ZIface.sbind x k).
Proof.
  intros A B x k Hx Hk gh b gh2 E l. unfold ZIface.sbind in *.
  destruct (x gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [mbind fst snd] in E; try discriminate.
  rewrite (Hx _ _ _ E1 l). cbn [mbind fst snd]. exact (Hk a _ _ _ E l).
Qed.

 
Lemma lf_read : forall garb fd n, lf (ZHooksS.gh_read (ZHooksS.hooksS garb) fd n).
Proof. intros garb fd n. exact (GzRunFacts.gz_lfr_read garb fd n). Qed.
Lemma lf_errno : forall garb, lf (ZHooksS.gh_errno (ZHooksS.hooksS garb)).
Proof. intros garb. exact (GzRunFacts.gz_lfr_errno garb). Qed.
Lemma lf_set_errno : forall garb v, lf (ZHooksS.gh_set_errno (ZHooksS.hooksS garb) v).
Proof. intros garb v. exact (GzRunFacts.gz_lfr_set_errno garb v). Qed.
Lemma lf_malloc : forall garb n, lf (ZHooksS.gh_malloc (ZHooksS.hooksS garb) n).
Proof. intros garb n. exact (GzRunFacts.gz_lfr_malloc garb n). Qed.
Lemma lf_free : forall garb b, lf (ZHooksS.gh_free (ZHooksS.hooksS garb) b).
Proof. intros garb b. exact (GzRunFacts.gz_lfr_free garb b). Qed.
Lemma lf_zalloc : forall garb n s, lf (ZIface.zalloc (ZHooksS.gh_z (ZHooksS.hooksS garb)) n s).
Proof. intros garb n s. exact (GzRunFacts.gz_lfr_zalloc garb n s). Qed.
Lemma lf_zfree : forall garb b, lf (ZIface.zfree (ZHooksS.gh_z (ZHooksS.hooksS garb)) b).
Proof. intros garb b. exact (GzRunFacts.gz_lfr_zfree garb b). Qed.

 
Ltac lf_go leaf :=
  repeat (cbv beta iota zeta;
    first
    [ leaf
    | match goal with
      | |- lf (ZIface.sret _) => apply lf_ret
      | |- lf (ZIface.sbind _ _) => apply lf_bind; [| intros ?]
      | |- lf (ZIface.zalloc _ _ _) => apply lf_zalloc
      | |- lf (ZIface.zfree _ _) => apply lf_zfree
      | |- lf (ZHooksS.gh_read _ _ _) => apply lf_read
      | |- lf (ZHooksS.gh_errno _) => apply lf_errno
      | |- lf (ZHooksS.gh_set_errno _ _) => apply lf_set_errno
      | |- lf (ZHooksS.gh_malloc _ _) => apply lf_malloc
      | |- lf (ZHooksS.gh_free _ _) => apply lf_free
      | |- lf (match ?x with _ => _ end) => destruct x
      | |- forall _, _ => intros ?
      end ]).
Ltac no_leaf := fail.

 
Lemma reset2_lf : forall garb s z wb,
  lf (Inflate.inflateReset2 InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) s z wb).
Proof. intros garb s z wb. unfold Inflate.inflateReset2. lf_go no_leaf. Qed.
Lemma init2_lf : forall garb zc wb,
  lf (Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) zc wb).
Proof.
  intros garb zc wb. unfold Inflate.inflateInit2_m.
  lf_go ltac:(first [apply reset2_lf]).
Qed.
Lemma resetH_lf : forall garb st z, lf (InflateSync.inflateResetH_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) st z).
Proof. intros garb st z. unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH. lf_go no_leaf. Qed.
Lemma updatewindow_lf : forall garb s src e cp,
  lf (Inflate.updatewindow (ZHooksS.gh_z (ZHooksS.hooksS garb)) s src e cp).
Proof. intros garb s src e cp. unfold Inflate.updatewindow. lf_go no_leaf. Qed.
Lemma leave_lf : forall garb fl w, lf (InflateHead.inf_leave_h (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl w).
Proof.
  intros garb fl w. unfold InflateHead.inf_leave_h.
  lf_go ltac:(first [apply updatewindow_lf]).
Qed.
Lemma hm_lf : forall garb st zc fl hd,
  lf (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) st zc fl hd).
Proof.
  intros garb st zc fl hd. unfold InflateHead.inflate_hm.
  lf_go ltac:(first [apply leave_lf]).
Qed.

 
Lemma error_h_lf : forall garb g err msg, lf (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg).
Proof. intros garb g err msg. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h. lf_go no_leaf. Qed.

 
Section ReadLf1.
  Variable strerr : Z -> list Z.
  Variable gzerr : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
  Hypothesis ER : forall garb g e msg, lf (gzerr (ZHooksS.hooksS garb) g e msg).

  Lemma load_loop_lf : forall garb fuel fd len acc, lf (GzReadM.gz_load_loop (ZHooksS.hooksS garb) fuel fd len acc).
  Proof.
    intros garb fuel. induction fuel as [|f IH]; intros fd len acc; cbn [GzReadM.gz_load_loop];
      lf_go ltac:(first [apply IH]).
  Qed.
  Lemma load_lf : forall garb g len, lf (GzReadM.gz_load_m strerr (@gzerr) (ZHooksS.hooksS garb) g len).
  Proof using ER.
    intros garb g len. unfold GzReadM.gz_load_m.
    lf_go ltac:(first [apply load_loop_lf | apply ER]).
  Qed.
  Lemma avail_lf : forall garb g, lf (GzReadM.gz_avail_m strerr (@gzerr) (ZHooksS.hooksS garb) g).
  Proof using ER.
    intros garb g. unfold GzReadM.gz_avail_m.
    lf_go ltac:(first [apply load_lf]).
  Qed.
  Lemma inf_reset_lf : forall garb g, lf (GzReadM.gz_inf_reset (ZHooksS.hooksS garb) g).
  Proof.
    intros garb g. unfold GzReadM.gz_inf_reset.
    lf_go ltac:(first [apply resetH_lf]).
  Qed.
  Lemma free_opt_lf : forall garb b, lf (GzReadM.gz_free_opt (ZHooksS.hooksS garb) b).
  Proof. intros garb b. unfold GzReadM.gz_free_opt. lf_go no_leaf. Qed.
  Lemma look_alloc_lf : forall garb g, lf (GzReadM.gz_look_alloc (@gzerr) (ZHooksS.hooksS garb) g).
  Proof using ER.
    intros garb g. unfold GzReadM.gz_look_alloc.
    lf_go ltac:(first [apply init2_lf | apply free_opt_lf | apply ER]).
  Qed.
  Lemma look_lf : forall garb g, lf (GzReadM.gz_look_m strerr (@gzerr) (ZHooksS.hooksS garb) g).
  Proof using ER.
    intros garb g. unfold GzReadM.gz_look_m.
    lf_go ltac:(first [apply look_alloc_lf | apply avail_lf | apply inf_reset_lf]).
  Qed.
  Lemma decomp_loop_lf : forall garb fuel had ret acc g,
    lf (GzReadM.gz_decomp_loop strerr (@gzerr) (ZHooksS.hooksS garb) fuel had ret acc g).
  Proof using ER.
    intros garb fuel. induction fuel as [|f IH]; intros had ret acc g; cbn [GzReadM.gz_decomp_loop];
      lf_go ltac:(first [apply IH | apply avail_lf | apply hm_lf | apply ER]).
  Qed.
  Lemma decomp_lf : forall garb fuel g tgt n, lf (GzReadM.gz_decomp_m strerr (@gzerr) (ZHooksS.hooksS garb) fuel g tgt n).
  Proof using ER.
    intros garb fuel g tgt n. unfold GzReadM.gz_decomp_m.
    lf_go ltac:(first [apply decomp_loop_lf | apply ER]).
  Qed.
End ReadLf1.

 
Lemma rd_look_lfr : forall strerr garb g, GzRunFacts.gz_lfr garb (fun hk => GzReadFuel.rd_look strerr hk g).
Proof. intros strerr garb g. apply lfr_of_lf. exact (look_lf strerr (@GzErrorS.gz_error_h) error_h_lf garb g). Qed.
Lemma rd_decomp_lfr : forall strerr f garb g tgt n,
  GzRunFacts.gz_lfr garb (fun hk => GzReadFuel.rd_decomp strerr f hk g tgt n).
Proof.
  intros strerr f garb g tgt n. apply lfr_of_lf. exact (decomp_lf strerr (@GzErrorS.gz_error_h) error_h_lf garb f g tgt n).
Qed.

 
Section ReadLf2.
  Variable strerr : Z -> list Z.
  Variable gzerr : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
  Variable look : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> ZIface.SM G (Z * gzst).
  Variable decomp : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> GzReadM.gz_target -> Z -> ZIface.SM G (Z * list Z * gzst).
  Hypothesis ER : forall garb g e msg, lf (gzerr (ZHooksS.hooksS garb) g e msg).
  Hypothesis LK : forall garb g, lf (look (ZHooksS.hooksS garb) g).
  Hypothesis DC : forall garb g tgt n, lf (decomp (ZHooksS.hooksS garb) g tgt n).

  Ltac leaf2 :=
    first [apply ER | apply LK | apply DC | apply (load_lf strerr (@gzerr) ER)].

  Lemma fetch_loop_lf : forall garb fuel g,
    lf (GzReadM.gz_fetch_loop strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel g).
  Proof using ER LK DC.
    intros garb fuel. induction fuel as [|f IH]; intros g; cbn [GzReadM.gz_fetch_loop];
      lf_go ltac:(first [leaf2 | first [apply IH]]).
  Qed.
  Lemma fetch_lf : forall garb fuel g,
    lf (GzReadM.gz_fetch_m strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel g).
  Proof using ER LK DC.
    intros garb fuel g. unfold GzReadM.gz_fetch_m.
    lf_go ltac:(first [apply fetch_loop_lf]).
  Qed.
  Lemma skip_loop_lf : forall garb fuel ffuel g,
    lf (GzReadM.gz_skip_loop strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel ffuel g).
  Proof using ER LK DC.
    intros garb fuel ffuel. induction fuel as [|f IH]; intros g; cbn [GzReadM.gz_skip_loop];
      lf_go ltac:(first [leaf2
                        | first [apply IH | apply fetch_lf]]).
  Qed.
  Lemma skip_lf : forall garb fuel ffuel g,
    lf (GzReadM.gz_skip_m strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel ffuel g).
  Proof using ER LK DC. intros garb fuel ffuel g. unfold GzReadM.gz_skip_m. apply skip_loop_lf. Qed.
  Lemma read_loop_lf : forall garb fuel ffuel len acc g,
    lf (GzReadM.gz_read_loop strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel ffuel len acc g).
  Proof using ER LK DC.
    intros garb fuel ffuel. induction fuel as [|f IH]; intros len acc g; cbn [GzReadM.gz_read_loop];
      lf_go ltac:(first [leaf2
                        | first [apply IH | apply fetch_lf]]).
  Qed.
  Lemma read_lf : forall garb fuel sfuel ffuel len g,
    lf (GzReadM.gz_read_m strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel sfuel ffuel len g).
  Proof using ER LK DC.
    intros garb fuel sfuel ffuel len g. unfold GzReadM.gz_read_m.
    lf_go ltac:(first [apply skip_lf | apply read_loop_lf]).
  Qed.
  Lemma gzread_lf : forall garb fuel sfuel ffuel len g,
    lf (GzReadM.gzread_m strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel sfuel ffuel len g).
  Proof using ER LK DC.
    intros garb fuel sfuel ffuel len g. unfold GzReadM.gzread_m.
    lf_go ltac:(first [leaf2 | first [apply read_lf]]).
  Qed.
End ReadLf2.

 
Section ReadLfInst.
  Variable strerr : Z -> list Z.
  Variable f : nat.
  #[local] Ltac inst lem :=
    apply lfr_of_lf;
    apply (lem strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
             error_h_lf (fun garb g => lf_of_lfr garb _ (rd_look_lfr strerr garb g))
             (fun garb g tgt n => lf_of_lfr garb _ (rd_decomp_lfr strerr f garb g tgt n))).

  Lemma gz_fetch_m_lfr_rd : forall garb fuel g,
    GzRunFacts.gz_lfr garb (fun hk => GzReadM.gz_fetch_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                                         (@GzReadFuel.rd_decomp strerr f) hk fuel g).
  Proof. intros garb fuel g. inst fetch_lf. Qed.
  Lemma gz_skip_m_lfr_rd : forall garb sfuel ffuel g,
    GzRunFacts.gz_lfr garb (fun hk => GzReadM.gz_skip_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                                         (@GzReadFuel.rd_decomp strerr f) hk sfuel ffuel g).
  Proof. intros garb sfuel ffuel g. inst skip_lf. Qed.
  Lemma gz_read_loop_lfr_rd : forall garb fuel ffuel len acc g,
    GzRunFacts.gz_lfr garb (fun hk => GzReadM.gz_read_loop strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                                         (@GzReadFuel.rd_decomp strerr f) hk fuel ffuel len acc g).
  Proof. intros garb fuel ffuel len acc g. inst read_loop_lf. Qed.
  Lemma gz_read_m_lfr_rd : forall garb fuel sfuel ffuel len g,
    GzRunFacts.gz_lfr garb (fun hk => GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                                         (@GzReadFuel.rd_decomp strerr f) hk fuel sfuel ffuel len g).
  Proof. intros garb fuel sfuel ffuel len g. inst read_lf. Qed.
  Lemma gzread_m_lfr_rd : forall garb fuel sfuel ffuel len g,
    GzRunFacts.gz_lfr garb (fun hk => GzReadM.gzread_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                                         (@GzReadFuel.rd_decomp strerr f) hk fuel sfuel ffuel len g).
  Proof. intros garb fuel sfuel ffuel len g. inst gzread_lf. Qed.
End ReadLfInst.

 
Lemma gz_load_m_lfr : forall strerr garb g len,
  GzRunFacts.gz_lfr garb (fun hk => GzReadM.gz_load_m strerr (@GzErrorS.gz_error_h) hk g len).
Proof. intros strerr garb g len. apply lfr_of_lf. exact (load_lf strerr (@GzErrorS.gz_error_h) error_h_lf garb g len). Qed.
Lemma gz_avail_m_lfr : forall strerr garb g,
  GzRunFacts.gz_lfr garb (fun hk => GzReadM.gz_avail_m strerr (@GzErrorS.gz_error_h) hk g).
Proof. intros strerr garb g. apply lfr_of_lf. exact (avail_lf strerr (@GzErrorS.gz_error_h) error_h_lf garb g). Qed.
Lemma gz_error_h_lfr : forall garb g err msg, GzRunFacts.gz_lfr garb (fun hk => GzErrorS.gz_error_h hk g err msg).
Proof. intros garb g err msg. apply lfr_of_lf. exact (error_h_lf garb g err msg). Qed.
