(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBLogicS LBReadB LBDrv LBPrim LBInst LBBase LBHandle LBCore
  LBOpen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


(** ** The decoded operations *)

Definition gop_ok (o : gop) : Prop := match o with GBuffer sz => sz <= 8192 | _ => True end.

Lemma lor1_small : forall b, 0 <= b < 256 -> Z.lor b 1 <= 8192.
Proof.
  intros b Hb.
  assert (H : forallb (fun n => Z.lor (Z.of_nat n) 1 <=? 8192) (seq 0 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat b) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. apply Z.leb_le. exact H.
Qed.

Ltac dsimp :=
  repeat match goal with
  | H : Forall byte8 (_ :: _) |- _ =>
      let Hb := fresh "Hb" in let Ht := fresh "Ht" in inversion H as [|? ? Hb Ht]; subst; clear H
  end.

Lemma dec_op_body_ok : forall sel d, Forall byte8 d ->
  gop_ok (fst (dec_op_body sel d)) /\ Forall byte8 (snd (dec_op_body sel d)).
Proof.
  intros sel d Hd. unfold dec_op_body, byte_or, byte_map, size16_or8.
  repeat (match goal with
          | |- context [match ?l with [] => _ | _ :: _ => _ end] => destruct l
          | |- context [match ?z with Z0 => _ | Zpos _ => _ | Zneg _ => _ end] => destruct z
          | |- context [match ?p with xH => _ | xO _ => _ | xI _ => _ end] => destruct p
          | |- context [if ?b then _ else _] => destruct b
          end; dsimp; cbn [fst snd]).
  all: split; [cbn [gop_ok]; first [exact I| apply lor1_small; assumption| lia]| repeat first [assumption| constructor]].
Qed.

Lemma dec_plan_ok : forall d, Forall byte8 d -> Forall gop_ok (p_ops (dec_plan d)).
Proof.
  intros d Hd. unfold dec_plan, dec_mode, dec_op.
  destruct d as [|b0 d1]; cbn; [constructor|]. dsimp.
  destruct d1 as [|b1 d2]; cbn; [constructor|]. dsimp.
  destruct (dec_op_body (b1 mod 26) d2) as [o1 d3] eqn:E1.
  pose proof (dec_op_body_ok (b1 mod 26) d2 ltac:(assumption)) as [O1 F3]. rewrite E1 in O1, F3. cbn [fst snd] in O1, F3.
  destruct d3 as [|b3 d4]; cbn; [repeat constructor; exact O1|]. dsimp.
  destruct (dec_op_body (b3 mod 26) d4) as [o2 d5] eqn:E2.
  pose proof (dec_op_body_ok (b3 mod 26) d4 ltac:(assumption)) as [O2 _]. rewrite E2 in O2. cbn [fst] in O2.
  repeat constructor; assumption.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.
Context {ISof : Type -> Type}.
Variable i_init2_of : forall (St ptr : Type),
  (Z -> Monad.M St (option ptr)) -> (option ptr -> Monad.M St unit) -> (ptr -> Z -> Monad.M St (list Z)) ->
  Monad.M St (ISof ptr + Z).
Variable i_inflate_of : forall (St ptr : Type), ISof ptr -> list Z -> Z -> Monad.M St (ISof ptr * Z * list Z * Z * option (list Z)).
Variable i_reset_of : forall ptr : Type, ISof ptr -> ISof ptr.
Variable i_end_of : forall (St ptr : Type), (option ptr -> Monad.M St unit) -> ISof ptr -> Monad.M St Z.
Variable ibl : ISof gptr -> list (gptr * Z).
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable out : list Z -> Monad.M GSt unit.

Local Notation gops := (gops i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation hinv := (hinv ibl).
Local Notation hops := (hzops out).

(** The inflate model's blocks: bounded, and freed by inflateEnd (gzclose_r). *)
Hypothesis I_BND : forall i, (length (ibl i) <= 6)%nat /\ Forall (fun xb => 0 <= snd xb) (ibl i)
  /\ szsumG (map gpz (ibl i)) <= 131072.
Hypothesis I_END : forall X i, mspecLS LBUDGET (QIp (ibl i ++ X)) (i_end_of GSt gptr g_free i) (fun _ => QIp X).

(** The adapter's line on stdout keeps the live list. *)
Hypothesis OUT : forall X l, mspecLS LBUDGET (QIp X) (out l) (fun _ => QIp X).

Hypothesis HPUTC : forall Y md f c,
  mspecLS LBUDGET (hinv Y md f) (gzputc gops gfuel f c) (fun r => hinv Y md (fst r)).
Hypothesis HPUTS : forall Y md f s,
  mspecLS LBUDGET (hinv Y md f) (gzputs gops gfuel f s) (fun r => hinv Y md (fst r)).
Hypothesis HFWRITE : forall Y md f buf sz n,
  mspecLS LBUDGET (hinv Y md f) (gzfwrite gops gfuel buf sz n f) (fun r => hinv Y md (fst r)).
Hypothesis HREAD : forall Y md f len,
  mspecLS LBUDGET (hinv Y md f) (gzread gops gfuel f len) (fun r => hinv Y md (fst (fst r))).
Hypothesis HSEEK64 : forall Y md f off wh,
  mspecLS LBUDGET (hinv Y md f) (gzseek gops f off wh) (fun r => hinv Y md (fst r)).
Hypothesis HGETC : forall Y md f,
  mspecLS LBUDGET (hinv Y md f) (gzgetc gops gfuel f) (fun r => hinv Y md (fst r)).
Hypothesis HUNGETC : forall Y md f c,
  mspecLS LBUDGET (hinv Y md f) (gzungetc gops gfuel c f) (fun r => hinv Y md (fst r)).
Hypothesis HGETS : forall Y md f len,
  mspecLS LBUDGET (hinv Y md f) (gzgets gops gfuel f len) (fun r => hinv Y md (fst r)).
Hypothesis HSETPARAMS : forall Y md f l s,
  mspecLS LBUDGET (hinv Y md f) (gzsetparams gops gfuel f l s) (fun r => hinv Y md (fst r)).
Hypothesis HFLUSH : forall Y md f fl,
  mspecLS LBUDGET (hinv Y md f) (gzflush gops gfuel f fl) (fun r => hinv Y md (fst r)).
Hypothesis HPRINTF : forall Y md f fmt args,
  mspecLS LBUDGET (hinv Y md f) (gzprintf gops gfuel f fmt args) (fun r => hinv Y md (fst r)).
Hypothesis HOFFSET : forall Y md f,
  mspecLS LBUDGET (hinv Y md f) (gzoffset gops f) (fun _ => hinv Y md f).
Hypothesis HREWIND : forall Y md f,
  mspecLS LBUDGET (hinv Y md f) (gzrewind gops f) (fun r => hinv Y md (fst r)).
Hypothesis HDIRECT : forall Y md f,
  mspecLS LBUDGET (hinv Y md f) (gzdirect gops gfuel f) (fun r => hinv Y md (fst r)).
Hypothesis HBUFFER : forall Y md f sz, sz <= 8192 ->
  mspecLS LBUDGET (hinv Y md f) (gzbuffer gops f sz) (fun r => hinv Y md (fst r)).
Hypothesis HCLEARERR : forall Y md f,
  mspecLS LBUDGET (hinv Y md f) (gzclearerr gops f) (fun r => hinv Y md r).
Hypothesis HFREAD : forall Y md f sz n,
  mspecLS LBUDGET (hinv Y md f) (gzfread gops gfuel sz n f) (fun r => hinv Y md (fst (fst r))).
(** gzclose_w's two calls (LBOpen). *)
Hypothesis HSEEKP : forall Y g, mspecLS LBUDGET (hinv Y GZ_WRITE (Some g)) (gz_seek_pending gops gfuel g)
  (fun r => hinv Y GZ_WRITE (Some (fst r))).
Hypothesis HCOMP : forall Y g flush, mspecLS LBUDGET (hinv Y GZ_WRITE (Some g)) (gz_comp gops gfuel g flush)
  (fun r => hinv Y GZ_WRITE (Some (fst r))).

(** The harness's own actions keep the handle invariant. *)
Lemma vla_open_hinv : forall Y md f i,
  mspecLS LBUDGET (hinv Y md f) (h_vla_open hops i) (fun _ => hinv Y md f).
Proof. intros Y md f i. apply frame_hinv. intros X. apply g_vla_open_LS. Qed.

Lemma vla_close_hinv : forall Y md f, mspecLS LBUDGET (hinv Y md f) (h_vla_close hops) (fun _ => hinv Y md f).
Proof. intros Y md f. apply frame_hinv. intros X. apply g_vla_close_LS. Qed.

(** ** One operation, at most two *)

Ltac hrun Ho :=
  repeat (first
    [ match goal with x : (_ * _)%type |- _ => destruct x end
    | progress cbv beta iota
    | eapply mspecLS_seq; [apply vla_close_hinv|]; intros ?
    | eapply mspecLS_bind; [apply vla_open_hinv|]; intros ?
    | eapply mspecLS_bind;
        [ first [ apply HPUTC | apply HPUTS | apply HFWRITE | apply HREAD | apply HSEEK64 | apply HGETC
                | apply HUNGETC | apply HGETS | apply HSETPARAMS | apply HFLUSH | apply HPRINTF | apply HOFFSET
                | apply HREWIND | apply HDIRECT | apply (HBUFFER _ _ _ _ Ho) | apply HCLEARERR | apply HFREAD ]
        |]; intros ?
    | apply mspecLS_ret; intros ?s ?mo ?H; exact H ]).

Lemma run_op_p_LS : forall Y md f o, rw_mode md -> gop_ok o ->
  mspecLS LBUDGET (hinv Y md f) (run_op_p gops hops gfuel f o) (fun r => hinv Y md (fst r)).
Proof.
  intros Y md f o RW Ho. apply hinv_pure. intros YB SH.
  apply mspecLS_pre with (P := hinv Y md f); [| intros s mo H; apply hinv_intro; [exact H| exact YB| exact SH]].
  destruct o; unfold run_op_p; try unfold run_op; cbn [gbind gret LBHandle.gops gzops hzops].
  (* gzclose: only Y is left, the handle is gone *)
  26: { eapply mspecLS_bind; [eapply gzclose_LS; eassumption|]. intros [? ?].
        cbv beta iota. apply mspecLS_ret. intros s mo H. apply hinv_intro; [exact H| exact YB| intros g E; discriminate E]. }
  all: hrun Ho.
Qed.

Lemma run_ops_p_LS : forall os Y md f, rw_mode md -> Forall gop_ok os ->
  mspecLS LBUDGET (hinv Y md f) (run_ops_p gops hops gfuel f os) (fun r => hinv Y md (fst r)).
Proof.
  induction os as [|o os IH]; intros Y md f RW Hos; cbn [run_ops_p gbind gret LBHandle.gops gzops].
  - apply mspecLS_ret. intros s mo H. exact H.
  - inversion Hos as [|? ? Ho Hos']; subst.
    eapply mspecLS_bind; [apply (run_op_p_LS Y md f o RW Ho)|]. intros [f' stop]. cbv beta iota.
    destruct stop; [apply mspecLS_ret; intros s mo H; exact H| apply IH; assumption].
Qed.

(** ** One call of LLVMFuzzerTestOneInput *)

Lemma zlen_GZIO_NAME : zlen GZIO_NAME <= 4096.
Proof. vm_compute. discriminate. Qed.

Lemma fuzz_one_p_LS : forall Y d, ybound Y -> Forall byte8 d ->
  mspecLS LBUDGET (QIp Y) (fuzz_one_p gops hops gfuel d) (fun _ => QIp Y).
Proof.
  intros Y d YB Hd. unfold fuzz_one_p, fuzz_rest_p. cbn [gbind gret LBHandle.gops gzops hzops].
  eapply mspecLS_bind; [apply c_open_LS|]. intros [fd|e]; cbv beta iota.
  2: { apply mspecLS_ret. intros s mo H. exact H. }
  eapply mspecLS_bind; [apply c_close_LS|]. intros ?u. cbv zeta.
  eapply mspecLS_bind; [apply g_vla_open_LS|]. intros m.
  eapply mspecLS_bind; [eapply gzopen_LS; first [exact zlen_GZIO_NAME| eassumption]|]. intros file.
  apply mspecLS_exI. intros md. apply mspecLS_pure_l. intros RW.
  eapply mspecLS_bind; [apply (run_ops_p_LS (p_ops (dec_plan d)) Y md file RW (dec_plan_ok d Hd))|].
  intros [file' stop]. cbv beta iota.
  eapply mspecLS_bind; [eapply gzclose_LS; eassumption|]. intros ?u.
  eapply mspecLS_bind.
  { unfold remove_path. cbn [gbind gret LBHandle.gops gzops hzops h_unlinkat].
    eapply mspecLS_bind; [apply g_unlinkat_LS|]. intros r.
    destruct (r =? - EISDIR_N); [apply g_unlinkat_LS| apply mspecLS_ret; intros s mo H; exact H]. }
  intros ?u. eapply mspecLS_seq; [apply g_vla_close_LS|]. intros ?u.
  apply mspecLS_ret. intros s mo H. exact H.
Qed.

(** ** The adapter's calls, and its target_run *)

Lemma run_calls_p_LS : forall n Y d bad, ybound Y -> Forall byte8 d ->
  mspecLS LBUDGET (QIp Y) (run_calls_p gops hops gfuel d n bad) (fun _ => QIp Y).
Proof.
  induction n as [|n IH]; intros Y d bad YB Hd; cbn [run_calls_p gbind gret LBHandle.gops gzops hzops].
  - apply mspecLS_ret. intros s mo H. exact H.
  - eapply mspecLS_bind; [apply (fuzz_one_p_LS Y d YB Hd)|]. intros rc.
    eapply mspecLS_seq; [apply OUT|]. intros _. apply IH; assumption.
Qed.

Lemma target_run_p_LS : forall Y d cfg, (length Y <= 3)%nat -> Forall (fun yb => 0 <= snd yb) Y ->
  szsumG (map gpz Y) <= MAX_INPUT + 1 -> zlen d <= MAX_INPUT -> Forall byte8 d ->
  mspecLS LBUDGET (QIp Y) (target_run_p gops hops gfuel d cfg) (fun _ => QIp Y).
Proof.
  intros Y d cfg YL YN YS DL Hd. pose proof (zlen_nonneg d) as D0.
  assert (YB : ybound Y) by (split; [lia| split; [exact YN| unfold MAX_INPUT in *; lia]]).
  unfold target_run_p. cbv zeta. cbn [gbind gret gmalloc gfree LBHandle.gops gzops].
  eapply mspecLS_bind with (Q1 := fun a s mo => match a with
                                                | None => QIp Y s mo
                                                | Some o => QIp (optz o (zlen d) ++ Y) s mo
                                                end).
  { destruct (zlen d =? 0).
    - apply mspecLS_ret. intros s mo H. exact H.
    - eapply mspecLS_bind.
      { eapply mspecLS_pre; [apply g_malloc_LS; lia|]. intros s mo H. split; [exact H|].
        apply mal_okP_of; [lia| exact YN| unfold SUMMAX_G; change (2 ^ 24) with 16777216; unfold MAX_INPUT in *; lia|
          unfold MAX_INPUT in *; lia]. }
      intros p. apply mspecLS_ret. intros s mo H. destruct p as [q|]; exact H. }
  intros [o|]; cbv beta iota; [| apply mspecLS_ret; intros s mo H; exact H].
  assert (YB' : ybound (optz o (zlen d) ++ Y)).
  { destruct o as [q|]; cbn [optz app]; [| exact YB].
    split; [cbn [length]; lia|]. split; [constructor; [cbn [snd]; lia| exact YN]|].
    rewrite szsum_cons_gpz. unfold MAX_INPUT in *. lia. }
  eapply mspecLS_bind; [apply (run_calls_p_LS _ (optz o (zlen d) ++ Y) d false YB' Hd)|]. intros bad.
  eapply mspecLS_seq.
  { destruct o as [q|]; cbn [optz app]; [apply g_free_LS| apply g_free_none_LS]. }
  intros _. apply mspecLS_ret. intros s mo H. exact H.
Qed.

(** ** Step 3's fact: the harness as the driver calls it *)

Theorem run_p_LS : run_LS_stmt (fun cfg payload => target_run_p gops hops gfuel payload [cfg]).
Proof.
  intros b cap cfg payload Hcap Hlen Hby. cbv beta.
  apply (mspecLS_conseq LBUDGET _ (QIp [((b, 0), cap)]) _ _ _ (target_run_p_LS [((b, 0), cap)] payload [cfg]
           ltac:(cbn; lia) ltac:(repeat constructor; cbn [snd]; lia) ltac:(unfold szsumG; cbn; unfold MAX_INPUT in *; lia)
           ltac:(exact Hlen) Hby)).
  - intros s mo H. exact H.
  - intros a s mo H. exists []. exact H.
Qed.

End WithCeiling.
