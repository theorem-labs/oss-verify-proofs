(* SPDX-License-Identifier: MIT *)
(** * GzU.UPSkip — U4: gz_skip's contract on gzio's UBSan image ([usegs]), the empty-file paths, from
    GzR.PRead's skip loop ([pr_skip])

    [UReadStmts.gz_skip_stmt_u] from [URSkip]'s segments and gz_fetch's contract ([GzReadContracts.gz_fetch_stmt] at
    [usegs], proved in GzU/UPFetch).  gz_skip consumes bytes pending in [out] (pushed back by gzungetc), and on an
    empty [out] it fetches (on an empty file gz_fetch sets [eof] or fails) until the file's end.  The loop is a
    fuel induction at the loop head ([sk_loop]) with gz_read's invariant ([PRead.pr_inv]) for gz_skip's frame
    ([sk_inv]).  Section hypotheses as GzU/UPFetch's, with gz_skip's stack budget [skip_stack]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame PRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UGiPcs UPAvailKit UReadKit UPReadKit URSkip
  UReadStmts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzRU Require UngErr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require PDecomp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require UPDecomp.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Ltac pr_rec g :=
  destruct g as [gself [gh gn gp] gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast glevel
                 gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [set_pos set_have set_xnext set_x set_seek set_skip set_skip14 set_past set_aout set_strm g_self g_x g_mode g_fd
       g_path g_size g_want g_in g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset
       g_skip g_seek g_err g_msg g_strm s_src s_ain s_nout s_aout s_z x_have x_next x_pos] in *.

Section RErr0.
Variable segs : list Segment.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Hypothesis Hzri_keep : zri_keep_law segs addr zri iblocks.

(** UngErr.rerr_rel without [x_have <> 0] (gz_skip's end of input has [x.have = 0]). *)
Lemma rerr_rel0 : forall m m' (g g' : G) err pi po i nxt inp outp start skip ni no ti to how eof past rst ao
                        pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  g_size g <> 0 -> g_mode g = GZ_READ -> s_ain (g_strm g) = 0 ->
  b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZInf i ->
  rw_cells segs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem segs addr dblocks iblocks m g inp outp ni ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps segs ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (UngErr.rerr_rest iblocks g pi po i)) m m' ->
  err_result g err g' ->
  rw_cells segs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall p bs, g_msg g' = Some (p, bs) ->
     u8arr segs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((A, A + GZ_STATE_SIZE) :: fp_of addr (UngErr.rerr_rest iblocks g pi po i))) ->
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g'.
Proof.
  intros m m' g g' err pi po i nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         Hsz Hmr Eain Hpi Hpo Ez Hzs Hf Hmem Hz Hdisj Hrng Hk Her Hhead' Hmsg'.
  pose proof Hf as (Hfi & Hfo & _).
  destruct (Hfi Hsz) as (pi' & Epi & Einp). rewrite Hpi in Epi. inversion Epi; subst pi'.
  assert (Hol' : out_live g) by (split; [exact Hsz| left; exact Hmr]).
  destruct (Hfo Hol') as (po' & Epo & Eoutp). rewrite Hpo in Epo. inversion Epo; subst po'.
  subst inp outp.
  destruct Her as (h' & e' & mg' & -> & He & Hh).
  set (pre := [(A, A + GZ_STATE_SIZE); (addr pi, addr pi + zlen (b_data (g_in g)));
               (addr po, addr po + zlen (b_data (g_out g)));
               (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]).
  assert (Efp : gz_fp addr dblocks iblocks g = pre ++ (fp_of addr (msg_allocs g) ++ fp_of addr (iblocks i)))
    by (rewrite (UngErr.gz_fp_rlive addr dblocks iblocks g pi po i Hsz Hpi Hpo Ez); reflexivity).
  assert (Efp' : gz_fp addr dblocks iblocks (set_msg mg' (set_err e' (set_have h' g)))
                 = pre ++ (fp_of addr (msg_allocs (set_msg mg' (set_err e' (set_have h' g)))) ++ fp_of addr (iblocks i)))
    by (rewrite (UngErr.gz_fp_rlive addr dblocks iblocks (set_msg mg' (set_err e' (set_have h' g))) pi po i Hsz Hpi Hpo Ez); reflexivity).
  pose proof Hdisj as Hdisj0. rewrite Efp in Hdisj0.
  apply UngErr.rivs_disjoint_app in Hdisj0. destruct Hdisj0 as (Dpre & Drest & Dx).
  apply UngErr.rivs_disjoint_app in Drest. destruct Drest as (_ & Dibl & _).
  pose proof Hrng as Hrng0. rewrite Efp in Hrng0.
  apply Forall_app in Hrng0. destruct Hrng0 as [Rpre Rrest]. apply Forall_app in Rrest. destruct Rrest as [_ Ribl].
  assert (Dxd : Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a) (fp_of addr (iblocks i))) pre).
  { eapply Forall_impl; [| exact Dx]. intros a Ha. apply Forall_app in Ha. exact (proj2 Ha). }
  assert (Hm' : forall q cs, mg' = Some (q, cs) ->
            Forall (fun iv => addr q + zlen cs + 1 <= fst iv \/ snd iv <= addr q) (pre ++ fp_of addr (iblocks i))
            /\ 0 < addr q /\ addr q + zlen cs + 1 < 2 ^ 63).
  { intros q cs Em. subst mg'. destruct (Hmsg' q cs eq_refl) as (_ & Hq1 & Hq2 & Hq3).
    split; [exact Hq3| split; assumption]. }
  exists nxt, (addr pi), (addr po), start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split.
  { apply (rw_cells_agree segs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split; [intros Hol Hh2; apply Hf3; [exact Hol| intros Em; specialize (Hh2 Em); cbn [set_msg set_err set_have set_x g_x x_have] in Hh2;
      destruct Hh as [E|E]; rewrite E in Hh2; [exfalso; exact (Hh2 eq_refl)| exact Hh2]]|].
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. apply (u8arr_agree segs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. apply (u8arr_agree segs m m' _ _ (Hou Hol')).
      eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { change (s_ain (g_strm (set_msg mg' (set_err e' (set_have h' g))))) with (s_ain (g_strm g)).
      rewrite Eain. intros Ha. exfalso. apply Ha. reflexivity. }
    split.
    { apply (u8arr_agree segs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. exact (proj1 (Hmsg' p bs Em)). }
  split.
  { unfold gz_zstate in Hz |- *. cbn [set_msg set_err set_have set_x g_strm]. rewrite Ez in Hz |- *.
    destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
    apply (Hzri_keep m m' _ i Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
    apply Forall_cons.
    - exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
      unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
    - apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
      right. unfold UngErr.rerr_rest, fp_of. rewrite map_app. apply in_or_app. right. exact Hiv. }
  rewrite Efp'. unfold msg_allocs. cbn [set_msg set_err set_have set_x g_msg].
  split.
  - apply UngErr.rivs_disjoint_app. split; [exact Dpre|]. split.
    + apply UngErr.rivs_disjoint_app. split; [destruct mg' as [[q cs]|]; cbn; [split; [constructor| exact I]| exact I]|].
      split; [exact Dibl|].
      destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
      constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs & _ & _).
      apply Forall_app in Hs. destruct Hs as [_ Hs]. eapply Forall_impl; [| exact Hs].
      intros b Hb. cbn [fst snd] in Hb |- *. lia.
    + rewrite Forall_forall. intros a Ha. apply Forall_app. split.
      * destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
        constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs & _ & _).
        rewrite Forall_forall in Hs. specialize (Hs a ltac:(apply in_or_app; left; exact Ha)). cbn [fst snd]. lia.
      * rewrite Forall_forall in Dxd. exact (Dxd a Ha).
  - apply Forall_app. split; [exact Rpre|]. apply Forall_app. split; [| exact Ribl].
    destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
    constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (_ & Hq1 & Hq2). cbn [fst snd]. lia.
Qed.


End RErr0.

Section Skip.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable skip_stack : Z.
Hypothesis Hss : 32 + stack_of FGz_fetch <= skip_stack.
Hypothesis Hss64 : 64 <= skip_stack.
(** zlib 1.4: gz_skip calls gz_error. *)
Hypothesis Hse : 32 + stack_of FGz_error <= skip_stack.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x3fae0 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis ERRC : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame.
(** gz_error frees the old message, so zri across it needs the keep law (as UPUngetc). *)
Hypothesis zri_keeps : zri_keep_law usegs addr zri iblocks.
(** after gz_error at end of input, rd_ok needs rd_eof to survive the frame (as UPUngetc). *)
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis FETCHC :
  gz_fetch_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rres := (rd_res usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

Lemma ps_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof using gbind_mbind. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma ps_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma ps_implM_gunr : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM usegs (gunr gops (A:=A)) s Q ms.
Proof using gunr_munr. intros A s Q ms. rewrite gunr_munr. apply implM_unr. Qed.

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma ps_skip_have : forall n (g : G) s Q ms, x_have (g_x g) <> 0 ->
  (if g_skip (gz_skip_have g) =? 0 then evt usegs (Q (gz_skip_have g, 0) s) ms
   else implM usegs (gz_skip_loop gops gfuel n (gz_skip_have g)) s Q ms) ->
  implM usegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof using gunr_munr gbind_mbind gret_mret.
  intros n g s Q ms Hh H. cbn [gz_skip_loop].
  replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
  cbv iota. apply ps_implM_gbind'. apply ps_implM_gret. apply evt_done. cbv beta iota.
  destruct (g_skip (gz_skip_have g) =? 0); [apply ps_implM_gret; exact H| exact H].
Qed.

Lemma ps_skip_end : forall n (g : G) s Q ms, x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  (g_how g =? GZIP) && (g_err g =? Z_OK) = false ->
  evt usegs (Q (set_past 1 (set_skip14 0 g), 0) s) ms ->
  implM usegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof using gunr_munr gbind_mbind gret_mret.
  intros n g s Q ms Hh He Ha Ege H. cbn [gz_skip_loop].
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb]. rewrite Ege. cbv beta iota zeta.
  apply ps_implM_gbind'. apply ps_implM_gbind'. apply ps_implM_gret. apply evt_done. cbv beta iota.
  apply ps_implM_gret. apply evt_done. cbv beta iota. apply ps_implM_gret. exact H.
Qed.

Lemma ps_skip_err : forall n (g : G) s Q ms, x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  (g_how g =? GZIP) && (g_err g =? Z_OK) = true ->
  implM usegs (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) s
    (fun g' s' ms' => evt usegs (Q (set_past 1 (set_skip14 0 g'), 0) s') ms') ms ->
  implM usegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof using gunr_munr gbind_mbind gret_mret.
  intros n g s Q ms Hh He Ha Ege H. cbn [gz_skip_loop].
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb]. rewrite Ege. cbv beta iota zeta.
  apply ps_implM_gbind'. apply ps_implM_gbind'. eapply implM_mono; [exact H|]. intros g' s' ms' H'.
  cbv beta iota. apply ps_implM_gret. apply evt_done. cbv beta iota. apply ps_implM_gret. exact H'.
Qed.

Lemma ps_skip_fetch : forall n (g : G) s Q ms, x_have (g_x g) = 0 -> g_eof g = 0 ->
  implM usegs (gz_fetch gops gfuel g) s
    (fun r s' ms' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then evt usegs (Q (fst r, -1) s') ms'
                     else if g_skip (fst r) =? 0 then evt usegs (Q (fst r, 0) s') ms'
                     else implM usegs (gz_skip_loop gops gfuel n (fst r)) s' Q ms') ms ->
  implM usegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof using gunr_munr gbind_mbind gret_mret.
  intros n g s Q ms Hh He H. cbn [gz_skip_loop].
  rewrite Hh, He. cbn [negb andb orb Z.eqb]. cbv beta iota zeta.
  apply ps_implM_gbind'. apply ps_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'.
  cbn [fst snd] in H'. cbv beta iota.
  destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)).
  - apply ps_implM_gret. apply evt_done. cbv beta iota. apply ps_implM_gret. exact H'.
  - apply ps_implM_gret. apply evt_done. cbv beta iota.
    destruct (g_skip g1 =? 0); [apply ps_implM_gret; exact H'| exact H'].
Qed.

Lemma ps_upd_ok' : forall (g : G) k, gz_ok g -> (x_have (g_x g) <> 0 -> x_next (g_x g) + x_have (g_x g) = 2 * g_size g) ->
  x_have (g_x g) <> 0 -> 0 <= k <= x_have (g_x g) -> k <= g_skip g -> x_pos (g_x g) + k <= POS_MAX -> gz_ok (ps_upd g k).
Proof using.
  intros g k H Hhv Hh0 Hk Hks Hp. specialize (Hhv Hh0).
  unfold gz_ok, ps_upd in *. pr_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj _ (conj _ (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); unfold POS_MAX in *;
    first [lia | reflexivity].
Qed.

Lemma ps_upd_er' : forall (g : G) k, gz_er (Some g) -> g_mode g = GZ_READ -> x_have (g_x g) <> 0 -> 0 <= k <= x_have (g_x g) ->
  gz_er (Some (ps_upd g k)).
Proof using.
  intros g k H Hm Hh0 Hk g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
  clear H. unfold ps_upd. pr_rec g.
  specialize (H5 Hh0).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj H9
         (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 H15)))))))))))))). intros _. lia.
Qed.

Lemma ps_upd_fields' : forall (g : G) k inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  x_have (g_x g) <> 0 -> 0 <= k <= x_have (g_x g) ->
  gz_fields addr (ps_upd g k) inp outp (nxt + k) start (skip - k) ni no how eof past rst ao.
Proof using.
  intros g k inp outp nxt start skip ni no how eof past rst ao H Hm Hh0 Hk.
  unfold gz_fields, out_live, comp_live, ps_upd in *. pr_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  refine (conj F1 (conj F2 (conj _ (conj F4 (conj F5 (conj _ (conj F7 (conj F8 F9)))))))).
  - intros Hol _. rewrite (F3 Hol (fun _ => Hh0)). lia.
  - rewrite F6. reflexivity.
Qed.

Lemma ps_rd_same : forall (g g' : G) st, rd_ok rd_eof (Some g) st -> g_fd g' = g_fd g -> g_mode g' = g_mode g ->
  rd_ok rd_eof (Some g') st.
Proof using.
  intros g g' st H Efd Em g1 E Hm1. injection E as <-. rewrite Efd. rewrite Em in Hm1. exact (H g eq_refl Hm1).
Qed.


(* ------------------------------------------------------------------------- *)
(* gz_skip's paths                                                           *)
(* ------------------------------------------------------------------------- *)

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (A len0 : Z).
Hypothesis HenvE : env c sE mE (own (Some g0)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - skip_stack.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0x3fae0 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HA0 : 0 < A.
Hypothesis HB : x_pos (g_x g0) + len0 <= POS_MAX.

Local Notation Q := (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo
                       [] [] (fun r : G * Z => own (Some (fst r)))
                       (fun r s' m' a0' => rres A r s' m' a0'
                          /\ x_pos (g_x g0) <= x_pos (g_x (fst r)) <= x_pos (g_x g0) + len0
                          /\ g_fd (fst r) = g_fd g0 /\ (snd r = 0 -> g_skip (fst r) = 0)
                          /\ (snd r = 0 -> g_size g0 <> 0 -> g_size (fst r) <> 0)
                          /\ x_pos (g_x (fst r)) + g_skip (fst r) <= x_pos (g_x g0) + len0)).

Lemma sk_sp' : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp - 32.
Proof using Hsp63 Hlo0 HlenE lo Hss64 skip_stack. rewrite unsigned_lit; lia. Qed.

Lemma sk_sp_mod : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0.
Proof using Hsp63 Hlo0 HspE HlenE lo Hss64 skip_stack.
  rewrite sk_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
  replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** At gz_skip's loop head and calls: what the gz layer owns at the frame's sp, the client framed since the entry,
    the frame, the handle. *)
Definition sk_inv (st : St) (m : mem) (g : G) : Prop :=
  env c st m (own (Some g)) (wz (bv_unsigned sp + -32)) tp lo /\ frame c sE st mE m sp []
  /\ gsk_frame m sp ra s0 s1 /\ gzh st m A (Some g) /\ gz_er (Some g)
  /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st.

Lemma sk_stk : forall st m g, sk_inv st m g -> stk usegs m lo (bv_unsigned sp + -32) /\ mem_inv usegs m.
Proof using Hsp63 Hlo0 HlenE LAWS client Hss64 skip_stack.
  intros st m g (Henv & _). laws. split.
  - pose proof (Lstk _ _ _ _ _ _ _ Henv) as S. rewrite sk_sp' in S.
    replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in S by lia. exact S.
  - exact (Lmi _ _ _ _ _ _ _ Henv).
Qed.

(** [env] at gz_skip's entry sp (its frame is stack again). *)
Lemma sk_env_sp : forall st m g, sk_inv st m g -> env c st m (own (Some g)) sp tp lo.
Proof using Hsp63 Hlo0 HlenE HenvE g0 LAWS client Hss64 skip_stack.
  intros st m g Hinv. destruct (sk_stk st m g Hinv) as [STK _]. destruct Hinv as (Henv & _ & [j FR] & _). laws.
  pose proof (pf_frame_stk m lo (bv_unsigned sp) 32 _ STK FR eq_refl ltac:(lia)) as STKt.
  exact (Lpop c st m _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv HenvE ltac:(rewrite sk_sp'; lia)
           ltac:(rewrite sk_sp'; exact STKt)).
Qed.

(** gz_fetch returned: the invariant for its handle. *)
Lemma sk_fetch_ret : forall st st' m m' g g',
  sk_inv st m g -> frame c st st' m m' (wz (bv_unsigned sp + -32)) [] ->
  env c st' m' (own (Some g')) (wz (bv_unsigned sp + -32)) tp lo ->
  gzh st' m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st' ->
  sk_inv st' m' g'.
Proof using Hsp63 Hlo0 HlenE LAWS client Hss64 skip_stack.
  intros st st' m m' g g' (Henv & Hfr & [j FR] & _) Hfr' Henv' Hgf' Her' Hm' Hrok'. laws.
  refine (conj Henv' (conj _ (conj _ (conj Hgf' (conj Her' (conj Hm' Hrok')))))).
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -32)) [] [] Hfr'
                                            ltac:(rewrite sk_sp'; lia) (fun x H => H))).
  - exists j. eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr'| rewrite sk_sp'; lia| exact I].
Qed.

Lemma sk_munch_head : forall m m' g, A = addr (g_self g) -> munch [(A, A + 136)] m m' ->
  forall o, munch ((lo, o) :: fp_of addr (own (Some g))) m m'.
Proof using sp.
  intros m m' g Hfile MU o. eapply munch_weaken; [|exact MU]. intros x Hx.
  cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [_ [Hx _]]. rewrite <- Hfile in Hx.
  split; [unfold GZ_STATE_SIZE in Hx; lia| exact I].
Qed.

(** A head write at the loop head: the invariant for the new handle. *)
Lemma sk_inv_head : forall st m m' g g', sk_inv st m g -> munch [(A, A + 136)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' -> gsk_frame m' sp ra s0 s1 ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> sk_inv st m' g'.
Proof using Hsp63 Hlo0 HlenE LAWS client Hss64 skip_stack.
  intros st m m' g g' (Henv & Hfr & _ & Hgf & _) MU WM MI FR Hgf' Her' Hm' Hrok' Eo. laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ _ tp lo Henv (sk_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj FR (conj Hgf' (conj Her' (conj Hm' Hrok')))))).
  - rewrite Eo. exact Henv1.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (bv_unsigned sp + -32)) [] [] Hfr1
                                            ltac:(rewrite sk_sp'; lia) (fun x H => H))).
Qed.

(** gz_skip's return (after a head write or none): the contract's post. *)
Lemma sk_exit : forall st m m' g g' r (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  sk_inv st m g -> munch [(A, A + 136)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  gzh st m' A (Some g') -> gz_er (Some g') -> rd_ok rd_eof (Some g') st -> own (Some g') = own (Some g) ->
  g_mode g' = GZ_READ -> (r = 0 \/ r = -1) ->
  x_pos (g_x g0) <= x_pos (g_x g') <= x_pos (g_x g0) + len0 ->
  g_fd g' = g_fd g0 -> (r = 0 -> g_skip g' = 0) -> (r = 0 -> g_size g0 <> 0 -> g_size g' <> 0) ->
  x_pos (g_x g') + g_skip g' <= x_pos (g_x g0) + len0 -> frm0 fc ->
  Q (g', r) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)).
Proof using Hsp63 Hlo0 HlenE HenvE LAWS client Hss64 skip_stack.
  intros st m m' g g' r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU WM MI Hgf' Her' Hrok' Eo Hm' Hr Hp
    Hfd Hskip Hsz Hsk' Hfc.
  pose proof (sk_env_sp st m g Hinv) as Hsp. destruct Hinv as (_ & Hfr & _ & Hgf & _). laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ sp tp lo Hsp (sk_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eo; exact Henv1|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split; [|split; [exact Hp| split; [exact Hfd| split; [exact Hskip| split; [exact Hsz| exact Hsk']]]]].
  unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
  split; [exact Hr|]. split; [exact Hm'|]. exact (conj Hgf' (conj Her' Hrok')).
Qed.

Lemma sk_munch184 : forall m m', munch [(A, A + 136)] m m' -> munch [(A, A + 184)] m m'.
Proof using All.
  intros m m' MU. eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *.
  destruct Hx as [Hx _]. split; [lia| exact I].
Qed.

(** gz_skip's return after no head write. *)
Lemma sk_same : forall st m m' g, sk_inv st m g -> munch [] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  gsk_frame m' sp ra s0 s1 -> sk_inv st m' g.
Proof using All.
  intros st m m' g Hinv MU WM MI FR.
  pose proof Hinv as (Henv & Hfr & _ & Hgf & Her & Hm & Hrok).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  assert (Hgf' : gzh st m' A (Some g)).
  { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf| exact Eain| exact MU| exact WM|
                         apply Forall_forall; intros iv _; exact I]. }
  eapply sk_inv_head; [exact Hinv| | exact WM| exact MI| exact FR| exact Hgf'| exact Her| exact Hm| exact Hrok| reflexivity].
  eapply munch_weaken; [|exact MU]. intros x _. exact I.
Qed.

(** gz_error(state, Z_BUF_ERROR, "unexpected end of file") at the end of the input. *)
Lemma sk_err : forall (g : G) (st : St) (m : mem) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G -> St -> machine_state -> Prop),
  sk_inv st m g -> g_how g = GZIP -> g_eof g = 1 -> frm0 fc ->
  (forall (g' : G) (st1 : St) (m1 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
          (F1 : bvmap 5 word) (fc1 : bv 32),
     sk_inv st1 m1 g' -> frm0 fc1 -> err_result g Z_BUF_ERROR g' ->
     K g' st1 (MS (mkR (wz PC_GSK_ERET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4
                       a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F1 (wz PC_GSK_ERET) fc1 None m1 (seg_rom usegs))) ->
  implM usegs (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) st K
    (MS (mkR (wz PC_GSK_ERET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) (wz A) (wz (-5))
             (wz PC_GSK_EMSG) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_ERROR_FN) fc None m (seg_rom usegs)).
Proof using All.
  intros g st m t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K Hinv Ehow0 Heof1 Hfc KK. laws.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok).
  destruct (sk_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  assert (Hs : g_size g <> 0).
  { destruct EL as [E|(_ & _ & S)]; [|exact S]. rewrite Ehow0 in E. unfold GZIP, LOOK in E. lia. }
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ &
                      Hpc & Hplen & _).
  pose proof Hfields as (F1 & F2 & _).
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  destruct (F1 Hs) as (pi & Epi & Einp). destruct (F2 Hol) as (po & Epo & Eoutp).
  destruct (Hz1 Hs) as (i & Ezi).
  pose proof Hmem as (_ & _ & _ & Hpath & _).
  pose proof (UngErr.gz_fp_rlive addr dblocks iblocks g pi po i Hs Epi Epo Ezi) as Efp.
  assert (HOr : Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
                       (fp_of addr (UngErr.rerr_rest iblocks g pi po i))).
  { pose proof Hdisj as D. rewrite Efp in D. cbn [ivs_disjoint] in D. destruct D as [D _].
    rewrite Forall_forall in D |- *. intros iv Hiv.
    unfold UngErr.rerr_rest, fp_of in Hiv. rewrite map_app in Hiv. cbn [map app fst snd] in Hiv.
    assert (Hiv' : In iv ((addr pi, addr pi + zlen (b_data (g_in g))) :: (addr po, addr po + zlen (b_data (g_out g)))
                          :: (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                          :: fp_of addr (msg_allocs g) ++ fp_of addr (iblocks i))).
    { destruct Hiv as [E|[E|[E|E]]]; [left; exact E| right; left; exact E| right; right; left; exact E|].
      right; right; right. apply in_or_app. right. exact E. }
    pose proof (D iv Hiv') as D'. cbv beta in D'. cbn [fst snd] in D'. exact D'. }
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite Forall_forall in R.
    pose proof (R _ (in_gzfp_owned addr dblocks iblocks g _ (in_fp addr _ _ (in_owned_msg dblocks iblocks g p bs E))))
      as R1.
    cbn [fst snd] in R1. unfold zlen in R1. lia. }
  pose proof (Lperm _ _ _ _ _ _ _ _ (UngErr.rerr_perm dblocks iblocks g pi po i Hs Epi Epo Ezi) Henv) as Henv'.
  pose proof (ERRC g Z_BUF_ERROR (Some msg_unexpected_eof) PC_GSK_EMSG (UngErr.rerr_rest iblocks g pi po i)
                nxt inp outp start skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Hinterr
                ltac:(lia) ltac:(lia) Hplen
                ltac:(unfold UngErr.rerr_rest; cbn [app]; right; right; left; reflexivity) HOr Hmok Hmr) as EC.
  cbv zeta in EC. rewrite <- Hfile in EC. unfold call_contract in EC.
  destruct (UPDecomp.ud_lit_eof m MI) as (Lc & Lro & Lsl).
  change UPDecomp.UGDC_MSG_EOF with PC_GSK_EMSG in Lc, Lro, Lsl.
  eapply implM_mono.
  { change (wz GZ_ERROR_FN) with (wz (gzio_pc_u FGz_error)).
    eapply EC; [exact Henv'| | rewrite sk_sp'; lia| exact sk_sp_mod| exact Hfc].
    cbv beta iota. split; [exact Hhead|]. split; [exact (conj (proj1 Hpath) Hpc)|]. split; [reflexivity|].
    split; [rewrite pa_gzw_wz; reflexivity|].
    split; [exact Lc|]. split; [exact Lro|]. split; [vm_compute; discriminate|]. split; [reflexivity| intros _; exact Lsl]. }
  intros g' s' ms' Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & GH2 & Hmsg2).
  rewrite ret_pc_even by (unfold PC_GSK_ERET; lia).
  pose proof Herr' as Herr0.
  pose proof Herr' as (have' & err' & msg' & Eg' & Eerr' & Ehave'). subst g'.
  pose proof (Lperm _ _ _ _ _ _ _ _
                (Permutation_sym (UngErr.rerr_perm dblocks iblocks (set_msg msg' (set_err err' (set_have have' g))) pi po i
                                    Hs Epi Epo Ezi)) Henv2) as Henv5.
  assert (Hrel2 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 A
                    (set_msg msg' (set_err err' (set_have have' g)))).
  { rewrite Hfile in Hzs, Hz, Hk2, GH2, Hmsg2 |- *.
    exact (rerr_rel0 usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zri_keeps m m2 g
             (set_msg msg' (set_err err' (set_have have' g))) Z_BUF_ERROR pi po i nxt inp outp start skip ni no ti to
             how eof past rst ao pad0 pad1 p1 p2 Hs Hm Eain Epi Epo Ezi Hzs Hfields Hmem Hz Hdisj Hrng Hk2
             Herr0 GH2 Hmsg2). }
  assert (Hgf2 : gzh s' m2 A (Some (set_msg msg' (set_err err' (set_have have' g))))).
  { split; [split; [exact Hfile| exact Hrel2]|]. intros g1 E. injection E as <-.
    split; [exact (UngErr.rerr_ok g _ Z_BUF_ERROR Hgok Herr0 ltac:(unfold in_int, Z_BUF_ERROR; lia))| split; lia]. }
  assert (Her2 : gz_er (Some (set_msg msg' (set_err err' (set_have have' g))))).
  { intros g1 E Hm1. injection E as <-.
    exact (PDecomp.pd_ge_er g have' err' msg' (Her g eq_refl) Hm Eerr' (fun _ => conj Heof1 Ehow0) Ehave' Hmo' Hm1). }
  assert (Hrok2 : rd_ok rd_eof (Some (set_msg msg' (set_err err' (set_have have' g)))) s').
  { intros g1 E Hm1. injection E as <-. eapply rd_frame; [exact Hfr2|]. exact (Hrok g eq_refl Hm). }
  pose proof (sk_fetch_ret st s' m m2 g _ Hinv Hfr2 Henv5 Hgf2 Her2 Hm Hrok2) as Hinv2.
  eapply KK; [exact Hinv2| exact Hfc2| exact Herr0].
Qed.

(** The skip loop at its head. *)
Lemma sk_loop : forall n (g : G) (st : St) (m : mem)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  sk_inv st m g -> 0 <= g_skip g < 2 ^ 63 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> x_pos (g_x g) + g_skip g <= x_pos (g_x g0) + len0 ->
  g_fd g = g_fd g0 -> (g_size g0 <> 0 -> g_size g <> 0) -> frm0 fc ->
  implM usegs (gz_skip_loop gops gfuel n g) st Q
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_HEAD) fc None m (seg_rom usegs)).
Proof using All.
  induction n as [|n IH]; intros g st m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    Hinv Hsk Hp0 Hpos Hfd Hsz Hfc.
  { cbn [gz_skip_loop]. apply ps_implM_gunr. }
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok).
  destruct (sk_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (Ehow & _ & Eain & _ & Hhv & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & Ok9 & _ & Ok11 & _ & _ & _ & _ & Ok16 & Ok17 & Ok18 & _ &
                      _ & _ & _ & Ok23 & _).
  unfold in_int in Ok9, Ok11, Ok18. pose proof HB as HB'. unfold POS_MAX in Ok3, HB'.
  pose proof Hfields as (_ & _ & _ & Frd & _ & Efs & _). destruct (Frd Hm) as (_ & Ehw & Eef & _).
  subst skip.
  pose proof Hzs as ZS0. rewrite Eain in ZS0.
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
  - destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
    + (* gz_fetch, then the loop again *)
      apply ps_skip_fetch; [exact Hh0| exact He0|].
      eapply implM_evt.
      { eapply gsk_to_fetch with (A := A) (eof := eof) (have := x_have (g_x g));
          first [exact HAlo | exact Hhead | lia]. }
      intros ms1 (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
      pose proof (FETCHC g A Hh0) as FC. unfold gz_contract, call_contract in FC.
      eapply implM_mono.
      { change (wz GZ_FETCH) with (wz (gzio_pc_u FGz_fetch)).
        eapply FC; [exact Henv| cbv beta; unfold rd_live; exact (conj (conj Hgf0 eq_refl) (conj Hm (conj Her Hrok)))|
                    rewrite sk_sp'; lia| exact sk_sp_mod| exact Hfc]. }
      intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
      destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
      destruct Hres as [(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 Hlr1]].
      cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1, Hlr1.
      rewrite ret_pc_even by (unfold PC_GSK_FRET; lia).
      pose proof (sk_fetch_ret st st2 m m2 g g1 Hinv Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1) as Hinv2.
      subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
      destruct Hpos1 as (Ep1 & Es1 & Ek1 & Eh1 & Ef1).
      destruct (sk_stk st2 m2 g1 Hinv2) as [STK2 MI2]. pose proof Hinv2 as (_ & _ & FR2 & _).
      destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _).
      pose proof Hgf1 as Hgf1c. destruct Hgf1c as [[Hfile1 Hrel1] Hok1].
      destruct (Hok1 g1 eq_refl) as [Hgok1 _].
      destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1 &
                         pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
      pose proof Hfields1 as (_ & _ & _ & _ & _ & Efs1 & _). subst skip1.
      pose proof Hgok1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sk1 & _).
      destruct Hr as [Er|Er]; subst r1.
      * replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity. cbv iota.
        destruct (Z.eq_dec (g_skip g1) 0) as [Hs1|Hs1].
        -- replace (g_skip g1 =? 0) with true by (symmetry; apply Z.eqb_eq; exact Hs1). cbv iota.
           eapply evt_cut; [eapply gsk_fetch_ok|]. intros ms3 (a1' & ->).
           eapply evt_mono.
           { eapply gsk_chk_done with (A := A).
             all: try exact HAlo. all: try exact FR2. all: try exact STK2. all: try exact MI2.
             all: first [exact Hhead1 | lia | (match goal with |- ?g => fail 1 g end)]. }
           intros ms4 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                       -> & MU3 & WM3 & MI3 & STK3 & _).
           assert (MUa : munch [(A, A + 136)] m2 m3) by (eapply munch_weaken; [|exact MU3]; intros x _; exact I).
           assert (Hgfa : gzh st2 m3 A (Some g1)).
           { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf1| exact Eain1| exact MU3| exact WM3|
                                  apply Forall_forall; intros iv _; exact I]. }
           eapply (sk_exit st2 m2 m3 g1 g1 0); [exact Hinv2| exact MUa| exact WM3| exact MI3| exact Hgfa| exact Her1|
             exact Hrok1| reflexivity| exact Hm1| left; reflexivity| rewrite Ep1; lia| rewrite Ef1; exact Hfd|
             intros _; exact Hs1| intros _ _; exact (proj1 Hlr1 eq_refl)| lia| exact Hfc2].
        -- replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs1). cbv iota.
           eapply implM_evt; [eapply gsk_fetch_ok|]. intros ms3 (a1' & ->).
           eapply implM_evt.
           { eapply gsk_chk_more with (A := A);
               first [exact HAlo | exact FR2 | exact STK2 | exact MI2 | exact Hhead1 | lia]. }
           intros ms4 (ra4 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m3 &
                       -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
           pose proof (sk_same st2 m2 m3 g1 Hinv2 MU3 WM3 MI3 FR3) as Hinv3.
           eapply IH; [exact Hinv3| lia| rewrite Ep1; exact Hp0| rewrite Ep1, Ek1 in *; lia|
                       rewrite Ef1; exact Hfd| intros E; exact (proj1 Hlr1 eq_refl)| exact Hfc2].
      * replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite Eh1, Hh0; reflexivity). cbv iota.
        eapply evt_mono.
        { eapply gsk_fetch_err with (A := A);
            first [exact HAlo | exact FR2 | exact STK2 | exact MI2 | exact Hhead1 | lia]. }
        intros ms4 H4. destruct H4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                                       -> & MU3 & WM3 & MI3 & STK3 & _).
        assert (MUa : munch [(A, A + 136)] m2 m3) by (eapply munch_weaken; [|exact MU3]; intros x _; exact I).
        assert (Hgfa : gzh st2 m3 A (Some g1)).
        { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf1| exact Eain1| exact MU3| exact WM3|
                               apply Forall_forall; intros iv _; exact I]. }
        eapply (sk_exit st2 m2 m3 g1 g1 (-1)); [exact Hinv2| exact MUa| exact WM3| exact MI3| exact Hgfa| exact Her1|
          exact Hrok1| reflexivity| exact Hm1| right; reflexivity| rewrite Ep1; lia| rewrite Ef1; exact Hfd|
          intros E; discriminate E| intros E; discriminate E| lia| exact Hfc2].
    + (* at the end of the input *)
      destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ege.
      * pose proof Ege as Ege0. apply andb_true_iff in Ege. destruct Ege as [Ege1 Ege2].
        apply Z.eqb_eq in Ege1. apply Z.eqb_eq in Ege2.
        assert (Heof1 : g_eof g = 1) by (destruct (Her g eq_refl Hm) as (_ & _ & _ & [E|E] & _); [contradiction| exact E]).
        apply ps_skip_err; [exact Hh0| exact He| exact Eain| exact Ege0|].
        eapply implM_evt.
        { eapply gsk_to_err with (A := A) (eof := eof) (have := x_have (g_x g)) (ni := ni) (ti := ti) (no := no)
            (ao := ao) (to := to) (zp1 := p1) (zp2 := p2).
            all: try first [exact HAlo | exact Hhead | exact ZS0 | (rewrite Ehw; exact Ege1) | exact Ege2 | lia]. }
        intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & x0 & x1 & x2 & -> & -> & -> & ->).
        eapply (sk_err g st m); [exact Hinv| exact Ege1| exact Heof1| exact Hfc|].
        intros g' st1 m1 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv1 Hfc1 Herr1.
        destruct Herr1 as (h' & e' & mg' & Eg' & _ & _). subst g'.
        set (g' := set_msg mg' (set_err e' (set_have h' g))) in *.
        pose proof Hinv1 as (_ & _ & FR1 & Hgf1 & Her1 & Hm1 & Hrok1).
        destruct (sk_stk st1 m1 g' Hinv1) as [STK1 MI1].
        destruct Hgf1 as [[Hfile1 Hrel1] Hok1]. destruct (Hok1 g' eq_refl) as [Hgok1 [HA1 HA631]].
        destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 &
                           ao1 & q0 & q1 & r1 & r2 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
        pose proof Hfields1 as (_ & _ & _ & _ & _ & Efs1 & _). subst skip1.
        destruct (Her1 g' eq_refl Hm1) as (_ & _ & Eain1 & _).
        pose proof Hzs1 as ZS1. rewrite Eain1 in ZS1.
        eapply evt_mono.
        { eapply gsk_after_err with (A := A); first [exact HAlo | exact FR1 | exact STK1 | exact Hhead1 | exact MI1 | lia]. }
        intros ms2 H2.
        destruct H2 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 &
                        -> & MU2 & WM2 & MI2 & STK2 & GH2).
        assert (Hgf2 : gzh st1 m2 A (Some (ps_end g'))).
        { refine (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                    st1 m1 m2 g' (ps_end g') A nxt1 nxt1 inp1 outp1 start1 (g_skip g') 0 ni1 no1 no1 ti1 to1 how1 eof1
                    past1 1 rst1 ao1 ao1 q0 q1 r1 r2 Hfile1 (ps_end_ok g' Hgok1) HA1 HA631 Hfields1 Hmem1 Hz1 Hdisj1 Hrng1
                    (sk_munch184 _ _ MU2) WM2 GH2 _
                    (ps_end_fields addr g' inp1 outp1 nxt1 start1 (g_skip g') ni1 no1 how1 eof1 past1 rst1 ao1 Hfields1 Hm1)
                    Eain1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
          change (s_ain (g_strm (ps_end g'))) with (s_ain (g_strm g')). rewrite Eain1.
          eapply rw_cells_transport; [exact ZS1| exact MU2| exact WM2|].
          cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
        eapply (sk_exit st1 m1 m2 g' (ps_end g') 0); [exact Hinv1| exact MU2| exact WM2| exact MI2| exact Hgf2|
          exact (ps_end_er g' Her1)| exact (ps_rd_same g' (ps_end g') st1 Hrok1 eq_refl eq_refl)| reflexivity| exact Hm1|
          left; reflexivity| unfold ps_end, g'; cbn [set_past set_skip14 set_seek set_skip set_msg set_err set_have set_x g_x x_pos]; lia|
          exact Hfd| intros _; reflexivity| intros _ H; exact (Hsz H)|
          unfold ps_end, g'; cbn [set_past set_skip14 set_seek set_skip set_msg set_err set_have set_x g_x x_pos g_skip]; lia|
          exact Hfc1].
      * assert (Hne : g_how g <> 2 \/ g_err g <> 0).
        { apply andb_false_iff in Ege. destruct Ege as [E|E]; apply Z.eqb_neq in E; [left| right]; exact E. }
        apply ps_skip_end; [exact Hh0| exact He| exact Eain| exact Ege|].
        eapply evt_mono.
        { eapply gsk_eof with (A := A) (eof := eof) (have := x_have (g_x g)) (ni := ni) (ti := ti) (no := no)
            (ao := ao) (to := to) (zp1 := p1) (zp2 := p2);
            first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact ZS0 | exact MI
                   | (rewrite Ehw; exact Hne) | (rewrite Ehw; lia) | lia]. }
        intros ms2 H2.
        destruct H2 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 &
                        -> & MU2 & WM2 & MI2 & STK2 & GH2).
        assert (Hgf2 : gzh st m2 A (Some (ps_end g))).
        { refine (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                    st m m2 g (ps_end g) A nxt nxt inp outp start (g_skip g) 0 ni no no ti to how eof past 1 rst ao ao
                    pad0 pad1 p1 p2 Hfile (ps_end_ok g Hgok) HA' HA63 Hfields Hmem Hz Hdisj Hrng (sk_munch184 _ _ MU2) WM2
                    GH2 _ (ps_end_fields addr g inp outp nxt start (g_skip g) ni no how eof past rst ao Hfields Hm)
                    Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
          change (s_ain (g_strm (ps_end g))) with (s_ain (g_strm g)). rewrite Eain.
          eapply rw_cells_transport; [exact ZS0| exact MU2| exact WM2|].
          cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
        eapply (sk_exit st m m2 g (ps_end g) 0); [exact Hinv| exact MU2| exact WM2| exact MI2| exact Hgf2|
          exact (ps_end_er g Her)| exact (ps_rd_same g (ps_end g) st Hrok eq_refl eq_refl)| reflexivity| exact Hm|
          left; reflexivity| unfold ps_end; cbn [set_past set_skip14 set_seek set_skip g_x x_pos]; lia| exact Hfd|
          intros _; reflexivity| intros _ H; exact (Hsz H)|
          unfold ps_end; cbn [set_past set_skip14 set_seek set_skip g_x x_pos g_skip]; lia| exact Hfc].
  - (* bytes in [out] *)
    apply ps_skip_have; [exact Hh|].
    rewrite pr_skip_have_eq.
    specialize (Hhv Hh).
    assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
    pose proof Hfields as (_ & Fout & Fnxt & _).
    destruct (Fout Hol) as (po & Eout & Eoutp).
    pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
    assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
    { change (In (addr po, addr po + zlen (b_data (g_out g)))
                 ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
    pose proof Hrng as Hrng'. rewrite Forall_forall in Hrng'. pose proof (Hrng' _ Hpo) as Rpo. cbn [fst snd] in Rpo.
    pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out.
    assert (C2 : 0 < x_have (g_x g) < 2^31) by lia.
    assert (C3 : 0 < nxt) by lia.
    assert (C4 : nxt + x_have (g_x g) < 2^63) by lia.
    assert (C5 : - 2^62 <= x_pos (g_x g)) by lia.
    assert (C6 : x_pos (g_x g) + g_skip g <= 2^62) by lia.
    assert (C7 : lo <= bv_unsigned sp - 64) by lia.
    assert (C8 : bv_unsigned sp < 2^63) by lia.
    destruct (Z_le_gt_dec (g_skip g) (x_have (g_x g))) as [Hle|Hgt].
    + (* the skip ends in [out]: return 0 *)
      replace (Z.min (g_skip g) (x_have (g_x g))) with (g_skip g) by lia.
      replace (g_skip (ps_upd g (g_skip g)) =? 0) with true
        by (unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; rewrite Z.sub_diag; reflexivity).
      cbv iota.
      eapply evt_mono.
      { eapply gsk_have_done with (A := A) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
          (past := past) (skip := g_skip g);
          first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
      intros ms2 H2.
      destruct H2 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 &
                      -> & MU2 & WM2 & MI2 & STK2 & GH2).
      assert (Hf2 := ps_upd_fields' g (g_skip g) inp outp nxt start (g_skip g) ni no how eof past rst ao Hfields Hm Hh
                       ltac:(lia)).
      rewrite Z.sub_diag in Hf2.
      assert (Hgf2 : gzh st m2 A (Some (ps_upd g (g_skip g)))).
      { refine (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                  st m m2 g (ps_upd g (g_skip g)) A nxt (nxt + g_skip g) inp outp start (g_skip g) 0 ni no no ti to how
                  eof past past rst ao ao pad0 pad1 p1 p2 Hfile
                  (ps_upd_ok' g (g_skip g) Hgok (fun _ => Hhv) Hh ltac:(lia) ltac:(lia) ltac:(unfold POS_MAX; lia))
                  HA' HA63 Hfields Hmem Hz Hdisj Hrng (sk_munch184 _ _ MU2) WM2 GH2 _ Hf2
                  Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
        change (s_ain (g_strm (ps_upd g (g_skip g)))) with (s_ain (g_strm g)). rewrite Eain.
        eapply rw_cells_transport; [exact ZS0| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
      eapply (sk_exit st m m2 g (ps_upd g (g_skip g)) 0); [exact Hinv| exact MU2| exact WM2| exact MI2| exact Hgf2|
        exact (ps_upd_er' g (g_skip g) Her Hm Hh ltac:(lia))|
        exact (ps_rd_same g (ps_upd g (g_skip g)) st Hrok eq_refl eq_refl)| reflexivity| exact Hm| left; reflexivity|
        unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos]; lia| exact Hfd|
        intros _; unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; lia| intros _ H; exact (Hsz H)|
        unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos g_skip]; lia| exact Hfc].
    + (* all of [out] skipped: the loop again *)
      replace (Z.min (g_skip g) (x_have (g_x g))) with (x_have (g_x g)) by lia.
      replace (g_skip (ps_upd g (x_have (g_x g))) =? 0) with false
        by (unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; symmetry; apply Z.eqb_neq; lia).
      cbv iota.
      eapply implM_evt.
      { eapply gsk_have_more with (A := A) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
          (past := past) (skip := g_skip g);
          first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
      intros ms2 H2.
      destruct H2 as (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m2 &
                      -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      assert (Hgf2 : gzh st m2 A (Some (ps_upd g (x_have (g_x g))))).
      { refine (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                  st m m2 g (ps_upd g (x_have (g_x g))) A nxt (nxt + x_have (g_x g)) inp outp start (g_skip g)
                  (g_skip g - x_have (g_x g)) ni no no ti to how eof past past rst ao ao pad0 pad1 p1 p2 Hfile
                  (ps_upd_ok' g (x_have (g_x g)) Hgok (fun _ => Hhv) Hh ltac:(lia) ltac:(lia) ltac:(unfold POS_MAX; lia))
                  HA' HA63 Hfields Hmem Hz Hdisj Hrng (sk_munch184 _ _ MU2) WM2 GH2 _
                  (ps_upd_fields' g (x_have (g_x g)) inp outp nxt start (g_skip g) ni no how eof past rst ao Hfields Hm Hh
                     ltac:(lia))
                  Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
        change (s_ain (g_strm (ps_upd g (x_have (g_x g))))) with (s_ain (g_strm g)). rewrite Eain.
        eapply rw_cells_transport; [exact ZS0| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
      pose proof (sk_inv_head st m m2 g (ps_upd g (x_have (g_x g))) Hinv MU2 WM2 MI2 FR2 Hgf2
                    (ps_upd_er' g (x_have (g_x g)) Her Hm Hh ltac:(lia)) Hm
                    (ps_rd_same g (ps_upd g (x_have (g_x g))) st Hrok eq_refl eq_refl) eq_refl) as Hinv2.
      eapply IH; [exact Hinv2| unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; lia|
                  unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos g_skip]; lia|
                  unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos g_skip]; lia|
                  exact Hfd| intros E; exact (Hsz E)| exact Hfc].
Qed.
End Paths.

(* ------------------------------------------------------------------------- *)
(* gz_skip                                                                   *)
(* ------------------------------------------------------------------------- *)

Theorem gz_skip_ok_u :
  gz_skip_stmt_u gops gfuel skip_stack addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof using ERRC Hse zri_keeps rd_frame FETCHC zri_frame zrd_frame law_below law_img LAWS client Halign Hss64 Hss stack_of gunr_munr gbind_mbind gret_mret.
  unfold gz_skip_stmt_u, call_contract. intros g file Hlen Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as [[Hf Ha0] [Hmode [Her Hrok]]].
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file a0. laws.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as HAal.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  unfold gz_skip. change (wz GZ_SKIP_PC_U) with (wz GZ_SKIP_PC_U).
  (* the loop *)
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  eapply implM_evt.
  { eapply gsk_to_head with (A := addr (g_self g)) (lo := lo).
    all: try exact Hhead. all: try exact STK. all: try exact MI. all: try exact HAal.
    all: try exact Hnz. all: try exact HAlo. all: try lia.
}
  intros ms1 Hat. unfold gsk_head in Hat.
  destruct Hat as (ra1 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  assert (Hsp' : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp - 32) by (rewrite unsigned_lit; lia).
  pose proof (Lpush c s m m1 _ sp (wz (bv_unsigned sp + -32)) tp lo Henv ltac:(rewrite Hsp'; lia) MU1' WM1 MI1)
    as Henv1.
  pose proof (Lloc c s m m1 sp [] lo MU1 WM1 ltac:(do 3 eexists; split; [eassumption| lia])) as Fr1.
  assert (Hgf1 : gzh s m1 (addr (g_self g)) (Some g)).
  { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hf0| | exact MU1| exact WM1|].
    - destruct (Her g eq_refl Hmode) as (_ & _ & E & _). exact E.
    - eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I]. }
  pose proof (conj Henv1 (conj Fr1 (conj FR1 (conj Hgf1 (conj Her (conj Hmode Hrok)))))) as Hinv1.
  eapply sk_loop.
  all: first [exact Hinv1 | exact Henv | exact Hsp | exact Hlo0 | exact Hsp63 | exact HAlo | exact Hnz | exact Hroom
             | exact Hfc | reflexivity | (intros H; exact H) | lia].
Qed.

End Skip.
