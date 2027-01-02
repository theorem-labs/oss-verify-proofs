(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 67a039b5e6a438f981939c727281bd19 *)
                                                  
(** * GzC3.PGzPrintf — gzprintf's contract from gzvprintf's, on gzio_fuzzer's image (c3)
(* reloc_lits: moved to the unpatched link (inv3) *)

    gzprintf (gzio 0x183ac) stores a2..a7 in its frame, points a2 at them (the va_list) and calls gzvprintf.
    Its contract follows from [gzvprintf_stmt] and [GzEnvLaws.env_laws].  Also here: what a write outside a
    handle's allocations leaves of it ([gzf_frame_c3]), and the post-step composition of [implM]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require Import GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require F_fwritex.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** Machine steps after a model action: what the action's post gives, a run reaches the final post from. *)
Lemma impl_post_evt_c3 : forall segs {node R} (atn : node -> machine_state -> Prop) (t : ITree.itree node R) Q Q' ms,
  ITree.impl segs atn t Q ms -> (forall r ms', Q r ms' -> evt segs (Q' r) ms') -> ITree.impl segs atn t Q' ms.
Proof.
  (* Ret, Vis, and (with gzio's Pick patch) Pick *)
  intros segs node R atn t. induction t; intros Q Q' ms Hi HQ; cbn in *;
    first [ eapply evt_cut; [exact Hi | exact (HQ _)]
          | eapply evt_mono; [exact Hi|]; intros ms1 [Hat Hk]; split; [exact Hat|]; intros rsp; eauto
          | destruct Hi as [bs Hb]; exists bs; eauto ].
Qed.
Lemma implM_post_evt_c3 : forall segs {St A} (c : M St A) s (Q Q' : A -> St -> machine_state -> Prop) ms,
  implM segs c s Q ms -> (forall a s' ms', Q a s' ms' -> evt segs (Q' a s') ms') -> implM segs c s Q' ms.
Proof.
  intros segs St A c s Q Q' ms H HQ. unfold implM in *. eapply impl_post_evt_c3; [exact H|].
  intros [|[a s']] ms'; cbn; [intros _; apply evt_done; exact I | apply HQ].
Qed.

(** A stack pointer lowered by [k] (the stepper's form). *)
Lemma sp_minus_c3 : forall (sp : word) k, - bv_unsigned sp <= k <= 0 ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + k)) = bv_unsigned sp + k.
Proof.
  intros sp k Hk. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  rewrite unsigned_lit_wrap. rewrite Z.mod_small; Lia.lia.
Qed.

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM psegs c s Q ms)
  | _ => idtac
  end.

(** A sub-run of a disjoint run is disjoint. *)
Lemma disj_sub_c3 : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' ->
  disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; intros a n a' n' H H1 H2 H3; cbn in *; [exact I|].
  destruct H as [H H']. split; [lia|]. eapply IH; eauto.
Qed.

(** The free stack misses what the gz layer owns. *)
Lemma stack_disj_c3 : forall (O : list (Z * Z)) lo sp,
  Forall (fun iv => snd iv <= lo \/ sp <= fst iv) O ->
  Forall (fun iv => disjoint_from [(lo, sp)] (fst iv) (snd iv - fst iv)) O.
Proof.
  intros O lo sp H. eapply Forall_impl; [|exact H]. intros [a b] Hab. cbn in *. split; [lia|exact I].
Qed.

(** The arguments' strings are at or above [sp]: writes below [sp] keep them, and they stay above a lower
    stack pointer. *)
Lemma vargs_ok_frame_c3 : forall segs m m' sp sp' lo slots args,
  vargs_ok segs m sp slots args -> munch [(lo, sp)] m m' -> sp' <= sp -> vargs_ok segs m' sp' slots args.
Proof.
  intros segs m m' sp sp' lo slots args. revert slots. induction args as [|a args IH]; intros slots H MU Hsp;
    [exact I|].
  destruct slots as [|w slots]; [destruct H|]. destruct H as [H1 H2]. split; [|eapply IH; eauto].
  destruct a as [v|b|str]; cbn in H1 |- *; try exact H1.
  destruct H1 as (slack & BY & HF & PAD & HSP). exists slack. split; [|split; [exact HF|split; [exact PAD|lia]]].
  eapply bytes_at_transport; [exact BY | exact MU |]. cbn. split; [lia|exact I].
Qed.

(** A format at or above [VA] is still there in memory unchanged at and above [VA], and above a lower [VA']. *)
Lemma fmt_in_agree_c3 : forall segs (m m' : mem) Fm VA VA' fmt,
  fmt_in segs m Fm VA fmt -> VA' <= VA -> (forall x : word, VA <= bv_unsigned x -> m' x = m x) ->
  fmt_in segs m' Fm VA' fmt.
Proof.
  intros segs m m' Fm VA VA' fmt [H|(BY & HF & H1 & H2 & H3 & HP)] HV Hag; [left; exact H|right].
  split; [|split; [exact HF|split; [exact H1|split; [lia|split; [exact H3|exact HP]]]]].
  eapply bytes_at_agree; [exact BY|]. intros x Hx. apply Hag. lia.
Qed.

Section Frame.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.

Local Notation gzf' := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

Lemma fp_in_c3 : forall (l : list (ptr * Z)) p n, In (p, n) l -> In (addr p, addr p + n) (fp_of addr l).
Proof. intros l p n H. apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) l (p, n)). exact H. Qed.

(** Writes that miss every allocation of a handle (and its pending input is in [in]) keep it. *)
Lemma gzf_frame_src : forall (s : St) m m' W file (f : option G),
  gzf' s m file f -> (forall g, f = Some g -> src_ok g) -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (owned dblocks iblocks f)) ->
  gzf' s m' file f.
Proof.
  intros s m m' W file f [Hrel Hok] Hwr MU WM Hd. split; [|exact Hok].
  destruct f as [g|]; [|exact Hrel]. cbn [gzf_rel] in Hrel |- *.
  destruct Hrel as [Hfile Hg]. split; [exact Hfile|].
  pose proof (Hwr g eq_refl) as Hsrc.
  destruct Hg as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 & p1 & p2 &
                  Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  cbn [owned gz_allocs fp_of map] in Hd. apply Forall_cons_iff in Hd. destruct Hd as [Hd0 Hdo]. cbn [fst snd] in Hd0.
  rewrite <- Hfile in Hd0. unfold GZ_STATE_SIZE in Hd0.
  change (map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) (gz_owned dblocks iblocks g))
    with (fp_of addr (gz_owned dblocks iblocks g)) in Hdo.
  assert (Hdo' : forall p n, In (p, n) (gz_owned dblocks iblocks g) -> 0 <= n -> disjoint_from W (addr p) n).
  { intros p n Hin Hn. rewrite Forall_forall in Hdo. specialize (Hdo _ (fp_in_c3 _ _ _ Hin)). cbn [fst snd] in Hdo.
    replace (addr p + n - addr p) with n in Hdo by lia. exact Hdo. }
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [eapply rw_cells_transport; [exact Hhead | exact MU | exact WM |];
          eapply disj_sub_c3; [exact Hd0 | lia | | lia]; rewrite gz_head_size; cbn; lia|].
  split; [eapply rw_cells_transport; [exact Hzs | exact MU | exact WM |];
          eapply disj_sub_c3; [exact Hd0 | unfold GZ_OFF_STRM; lia | | lia]; rewrite zs_head_size;
          unfold GZ_OFF_STRM, ZSTREAM_PUB; cbn; lia|].
  split; [exact Hfields|].
  destruct Hfields as (Fin & Fout & _ & _ & _ & _ & _ & _).
  destruct Hmem as (Min & Mout & Musr & Mpath & Mmsg).
  split.
  { split; [| split; [| split; [| split]]].
    - intros Hs. specialize (Min Hs). destruct (Fin Hs) as (p & Ep & ->).
      eapply u8arr_transport; [exact Min | exact MU | exact WM |].
      unfold gz_bytes. rewrite length_map. apply Hdo'; [| unfold zlen; lia].
      unfold gz_owned. apply in_or_app. left. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
      apply in_or_app. left. unfold buf_allocs. rewrite Ep. left. reflexivity.
    - intros Hl. specialize (Mout Hl). destruct (Fout Hl) as (p & Ep & ->). destruct Hl as [Hs _].
      eapply u8arr_transport; [exact Mout | exact MU | exact WM |].
      unfold gz_bytes. rewrite length_map. apply Hdo'; [| unfold zlen; lia].
      unfold gz_owned. apply in_or_app. left. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
      apply in_or_app. right. unfold buf_allocs. rewrite Ep. left. reflexivity.
    - intros Ha. specialize (Musr Ha). destruct (Hsrc Ha) as [off Eo]. rewrite Eo in Musr |- *. exact Musr.
    - eapply u8arr_transport; [exact Mpath | exact MU | exact WM |].
      unfold gz_bytes. rewrite length_map, length_app. cbn [length]. apply Hdo'; [| lia].
      unfold gz_owned. apply in_or_app. right. replace (Z.of_nat (length (snd (g_path g)) + 1))
        with (zlen (snd (g_path g)) + 1) by (unfold zlen; lia). left. reflexivity.
    - intros p bs Em. specialize (Mmsg p bs Em).
      eapply u8arr_transport; [exact Mmsg | exact MU | exact WM |].
      unfold gz_bytes. rewrite length_map, length_app. cbn [length]. apply Hdo'; [| lia].
      unfold gz_owned. apply in_or_app. right. right. apply in_or_app. left. rewrite Em.
      replace (Z.of_nat (length bs + 1)) with (zlen bs + 1) by (unfold zlen; lia). left. reflexivity. }
  split.
  { unfold gz_zstate in Hz |- *.
    assert (Hzd : forall l, (forall pn, In pn l -> In pn (gz_owned dblocks iblocks g)) ->
              Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv.
      destruct Hiv as ([p n] & <- & Hin). specialize (Hl _ Hin). cbn [fst snd].
      rewrite Forall_forall in Hdo. exact (Hdo _ (fp_in_c3 _ _ _ Hl)). }
    assert (Hpriv : disjoint_from W (file + GZ_OFF_STRM + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB))
      by (eapply disj_sub_c3; [exact Hd0 | unfold GZ_OFF_STRM, ZSTREAM_PUB; lia | unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE; lia
                              | unfold ZSTREAM_PUB, ZSTREAM_SIZE; lia]).
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj | exact MU | exact WM |].
      cbn. eapply disj_sub_c3; [exact Hpriv | lia | unfold ZSTREAM_SIZE, ZSTREAM_PUB; lia | lia].
    - destruct Hz as (Hzd' & Eti & Eto). split; [|split; assumption].
      eapply zrd_frame; [exact Hzd' | exact MU | exact WM | exact Hpriv |]. apply Hzd.
      intros pn Hin. unfold gz_owned. apply in_or_app. right. right. apply in_or_app. right.
      unfold z_allocs. rewrite Ez. exact Hin.
    - destruct Hz as (Hzi & Eti & Eto). split; [|split; assumption].
      eapply zri_frame; [exact Hzi | exact MU | exact WM | exact Hpriv |]. apply Hzd.
      intros pn Hin. unfold gz_owned. apply in_or_app. right. right. apply in_or_app. right.
      unfold z_allocs. rewrite Ez. exact Hin. }
  split; [exact Hdisj | exact Hrng].
Qed.

Lemma gzf_frame_c3 : forall (s : St) m m' W file (f : option G),
  gzf' s m file f -> api_ok f -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (owned dblocks iblocks f)) ->
  gzf' s m' file f.
Proof.
  intros s m m' W file f Hf Hwr MU WM Hd. eapply gzf_frame_src; [exact Hf | | exact MU | exact WM | exact Hd].
  intros g E. exact (proj1 (Hwr g E)).
Qed.
End Frame.

Section W.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis Hlaws : env_laws psegs addr env frame client.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hvp : gzvprintf_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                   env frame wr_ok.
Hypothesis Hstk_vp : 64 + stack_of FGzvprintf <= stack_of FGzprintf.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.

Theorem gzprintf_ok :
  gzprintf_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof.
  unfold gzprintf_stmt, gz_contract, call_contract. intros f file Fm fmt args out Hgvs Hsh Hlen Hroom Hwr.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (Hat & Hfmt & Ha1 & Hva & Hwok) Hlo Hsp Hfc.
  subst a1. unfold gzio_pc.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  pose proof (Hstk_nn FGzvprintf) as Hvn.
  assert (Hlo64 : lo <= bv_unsigned sp - 64) by lia.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (keep_intro _ Hat) as Kat. clear Hat.
  pose proof (keep_intro _ Hva) as Kva. clear Hva.
  pose proof (keep_intro _ Hfmt) as Kfmt. clear Hfmt.
  carve_frame 64%nat Hst.
  apply (rw_cells_split_CB psegs _ _ [] 64 junk [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  unfold gzprintf. unfold implM. apply impl_from_evt.
  (* the frame: va_list pointer, ra, a2..a7; a2 = the va_list; the call *)
  do 11 zstep.
  ileave.
  pose proof Hvp as Hvp'. unfold gzvprintf_stmt, gz_contract, call_contract in Hvp'. cbn [gzio_pc] in Hvp'.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply sp_minus_c3; lia).
  eapply implM_post_evt_c3.
  { eapply (Hvp' f file Fm (bv_unsigned sp + -48) fmt args [a2; a3; a4; a5; a6; a7] out Hgvs Hsh Hlen Hroom Hwr).
    - eapply (Lpush c s m _ _ sp _ tp lo Henv).
      + rewrite Esp. lia.
      + eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [Hx1 _]. split; [exact Hx1 | exact I].
      + exact WM.
      + assumption.
    - unfold keep in Kat, Kva, Kfmt. destruct Kat as [Hgzf Ha0].
      split; [split; [| exact Ha0]|].
      { eapply (gzf_frame_c3 addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame);
          [exact Hgzf | exact Hwr | exact MU | exact WM | apply stack_disj_c3; exact Hssep]. }
      split.
      { eapply fmt_in_agree_c3; [exact Kfmt | lia |]. intros x Hx. apply MU. cbn. split; [lia | exact I]. }
      split; [reflexivity|]. split; [reflexivity|].
      split; [| exact Hwok].
      split.
      + apply (proj1 (F_fwritex.rw_cells_app psegs _ _ [_; _] _)) in FR. destruct FR as [_ FRa].
        cbn [cells_size csize Nat.add app] in FRa.
        replace (bv_unsigned sp + -64 + Z.of_nat 16) with (bv_unsigned sp + -48) in FRa by lia.
        pose proof (rw_cells_bytes_at _ _ _ _ FRa) as BY. cbn [cells_bytes cbytes] in BY. exact BY.
      + rewrite Esp. split; [lia|]. eapply vargs_ok_frame_c3; [exact Kva | exact MU | lia].
    - rewrite Esp. lia.
    - rewrite Esp. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  (* back from gzvprintf: ra, sp, ret *)
  intros r s' ms' Hpost.
  destruct Hpost as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' &
                     F' & fc' & m2 & Ems & Hfc' & Henv' & Hfr' & Hkp' & HR).
  subst ms'.
  replace (ret_pc (Z_to_bv 64 99560)) with (Z_to_bv 64 99560) by (apply bv_eq; vm_compute; reflexivity).
  assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -64)
                  [C8 (Z_to_bv 64 (bv_unsigned sp + -48)); C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]).
  { apply (rw_cells_agree psegs _ m2 _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I]. }
  clear FR.
  zstep. zstep. zstep.
  apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc'|].
  split.
  { eapply (Lpop c s' m2 _ sp _ tp lo s m _ Henv' Henv).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells psegs _ _ _ FR2) as Hs2. cbn [cells_size csize Nat.add Z.of_nat] in Hs2.
      change (Z.of_nat 64) with 64 in Hs2. replace (bv_unsigned sp + -64 + 64) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  split.
  { eapply Ltrans; [eapply (Lloc c s m _ sp [] lo); [exact MU | exact WM | do 3 eexists; split; [eassumption| lia]] |].
    eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]. }
  split; [apply keeps_nil|].
  exact HR.
Qed.

End W.
