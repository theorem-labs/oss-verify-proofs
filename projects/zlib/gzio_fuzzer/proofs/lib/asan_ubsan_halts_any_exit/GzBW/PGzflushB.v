(* SPDX-License-Identifier: MIT *)

(* zlib 1.4 Section: 1.4's gzflush
   (0x8af74, frame 48) first clears the error stall with gz_error(state, Z_OK, NULL) (jal at 0x8b018), so the
   Section takes gz_error's contract as PGzclose_wB does ([Hpc_e], [Hstk_e], [Hfk_e], [Hcr_e], gz_error's live
   chunks in [Hlvzc], [HERR]) and the errno pair of GzWriteContractsB's ERRNO_IV form ([Hclkeep], [Hcl_errno]).
   r3's gzflush_stmtAr pays [cr_of FGz_error] on top of [cr_flusho]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzU Require Import UTrap.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** A C int below 5 as an unsigned word is in 0..4. *)
Lemma int_umod_le4 : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> v mod 18446744073709551616 <= 4 -> 0 <= v <= 4.
Proof.
  intros v Hv H. change 18446744073709551616 with (2 ^ 64) in H.
  destruct (Z_lt_le_dec v 0) as [Hn|Hp].
  - replace (v mod 2 ^ 64) with (v + 2 ^ 64) in H by (apply Z.mod_unique with (-1); lia). lia.
  - rewrite Z.mod_small in H by lia. lia.
Qed.

(** 1.4: the head's pad0 bytes at offset 8 are again's. *)
Lemma pad0_len_le : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (pad0 : list byte),
  (length (pad0_14 g pad0) <= 16)%nat.
Proof.
  intros ptr DS IS g pad0. unfold pad0_14. rewrite !length_app, length_le4, length_firstn.
  destruct (g_mode g =? GZ_READ); [rewrite length_le4| rewrite length_firstn]; rewrite length_firstn; lia.
Qed.

Lemma pad0_again : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (pad0 : list byte),
  length (firstn 4 (skipn 12 (pad0_14 g pad0))) = 4%nat ->
  firstn 4 (skipn 8 (pad0_14 g pad0)) = le4 (Z_to_bv 64 (g_again g)).
Proof.
  intros ptr DS IS g pad0 H0.
  assert (H : length (pad0_14 g pad0) = 16%nat).
  { pose proof (pad0_len_le g pad0). rewrite length_firstn, length_skipn in H0. lia. }
  clear H0. unfold pad0_14 in *.
  set (A1 := firstn 4 pad0) in *.
  set (M := if g_mode g =? GZ_READ then le4 (Z_to_bv 64 (g_junk g)) else firstn 4 (skipn 4 pad0)) in *.
  set (R := firstn 4 (skipn 12 pad0)) in *.
  assert (LA : (length A1 <= 4)%nat) by (unfold A1; rewrite length_firstn; lia).
  assert (LM : (length M <= 4)%nat).
  { unfold M. destruct (g_mode g =? GZ_READ); [rewrite length_le4; lia| rewrite length_firstn; lia]. }
  assert (LR : (length R <= 4)%nat) by (unfold R; rewrite length_firstn; lia).
  rewrite !length_app, length_le4 in H.
  assert (LA' : length A1 = 4%nat) by lia.
  assert (LM' : length M = 4%nat) by lia.
  try rewrite <- !app_assoc. rewrite skipn_app, skipn_all2 by lia. rewrite LA'. cbn [app].
  change (8 - 4)%nat with 4%nat. rewrite skipn_app, skipn_all2 by lia. rewrite LM'. cbn [app].
  change (4 - 4)%nat with 0%nat. rewrite skipn_O.
  rewrite firstn_app, firstn_all2 by (rewrite length_le4; lia). rewrite length_le4.
  change (4 - 4)%nat with 0%nat. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

Section Gzflush.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Hypothesis Halign : law_owned_align addr env.  (* B (UBSan): the handle alignment arm, as PGzzeroB / PGzwriteB *)
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable stack_of : gz_fn -> Z.
Hypothesis Hstk_rt : 48 + RT_STACK <= stack_of FGzflush.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_api := (GzContracts.res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

Lemma wivs_disjoint_app : forall l1 l2,
  ivs_disjoint (l1 ++ l2) <->
  ivs_disjoint l1 /\ ivs_disjoint l2 /\ Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a) l2) l1.
Proof.
  induction l1 as [|a l1 IH]; intros l2; cbn [app ivs_disjoint].
  - split; [intros H; split; [exact I| split; [exact H| constructor]]| intros (_ & H & _); exact H].
  - split.
    + intros [Ha H]. apply Forall_app in Ha. destruct Ha as [Ha1 Ha2]. apply IH in H. destruct H as (H1 & H2 & H3).
      split; [split; assumption|]. split; [exact H2|]. constructor; assumption.
    + intros ((Ha1 & H1) & H2 & H3). apply Forall_cons_iff in H3. destruct H3 as [Ha2 H3].
      split; [apply Forall_app; split; assumption|]. apply IH. split; [exact H1| split; assumption].
Qed.

(** What gz_error keeps of a write handle besides its state block and message. *)
Definition wrest (g : G) : list (ptr * Z) :=
  (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
  ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g.

Lemma wrest_perm : forall g : G,
  Permutation (owned (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ wrest g).
Proof.
  intros g. cbn [owned]. unfold gz_allocs, gz_owned, msg_allocs, wrest. apply perm_skip.
  destruct (g_msg g) as [[q cs]|]; cbn [app]; [| reflexivity].
  eapply perm_trans; [apply Permutation_app_head; apply perm_swap| apply Permutation_sym; apply Permutation_middle].
Qed.

Lemma wrest_perm' : forall (g g' : G), g_self g' = g_self g -> fst (g_path g') = fst (g_path g) ->
  g_size g' = g_size g -> g_in g' = g_in g -> g_out g' = g_out g -> s_z (g_strm g') = s_z (g_strm g) ->
  snd (g_path g') = snd (g_path g) ->
  Permutation ((g_self g, GZ_STATE_SIZE) :: msg_allocs g' ++ wrest g) (owned (Some g')).
Proof.
  intros g g' E1 E2 E3 E4 E5 E6 E7. apply Permutation_sym.
  assert (Er : wrest g' = wrest g).
  { unfold wrest, z_allocs. rewrite E2, E3, E4, E5, E6, E7. reflexivity. }
  rewrite <- Er, <- E1. apply wrest_perm.
Qed.


(** After gz_error(state, Z_OK, NULL) on a write handle: the new head cells, everything else kept. *)
Lemma rel_err_w : forall m m' (g g' : G) err nxt inp outp start skip ni no ti to how eof past rst ao
                         pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  g_mode g = GZ_WRITE -> (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  rw_cells bsegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  keeps bsegs ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (wrest g)) m m' ->
  err_result g err g' ->
  rw_cells bsegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  rw_cells bsegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no ao to p1 p2).
Proof using Hzrd Hzri.
  intros m m' g g' err nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         Hmw Hsrc Hzs Hf Hmem Hz Hk Her Hhead'.
  destruct Her as (h' & e' & mg' & -> & He & Hh).
  apply (rw_cells_agree bsegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
  rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia.
Qed.

(** The whole relation after gz_error(state, Z_OK, NULL) on a write handle (no message left). *)
Lemma rel_err_gw : forall m m' (g g' : G) err nxt inp outp start skip ni no ti to how eof past rst ao
                         pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  g_mode g = GZ_WRITE -> (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  rw_cells bsegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps bsegs ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (wrest g)) m m' ->
  err_result g err g' -> g_msg g' = None ->
  rw_cells bsegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g'.
Proof using Hzrd Hzri.
  intros m m' g g' err nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         Hmw Hsrc Hzs Hf Hmem Hz Hdisj Hrng Hk Her Hnm Hhead'.
  pose proof (rel_err_w m m' g g' err nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
                Hmw Hsrc Hzs Hf Hmem Hz Hk Her Hhead') as Hzs'.
  destruct Her as (h' & e' & mg' & -> & He & Hh). cbn in Hnm. subst mg'.
  assert (Hpin : forall iv, In iv (fp_of addr (wrest g)) ->
                 In iv ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (wrest g))) by (intros iv H; right; exact H).
  assert (Hzin : forall iv, In iv (fp_of addr (z_allocs dblocks iblocks g)) -> In iv (fp_of addr (wrest g))).
  { intros iv H. unfold wrest, fp_of. rewrite map_app. apply in_or_app. right. right. exact H. }
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split; [exact Hzs'|].
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split; [intros Hol _; apply Hf3; [exact Hol| intros Hr; exfalso; rewrite Hmw in Hr; unfold GZ_WRITE, GZ_READ in Hr;
                                       discriminate]|].
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    pose proof Hf as (Hfi & Hfo & _).
    split.
    { intros Hsz. destruct (Hfi Hsz) as (pi & Epi & Einp).
      apply (u8arr_agree bsegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| apply Hpin| |].
      - unfold wrest, fp_of. rewrite (proj2 (Z.eqb_neq _ _) Hsz). unfold buf_allocs at 1. rewrite Epi.
        cbn [app map]. left. reflexivity.
      - cbn [fst snd]. lia.
      - cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros Hol. destruct (Hfo Hol) as (po & Epo & Eoutp). pose proof Hol as [Hsz _].
      apply (u8arr_agree bsegs m m' _ _ (Hou Hol)).
      eapply keeps_agree_iv; [exact Hk| apply Hpin| |].
      - unfold wrest, fp_of. rewrite (proj2 (Z.eqb_neq _ _) Hsz). unfold buf_allocs. rewrite Epo.
        destruct (b_ptr (g_in g)); cbn [app map]; [right; left; reflexivity| left; reflexivity].
      - cbn [fst snd]. lia.
      - cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros Ha. destruct (Hsrc Ha) as [off Eo]. specialize (Huser Ha).
      change (s_src (g_strm (set_msg None (set_err e' (set_have h' g))))) with (s_src (g_strm g)).
      rewrite Eo in Huser |- *. exact Huser. }
    split.
    { apply (u8arr_agree bsegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| apply Hpin| |].
      - unfold wrest, fp_of. rewrite map_app. apply in_or_app. right. left. reflexivity.
      - cbn [fst snd]. lia.
      - cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. cbn in Em. discriminate Em. }
  split.
  { unfold gz_zstate in Hz |- *. cbn [set_msg set_err set_have set_x g_strm].
    assert (HA0 : forall S n, S = A + GZ_OFF_STRM -> n = ZSTREAM_SIZE ->
              exists jv, In jv ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (wrest g))
                         /\ fst jv <= fst (S + ZSTREAM_PUB, S + n) /\ snd (S + ZSTREAM_PUB, S + n) <= snd jv).
    { intros S n -> ->. exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
      unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. apply (rw_cells_agree bsegs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact Hk| left; reflexivity| |].
      + unfold GZ_OFF_STRM, ZSTREAM_PUB. lia.
      + cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzrd _ m m' _ d Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons; [exact (HA0 _ _ eq_refl eq_refl)|]. apply Forall_forall. intros iv Hiv. exists iv.
      split; [apply Hpin, Hzin; unfold z_allocs; rewrite Ez; exact Hiv| lia].
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzri m m' _ i Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons; [exact (HA0 _ _ eq_refl eq_refl)|]. apply Forall_forall. intros iv Hiv. exists iv.
      split; [apply Hpin, Hzin; unfold z_allocs; rewrite Ez; exact Hiv| lia]. }
  (* the footprint: the entry's without its message *)
  set (X := fp_of addr ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                         ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])).
  set (Y := fp_of addr (z_allocs dblocks iblocks g)).
  assert (Eg : gz_fp addr dblocks iblocks g = X ++ fp_of addr (msg_allocs g) ++ Y).
  { unfold X, Y, gz_fp, gz_allocs, gz_owned, msg_allocs, fp_of.
    rewrite ?map_app; cbn [map app fst snd]; rewrite ?map_app, <- ?app_assoc; cbn [map app fst snd];
    rewrite ?map_app, <- ?app_assoc; cbn [map app fst snd]; reflexivity. }
  assert (Eg' : gz_fp addr dblocks iblocks (set_msg None (set_err e' (set_have h' g))) = X ++ Y).
  { unfold X, Y, gz_fp, gz_allocs, gz_owned, fp_of. cbn [g_msg set_msg set_err set_have g_self g_size g_in g_out g_path g_strm].
    rewrite ?map_app; cbn [map app fst snd]; rewrite ?map_app, <- ?app_assoc; cbn [map app fst snd];
    rewrite ?map_app, <- ?app_assoc; cbn [map app fst snd]; reflexivity. }
  rewrite Eg'. rewrite Eg in Hdisj, Hrng.
  apply wivs_disjoint_app in Hdisj. destruct Hdisj as (D1 & D2 & D3).
  apply wivs_disjoint_app in D2. destruct D2 as (_ & D22 & _).
  apply Forall_app in Hrng. destruct Hrng as [R1 R2]. apply Forall_app in R2. destruct R2 as [_ R22].
  split.
  - apply wivs_disjoint_app. split; [exact D1|]. split; [exact D22|].
    eapply Forall_impl; [| exact D3]. intros a Ha. apply Forall_app in Ha. exact (proj2 Ha).
  - apply Forall_app. split; assumption.
Qed.
(** gz_error keeps a write handle's API invariant (its message law from gz_error's post). *)
Lemma api_err_w : forall (g g' : G) err, api_ok (Some g) -> g_mode g = GZ_WRITE -> msg_ok g' -> err_result g err g' ->
  api_ok (Some g').
Proof.
  intros g g' err Ha Hm Hmo (h' & e' & mg' & -> & _ & _) g1 E. inversion E; subst g1. clear E.
  destruct (Ha g eq_refl) as (Hs & Hw & _). split; [exact Hs|]. split.
  - intros _. destruct (Hw Hm) as (H1 & H2 & H3 & _ & H5 & H6 & H7).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact Hmo|].
    split; [exact H5|]. split; [exact H6| exact H7].
  - intros Hr. exfalso. cbn in Hr. rewrite Hm in Hr. unfold GZ_WRITE, GZ_READ in Hr. discriminate.
Qed.


(** gzflush's post at runtime state [Σ'] (the call's [gz_post] and [rt_after_f]). *)
Definition fl_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (f : option G) (file : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo
               ERRNO_IV [] (fun r0 : option G * Z => owned (fst r0)) (fun r0 s0' m0' a0' => res_api f 0 file r0 s0' m0' a0' /\ sz_keep f (fst r0) /\ errno_cellA m0') r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** fix (B): the result [g2] of a write handle [g] is a write handle (the post [HA]'s res_api, its gz_step), so the
    API's refund [cr_backo (Some g2)] is the callee's [cr_back g2]. *)
Local Ltac fl_backo_write HA g g2 Hm :=
  let msq := fresh "msq" in let Hpq := fresh "Hpq" in let Hrq := fresh "Hrq" in let Hst := fresh "Hst" in
  let Em := fresh "Em" in
  destruct (asta_eq _ _ _ _ _ HA) as (msq & (Hpq & _) & _);
  destruct Hpq as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & Hrq);
  destruct Hrq as ((_ & _ & Hst & _) & _);
  destruct Hst as [_ Hst];
  destruct (Hst g g2 eq_refl eq_refl) as (Em & _);
  rewrite Hm in Em;
  erewrite cr_backo_write by exact Em.

(** The epilogue at 0x8abb4 (the result from a2; ra, s0..s3 back; the frame popped; the return), at runtime state
    [Σ'] from memory [m2], whose frame cells are the entry's. *)
Lemma fl_exit : forall (f : option G) (file : Z) (r : option G * Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s2' : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (junk : list byte),
  env c s m (owned f) sp tp lo ->
  env c s2' m2 (owned (fst r)) (wz (bv_unsigned sp + -48)) tp lo -> tp = wz TP_A ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (fst r)) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (fst r)))%nat ->
  frame c s s2' m m2 sp ERRNO_IV ->
  rw_cells bsegs m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -48) ->
  res_api f 0 file r s2' m2 a0 -> sz_keep f (fst r) -> errno_cellA m2 ->
  frm0 fc -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (fl_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file r s2')
    (MS (mkR r0 (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x9a908) fc None m2 (seg_rom bsegs)).
Proof using Hlaws client.
  intros f file r Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s2' m m2 lo r0 t0 t1 t2 x0 x1 a0 a1 a2
         a3 a4 a5 a6 a7 x2 x3 x4 t3 t4 t5 t6 F fc junk Henv0 Henv2 Htp Hlive Hcl Hcf Hbd Hfr FR HART Hmi Hstk HR Hszk Hec Hfc Hlo Hsp63.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 48) with 48 in Hsfr. replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv2) as Kenv2. clear Henv2.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, KR, Kenv2, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c s2' m2 _ sp _ tp lo s m _ Kenv2 Henv0); [rewrite Hs48; lia| rewrite Hs48; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr|]. split; [apply keeps_nil| exact (conj KR (conj Hszk Hec))].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge bsegs m2 lo (bv_unsigned sp + -48) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** From 0x8aba8 (after gz_comp, or after gz_zero's failure): the check on err passes, err, the epilogue. *)
Lemma fl_end : forall (g0 g2 : G) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s' : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (junk : list byte),
  env c s m (owned (Some g0)) sp tp lo ->
  env c s' m2 (owned (Some g2)) (wz (bv_unsigned sp + -48)) tp lo -> tp = wz TP_A ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (Some g2)) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (Some g2)))%nat ->
  frame c s s' m m2 sp ERRNO_IV ->
  rw_cells bsegs m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -48) ->
  gzf s' m2 (addr (g_self g2)) (Some g2) -> gz_step (Some g0) (Some g2) 0 -> api_ok (Some g2) -> sz_keep (Some g0) (Some g2) ->
  errno_cellA m2 ->
  frm0 fc -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (fl_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g0) (addr (g_self g2))
               (Some g2, g_err g2) s')
    (MS (mkR r0 (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz (addr (g_self g2) + 120)) x1 a0 a1 a2 a3 a4 a5 a6
             a7 (wz ((addr (g_self g2) + 120) ≫ 3 + 2147450880)) x3 x4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x9a8fc) fc None m2 (seg_rom bsegs)).
Proof using AF Hlaws client.
  intros g0 g2 Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s' m m2 lo r0 t0 t1 t2 x1 a0 a1 a2 a3 a4 a5
         a6 a7 x3 x4 t3 t4 t5 t6 F fc junk Henv0 Henv2 Htp Hlive Hcl Hcf Hbd Hfr FR HART Hmi Hstk Hf2 Hstep Hapi2 Hszk2 Hec Hfc Hlo Hsp63.
  pose proof Hf2 as Hf2'. destruct Hf2' as [[_ Hrel] Hok]. destruct (Hok g2 eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead.
  assert (Hin : In (addr (g_self g2), GZ_STATE_SIZE) (rt_live RT Σ')) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ' m2 _ _ HART Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ' m2 _ _ HART Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (acc_zero_byte m2 _ _ (addr (g_self g2) + 120) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g2) + 120) 8 ltac:(lia)); lia) ltac:(lia)) as SH1.
  pose proof (bytes_at_ov_read bsegs m2 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  assert (Hb1 : 0 <= (addr (g_self g2) + 120) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  eapply (fl_exit (Some g0) (addr (g_self g2)) (Some g2, g_err g2) Σ').
  all: first [eassumption | exact (sz_keep_refl _) | lia | idtac].
  split; [split; [rewrite gzw_wz; reflexivity| exact Hf2]|].
  split; [cbn [snd]; lia|]. split; [exact Hstep| exact Hapi2].
Qed.

(** The Z_STREAM_ERROR returns before gz_error: NULL, a non-writing handle. *)
Lemma gzflush_wexit : forall (f : option G) (file flush : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  in_int flush ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned f) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m (wz file) ->
  lo <= bv_unsigned sp - stack_of FGzflush -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok f ->
  (forall g, f = Some g -> not_writing g = true) -> errno_cellA m ->
  evt bsegs (fl_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file (f, Z_STREAM_ERROR) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz file) (gzw flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0x9a7fc m).
Proof using Hstk_rt AF Hzri Hzrd Hlaws Halign client.
  intros f file flush ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ Hfl (Henv & Htp & Hlive & Hcl & Hcf & Hbd) [Hf _] Hlo Hsp Hfc HART Hcall Hapi Hex Hec0.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 48%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Kf, Kenv, KART.
  try (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m0 end).
  assert (HART0 : ART RT Σ m0).
  { apply (af_frame RT AF Σ m m0 (bv_unsigned sp + -48) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned f)) m m0).
  { apply (disj_all_keeps bsegs _ _ m m0 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned f)) m m0).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m0 (owned f) sp (wz (bv_unsigned sp + -48)) tp lo Kenv ltac:(rewrite Esp; lia) MUo WM
                ltac:(assumption)) as Henv1.
  destruct (Lown c s m m0 (owned f) sp tp lo Kenv MUo WM ltac:(assumption)) as [_ Hfr0].
  pose proof (Lmono c s s m m0 sp sp [] ERRNO_IV Hfr0 (Z.le_refl _) (fun _ _ => I)) as HfrE. clear Hfr0.
  pose proof (af_sp0_range RT AF Σ m KART) as Hsp0r.
  assert (Hec : errno_cellA m0).
  { apply (errno_munch m m0 _ Hec0 MU WM). cbn [disjoint_from]. split; [|exact I].
    unfold TP_A. unfold SEGTOP_A in Hsp0r. lia. }
  assert (Hstk0 : stk bsegs m0 lo (bv_unsigned sp + -48)) by exact Hst.
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  (* mv a2,a0; li a0,-2 *)
  zstep. zstep.
  destruct f as [g|].
  2:{ (* NULL *)
    destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    zstep. first [if_lit | br K].
    eapply (fl_exit None 0 (None, Z_STREAM_ERROR) Σ).
    all: first [eassumption | exact (sz_keep_refl _) | lia | (unfold USTACK_TOP in Htop; lia) | idtac].
    split; [split; [rewrite gzw_wz; reflexivity| exact I]| split; [cbn [snd]; unfold Z_STREAM_ERROR; lia| split]].
    - apply gz_step_same; lia.
    - intros g E; discriminate E. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m0 file g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. cbn in Hfile. subst file. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ m0 _ _ HART0 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m0 _ _ HART0 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 24) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 24) 8 ltac:(lia)); lia) ltac:(lia)) as SH1.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 120) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 120) 8 ltac:(lia)); lia) ltac:(lia)) as SH2.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 76) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 76) 8 ltac:(lia)); lia) ltac:(lia)) as SH3.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH2 ltac:(cbn; lia)) as RD2.
  rewrite Z.add_0_r in RD2. cbn [firstn skipn] in RD2.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH3 ltac:(cbn; lia)) as RD3.
  rewrite Z.add_0_r in RD3. cbn [firstn skipn] in RD3.
  assert (Hb1 : 0 <= (addr (g_self g) + 24) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb2 : 0 <= (addr (g_self g) + 120) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb3 : 0 <= (addr (g_self g) + 76) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  specialize (Hex g eq_refl).
  assert (Hres : res_api (Some g) 0 (addr (g_self g)) (Some g, Z_STREAM_ERROR) s m0 (wz (-2))).
  { split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]|].
    split; [cbn [snd]; unfold Z_STREAM_ERROR; lia|]. split; [apply gz_step_same; lia| exact Hapi]. }
  (* beqz a2 *)
  zstep. br K.
  (* B (UBSan): and a3,a2,7; bnez a3 -> the trap at 0x9a968 (the handle alignment; closed by UTrap) *)
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Kenv) as Hal16.
  zstep. zstep. ubr Kal.
  (* the shadow base, the check on mode *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  { (* not writing *)
    eapply (fl_exit (Some g) (addr (g_self g)) (Some g, Z_STREAM_ERROR) Σ).
    all: first [eassumption | exact (sz_keep_refl _) | lia | (unfold USTACK_TOP in Htop; lia) | idtac]. }
  (* the check on err *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K5.
  { (* err = 0: writing: excluded *)
    exfalso.
    assert (Hmw : g_mode g = GZ_WRITE) by (unfold GZ_WRITE; apply (mod64_int_eq_l _ _ K2); lia).
    assert (Hew : g_err g = Z_OK) by (unfold Z_OK; apply (mod64_int_eq_l _ _ K5); lia).
    unfold not_writing in Hex. rewrite Hmw, Hew in Hex. unfold GZ_WRITE, Z_OK in Hex. cbn in Hex. discriminate. }
  (* the check on again *)
  assert (Hpl : length (firstn 4 (skipn 12 (pad0_14 g pad0))) = 4%nat).
  { pose proof Hhead as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. clear -Hwf. tauto. }
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K6].
  zstep. rewrite (pad0_again g pad0 Hpl), sext_extract_le4, sx32_wz by lia.
  zstep. brf K7.
  { (* again = 0: an error without a stall *)
    eapply (fl_exit (Some g) (addr (g_self g)) (Some g, Z_STREAM_ERROR) Σ).
    all: first [eassumption | exact (sz_keep_refl _) | lia | (unfold USTACK_TOP in Htop; lia) | idtac]. }
  exfalso.
  assert (Hmw : g_mode g = GZ_WRITE) by (unfold GZ_WRITE; apply (mod64_int_eq_l _ _ K2); lia).
  assert (Hne : (g_err g =? Z_OK) = false) by (apply Z.eqb_neq; unfold Z_OK; intro E; apply K5; rewrite E; reflexivity).
  assert (Hna : (g_again g =? 0) = false) by (apply Z.eqb_neq; intro E; apply K7; rewrite E; reflexivity).
  unfold not_writing in Hex. rewrite Hmw, Hne, Hna in Hex. unfold GZ_WRITE in Hex. cbn in Hex. discriminate.
Qed.

(** Inside the frame: the world at sp - 48, the client framed from the entry, the frame cells, the runtime, the
    handle [g'] at its state block and errno's cell. *)
Definition fl_at (s s' : St) (m m1 : mem) (c : Cl) (lo : Z) (Σ : rts RT) (sp tp ra s0 s1 s2 s3 s4 : word) (g' : G)
    : Prop :=
  env c s' m1 (owned (Some g')) (wz (bv_unsigned sp + -48)) tp lo
  /\ frame c s s' m m1 sp ERRNO_IV /\ mem_inv bsegs m1 /\ ART RT Σ m1
  /\ stk bsegs m1 lo (bv_unsigned sp + -48)
  /\ rw_cells bsegs m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
  /\ gzf s' m1 (addr (g_self g')) (Some g') /\ errno_cellA m1.

(** At gz_error's entry (0x88a58, called from 0x8b018): gz_error(state, Z_OK, NULL). *)
Definition fl_we (g : G) (s : St) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (flush : Z) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = entry_st (wz 0x9a8ac) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz (addr (g_self g) + 120))
           (wz (addr (g_self g))) (wz (addr (g_self g))) (wz 0) (wz 0) a3 a4 a5 a6 a7
           (wz ((addr (g_self g) + 120) ≫ 3 + 2147450880)) (wz 2147450880) (gzw flush) s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc 0x88d4c m1
    /\ frm0 fc /\ fl_at s s m m1 c lo Σ sp tp ra s0 s1 s2 s3 s4 g.

(** From gzflush's entry to gz_error's, for a writing handle. *)
Lemma gzflush_we : forall (g : G) (file flush : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  in_int flush ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (Some g) file s m (wz file) ->
  lo <= bv_unsigned sp - stack_of FGzflush -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok (Some g) ->
  not_writing g = false -> errno_cellA m ->
  evt bsegs (fl_we g s m c lo Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 flush)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz file) (gzw flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0x9a7fc m).
Proof using Hstk_rt AF Hzri Hzrd Hlaws Halign client.
  intros g file flush ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ Hfl (Henv & Htp & Hlive & Hcl & Hcf & Hbd) [Hf _] Hlo Hsp Hfc HART Hcall Hapi Hex Hec0.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 48%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Kf, Kenv, KART.
  try (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m0 end).
  assert (HART0 : ART RT Σ m0).
  { apply (af_frame RT AF Σ m m0 (bv_unsigned sp + -48) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned (Some g))) m m0).
  { apply (disj_all_keeps bsegs _ _ m m0 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g))) m m0).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m0 (owned (Some g)) sp (wz (bv_unsigned sp + -48)) tp lo Kenv ltac:(rewrite Esp; lia) MUo WM
                ltac:(assumption)) as Henv1.
  destruct (Lown c s m m0 (owned (Some g)) sp tp lo Kenv MUo WM ltac:(assumption)) as [_ Hfr0].
  pose proof (Lmono c s s m m0 sp sp [] ERRNO_IV Hfr0 (Z.le_refl _) (fun _ _ => I)) as HfrE. clear Hfr0.
  pose proof (af_sp0_range RT AF Σ m KART) as Hsp0r.
  assert (Hec : errno_cellA m0).
  { apply (errno_munch m m0 _ Hec0 MU WM). cbn [disjoint_from]. split; [|exact I].
    unfold TP_A. unfold SEGTOP_A in Hsp0r. lia. }
  assert (Hstk0 : stk bsegs m0 lo (bv_unsigned sp + -48)) by exact Hst.
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  (* mv a2,a0; li a0,-2 *)
  zstep. zstep.
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m0 file g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. cbn in Hfile. subst file. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ m0 _ _ HART0 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m0 _ _ HART0 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 24) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 24) 8 ltac:(lia)); lia) ltac:(lia)) as SH1.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 120) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 120) 8 ltac:(lia)); lia) ltac:(lia)) as SH2.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 76) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 76) 8 ltac:(lia)); lia) ltac:(lia)) as SH3.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH2 ltac:(cbn; lia)) as RD2.
  rewrite Z.add_0_r in RD2. cbn [firstn skipn] in RD2.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH3 ltac:(cbn; lia)) as RD3.
  rewrite Z.add_0_r in RD3. cbn [firstn skipn] in RD3.
  assert (Hb1 : 0 <= (addr (g_self g) + 24) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb2 : 0 <= (addr (g_self g) + 120) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb3 : 0 <= (addr (g_self g) + 76) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  (* beqz a2 *)
  zstep. br K.
  (* B (UBSan): and a3,a2,7; bnez a3 -> the trap at 0x9a968 (the handle alignment; closed by UTrap) *)
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Kenv) as Hal16.
  zstep. zstep. ubr Kal.
  (* the shadow base, the check on mode *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  { (* not writing: excluded *)
    exfalso. unfold not_writing in Hex.
    assert (Hmw : g_mode g <> GZ_WRITE) by (unfold GZ_WRITE; intro E; apply K2; rewrite E; reflexivity).
    apply Z.eqb_neq in Hmw. rewrite Hmw in Hex. cbn in Hex. discriminate. }
  (* the check on err *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K5.
  { (* err = 0: to gz_error *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. do 15 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv1|]. split; [exact HfrE|]. split; [assumption|]. split; [exact HART0|]. split; [exact Hstk0|].
    split; [exact FR|]. split; [exact Hf0| exact Hec]. }
  (* the check on again *)
  assert (Hpl : length (firstn 4 (skipn 12 (pad0_14 g pad0))) = 4%nat).
  { pose proof Hhead as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. clear -Hwf. tauto. }
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K6].
  zstep. rewrite (pad0_again g pad0 Hpl), sext_extract_le4, sx32_wz by lia.
  zstep. brf K7.
  { (* again = 0: an error without a stall: excluded *)
    exfalso.
    assert (Hmw : g_mode g = GZ_WRITE) by (unfold GZ_WRITE; apply (mod64_int_eq_l _ _ K2); lia).
    assert (Hne : (g_err g =? Z_OK) = false) by (apply Z.eqb_neq; unfold Z_OK; intro E; apply K5; rewrite E; reflexivity).
    assert (Ha0 : (g_again g =? 0) = true) by (apply Z.eqb_eq; apply (mod64_int_eq_l _ _ K7); lia).
    unfold not_writing in Hex. rewrite Hmw, Hne, Ha0 in Hex. unfold GZ_WRITE in Hex. cbn in Hex. discriminate. }
  (* again <> 0: to gz_error *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. do 15 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv1|]. split; [exact HfrE|]. split; [assumption|]. split; [exact HART0|]. split; [exact Hstk0|].
    split; [exact FR|]. split; [exact Hf0| exact Hec].
Qed.

(** The callees and the model, for the walks through gz_zero and gz_comp and the theorem. *)
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Hypothesis Hpc : pc_of FGzflush = 0x9a7fc.
Hypothesis Hpcz : pc_of FGz_zero = 0x99320.
Hypothesis Hpcc : pc_of FGz_comp = 0x9a984.
Hypothesis Hpc_e : pc_of FGz_error = 0x88d4c.
Hypothesis Hstk_z : 48 + stack_of FGz_zero <= stack_of FGzflush.
Hypothesis Hstk_c : 48 + stack_of FGz_comp <= stack_of FGzflush.
Hypothesis Hstk_e : 48 + stack_of FGz_error <= stack_of FGzflush.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Hypothesis Hfkz : (fk_of FGz_zero <= fk_of FGzflush)%nat.
Hypothesis Hfkc : (fk_of FGz_comp <= fk_of FGzflush)%nat.
Hypothesis Hfk_e : (fk_of FGz_error <= fk_of FGzflush)%nat.
Hypothesis Hlvzc : (lv_of FGz_zero + lv_of FGz_comp + lv_of FGz_error <= lv_of FGzflush)%nat.
Hypothesis Hcri : 0 <= cr_of FGz_init.
Hypothesis Hcr_e : 0 <= cr_of FGz_error.
(** The credit terms' parameters (GzAW.GzCreditA). *)
Variables (C KC : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis HC : 0 <= C.
Hypothesis HKC : 0 <= KC.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.
Hypothesis Hzero : gz_zero_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis Hcomp : gz_comp_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis HERR : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
(** HERR's [Orest] (the blocks besides the
    state and its message: the path, in, out and the deflate side's) numbers at most 9, so the deflate side's
    blocks are bounded (5 at the instance's dblocksA; as PGzungetcOkB's [Hiblen] for the inflate side). *)
Hypothesis Hdblen : forall d, (length (dblocks d) <= 6)%nat.
Hypothesis Hiblen : forall i, (length (iblocks i) <= 6)%nat.  (* gz_error's HERR needs length Orest <= 9 also on a writing handle whose stream is ZInf; producer GzApiInstW r3m (IRealS.iblocks has at most 2 blocks) *)
(** errno's cell is the client's memory, which a call with no client writes keeps (GzEnvLaws' [law_client_keep];
    as PGzclose_wB). *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.

Local Notation Phi := (gz_Phi C KC phi).
Local Notation CF := (cr_flusho C KC phi PHI0 (cr_of FGz_init)).
Local Notation res_w := (GzContracts.res_w bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** The registers gzflush keeps across its calls at 1.4: s0 = &err, s1 = state, s2 = err's shadow byte, s3 = the shadow
    offset, s4 = flush. *)
Definition fl_s0 (A : Z) : word := wz (A + 120).
Definition fl_s2 (A : Z) : word := wz ((A + 120) ≫ 3 + 2147450880).

(** gz_zero's post, as its [call_contract_Ar] gives it back at gzflush's call (from 0x8b050: handle [g], memory [m1]). *)
Definition fl_zpost (g : G) (s : St) (m1 : mem) (c : Cl) (lo : Z) (Σ' : rts RT) (r : G * Z) (s' : St)
    (sp gp tp s5 s6 s7 s8 s9 s10 s11 : word) (flush : Z) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame (wz 0x9a8e4) (wz (bv_unsigned sp + -48)) gp tp
               (fl_s0 (addr (g_self g))) (wz (addr (g_self g))) (fl_s2 (addr (g_self g))) (wz 2147450880)
               (gzw flush) s5 s6 s7 s8 s9 s10 s11 c s m1 lo ERRNO_IV [] (fun r0 : G * Z => owned (Some (fst r0)))
               (fun r0 s0' m0' a0' => res_w (addr (g_self g)) r0 s0' m0' a0' /\ w_back g (fst r0)
                  /\ gz_used (fst r0) <= x_pos (g_x g) + g_skip g
                  /\ (snd r0 = 0 \/ snd r0 = -1) /\ g_direct (fst r0) = g_direct g
                  /\ x_pos (g_x g) <= x_pos (g_x (fst r0))
                  /\ (snd r0 = 0 -> x_pos (g_x (fst r0)) = x_pos (g_x g) + g_skip g /\ g_skip (fst r0) = 0)
                  /\ (g_size g <> 0 -> g_size (fst r0) = g_size g)
                  /\ (snd r0 = 0 -> s_ain (g_strm (fst r0)) = 0)
                  /\ (g_size g <> 0 -> snd r0 = 0)
                  /\ s_ain (g_strm (fst r0)) = 0
                  /\ (g_size g = 0 -> g_size (fst r0) = 0 \/ 8 <= g_size (fst r0)) /\ errno_cellA m0')
               r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -48))) lo m1 (ms_mem ms').

(** gz_comp's post, as its [call_contract_Ar] gives it back at gzflush's call (from 0x8b068: handle [g1], memory [m1]). *)
Definition fl_cpost (g1 : G) (s1 : St) (m1 : mem) (c : Cl) (lo : Z) (Σ' : rts RT) (file : Z) (r : G * Z) (s' : St)
    (sp gp tp s5 s6 s7 s8 s9 s10 s11 : word) (flush : Z) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame (wz 0x9a8fc) (wz (bv_unsigned sp + -48)) gp tp
               (fl_s0 file) (wz file) (fl_s2 file) (wz 2147450880) (gzw flush)
               s5 s6 s7 s8 s9 s10 s11 c s1 m1 lo ERRNO_IV [] (fun r0 : G * Z => owned (Some (fst r0)))
               (fun r0 s0' m0' a0' => res_w file r0 s0' m0' a0' /\ w_back g1 (fst r0) /\ gz_used (fst r0) = gz_used g1
                  /\ (snd r0 = 0 \/ snd r0 = -1) /\ (g_size g1 <> 0 -> g_size (fst r0) = g_size g1)
                  /\ x_pos (g_x (fst r0)) = x_pos (g_x g1) /\ (snd r0 = 0 -> s_ain (g_strm (fst r0)) = 0)
                  /\ g_direct (fst r0) = g_direct g1 /\ s_ain (g_strm (fst r0)) = 0
                  /\ (g_size g1 = 0 -> g_size (fst r0) = 0 \/ 8 <= g_size (fst r0)) /\ errno_cellA m0')
               r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -48))) lo m1 (ms_mem ms').

(** At gz_comp's entry (0x8b0f0, called from 0x8b068) with handle [g1] at the state block [A]. *)
Definition fl_wc (A : Z) (g1 : G) (s s' : St) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (flush : Z) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = entry_st (wz 0x9a8fc) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (fl_s0 A) (wz A) (wz A) (gzw flush)
           a2 a3 a4 a5 a6 a7 (fl_s2 A) (wz 2147450880) (gzw flush) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x9a984 m1
    /\ frm0 fc /\ addr (g_self g1) = A
    /\ fl_at s s' m m1 c lo Σ sp tp ra s0 s1 s2 s3 s4 g1.

(** gz_zero's result keeps [w_okA] of the entry handle [g0] (the pending skip it ran counted in [gz_used]). *)
Lemma fl_wok_zero : forall (g0 g g1 : G), w_okA g0 g -> g_skip g <> 0 -> gz_ok g ->
  fresh_ok g1 -> msg_ok g1 -> out_ok g1 -> w_back g g1 ->
  gz_used g1 <= x_pos (g_x g) + g_skip g -> x_pos (g_x g) <= x_pos (g_x g1) ->
  s_ain (g_strm g1) = 0 -> w_okA g0 g1.
Proof using Hfk_e Hfkc Hfkz Hlvzc fk_of lv_of.
  intros g0 g g1 Hw Hsk Hgok Hfr Hmsg Hout Hwb Hu Hx Hs0.
  pose proof (gz_ok_seek g Hgok) as Es. replace (g_skip g =? 0) with false in Es by (symmetry; apply Z.eqb_neq; exact Hsk).
  assert (Ug : gz_used g = x_pos (g_x g) + g_skip g) by (unfold gz_used; rewrite Es; reflexivity).
  pose proof Hw as (_ & _ & _ & _ & Hu0 & _).
  eapply (w_ok_backA g0 g g1); [exact Hw | exact Hfr | exact Hmsg | exact Hout | exact Hwb | lia | exact Hx
                               | exact (fun _ H => False_ind _ (H Hs0))].
Qed.

(** gz_zero failed (-1): back at 0x8b054, to 0x8b06c, the handle's err. *)
Lemma gzflush_zr1 : forall (g0 g : G) (r : G * Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m m1 : mem) (c : Cl) (s s1' s' : St) (lo flush : Z) ms,
  snd r = -1 -> w_okA g0 g -> g_skip g <> 0 -> gz_ok g -> sz_keep (Some g0) (Some g) ->
  env c s m (owned (Some g0)) sp tp lo -> tp = wz TP_A -> frame c s s1' m m1 sp ERRNO_IV ->
  rw_cells bsegs m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> TP_A < lo ->
  fl_zpost g s1' m1 c lo Σ' r s' sp gp tp s5 s6 s7 s8 s9 s10 s11 flush ms ->
  evt bsegs (fl_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g0) (addr (g_self g))
               (Some (fst r), g_err (fst r)) s') ms.
Proof using Hfk_e Hfkc Hfkz Hlvzc fk_of lv_of AF Hlaws client.
  intros g0 g [g1 r1] Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m1 c s s1' s' lo flush ms Er Hw Hsk
         Hgok Hsz0 Henv Htp Hfr1 FR Hlo Hsp63 HTP [Hpost Haft].
  cbn [fst snd] in Er |- *.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48).
  { apply unsigned_lit. pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _). lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Hs48 in Hstk2. cbn [ms_mem] in HART2, Hmi2, Hstk2.
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR). intros x Hx. eapply Labove; [exact Hfr2| rewrite Hs48; lia|].
    cbn [cells_size csize Nat.add Z.of_nat] in Hx. unfold ERRNO_IV. cbn [outside]. split; [|exact I].
    unfold TP_A in *. lia. }
  assert (Hfr12 : frame c s s' m m2 sp ERRNO_IV).
  { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite Hs48; lia)
                                          (fun x H => H))). }
  destruct HR2 as (((He0 & Hf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hused2 & _ & _ & Hxp2 & _ & Hsz2 & _ & _ & Hs02
                   & Hsz02 & Hec2).
  cbn [fst snd] in *.
  replace (ret_pc (wz 0x9a8e4)) with (wz 0x9a8e4) by (apply bv_eq; vm_compute; reflexivity).
  rewrite gzw_wz, Er in He0. subst b0.
  pose proof (fl_wok_zero g0 g g1 Hw Hsk Hgok Hfresh2 Hmsg2 Hout2 Hwb2 Hused2 Hxp2 Hs02) as Hw1.
  pose proof (w_ok_stepA g0 g1 Hw1) as Hstep1. pose proof (proj1 Hw1) as Hapi1.
  pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 _] _]. cbn in Hfile2.
  (* mv a1,s4; li a3,-1; mv a2,a0; mv a0,s1; beq a2,a3: taken, to 0x8b06c *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br Kr].
  unfold fl_s0, fl_s2. rewrite Hfile2 in Hf2 |- *.
  eapply (fl_end g0 g1 Σ') with (junk := @nil byte).
  all: first [eassumption | exact (sz_keep_refl _) | lia | idtac].
  apply (sz_keep_trans _ _ _ Hsz0). destruct Hwb2 as (Emd2 & _ & _).
  apply sz_keep_of; [exact Emd2| exact Hsz2| exact Hsz02| exact Hxp2].
Qed.

(** gz_zero succeeded (0): gz_comp(state, flush), at its entry with gz_zero's handle. *)
Lemma gzflush_zr0 : forall (g0 g : G) (r : G * Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m m1 : mem) (c : Cl) (s s1' s' : St) (lo flush : Z) ms,
  snd r <> -1 -> w_okA g0 g -> g_skip g <> 0 -> gz_ok g ->
  env c s m (owned (Some g0)) sp tp lo -> tp = wz TP_A -> frame c s s1' m m1 sp ERRNO_IV ->
  rw_cells bsegs m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> TP_A < lo ->
  fl_zpost g s1' m1 c lo Σ' r s' sp gp tp s5 s6 s7 s8 s9 s10 s11 flush ms ->
  evt bsegs (fun ms' => fl_wc (addr (g_self g)) (fst r) s s' m c lo Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          flush ms'
                        /\ w_okA g0 (fst r)
                        /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (Some (fst r)))
                        /\ incl (cl_live c) (rt_live RT Σ') /\ incl (cl_frames c) (rt_frames RT Σ')
                        /\ (length (rt_live RT Σ') <= length (cl_live c) + length (owned (Some (fst r))))%nat
                        /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ (g_size g = 0 -> g_size (fst r) = 0 \/ 8 <= g_size (fst r))
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r))) ms.
Proof using Hfk_e Hfkc Hfkz Hlvzc fk_of lv_of AF Hlaws client.
  intros g0 g [g1 r1] Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m1 c s s1' s' lo flush ms Er Hw Hsk
         Hgok Henv Htp Hfr1 FR Hlo Hsp63 HTP [Hpost Haft].
  cbn [fst snd] in Er |- *.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48).
  { apply unsigned_lit. pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _). lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Hs48 in Hstk2. cbn [ms_mem] in HART2, Hmi2, Hstk2.
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR). intros x Hx. eapply Labove; [exact Hfr2| rewrite Hs48; lia|].
    cbn [cells_size csize Nat.add Z.of_nat] in Hx. unfold ERRNO_IV. cbn [outside]. split; [|exact I].
    unfold TP_A in *. lia. }
  assert (Hfr12 : frame c s s' m m2 sp ERRNO_IV).
  { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite Hs48; lia)
                                          (fun x H => H))). }
  destruct HR2 as (((He0 & Hf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hused2 & Hr01 & _ & Hxp2 & _ & Hsz2 & _ & _ & Hs02
                   & Hsz02 & Hec2).
  cbn [fst snd] in *.
  destruct Hr01 as [E0|E1]; [| exfalso; exact (Er E1)].
  replace (ret_pc (wz 0x9a8e4)) with (wz 0x9a8e4) by (apply bv_eq; vm_compute; reflexivity).
  rewrite gzw_wz, E0 in He0. subst b0.
  pose proof (fl_wok_zero g0 g g1 Hw Hsk Hgok Hfresh2 Hmsg2 Hout2 Hwb2 Hused2 Hxp2 Hs02) as Hw1.
  pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 _] _]. cbn in Hfile2.
  (* mv a1,s4; li a3,-1; mv a2,a0; mv a0,s1; beq a2,a3: not taken; jal gz_comp *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br Kr].
  zstep.
  apply evt_done.
  split; [| split; [exact Hw1| split; [exact Hlive2| split; [exact Hcl2| split; [exact Hcf2| split; [exact Hbd2|
           split; [exact Hsz2| split; [exact Hsz02| exact Hxp2]]]]]]]].
  do 16 eexists. split; [reflexivity|]. split; [exact Hfc2|]. split; [symmetry; exact Hfile2|].
  split; [exact Henv2|]. split; [exact Hfr12|]. split; [exact Hmi2|]. split; [exact HART2|]. split; [exact Hstk2|].
  split; [exact FR2|]. split; [rewrite <- Hfile2; exact Hf2| exact Hec2].
Qed.

(** gz_comp's return at 0x8b06c: the handle's err ([fl_end]). *)
Lemma gzflush_cr : forall (g0 g1 : G) (r : G * Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m m1 : mem) (c : Cl) (s s1' s' : St)
    (lo flush : Z) ms,
  w_okA g0 g1 -> sz_keep (Some g0) (Some g1) ->
  env c s m (owned (Some g0)) sp tp lo -> tp = wz TP_A -> frame c s s1' m m1 sp ERRNO_IV ->
  rw_cells bsegs m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> TP_A < lo ->
  fl_cpost g1 s1' m1 c lo Σ' (addr (g_self g1)) r s' sp gp tp s5 s6 s7 s8 s9 s10 s11 flush ms ->
  evt bsegs (fl_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g0) (addr (g_self g1))
               (Some (fst r), g_err (fst r)) s') ms.
Proof using Hfk_e Hfkc Hfkz Hlvzc fk_of lv_of AF Hlaws client.
  intros g0 g1 [g2 r2] Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m1 c s s1' s' lo flush ms
         Hw1 Hszg1 Henv Htp Hfr1 FR Hlo Hsp63 HTP [Hpost Haft].
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48).
  { apply unsigned_lit. pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _). lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Hs48 in Hstk2. cbn [ms_mem] in HART2, Hmi2, Hstk2.
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR). intros x Hx. eapply Labove; [exact Hfr2| rewrite Hs48; lia|].
    cbn [cells_size csize Nat.add Z.of_nat] in Hx. unfold ERRNO_IV. cbn [outside]. split; [|exact I].
    unfold TP_A in *. lia. }
  assert (Hfr12 : frame c s s' m m2 sp ERRNO_IV).
  { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite Hs48; lia)
                                          (fun x H => H))). }
  destruct HR2 as (((He0 & Hf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hused2 & _ & Hsz2 & Hxp2 & _ & _ & Hs02 & Hsz02
                   & Hec2).
  cbn [fst snd] in *.
  replace (ret_pc (wz 0x9a8fc)) with (wz 0x9a8fc) by (apply bv_eq; vm_compute; reflexivity).
  assert (Hw2 : w_okA g0 g2).
  { pose proof Hw1 as (_ & _ & _ & _ & Hu1 & Hx1).
    eapply (w_ok_backA g0 g1 g2); [exact Hw1 | exact Hfresh2 | exact Hmsg2 | exact Hout2 | exact Hwb2 | lia | lia
                                 | exact (fun _ H => False_ind _ (H Hs02))]. }
  pose proof (w_ok_stepA g0 g2 Hw2) as Hstep2. pose proof (proj1 Hw2) as Hapi2.
  pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 _] _]. cbn in Hfile2.
  unfold fl_s0, fl_s2. rewrite Hfile2 in Hf2 |- *.
  eapply (fl_end g0 g2 Σ') with (junk := @nil byte).
  all: first [eassumption | exact (sz_keep_refl _) | lia | idtac].
  apply (sz_keep_trans _ _ _ Hszg1). destruct Hwb2 as (Emd2 & _ & _).
  apply sz_keep_of; [exact Emd2| exact Hsz2| exact Hsz02| lia].
Qed.

(** From gz_comp's entry (handle [g1], runtime state [Σ1]) to gzflush's return: gz_comp by [gz_comp_stmtA] (the
    pending input is the state's own, so no caller buffer), then the handle's err.  [CT]: what the API paid. *)
Lemma gzflush_tail : forall (g g1 : G) (s s1 : St) (m : mem) (c : Cl) (lo flush CT : Z) (Σ Σ1 : rts RT)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ms : machine_state),
  env c s m (owned (Some g)) sp tp lo -> tp = wz TP_A -> w_okA g g1 -> sz_keep (Some g) (Some g1) -> 0 <= flush <= 4 ->
  wr_ok s (g_fd g) -> gz_skp g1 = 0 -> TP_A < lo ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ1)) (owned (Some g1)) ->
  incl (cl_live c) (rt_live RT Σ1) -> incl (cl_frames c) (rt_frames RT Σ1) ->
  (length (rt_live RT Σ1) <= length (cl_live c) + length (owned (Some g1)))%nat ->
  lo <= bv_unsigned sp - stack_of FGzflush -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ ->
  rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ -> rt_vsh RT Σ1 = rt_vsh RT Σ ->
  (length (rt_frames RT Σ) + fk_of FGzflush <= FRAMES_MAX)%nat ->
  rt_credit RT Σ - CT + cr_compaN C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ1 -> CT <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ1)) + Z.of_nat (lv_of FGz_comp) <= LIVE_MAX ->
  (length (rt_live RT Σ1) + lv_of FGz_comp <= length (rt_live RT Σ) + lv_of FGzflush)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ1) (owned (Some g)) (owned (Some g1)) ->
  fdfs_only PMc -> mat_stable PMc ->
  fl_wc (addr (g_self g1)) g1 s s1 m c lo Σ1 ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 flush ms ->
  ASTA RT Σ1 (pin PMc mo0) (eq ms) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (gz_comp gops gfuel g1 flush) (fun x => match x with (g2, _) => gret gops (Some g2, g_err g2) end))
    s1
    (fun r s' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fl_post Σ' ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g1)) r s') cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - CT + cr_backo C KC phi (fst r) <= rt_credit RT Σ'
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzflush)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g)) (owned (fst r))) cf.
Proof using Hfk_e Hlvzc Hfkc Hfkz lv_of fk_of Hcomp Hnobs Hwr_frame Hstk_c Hpcc pc_of gbind_mbind gret_mret Hstk_rt AF Hlaws client.
  intros g g1 s s1 m c lo flush CT Σ Σ1 PMc mo0 cf ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms
         Henv Htp Hw1 Hszg1 Hf04 Hwok Hskp1 HTP Hlive1 Hcl1 Hcf1 Hbd1 Hlo Hsp Hcall Hceil Efr Esp0 Evsh Hfk Hcr1 HCT Hlv1 Hlv2
         Hlk1 Hfd HM Hwc HA.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  destruct Hwc as (m1 & t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc
                   & _ & Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & FR1 & Hf1 & Hec1).
  pose proof Hw1 as (Hapi1 & Emd1 & Hmw & Efd1 & Hused1 & Hxp1).
  destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
  assert (Hmw1 : g_mode g1 = GZ_WRITE) by (rewrite Emd1; exact Hmw).
  destruct (Hwa1 Hmw1) as (Hfresh1 & Hroom1 & _ & Hmsg1 & Hout1 & Hflat1).
  pose proof Hf1 as Hf1c. destruct Hf1c as [[_ Hrel1] Hok1]. destruct (Hok1 g1 eq_refl) as [Hgok1 _].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  assert (Hain1 : s_ain (g_strm g1) < 2 ^ 31).
  { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [E0|N0]; [lia|].
    destruct (Z.eq_dec (g_size g1) 0) as [Es|Ns]; [destruct (proj1 Hfresh1 Es) as [Ea _]; lia|].
    destruct (Hsrc1 N0) as [off Eoff].
    destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                       & pad01 & pad11 & p11 & p21 & _ & _ & _ & Hmem1 & _).
    destruct Hmem1 as (_ & _ & Hus & _). specialize (Hus N0). rewrite Eoff in Hus.
    specialize (Hroom1 Ns N0). unfold in_off in Hroom1. rewrite Eoff in Hroom1. lia. }
  pose proof (Hcomp g1 (addr (g_self g1)) flush 0) as HCo. rewrite Hpcc in HCo.
  rewrite gbind_mbind.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  - apply HCo; [unfold Z_BLOCK; lia | exact Hmw1 | exact Hfresh1 | exact Hmsg1 | exact Hout1 | exact Hain1].
  - split; [exact Henv1| split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]].
  - split; [split; [exact Hf1| reflexivity]|]. split; [reflexivity|].
    split; [rewrite Efd1; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr1 Hwok)|].
    split; [| split; [| exact Hec1]].
    + intros bs off ua Eu Ha. destruct (Hsrc1 Ha) as [off' Eo]. rewrite Eo in Eu. discriminate.
    + intros bs off Eu Ha. destruct (Hsrc1 Ha) as [off' Eo]. rewrite Eo in Eu. discriminate.
  - cbv beta. destruct (s_src (g_strm g1)) as [off|bs off] eqn:Es; [constructor|].
    constructor; [| constructor]. intros Hn. exfalso.
    destruct (Hsrc1 ltac:(lia)) as [off' Eo]. rewrite Eo in Es. discriminate.
  - rewrite Esp. lia.
  - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp.
  - exact Hfc.
  - exact (pin_fdfs_only PMc mo0 Hfd).
  - exact (pin_mat_stable PMc mo0 HM).
  - exact HART1.
  - split; [rewrite Esp; exact Hstk1|]. split; [rewrite Esp0; exact Hsp0|].
    split; [rewrite Esp; unfold RT_STACK; lia|]. split; [rewrite Esp; lia|].
    rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp.
  - rewrite Esp, (rt_ceil_vsh RT Σ Σ1 Evsh). lia.
  - rewrite Efr. lia.
  - lia.
  - lia.
  - exact HA.
  - intros [g2 r2] s' cf' (Σ' & HA2 & Hfr' & Hcr' & Hsp0' & Hvsh' & Hlv' & Hlk'). cbv beta iota. rewrite gret_mret.
    cbv beta in Hcr'. cbn [fst] in Hcr'.
    (* the refund: gz_comp keeps the position and gz_used, so no skip is counted on its result *)
    destruct (asta_eq _ _ _ _ _ HA2) as (msq & (Hpq & _) & _).
    destruct Hpq as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & Hrq).
    destruct Hrq as (_ & (Emd2 & _) & Hu2 & _ & _ & Hx2 & _).
    cbn [fst] in Emd2, Hu2, Hx2.
    assert (Hskp2 : gz_skp g2 = 0).
    { unfold gz_used in Hu2. unfold gz_skp in Hskp1 |- *. lia. }
    assert (Hb2 : cr_backo C KC phi (Some g2) = cr_backN C KC phi g2).
    { rewrite cr_backo_write by congruence. symmetry. apply cr_backN_skp0. exact Hskp2. }
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf') _
             (fl_post Σ' ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g1))
                (Some g2, g_err g2) s') cf' mat_stable_true (asta_pin RT Σ' _ _ cf' HA2)).
    + intros ms2 Hms2.
      exact (gzflush_cr g g1 (g2, r2) Σ' ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m1 c s s1 s' lo flush
               ms2 Hw1 Hszg1 Henv Htp Hfr1 FR1 ltac:(lia) Hsp63 HTP Hms2).
    + intros c'' Hun. destruct (asta_unpin RT Σ' (fun _ => True) (cfg_model cf') _ c'' Hun) as [HA' _].
      exists Σ'. split; [exact HA'| split; [congruence|]].
      split; [cbn [fst]; rewrite Hb2; lia|].
      split; [congruence| split; [congruence| split; [lia| exact (live_keep_trans _ _ _ _ _ _ _ Hlk1 Hlk')]]].
Qed.

Lemma fl_errno_frame : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof using Hcl_errno Hclkeep Hfk_e Hfkc Hfkz Hlvzc fk_of lv_of.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

Lemma fl_gz_ok_err : forall (g g' : G) err, gz_ok g -> err_result g err g' -> in_int err -> gz_ok g'.
Proof using Hfk_e Hfkc Hfkz Hlvzc fk_of lv_of.
  intros g g' err Hok (h' & e' & mg' & -> & He & Hh) Herr.
  pose proof Hok as (Hhave & Hnext & Hpos & Hmd & Hfd & Hsz & Hwnt & Hdir & Hhw & Hst & Heo & Hpa & Hlv & Hstr &
                     Hrs & Hsk & Hsk2 & Her2 & Hai & Hno & Hao & Hil & Hol & Hpt & Hpl & ?Hag).
  unfold gz_ok, out_live in *.
  cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_again
       g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm x_have x_next x_pos].
  unfold in_int in *.
  destruct He as [He|He]; destruct Hh as [Hh|Hh]; subst e' h'; unfold Z_MEM_ERROR in *;
    repeat split; try lia; try assumption.
Qed.

(** Back from gz_error at 0x8b01c: the handle [g'] (the stall cleared) in place of [g]. *)
Definition fl_ae (A : Z) (g' : G) (s s' : St) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (flush : Z) : machine_state -> Prop :=
  fun ms => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m2 : mem),
    ms = MS (mkR (wz 0x9a8ac) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (fl_s0 A) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
               (fl_s2 A) (wz 2147450880) (gzw flush) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz 0x9a8ac) fc None m2 (seg_rom bsegs)
    /\ frm0 fc /\ addr (g_self g') = A
    /\ fl_at s s' m m2 c lo Σ sp tp ra s0 s1 s2 s3 s4 g'
    /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) (owned (Some g'))
    /\ incl (cl_live c) (rt_live RT Σ) /\ incl (cl_frames c) (rt_frames RT Σ)
    /\ (length (rt_live RT Σ) <= length (cl_live c) + length (owned (Some g')))%nat.

Lemma gzflush_eat : forall (g g' : G) (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (m m1 : mem) (c : Cl) (s s' : St) (lo flush : Z) ms
    nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  g_mode g = GZ_WRITE -> gz_ok g -> 0 < A -> A + GZ_STATE_SIZE < 2 ^ 63 ->
  (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  rw_cells bsegs m1 (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m1 g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m1 (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  env c s m (owned (Some g)) sp tp lo -> tp = wz TP_A -> frame c s s m m1 sp ERRNO_IV ->
  rw_cells bsegs m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> TP_A < lo -> errno_cellA m1 ->
  gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame (wz 0x9a8ac) (wz (bv_unsigned sp + -48)) gp tp
    (wz (A + 120)) (wz A) (wz ((A + 120) ≫ 3 + 2147450880)) (wz 2147450880) (gzw flush)
    s5 s6 s7 s8 s9 s10 s11 c s m1 lo []
    ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (wrest g))
    (fun g1 : G => (g_self g1, GZ_STATE_SIZE) :: msg_allocs g1 ++ wrest g)
    (fun g1 _ m' _ =>
       err_result g Z_OK g1 /\ msg_ok g1 /\ (@None (list Z) = None -> g_msg g1 = None)
       /\ rw_cells bsegs m' A (head_cells addr g1 nxt inp outp start skip how eof past rst pad0 pad1)
       /\ forall p bs, g_msg g1 = Some (p, bs) ->
            u8arr bsegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
            /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                      ((A, A + GZ_STATE_SIZE) :: fp_of addr (wrest g)))
    g' s' ms
  /\ rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -48))) lo m1 (ms_mem ms) ->
  evt bsegs (fun ms' => fl_ae A g' s s' m c lo Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 flush ms'
                        /\ err_result g Z_OK g' /\ g_msg g' = None) ms.
Proof using AF Hlaws client Hzrd Hzri Hcl_errno Hclkeep Hfk_e Hfkc Hfkz Hlvzc fk_of lv_of.
  intros g g' Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m1 c s s' lo flush ms
         nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         Hmw Hgok HA0 HAt Hsrc Hzs Hfld Hmem Hz Hdisj Hrng Henv Htp Hfr1 FR Hlo Hsp63 HTP Hec1 [Hpost Haft].
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48).
  { apply unsigned_lit. pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _). lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Hs48 in Hstk2. cbn [ms_mem] in HART2, Hmi2, Hstk2.
  pose proof (Lmono _ _ _ _ _ _ _ [] ERRNO_IV Hfr2 (Z.le_refl _) (fun _ _ => I)) as Hfr2E.
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR). intros x Hx. eapply Labove; [exact Hfr2E| rewrite Hs48; lia|].
    cbn [cells_size csize Nat.add Z.of_nat] in Hx. unfold ERRNO_IV. cbn [outside]. split; [|exact I].
    unfold TP_A in *. lia. }
  assert (Hfr12 : frame c s s' m m2 sp ERRNO_IV).
  { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr2E ltac:(rewrite Hs48; lia)
                                          (fun x H => H))). }
  destruct HR2 as (Her & Hmok' & Hnone & Hhead' & _).
  pose proof (Hnone eq_refl) as Hnm.
  pose proof (rel_err_gw m1 m2 g g' Z_OK nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
                Hmw Hsrc Hzs Hfld Hmem Hz Hdisj Hrng Hkp2 Her Hnm Hhead') as Hrel2.
  pose proof (fl_gz_ok_err g g' Z_OK Hgok Her ltac:(unfold in_int, Z_OK; lia)) as Hgok'.
  pose proof Her as Her'. destruct Her' as (h' & e' & mg' & Eg' & _ & _).
  assert (Es : g_self g' = g_self g) by (rewrite Eg'; reflexivity).
  assert (HP : Permutation ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ wrest g) (owned (Some g'))).
  { rewrite Es. apply wrest_perm'; rewrite Eg'; reflexivity. }
  replace (ret_pc (wz 0x9a8ac)) with (wz 0x9a8ac) by (apply bv_eq; vm_compute; reflexivity).
  apply evt_done. split; [| split; [exact Her| exact Hnm]].
  exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F2, fc2, m2.
  split; [reflexivity|]. split; [exact Hfc2|]. split; [rewrite Es; reflexivity|].
  split.
  { split; [exact (Lperm _ _ _ _ _ _ _ _ HP Henv2)|]. split; [exact Hfr12|]. split; [exact Hmi2|].
    split; [exact HART2|]. split; [exact Hstk2|]. split; [exact FR2|].
    split; [| exact (fl_errno_frame _ _ _ _ _ _ Hfr2 Hec1)].
    split; [split; [rewrite Es; reflexivity| rewrite Es; exact Hrel2]|].
    intros g1 E1. inversion E1; subst g1. rewrite Es. split; [exact Hgok'| split; assumption]. }
  split; [exact (Permutation_Forall HP Hlive2)|]. split; [exact Hcl2|]. split; [exact Hcf2|].
  rewrite <- (Permutation_length HP). exact Hbd2.
Qed.

(** At gz_zero's entry (0x89c0c, called from 0x8b050) with the handle [g'] at [A]. *)
Definition fl_wz14 (A : Z) (g' : G) (s s' : St) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (flush : Z) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = entry_st (wz 0x9a8e4) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (fl_s0 A) (wz A) (wz A) (gzw flush)
           a2 a3 a4 a5 a6 a7 (fl_s2 A) (wz 2147450880) (gzw flush) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x99320 m1
    /\ frm0 fc /\ addr (g_self g') = A
    /\ fl_at s s' m m1 c lo Σ sp tp ra s0 s1 s2 s3 s4 g'.

(** From 0x8b01c: the flush range (exit), then the skip (behind its shadow check): gz_zero or gz_comp. *)
Lemma gzflush_ew : forall (g0 g' : G) (A : Z) (Σ : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (m : mem) (c : Cl) (s s' : St) (lo flush : Z) ms,
  in_int flush -> api_ok (Some g') -> sz_keep (Some g0) (Some g') -> gz_step (Some g0) (Some g') 0 ->
  env c s m (owned (Some g0)) sp tp lo -> tp = wz TP_A ->
  lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> TP_A < lo ->
  fl_ae A g' s s' m c lo Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 flush ms ->
  evt bsegs (fun ms' =>
    ((flush <? 0) || (flush >? Z_FINISH) = true
       /\ fl_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g0) A (Some g', Z_STREAM_ERROR) s' ms')
    \/ ((flush <? 0) || (flush >? Z_FINISH) = false /\ g_skip g' = 0
       /\ fl_wc A g' s s' m c lo Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 flush ms')
    \/ ((flush <? 0) || (flush >? Z_FINISH) = false /\ g_skip g' <> 0
       /\ fl_wz14 A g' s s' m c lo Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 flush ms')) ms.
Proof using AF Hlaws client Hfk_e Hfkc Hfkz Hlvzc fk_of lv_of.
  intros g0 g' A Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s s' lo flush ms
         Hfl Hapi' Hsz Hstep Henv Htp Hlo Hsp63 HTP Hae.
  destruct Hae as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & m2 & -> & Hfc
                   & EA & (Henv2 & Hfr2 & Hmi2 & HART2 & Hstk2 & FR2 & Hf2 & Hec2) & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  subst A.
  pose proof Hf2 as Hf2c. destruct Hf2c as [[_ Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as (_ & _ & _ & _ & _ & Eskip & _).
  unfold gz_head in Hhead.
  pose proof (af_client_consts RT AF Σ m2 HART2) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  assert (Hin : In (addr (g_self g'), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive2; assumption).
  pose proof (af_acc_live RT AF Σ m2 _ _ HART2 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m2 _ _ HART2 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (acc_zero_byte m2 _ _ (addr (g_self g') + 112) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g') + 112) 8 ltac:(lia)); lia) ltac:(lia)) as SH4.
  pose proof (bytes_at_ov_read bsegs m2 _ _ 0 1 SH4 ltac:(cbn; lia)) as RD4.
  rewrite Z.add_0_r in RD4. cbn [firstn skipn] in RD4.
  assert (Hb4 : 0 <= (addr (g_self g') + 112) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hres : res_api (Some g0) 0 (addr (g_self g')) (Some g', Z_STREAM_ERROR) s' m2 (wz (-2))).
  { split; [split; [rewrite gzw_wz; reflexivity| exact Hf2]|].
    split; [cbn [snd]; unfold Z_STREAM_ERROR; lia|]. split; [exact Hstep| exact Hapi']. }
  unfold fl_s0, fl_s2.
  (* li a0,-2; li a2,4; bltu a2,s4 *)
  zstep. zstep. zstep. brf K4.
  { (* flush outside 0..4: Z_STREAM_ERROR *)
    destruct ((flush <? 0) || (flush >? Z_FINISH)) eqn:Hfb.
    - eapply evt_mono with (P := fl_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g0)
                                   (addr (g_self g')) (Some g', Z_STREAM_ERROR) s').
      2:{ intros ms' Hp. left. split; [reflexivity| exact Hp]. }
      eapply (fl_exit (Some g0) (addr (g_self g')) (Some g', Z_STREAM_ERROR) Σ).
      all: first [eassumption | lia | idtac].
    - exfalso. apply orb_false_iff in Hfb as [B1 B2]. apply Z.ltb_ge in B1. rewrite Z.gtb_ltb in B2.
      apply Z.ltb_ge in B2. unfold Z_FINISH in B2.
      assert (Hfu : bv_unsigned (gzw flush) = flush) by (rewrite gzw_wz; apply unsigned_lit; lia).
      first [rewrite Hfu in K4; lia | lia]. }
  assert (Hf04 : 0 <= flush <= 4).
  { apply int_umod_le4; [unfold in_int in Hfl; lia|].
    first [rewrite gzw_wz in K4; rewrite unsigned_lit_wrap in K4; lia | lia]. }
  assert (Hfb : (flush <? 0) || (flush >? Z_FINISH) = false).
  { apply orb_false_iff. split; [apply Z.ltb_ge; lia| rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold Z_FINISH; lia]. }
  (* the skip's shadow byte; mv a1,s4; mv a0,s1; ld a2,112(s1); beqz a2 *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zstep. zstep. zstep. zstep. brf K6.
  { (* skip = 0: jal gz_comp *)
    assert (Hs0 : g_skip g' = 0).
    { first [ apply (mod64_int_eq_l _ _ K6); lia
            | rewrite <- Eskip; first [apply (mod64_int_eq_l _ _ K6) | idtac]; lia ]. }
    zstep. apply evt_done. right. left. split; [exact Hfb|]. split; [exact Hs0|].
    do 16 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [reflexivity|].
    split; [exact Henv2|]. split; [exact Hfr2|]. split; [exact Hmi2|]. split; [exact HART2|]. split; [exact Hstk2|].
    split; [exact FR2|]. split; [exact Hf2| exact Hec2]. }
  (* skip <> 0: mv a0,s1; jal gz_zero *)
  assert (Hs1 : g_skip g' <> 0).
  { intro E. apply K6. rewrite <- Eskip in E. rewrite E. reflexivity. }
  zstep. zstep. apply evt_done. right. right. split; [exact Hfb|]. split; [exact Hs1|].
  do 16 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [reflexivity|].
  split; [exact Henv2|]. split; [exact Hfr2|]. split; [exact Hmi2|]. split; [exact HART2|]. split; [exact Hstk2|].
  split; [exact FR2|]. split; [exact Hf2| exact Hec2].
Qed.

Theorem gzflush_okA : gzflush_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                        env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Proof using Hcomp Hzero HPHI0 HKC HC Hcri Hlvzc Hfkc Hfkz Hnobs Hwr_frame Hstk_c Hstk_z Hpcc Hpcz Hpc gbind_mbind gret_mret Hstk_rt AF Hzri Hzrd Hlaws Halign client Hpc_e Hstk_e Hfk_e Hcr_e HERR Hclkeep Hcl_errno Hdblen Hphi Hiblen.
  unfold gzflush_stmtAr, call_contract_Ar. intros f file flush Hfl Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Ha1 & Hwok) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hwok as [Hwok Hec].
  subst a1. destruct Hat as [Hf Ha0]. subst a0.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  unfold gzflush.
  (* the Z_STREAM_ERROR returns before gz_error *)
  assert (Hexit : (forall g, f = Some g -> not_writing g = true) ->
                  implMA bsegs node nstep obsF (gret gops (f, Z_STREAM_ERROR)) s
                    (fun r s' cf' => exists Σ' : rts RT,
                       ASTA RT Σ' (fun _ => True)
                         (fl_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file r s') cf'
                       /\ rt_frames RT Σ' = rt_frames RT Σ
                       /\ rt_credit RT Σ - (CF f + cr_of FGz_error) + cr_backo C KC phi (fst r) <= rt_credit RT Σ'
                       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
                       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzflush)%nat
                       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f) (owned (fst r))) cf).
  { intros Hx. rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (fl_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file (f, Z_STREAM_ERROR) s)
             cf Hms HAp).
    - intros ms <-. exact (gzflush_wexit f file flush ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                             s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Hfl Henv (conj Hf eq_refl) Hlo Hsp Hfc HART
                             Hcall Hapi Hx Hec).
    - intros c' Hun. destruct (asta_unpin RT Σ PMc _ _ c' Hun) as [HA' _].
      exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')| split; [reflexivity|]].
      split; [cbn [fst]; pose proof (cr_backo_le_flush C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) f Hcri); lia|].
      split; [reflexivity| split; [reflexivity| split; [lia| exact (live_keep_refl _ _ _)]]]. }
  destruct f as [g|]; [| apply Hexit; intros g E; discriminate E].
  destruct (not_writing g) eqn:Hnw; [apply Hexit; intros g' E; inversion E; subst g'; exact Hnw|].
  cbv iota. rewrite gbind_mbind.
  assert (Hmw : g_mode g = GZ_WRITE).
  { unfold not_writing in Hnw. apply orb_false_iff in Hnw as [H1 _]. apply negb_false_iff in H1.
    apply Z.eqb_eq in H1. exact H1. }
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  assert (HTPl : TP_A < lo).
  { pose proof (af_sp0_range RT AF Σ m HART) as Hsp0r. unfold TP_A, SEGTOP_A, STACK_WIN in *. lia. }
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  (* to gz_error's entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
           (fl_we g s m c lo Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 flush) cf Hms HAp).
  { intros ms <-. exact (gzflush_we g file flush ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                           s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Hfl Henv (conj Hf eq_refl) Hlo Hsp Hfc HART
                           Hcall Hapi Hnw Hec). }
  intros ms1 c1 Hwe HA1.
  destruct Hwe as (m1 & u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & -> & Hfc1
                   & Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & FR1 & Hf1 & Hec1).
  pose proof Hf1 as [[_ Hrel1] Hok1]. destruct (Hok1 g eq_refl) as (Hgok & HA0 & HAt).
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroom0 & _ & Hmsg & Hout & Hflat).
  destruct Hrel1 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                     & p1 & p2 & Hhead & Hzs & Hfld & Hmem & Hz & Hdisj & Hrng).
  pose proof Hmem as (_ & _ & _ & Hmpath & _).
  assert (Hwin : forall iv, In iv (fp_of addr (wrest g)) -> In iv (fp_of addr (gz_owned dblocks iblocks g))).
  { intros iv Hiv. unfold wrest, gz_owned, fp_of in *. rewrite !map_app in *. cbn [map] in *. rewrite map_app.
    apply in_app_or in Hiv. apply in_or_app. destruct Hiv as [Hiv|Hiv]; [left; exact Hiv|]. right.
    destruct Hiv as [Hiv|Hiv]; [left; exact Hiv|]. right. apply in_or_app. right. exact Hiv. }
  assert (Hsep : Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
                   (fp_of addr (wrest g))).
  { apply Forall_forall. intros iv Hiv. unfold gz_fp, gz_allocs in Hdisj. cbn [fp_of map ivs_disjoint] in Hdisj.
    destruct Hdisj as [Hd _]. rewrite Forall_forall in Hd. exact (Hd iv (Hwin iv Hiv)). }
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em. rewrite Forall_forall in Hrng.
    assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
    { unfold gz_fp, gz_allocs, gz_owned, fp_of. rewrite Em. cbn [map]. right. rewrite map_app. apply in_or_app.
      right. cbn [map app]. right. left. reflexivity. }
    pose proof (Hrng _ Hin) as Hr. cbn [fst snd] in Hr. assert (0 <= zlen bs) by (unfold zlen; lia). lia. }
  assert (Hlen9 : (length (wrest g) <= 9)%nat).
  { unfold wrest, z_allocs. rewrite length_app. cbn [length].
    assert (Hb : Nat.le (length (if g_size g =? 0 then (@nil (ptr * Z)) else buf_allocs (g_in g) ++ buf_allocs (g_out g))) 2%nat).
    { destruct (g_size g =? 0); [cbn; lia|]. rewrite length_app. unfold buf_allocs.
      destruct (b_ptr (g_in g)), (b_ptr (g_out g)); cbn; lia. }
    destruct (s_z (g_strm g)) as [|d|i]; [cbn| pose proof (Hdblen d)| pose proof (Hiblen i)]; lia. }
  pose proof (HERR g Z_OK None 0 (wrest g) nxt inp outp start skip how eof past rst pad0 pad1
                ltac:(unfold in_int, Z_OK; lia) ltac:(unfold in_int in *; lia) HA0 ltac:(unfold GZ_STATE_SIZE in *; lia)
                Hplen ltac:(unfold wrest; apply in_or_app; right; left; reflexivity) Hlen9 Hsep Hmsg Hmr) as HE.
  cbv zeta in HE. rewrite Hpc_e in HE.
  pose proof (cr_flusho_nonneg C KC phi PHI0 HC HKC Hphi HPHI0 (cr_of FGz_init) g Hcri ltac:(lia) ltac:(lia)) as HCF0.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HA1.
  { exact HE. }
  { split; [exact (Lperm _ _ _ _ _ _ _ _ (wrest_perm g) Henv1)|]. split; [exact Htp|].
    split; [exact (Permutation_Forall (wrest_perm g) Hlive)|]. split; [exact Hcl|]. split; [exact Hcf|].
    rewrite <- (Permutation_length (wrest_perm g)). exact Hbd. }
  { split; [exact Hhead|]. split; [split; [exact (proj1 Hmpath)| exact Hpath]|]. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity| reflexivity]. }
  { constructor. }
  { rewrite Esp. lia. }
  { rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  { exact Hfc1. }
  { exact (pin_fdfs_only PMc (cfg_model cf) Hfd). }
  { exact (pin_mat_stable PMc (cfg_model cf) Hms). }
  { exact HART1. }
  { split; [rewrite Esp; exact Hstk1|]. split; [exact Hsp0|].
    split; [rewrite Esp; unfold RT_STACK; lia|]. split; [rewrite Esp; lia|].
    rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  { rewrite Esp. lia. }
  { lia. }
  { lia. }
  { lia. }
  intros g' st1 cf1 (Σ1 & HAs1 & Hfr1' & Hcr1 & Hsp01 & Hvs1 & Hlv1 & Hlk1).
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
           (fun ms' => fl_ae (addr (g_self g)) g' s st1 m c lo Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         flush ms' /\ err_result g Z_OK g' /\ g_msg g' = None)
           cf1 mat_stable_true (asta_pin RT Σ1 _ _ cf1 HAs1)).
  { intros ms2 Hms2.
    exact (gzflush_eat g g' Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m1 c s st1 lo flush ms2
             nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 Hmw Hgok HA0 HAt Hsrc Hzs Hfld
             Hmem Hz Hdisj Hrng Henv0 Htp Hfr1 FR1 ltac:(lia) Hsp63 HTPl Hec1 Hms2). }
  intros ms3 c3 (Hae & Her & Hnm) HA3.
  pose proof Hae as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & Hlive3 & Hcl3 & Hcf3 & Hbd3).
  destruct Her as (h' & e' & mg' & Eg' & He' & Hh'). subst g'. cbn in Hnm. subst mg'.
  set (g' := set_msg None (set_err e' (set_have h' g))) in *.
  assert (Her : err_result g Z_OK g') by (exists h', e', None; split; [reflexivity| split; assumption]).
  assert (Hapi' : api_ok (Some g')) by exact (api_err_w g g' Z_OK Hapi Hmw (fun _ => eq_refl) Her).
  assert (Hsz' : sz_keep (Some g) (Some g')).
  { intros Hs g1 E1 Hm1. inversion E1; subst g1. exact (Hs g eq_refl Hm1). }
  assert (Hstep' : gz_step (Some g) (Some g') 0).
  { split; [discriminate|]. intros g1 g2 E1 E2. inversion E1; inversion E2; subst g1 g2.
    unfold g', gz_used. cbn. lia. }
  assert (Hw' : w_okA g g').
  { split; [exact Hapi'|]. split; [reflexivity|]. split; [exact Hmw|]. split; [reflexivity|].
    unfold g', gz_used. cbn. lia. }
  assert (HPg : Permutation ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ wrest g) (owned (Some g'))).
  { change (g_self g') with (g_self g) at 1. apply (wrest_perm' g g'); reflexivity. }
  pose proof (live_keep_perm_r _ _ _ _ _ _ HPg (live_keep_perm_l _ _ _ _ _ _ (wrest_perm g) Hlk1)) as Hlk1'.
  pose proof Hf as [[Hfile _] _]. cbn in Hfile. subst file.
  assert (ECF : CF (Some g') = CF (Some g)) by reflexivity.
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
           (fun ms' =>
              ((flush <? 0) || (flush >? Z_FINISH) = true
                 /\ fl_post Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                      (Some g', Z_STREAM_ERROR) st1 ms')
              \/ ((flush <? 0) || (flush >? Z_FINISH) = false /\ g_skip g' = 0
                 /\ fl_wc (addr (g_self g)) g' s st1 m c lo Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 flush ms')
              \/ ((flush <? 0) || (flush >? Z_FINISH) = false /\ g_skip g' <> 0
                 /\ fl_wz14 (addr (g_self g)) g' s st1 m c lo Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 flush ms'))
           c3 mat_stable_true HA3).
  { intros ms <-. exact (gzflush_ew g g' (addr (g_self g)) Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s
                           st1 lo flush ms3 Hfl Hapi' Hsz' Hstep' Henv0 Htp ltac:(lia) Hsp63
                           HTPl Hae). }
  intros ms4 c4 Hd HA4. cbv beta.
  destruct Hd as [(Hfb & Hpost4) | [(Hfb & Hs0 & Hwc4) | (Hfb & Hs1 & Hwz4)]]; rewrite Hfb; cbv iota.
  - (* flush outside 0..4 *)
    rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
             (fl_post Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                (Some g', Z_STREAM_ERROR) st1) c4 mat_stable_true HA4).
    + intros ms <-. apply evt_done. exact Hpost4.
    + intros c'' Hun. destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model cf1) _ c'' Hun) as [HA' _].
      exists Σ1. split; [exact HA'| split; [exact Hfr1'|]].
      split; [cbn [fst]; pose proof (cr_backo_le_flush C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) (Some g') Hcri); lia|].
      split; [exact Hsp01| split; [exact Hvs1| split; [lia| exact Hlk1']]].
  - (* skip = 0: gz_comp(state, flush) *)
    assert (Hf04 : 0 <= flush <= 4).
    { apply orb_false_iff in Hfb as [B1 B2]. apply Z.ltb_ge in B1. rewrite Z.gtb_ltb in B2. apply Z.ltb_ge in B2.
      unfold Z_FINISH in B2. lia. }
    rewrite gbind_mbind. unfold gz_seek_pending.
    replace (negb (g_skip g' =? 0)) with false by (rewrite Hs0; reflexivity).
    cbv iota. rewrite gret_mret.
    apply implMA_mret_bind. cbv beta iota. change (0 =? -1) with false. cbv iota.
    pose proof (cr_compa_le_flush C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) g' Hcri Hmw) as Hcf0.
    assert (Hskp' : gz_skp g' = 0) by (unfold gz_skp; rewrite Hs0; destruct (g_seek g' =? 0); reflexivity).
    rewrite <- (cr_compaN_skp0 C KC phi PHI0 (cr_of FGz_init) g' Hskp') in Hcf0.
    apply (gzflush_tail g g' s st1 m c lo flush (CF (Some g) + cr_of FGz_error) Σ Σ1 (fun _ => True) (cfg_model cf1) c4
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms4); try assumption; try lia;
      try exact fdfs_only_true; try exact mat_stable_true.
    all: try exact (Hwok g eq_refl Hmw).
  - (* skip <> 0: gz_zero *)
    assert (Hf04 : 0 <= flush <= 4).
    { apply orb_false_iff in Hfb as [B1 B2]. apply Z.ltb_ge in B1. rewrite Z.gtb_ltb in B2. apply Z.ltb_ge in B2.
      unfold Z_FINISH in B2. lia. }
    rewrite gbind_mbind. unfold gz_seek_pending.
    replace (negb (g_skip g' =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hs1).
    cbv iota.
    destruct Hwz4 as (m4 & x0 & x1 & x2 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & F4 & fc4 & -> & Hfc4 & _
                      & Henv4 & Hfr4 & Hmi4 & HART4 & Hstk4 & FR4 & Hf4 & Hec4).
    pose proof (gz_ok_seek g Hgok) as Esk.
    replace (g_skip g =? 0) with false in Esk by (symmetry; apply Z.eqb_neq; exact Hs1).
    assert (Hskp' : gz_skp g' = g_skip g') by (unfold gz_skp; cbn; rewrite Esk; reflexivity).
    assert (Hrm : x_pos (g_x g') + g_skip g' <= POS_MAX).
    { pose proof (Hroom g eq_refl) as Hr. rewrite Esk in Hr. cbn in Hr. unfold g'. cbn. lia. }
    pose proof (fl_gz_ok_err g g' Z_OK Hgok Her ltac:(unfold in_int, Z_OK; lia)) as Hgok'.
    pose proof (Hzero g' (addr (g_self g))) as HZ. rewrite Hpcz in HZ.
    pose proof (cr_zeroa_counted C KC phi PHI0 (cr_of FGz_init) g' Hskp') as Ezc.
    pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri) as Hal0.
    assert (Ecf2 : CF (Some g) = cr_alloc C PHI0 (cr_of FGz_init) g + cr_alloc C PHI0 (cr_of FGz_init) g
                                 + gz_Phi C KC phi g + KC).
    { rewrite (cr_flusho_write C KC phi PHI0 (cr_of FGz_init) g Hmw). reflexivity. }
    assert (Ezc' : cr_zeroa C KC phi PHI0 (cr_of FGz_init) g'
                   = cr_alloc C PHI0 (cr_of FGz_init) g + gz_Phi C KC phi g) by (rewrite Ezc; reflexivity).
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    + assert (Hs1g : g_skip g <> 0) by exact Hs1.
      assert (Hrmg : x_pos (g_x g) + g_skip g <= POS_MAX) by exact Hrm.
      assert (Hsk0 : 0 < g_skip g' < 2 ^ 63).
      { change (g_skip g') with (g_skip g). unfold POS_MAX in *. unfold in_int in *. lia. }
      apply HZ; [exact Hsk0 | exact Hmw | exact Hrm | exact Hfresh | exact (fun _ => eq_refl) | exact Hout | exact Hsrc
                | exact Hroom0].
    + split; [exact Henv4| split; [exact Htp| split; [exact Hlive3| split; [exact Hcl3| split; [exact Hcf3| exact Hbd3]]]]].
    + split; [split; [exact Hf4| reflexivity]|].
      split; [exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr4 (Hwok g eq_refl Hmw))| exact Hec4].
    + constructor.
    + rewrite Esp. lia.
    + rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + exact Hfc4.
    + exact (pin_fdfs_only _ (cfg_model cf1) fdfs_only_true).
    + exact (pin_mat_stable _ (cfg_model cf1) mat_stable_true).
    + exact HART4.
    + split; [rewrite Esp; exact Hstk4|]. split; [rewrite Hsp01; exact Hsp0|].
      split; [rewrite Esp; unfold RT_STACK; lia|]. split; [rewrite Esp; lia|].
      rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + rewrite Esp, (rt_ceil_vsh RT Σ Σ1 Hvs1). lia.
    + rewrite Hfr1'. lia.
    + lia.
    + lia.
    + exact HA4.
    + intros [g1 r1] s' cf' (Σ' & HA2 & Hfr' & Hcr' & Hsp0' & Hvsh' & Hlv' & Hlk'). cbv beta iota.
      cbv beta in Hcr'. cbn [fst] in Hcr'.
      pose proof (live_keep_trans _ _ _ _ _ _ _ Hlk1' Hlk') as Hlk2.
      destruct (r1 =? -1) eqn:Er1.
      * apply Z.eqb_eq in Er1. rewrite gret_mret.
        apply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf') _
                 (fl_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                    (Some g1, g_err g1) s') cf' mat_stable_true (asta_pin RT Σ' _ _ cf' HA2)).
        -- intros ms2 Hms2.
           exact (gzflush_zr1 g g' (g1, r1) Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m4 c s st1 s' lo flush
                    ms2 Er1 Hw' Hs1 Hgok' Hsz' Henv0 Htp Hfr4 FR4 ltac:(lia) Hsp63
                    HTPl Hms2).
        -- intros c'' H. destruct (asta_unpin RT Σ' (fun _ => True) (cfg_model cf') _ c'' H) as [HA' _].
           exists Σ'. split; [exact HA'| split; [congruence|]].
           split; [cbn [fst]; fl_backo_write HA' g g1 Hmw; lia|].
           split; [congruence| split; [congruence| split; [lia| exact Hlk2]]].
      * apply Z.eqb_neq in Er1.
        destruct (asta_eq _ _ _ _ _ HA2) as (msq & (Hpq & _) & _).
        destruct Hpq as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & Hrq).
        destruct Hrq as (_ & _ & _ & Hr01 & _ & _ & Hsk0 & _).
        cbn [fst snd] in Hr01, Hsk0.
        assert (Hskp1 : gz_skp g1 = 0).
        { destruct Hr01 as [E0|E1]; [| exfalso; exact (Er1 E1)].
          unfold gz_skp. rewrite (proj2 (Hsk0 E0)). destruct (g_seek g1 =? 0); reflexivity. }
        apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model cf') _
                 (fun ms3 => fl_wc (addr (g_self g')) g1 s s' m c lo Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               flush ms3
                             /\ w_okA g g1
                             /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (Some g1))
                             /\ incl (cl_live c) (rt_live RT Σ') /\ incl (cl_frames c) (rt_frames RT Σ')
                             /\ (length (rt_live RT Σ') <= length (cl_live c) + length (owned (Some g1)))%nat
                             /\ (g_size g' <> 0 -> g_size g1 = g_size g')
                             /\ (g_size g' = 0 -> g_size g1 = 0 \/ 8 <= g_size g1)
                             /\ x_pos (g_x g') <= x_pos (g_x g1))
                 cf' mat_stable_true (asta_pin RT Σ' _ _ cf' HA2)).
        -- intros ms2 Hms2.
           exact (gzflush_zr0 g g' (g1, r1) Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m4 c s st1 s' lo flush
                    ms2 Er1 Hw' Hs1 Hgok' Henv0 Htp Hfr4 FR4 ltac:(lia) Hsp63
                    HTPl Hms2).
        -- intros ms5 c3' (Hwc3 & Hw3 & Hlive5 & Hcl5 & Hcf5 & Hbd5 & Hsz3 & Hsz03 & Hxp3) HA5.
           assert (Hal1 : cr_alloc C PHI0 (cr_of FGz_init) g1 <= cr_alloc C PHI0 (cr_of FGz_init) g)
             by (apply (cr_alloc_le C PHI0 HC HPHI0); assumption).
           pose proof (cr_comp_le C KC phi HKC g1) as Hcmp1.
           rewrite <- (cr_compN_skp0 C KC phi g1 Hskp1) in Hcmp1.
           assert (Hszg1 : sz_keep (Some g) (Some g1)).
           { destruct Hw3 as (_ & Emd & _ & _ & _ & Hx). apply sz_keep_of; [exact Emd| exact Hsz3| exact Hsz03| exact Hx]. }
           pose proof Hwc3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EA1 & _).
           assert (EA2 : addr (g_self g) = addr (g_self g1)) by (rewrite EA1; reflexivity).
           rewrite <- EA1 in Hwc3. rewrite EA2.
           apply (gzflush_tail g g1 s s' m c lo flush (CF (Some g) + cr_of FGz_error) Σ Σ' (fun _ => True)
                    (cfg_model cf') c3' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms5);
             try assumption; try lia; try exact fdfs_only_true; try exact mat_stable_true.
           all: try exact (Hwok g eq_refl Hmw).
           all: try (unfold cr_compaN; lia).
           all: try congruence.
           all: try (rewrite Hfr', Hfr1'; lia).
           all: try (rewrite (rt_ceil_vsh RT Σ Σ' (eq_trans Hvsh' Hvs1)); lia).
Qed.

End Gzflush.
