(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGz_openBM — gz_open's handle on gzio's ASan image: the model facts and its [gzf]

    Plain [go_g], [reset_pure], [go_open_ok] and [go_gzf] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzOpenP.v at the ASan image's segments, word for
    word, and the potential facts gzopen_stmtAW's post asks of the fresh handle: [mode_ok], GzAW/GzSzA's [sz_ok]
    (size 0, position 0) and GzAW/GzPotA's [pot_fresh] (no pending input, no skip, no stream). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import MState Mem Cells Arr ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA GzPotA GzSzA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section OpenM.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).

Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gz_reset on a handle with no message: its gz_error(Z_OK, NULL) frees nothing (plain's). *)
Definition goM_reset (g : G) : G :=
  let g1 := set_past 0 (set_have 0 g) in
  let g2 := if g_mode g1 =? GZ_READ then set_junk (-1) (set_how LOOK (set_eof 0 g1)) else set_reset 0 g1 in
  set_ain 0 (set_pos 0 (set_err Z_OK (set_skip14 0 (set_again 0 g2)))).

(** The handle gz_open returns (plain's [go_g]). *)
Definition goM_g (p q : ptr) (path : list Z) (md fd dir jk start lvl strat : Z) : G :=
  mkGz p (mkX 0 0 0) md fd (q, path) 0 GZBUFSIZE (mkBuf None []) (mkBuf None []) dir jk LOOK 0 start 0 0 lvl strat
       0 0 0 Z_OK None (mkStrm (SrcIn 0) 0 0 0 ZNone).

Lemma goM_open_ok : forall p q path md fd dir jk start lvl strat, md = GZ_READ \/ md = GZ_WRITE ->
  (md = GZ_READ -> (dir = 1 \/ dir = -1) /\ jk = -1) -> 0 <= fd ->
  open_ok (Some (goM_g p q path md fd dir jk start lvl strat))
  /\ api_ok (Some (goM_g p q path md fd dir jk start lvl strat)).
Proof.
  intros p q path md fd dir jk start lvl strat Hmd Hdir Hfd.
  split; [split; intros g E; injection E as <-; [exact Hmd| split; reflexivity]|].
  intros g E. injection E as <-.
  unfold src_ok, wr_api, er_api, fresh_ok, msg_ok, out_ok, comp_live, goM_g.
  cbn [g_strm s_ain s_src g_size g_mode s_z g_direct g_out b_ptr g_err g_msg g_how g_eof g_x x_have g_want g_fd
       g_junk b_data].
  unfold GZBUFSIZE, LOOK, GZIP, Z_OK, Z_MEM_ERROR, Z_BUF_ERROR, Z_DATA_ERROR, Z_STREAM_ERROR, Z_ERRNO.
  repeat match goal with
         | |- _ /\ _ => split
         | |- _ -> _ => intro
         | |- exists _, _ => first [ (exfalso; lia) | eexists ]
         end;
  first [ reflexivity | lia | (exfalso; lia) | solve [constructor] | (left; reflexivity)
        | (match goal with E : md = GZ_READ |- _ => destruct (Hdir E); lia end) ].
Qed.

(** The potential facts of the fresh handle. *)
Lemma goM_fresh : forall p q path md fd dir jk start lvl strat, md = GZ_READ \/ md = GZ_WRITE ->
  mode_ok (Some (goM_g p q path md fd dir jk start lvl strat)) /\ sz_ok (Some (goM_g p q path md fd dir jk start lvl strat))
  /\ pot_fresh (Some (goM_g p q path md fd dir jk start lvl strat)).
Proof.
  intros p q path md fd dir jk start lvl strat Hmd. split; [| split].
  - intros g E. injection E as <-. exact Hmd.
  - intros g E _. injection E as <-. cbn [g_size g_x x_pos goM_g]. split; [left; reflexivity| lia].
  - intros g E. injection E as <-. unfold gz_skp. cbn [g_strm s_ain s_z g_seek goM_g Z.eqb].
    split; [reflexivity|]. split; reflexivity.
Qed.

Lemma goM_wr_at_split : forall (m : mem) a n1 n2, 0 <= n1 -> 0 <= n2 ->
  wr_at bsegs m a (n1 + n2) -> wr_at bsegs m a n1 /\ wr_at bsegs m (a + n1) n2.
Proof.
  intros m a n1 n2 H1 H2. unfold wr_at. intros (Ha & Hb & H). repeat split; try lia.
  - intros i Hi. apply H. lia.
  - intros i Hi. replace (a + n1 + i) with (a + (n1 + i)) by lia. apply H. lia.
Qed.

Lemma goM_cells_app : forall (m : mem) A l1 l2,
  rw_cells bsegs m A (l1 ++ l2) -> rw_cells bsegs m A l1 /\ rw_cells bsegs m (A + Z.of_nat (cells_size l1)) l2.
Proof.
  intros m A l1 l2. unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  intros (([W1 W2] & BY) & WR).
  rewrite bytes_at_app in BY. destruct BY as [B1 B2]. rewrite (cells_bytes_length l1 W1) in B2.
  apply goM_wr_at_split in WR; [| lia| lia]. destruct WR as [R1 R2].
  split; (split; [split|]); assumption.
Qed.

(** Plain [list_repl], [rw_cells_recast] and [rw_cells_repl] of projects/zlib/gzio_fuzzer/proofs/lib/ubsan_halts_any_exit/GzP/GzOpenKit.v at the ASan image's segments,
    word for word (the plain texts are stated at [psegs]). *)
Fixpoint goM_list_repl {T : Type} (l : list T) (k : nat) (r : list T) : list T :=
  match l, k with
  | [], _ => []
  | x :: l', O => r ++ l'
  | x :: l', S k' => x :: goM_list_repl l' k' r
  end.

Lemma goM_rw_cells_recast : forall m A cs cs', rw_cells bsegs m A cs -> cells_wf cs' ->
  cells_bytes cs' = cells_bytes cs -> rw_cells bsegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' Hbs. split; [split; [exact Hwf'| rewrite Hbs; exact Hb]|].
  rewrite <- (cells_bytes_length cs' Hwf'), Hbs, (cells_bytes_length cs Hwf). exact Hw.
Qed.

Lemma goM_rw_cells_repl : forall m A cs k c r, nth_error cs k = Some c -> cells_wf r -> cells_bytes r = cbytes c ->
  rw_cells bsegs m A cs -> rw_cells bsegs m A (goM_list_repl cs k r).
Proof.
  intros m A cs k c r Hk Hw Hb H. pose proof H as [[Hwf _] _]. apply (goM_rw_cells_recast m A cs); [exact H| |].
  - clear H. revert k Hk Hwf. induction cs as [|x cs IH]; intros k Hk Hwf; [destruct k; discriminate|].
    destruct k as [|k]; cbn in Hk |- *; destruct Hwf as [Hx Hcs].
    + apply cells_wf_app. split; [exact Hw| exact Hcs].
    + split; [exact Hx| exact (IH k Hk Hcs)].
  - clear H Hwf. revert k Hk. induction cs as [|x cs IH]; intros k Hk; [destruct k; discriminate|].
    destruct k as [|k]; cbn in Hk |- *.
    + inversion Hk; subst x. rewrite cells_bytes_app, Hb. reflexivity.
    + rewrite (IH k Hk). reflexivity.
Qed.

(** Plain [pad0_14_4444] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzOpenKit14.v, word for word (it names no segments):
    [pad0_14] on four 4-byte runs. *)
Lemma goM_pad0_14_4444 : forall (g : G) (A B C D : list byte),
  length A = 4%nat -> length B = 4%nat -> length C = 4%nat -> length D = 4%nat ->
  firstn 4 (pad0_14 g (A ++ B ++ C ++ D)) = A
  /\ firstn 4 (skipn 4 (pad0_14 g (A ++ B ++ C ++ D)))
     = (if g_mode g =? GZ_READ then le4 (Z_to_bv 64 (g_junk g)) else B)
  /\ firstn 4 (skipn 8 (pad0_14 g (A ++ B ++ C ++ D))) = le4 (Z_to_bv 64 (g_again g))
  /\ firstn 4 (skipn 12 (pad0_14 g (A ++ B ++ C ++ D))) = D.
Proof.
  intros g A B C D LA LB LC LD.
  destruct A as [|a0 [|a1 [|a2 [|a3 [|]]]]]; try discriminate LA.
  destruct B as [|b0 [|b1 [|b2 [|b3 [|]]]]]; try discriminate LB.
  destruct C as [|c0 [|c1 [|c2 [|c3 [|]]]]]; try discriminate LC.
  destruct D as [|d0 [|d1 [|d2 [|d3 [|]]]]]; try discriminate LD.
  unfold pad0_14. destruct (g_mode g =? GZ_READ); cbn; repeat split; reflexivity.
Qed.

(** The returned handle from its state block's cells (the head, the z_stream's public part, its 64 private bytes),
    the path copy and the two blocks' bounds (plain's [go_gzf]). *)
Lemma goM_c4_cb : forall m A cs k (w : word), nth_error cs k = Some (C4 w) -> rw_cells bsegs m A cs ->
  rw_cells bsegs m A (goM_list_repl cs k [CB 4 (le4 w)]).
Proof.
  intros m A cs k w Hk H.
  apply (goM_rw_cells_repl m A cs k (C4 w)); [exact Hk| cbn; split; [reflexivity| exact I]| | exact H].
  cbn [cells_bytes cbytes]. apply app_nil_r.
Qed.

Lemma goM_gzf : forall {St : Type} (st : St) (m : mem) (p q : ptr) (path : list Z) (md fd dir jk start lvl strat : Z)
    (wnxt winp woutp wjunk whow wstart weof wrst wni wti wno wao wto : word) (b4 b108 b124 q1 q2 j : list byte),
  0 < addr p -> addr p + 248 < 2 ^ 63 -> 0 < addr q -> addr q + (zlen path + 1) < 2 ^ 63 ->
  Forall (fun iv => addr q + (zlen path + 1) <= fst iv \/ snd iv <= addr q) (fp_of addr [(p, GZ_STATE_SIZE)]) ->
  (md = GZ_READ \/ md = GZ_WRITE) -> 0 <= fd < 2 ^ 31 -> (dir = -1 \/ dir = 0 \/ dir = 1) -> 0 <= start < 2 ^ 63 ->
  -1 <= lvl <= 9 -> 0 <= strat <= 4 -> Forall (fun c => 0 < c < 256) path -> zlen path < 32 ->
  (md = GZ_READ -> wjunk = wz (-1) /\ jk = -1 /\ whow = wz LOOK /\ wstart = wz start /\ weof = wz 0) ->
  (md <> GZ_READ -> wrst = wz 0 /\ start = 0 /\ jk = 0) ->
  u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  rw_cells bsegs m (addr p)
    [C4 (wz 0); CB 4 b4; C8 wnxt; C8 (wz 0); C4 (wz md); C4 (wz fd); C8 (wz (addr q)); C4 (wz 0); C4 (wz 8192);
     C8 winp; C8 woutp; C4 (wz dir); C4 wjunk; C4 whow; C4 (wz 0); C8 wstart; C4 weof; C4 (wz 0);
     C4 (wz lvl); C4 (wz strat); C4 wrst; CB 4 b108; C8 (wz 0); C4 (wz 0); CB 4 b124; C8 (wz 0);
     C8 wni; C4 (wz 0); CB 4 q1; C8 wti; C8 wno; C4 wao; CB 4 q2; C8 wto; CB 64 j] ->
  gzf st m (addr p) (Some (goM_g p q path md fd dir jk start lvl strat)).
Proof.
  intros St st m p q path md fd dir jk start lvl strat wnxt winp woutp wjunk whow wstart weof wrst wni wti wno wao wto
         b4 b108 b124 q1 q2 j Hp0 Hp1 Hq0 Hq1 Hsep Hmd Hfd Hdir Hst Hlvl Hstrat Hch Hpl Hrd Hwr Hq Hc.
  pose proof Hc as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf.
  assert (L4 : length b4 = 4%nat) by tauto. assert (L124 : length b124 = 4%nat) by tauto.
  (* junk at 68 and again at 76 as the runs pad0_14 lays *)
  apply (goM_c4_cb _ _ _ 12 wjunk) in Hc; [| reflexivity]. cbn [goM_list_repl app] in Hc.
  apply (goM_c4_cb _ _ _ 14 (wz 0)) in Hc; [| reflexivity]. cbn [goM_list_repl app] in Hc.
  set (g := goM_g p q path md fd dir jk start lvl strat).
  set (pad0 := b4 ++ le4 wjunk ++ le4 (wz 0) ++ b124).
  destruct (goM_pad0_14_4444 g b4 (le4 wjunk) (le4 (wz 0)) b124 L4 eq_refl eq_refl L124) as (E1 & E2 & E3 & E4).
  assert (E2' : firstn 4 (skipn 4 (pad0_14 g pad0)) = le4 wjunk).
  { unfold pad0. rewrite E2. unfold g, goM_g. cbn [g_mode g_junk].
    destruct (Z.eq_dec md GZ_READ) as [Er|Er].
    - destruct (Hrd Er) as (-> & -> & _). rewrite Er, Z.eqb_refl. reflexivity.
    - rewrite (proj2 (Z.eqb_neq md GZ_READ) Er). reflexivity. }
  assert (Hc' : rw_cells bsegs m (addr p)
     (gz_head 0 (bv_unsigned wnxt) 0 md fd (addr q) 0 GZBUFSIZE (bv_unsigned winp) (bv_unsigned woutp) dir
              (bv_unsigned whow) (bv_unsigned wstart) (bv_unsigned weof) 0 lvl strat
              (bv_unsigned wrst) 0 0 Z_OK 0 (pad0_14 g pad0) b108
      ++ zs_head (bv_unsigned wni) 0 (bv_unsigned wti) (bv_unsigned wno) (bv_unsigned wao) (bv_unsigned wto) q1 q2
      ++ [CB 64 j])).
  { unfold gz_head, zs_head. fold pad0 in E1, E3, E4. rewrite E1, E2', E3, E4. unfold g, goM_g. cbn [g_again].
    rewrite !Z_to_bv_bv_unsigned. exact Hc. }
  clear Hc. apply goM_cells_app in Hc'. destruct Hc' as [H1 H23]. apply goM_cells_app in H23. destruct H23 as [H2 H3].
  rewrite gz_head_size in H2, H3. rewrite zs_head_size in H3. change (Z.of_nat 136) with GZ_OFF_STRM in H2, H3.
  change (Z.of_nat (Z.to_nat ZSTREAM_PUB)) with ZSTREAM_PUB in H3.
  assert (Hd : addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q).
  { inversion Hsep as [|iv W Hiv _ E]. cbn [fst snd] in Hiv. unfold GZ_STATE_SIZE in Hiv. lia. }
  split.
  - split; [reflexivity|].
    exists (bv_unsigned wnxt), (bv_unsigned winp), (bv_unsigned woutp), (bv_unsigned wstart), 0,
           (bv_unsigned wni), (bv_unsigned wno), (bv_unsigned wti), (bv_unsigned wto), (bv_unsigned whow),
           (bv_unsigned weof), 0, (bv_unsigned wrst), (bv_unsigned wao), pad0, b108, q1, q2.
    unfold g in *.
    unfold goM_g, gz_fields, gz_mem, gz_zstate, out_live, comp_live, gz_fp, gz_allocs, gz_owned, z_allocs, fp_of.
    cbn [g_x x_have x_pos g_mode g_fd g_path fst snd g_size g_want g_direct g_level g_strategy g_seek g_err g_msg
         msg_addr g_strm s_ain s_z s_src g_start g_how g_eof g_past g_reset g_skip g_in g_out g_self map app].
    split; [exact H1|]. split; [exact H2|].
    split.
    { split; [intros E; lia|]. split; [intros [E _]; lia|]. split; [intros [E _]; lia|].
      split.
      { intros E. destruct (Hrd E) as (_ & _ & -> & -> & ->). rewrite !unsigned_lit by (unfold LOOK; lia).
        repeat split; reflexivity. }
      split; [intros E; destruct (Hwr E) as (-> & _ & _); split; [apply unsigned_lit; lia| reflexivity]|].
      split; [reflexivity|]. split; [intros E; lia|]. split; [intros [E _]; lia|].
      intros _. split; [intros E; lia| intros _; split; reflexivity]. }
    split.
    { split; [intros E; lia|]. split; [intros [E _]; lia|]. split; [intros E; lia|].
      split; [exact Hq|]. intros p0 bs E; discriminate E. }
    split; [exists j; exact H3|].
    cbn [Z.eqb ivs_disjoint map app fst snd]. unfold GZ_STATE_SIZE.
    split.
    { split; [constructor; [cbn [fst snd]; lia| constructor]| split; [constructor| exact I]]. }
    constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor].
  - intros g' E. injection E as <-. unfold g. unfold GZ_STATE_SIZE. split; [|lia].
    unfold gz_ok, goM_g, in_int, POS_MAX, out_live, GZBUFSIZE, LOOK, Z_OK.
    cbn [g_x x_have x_next x_pos g_mode g_fd g_path fst snd g_size g_want g_direct g_level g_strategy g_seek g_err
         g_strm s_ain s_nout s_aout g_start g_how g_eof g_past g_reset g_skip g_in g_out b_data g_again].
    assert (Hmd' : - 2 ^ 31 <= md < 2 ^ 31) by (unfold GZ_READ, GZ_WRITE in Hmd; lia).
    repeat split; first [lia | exact Hch | reflexivity | (intros [E _]; lia) | (intros E; lia)].
Qed.

End OpenM.
