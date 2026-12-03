(* SPDX-License-Identifier: MIT *)
(** * GzM.MUniqRW — the read side's characterizations with the warm heap

    GzM/MUniqR's lemmas in GzM/MUniqW's [hspec]: from a state warm at the handle (MUniqW's [hw]: MUniqA's [wh],
    [msg_ok], and no stream state without buffers), every Ok path of gz_look .. gzgets ends with the control fields
    MUniqR says and a state warm at the handle it returns.  The allocator answers from the warm heap
    ([u_malloc_w]), and inflateInit2 adds its blocks to it ([u_iinit_w]); a stream holds at most 5 blocks.
    - [ok_look_w]: gz_look's allocation of [in], [out] and the inflate state, from the warm heap;
    - [ok_fetch_w] .. [ok_gets_loop_w], [ok_prelook_w], [ok_reset_h], [ok_rewind_st_w]: MUniqR's, threaded;
    - [ur_read_w_ok] .. [ul_clearerr_w_ok]: MUniqA's [_w] rows.
    zlib 1.4: every lemma is MUniqR 1.4's ([RS] / [RC], [again] 0) re-proved in the thread; the rows
    take [again] = 0 and give it back.  One new hypothesis: [IRES_BLK] (inflateReset keeps the stream's blocks),
    since a 'G' read handle's first look resets the inflate state ([ok_look_w]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling Decode RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzContracts GzLib GzRead GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MApiS MLib MOkP MOkPP MUniqA MUniqR MUniqW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzMW Require Import MWarm.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section ReadW.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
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
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).

(** The allocator answers from the warm heap; inflateInit2 adds its blocks; a stream holds at most 5 blocks. *)
Hypothesis U_MALLOC_W : u_malloc_w ns.
Hypothesis U_IINIT_W : u_iinit_w iblocks i_init2 ns.
Hypothesis DB_LEN : forall d, (length (dblocks d) <= 5)%nat.
Hypothesis IB_LEN : forall i, (length (iblocks i) <= 5)%nat.

Local Notation wslots := (MUniqA.wslots dblocks iblocks).
Local Notation wh := (MUniqA.wh dblocks iblocks).
Local Notation hw := (MUniqW.hw dblocks iblocks).
Local Notation hle := (MUniqW.hle dblocks iblocks).
Local Notation hspec := (MUniqW.hspec dblocks iblocks ns).
Local Notation pspecP := (MUniqW.pspecP ns).
Local Notation hle_refl := (MUniqW.hle_refl dblocks iblocks).
Local Notation hle_of_same := (MUniqW.hle_of_same dblocks iblocks).
Local Notation hspec_ret := (MUniqW.hspec_ret dblocks iblocks ns).
Local Notation hspec_unr := (MUniqW.hspec_unr dblocks iblocks ns).
Local Notation hspec_bind := (MUniqW.hspec_bind dblocks iblocks ns).
Local Notation hspec_mono := (MUniqW.hspec_mono dblocks iblocks ns).
Local Notation hspec_P := (MUniqW.hspec_P dblocks iblocks ns).
Local Notation hspec_hle := (MUniqW.hspec_hle dblocks iblocks ns).
Local Notation ok_error_hl := (MUniqW.ok_error_hl dblocks iblocks ns strerror vsnprintf d_init2 d_deflate d_reset
                                 d_params d_end i_init2 i_inflate i_reset i_end U_MALLOC_W DB_LEN IB_LEN).

Local Ltac gzr := cbn [gbind gret gunr gzops gmalloc gfree gfresh gsys_read gsys_lseek gsys_open gsys_fcntl gi_init2 gi_end
                        gstrerror] in *.

(** A field update that allocates and frees nothing keeps the blocks, [msg_ok] and [zok] (by computation). *)
Local Ltac hle_tac :=
  first [ apply hle_refl
        | apply hle_of_same; [repeat split| let H := fresh "H" in intros H; exact H| let H := fresh "H" in intros H; exact H]
        | split; [reflexivity| split; let H := fresh "H" in intros H; exact H] ].

Local Ltac ctl_eq := apply ctl_ext; cbn; lia.

(* ------------------------------------------------------------------------- *)
(* The steps that leave the model state alone                                *)
(* ------------------------------------------------------------------------- *)

Lemma ok_sys_read_P : forall fd n, pspecP (g_sys_read fd n) (fun r => r = (0, [])).
Proof.
  intros fd n. unfold g_sys_read. apply pspecP_get_bind. intros s.
  destruct (fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000) && rd_emptyb s fd) eqn:Eg; [|apply pspecP_unr].
  unfold pick_z. eapply pspecP_bind.
  { eapply pspecP_bind; [apply pspecP_true_pick|]. intros bs _. apply (pspecP_ret ns _ (fun _ => True)). exact I. }
  intros B _.
  eapply pspecP_bind; [apply (pspecP_sys ns _ _ (fun _ => True)); [gnode_tac| intros; exact I]|]. intros u _.
  eapply pspecP_bind; [apply (pspecP_upd ns _ (fun _ => True)); [intros s'; unfold read_ghost; cbv zeta;
                                                                  destruct (fd_lookup _ _) as [[]|]; reflexivity| exact I]|].
  intros u' _. apply pspecP_ret. reflexivity.
Qed.

Lemma ok_load_P : forall n (g : G) len, pspecP (gz_load_loop gops n g len []) (fun r => r = (set_eof 1 g, [], 0)).
Proof.
  intros n g len. destruct n as [|n]; cbn [gz_load_loop]; gzr; [apply pspecP_unr|].
  unfold c_read. gzr.
  eapply pspecP_bind with (F1 := fun x : (Z * list Z) + Z => x = inl (0, [])).
  - eapply pspecP_bind; [apply ok_sys_read_P|]. intros [r bs] E. injection E as -> ->. apply pspecP_ret. reflexivity.
  - intros x ->. apply pspecP_ret. reflexivity.
Qed.

(** gz_avail on the empty file, no input pending (MUniqR's [ok_avail], with [gs_p] kept). *)
Lemma ok_avail_P : forall g : G, RS g ->
  pspecP (gz_avail gops gfuel g)
    (fun r => (alpha (fst r) = fst (u_avail (alpha g)) /\ snd r = snd (u_avail (alpha g)) /\ RS (fst r)
               /\ s_aout (g_strm (fst r)) = s_aout (g_strm g) /\ g_path (fst r) = g_path g)
              /\ hle (Some g) (Some (fst r))).
Proof.
  intros g HR. pose proof HR as (Ha & Hag & Hz & Hb). unfold gz_avail, u_avail, c_err_ok. gzr.
  change (c_err (alpha g)) with (g_err g). change (c_eof (alpha g)) with (g_eof g).
  destruct ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) eqn:Eerr; cbn [negb].
  2:{ apply pspecP_ret. cbn [fst snd]. split; [|apply hle_refl]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact HR|]. split; reflexivity. }
  destruct (Z.eqb_spec (g_eof g) 0) as [Ee|Ee]; cbn [negb].
  2:{ apply pspecP_ret. cbn [fst snd]. split; [|apply hle_refl]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact HR|]. split; reflexivity. }
  rewrite Ha. cbn [Z.eqb negb]. unfold gz_load.
  eapply pspecP_bind; [apply ok_load_P|]. intros [[g2 got] r] E. injection E as -> -> ->. cbn [Z.eqb].
  apply pspecP_ret. cbn [fst snd]. split; [|hle_tac].
  split; [reflexivity|]. split; [reflexivity|].
  split; [split; [reflexivity|]; split; [reflexivity|]; split; [exact Hz| exact Hb]|].
  split; reflexivity.
Qed.

Lemma ok_lseek_P : forall fd off w, 0 <= w <= 2 -> pspecP (c_lseek gops fd off w) (fun _ => True).
Proof.
  intros fd off w Hw p0. unfold c_lseek. gzr.
  eapply ospecP_bind with (Q1 := fun _ s _ => gs_p s = p0);
    [| intros r; apply ospecP_ret; intros s mo E; exact (conj I E)].
  unfold g_sys_lseek. eapply ospecP_bind; [apply ospecP_get|]. intros s1. apply ospecP_pointwise.
  intros s mo [E1 E]. subst s1.
  apply ospecP_if; intros Hn; [apply ospecP_unr|]. apply negb_false_iff in Hn.
  destruct (seek_ghost s fd off w) as [r e'|e|]; [| | apply ospecP_unr].
  - cbv zeta. apply ospecP_if; intros _; [| apply ospecP_unr].
    eapply ospecP_bind with (Q1 := fun _ s' _ => s' = s);
      [apply ospecP_sys; [gnode_tac| intros s' mo' rsp mo'' evs a [-> _] _ _; reflexivity]|].
    intros v. eapply ospecP_bind with (Q1 := fun _ s' _ => gs_p s' = p0); [apply ospecP_put; intros s' mo' _; exact E|].
    intros u. apply ospecP_ret. intros s' mo' E'. exact E'.
  - apply ospecP_sys; [gnode_tac|]. intros s' mo' rsp mo'' evs a [-> _] _ _. exact E.
Qed.

(** lseek in the thread: the handle and the heap kept. *)
Lemma ok_lseek_h : forall f fd off w, 0 <= w <= 2 -> hspec (fun _ => f) f (c_lseek gops fd off w) (fun _ => True).
Proof.
  intros f fd off w Hw. apply hspec_P. eapply pspecP_mono; [exact (ok_lseek_P fd off w Hw)|]. intros r _. split; [exact I| apply hle_refl].
Qed.

(** lseek(fd, 0, SEEK_SET) on the read fd of an empty file: 0, the model state's [gs_p] kept. *)
Lemma ok_lseek_set0_w : forall s0 fd, fd_rangeb fd = true -> rd_emptyb s0 fd = true ->
  ospecP ns (fun s _ => s = s0) (c_lseek gops fd 0 SEEK_SET) (fun r s _ => r = inl 0 /\ gs_p s = gs_p s0).
Proof.
  intros s0 fd Hr He. eapply ospecP_post.
  - apply ospecP_conj_r; [eapply ok_lseek_set0; eassumption|].
    eapply ospecP_pre; [exact (ok_lseek_P fd 0 SEEK_SET ltac:(whence_tac) (gs_p s0))|]. intros s mo ->. reflexivity.
  - intros r s mo [E1 [_ E2]]. exact (conj E1 E2).
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_look                                                                   *)
(* ------------------------------------------------------------------------- *)

(** A handle with no buffers and no stream state holds at most 3 blocks. *)
(* ------------------------------------------------------------------------- *)
(* gz_look                                                                   *)
(* ------------------------------------------------------------------------- *)

(** A handle with no buffers and no stream state holds at most 3 blocks. *)
Lemma wslots_fresh_len : forall g : G, g_size g = 0 -> s_z (g_strm g) = ZNone -> (length (wslots (Some g)) <= 3)%nat.
Proof.
  intros g E Zz. rewrite (wslots_eq dblocks iblocks g), E, Zz. cbn [Z.eqb map app zblk length].
  destruct (g_msg g) as [[]|]; cbn; lia.
Qed.

(** gz_look's handle after its allocation: its slots are the old ones, [in]'s, [out]'s and the stream's. *)
Lemma wslots_look : forall (g : G) i o inb outb is, g_size g = 0 -> s_z (g_strm g) = ZNone -> g_want g <> 0 ->
  let g' := set_z (ZInf is) (set_src (SrcIn 0) (set_ain 0 (set_size (g_want g)
              (set_out (mkBuf (Some o) outb) (set_in (mkBuf (Some i) inb) g))))) in
  (forall x, In x (map fst (iblk iblocks is) ++ fst (fst o) :: fst (fst i) :: wslots (Some g)) <-> In x (wslots (Some g')))
  /\ length (wslots (Some g')) = length (map fst (iblk iblocks is) ++ fst (fst o) :: fst (fst i) :: wslots (Some g)).
Proof.
  intros g i o inb outb is E Zz Hw g'. unfold g'.
  rewrite !(wslots_eq dblocks iblocks).
  cbn [g_self g_size g_in g_out g_path g_msg g_strm s_z b_ptr set_z set_src set_ain set_size set_out set_in set_strm].
  rewrite E, Zz. replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hw).
  cbn [Z.eqb oblk zblk map app].
  split.
  - intros x. rewrite !in_app_iff. cbn [In]. rewrite !in_app_iff. cbn [In]. tauto.
  - rewrite !length_app. cbn [length]. rewrite !length_app. cbn [length]. lia.
Qed.


(** 1.4: a 'G' read handle's first look resets the inflate state; inflateReset keeps the stream's blocks. *)
Hypothesis IRES_BLK : forall is, iblk iblocks (i_reset is) = iblk iblocks is.

Lemma hle_set_zi : forall (g : G) is is', s_z (g_strm g) = ZInf is -> iblk iblocks is' = iblk iblocks is ->
  hle (Some g) (Some (set_z (ZInf is') g)).
Proof.
  intros g is is' Ez Ei. apply hle_of_same.
  - repeat split. cbn [set_z set_strm g_strm s_z zblk]. rewrite Ez. exact Ei.
  - intros H. exact H.
  - intros H Hs. rewrite Ez in H. discriminate (H Hs).
Qed.

(** gz_look on a read handle with nothing pending (1.4: the 'G' / junk = 0 branch, else auto-detect); [in], [out]
    and the inflate state come from the warm heap. *)
Lemma ok_look_w : forall g : G, RS g -> 0 < g_want g <= 32256 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_look gops gfuel g)
    (fun r => alpha (fst r) = fst (u_look (alpha g)) /\ snd r = snd (u_look (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros g HR Hw. pose proof HR as (Ha & Hag & Hz & Hb). unfold gz_look. gzr.
  eapply (hspec_bind (fun p => Some (fst p))) with
    (F1 := fun p => alpha (fst p) = (if g_size g =? 0 then cs_size (g_want g) (alpha g) else alpha g)
                    /\ snd p = 0 /\ RS (fst p) /\ g_size (fst p) <> 0 /\ g_path (fst p) = g_path g).
  - destruct (Z.eqb_spec (g_size g) 0) as [E|E].
    + (* the allocation, from the warm heap *)
      unfold MUniqW.hspec. apply ospecP_pointwise. intros s0 mo0 ((Wm & N) & Hok & Hzk).
      pose proof (Hzk E) as Zz. cbn [zok] in Zz.
      pose proof (hblk_len dblocks iblocks DB_LEN IB_LEN g) as L10.
      pose proof (wslots_fresh_len g E Zz) as L3.
      set (S := wslots (Some g)) in *.
      eapply ospecP_bind.
      { eapply ospecP_pre; [apply (U_MALLOC_W S s0 (g_want g) Wm); [unfold WARM_L; lia| unfold WARM_N; lia]|].
        intros s mo [-> _]. reflexivity. }
      intros pi. apply ospecP_pointwise. intros s1 mo1 (i & -> & Ni & W1).
      eapply ospecP_bind.
      { eapply ospecP_pre;
          [apply (U_MALLOC_W (fst (fst i) :: S) s1 (g_want g * 2) W1); [cbn [length]; unfold WARM_L; lia| unfold WARM_N; lia]|].
        intros s mo [-> _]. reflexivity. }
      intros po. apply ospecP_pointwise. intros s2 mo2 (o & -> & No & W2). cbv beta iota.
      assert (Hf : forall p n, ospecP ns (fun s _ => s = s2) (g_fresh p n) (fun _ s _ => s = s2)).
      { intros p n. unfold g_fresh. eapply ospecP_bind with (Q1 := fun _ s _ => s = s2);
          [apply ospecP_pick; intros s mo bs E2; exact E2|].
        intros bs. apply ospecP_ret. intros s mo E2. exact E2. }
      eapply ospecP_bind; [eapply ospecP_pre; [apply Hf| intros s mo [-> _]; reflexivity]|]. intros inb.
      eapply ospecP_bind; [apply Hf|]. intros outb. cbv zeta.
      assert (N2 : List.NoDup (fst (fst o) :: fst (fst i) :: S)) by (constructor; [exact No| constructor; [exact Ni| exact N]]).
      eapply ospecP_bind; [apply (U_IINIT_W (fst (fst o) :: fst (fst i) :: S) s2 W2 N2); cbn [length]; lia|].
      intros ri. apply ospecP_pointwise. intros s3 mo3 (is & -> & N3 & W3). cbv beta iota.
      apply ospecP_ret. intros s mo [-> ->].
      split.
      * cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|].
        split; [|split; [cbn; lia| reflexivity]].
        split; [reflexivity|]. split; [exact Hag|]. split; [intros _; exists is; reflexivity|].
        intros Hh. exfalso. destruct (Hb Hh) as (_ & _ & Hs). exact (Hs E).
      * destruct (wslots_look g i o inb outb is E Zz ltac:(lia)) as [Mem Len].
        split; [exact (wh_of dblocks iblocks _ _ s3 W3 N3 Mem Len)|].
        split; [exact Hok|]. cbn [zok fst g_size set_z set_src set_ain set_size set_out set_in set_strm].
        intros E'. exfalso. lia.
    + apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact HR|]. split; [exact E| reflexivity].
  - intros [g1 r1] (A1 & E1 & HR1 & Hs1 & P1). cbn [fst snd] in *. subst r1. cbn [Z.eqb].
    pose proof HR1 as (Ha1 & Hag1 & Hz1 & Hb1).
    assert (Eu : u_look (alpha g)
                 = (if (g_direct g1 =? -1) || (g_junk g1 =? 0) then
                      if g_junk g1 =? 0 then u_avail (alpha g1)
                      else (cs_direct 0 (cs_junk (if g_junk g1 =? -1 then 0 else 1) (cs_how GZIP (alpha g1))), 0)
                    else u_avail (alpha g1))).
    { unfold u_look. cbv zeta. change (c_size (alpha g)) with (g_size g). change (c_want (alpha g)) with (g_want g).
      rewrite <- A1. reflexivity. }
    rewrite Eu.
    destruct ((g_direct g1 =? -1) || (g_junk g1 =? 0)) eqn:Eg; cbv iota.
    + destruct (Z.eqb_spec (g_junk g1) 0) as [Ej|Ej]; cbv iota.
      * (* junk = 0: wait for input; the empty file ends the wait *)
        rewrite Ha1. cbn [andb Z.eqb].
        eapply (hspec_bind (fun x => Some (fst (fst x)))) with
          (F1 := fun x => snd x = true /\ alpha (fst (fst x)) = fst (u_avail (alpha g1))
                          /\ snd (fst x) = snd (u_avail (alpha g1)) /\ RS (fst (fst x))
                          /\ g_path (fst (fst x)) = g_path g).
        -- eapply (hspec_bind (fun p => Some (fst p))); [apply hspec_P; exact (ok_avail_P g1 HR1)|].
           intros [ga ra] (Aa & Ra & HRa & _ & Pa). cbn [fst snd] in *.
           pose proof HRa as (Haa & _). pose proof (u_avail_r (alpha g1)) as Hr.
           destruct (Z.eqb_spec ra (-1)) as [Er|Er].
           ++ apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [reflexivity|]. split; [exact Aa|].
              split; [congruence|]. split; [exact HRa| congruence].
           ++ rewrite Haa. cbn [Z.eqb]. apply hspec_ret; [| apply hle_refl]. cbn [fst snd].
              split; [reflexivity|]. split; [exact Aa|]. split; [lia|]. split; [exact HRa| congruence].
        -- intros [[g2 r2] st] (Est & A2 & R2 & HR2 & P2). cbn [fst snd] in *. subst st.
           apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact A2|]. split; [exact R2|].
           split; [exact HR2| exact P2].
      * (* a 'G' handle (direct -1, junk <> 0): to gzip at once, the inflate state reset *)
        replace ((g_junk g1 =? 0) && (s_ain (g_strm g1) =? 0)) with false
          by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; exact Ej).
        cbv iota.
        eapply (hspec_bind (fun x => Some (fst (fst x)))) with (F1 := fun x => x = (g1, 0, false));
          [apply hspec_ret; [reflexivity| apply hle_refl]|].
        intros x ->. cbv iota.
        destruct (Hz1 Hs1) as [is Ei]. rewrite Ei.
        apply hspec_ret.
        { cbn [fst snd].
          split; [reflexivity|]. split; [reflexivity|].
          split; [|exact P1].
          split; [exact Ha1|]. split; [exact Hag1|]. split; [intros _; eexists; reflexivity| exact Hb1]. }
        cbn [fst]. eapply MUniqW.hle_trans; [exact (hle_set_zi g1 is (i_reset is) Ei (IRES_BLK is))| hle_tac].
    + (* auto-detect: the read finds the end, [how] stays LOOK *)
      eapply (hspec_bind (fun p => Some (fst p))); [apply hspec_P; exact (ok_avail_P g1 HR1)|].
      intros [ga ra] (Aa & Ra & HRa & _ & Pa). cbn [fst snd] in *.
      pose proof HRa as (Haa & _). pose proof (u_avail_r (alpha g1)) as Hr.
      destruct (Z.eqb_spec ra (-1)) as [Er|Er].
      * apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact Aa|]. split; [congruence|].
        split; [exact HRa| congruence].
      * rewrite Haa. cbn [Z.eqb orb]. apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact Aa|].
        split; [lia|]. split; [exact HRa| congruence].
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_error, gz_decomp, gz_fetch                                             *)
(* ------------------------------------------------------------------------- *)

(** A state-free fact joins a thread's facts. *)
Lemma hspec_pconj : forall {A} (HD : A -> option G) f (m : Monad.M GSt A) (F Fh : A -> Prop),
  pspec ns m F -> hspec HD f m Fh -> hspec HD f m (fun a => F a /\ Fh a).
Proof.
  intros A HD f m F Fh HP [H1 H2]. split; [| exact H2].
  intros s mo tr a s' mo' HW Hp. destruct (H1 s mo tr a s' mo' HW Hp) as [Ha HW'].
  split; [split; [exact (HP s mo tr a s' mo' I Hp)| exact Ha]| exact HW'].
Qed.

(** What gz_error keeps on every path, whatever its allocation answers. *)
Lemma ok_error_keep : forall (g : G) e msg,
  pspec ns (gz_error gops g e msg)
    (fun g' => g_strm g' = g_strm g /\ g_again g' = g_again g /\ g_x g' = g_x g /\ g_out g' = g_out g
               /\ g_size g' = g_size g /\ g_path g' = g_path g).
Proof.
  intros g e msg. unfold gz_error. gzr.
  eapply pspec_bind with (F1 := fun g1 => g_strm g1 = g_strm g /\ g_again g1 = g_again g /\ g_x g1 = g_x g
                                          /\ g_out g1 = g_out g /\ g_size g1 = g_size g /\ g_path g1 = g_path g).
  - destruct (g_msg g) as [[p bs]|].
    + eapply pspec_bind; [apply pspec_true|]. intros u _. apply pspec_ret. repeat split; reflexivity.
    + apply pspec_ret. repeat split; reflexivity.
  - intros g1 (S1 & G1 & X1 & O1 & Z1 & P1). cbv zeta. destruct msg as [m|].
    + destruct (e =? Z_MEM_ERROR).
      * apply pspec_ret. cbn [g_strm g_again g_x g_out g_size g_path set_err set_msg]. repeat split; assumption.
      * eapply pspec_bind; [apply pspec_true|]. intros [q|] _; apply pspec_ret;
          cbn [g_strm g_again g_x g_out g_size g_path set_err set_msg]; repeat split; assumption.
    + apply pspec_ret. cbn [g_strm g_again g_x g_out g_size g_path set_err set_msg]. repeat split; assumption.
Qed.

(** gz_error in the thread, with what it keeps. *)
Lemma ok_error_hk : forall f (g : G) e msg, hle f (Some g) ->
  (forall m, msg = Some m -> 1 <= zlen (snd (g_path g)) + zlen m + 3 <= WARM_N) ->
  hspec (fun g' => Some g') f (gz_error gops g e msg)
    (fun g' => alpha g' = u_error e (alpha g) /\ g_strm g' = g_strm g /\ g_again g' = g_again g
               /\ g_x g' = g_x g /\ g_out g' = g_out g /\ g_size g' = g_size g /\ g_path g' = g_path g).
Proof.
  intros f g e msg L Hm.
  eapply hspec_mono; [apply hspec_pconj; [apply ok_error_keep| exact (ok_error_hl f g e msg L Hm)]|].
  intros g' ((S & G' & X & O & Z & P) & A & _). repeat split; assumption.
Qed.

Lemma msg_bound_w : forall (g : G) (m : list Z), zlen (snd (g_path g)) < 32 -> zlen m < 64 ->
  1 <= zlen (snd (g_path g)) + zlen m + 3 <= WARM_N.
Proof. intros g m H1 H2. unfold zlen in *. unfold WARM_N. lia. Qed.

(** gz_decomp's loop at the end of input (MUniqR's [ok_decomp_loop], threaded). *)
Lemma ok_decomp_loop_w : forall n (g : G) user acc had, RS g -> zlen (snd (g_path g)) < 32 ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gz_decomp_loop gops gfuel n g user acc had Z_OK)
    (fun r => alpha (fst (fst r)) = (let '(a1, r1) := u_avail (alpha g) in
                                      if r1 =? -1 then a1 else u_error Z_BUF_ERROR a1)
              /\ snd (fst r) = acc
              /\ snd r = (if c_err_ok (alpha g) then Z_OK else c_err (alpha g))
              /\ RS (fst (fst r)) /\ s_aout (g_strm (fst (fst r))) = s_aout (g_strm g)
              /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros n g user acc had HR Hp. pose proof HR as (Ha & Hag & Hz & Hb).
  destruct n as [|n]; cbn [gz_decomp_loop]; gzr; [apply hspec_unr|].
  rewrite Ha. cbn [Z.eqb].
  eapply (hspec_bind (fun p => Some (fst p))); [apply hspec_P; exact (ok_avail_P g HR)|].
  intros [g1 r1] (A1 & R1 & HR1 & O1 & P1). cbn [fst snd] in *.
  pose proof HR1 as (Ha1 & Hag1 & _). pose proof (u_avail_r (alpha g)) as Hr.
  unfold u_avail in A1, R1 |- *. unfold c_err_ok in *. change (c_err (alpha g)) with (g_err g) in *.
  destruct ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) eqn:Eerr; cbn [negb fst snd] in A1, R1 |- *.
  - (* the read found the end: "unexpected end of file" *)
    subst r1. cbn [Z.eqb]. rewrite Ha1, Hag1. cbn [Z.eqb].
    eapply (hspec_bind (fun g' => Some g')); [apply ok_error_hk; [apply hle_refl|]|].
    { intros m E. injection E as <-. rewrite P1. apply msg_bound_w; [exact Hp| reflexivity]. }
    intros g' (A' & S' & G' & X' & O' & Z' & P'). apply hspec_ret; [| apply hle_refl]. cbn [fst snd].
    split; [rewrite A', A1; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [rewrite S'; exact O1| congruence]].
    split; [rewrite S'; exact Ha1|]. split; [rewrite G'; exact Hag1|].
    pose proof HR1 as (_ & _ & Hz1 & Hb1).
    split; [rewrite Z', S'; exact Hz1|]. unfold BI in *. rewrite X', O', Z'. exact Hb1.
  - (* a serious error: gz_avail refused *)
    subst r1. cbn [Z.eqb]. apply hspec_ret; [| apply hle_refl]. cbn [fst snd].
    split; [exact A1|]. split; [reflexivity|]. split; [change (g_err g1) with (c_err (alpha g1)); rewrite A1; reflexivity|].
    split; [exact HR1|]. split; [exact O1| exact P1].
Qed.

(** gz_decomp (MUniqR's [ok_decomp], threaded). *)
Lemma ok_decomp_w : forall (g : G) user, RS g -> zlen (snd (g_path g)) < 32 -> c_err (alpha g) <> Z_STREAM_END ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gz_decomp gops gfuel g user)
    (fun r => alpha (fst (fst r)) = fst (u_decomp (alpha g)) /\ snd r = snd (u_decomp (alpha g))
              /\ RS (fst (fst r)) /\ snd (fst r) = [] /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros g user HR Hp He. unfold gz_decomp. gzr.
  eapply (hspec_bind (fun x => Some (fst (fst x)))); [exact (ok_decomp_loop_w gfuel g user [] (s_aout (g_strm g)) HR Hp)|].
  intros [[g1 acc] rc] (A1 & Eacc & Erc & HR1 & O1 & P1). cbn [fst snd] in *. subst acc rc. cbv zeta.
  rewrite O1, Z.sub_diag.
  pose proof HR1 as (Ha1 & Hag1 & Hz1 & Hb1).
  assert (Hrc : ((if c_err_ok (alpha g) then Z_OK else c_err (alpha g)) =? Z_STREAM_END) = false).
  { apply Z.eqb_neq. destruct (c_err_ok (alpha g)); [unfold Z_OK, Z_STREAM_END; lia| exact He]. }
  rewrite Hrc.
  unfold u_decomp. unfold u_avail in A1 |- *.
  destruct (c_err_ok (alpha g)) eqn:Eok; cbn [negb fst snd] in A1 |- *.
  - change (Z_OK =? Z_OK) with true. cbn [Z.eqb].
    destruct user; (apply hspec_ret; [| hle_tac]); cbn [fst snd].
    + split; [cbn [Z.eqb] in A1; transitivity (cs_have 0 (alpha g1)); [reflexivity| rewrite A1; reflexivity]|]. split; [reflexivity|].
      split; [|split; [reflexivity| exact P1]].
      split; [exact Ha1|]. split; [exact Hag1|]. split; [exact Hz1|]. intros H. exfalso. apply H. reflexivity.
    + split; [cbn [Z.eqb] in A1; transitivity (cs_have 0 (alpha g1)); [reflexivity| rewrite A1; reflexivity]|]. split; [reflexivity|].
      split; [|split; [reflexivity| exact P1]].
      split; [exact Ha1|]. split; [exact Hag1|]. split; [exact Hz1|]. intros H. exfalso. apply H. reflexivity.
  - replace (c_err (alpha g) =? Z_OK) with false.
    2:{ symmetry. apply Z.eqb_neq. intros E. unfold c_err_ok in Eok. rewrite E in Eok. discriminate Eok. }
    destruct user; (apply hspec_ret; [| hle_tac]); cbn [fst snd].
    + split; [cbn [Z.eqb] in A1; transitivity (cs_have 0 (alpha g1)); [reflexivity| rewrite A1; reflexivity]|]. split; [reflexivity|].
      split; [|split; [reflexivity| exact P1]].
      split; [exact Ha1|]. split; [exact Hag1|]. split; [exact Hz1|]. intros H. exfalso. apply H. reflexivity.
    + split; [cbn [Z.eqb] in A1; transitivity (cs_have 0 (alpha g1)); [reflexivity| rewrite A1; reflexivity]|]. split; [reflexivity|].
      split; [|split; [reflexivity| exact P1]].
      split; [exact Ha1|]. split; [exact Hag1|]. split; [exact Hz1|]. intros H. exfalso. apply H. reflexivity.
Qed.

(** gz_fetch's GZIP round: decompress into [out] from its start. *)
Lemma ok_fetch_gzip_w : forall (g : G), RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gz_decomp gops gfuel (set_nout 0 (set_aout (g_size g * 2) g)) false)
    (fun r => alpha (fst (fst r)) = fst (u_decomp (alpha g)) /\ snd r = snd (u_decomp (alpha g))
              /\ RS (fst (fst r)) /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros g HR HC Hp. destruct HC as (_ & _ & He & _).
  eapply hspec_hle; [| eapply hspec_mono;
    [apply (ok_decomp_w (set_nout 0 (set_aout (g_size g * 2) g)) false); [exact HR| exact Hp| exact He]|]].
  - hle_tac.
  - intros r (A & R & H & _ & P). split; [exact A|]. split; [exact R|]. split; [exact H| exact P].
Qed.

(** gz_fetch's loop at GZIP: one decompress round, which ends at the end of input. *)
Lemma ok_fetch_loop_gzip_w : forall n (g : G), RS g -> RC (alpha g) -> g_how g = GZIP -> zlen (snd (g_path g)) < 32 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_fetch_loop gops gfuel n g)
    (fun r => alpha (fst r) = fst (u_decomp (alpha g)) /\ snd r = snd (u_decomp (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR HC Hg Hp. destruct n as [|n]; cbn [gz_fetch_loop]; gzr; [apply hspec_unr|].
  rewrite Hg. unfold LOOK, COPY, GZIP. cbn [Z.eqb].
  pose proof (u_decomp_end (alpha g)) as (D1 & D2 & D3).
  eapply (hspec_bind (fun x => Some (fst (fst x)))) with
    (F1 := fun x => alpha (fst (fst x)) = fst (u_decomp (alpha g)) /\ snd (fst x) = snd (u_decomp (alpha g))
                    /\ RS (fst (fst x)) /\ g_path (fst (fst x)) = g_path g /\ snd x = (snd (fst x) =? -1)).
  - eapply (hspec_bind (fun x => Some (fst (fst x)))); [apply (ok_fetch_gzip_w g HR HC Hp)|].
    intros [[gb outb] rb] (Ab & Rb & HRb & Pb). cbn [fst snd] in *.
    destruct (Z.eqb_spec rb (-1)) as [Erb|Erb]; (apply hspec_ret; [| hle_tac]); cbn [fst snd]; (split; [exact Ab|]).
    + split; [congruence|]. split; [exact HRb|]. split; [exact Pb|]. reflexivity.
    + split; [lia|]. split; [exact HRb|]. split; [exact Pb|]. reflexivity.
  - intros [[gb rb] done] (Ab & Rb & HRb & Pb & Ed). cbn [fst snd] in *. subst done.
    destruct (Z.eqb_spec rb (-1)) as [Erb|Erb]; cbv iota.
    + apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact Ab|]. split; [exact Rb|].
      split; [exact HRb| exact Pb].
    + pose proof HRb as (Hab & _).
      change (x_have (g_x gb)) with (c_have (alpha gb)). change (g_eof gb) with (c_eof (alpha gb)).
      rewrite Ab, D1, Hab. cbn [Z.eqb negb andb orb].
      replace (c_eof (fst (u_decomp (alpha g))) =? 0) with false by (symmetry; apply Z.eqb_neq; apply D2; lia).
      cbn [andb orb]. apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact Ab|]. split; [lia|].
      split; [exact HRb| exact Pb].
Qed.

(** gz_fetch's loop (1.4), no serious error, nothing pending, [how] LOOK or GZIP. *)
Lemma ok_fetch_loop_w : forall n (g : G), RS g -> RC (alpha g) -> c_err_ok (alpha g) = true ->
  zlen (snd (g_path g)) < 32 -> g_want g <= 32256 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_fetch_loop gops gfuel n g)
    (fun r => alpha (fst r) = fst (u_fetch (alpha g)) /\ snd r = snd (u_fetch (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR HC Hok Hp Hw'. pose proof HC as (Hw & Hh & He & Hv & Hs & Hpl).
  change (c_want (alpha g)) with (g_want g) in Hw.
  assert (Eu : u_fetch (alpha g)
               = (if c_how (alpha g) =? LOOK then
                    let '(a1, r1) := u_look (alpha g) in
                    if r1 =? -1 then (a1, -1)
                    else if c_how a1 =? LOOK then (a1, 0)
                    else if negb (c_have a1 =? 0) || negb (c_eof a1 =? 0) then (a1, 0)
                    else u_decomp a1
                  else u_decomp (alpha g))).
  { unfold u_fetch. rewrite Hok. cbn [negb].
    destruct Hh as [E|[E _]]; rewrite E; reflexivity. }
  rewrite Eu. change (c_how (alpha g)) with (g_how g) in *.
  destruct Hh as [Hl|[Hg Hsz]].
  2:{ (* GZIP *)
      replace (g_how g =? LOOK) with false by (rewrite Hg; reflexivity). cbv iota.
      exact (ok_fetch_loop_gzip_w n g HR HC Hg Hp). }
  (* LOOK *)
  rewrite Hl, Z.eqb_refl. cbv iota.
  destruct n as [|n]; cbn [gz_fetch_loop]; gzr; [apply hspec_unr|].
  rewrite Hl, Z.eqb_refl. cbv iota.
  eapply (hspec_bind (fun x => Some (fst (fst x)))) with
    (F1 := fun x => RS (fst (fst x)) /\ g_path (fst (fst x)) = g_path g /\ alpha (fst (fst x)) = fst (u_look (alpha g))
                    /\ snd (fst x) = snd (u_look (alpha g))
                    /\ (snd x = true <-> (snd (u_look (alpha g)) = -1 \/ c_how (fst (u_look (alpha g))) = LOOK))).
  - eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_look_w g HR ltac:(lia))|].
    intros [ga ra] (Aa & Ra & HRa & Pa). cbn [fst snd] in *.
    destruct (Z.eqb_spec ra (-1)) as [Er|Er].
    + apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact HRa|]. split; [exact Pa|].
      split; [exact Aa|]. split; [congruence|].
      split; [intros _; left; congruence| intros _; reflexivity].
    + change (g_how ga) with (c_how (alpha ga)). rewrite Aa.
      pose proof (u_look_r (alpha g)) as Hr.
      destruct (Z.eqb_spec (c_how (fst (u_look (alpha g)))) LOOK) as [Eh|Eh]; (apply hspec_ret; [| apply hle_refl]);
        cbn [fst snd].
      * split; [exact HRa|]. split; [exact Pa|]. split; [exact Aa|]. split; [lia|].
        split; [intros _; right; exact Eh| intros _; reflexivity].
      * split; [exact HRa|]. split; [exact Pa|]. split; [exact Aa|]. split; [lia|].
        split; [intros H; discriminate H| intros [H|H]; [congruence| contradiction]].
  - intros [[g1 r1] done] (HR1 & P1 & A1 & R1 & Hd). cbn [fst snd] in *.
    pose proof (u_look_how (alpha g) Hl) as Hlh.
    pose proof (u_look_rc (alpha g) HC) as HC1.
    pose proof (u_look_r (alpha g)) as Hr.
    destruct (u_look (alpha g)) as [a1 ra] eqn:Elk. cbn [fst snd] in *. subst r1.
    destruct (Z.eqb_spec ra (-1)) as [Er|Er].
    + assert (done = true) by (apply Hd; left; exact Er). subst done. apply hspec_ret; [| apply hle_refl].
      cbn [fst snd]. split; [exact A1|]. split; [exact Er|]. split; [exact HR1| exact P1].
    + destruct (Z.eqb_spec (c_how a1) LOOK) as [Eh|Eh].
      * assert (done = true) by (apply Hd; right; exact Eh). subst done. apply hspec_ret; [| apply hle_refl].
        cbn [fst snd]. split; [exact A1|]. split; [lia|]. split; [exact HR1| exact P1].
      * assert (done = false) by (destruct done; [exfalso; destruct (proj1 Hd eq_refl) as [H|H]; contradiction
                                                 | reflexivity]).
        subst done. cbv iota.
        destruct Hlh as [Hlh|(Hgz & _ & Heof)]; [contradiction|].
        pose proof HR1 as (Ha1 & _).
        change (x_have (g_x g1)) with (c_have (alpha g1)). change (g_eof g1) with (c_eof (alpha g1)).
        rewrite A1, Ha1. cbn [Z.eqb negb orb].
        destruct (Z.eqb_spec (c_have a1) 0) as [Ev|Ev]; cbn [negb andb orb].
        2:{ apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact A1|]. split; [lia|].
            split; [exact HR1| exact P1]. }
        destruct (Z.eqb_spec (c_eof a1) 0) as [Ee|Ee]; cbn [negb andb orb].
        2:{ apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact A1|]. split; [lia|].
            split; [exact HR1| exact P1]. }
        (* the next round decompresses *)
        assert (Hg1 : g_how g1 = GZIP) by (change (g_how g1) with (c_how (alpha g1)); rewrite A1; exact Hgz).
        eapply hspec_mono;
          [apply (ok_fetch_loop_gzip_w n g1 HR1); [rewrite A1; exact HC1| exact Hg1| rewrite P1; exact Hpl]|].
        intros r (Ar & Rr & HRr & Pr). rewrite A1 in Ar, Rr. split; [exact Ar|]. split; [exact Rr|].
        split; [exact HRr| congruence].
Qed.

(** gz_fetch (1.4, [again] 0): refused after a serious error, else its loop. *)
Lemma ok_fetch_w : forall (g : G), RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 -> g_want g <= 32256 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_fetch gops gfuel g)
    (fun r => alpha (fst r) = fst (u_fetch (alpha g)) /\ snd r = snd (u_fetch (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros g HR HC Hp Hw'. pose proof HR as (Ha & Hag & _). unfold gz_fetch. gzr. rewrite Hag. cbn [Z.eqb].
  rewrite andb_true_r.
  change ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) with (c_err_ok (alpha g)).
  destruct (c_err_ok (alpha g)) eqn:Eok; cbn [negb].
  - exact (ok_fetch_loop_w gfuel g HR HC Eok Hp Hw').
  - apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. unfold u_fetch. rewrite Eok. cbn [negb fst snd].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HR| reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_skip                                                                   *)
(* ------------------------------------------------------------------------- *)

(** gz_skip's and gz_read's end check (MUniqR's [ok_eofchk], threaded). *)
Lemma ok_eofchk_w : forall g : G, RS g -> zlen (snd (g_path g)) < 32 ->
  hspec (fun g' => Some g') (Some g)
    (if (g_how g =? GZIP) && (g_err g =? Z_OK) then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)
     else gret gops g)
    (fun g' => alpha g' = u_eofchk (alpha g) /\ RS g' /\ g_path g' = g_path g).
Proof.
  intros g HR Hp. pose proof HR as (Ha & Hag & Hz & Hb). unfold u_eofchk. gzr.
  change (c_how (alpha g)) with (g_how g). change (c_err (alpha g)) with (g_err g).
  destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)).
  - eapply hspec_mono; [apply ok_error_hk; [apply hle_refl|]|].
    { intros m E. injection E as <-. apply msg_bound_w; [exact Hp| reflexivity]. }
    intros g' (A' & S' & G' & X' & O' & Z' & P'). split; [exact A'|]. split; [|exact P'].
    split; [rewrite S'; exact Ha|]. split; [rewrite G'; exact Hag|]. split; [rewrite Z', S'; exact Hz|].
    unfold BI in *. rewrite X', O', Z'. exact Hb.
  - apply hspec_ret; [| apply hle_refl]. split; [reflexivity|]. split; [exact HR| reflexivity].
Qed.

(** gz_skip's round at the end (nothing in [out], end set). *)
Lemma ok_skip_at_end_w : forall n (g : G), RS g -> x_have (g_x g) = 0 -> g_eof g <> 0 -> zlen (snd (g_path g)) < 32 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_skip_loop gops gfuel n g)
    (fun r => alpha (fst r) = u_skip_eof (alpha g) /\ snd r = 0 /\ RS (fst r) /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR Hv Ee Hp. pose proof HR as (Ha & _).
  destruct n as [|n]; cbn [gz_skip_loop]; gzr; [apply hspec_unr|].
  rewrite Hv, Z.eqb_refl. cbn [negb]. replace (g_eof g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ee).
  rewrite Ha, Z.eqb_refl. cbn [negb andb].
  eapply (hspec_bind (fun x => Some (fst (fst x)))) with
    (F1 := fun x => alpha (fst (fst x)) = u_skip_eof (alpha g) /\ snd (fst x) = 0 /\ snd x = true
                    /\ RS (fst (fst x)) /\ g_path (fst (fst x)) = g_path g).
  - eapply (hspec_bind (fun g' => Some g')); [apply (ok_eofchk_w g HR Hp)|]. intros g' (A' & HR' & P').
    apply hspec_ret; [| hle_tac]. cbn [fst snd].
    split; [unfold u_skip_eof; rewrite <- A'; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact HR'| exact P'].
  - intros [[g2 r2] st] (A2 & R2 & S2 & HR2 & P2). cbn [fst snd] in *. subst st r2. cbv iota.
    apply hspec_ret; [| apply hle_refl].
    cbn [fst snd]. split; [exact A2|]. split; [reflexivity|]. split; [exact HR2| exact P2].
Qed.

(** gz_skip with nothing in [out] and a skip pending: its end, at once or after one fetch. *)
Lemma ok_skip_end_w : forall n (g : G), RS g -> RC (alpha g) -> x_have (g_x g) = 0 -> g_skip g <> 0 ->
  zlen (snd (g_path g)) < 32 -> g_want g <= 32256 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_skip_loop gops gfuel n g)
    (fun r => alpha (fst r) = fst (u_skip_end (alpha g)) /\ snd r = snd (u_skip_end (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR HC Hv Hs Hp Hw'. pose proof HR as (Ha & Hag & Hz & Hb).
  unfold u_skip_end. change (c_eof (alpha g)) with (g_eof g).
  destruct (Z.eqb_spec (g_eof g) 0) as [Ee|Ee]; cbn [negb].
  2:{ eapply hspec_mono; [exact (ok_skip_at_end_w n g HR Hv Ee Hp)|]. intros r (A & R & H & P). cbn [fst snd].
      split; [exact A|]. split; [exact R|]. split; [exact H| exact P]. }
  destruct n as [|n]; cbn [gz_skip_loop]; gzr; [apply hspec_unr|].
  rewrite Hv, Z.eqb_refl. cbn [negb]. rewrite Ee. cbn [Z.eqb negb andb].
  eapply (hspec_bind (fun x => Some (fst (fst x)))) with
    (F1 := fun x => alpha (fst (fst x)) = fst (u_fetch (alpha g))
                    /\ snd (fst x) = (if (snd (u_fetch (alpha g)) =? -1) && (c_have (fst (u_fetch (alpha g))) =? 0)
                                      then -1 else 0)
                    /\ snd x = (snd (u_fetch (alpha g)) =? -1) && (c_have (fst (u_fetch (alpha g))) =? 0)
                    /\ RS (fst (fst x)) /\ g_path (fst (fst x)) = g_path g).
  + eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_fetch_w g HR HC Hp Hw')|].
    intros [ga ra] (Aa & Ra & HRa & Pa). cbn [fst snd] in *.
    change (x_have (g_x ga)) with (c_have (alpha ga)). rewrite Aa, <- Ra.
    destruct ((ra =? -1) && (c_have (fst (u_fetch (alpha g))) =? 0)); (apply hspec_ret; [| apply hle_refl]);
      cbn [fst snd]; (split; [exact Aa|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [exact HRa| exact Pa]).
  + intros [[g1 r1] st] (A1 & R1 & S1 & HR1 & P1). cbn [fst snd] in *. subst r1 st.
    pose proof (u_fetch_end (alpha g) Hv) as (F1 & F2). pose proof (u_fetch_r (alpha g)) as Fr.
    pose proof (u_fetch_keep (alpha g)) as (_ & _ & K3 & K4 & _).
    destruct (u_fetch (alpha g)) as [a2 r2] eqn:Ef. cbn [fst snd] in *.
    rewrite F1. destruct (Z.eqb_spec r2 (-1)) as [Er|Er]; cbn [andb Z.eqb]; cbv iota.
    * apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact A1|]. split; [reflexivity|].
      split; [exact HR1| exact P1].
    * (* the next round is at the end *)
      assert (Hs1 : g_skip g1 <> 0) by (change (g_skip g1) with (c_skip (alpha g1)); rewrite A1, K3; exact Hs).
      replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs1). cbv iota.
      assert (Hv1 : x_have (g_x g1) = 0) by (change (x_have (g_x g1)) with (c_have (alpha g1)); rewrite A1; exact F1).
      assert (Ee1 : g_eof g1 <> 0) by (change (g_eof g1) with (c_eof (alpha g1)); rewrite A1; apply F2; lia).
      eapply hspec_mono; [apply (ok_skip_at_end_w n g1 HR1 Hv1 Ee1); rewrite P1; exact Hp|].
      intros r (A & R & H & P). cbn [fst snd]. rewrite A1 in A. split; [exact A|]. split; [exact R|].
      split; [exact H| congruence].
Qed.

(** gz_skip (skip > 0): what is in [out] first, then its end. *)
Lemma ok_skip_loop_w : forall n (g : G), RS g -> RC (alpha g) -> g_skip g <> 0 -> zlen (snd (g_path g)) < 32 ->
  g_want g <= 32256 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_skip_loop gops gfuel n g)
    (fun r => alpha (fst r) = fst (u_skip (alpha g)) /\ snd r = snd (u_skip (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros n g HR HC Hs Hp Hw'. pose proof HC as (Hw & Hh & He & Hv & Hsk & Hpl).
  unfold u_skip. change (c_have (alpha g)) with (x_have (g_x g)).
  destruct (Z.eqb_spec (x_have (g_x g)) 0) as [Ev|Ev].
  - exact (ok_skip_end_w n g HR HC Ev Hs Hp Hw').
  - destruct n as [|n]; cbn [gz_skip_loop]; gzr; [apply hspec_unr|].
    replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ev). cbn [negb].
    eapply (hspec_bind (fun x => Some (fst (fst x)))) with (F1 := fun x => x = (gz_skip_have g, 0, false));
      [apply hspec_ret; [reflexivity| hle_tac]|].
    intros x ->. cbv iota zeta.
    assert (A1 : alpha (gz_skip_have g) = u_skip_have (alpha g)) by reflexivity.
    assert (HR1 : RS (gz_skip_have g)) by (apply rs_skip_have; [exact HR| exact Hv| exact Hsk]).
    assert (HC1 : RC (alpha (gz_skip_have g))) by (rewrite A1; apply u_skip_have_rc; exact HC).
    change (g_skip (gz_skip_have g)) with (c_skip (alpha (gz_skip_have g))). rewrite A1.
    destruct (Z.eqb_spec (c_skip (u_skip_have (alpha g))) 0) as [Es|Es].
    + apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact A1|]. split; [reflexivity|].
      split; [exact HR1| reflexivity].
    + rewrite <- A1.
      assert (Hv1 : x_have (g_x (gz_skip_have g)) = 0).
      { change (x_have (g_x (gz_skip_have g))) with (c_have (alpha (gz_skip_have g))). rewrite A1.
        apply u_skip_have_end; [exact Hv| exact Hsk| exact Es]. }
      assert (Hs1 : g_skip (gz_skip_have g) <> 0).
      { change (g_skip (gz_skip_have g)) with (c_skip (alpha (gz_skip_have g))). rewrite A1. exact Es. }
      eapply hspec_mono; [apply (ok_skip_end_w n (gz_skip_have g) HR1 HC1 Hv1 Hs1 Hp Hw')|].
      intros r (A & R & H & P). split; [exact A|]. split; [exact R|]. split; [exact H| exact P].
Qed.

Lemma ok_skip_pending_w : forall g : G, RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 -> g_want g <= 32256 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_skip_pending gops gfuel g)
    (fun r => alpha (fst r) = fst (u_skipp (alpha g)) /\ snd r = snd (u_skipp (alpha g)) /\ RS (fst r)
              /\ g_path (fst r) = g_path g).
Proof.
  intros g HR HC Hp Hw'. unfold gz_skip_pending, u_skipp. change (c_skip (alpha g)) with (g_skip g).
  destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; cbn [negb].
  - apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact HR| reflexivity].
  - unfold gz_skip. exact (ok_skip_loop_w gfuel g HR HC E Hp Hw').
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_read                                                                   *)
(* ------------------------------------------------------------------------- *)

(** gz_read's loop at the end (nothing in [out], end set): its end check. *)
Lemma ok_read_at_end_w : forall n (g : G) len acc, RS g -> x_have (g_x g) = 0 -> g_eof g <> 0 ->
  zlen (snd (g_path g)) < 32 ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gz_read_loop gops gfuel n g len acc)
    (fun r => alpha (fst (fst r)) = u_eofchk (alpha g) /\ snd (fst r) = acc /\ snd r = len /\ RS (fst (fst r))
              /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros n g len acc HR Hv Ee Hp. pose proof HR as (Ha & _).
  destruct n as [|n]; cbn [gz_read_loop]; gzr; [apply hspec_unr|]. cbv zeta.
  rewrite Hv, Z.eqb_refl. cbn [negb]. replace (g_eof g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ee).
  rewrite Ha, Z.eqb_refl. cbn [negb andb].
  eapply (hspec_bind (fun g' => Some g')); [apply (ok_eofchk_w g HR Hp)|]. intros g' (A' & HR' & P').
  apply hspec_ret; [| apply hle_refl]. cbn [fst snd].
  split; [exact A'|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HR'| exact P'].
Qed.

(** gz_read's loop with nothing in [out]: its end, at once or after one fill. *)
Lemma ok_rend_w : forall n (g : G) len acc, RS g -> RC (alpha g) -> x_have (g_x g) = 0 -> 0 < len < 2 ^ 31 ->
  zlen (snd (g_path g)) < 32 -> g_want g <= 32256 ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gz_read_loop gops gfuel n g len acc)
    (fun r => alpha (fst (fst r)) = u_rend (alpha g) len /\ snd (fst r) = acc /\ snd r = len /\ RS (fst (fst r))
              /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros n g len acc HR HC Hv Hl Hp Hw'. pose proof HR as (Ha & Hag & Hz & Hb). pose proof HC as (Hw & Hh & He & _).
  unfold u_rend. change (c_eof (alpha g)) with (g_eof g).
  destruct (Z.eqb_spec (g_eof g) 0) as [Ee|Ee]; cbn [negb].
  2:{ exact (ok_read_at_end_w n g len acc HR Hv Ee Hp). }
  destruct n as [|n]; cbn [gz_read_loop]; gzr; [apply hspec_unr|]. cbv zeta.
  rewrite Hv, Z.eqb_refl. cbn [negb]. rewrite Ee. cbn [Z.eqb negb andb].
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  unfold u_rfill. change (c_how (alpha g)) with (g_how g). change (c_size (alpha g)) with (g_size g).
  destruct ((g_how g =? LOOK) || (len <? g_size g * 2)) eqn:Ec.
  - (* a fetch *)
    eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_fetch_w g HR HC Hp Hw')|].
    intros [g1 r1] (A1 & R1 & HR1 & P1). cbn [fst snd] in *.
    pose proof (u_fetch_end (alpha g) Hv) as (F1 & F2). pose proof (u_fetch_r (alpha g)) as Fr.
    destruct (u_fetch (alpha g)) as [a2 r2] eqn:Ef. cbn [fst snd] in *. subst r1.
    assert (Hv1 : x_have (g_x g1) = 0) by (change (x_have (g_x g1)) with (c_have (alpha g1)); rewrite A1; exact F1).
    rewrite Hv1, Z.eqb_refl, andb_true_r.
    destruct (Z.eqb_spec r2 (-1)) as [Er|Er].
    + apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact A1|]. split; [reflexivity|].
      split; [reflexivity|]. split; [exact HR1| exact P1].
    + assert (Ee1 : g_eof g1 <> 0) by (change (g_eof g1) with (c_eof (alpha g1)); rewrite A1; apply F2; lia).
      eapply hspec_mono; [apply (ok_read_at_end_w n g1 len acc HR1 Hv1 Ee1); rewrite P1; exact Hp|].
      intros r (A & R & L & H & P). rewrite A1 in A. split; [exact A|]. split; [exact R|]. split; [exact L|].
      split; [exact H| congruence].
  - (* a large read at GZIP: decompress into the caller's buffer, which ends like a fetch *)
    assert (Hgz : g_how g = GZIP).
    { destruct Hh as [E|[E _]]; [|exact E]. exfalso. change (c_how (alpha g)) with (g_how g) in E.
      rewrite E, Z.eqb_refl in Ec. discriminate Ec. }
    rewrite Hgz. replace (GZIP =? COPY) with false by reflexivity. cbv iota.
    assert (HRd : RS (set_aout len g)) by exact HR.
    eapply (hspec_bind (fun x => Some (fst (fst x))));
      [apply (hspec_hle _ (Some g) (Some (set_aout len g))); [hle_tac| exact (ok_decomp_w (set_aout len g) true HRd Hp He)]|].
    intros [[g1 got] r1] (A1 & R1 & HR1 & Eg & P1). cbn [fst snd] in *. subst got.
    change (alpha (set_aout len g)) with (alpha g) in A1, R1.
    pose proof (u_decomp_end (alpha g)) as (D1 & D2 & D3).
    destruct (u_decomp (alpha g)) as [a2 r2] eqn:Ed. cbn [fst snd] in A1, R1, D1, D2, D3. subst r1. cbv zeta.
    assert (Hv1 : x_have (g_x g1) = 0) by (change (x_have (g_x g1)) with (c_have (alpha g1)); rewrite A1; exact D1).
    assert (Hp1 : zlen (snd (g_path g1)) < 32) by (rewrite P1; exact Hp).
    rewrite Hv1, Z.add_0_r, Z.sub_0_r, app_nil_r.
    replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [orb].
    assert (Ag2 : alpha (set_pos (x_pos (g_x g1)) (set_have 0 g1)) = alpha g1) by ctl_eq.
    assert (HR2 : RS (set_pos (x_pos (g_x g1)) (set_have 0 g1))).
    { destruct HR1 as (B1 & B2 & B3 & B4). split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
      intros H. exfalso. apply H. reflexivity. }
    destruct (Z.eqb_spec r2 (-1)) as [Er|Er]; cbv iota.
    + apply hspec_ret; [| hle_tac]. cbn [fst snd]. rewrite Ag2, A1.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HR2| exact P1].
    + assert (Ee2 : g_eof (set_pos (x_pos (g_x g1)) (set_have 0 g1)) <> 0).
      { change (g_eof (set_pos (x_pos (g_x g1)) (set_have 0 g1))) with (c_eof (alpha g1)). rewrite A1. apply D2.
        lia. }
      apply (hspec_hle _ (Some g1) (Some (set_pos (x_pos (g_x g1)) (set_have 0 g1)))); [hle_tac|].
      eapply hspec_mono; [apply (ok_read_at_end_w n _ len acc HR2 eq_refl Ee2 Hp1)|].
      intros r (A & R & L & H & P). rewrite Ag2, A1 in A. split; [exact A|]. split; [exact R|]. split; [exact L|].
      split; [exact H| rewrite P; exact P1].
Qed.

(** gz_read's loop (1.4, [len] > 0): what is in [out], then the end; the bytes copied counted. *)
Lemma ok_rloop_w : forall n (g : G) len acc, RS g -> RC (alpha g) -> 0 < len < 2 ^ 31 -> zlen (snd (g_path g)) < 32 ->
  g_want g <= 32256 ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gz_read_loop gops gfuel n g len acc)
    (fun r => alpha (fst (fst r)) = fst (u_rloop (alpha g) len)
              /\ zlen (snd (fst r)) = zlen acc + snd (u_rloop (alpha g) len)
              /\ snd r = len - snd (u_rloop (alpha g) len) /\ RS (fst (fst r)) /\ g_path (fst (fst r)) = g_path g).
Proof.
  intros n g len acc HR HC Hl Hp Hw'. pose proof HR as (Ha & Hag & Hz & Hb).
  pose proof HC as (Hw & Hh & He & Hv0 & Hs0 & Hpl).
  unfold u_rloop. change (c_have (alpha g)) with (x_have (g_x g)).
  destruct (Z.eqb_spec (x_have (g_x g)) 0) as [Ev|Ev].
  { eapply hspec_mono; [exact (ok_rend_w n g len acc HR HC Ev Hl Hp Hw')|]. intros r (A & R & L & H & P).
    cbn [fst snd]. split; [exact A|]. split; [rewrite R; lia|]. split; [rewrite L; lia|]. split; [exact H| exact P]. }
  change (c_have (alpha g)) with (x_have (g_x g)) in Hv0.
  destruct n as [|n]; cbn [gz_read_loop]; gzr; [apply hspec_unr|]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ev). cbn [negb].
  set (k := Z.min len (x_have (g_x g))).
  destruct (Hb Ev) as (B1 & B2 & B3).
  assert (Hk : 0 < k <= x_have (g_x g) /\ k <= len) by (unfold k; lia).
  assert (Hbs : zlen (lsub (b_data (g_out g)) (x_next (g_x g)) k) = k) by (apply zlen_lsub_eq; lia).
  set (g1 := set_pos (x_pos (g_x g) + k) (set_have (x_have (g_x g) - k) (set_xnext (x_next (g_x g) + k) g))).
  assert (A1 : alpha g1 = cs_have (c_have (alpha g) - k) (cs_pos (c_pos (alpha g) + k) (alpha g))) by reflexivity.
  assert (HR1 : RS g1).
  { split; [exact Ha|]. split; [exact Hag|]. split; [exact Hz|]. intros H. unfold g1 in H |- *. cbn in H |- *. lia. }
  assert (HC1 : RC (alpha g1)) by (rewrite A1; unfold RC in *; cbn in *; intuition (try lia)).
  assert (L1 : hle (Some g) (Some g1)) by (unfold g1; hle_tac).
  change (g_err g1) with (c_err (alpha g1)). rewrite A1. cbn [c_err cs_have cs_pos].
  destruct ((len - k =? 0) || negb (c_err (alpha g) =? Z_OK)) eqn:Est.
  - apply hspec_ret; [| exact L1]. cbn [fst snd]. split; [exact A1|]. rewrite zlen_app_l. split; [lia|].
    split; [reflexivity|]. split; [exact HR1| reflexivity].
  - apply orb_false_iff in Est as [Ek _]. apply Z.eqb_neq in Ek.
    assert (Hv1 : x_have (g_x g1) = 0) by (unfold g1; cbn; unfold k in *; lia).
    apply (hspec_hle _ (Some g) (Some g1)); [exact L1|].
    eapply hspec_mono;
      [apply (ok_rend_w n g1 (len - k) (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k) HR1 HC1 Hv1);
       [lia| exact Hp| exact Hw']|].
    intros r (A & R & L & H & P). rewrite A1 in A. cbn [fst snd]. split; [exact A|].
    split; [rewrite R, zlen_app_l; lia|]. split; [rewrite L; lia|]. split; [exact H| exact P].
Qed.

(** The pending skip keeps [want] (gz_look's bound on the next allocation). *)
Lemma u_skip_end_want : forall a, c_want (fst (u_skip_end a)) = c_want a.
Proof.
  intros a. unfold u_skip_end. destruct (negb (c_eof a =? 0)).
  - unfold u_skip_eof, u_eofchk. cbn [fst]. destruct ((c_how a =? GZIP) && (c_err a =? Z_OK)); reflexivity.
  - pose proof (u_fetch_keep a) as (_ & W & _). destruct (u_fetch a) as [a2 r2]. cbn [fst] in W |- *.
    destruct ((r2 =? -1) && (c_have a2 =? 0)); cbn [fst]; [exact W|].
    unfold u_skip_eof, u_eofchk. destruct ((c_how a2 =? GZIP) && (c_err a2 =? Z_OK)); exact W.
Qed.

Lemma u_skipp_want : forall a, c_want (fst (u_skipp a)) = c_want a.
Proof.
  intros a. unfold u_skipp. destruct (c_skip a =? 0); [reflexivity|]. unfold u_skip.
  destruct (c_have a =? 0); [apply u_skip_end_want|].
  cbv zeta. destruct (c_skip (u_skip_have a) =? 0); [reflexivity|].
  rewrite u_skip_end_want. reflexivity.
Qed.

(** gz_read: the pending skip, then the loop; [past] set when bytes were still wanted at the end. *)
Lemma ok_gz_read_w : forall (g : G) len, RS g -> RC (alpha g) -> 0 <= len < 2 ^ 31 -> zlen (snd (g_path g)) < 32 ->
  g_want g <= 32256 ->
  hspec (fun r => Some (fst r)) (Some g) (gz_read gops gfuel g len)
    (fun r => alpha (fst r) = fst (u_gz_read (alpha g) len) /\ zlen (snd r) = snd (u_gz_read (alpha g) len)
              /\ RS (fst r) /\ g_path (fst r) = g_path g).
Proof.
  intros g len HR HC Hl Hp Hw'. unfold gz_read, u_gz_read. gzr.
  destruct (Z.eqb_spec len 0) as [El|El].
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact HR| reflexivity]. }
  eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_skip_pending_w g HR HC Hp Hw')|].
  intros [g1 r1] (A1 & R1 & HR1 & P1). cbn [fst snd] in *.
  pose proof (u_skipp_rc (alpha g) HC) as HC1'.
  destruct (u_skipp (alpha g)) as [a1 r1'] eqn:Eu. cbn [fst snd] in A1, R1, HC1'. subst r1'.
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er]; cbv iota.
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. split; [exact A1|]. split; [reflexivity|].
    split; [exact HR1| exact P1]. }
  assert (HC1 : RC (alpha g1)) by (rewrite A1; exact HC1').
  assert (Hp1 : zlen (snd (g_path g1)) < 32) by (rewrite P1; exact Hp).
  assert (Hw1 : g_want g1 <= 32256).
  { change (g_want g1) with (c_want (alpha g1)). rewrite A1.
    pose proof (u_skipp_want (alpha g)) as W. rewrite Eu in W. cbn [fst] in W. rewrite W. exact Hw'. }
  eapply (hspec_bind (fun x => Some (fst (fst x)))); [exact (ok_rloop_w gfuel g1 len [] HR1 HC1 ltac:(lia) Hp1 Hw1)|].
  intros [[g2 got] lft] (A2 & L2 & F2 & HR2 & P2). cbn [fst snd] in *. rewrite A1 in A2, L2, F2.
  destruct (u_rloop a1 len) as [a2 k] eqn:Er2. cbn [fst snd] in A2, L2, F2. subst lft.
  change (zlen []) with 0 in L2.
  change (g_eof g2) with (c_eof (alpha g2)). rewrite A2.
  destruct (negb (len - k =? 0) && negb (c_eof a2 =? 0)); (apply hspec_ret; [| hle_tac]); cbn [fst snd].
  - split; [change (alpha (set_past 1 g2)) with (cs_past 1 (alpha g2)); rewrite A2; reflexivity|].
    split; [lia|]. split; [exact HR2| transitivity (g_path g1); [exact P2| exact P1]].
  - split; [exact A2|]. split; [lia|]. split; [exact HR2| transitivity (g_path g1); [exact P2| exact P1]].
Qed.

(* ------------------------------------------------------------------------- *)
(* The read API                                                              *)
(* ------------------------------------------------------------------------- *)

Local Notation h_own := (h_own dblocks iblocks dsinv obound).

(** A handle's facts from its D row precondition: [msg_ok], no stream state without buffers (MHandle's [er_api] /
    [wr_api]), [want] within gz_ok's bound. *)
Lemma h_own_mz : forall Y C (g : G) s mo, h_own Y C (Some g) s mo ->
  msg_ok g /\ (g_size g = 0 -> s_z (g_strm g) = ZNone).
Proof.
  intros Y C g s mo [_ Hok]. destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & Hwr & Her & Hm & _).
  destruct Hm as [Hm|Hm].
  - destruct (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hz & _ & Hmo & _). split; [exact Hmo| exact Hz].
  - destruct (Hwr Hm) as ([Hf _] & _ & _ & Hmo & _). split; [exact Hmo|]. intros E. exact (proj2 (Hf E)).
Qed.

Lemma h_own_hw : forall Y C (g : G) s mo, h_own Y C (Some g) s mo -> wh (Some g) s -> hw (Some g) s.
Proof.
  intros Y C g s mo Ho Wh. destruct (h_own_mz Y C g s mo Ho) as [Hm Hz]. split; [exact Wh| split; [exact Hm| exact Hz]].
Qed.

Lemma h_own_want : forall Y C (g : G) s mo, h_own Y C (Some g) s mo -> 8 <= g_want g <= 32256.
Proof.
  intros Y C g s mo [_ Hok]. destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & _ & _ & Hgz & _).
  destruct Hgz as (_ & _ & _ & _ & _ & _ & Hw & _). exact Hw.
Qed.

(** A read handle's facts at [again] 0 (MUniqR's [h_own_rd]), with [want] within gz_ok's bound. *)
Lemma h_own_rd_w : forall Y C (g : G) s mo, h_own Y C (Some g) s mo -> g_mode g = GZ_READ -> g_again g = 0 ->
  RS g /\ RC (alpha g) /\ g_want g <= 32256.
Proof.
  intros Y C g s mo Ho Hm Hag. destruct (h_own_rd dblocks iblocks dsinv obound Y C g s mo Ho Hm Hag) as (HR & HC).
  pose proof (h_own_want Y C g s mo Ho). split; [exact HR|]. split; [exact HC| lia].
Qed.

(** A row from a characterization in the thread, from the D row's precondition, at [again] 0 (1.4). *)
Lemma urow_of_h : forall {A} k (m : option G -> Monad.M GSt (option G * A)) X U R,
  (forall Y C g s0 mo, h_own Y C (Some g) s0 mo -> g_again g = 0 ->
     hspec (fun r => fst r) (Some g) (m (Some g))
       (fun r => exists g', fst r = Some g' /\ R (alpha g) (snd r) /\ (X (alpha g) -> alpha g' = U (alpha g))
                            /\ g_again g' = 0)) ->
  urow_w dblocks iblocks dsinv obound wcost ns k m X U R.
Proof.
  intros A k m X U R H Y C g p s0 _ _ _ _ Wh0 Hag. apply ospecP_pointwise. intros s mo [-> Ho].
  eapply ospecP_pre; [eapply ospecP_post; [exact (H Y C g s0 mo Ho Hag)|]|].
  - intros r s' mo' ((g' & E & HR & HX & HG) & (Wh' & _ & _)). exists g'. rewrite E in Wh'.
    split; [exact E|]. split; [exact HR|]. split; [exact HX|]. split; [exact Wh'| exact HG].
  - intros s' mo' [-> ->]. exact (h_own_hw Y C g s0 mo Ho Wh0).
Qed.

Theorem ur_read_w_ok : ur_read_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                         d_params d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  intros len Hl. apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold drop3, gzread. gzr. rewrite (not_reading_alpha g Hag).
  assert (Hi : (len >? INT_MAX) = false) by (rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold INT_MAX; lia).
  unfold u_read. rewrite Hi. destruct (c_not_reading (alpha g)) eqn:Enr.
  - eapply (hspec_bind (fun x => fst (fst x))) with (F1 := fun x => x = (Some g, -1, @nil Z));
      [apply hspec_ret; [reflexivity| apply hle_refl]|].
    intros x ->. apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|].
    split; [reflexivity|]. split; [intros _; reflexivity| exact Hag].
  - pose proof (c_not_reading_false _ Enr) as Hm. cbn in Hm.
    destruct (h_own_rd_w Y C g s0 mo Ho Hm Hag) as (HR & HC & Hw').
    pose proof (h_own_path dblocks iblocks dsinv obound Y C g s0 mo Ho) as Hp.
    unfold read_unstall. rewrite Hag. cbn [Z.eqb negb].
    eapply (hspec_bind (fun x => fst (fst x))) with (F1 := fun x : option G * Z * list Z =>
                              exists g1, fst (fst x) = Some g1 /\ alpha g1 = fst (u_read (alpha g) len)
                                         /\ snd (fst x) = snd (u_read (alpha g) len) /\ g_again g1 = 0).
    + eapply (hspec_bind (fun g' => Some g')) with (F1 := fun g' => g' = g);
        [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g' ->.
      eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_gz_read_w g len HR HC ltac:(lia) Hp Hw')|].
      intros [g1 got] (A1 & L1 & HR1 & _). cbn [fst snd] in A1, L1. pose proof HR1 as (_ & Hag1 & _).
      unfold u_read. rewrite Enr, Hi. cbv zeta.
      destruct (u_gz_read (alpha g) len) as [a1 k] eqn:Eg. cbn [fst snd] in A1, L1.
      change (g_err g1) with (c_err (alpha g1)). rewrite A1, L1. rewrite Hag1. cbn [Z.eqb negb andb].
      change ((c_err a1 =? Z_OK) || (c_err a1 =? Z_BUF_ERROR)) with (c_err_ok a1).
      destruct ((k =? 0) && negb (c_err_ok a1)); cbn [andb];
        (rewrite ?andb_false_r; apply hspec_ret; [| apply hle_refl]; exists g1; cbn [fst snd]; split; [reflexivity|];
         split; [exact A1|]; split; [reflexivity| exact Hag1]).
    + intros x (g1 & E1 & A1 & R1 & G1). unfold u_read in A1, R1. rewrite ?Enr, ?Hi in A1, R1.
      apply hspec_ret; [| cbn [fst]; rewrite E1; apply hle_refl]. cbn [fst snd]. exists g1.
      split; [exact E1|]. split; [exact R1|]. split; [intros _; exact A1| exact G1].
Qed.

Theorem ur_fread_w_ok : ur_fread_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                          d_params d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  intros sz n Hsz Hn Hsn. apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold drop3, gzfread. gzr. rewrite (not_reading_alpha g Hag). unfold u_fread.
  destruct (c_not_reading (alpha g)) eqn:Enr.
  - eapply (hspec_bind (fun x => fst (fst x))) with (F1 := fun x => x = (Some g, 0, @nil Z));
      [apply hspec_ret; [reflexivity| apply hle_refl]|].
    intros x ->. apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|].
    split; [exact I|]. split; [intros _; reflexivity| exact Hag].
  - pose proof (c_not_reading_false _ Enr) as Hm. cbn in Hm.
    destruct (h_own_rd_w Y C g s0 mo Ho Hm Hag) as (HR & HC & Hw').
    pose proof (h_own_path dblocks iblocks dsinv obound Y C g s0 mo Ho) as Hp.
    unfold read_unstall. rewrite Hag. cbn [Z.eqb negb].
    eapply (hspec_bind (fun x => fst (fst x))) with (F1 := fun x : option G * Z * list Z =>
                              exists g1, fst (fst x) = Some g1 /\ alpha g1 = u_fread (alpha g) sz n /\ g_again g1 = 0).
    + eapply (hspec_bind (fun g' => Some g')) with (F1 := fun g' => g' = g);
        [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g' ->.
      unfold u_fread. rewrite Enr. cbv beta iota zeta.
      replace ((n * sz) mod 2 ^ 64) with (n * sz) by (symmetry; apply Z.mod_small; nia).
      destruct (negb (sz =? 0) && negb (n * sz / sz =? n)) eqn:Eov.
      * unfold c_err_ok. change (g_err g) with (c_err (alpha g)).
        destruct ((c_err (alpha g) =? Z_OK) || (c_err (alpha g) =? Z_BUF_ERROR)).
        -- eapply (hspec_bind (fun g' => Some g'));
             [apply ok_error_hk; [apply hle_refl| intros m E; injection E as <-; apply msg_bound_w; [exact Hp| reflexivity]]|].
           intros g' (A' & _ & G' & _). apply hspec_ret; [| apply hle_refl]. exists g'. split; [reflexivity|].
           split; [exact A'|]. rewrite G'; exact Hag.
        -- eapply (hspec_bind (fun g' => Some g')) with (F1 := fun g' => g' = g);
             [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g' ->.
           apply hspec_ret; [| apply hle_refl]. exists g. split; [reflexivity|]. split; [reflexivity| exact Hag].
      * destruct (Z.eqb_spec (n * sz) 0) as [E0|E0].
        -- apply hspec_ret; [| apply hle_refl]. exists g. split; [reflexivity|]. split; [reflexivity| exact Hag].
        -- eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_gz_read_w g (n * sz) HR HC ltac:(nia) Hp Hw')|].
           intros [g1 got] (A1 & _ & HR1 & _). pose proof HR1 as (_ & Hag1 & _).
           apply hspec_ret; [| apply hle_refl]. exists g1. split; [reflexivity|]. split; [exact A1| exact Hag1].
    + intros x (g1 & E1 & A1 & G1). unfold u_fread in A1. rewrite Enr in A1.
      apply hspec_ret; [| cbn [fst]; rewrite E1; apply hle_refl]. cbn [fst snd]. exists g1. split; [exact E1|].
      split; [exact I|]. split; [intros _; exact A1| exact G1].
Qed.

Theorem ur_getc_w_ok : ur_getc_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                         d_params d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold gzgetc, u_getc. gzr. rewrite (not_reading_alpha g Hag).
  destruct (c_not_reading (alpha g)) eqn:Enr.
  - apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag].
  - pose proof (c_not_reading_false _ Enr) as Hm. cbn in Hm.
    destruct (h_own_rd_w Y C g s0 mo Ho Hm Hag) as (HR & HC & Hw').
    pose proof (h_own_path dblocks iblocks dsinv obound Y C g s0 mo Ho) as Hp.
    unfold read_unstall. rewrite Hag. cbn [Z.eqb negb].
    eapply (hspec_bind (fun g' => Some g')) with (F1 := fun g' => g' = g);
      [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g' ->.
    change (c_have (alpha g)) with (x_have (g_x g)).
    destruct (Z.eqb_spec (x_have (g_x g)) 0) as [Ev|Ev]; cbn [negb].
    + eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_gz_read_w g 1 HR HC ltac:(lia) Hp Hw')|].
      intros [g1 got] (A1 & _ & HR1 & _). pose proof HR1 as (_ & Hag1 & _).
      apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [exact I|].
      split; [intros _; exact A1| exact Hag1].
    + apply hspec_ret; [| hle_tac]. cbn [fst snd]. eexists. split; [reflexivity|]. split; [exact I|].
      split; [intros _; reflexivity| exact Hag].
Qed.

(** Two threads' facts, joined. *)
Lemma hspec_pconj' : forall {A} (HD : A -> option G) f (m : Monad.M GSt A) (F1 F2 : A -> Prop),
  hspec HD f m F1 -> hspec HD f m F2 -> hspec HD f m (fun a => F1 a /\ F2 a).
Proof.
  intros A HD f m F1 F2 [H1 P1] [H2 _]. split; [| exact P1].
  intros s mo tr a s' mo' HW Hp. destruct (H1 s mo tr a s' mo' HW Hp) as [A1 HW1].
  destruct (H2 s mo tr a s' mo' HW Hp) as [A2 _]. split; [split; [exact A1| exact A2]| exact HW1].
Qed.

(** gzungetc (1.4): a read handle only; the look on a fresh handle; refused after a serious error only when
    there is no buffer. *)
Theorem ur_ungetc_w_ok : ur_ungetc_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                           d_params d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  intros c. apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold gzungetc, u_ungetc. gzr.
  change (c_mode (alpha g)) with (g_mode g).
  destruct (Z.eqb_spec (g_mode g) GZ_READ) as [Hm|Hm]; cbn [negb].
  2: { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|]. split; [reflexivity|].
       split; [intros _; reflexivity| exact Hag]. }
  destruct (h_own_rd_w Y C g s0 mo Ho Hm Hag) as (HR & HC & Hw').
  pose proof (h_own_path dblocks iblocks dsinv obound Y C g s0 mo Ho) as Hp.
  pose proof HC as (Hw & _). change (c_want (alpha g)) with (g_want g) in Hw.
  eapply (hspec_bind (fun gl => Some gl)) with
    (F1 := fun gl => alpha gl = (if (c_how (alpha g) =? LOOK) && (c_have (alpha g) =? 0)
                                 then fst (u_look (alpha g)) else alpha g)
                     /\ RS gl /\ RC (alpha gl) /\ g_path gl = g_path g /\ g_want gl <= 32256).
  { change (c_how (alpha g)) with (g_how g). change (c_have (alpha g)) with (x_have (g_x g)).
    destruct ((g_how g =? LOOK) && (x_have (g_x g) =? 0)).
    - eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_look_w g HR ltac:(lia))|].
      intros [g' r'] (A' & _ & HR' & P'). cbn [fst snd] in *.
      apply hspec_ret; [| apply hle_refl]. split; [exact A'|]. split; [exact HR'|].
      split; [rewrite A'; apply u_look_rc; exact HC|]. split; [exact P'|].
      change (g_want g') with (c_want (alpha g')). rewrite A'.
      pose proof (u_look_keep (alpha g)) as (_ & _ & W & _). rewrite W. exact Hw'.
    - apply hspec_ret; [| apply hle_refl]. split; [reflexivity|]. split; [exact HR|]. split; [exact HC|].
      split; [reflexivity| exact Hw']. }
  intros gl (Al & HRl & HCl & Pl & Hwl). cbv zeta. rewrite <- Al.
  pose proof HRl as (_ & Hagl & _).
  assert (Hpl : zlen (snd (g_path gl)) < 32) by (rewrite Pl; exact Hp).
  change (g_err gl) with (c_err (alpha gl)). change (g_size gl) with (c_size (alpha gl)).
  rewrite Hagl. cbn [Z.eqb]. rewrite andb_true_r.
  change ((c_err (alpha gl) =? Z_OK) || (c_err (alpha gl) =? Z_BUF_ERROR)) with (c_err_ok (alpha gl)).
  destruct (negb (c_err_ok (alpha gl)) && (c_size (alpha gl) =? 0)).
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists gl. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; reflexivity| exact Hagl]. }
  unfold read_unstall. rewrite Hagl. cbn [Z.eqb negb].
  eapply (hspec_bind (fun g' => Some g')) with (F1 := fun g' => g' = gl);
    [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g' ->.
  pose proof (u_skipp_rc (alpha gl) HCl) as HC1.
  eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_skip_pending_w gl HRl HCl Hpl Hwl)|].
  intros [g1 r1] (A1 & R1 & HR1 & P1).
  cbn [fst snd] in *. pose proof HR1 as (_ & Hag1 & _).
  destruct (u_skipp (alpha gl)) as [a1 r1'] eqn:Eu. cbn [fst snd] in A1, R1, HC1. subst a1 r1'. cbv beta iota.
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er].
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; reflexivity| exact Hag1]. }
  destruct (Z.ltb_spec c 0) as [Ec|Ec].
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; reflexivity| exact Hag1]. }
  cbv zeta.
  change (c_size (alpha g1)) with (g_size g1). change (c_have (alpha g1)) with (x_have (g_x g1)).
  destruct (Z.eqb_spec (x_have (g_x g1)) 0) as [Ev1|Ev1].
  { apply hspec_ret; [| hle_tac]. cbn [fst snd]. eexists. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; reflexivity| exact Hag1]. }
  destruct (Z.eqb_spec (x_have (g_x g1)) (g_size g1 * 2)) as [Ec1|Ec1].
  + unfold c_err_ok. change (g_err g1) with (c_err (alpha g1)).
    destruct ((c_err (alpha g1) =? Z_OK) || (c_err (alpha g1) =? Z_BUF_ERROR)).
    * eapply (hspec_bind (fun g' => Some g')); [apply ok_error_hk; [apply hle_refl|]|].
      { intros m E. injection E as <-. apply msg_bound_w; [rewrite P1; exact Hpl| reflexivity]. }
      intros g' (A' & _ & G' & _). apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g'.
      split; [reflexivity|]. split; [reflexivity|]. split; [intros _; exact A'| rewrite G'; exact Hag1].
    * eapply (hspec_bind (fun g' => Some g')) with (F1 := fun g' => g' = g1);
        [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g' ->.
      apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [reflexivity|].
      split; [intros _; reflexivity| exact Hag1].
  + destruct (x_next (g_x g1) =? 0);
      (apply hspec_ret; [| hle_tac]; cbn [fst snd]; eexists; split; [reflexivity|]; split; [reflexivity|];
       split; [intros _; reflexivity| exact Hag1]).
Qed.

(** gzgets' copy loop keeps the read side's facts and [want]'s bound, with the heap warm at the handle. *)
Lemma ok_gets_loop_rs_w : forall n (g : G) left acc, RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 -> 0 < left ->
  g_want g <= 32256 ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gzgets_loop gops gfuel n g left acc) (fun r => RS (fst (fst r))).
Proof.
  induction n as [|n IH]; intros g left acc HR HC Hp Hlf Hw'; cbn [gzgets_loop]; gzr; [apply hspec_unr|].
  eapply (hspec_bind (fun q => Some (fst q))) with
    (F1 := fun q : G * Z => RS (fst q) /\ RC (alpha (fst q)) /\ zlen (snd (g_path (fst q))) < 32
                            /\ g_want (fst q) <= 32256).
  { destruct (x_have (g_x g) =? 0).
    - eapply hspec_mono; [exact (ok_fetch_w g HR HC Hp Hw')|]. intros [g1 r1] (A1 & _ & HR1 & P1). cbn [fst] in *.
      split; [exact HR1|]. split; [rewrite A1; apply u_fetch_rc; exact HC|]. split; [rewrite P1; exact Hp|].
      change (g_want g1) with (c_want (alpha g1)). rewrite A1.
      pose proof (u_fetch_keep (alpha g)) as (_ & W & _). rewrite W. exact Hw'.
    - apply hspec_ret; [| apply hle_refl]. cbn [fst]. split; [exact HR|]. split; [exact HC|].
      split; [exact Hp| exact Hw']. }
  intros [g1 r1] (HR1 & HC1 & Hp1 & Hw1). cbn [fst] in HR1, HC1, Hp1, Hw1. cbv beta iota.
  destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)).
  { apply hspec_ret; [exact HR1| apply hle_refl]. }
  destruct (Z.eqb_spec (x_have (g_x g1)) 0) as [E0|E0].
  { apply hspec_ret; [exact HR1| hle_tac]. }
  pose proof HC1 as (_ & _ & _ & Hv1 & _). change (c_have (alpha g1)) with (x_have (g_x g1)) in Hv1.
  cbv zeta.
  assert (Hk : forall k', 0 < k' <= Z.min (x_have (g_x g1)) left ->
    RS (set_pos (x_pos (g_x g1) + k') (set_xnext (x_next (g_x g1) + k') (set_have (x_have (g_x g1) - k') g1)))
    /\ RC (alpha (set_pos (x_pos (g_x g1) + k') (set_xnext (x_next (g_x g1) + k') (set_have (x_have (g_x g1) - k') g1))))
    /\ zlen (snd (g_path (set_pos (x_pos (g_x g1) + k')
                           (set_xnext (x_next (g_x g1) + k') (set_have (x_have (g_x g1) - k') g1))))) < 32
    /\ hle (Some g1) (Some (set_pos (x_pos (g_x g1) + k')
                             (set_xnext (x_next (g_x g1) + k') (set_have (x_have (g_x g1) - k') g1))))).
  { intros k' Hk'. split; [apply rs_adv; [exact HR1| lia]|]. split; [apply rc_adv; [exact HC1| lia]|].
    split; [exact Hp1| hle_tac]. }
  match goal with |- context [find ?f ?l] => destruct (find f l) as [[i b0]|] eqn:Ef end.
  - apply find_some in Ef as (Hin & _). apply in_combine_l, in_seq in Hin. unfold lsub in Hin.
    rewrite length_firstn in Hin.
    assert (Hk' : 0 < Z.of_nat i + 1 <= Z.min (x_have (g_x g1)) left) by lia.
    destruct (Hk _ Hk') as (HR2 & HC2 & Hp2 & L2). cbv beta iota. cbn [negb]. rewrite andb_false_r.
    apply hspec_ret; [exact HR2| exact L2].
  - assert (Hk' : 0 < Z.min (x_have (g_x g1)) left <= Z.min (x_have (g_x g1)) left) by lia.
    destruct (Hk _ Hk') as (HR2 & HC2 & Hp2 & L2). cbv beta iota.
    destruct (Z.eqb_spec (left - Z.min (x_have (g_x g1)) left) 0) as [El|El]; cbn [negb andb].
    + apply hspec_ret; [exact HR2| exact L2].
    + eapply hspec_hle; [exact L2|]. apply IH; [exact HR2| exact HC2| exact Hp2| lia| exact Hw1].
Qed.

(** gzgets' copy loop with nothing in [out]: one fetch, then the end. *)
Lemma ok_gets_loop_w : forall n (g : G) left acc, RS g -> RC (alpha g) -> zlen (snd (g_path g)) < 32 ->
  x_have (g_x g) = 0 -> g_want g <= 32256 ->
  hspec (fun r => Some (fst (fst r))) (Some g) (gzgets_loop gops gfuel n g left acc)
    (fun r => alpha (fst (fst r)) = (if snd (u_fetch (alpha g)) =? -1 then fst (u_fetch (alpha g))
                                     else cs_past 1 (fst (u_fetch (alpha g))))).
Proof.
  intros n g left acc HR HC Hp Hv Hw'. destruct n as [|n]; cbn [gzgets_loop]; gzr; [apply hspec_unr|].
  rewrite Hv, Z.eqb_refl.
  eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_fetch_w g HR HC Hp Hw')|].
  intros [g1 r1] (A1 & R1 & _). cbn [fst snd] in *.
  assert (Hv1 : x_have (g_x g1) = 0).
  { change (x_have (g_x g1)) with (c_have (alpha g1)). rewrite A1. exact (proj1 (u_fetch_end (alpha g) Hv)). }
  destruct (u_fetch (alpha g)) as [a2 r2]. cbn [fst snd] in A1, R1 |- *. subst a2 r2. cbv beta iota.
  rewrite Hv1, Z.eqb_refl, andb_true_r.
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er]; cbv beta iota.
  - apply hspec_ret; [| apply hle_refl]. cbn [fst]. reflexivity.
  - apply hspec_ret; [| hle_tac]. cbn [fst]. reflexivity.
Qed.

Theorem ur_gets_w_ok : ur_gets_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                         d_params d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  intros len Hl. apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold gzgets, u_gets. gzr. rewrite (not_reading_alpha g Hag).
  destruct (Z.ltb_spec len 1) as [El|El].
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag]. }
  destruct (c_not_reading (alpha g)) eqn:Enr.
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag]. }
  pose proof (c_not_reading_false _ Enr) as Hm. cbn in Hm.
  destruct (h_own_rd_w Y C g s0 mo Ho Hm Hag) as (HR & HC & Hw').
  pose proof (h_own_path dblocks iblocks dsinv obound Y C g s0 mo Ho) as Hp.
  unfold read_unstall. rewrite Hag. cbn [Z.eqb negb].
  eapply (hspec_bind (fun g' => Some g')) with (F1 := fun g' => g' = g);
    [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g' ->.
  pose proof (u_skipp_rc (alpha g) HC) as HC1. pose proof (u_skipp_have0 (alpha g)) as H0.
  pose proof (u_skipp_want (alpha g)) as W0.
  eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_skip_pending_w g HR HC Hp Hw')|].
  intros [g1 r1] (A1 & R1 & HR1 & P1).
  cbn [fst snd] in *. pose proof HR1 as (_ & Hag1 & _).
  destruct (u_skipp (alpha g)) as [a1 r1'] eqn:Eu. cbn [fst snd] in A1, R1, HC1, H0, W0. subst a1 r1'. cbv beta iota.
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er].
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag1]. }
  destruct (Z.eqb_spec (len - 1) 0) as [E1|E1].
  { apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g1. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag1]. }
  assert (Hp1 : zlen (snd (g_path g1)) < 32) by (rewrite P1; exact Hp).
  assert (Hw1 : g_want g1 <= 32256) by (change (g_want g1) with (c_want (alpha g1)); rewrite W0; exact Hw').
  eapply (hspec_bind (fun x => Some (fst (fst x)))) with
    (F1 := fun x : G * list Z * bool =>
             (c_have (alpha g) = 0 ->
              alpha (fst (fst x)) = (if snd (u_fetch (alpha g1)) =? -1 then fst (u_fetch (alpha g1))
                                     else cs_past 1 (fst (u_fetch (alpha g1)))))
             /\ RS (fst (fst x))).
  - apply hspec_pconj'.
    + destruct (Z.eqb_spec (c_have (alpha g)) 0) as [Hv0|Hv0].
      * assert (Hv1 : x_have (g_x g1) = 0) by exact (H0 Hv0).
        eapply hspec_mono; [exact (ok_gets_loop_w gfuel g1 (len - 1) [] HR1 HC1 Hp1 Hv1 Hw1)|]. intros x H _. exact H.
      * eapply hspec_mono; [exact (ok_gets_loop_rs_w gfuel g1 (len - 1) [] HR1 HC1 Hp1 ltac:(lia) Hw1)|].
        intros x _ H. exfalso. exact (Hv0 H).
    + exact (ok_gets_loop_rs_w gfuel g1 (len - 1) [] HR1 HC1 Hp1 ltac:(lia) Hw1).
  - intros [[g2 got] failed] (H2 & HR2). cbn [fst] in H2, HR2. pose proof HR2 as (_ & Hag2 & _).
    apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g2. split; [reflexivity|]. split; [exact I|].
    split; [|exact Hag2]. intros X. rewrite (H2 X). destruct (u_fetch (alpha g1)); reflexivity.
Qed.

(** gzdirect (1.4): on a fresh read handle, the look, then gz_skip_have. *)
Theorem ur_direct_w_ok : ur_direct_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                           d_params d_end i_init2 i_inflate i_reset i_end gfuel ns.
Proof.
  apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold gzdirect, u_direct. gzr.
  change (c_mode (alpha g)) with (g_mode g). change (c_how (alpha g)) with (g_how g).
  change (c_have (alpha g)) with (x_have (g_x g)).
  destruct ((g_mode g =? GZ_READ) && (g_how g =? LOOK) && (x_have (g_x g) =? 0)) eqn:Ec.
  - apply andb_true_iff in Ec as [Ec _]. apply andb_true_iff in Ec as [Ec _]. apply Z.eqb_eq in Ec.
    destruct (h_own_rd_w Y C g s0 mo Ho Ec Hag) as (HR & HC & Hw'). pose proof HC as (Hw & _).
    change (c_want (alpha g)) with (g_want g) in Hw.
    eapply (hspec_bind (fun g0 => Some g0)) with
      (F1 := fun g0 => alpha g0 = u_skip_have (fst (u_look (alpha g))) /\ g_again g0 = 0).
    + eapply (hspec_bind (fun p => Some (fst p))); [exact (ok_look_w g HR ltac:(lia))|].
      intros [g' r'] (A' & _ & HR' & _). cbn [fst snd] in *.
      pose proof HR' as (_ & Hag' & _). apply hspec_ret; [| hle_tac]. split; [|exact Hag'].
      change (alpha (gz_skip_have g')) with (u_skip_have (alpha g')). rewrite A'. reflexivity.
    + intros g0 (A0 & G0). apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g0. split; [reflexivity|].
      split; [exact I|]. split; [intros _; exact A0| exact G0].
  - eapply (hspec_bind (fun g0 => Some g0)) with (F1 := fun g0 => g0 = g);
      [apply hspec_ret; [reflexivity| apply hle_refl]|]. intros g0 ->.
    apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity| exact Hag].
Qed.

(* ------------------------------------------------------------------------- *)
(* gzlib                                                                     *)
(* ------------------------------------------------------------------------- *)

(** gz_reset (1.4): [again] 0 in both modes. *)
Lemma ok_reset_h : forall g : G,
  hspec (fun g' => Some g') (Some g) (gz_reset gops g) (fun g' => alpha g' = u_reset (alpha g) /\ g_again g' = 0).
Proof.
  intros g. unfold gz_reset, u_reset. gzr. cbv zeta.
  change (g_mode (set_past 0 (set_have 0 g))) with (g_mode g).
  change (c_mode (cs_past 0 (cs_have 0 (alpha g)))) with (g_mode g).
  destruct (g_mode g =? GZ_READ);
    (eapply (hspec_bind (fun g' => Some g')); [apply ok_error_hk; [hle_tac| intros m E; discriminate E]|];
     intros g4 (A4 & _ & G4 & _); apply hspec_ret; [| hle_tac]; split;
     [change (alpha (set_ain 0 (set_pos 0 g4))) with (cs_pos 0 (alpha g4)); rewrite A4; reflexivity
     |change (g_again (set_ain 0 (set_pos 0 g4))) with (g_again g4); rewrite G4; reflexivity]).
Qed.

(** gzrewind's body, from the state it starts in, on a handle at [start] 0 and [again] 0. *)
Lemma ok_rewind_st_w : forall (g : G) s0, g_start g = 0 ->
  (g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true /\ rd_emptyb s0 (g_fd g) = true) -> g_again g = 0 ->
  ospecP ns (fun s _ => s = s0 /\ hw (Some g) s) (gzrewind_st gops g)
    (fun r s _ => (alpha (fst r) = fst (u_rewind_st (alpha g)) /\ snd r = snd (u_rewind_st (alpha g))
                   /\ g_again (fst r) = 0) /\ hw (Some (fst r)) s).
Proof.
  intros g s0 Hst Hrd Hag. unfold gzrewind_st, u_rewind_st. gzr. unfold c_err_ok.
  change (c_mode (alpha g)) with (g_mode g). change (c_err (alpha g)) with (g_err g).
  destruct (negb (g_mode g =? GZ_READ) || negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:Ec.
  - apply ospecP_ret. intros s mo [_ HW]. cbn [fst snd]. split; [split; [reflexivity| split; [reflexivity| exact Hag]]| exact HW].
  - apply orb_false_iff in Ec as [Ec _]. apply negb_false_iff, Z.eqb_eq in Ec.
    destruct (Hrd Ec) as [Hr He]. rewrite Hst.
    apply ospecP_pointwise. intros s1 mo1 [-> HW0].
    eapply ospecP_bind; [eapply ospecP_pre; [exact (ok_lseek_set0_w s0 (g_fd g) Hr He)| intros s mo [-> _]; reflexivity]|].
    intros r. apply ospecP_pointwise. intros s mo [Er Ep]. subst r.
    eapply ospecP_pre with (P := fun s' _ => hw (Some g) s').
    2:{ intros s' mo' [-> _]. exact (hw_hle dblocks iblocks (Some g) (Some g) s0 s (hle_refl _) Ep HW0). }
    eapply ospecP_bind; [exact (ok_reset_h g)|]. intros g'.
    apply ospecP_ret. intros s' mo' [[A' G'] HW']. cbn [fst snd].
    split; [split; [exact A'| split; [reflexivity| exact G']]| exact HW'].
Qed.

(** gzrewind's body on any handle at [again] 0: the heap kept warm at the handle, [again] 0 after. *)
Lemma ok_rewind_any_h : forall f (g : G), hle f (Some g) -> g_again g = 0 ->
  hspec (fun r => Some (fst r)) f (gzrewind_st gops g) (fun r => g_again (fst r) = 0).
Proof.
  intros f g L Hag. apply (hspec_hle _ f (Some g) _ _ L). unfold gzrewind_st. gzr.
  destruct (negb (g_mode g =? GZ_READ) || negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))).
  - apply hspec_ret; [exact Hag| apply hle_refl].
  - eapply (hspec_bind (fun _ => Some g)); [apply ok_lseek_h; whence_tac|]. intros [v|e] _.
    + eapply (hspec_bind (fun g' => Some g')); [apply ok_reset_h|]. intros g' [_ G'].
      apply hspec_ret; [exact G'| apply hle_refl].
    + apply hspec_ret; [exact Hag| apply hle_refl].
Qed.

Theorem ul_rewind_w_ok : ul_rewind_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                           d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  intros Y C g p s0 _ _ _ _ Wh0 Hag. cbv beta. apply ospecP_pointwise. intros s mo [-> Ho].
  pose proof (h_own_hw Y C g s0 mo Ho Wh0) as HW0.
  unfold gzrewind. gzr.
  destruct (Z.eqb_spec (g_start g) 0) as [Est|Est].
  - eapply ospecP_bind;
      [eapply ospecP_pre; [exact (ok_rewind_st_w g s0 Est (h_own_file dblocks iblocks dsinv obound Y C g s0 mo Ho) Hag)|]|].
    { intros s' mo' [-> _]. split; [reflexivity| exact HW0]. }
    intros [g' r]. apply ospecP_ret. intros s' mo' [(A' & _ & G') (Wh' & _)]. cbn [fst snd] in *. exists g'.
    split; [reflexivity|]. split; [exact I|]. split; [intros _; exact A'|]. split; [exact Wh'| exact G'].
  - eapply ospecP_bind;
      [eapply ospecP_pre; [exact (ok_rewind_any_h (Some g) g (hle_refl _) Hag)| intros s' mo' [-> _]; exact HW0]|].
    intros [g' r]. apply ospecP_ret. intros s' mo' [G' (Wh' & _)]. cbn [fst snd] in *. exists g'.
    split; [reflexivity|]. split; [exact I|]. split; [intros E; exfalso; exact (Est E)|]. split; [exact Wh'| exact G'].
Qed.

(** Every Ok path of gzseek on a handle at [again] 0 keeps a handle at [again] 0, the heap warm at it. *)
Lemma ok_seek_some_h : forall (g : G) off w, g_again g = 0 ->
  hspec (fun r => fst r) (Some g) (gzseek64 gops (Some g) off w)
    (fun r => exists g', fst r = Some g' /\ g_again g' = 0).
Proof.
  intros g off w Hag. unfold gzseek64. gzr. cbv zeta.
  destruct (not_rw g); [apply hspec_ret; [exists g; split; [reflexivity| exact Hag]| apply hle_refl]|].
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)));
    [apply hspec_ret; [exists g; split; [reflexivity| exact Hag]| apply hle_refl]|].
  destruct (negb ((w =? SEEK_SET) || (w =? SEEK_CUR)));
    [apply hspec_ret; [exists g; split; [reflexivity| exact Hag]| apply hle_refl]|].
  set (pos0 := if w =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)).
  (* the overflow test only for pos0 > 0, then before-start, then the x.pos test *)
  destruct ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0));
    [apply hspec_ret; [exists g; split; [reflexivity| exact Hag]| apply hle_refl]|].
  destruct (off <? - pos0); [apply hspec_ret; [exists g; split; [reflexivity| exact Hag]| apply hle_refl]|].
  destruct ((x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off));
    [apply hspec_ret; [exists g; split; [reflexivity| exact Hag]| apply hle_refl]|].
  destruct ((g_mode g =? GZ_READ) && (g_how g =? COPY)).
  - eapply (hspec_bind (fun _ => Some g)); [apply ok_lseek_h; whence_tac|]. intros [o|e] _; cbv beta iota.
    + eapply (hspec_bind (fun g' => Some g')); [apply ok_error_hk; [hle_tac| intros m E; discriminate E]|].
      intros g2 (_ & _ & G2 & _). apply hspec_ret; [| hle_tac]. eexists. split; [reflexivity|].
      transitivity (g_again g2); [reflexivity|]. rewrite G2. exact Hag.
    + apply hspec_ret; [exists g; split; [reflexivity| exact Hag]| apply hle_refl].
  - eapply (hspec_bind (fun q => Some (fst q))) with (F1 := fun q : G * bool => g_again (fst q) = 0).
    + destruct (pos0 + off <? x_pos (g_x g)).
      * destruct (negb (g_mode g =? GZ_READ)); [apply hspec_ret; [exact Hag| apply hle_refl]|].
        eapply (hspec_bind (fun r => Some (fst r))); [exact (ok_rewind_any_h (Some g) g (hle_refl _) Hag)|].
        intros [g' r] G'. apply hspec_ret; [exact G'| apply hle_refl].
      * apply hspec_ret; [exact Hag| apply hle_refl].
    + intros [g2 ok] G2. cbn [fst] in G2. cbv beta iota.
      destruct (negb ok); [apply hspec_ret; [exists g2; split; [reflexivity| exact G2]| apply hle_refl]|].
      cbv zeta. destruct (g_mode g2 =? GZ_READ); cbv beta iota;
        (apply hspec_ret; [eexists; split; [reflexivity| exact G2]| hle_tac]).
Qed.

Theorem ul_seek_w_ok : ul_seek_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                         d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  intros off w Hoff Y C g p s0 _ _ _ _ Wh0 Hag. cbv beta. apply ospecP_pointwise. intros s mo [-> Ho].
  pose proof (h_own_hw Y C g s0 mo Ho Wh0) as HW0.
  unfold gzseek.
  assert (Hsome : ospecP ns (fun s' mo' => s' = s0 /\ mo' = mo) (gzseek64 gops (Some g) off w)
                    (fun r s' _ => (exists g', fst r = Some g' /\ g_again g' = 0) /\ hw (fst r) s')).
  { eapply ospecP_pre; [exact (ok_seek_some_h g off w Hag)| intros s' mo' [-> _]; exact HW0]. }
  destruct (Z.eqb_spec (g_how g) COPY) as [Hc|Hc].
  { eapply ospecP_post; [exact Hsome|]. intros r s' mo' ((g' & E & G') & (Wh' & _)). cbn beta. rewrite E in Wh'.
    exists g'. split; [exact E|]. split; [intros [H _]; exfalso; exact (H Hc)|].
    split; [intros [H _]; exfalso; exact (H Hc)|]. split; [exact Wh'| exact G']. }
  destruct (Z.eqb_spec (g_start g) 0) as [Hs|Hs].
  2:{ eapply ospecP_post; [exact Hsome|]. intros r s' mo' ((g' & E & G') & (Wh' & _)). cbn beta. rewrite E in Wh'.
      exists g'. split; [exact E|]. split; [intros [_ H]; exfalso; exact (Hs H)|].
      split; [intros [_ H]; exfalso; exact (Hs H)|]. split; [exact Wh'| exact G']. }
  clear Hsome. unfold gzseek64, u_seek. gzr. cbv zeta. unfold c_err_ok.
  change (not_rw g) with (c_not_rw (alpha g)). change (g_err g) with (c_err (alpha g)).
  destruct (c_not_rw (alpha g)).
  { apply ospecP_ret. intros s' mo' [-> _]. exists g. split; [reflexivity|].
    split; [intros _; reflexivity|]. split; [intros _; reflexivity|]. split; [exact (proj1 HW0)| exact Hag]. }
  destruct (negb ((c_err (alpha g) =? Z_OK) || (c_err (alpha g) =? Z_BUF_ERROR))).
  { apply ospecP_ret. intros s' mo' [-> _]. exists g. split; [reflexivity|].
    split; [intros _; reflexivity|]. split; [intros _; reflexivity|]. split; [exact (proj1 HW0)| exact Hag]. }
  destruct (negb ((w =? SEEK_SET) || (w =? SEEK_CUR))).
  { apply ospecP_ret. intros s' mo' [-> _]. exists g. split; [reflexivity|].
    split; [intros _; reflexivity|]. split; [intros _; reflexivity|]. split; [exact (proj1 HW0)| exact Hag]. }
  change (c_pos (alpha g)) with (x_pos (g_x g)). change (c_past (alpha g)) with (g_past g).
  change (c_skip (alpha g)) with (g_skip g).
  set (pos0 := if w =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)).
  (* the same three tests on both sides *)
  destruct ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0)).
  { apply ospecP_ret. intros s' mo' [-> _]. exists g. split; [reflexivity|].
    split; [intros _; reflexivity|]. split; [intros _; reflexivity|]. split; [exact (proj1 HW0)| exact Hag]. }
  destruct (off <? - pos0).
  { apply ospecP_ret. intros s' mo' [-> _]. exists g. split; [reflexivity|].
    split; [intros _; reflexivity|]. split; [intros _; reflexivity|]. split; [exact (proj1 HW0)| exact Hag]. }
  destruct ((x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off)).
  { apply ospecP_ret. intros s' mo' [-> _]. exists g. split; [reflexivity|].
    split; [intros _; reflexivity|]. split; [intros _; reflexivity|]. split; [exact (proj1 HW0)| exact Hag]. }
  replace (g_how g =? COPY) with false by (symmetry; apply Z.eqb_neq; exact Hc).
  rewrite andb_false_r. cbv beta iota.
  change (c_mode (alpha g)) with (g_mode g).
  eapply ospecP_bind with (Q1 := fun x s' _ =>
    ((alpha (fst x), snd x) = (if pos0 + off <? x_pos (g_x g) then
                                 if negb (g_mode g =? GZ_READ) then (alpha g, false)
                                 else let '(a', r) := u_rewind_st (alpha g) in (a', negb (r =? -1))
                               else (alpha g, true)) /\ g_again (fst x) = 0) /\ hw (Some (fst x)) s').
  - destruct (Z.ltb_spec (pos0 + off) (x_pos (g_x g))) as [Hn|Hn].
    + destruct (Z.eqb_spec (g_mode g) GZ_READ) as [Hm|Hm]; cbn [negb].
      * assert (Hrd : g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true /\ rd_emptyb s0 (g_fd g) = true)
          by (intros _; exact (h_own_file dblocks iblocks dsinv obound Y C g s0 mo Ho Hm)).
        eapply ospecP_bind;
          [eapply ospecP_pre; [exact (ok_rewind_st_w g s0 Hs Hrd Hag)| intros s' mo' [-> _]; split; [reflexivity| exact HW0]]|].
        intros [g' r]. apply ospecP_ret. intros s' mo' [(A' & R' & G') HW']. cbn [fst snd] in *.
        destruct (u_rewind_st (alpha g)) as [a' r']. cbn [fst snd] in A', R'. subst a' r'.
        split; [split; [reflexivity| exact G']| exact HW'].
      * apply ospecP_ret. intros s' mo' [-> _]. split; [split; [reflexivity| exact Hag]| exact HW0].
    + apply ospecP_ret. intros s' mo' [-> _]. split; [split; [reflexivity| exact Hag]| exact HW0].
  - intros [g2 ok]. apply ospecP_pointwise. intros s' mo' [[E G2] HW2]. cbn [fst snd] in E, G2, HW2. rewrite <- E.
    cbv beta iota zeta.
    destruct ok; cbn [negb].
    2:{ apply ospecP_ret. intros s'' mo'' [-> _]. exists g2. split; [reflexivity|]. split; [intros _; reflexivity|].
        split; [intros _; reflexivity|]. split; [exact (proj1 HW2)| exact G2]. }
    change (c_mode (alpha g2)) with (g_mode g2). change (c_have (alpha g2)) with (x_have (g_x g2)).
    change (c_pos (alpha g2)) with (x_pos (g_x g2)).
    destruct (g_mode g2 =? GZ_READ); cbv beta iota.
    + apply ospecP_ret. intros s'' mo'' [-> _]. eexists. split; [reflexivity|]. split; [intros _; reflexivity|].
      split; [intros _; reflexivity|]. split; [| exact G2].
      apply (hw_hle dblocks iblocks (Some g2) _ s' s'); [hle_tac| reflexivity| exact HW2].
    + apply ospecP_ret. intros s'' mo'' [-> _]. eexists. split; [reflexivity|]. split; [intros _; reflexivity|].
      split; [intros _; reflexivity|]. split; [| exact G2].
      apply (hw_hle dblocks iblocks (Some g2) _ s' s'); [hle_tac| reflexivity| exact HW2].
Qed.

Theorem ul_buffer_w_ok : ul_buffer_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                           d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  intros sz Hsz. apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold gzbuffer, u_buffer. gzr.
  change (not_rw g) with (c_not_rw (alpha g)). change (g_size g) with (c_size (alpha g)).
  destruct (c_not_rw (alpha g));
    [apply hspec_ret; [exists g; split; [reflexivity|]; split; [reflexivity|]; split; [intros _; reflexivity| exact Hag]
                      | apply hle_refl]|].
  destruct (negb (c_size (alpha g) =? 0));
    [apply hspec_ret; [exists g; split; [reflexivity|]; split; [reflexivity|]; split; [intros _; reflexivity| exact Hag]
                      | apply hle_refl]|].
  destruct (sz >=? 2 ^ 31);
    [apply hspec_ret; [exists g; split; [reflexivity|]; split; [reflexivity|]; split; [intros _; reflexivity| exact Hag]
                      | apply hle_refl]|].
  apply hspec_ret; [eexists; split; [reflexivity|]; split; [reflexivity|]; split; [intros _; reflexivity| exact Hag]
                   | hle_tac].
Qed.

Theorem ul_offset_w_ok : ul_offset_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                           d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  apply urow_of_h. intros Y C g s0 mo Ho Hag.
  eapply (hspec_bind (fun _ => Some g)) with (F1 := fun _ => True).
  - unfold gzoffset, gzoffset64. gzr. destruct (not_rw g); [apply hspec_ret; [exact I| apply hle_refl]|].
    eapply (hspec_bind (fun _ => Some g)); [apply ok_lseek_h; whence_tac|].
    intros [o|e] _; apply hspec_ret; first [exact I| apply hle_refl].
  - intros r _. apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|].
    split; [exact I|]. split; [intros _; reflexivity| exact Hag].
Qed.

Theorem ul_clearerr_w_ok : ul_clearerr_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate
                             d_reset d_params d_end i_init2 i_inflate i_reset i_end ns.
Proof.
  apply urow_of_h. intros Y C g s0 mo Ho Hag.
  unfold gzclearerr, u_clearerr. gzr.
  change (not_rw g) with (c_not_rw (alpha g)).
  destruct (c_not_rw (alpha g)).
  - eapply (hspec_bind (fun f' => f')) with (F1 := fun f' => f' = Some g);
      [apply hspec_ret; [reflexivity| apply hle_refl]|].
    intros f' ->. apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g. split; [reflexivity|].
    split; [exact I|]. split; [intros _; reflexivity| exact Hag].
  - cbv zeta. change (c_mode (alpha g)) with (g_mode g).
    destruct (g_mode g =? GZ_READ).
    + eapply (hspec_bind (fun f' => f')) with
        (F1 := fun f' => exists g2, f' = Some g2 /\ alpha g2 = u_error Z_OK (cs_past 0 (cs_eof 0 (alpha g)))
                                    /\ g_again g2 = 0).
      * eapply (hspec_bind (fun g' => Some g')); [apply ok_error_hk; [hle_tac| intros m E; discriminate E]|].
        intros g2 (A2 & _ & G2 & _). apply hspec_ret; [| apply hle_refl].
        exists g2. split; [reflexivity|]. split; [exact A2| rewrite G2; exact Hag].
      * intros f' (g2 & -> & A2 & G2). apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g2.
        split; [reflexivity|]. split; [exact I|]. split; [intros _; exact A2| exact G2].
    + eapply (hspec_bind (fun f' => f')) with
        (F1 := fun f' => exists g2, f' = Some g2 /\ alpha g2 = u_error Z_OK (alpha g) /\ g_again g2 = 0).
      * eapply (hspec_bind (fun g' => Some g')); [apply ok_error_hk; [hle_tac| intros m E; discriminate E]|].
        intros g2 (A2 & _ & G2 & _). apply hspec_ret; [| apply hle_refl].
        exists g2. split; [reflexivity|]. split; [exact A2| rewrite G2; exact Hag].
      * intros f' (g2 & -> & A2 & G2). apply hspec_ret; [| apply hle_refl]. cbn [fst snd]. exists g2.
        split; [reflexivity|]. split; [exact I|]. split; [intros _; exact A2| exact G2].
Qed.

(* ------------------------------------------------------------------------- *)
(* gzopen                                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma ok_c_open_P : forall path fl mode, pspecP (c_open gops path fl mode) (fun _ => True).
Proof.
  intros path fl mode. unfold c_open. gzr.
  eapply pspecP_bind with (F1 := fun _ => True).
  { unfold g_sys_open. apply pspecP_get_bind. intros s. cbv zeta.
    destruct (open_guard s (bytes_of path) (Z.lor fl O_LARGEFILE)); [apply pspecP_unr|].
    eapply pspecP_bind; [apply (pspecP_sys ns _ _ (fun _ => True)); [apply gnodeb_open| intros; exact I]|].
    intros v _. destruct (0 <=? v); [| apply pspecP_ret; exact I].
    eapply pspecP_bind; [apply (pspecP_upd ns _ (fun _ => True)); [intros s'; reflexivity| exact I]|]. intros u _.
    apply pspecP_ret. exact I. }
  intros r _. eapply pspecP_bind with (F1 := fun _ => True).
  { destruct ((0 <=? r) && negb (Z.land fl O_CLOEXEC =? 0)); [| apply pspecP_ret; exact I].
    eapply pspecP_bind; [| intros u _; apply pspecP_ret; exact I].
    unfold g_sys_fcntl. destruct ((F_SETFD =? F_SETFD) && fd_rangeb r) eqn:Eg;
      [apply (pspecP_sys ns _ _ (fun _ => True)); [gnode_tac| intros; exact I]| apply pspecP_unr]. }
  intros u _. apply pspecP_ret. exact I.
Qed.

(** A fresh handle (no buffers, no message, no stream state) with its two blocks live: warm at the handle. *)
Lemma hw_open : forall (g : G) s, g_size g = 0 -> g_msg g = None -> s_z (g_strm g) = ZNone ->
  warm [fst (fst (fst (g_path g))); fst (fst (g_self g))] (Prog.ps_m (gs_p s)) ->
  fst (fst (fst (g_path g))) <> fst (fst (g_self g)) -> hw (Some g) s.
Proof.
  intros g s Es Em Ez W N.
  assert (E : wslots (Some g) = [fst (fst (g_self g)); fst (fst (fst (g_path g)))]).
  { rewrite (wslots_eq dblocks iblocks g), Es, Em, Ez. reflexivity. }
  split; [| split].
  - apply (wh_of dblocks iblocks (Some g) _ s W).
    + constructor; [intros [H|[]]; exact (N (eq_sym H))| constructor; [intros []| constructor]].
    + intros x. rewrite E. cbn [In]. tauto.
    + rewrite E. reflexivity.
  - intros _. exact Em.
  - intros _. exact Ez.
Qed.

(** gzopen from a warm heap with no block live: a handle comes back warm at it (NULL: nothing said). *)
Theorem ok_gzopen_w : forall path mode s0, zlen path + 1 <= WARM_N -> warm [] (Prog.ps_m (gs_p s0)) ->
  ospecP ns (fun s _ => s = s0) (gzopen gops path mode)
    (fun r s _ => match r with Some g => wh (Some g) s | None => True end).
Proof.
  intros path mode s0 Hp W0. unfold gzopen, gz_open. gzr.
  (* the failure paths free warm blocks, so they reach no node *)
  assert (NONE : forall (S : list Malloc.cptr) s (p : gptr), warm S (Prog.ps_m (gs_p s)) -> In (fst (fst p)) S ->
            ospecP ns (fun s' _ => s' = s) (mbind (g_free (Some p)) (fun _ => mret (@None G)))
              (fun r s _ => match r with Some g => wh (Some g) s | None => True end)).
  { intros S s p W Hin. eapply ospecP_bind; [exact (ok_free_w ns S s p W Hin)|]. intros u.
    apply ospecP_ret. intros s' mo _. exact I. }
  eapply ospecP_bind.
  { apply (U_MALLOC_W [] s0 GZ_STATE_SIZE W0); [cbn; unfold WARM_L; lia| unfold GZ_STATE_SIZE, WARM_N; lia]. }
  intros sp. apply ospecP_pointwise. intros s1 mo1 (p & -> & _ & W1). cbv beta iota.
  assert (NONE1 : ospecP ns (fun s' mo' => s' = s1 /\ mo' = mo1) (mbind (g_free (Some p)) (fun _ => mret (@None G)))
                    (fun r s _ => match r with Some g => wh (Some g) s | None => True end)).
  { eapply ospecP_pre; [exact (NONE _ s1 p W1 (or_introl eq_refl))| intros s mo [-> _]; reflexivity]. }
  destruct (parse_mode mode mode0) as [pm|]; [| exact NONE1].
  destruct (pm_mode pm =? GZ_NONE); [exact NONE1|].
  (* 1.4 (O4): reading with 'T', writing or appending with 'G' *)
  destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 1)); [exact NONE1|].
  destruct (negb (pm_mode pm =? GZ_READ) && (pm_direct pm =? -1)); [exact NONE1|].
  cbv zeta.
  eapply ospecP_bind.
  { eapply ospecP_pre;
      [apply (U_MALLOC_W [fst (fst p)] s1 (zlen path + 1) W1); [cbn; unfold WARM_L; lia| unfold zlen in *; lia]|].
    intros s mo [-> _]. reflexivity. }
  intros pp. apply ospecP_pointwise. intros s2 mo2 (q & -> & Nq & W2). cbv beta iota.
  eapply ospecP_bind with (Q1 := fun _ s _ => gs_p s = gs_p s2).
  { change (-1 =? -1) with true. cbv iota.
    eapply ospecP_pre; [eapply ospecP_post; [exact (ok_c_open_P path _ 438 (gs_p s2))| intros r s mo [_ E]; exact E]| intros s mo [-> _]; reflexivity]. }
  intros rfd. apply ospecP_pointwise. intros s3 mo3 E3.
  assert (W3 : warm (fst (fst q) :: [fst (fst p)]) (Prog.ps_m (gs_p s3))) by (rewrite E3; exact W2).
  assert (NE : fst (fst p) <> fst (fst q)) by (intros H; apply Nq; left; exact H).
  destruct rfd as [fd'|e]; cbv beta iota.
  2:{ eapply ospecP_bind;
        [eapply ospecP_pre; [exact (ok_free_w ns _ s3 q W3 (or_introl eq_refl))| intros s mo [-> _]; reflexivity]|].
      intros u. apply ospecP_pointwise. intros s4 mo4 (W4 & _ & _).
      eapply ospecP_pre; [apply (NONE _ s4 p W4)| intros s mo [-> _]; reflexivity].
      apply in_in_remove; [exact NE| right; left; reflexivity]. }
  match goal with |- ospecP _ _ (mbind (if _ then _ else mret ?x) _) _ => set (g0 := x) end.
  assert (HW0 : hw (Some g0) s3).
  { apply hw_open; [reflexivity| reflexivity| reflexivity| rewrite E3; exact W2|].
    intros H. apply Nq. left. symmetry. exact H. }
  apply ospecP_pre with (P := fun s _ => hw (Some g0) s); [| intros s mo [-> _]; exact HW0].
  apply ospecP_post with (Q := fun r s _ => True /\ hw r s);
    [| intros r s mo [_ HW]; destruct r as [g|]; [exact (proj1 HW)| exact I]].
  match goal with |- ospecP _ _ ?m _ => change (hspec (fun r => r) (Some g0) m (fun _ => True)) end.
  eapply (hspec_bind (fun g1 => Some g1)) with (F1 := fun _ => True).
  { destruct (pm_mode pm =? GZ_APPEND).
    - eapply (hspec_bind (fun _ => Some g0)); [apply ok_lseek_h; whence_tac|]. intros _ _. apply hspec_ret; [exact I| hle_tac].
    - apply hspec_ret; [exact I| apply hle_refl]. }
  intros g1 _.
  eapply (hspec_bind (fun g2 => Some g2)) with (F1 := fun _ => True).
  { destruct (g_mode g1 =? GZ_READ).
    - eapply (hspec_bind (fun _ => Some g1)); [apply ok_lseek_h; whence_tac|]. intros r _. apply hspec_ret; [exact I| hle_tac].
    - apply hspec_ret; [exact I| apply hle_refl]. }
  intros g2 _.
  eapply (hspec_bind (fun g3 => Some g3)); [apply ok_reset_h|]. intros g3 _. apply hspec_ret; [exact I| apply hle_refl].
Qed.

End ReadW.
