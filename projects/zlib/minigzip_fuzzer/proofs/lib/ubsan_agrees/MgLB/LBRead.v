(*         (H_NOMEM P2, 2026-11-03): ported from        's generic GzLB (gzio,           k1t) to minigzip's
   gzopsMg (GzStW's file calls, the sealed open, GzModelsRS's deflate side) by                         ;
   hand edits after the port are marked [        P2]. *)
(** * GzLB.LBRead — no ENOMEM along the gz layer's read side and gzlib's calls, at the live budget
    (NOENOMEM_TREE_A step 3, item 4; owner pc-inflate)

    In port-small's form (GzLB/LBHandle): from [hinv Y GZ_READ (Some g)] every path of the read side ends in [hinv] at
    the handle it returns, and every node on the way keeps the budget (GzLB/LBLogicS' [mspecLS]).  The API calls hold
    at every mode: at a handle that is not a read handle the entry test returns at once.  gzlib's calls hold at every
    mode directly.
    - [hinv_fields]: a field update that keeps the fields [hb] and [hshape] read keeps [hinv] (each field by
      computation).
    - Taken as section hypotheses, port-small's item 3: gz_load, gz_avail and gz_look at [hinv Y GZ_READ]
      ([H_LOAD], [H_AVAIL], [H_LOOK]).  gz_error and gz_reset are LBHandle's [gz_error_LS] and [gz_reset_LS].
    - The inflate model is generic, as in GzEqStmt (port-small's header): inflate, in the allocator's monad (it
      allocates its window), keeps the handle within the budget with its new state's blocks, and its message is
      short ([I_INFL]); [I_BND] bounds the blocks (for gz_error).
    - Here: gz_decomp, gz_fetch, gz_skip, gz_skip_pending and gz_read with their loops; the API calls gzread,
      gzfread, gzgetc / gzgetc_, gzungetc, gzgets and gzdirect; gzlib's gzbuffer, gzrewind, gzseek64 / gzseek,
      gzoffset64 / gzoffset and gzclearerr (gztell, gzeof and gzerror are pure). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe Malloc Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzProg GzModelsRS GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBDrv LBInst LBBase LBHandle.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section LBR.
(** port-small's inflate-generic header (GzLB/LBHandle; GzEqStmt's inflate model, with [ISof] implicit). *)
Context {CE__ : Ceiling}.
Context {ISof : Type -> Type}.
Variable i_init2_of : forall (St ptr : Type),
  (Z -> Monad.M St (option ptr)) -> (option ptr -> Monad.M St unit) -> (ptr -> Z -> Monad.M St (list Z)) ->
  Monad.M St (ISof ptr + Z).
Variable i_inflate_of : forall (St ptr : Type), (Z -> Monad.M St (option ptr)) -> (ptr -> Z -> Monad.M St (list Z)) -> ISof ptr -> list Z -> Z -> Monad.M St (ISof ptr * Z * list Z * Z * option (list Z)).
Variable i_reset_of : forall ptr : Type, ISof ptr -> ISof ptr.
Variable i_end_of : forall (St ptr : Type), (option ptr -> Monad.M St unit) -> ISof ptr -> Monad.M St Z.
Variable ibl : ISof gptr -> list (gptr * Z).
Variable iok : ISof gptr -> Prop.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

(** The inflate model's facts used here (port-small's names): its blocks are bounded, inflate keeps them, and its
    message is short. *)
Hypothesis I_BND : forall i, iok i -> (length (ibl i) <= 6)%nat /\ Forall (fun xb => 0 <= snd xb) (ibl i)
  /\ szsumG (map gpz (ibl i)) <= 131072.
Local Notation G := (gzst gptr GDS (ISof gptr)).
Local Notation gops := (LBHandle.gops i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation hinv := (LBHandle.hinv ibl iok).
Local Notation zbl := (LBHandle.zbl ibl).
Local Notation mLS := (mspecLS LBUDGET).
Local Notation RI g Y := (hinv Y GZ_READ (Some g)).

(** inflate (in the allocator's monad: it allocates its window on its first output) keeps the handle within the
    budget with the new state's blocks, and its message is short. *)
Hypothesis I_INFL : forall Y (g : G) i inb ao, s_z (g_strm g) = ZInf i ->
  mLS (RI g Y) (i_inflate_of GSt gptr g_malloc g_fresh i inb ao)
    (fun r s mo => (forall m, snd r = Some m -> zlen m <= 4096) /\ RI (set_z (ZInf (fst (fst (fst (fst r))))) g) Y s mo).

(* ------------------------------------------------------------------------- *)
(* Field updates                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma hinv_fields : forall Y md (g g' : G) s mo,
  g_self g' = g_self g -> g_size g' = g_size g -> b_ptr (g_in g') = b_ptr (g_in g) ->
  b_ptr (g_out g') = b_ptr (g_out g) -> g_mode g' = g_mode g -> g_path g' = g_path g -> g_msg g' = g_msg g ->
  zbl (s_z (g_strm g')) = zbl (s_z (g_strm g)) -> g_err g' = g_err g -> g_want g' = g_want g ->
  g_direct g' = g_direct g -> (s_z (g_strm g') = ZNone <-> s_z (g_strm g) = ZNone) ->
  ((forall i, s_z (g_strm g) = ZInf i -> iok i) -> forall i, s_z (g_strm g') = ZInf i -> iok i) ->
  hinv Y md (Some g) s mo -> hinv Y md (Some g') s mo.
Proof.
  intros Y md g g' s mo E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 H.
  apply (hinv_upd ibl iok Y md g g' s mo); [| | exact H].
  - unfold hb, hpre, hpost, bufbl, gbufz, insz, outsz. rewrite E1, E2, E3, E4, E5, E6, E7, E8. reflexivity.
  - intros (M & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8). unfold hshape.
    rewrite E5, E7, E9, E2, E10, E11, E4, E6.
    refine (conj M (conj S1 (conj _ (conj S3 (conj S4 (conj _ (conj S6 (conj S7 (E13 S8))))))))).
    + intros Hz. apply E12. exact (S2 Hz).
    + intros Hr Hd. destruct (S5 Hr Hd) as [Ho Hz]. split; [exact Ho| apply E12; exact Hz].
Qed.

(** The same zlib state written back. *)
Lemma hinv_setz_same : forall Y md (g : G) z s mo, s_z (g_strm g) = z ->
  hinv Y md (Some g) s mo -> hinv Y md (Some (set_z z g)) s mo.
Proof.
  intros Y md g z s mo Ez H. refine (hinv_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H); try reflexivity.
  - cbn [set_z set_strm g_strm s_z]. rewrite Ez. reflexivity.
  - cbn [set_z set_strm g_strm s_z]. rewrite Ez. apply iff_refl.
  - cbn [set_z set_strm g_strm s_z]. rewrite Ez. intros K. exact K.
Qed.

(** A new inflate state with the old one's blocks. *)
Lemma hinv_setz_inf : forall Y md (g : G) i i' s mo, s_z (g_strm g) = ZInf i -> ibl i' = ibl i -> (iok i -> iok i') ->
  hinv Y md (Some g) s mo -> hinv Y md (Some (set_z (ZInf i') g)) s mo.
Proof.
  intros Y md g i i' s mo Ez Ei Ek H. refine (hinv_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H); try reflexivity.
  - cbn [set_z set_strm g_strm s_z LBHandle.zbl]. rewrite Ez. cbn [LBHandle.zbl]. exact Ei.
  - cbn [set_z set_strm g_strm s_z]. rewrite Ez. split; intros C; discriminate C.
  - cbn [set_z set_strm g_strm s_z]. intros K i0 E0. injection E0 as E0. subst i0. exact (Ek (K i Ez)).
Qed.

(** At a handle of mode [md], the entry tests of the other side fail. *)
Lemma nr_of : forall md (g : G), md <> GZ_READ -> hshape iok md g -> not_reading g = true.
Proof.
  intros md g Hm (EM & _). unfold not_reading. rewrite EM. apply Z.eqb_neq in Hm. rewrite Hm. reflexivity.
Qed.

Lemma mode_nr : forall md (g : G), md <> GZ_READ -> hshape iok md g -> (g_mode g =? GZ_READ) = false.
Proof. intros md g Hm (EM & _). rewrite EM. apply Z.eqb_neq. exact Hm. Qed.

Local Ltac hf H := refine (hinv_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H);
  first [reflexivity | exact (fun K => K) | apply iff_refl].
Local Ltac dif := match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end.
Local Ltac rt := apply mspecLS_ret; let s := fresh "s" in let mo := fresh "mo" in let H := fresh "H" in
                 intros s mo H; exact H.

(** port-small's item 3, at [hinv Y GZ_READ]. *)
Hypothesis H_LOAD : forall Y (g : G) len,
  mLS (hinv Y GZ_READ (Some g)) (gz_load gops gfuel g len) (fun r => hinv Y GZ_READ (Some (fst (fst r)))).
Hypothesis H_AVAIL : forall Y (g : G),
  mLS (hinv Y GZ_READ (Some g)) (gz_avail gops gfuel g) (fun r => hinv Y GZ_READ (Some (fst r))).
Hypothesis H_LOOK : forall Y (g : G),
  mLS (hinv Y GZ_READ (Some g)) (gz_look gops gfuel g) (fun r => hinv Y GZ_READ (Some (fst r))).

Lemma H_ERRb : forall Y md (g : G) e msg, (forall m, msg = Some m -> zlen m <= 4096) ->
  mLS (hinv Y md (Some g)) (gz_error gops g e msg) (fun g' => hinv Y md (Some g')).
Proof.
  intros Y md g e msg HM. eapply mspecLS_post.
  - eapply gz_error_LS; first [exact I_BND | exact HM].
  - intros g' s mo [H _]. exact H.
Qed.

Lemma H_ERR : forall Y md (g : G) e msg, (forall m, msg = Some m -> zlen m < 64) ->
  mLS (hinv Y md (Some g)) (gz_error gops g e msg) (fun g' => hinv Y md (Some g')).
Proof. intros Y md g e msg HM. apply H_ERRb. intros m Em. pose proof (HM m Em). lia. Qed.

Local Ltac gzr := cbn [LBHandle.gops gbind gret gunr gzopsMg gmalloc gfree gfresh gi_inflate gi_reset gstrerror] in *.

(*        (zlib 1.4): gz_error at a read handle [g] with one of the model's messages: none, a short constant, a
   constant within the bound, or strerror's (musl's table, at most 46 bytes). *)
Local Ltac herr g := first
  [ apply (H_ERR _ GZ_READ g); intros m Em; discriminate Em
  | apply (H_ERR _ GZ_READ g); intros m Em; injection Em as <-; vm_compute; reflexivity
  | apply (H_ERRb _ GZ_READ g); intros m Em; injection Em as <-;
    first [ match goal with |- zlen (GzStrerrorW.gm_strerrorW ?e) <= _ =>
              pose proof (GzStrerrorW.gm_strerrorW_len e); lia end
          | vm_compute; discriminate ] ].

(** 1.4: past a reading API's entry check a stall is cleared (gz_error(Z_OK)). *)
Lemma read_unstall_LS : forall (g : G) Y, mLS (RI g Y) (read_unstall gops g) (fun g' => RI g' Y).
Proof. intros g Y. unfold read_unstall. gzr. dif; [herr g| rt]. Qed.

(* ------------------------------------------------------------------------- *)
(* gz_decomp                                                                 *)
(* ------------------------------------------------------------------------- *)

(* 1.4: the loop carries avail_out at entry ([had]) and the previous answer ([rprev]); its result is the answer *)
Lemma gz_decomp_loop_LS : forall n (g : G) user acc had rprev Y,
  mLS (RI g Y) (gz_decomp_loop gops gfuel n g user acc had rprev) (fun r => RI (fst (fst r)) Y).
Proof.
  induction n as [|n IH]; intros g user acc had rprev Y; cbn [gz_decomp_loop]; gzr; [apply mspecLS_munr|].
  eapply mspecLS_bind with (Q1 := fun p => RI (fst p) Y).
  { dif; [exact (H_AVAIL Y g)| rt]. }
  intros [g1 r1]. cbv beta iota. cbn [fst].
  destruct (r1 =? -1); [rt|].
  dif.
  { eapply mspecLS_bind with (Q1 := fun g' => RI g' Y).
    { dif; [herr g1| rt]. }
    intros g'. rt. }
  destruct (s_z (g_strm g1)) as [|d|is] eqn:Ez; [apply mspecLS_munr| apply mspecLS_munr|].
  eapply mspecLS_bind; [exact (I_INFL Y g1 is (in_avail g1) (s_aout (g_strm g1)) Ez)|].
  intros [[[[is' used] outb] rc] zmsg]. cbn [fst snd]. apply mspecLS_pure_l. intros Im.
  cbv beta iota zeta.
  destruct user; cbv beta iota zeta;
    (* 1.4: any output clears [junk] *)
    match goal with |- context [if ?c then set_junk 0 _ else _] => destruct c end;
    repeat dif;
    first
    [ eapply mspecLS_bind;
        [ eapply mspecLS_pre;
            [ first
              [ apply (H_ERR Y GZ_READ); intros m Em; injection Em as <-; vm_compute; reflexivity
              | apply (H_ERRb Y GZ_READ); intros m Em; injection Em as <-;
                destruct zmsg as [m0|]; [exact (Im m0 eq_refl)| vm_compute; discriminate] ]
            | intros s mo H; hf H ]
        | intros g'; rt ]
    | eapply mspecLS_pre; [apply IH| intros s mo H; hf H]
    | apply mspecLS_ret; intros s mo H; cbn [fst]; hf H ].
Qed.

Lemma gz_decomp_LS : forall (g : G) user Y,
  mLS (RI g Y) (gz_decomp gops gfuel g user) (fun r => RI (fst (fst r)) Y).
Proof.
  intros g user Y. unfold gz_decomp. gzr. cbv zeta.
  eapply mspecLS_bind; [exact (gz_decomp_loop_LS gfuel g user [] (s_aout (g_strm g)) Z_OK Y)|].
  intros [[g1 acc] rc]. cbv beta iota zeta. cbn [fst].
  destruct user; dif; apply mspecLS_ret; intros s mo H; cbn [fst]; hf H.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_fetch, gz_skip                                                         *)
(* ------------------------------------------------------------------------- *)

Lemma gz_fetch_loop_LS : forall n (g : G) Y,
  mLS (RI g Y) (gz_fetch_loop gops gfuel n g) (fun r => RI (fst r) Y).
Proof.
  induction n as [|n IH]; intros g Y; cbn [gz_fetch_loop]; gzr; [apply mspecLS_munr|].
  eapply mspecLS_bind with (Q1 := fun p => RI (fst (fst p)) Y).
  { dif.
    - eapply mspecLS_bind; [exact (H_LOOK Y g)|]. intros [ga ra]. cbv beta iota. cbn [fst].
      dif; [rt|]. dif; rt.
    - dif.
      + eapply mspecLS_bind; [exact (H_LOAD Y g (g_size g * 2))|]. intros [[ga got] ra]. cbv beta iota. cbn [fst].
        (* (a model edition marks the failed read after some bytes [unr]: one more test, then a dead leaf) *)
        dif; repeat dif; first [apply mspecLS_munr | apply mspecLS_ret; intros s mo H; cbn [fst]; hf H].
      + dif.
        * cbv zeta. eapply mspecLS_bind.
          { eapply mspecLS_pre; [exact (gz_decomp_LS (set_nout 0 (set_aout (g_size g * 2) g)) false Y)|].
            intros s mo H. hf H. }
          intros [[gb x] rb]. cbv beta iota. cbn [fst].
          dif; rt.
        * (* 1.4: an unknown [how] *)
          eapply mspecLS_bind; [herr g|]. intros g'. rt. }
  intros [[g1 r1] done]. cbv beta iota. cbn [fst].
  destruct done; [rt|].
  dif; [exact (IH g1 Y)| rt].
Qed.

Lemma gz_fetch_LS : forall (g : G) Y, mLS (RI g Y) (gz_fetch gops gfuel g) (fun r => RI (fst r) Y).
Proof.
  (* 1.4: after a serious error (unless a stall) gz_fetch returns -1 at once *)
  intros g Y. unfold gz_fetch. gzr. dif; [rt| exact (gz_fetch_loop_LS gfuel g Y)].
Qed.

(* 1.4: gz_skip takes no length (it works off the handle's skip, through gz_skip_have) *)
Lemma gz_skip_loop_LS : forall n (g : G) Y,
  mLS (RI g Y) (gz_skip_loop gops gfuel n g) (fun r => RI (fst r) Y).
Proof.
  induction n as [|n IH]; intros g Y; cbn [gz_skip_loop]; gzr; [apply mspecLS_munr|].
  eapply mspecLS_bind with (Q1 := fun p => RI (fst (fst p)) Y).
  { dif.
    - apply mspecLS_ret. intros s mo H. cbn [fst]. hf H.
    - dif.
      + eapply mspecLS_bind with (Q1 := fun g' => RI g' Y).
        { dif; [herr g| rt]. }
        intros g'. apply mspecLS_ret. intros s mo H. cbn [fst]. hf H.
      + eapply mspecLS_bind; [exact (gz_fetch_LS g Y)|]. intros [ga ra]. cbv beta iota. cbn [fst].
        dif; rt. }
  intros [[g1 r] stop]. cbv beta iota. cbn [fst].
  destruct stop; [rt|].
  dif; [rt| exact (IH g1 Y)].
Qed.

Lemma gz_skip_LS : forall (g : G) Y, mLS (RI g Y) (gz_skip gops gfuel g) (fun r => RI (fst r) Y).
Proof. intros g Y. unfold gz_skip. exact (gz_skip_loop_LS gfuel g Y). Qed.

Lemma gz_skip_pending_LS : forall (g : G) Y,
  mLS (RI g Y) (gz_skip_pending gops gfuel g) (fun r => RI (fst r) Y).
Proof.
  intros g Y. unfold gz_skip_pending. gzr. dif; [exact (gz_skip_LS g Y)| rt].
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_read                                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma gz_read_loop_LS : forall n (g : G) len acc Y,
  mLS (RI g Y) (gz_read_loop gops gfuel n g len acc) (fun r => RI (fst (fst r)) Y).
Proof.
  induction n as [|n IH]; intros g len acc Y; cbn [gz_read_loop]; gzr; [apply mspecLS_munr|].
  cbv zeta.
  dif.
  - dif; [apply mspecLS_ret; intros s mo H; cbn [fst]; hf H|].
    eapply mspecLS_pre; [apply IH|]. intros s mo H. hf H.
  - dif.
    { (* 1.4: at the end of input inside a gzip member with no error yet, "unexpected end of file" *)
      eapply mspecLS_bind with (Q1 := fun g' => RI g' Y).
      { dif; [herr g| rt]. }
      intros g'. rt. }
    dif.
    { eapply mspecLS_bind; [exact (gz_fetch_LS g Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
      dif; [rt| exact (IH g1 len acc Y)]. }
    dif.
    + (* 1.4: the bytes read count even on a failure *)
      eapply mspecLS_bind; [exact (H_LOAD Y g (Z.min len UINT_MAX))|]. intros [[g1 got] r1].
      cbv beta iota zeta. cbn [fst].
      dif; [apply mspecLS_ret; intros s mo H; cbn [fst]; hf H|].
      eapply mspecLS_pre; [apply IH|]. intros s mo H. hf H.
    + eapply mspecLS_bind.
      { eapply mspecLS_pre; [exact (gz_decomp_LS (set_aout (Z.min len UINT_MAX) g) true Y)|]. intros s mo H. hf H. }
      intros [[g1 got] r1]. cbv beta iota zeta. cbn [fst].
      dif; [apply mspecLS_ret; intros s mo H; cbn [fst]; hf H|].
      eapply mspecLS_pre; [apply IH|]. intros s mo H. hf H.
Qed.

Lemma gz_read_LS : forall (g : G) len Y, mLS (RI g Y) (gz_read gops gfuel g len) (fun r => RI (fst r) Y).
Proof.
  intros g len Y. unfold gz_read. gzr.
  dif; [rt|].
  eapply mspecLS_bind; [exact (gz_skip_pending_LS g Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
  dif; [rt|].
  eapply mspecLS_bind; [exact (gz_read_loop_LS gfuel g1 len [] Y)|]. intros [[g2 got] lft]. cbv beta iota.
  (* 1.4: [past] is set when bytes were still wanted at end of file *)
  apply mspecLS_ret. intros s mo H. cbn [fst] in H |- *.
  destruct (negb (lft =? 0) && negb (g_eof g2 =? 0)); [hf H| exact H].
Qed.

(* ------------------------------------------------------------------------- *)
(* The read API at a read handle                                             *)
(* ------------------------------------------------------------------------- *)

Lemma lb_gzread : forall f len Y,
  mLS (hinv Y GZ_READ f) (gzread gops gfuel f len) (fun r => hinv Y GZ_READ (fst (fst r))).
Proof.
  intros [g|] len Y; unfold gzread; gzr; [| rt].
  dif; [rt|].
  eapply mspecLS_bind; [exact (read_unstall_LS g Y)|]. intros gu.
  dif.
  - (* 1.4: a pending serious error is kept *)
    eapply mspecLS_bind with (Q1 := fun g' => RI g' Y).
    { dif; [herr gu| rt]. }
    intros g'. rt.
  - eapply mspecLS_bind; [exact (gz_read_LS gu len Y)|]. intros [g1 got]. cbv beta iota zeta. cbn [fst].
    dif; [rt|].
    dif; [| rt].
    (* 1.4: a stall after some input but no output *)
    eapply mspecLS_bind; [herr g1|]. intros g'. rt.
Qed.

Lemma lb_gzfread : forall size nitems f Y,
  mLS (hinv Y GZ_READ f) (gzfread gops gfuel size nitems f) (fun r => hinv Y GZ_READ (fst (fst r))).
Proof.
  intros size nitems [g|] Y; unfold gzfread; gzr; [| rt].
  dif; [rt|].
  eapply mspecLS_bind; [exact (read_unstall_LS g Y)|]. intros gu.
  cbv zeta. dif.
  - eapply mspecLS_bind with (Q1 := fun g' => RI g' Y).
    { dif; [herr gu| rt]. }
    intros g'. rt.
  - dif; [rt|].
    eapply mspecLS_bind; [exact (gz_read_LS gu ((nitems * size) mod 2 ^ 64) Y)|]. intros [g1 got]. cbv beta iota.
    rt.
Qed.

Lemma lb_gzgetc : forall f Y, mLS (hinv Y GZ_READ f) (gzgetc gops gfuel f) (fun r => hinv Y GZ_READ (fst r)).
Proof.
  intros [g|] Y; unfold gzgetc; gzr; [| rt].
  dif; [rt|].
  eapply mspecLS_bind; [exact (read_unstall_LS g Y)|]. intros gu.
  dif.
  - cbv zeta. apply mspecLS_ret. intros s mo H. cbn [fst]. hf H.
  - eapply mspecLS_bind; [exact (gz_read_LS gu 1 Y)|]. intros [g1 got]. cbv beta iota. rt.
Qed.

Lemma lb_gzungetc : forall c f Y,
  mLS (hinv Y GZ_READ f) (gzungetc gops gfuel c f) (fun r => hinv Y GZ_READ (fst r)).
Proof.
  intros c [g|] Y; unfold gzungetc; gzr; [| rt].
  dif; [rt|].
  eapply mspecLS_bind with (Q1 := fun g0 => hinv Y GZ_READ (Some g0)).
  { dif.
    - eapply mspecLS_bind; [exact (H_LOOK Y g)|]. intros [g' x]. cbv beta iota. rt.
    - rt. }
  intros gl. dif; [rt|].
  eapply mspecLS_bind; [exact (read_unstall_LS gl Y)|]. intros g0.
  eapply mspecLS_bind; [exact (gz_skip_pending_LS g0 Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
  dif; [rt|].
  dif; [rt|].
  cbv zeta.
  dif.
  - apply mspecLS_ret. intros s mo H. cbn [fst]. hf H.
  - dif.
    + (* 1.4: a pending serious error is kept *)
      eapply mspecLS_bind with (Q1 := fun g' => RI g' Y).
      { dif; [herr g1| rt]. }
      intros g'. rt.
    + apply mspecLS_ret. intros s mo H. cbn [fst].
      destruct (x_next (g_x g1) =? 0); hf H.
Qed.

Lemma gzgets_loop_LS : forall n (g : G) left acc Y,
  mLS (RI g Y) (gzgets_loop gops gfuel n g left acc) (fun r => RI (fst (fst r)) Y).
Proof.
  induction n as [|n IH]; intros g left acc Y; cbn [gzgets_loop]; gzr; [apply mspecLS_munr|].
  eapply mspecLS_bind with (Q1 := fun p => RI (fst p) Y).
  { dif; [exact (gz_fetch_LS g Y)| rt]. }
  intros [g1 r1]. cbv beta iota. cbn [fst].
  dif; [rt|].
  dif; [apply mspecLS_ret; intros s mo H; cbn [fst]; hf H|].
  cbv zeta.
  match goal with |- context [let '(k', eol) := ?e in _] => destruct e as [k' eol] end.
  cbv beta iota zeta.
  dif.
  - eapply mspecLS_pre; [apply IH|]. intros s mo H. hf H.
  - apply mspecLS_ret. intros s mo H. cbn [fst]. hf H.
Qed.

Lemma lb_gzgets : forall f len Y,
  mLS (hinv Y GZ_READ f) (gzgets gops gfuel f len) (fun r => hinv Y GZ_READ (fst r)).
Proof.
  intros [g|] len Y; unfold gzgets; gzr; [| rt].
  dif; [rt|].
  dif; [rt|].
  eapply mspecLS_bind; [exact (read_unstall_LS g Y)|]. intros gu.
  eapply mspecLS_bind; [exact (gz_skip_pending_LS gu Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
  dif; [rt|].
  dif; [rt|].
  eapply mspecLS_bind; [exact (gzgets_loop_LS gfuel g1 (len - 1) [] Y)|]. intros [[g2 got] failed]. cbv beta iota.
  (* 1.4: a failed fetch that left no output ends the loop with what was copied *)
  first [rt | destruct failed; rt].
Qed.

Lemma lb_gzdirect : forall f Y, mLS (hinv Y GZ_READ f) (gzdirect gops gfuel f) (fun r => hinv Y GZ_READ (fst r)).
Proof.
  intros [g|] Y; unfold gzdirect; gzr; [| rt].
  eapply mspecLS_bind with (Q1 := fun g0 => hinv Y GZ_READ (Some g0)).
  { dif.
    - (* 1.4: a pending skip is applied to what the look buffered (gz_skip_have) *)
      eapply mspecLS_bind; [exact (H_LOOK Y g)|]. intros [g' x]. cbv beta iota.
      apply mspecLS_ret. intros s mo H. cbv beta. cbn [fst] in H. hf H.
    - rt. }
  intros g0. rt.
Qed.

(* ------------------------------------------------------------------------- *)
(* The read API at every mode (port-small's form)                            *)
(* ------------------------------------------------------------------------- *)

Lemma gzread_LS : forall Y md f len,
  mLS (hinv Y md f) (gzread gops gfuel f len) (fun r => hinv Y md (fst (fst r))).
Proof.
  intros Y md f len. destruct (Z.eq_dec md GZ_READ) as [->|Hm]; [exact (lb_gzread f len Y)|].
  apply hinv_pure. intros YB SH. destruct f as [g|]; unfold gzread; gzr.
  - rewrite (nr_of _ g Hm (SH g eq_refl)). apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
  - apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
Qed.

Lemma gzfread_LS : forall Y md f size nitems,
  mLS (hinv Y md f) (gzfread gops gfuel size nitems f) (fun r => hinv Y md (fst (fst r))).
Proof.
  intros Y md f size nitems. destruct (Z.eq_dec md GZ_READ) as [->|Hm]; [exact (lb_gzfread size nitems f Y)|].
  apply hinv_pure. intros YB SH. destruct f as [g|]; unfold gzfread; gzr.
  - rewrite (nr_of _ g Hm (SH g eq_refl)). apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
  - apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
Qed.

Lemma gzgetc_LS : forall Y md f,
  mLS (hinv Y md f) (gzgetc gops gfuel f) (fun r => hinv Y md (fst r)).
Proof.
  intros Y md f. destruct (Z.eq_dec md GZ_READ) as [->|Hm]; [exact (lb_gzgetc f Y)|].
  apply hinv_pure. intros YB SH. destruct f as [g|]; unfold gzgetc; gzr.
  - rewrite (nr_of _ g Hm (SH g eq_refl)). apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
  - apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
Qed.

Lemma gzgetc__LS : forall Y md f,
  mLS (hinv Y md f) (gzgetc_ gops gfuel f) (fun r => hinv Y md (fst r)).
Proof. intros Y md f. unfold gzgetc_. exact (gzgetc_LS Y md f). Qed.

Lemma gzungetc_LS : forall Y md f c,
  mLS (hinv Y md f) (gzungetc gops gfuel c f) (fun r => hinv Y md (fst r)).
Proof.
  intros Y md f c. destruct (Z.eq_dec md GZ_READ) as [->|Hm]; [exact (lb_gzungetc c f Y)|].
  apply hinv_pure. intros YB SH. destruct f as [g|]; unfold gzungetc; gzr.
  - (* 1.4: the mode test comes first *)
    rewrite (mode_nr _ g Hm (SH g eq_refl)). cbn [negb].
    apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
  - apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
Qed.

Lemma gzgets_LS : forall Y md f len,
  mLS (hinv Y md f) (gzgets gops gfuel f len) (fun r => hinv Y md (fst r)).
Proof.
  intros Y md f len. destruct (Z.eq_dec md GZ_READ) as [->|Hm]; [exact (lb_gzgets f len Y)|].
  apply hinv_pure. intros YB SH. destruct f as [g|]; unfold gzgets; gzr.
  - destruct (len <? 1); [apply mspecLS_ret; intros s mo H; apply hinv_intro; assumption|].
    rewrite (nr_of _ g Hm (SH g eq_refl)). apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
  - apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
Qed.

Lemma gzdirect_LS : forall Y md f,
  mLS (hinv Y md f) (gzdirect gops gfuel f) (fun r => hinv Y md (fst r)).
Proof.
  intros Y md f. destruct (Z.eq_dec md GZ_READ) as [->|Hm]; [exact (lb_gzdirect f Y)|].
  apply hinv_pure. intros YB SH. destruct f as [g|]; unfold gzdirect; gzr.
  - rewrite (mode_nr _ g Hm (SH g eq_refl)). cbn [andb].
    eapply mspecLS_bind with (Q1 := fun g0 s mo => g0 = g /\ QIp (hbo ibl (Some g) ++ Y) s mo).
    { apply mspecLS_ret. intros s mo H. split; [reflexivity| exact H]. }
    intros g0. apply mspecLS_pure_l. intros ->. apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
  - apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* gzlib's calls, at every mode                                              *)
(* ------------------------------------------------------------------------- *)

(** gzbuffer's size: the harness's [size] byte gives at most 255 ([GzioDecode]); the handle allows 8192. *)
Lemma gzbuffer_LS : forall Y md f size, size <= 8192 ->
  mLS (hinv Y md f) (gzbuffer gops f size) (fun r => hinv Y md (fst r)).
Proof.
  intros Y md [g|] size Hs; unfold gzbuffer; gzr; [| rt].
  dif; [rt|].
  destruct (Z.eqb_spec (g_size g) 0) as [E|E]; cbn [negb]; [| rt].
  dif; [rt|].
  apply mspecLS_ret. intros s mo H. cbn [fst].
  apply (hinv_upd ibl iok Y md g); [reflexivity| |exact H].
  intros (M & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8). unfold hshape.
  cbn [set_want g_mode g_msg g_err g_size g_strm g_want g_direct g_out g_path].
  refine (conj M (conj S1 (conj S2 (conj _ (conj _ (conj S5 (conj S6 (conj S7 S8)))))))).
  - lia.
  - left. exact E.
Qed.

Lemma gzrewind_st_LS : forall Y md (g : G),
  mLS (hinv Y md (Some g)) (gzrewind_st gops g) (fun r => hinv Y md (Some (fst r))).
Proof.
  intros Y md g. unfold gzrewind_st. gzr.
  dif; [rt|].
  eapply mspecLS_bind; [apply frame_hinv; intros X; apply c_lseek_LS|]. intros [o|e]; cbv beta iota.
  - eapply mspecLS_bind; [eapply gz_reset_LS; try exact I_BND|]. intros g'. rt.
  - rt.
Qed.

Lemma gzrewind_LS : forall Y md f, mLS (hinv Y md f) (gzrewind gops f) (fun r => hinv Y md (fst r)).
Proof.
  intros Y md [g|]; unfold gzrewind; gzr; [| rt].
  eapply mspecLS_bind; [exact (gzrewind_st_LS Y md g)|]. intros [g' r]. cbv beta iota. rt.
Qed.

Lemma gzseek64_LS : forall Y md f off wh,
  mLS (hinv Y md f) (gzseek64 gops f off wh) (fun r => hinv Y md (fst r)).
Proof.
  intros Y md [g|] off wh; unfold gzseek64; gzr; [| rt].
  dif; [rt|]. dif; [rt|]. dif; [rt|].
  cbv zeta.
  (* 1.4: three more refusals before the seek (overflow, before-start, PR #1361's displacement) *)
  dif; [rt|]. dif; [rt|]. dif; [rt|].
  dif.
  - eapply mspecLS_bind; [apply frame_hinv; intros X; apply c_lseek_LS|]. intros [o|e]; cbv beta iota.
    + eapply mspecLS_bind.
      { eapply mspecLS_pre; [apply (H_ERR Y md); intros m Em; discriminate Em|]. intros s mo H. hf H. }
      intros g2. cbv zeta. apply mspecLS_ret. intros s mo H. cbn [fst]. hf H.
    + apply mspecLS_ret. intros s mo H. cbn [fst]. first [exact H | hf H].
  - eapply mspecLS_bind with (Q1 := fun p => hinv Y md (Some (fst p))).
    { dif.
      - dif; [rt|].
        eapply mspecLS_bind; [apply gzrewind_st_LS|]. intros [g' r]. cbv beta iota. rt.
      - rt. }
    intros [g2 ok]. cbv beta iota. cbn [fst].
    dif; [rt|].
    (* 1.4: the skip is stored through set_skip14 (the ghost seek follows) *)
    destruct (g_mode g2 =? GZ_READ); cbv beta iota zeta;
      apply mspecLS_ret; intros s mo H; cbn [fst]; hf H.
Qed.

Lemma gzseek_LS : forall Y md f off wh, mLS (hinv Y md f) (gzseek gops f off wh) (fun r => hinv Y md (fst r)).
Proof. intros Y md f off wh. unfold gzseek. exact (gzseek64_LS Y md f off wh). Qed.

Lemma gzoffset64_LS : forall Y md f, mLS (hinv Y md f) (gzoffset64 gops f) (fun _ => hinv Y md f).
Proof.
  intros Y md [g|]; unfold gzoffset64; gzr; [| rt].
  dif; [rt|].
  eapply mspecLS_bind; [apply frame_hinv; intros X; apply c_lseek_LS|]. intros [o|e]; cbv beta iota; rt.
Qed.

Lemma gzoffset_LS : forall Y md f, mLS (hinv Y md f) (gzoffset gops f) (fun _ => hinv Y md f).
Proof. intros Y md f. unfold gzoffset. exact (gzoffset64_LS Y md f). Qed.

Lemma gzclearerr_LS : forall Y md f, mLS (hinv Y md f) (gzclearerr gops f) (fun r => hinv Y md r).
Proof.
  intros Y md [g|]; unfold gzclearerr; gzr; [| rt].
  dif; [rt|].
  cbv zeta.
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply (H_ERR Y md); intros m Em; discriminate Em|].
    intros s mo H. destruct (g_mode g =? GZ_READ); hf H. }
  intros g2. rt.
Qed.

End LBR.
