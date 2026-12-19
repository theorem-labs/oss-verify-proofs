(*         (H_NOMEM P2, 2026-11-03): ported from        's generic GzLB (gzio,           k1t) to minigzip's
   gzopsMg (GzStW's file calls, the sealed open, GzModelsRS's deflate side) by                         ;
   hand edits after the port are marked [        P2]. *)
(** * GzLB.LBWrite — no ENOMEM along the gz layer's write side, at the live budget (NOENOMEM_TREE_A step 3, item 4;
    owner pc-inflate)

    The write side's functions keep the model's live budget at the handle, in port-small's form (GzLB/LBHandle): from
    [hinv Y GZ_WRITE (Some g)] every path ends in [hinv] at the handle it returns, and every node on the way keeps the
    budget (GzLB/LBLogicS' [mspecLS]).  The API calls hold at every mode: at a handle that is not a write handle the
    entry test returns at once.
    - [LI g Y] is [hinv Y GZ_WRITE (Some g)]; a field update that keeps the fields [hb] and [hshape] read keeps it
      ([LI_upd], each field by computation).
    - Taken as a section hypothesis, port-small's item 3: gz_init at [hinv] ([H_INIT]).  gz_error is LBHandle's
      [gz_error_LS].  The inflate model is generic, as in GzEqStmt (port-small's header); only [I_BND] is used.
    - Here: gz_comp's loops, gz_comp, gz_zero, gz_seek_pending, gz_write's loops and gz_write; then the API calls
      gzwrite, gzfwrite, gzputc, gzputs, gzprintf, gzflush and gzsetparams. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe Malloc Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzProg GzModelsRS GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDP Require DP_Bridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBDrv LBInst LBBase LBHandle.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.


(** deflate, deflateReset and deflateParams keep the stream's blocks ([set_dx] keeps the five pointers); strerror's
    text is short. *)
Lemma DDEF_EQ : forall d inb ao fl, gr_dblocks (fst (fst (fst (gr_d_deflate d inb ao fl)))) = gr_dblocks d.
Proof.
  intros d inb ao fl. unfold gr_d_deflate, DInstance.gd_deflate_of. cbv zeta.
  lazymatch goal with |- context [match ?e with _ => _ end] => destruct e end. reflexivity.
Qed.

Lemma DRES_EQ : forall d, gr_dblocks (gr_d_reset d) = gr_dblocks d.
Proof. intros d. reflexivity. Qed.

Lemma DPAR_EQ : forall d ao l st, gr_dblocks (fst (fst (gr_d_params d ao l st))) = gr_dblocks d.
Proof.
  intros d ao l st. unfold gr_d_params, DP_Bridge.gd_params_of. cbv zeta.
  lazymatch goal with |- context [match ?e with _ => _ end] => destruct e end. reflexivity.
Qed.

Lemma STRERR : forall e, zlen (GzStrerrorW.gm_strerrorW e) < 64.
Proof. (* [        P2] musl's table: at most 46 bytes *) intros e. pose proof (GzStrerrorW.gm_strerrorW_len e). lia. Qed.

Lemma msg_c : forall m m0 : list Z, Some m0 = Some m -> zlen m0 < 64 -> zlen m < 64.
Proof. intros m m0 E H. injection E as <-. exact H. Qed.

Section LBW.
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

Hypothesis I_BND : forall i, iok i -> (length (ibl i) <= 6)%nat /\ Forall (fun xb => 0 <= snd xb) (ibl i)
  /\ szsumG (map gpz (ibl i)) <= 131072.

Local Notation G := (gzst gptr GDS (ISof gptr)).
Local Notation gops := (LBHandle.gops i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation hinv := (LBHandle.hinv ibl iok).
Local Notation zbl := (LBHandle.zbl ibl).
Local Notation mLS := (mspecLS LBUDGET).

(** At a handle of mode [md <> GZ_WRITE] the write calls' entry test fails. *)
Lemma nw_of : forall md (g : G), md <> GZ_WRITE -> hshape iok md g -> not_writing g = true.
Proof.
  intros md g Hm (EM & _). unfold not_writing. rewrite EM. apply Z.eqb_neq in Hm. rewrite Hm. reflexivity.
Qed.

(** The live budget at a write handle and the caller's allocations [Y]. *)
Definition LI (g : G) (Y : list (gptr * Z)) : assn GSt := hinv Y GZ_WRITE (Some g).
Definition LIo (f : option G) (Y : list (gptr * Z)) : assn GSt := hinv Y GZ_WRITE f.

(** port-small's item 3, at [hinv]. *)
Hypothesis H_INIT : forall Y (g : G), g_size g = 0 ->
  mLS (hinv Y GZ_WRITE (Some g)) (gz_init gops g) (fun p => hinv Y GZ_WRITE (Some (fst p))).

Lemma H_ERR : forall Y (g : G) e msg, (forall m, msg = Some m -> zlen m < 64) ->
  mLS (LI g Y) (gz_error gops g e msg) (fun g' => LI g' Y).
Proof.
  intros Y g e msg HM. unfold LI. eapply mspecLS_post.
  - eapply gz_error_LS; first [exact I_BND | intros m Em; pose proof (HM m Em); lia].
  - intros g' s mo [H _]. exact H.
Qed.

Local Ltac gzr := cbn [LBHandle.gops gbind gret gunr gzopsMg gmalloc gfree gfresh gsys_write gd_init2 gd_deflate gd_reset
                        gd_params gvsnprintf gstrerror] in *.

(* ------------------------------------------------------------------------- *)
(* Field updates and the file nodes                                          *)
(* ------------------------------------------------------------------------- *)

Lemma LI_upd : forall (g g' : G) Y s mo,
  g_self g' = g_self g -> g_size g' = g_size g -> b_ptr (g_in g') = b_ptr (g_in g) ->
  b_ptr (g_out g') = b_ptr (g_out g) -> g_mode g' = g_mode g -> g_path g' = g_path g -> g_msg g' = g_msg g ->
  zbl (s_z (g_strm g')) = zbl (s_z (g_strm g)) -> g_err g' = g_err g -> g_want g' = g_want g ->
  g_direct g' = g_direct g -> (s_z (g_strm g') = ZNone <-> s_z (g_strm g) = ZNone) ->
  ((forall i, s_z (g_strm g) = ZInf i -> iok i) -> forall i, s_z (g_strm g') = ZInf i -> iok i) ->
  LI g Y s mo -> LI g' Y s mo.
Proof.
  intros g g' Y s mo E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 H. unfold LI in *.
  apply (hinv_upd ibl iok Y GZ_WRITE g g' s mo); [| | exact H].
  - unfold hb, hpre, hpost, bufbl, gbufz, insz, outsz. rewrite E1, E2, E3, E4, E5, E6, E7, E8. reflexivity.
  - intros (M & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8). unfold hshape.
    rewrite E5, E7, E9, E2, E10, E11, E4, E6.
    refine (conj M (conj S1 (conj _ (conj S3 (conj S4 (conj _ (conj S6 (conj S7 (E13 S8))))))))).
    + intros Hz. apply E12. exact (S2 Hz).
    + intros Hr Hd. destruct (S5 Hr Hd) as [Ho Hz]. split; [exact Ho| apply E12; exact Hz].
Qed.

(** A field update that allocates and frees nothing (each field by computation). *)
Local Ltac li_upd H := refine (LI_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H);
  first [reflexivity | exact (fun K => K) | apply iff_refl].

(** A new deflate state with the old one's blocks. *)
Lemma LI_setz : forall (g : G) d d' Y s mo, s_z (g_strm g) = ZDef d -> gr_dblocks d' = gr_dblocks d ->
  LI g Y s mo -> LI (set_z (ZDef d') g) Y s mo.
Proof.
  intros g d d' Y s mo Ez Ed H. refine (LI_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H); try reflexivity.
  - cbn [set_z set_strm g_strm s_z LBHandle.zbl]. rewrite Ez. cbn [LBHandle.zbl]. exact Ed.
  - cbn [set_z set_strm g_strm s_z]. rewrite Ez. split; intros C; discriminate C.
  - cbn [set_z set_strm g_strm s_z]. intros _ i E. discriminate E.
Qed.

(** A step that keeps [QIp X] for every [X] keeps [LI]. *)
Lemma LI_frame : forall {A} (m : Monad.M GSt A) (g : G) Y, (forall X, mLS (QIp X) m (fun _ => QIp X)) ->
  mLS (LI g Y) m (fun _ => LI g Y).
Proof. intros A m g Y H. unfold LI. apply frame_hinv. exact H. Qed.

(* ------------------------------------------------------------------------- *)
(* gz_comp                                                                   *)
(* ------------------------------------------------------------------------- *)

(** zlib 1.4 (             S3, 2026-11-12): a read of the pending input ([GzWrite.in_read]: the model's bytes, or
    a fresh pick from a stale buffer) keeps [LI]; the continuation at every byte list. *)
Lemma in_read_LS : forall {A} (g ga : G) Y (k : list Z -> Monad.M GSt A) (Q : A -> assn GSt),
  (forall bs, mLS (LI g Y) (k bs) Q) -> mLS (LI g Y) (in_read gops ga k) Q.
Proof.
  intros A g ga Y k Q H. unfold in_read. gzr. destruct (in_short ga); [| apply H].
  eapply mspecLS_bind; [apply LI_frame; intros X; apply g_fresh_LS|]. intros bs. apply H.
Qed.

Lemma gz_wloop_LS : forall n (g : G) Y, mLS (LI g Y) (gz_wloop gops n g) (fun p => LI (fst p) Y).
Proof.
  (* 1.4: each attempt clears [again]; a failed write sets it to BLOCKED(errno) *)
  induction n as [|n IH]; intros g Y; cbn [gz_wloop]; gzr; [apply mspecLS_munr|].
  cbv zeta. destruct (x_next (g_x g) <? s_nout (g_strm g)).
  - eapply mspecLS_bind; [apply LI_frame; intros X; apply c_write_LS|]. intros [writ|e]; cbv beta iota.
    + eapply mspecLS_pre; [apply (IH _ Y)|]. intros s mo H. li_upd H.
    + eapply mspecLS_bind;
        [eapply mspecLS_pre; [apply (H_ERR Y); intros m Em; exact (msg_c m _ Em (STRERR e))| intros s mo H; li_upd H]|].
      intros g'. apply mspecLS_ret. intros s mo H. exact H.
  - apply mspecLS_ret. intros s mo H. exact H.
Qed.

Lemma gz_direct_loop_LS : forall n (g : G) Y, mLS (LI g Y) (gz_direct_loop gops n g) (fun p => LI (fst p) Y).
Proof.
  induction n as [|n IH]; intros g Y; cbn [gz_direct_loop]; gzr; [apply mspecLS_munr|].
  cbv zeta. destruct (s_ain (g_strm g) =? 0).
  - apply mspecLS_ret. intros s mo H. exact H.
  - apply in_read_LS. intros bs. cbv beta.
    eapply mspecLS_bind; [apply LI_frame; intros X; apply c_write_LS|]. intros [writ|e]; cbv beta iota.
    + eapply mspecLS_pre; [apply (IH _ Y)|]. intros s mo H. li_upd H.
    + eapply mspecLS_bind;
        [eapply mspecLS_pre; [apply (H_ERR Y); intros m Em; exact (msg_c m _ Em (STRERR e))| intros s mo H; li_upd H]|].
      intros g'. apply mspecLS_ret. intros s mo H. exact H.
Qed.

Lemma gz_dloop_LS : forall n (g : G) flush prev Y,
  mLS (LI g Y) (gz_dloop gops gfuel n g flush prev) (fun p => LI (fst p) Y).
Proof.
  induction n as [|n IH]; intros g flush prev Y; cbn [gz_dloop]; gzr; [apply mspecLS_munr|].
  cbv zeta.
  eapply mspecLS_bind with (Q1 := fun p => LI (fst p) Y).
  { destruct ((s_aout (g_strm g) =? 0)
              || negb (flush =? Z_NO_FLUSH) && (negb (flush =? Z_FINISH) || (prev =? Z_STREAM_END))).
    - eapply mspecLS_bind; [exact (gz_wloop_LS gfuel g Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
      destruct (r1 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
      destruct (s_aout (g_strm g1) =? 0); apply mspecLS_ret; intros s mo H; [li_upd H| exact H].
    - apply mspecLS_ret. intros s mo H. exact H. }
  intros [g2 r2]. cbv beta iota. cbn [fst].
  destruct (r2 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  destruct (s_z (g_strm g2)) as [|d|i] eqn:Ez; [apply mspecLS_munr| |apply mspecLS_munr].
  (* 1.4: deflate's input through [in_read] *)
  apply in_read_LS. intros inb. cbv beta.
  destruct (gr_d_deflate d inb (s_aout (g_strm g2)) flush) as [[[d' used] outb] rc] eqn:Ed.
  cbv beta iota zeta.
  assert (Ed' : gr_dblocks d' = gr_dblocks d).
  { pose proof (DDEF_EQ d inb (s_aout (g_strm g2)) flush) as K. rewrite Ed in K. exact K. }
  set (g3 := out_put outb (in_advance used (set_z (ZDef d') g2))).
  assert (L3 : forall s mo, LI g2 Y s mo -> LI g3 Y s mo).
  { intros s mo H. pose proof (LI_setz g2 d d' Y s mo Ez Ed' H) as H'. unfold g3. li_upd H'. }
  destruct (rc =? Z_STREAM_ERROR).
  - eapply mspecLS_bind.
    { eapply mspecLS_pre; [apply (H_ERR Y g3); intros m Em; injection Em as <-; vm_compute; reflexivity|].
      exact L3. }
    intros g'. apply mspecLS_ret. intros s mo H. exact H.
  - destruct (s_aout (g_strm g2) - s_aout (g_strm g3) =? 0).
    + apply mspecLS_ret. intros s mo H. exact (L3 s mo H).
    + eapply mspecLS_pre; [exact (IH g3 flush rc Y)| exact L3].
Qed.

Lemma gz_comp_LS : forall (g : G) flush Y, mLS (LI g Y) (gz_comp gops gfuel g flush) (fun p => LI (fst p) Y).
Proof.
  intros g flush Y. unfold gz_comp. gzr.
  eapply mspecLS_bind with (Q1 := fun p => LI (fst p) Y).
  { destruct (Z.eqb_spec (g_size g) 0) as [E|E]; [exact (H_INIT Y g E)|].
    apply mspecLS_ret. intros s mo H. exact H. }
  intros [g0 r0]. cbv beta iota. cbn [fst].
  destruct (r0 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  destruct (negb (g_direct g0 =? 0)); [exact (gz_direct_loop_LS gfuel g0 Y)|].
  eapply mspecLS_bind with (Q1 := fun p => LI (fst p) Y).
  { destruct (negb (g_reset g0 =? 0)).
    - destruct ((s_ain (g_strm g0) =? 0) && (flush =? Z_NO_FLUSH));   (* 1.4, O2 *)
        [apply mspecLS_ret; intros s mo H; exact H|].
      destruct (s_z (g_strm g0)) as [|d|i] eqn:Ez; [apply mspecLS_munr| |apply mspecLS_munr].
      apply mspecLS_ret. intros s mo H. cbn [fst].
      pose proof (LI_setz g0 d (gr_d_reset d) Y s mo Ez (DRES_EQ d) H) as H'. li_upd H'.
    - apply mspecLS_ret. intros s mo H. exact H. }
  intros [g1 stop]. cbv beta iota. cbn [fst].
  destruct stop; [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (gz_dloop_LS gfuel g1 flush Z_OK Y)|]. intros [g2 r2]. cbv beta iota. cbn [fst].
  destruct (r2 =? -1); apply mspecLS_ret; intros s mo H; [exact H|].
  cbn [fst]. destruct (flush =? Z_FINISH); [li_upd H| exact H].
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_zero and gz_seek_pending                                               *)
(* ------------------------------------------------------------------------- *)

(* 1.4 (gzwrite.c l.150-196): gz_zero works off [state->skip]; only the zeros a gz_comp consumed count *)
Lemma gz_zero_loop_LS : forall n (g : G) first Y,
  mLS (LI g Y) (gz_zero_loop gops gfuel n g first) (fun p => LI (fst p) Y).
Proof.
  induction n as [|n IH]; intros g first Y; cbn [gz_zero_loop]; gzr; [apply mspecLS_munr|].
  cbv zeta.
  set (k := if g_size g >? g_skip g then g_skip g else g_size g).
  set (g1 := if first then set_inb (lput (b_data (g_in g)) 0 (zrep k 0)) g else g).
  assert (L2 : forall s mo, LI g Y s mo -> LI (set_src (SrcIn 0) (set_ain k g1)) Y s mo)
    by (intros s mo H; unfold g1; destruct first; li_upd H).
  eapply mspecLS_bind; [eapply mspecLS_pre; [apply (gz_comp_LS _ _ Y)| exact L2]|].
  intros [g3 r3]. cbv beta iota. cbn [fst].
  destruct (r3 =? -1); [apply mspecLS_ret; intros s mo H; cbn [fst]; li_upd H|].
  match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end.
  - apply mspecLS_ret. intros s mo H. cbn [fst]. li_upd H.
  - eapply mspecLS_pre; [apply (IH _ _ Y)| intros s mo H; li_upd H].
Qed.

Lemma gz_zero_LS : forall (g : G) Y, mLS (LI g Y) (gz_zero gops gfuel g) (fun p => LI (fst p) Y).
Proof.
  intros g Y. unfold gz_zero. gzr.
  eapply mspecLS_bind with (Q1 := fun p => LI (fst p) Y).
  { destruct (Z.eqb_spec (g_size g) 0) as [E|E]; [exact (H_INIT Y g E)|].
    apply mspecLS_ret. intros s mo H. exact H. }
  intros [g0 r0]. cbv beta iota. cbn [fst].
  destruct (r0 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind with (Q1 := fun p => LI (fst p) Y).
  { destruct (negb (s_ain (g_strm g0) =? 0)); [exact (gz_comp_LS g0 Z_NO_FLUSH Y)|].
    apply mspecLS_ret. intros s mo H. exact H. }
  intros [g1 r1]. cbv beta iota. cbn [fst].
  destruct (r1 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  exact (gz_zero_loop_LS gfuel g1 true Y).
Qed.

Lemma gz_seek_pending_LS : forall (g : G) Y,
  mLS (LI g Y) (gz_seek_pending gops gfuel g) (fun p => LI (fst p) Y).
Proof.
  (* 1.4: [if (state->skip && gz_zero(state) == -1)] *)
  intros g Y. unfold gz_seek_pending. destruct (negb (g_skip g =? 0)).
  - exact (gz_zero_LS g Y).
  - cbn [LBHandle.gops gret gzopsMg]. apply mspecLS_ret. intros s mo H. exact H.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_write                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma gz_wbuf_loop_LS : forall n (g : G) buf len Y,
  mLS (LI g Y) (gz_wbuf_loop gops gfuel n g buf len) (fun p => LI (fst p) Y).
Proof.
  induction n as [|n IH]; intros g buf len Y; cbn [gz_wbuf_loop]; gzr; [apply mspecLS_munr|].
  cbv zeta.
  set (g1 := if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g).
  set (copy := Z.min (g_size g1 - (in_off g1 + s_ain (g_strm g1))) len).
  set (g2 := set_pos (x_pos (g_x g1) + copy)
               (set_ain (s_ain (g_strm g1) + copy)
                  (set_inb (lput (b_data (g_in g1)) (in_off g1 + s_ain (g_strm g1)) (lsub buf 0 copy)) g1))).
  assert (L2 : forall s mo, LI g Y s mo -> LI g2 Y s mo).
  { intros s mo H. assert (H1 : LI g1 Y s mo) by (unfold g1; destruct (s_ain (g_strm g) =? 0); li_upd H).
    unfold g2. li_upd H1. }
  (* 1.4: the loop stops once the caller's bytes are all copied; else gz_comp, [Some left] on its failure *)
  destruct (len - copy =? 0); [apply mspecLS_ret; intros s mo H; exact (L2 s mo H)|].
  eapply mspecLS_bind; [eapply mspecLS_pre; [exact (gz_comp_LS g2 Z_NO_FLUSH Y)| exact L2]|].
  intros [g3 r3]. cbv beta iota. cbn [fst].
  destruct (r3 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  exact (IH g3 (skipn (Z.to_nat copy) buf) (len - copy) Y).
Qed.

Lemma gz_wdir_loop_LS : forall n (g : G) len Y,
  mLS (LI g Y) (gz_wdir_loop gops gfuel n g len) (fun p => LI (fst p) Y).
Proof.
  induction n as [|n IH]; intros g len Y; cbn [gz_wdir_loop]; gzr; [apply mspecLS_munr|].
  cbv zeta.
  (* 1.4: only the bytes a gz_comp consumed count; a failure discards the rest of the chunk *)
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply (gz_comp_LS _ _ Y)|]. intros s mo H. li_upd H. }
  intros [g2 r2]. cbv beta iota. cbn [fst].
  destruct (r2 =? -1); [apply mspecLS_ret; intros s mo H; cbn [fst]; li_upd H|].
  match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end.
  - apply mspecLS_ret. intros s mo H. cbn [fst]. li_upd H.
  - eapply mspecLS_pre; [apply (IH _ _ Y)| intros s mo H; li_upd H].
Qed.

Lemma gz_write_LS : forall (g : G) buf len Y,
  mLS (LI g Y) (gz_write gops gfuel g buf len) (fun p => LI (fst p) Y).
Proof.
  intros g buf len Y. unfold gz_write. gzr.
  destruct (len =? 0); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind with (Q1 := fun p => LI (fst p) Y).
  { destruct (Z.eqb_spec (g_size g) 0) as [E|E]; [exact (H_INIT Y g E)|].
    apply mspecLS_ret. intros s mo H. exact H. }
  intros [g0 r0]. cbv beta iota. cbn [fst].
  destruct (r0 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (gz_seek_pending_LS g0 Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
  destruct (r1 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  destruct (len <? g_size g1).
  - eapply mspecLS_bind; [exact (gz_wbuf_loop_LS gfuel g1 buf len Y)|]. intros [g2 failed]. cbv beta iota.
    apply mspecLS_ret. intros s mo H. exact H.
  - eapply mspecLS_bind with (Q1 := fun p => LI (fst p) Y).
    { destruct (negb (s_ain (g_strm g1) =? 0)); [exact (gz_comp_LS g1 Z_NO_FLUSH Y)|].
      apply mspecLS_ret. intros s mo H. exact H. }
    intros [g2 r2]. cbv beta iota. cbn [fst].
    destruct (r2 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
    eapply mspecLS_bind.
    { eapply mspecLS_pre; [exact (gz_wdir_loop_LS gfuel (set_src (SrcUser buf 0) g2) len Y)|]. intros s mo H. li_upd H. }
    (* 1.4: next_in points back at [in] after a whole direct write *)
    intros [g3 fl]. cbv beta iota. destruct fl as [lft|]; apply mspecLS_ret; intros s mo H; cbn [fst] in H |- *;
      [exact H| li_upd H].
Qed.

(** zlib 1.4: every write API call that passes the entry test first clears the error. *)
Lemma H_ERR0 : forall Y (g : G), mLS (LI g Y) (gz_error gops g Z_OK None) (fun g' => LI g' Y).
Proof. intros Y g. apply (H_ERR Y g). intros m Em. discriminate Em. Qed.

(** 1.4's gz_vacate: a gz_comp, then field updates. *)
Lemma gz_vacate_LS : forall (g : G) Y, mLS (LI g Y) (gz_vacate gops gfuel g) (fun p => LI (fst p) Y).
Proof.
  intros g Y. unfold gz_vacate. gzr.
  destruct (in_off g + s_ain (g_strm g) <=? g_size g); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (gz_comp_LS g Z_NO_FLUSH Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
  destruct (s_ain (g_strm g1) =? 0); cbv zeta; apply mspecLS_ret; intros s mo H; cbn [fst]; li_upd H.
Qed.

(* ------------------------------------------------------------------------- *)
(* The write API at a write handle                                           *)
(* ------------------------------------------------------------------------- *)

Lemma lb_gzwrite : forall f buf len Y, mLS (LIo f Y) (gzwrite gops gfuel f buf len) (fun p => LIo (fst p) Y).
Proof.
  intros [g|] buf len Y; unfold gzwrite; gzr; [| apply mspecLS_ret; intros s mo H; exact H].
  destruct (not_writing g); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (H_ERR0 Y g)|]. intros ge.
  destruct (len >? INT_MAX).
  - eapply mspecLS_bind; [apply (H_ERR Y ge); intros m Em; injection Em as <-; vm_compute; reflexivity|].
    intros g'. apply mspecLS_ret. intros s mo H. exact H.
  - eapply mspecLS_bind; [exact (gz_write_LS ge buf len Y)|]. intros [g' r]. cbv beta iota.
    apply mspecLS_ret. intros s mo H. exact H.
Qed.

Lemma lb_gzfwrite : forall buf sz n f Y,
  mLS (LIo f Y) (gzfwrite gops gfuel buf sz n f) (fun p => LIo (fst p) Y).
Proof.
  intros buf sz n [g|] Y; unfold gzfwrite; gzr; [| apply mspecLS_ret; intros s mo H; exact H].
  destruct (not_writing g); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (H_ERR0 Y g)|]. intros ge.
  cbv zeta. destruct (negb (sz =? 0) && negb ((n * sz) mod 2 ^ 64 / sz =? n)).
  - eapply mspecLS_bind; [apply (H_ERR Y ge); intros m Em; injection Em as <-; vm_compute; reflexivity|].
    intros g'. apply mspecLS_ret. intros s mo H. exact H.
  - destruct ((n * sz) mod 2 ^ 64 =? 0); [apply mspecLS_ret; intros s mo H; exact H|].
    eapply mspecLS_bind; [exact (gz_write_LS ge buf ((n * sz) mod 2 ^ 64) Y)|]. intros [g' put]. cbv beta iota.
    apply mspecLS_ret. intros s mo H. exact H.
Qed.

Lemma lb_gzputc : forall f c Y, mLS (LIo f Y) (gzputc gops gfuel f c) (fun p => LIo (fst p) Y).
Proof.
  intros [g|] c Y; unfold gzputc; gzr; [| apply mspecLS_ret; intros s mo H; exact H].
  destruct (not_writing g); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (H_ERR0 Y g)|]. intros ge.
  eapply mspecLS_bind; [exact (gz_seek_pending_LS ge Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
  destruct (r1 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  cbv zeta.
  assert (SLOW : mLS (LI g1 Y)
                   (mbind (gz_write gops gfuel g1 [Z.land c 255] 1)
                      (fun x => match x with (g2, put) => mret (Some g2, if put =? 1 then Z.land c 255 else -1) end))
                   (fun p => LIo (fst p) Y)).
  { eapply mspecLS_bind; [exact (gz_write_LS g1 [Z.land c 255] 1 Y)|]. intros [g2 put]. cbv beta iota.
    apply mspecLS_ret. intros s mo H. exact H. }
  destruct (negb (g_size g1 =? 0)); [| exact SLOW].
  set (g3 := if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1).
  assert (L3 : forall s mo, LI g1 Y s mo -> LI g3 Y s mo)
    by (intros s mo H; unfold g3; destruct (s_ain (g_strm g1) =? 0); li_upd H).
  destruct (in_off g3 + s_ain (g_strm g3) <? g_size g3); cbv iota; [| exact SLOW].
  apply mspecLS_ret. intros s mo H. cbn [fst]. pose proof (L3 s mo H) as H3. unfold LIo. li_upd H3.
Qed.

Lemma lb_gzputs : forall f str Y, mLS (LIo f Y) (gzputs gops gfuel f str) (fun p => LIo (fst p) Y).
Proof.
  intros [g|] str Y; unfold gzputs; gzr; [| apply mspecLS_ret; intros s mo H; exact H].
  destruct (not_writing g); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (H_ERR0 Y g)|]. intros ge.
  cbv zeta. destruct (zlen str >? INT_MAX).
  - eapply mspecLS_bind; [apply (H_ERR Y ge); intros m Em; injection Em as <-; vm_compute; reflexivity|].
    intros g'. apply mspecLS_ret. intros s mo H. exact H.
  - eapply mspecLS_bind; [exact (gz_write_LS ge str (zlen str) Y)|]. intros [g' put]. cbv beta iota.
    apply mspecLS_ret. intros s mo H. exact H.
Qed.

Lemma lb_gzflush : forall f fl Y, mLS (LIo f Y) (gzflush gops gfuel f fl) (fun p => LIo (fst p) Y).
Proof.
  intros [g|] fl Y; unfold gzflush; gzr; [| apply mspecLS_ret; intros s mo H; exact H].
  destruct (not_writing g); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (H_ERR0 Y g)|]. intros ge.
  destruct ((fl <? 0) || (fl >? Z_FINISH)); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (gz_seek_pending_LS ge Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
  destruct (r1 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (gz_comp_LS g1 fl Y)|]. intros [g2 r2]. cbv beta iota.
  apply mspecLS_ret. intros s mo H. exact H.
Qed.

Lemma lb_gzsetparams : forall f lv st Y,
  mLS (LIo f Y) (gzsetparams gops gfuel f lv st) (fun p => LIo (fst p) Y).
Proof.
  intros [g|] lv st Y; unfold gzsetparams; gzr; [| apply mspecLS_ret; intros s mo H; exact H].
  destruct (not_writing g || negb (g_direct g =? 0)); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (H_ERR0 Y g)|]. intros ge.
  destruct ((lv =? g_level ge) && (st =? g_strategy ge)); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (gz_seek_pending_LS ge Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
  destruct (r1 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind with (Q1 := fun p => LI (fst p) Y).
  { destruct (negb (g_size g1 =? 0)); [| apply mspecLS_ret; intros s mo H; exact H].
    eapply mspecLS_bind with (Q1 := fun p => LI (fst p) Y).
    { destruct (negb (s_ain (g_strm g1) =? 0)); [exact (gz_comp_LS g1 Z_BLOCK Y)|].
      apply mspecLS_ret. intros s mo H. exact H. }
    intros [ga ra]. cbv beta iota. cbn [fst].
    destruct (ra =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
    destruct (s_z (g_strm ga)) as [|d|i] eqn:Ez; [apply mspecLS_munr| |apply mspecLS_munr].
    destruct (gr_d_params d (s_aout (g_strm ga)) lv st) as [[d' outb] rc] eqn:Ep. cbv beta iota zeta.
    assert (Ed' : gr_dblocks d' = gr_dblocks d).
    { pose proof (DPAR_EQ d (s_aout (g_strm ga)) lv st) as K. rewrite Ep in K. exact K. }
    apply mspecLS_ret. intros s mo H. cbn [fst].
    pose proof (LI_setz ga d d' Y s mo Ez Ed' H) as H'. li_upd H'. }
  intros [g2 r2]. cbv beta iota. cbn [fst].
  destruct (r2 =? -1); apply mspecLS_ret; intros s mo H; cbn [fst]; unfold LIo; [exact H| li_upd H].
Qed.

Lemma lb_gzprintf : forall f fmt args Y,
  mLS (LIo f Y) (gzprintf gops gfuel f fmt args) (fun p => LIo (fst p) Y).
Proof.
  intros [g|] fmt args Y; unfold gzprintf, gzvprintf; gzr; [| apply mspecLS_ret; intros s mo H; exact H].
  destruct (not_writing g); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (H_ERR0 Y g)|]. intros ge.
  eapply mspecLS_bind with (Q1 := fun p => LI (fst p) Y).
  { destruct (Z.eqb_spec (g_size ge) 0) as [E|E]; [exact (H_INIT Y ge E)|].
    apply mspecLS_ret. intros s mo H. exact H. }
  intros [g0 r0]. cbv beta iota. cbn [fst].
  destruct (r0 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (gz_seek_pending_LS g0 Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
  destruct (r1 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  (* 1.4 (gzwrite.c l.420-511): vacate [in]'s second half before formatting and again after *)
  eapply mspecLS_bind; [exact (gz_vacate_LS g1 Y)|]. intros [gv vr]. cbv beta iota. cbn [fst].
  match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end.
  { eapply mspecLS_bind; [apply (H_ERR Y gv); intros m Em; injection Em as <-; vm_compute; reflexivity|].
    intros gb. apply mspecLS_ret. intros s mo H. exact H. }
  match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end;
    [apply mspecLS_ret; intros s mo H; exact H|].
  cbv zeta.
  set (g2 := if s_ain (g_strm gv) =? 0 then set_src (SrcIn 0) gv else gv).
  assert (L2 : forall s mo, LI gv Y s mo -> LI g2 Y s mo)
    by (intros s mo H; unfold g2; destruct (s_ain (g_strm gv) =? 0); li_upd H).
  match goal with |- context [let '(inb2, len) := ?e in _] => destruct e as [inb2 len] end.
  assert (L3 : forall s mo, LI gv Y s mo -> LI (set_inb inb2 g2) Y s mo)
    by (intros s mo H; pose proof (L2 s mo H) as H2; li_upd H2).
  match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end.
  - apply mspecLS_ret. intros s mo H. cbn [fst]. exact (L3 s mo H).
  - eapply mspecLS_bind.
    { eapply mspecLS_pre; [apply (gz_vacate_LS _ Y)|].
      intros s mo H. pose proof (L3 s mo H) as H3. li_upd H3. }
    intros [g5 vr5]. cbv beta iota. cbn [fst].
    destruct vr5.
    + (* the second half is still occupied: the formatted output is dropped *)
      eapply mspecLS_bind with (Q1 := fun g7 => LI g7 Y).
      { match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end.
        - eapply mspecLS_pre; [apply (H_ERR Y); intros m Em; injection Em as <-; vm_compute; reflexivity|].
          intros s mo H. li_upd H.
        - apply mspecLS_ret. intros s mo H. li_upd H. }
      intros g7. apply mspecLS_ret. intros s mo H. exact H.
    + match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end;
        apply mspecLS_ret; intros s mo H; exact H.
Qed.

(* ------------------------------------------------------------------------- *)
(* The write API at every mode (port-small's form)                           *)
(* ------------------------------------------------------------------------- *)

(** At a handle that is not a write handle, an API call that starts with [not_writing] returns at once. *)
Lemma gzwrite_LS : forall Y md f buf len,
  mLS (hinv Y md f) (gzwrite gops gfuel f buf len) (fun p => hinv Y md (fst p)).
Proof.
  intros Y md f buf len. destruct (Z.eq_dec md GZ_WRITE) as [->|Hm]; [exact (lb_gzwrite f buf len Y)|].
  apply hinv_pure. intros YB SH. destruct f as [g|]; unfold gzwrite; gzr.
  - rewrite (nw_of _ g Hm (SH g eq_refl)). apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
  - apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
Qed.

Lemma gzfwrite_LS : forall Y md f buf sz n,
  mLS (hinv Y md f) (gzfwrite gops gfuel buf sz n f) (fun p => hinv Y md (fst p)).
Proof.
  intros Y md f buf sz n. destruct (Z.eq_dec md GZ_WRITE) as [->|Hm]; [exact (lb_gzfwrite buf sz n f Y)|].
  apply hinv_pure. intros YB SH. destruct f as [g|]; unfold gzfwrite; gzr.
  - rewrite (nw_of _ g Hm (SH g eq_refl)). apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
  - apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
Qed.

Lemma gzputc_LS : forall Y md f c,
  mLS (hinv Y md f) (gzputc gops gfuel f c) (fun p => hinv Y md (fst p)).
Proof.
  intros Y md f c. destruct (Z.eq_dec md GZ_WRITE) as [->|Hm]; [exact (lb_gzputc f c Y)|].
  apply hinv_pure. intros YB SH. destruct f as [g|]; unfold gzputc; gzr.
  - rewrite (nw_of _ g Hm (SH g eq_refl)). apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
  - apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
Qed.

Lemma gzputs_LS : forall Y md f str,
  mLS (hinv Y md f) (gzputs gops gfuel f str) (fun p => hinv Y md (fst p)).
Proof.
  intros Y md f str. destruct (Z.eq_dec md GZ_WRITE) as [->|Hm]; [exact (lb_gzputs f str Y)|].
  apply hinv_pure. intros YB SH. destruct f as [g|]; unfold gzputs; gzr.
  - rewrite (nw_of _ g Hm (SH g eq_refl)). apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
  - apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
Qed.

Lemma gzflush_LS : forall Y md f fl,
  mLS (hinv Y md f) (gzflush gops gfuel f fl) (fun p => hinv Y md (fst p)).
Proof.
  intros Y md f fl. destruct (Z.eq_dec md GZ_WRITE) as [->|Hm]; [exact (lb_gzflush f fl Y)|].
  apply hinv_pure. intros YB SH. destruct f as [g|]; unfold gzflush; gzr.
  - rewrite (nw_of _ g Hm (SH g eq_refl)). apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
  - apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
Qed.

Lemma gzsetparams_LS : forall Y md f lv st,
  mLS (hinv Y md f) (gzsetparams gops gfuel f lv st) (fun p => hinv Y md (fst p)).
Proof.
  intros Y md f lv st. destruct (Z.eq_dec md GZ_WRITE) as [->|Hm]; [exact (lb_gzsetparams f lv st Y)|].
  apply hinv_pure. intros YB SH. destruct f as [g|]; unfold gzsetparams; gzr.
  - rewrite (nw_of _ g Hm (SH g eq_refl)). cbn [orb]. apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
  - apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
Qed.

Lemma gzprintf_LS : forall Y md f fmt args,
  mLS (hinv Y md f) (gzprintf gops gfuel f fmt args) (fun p => hinv Y md (fst p)).
Proof.
  intros Y md f fmt args. destruct (Z.eq_dec md GZ_WRITE) as [->|Hm]; [exact (lb_gzprintf f fmt args Y)|].
  apply hinv_pure. intros YB SH. destruct f as [g|]; unfold gzprintf, gzvprintf; gzr.
  - rewrite (nw_of _ g Hm (SH g eq_refl)). apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
  - apply mspecLS_ret. intros s mo H. apply hinv_intro; assumption.
Qed.

(** gz_comp and gz_seek_pending in port-small's binder order (LBOpen's and LBHarness's HCOMP / HSEEKP). *)
Lemma gz_comp_hinv : forall Y (g : G) flush,
  mLS (hinv Y GZ_WRITE (Some g)) (gz_comp gops gfuel g flush) (fun r => hinv Y GZ_WRITE (Some (fst r))).
Proof. intros Y g flush. exact (gz_comp_LS g flush Y). Qed.

Lemma gz_seek_pending_hinv : forall Y (g : G),
  mLS (hinv Y GZ_WRITE (Some g)) (gz_seek_pending gops gfuel g) (fun r => hinv Y GZ_WRITE (Some (fst r))).
Proof. intros Y g. exact (gz_seek_pending_LS g Y). Qed.

End LBW.
