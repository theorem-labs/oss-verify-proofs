(*         (H_NOMEM P2, 2026-11-03): ported from        's generic GzLB (gzio,           k1t) to minigzip's
   gzopsMg (GzStW's file calls, the sealed open, GzModelsRS's deflate side) by                         ;
   hand edits after the port are marked [        P2]. *)
(** * GzLB.LBHandle — the gz handle at the live budget: its blocks, its shape, gz_error and gz_reset
    (NOENOMEM_TREE_A step 3, item 3; port-small, 2026-10-21)

    The gz layer at gzio's plain instance, generic in the inflate model as GzEq/GzEqStmt is ([gops] is
    GzEqStmt's [pops]: GzSt's allocator and file actions, GzModels' deflate side, any inflate model [i_init2_of] ..
    [i_end_of] over a state [ISof gptr] whose blocks are [ibl i], any vsnprintf).  [hinv ibl Y md f]: the
    allocator's live list is the handle's blocks [hbo f] then the rest [Y] ([QIp]), [Y] is small ([ybound]: the
    driver's buffer and the payload copy), and the handle has the shape [hshape md]:
    - [hb g], the blocks a handle owns with the sizes it asked for, in the order gzclose frees them: the zlib
      state's blocks, [out] and [in] once [size <> 0] ([size] for the read side's [in] and the write side's [out],
      twice that for the other), the message, the path, the state block;
    - [hshape md g]: the mode is [md]; a message is never left by a Z_MEM_ERROR (gz_error frees the old message only
      for another error); [size = 0] means no zlib state; [want] in 8 .. 8192 and [size] 0 or [want]; a direct
      write handle has no [out] and no zlib state; the path and the message are short.
    With the inflate state's blocks bounded ([I_BND]), the handle's blocks are at most 11 and under 1 MiB
    ([hb_facts]), so every allocation the gz layer makes has room ([room_of]). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzProg GzModelsRS GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBDrv LBPrim LBInst LBBase.
(* [        P2] GzStW's file calls at the budget (       's LBBaseW). *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBBaseW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Lists of blocks *)

Definition gbufz (b : gzbuf gptr) (n : Z) : list (gptr * Z) :=
  match b_ptr b with Some p => [(p, n)] | None => [] end.
Definition msgbl (o : option (gptr * list Z)) : list (gptr * Z) :=
  match o with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end.

(* [        P2]        's [yok] (MgLB/LBHarnessMg, seam LBHVMg c43cb5e2): gzio's bound plus 4096 bytes, room for one
   FILE block beside the payload copy while a handle is open.  The same text, so [yok Y] and [ybound Y] convert. *)
Definition ybound (Y : list (gptr * Z)) : Prop :=
  (length Y <= 4)%nat /\ Forall (fun yb => 0 <= snd yb) Y /\ szsumG (map gpz Y) <= 2 * (MAX_INPUT + 1) + 4096.

(** Room for inflateInit2 on the live list [X] (GzLB's inflate hypothesis I_INIT). *)
Definition iroom (X : list (gptr * Z)) : Prop :=
  (length X <= 24)%nat /\ Forall (fun xb => 0 <= snd xb) X /\ szsumG (map gpz X) + 1048576 <= SUMMAX_G.

Lemma zlen_nonneg : forall {A} (l : list A), 0 <= zlen l.
Proof. intros A l. unfold zlen. lia. Qed.

Lemma szsumG_cons : forall x X, szsumG (x :: X) = snd x + szsumG X.
Proof. reflexivity. Qed.

Lemma szsumG_app' : forall X Y, szsumG (X ++ Y) = szsumG X + szsumG Y.
Proof. induction X as [|x X IH]; intros Y; unfold szsumG in *; cbn [app fold_right]; [lia| rewrite IH; lia]. Qed.

(** Three facts of a list of blocks: a count, sizes not negative, a byte sum; and how they add up. *)
Definition bfacts (n : nat) (S : Z) (L : list (gptr * Z)) : Prop :=
  (length L <= n)%nat /\ Forall (fun xb => 0 <= snd xb) L /\ szsumG (map gpz L) <= S.

Lemma bfacts_app : forall n1 n2 S1 S2 L1 L2, bfacts n1 S1 L1 -> bfacts n2 S2 L2 -> bfacts (n1 + n2) (S1 + S2) (L1 ++ L2).
Proof.
  intros n1 n2 S1 S2 L1 L2 (A1 & B1 & C1) (A2 & B2 & C2). split; [rewrite length_app; lia|].
  split; [apply Forall_app; split; assumption|]. rewrite map_app, szsumG_app'. lia.
Qed.

Lemma bfacts_nil : forall n S, 0 <= S -> bfacts n S [].
Proof. intros n S HS. split; [cbn; lia|]. split; [constructor|]. unfold szsumG. cbn. lia. Qed.

Lemma bfacts_one : forall n S p z, (1 <= n)%nat -> 0 <= z <= S -> bfacts n S [(p, z)].
Proof.
  intros n S p z Hn Hz. split; [cbn; lia|]. split; [constructor; [cbn; lia| constructor]|].
  unfold szsumG, gpz. cbn. lia.
Qed.

Lemma bfacts_mono : forall n n' S S' L, bfacts n S L -> (n <= n')%nat -> S <= S' -> bfacts n' S' L.
Proof. intros n n' S S' L (A & B & C) Hn HS. split; [lia|]. split; [exact B| lia]. Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.
Context {ISof : Type -> Type}.

(** The inflate model (GzEq/GzEqStmt's section variables) and its state's blocks. *)
Variable i_init2_of : forall (St ptr : Type),
  (Z -> Monad.M St (option ptr)) -> (option ptr -> Monad.M St unit) -> (ptr -> Z -> Monad.M St (list Z)) ->
  Monad.M St (ISof ptr + Z).
Variable i_inflate_of : forall (St ptr : Type), (Z -> Monad.M St (option ptr)) -> (ptr -> Z -> Monad.M St (list Z)) -> ISof ptr -> list Z -> Z -> Monad.M St (ISof ptr * Z * list Z * Z * option (list Z)).
Variable i_reset_of : forall ptr : Type, ISof ptr -> ISof ptr.
Variable i_end_of : forall (St ptr : Type), (option ptr -> Monad.M St unit) -> ISof ptr -> Monad.M St Z.
Variable ibl : ISof gptr -> list (gptr * Z).
(** The inflate states the gz layer can hold (       , HNE-1; pc-inflate 22:37Z): [I_BND] bounds their blocks. *)
Variable iok : ISof gptr -> Prop.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).

Local Notation G := (gzst gptr GDS (ISof gptr)).

(** ** The handle's blocks *)

Definition insz (g : G) : Z := if g_mode g =? GZ_READ then g_size g else g_size g * 2.
Definition outsz (g : G) : Z := if g_mode g =? GZ_READ then g_size g * 2 else g_size g.
Definition zbl (z : gz_z GDS (ISof gptr)) : list (gptr * Z) :=
  match z with ZDef d => gr_dblocks d | ZInf i => ibl i | ZNone => [] end.
Definition bufbl (g : G) : list (gptr * Z) :=
  if g_size g =? 0 then [] else gbufz (g_out g) (outsz g) ++ gbufz (g_in g) (insz g).

Definition hpre (g : G) : list (gptr * Z) := zbl (s_z (g_strm g)) ++ bufbl g.
Definition hpost (g : G) : list (gptr * Z) :=
  [(fst (g_path g), zlen (snd (g_path g)) + 1); (g_self g, GZ_STATE_SIZE)].
Definition hb (g : G) : list (gptr * Z) := hpre g ++ msgbl (g_msg g) ++ hpost g.
Definition hbo (f : option G) : list (gptr * Z) := match f with Some g => hb g | None => [] end.

Lemma hb_app : forall g Y, hb g ++ Y = hpre g ++ msgbl (g_msg g) ++ hpost g ++ Y.
Proof. intros g Y. unfold hb. rewrite <- !app_assoc. reflexivity. Qed.

(** ** The shape *)

Definition hshape (md : Z) (g : G) : Prop :=
  g_mode g = md
  /\ (g_msg g <> None -> g_err g <> Z_MEM_ERROR)
  /\ (g_size g = 0 -> s_z (g_strm g) = ZNone)
  /\ 8 <= g_want g <= 8192
  /\ (g_size g = 0 \/ g_size g = g_want g)
  /\ (md <> GZ_READ -> g_direct g <> 0 -> b_ptr (g_out g) = None /\ s_z (g_strm g) = ZNone)
  /\ zlen (snd (g_path g)) <= 4096
  /\ (forall p bs, g_msg g = Some (p, bs) -> zlen bs <= 16384)
  /\ (forall i, s_z (g_strm g) = ZInf i -> iok i).

Definition hinv (Y : list (gptr * Z)) (md : Z) (f : option G) : assn GSt :=
  fun s mo => QIp (hbo f ++ Y) s mo /\ (ybound Y /\ forall g, f = Some g -> hshape md g).

(** ** The bound *)

Hypothesis I_BND : forall i, iok i -> (length (ibl i) <= 6)%nat /\ Forall (fun xb => 0 <= snd xb) (ibl i)
  /\ szsumG (map gpz (ibl i)) <= 131072.

Lemma hb_facts : forall md g, hshape md g ->
  (length (hb g) <= 11)%nat /\ Forall (fun xb => 0 <= snd xb) (hb g) /\ szsumG (map gpz (hb g)) <= 1048576.
Proof.
  intros md g (EM & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8).
  assert (Z0 : 0 <= zlen (snd (g_path g))) by apply zlen_nonneg.
  assert (FZ : bfacts 6 268112 (zbl (s_z (g_strm g)))).   (* 1.4: 5968 + 4 * 65536 *)
  { unfold zbl. destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - apply bfacts_nil. lia.
    - unfold gr_dblocks, DInstance.dblocks. split; [cbn; lia|].
      split; [repeat constructor; cbn; lia| unfold szsumG, gpz; cbn; lia].
    - destruct (I_BND i (S8 i eq_refl)) as (A & B & C). split; [exact A|]. split; [exact B| lia]. }
  assert (FB : bfacts 2 32768 (bufbl g)).
  { unfold bufbl, insz, outsz, gbufz. destruct (g_size g =? 0) eqn:Es; [apply bfacts_nil; lia|].
    apply Z.eqb_neq in Es. assert (Hs : 8 <= g_size g <= 8192) by lia.
    apply (bfacts_mono (1 + 1) 2 (16384 + 16384) 32768); [| lia| lia]. apply bfacts_app.
    - destruct (b_ptr (g_out g)); [apply bfacts_one; [lia|]| apply bfacts_nil; lia].
      destruct (g_mode g =? GZ_READ); lia.
    - destruct (b_ptr (g_in g)); [apply bfacts_one; [lia|]| apply bfacts_nil; lia].
      destruct (g_mode g =? GZ_READ); lia. }
  assert (FM : bfacts 1 16385 (msgbl (g_msg g))).
  { unfold msgbl. destruct (g_msg g) as [[p bs]|] eqn:Em; [| apply bfacts_nil; lia].
    pose proof (S7 p bs eq_refl). pose proof (zlen_nonneg bs). apply bfacts_one; [lia| lia]. }
  assert (FP : bfacts 2 4345 (hpost g)).   (* 1.4: GZ_STATE_SIZE is 248 *)
  { unfold hpost, GZ_STATE_SIZE. split; [cbn; lia|]. split; [repeat constructor; cbn; lia|].
    unfold szsumG, gpz. cbn. lia. }
  pose proof (bfacts_app _ _ _ _ _ _ (bfacts_app _ _ _ _ _ _ FZ FB) (bfacts_app _ _ _ _ _ _ FM FP)) as H.
  unfold hb, hpre. destruct H as (A & B & C).
  split; [lia|]. split; [exact B| lia].
Qed.

Lemma room_of : forall L Y n, (length L <= 26)%nat -> Forall (fun xb => 0 <= snd xb) L ->
  szsumG (map gpz L) <= 8388608 -> ybound Y -> 0 <= n <= 1048576 -> mal_okP (L ++ Y) n.
Proof.
  intros L Y n HL HN HS (YL & YN & YS) Hn. apply mal_okP_of.
  - rewrite length_app. lia.
  - apply Forall_app. split; assumption.
  - rewrite map_app, szsumG_app'. unfold SUMMAX_G. change (2 ^ 24) with 16777216. lia.
  - unfold MAX_INPUT. lia.
Qed.

Lemma droom_of : forall L Y, (length L <= 23)%nat -> Forall (fun xb => 0 <= snd xb) L ->
  szsumG (map gpz L) <= 8388608 -> ybound Y -> droom mal_okP (L ++ Y).
Proof.
  intros L Y HL HN HS (YL & YN & YS). apply droom_ok.
  - rewrite length_app. lia.
  - apply Forall_app. split; assumption.
  - rewrite map_app, szsumG_app'. unfold SUMMAX_G, MAX_INPUT in *. change (2 ^ 24) with 16777216. lia.
Qed.

Lemma iroom_of : forall L Y, (length L <= 20)%nat -> Forall (fun xb => 0 <= snd xb) L ->
  szsumG (map gpz L) <= 8388608 -> ybound Y -> iroom (L ++ Y).
Proof.
  intros L Y HL HN HS (YL & YN & YS). split; [rewrite length_app; lia|]. split; [apply Forall_app; split; assumption|].
  rewrite map_app, szsumG_app'. unfold SUMMAX_G, MAX_INPUT in *. change (2 ^ 24) with 16777216. lia.
Qed.

(** ** The instance's operations: GzEq/GzEqStmt's [pops] *)

Definition gops : gz_ops (Monad.M GSt) gptr GDS (ISof gptr) :=
  gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params gr_d_end
    (i_init2_of GSt gptr g_malloc g_free g_fresh) (i_inflate_of GSt gptr g_malloc g_fresh) (i_reset_of gptr) (i_end_of GSt gptr g_free).

(** The handle facts as a pure premise, and back. *)
Lemma hinv_pure : forall {A} Y md f (m : Monad.M GSt A) (Q : A -> assn GSt),
  (ybound Y -> (forall g, f = Some g -> hshape md g) -> mspecLS LBUDGET (QIp (hbo f ++ Y)) m Q) ->
  mspecLS LBUDGET (hinv Y md f) m Q.
Proof. intros A Y md f m Q H. unfold hinv. apply mspecLS_pure. intros [YB SH]. exact (H YB SH). Qed.

Lemma hinv_intro : forall Y md f s mo, QIp (hbo f ++ Y) s mo -> ybound Y -> (forall g, f = Some g -> hshape md g) ->
  hinv Y md f s mo.
Proof. intros Y md f s mo H YB SH. split; [exact H| split; assumption]. Qed.

Lemma hinv_some : forall Y md g s mo, QIp (hb g ++ Y) s mo -> ybound Y -> hshape md g -> hinv Y md (Some g) s mo.
Proof. intros Y md g s mo H YB SH. apply hinv_intro; [exact H| exact YB|]. intros g0 E. injection E as <-. exact SH. Qed.

(** A handle update that keeps the blocks and the shape (most field updates: both premises by conversion). *)
Lemma hinv_upd : forall Y md g g' s mo, hb g' = hb g -> (hshape md g -> hshape md g') ->
  hinv Y md (Some g) s mo -> hinv Y md (Some g') s mo.
Proof.
  intros Y md g g' s mo E HS (H & YB & SH). apply hinv_some; [| exact YB| exact (HS (SH g eq_refl))].
  cbn [hbo] in H. rewrite E. exact H.
Qed.


(** An action that keeps every [QIp X] keeps the handle invariant. *)
Lemma frame_hinv : forall {A} (m : Monad.M GSt A) Y md f,
  (forall X, mspecLS LBUDGET (QIp X) m (fun _ => QIp X)) -> mspecLS LBUDGET (hinv Y md f) m (fun _ => hinv Y md f).
Proof.
  intros A m Y md f H. apply hinv_pure. intros YB SH. eapply mspecLS_post; [apply H|].
  intros a s mo HQ. apply hinv_intro; assumption.
Qed.

(** musl's wrappers at the instance. *)
Lemma c_write_LS : forall X fd bs, mspecLS LBUDGET (QIp X) (c_write gops fd bs) (fun _ => QIp X).
Proof.
  intros X fd bs. unfold c_write. cbn [gbind gret gsys_write gops gzopsMg].
  eapply mspecLS_seq; [apply g_sys_writeW_LS|]. intros r. apply mspecLS_ret. auto.
Qed.

Lemma c_read_LS : forall X fd n, mspecLS LBUDGET (QIp X) (c_read gops fd n) (fun _ => QIp X).
Proof.
  intros X fd n. unfold c_read. cbn [gbind gret gsys_read gops gzopsMg].
  eapply mspecLS_seq; [apply g_sys_readW_LS|]. intros [r bs]. apply mspecLS_ret. auto.
Qed.

Lemma c_close_LS : forall X fd, mspecLS LBUDGET (QIp X) (c_close gops fd) (fun _ => QIp X).
Proof.
  intros X fd. unfold c_close. cbn [gbind gret gsys_close gops gzopsMg].
  eapply mspecLS_seq; [apply g_sys_close_LS|]. intros r. apply mspecLS_ret. auto.
Qed.

Lemma c_lseek_LS : forall X fd off wh, mspecLS LBUDGET (QIp X) (c_lseek gops fd off wh) (fun _ => QIp X).
Proof.
  intros X fd off wh. unfold c_lseek. cbn [gbind gret gsys_lseek gops gzopsMg].
  eapply mspecLS_seq; [apply g_sys_lseekW_LS|]. intros r. apply mspecLS_ret. auto.
Qed.

Lemma c_open_LS : forall X path fl mode, mspecLS LBUDGET (QIp X) (c_open gops path fl mode) (fun _ => QIp X).
Proof.
  intros X path fl mode. unfold c_open. cbn [gbind gret gsys_open gsys_fcntl gops gzopsMg].
  eapply mspecLS_seq; [apply g_sys_openW_LS|]. intros r.
  eapply mspecLS_seq with (R := QIp X).
  - destruct ((0 <=? r) && negb (Z.land fl O_CLOEXEC =? 0)).
    + eapply mspecLS_seq; [apply g_sys_fcntl_LS|]. intros _. apply mspecLS_ret. auto.
    + apply mspecLS_ret. auto.
  - intros _. apply mspecLS_ret. auto.
Qed.

(** The allocator on a list with a block in the middle. *)
Lemma g_free_mid_LS : forall L X p n,
  mspecLS LBUDGET (QIp (L ++ (p, n) :: X)) (g_free (Some p)) (fun _ => QIp (L ++ X)).
Proof. intros L X p n. apply (fre_mid_LS LBUDGET QIp g_free); [exact g_free_LS| exact QIp_perm]. Qed.

Lemma g_free_none_LS : forall X, mspecLS LBUDGET (QIp X) (g_free None) (fun _ => QIp X).
Proof. intros X. unfold g_free. apply mspecLS_ret. auto. Qed.

(** ** gz_error *)

(** gz_error changes only [x] (its [have]), [err] and [msg]. *)
Definition hem (g g' : G) : Prop := g' = set_msg (g_msg g') (set_err (g_err g') (set_x (g_x g') g)).

Lemma zlen_app : forall {A} (l1 l2 : list A), zlen (l1 ++ l2) = zlen l1 + zlen l2.
Proof. intros A l1 l2. unfold zlen. rewrite length_app. lia. Qed.

Lemma gz_error_LS : forall Y md g err msg,
  (forall m, msg = Some m -> zlen m <= 4096) ->
  mspecLS LBUDGET (hinv Y md (Some g)) (gz_error gops g err msg) (fun g' s mo => hinv Y md (Some g') s mo /\ hem g g').
Proof.
  intros Y md g err msg HM. apply hinv_pure. intros YB SH. specialize (SH g eq_refl).
  pose proof SH as (EM & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8). cbn [hbo].
  unfold gz_error. cbn [gbind gret gfree gmalloc gops gzopsMg].
  eapply mspecLS_bind with (Q1 := fun g1' s mo => g1' = set_msg None g /\ QIp (hb (set_msg None g) ++ Y) s mo).
  { destruct (g_msg g) as [[p bs]|] eqn:Em.
    - assert (EE : (g_err g =? Z_MEM_ERROR) = false) by (apply Z.eqb_neq; apply S1; congruence).
      rewrite EE. cbn [negb].
      eapply mspecLS_seq with (R := QIp (hb (set_msg None g) ++ Y)).
      + eapply mspecLS_conseq; [apply (g_free_mid_LS (hpre g) (hpost g ++ Y) p (zlen bs + 1))| |].
        * intros s mo H. rewrite hb_app, Em in H. exact H.
        * intros u s mo H. rewrite hb_app. exact H.
      + intros _. apply mspecLS_ret. intros s mo H. split; [reflexivity| exact H].
    - apply mspecLS_ret. intros s mo H. split.
      + destruct g; cbn in Em |- *. subst. reflexivity.
      + rewrite !hb_app in H |- *. rewrite Em in H. exact H. }
  intros g1'. apply mspecLS_pure_l. intros ->. cbv zeta.
  set (g1 := set_msg None g).
  (* 1.4 (O5): gz_error no longer clears x.have: the state the error lands in is [g1] itself.  It is named [g2] in
     the program only (every use there is under [set_err err]), so the rest reads as at 1.3.1. *)
  assert (E2' : exists g2 : G, g2 = g1) by (exists g1; reflexivity). destruct E2' as [g2 E2].
  replace (set_err err g1) with (set_err err g2) by (rewrite E2; reflexivity).
  assert (F2 : hb g2 = hb g1 /\ g_msg g2 = None /\ g_mode g2 = md /\ g_size g2 = g_size g /\ g_want g2 = g_want g
     /\ g_direct g2 = g_direct g /\ b_ptr (g_out g2) = b_ptr (g_out g) /\ s_z (g_strm g2) = s_z (g_strm g)
     /\ g_path g2 = g_path g /\ (forall e, hem g (set_err e g2)) /\ (forall o e, hem g (set_msg o (set_err e g2)))).
  { subst g2 g1. (split; [reflexivity|]); (split; [reflexivity|]); (split; [exact EM|]);
      repeat (split; [reflexivity|]); split; intros; unfold hem; destruct g; reflexivity. }
  clear E2. destruct F2 as (HB2 & N2 & M2 & Z2 & W2 & D2 & O2 & T2 & P2 & HE2 & HE2').
  assert (SH2 : forall e, hshape md (set_err e g2)).
  { intros e. unfold hshape. cbn [set_err g_mode g_msg g_err g_size g_want g_direct g_out g_strm g_path].
    rewrite N2, M2, Z2, W2, D2, O2, T2, P2. split; [reflexivity|]. split; [intros C; contradiction|].
    split; [exact S2|]. split; [exact S3|]. split; [exact S4|]. split; [exact S5|]. split; [exact S6|].
    split; [intros p bs E; discriminate E| exact S8]. }
  assert (HQ2 : forall e s mo, QIp (hb g1 ++ Y) s mo -> hinv Y md (Some (set_err e g2)) s mo).
  { intros e s mo H. apply hinv_some; [| exact YB| apply SH2]. change (hb (set_err e g2)) with (hb g2). rewrite HB2.
    exact H. }
  destruct msg as [m|].
  2: { apply mspecLS_ret. intros s mo H. split; [apply HQ2; exact H| apply HE2]. }
  destruct (err =? Z_MEM_ERROR) eqn:EZ.
  { apply mspecLS_ret. intros s mo H. split; [apply HQ2; exact H| apply HE2]. }
  pose proof (HM m eq_refl) as HMl. pose proof (zlen_nonneg m) as Ml0. pose proof (zlen_nonneg (snd (g_path g))) as Pl0.
  change (g_path (set_err err g2)) with (g_path g2). rewrite P2.
  pose proof (hb_facts md (set_err err g2) (SH2 err)) as (HL & HN & HS).
  change (hb (set_err err g2)) with (hb g2) in HL, HN, HS. rewrite HB2 in HL, HN, HS.
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply g_malloc_LS; lia|]. intros s mo H. split; [exact H|].
    apply room_of; [lia| exact HN| lia| exact YB| lia]. }
  intros [q|]; cbn [optz app].
  - apply mspecLS_ret. intros s mo H. split; [| apply HE2'].
    apply hinv_some; [| exact YB|].
    + eapply QIp_perm; [| exact H].
      rewrite <- HB2, !hb_app, N2.
      change (hpre (set_msg (Some (q, snd (g_path g) ++ 58 :: 32 :: m)) (set_err err g2))) with (hpre g2).
      change (hpost (set_msg (Some (q, snd (g_path g) ++ 58 :: 32 :: m)) (set_err err g2))) with (hpost g2).
      change (msgbl (g_msg (set_msg (Some (q, snd (g_path g) ++ 58 :: 32 :: m)) (set_err err g2))))
        with [(q, zlen (snd (g_path g) ++ 58 :: 32 :: m) + 1)].
      cbn [msgbl app].
      replace (zlen (snd (g_path g) ++ 58 :: 32 :: m) + 1) with (zlen (snd (g_path g)) + zlen m + 3)
        by (unfold zlen; rewrite !length_app; cbn [length]; lia).
      apply Permutation_middle.
    + unfold hshape. cbn [set_msg set_err g_mode g_msg g_err g_size g_want g_direct g_out g_strm g_path].
      rewrite M2, Z2, W2, D2, O2, T2, P2.
      split; [reflexivity|]. split; [intros _; apply Z.eqb_neq; exact EZ|].
      split; [exact S2|]. split; [exact S3|]. split; [exact S4|]. split; [exact S5|]. split; [exact S6|].
      split; [| exact S8].
      intros p bs E. injection E as <- <-. unfold zlen in *. rewrite !length_app. cbn [length]. lia.
  - apply mspecLS_ret. intros s mo H. split; [exact (HQ2 Z_MEM_ERROR s mo H)| exact (HE2 Z_MEM_ERROR)].
Qed.

(** ** gz_reset *)


Lemma gz_reset_LS : forall Y md g,
  mspecLS LBUDGET (hinv Y md (Some g)) (gz_reset gops g) (fun g' => hinv Y md (Some g')).
Proof.
  intros Y md g. unfold gz_reset. cbn [gbind gret gops gzopsMg]. cbv zeta.
  destruct (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ);   (* 1.4: past is cleared first, in both modes *)
    (eapply mspecLS_bind;
     [ eapply mspecLS_pre; [apply gz_error_LS; intros m E; discriminate E|];
       intros s mo H; destruct H as (H & YB & SH); apply hinv_intro; [exact H| exact YB|];
       intros g0 E; injection E as <-; exact (SH g eq_refl)
     | intros g4; apply mspecLS_ret; intros s mo [H _];
       eapply hinv_upd; [ | | exact H ]; [ reflexivity | let HSx := fresh "HSx" in intros HSx; exact HSx ] ]).
Qed.

End WithCeiling.

(** hinv across a field update that keeps the blocks and the shape by conversion. *)
Ltac hinv_conv H := eapply hinv_upd; [ | | exact H ]; [ reflexivity | let HSx := fresh "HSx" in intros HSx; exact HSx ].
