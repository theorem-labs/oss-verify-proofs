(* SPDX-License-Identifier: MIT *)
(** * GzLB.LBWrite — no ENOMEM along the gz layer's write side, at the live budget

    The write side's functions keep the model's live budget at the handle, in the form (GzLB/LBHandle): from
    [hinv Y GZ_WRITE (Some g)] every path ends in [hinv] at the handle it returns, and every node on the way keeps the
    budget (GzLB/LBLogicS' [mspecLS]).  The API calls hold at every mode: at a handle that is not a write handle the
    entry test returns at once.
    - [LI g Y] is [hinv Y GZ_WRITE (Some g)]; a field update that keeps the fields [hb] and [hshape] read keeps it
      ([LI_upd], each field by computation).
    - Taken as a section hypothesis: gz_init at [hinv] ([H_INIT]).  gz_error is LBHandle's
      [gz_error_LS].  The inflate model is generic, as in GzEqStmt (header); only [I_BND] is used.
    - Here: gz_comp's loops, gz_comp, gz_zero, gz_seek_pending, gz_write's loops and gz_write; then the API calls
      gzwrite, gzfwrite, gzputc, gzputs, gzprintf, gzflush and gzsetparams. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe Malloc Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDP Require DP_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBLogicS LBDrv LBInst LBBase LBHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_LBWrite () := KReplay.lz_vm "##f;I47Corelib4Init9Datatypes3nat00C!sE;7nat_indI99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz6GzDefs4gzst00C!s~i6GzInst4GzSt4gptrC:!s~h7PlainE0!t-&9GzModelsL3GDS!vr<4list00!sF,7Numbers7BinNums1Z!sD/!sd3prod00!u8r4GzLB8LBLogicS7mspecLSI!wEu3GSt!u4uSpec6LB_Raw7LBUDGET!v_<6option00C;!vau7LBWrite3LBW2LIC!{~l7Gz!t#$<gz_wbuf_loop!t,j!v]$5Monad1M!yozHandle4gops!#3T;3fst!{>~cS<!{>&_munr!wbm5GzOps4gunrK!#6G?1!~4=bool00C56Stdlib6ZArith6BinInt1Z3eqbC!#6cr5s_ain!s}t6g_strmK!#56>1!tDt7set_srcK!uEuz_src01!wc=min!sC=sub!w%xize!tC=add!tCuin_off!x$ypos!{Fux!s}x3g_x!u{y!}Dw!t#$in!zBu4lput!y{ub_data!t|ug_!v{v4lsubI4ELinuxProcessSemantics?!s<25State5Model!#?d~!#?d$6LI_upd!#:/15Logic2eq!#7$u6g_sel!~~u5b_ptr!s}ug_o!{#wg_mode!s~wpath!u}wmsg!#C|~e3zbl!#7+ts_z!v'werr!x&wwan!z&u8g_direct!#Gy+7Classes?Relation!s6&;reflexivityC!~r73iff!smE=iff_R!sq&eI!#3c:0!#Ugv_z00K!s~y!#5cj!#M`,4mretK!#Tt@1K!#Q[B2!tgu5mbin!#DLm!#QP&7gz_comp!{Lt:Z_NO_FLUSH!#Jr?3!sD=8positive!sK/!w9:1!{l,5Lists7ListDef5skip!#I_<6to_na!#Qw~cS;!#Qw&re!#S0~!#S0,!yB$!uI~!uI,pre!#AJ~3LBW:!za&_LS!zdm!#UT&ret!s{s5gbind!#VR@2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.


(** deflate, deflateReset and deflateParams keep the stream's blocks ([set_dx] keeps the five pointers); strerror's
    text is short. *)
Lemma DDEF_EQ : forall d inb ao fl, gm_dblocks (fst (fst (fst (gm_d_deflate d inb ao fl)))) = gm_dblocks d.
Proof.
  intros d inb ao fl. unfold gm_d_deflate, DInstance.gd_deflate_of. cbv zeta.
  lazymatch goal with |- context [match ?e with _ => _ end] => destruct e end. reflexivity.
Qed.

Lemma DRES_EQ : forall d, gm_dblocks (gm_d_reset d) = gm_dblocks d.
Proof. intros d. reflexivity. Qed.

Lemma DPAR_EQ : forall d ao l st, gm_dblocks (fst (fst (gm_d_params d ao l st))) = gm_dblocks d.
Proof.
  intros d ao l st. unfold gm_d_params, DP_Bridge.gd_params_of. cbv zeta.
  lazymatch goal with |- context [match ?e with _ => _ end] => destruct e end. reflexivity.
Qed.

Lemma STRERR : forall e, zlen (gm_strerror e) < 64.
Proof. intros e. unfold gm_strerror. vm_compute. reflexivity. Qed.

Lemma msg_c : forall m m0 : list Z, Some m0 = Some m -> zlen m0 < 64 -> zlen m < 64.
Proof. intros m m0 E H. injection E as <-. exact H. Qed.

Section LBW.
(** inflate-generic header (GzLB/LBHandle; GzEqStmt's inflate model, with [ISof] implicit). *)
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

Hypothesis I_BND : forall i, (length (ibl i) <= 6)%nat /\ Forall (fun xb => 0 <= snd xb) (ibl i)
  /\ szsumG (map gpz (ibl i)) <= 131072.

Local Notation G := (gzst gptr GDS (ISof gptr)).
Local Notation gops := (LBHandle.gops i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation hinv := (LBHandle.hinv ibl).
Local Notation zbl := (LBHandle.zbl ibl).
Local Notation mLS := (mspecLS LBUDGET).

(** At a handle of mode [md <> GZ_WRITE] the write calls' entry test fails. *)
Lemma nw_of : forall md (g : G), md <> GZ_WRITE -> hshape md g -> not_writing g = true.
Proof.
  intros md g Hm (EM & _). unfold not_writing. rewrite EM. apply Z.eqb_neq in Hm. rewrite Hm. reflexivity.
Qed.

(** The live budget at a write handle and the caller's allocations [Y]. *)
Definition LI (g : G) (Y : list (gptr * Z)) : assn GSt := hinv Y GZ_WRITE (Some g).
Definition LIo (f : option G) (Y : list (gptr * Z)) : assn GSt := hinv Y GZ_WRITE f.

(** The section hypothesis, at [hinv]. *)
Hypothesis H_INIT : forall Y (g : G), g_size g = 0 ->
  mLS (hinv Y GZ_WRITE (Some g)) (gz_init gops g) (fun p => hinv Y GZ_WRITE (Some (fst p))).

Lemma H_ERR : forall Y (g : G) e msg, (forall m, msg = Some m -> zlen m < 64) ->
  mLS (LI g Y) (gz_error gops g e msg) (fun g' => LI g' Y).
Proof.
  intros Y g e msg HM. unfold LI. eapply mspecLS_post.
  - eapply gz_error_LS; first [exact I_BND | intros m Em; pose proof (HM m Em); lia].
  - intros g' s mo [H _]. exact H.
Qed.

Local Ltac gzr := cbn [LBHandle.gops gbind gret gunr gzops gmalloc gfree gfresh gsys_write gd_init2 gd_deflate gd_reset
                        gd_params gvsnprintf gstrerror] in *.

(* ------------------------------------------------------------------------- *)
(* Field updates and the file nodes                                          *)
(* ------------------------------------------------------------------------- *)

Lemma LI_upd : forall (g g' : G) Y s mo,
  g_self g' = g_self g -> g_size g' = g_size g -> b_ptr (g_in g') = b_ptr (g_in g) ->
  b_ptr (g_out g') = b_ptr (g_out g) -> g_mode g' = g_mode g -> g_path g' = g_path g -> g_msg g' = g_msg g ->
  zbl (s_z (g_strm g')) = zbl (s_z (g_strm g)) -> g_err g' = g_err g -> g_want g' = g_want g ->
  g_direct g' = g_direct g -> (s_z (g_strm g') = ZNone <-> s_z (g_strm g) = ZNone) ->
  LI g Y s mo -> LI g' Y s mo.
Proof.
  intros g g' Y s mo E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 H. unfold LI in *.
  apply (hinv_upd ibl Y GZ_WRITE g g' s mo); [| | exact H].
  - unfold hb, hpre, hpost, bufbl, gbufz, insz, outsz. rewrite E1, E2, E3, E4, E5, E6, E7, E8. reflexivity.
  - intros (M & S1 & S2 & S3 & S4 & S5 & S6 & S7). unfold hshape.
    rewrite E5, E7, E9, E2, E10, E11, E4, E6.
    refine (conj M (conj S1 (conj _ (conj S3 (conj S4 (conj _ (conj S6 S7))))))).
    + intros Hz. apply E12. exact (S2 Hz).
    + intros Hr Hd. destruct (S5 Hr Hd) as [Ho Hz]. split; [exact Ho| apply E12; exact Hz].
Qed.

(** A field update that allocates and frees nothing (each field by computation). *)
Local Ltac li_upd H := refine (LI_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H); first [reflexivity | apply iff_refl].

(** A new deflate state with the old one's blocks. *)
Lemma LI_setz : forall (g : G) d d' Y s mo, s_z (g_strm g) = ZDef d -> gm_dblocks d' = gm_dblocks d ->
  LI g Y s mo -> LI (set_z (ZDef d') g) Y s mo.
Proof.
  intros g d d' Y s mo Ez Ed H. refine (LI_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H); try reflexivity.
  - cbn [set_z set_strm g_strm s_z LBHandle.zbl]. rewrite Ez. cbn [LBHandle.zbl]. exact Ed.
  - cbn [set_z set_strm g_strm s_z]. rewrite Ez. split; intros C; discriminate C.
Qed.

(** A step that keeps [QIp X] for every [X] keeps [LI]. *)
Lemma LI_frame : forall {A} (m : Monad.M GSt A) (g : G) Y, (forall X, mLS (QIp X) m (fun _ => QIp X)) ->
  mLS (LI g Y) m (fun _ => LI g Y).
Proof. intros A m g Y H. unfold LI. apply frame_hinv. exact H. Qed.

(* ------------------------------------------------------------------------- *)
(* gz_comp                                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma gz_wloop_LS : forall n (g : G) Y, mLS (LI g Y) (gz_wloop gops n g) (fun p => LI (fst p) Y).
Proof.
  induction n as [|n IH]; intros g Y; cbn [gz_wloop]; gzr; [apply mspecLS_munr|].
  cbv zeta. destruct (x_next (g_x g) <? s_nout (g_strm g)).
  - eapply mspecLS_bind; [apply LI_frame; intros X; apply c_write_LS|]. intros [writ|e]; cbv beta iota.
    + eapply mspecLS_pre; [exact (IH (set_xnext (x_next (g_x g) + writ) (set_again 0 g)) Y)|]. intros s mo H. li_upd H.
    + eapply mspecLS_bind;
        [eapply mspecLS_pre;
           [apply (H_ERR Y (set_again (if blocked e then 1 else 0) (set_again 0 g))); intros m Em;
            exact (msg_c m _ Em (STRERR e))
           | intros s mo H; li_upd H]|].
      intros g'. apply mspecLS_ret. intros s mo H. exact H.
  - apply mspecLS_ret. intros s mo H. exact H.
Qed.

Lemma gz_direct_loop_LS : forall n (g : G) Y, mLS (LI g Y) (gz_direct_loop gops n g) (fun p => LI (fst p) Y).
Proof.
  induction n as [|n IH]; intros g Y; cbn [gz_direct_loop]; gzr; [apply mspecLS_munr|].
  cbv zeta. destruct (s_ain (g_strm g) =? 0).
  - apply mspecLS_ret. intros s mo H. exact H.
  -
    unfold in_read. destruct (in_short (set_again 0 g)); gzr;
      [eapply mspecLS_bind; [apply LI_frame; intros X; apply g_fresh_LS|]; intros bs|]; cbv beta.
    all: (eapply mspecLS_bind; [apply LI_frame; intros X; apply c_write_LS|]); intros [writ|e]; cbv beta iota.
    1,3: eapply mspecLS_pre; [exact (IH (in_advance writ (set_again 0 g)) Y)|]; intros s mo H; li_upd H.
    all: eapply mspecLS_bind;
           [eapply mspecLS_pre;
              [apply (H_ERR Y (set_again (if blocked e then 1 else 0) (set_again 0 g))); intros m Em;
               exact (msg_c m _ Em (STRERR e))
              | intros s mo H; li_upd H]|].
    all: intros g'; apply mspecLS_ret; intros s mo H; exact H.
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
  unfold in_read. destruct (in_short g2); gzr;
    [eapply mspecLS_bind; [apply LI_frame; intros X; apply g_fresh_LS|]; intros inb|]; cbv beta zeta.
  all: match goal with |- context [gm_d_deflate ?d0 ?ib ?ao ?fl] =>
         destruct (gm_d_deflate d0 ib ao fl) as [[[d' used] outb] rc] eqn:Ed;
         assert (Ed' : gm_dblocks d' = gm_dblocks d0)
           by (pose proof (DDEF_EQ d0 ib ao fl) as K; rewrite Ed in K; exact K)
       end.
  all: cbv beta iota zeta.
  all: set (g3 := out_put outb (in_advance used (set_z (ZDef d') g2))).
  all: assert (L3 : forall s mo, LI g2 Y s mo -> LI g3 Y s mo)
         by (intros s mo H; pose proof (LI_setz g2 d d' Y s mo Ez Ed' H) as H'; unfold g3; li_upd H').
  all: destruct (rc =? Z_STREAM_ERROR).
  1,3: eapply mspecLS_bind;
         [eapply mspecLS_pre; [apply (H_ERR Y g3); intros m Em; injection Em as <-; vm_compute; reflexivity| exact L3]|];
       intros g'; apply mspecLS_ret; intros s mo H; exact H.
  all: destruct (s_aout (g_strm g2) - s_aout (g_strm g3) =? 0);
         [apply mspecLS_ret; intros s mo H; exact (L3 s mo H)| eapply mspecLS_pre; [exact (IH g3 flush rc Y)| exact L3]].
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
    - match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end;
        [apply mspecLS_ret; intros s mo H; exact H|].
      destruct (s_z (g_strm g0)) as [|d|i] eqn:Ez; [apply mspecLS_munr| |apply mspecLS_munr].
      apply mspecLS_ret. intros s mo H. cbn [fst].
      pose proof (LI_setz g0 d (gm_d_reset d) Y s mo Ez (DRES_EQ d) H) as H'. li_upd H'.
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

Lemma gz_zero_loop_LS : forall n (g : G) first Y,
  mLS (LI g Y) (gz_zero_loop gops gfuel n g first) (fun p => LI (fst p) Y).
Proof.
  induction n as [|n IH]; intros g first Y; cbn [gz_zero_loop]; gzr; [apply mspecLS_munr|].
  cbv zeta.
  set (k := if g_size g >? g_skip g then g_skip g else g_size g).
  set (g1 := if first then set_inb (lput (b_data (g_in g)) 0 (zrep k 0)) g else g).
  assert (L2 : forall s mo, LI g Y s mo -> LI (set_src (SrcIn 0) (set_ain k g1)) Y s mo)
    by (intros s mo H; unfold g1; destruct first; li_upd H).
  eapply mspecLS_bind;
    [eapply mspecLS_pre; [exact (gz_comp_LS (set_src (SrcIn 0) (set_ain k g1)) Z_NO_FLUSH Y)| exact L2]|].
  intros [g2 r]. cbv beta iota. cbn [fst].
  destruct (r =? -1); [apply mspecLS_ret; intros s mo H; cbn [fst]; li_upd H|].
  match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end.
  - apply mspecLS_ret. intros s mo H. cbn [fst]. li_upd H.
  - eapply mspecLS_pre; [apply IH|]. intros s mo H. li_upd H.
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
  intros g Y. unfold gz_seek_pending. gzr.
  destruct (negb (g_skip g =? 0)); [exact (gz_zero_LS g Y)| apply mspecLS_ret; intros s mo H; exact H].
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_write                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma gz_wbuf_loop_LS : forall n (g : G) buf len Y,
  mLS (LI g Y) (gz_wbuf_loop gops gfuel n g buf len) (fun p => LI (fst p) Y).
Proof.
  ltac2:(KReplay.run1z (kr_t_LBWrite ()) [] "##nap%1p%2p'2g0000S10g000OQ!s-$!s'$2HS11g003`S12p,4ISofQ11O1O3S13g005DS14g005dS15O1Q15Q!s6$6BS16Q11Q15O2O1S17g006bS18g008GS19g009`S1:Q16Q!sq$;CS1;Q15O1O2S1<g00;eS1=f3f0O2S1>g00=HS1?g00>gS1@Q19O1!t1$!th0g00@;p,4CE__!s>&p,:i_init2_ofp,<i_inflate_!sB&reset!s3$8i_end!s1$9vsnprintfO7S1Ap,5gfuelf4f3f2f1O:Q1<Q1=g00A]S1BQ13Q!u6&f0O3S1Cf1O2i201ppB0120S1DO6i211YpB1121i223len!s3$2i233buf!s3$3i241g!s1$4S1Ei251n!si$5!t2$4Q!w0+7g00B:Q19Q1!t\%>Q1DO5Q18!s:/g00CdQ!vO<Q1AQ1<O6Q1DO6e!sb2Q1?!s`@!v4'g00E9!v7,DO6e!u%$1!s+$2!s+$3!s+$4Q10Q1E!uA7EXS1F!x{%F8S1Gg00FUS1H!xP5GlS1I!t_5f3O4O3g00IDS1JO2g00IbS1K!y<8K;S1LQ1J!s]$5f3n010!s#$2!{s%M!tX%LUS1Ng00M2S1Og00MOS1P!tI60O4g00NgS1Qg00ODS1R!sL9Q!uG4Q!uB80O4O3O2O2S1Sf2O2Q15g00P\S1T!wQ7Qg00R5S1Ug00SLS1V!sy61O4!t#$2S1Wg00TaS1X!sr8!trK1O4O3S1Y!sz%Zg00V:S1[!w68WSS1\g00XiS1]Q11g00ZAS1^!s}:2S1_!tX$R!sG9Q1YO2S1`g00[WS1af4Q1Jf0O3O3f1O5O5O!|=%9g00\mS1bQ1=f8f5f!vx$S1cQ1G!u]K9O4O3Q1JO2Q1F!s%'3f0Q!yq7Q!yl';O5f;!yl1!t`$NQ1Sf:!x?$Q!x:9WQ!w^9ZQ!vz7Q1\Q1_Q1`Q1af<!u|9=!u%&3!u%A>O5f>!u%1f;f7f6O4i262g2pB2126i274copy!s4$7i282g1!s2$8!v2C:!t^&!uz$9O2S1d!u}x;!u}4S1e!~/%]cS1ff=!tvA=O5f:f6f5g00_JS1g!zo%_dS1h!y76=!zo%iQ1g!uE$P!sJ=j!sJ$;!s:$g00a<S1k!sT$^!sZ;O2S1l!s\-Q!sW$g00bSS1m!s\?n!t^%g00cjS1o!tc=p!sO$!#=G$4!#<r'qg00eBS1r!s_=s!tf'qO1S1tg00fZS1u!sW=v!sW$7g00h1S1w!sI&p,3iblg00iRS1x!w[4I!sv:3S1yO3O2S1z!u`+jgS1{!tN=|!sO+l>S1}!sO=~!sO+mVS20!sO<21g00o0S22p-0g00o^S23g0107S24g010gS25g011A!sf2O2S26Q1yg012Y!sB67O3O4S28f4OB!},%!|}%!|w&:!|V$!|L%e!s2$ff=f=!zt%Q1iQ1jQ1lQ1nQ1pQ1sQ1vQ1zQ1|Q1~Q21Q!s~;i291bn011290102010!~8%9Q1=f5f6f2f1O4S29eQ29Q1ff6!}s:QQ1UQ!#9|76O4O1f5O2Q!#9ta6O4S2:O3S2;!su%!~t;]!|o<!si$<O2!#9`;6O4Q2;O2Q1af9Q1Jf5O3O3f6!#3[$f7f3f2!y@$1Q!~x86O4O2!~u?!sG,!~</Q2<O2!s>7!~O8!sj$!t5,o!t5@qQ!~/8!sG,tQ!}w8!sG,7Q!}o2Q!}j5!w^%=O3!te,{!v=C}!sGB!}<8!sG%!}4$Q23Q24Q25Q26Q2=Q!|Q%f0OBQ1=f4!ws%O4ei2:2H!{=%:i2;1HpB012;i2<2mo!s2$<i2=1s!s1$=Q19Q1bQ1cQ1=f3!{h'pB1000pB112<!s+$=Q1GQ1Of5!#C2$!#>j,!#Gw-=f9f6!sA&@!s>$<O2S2>f0g0141S2?!s;%g015HS2@!#Jt-3g015hS2A!#7G$4O3g016JS2B!sZ$6!sR$5O2S2C!sh%7bS2D!#I5G!t&$9<S2EO8Q2C!ss+Q2>f0Q1FQ2>Q1G!ts$:Xg01;6!#4R$FQ!u#'Q!tz11g01;[S2G!xG$Of:f7O2S2HO2!#B%$!#JtHf>!so$<=S2IQ15g01<[S2Jf7O1f;O3Q2HO:!#@<0i2>2x0i2?2g3i2@1rn200112>00012112?12@S2Ki2A1x!xN$AO5!si01!wn%Q1Cf7O!#L#$0O6!uq$=;S2L!x;,!uh12Q!w_+!#E@%O2S2M!st,6!st'S2N!yj'=f:f7!#Eh$f4f2!s0$!#M=$;!zF%!zA%O7g01>d!tI&!xM$Q!xHK2Q2EO8S2O!xF;!x3>Q!x-+!zt$S2P!x-R=f1Q!x%$Q2Jf6O1f:O3Q2P!w|3!wk7!wc%Q2M!u-$=Q!#Sh%5f0O3S2Q!vm/RQ2Ng01@N!v?,2OQ1=f2f5O2!si$Rg01B7!v'$f5O3f1O9!v-0!}[1Q2Qf7O2Q2K!x,,8!x{/!vd'F!~B93f<!~B%!w,$!v|:3!v|,=f:O2S2S!v|RAf3!v|,:O1f>O3Q2S!v|3!u:,=!u:0!{2@!ti'<f9O2S2TO2!{>%2f;O2!sx,<!sx'!{8,4f=!{8&0!{07f?f2!u+,9O1f=O3Q2Tf;O4!#?^/0!#?^&!wa1!xv'!u%'!#O7%O3!#Mi$!{9M;f8O2S2U!w;R?!{9/8O1f<O3Q2U!w;=;!w;,S2VeQ2Vei2B2r!~F%B!s+$?!u;$2i2C1z!{s&001!{s%412Ci2D1a!sP$DO;!#B|6i2E2L!#N\$E!#C[4!#Zs3!#7w%Q1Of1Q1NQ1O!#@'7Q1MO4!#AQ:!sC&!#C1G!sR$O3S2WO2S2XO2f1O2S2Y!#;p%S2Z!ww:!#E3R!t7%1Q!t%%!#E592W!sF&!#D^S!t,%2Q2XQ1af2Q1JQ2YO3O3Q1M!#Pu%2[!#8W+S2\O3Q!#=6$!#7\OQ2[!#7]%]!#7]_4!xK@F!s\$GQ2;!#@>%!#Rp>6O5f6!#^b12^!y5>!sC%!y5I2^!#^'&f4O2S2_O2S2`O2O4S2a!}SN8!}S-Q2_O1f5O3Q2`O:S2b!u3-101!#9j<!#>O/101!#dG9!wL%Zg01CbS2c!#e7BQ2\O7g01E7!sPA!y>&!xf@!t;FaO7Q!uiN9!uiH!#g2J1FMf5O1!#g6Hi2F2I!#HQ$F!s+$5f0O4!s0%o").
Qed.

Lemma gz_wdir_loop_LS : forall n (g : G) len Y,
  mLS (LI g Y) (gz_wdir_loop gops gfuel n g len) (fun p => LI (fst p) Y).
Proof.
  induction n as [|n IH]; intros g len Y; cbn [gz_wdir_loop]; gzr; [apply mspecLS_munr|].
  cbv zeta.
  eapply mspecLS_bind.
  {
    eapply mspecLS_pre; [exact (gz_comp_LS (set_ain (Z.min len UINT_MAX) g) Z_NO_FLUSH Y)|].
    intros s mo H. li_upd H. }
  intros [g2 r2]. cbv beta iota. cbn [fst].
  destruct (r2 =? -1); [apply mspecLS_ret; intros s mo H; cbn [fst]; li_upd H|].
  match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end;
    [apply mspecLS_ret; intros s mo H; cbn [fst]; li_upd H|].
  eapply mspecLS_pre; [apply IH|]. intros s mo H. li_upd H.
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
    intros [g3 [lft|]]; cbv beta iota; apply mspecLS_ret; intros s mo H; cbn [fst]; [exact H| li_upd H].
Qed.

(* ------------------------------------------------------------------------- *)
(* The write API at a write handle                                           *)
(* ------------------------------------------------------------------------- *)


Lemma err_clear_LS : forall Y (g : G), mLS (LI g Y) (gz_error gops g Z_OK None) (fun g' => LI g' Y).
Proof. intros Y g. apply (H_ERR Y g). intros m Em. discriminate Em. Qed.

Lemma lb_gzfwrite : forall buf sz n f Y,
  mLS (LIo f Y) (gzfwrite gops gfuel buf sz n f) (fun p => LIo (fst p) Y).
Proof.
  intros buf sz n [g|] Y; unfold gzfwrite; gzr; [| apply mspecLS_ret; intros s mo H; exact H].
  destruct (not_writing g); [apply mspecLS_ret; intros s mo H; exact H|].
  try (eapply mspecLS_bind; [exact (err_clear_LS Y g)|]; clear g; intros g).   (* 1.4: the error is cleared first *)
  cbv zeta. destruct (negb (sz =? 0) && negb ((n * sz) mod 2 ^ 64 / sz =? n)).
  - eapply mspecLS_bind; [apply (H_ERR Y g); intros m Em; injection Em as <-; vm_compute; reflexivity|].
    intros g'. apply mspecLS_ret. intros s mo H. exact H.
  - destruct ((n * sz) mod 2 ^ 64 =? 0); [apply mspecLS_ret; intros s mo H; exact H|].
    eapply mspecLS_bind; [exact (gz_write_LS g buf ((n * sz) mod 2 ^ 64) Y)|]. intros [g' put]. cbv beta iota.
    apply mspecLS_ret. intros s mo H. exact H.
Qed.

Lemma lb_gzputc : forall f c Y, mLS (LIo f Y) (gzputc gops gfuel f c) (fun p => LIo (fst p) Y).
Proof.
  intros [g|] c Y; unfold gzputc; gzr; [| apply mspecLS_ret; intros s mo H; exact H].
  destruct (not_writing g); [apply mspecLS_ret; intros s mo H; exact H|].
  try (eapply mspecLS_bind; [exact (err_clear_LS Y g)|]; clear g; intros g).   (* 1.4: the error is cleared first *)
  eapply mspecLS_bind; [exact (gz_seek_pending_LS g Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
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
  try (eapply mspecLS_bind; [exact (err_clear_LS Y g)|]; clear g; intros g).   (* 1.4: the error is cleared first *)
  cbv zeta. destruct (zlen str >? INT_MAX).
  - eapply mspecLS_bind; [apply (H_ERR Y g); intros m Em; injection Em as <-; vm_compute; reflexivity|].
    intros g'. apply mspecLS_ret. intros s mo H. exact H.
  - eapply mspecLS_bind; [exact (gz_write_LS g str (zlen str) Y)|]. intros [g' put]. cbv beta iota.
    apply mspecLS_ret. intros s mo H. exact H.
Qed.

Lemma lb_gzflush : forall f fl Y, mLS (LIo f Y) (gzflush gops gfuel f fl) (fun p => LIo (fst p) Y).
Proof.
  intros [g|] fl Y; unfold gzflush; gzr; [| apply mspecLS_ret; intros s mo H; exact H].
  destruct (not_writing g); [apply mspecLS_ret; intros s mo H; exact H|].
  try (eapply mspecLS_bind; [exact (err_clear_LS Y g)|]; clear g; intros g).   (* 1.4: the error is cleared first *)
  destruct ((fl <? 0) || (fl >? Z_FINISH)); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (gz_seek_pending_LS g Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
  destruct (r1 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (gz_comp_LS g1 fl Y)|]. intros [g2 r2]. cbv beta iota.
  apply mspecLS_ret. intros s mo H. exact H.
Qed.

Lemma lb_gzsetparams : forall f lv st Y,
  mLS (LIo f Y) (gzsetparams gops gfuel f lv st) (fun p => LIo (fst p) Y).
Proof.
  intros [g|] lv st Y; unfold gzsetparams; gzr; [| apply mspecLS_ret; intros s mo H; exact H].
  destruct (not_writing g || negb (g_direct g =? 0)); [apply mspecLS_ret; intros s mo H; exact H|].
  try (eapply mspecLS_bind; [exact (err_clear_LS Y g)|]; clear g; intros g).   (* 1.4: the error is cleared first *)
  destruct ((lv =? g_level g) && (st =? g_strategy g)); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (gz_seek_pending_LS g Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
  destruct (r1 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind with (Q1 := fun p => LI (fst p) Y).
  { destruct (negb (g_size g1 =? 0)); [| apply mspecLS_ret; intros s mo H; exact H].
    eapply mspecLS_bind with (Q1 := fun p => LI (fst p) Y).
    { destruct (negb (s_ain (g_strm g1) =? 0)); [exact (gz_comp_LS g1 Z_BLOCK Y)|].
      apply mspecLS_ret. intros s mo H. exact H. }
    intros [ga ra]. cbv beta iota. cbn [fst].
    destruct (ra =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
    destruct (s_z (g_strm ga)) as [|d|i] eqn:Ez; [apply mspecLS_munr| |apply mspecLS_munr].
    destruct (gm_d_params d (s_aout (g_strm ga)) lv st) as [[d' outb] rc] eqn:Ep. cbv beta iota zeta.
    assert (Ed' : gm_dblocks d' = gm_dblocks d).
    { pose proof (DPAR_EQ d (s_aout (g_strm ga)) lv st) as K. rewrite Ep in K. exact K. }
    apply mspecLS_ret. intros s mo H. cbn [fst].
    pose proof (LI_setz ga d d' Y s mo Ez Ed' H) as H'. li_upd H'. }
  intros [g2 r2]. cbv beta iota. cbn [fst].
  destruct (r2 =? -1); apply mspecLS_ret; intros s mo H; cbn [fst]; unfold LIo; [exact H| li_upd H].
Qed.

Lemma gz_vacate_LS : forall (g : G) Y, mLS (LI g Y) (gz_vacate gops gfuel g) (fun p => LI (fst p) Y).
Proof.
  intros g Y. unfold gz_vacate. gzr.
  match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end;
    [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (gz_comp_LS g Z_NO_FLUSH Y)|]. intros [g1 r]. cbv beta iota. cbn [fst].
  match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end;
    apply mspecLS_ret; intros s mo H; cbn [fst]; cbv zeta; li_upd H.
Qed.

Lemma lb_gzprintf : forall f fmt args Y,
  mLS (LIo f Y) (gzprintf gops gfuel f fmt args) (fun p => LIo (fst p) Y).
Proof.
  intros [g|] fmt args Y; unfold gzprintf, gzvprintf; gzr; [| apply mspecLS_ret; intros s mo H; exact H].
  destruct (not_writing g); [apply mspecLS_ret; intros s mo H; exact H|].
  try (eapply mspecLS_bind; [exact (err_clear_LS Y g)|]; clear g; intros g).   (* 1.4: the error is cleared first *)
  eapply mspecLS_bind with (Q1 := fun p => LI (fst p) Y).
  { destruct (Z.eqb_spec (g_size g) 0) as [E|E]; [exact (H_INIT Y g E)|].
    apply mspecLS_ret. intros s mo H. exact H. }
  intros [g0 r0]. cbv beta iota. cbn [fst].
  destruct (r0 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [exact (gz_seek_pending_LS g0 Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
  destruct (r1 =? -1); [apply mspecLS_ret; intros s mo H; exact H|].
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
    { eapply mspecLS_pre; [apply gz_vacate_LS|]. intros s mo H. pose proof (L3 s mo H) as H3. li_upd H3. }
    intros [g5 vr5]. cbv beta iota zeta. cbn [fst].
    destruct vr5.
    + eapply mspecLS_bind with (Q1 := fun g7 => LI g7 Y).
      * match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end.
        -- eapply mspecLS_pre; [apply (H_ERR Y); intros m Em; injection Em as <-; vm_compute; reflexivity|].
           intros s mo H. li_upd H.
        -- apply mspecLS_ret. intros s mo H. li_upd H.
      * intros g7. apply mspecLS_ret. intros s mo H. exact H.
    + match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end;
        apply mspecLS_ret; intros s mo H; exact H.
Qed.

(* ------------------------------------------------------------------------- *)
(* The write API at every mode (form)                           *)
(* ------------------------------------------------------------------------- *)

(** At a handle that is not a write handle, an API call that starts with [not_writing] returns at once. *)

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

(** gz_comp and gz_seek_pending in the binder order (LBOpen's and LBHarness's HCOMP / HSEEKP). *)
Lemma gz_comp_hinv : forall Y (g : G) flush,
  mLS (hinv Y GZ_WRITE (Some g)) (gz_comp gops gfuel g flush) (fun r => hinv Y GZ_WRITE (Some (fst r))).
Proof. intros Y g flush. exact (gz_comp_LS g flush Y). Qed.

Lemma gz_seek_pending_hinv : forall Y (g : G),
  mLS (hinv Y GZ_WRITE (Some g)) (gz_seek_pending gops gfuel g) (fun r => hinv Y GZ_WRITE (Some (fst r))).
Proof. intros Y g. exact (gz_seek_pending_LS g Y). Qed.

End LBW.
