(* SPDX-License-Identifier: MIT *)
(** * GzLB.LBRead — no ENOMEM along the gz layer's read side and gzlib's calls, at the live budget


    In form (GzLB/LBHandle): from [hinv Y GZ_READ (Some g)] every path of the read side ends in [hinv] at
    the handle it returns, and every node on the way keeps the budget (GzLB/LBLogicS' [mspecLS]).  The API calls hold
    at every mode: at a handle that is not a read handle the entry test returns at once.  gzlib's calls hold at every
    mode directly.
    - [hinv_fields]: a field update that keeps the fields [hb] and [hshape] read keeps [hinv] (each field by
      computation).
    - Taken as section hypotheses: gz_load, gz_avail and gz_look at [hinv Y GZ_READ]
      ([H_LOAD], [H_AVAIL], [H_LOOK]).  gz_error and gz_reset are LBHandle's [gz_error_LS] and [gz_reset_LS].
    - The inflate model is generic, as in GzEqStmt (header): inflate keeps its state's blocks
      ([I_INFL]) and its message is short ([I_MSG]); [I_BND] bounds the blocks (for gz_error).
    - Here: gz_decomp, gz_fetch, gz_skip, gz_skip_pending and gz_read with their loops; the API calls gzread,
      gzfread, gzgetc / gzgetc_, gzungetc, gzgets and gzdirect; gzlib's gzbuffer, gzrewind, gzseek64 / gzseek,
      gzoffset64 / gzoffset and gzclearerr (gztell, gzeof and gzerror are pure). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe Malloc Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBLogicS LBDrv LBInst LBBase LBHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_LBRead () := KReplay.lz_vm "##x-I47Corelib4Init9Datatypes4list00!sF=prod00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6GzInst4GzSt4gptr!tF,7Numbers7BinNums1Z!td>6option00I!tfi2Gz6GzDefs4gzst00C:!s~h7PlainE0!un&9GzModelsL3GDS!t2r4GzLB8LBLogicS7mspecLSI!x#u3GS!v@u4Spec6LB_Raw7LBUDGET!v?zHandle4hinvC!yUl5GzLib8gzseek64!t#j!v4$5Monad1M!v,~le4gopsC!|~;3fst!vJs6not_rw!#4$<bool00K!~bC1!w2u4mretK!#5i@1K!#4i>3!sD=8positive03!w6<4negb!wT=orbC56Stdlib6ZArith6BinInt1Z3eqbC!#5lr5g_err!s}t4Z_OK!s|t;Z_BUF_ERROR!t't8SEEK_SET!t$zCUR!y+=and!xg>ltb!zR@1!sa=add!yJux_pos!s}t3g_x!s{t6g_pa!#59n!s~,skip!w?=gt!x?>su!~$u:GZ_OFF_MAX!tG=opp!v%wmode!s~t7GZ_READ!#5Jvhow!#5JtCOPY!#:Qt5mbind!#<;;3sum!#I<k!#=Y$Ops7c_lseek!vCug_f!#4@t6x_have!u|s8gz_erro!#;ft:set_skip14!#9etset!#5Kx7set_eof!u%yhave!#DBC2!uKy!#:nv!t#$ainK!#G-@2!ztpL!s^$rewind_st!tJB1!ukt9set_xnex!#<aux_!s~$!#Sc~;!#Sc%_retI4ELinuxProcessSemantics?!s<25State5Model!#SDt!tm0<!tm'bind!#PD~e:frame_hinv!t6~le:!#9_%_LS!xG~!xG-preC;!t7u6LBRead3LBR5H_ERR!#=G15!tU$2eq00C!s@76eq_!#=}4!sB%5False!#^s3!sC%4True!#SS3!sB/1!t?89!s{$_ind!#D\;2l!}{u4zlen!#L;?2!#SgF2!x2~3LBR;hinv_fieldsK!x8;!#6<t6g_self!s~xiz!#Hqt5b_pt!#V<ug_in!t{ug_ou!#Opwpath!t}wmsg!#6{~e3zbl!u-t3s_z!{#xtrm!s~wwan!y'u8g_direct!#6z+7Classes?Relation!s6&;reflexivity!#7P73iff!smE=iff_R!sq&e!#pLv_z00K!s~y1!#7u~LBR>!#G9,_LS!#H@oOps4gret!s{s5gbind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section LBR.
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

(** The inflate model's facts used here (names): its blocks are bounded, inflate keeps them, and its
    message is short. *)
Hypothesis I_BND : forall i, (length (ibl i) <= 6)%nat /\ Forall (fun xb => 0 <= snd xb) (ibl i)
  /\ szsumG (map gpz (ibl i)) <= 131072.
Hypothesis I_INFL : forall Q i inb ao,
  mspecLS LBUDGET Q (i_inflate_of GSt gptr i inb ao)
    (fun r s mo => Q s mo /\ ibl (fst (fst (fst (fst r)))) = ibl i
                   /\ (forall m, snd r = Some m -> zlen m <= 4096)).

Local Notation G := (gzst gptr GDS (ISof gptr)).
Local Notation gops := (LBHandle.gops i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation hinv := (LBHandle.hinv ibl).
Local Notation zbl := (LBHandle.zbl ibl).
Local Notation mLS := (mspecLS LBUDGET).
Local Notation RI g Y := (hinv Y GZ_READ (Some g)).

(* ------------------------------------------------------------------------- *)
(* Field updates                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma hinv_fields : forall Y md (g g' : G) s mo,
  g_self g' = g_self g -> g_size g' = g_size g -> b_ptr (g_in g') = b_ptr (g_in g) ->
  b_ptr (g_out g') = b_ptr (g_out g) -> g_mode g' = g_mode g -> g_path g' = g_path g -> g_msg g' = g_msg g ->
  zbl (s_z (g_strm g')) = zbl (s_z (g_strm g)) -> g_err g' = g_err g -> g_want g' = g_want g ->
  g_direct g' = g_direct g -> (s_z (g_strm g') = ZNone <-> s_z (g_strm g) = ZNone) ->
  hinv Y md (Some g) s mo -> hinv Y md (Some g') s mo.
Proof.
  intros Y md g g' s mo E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 H.
  apply (hinv_upd ibl Y md g g' s mo); [| | exact H].
  - unfold hb, hpre, hpost, bufbl, gbufz, insz, outsz. rewrite E1, E2, E3, E4, E5, E6, E7, E8. reflexivity.
  - intros (M & S1 & S2 & S3 & S4 & S5 & S6 & S7). unfold hshape.
    rewrite E5, E7, E9, E2, E10, E11, E4, E6.
    refine (conj M (conj S1 (conj _ (conj S3 (conj S4 (conj _ (conj S6 S7))))))).
    + intros Hz. apply E12. exact (S2 Hz).
    + intros Hr Hd. destruct (S5 Hr Hd) as [Ho Hz]. split; [exact Ho| apply E12; exact Hz].
Qed.

(** The same zlib state written back. *)

(** A new inflate state with the old one's blocks. *)
Lemma hinv_setz_inf : forall Y md (g : G) i i' s mo, s_z (g_strm g) = ZInf i -> ibl i' = ibl i ->
  hinv Y md (Some g) s mo -> hinv Y md (Some (set_z (ZInf i') g)) s mo.
Proof.
  intros Y md g i i' s mo Ez Ei H. refine (hinv_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H); try reflexivity.
  - cbn [set_z set_strm g_strm s_z LBHandle.zbl]. rewrite Ez. cbn [LBHandle.zbl]. exact Ei.
  - cbn [set_z set_strm g_strm s_z]. rewrite Ez. split; intros C; discriminate C.
Qed.

(** At a handle of mode [md], the entry tests of the other side fail. *)
Lemma nr_of : forall md (g : G), md <> GZ_READ -> hshape md g -> not_reading g = true.
Proof.
  intros md g Hm (EM & _). unfold not_reading. rewrite EM. apply Z.eqb_neq in Hm. rewrite Hm. reflexivity.
Qed.

Lemma mode_nr : forall md (g : G), md <> GZ_READ -> hshape md g -> (g_mode g =? GZ_READ) = false.
Proof. intros md g Hm (EM & _). rewrite EM. apply Z.eqb_neq. exact Hm. Qed.

Local Ltac hf H := refine (hinv_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H); first [reflexivity | apply iff_refl].
Local Ltac dif := match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end.
Local Ltac rt := apply mspecLS_ret; let s := fresh "s" in let mo := fresh "mo" in let H := fresh "H" in
                 intros s mo H; exact H.

(** The section hypotheses, at [hinv Y GZ_READ]. *)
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

Local Ltac gzr := cbn [LBHandle.gops gbind gret gunr gzops gmalloc gfree gfresh gi_inflate gi_reset gstrerror] in *.

(* ------------------------------------------------------------------------- *)
(* gz_decomp                                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma gz_decomp_loop_LS : forall n (g : G) user acc had rprev Y,
  mLS (RI g Y) (gz_decomp_loop gops gfuel n g user acc had rprev) (fun r => RI (fst (fst r)) Y).
Proof.
  induction n as [|n IH]; intros g user acc had rprev Y; cbn [gz_decomp_loop]; gzr; [apply mspecLS_munr|].
  eapply mspecLS_bind with (Q1 := fun p => RI (fst p) Y).
  { dif; [exact (H_AVAIL Y g)| rt]. }
  intros [g1 r1]. cbv beta iota. cbn [fst].
  destruct (r1 =? -1); [rt|].
  dif.
  { (* 1.4: "unexpected end of file" only where the read did not stall ([again] = 0) *)
    eapply mspecLS_bind with (Q1 := fun g' => RI g' Y).
    - dif; [apply (H_ERR Y GZ_READ g1); intros m Em; injection Em as <-; vm_compute; reflexivity| rt].
    - intros g'. rt. }
  destruct (s_z (g_strm g1)) as [|d|is] eqn:Ez; [apply mspecLS_munr| apply mspecLS_munr|].
  eapply mspecLS_bind; [exact (I_INFL (RI g1 Y) is (in_avail g1) (s_aout (g_strm g1)))|].
  intros [[[[is' used] outb] rc] zmsg]. cbn [fst snd].
  apply mspecLS_pure. intros [Ib Im].
  cbv beta iota zeta.
  assert (L2 : forall s mo, RI g1 Y s mo -> RI (set_z (ZInf is') g1) Y s mo)
    by (intros s mo H; exact (hinv_setz_inf Y GZ_READ g1 is is' s mo Ez Ib H)).
  destruct user; cbv beta iota zeta;
    (* 1.4: any output clears [junk]: case the test before the walk *)
    match goal with |- context [if ?c then set_junk 0 _ else _] => destruct c end; cbv beta iota zeta;
    repeat dif;
    first
    [ eapply mspecLS_bind;
        [ eapply mspecLS_pre;
            [ first
              [ apply (H_ERR Y GZ_READ); intros m Em; injection Em as <-; vm_compute; reflexivity
              | apply (H_ERRb Y GZ_READ); intros m Em; injection Em as <-;
                destruct zmsg as [m0|]; [exact (Im m0 eq_refl)| vm_compute; discriminate] ]
            | intros s mo H; hf (L2 s mo H) ]
        | intros g'; rt ]
    | eapply mspecLS_pre; [apply IH| intros s mo H; hf (L2 s mo H)]
    | apply mspecLS_ret; intros s mo H; cbn [fst]; hf (L2 s mo H) ].
Qed.

Lemma gz_decomp_LS : forall (g : G) user Y,
  mLS (RI g Y) (gz_decomp gops gfuel g user) (fun r => RI (fst (fst r)) Y).
Proof.
  intros g user Y. unfold gz_decomp. gzr. cbv zeta.
  eapply mspecLS_bind; [exact (gz_decomp_loop_LS gfuel g user [] (s_aout (g_strm g)) Z_OK Y)|].
  intros [[g1 acc] rc]. cbv beta iota zeta. cbn [fst].
  dif; apply mspecLS_ret; intros s mo H; cbn [fst]; destruct user; hf H.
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
        dif; apply mspecLS_ret; intros s mo H; cbn [fst]; hf H.
      + dif.
        * cbv zeta. eapply mspecLS_bind.
          { eapply mspecLS_pre; [exact (gz_decomp_LS (set_nout 0 (set_aout (g_size g * 2) g)) false Y)|].
            intros s mo H. hf H. }
          intros [[gb x] rb]. cbv beta iota. cbn [fst].
          dif; rt.
        * (* 1.4: an unknown [how] *)
          eapply mspecLS_bind;
            [first [ apply (H_ERR Y GZ_READ g); intros m Em; injection Em as <-; vm_compute; reflexivity
                   | apply (H_ERRb Y GZ_READ g); intros m Em; injection Em as <-; vm_compute; discriminate ]|].
          intros g'. rt. }
  intros [[g1 r1] done]. cbv beta iota. cbn [fst].
  destruct done; [rt|].
  dif; [exact (IH g1 Y)| rt].
Qed.

Lemma gz_fetch_LS : forall (g : G) Y, mLS (RI g Y) (gz_fetch gops gfuel g) (fun r => RI (fst r) Y).
Proof. intros g Y. unfold gz_fetch. gzr. dif; [rt| exact (gz_fetch_loop_LS gfuel g Y)]. Qed.

Lemma gz_skip_loop_LS : forall n (g : G) Y,
  mLS (RI g Y) (gz_skip_loop gops gfuel n g) (fun r => RI (fst r) Y).
Proof.
  induction n as [|n IH]; intros g Y; cbn [gz_skip_loop]; gzr; [apply mspecLS_munr|].
  eapply mspecLS_bind with (Q1 := fun p => RI (fst (fst p)) Y).
  { dif.
    - apply mspecLS_ret. intros s mo H. cbn [fst]. unfold gz_skip_have. cbv zeta. hf H.
    - dif.
      + eapply mspecLS_bind with (Q1 := fun g' => RI g' Y).
        * dif; [apply (H_ERR Y GZ_READ g); intros m Em; injection Em as <-; vm_compute; reflexivity| rt].
        * intros g'. apply mspecLS_ret. intros s mo H. cbn [fst]. hf H.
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
      - dif; [apply (H_ERR Y GZ_READ g); intros m Em; injection Em as <-; vm_compute; reflexivity| rt].
      - intros g'. rt. }
    dif.
    { eapply mspecLS_bind; [exact (gz_fetch_LS g Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
      dif; [rt| exact (IH g1 len acc Y)]. }
    dif.
    + eapply mspecLS_bind; [exact (H_LOAD Y g (Z.min len UINT_MAX))|]. intros [[g1 got] r1].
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
  apply mspecLS_ret. intros s mo H. cbn [fst] in H |- *.
  match goal with |- context [if ?b then set_past 1 _ else _] => destruct b end; hf H.
Qed.

(* ------------------------------------------------------------------------- *)
(* The read API at a read handle                                             *)
(* ------------------------------------------------------------------------- *)

Lemma read_unstall_LS : forall Y (g : G), mLS (RI g Y) (read_unstall gops g) (fun g' => RI g' Y).
Proof.
  intros Y g. unfold read_unstall. gzr.
  dif; [apply (H_ERRb Y GZ_READ g); intros m Em; discriminate Em| rt].
Qed.

Lemma lb_gzread : forall f len Y,
  mLS (hinv Y GZ_READ f) (gzread gops gfuel f len) (fun r => hinv Y GZ_READ (fst (fst r))).
Proof.
  intros [g0|] len Y; unfold gzread; gzr; [| rt].
  dif; [rt|].
  eapply mspecLS_bind; [exact (read_unstall_LS Y g0)|]. intros g.
  dif.
  - eapply mspecLS_bind with (Q1 := fun g' => RI g' Y).
    + dif; [apply (H_ERR Y GZ_READ g); intros m Em; injection Em as <-; vm_compute; reflexivity| rt].
    + intros g'. rt.
  - eapply mspecLS_bind; [exact (gz_read_LS g len Y)|]. intros [g1 got]. cbv beta iota zeta. cbn [fst].
    dif; [rt|].
    dif; [| rt].
    eapply mspecLS_bind;
      [first [ apply (H_ERR Y GZ_READ g1); intros m Em; injection Em as <-; vm_compute; reflexivity
             | apply (H_ERRb Y GZ_READ g1); intros m Em; injection Em as <-; vm_compute; discriminate ]|].
    intros g'. rt.
Qed.

Lemma lb_gzfread : forall size nitems f Y,
  mLS (hinv Y GZ_READ f) (gzfread gops gfuel size nitems f) (fun r => hinv Y GZ_READ (fst (fst r))).
Proof.
  intros size nitems [g0|] Y; unfold gzfread; gzr; [| rt].
  dif; [rt|].
  eapply mspecLS_bind; [exact (read_unstall_LS Y g0)|]. intros g.
  cbv zeta. dif.
  - eapply mspecLS_bind with (Q1 := fun g' => RI g' Y).
    + dif; [apply (H_ERR Y GZ_READ g); intros m Em; injection Em as <-; vm_compute; reflexivity| rt].
    + intros g'. rt.
  - dif; [rt|].
    eapply mspecLS_bind; [exact (gz_read_LS g ((nitems * size) mod 2 ^ 64) Y)|]. intros [g1 got]. cbv beta iota.
    rt.
Qed.

Lemma lb_gzgetc : forall f Y, mLS (hinv Y GZ_READ f) (gzgetc gops gfuel f) (fun r => hinv Y GZ_READ (fst r)).
Proof.
  intros [g0|] Y; unfold gzgetc; gzr; [| rt].
  dif; [rt|].
  eapply mspecLS_bind; [exact (read_unstall_LS Y g0)|]. intros g.
  dif.
  - cbv zeta. apply mspecLS_ret. intros s mo H. cbn [fst]. hf H.
  - eapply mspecLS_bind; [exact (gz_read_LS g 1 Y)|]. intros [g1 got]. cbv beta iota. rt.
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
  eapply mspecLS_bind; [exact (read_unstall_LS Y gl)|]. intros g0.
  eapply mspecLS_bind; [exact (gz_skip_pending_LS g0 Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
  dif; [rt|].
  dif; [rt|].
  cbv zeta.
  dif.
  - apply mspecLS_ret. intros s mo H. cbn [fst]. hf H.
  - dif.
    + eapply mspecLS_bind with (Q1 := fun g' => RI g' Y).
      * dif; [apply (H_ERR Y GZ_READ g1); intros m Em; injection Em as <-; vm_compute; reflexivity| rt].
      * intros g'. rt.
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
  try (eapply mspecLS_bind; [exact (read_unstall_LS Y g)|]; clear g; intros g).   (* 1.4: a stall is cleared first *)
  eapply mspecLS_bind; [exact (gz_skip_pending_LS g Y)|]. intros [g1 r1]. cbv beta iota. cbn [fst].
  dif; [rt|].
  dif; [rt|].
  eapply mspecLS_bind; [exact (gzgets_loop_LS gfuel g1 (len - 1) [] Y)|]. intros [[g2 got] failed]. cbv beta iota.
  destruct failed; rt.
Qed.

Lemma lb_gzdirect : forall f Y, mLS (hinv Y GZ_READ f) (gzdirect gops gfuel f) (fun r => hinv Y GZ_READ (fst r)).
Proof.
  intros [g|] Y; unfold gzdirect; gzr; [| rt].
  eapply mspecLS_bind with (Q1 := fun g0 => hinv Y GZ_READ (Some g0)).
  { dif.
    - eapply mspecLS_bind; [exact (H_LOOK Y g)|]. intros [g' x]. cbv beta iota.
      apply mspecLS_ret. intros s mo H. cbn [fst] in H.
      first [exact H | unfold gz_skip_have; cbv zeta; hf H].
    - first [rt | apply mspecLS_ret; intros s mo H; unfold gz_skip_have; cbv zeta; hf H]. }
  intros g0. first [rt | apply mspecLS_ret; intros s mo H; cbn [fst]; unfold gz_skip_have; cbv zeta; hf H].
Qed.

(* ------------------------------------------------------------------------- *)
(* The read API at every mode (form)                            *)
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


Lemma gzungetc_LS : forall Y md f c,
  mLS (hinv Y md f) (gzungetc gops gfuel c f) (fun r => hinv Y md (fst r)).
Proof.
  intros Y md f c. destruct (Z.eq_dec md GZ_READ) as [->|Hm]; [exact (lb_gzungetc c f Y)|].
  apply hinv_pure. intros YB SH. destruct f as [g|]; unfold gzungetc; gzr.
  - rewrite (mode_nr _ g Hm (SH g eq_refl)). cbn [negb].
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
  apply (hinv_upd ibl Y md g); [reflexivity| |exact H].
  intros (M & S1 & S2 & S3 & S4 & S5 & S6 & S7). unfold hshape.
  cbn [set_want g_mode g_msg g_err g_size g_strm g_want g_direct g_out g_path].
  refine (conj M (conj S1 (conj S2 (conj _ (conj _ (conj S5 (conj S6 S7))))))).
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
  ltac2:(KReplay.run1z (kr_t_LBRead ()) [] "#%}Dp%1p%2p%3p%4p'2g0000S10g000PS11g0010S12g002HS13O2O1S14Q13g002fS15g003HQ!sH$4`S16p,4ISofQ12O1O3S17O1S18Q15Q17Q13!s`%6DS19g007iS1:g009BS1;Q11Q18Q13O2S1<g00:eS1=p,4CE__!s}&p,3iblf5f4f2O6g00<GS1>g00=`S1?Q1:O1Q12Q!tU1g00?4!sn3:i_init2_ofp,<i_inflate_!sB&reset!s3$8i_end!s1$9vsnprintfO7S1@f2f1f0O8Q1<Q!tw:6f5g00@VS1A!uR%f0O3S1BO6i201rpB0120O6i212whpB1121i223off!s3$2f0!vU/A3!uS5f2O4S1Cg00BJS1DQ1DQ19Q1:Q1;!tf>8f7g00BjS1EQ17f4O2S1FO6S1G!sg$?!sg$<O2S1Hf0g00CLS1I!s;%g00DcS1J!uF%Q1Fg00ECS1Kg00EaS1LO1O4S1MO3S1N!st$Hg00FFS1Og00FdS1Pg00GAS1Qg00G^S1R!uL64O4S1Sg00I5S1TO2Q1QQ!s6$JKS1UO2O2O1Q!t-'Q1OQ1PQ1Qf2g00KhS1VO2S1W!s8'MBS1X!sZ%S1YQ!te-N\S1Zg00O:S1[g00OWS1\!sD$3Q1WQ1\g00P5S1]g00PRS1^g00QiS1_!u%;`O1S1a!sh'OQ!u[$S>S1b!sX9Q1\!uA%\g00TVS1c!sN9n010!s#$20000O2!s61S1dO2g00UnS1ef3g00VKS1fg00VhS1gQ1d!ut$2!vP-[!sM$XDS1hQ1dO1!sC0ZQ1[Q1a!tk$!s1$]Q1gQ1aO2!s1$df!}Z$i!sy2Z!ud%XaS1j!u<9g00Z9S1kO2S1l!sT%[RS1m!sT<\iS1nO2!uS$^?S1oQ1:g00_WS1p!{}%O2S1q!zU%`6S1rQ!~e<Q1@g00aNS1s!wR;f!s%$i!u`$g00bdS1tQ!xB%uO2Q1XO8Q1qQ!tJ'Q1Hf0Q!tc$!}]$<g00d<S1v!tSCeUS1w!sC7\g00g1S1x!sC;hKS1y!sC;idS1z!sC8f6O5!s$%Q1Tg00k>S1{Q10Q13O1O1S1|O8!u9$!~C&Q!~>,EQ17g00k`S1}!t&7]!{S'Qf5Q1VO2Q1\!s<$^Q!|587O4S1~O1S20!|5/Q!|087!|0/Q!|'87!|'D21f6O2S22g00m9S23!vA90O5S24O5O2Q22O4O3i232g2pB0123O5!v:;!t&%5Q1KQ!#5R%26O3S27i241zn20011!tV$21112410124!#8F%5!yR'1!wB$DO2S2!#9D$!#7&&28O2S29!}:$!zU%Q1DQ29!vR$lO1!tc&28!tc$7Q1Df4g00nRS2:O4O3!t/13O2S2;Q28g00o2S2<!zf@f4O6Q2;!sc+Q29f0!t?61!x/%f0!uy+2!u}%=O3S2>i252x0i262g'!v+&5000120126120S2?i271x!v2$7S2@O5!x-0!uZ:10NS2AO4O3!sT-100!sN$!vn&!}V&!#8q%f0!vN+!x351O2!x0/BO3S2C!uq,1H!w>$;!zg$!#5361O4Q1kO2S2D!tu'3Q!|?<!|%:!tI$EO1S2F!|%'eQ1tQ!s:%GQ1fQ22Q2FO2S2HO2Q2HQ2G!{S3IO2g010nS2J!tL8g012IS2K!s|&LQ2IO2Q!#3>8fQ2G!sF$f1!#3D&f!tD$IO2O4!u_+f1Q2H!}=010!w1<Q!#5P6f0!t0$2S2M!#3X/7!#3XF9O4S2NO1S2O!#3XD9!#3XD9!#3XBf!}L$P!#3&$82g3i294off3!{F&7!{F$1128129!{31i2:2ok!{n0112312:!{f%!{c0101!sd1!s4i!#DF=9f8Q1BO6!#4O$S2QO6f0g013aS2R!#E+,!|K13O2S2S!|N/T!t/;7f6Q2SO6!#Er@!tR-Q1:g015JS2U!u'@!tW$!yX$V!#Hd$f0i2;1H!sl$;i2<2mo!s2$<i2=1s!s1$=O7!#Di'Q!#E]73O4S2WQ!#EX&2WQ!#ES+!#H:J9f8Q2VO6S2X!#4B+!|&42V!v^/YO3S2Z!#4i'!#F\%3!{t$S2[!s3&!#FR%Q!sP,!#C?$!#F@&2[!|HB5O4S2\O1S2]!|HE5!|HE5!#<zD^O2Q1ef!#BK$gQ2^!#Ep$S2_!u=-[f4Q1hQ2^O1O2!uU32]!#En12]!#En$2^f4O2S2`O2!s\3!#7\95!#7\'a!sJ$m!sJ;n!#Fi$!#<;$q!x#$!#E@@Q!#E;75!#E;'2`!u,&tQ2\!#HL$!#E3BQ!#E-AQ!#E%9Q!#D|9Q!#Dw9!#8Z9\f7!#Dr,Q!#D`AQ!#D[C6!#8%F8O4S2bO1S2c!z_E8!z_E8!#8%C7O2S2dQ!#D7&dO4O3!#D1C!s[$e!}w/fO3S2g!#D+G!#Cy'!#Cn$!y0+!#Cn&2aO!#A:65Q!#Ci/2;Q28Q!#CYB5O6Q!#B@G5Q!#B;U!#Ah7!#AGF!#@~-!#@v%d!#@v%hO2Q2h!#@v5iO2Q!#@q9Q2LQ!sF$!#@d>i!#@d1h!s9$!#@d1h!#@dE!#@A18!{>G:O4S2jO1S2k!{>E:!{>E:!{>D9O2S2l!xA$!#@3C!#@,vS2m!sE?!#<-=:f9!#?z/nO6f0Q!#?u/MQ1GQ2Q!{'$U!sn?25!#>[&!#>V$!#>P$!#>K+Y!wT$!#=mG!su%O6S2o!{t+27Q!#<w71Qf4!y,G6O4S2pO1S2q!y,E6!y,E6!#<~Dr!#<~$5!#<~&r!#[p%!uA,[f5Q1hQ2rO1O2S2s!u\32q!#<~2q!#<~%r!#Bo$t!sw2!#<~<!uv$u!#=%%v!#=%;6!#=%m6!#=%+t!u0&tQ!wJ%w!#=+~!#=+k8!#=+c2P!#;5'P!#;5G8O2S2x!#;5-yO3S2z!#;5W!w<'!#;5'v!#;576!#;5V6!#;5J6!#;5~!#;5FP!#;5%{O2Q2{!#;55|!#;5A|!#;5A|!#;51{!s9$!#;51{!#;5T9!#5-F;O4O1!#5$D;!#5$D;!#;/C:O2S2}!#;/~!#;/@!#:vK;f:!#:v/~!#:v32YQ2XQ2n!#:v@;f:Q2e!#:v?2_Q!#:vK!su%O6S30!{]+2g!#8[+6Q1hQ21!#NX$g!#8X00!#8X20!#d{$2O2S31!sU1!#8Q97!#NQ&32!#8N;7!#8Nm7!#8N+2!t~%1tQ1~!#NQ~!#NQm9!#8Kdl!#8K'l!#8KG9O2S33!#8K+O3S34!#8HW!w6'!#8H&32!#8H77!#8HV7!#8HJ7!#8H~!#8HFl!#8H$35O2Q35!#8H436!#8H@!sF$!#8H=36!#8H035!s9$!#8H035!#8HT:!#8HF<!#8HH<!#8HD<!#8HC;O2S37!#8H~!#8H@!#6S=<f;!#8:-38!#8:46Q2oQ2~!#8:@<f;Q2x!#8:@s!#8:L!su%O6S39!#8:+z!#7z0c!#7z2c!#Xf$2O2!sR1!#7w98!#7w':!#7w;8!#7w'S3;!#7zd8!#7z+d!t~%1tQ2b!#7z~!#7zm:!#7zd}!#7z'}!#7zG:O2S3<!#7z-!#7wW!w3'!#7w':!#7w78!#7wV8!#7wJ8!#7w~!#7wF}!#7w%=O2Q3=!#7w5>!#7wA>!#7wA>!#7w1=!s9$!#7w1=!#7wT;!#7wF=!#7wH=!#7wD=!#7wC<O2S3?!#7w~!#7w2!#6&==f<!#7i/@!#7i4fQ30Q38!#7i@=f<Q33!#7i?3!#sdM!su%O6S3A!{A+34!#7=D9!#7='B!#7=;9!#H6m9!#7:+PQ2O!#7:%N!#7:'S3C!#7=~!#7=d;!#7=c37!#7=&!#@4$!#7=C;O2S3D!#7=JS3E!#7@;!w9%S3F!#7C,B!#7C79!#7CV9!#7CJ9!#7C7S3G!#7F~!#7F037!#7F%HO2Q3!$/h53I!#7FA!$/VA3!$/V13H!s9$!#7F1H!#7FT<!#7FF>!#7FH>!#7FD>!#7FC=O2S3J!#7FbS3K!#7I@!#5T=>f=!#7;/L!#7;4yQ39Q3@!#7;@>f=Q3<!#7;@;!#7;L!su%O6S3M!{6,!#6@b:O4S3N!#6C&lQ2k!#6C%jO1O2S3O!#FZ~!#FZi<!#6C&S3P!#6F&S3Q!#6IT?!#6I'?O4S3RO3S3S!#6O$S3TO5S3U!#6U;<O2S3!$0=-3WO3S3X!#6[8S3Y!#FuA!wQ'!$B7'!#<a9:!#<a%O1S3Z!#5s5:!#6yV:!#6yJ:Q2AO4S3[!#GA~!#GA@3?!#6y%\O2Q3\!#6y5]!#6yA]!#6yA]!#6y1\!s9$!#6y1\!#6yT=!#6yF?!#6yH?!#6yD?!#6yC>O2S3^!#6y\S3_!#GD8!#5+=?f>!#6k,!$=p%6@S3`!#5g&qQ1<Q3CQ3EQ3AQ1qQ3MpB0000Q3Lg017j!s~7!sN$C!#FG%Q14g019R!sO3!$_U`f0Q3NQ!#5x$;i2>1X!u:$>O9!#6,0!#8$D?f>Q3DO6S3aQ3Y!sO>@f?!#:8/bO6f0Q13Q!vL,7!vL$QQ3T!sk?3VO6S3c!sU$!sL9Af@!#50%0O2S3dO6S3e!tF$6S3f!tr>!s_$!tr-gg01;:!tm,3Q!uT@E!sJ$PO2O6Q3cQ3fg01<c!u'%!#8+%!$Uy&g01>HS3hQ15!$V4,3i!sI$E!s9'f0O2O3g01>bQ!sB%3i!sX-p-0!z1$?>S3jg01?[i2?1on10112?0002!{/&i2@1!uw%@g01@7!t1/1O2f0O6Q!sh$@Sg01A2g01ANQ13f2O2g01Bdg01CBS3kQ!s%21LO1!s$02f0O2pB212;i2A2Em!tD$Ai2B1!s1%BO6!#?`@BfA!x'&>O!$g6%S3lg01CgS3mfCfBf?!#=,~1Q1\f?!#=,&f2f1g01ERS3nQ12g01ElS3o!#5C92Q3nQ13g01GDS3p!sL@5!s7$g01H\S3q!t&%J3S3r!s\;!s^0Q!sY'KIS3s!sYB3!#<m8!tZ,!#<9$!zE&2S3tg01L`S3u!u8B3tO1S3vg01N8S3w!sT@4g01OOS3x!x]0g01Q0S3y!s^2g01RES3z!sx:3S3{O3!uT,R!wVDS]S3|!sLDU5S3}!sL;g01VOS3~p-0g01W=S4!s-$VS41Q3hg01XF!s^2O2S42Q3{g01Y^!sB63O3O4f0OC!#H-59Q17!#I-/3RQ3e!#4j=!|F$!#4j+44!|uACfB!|u&2O2S4!$7m%Q3mfDfCf3!$EED>!#>@F@!#>@H@!#>@D@!#>@C?O2S46Q!$bl:3O5O5S47f2f1!x_$2Q!}~83!y$,Q!}y83!}y2!}A%Q!}o83!}o:Q!}j83!}jE3O4S48!sJ%3tQ!}X8!to+3vQ!}K8!u8,4Q!}F2Q!}A4Q!}<83!}<$49!}<-2W!vV,|!vwC}!sG=~p-0Q40Q!|e$Q42Q49Q!|9,!{6;DfCQ!$xb&!#MH247O2Q46O4O3f2f1O8e!}#67!#@|07!|v?3d!|v&6f0O1Q3SQ44O6!s|%3O;!sp03cQ3UQ3g!sF'?!$de$3!~;1W!sN$g!}j&3l!$B-:!t#2X!t#-@f0O!#FY&=01!#Nq&1124i2C1a!sK$CO;!#BO+!#Nv$3GQ3KQ3A!s5$!#VT=!#Q3$A!#MT%0O3O2S4:O6i2D1p!t'$DQ3LQ!#_9$!#Um-28Q3a!#Ot$!#Mb$!#O|@;!#O|'!#Ns5;Q2:O4S4;!#O|Q;O6S4<!#P#H;!#p?<!#D'<4:!y%&DS4=O6f0Q3Z!v#7c!v#,!tG4<!#RNV<!#RN8!t|=Af@!t|-!#[f028Q4;Q3aQ4=!#95@!#H1+=!#C+&!#[m:!z++!t,%<Q2@Q3aQ2;!#GrD!z+&3!z+'>!$cK'4=g01[6f?f>f;O3Q!$pe-!w6/!uz?>O6Q2?!sL>BfA!vH3!t0%!vN/2=!#4A?!u>0!#S|,f0O4O3O2O6S4!tR?EfD!yr0!#`FAFfE!tB<3f2!tB%!$Nq@!v\-4?Q2>Q4@!#3i&!sX%6!sf$2i2E1!$Z/&D01!#SQ$E!#kD&CO;i2F1bn0112F01!#SS$pB212F!v^03[Q3M!uw>?f>!uw$S4A!#3k%!uw@!#P0$!uX?!t`9!#[9-!#6c,4AQ3_Q!#Qc&!sE%!$uO%!#d&JDfCQ2SO6S4BQ!#\?'!#YV&2TO3!$ul848Q1kO2!#\ED!#BZ:3O4S4CO1S4D!#B`&eQ1tQ!s:%EQ1fQ46Q4DO2S4FO2Q4FQ4E!#\n14G!#\n>K!sr$Q!sK$!#\s:4E!sF$!#B]$O5S4H!s<$F!s<$S4I!#\y-3Q4F!#\yT@!#E_FB!#E_HB!#E_DB!#E_CAO2!#\vH!yK>EfD!#ID/J!$ZB4!v,'4!%%a-4K!sx;CfBQ45O6S4L!zkB!tF/M!||A!tu$F!#3V@!#=}92!#|^&4N!|ZM!t>%O6!|A5f0!|8Fa!{o-uQ1f!y^0?!y^GA!y^IA!y^EA!y^D@O2S4OQ1aO2S4PO2Q4PQ1u!}X3Q!}XA1`O1Q!sK$!}X;1u!sF$f4!#gM+4P!s9$!}R/4Q4P!}RUA!vrGC!vrIC!vrEC!vrDBO2S4R!}U;!z8>FfE!#fj1Q!$}W<!#]684IQ4HO5!#KR%S4SQ4BQ4J!#=gD!$|p&S4TQ3mfGfFf6!#^A9f!x,$RQ2qO2S4U!{V,2wQ4UO2Q4UQ2w!yZ3!wj$!#nt:qQ!sF$!yz>2pO1!sK%!#nI;w!sF$!%;<+S4W!#T7B6O4O2S4X!#T:>!sJ&Y!#T=I!sU$O2S4Z!#T@I!sW+[!#RC&uO2S4\!#T,>!tb&]!#T0>!sJ&^!#T3`6!#T3$_!#GC$`!#V6&R!t?=a!#TO>!sJ&b!#TR>!sJ&c!#TU6_!#TU%S4d!#TX>GfF!#TX<WO2Q!}V%!#TXJ4B!#45+4SO3Q4JO6e!}SUFf3!}R-e!}R0!}-D4Uf6O5S4f!{;$4XQ4YQ4ZQ4[Q4\Q4]Q4^Q4`Q4aQ4bQ4cQ!v?^f!v?ae!v?'!#G+7!s]0L!#En54N!#Ef\2O4S4gO1S4h!#Ef0!s:$iQ1fQ3^Q4hO2S4jO2Q4jQ4i!#4X2k!#EfAgO1Q!sK$!#Ef;i!sF$f2!#;4,j!s9$!#;4-2Q4j!#;4H4O!#9C;4M!w-G!#Q2=!#Yi0!tl'D!#PK-!s>$!$$%wJ!$$%$4lO2Q4l!$$%44m!$$%@!sF$!$$%=4m!$$%04l!s9$!$$%04l!wLJ6!#H@cCfB!#=w/S4neQ4n!|n%!$6X$!#Te$2!#RR5F!sF$CO;!x]7!s:_!yA02XQ2mQ2n!ym:!szX!v+:6f5!#JL%!$|{%Q1Cg01\dS4p!$5HA<Q4KO7S4q!zZ+!%=g>!~t$r!%=g'4r!%=g+!sh4f0!%<^$4s!s3&X!sP4!$~e04s!#EQ%!#3y+!#E6<2!#E6D2!#E6BS4tO2Q1ef!#Bi$gQ4t!tq$2!tq-[f1Q1hQ4tO1!s>0!u1$4h!$[d14hO2!u8$tf1O2S4u!st2ZQ4N!$K6;!uI$!%ZM%1^9S4!$:LB!$<;\!t9$!#ET$u!u'%4iO!$[d:!tVD!$<J~!$<JK!#M#%!$Kg0!{eF1!$<^E2`!$\@'`O4O7!#3f$O9!t-HMO7!$\=?9!w#D!$<`1!wy'!#kb'4NO1!tYD!#i1-2!#i1$7!tHE!#iKG2!%X86!t^F2=!v9+!%Wz/!v7$7O!#8\2!uXRAO4O7!#:,/!$>&B!x<F2BO7!$^jl`!#=L%wO2Q4w!#=L5x!#=LAx!#=LAx!#=L1w!s9$!#=L1w!#=L3!|EO2M!%`~$7!$Ls^!xZ0!%Tf~!%Tf87f6!#_-/yO6e!#H,0oQ1>!v2A!$&s'!sd$!sp$1!s+$!%d1$E!#y?&!#yB1!#4,+{Q17O1S4z!#aW-{!u%;4f3Q4zO6S4|!uO>5f4!uO0}!#We@6f5Q4z!#n/H1<Q4|!y@G4{O7Q4}!vq4|!vqE!tY&!sd%!vq/!$;;&!#{~%E01i2G1f!sC$Gi2H2md!s2$Hi2I1!$L/$Io").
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
