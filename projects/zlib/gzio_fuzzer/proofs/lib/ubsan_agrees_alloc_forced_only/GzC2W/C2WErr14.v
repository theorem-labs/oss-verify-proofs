(* SPDX-License-Identifier: MIT *)
(** * GzC2W.C2WErr14 — zlib 1.4's entry gz_error(state, Z_OK, NULL) on a write handle

    zlib 1.4's write API (gzflush, gzvprintf, gzputc, gzputs, gzfwrite, gzsetparams) clears a non-serious error at
    entry: [gz_error(state, Z_OK, NULL)].  A walk takes the call through [GzContracts.gz_error_stmt2] with
    [Orest := own_nomsg g] (what the handle owns besides its state block and its message) and then needs the handle
    back as a [gzf] for the new state [g' = set_msg None (set_err e' (set_have h' g))]:
    - [owned_nomsg_perm]: the handle's [owned] list as gz_error_stmt2 wants it (state block, message, the rest);
    - [rel_err0_w]: [gz_rel] for [g'] from [g]'s pieces, the contract's [keeps] (the z_stream from its public part on,
      and [own_nomsg g]) and its new head cells; any write handle (fresh, direct or compressing), with no caller
      buffer pending ([src_ok]);
    - [gz_ok_err0]: the fields' C ranges for [g'];
    - [owned_err0]: [g'] owns exactly [own_nomsg g] besides its state block.
    The stream state crosses the call by the instance laws [zrd_keep_law] / [zri_keep_law].  Pure Gallina; no
    axiom.  After GzP/GzComp's [rel_err_live], widened from a live compressing handle to any. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzHead14.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_C2WErr14 () := KReplay.lz_vm "##j`I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz6GzDefs4gzst00I47Corelib7Numbers7BinNums1Z00C!tDl;GzContracts5gz_ok!t&y6in_int!uM,4Init5Logic2or!ug/!s@/eq!uco!w%&;Z_MEM_ERRORK!w-?1!tIt6x_have!s~t3g_x!v`83and00C56Stdlib6ZArith6BinInt1Z2le!sB>t!sB<3pow!vY@2!sD=8positive!sKI3!sKG!wpxnex!ux>mul!tCug_siz!wY=3opp!}Vy7POS_MAX!uIt5x_pos!vHwmod!|Wu4g_fd!t|wwant!s~t8g_direc!t$u5g_how!s}t7g_star!t~xeof!x#wpast!u~wleve!#3Ht:g_strategy!u'wreset!#5Mwkip!s~xeek!#;_19Datatypes4bool!#;d=3eqb!zhxrr!s}us_ain!vaxtrm!s~us_nou!yavs_aoutC!#AB7no!~$vGZ_READ!t#t4zle!x>vb_data!t|ug_!z<o5GzRel8out_li!#GVu5g_ou!#KT,5Lists7ListDef6Forall00C!#3@:3snd!#3]<list!#K~u6g_path!#7~vag!#3Cv7set_msgK!vH;6option02!vj=prod!vjv!ti$!#7-v8set!#OJ$!#4168eq_ind_rK!#Nk;1!#:,;>pow_pos_nonneg!#OV74True!#:q=:pow!sf&!tQ82eq01!wT<:comparison!t2>7!sL%eK!|/A1I4!sg&9micromega:ZM!s1';!s|%!wZ$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKi!~u?uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#Sj-!u'81!uj<8B!t\&C!x;@CZ!sT$Checker_soundK!#Bu@1!sxA=!sx0C!xo<4fi!t9>!{7/2!yz@2!y\F8!sJF5!w{E!t9G3!t{@3!t3E!tVF6!sIE7!#[K=N!u?8!z<65!#3/A!sm7!#3/:!tAE5Psatz!uS8!sO84!u|>3Pol01!#^G?3!t6K2!u|<3nat!sEC1!vBN!~sJ1!zEF7!#9{75False!#6wG6".
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** The [again] word as a 4-byte cell (zlib 1.4's API entries load it: [lw 76]): the converse of
    [GzHead14.rw_cells_c4_cb4], and the head with that cell as a word. *)
Lemma rw_cells_cb4_c4 : forall segs m A pre (w : word) post,
  rw_cells segs m A (pre ++ CB 4 (le4 w) :: post) -> rw_cells segs m A (pre ++ C4 w :: post).
Proof.
  intros segs m A pre w post [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [_ H3]].
  split; [split|].
  - apply cells_wf_app. split; [exact H1| split; [first [exact I | reflexivity | trivial] | exact H3]].
  - rewrite cells_bytes_app in *. cbn [cells_bytes cbytes] in *. exact Hb.
  - rewrite cells_size_app in *. cbn [cells_size csize] in *. exact Hw.
Qed.

Lemma pad0_14_again : forall {ptr DS IS : Type} (g : gzst ptr DS IS) p, (16 <= length p)%nat ->
  firstn 4 (skipn 8 (pad0_14 g p)) = le4 (wz (g_again g)).
Proof.
  intros ptr DS IS g p L. unfold pad0_14.
  assert (L4 : length (firstn 4 p) = 4%nat) by (rewrite length_firstn; lia).
  assert (LJ : length (if g_mode g =? GZ_READ then le4 (wz (g_junk g)) else firstn 4 (skipn 4 p)) = 4%nat).
  { destruct (g_mode g =? GZ_READ); [apply le4_length14 | rewrite length_firstn, length_skipn; lia]. }
  rewrite app_assoc. rewrite skipn_app, length_app, L4, LJ. replace (8 - (4 + 4))%nat with 0%nat by lia.
  rewrite skipn_O. rewrite skipn_all2 by (rewrite length_app, L4, LJ; lia). cbn [app].
  rewrite firstn_app, le4_length14. replace (4 - 4)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
  apply firstn_all2. rewrite le4_length14. lia.
Qed.

Lemma head_again_c4 : forall segs m A have nxt pos mode fd path size want inp outp direct how start eof past level
                             strategy reset skip seek err msg {ptr DS IS : Type} (g : gzst ptr DS IS) pad0 pad1,
  rw_cells segs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                             reset skip seek err msg (pad0_14 g pad0) pad1) ->
  rw_cells segs m A
    [C4 (wz have); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz pos);
     C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
     C4 (wz direct); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how); C4 (wz (g_again g));
     C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
     C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0)));
     C8 (wz msg)].
Proof.
  intros until pad1. intros H.
  assert (L : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact H).
  unfold gz_head in H. rewrite (pad0_14_again g pad0 L) in H.
  apply (rw_cells_cb4_c4 segs m A
           [C4 (wz have); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz pos);
            C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
            C4 (wz direct); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how)]) in H.
  exact H.
Qed.

(** A list permutation: a block moved in front of a prefix and one element. *)
Lemma perm_mid_c2we : forall {T : Type} (B M Z : list T) (P : T), Permutation (B ++ P :: M ++ Z) (M ++ B ++ P :: Z).
Proof.
  intros T B M Z P. change (P :: M ++ Z) with ([P] ++ M ++ Z). change (P :: Z) with ([P] ++ Z).
  rewrite (app_assoc B [P] (M ++ Z)). rewrite (app_assoc B [P] Z).
  apply Permutation_app_swap_app.
Qed.

(** Dropping a middle run keeps pairwise disjointness. *)
Lemma ivs_disjoint_drop_mid : forall l1 l2 l3 : list (Z * Z), ivs_disjoint (l1 ++ l2 ++ l3) -> ivs_disjoint (l1 ++ l3).
Proof.
  induction l1 as [|iv l1 IH]; intros l2 l3 H.
  - cbn [app] in *. induction l2 as [|jv l2 IH2]; [exact H|]. cbn [app ivs_disjoint] in H. exact (IH2 (proj2 H)).
  - cbn [app ivs_disjoint] in *. destruct H as [Hf Hd]. split; [| exact (IH l2 l3 Hd)].
    apply Forall_app in Hf. destruct Hf as [Hf1 Hf]. apply Forall_app in Hf. destruct Hf as [_ Hf3].
    apply Forall_app. split; assumption.
Qed.

Lemma Forall_drop_mid : forall {T : Type} (P : T -> Prop) (l1 l2 l3 : list T), Forall P (l1 ++ l2 ++ l3) ->
  Forall P (l1 ++ l3).
Proof.
  intros T P l1 l2 l3 H. apply Forall_app in H. destruct H as [H1 H]. apply Forall_app in H. destruct H as [_ H3].
  apply Forall_app. split; assumption.
Qed.

Section K.
Variable segs : list Segment.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Hypothesis Hzrd_keep : zrd_keep_law segs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law segs addr zri iblocks.

(** What a handle owns besides its state block and its message (gz_error_stmt2's [Orest]). *)
Definition own_nomsg (g : G) : list (ptr * Z) :=
  (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
  ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g.

Lemma owned_nomsg_perm : forall g : G,
  Permutation (owned dblocks iblocks (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ own_nomsg g).
Proof.
  intros g. cbn [owned]. unfold gz_allocs, gz_owned, own_nomsg, msg_allocs. apply perm_skip. apply perm_mid_c2we.
Qed.

Lemma path_in_nomsg : forall g : G, In (fst (g_path g), zlen (snd (g_path g)) + 1) (own_nomsg g).
Proof. intros g. unfold own_nomsg. apply in_or_app. right. left. reflexivity. Qed.

Lemma in_in_nomsg : forall (g : G) pi, g_size g <> 0 -> b_ptr (g_in g) = Some pi ->
  In (pi, zlen (b_data (g_in g))) (own_nomsg g).
Proof.
  intros g pi Hs Hp. unfold own_nomsg. rewrite (proj2 (Z.eqb_neq _ _) Hs).
  apply in_or_app. left. apply in_or_app. left. unfold buf_allocs. rewrite Hp. left. reflexivity.
Qed.

Lemma out_in_nomsg : forall (g : G) po, g_size g <> 0 -> b_ptr (g_out g) = Some po ->
  In (po, zlen (b_data (g_out g))) (own_nomsg g).
Proof.
  intros g po Hs Hp. unfold own_nomsg. rewrite (proj2 (Z.eqb_neq _ _) Hs).
  apply in_or_app. left. apply in_or_app. right. unfold buf_allocs. rewrite Hp. left. reflexivity.
Qed.

Lemma z_in_nomsg : forall (g : G) pn, In pn (z_allocs dblocks iblocks g) -> In pn (own_nomsg g).
Proof. intros g pn H. unfold own_nomsg. apply in_or_app. right. right. exact H. Qed.

Lemma fp_in_nomsg : forall (g : G) pn, In pn (own_nomsg g) ->
  In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (own_nomsg g)).
Proof. intros g pn H. unfold fp_of. apply in_map_iff. exists pn. split; [reflexivity| exact H]. Qed.

(** The handle's footprint as its state block with [own_nomsg]'s head, the message, then the stream's blocks. *)
Lemma gz_fp_split : forall g : G,
  gz_fp addr dblocks iblocks g
  = fp_of addr ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
    ++ fp_of addr (msg_allocs g) ++ fp_of addr (z_allocs dblocks iblocks g).
Proof.
  intros g. unfold gz_fp.
  replace (gz_allocs dblocks iblocks g)
    with (((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
           ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ++ msg_allocs g ++ z_allocs dblocks iblocks g).
  2:{ unfold gz_allocs, gz_owned, msg_allocs. cbn [app]. rewrite <- app_assoc. reflexivity. }
  unfold fp_of. rewrite !map_app. reflexivity.
Qed.

Lemma owned_err0 : forall (g : G) h' e',
  owned dblocks iblocks (Some (set_msg None (set_err e' (set_have h' g))))
  = (g_self g, GZ_STATE_SIZE) :: own_nomsg g.
Proof. intros g h' e'. reflexivity. Qed.

Lemma gz_fp_err0 : forall (g : G) h' e',
  gz_fp addr dblocks iblocks (set_msg None (set_err e' (set_have h' g)))
  = fp_of addr ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
    ++ fp_of addr (z_allocs dblocks iblocks g).
Proof.
  intros g h' e'. unfold gz_fp.
  replace (gz_allocs dblocks iblocks (set_msg None (set_err e' (set_have h' g))))
    with (((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
           ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ++ z_allocs dblocks iblocks g).
  2:{ unfold gz_allocs, gz_owned. cbn [set_msg set_err set_have set_x g_msg g_self g_size g_in g_out g_path g_strm].
      cbn [app]. rewrite <- app_assoc. reflexivity. }
  unfold fp_of. rewrite !map_app. reflexivity.
Qed.

Lemma nomsg_incl : forall g : G, incl (own_nomsg g) (gz_owned dblocks iblocks g).
Proof.
  intros g pn H. unfold own_nomsg, gz_owned in *. apply in_app_or in H. apply in_or_app.
  destruct H as [H|H]; [left; exact H|]. right.
  destruct H as [H|H]; [left; exact H| right; apply in_or_app; right; exact H].
Qed.

Lemma Forall_fp_incl : forall (Q : Z * Z -> Prop) (l l' : list (ptr * Z)), incl l l' ->
  Forall Q (fp_of addr l') -> Forall Q (fp_of addr l).
Proof.
  intros Q l l' Hi H. apply Forall_forall. intros iv Hiv. rewrite Forall_forall in H. apply H.
  unfold fp_of in *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
  apply in_map_iff. exists pn. split; [reflexivity| apply Hi; exact Hpn].
Qed.

(** gz_error_stmt2's [Orest] side condition: [own_nomsg] misses the state block. *)
Lemma nomsg_apart : forall g : G, ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
         (fp_of addr (own_nomsg g)).
Proof.
  intros g H. unfold gz_fp, gz_allocs in H. cbn [fp_of map ivs_disjoint fst snd] in H. destruct H as [H _].
  apply (Forall_fp_incl _ _ _ (nomsg_incl g)). exact H.
Qed.

(** gz_error_stmt2's message-range side condition. *)
Lemma msg_rng : forall g : G, Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63.
Proof.
  intros g H p bs E. rewrite Forall_forall in H.
  assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
  { unfold gz_fp, gz_allocs, gz_owned, fp_of. right. apply in_map_iff. exists (p, zlen bs + 1).
    split; [reflexivity|]. apply in_or_app. right. right. rewrite E. apply in_or_app. left. left. reflexivity. }
  pose proof (H _ Hin) as R. cbn [fst snd] in R. unfold zlen in R. lia.
Qed.

(** The API invariant after gz_error(state, err, NULL) on a write handle. *)
Lemma api_ok_err0 : forall (g : G) h' e', g_mode g = GZ_WRITE -> api_ok (Some g) ->
  api_ok (Some (set_msg None (set_err e' (set_have h' g)))).
Proof.
  intros g h' e' Hmw Hapi g0 E. injection E as <-. destruct (Hapi g eq_refl) as (Hs & Hw & _).
  split; [exact Hs|]. split.
  - intros _. destruct (Hw Hmw) as (H1 & H2 & H3 & _ & H5 & H6).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [intros _; reflexivity|].
    split; [exact H5| exact H6].
  - intros Hr. exfalso. cbn [set_msg set_err set_have set_x g_mode] in Hr. rewrite Hmw in Hr.
    unfold GZ_WRITE, GZ_READ in Hr. discriminate.
Qed.

(** The fields' C ranges after gz_error(state, err, NULL). *)
Lemma gz_ok_err0 : forall (g : G) err h' e', gz_ok g -> in_int err -> (e' = err \/ e' = Z_MEM_ERROR) ->
  (h' = 0 \/ h' = x_have (g_x g)) -> gz_ok (set_msg None (set_err e' (set_have h' g))).
Proof.
  ltac2:(KReplay.run1z (kr_t_C2WErr14 ()) [] "#238p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2g0000p,3ptrp,2DSp,2ISO3g001HS10Q!s%$g001fS11!sN3f3O4g003BS12f3O1g004_S13g0059S14Q10f2f4O3Q!s2&g005SS15O3O2Q1!s='4g0070S16O3S17!s;/NS18g008fS19!tK46O4O1O3O2f3Q!tj67!tj$:;S1:Q1:g00:VS1;Q16Q18Q!su68O4S1<O1S1=O2g00;2S1>Q1=g00;NS1?g00;kS1@g00<IS1Ag00<nS1BO1O1S1CQ!s@$=SS1DQ!s%,!sD&E!s,%FO1S1GO2S1HO2O2Q!th$Q!tc$g00>8S1IQ!tQ%JO2!s>$Jg00?PS1KQ1Cg00?mS1L!u09MO2S1N!s}0g00AES1Og00AbS1P!wg$C@S1Q!t4&R!t4&RQ1P!s`+2g00DWS1S!t69TO1!sM+EoS1U!sM7!sJ&!uR&Q1MO2Q1>Q1MQ!up4@Q1A!s%'!vL&VO1S1WO1S1Xg00GES1Y!tZ9Z!u6&Z!sm1!s%5DQ!wB%[O1!s$5S1\!us0H]S1]!uL>2g00J7S1^!upEg00KNS1_!u59`!v4&`Q1?Q!yX$Q1[O1S1aO2S1b!tc0LgS1c!tcBN>S1d!sJBOVS1e!sJBPoS1f!sJBRKS1g!uwHSdS1h!uw9i!uw&iQ!ud-4!#3w$U<S1j!s]7g00VTS1k!sM%W4S1l!sh$6O2!z&$@!y^$n010!s#$20000O3!u/+WQS1m!u/HXhS1n!sJ,g00Z?S1o!uA9pO3S1q!uF&q!x?-!z?%W!z#%rO1S1sO2S1t!~_6[WS1u!t#,Q!s{%v!{K&vQ!~=1!s^,\oS1w!s^4x!t[&xQ!t;%g00^GS1y!w$%Q1Tg00^`S1zO3O1!sr$!sj0!u^59O4O3Q1K!uP$L!sE7S1{O2O2pB1000!tx&!t>+MQ16!t9%!xP&`9S1|!s1%aOS1}!sx%g00bgS1~!tM8!uu$KQ!xk$Q1lQ!#4S59O4Q1zO2S20!xz'Q1C!x}1Q!tv$3!tv%!#8k$d=S21!xI7!u5'|!s+$!ts,eVS22!tsE20!xw'!zS4!tT6fmS23!#<b$!v[$>Q16f!vh$>f0!#5;0r!#4o'2O2i201cpB0120S24g00gNS25!tz+gkS26Q10O1g00hKS27!{g83S28!|8&>!ug&28O2Q1sO2!|K%icS2!#<$7!tU%!s$O!#=I5g00k<S2:!s>6lUS2;g00m!u0&Q!uF&O2O1S2<g00mWS2=!ti46g00o0S2>!s@47f9O5!s$$4f0!|\+!#>Z9:O4O1S2?!|a%2?!#:e46Q1I!s`7;O4S2@O1S2A!}~%2A!|Q=!sS$BO2S2C!t,2OQ1PO1Q1QQ!ss%D!ss&D!#=P/!{v7!sz$E!#7`&Q!#=F5;!#=F32B!u_&B!u_5XQ!#<|5!t3$F!tb&FQ!#<?-Q!#<:5!t@,2Q!#<55!t_5!#<05!tA$G!tv&G!#97-2Q!#;p5!tA0d!sEAe!sEAf!sEAg!uFGh!uF9H!uF&H!#;W2Q!#;R5;O4!#5`+2H!#;HHQ!#;C5!tn6!#;>,!#8Y6!t{$IO3S2J!u$&JQ!#:q4Q!#:l/!sV%K!y;&KQ!{J1!sY+w!sY4L!t1&L!t1+!#9J&2EQ!#:]L<O4S2MO3S2N!}8=!sK$OO2S2P!#:f92B!#:f/!#8g1Q!#:W5<!#:WH!tI$Q!#:Z%R!#:Z<2O!#9+/Q!#:U5;!#:U9Q!#:P5!tl42R!#:P<!tJ43!sX$4Q!#9c&!#7>&Q!#9Y5;!#9Y$S!#9Y2SO!#9Y'Q2!#6@7!#9TV!#7@C!w6$TO1S2U!zR&UQ2PO!#6v;!sQ$V!sQ&V!#6v02Q!#6_><!#6_4O!{:&O!#6_I!t{$W!tK&W!#6_C<!#6_@<!#6_F!tA$X!tv&X!#6_C<!#6_@<!#6_@<!#6_@<!#6_@<!#6_F!uF$Y!uF&Y!#6_F<!#6_/Y!#6_\<!#6_@!#4D$Z!ti&Z!#6HD!sV$[!x|&[!zt2!yz+N!sw&N!#664Q!#66M=!#Im@=O4S2!zM$!#6,8O!#6,R=!#6,H=!#I^']!#6&=\!#6&C<!#6&M!ti42]!#6&=\!#6&]<!#6&$^!#6&2^O!#6&?<!#6&T!#HV5Q!#HQ4Q2<Q!#H,5:Q!#H$5;f=!#H$7!#7+7>O4O1S2_!{3&_!z#=>!wC%O!#7E8!t%6?!t%%`!t%&`!#GQC?O4S2a!#7p>?!~#5L!sm9b!}3&b!#8/I!s[$c!ty&c!#8/C?!#8/@?!#8/F!tA$d!tv&d!#8/C?!#8/@?!#8/@?!#8/@?!#8/@?!#8/F!uF$e!uF&e!#8/F?!#8//e!#8/\?!#8/@!#6T5!t{$fO3S2g!u$&g!#8FD!sV$h!y;&h!|9&2b!{}1!sa+w!sa4!#_V%2i!#8`4a!#8`M@O4S2jO3S2k!}e=!sK$lO2S2m!#8i:b!#8iR@!#8iH!tI$n!#8l%o!#8l=l!#8lC?!#8lM!tl42o!#8l=l!#8l]?!#8l$p!#8l2pO!#8l??!#8lV!#6jH@!#6j$q!zZ&q!#GE1n!#6S>@!|K42l!zg&l!#6<I!x`$r!tK&r!#6<C@!#6<@@!#6<F!tA$s!tv&s!#6<C@!#6<@@!#6<@@!#6<@@!#6<@@!#6<F!uF$t!uF&t!#6<F@!#6</t!#6<\@!#6<@!#3q$u!ti&u!#5}D!sV$!#jU%2vQ2mO!#5u52k!sw&k!#5c4n!#5cMA!#GE@AO4S2wO!#GE;l!#5ZRA!#5ZHA!#GE'x!#5W=w!#5WC@!#5WM!ti42x!#5W=w!#5W]@!#5W$y!#5W2yO!#5W?@!#5WR!#GC_>!#GC6?fA!#GC4!#6Y?B!#6Y$z!{6&z!#FECCO4S2{!#6p>C!}#5L!sm9|!|3&|!#7/I!s[$}!ty&}!#7/CC!#7/@C!#7/F!tA$~!tv&~!#7/CC!#7/@C!#7/@C!#7/@C!#7/@C!#7/FCO4S3!#rR$Q30!#7/FC!#7/-30!#7/\C!#7/@!#5T5!t{$1O3S32!u$&2!#7FC!sV%3!y;%3!#6:&2|!}%'!#7N0!#6~/!sa%4!t9&4!#7`4{!#7`MDO4S35O3S36!#7f<!sK$7O2S38!#7i:|!#7iRD!#7iH!tI$9!#7l$3:!#7l<37!#7lCC!#7lM!tl43:!#7l<!tJ4!#7lNCO4O3S3;!#7l13;O!#7l?C!#7lT!{W$39!#5j>D!{b437!y~&7!#5SI!ww$<!{>&<!#5SCD!#5S@D!#5SF!tA$=!tv&=!#5SCD!#5S@D!#5S@D!#5S@D!#5S@D!#5SF!uF$>!uF&>!#5SFD!#5S/>!#5S\D!#5S@!#30$!#~@%3?!#5<D!sV$@!x|&@Q38O!#54536!sw&6!#4z3!~Y%!#4zIE!#E\@EO4S3AO!#E\:37!#4qRE!#4qHE!#E\&3B!#4n=A!#4nCD!#4nM!ti43B!#4n=A!#4n]D!#4n$C!#4n2CO!#4n?D!#4nP!#EZ_B!#EZ6CfE!#EZ-!#Ds7F!~'/!#6+4G!|;5L!sK7S3D!{G&D!#6CI!s[$E!|E&E!#6CCG!#6C@G!#6CF!tA$F!tv&F!#6CCG!#6C@G!#6C@G!#6C@G!#6C@G!#6CF!uF$!$/A%3G!#6CFG!#6C/G!#6C\G!#6C@!#4h5!t{$HO3S3I!u$&I!#6ZD!sV$!$LR%3J!#5N%3D!|?'!#Dp>!sa$K!t9&K!#6t3!{q6!v;$!#70KHO4S3LO3S3M!#76<!sK$NO2S3O!#79:D!#79RH!#79H!tI$P!#7<%Q!#7<=N!#7<CG!#7<M!tl43Q!#7<=N!#7<]G!#7<$R!#7<2RO!#7<?G!#7<R!#5q:H!{i43!#|x%3N!#5ZI!wj$S!{E&S!#5ZCH!#5Z@H!#5ZF!tA$T!tv&T!#5ZCH!#5Z@H!#5Z@H!#5Z@H!#5Z@H!#5ZF!uF$U!uF&U!#5ZFH!#5Z/U!#5Z\H!#5Z@!~{%V!ti&V!#5CD!sV$!$1r%3WQ3OO!#5;53!$Xq%3M!#Dw4P!#4mMI!#Dw@IO4S3XO!#Dw;N!#4dRI!#4dHI!#Dw'Y!#4a=X!#4aCH!#4aM!ti43Y!#4a=X!#4a]H!#4a$Z!#4a2ZO!#4a?H!#4aN!#Du_F!#Du6GfI!#Du1!#5c4J!{r5!yk5KO4S3[!z~&[!#5zI!s[$\!{|&\!#5zCK!#5z@K!#5zF!tA$]!tv&]!#5zCK!#5z@K!#5z@K!#5z@K!#5z@K!#5zF!uF$^!uF&^!#5zFK!#5z/^!#5z\K!#5z@!#4G5!t{$_O3S3!$c}%3`!#69D!sV$a!y;&a!#DV&[!{x'!#DV>!sa$!$1<%3b!#DVFK!#DVOLO4S3cO3S3d!#6m<!sK$eO2S3f!#6p:[!#6pRL!#6pH!tI$g!#6s%h!#6s=e!#6sCK!#6sM!tl43h!#6s=e!#6s]K!#6s$i!#6s2iO!#6s?K!#6sP!#=9-!$3b%3e!#59I!wI$j!z|&j!#59CL!#59@L!#59F!tA$!#{`%3k!#59CL!#59@L!#59@L!#59@L!#59@L!#59F!uF$!$+|%3l!#59FL!#59/l!#59\L!#59@!~Z%m!ti&m!#4zD!sV$n!x|&nQ3fO!#4r53!$<~%3d!#D54g!#4LMM!#D5@MO4S3oO!#D5;e!#4CRM!#4CHM!#D5'p!#4@=o!#4@CL!#4@M!ti43p!#4@=o!#4@]L!#4@$q!#4@2qO!#4@?L!#4@L!#D3_J!#D36KfM!$H{7!yJ5NO4S3r!z]&r!#5YIOO4S3s!{[&s!#5YCO!#5Y@O!#5YF!tA$!$4w%3t!#5YCO!#5Y@O!#5Y@O!#5Y@O!#5Y@O!#5YF!uF$!$5T%3u!#5YFO!#5Y/u!#5Y\OO!#ClR!t{$vO3S3w!u$&w!#5pD!sV$x!y;&x!#4d<!t'$y!{p'!#D'>!sx$z!tP&z!#D'FO!#D'OPO4S3{O3S3|!t}=!sK$}O2S3~!#6f:y!#6fRP!#6fHPO4S40!#6i$41!#6i=}!#6iCO!#6iM!tl441!#6i=}!#6i]OO4O3S42!#6i14!tL$!#6i<O!#6iN!#50@!w%$!$/'%43!#50CP!#50@P!#50F!tA$!$/c%44!#50CP!#50@P!#50@P!#50@P!#50@P!#50F!uF$5!uF&5!#50FP!#50-45!#50\P!#50@!~:$4!#}r%46!#4qD!sV$7!x|&7Q3~O!#4R53!$<<%3|!#4@3!}c%!#4+IQ!#Cc@QO4S48O!#Cc;}!#3{RQ!#3{HQ!#Cc&49!#3x<!tg$!#3x@P!#3xM!ti449!#3x<!tJ4!#3xNP!#3x$:!#3x2:O!#3x?P!#3xJ!#Ca_N!#Ca6OfQ!#Ca4!#4z7RO4S4;!z|&;!#4zCS!#4z@S!#4zFSO4S4<!|o&<!#4zCS!#4z@S!#4z@S!#4z@S!#4z@S!#4zF!uF$!$7/%4=!#4zFS!#4z/=!#4z\SO!#C+R!t{$>O3S4!$4~%4!$4~D!sV%!$4~%4@!#4,<!t'$A!{;'!#C+=!sx%!%31%4B!#C+FS!#C+OTO4S4CO3S4D!t}=!sK$EO2S4F!#6/94A!#6/RT!#6/H!tI$G!#62%H!#62=E!#62CS!#62M!tl44H!#62=E!#62]S!#62$I!#622IO!#62?S!#62L!#4Q:T!#4Q@T!#4QF!we$!%4N%4J!#4QCT!#4Q@T!#4Q@T!#4Q@T!#4Q@T!#4QF!uF$!$/`%4K!#4QFT!#4Q/K!#4Q\T!#4Q@!}[%!%7N%4L!#4:D!sV$MO!#4:$MQ4FO!#3s54!$9q%4D!#BM4G!#3MMU!#BM@UO4S4NO!#BM:4E!#3DRU!#3DHU!#BM'O!#3A=!$1|DT!#3AM!ti44O!#3A=!$1|^T!#3A$P!#3A2PO!#3A?T!#3AH!#BK_R!#BK6SfU!#|;1!#4C4V!#4C@W!#4CFWO4S4Q!{?&Q!#4CCW!#4C@W!#4C@W!#4C@W!#4C@W!#4CF!uF$R!uF&R!#4CFW!#4C/R!#4C\WO!#AnR!t{$SO3S4!$6$%4T!#4ZD!sV$!%>a%4U!#3N<!t'$VO2O!#AnC!sx$W!tP&W!#AnFW!#AnOXO4S4XO3S4Y!t}=!sK$ZO2S4[!#5P:V!#5PRX!#5PH!tI$\!#5S%!%7d=4Z!#5SCW!#5SM!tl44!%7d=!tJ4!#5SNW!#5S$!%7d24!%7dAW!#5SJ!#40:X!#40F!wD$_!z<&_!#40CX!#40@X!#40@X!#40@X!#40@X!#40F!uF$!$,j%4`!#40FX!#40/`!#40\X!#40@!}:%a!ti&a!#3qD!sV$bO!#3q$bQ4[O!#AM6!%FB%4Y!#AM4\!#3+MY!#AM@YO4S4cO!#AM;Z!~{SY!~{IY!#AM'd!~x>c!~xDX!~xN!ti44d!~x>c!~x^X!~x%e!~x3eO!~x@X!~xG!#AK_V!#AK6WfY!#AK1!#3z4Z!#3zF[O4S4f!zv&f!#3zC[!#3z@[!#3z@[!#3z@[!#3z@[!#3zF!uF$!%=O%4g!#3zF[!#3z/g!#3z\[!#A+S!t{$hO3S4!%>>%4i!#49D!sV$!$4j%4j!#3,<!t'$kO2O!#A+C!sx$!$2%%4l!#A+F[!#A+O\O4S4mO3S4n!t}=!sK$oO2S4p!#5/:k!#5/R\!#5/H!tI$q!#52%r!#52=!$/eD[!#52M!tl44r!#52=!$/e^[!#52$s!#522sO!#52?[!#52H!#3g@!v{$!$+c%4!$+cD\!#3g@\!#3g@\!#3g@\!#3g@\!#3gF!uF$!$+c%4!$+cG\!#3g/!$+c]\!#@cA!|q$v!ti&v!#3PD!sV$wO!#3P$wQ4pO!#@c6n!sw&n!#@c4q!~cN]!#@c@]O4S4xO!#@c;o!~ZS]!~ZI]!#@c'y!~W>x!~WD\!~WN!ti44y!~W>x!~W^\!~W%z!~W3zO!~W@\!~WE!#@a_Z!#@a6[f]!$;67!#3Y4^O4S4{!zU&{!#3YC_!#3Y@_!#3Y@_!#3Y@_!#3Y@_!#3YF_O4S4!$$P%4|!#3YF_!#3Y/|!#3Y\_!#@BS!t{$}O3S4!%=p%4~!#3pD}O3S5!~2$;Q50!~d=_O4S5!z8&!su'!#@B8!sx$!sL$>Q52!#@BF_!#@BO`O4S53O3S54!t}=!sK$5O2S56!#4f951!#4fR`!#4fH!tI$7!#4i$58!#4i<55!#4iC_!#4iM!tl458!#4i<!tJ4!#4iN_O4O3S59!#4i159O!#4i?_!#4iF!#30:`!#30@`!#30@`!#30@`!#30@`!#30F!xd$:!{\&:!#30F`!#30-5:!#30\`!#30@!|:%;!ti&;!~qD!sV%!%=%%5<Q56O!~R65!$<B%5!%E#4!{c%!~+Ja!#?c@aO4S5=O!#?c:55!}{Sa!}{Ia!#?c&5>!}x>=!}xD`!}xN!ti45>!}x>=!}x^`!}x%?!}x3?!}xA`!}xC!#?a_^!#?a6_fa!#YD1!~z5b!~zAc!~zAc!~zAc!~zAc!~zGcO4S5@!|>&@!~zGc!~z0@!~z]c!#?+S!t{$AO3S5!$3l%5B!#39D!sV$C!#39%C!~,=!t'$!%3yF!sx%E!tP&E!#?+Fc!#?+OdO4S5FO3S5G!t}=!sK$HO2S5I!#4/:!%3ySd!#4/H!tI$J!#42%K!#42=H!#42Cc!#42M!tl45K!#42=H!#42]c!#42$L!#422L!#42@c!#42D!~g;d!~gAd!~gAd!~gAd!~gG!xC$!%-3%5M!~gGd!~g0M!~g]d!#>cA!{q$!%6r%5N!~PE!sV$O!~P&OQ5IO!#>c6!%B/%5G!#>c4J!}cNe!#>c@eO4S5PO!#>c;H!}ZSe!}ZIe!#>c'!%>R=!tg$!}WAd!}WN!ti45!%>R=!tJ4!}WOd!}W%!%>R25!%>RAd!}WA!#>a_b!#>a6cfe!#>a1!~Y5f!~YAg!~YAg!~YAg!~YGgO4S5S!{u&S!~YGg!~Y0S!~Y]g!#>BS!t{$TO3S5!%>L%5U!~pE!sV$!&Hz%5V!}d=!t'$WO2O!#>BC!sx$!&G4%5X!#>BFg!#>BOhO4S5YO3S5Z!t}=!sK$[O2S5\!#3f:W!#3fRh!#3fH!tI$]!#3i%^!#3i=[!#3iCg!#3iM!tl45^!#3i=[!#3i]g!#3i$_!#3i2_!#3i@g!#3iB!~F;h!~FAh!~FAh!~FG!wz$!$0$%5!$0$Gh!~F0!$0$]h!#=yA!{P$!$0$%5!$0$D!sV%!$0$%5bQ5\O!#=y6!&MY%5Z!#=y4]!}BNi!#=y@iO4S5!$0$<5!%7xSi!}9Ii!#=y'!$0$=5!$0$Dh!}6N!ti45!$0$=5!$0$^h!}6%!$0$25!$0$Ah!}6?!#=w_f!#=w6gfi!#=w1!~85j!~8Ak!~8Ak!~8GkO4S5!$0^%5f!~8Gk!~80f!~8]k!#=XS!t{$gO3S5h!u$&h!~OE!sV$i!~O&i!}C=!t'$jO2O!#=XC!sx$!%;a%5k!#=XFk!#=XOlO4S5lO3S5m!t}=!sK$nO2S5o!#3E:j!#3ERl!#3EH!tI$p!#3H%q!#3H=n!#3HCk!#3HM!tl45q!#3H=n!#3H]k!#3H$r!#3H2r!#3H@k!#3H@!}};l!}}Al!}}G!wY$s!zQ&s!}}Gl!}}0s!}}]l!#=7A!{/$!$0_%5t!}fE!sV$u!}f&uQ5oO!#=76!%Ae%5m!#=74p!|yNm!#=7@mO4S5vO!#=7;n!|pSm!|pIm!#=7'w!|m>v!|mDl!|mN!ti45w!|m>v!|m^l!|m%x!|m3x!|mAl!|m=!#=5_j!#=56kfm!#=51!}o5n!}oAo!}oGoO4S5y!{3&y!}oGo!}o0y!}o]o!#<nS!t{$zO3S5!$/4%5{!~-E!sV$|!~-&!%;'=!t'$}O2O!#<nC!sx$!$+<%5~!#<nFo!#<nOpO4S60O3S61!t}=!sK$2O2S63!~|;!%0,Sp!~|I!tI$!#3#%65!#3#<62!#3#Co!#3#M!tl465!#3#<!tJ4!#3#NoO4O3S66!#3#166!#3#@o!#3#>!}\;p!}\G!w8$!&=[%67!}\Gp!}\/67!}\]p!}\A!zf%8!ti&8!}ED!sV%9!}E%69Q63!|~761!sw&1!|l46!|XOq!#<M@qO4S6:O!#<M:62!|OSq!|OIq!#<M&6;!|L>:!|LDp!|LN!ti46;!|L>:!|L^p!|L%<!|L3<!|LAp!|L;!#<K_n!#<K6ofq!#<K1!}N5r!}NGsO4S6!%6&%6!%6&Gs!}N0!%6&]s!#<+S!t{$>O3S6!%6&%6!%6&D!sV%!%6&%6!%6&=!t'$!%6&F!sx%!$%<%6!%6&Gs!#<+OtO4S6CO3S6!%6&=!sK$EO2S6!%6&:6!%6&St!~[I!tI$!%6&%6!%6&=6!%6&Ds!~^N!tl46!%6&=6!%6&^s!~^%!%6&26!%6&As!~^=!};A!vo$!%54%6J!};Gt!};0J!};]t!#;cA!zE$!%4W%6K!||E!sV$L!||&LQ6!%2l76!%2l%6!%2l46!%2lNu!#;c@uO4S6MO!#;c;!%2lSu!|-Iu!#;c'N!|'>M!|'Dt!|'N!ti46N!|'>M!|'^t!|'%O!|'3O!|'At!|'9!#;a_r!#;a6sfu!$VT7!},5vO4S6P!zI&P!},Gw!},/!sx6!sF$!}A[w!#;VSwO4S6QO3S6!%1l%6R!}XE!sV$!&@_%6S!|L=!t'$TO!#;VE!sx$!#~P%6U!#;VFw!#;VOxO4S6VO3S6W!t}=!sK$XO2S6Y!~N;T!~NSx!~NI!tI$Z!~Q&[!~Q>!&;ZDw!~QN!tl46[!~Q>!&;Z^w!~Q%\!~Q3\!~QAw!~Q;!|p>x!|pBx!|p_x!#;3A!yz$!&9K%6]!|YE!sV$^!|Y&^Q6Y!|:76!%8l%6!%8l4!yK%!{lJy!#;3@yO4S6_O!#;3;X!{cSy!{cIy!#;3'`!{`>_!{`Dx!{`N!ti46`!{`>_!{`^x!{`%a!{`3a!{`Ax!{`7!#;1_v!#;16wfy!#;1-!|b;z!|bBz!|b_{!#:TS{O4S6bO3S6c!|$&c!|yE!sV$d!|y&!&=<=!t'$eO!#:TE!sx$!#}N%6f!#:TF{!#:TO|O4S6gO3S6h!t}=!sK$iO2S6j!}o;!&1vS|!}oI!tI$k!}r&l!}r>i!}rD{!}rN!tl46l!}r>i!}r^{!}r%m!}r3m!}rA{!}r9!{f;|!#9JA!xp$!$|@%6n!{OE!sV$o!{O&oQ6j!{076!$'D%6h!#9J4k!zbN}!#9J@}O4S6pO!#9J;i!zYS}!zYI}!#9J'!$%R=!tg$!zVA|!zVN!ti46!$%R=!tJ4!zVO|!zV%!$%R26!$%RA|!zV5!#9H_z!#9H6{f}!#b61!{X5~!#8@Rp+01@O4S6sO3S6!$$W%6!$$WD!sV%!$$W%6u!zf<!t-+vO!#8FE!s{$!&5$%6w!#8FE!t,&!|eMp+01AO4S6xO3S6y!u-@!sN$!{Q${!|t;v!|tR!s}&!|wF!tO+|!|}&}!|}>z!|}C!vF+!}$I!tu86}!}'>z!}']!tj&O3S6~!}-3~!}-@!s`'!}14!#8@;xO3S7!x4$>Q70!{LE!sV$1!{L%71Q6{!{&76!$$p%6y!#8@4|!zYQB!#8C?!sH&S7!u]$!zP9z!zPVB!zPLB!#8L&73!zM=!tm$!zMDA!zMQ!tr473!zM=!tP4!zMRA!zM$74!zM274!zMDA!zM3!#8V_~!#8V5!{[$!v0%!#_16!#8=D!'>M$7!&8_%75!{lD!sm9DO4S76O3S7!&76%77!zw@!sV$8O!#8TD!s{%9!tm&9!#8TID!#8TREO4S7:O3S7;!u-@!sN$<O2S7=!}&:78!}&VE!}&L!tO$>!},&?!},><!},GD!},Q!tu47?!},><!},a!'87$7@!},3@!},D!'8:3!{4=!xb%!+=|%7AQ7=!zP77!%/c%7;!z>4!wR%!z#MF!#7zCFO4S7BO!#7z:7<!yvVF!yvLF!#7z'C!ys>B!ysGE!ysQ!tr47C!ys>B!ysaE!ys%D!ys3D!ysDE!ys1!#7x^p+01C!#7{9D!v1%!#7{6!#74D!'1D$7!'=g%7E!z-@G!w>%O!#7-@!t79!&|r$7!'=]%7F!#7EIH!#7ERI!t6%G!u?@IO4S7H!|G<!s[9!tY$!|^TI!|^L!tc$I!|a&J!|a>H!|aGH!|aQ!tu47J!|a>H!|aa!xz&K!|a3K!|aD!'&q1!#6|3!%#'%7!%#'4!vx%!y^MJ!#6|CJO4S7L!y[<7H!yDVJ!yDLJ!#6|'M!yA>L!yAGI!yAQ!tr47M!yA>L!yAa!~,&N!yA3N!yADI!yA/!#6zbG!#6z9H!v/%!#6z0!#5lM!&{k$7!+D]%7O!#5lIK!#5lRL!{4DLO4S7!%/?<7P!{4VM!{4L!&t#'7!%/E=!u/9MO4S7R!{NGL!{NQ!u447!%/e=!tP4!{NR!&tJ$7!+MS27S!{ND!&tM/!wz1R!wzVN!wzLN!wz+T!wzSNO4S7U!wzGM!wzQ!u447T!wz>U!wzaM!wz%V!wz3V!wzDM!wz,!#4HbK!#4H9L!v,%!#4H,!#@l@O!#@lWP!yDLP!yD&!yAS!t0%!y>DP!y>QQ!u-L!&dd&!y]=!u-9Q!u-4!ytR!&cW$7W!yt3W!ytD!&cZ,!vO=Q!vOQR!vOLR!vOZR!vOcQ!vO%X!vO3X!vODQ!vO'!}CcO!}C:P!uW%!}C,!wZ9S!wZQT!wZLT!wZZT!wZc!&P5$7Y!wZ3Y!wZD!&P8'!tEWU!tE%!'No27Z!tEDU!tE%!xwcS!xw:Tp+01V!xw/!uPRWO4O3!uM2!saJX!sa$!uwC!&:%%!t/WY!t/HY!#ya$!v~aW!v~:Xp+01Z!#;<-!u:R[!u:H!&&b%!,:?%!tB$!s=%!s8/Q15!wo&!#J/%!sI%2Q1>!s0$!+y[Kp+01^O4S7[O1S7!'SZ%7\!#IE?!sV$]O2S7^!t32!+:'+!sv%!+Z9%7_!+9o-!sQ+HO1S7`!#3]9!t3$!%=|%7a!uF47`!'Vq5!s^+!'Nz%7!+Y856Q7!$BP%7]!':#H!s|+!+YY%7!+YY/!t\+]!s^<!'Bv%7d!u<8^!s^<!'JR%7e!x<8_!s^<!$9[%7!%8'/!t>+c!s^<!&?{%7g!tv8d!s^<!$2{%7h!s^8e!s^<!&?9%7i!s^8f!s^<j!s^&j!s^8g!s^<!%7g%7k!vn8h!s^<!&?_%7!'JbF!s[&!#;{+7!'JeH!u5&p+01!'^L$!s0$!tw$S7m!tz3!#vOD!u/$nO3S7o!u4&o!#vRC!sV%pO!{L%pQ!~=1!sY+w!sY4!,9r%7q!#^X4!+[b$S7r!#VMK_!#VMC_O4S7sO!#VM;]!#K3%S7t!#K6N_!#A%K_!#QT'u!#^^=s!#@m01:Q7tQ13Q7r!tw'd!tw%!tC$!#ByL!tv47u!#Q>=s!#BC`^!#@|$v!#@|2vO!#:f&!}/'2!#9R<!$5T%7w!}/&!s$Up+01W!#;F+[p+01]O3!#;m/!xe%S7x!s908!#;;9!&'M$3S7y!{D/!u%%!}6'^!#<5O`O4S7zO1S7{!|Q&{!{,@!sV$|O2S7}!t32!#<5,!sv$~!sv&~!#<53!#<,;`O4S8!$2s%80!#<,L!s^$!%#2%81!#<,7!&8V%7|!#<,L!s|$!sQ$;Q82!#<,L!s^$3!t\&3!#<,L!s^$!&'`%84!#<,L!s^$!$,[%85!#<,L!s^$6!s^&6!#<,L!s^$!%,|%87!#<,L!s^$!%+q%88!#<,L!s^$!$-D%89!#<,L!s^$!&24%8:!#<,L!s^$!$$D%8;!#<,I!&2o/8;!#<,R!#Cd$!s0$!tw8!#<&D!u+$<O3S8!%$7%8=!#<&C!sV%>O!{I%>Q!~21!sY+w!sY4!%#@%8?!#<&38!'C^$S8@!#<&KaO4S8AO3S8B!#4%?!sN$CO2S8D!#<3:!+QP&S8E!#<3Na!#<3K!tR$F!#<6$8G!#<6<8C!#<638EQ13Q8@!vG'3!#<6W!ty48G!#<6<!tT3!#<6R!&3q$8H!#<618HO!#<6H!zR$!+;+%8I!#<6[S8Jp+01X!#;i+^!#;|$8Kg010JS8L!s>&`!v`$!zz,!tS%!|i'`!#Ep$8M!{z3!#;c:bO4S8NO1S8!%|[%8O!z`@!sV$PO2S8Q!u-%R!t6-!#;f+!sy%!$sd%8S!#;f%S8T!sT,!#;i;!t1$!$sM%8U!vq&S8V!sa1U!sa<!$k-%8W!sa+X!v&08!$x9%8P!sG+Y!sG-!#;r:!t&$!,b<%8Z!#;r%S8[!te1]!sa<!#U\$Q8!#UZ&S8]!sa1^!sa<!'~N%8!#A-&S8_!xL1_!sa<!%mA%8!%mA&S8a!tD1c!sa<!#T[%8!#T[&S8c!sa1d!sa<!#S`%8!#S`&S8e!sa1e!sa<!#S'%8f!sa+g!sa1f!sa<!#RN%8!#RN&S8i!sa1g!sa<!#Qq%8!#Qq&S8k!w$1h!sa<!#Q<%8!#Q<&S8m!s^$!#<8=b!#<8/!#Q?CS8n!u>/f0O2S8o!,[F%!~M$pO!#<;S!u2$qO3S8!'ln%8r!#<;D!sV$s!{j&sQ!~b%!sV'!sY+w!sY4!$[2%8t!#<;4U!#<;%u!#<;Kc!#Q?CcO4S8!%[s<8!$$f&S8w!#<2Nc!#<2K!&>&%2S8!+wP=8v!#</4wQ13Q8u!tw'\!#</W!tv48!+wZ=8v!#</`b!#</$!+w]28!+w]+!}5'2!#9w<!'lE%8z!#</7S8{O2!s$Ei212e'pB0121S8|Q8L!vJ$6!#;w1!|M%}Q8pO2S8~!w=$R!s+$T!s+$V!s+$X!s+$Y!s+$[!s+$]!s+$_!s+$a!s+$c!s+$e!s+$g!s+$i!s+$k!s+$!~d$!}p1p+01!#di$!s0$!#G,&!uUK22h!uU%2S90g010hS9!$eW$!}-%6O2S9!vg$1!#LZ$S93O2S94Q!}U0!#>I:aO4S95O1S9!so$7Q1;Q96Q8DO2S98O2S99!so-!#>&+!sZ%:O2S9;!sZ$:Q1PO2S9<O2S9=!uw/Q8FO2S9>!x[$F!tr&?O2S9@!sM0!#=t8!to$AO2S9BQ1>Q9A!sg&CO2S9D!u[08!s:$E!t6$C!sM&!tI$G!sM-!#>$:!t6$!sY$I!uF$HQ1\O2S9JO2S9K!tw1]!sg<LO2S9M!tw$L!tP&NO2S9O!sg1^!sg<!vb$Q!sg$!#@8$S9RO2S9S!x=1_!sg<TO2S9U!sg$!+Od$S9VO2S9W!tP1c!sg<XO2S9Y!sg$X!tP&ZO2S9!#A&1d!sg<!vU$]!sg$!#A,$S9^O2S9_!sg1e!sg<`O2S9a!sg$!#FY%9!u>$!#?p1f!sg<dO2S9e!sg$!#?s$S9fO2S9!#?;1g!sg<hO2S9i!sg$!#?>$S9jO2S9!#>^F!sg$lO2S9m!sg$!#>a$S9nO2S9o!sd$!#>d=a!#>d-9!#>dD9p!uJ/p!#J6$S9qQ8MO2S9r!u#1!#>`-8AO3S9sO2S9t!tw$sQ1tO2S9uO2S9v!s_1u!s_4wO2S9x!|9$w!#35%yO2S9z!s_'!}L+BO2S9{!}L$!%RN$S9|O2S9}!#=3,F!#>O$9~O1S:0Q1;Q8tQ8Q!#=b&S:1O2S:!#=h1C!#=h&:3!#=hNb!#=h5!#?x$2S:4!#=Q=!&F7,S:5!u[&:3Q13Q9~!tP&9L!#=T'S:6!#=WN!te4:4!#=W=!tZ07Q!#=ZUaO4O3S:8O3S:!#82$!#=]&:!,x:&S:!|=-2!#96;:;O2S:<Q1>Q:;!|=%:=O2S:>O2S:?O2S:@O2S:AO2S:BO2S:CO2S:DO2S:EO2S:FO2S:GO2S:!sb$IO2S:JO2S:KO2S:LO2S:MO2S:NO2S:OO2S:PO2S:QO2S:RO2S:SO2S:TO2S:UO2S:VQ91Q92Q93g011CS:W!vh$aO2S:XQ!#;q%!tR$Y!{G'!#z{%16!}d$!vw'Z!s/'[!sN'!s\$\g011kS:]g012GS:!&?q$af1O3pB0000i232HapB0123S:_Q:\Q:]!si'!t-+pB1!sF$`Q!to&!w9$aQ!td,s!td,t!td,b!s/'c!t#&!tO&s!tO,!tI'd!tI1t!tI3e!tI'!wD$f!tI-GO2Q9!yx+g!s/'h!tA1G!tA5i!tA1H!tA3jf1g012kS:kg013ES:lg013k!v}'O2Q:YeS:mO1S:nQ:gf4Q!s3%oQ:bf7!s3&pQ:Zg014LS:qg014lS:rO1Q26Q:rO1g015XS:s!{g$g0166S:t!s3+TS:ug0178S:v!s;'7cS:wg018BS:xQ:xg018bS:yg019BS:zQ10g019mS:{!#E8$O2S:|g01:PS:}Q:|O4g01;7S:~O7g01;WQ!t'&Q:yO2S;0g01<9f0f2Q:kQ1kg01<kS;1!#I]%kg01=Kf0f2O2Q;1O3dg01>7!t:%f1O3O4S;2i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q92f0i277__arith!s<$7i286__sat8!s6$8i29!s6%6!s6$9i2:!s6%4!s6$:i2;!s6%3!s6$;!s<'<!s<%5!s6$<!sb'=!s<%7!s6$=!t0%Q:kQ!xU$>VO2S;!uB$4!}[$9Q:U!s/$7Q98Q:XQ:[Q:_Q:`Q:aQ:cQ:dQ:eQ:fQ:hQ:iQ:jQ!y&$Q!x{$Q!xt$p-0Q10Q:qQ!xp2?<S;5Q10f1O2S;6Q!xp,?ZS;7!wf,wQ!xa$Q!x\$@>S;8!sB7Q:u!s=9z!tM$|Q:}g01@bS;9!w|$BO2S;:O4Q:~O7S;;g01AES;<!sk7f3O6S;=O7Q2;Q:xO1Q;;O8Q;0Q;2!xZ%!xN%!xE%i2>4__x1!}%$>i2?4__p!s4%?S;>!v/&1:Q8}f!%#B%!yZ$2S;?!}C->!s+$?S;@f0!sJ$!#JC:kO4S;AO1S;!#i@@!sN$CO2S;DO2S;EQ;Bp!$5D$!z7%!x{%!y?%!y[%!yg/!y]/!yS1!y+^!y/8AiS;FQ10Q!y5%2O2S;Gf1Q!#36%O4S;H!yD'Q!y?9Q!y::!xM:4O6S;I!yXA;:!yX%BGS;J!u/$!#3p$!vo$KQ!yl&!-F\%2S;LO3!ys+M!yP/M!yP=!yH'@4__x2!s4$@!yN'N!vQ,1:f2Q1;f!'0J%f!$JC';f!&&r%f!s7$!yc4@!yi'O!yi&6Q;!{n$PQ;C!x}+4!x}_O4S;QQ91Q9=Q:T!s/$;Q9<!y<rQ!xp\!xR?g01BjS;R!x]%O2Q:}Q;L!x4+SQ;I!x7/S!x7C!x//!x+/!wA$Of0O1f1O2f!x%%Q1Of1O1f!w~>!w{&QQ!~L%T!#U&$;UQ!s1$p!$C|$!x'_!wl~!wlQ!}CH!wb/V!w_/V!w_[!|e&!|_%!|]$!wUF!#Yl%;TO2S;WQ1PQ;T!wRfO4S;X!|N$@Q:S!s/$>Q9?!#<snQ!#<d+!|TnQ!|O$g01CMS;Y!s7$Kg01D0S;ZQ1FO1O3S;[O2S;\!x3$!#<r+]Q!#<R0]!x6H?S;^!#<B,o!#<B&7`f1!x'6?S;_!$Jo%S!#;l;!#X#%;aQ;`p+01T!#;j~!#;jA!w{l;=!|cCg01DNS;bQ;[!w[+c!wX/c!wXKd!wX+f1Q!#or$>f1!#K62!wX+e!|Z%7`Q;`O2S;f!w>iO4S;g!|I$DQ:R!s/$BQ9C!wUYQ;^Q!yQ+U!yQ<!#]$%;iQ;hp+01P!yQ~!yQ<Q;dQ!vs/hO2S;j!t`iO4S;k!vj$GQ:!#>%$EQ9F!tw[>Q!#F_$>Q;!#g<%;lQ;Cp+01L!vY~!vYH16Q!#GW$m!t`iO4S;n!vP$KQ:P!s/$IQ9J!#7z~!#7zi!#Fk%X!#AK%!#7Z+o!#7Z1o!#3$H!#7W+1;Q1Xf0O2!#Lz'X!#7^8!wY&Y!}0<p!#m&$;qQ;pp+01H!#7[~!#7[~!#7[PQ:}!we'\O2!w_+r!w\/r!w\Rf1!#J~%\!#Jw,\!w\>XQ;pO2S;s!wBiO4S;t!|-$OQ:O!s/$MQ9N!#7_e]!yU<u!#4+%vQ;up+01D!#7_~!#7_JuO2S;w!t`iO4S;x!vj$SQ:N!s/$QQ9R!vsf^!vs<y!vs&zQ;yp+01@!vs~!vsLyO2S;{!t`iO4S;|!vj$WQ:M!s/$UQ9V!#;Td!#y;8!vs$}!#tb$;~Q;}f{!#5<~!#5<~!#5<Q;bQ!#Jl&Q;ZQ1[O1!#YX+<0!#5D,<0!#E|I<1!#5G/>f!,wm+>f1!#ly2!#F'&<2!#>[+}O2S<3!wMfO4S<!#eI$[Q:L!s/$YQ9Z!}Rfc!y];<5!}R%<6Q<5fw!}O~!}OK<5O2S<7!t]fO4S<8!vd$_Q:K!s/$]Q9^!vmfd!vm<!$U:$S<:Q<9fs!vm~!vmL9O2S<;!t]fO4S<<!vd$cQ:J!s/$aQ9b!vmfe!vm<=!vm&>Q<=fo!vm~!vmL=O2S<?!t]fO4S<@!vd$gQ:I!s/$eQ9f!vmff!vm<!$6W%<BQ<Afk!vm~!vmLAO2S<C!t]fO4S<D!vd$kQ:H!s/$iQ9j!vmfg!vm<E!vm&FQ<Efg!vm~!vmLEO2S<G!t]fO4S<!vd%oQ:G!s/$mQ9n!#@`eh!vm<I!#@`$<JQ<Ifc!vm~!vm=<1Q!#=p,<IO2S<K!t]fO4S<!#=g$pQ:!#XtZ10!#e%$E5S<MQ:rg01EUS<Ng01FAS<O!sD%FjS<P!s1%GS!s-%H4S<Q!#tB&<Rg01HRS<!sC&I;S<Tg01IZS<U!sH%VO3S<WQ!sH$Q<UO2S<XO3g01J9S<YO2S<Z!#C|&O3S<[!#lYM!#bZDJeS<\!#lD,<]!#CZ+!#g2H@!vH%!$7?$f0f1!%1@&f1f!$6P'!#l8-f0!$8t+<I!$<~@S<^!$=m9!{&$_f_!y@aS<`!y>$rQ:E!s/$qQ8M!#4tcp+01!$XQ$!s0$p+01f!#4^~!#4^H!tZ$!tamO!#Gb$vQ:!#8W$tQ9u!#4_e!$YiD!xh$aO3S<!,\j$S<cQ<bfW!w$~!w$<!#NS~!#NSIr!#NS/d!#NS-d!#\qU>f!&02$S<e!#NS'!s5$f!#\w;6Q<bO2S<g!wMf!yl&zQ:C!s/$xQ9y!ylc;!$H<0!yR%hQ;DO2S<iQ<hfS!}T~!}T>NQ!$+D,<hO2S<jQ;C!t`%!#zhaQ91Q:2Q:B!ve$}Q:1!s/${Q9|!{Q\!s%e!|;s!$$Z<!$3TP5O6S<k!s[R6O6S<l!s[R7O6S<m!s[R8O6S<n!s[R9O6S<o!s[R:O6S<p!s[R;O6S<q!s[R<O6S<r!s[R=O6S<s!s[R>O6S<t!s[R?O6S<u!s[R@O6S<v!s[RAO6S<w!s[RBO6S<x!s[RCO6S<!$<WRDO6S<z!s[REO6S<{!s[RFO6S<|!s[<!s=Q;!t4;GO6S<}O7!sF;HO6S<~!sF=IO6S=0O7!s$K!$EVG!#<}-i2A4__p!$?2$Ai2B4__p3!s4$Bi2C4__p4!s4$Ci2D4__p5!s4$Di2E4__p!sr%Ei2F4__p7!s4$Fi2G4__p8!s4$Gi2H4__p9!s4$Hi2I5__p1!$P~$Ii2J!s5$!$F|$Ji2K!s5$!t]%Ki2L!s5$!t^%Li2M!s5$!t_%Mi2N!s5$!t`%Ni2O!s5$!ta%Oi2P!s5$!tb%Pi2Q!s5$!tc%Qi2R!s5$!td%Ri2S5__p2!td%Si2T!s5$!td%Ti2U!s5$!td%Ui2V!s5$!td%V!#:7U!s%5!#AI+:f2Q1:f3Q1:f4Q1:f5Q1:f6Q1:f7Q1:f8Q1:f9Q1:f:Q1:f;Q1:f<Q1:f=Q1:f>Q1:f?Q1:f@Q1:fAQ1:fBQ1:fCQ1:f!$k6':Q8}fEO2fFO2fGO2!s$KQ!$KG6!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$Vf0!$b:/;!$b:'=!%oMO!']{%S=!$y#FlO4S=3!$bW$=!$bW<S=5!$N-9!sg$6!$yG3=!%\`+Q;`!$e0$=!/ou%Q;u!$yUW!uO+8!uO,=!$c#<S=9Q!th3!$c#R!'`U$=!,So2=:O2S=;!$y^GkO4S=<O2S==Q1>Q=<!#_{$=>!zP,S=?Q1yQ=7!%#qK!w<$@O3S=!/Yx&=6O2S=B!$`0'=C!t}$w!#I=2=!'3y$Q1:Q<jQ<iO2S=E!s4$gQ<cO2S=F!uH,!&^{4!uH+!&4'%=G!uE$O2S=H!x:&<_Q<^O3S=I!s}$KQ<JO2S=J!s4$GQ<FO2S=K!s4$CQ<BO2S=L!s4$?Q<>O2S=M!s4$;Q<!w+$N!s4$7Q<!uW$O!s4$3Q;~O2S=PQ1:Q;{Q;!z}$Q!s4$wQ;vO2S=R!s4$sQ;qO2S=S!s4$mQ;lO2S=T!s4$jQ;!uu$U!s4$fQ;aO2S=V!s4$WQ;UO2S=W!s4$PQ;EO2S=!%76$!$b3$8!$Kg$=YO2S=Z!v&$Y!xI&[O2S=\Q=Dp+01gOI!#K^^!#KA~!#KA~!#KAf!#J~<!#Jc<!#JH<!#J,<!#Ij<!#IO<!#I4<!#Hq<!#HV<!#H;<!#Gx<!#G]<!#GB<!#G#<!#Fd<!#FI<!#F-<!#Ekj<}Q<dO7Q<~O7Q!#DrW!#ZqKB012A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$!#Bd~!#Bd|fEQ<e!#BdU!#^]6!s+$!#Bd~!#BdH=?Q=C!#86%=DO2Q=EQ=FQ=HQ=IQ=JQ=KQ=LQ=MQ=NQ=OQ=PQ=QQ=RQ=SQ=TQ=UQ=VQ=WQ=XQ!#8TjO4Q:0!#8Y~!#8Y>Q1!s%-<MQ:rQ<NQ<O!s5$!#q:$T!s%'UO1O1S=]O1S=^O2S=_Q<WO3Q<YO2!#qJ+!#9E+!$iy$!s+4!$i|%f4!$j=%4O2S=`O4f4!$j?+f2!s2-1!s_:3O2S=aO4O4!#:VAg01KLS=b!#457!#h0@!$j3$EO2Q<\!$jA,!00|'!02$$=c!/{#%!#hG$O6S=d!#RH+!#<:O<l!sW;!sy/MO8O7S=e!t3[!#<7~!#<7~!#<7~!#<7~!#<7Q<}!s@<~!s@;=0!s@;!#ZY9JO6S=f!su<e!s^;KO6S=g!#==D!s$'!zt18!#|5Hi2W4__x!#Wi$Wi2X4__x!#YN$X!s+$!#=k~!#=kF!#6iT!s%2!#6x/!#~a$2f3O3g01L0S=h!#R7'f5!sE&3f4O3Q!s@,;f!#U\$Cf3O!%Pe0!#>BhfEQ1:fFQ1:fGQ1:fHQ1:fIQ1:fJ!#>]%!%97%f4f5!th2!%Rj%f!#U+%i!tk'fKO2!s$KQ!s]'!s+2!$%r'!s+$W!s+$X!s+$!#?K~!#?KE!#['1=6!#[''j!#['Nm!%U%K!+2#'=k!%>V<!#Zz8mO4S=!/Zz,S=!%[h$:Q=j!#Z}+!#\,$3S=n!u7']!#WY;o!#[?W!uc4=k!%?=<=l!#[9`!+2y$=!/\~2=!/\~+!#[6@!u^$!&-?%=q!#Xl%O!{H$rO2S=!si,!%Ek2!#Zo$tO2Q1;Q=tQ=B!s]%u!sV-n!sV4!,@L%=!,@L&S=wQ!#Z_A!tq$!0AI%=x!#Z_'!&S:'j!s[:!z%-h!s~<z!%IfC={!uG,=!%Y8%=z!%bd&=|!u5-g!t5<}!s^&}!u5+~!s^-f!s^;>!&$Q%>!&$Q&S>1!s^-e!s^<!$S7$Q>2!s^+3!s^-d!s^<!%~s%>!%~s&S>5!s^-c!s^<!%~;%>!%~;&S>7!xu-_!s^<!%}[%>8!vn'>9!t>-^!s^<!%|{%>!%|{&S>;!s^,=!&7Z%=o!sD+<!t\'!%W3:!s|$=!{3%>=!%n5&>>!xj-!uZ&=!%[;%>?O!|l-!$t+8!s|$!+~1%>@!t\+A!tz-!&'e%=!&'e&S>B!tB'!/WB>!t++CO1S>!0?:%>!0?:&S>E!wE-IQ!sL%!0=|%>F!}b'>G!sL-8!sL&!0:g%>H!t_+I!u{-A!t}&A!}v'>JQ1zQ=3Q=6Q=Af:fPp+01hOM!#PO^!%F^$!$-c%5Q:AQ:3!#P^~!#P^H!$B9-!#Od$Gf1Q=a!#NlCQ!#Ng]!#NP%2S>KQ<\Q:|!#NP+>L!#MCC!s=9!s_-!$9DB<\Q!%;a$;LQ>K!$9?+>MO8S>N!#NlZ!#dY~!#dYG!s=:!%EGDQ>K!uz+OQ<pO7!tK<!#P9~!#P9~!#P9~!#P9~!#P97>NQ=f!#O9D!s$,!{9+>!#OCM!s+$W!s+$!#O,~!#O,~!#O,6!#O&$Q16!#Lz,S>P!#N|&!s?3Q!sX,Kf3f4O2O3S>R!#O^/!#fQ7!#9W'f4O2S>Sf:O2Q!#OGoQ17!tw-T!u8,Kf4f5!tw%U!sE%fJO2!s$MQ!s]'!#O9E!#O3~!#O3H=sQ1:Q>JQ1yQ=n!#}WK!+[<-=lO!#TI,S>VQ=uQ=wQ=yQ={Q=|Q=~Q>1Q>3Q>5Q>7Q>9Q>;Q><Q>>Q>?Q>AQ>BQ>EQ>GQ>IQ=6Q=5Q=2f:fL!#>w$L!#>wdQ91Q:7Q:@Q:6!#z0~!#z0E1!#h^@P!s+$R!#hg2=^O1S>WO1S>XO1!z\%YQ<V!#hi%S>Z!sp&!s/+!sy;>X!sd%[Q=_!sd+\!s[3>[!t'/]!t''!s/'<!t=+\!tF3!tO5>Y!tI&=]O2!sz+^!sV'^!tJ7!ty%WO2S>!tt,`!tL3!uZ5!sT%X!sY+a!t4'!s/+`!tF3>^!#lG+!s$E!#li==`f6!#lM/!#m$66!#lG%6O2O4!sV/!#ls53Q!%Xq-5O2!sV1!#E<D!#;H:Lg01LM!sB8!#EXFW!#mA2DQ!#m41!#FGJD!%YC'!sd$!#FN07O7S>b!#FPZb!#=M/S>c!#EpZ!#mD~!#mDG!x4;OQ<s!#EC=!#DM~!#DM~!#DM~!#DME!#mE=g!wh<!#m\8LO6!sXRM!sX=>c!s[;NO6O7!s$O!#FObXi2Y4__x!$I'$Yi2Z4__x!sT%Z!s+$!$,e~!$,e~!$,e9!s%2:Q>P!14`+3f5O3Q17O2!#[E$>Q!14|,f6!$oC'5!#gb+!#G$-!#o$:!sq$Sf=!#Fv$!#o0bfKQ1:fLQ1:fM!t''T!tv,5f7!tv+6!tv-!#G#&NO2!s$O!#G%N!#o<$Y!s+$Z!s+$!$/m~!$/mOrQ=mQ!#FMa1zQ=o!#^L&9Q=8f:fH!#FV$P!#FVi9Q:?f9!s1$:Q:>!$z\\!$@{T!$n9E!%K|%s!%K|+>!$'k+>!$:<C!sc$>f0!&&g&f1!s0$!yi/f0Q=;f?O2!vn_!v]$<Q:=!$wra=>Q=<f>!$wc~!$wcC==!tRf!#E8$!s$,S>e!s93!s$5S>fO4Q1:Q94Q:VO2ep+01_f0O!&rg$f2O6i2[2Hh!xK$[f0O!$U1%!sE$Q18Q7zO1O3S>gQ!&^x,!&J3+8!&F4$>hQ9!{c$!#hV'>hO2S>iQ1>Q>!%`+%>jO2S>kQ!&3R$>iQ>j!$rwa=[Q=Y!ta$!xN~!xNFZ!tUiO4S>lQ!wy'!vH$!wy8!ws,n20!#ud$10211000!s'$i2\2He!sL$\!xA1[!'5n%3Q7xQ7yQ!&d\&8K!x?'5Q!&OX4!&OC~!&OC4Q1!&tO%15!#oG'm!&OBI!uj$2S>!%`~$!{`%9!s+$=!s+$@!s+$D!s+$G!s+$K!s+$O!s+$S!s+$W!s+$!uE$!&H-$!&GK$!&Fh$!&F,$!&EJ$!&DV0Q<QQ1VO1S>oO2S>p!{`$!#u6$S>qO2S>rQ:EO2S>sO2S>tO2S>uO2S>vO2S>wO2S>xO2S>yO2S>zO2S>{O2S>|O2S>}O2S>~O2S?0O2S?1O2S?2O2S?3O2S?4Q!&2W'?3Q!%~G'?2Q!%tz'?1Q!%kZ'?0Q!%gq'>~Q!%dJ'>}Q!%[E'>|Q!%W\'>{Q!%Ss'>zQ!%MH'>yQ!%Ie'>xQ!%F&'>wQ!%BG'>vQ!%>d'>uQ!%;%'>tQ!%7F'>sQ!%1:$>!%1:&>pQ>q!}JZ!#;z2!#TN%!#<#'!#;h@\!%`f+>o!#SD+!#;X9Q>pf0!~O_Q;3O4Q!#7oG?5!#7o'1!{;~!{;&>m!zj$!s$CS?6!#4OAQ!#9/&!#3`/>hQ!}Y%>kQ?4Q>lQ!uU'>kQ!szD!#5K8!#5E+!sF9Q!#i;,p!'9<%!'9/4!&7U:]O4S?7O1S?8!#}:$?8!&7]?!sV$9O2S?:O2!t30!#~r+!sv%!/8i%?;!0VzB!s}+<O1!sK'U!sK:O!+D>0?!'%I%?!'%I4!$&N;!t9$!$&N%?=!/:VB!sX+>!tk,^!tkI!$,S8!ss$!&~z%??!'&8-2!$-e9!t$,2!$/g9!sH0e!sHDf!sHDg!uXJh!uX<!$,Q%?@!'+jI]!$5L-?!-+_Ip+01ZO!+JAS!to$AO3S?!,&:%?!-+PD!sV%!-+P%?CQ!{e1!sY+w!sY4!+yx%?!+yx4?<!$=f$?E!#ot$7qQ7^!$Di/!sR-9!$@M&?F!$=h8!$@M8^!$@M5!'By$2S?!''B=7]!$sp3?FQ13Q?!','&?>!$?IW!t_4?!''B=!tT3!$?IR]O4O3S?!''B2?!''B+!'T::]O!+Z:5!s$Ee!x|1!'?i6!'W8OZ!'W89!'A=%5O5O5S?IO4S?JO1S?!,%v%?K!#5e46Q1IQ!sL%!,%l%?L!#88;Q!sz%MO2S?!1f]0!#86/!st$!'+E%?O!#86B!s{&P!#84=!sI$!#822!-,F%?M!#82H!t5&Q!te&Q!#80B!sV&R!#8-=!te7!#8+4!so&!,{j%?S!#8&B!s|/!#8$6!sF2e!sFBf!sFBg!uLHh!uL:!/-z%?T!#7vE!sY$!#7t,TQ!+lcZ!tq8!#8/@!t~&UO3S?!0;v%?!0;vD!sV%!0;v%?WQ?!1c|6!#8,1!sY$!,}t%?!,}t4?!0<0$S?YO!$${F!~vP[!~v:\!#6a$!~v&Z!'%>?Q?ZO4S?[O!'%<:?!1dk&S?\!#9jJ!s{$O!#9h2!~j7Z!$S5&?!/1C=?[!#9}4\Q13Q?Y!ts'R!#9}S!tr6?!/1K=?!,~_]!z~%3S?!/1L2?!/1L@!{^&O2!s$Se!'iz6?IO4ei2]3HagpB012]i2^3Hpl!s3$^f1f0O2!#J{'0012!s/&!sF%i2_3Hpt!s3$_!sS=i2`1!#pm$`i2a3Ho!t,%a!sX+1!t,8`i2b3Hi!sS%b!sSEc3Hao!s3$c!sS'1!sS<d3Hn!sS%d!t$Ee3Hai!s3$e!sSEf4Her!#Z5$f!sTEg4Hsk!sT%g!sTEh3Hsk!s3$h!sSEi3Hrs!s3$i!sSEj4Hstr!s4$j!sTEk3Hlv!s3$k!sSEl3Hp!&o+$l!sSEm3He!w^%m!sSEn3Hs!z<%n!sSEo3Hhw!s3$o!sSEp4Hdi!v,%p!sTEq4Hwn!tW%q!sTEr3Hsz!s3$r!sSEs3Hfd!s3$s!sSEt3Hm!sS%t!sSEu4Hpo!y6%u!sTEv5Hnex!uZ%v!sUEw5Hhav!#eg$w!sU?212`!sL$[!s+$\i2x4Her!wA%xi2y3Ho!{X%y!s+$!%G2$2i2z3!sL'zi2{1!#4m${o").
Qed.

(** After gz_error(state, err, NULL) on a write handle with no caller buffer pending: the new head cells, no
    message, everything else kept. *)
Lemma rel_err0_w : forall (m m' : mem) (g : G) h' e' nxt inp outp start skip ni no ti to how eof past rst ao
                          pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  g_mode g = GZ_WRITE -> src_ok g ->
  rw_cells segs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem segs addr dblocks iblocks m g inp outp ni ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps segs ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (own_nomsg g)) m m' ->
  rw_cells segs m' A (head_cells addr (set_msg None (set_err e' (set_have h' g))) nxt inp outp start skip how eof past
                        rst pad0 pad1) ->
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (set_msg None (set_err e' (set_have h' g))).
Proof.
  intros m m' g h' e' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         Hmw Hsrc Hzs Hf Hmem Hz Hdisj Hrng Hk Hhead'.
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split.
  { apply (rw_cells_agree segs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split; [intros Hol _; apply Hf3; [exact Hol| intros Hr; exfalso; rewrite Hmw in Hr; unfold GZ_WRITE, GZ_READ in Hr;
                                       discriminate]|].
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { pose proof Hf as (Hfi & Hfo & _).
    destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros Hs. destruct (Hfi Hs) as (pi & Epi & Einp). subst inp.
      apply (u8arr_agree segs m m' _ _ (Hin Hs)).
      eapply keeps_agree_iv; [exact Hk| right; exact (fp_in_nomsg g _ (in_in_nomsg g pi Hs Epi))| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros Hol. destruct (Hfo Hol) as (po & Epo & Eoutp). subst outp.
      apply (u8arr_agree segs m m' _ _ (Hou Hol)).
      eapply keeps_agree_iv;
        [exact Hk| right; exact (fp_in_nomsg g _ (out_in_nomsg g po (proj1 Hol) Epo))| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros Ha. specialize (Huser Ha). destruct (Hsrc Ha) as (off & Eo).
      change (s_src (g_strm (set_msg None (set_err e' (set_have h' g))))) with (s_src (g_strm g)).
      rewrite Eo in Huser |- *. exact Huser. }
    split.
    { apply (u8arr_agree segs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; exact (fp_in_nomsg g _ (path_in_nomsg g))| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. cbn [set_msg set_err set_have set_x g_msg] in Em. discriminate Em. }
  split.
  { unfold gz_zstate in Hz |- *.
    change (s_z (g_strm (set_msg None (set_err e' (set_have h' g))))) with (s_z (g_strm g)).
    change (gz_live (set_msg None (set_err e' (set_have h' g)))) with (gz_live g).
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as (j & Hj). exists j. apply (rw_cells_agree segs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact Hk| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
      cbn [cells_size csize Nat.add Z.of_nat]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzrd_keep _ m m' _ d Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
        unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. unfold fp_of in Hiv |- *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply in_map_iff. exists pn. split; [reflexivity|]. apply z_in_nomsg. unfold z_allocs. rewrite Ez. exact Hpn.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzri_keep m m' _ i Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
        unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. unfold fp_of in Hiv |- *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply in_map_iff. exists pn. split; [reflexivity|]. apply z_in_nomsg. unfold z_allocs. rewrite Ez. exact Hpn. }
  rewrite gz_fp_err0. rewrite gz_fp_split in Hdisj, Hrng.
  split; [exact (ivs_disjoint_drop_mid _ _ _ Hdisj) | exact (Forall_drop_mid _ _ _ _ Hrng)].
Qed.

End K.
