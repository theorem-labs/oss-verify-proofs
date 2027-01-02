(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3 Require Import GzVLists.   (* for the list lemmas *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MOwn MHandle MApiS MOkP MOkPP MUniqA MUniqW MUniqCW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzMW Require Import MWarm MWFrame MWMove MWLoops MWError MWInit MWComp MWCompTop
  MWZero MWWrite MWApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MWUniqW () := KReplay.lz_vm "#%>uI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2Gz5GzOps6gz_arg!t@/!t`$5Logic2eq!s@4!tz,6option00K!sHC1C56Stdlib6ZArith6BinInt1Z2leC!uDg6GzDe!s_$enK!v[?2!sD=8positive!sKI1!sKG3!uTe4Spec4Prog4bptrI!vMogzst00!tre6GzInst4GzSt4gptrC4ELinuxProcessSemantics?!s<22Fs4pathI!tQp3GS!uMh2Gz;GzContracts7gz_room!t#e3GzM5MApiS7gz_low1!szo5fd_on!|fpg_fd!tqpw_cap!|'fGzMW9MWCompTop6obound!s~t5wcost!uwi6MUniqA2wh!who7g_agai!#5S@!#7-34Znat5Nat2Z9is_nonneg!#7S;6of_nat!sF<>pow_po!snD2l!sj=3pow!#:&74True00!s_<:pow!tG&K!#:j:1!#:j;:comparison!t2>7!sL%eK!#=U@1I4!sg&9micromega:ZM!s1';!s|%!x_$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#@C<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#Af=!sF%1!t@A=!t@0C!y7<4findC!{q76eq_i!#5|f2Gz7GzWrite;not_writing!#8wjOkPP6ospecP!vq=prod00I!#?VI5State5Model!#Fs93and!#>{f3GzM7MHandle5h_own!#:5i5MWApi8hd_dsinv!#E8i5Monad1M!sup4mretK!x&A1!#;Mn>Z_STREAM_ERROR!uCp5mb!|Dk!#N;$8gz_error!sze!#F|-5gzops!#D,oZ_OK!#OLC2!#=k<eqb!t^o6g_size!#4oo7gz_init!#Aw?3!u<o5g_err!u;p?gz_seek_pend!#70g!t'-9gz_vacateC!~0<andb!sD=neg!xvp;Z_BUF!~Ik!s~,Bmsg_stalled_printf!|]plput!y`plset!#6Fo6b_data!ulpg_i!#QKo5s_a!sxq6g_strm!syo7set_srcK!tupz_src!#_==3sub!sC=add!vTpin_off!~U<3app!sC,5Lists7ListDef6firstn!#Q%<to!#Q%?3m!#RQ-!#NL72!tg=or!vD>lt!sC>ge!#4wo4lget!z5tinb!sztpo!#?@o5x!sxs3g_x!ultain!#j?9x00!yv=fst!#c_d!#[z,3ctl!#Kaj!sy&5alpha!syp7u_init0!s{s!#GQi!us/c!#B`h!tv1seekp!s{p6c!#Fni!sz0s!}1i!vn1!syl!#UU$:!#UU$_ret!#Wq78!#Wq$_r!#a&9x!#q]-!#U;2!sA9!#bG$1!#ZCA2C:!u\c4GzMW7MWUniqW6TrackWB!#Y=,_mode_w!#=Ao!s{%!syo8GZ_WRITE!xeo@!xe&pointwise!w4y:row_lift!w+g!#Z:,7row_pre!zq87f_equal!vNi4MOwn5own_!#_]i!#]I&4hblk!v4p5wa_o!syf!#X:-8wr_roomb!txj!#rQ+3s!#7kf!#y82POS_MAX!wqrflen!vvq9WFILE!ty$!}0x8hw_of_wc!|185proj1!xAt5wc!z?h!s}$6MWZero4wsrc!y>uroom!tzm7MWWrite5wfla!#zeoW2hw!utt5gz!urh!s}28fresh!t$w6msg!s~xout!xtm!{o/z!{opComp9src_room!$2mq9fd_rangeb!#N@8or!$1`i!#AY+want!v;j!#qb%wcost_ge!#Wn=ul!xUt7flen_nn!t#t6skp!s~h!#Cx+;!#Cx%!#pqh!t~29init_post!#TZ<snd!#;1x2a!#{Wo!#M$&pr!#G;y>cw_!vN$step!#G?k!wS-comp_keep!#>:73not!$@2n!#d[&!#3'o5s_!#>5g!#6?&Move5wmove!#4yqself!syrpat!$9po8g_direc!#d-pg_level!szo:g_strategy!wlskip!xgtek!~~y;!#`m%_err!$2};sym!$9SE7!$7'H1!#>875False!~6g!#GJ/=room_src!#4Q$!t'i!#>E&src_!#JNv6sr!#LIt7!t}$eqK!$?tL2!x?D5Psatz06!sOK4!$=a=3Pol!$=_E!sp&2!#``;3nat!sEC1!u|N1!$Br?3!sD@2!|EF8!$@mD2!xyq9!$,'$ost!#3Zx9cw!$-6$w!uQE3!}Jra_ain3!y]L5!sOK7!uAE5!#5VH5!x;q5s!#50s7!x'%a!#Zl<2!#:'{seekp!#:';9False_!#Jtl!vc'w!vc$!uKycw!$6#%!#HMk!#:|&;wc_wbuf!#9|h!#[N,3hl!#tNoW;hle_of_sam!#G;o5b_ptr!sxpg_ou!#Ph<:!$@m$_map!tDrms!#lbrz!#lbg!ts,3s_z!$h?q_z00K!syt1!zzp8hle_refl!#[6;8eqb_spec!$QO;7reflect!#F_k!#\y'_in!#mFg!~\/m!#ESf!sw/z!swr6hw_!#4Qr9hle_trans!{Je!$q\+6PState!$pets_p!$[4'4Bool!s'$=orb_f!#;k$ff!$cA<eqb_neq!$<X<ltb!#ch?le!$;V<7geb_!sG?6leb_gt!#GCE5!|=p?!$I4$_inb2_len!tOF!#Evp6!}f$!v7=Dmul_le_mono!$i5%_!#XDo6x_ha!#]-qx_nex!$Bs=op!#|it6in_in!$MMpg_ho!$0no7g_star!ttseo!#a;ts!#`>rres!$FBp6s_nou!sysa!syr7GZ_READ!szh5GzRel8out_live!#?C+!$ML1Forall!#?Aq9wc_addin!$`W<?mul_add_distr_l!#S%D7!$_6=N!#X5k!#N?&;!#8=%last!#;r5:orb_true_l!sD@r!sD6<and!#<W&!$Dap=c_!$pK-!$0~xnw_!$I`i!$i5'4gr!~Oj!sv%5g!$j~q:gvsn!$`Mm!$d7&8gz!s|k!xu-8u_!s|v;uw!s}&_w".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* this file holds the control-field algebra and gzprintf's last-byte test that the write rows use
   (both stated outside any Section here); both trees reach the write rows through MWRowsGUW,
   which Requires this file. *)

(* ------------------------------------------------------------------------- *)
(* The control fields' algebra                                               *)
(* ------------------------------------------------------------------------- *)

Lemma cs_pos_pos : forall a u v, cs_pos u (cs_pos v a) = cs_pos u a.
Proof. intros a u v. reflexivity. Qed.

Lemma cs_pos_same : forall a, cs_pos (c_pos a) a = a.
Proof. intros a. destruct a. reflexivity. Qed.

Lemma cs_pos_eq : forall a u, u = c_pos a -> cs_pos u a = a.
Proof. intros a u ->. apply cs_pos_same. Qed.

(* ------------------------------------------------------------------------- *)
(* gzprintf's last-byte test                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma lget_lput_in : forall l off bs i, 0 <= off -> off <= i < off + zlen bs -> off <= zlen l ->
  lget (lput l off bs) i = lget bs (i - off).
Proof.
  intros l off bs i H0 Hi Ho. assert (Hz : 0 <= zlen bs) by (unfold zlen; lia). unfold lput.
  rewrite lget_app_r_c3 by (rewrite zlen_firstn_c3 by lia; lia). rewrite zlen_firstn_c3 by lia.
  apply lget_app_l_c3. lia.
Qed.

Lemma lget_lput_hi : forall l off bs i, 0 <= off -> off + zlen bs <= i -> off + zlen bs <= zlen l ->
  lget (lput l off bs) i = lget l i.
Proof.
  intros l off bs i H0 Hi Ho. assert (Hz : 0 <= zlen bs) by (unfold zlen; lia). unfold lput.
  rewrite lget_app_r_c3 by (rewrite zlen_firstn_c3 by lia; lia). rewrite zlen_firstn_c3 by lia.
  rewrite lget_app_r_c3 by lia.
  replace (Z.to_nat off + length bs)%nat with (Z.to_nat (off + zlen bs)) by (unfold zlen; lia).
  rewrite lget_skipn_c3 by (unfold zlen in *; lia). f_equal. lia.
Qed.

(** When the text is shorter than [sz], the byte at [nx + sz - 1] is a NUL: the text's own when it is [sz - 1]
    bytes long, else the one gzvprintf put there first. *)
Lemma printf_last : forall (l out : list Z) nx sz, 0 <= nx -> 2 <= sz -> nx + sz <= zlen l -> 0 < zlen out < sz ->
  lget (lput (lset1 (lset1 l (nx + sz - 1) 0) nx 0) nx (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0]))
       (nx + sz - 1) = 0.
Proof.
  intros l out nx sz Hn Hs Hl Ho.
  set (X := firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out).
  assert (HX : zlen X = zlen out) by (unfold X; rewrite zlen_firstn_c3 by lia; lia).
  assert (L1 : zlen (lset1 l (nx + sz - 1) 0) = zlen l) by (apply zlen_lset1_c3; lia).
  assert (L2 : zlen (lset1 (lset1 l (nx + sz - 1) 0) nx 0) = zlen l) by (rewrite zlen_lset1_c3; [exact L1| lia]).
  assert (HX1 : zlen (X ++ [0]) = zlen out + 1) by (rewrite zlen_app_c3, HX; reflexivity).
  destruct (Z.eq_dec (zlen out) (sz - 1)) as [E|E].
  - rewrite lget_lput_in by lia. replace (nx + sz - 1 - nx) with (zlen X) by lia. apply lget_last_c3.
  - rewrite lget_lput_hi by lia. unfold lset1 at 1. rewrite lget_lput_hi by (change (zlen [0]) with 1; lia).
    unfold lset1. rewrite lget_lput_in by (change (zlen [0]) with 1; lia).
    replace (nx + sz - 1 - (nx + sz - 1)) with 0 by lia. reflexivity.
Qed.

Section TrackW.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Variable gfuel : nat.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Variable dvalid : Z -> Z -> bool.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).

Local Notation gops :=
  (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation G := (gzst gptr DS IS).

(** deflateInit2 from the warm heap; the stream's blocks kept by deflate's pure calls; at most 5 a stream; strerror's
    text short. *)
Hypothesis U_DINIT_W : u_dinit_w dblocks d_init2 ns dvalid.
Hypothesis DB_LEN : forall d, (length (dblocks d) <= 5)%nat.
Hypothesis IB_LEN : forall i, (length (iblocks i) <= 5)%nat.
Hypothesis DDEF_BLK : forall d inb ao fl, dblk dblocks (fst (fst (fst (d_deflate d inb ao fl)))) = dblk dblocks d.
Hypothesis DRES_BLK : forall d, dblk dblocks (d_reset d) = dblk dblocks d.
Hypothesis DPAR_BLK : forall d ao l st, dblk dblocks (fst (fst (d_params d ao l st))) = dblk dblocks d.
Hypothesis STRERR : forall e, zlen (strerror e) < 64.

Local Notation wslots := (MUniqA.wslots dblocks iblocks).
Local Notation wh := (MUniqA.wh dblocks iblocks).
Local Notation hw := (MUniqW.hw dblocks iblocks).
Local Notation hle := (MUniqW.hle dblocks iblocks).
Local Notation hspec := (MUniqW.hspec dblocks iblocks ns).
Local Notation pspecP := (MUniqW.pspecP ns).
Local Notation hle_refl := (MUniqW.hle_refl dblocks iblocks).
Local Notation hle_of_same := (MUniqW.hle_of_same dblocks iblocks).
Local Notation hle_trans := (MUniqW.hle_trans dblocks iblocks).
Local Notation hw_hle := (MUniqW.hw_hle dblocks iblocks).
Local Notation hspec_ret := (MUniqW.hspec_ret dblocks iblocks ns).
Local Notation hspec_unr := (MUniqW.hspec_unr dblocks iblocks ns).
Local Notation hspec_bind := (MUniqW.hspec_bind dblocks iblocks ns).
Local Notation hspec_mono := (MUniqW.hspec_mono dblocks iblocks ns).
Local Notation hspec_P := (MUniqW.hspec_P dblocks iblocks ns).
Local Notation hspec_hle := (MUniqW.hspec_hle dblocks iblocks ns).
Local Notation ok_error_hl := (MUniqW.ok_error_hl dblocks iblocks ns strerror vsnprintf d_init2 d_deflate d_reset
                                 d_params d_end i_init2 i_inflate i_reset i_end (u_malloc_w_all ns) DB_LEN IB_LEN).

Local Ltac gzr := cbn [gbind gret gunr gzops gmalloc gfree gfresh gsys_write gd_init2 gd_deflate gd_reset gd_params
                        gvsnprintf gstrerror] in *.

Local Ltac hle_tac :=
  first [ apply hle_refl
        | apply hle_of_same; [repeat split| let H := fresh "H" in intros H; exact H| let H := fresh "H" in intros H; exact H]
        | split; [reflexivity| split; let H := fresh "H" in intros H; exact H] ].

(** A handle before its first allocation: a direct one has no [out]; [want] in gz_ok's range. *)
Definition wfresh (g : G) : Prop :=
  g_size g = 0 -> (g_direct g <> 0 -> b_ptr (g_out g) = None) /\ 8 <= g_want g <= 32256.

(* ------------------------------------------------------------------------- *)
(* The steps that leave the model state alone                                *)
(* ------------------------------------------------------------------------- *)

Lemma ok_write_P : forall fd bs, pspecP (c_write gops fd bs) (fun _ => True).
Proof.
  intros fd bs p0. unfold c_write. gzr.
  eapply ospecP_bind with (Q1 := fun _ s _ => gs_p s = p0);
    [| intros r; apply ospecP_ret; intros s mo E; exact (conj I E)].
  unfold g_sys_write. eapply ospecP_bind; [apply ospecP_get|]. intros s1. apply ospecP_pointwise.
  intros s mo [E1 E]. subst s1.
  apply ospecP_if; intros Hg; [| apply ospecP_unr].
  eapply ospecP_bind with (Q1 := fun _ s' _ => s' = s);
    [apply ospecP_sys; [gnode_tac| intros s' mo' rsp mo'' evs a [-> _] _ _; reflexivity]|].
  intros v. eapply ospecP_bind with (Q1 := fun _ s' _ => gs_p s' = p0).
  { apply ospecP_upd. intros s' mo' ->. rewrite <- E. unfold write_ghost. cbv zeta.
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity. }
  intros u. apply ospecP_ret. intros s' mo' E'. exact E'.
Qed.

(** write in the thread: the handle and the heap kept. *)
Lemma ok_write_h : forall f fd bs, hspec (fun _ => f) f (c_write gops fd bs) (fun _ => True).
Proof.
  intros f fd bs. apply hspec_P. eapply pspecP_mono; [apply ok_write_P|]. intros r _. split; [exact I| apply hle_refl].
Qed.

Lemma ok_fresh_s : forall s1 p n, ospecP ns (fun s _ => s = s1) (g_fresh p n) (fun _ s _ => s = s1).
Proof.
  intros s1 p n. unfold g_fresh. eapply ospecP_bind with (Q1 := fun _ s _ => s = s1);
    [apply ospecP_pick; intros s mo bs E2; exact E2|].
  intros bs. apply ospecP_ret. intros s mo E2. exact E2.
Qed.

Lemma remove_head_notin : forall x (l : list Malloc.cptr), ~ In x l -> remove cptr_eq_dec x (x :: l) = l.
Proof.
  intros x l Hn. cbn [remove]. destruct (cptr_eq_dec x x) as [_|C]; [| contradiction]. apply notin_remove. exact Hn.
Qed.

(** A message of fewer than 64 bytes on a handle whose path is under 32 fits the warm heap. *)
Lemma msg_fits : forall (g : G) (m : list Z), zlen (snd (g_path g)) < 32 -> zlen m < 64 ->
  1 <= zlen (snd (g_path g)) + zlen m + 3 <= WARM_N.
Proof. intros g m H1 H2. unfold zlen in *. unfold WARM_N. lia. Qed.

(* ------------------------------------------------------------------------- *)
(* [again], gz_error, in_read                 *)
(* ------------------------------------------------------------------------- *)

(** 1.4's rows keep [again] at 0 (MUniqA's [urow_w]).  A write-out clears it, gz_error and the field updates keep it,
    so along a path that does not fail it stays 0 once it is 0: [ag g g']. *)
Definition ag (g g' : G) : Prop := g_again g = 0 -> g_again g' = 0.

Lemma ag_refl : forall g, ag g g.
Proof. intros g H. exact H. Qed.

Lemma ag_trans : forall g1 g2 g3, ag g1 g2 -> ag g2 g3 -> ag g1 g3.
Proof. intros g1 g2 g3 H1 H2 H. exact (H2 (H1 H)). Qed.

(** A field update that leaves [again] (it reads as [g]'s by conversion). *)
Local Ltac ag_tac := let H := fresh "H" in intros H; exact H.

Local Notation T := (fun (_ : GSt) (_ : Model) => True).

Lemma os_any {A} (P : GSt -> Model -> Prop) (m : M GSt A) : ospec ns P m (fun _ _ _ => True).
Proof. intros s mo tr a s' mo' _ _. exact I. Qed.

Lemma os_pure {A} (phi : Prop) (m : M GSt A) (Q : A -> GSt -> Model -> Prop) :
  (phi -> ospec ns T m Q) -> ospec ns (fun _ _ => phi) m Q.
Proof. intros H s mo tr a s' mo' Hp Hpath. exact (H Hp s mo tr a s' mo' I Hpath). Qed.

(** gz_error keeps [again] (MWApi's [ger_again] at its result). *)
Lemma ag_error : forall (g : G) err msg, ospec ns T (gz_error gops g err msg) (fun g' _ _ => g_again g' = g_again g).
Proof.
  intros g err msg. unfold gz_error. cbn [gbind gret gfree gmalloc gzops].
  eapply ospec_bind with (Q1 := fun (g1 : G) _ _ => g_again g1 = g_again g).
  { destruct (g_msg g) as [[p bs]|].
    - eapply ospec_bind; [apply os_any|]. intros ?. apply ospec_ret. intros _ _ _. reflexivity.
    - apply ospec_ret. intros _ _ _. reflexivity. }
  intros g1. cbv beta iota; apply os_pure. intros E1.
  destruct msg as [m|].
  - destruct (err =? Z_MEM_ERROR).
    + apply ospec_ret. intros _ _ _. exact E1.
    + cbv zeta. eapply ospec_bind; [apply os_any|]. intros [q|]; apply ospec_ret; intros _ _ _; exact E1.
  - apply ospec_ret. intros _ _ _. exact E1.
Qed.

(** MUniqW's [ok_error_hl] with [again] kept. *)
Lemma ok_error_hla : forall f (g : G) e msg, hle f (Some g) ->
  (forall m, msg = Some m -> 1 <= zlen (snd (g_path g)) + zlen m + 3 <= WARM_N) ->
  hspec (fun g' => Some g') f (gz_error gops g e msg)
    (fun g' => (alpha g' = u_error e (alpha g) /\ g_strm g' = g_strm g) /\ g_again g' = g_again g).
Proof.
  intros f g e msg L Hm. unfold MUniqW.hspec. eapply ospecP_post.
  - apply ospecP_conj_r; [eapply ospec_pre; [exact (ag_error g e msg)| intros s mo _; exact I]|].
    exact (ok_error_hl f g e msg L Hm).
  - intros g' s mo [Ha [HF HW]]. exact (conj (conj HF Ha) HW).
Qed.

(** The writers read their input through [GzWrite.in_read] (a pick when the caller's buffer is short): in the thread
    the pick leaves the state alone. *)
Lemma hs_in_read {A} (HD : A -> option G) (f : option G) (g : G) (k : list Z -> M GSt A) (F : A -> Prop) :
  (forall bs, hspec HD f (k bs) F) -> hspec HD f (in_read gops g k) F.
Proof.
  intros H. unfold in_read. destruct (in_short g); [| apply H]. gzr.
  eapply (hspec_bind (fun _ => f)); [| intros bs _; apply H].
  apply hspec_P. eapply pspecP_mono; [apply pspecP_fresh|]. intros a _. split; [exact I| apply hle_refl].
Qed.

(** The control fields of a handle whose x.pos (and skip, with its ghost seek) were set. *)
Lemma alpha_p : forall (g : G) w, alpha (set_pos w g) = cs_pos w (alpha g).
Proof. intros g w. reflexivity. Qed.

Lemma alpha_sp : forall (g : G) v w, alpha (set_skip14 v (set_pos w g)) = cs_skip14 v (cs_pos w (alpha g)).
Proof. intros g v w. reflexivity. Qed.

Lemma cs_sp_absorb : forall a v w v' w', cs_skip14 v (cs_pos w (cs_skip14 v' (cs_pos w' a))) = cs_skip14 v (cs_pos w a).
Proof. intros a v w v' w'. destruct a; reflexivity. Qed.

(** 1.4's write test at [again] 0 is MUniqA's [c_not_writing]. *)
Lemma nw_alpha : forall g : G, g_again g = 0 -> not_writing g = c_not_writing (alpha g).
Proof. intros g H. unfold not_writing, c_not_writing. rewrite H, andb_true_r. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* gz_init from the warm heap                                                *)
(* ------------------------------------------------------------------------- *)

Lemma wslots_init_len : forall g : G, g_size g = 0 -> s_z (g_strm g) = ZNone -> (length (wslots (Some g)) <= 3)%nat.
Proof.
  intros g E Zz. rewrite (wslots_eq dblocks iblocks g), E, Zz. cbn [Z.eqb map app zblk length].
  destruct (g_msg g) as [[]|]; cbn; lia.
Qed.

(** gz_init's handle after [in] (and [out] and the deflate state): its slots are the old ones and the new ones. *)
Lemma wslots_init_dir : forall (g : G) i inb, g_size g = 0 -> s_z (g_strm g) = ZNone -> b_ptr (g_out g) = None ->
  g_want g <> 0 ->
  let g' := set_size (g_want g) (set_in (mkBuf (Some i) inb) g) in
  (forall x, In x (fst (fst i) :: wslots (Some g)) <-> In x (wslots (Some g')))
  /\ length (wslots (Some g')) = length (fst (fst i) :: wslots (Some g)).
Proof.
  intros g i inb E Zz Eo Hw g'. unfold g'.
  rewrite !(wslots_eq dblocks iblocks).
  cbn [g_self g_size g_in g_out g_path g_msg g_strm s_z b_ptr set_size set_in].
  rewrite E, Zz, Eo. replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hw).
  cbn [Z.eqb oblk zblk map app].
  split.
  - intros x. cbn [In]. rewrite !in_app_iff. cbn [In]. tauto.
  - cbn [length]. rewrite !length_app. cbn [length]. lia.
Qed.

Lemma wslots_init_def : forall (g : G) i inb o outb d, g_size g = 0 -> s_z (g_strm g) = ZNone -> g_want g <> 0 ->
  let g3 := set_size (g_want g) (set_z (ZDef d) (set_out (mkBuf (Some o) outb) (set_in (mkBuf (Some i) inb) g))) in
  let g' := set_xnext 0 (set_nout 0 (set_aout (g_size g3) g3)) in
  (forall x, In x (map fst (dblk dblocks d) ++ fst (fst o) :: fst (fst i) :: wslots (Some g)) <-> In x (wslots (Some g')))
  /\ length (wslots (Some g')) = length (map fst (dblk dblocks d) ++ fst (fst o) :: fst (fst i) :: wslots (Some g)).
Proof.
  intros g i inb o outb d E Zz Hw g3 g'. unfold g', g3.
  rewrite !(wslots_eq dblocks iblocks).
  cbn [g_self g_size g_in g_out g_path g_msg g_strm s_z b_ptr set_size set_in set_out set_z set_strm set_xnext set_nout
       set_aout set_x g_x].
  rewrite E, Zz. replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hw).
  cbn [Z.eqb oblk zblk map app].
  split.
  - intros x. rewrite !in_app_iff. cbn [In]. rewrite !in_app_iff. cbn [In]. tauto.
  - rewrite !length_app. cbn [length]. rewrite !length_app. cbn [length]. lia.
Qed.

(** gz_init (nothing allocated yet): [in], [out] and the deflate state from the warm heap; the control fields are
    [u_init]'s. *)
Lemma a_init_w : forall g : G, g_size g = 0 -> wfresh g -> zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_init gops g)
    (fun p => (alpha (fst p), snd p) = u_init dvalid (alpha g) /\ ag g (fst p)).   (* zlib 1.4: + [again] *)
Proof.
  intros g E Hfr Hp. destruct (Hfr E) as [Hdo Hwant]. unfold gz_init. gzr.
  unfold MUniqW.hspec. apply ospecP_pointwise. intros s0 mo0 ((Wm & N) & Hok & Hz).
  pose proof (Hz E) as Zz. cbn [zok] in Zz.
  pose proof (wslots_init_len g E Zz) as L3.
  set (S := wslots (Some g)) in *.
  eapply ospecP_bind.
  { eapply ospecP_pre; [apply (u_malloc_w_all ns S s0 (g_want g * 2) Wm); [unfold WARM_L; lia| unfold WARM_N; lia]|].
    intros s mo [-> _]. reflexivity. }
  intros pin. apply ospecP_pointwise. intros s1 mo1 (i & -> & Ni & W1). cbv beta iota.
  eapply ospecP_bind; [eapply ospecP_pre; [apply ok_fresh_s| intros s mo [-> _]; reflexivity]|]. intros inb. cbv zeta.
  cbn [g_direct set_in]. unfold u_init. cbn [c_direct c_level c_strategy alpha].
  destruct (Z.eqb_spec (g_direct g) 0) as [Hd|Hd].
  - (* compressing: [out] and the deflate state *)
    cbn [g_want g_level g_strategy set_in set_out].
    eapply ospecP_bind.
    { apply (u_malloc_w_all ns (fst (fst i) :: S) s1 (g_want g) W1); [cbn [length]; unfold WARM_L; lia| unfold WARM_N; lia]. }
    intros pout. apply ospecP_pointwise. intros s2 mo2 (o & -> & No & W2). cbv beta iota.
    eapply ospecP_bind; [eapply ospecP_pre; [apply ok_fresh_s| intros s mo [-> _]; reflexivity]|]. intros outb. cbv zeta.
    assert (N2 : List.NoDup (fst (fst o) :: fst (fst i) :: S)) by (constructor; [exact No| constructor; [exact Ni| exact N]]).
    eapply ospecP_bind; [apply (U_DINIT_W (g_level g) (g_strategy g) (fst (fst o) :: fst (fst i) :: S) s2 W2 N2);
                        cbn [length]; lia|].
    intros [d|e]; apply ospecP_pointwise; intros s3 mo3 H3; cbv beta iota.
    + (* deflateInit2 succeeded *)
      destruct H3 as (Hv & N3 & W3).
      apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd]. rewrite Hv. cbn [andb negb].
      split; [split; [reflexivity| ag_tac]|].
      destruct (wslots_init_def g i inb o outb d E Zz ltac:(lia)) as [Mem Len].
      split; [exact (wh_of dblocks iblocks _ _ s3 W3 N3 Mem Len)|].
      split; [exact Hok|]. cbn [zok]. intros E'. exfalso. cbn in E'. lia.
    + (* deflateInit2 refused: [out] and [in] freed, Z_MEM_ERROR *)
      destruct H3 as (Hv & W3).
      eapply ospecP_bind.
      { eapply ospecP_pre; [apply (ok_free_w ns (fst (fst o) :: fst (fst i) :: S) s3 o W3); left; reflexivity|].
        intros s mo [-> _]. reflexivity. }
      intros u1. apply ospecP_pointwise. intros s4 mo4 (W4 & _ & _).
      rewrite (remove_head_notin _ _ No) in W4.
      eapply ospecP_bind.
      { eapply ospecP_pre; [apply (ok_free_w ns (fst (fst i) :: S) s4 i W4); left; reflexivity|].
        intros s mo [-> _]. reflexivity. }
      intros u2. apply ospecP_pointwise. intros s5 mo5 (W5 & _ & _).
      rewrite (remove_head_notin _ _ Ni) in W5.
      set (g2 := set_out (mkBuf (Some o) outb) (set_in (mkBuf (Some i) inb) g)).
      assert (EW2 : wslots (Some g2) = S).
      { unfold S, g2. rewrite !(wslots_eq dblocks iblocks).
        cbn [g_self g_size g_in g_out g_path g_msg g_strm set_out set_in]. rewrite E. reflexivity. }
      assert (HW2 : hw (Some g2) s5).
      { split; [unfold MUniqA.wh; rewrite EW2; split; [exact W5| exact N]|]. split; [exact Hok|]. intros _. exact Zz. }
      eapply ospecP_pre with (P := fun s _ => hw (Some g2) s); [| intros s mo [-> _]; exact HW2].
      eapply ospecP_bind.
      { exact (ok_error_hla (Some g2) g2 Z_MEM_ERROR (Some msg_out_of_memory) (hle_refl _)
                 (fun m Em => ltac:(injection Em as <-; apply msg_fits; [exact Hp| reflexivity]))). }
      intros g'. apply ospecP_ret. intros s mo [[[A' _] Ag'] HW']. cbn [fst snd]. split; [| exact HW'].
      split; [rewrite Hv; cbn [andb negb]; rewrite A'; reflexivity|]. intros H0. rewrite Ag'. exact H0.
  - (* direct: [in] only *)
    apply ospecP_ret. intros s mo ->. cbn [fst snd andb].
    split; [split; [reflexivity| ag_tac]|].
    destruct (wslots_init_dir g i inb E Zz (Hdo Hd) ltac:(lia)) as [Mem Len].
    split; [apply (wh_of dblocks iblocks _ _ s1 W1); [constructor; [exact Ni| exact N]| exact Mem| exact Len]|].
    split; [exact Hok|]. cbn [zok]. intros E'. exfalso. cbn in E'. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_comp, gz_zero and gz_write's loops in the thread                       *)
(* ------------------------------------------------------------------------- *)

(** A new deflate state with the old one's blocks keeps the handle's blocks. *)
Lemma hle_set_z : forall (g : G) d d', s_z (g_strm g) = ZDef d -> dblk dblocks d' = dblk dblocks d ->
  hle (Some g) (Some (set_z (ZDef d') g)).
Proof.
  intros g d d' Ez Ed. apply hle_of_same.
  - repeat split. cbn [set_z set_strm g_strm s_z zblk]. rewrite Ez. exact Ed.
  - intros H. exact H.
  - intros H Hs. rewrite Ez in H. discriminate (H Hs).
Qed.

(* each write-out clears [again] (a failed one sets it and fails), deflate and the
   direct path read their input through in_read, gz_comp's pending reset waits only at an empty input with no flush,
   gz_zero's loop compresses the skip's zeros, and the write loops answer [None] on success; every post also says
   [again] stays 0 along a path that does not fail ([ag]). *)
Lemma w_wloop : forall n (g : G), zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_wloop gops n g)
    (fun p => snd p <> -1 -> alpha (fst p) = alpha g /\ ag g (fst p)).
Proof.
  induction n as [|n IH]; intros g Hp; cbn [gz_wloop]; gzr; [apply hspec_unr|].
  cbv zeta. destruct (x_next (g_x g) <? s_nout (g_strm g)).
  - eapply (hspec_bind (fun _ => Some g)); [apply ok_write_h|]. intros [writ|e] _.
    + apply (hspec_hle _ (Some g) (Some (set_xnext (x_next (g_x g) + writ) (set_again 0 g)))); [hle_tac|].
      eapply hspec_mono; [exact (IH (set_xnext (x_next (g_x g) + writ) (set_again 0 g)) Hp)|].
      intros p H Hn. destruct (H Hn) as [Ha Hg]. split; [rewrite Ha; reflexivity| intros _; exact (Hg eq_refl)].
    + eapply (hspec_bind (fun g' => Some g'));
        [apply ok_error_hl; [hle_tac| intros m Em; injection Em as <-; exact (msg_fits g _ Hp (STRERR e))]|].
      intros g' _. apply hspec_ret; [intros Hn; exfalso; exact (Hn eq_refl)| apply hle_refl].
  - apply hspec_ret; [intros _; split; [reflexivity| apply ag_refl]| apply hle_refl].
Qed.

Lemma w_direct_loop : forall n (g : G), zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_direct_loop gops n g)
    (fun p => snd p <> -1 -> alpha (fst p) = alpha g /\ ag g (fst p)).
Proof.
  induction n as [|n IH]; intros g Hp; cbn [gz_direct_loop]; gzr; [apply hspec_unr|].
  cbv zeta. destruct (s_ain (g_strm g) =? 0).
  - apply hspec_ret; [intros _; split; [reflexivity| apply ag_refl]| apply hle_refl].
  - apply hs_in_read. intros bs. gzr.
    eapply (hspec_bind (fun _ => Some g)); [apply ok_write_h|]. intros [writ|e] _.
    + apply (hspec_hle _ (Some g) (Some (in_advance writ (set_again 0 g)))); [hle_tac|].
      eapply hspec_mono; [exact (IH (in_advance writ (set_again 0 g)) Hp)|].
      intros p H Hn. destruct (H Hn) as [Ha Hg]. split; [rewrite Ha; reflexivity| intros _; exact (Hg eq_refl)].
    + eapply (hspec_bind (fun g' => Some g'));
        [apply ok_error_hl; [hle_tac| intros m Em; injection Em as <-; exact (msg_fits g _ Hp (STRERR e))]|].
      intros g' _. apply hspec_ret; [intros Hn; exfalso; exact (Hn eq_refl)| apply hle_refl].
Qed.

Lemma w_dloop : forall n (g : G) flush prev, zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_dloop gops gfuel n g flush prev)
    (fun p => snd p <> -1 -> alpha (fst p) = alpha g /\ ag g (fst p)).
Proof.
  induction n as [|n IH]; intros g flush prev Hp; cbn [gz_dloop]; gzr; [apply hspec_unr|].
  cbv zeta.
  eapply (hspec_bind (fun p => Some (fst p)))
    with (F1 := fun p => snd p <> -1 -> alpha (fst p) = alpha g /\ ag g (fst p)).
  { destruct ((s_aout (g_strm g) =? 0)
              || negb (flush =? Z_NO_FLUSH) && (negb (flush =? Z_FINISH) || (prev =? Z_STREAM_END))).
    - eapply (hspec_bind (fun p => Some (fst p))); [exact (w_wloop gfuel g Hp)|].
      intros [g1 r1] H1. cbn [fst snd] in H1.
      destruct (Z.eqb_spec r1 (-1)) as [E|E].
      + apply hspec_ret; [intros Hn; exfalso; exact (Hn eq_refl)| apply hle_refl].
      + destruct (H1 E) as [H1a G1]. destruct (s_aout (g_strm g1) =? 0).
        * apply hspec_ret; [intros _; cbn [fst]; split; [rewrite <- H1a; reflexivity| exact G1]| hle_tac].
        * apply hspec_ret; [intros _; exact (conj H1a G1)| apply hle_refl].
    - apply hspec_ret; [intros _; split; [reflexivity| apply ag_refl]| apply hle_refl]. }
  intros [g2 r2] H2. cbn [fst snd] in H2.
  destruct (Z.eqb_spec r2 (-1)) as [E|E].
  - apply hspec_ret; [intros Hn; exfalso; exact (Hn eq_refl)| apply hle_refl].
  - destruct (H2 E) as [H2a G2].
    assert (Hp2 : zlen (snd (g_path g2)) < 32)
      by (change (zlen (snd (g_path g2))) with (c_plen (alpha g2)); rewrite H2a; exact Hp).
    destruct (s_z (g_strm g2)) as [|d|i] eqn:Ez; [apply hspec_unr| |apply hspec_unr].
    apply hs_in_read. intros inb. cbv zeta.
    destruct (d_deflate d inb (s_aout (g_strm g2)) flush) as [[[d' used] outb] rc] eqn:Ed.
    cbv beta iota zeta.
    assert (Ed' : dblk dblocks d' = dblk dblocks d).
    { pose proof (DDEF_BLK d inb (s_aout (g_strm g2)) flush) as K. rewrite Ed in K. exact K. }
    set (g3 := out_put outb (in_advance used (set_z (ZDef d') g2))).
    assert (L3 : hle (Some g2) (Some g3)).
    { apply (hle_trans _ (Some (set_z (ZDef d') g2))); [exact (hle_set_z g2 d d' Ez Ed')|]. unfold g3. hle_tac. }
    destruct (rc =? Z_STREAM_ERROR).
    + eapply (hspec_bind (fun g' => Some g'));
        [apply ok_error_hl; [exact L3| intros m Em; injection Em as <-; apply msg_fits; [exact Hp2| vm_compute; reflexivity]]|].
      intros g' _. apply hspec_ret; [intros Hn; exfalso; exact (Hn eq_refl)| apply hle_refl].
    + destruct (s_aout (g_strm g2) - s_aout (g_strm g3) =? 0).
      * apply hspec_ret; [intros _; cbn [fst]; split; [rewrite <- H2a; reflexivity| exact G2]| exact L3].
      * apply (hspec_hle _ (Some g2) (Some g3) _ _ L3). eapply hspec_mono; [exact (IH g3 flush rc Hp2)|].
        intros p H Hn. destruct (H Hn) as [Ha Hg]. split; [rewrite Ha, <- H2a; reflexivity|].
        intros H0. exact (Hg (G2 H0)).
Qed.

(** gz_comp past gz_init (size not 0). *)
Lemma w_comp_nz : forall (g : G) flush, g_size g <> 0 -> zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_comp gops gfuel g flush)
    (fun p => snd p <> -1 -> alpha (fst p) = alpha g /\ ag g (fst p)).
Proof.
  intros g flush Hs Hp. unfold gz_comp. rewrite (proj2 (Z.eqb_neq _ _) Hs). gzr.
  eapply (hspec_bind (fun p => Some (fst p))) with (F1 := fun p => p = (g, 0));
    [apply hspec_ret; [reflexivity| apply hle_refl]|].
  intros p ->. cbv beta iota. change (0 =? -1) with false. cbv iota.
  destruct (negb (g_direct g =? 0)); [exact (w_direct_loop gfuel g Hp)|].
  eapply (hspec_bind (fun p => Some (fst p)))
    with (F1 := fun p => alpha (fst p) = alpha g /\ g_again (fst p) = g_again g).
  { destruct (negb (g_reset g =? 0)).
    - (* zlib 1.4 (O2): a pending reset waits only at an empty input with no flush *)
      destruct ((s_ain (g_strm g) =? 0) && (flush =? Z_NO_FLUSH)); [apply hspec_ret; [split; reflexivity| apply hle_refl]|].
      destruct (s_z (g_strm g)) as [|d|i] eqn:Ez; [apply hspec_unr| |apply hspec_unr].
      apply hspec_ret; [split; reflexivity|].
      apply (hle_trans _ (Some (set_z (ZDef (d_reset d)) g))); [exact (hle_set_z g d (d_reset d) Ez (DRES_BLK d))|].
      hle_tac.
    - apply hspec_ret; [split; reflexivity| apply hle_refl]. }
  intros [g1 stop] [H1 G1]. cbn [fst] in H1, G1. destruct stop.
  - apply hspec_ret; [intros _; split; [exact H1| intros H0; rewrite G1; exact H0]| apply hle_refl].
  - assert (Hp1 : zlen (snd (g_path g1)) < 32)
      by (change (zlen (snd (g_path g1))) with (c_plen (alpha g1)); rewrite H1; exact Hp).
    eapply (hspec_bind (fun p => Some (fst p))); [exact (w_dloop gfuel g1 flush Z_OK Hp1)|].
    intros [g2 r2] H2. cbn [fst snd] in H2.
    destruct (Z.eqb_spec r2 (-1)) as [E|E].
    + apply hspec_ret; [intros Hn; exfalso; exact (Hn eq_refl)| apply hle_refl].
    + destruct (H2 E) as [H2a G2]. apply hspec_ret.
      * intros _. cbn [fst]. split.
        -- rewrite <- H1, <- H2a. destruct (flush =? Z_FINISH); reflexivity.
        -- intros H0. assert (Hg2 : g_again g2 = 0) by (apply G2; rewrite G1; exact H0).
           destruct (flush =? Z_FINISH); exact Hg2.
      * destruct (flush =? Z_FINISH); hle_tac.
Qed.

(** gz_zero's loop (size not 0): on success the control fields are [g]'s but for x.pos and the skip (with its ghost
    seek), which are the result's (MWZero's [zero_post] pins them). *)
Lemma w_zero_loop : forall n (g : G) first, g_size g <> 0 -> zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_zero_loop gops gfuel n g first)
    (fun p => snd p <> -1 -> alpha (fst p) = cs_skip14 (g_skip (fst p)) (cs_pos (x_pos (g_x (fst p))) (alpha g))
                             /\ ag g (fst p)).
Proof.
  induction n as [|n IH]; intros g first Hs Hp; cbn [gz_zero_loop]; gzr; [apply hspec_unr|].
  cbv zeta.
  set (k := if g_size g >? g_skip g then g_skip g else g_size g).
  set (g1 := if first then set_inb (lput (b_data (g_in g)) 0 (zrep k 0)) g else g).
  assert (Ha1 : alpha g1 = alpha g) by (unfold g1; destruct first; reflexivity).
  assert (Ga1 : g_again g1 = g_again g) by (unfold g1; destruct first; reflexivity).
  set (g2 := set_src (SrcIn 0) (set_ain k g1)).
  assert (Hs2 : g_size g2 <> 0) by (unfold g2, g1; destruct first; exact Hs).
  assert (Hp2 : zlen (snd (g_path g2)) < 32) by (unfold g2, g1; destruct first; exact Hp).
  assert (L2 : hle (Some g) (Some g2)) by (unfold g2, g1; destruct first; hle_tac).
  apply (hspec_hle _ (Some g) (Some g2) _ _ L2).
  eapply (hspec_bind (fun p => Some (fst p))); [exact (w_comp_nz g2 Z_NO_FLUSH Hs2 Hp2)|].
  intros [g3 r3] H3. cbn [fst snd] in H3.
  destruct (Z.eqb_spec r3 (-1)) as [E|E].
  - apply hspec_ret; [intros Hn; exfalso; exact (Hn eq_refl)| hle_tac].
  - destruct (H3 E) as [H3a G3].
    assert (Ea3 : alpha g3 = alpha g) by (rewrite H3a; change (alpha g2) with (alpha g1); exact Ha1).
    assert (Ag3 : ag g g3) by (intros H0; apply G3; change (g_again g1 = 0); rewrite Ga1; exact H0).
    match goal with |- context [gz_zero_loop _ _ n ?h false] => set (g4 := h) end.
    assert (Ea4 : alpha g4 = cs_skip14 (g_skip g4) (cs_pos (x_pos (g_x g4)) (alpha g))).
    { unfold g4. rewrite alpha_sp, Ea3. reflexivity. }
    assert (Ag4 : ag g g4) by exact Ag3.
    assert (L4 : hle (Some g3) (Some g4)) by (unfold g4; hle_tac).
    destruct (g_skip g4 =? 0).
    + apply hspec_ret; [intros _; cbn [fst]; exact (conj Ea4 Ag4)| exact L4].
    + assert (Hs4 : g_size g4 <> 0) by (change (g_size g4) with (c_size (alpha g4)); rewrite Ea4; exact Hs).
      assert (Hp4 : zlen (snd (g_path g4)) < 32)
        by (change (zlen (snd (g_path g4))) with (c_plen (alpha g4)); rewrite Ea4; exact Hp).
      apply (hspec_hle _ (Some g3) (Some g4) _ _ L4).
      eapply hspec_mono; [exact (IH g4 false Hs4 Hp4)|]. intros p H Hn. destruct (H Hn) as [Ha Hg].
      split; [rewrite Ha, Ea4; apply cs_sp_absorb| exact (ag_trans _ _ _ Ag4 Hg)].
Qed.

(** gz_write's loops (size not 0): x.pos moves by [len] unless one fails. *)
Lemma w_wbuf_loop : forall n (g : G) buf len, g_size g <> 0 -> zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_wbuf_loop gops gfuel n g buf len)
    (fun p => snd p = None -> alpha (fst p) = cs_pos (c_pos (alpha g) + len) (alpha g) /\ ag g (fst p)).
Proof.
  induction n as [|n IH]; intros g buf len Hs Hp; cbn [gz_wbuf_loop]; gzr; [apply hspec_unr|].
  cbv zeta.
  set (g1 := if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g).
  assert (Ha1 : alpha g1 = alpha g) by (unfold g1; destruct (s_ain (g_strm g) =? 0); reflexivity).
  assert (Ga1 : g_again g1 = g_again g) by (unfold g1; destruct (s_ain (g_strm g) =? 0); reflexivity).
  assert (Hs1 : g_size g1 = g_size g) by (unfold g1; destruct (s_ain (g_strm g) =? 0); reflexivity).
  assert (Hp1 : g_path g1 = g_path g) by (unfold g1; destruct (s_ain (g_strm g) =? 0); reflexivity).
  assert (L1 : hle (Some g) (Some g1)) by (unfold g1; destruct (s_ain (g_strm g) =? 0); hle_tac).
  set (copy := Z.min (g_size g1 - (in_off g1 + s_ain (g_strm g1))) len).
  set (g2 := set_pos (x_pos (g_x g1) + copy)
               (set_ain (s_ain (g_strm g1) + copy)
                  (set_inb (lput (b_data (g_in g1)) (in_off g1 + s_ain (g_strm g1)) (lsub buf 0 copy)) g1))).
  assert (Ea2 : alpha g2 = cs_pos (c_pos (alpha g) + copy) (alpha g)).
  { change (alpha g2) with (cs_pos (x_pos (g_x g1) + copy) (alpha g1)).
    change (x_pos (g_x g1)) with (c_pos (alpha g1)). rewrite Ha1. reflexivity. }
  assert (Ag2 : ag g g2) by (intros H0; change (g_again g1 = 0); rewrite Ga1; exact H0).
  assert (Hs2 : g_size g2 <> 0) by (change (g_size g2) with (g_size g1); rewrite Hs1; exact Hs).
  assert (Hp2 : zlen (snd (g_path g2)) < 32) by (change (g_path g2) with (g_path g1); rewrite Hp1; exact Hp).
  assert (L2 : hle (Some g) (Some g2)) by (apply (hle_trans _ (Some g1)); [exact L1| unfold g2; hle_tac]).
  apply (hspec_hle _ (Some g) (Some g2) _ _ L2).
  destruct (Z.eqb_spec (len - copy) 0) as [El|El].
  - apply hspec_ret; [| apply hle_refl]. intros _. cbn [fst]. split; [rewrite Ea2; f_equal; lia| exact Ag2].
  - eapply (hspec_bind (fun p => Some (fst p))); [exact (w_comp_nz g2 Z_NO_FLUSH Hs2 Hp2)|].
    intros [g3 r3] H3. cbn [fst snd] in H3.
    destruct (Z.eqb_spec r3 (-1)) as [E|E].
    + apply hspec_ret; [intros Hn; discriminate Hn| apply hle_refl].
    + destruct (H3 E) as [H3a G3]. rewrite Ea2 in H3a.
      assert (Hs3 : g_size g3 <> 0) by (change (g_size g3) with (c_size (alpha g3)); rewrite H3a; exact Hs).
      assert (Hp3 : zlen (snd (g_path g3)) < 32)
        by (change (zlen (snd (g_path g3))) with (c_plen (alpha g3)); rewrite H3a; exact Hp).
      eapply hspec_mono; [exact (IH g3 (skipn (Z.to_nat copy) buf) (len - copy) Hs3 Hp3)|].
      intros p H Hf. destruct (H Hf) as [Ha Hg]. split.
      * rewrite Ha, H3a, cs_pos_pos. f_equal. unfold cs_pos. cbn [c_pos]. lia.
      * exact (ag_trans _ _ _ (ag_trans _ _ _ Ag2 G3) Hg).
Qed.

Lemma w_wdir_loop : forall n (g : G) len, g_size g <> 0 -> zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_wdir_loop gops gfuel n g len)
    (fun p => snd p = None -> alpha (fst p) = cs_pos (c_pos (alpha g) + len) (alpha g) /\ ag g (fst p)).
Proof.
  induction n as [|n IH]; intros g len Hs Hp; cbn [gz_wdir_loop]; gzr; [apply hspec_unr|].
  cbv zeta.
  set (k := Z.min len UINT_MAX).
  assert (L1 : hle (Some g) (Some (set_ain k g))) by hle_tac.
  apply (hspec_hle _ (Some g) (Some (set_ain k g)) _ _ L1).
  eapply (hspec_bind (fun p => Some (fst p))); [exact (w_comp_nz (set_ain k g) Z_NO_FLUSH Hs Hp)|].
  intros [g2 r2] H2. cbn [fst snd] in H2.
  destruct (Z.eqb_spec r2 (-1)) as [E|E].
  - apply hspec_ret; [intros Hn; discriminate Hn| hle_tac].
  - (* zlib 1.4: x.pos moves by what gz_comp consumed *)
    destruct (H2 E) as [H2a G2]. change (alpha (set_ain k g)) with (alpha g) in H2a.
    assert (Ep2 : x_pos (g_x g2) = c_pos (alpha g))
      by (change (x_pos (g_x g2)) with (c_pos (alpha g2)); rewrite H2a; reflexivity).
    match goal with |- context [if len - ?kk =? 0 then _ else _] => set (k' := kk) end.
    assert (Ea3 : alpha (set_pos (x_pos (g_x g2) + k') g2) = cs_pos (c_pos (alpha g) + k') (alpha g))
      by (rewrite alpha_p, H2a, Ep2; reflexivity).
    assert (Ag3 : ag g (set_pos (x_pos (g_x g2) + k') g2)) by exact G2.
    assert (L3 : hle (Some g2) (Some (set_pos (x_pos (g_x g2) + k') g2))) by hle_tac.
    destruct (Z.eqb_spec (len - k') 0) as [El|El].
    + apply hspec_ret; [| exact L3]. intros _. cbn [fst]. split; [rewrite Ea3; f_equal; lia| exact Ag3].
    + assert (Hs3 : g_size (set_pos (x_pos (g_x g2) + k') g2) <> 0)
        by (change (g_size (set_pos (x_pos (g_x g2) + k') g2)) with (c_size (alpha (set_pos (x_pos (g_x g2) + k') g2)));
            rewrite Ea3; exact Hs).
      assert (Hp3 : zlen (snd (g_path (set_pos (x_pos (g_x g2) + k') g2))) < 32)
        by (change (zlen (snd (g_path (set_pos (x_pos (g_x g2) + k') g2))))
              with (c_plen (alpha (set_pos (x_pos (g_x g2) + k') g2))); rewrite Ea3; exact Hp).
      apply (hspec_hle _ (Some g2) _ _ _ L3).
      eapply hspec_mono; [exact (IH _ (len - k') Hs3 Hp3)|].
      intros p H Hf. destruct (H Hf) as [Ha Hg]. split.
      * rewrite Ha, Ea3, cs_pos_pos. f_equal. unfold cs_pos. cbn [c_pos]. lia.
      * exact (ag_trans _ _ _ Ag3 Hg).
Qed.

(* ------------------------------------------------------------------------- *)
(* With the D facts: past gz_init nothing fails                              *)
(* ------------------------------------------------------------------------- *)

Hypothesis NS : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep n mo rsp mo' evs.

Local Notation hblk := (MHandle.hblk dblocks iblocks).
Variable dsinv : DS -> Prop.
Variable dlive : DS -> bool.
Variable dbud : DS -> Z.
Variable DK : Z.
Hypothesis DK_pos : 1 <= DK.
Variable FK : Z.
Hypothesis FK_rng : 0 <= FK <= 5.
Hypothesis HDEF : forall d inb ao fl,
  dsinv d -> (dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> defl_post dblocks dsinv dlive dbud DK FK d inb ao fl (d_deflate d inb ao fl).
Hypothesis HQUIET : forall d inb ao fl,
  dsinv d -> (dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> (fl = 1 \/ fl = 2 \/ fl = 3) ->
  let '(d1, used, outb, rc) := d_deflate d inb ao fl in 0 < zlen outb < ao -> quiet d_deflate d1 fl.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Variable HB0 : Z.
Variable DW : Z.
Hypothesis HB0_nn : 0 <= HB0.
Hypothesis DW_ge : 3 * (HB0 + DK) <= DW.
Hypothesis HRESET : forall d, dsinv d ->
  dsinv (d_reset d) /\ dlive (d_reset d) = true /\ 0 <= dbud (d_reset d) <= HB0
  /\ dblk dblocks (d_reset d) = dblk dblocks d.
Hypothesis DINIT : forall X lv st (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g X s mo /\ R s) (d_init2 lv st)
  (fun r s mo => (match r with
                  | inl d => own_g (dblk dblocks d ++ X) s mo /\ (dsinv d /\ dlive d = true /\ 0 <= dbud d <= HB0)
                  | inr _ => own_g X s mo
                  end) /\ R s).

Local Notation obound := (obound dbud HB0 DW).
Local Notation wc_ok := (wc_ok dsinv dlive dbud).
Local Notation comp_post := (comp_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation init_post := (init_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation zero_post := (zero_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation seek_post := (seek_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation write_post := (write_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation mw_init_step :=
  (mw_init_step dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                i_reset i_end gfuel dsinv dlive dbud HB0 DW DINIT).
Local Notation mw_gz_comp :=
  (mw_gz_comp dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
              i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge HRESET DINIT).
Local Notation mw_zero_loop :=
  (mw_zero_loop dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
                HRESET DINIT).
Local Notation mw_gz_zero :=
  (mw_gz_zero dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
              i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
              HRESET DINIT).
Local Notation mw_seek_pending :=
  (mw_seek_pending dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                   i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
                   HRESET DINIT).
(* MWApi's seek with the source kept ([wsrc], for 1.4's [seek_wa]) and gz_vacate (gzprintf) *)
Local Notation mw_seek_pending_s :=
  (mw_seek_pending_s dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                     i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
                     HRESET DINIT).
Local Notation mw_vacate :=
  (mw_vacate dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
             i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
             HRESET DINIT).
Local Notation mw_gz_write :=
  (mw_gz_write dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
               i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
               HRESET DINIT).
Local Notation mw_wbuf_loop :=
  (mw_wbuf_loop dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
                HRESET DINIT).
Local Notation mw_wdir :=
  (mw_wdir dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
           i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
           HRESET DINIT).

(** The D precondition with the warm heap at the handle. *)
Local Notation DPREW g s0 Y := (fun s mo => (s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) /\ hw (Some g) s)
  (only parsing).

Lemma os_mspec {A} (P : GSt -> Model -> Prop) (m : M GSt A) (Q : A -> GSt -> Model -> Prop) :
  mspec P m Q -> ospec ns P m Q.
Proof. intros H. eapply ospec_of_mspec; [exact NS| exact H]. Qed.

(** A fact from a precondition and a characterization in the thread hold together. *)
Lemma os_h_conj {A} (P : GSt -> Model -> Prop) (f : option G) (m : M GSt A) (Q : A -> GSt -> Model -> Prop)
    (HD : A -> option G) (F : A -> Prop) :
  ospec ns P m Q -> hspec HD f m F ->
  ospecP ns (fun s mo => P s mo /\ hw f s) m (fun r s mo => (Q r s mo /\ F r) /\ hw (HD r) s).
Proof.
  intros H1 H2. eapply ospecP_post.
  - apply ospecP_conj_r; [eapply ospec_pre; [exact H1| intros s mo [HP _]; exact HP]|].
    eapply ospecP_pre; [exact H2| intros s mo [_ HW]; exact HW].
  - intros r s mo [HQ [HF HW]]. exact (conj (conj HQ HF) HW).
Qed.

(** A D fact beside a fact that also needs the warm heap (the progress is the second fact's). *)
Lemma os_join {A} (P H : GSt -> Model -> Prop) (m : M GSt A) (Q R S : A -> GSt -> Model -> Prop) :
  ospec ns P m Q -> ospecP ns (fun s mo => P s mo /\ H s mo) m (fun r s mo => R r s mo /\ S r s mo) ->
  ospecP ns (fun s mo => P s mo /\ H s mo) m (fun r s mo => (Q r s mo /\ R r s mo) /\ S r s mo).
Proof.
  intros H1 H2. eapply ospecP_post.
  - apply ospecP_conj_r; [eapply ospec_pre; [exact H1| intros s mo [HP _]; exact HP]| exact H2].
  - intros r s mo [HQ [HR HS]]. exact (conj (conj HQ HR) HS).
Qed.

Lemma wc_path : forall g : G, wc_ok g -> zlen (snd (g_path g)) < 32.
Proof.
  intros g (_ & Hok & _).
  destruct Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O25 & ?Hag).
  exact O25.
Qed.

Lemma wc_fresh : forall g : G, wc_ok g -> wfresh g.
Proof.
  intros g (_ & Hok & Hfr & _) _. destruct Hok as (_ & _ & _ & _ & _ & _ & O7 & _).
  split; [intros Hd; exact (proj1 (proj2 Hfr Hd))| exact O7].
Qed.

(** A write handle's facts give the thread's [msg_ok] and [zok]. *)
Lemma hw_of_wc : forall (g : G) s, wc_ok g -> wh (Some g) s -> hw (Some g) s.
Proof.
  intros g s (_ & _ & Hfr & Hmsg & _) Wh. split; [exact Wh|]. split; [exact Hmsg|].
  intros E. exact (proj2 (proj1 Hfr E)).
Qed.

(** The init step: [init_post], [u_init0]'s result and control fields, and the warm heap at its handle. *)
Lemma cw_init_step_w : forall Y (g : G) s0, wc_ok g -> wr_roomb s0 (g_fd g) 0 = true ->
  ospecP ns (DPREW g s0 Y) (if g_size g =? 0 then gz_init gops g else gret gops (g, 0))
    (fun p s mo => (init_post Y g s0 p s mo /\ ((alpha (fst p), snd p) = u_init0 dvalid (alpha g) /\ ag g (fst p)))
                   /\ hw (Some (fst p)) s).
Proof.
  intros Y g s0 Hw H0. apply os_h_conj; [exact (os_mspec _ _ _ (mw_init_step Y g s0 Hw H0))|].
  unfold u_init0. change (c_size (alpha g)) with (g_size g).
  destruct (Z.eqb_spec (g_size g) 0) as [E|E].
  - exact (a_init_w g E (wc_fresh g Hw) (wc_path g Hw)).
  - cbn [gret gzops]. apply hspec_ret; [split; [reflexivity| apply ag_refl]| apply hle_refl].
Qed.

(** gz_comp: [comp_post], [u_comp]'s result and control fields, and the warm heap.  zlib 1.4: + a Z_FINISH's reserve
    for the next member ([rsv], MWCompTop). *)
Lemma cw_comp_w : forall Y (g : G) s0 C flush,
  wc_ok g -> 0 <= flush <= Z_BLOCK -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g + 9 * fcost FK flush + rsv HB0 flush <= C ->
  C < WFILE_MAX ->
  ospecP ns (DPREW g s0 Y) (gz_comp gops gfuel g flush)
    (fun r s mo => (comp_post Y g s0 C r s mo /\ ((alpha (fst r), snd r) = u_comp dvalid (alpha g) /\ ag g (fst r)))
                   /\ hw (Some (fst r)) s).
Proof.
  intros Y g s0 C flush Hw Hfl Ha31 H0 HC HW.
  pose proof (os_mspec _ _ _ (mw_gz_comp Y g s0 C flush Hw Hfl Ha31 H0 HC HW)) as D.
  apply os_join; [exact D|]. unfold u_comp.
  destruct (Z.eqb_spec (g_size g) 0) as [Es|Ns].
  2:{ (* past gz_init *)
    eapply ospecP_post; [exact (os_h_conj _ _ _ _ _ _ D (w_comp_nz g flush Ns (wc_path g Hw)))|].
    intros r s mo [[(_ & _ & _ & _ & _ & Hr & _ & Hf & _) Ha] HW']. split; [| exact HW'].
    unfold u_init0. change (c_size (alpha g)) with (g_size g).
    replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ns).
    destruct Hr as [Er|Er]; [|exfalso; exact (Ns (Hf Er))].
    destruct (Ha ltac:(rewrite Er; discriminate)) as [Ea Ga]. rewrite Ea, Er. split; [reflexivity| exact Ga]. }
  (* gz_init first *)
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (fcost_rng FK FK_rng flush) as Hfc.
  unfold gz_comp. cbn [gbind gret gunr gzops].
  eapply ospecP_bind; [exact (cw_init_step_w Y g s0 Hw H0)|].
  intros [g0 r0]. apply ospecP_pointwise.
  intros s1 mo1 [[(Ho1 & Hw0 & Hk0 & Hob0 & H01 & Hl1 & Hr0 & Hs0 & Ha0 & Hsi0 & Hm0) [Hu0 Gu0]] HH0]. cbn [fst snd] in *.
  destruct Hr0 as [Er|Er]; subst r0.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->]. exact (conj (conj Hu0 Gu0) HH0). }
  change (0 =? -1) with false. cbv iota.
  destruct (Hs0 eq_refl) as [Hsz0 Ea0].
  pose proof Hk0 as (_ & _ & Efd0 & _).
  assert (Hfl1 : flen s1 (g_fd g0) + obound g0 + 9 * fcost FK flush + rsv HB0 flush <= C) by (rewrite Efd0; lia).
  pose proof (os_mspec _ _ _ (mw_gz_comp Y g0 s1 C flush Hw0 Hfl ltac:(lia) ltac:(rewrite Efd0; exact H01) Hfl1 HW))
    as D0.
  pose proof (os_h_conj _ _ _ _ _ _ D0 (w_comp_nz g0 flush Hsz0 (wc_path g0 Hw0))) as H.
  unfold gz_comp in H. rewrite (proj2 (Z.eqb_neq _ _) Hsz0) in H. cbn [gbind gret gunr gzops] in H.
  eapply ospecP_conseq; [exact H| intros s mo [-> ->]; split; [split; [reflexivity| exact Ho1]| exact HH0]|].
  intros r s mo [[(_ & _ & _ & _ & _ & Hr & _ & Hf & _) Ha] HW']. split; [| exact HW'].
  destruct Hr as [Er|Er]; [|exfalso; exact (Hsz0 (Hf Er))].
  destruct (Ha ltac:(rewrite Er; discriminate)) as [Ea Ga]. rewrite Ea, Er.
  split; [exact Hu0| exact (ag_trans _ _ _ Gu0 Ga)].
Qed.

(** gz_zero: [zero_post], [u_zero]'s result and control fields, and the warm heap.  zlib 1.4: gz_zero takes no length; it compresses the pending skip's zeros (MWZero's [mw_gz_zero] /
    [mw_zero_loop] at 1.4), and [obound] already counts them. *)
Lemma cw_zero_w : forall Y (g : G) s0 C,
  wc_ok g -> x_pos (g_x g) + g_skip g <= POS_MAX -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  ospecP ns (DPREW g s0 Y) (gz_zero gops gfuel g)
    (fun r s mo => (zero_post Y g s0 C r s mo /\ ((alpha (fst r), snd r) = u_zero dvalid (alpha g) /\ ag g (fst r)))
                   /\ hw (Some (fst r)) s).
Proof.
  intros Y g s0 C Hw Hp Ha31 H0 HC HW.
  apply os_join; [exact (os_mspec _ _ _ (mw_gz_zero Y g s0 C Hw Hp Ha31 H0 HC HW))|].
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  unfold gz_zero, u_zero. cbn [gbind gret gunr gzops].
  eapply ospecP_bind; [exact (cw_init_step_w Y g s0 Hw H0)|].
  intros [g0 r0]. apply ospecP_pointwise.
  intros s1 mo1 [[(Ho1 & Hw0 & Hk0 & Hob0 & H01 & Hl1 & Hr0 & Hs0 & Ha0 & Hsi0 & Hm0) [Hu0 Gu0]] HH0]. cbn [fst snd] in *.
  pose proof Hk0 as (_ & _ & Efd0 & _ & _ & _ & _ & _ & Esk0 & Ese0 & Ep0 & _).
  rewrite <- Hu0.
  destruct Hr0 as [Er|Er]; subst r0.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->].
      split; [split; [reflexivity| exact Gu0]| exact HH0]. }
  change (0 =? -1) with false. cbv iota.
  destruct (Hs0 eq_refl) as [Hsz0 Ea0].
  eapply ospecP_bind with (Q1 := fun p s mo =>
      (snd p = 0 /\ alpha (fst p) = alpha g0 /\ ag g (fst p) /\ own_g (hblk (Some (fst p)) ++ Y) s mo /\ wc_ok (fst p)
       /\ comp_keep g (fst p) /\ g_size (fst p) <> 0 /\ s_ain (g_strm (fst p)) = 0 /\ wr_roomb s (g_fd g) 0 = true
       /\ flen s (g_fd g) + obound (fst p) <= C) /\ hw (Some (fst p)) s).
  { destruct (Z.eqb_spec (s_ain (g_strm g0)) 0) as [Ea|Na].
    - cbn [negb]. apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd]. split; [| exact HH0].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Gu0|]. split; [exact Ho1|]. split; [exact Hw0|].
      split; [exact Hk0|]. split; [exact Hsz0|]. split; [exact Ea|]. split; [exact H01| lia].
    - cbn [negb]. eapply ospecP_conseq.
      { apply (cw_comp_w Y g0 s1 C Z_NO_FLUSH Hw0 ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia) ltac:(lia)).
        - rewrite Efd0. exact H01.
        - rewrite Efd0. change (fcost FK Z_NO_FLUSH) with 0. change (rsv HB0 Z_NO_FLUSH) with 0. lia.
        - exact HW. }
      + intros s mo [-> ->]. split; [split; [reflexivity | exact Ho1]| exact HH0].
      + intros [g1 r1] s mo [[(Ho & Hw1 & Hk1 & H0' & HC' & Hr1 & Ha1 & Hf1 & Hsc1 & Hm1) [Hu1 Gu1]] HH1].
        cbn [fst snd] in *. split; [| exact HH1].
        rewrite Efd0 in H0', HC'.
        unfold u_comp, u_init0 in Hu1. change (c_size (alpha g0)) with (g_size g0) in Hu1.
        rewrite (proj2 (Z.eqb_neq _ _) Hsz0) in Hu1.
        pose proof (f_equal fst Hu1) as Ea1. pose proof (f_equal snd Hu1) as Er1. cbn [fst snd] in Ea1, Er1.
        pose proof Hk1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ep1 & Es1).
        split; [exact Er1|]. split; [exact Ea1|]. split; [exact (ag_trans _ _ _ Gu0 Gu1)|]. split; [exact Ho|].
        split; [exact Hw1|]. split; [exact (comp_keep_trans g g0 g1 Hk0 Hk1)|].
        split; [rewrite (Es1 Hsz0); exact Hsz0|]. split; [exact Ha1|]. split; [exact H0'| exact HC']. }
  intros [g1 r1]. apply ospecP_pointwise.
  intros s2 mo2 [(Er1 & Ea1 & Ga1 & Ho2 & Hw1 & Hk1 & Hsz1 & Ha1 & H02 & HC2) HH1]. cbn [fst snd] in *. subst r1.
  change (0 =? -1) with false. cbv iota.
  pose proof Hk1 as (_ & _ & Efd1 & _ & _ & _ & _ & _ & Esk1 & Ese1 & Ep1 & _).
  pose proof Hw1 as (_ & Hok1 & _).
  pose proof (skp_law g1 Hok1) as Hskp1.
  assert (Hsk1 : x_pos (g_x g1) + g_skip g1 <= POS_MAX) by (rewrite Ep1, Esk1; exact Hp).
  assert (Hxp1 : - POS_MAX <= x_pos (g_x g1)) by (destruct Hok1 as (_ & _ & O3 & _); lia).
  assert (Hfu : g_skip g1 + 8 <= 8 * Z.of_nat gfuel)
    by (pose proof GFUEL as HG; pose proof (skp_nn gfuel g1 Hok1) as Hs; rewrite Hskp1 in Hs; unfold POS_MAX in *; lia).
  eapply ospecP_conseq.
  { exact (os_h_conj _ _ _ _ _ _
             (os_mspec _ _ _ (mw_zero_loop gfuel Y g1 s2 C true Hw1 Hsz1 Ha1 Hsk1 Hfu
                                ltac:(rewrite Efd1; exact H02) ltac:(rewrite Efd1; exact HC2) HW))
             (w_zero_loop gfuel g1 true Hsz1 (wc_path g1 Hw1))). }
  - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH1].
  - intros r s mo [[[Hzp Hr] Ha] HW']. split; [| exact HW']. pose proof Hzp as (_ & _ & _ & _ & _ & _ & _ & Hx & _).
    destruct (Hx Hr) as (Exp & Esk & _).
    destruct (Ha ltac:(rewrite Hr; discriminate)) as [Hal Gal].
    split; [| exact (ag_trans _ _ _ Ga1 Gal)].
    rewrite Hal, Hr, Exp, Esk, Ea1, Hskp1.
    change (x_pos (g_x g1)) with (c_pos (alpha g1)). change (g_skip g1) with (c_skip (alpha g1)). rewrite Ea1.
    reflexivity.
Qed.

(** gz_seek_pending: [seek_post], [u_seekp]'s result and control fields, and the warm heap.  zlib 1.4: it tests the
    skip and calls gz_zero as it stands. *)
Lemma cw_seek_w : forall Y (g : G) s0 C,
  wc_ok g -> x_pos (g_x g) + skp g <= POS_MAX -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  ospecP ns (DPREW g s0 Y) (gz_seek_pending gops gfuel g)
    (fun r s mo => ((seek_post Y g s0 C r s mo /\ (wsrc g -> wsrc (fst r)))
                    /\ ((alpha (fst r), snd r) = u_seekp dvalid (alpha g) /\ ag g (fst r)))
                   /\ hw (Some (fst r)) s).
Proof.
  intros Y g s0 C Hw Hp Ha31 H0 HC HW.
  apply os_join; [exact (os_mspec _ _ _ (mw_seek_pending_s Y g s0 C Hw Hp Ha31 H0 HC HW))|].
  pose proof Hw as (Hm & Hok & _).
  pose proof (skp_law g Hok) as Hsk.
  unfold gz_seek_pending, u_seekp. change (c_skip (alpha g)) with (g_skip g).
  destruct (Z.eqb_spec (g_skip g) 0) as [Es|Ns]; cbn [negb].
  - cbn [gret gzops]. apply ospecP_ret. intros s mo [_ HH]. split; [split; [reflexivity| apply ag_refl]| exact HH].
  - eapply ospecP_post; [apply (cw_zero_w Y g s0 C Hw ltac:(rewrite <- Hsk; exact Hp) Ha31 H0 HC HW)|].
    intros r s mo [[_ Hu] HW']. exact (conj Hu HW').
Qed.

(** gz_write: [write_post], [u_write]'s result and control fields, and the warm heap. *)
Lemma cw_write_w : forall Y (g : G) s0 C buf len,
  wc_ok g -> src_ok g -> room_ok g -> 0 <= len < 2 ^ 31 -> len <= zlen buf ->
  x_pos (g_x g) + skp g + len <= POS_MAX ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g + DW * len <= C -> C < WFILE_MAX ->
  ospecP ns (DPREW g s0 Y) (gz_write gops gfuel g buf len)
    (fun r s mo => (write_post Y g s0 len C r s mo
                    /\ ((alpha (fst r), snd r) = u_write dvalid (alpha g) len /\ ag g (fst r)))
                   /\ hw (Some (fst r)) s).
Proof.
  intros Y g s0 C buf len Hw Hso Hro Hl Hb Hp H0 HC HW.
  apply os_join; [exact (os_mspec _ _ _ (mw_gz_write Y g s0 C buf len Hw Hso Hro Hl Hb Hp H0 HC HW))|].
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g Hok) as Hsk.
  assert (HDW : 1 <= DW) by lia.
  assert (HDl : 0 <= DW * len) by nia.
  assert (Ha31 : s_ain (g_strm g) < 2 ^ 31).
  { destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E]; [lia|].
    assert (Hs : g_size g <> 0) by (intros Z0; exact (E (proj1 (proj1 Hfr Z0)))).
    pose proof (Hro Hs E). pose proof (proj1 Hsr). lia. }
  unfold gz_write, u_write. cbn [gbind gret gunr gzops].
  destruct (Z.eqb_spec len 0) as [El|Nl].
  { apply ospecP_ret. intros s mo [_ HH]. split; [split; [reflexivity| apply ag_refl]| exact HH]. }
  eapply ospecP_bind; [exact (cw_init_step_w Y g s0 Hw H0)|].
  intros [g0 r0]. apply ospecP_pointwise.
  intros s1 mo1 [[(Ho1 & Hw0 & Hk0 & Hob0 & H01 & Hl1 & Hr0 & Hs0 & Ha0 & Hsi0 & Hm0) [Hu0 Gu0]] HH0]. cbn [fst snd] in *.
  pose proof Hk0 as (_ & _ & Efd0 & _ & _ & _ & _ & _ & Esk0 & Ese0 & Ep0 & Esz0).
  assert (Hskp0 : skp g0 = skp g) by (unfold skp; rewrite Esk0, Ese0; reflexivity).
  rewrite <- Hu0.
  destruct Hr0 as [Er|Er]; subst r0.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->].
      split; [split; [reflexivity| exact Gu0]| exact HH0]. }
  change (0 =? -1) with false. cbv iota.
  destruct (Hs0 eq_refl) as [Hsz0 Ea0].
  destruct (room_src_keep g g0 Hfr Hso Hro Hsi0 Ea0 Esz0) as [Hso0 Hro0].
  (* the pending seek *)
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_seek_w Y g0 s1 (C - DW * len) Hw0 ltac:(lia) ltac:(lia)).
      + rewrite Efd0. exact H01.
      + rewrite Efd0. lia.
      + lia.
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho1]| exact HH0]. }
  intros [g1 r1]. apply ospecP_pointwise.
  intros s2 mo2 [[[(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) _] [Hu1 Gu1]] HH1].
  cbn [fst snd] in *.
  pose proof (ag_trans _ _ _ Gu0 Gu1) as G01.
  rewrite Efd0 in H02, HC2, Hm1.
  pose proof Hk1 as (_ & _ & Efd1 & _ & _ & _ & _ & _ & Esz1).
  rewrite Efd0 in Efd1.
  assert (Hsz1 : g_size g1 <> 0) by (rewrite (Esz1 Hsz0); exact Hsz0).
  assert (Hsr1 : src_ok g1 /\ room_ok g1).
  { destruct Hain1 as [E|E]; [split; [intros N; exfalso; exact (N E) | intros _ N; exfalso; exact (N E)]|].
    rewrite E. exact (conj Hso0 Hro0). }
  pose proof (skp_nn gfuel g1 (proj1 (proj2 Hw1))) as Hsk1.
  rewrite <- Hu1.
  destruct Hr1 as [Er1|Er1]; subst r1.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->].
      split; [split; [reflexivity| exact G01]| exact HH1]. }
  change (0 =? -1) with false. cbv iota.
  destruct (Z.ltb_spec len (g_size g1)) as [Hlt|Hge].
  - (* small: into [in] *)
    eapply ospecP_bind.
    { eapply ospecP_pre.
      - apply os_h_conj.
        + apply os_mspec.
          apply (mw_wbuf_loop gfuel Y g1 s2 C buf len Hw1 Hsz1 (proj1 Hsr1) (proj2 Hsr1) ltac:(lia) ltac:(lia)).
          * assert (0 <= (if s_ain (g_strm g1) =? 0 then 0 else 1) <= 1)
              by (destruct (s_ain (g_strm g1) =? 0); cbv iota; lia).
            lia.
          * rewrite Efd1. exact H02.
          * rewrite Efd1. lia.
          * exact HW.
        + exact (w_wbuf_loop gfuel g1 buf len Hsz1 (wc_path g1 Hw1)).
      - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH1]. }
    intros [g2 f2]. apply ospecP_pointwise.
    intros s3 mo3 [[(Ho3 & Hw2 & Hk2 & H03 & HC3 & Ef & _) Ha2] HH2]. cbn [fst snd] in *. subst f2.
    cbv iota. apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd]. split; [| exact HH2].
    destruct (Ha2 eq_refl) as [Ha2a G2]. split; [rewrite Ha2a; reflexivity| exact (ag_trans _ _ _ G01 G2)].
  - (* large: the pending input, then straight from the caller's buffer *)
    eapply ospecP_bind with (Q1 := fun p s mo =>
        (snd p = 0 /\ alpha (fst p) = alpha g1 /\ ag g1 (fst p) /\ own_g (hblk (Some (fst p)) ++ Y) s mo
         /\ wc_ok (fst p) /\ wkeep g1 (fst p) /\ g_size (fst p) <> 0 /\ s_ain (g_strm (fst p)) = 0
         /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound (fst p) + DW * len <= C
         /\ x_pos (g_x (fst p)) = x_pos (g_x g1))
        /\ hw (Some (fst p)) s).
    { destruct (Z.eqb_spec (s_ain (g_strm g1)) 0) as [Ea|Na]; cbn [negb].
      - apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd]. split; [| exact HH1].
        split; [reflexivity|]. split; [reflexivity|]. split; [apply ag_refl|]. split; [exact Ho2|].
        split; [exact Hw1|]. split; [apply wkeep_refl|]. split; [exact Hsz1|]. split; [exact Ea|].
        split; [exact H02|]. split; [lia | reflexivity].
      - eapply ospecP_conseq.
        { apply (cw_comp_w Y g1 s2 (C - DW * len) Z_NO_FLUSH Hw1 ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia)).
          - destruct Hw1 as (_ & Hok1 & _ & _ & _ & _ & Hsr1' & _). destruct Hok1 as (_ & _ & _ & _ & _ & H6 & _).
            pose proof ((proj2 Hsr1) Hsz1 Na). pose proof (proj1 Hsr1'). lia.
          - rewrite Efd1. exact H02.
          - rewrite Efd1. change (fcost FK Z_NO_FLUSH) with 0. change (rsv HB0 Z_NO_FLUSH) with 0. lia.
          - lia. }
        + intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH1].
        + intros [g2 r2] s mo [[(Ho & Hw2 & Hk2 & H0' & HC' & Hr2 & Ha2 & Hf2 & Hsc2 & Hmc) [Hu2 Gu2]] HH2].
          cbn [fst snd] in *. split; [| exact HH2].
          rewrite Efd1 in H0', HC'.
          unfold u_comp, u_init0 in Hu2. change (c_size (alpha g1)) with (g_size g1) in Hu2.
          rewrite (proj2 (Z.eqb_neq _ _) Hsz1) in Hu2.
          pose proof (f_equal fst Hu2) as Eb2. pose proof (f_equal snd Hu2) as Er2. cbn [fst snd] in Eb2, Er2.
          pose proof Hk2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ep2 & Es2).
          split; [exact Er2|]. split; [exact Eb2|]. split; [exact Gu2|]. split; [exact Ho|]. split; [exact Hw2|].
          split; [exact (wkeep_comp g1 g2 Hk2)|]. split; [rewrite (Es2 Hsz1); exact Hsz1|].
          split; [exact Ha2|]. split; [exact H0'|]. split; [lia | exact Ep2]. }
    intros [g2 r2]. apply ospecP_pointwise.
    intros s3 mo3 [(Er2 & Eb2 & Gb2 & Ho3 & Hw2 & Hk2 & Hsz2 & Ha2 & H03 & HC3 & Hp2) HH2]. cbn [fst snd] in *.
    subst r2.
    change (0 =? -1) with false. cbv iota.
    destruct (wc_set_user dblocks iblocks dsinv dlive dbud HB0 DW g2 buf Hw2 Ha2) as (Hwu & Hobu & Hbu & Hku).
    eapply ospecP_bind.
    { eapply ospecP_pre.
      - apply os_h_conj.
        + apply os_mspec.
          apply (mw_wdir gfuel Y (set_src (SrcUser buf 0) g2) s3 C buf 0 len ltac:(lia) Hwu ltac:(exact Hsz2)
                   ltac:(exact Ha2) eq_refl ltac:(lia) ltac:(lia) ltac:(lia)).
          * change (x_pos (g_x g2) + len <= POS_MAX). lia.
          * change (wr_roomb s3 (g_fd g2) 0 = true). destruct Hk2 as (_ & _ & E & _). rewrite E, Efd1. exact H03.
          * rewrite Hobu. change (flen s3 (g_fd g2) + obound g2 + DW * len <= C).
            destruct Hk2 as (_ & _ & E & _). rewrite E, Efd1. exact HC3.
          * exact HW.
        + exact (w_wdir_loop gfuel (set_src (SrcUser buf 0) g2) len Hsz2 (wc_path g2 Hw2)).
      - intros s mo [-> ->]. split; [split; [reflexivity| rewrite Hbu; exact Ho3]|].
        apply (hw_hle (Some g2) (Some (set_src (SrcUser buf 0) g2)) s3 s3); [hle_tac| reflexivity| exact HH2]. }
    intros [g3 f3]. apply ospecP_pointwise.
    intros s4 mo4 [[(Ho4 & Hw3 & Hk3 & H04 & HC4 & Ef & _) Ha3] HH3]. cbn [fst snd] in *. subst f3.
    cbv iota. apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd].
    destruct (Ha3 eq_refl) as [Ha3a G3].
    split.
    + split.
      * (* zlib 1.4: next_in points back at [in] after the direct loop *)
        change (alpha (set_src (SrcIn 0) g3)) with (alpha g3). rewrite Ha3a.
        change (alpha (set_src (SrcUser buf 0) g2)) with (alpha g2). rewrite Eb2. reflexivity.
      * intros H. change (g_again g3 = 0). apply G3. change (g_again g2 = 0). exact (Gb2 (G01 H)).
    + apply (hw_hle (Some g3) (Some (set_src (SrcIn 0) g3)) s4 s4); [hle_tac| reflexivity| exact HH3].
Qed.

(* ------------------------------------------------------------------------- *)
(* The write rows with the warm heap                                         *)
(* ------------------------------------------------------------------------- *)

Local Notation wcost := (MWCompTop.wcost FK HB0 DW).   (* zlib 1.4: wcost takes HB0 (the Z_FINISH reserve) *)
Local Notation hown := (MHandle.h_own dblocks iblocks (hd_dsinv dsinv dlive dbud) obound).

(** zlib 1.4's gz_vacate (gzprintf): MWApi's [mw_vacate], with the control fields and [again] kept and the warm heap
    at its handle (its gz_comp, past gz_init, never fails and drains the input). *)
Lemma cw_vacate_w : forall Y (g : G) s0 C,
  wc_ok g -> g_size g <> 0 -> wsrc g -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  ospecP ns (DPREW g s0 Y) (gz_vacate gops gfuel g)
    (fun r s mo => ((own_g (hblk (Some (fst r)) ++ Y) s mo /\ wc_ok (fst r) /\ wkeep g (fst r)
                     /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound (fst r) <= C
                     /\ snd r = false /\ wsrc (fst r) /\ in_off (fst r) + s_ain (g_strm (fst r)) <= g_size g
                     /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ g_size (fst r) = g_size g /\ wmove (g_fd g) s0 s
                     /\ (wflat g -> wflat (fst r)))
                    /\ (alpha (fst r) = alpha g /\ ag g (fst r)))
                   /\ hw (Some (fst r)) s).
Proof.
  intros Y g s0 C Hw Hs Hws Ha31 H0 HC HW.
  apply os_join; [exact (os_mspec _ _ _ (mw_vacate Y g s0 C Hw Hs Hws Ha31 H0 HC HW))|].
  unfold gz_vacate. cbn [gbind gret gzops].
  destruct (Z.leb_spec (in_off g + s_ain (g_strm g)) (g_size g)) as [Hle|Hgt].
  - apply ospecP_ret. intros s mo [_ HH]. split; [split; [reflexivity| apply ag_refl]| exact HH].
  - eapply ospecP_bind.
    { apply (cw_comp_w Y g s0 C Z_NO_FLUSH Hw ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia) Ha31 H0
               ltac:(change (fcost FK Z_NO_FLUSH) with 0; change (rsv HB0 Z_NO_FLUSH) with 0; lia) HW). }
    intros [g1 r1]. apply ospecP_pointwise.
    intros s1 mo1 [[(Ho1 & Hw1 & Hk1 & H01 & HC1 & Hr1 & Ha1 & Hf1 & Hsc1 & Hm1) [Hu1 Gu1]] HH1]. cbn [fst snd] in *.
    unfold u_comp, u_init0 in Hu1. change (c_size (alpha g)) with (g_size g) in Hu1.
    rewrite (proj2 (Z.eqb_neq _ _) Hs) in Hu1.
    pose proof (f_equal fst Hu1) as Ea1. cbn [fst] in Ea1.
    rewrite Ha1. change (0 =? 0) with true. cbv beta iota.
    apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd].
    split; [split; [exact Ea1| exact Gu1]|].
    apply (hw_hle (Some g1) (Some (set_src (SrcIn 0) g1)) s1 s1); [hle_tac| reflexivity| exact HH1].
Qed.

(** A pinned result and handle, the warm heap at it and [again] 0, are a [urow_eq_w] post. *)
Lemma fin_row_w : forall (g' : G) (res : Z) (U : ctl * Z) s, (alpha g', res) = U -> wh (Some g') s ->
  g_again g' = 0 ->
  exists g'', Some g' = Some g'' /\ res = snd U /\ (True -> alpha g'' = fst U) /\ wh (Some g'') s
              /\ g_again g'' = 0.
Proof.
  intros g' res U s <- W A. exists g'. split; [reflexivity|]. split; [reflexivity|].
  split; [intros _; reflexivity|]. split; [exact W| exact A].
Qed.

Lemma not_writing_mode_w : forall (g : G), not_writing g = false -> g_mode g = GZ_WRITE.
Proof.
  intros g Enw. unfold not_writing in Enw. apply orb_false_iff in Enw as [E1 _].
  apply negb_false_iff, Z.eqb_eq in E1. exact E1.
Qed.

(** Past gz_init, with no seek pending, a write of [len] bytes moves x.pos by [len] (1.4: u_seekp tests the skip). *)
Lemma u_write_nz_w : forall a len, len <> 0 -> c_size a <> 0 -> c_skip a = 0 ->
  u_write dvalid a len = (cs_pos (c_pos a + len) a, len).
Proof.
  intros a len Hl Hs Hk. unfold u_write, u_init0, u_seekp.
  rewrite (proj2 (Z.eqb_neq _ _) Hl), (proj2 (Z.eqb_neq _ _) Hs), Hk. reflexivity.
Qed.

(** gz_init and the pending seek keep the error when they succeed (gzprintf's error test after its vacate). *)
Lemma u_init0_err : forall a a' r, u_init0 dvalid a = (a', r) -> r <> -1 -> c_err a' = c_err a.
Proof.
  intros a a' r E Hr. unfold u_init0, u_init in E.
  destruct (c_size a =? 0); [destruct ((c_direct a =? 0) && negb (dvalid (c_level a) (c_strategy a)))|];
    injection E as E1 E2; subst; [exfalso; apply Hr; reflexivity| reflexivity| reflexivity].
Qed.

Lemma u_seekp_err : forall a a' r, u_seekp dvalid a = (a', r) -> r <> -1 -> c_err a' = c_err a.
Proof.
  intros a a' r E Hr. unfold u_seekp in E. destruct (c_skip a =? 0).
  - injection E as E1 E2. subst. reflexivity.
  - unfold u_zero in E. revert E. destruct (u_init0 dvalid a) as [a0 r0] eqn:E0. cbv beta iota.
    destruct (Z.eqb_spec r0 (-1)) as [Er|Er]; intros E; injection E as E1 E2; subst.
    + exfalso. apply Hr. reflexivity.
    + rewrite <- (u_init0_err a a0 r0 E0 Er). reflexivity.
Qed.

(** The warm heap at a handle with the blocks of one the thread holds. *)
Local Ltac wh_by HH := refine (proj1 (hw_hle _ _ _ _ _ eq_refl HH)).

(** every write entry past its test first calls
    gz_error(state, Z_OK, NULL), which frees an old message and clears the error (again kept); a row proved from the
    cleared handle (its facts, the warm heap at it, [again] 0 and its control fields [u_error Z_OK]'s) is the row
    from the handle. *)
Lemma row_lift_w : forall {A} Y C (g : G) p s0 mo0 k (B : G -> M GSt (option G * A))
    (Post : option G * A -> GSt -> Prop),
  g_mode g = GZ_WRITE -> 0 <= k -> hown Y C (Some g) s0 mo0 ->
  gz_room (Some g) k -> gz_low1 (Some g) -> fd_on s0 (g_fd g) p -> w_cap obound wcost s0 (Some g) k C ->
  wh (Some g) s0 -> g_again g = 0 ->
  (forall (g1 : G) s1 mo1, g_mode g1 = GZ_WRITE -> hown Y C (Some g1) s1 mo1 -> gz_room (Some g1) k ->
     gz_low1 (Some g1) -> fd_on s1 (g_fd g1) p -> w_cap obound wcost s1 (Some g1) k C -> wh (Some g1) s1 ->
     g_again g1 = 0 -> alpha g1 = u_error Z_OK (alpha g) ->
     ospecP ns (fun s mo => s = s1 /\ mo = mo1) (B g1) (fun r s _ => Post r s)) ->
  ospecP ns (fun s mo => s = s0 /\ mo = mo0) (mbind (gz_error gops g Z_OK None) B) (fun r s _ => Post r s).
Proof.
  intros A Y C g p s0 mo0 k B Post Hm Hk Hown Hroom Hlow Hon Hcap Wh0 Hag0 HB.
  destruct (row_pre dblocks iblocks gfuel dsinv dlive dbud FK HB0 DW Y C g p s0 mo0 k Hm Hk Hroom
              (fun g0 E => ltac:(injection E as <-; exact Hon)) Hcap Hown) as (Ho & Hwa & H0 & _ & Hp & HC & HW).
  pose proof (hw_of_wc g s0 (proj1 Hwa) Wh0) as HH0.
  set (R := fun s => gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).
  assert (HR : ghost_only R) by (intros s q H; exact H).
  pose proof (os_h_conj _ _ _ _ _ _
                (os_mspec _ _ _ (mw_gz_error dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params
                                   d_end i_init2 i_inflate i_reset i_end Y g Z_OK None R HR
                                   (proj1 (proj2 (proj2 (proj2 (proj1 Hwa)))))))
                (ok_error_hla (Some g) g Z_OK None (hle_refl _) (fun m E => ltac:(discriminate E)))) as HE.
  eapply ospecP_bind.
  { eapply ospecP_pre; [exact HE|]. intros s mo [-> ->]. split; [split; [exact Ho| split; reflexivity]| exact HH0]. }
  intros g'. apply ospecP_pointwise. intros s1 mo1 [[(((q & ->) & Ho') & (Ed & Ef)) [[Ea' _] Ag']] HH1].
  destruct (wa_gz_error gfuel dsinv dlive dbud HB0 DW g Z_OK None q Hwa ltac:(unfold Z_OK; lia))
    as (Hwa' & Hob' & Hsk' & Hx' & Hskp' & Hfd').
  set (g1 := gz_error_res g Z_OK None q) in *.
  destruct (ghost_eq_wr s0 s1 (g_fd g) 0 Ed Ef) as [Er Efl].
  pose proof Hsk' as (_ & Em1 & _).
  assert (Hm1 : g_mode g1 = GZ_WRITE) by (rewrite Em1; exact Hm).
  pose proof (wcost_ge gfuel DK DK_pos FK FK_rng HB0 DW HB0_nn DW_ge k Hk) as [_ Hwc0].
  apply (HB g1 s1 mo1 Hm1).
  - split; [exact Ho'|]. apply (wa_h_ok dsinv dlive dbud HB0 DW s1 g1 C Hwa');
      [rewrite Hfd', Er; exact H0| rewrite Hfd', Efl, Hob'; lia| exact HW].
  - intros g0 E. injection E as <-. change (x_pos (g_x g1) + skp g1 + k <= POS_MAX). rewrite Hx', Hskp'. exact Hp.
  - intros g0 E. injection E as <-. rewrite Hx'. exact (Hlow g eq_refl).
  - rewrite Hfd'. exact (proj2 (wmove_same (g_fd g) s0 s1 Ed Ef p Hon)).
  - intros g0 E _. injection E as <-. rewrite Hfd', Efl, Hob'. exact (Hcap g eq_refl Hm).
  - exact (proj1 HH1).
  - rewrite Ag'. exact Hag0.
  - exact Ea'.
Qed.

Theorem uw_putc_w_ok : uw_putc_w dblocks iblocks (hd_dsinv dsinv dlive dbud) obound wcost strerror vsnprintf d_init2
  d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid.
Proof.
  unfold uw_putc_w, urow_eq_w, urow_w. intros c Y C g p s0 Hroom Hlow Hon Hcap Wh0 Hag0.
  assert (Hk : 0 <= 1) by lia.
  unfold gzputc, u_putc. cbn [gbind gret gzops]. rewrite <- (nw_alpha g Hag0).
  destruct (not_writing g) eqn:Enw.
  { apply ospecP_ret. intros s mo [-> _]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  pose proof (not_writing_mode_w g Enw) as Hm.
  apply ospecP_pointwise. intros s1 mo1 [-> Hown0]. cbv beta iota.
  (* zlib 1.4: gz_error(state, Z_OK, NULL) first ([row_lift_w]); the rest from the cleared handle *)
  apply (row_lift_w Y C g p s0 mo1 1 _ _ Hm Hk Hown0 Hroom Hlow Hon Hcap Wh0 Hag0).
  intros g1 s1 mo1' Hm1 Hown Hroom1 Hlow1 Hon1 Hcap1 Wh1 Hag1 Ea1.
  cbv beta zeta. rewrite <- Ea1. clear Ea1 Hown0 Enw.
  clear dependent g. clear dependent s0. clear mo1.
  rename g1 into g, s1 into s0, mo1' into mo1, Hm1 into Hm, Hroom1 into Hroom, Hlow1 into Hlow, Hon1 into Hon,
    Hcap1 into Hcap, Wh1 into Wh0, Hag1 into Hag0.
  destruct (row_pre dblocks iblocks gfuel dsinv dlive dbud FK HB0 DW Y C g p s0 mo1 1 Hm Hk Hroom
              ltac:(intros g0 E; injection E as <-; exact Hon) Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (hw_of_wc g s0 (proj1 Hwa) Wh0) as HH0.
  pose proof (wcost_ge gfuel DK DK_pos FK FK_rng HB0 DW HB0_nn DW_ge 1 Hk) as [Hwc Hwc0].
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g (proj1 (proj2 (proj1 Hwa)))) as Hsk.
  set (C1 := flen s0 (g_fd g) + obound g).
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_seek_w Y g s0 C1 (proj1 Hwa) ltac:(lia) (wa_ain31 gfuel dsinv dlive dbud g Hwa) H0
               ltac:(unfold C1; lia) ltac:(unfold C1; lia)).
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho]| exact HH0]. }
  intros [g1 r1]. apply ospecP_pointwise.
  intros s2 mo2 [[[(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1] [Hu1 Gu1]] HH1].
  cbn [fst snd] in *.
  pose proof (seek_wa gfuel dsinv dlive dbud g g1 Hwa Hp1 Hw1 Hain1 Hws1) as Hwa1.
  pose proof Hk1 as (_ & _ & Efd1 & _).
  pose proof (Gu1 Hag0) as Hag1.
  rewrite <- Hu1.
  destruct Hr1 as [Er1|Er1]; subst r1.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->].
      apply fin_row_w; [reflexivity| exact (proj1 HH1)| exact Hag1]. }
  change (0 =? -1) with false. cbv iota. cbv zeta.
  (* the slow path: gz_write of the byte *)
  assert (Hslow : ospecP ns (fun s mo => s = s2 /\ mo = mo2)
            (mbind (gz_write gops gfuel g1 [Z.land c 255] 1)
               (fun x => match x with (g2, put) => mret (Some g2, if put =? 1 then Z.land c 255 else -1) end))
            (fun r s _ => exists g2 put, r = (Some g2, if put =? 1 then Z.land c 255 else -1)
                                         /\ (alpha g2, put) = u_write dvalid (alpha g1) 1 /\ wh (Some g2) s
                                         /\ g_again g2 = 0)).
  { eapply ospecP_bind.
    { eapply ospecP_pre.
      - apply (cw_write_w Y g1 s2 (C1 + DW) [Z.land c 255] 1 Hw1 (wsrc_src g1 (proj1 (proj2 Hwa1)))
                 (proj1 (proj2 (proj2 Hwa1)))
                 ltac:(lia) ltac:(unfold zlen; cbn; lia) ltac:(lia) ltac:(rewrite Efd1; exact H02)
                 ltac:(rewrite Efd1; unfold C1 in *; lia) ltac:(unfold C1; lia)).
      - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH1]. }
    intros [g2 put]. cbv beta iota. apply ospecP_ret. intros s mo [[_ [Hu Gu]] HH2]. exists g2, put.
    split; [reflexivity|]. split; [exact Hu|]. split; [exact (proj1 HH2)| exact (Gu Hag1)]. }
  assert (Hslow' : ospecP ns (fun s mo => s = s2 /\ mo = mo2)
            (mbind (gz_write gops gfuel g1 [Z.land c 255] 1)
               (fun x => match x with (g2, put) => mret (Some g2, if put =? 1 then Z.land c 255 else -1) end))
            (fun r s _ => exists g', fst r = Some g'
               /\ snd r = snd (let '(a2, put) := u_write dvalid (alpha g1) 1 in
                               (a2, if put =? 1 then Z.land c 255 else -1))
               /\ (True -> alpha g' = fst (let '(a2, put) := u_write dvalid (alpha g1) 1 in
                                            (a2, if put =? 1 then Z.land c 255 else -1)))
               /\ wh (Some g') s /\ g_again g' = 0)).
  { eapply ospecP_post; [exact Hslow|]. intros r s mo (g2 & put & -> & Hu & W2 & A2). rewrite <- Hu.
    apply fin_row_w; [reflexivity| exact W2| exact A2]. }
  destruct (Z.eqb_spec (g_size g1) 0) as [Es1|Ns1]; cbn [negb].
  { exact Hslow'. }
  set (g3 := if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1).
  assert (Ha3 : alpha g3 = alpha g1) by (unfold g3; destruct (s_ain (g_strm g1) =? 0); reflexivity).
  assert (Ag3 : g_again g3 = g_again g1) by (unfold g3; destruct (s_ain (g_strm g1) =? 0); reflexivity).
  assert (L3 : hle (Some g1) (Some g3)) by (unfold g3; destruct (s_ain (g_strm g1) =? 0); hle_tac).
  destruct (in_off g3 + s_ain (g_strm g3) <? g_size g3); cbv iota.
  2:{ exact Hslow'. }
  (* the fast path: the byte at the end of the pending input *)
  apply ospecP_ret. intros s mo [-> ->]. apply fin_row_w.
  - rewrite (u_write_nz_w (alpha g1) 1 ltac:(lia) Ns1 (proj2 (Hse1 eq_refl))). cbn [Z.eqb Pos.eqb].
    change (alpha (set_pos (x_pos (g_x g3) + 1) (set_ain (s_ain (g_strm g3) + 1)
              (set_inb (lset1 (b_data (g_in g3)) (in_off g3 + s_ain (g_strm g3)) (Z.land c 255)) g3))))
      with (cs_pos (c_pos (alpha g3) + 1) (alpha g3)).
    rewrite Ha3. reflexivity.
  - wh_by HH1. apply (hle_trans _ (Some g3)); [exact L3| hle_tac].
  - change (g_again g3 = 0). rewrite Ag3. exact Hag1.
Qed.

Theorem uw_puts_w_ok : uw_puts_w dblocks iblocks (hd_dsinv dsinv dlive dbud) obound wcost strerror vsnprintf d_init2
  d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid.
Proof.
  unfold uw_puts_w, urow_eq_w, urow_w. intros str Y C g p s0 Hroom Hlow Hon Hcap Wh0 Hag0.
  assert (Hk : 0 <= zlen str) by (unfold zlen; lia).
  unfold gzputs, u_puts. cbn [gbind gret gzops]. rewrite <- (nw_alpha g Hag0).
  destruct (not_writing g) eqn:Enw.
  { apply ospecP_ret. intros s mo [-> _]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  pose proof (not_writing_mode_w g Enw) as Hm.
  apply ospecP_pointwise. intros s1 mo1 [-> Hown0]. cbv beta iota.
  apply (row_lift_w Y C g p s0 mo1 (zlen str) _ _ Hm Hk Hown0 Hroom Hlow Hon Hcap Wh0 Hag0).
  intros g1 s1 mo1' Hm1 Hown Hroom1 Hlow1 Hon1 Hcap1 Wh1 Hag1 Ea1.
  cbv beta zeta. rewrite <- Ea1. clear Ea1 Hown0 Enw.
  clear dependent g. clear dependent s0. clear mo1.
  rename g1 into g, s1 into s0, mo1' into mo1, Hm1 into Hm, Hroom1 into Hroom, Hlow1 into Hlow, Hon1 into Hon,
    Hcap1 into Hcap, Wh1 into Wh0, Hag1 into Hag0.
  destruct (row_pre dblocks iblocks gfuel dsinv dlive dbud FK HB0 DW Y C g p s0 mo1 (zlen str) Hm Hk Hroom
              ltac:(intros g0 E; injection E as <-; exact Hon) Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (hw_of_wc g s0 (proj1 Hwa) Wh0) as HH0.
  destruct (Z.gtb_spec (zlen str) INT_MAX) as [Hbig|Hsmall].
  - pose proof (wc_path g (proj1 Hwa)) as Hpl.
    eapply ospecP_bind.
    { eapply ospecP_pre;
        [apply ok_error_hla;
           [apply hle_refl| intros m Em; injection Em as <-; apply msg_fits; [exact Hpl| vm_compute; reflexivity]]|].
      intros s mo [-> ->]. exact HH0. }
    intros g'. apply ospecP_ret. intros s mo [[[A' _] Ag'] HH'].
    apply fin_row_w; [rewrite A'; reflexivity| exact (proj1 HH')| rewrite Ag'; exact Hag0].
  - pose proof (wcost_ge gfuel DK DK_pos FK FK_rng HB0 DW HB0_nn DW_ge (zlen str) Hk) as [Hwc Hwc0].
    pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
    eapply ospecP_bind.
    { eapply ospecP_pre.
      - apply (cw_write_w Y g s0 (flen s0 (g_fd g) + obound g + wcost (zlen str)) str (zlen str)
                 (proj1 Hwa) (wsrc_src g (proj1 (proj2 Hwa))) (proj1 (proj2 (proj2 Hwa)))
                 ltac:(unfold INT_MAX in Hsmall; lia) ltac:(lia) Hp H0 ltac:(lia) ltac:(lia)).
      - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho]| exact HH0]. }
    intros [g' put]. cbv beta iota. apply ospecP_ret. intros s mo [[_ [Hu Gu]] HH'].
    apply fin_row_w; [rewrite <- Hu; reflexivity| exact (proj1 HH')| exact (Gu Hag0)].
Qed.

Theorem uw_fwrite_w_ok : uw_fwrite_w dblocks iblocks (hd_dsinv dsinv dlive dbud) obound wcost strerror vsnprintf
  d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid.
Proof.
  unfold uw_fwrite_w, urow_eq_w, urow_w. intros buf sz n Hsz Hn Hb Hb31 Y C g p s0 Hroom Hlow Hon Hcap Wh0 Hag0.
  assert (Hk : 0 <= sz * n) by nia.
  unfold gzfwrite, u_fwrite. cbn [gbind gret gzops]. rewrite <- (nw_alpha g Hag0).
  destruct (not_writing g) eqn:Enw.
  { apply ospecP_ret. intros s mo [-> _]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  pose proof (not_writing_mode_w g Enw) as Hm.
  apply ospecP_pointwise. intros s1 mo1 [-> Hown0]. cbv beta iota.
  apply (row_lift_w Y C g p s0 mo1 (sz * n) _ _ Hm Hk Hown0 Hroom Hlow Hon Hcap Wh0 Hag0).
  intros g1 s1 mo1' Hm1 Hown Hroom1 Hlow1 Hon1 Hcap1 Wh1 Hag1 Ea1.
  cbv beta zeta. rewrite <- Ea1. clear Ea1 Hown0 Enw.
  clear dependent g. clear dependent s0. clear mo1.
  rename g1 into g, s1 into s0, mo1' into mo1, Hm1 into Hm, Hroom1 into Hroom, Hlow1 into Hlow, Hon1 into Hon,
    Hcap1 into Hcap, Wh1 into Wh0, Hag1 into Hag0.
  replace ((n * sz) mod 2 ^ 64) with (sz * n) by (rewrite Z.mod_small by lia; lia).
  replace (negb (sz =? 0) && negb (sz * n / sz =? n)) with false.
  2:{ destruct (Z.eqb_spec sz 0) as [E|E]; [reflexivity|].
      replace (sz * n / sz) with n by (rewrite Z.mul_comm, Z.div_mul by exact E; reflexivity).
      rewrite Z.eqb_refl. reflexivity. }
  cbv iota.
  destruct (Z.eqb_spec (sz * n) 0) as [E0|N0].
  { apply ospecP_ret. intros s mo [-> ->]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  destruct (row_pre dblocks iblocks gfuel dsinv dlive dbud FK HB0 DW Y C g p s0 mo1 (sz * n) Hm Hk Hroom
              ltac:(intros g0 E; injection E as <-; exact Hon) Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (hw_of_wc g s0 (proj1 Hwa) Wh0) as HH0.
  pose proof (wcost_ge gfuel DK DK_pos FK FK_rng HB0 DW HB0_nn DW_ge (sz * n) Hk) as [Hwc Hwc0].
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_write_w Y g s0 (flen s0 (g_fd g) + obound g + wcost (sz * n)) buf (sz * n)
               (proj1 Hwa) (wsrc_src g (proj1 (proj2 Hwa))) (proj1 (proj2 (proj2 Hwa))) ltac:(lia) Hb Hp H0
               ltac:(lia) ltac:(lia)).
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho]| exact HH0]. }
  intros [g' put]. cbv beta iota. apply ospecP_ret. intros s mo [[_ [Hu Gu]] HH'].
  apply fin_row_w; [rewrite <- Hu; reflexivity| exact (proj1 HH')| exact (Gu Hag0)].
Qed.

Theorem uw_flush_w_ok : uw_flush_w dblocks iblocks (hd_dsinv dsinv dlive dbud) obound wcost strerror vsnprintf
  d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid.
Proof.
  unfold uw_flush_w, urow_eq_w, urow_w. intros fl Y C g p s0 Hroom Hlow Hon Hcap Wh0 Hag0.
  assert (Hk : 0 <= 0) by lia.
  unfold gzflush, u_flush. cbn [gbind gret gzops]. rewrite <- (nw_alpha g Hag0).
  destruct (not_writing g) eqn:Enw.
  { apply ospecP_ret. intros s mo [-> _]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  pose proof (not_writing_mode_w g Enw) as Hm.
  apply ospecP_pointwise. intros s1 mo1 [-> Hown0]. cbv beta iota.
  apply (row_lift_w Y C g p s0 mo1 0 _ _ Hm Hk Hown0 Hroom Hlow Hon Hcap Wh0 Hag0).
  intros g1 s1 mo1' Hm1 Hown Hroom1 Hlow1 Hon1 Hcap1 Wh1 Hag1 Ea1.
  cbv beta zeta. rewrite <- Ea1. clear Ea1 Hown0 Enw.
  clear dependent g. clear dependent s0. clear mo1.
  rename g1 into g, s1 into s0, mo1' into mo1, Hm1 into Hm, Hroom1 into Hroom, Hlow1 into Hlow, Hon1 into Hon,
    Hcap1 into Hcap, Wh1 into Wh0, Hag1 into Hag0.
  destruct ((fl <? 0) || (fl >? Z_FINISH)) eqn:Efl.
  { apply ospecP_ret. intros s mo [-> ->]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  assert (Hfl : 0 <= fl <= Z_FINISH)
    by (apply orb_false_iff in Efl as [E1 E2]; rewrite Z.gtb_ltb in E2; apply Z.ltb_ge in E1, E2; lia).
  destruct (row_pre dblocks iblocks gfuel dsinv dlive dbud FK HB0 DW Y C g p s0 mo1 0 Hm Hk Hroom
              ltac:(intros g0 E; injection E as <-; exact Hon) Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (hw_of_wc g s0 (proj1 Hwa) Wh0) as HH0.
  (* zlib 1.4: wcost carries a Z_FINISH's reserve ([rsv]: 3 * HB0) *)
  assert (Hw0 : wcost 0 = 9 * FK + 3 * HB0) by (unfold MWCompTop.wcost; lia).
  assert (Hrs : 0 <= rsv HB0 fl <= 3 * HB0) by (unfold rsv; destruct (fl =? Z_FINISH); lia).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g (proj1 (proj2 (proj1 Hwa)))) as Hsk.
  pose proof (fcost_rng FK FK_rng fl) as Hfc.
  set (C1 := flen s0 (g_fd g) + obound g).
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_seek_w Y g s0 C1 (proj1 Hwa) ltac:(lia) (wa_ain31 gfuel dsinv dlive dbud g Hwa) H0
               ltac:(unfold C1; lia) ltac:(unfold C1; lia)).
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho]| exact HH0]. }
  intros [g1 r1]. apply ospecP_pointwise.
  intros s2 mo2 [[[(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1] [Hu1 Gu1]] HH1].
  cbn [fst snd] in *.
  pose proof (seek_wa gfuel dsinv dlive dbud g g1 Hwa Hp1 Hw1 Hain1 Hws1) as Hwa1.
  pose proof Hk1 as (_ & _ & Efd1 & _).
  pose proof (Gu1 Hag0) as Hag1.
  rewrite <- Hu1.
  destruct Hr1 as [Er1|Er1]; subst r1.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->].
      apply fin_row_w; [reflexivity| exact (proj1 HH1)| exact Hag1]. }
  change (0 =? -1) with false. cbv iota.
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_comp_w Y g1 s2 (C1 + 9 * FK + 3 * HB0) fl Hw1 ltac:(unfold Z_FINISH, Z_BLOCK in *; lia)
               (wa_ain31 gfuel dsinv dlive dbud g1 Hwa1)).
      + rewrite Efd1. exact H02.
      + rewrite Efd1. lia.
      + unfold C1. lia.
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH1]. }
  intros [g2 r2]. cbv beta iota. apply ospecP_ret. intros s mo [[_ [Hu Gu]] HH2].
  apply fin_row_w; [rewrite <- Hu; reflexivity| exact (proj1 HH2)| exact (Gu Hag1)].
Qed.

Theorem uw_setparams_w_ok : uw_setparams_w dblocks iblocks (hd_dsinv dsinv dlive dbud) obound wcost strerror vsnprintf
  d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid.
Proof.
  unfold uw_setparams_w, urow_eq_w, urow_w. intros lv st Hlv Hst Y C g p s0 Hroom Hlow Hon Hcap Wh0 Hag0.
  assert (Hk : 0 <= 0) by lia.
  unfold gzsetparams, u_setparams. cbn [gbind gret gunr gd_params gzops].
  rewrite <- (nw_alpha g Hag0). change (c_direct (alpha g)) with (g_direct g).
  destruct (not_writing g || negb (g_direct g =? 0)) eqn:Enw.
  { apply ospecP_ret. intros s mo [-> _]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  apply orb_false_iff in Enw as [Enw Ed]. apply negb_false_iff, Z.eqb_eq in Ed.
  pose proof (not_writing_mode_w g Enw) as Hm.
  apply ospecP_pointwise. intros s1 mo1 [-> Hown0]. cbv beta iota.
  apply (row_lift_w Y C g p s0 mo1 0 _ _ Hm Hk Hown0 Hroom Hlow Hon Hcap Wh0 Hag0).
  intros g1 s1 mo1' Hm1 Hown Hroom1 Hlow1 Hon1 Hcap1 Wh1 Hag1 Ea1.
  cbv beta zeta. rewrite <- Ea1. clear Ea1 Hown0 Enw Ed.
  clear dependent g. clear dependent s0. clear mo1.
  rename g1 into g, s1 into s0, mo1' into mo1, Hm1 into Hm, Hroom1 into Hroom, Hlow1 into Hlow, Hon1 into Hon,
    Hcap1 into Hcap, Wh1 into Wh0, Hag1 into Hag0.
  change (c_level (alpha g)) with (g_level g). change (c_strategy (alpha g)) with (g_strategy g).
  destruct ((lv =? g_level g) && (st =? g_strategy g)) eqn:Eq.
  { apply ospecP_ret. intros s mo [-> ->]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  destruct (row_pre dblocks iblocks gfuel dsinv dlive dbud FK HB0 DW Y C g p s0 mo1 0 Hm Hk Hroom
              ltac:(intros g0 E; injection E as <-; exact Hon) Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (hw_of_wc g s0 (proj1 Hwa) Wh0) as HH0.
  pose proof (wcost_ge gfuel DK DK_pos FK FK_rng HB0 DW HB0_nn DW_ge 0 Hk) as [Hwc Hwc0].
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g (proj1 (proj2 (proj1 Hwa)))) as Hsk.
  set (C1 := flen s0 (g_fd g) + obound g).
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_seek_w Y g s0 C1 (proj1 Hwa) ltac:(lia) (wa_ain31 gfuel dsinv dlive dbud g Hwa) H0
               ltac:(unfold C1; lia) ltac:(unfold C1; lia)).
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho]| exact HH0]. }
  intros [g1 r1]. apply ospecP_pointwise.
  intros s2 mo2 [[[(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1] [Hu1 Gu1]] HH1].
  cbn [fst snd] in *.
  pose proof (seek_wa gfuel dsinv dlive dbud g g1 Hwa Hp1 Hw1 Hain1 Hws1) as Hwa1.
  pose proof Hk1 as (_ & _ & Efd1 & _).
  pose proof (Gu1 Hag0) as Hag1.
  rewrite <- Hu1.
  destruct Hr1 as [Er1|Er1]; subst r1.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->].
      apply fin_row_w; [reflexivity| exact (proj1 HH1)| exact Hag1]. }
  change (0 =? -1) with false. cbv iota.
  eapply ospecP_bind with (Q1 := fun p s _ => (snd p = 0 /\ alpha (fst p) = alpha g1 /\ ag g1 (fst p))
                                               /\ hw (Some (fst p)) s).
  { destruct (Z.eqb_spec (g_size g1) 0) as [Es1|Ns1]; cbn [negb].
    - apply ospecP_ret. intros s mo [-> ->].
      split; [split; [reflexivity| split; [reflexivity| apply ag_refl]]| exact HH1].
    - eapply ospecP_bind with (Q1 := fun p s _ => (snd p = 0 /\ alpha (fst p) = alpha g1 /\ ag g1 (fst p))
                                                   /\ hw (Some (fst p)) s).
      { destruct (Z.eqb_spec (s_ain (g_strm g1)) 0) as [Ea|Na]; cbn [negb].
        - apply ospecP_ret. intros s mo [-> ->].
          split; [split; [reflexivity| split; [reflexivity| apply ag_refl]]| exact HH1].
        - eapply ospecP_conseq.
          { apply (cw_comp_w Y g1 s2 C1 Z_BLOCK Hw1 ltac:(unfold Z_BLOCK; lia) (wa_ain31 gfuel dsinv dlive dbud g1 Hwa1)).
            - rewrite Efd1. exact H02.
            - rewrite Efd1. change (fcost FK Z_BLOCK) with 0. change (rsv HB0 Z_BLOCK) with 0. lia.
            - unfold C1. lia. }
          + intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH1].
          + intros [ga ra] s mo [[_ [Hu Gu]] HHa]. split; [| exact HHa].
            unfold u_comp, u_init0 in Hu. change (c_size (alpha g1)) with (g_size g1) in Hu.
            rewrite (proj2 (Z.eqb_neq _ _) Ns1) in Hu.
            pose proof (f_equal fst Hu) as E1. pose proof (f_equal snd Hu) as E2. cbn [fst snd] in *.
            split; [exact E2| split; [exact E1| exact Gu]]. }
      intros [ga ra]. apply ospecP_pointwise. intros s3 mo3 [[Era [Eaa Gaa]] HHa].
      cbn [fst snd] in Era, Eaa, Gaa. subst ra.
      change (0 =? -1) with false. cbv iota.
      destruct (s_z (g_strm ga)) as [|d|i] eqn:Ez; [apply ospecP_unr| |apply ospecP_unr].
      destruct (d_params d (s_aout (g_strm ga)) lv st) as [[d' outb] rc] eqn:Ep. cbv beta iota zeta.
      apply ospecP_ret. intros s mo [-> ->].
      split; [split; [reflexivity| split; [cbn [fst]; rewrite <- Eaa; reflexivity| exact Gaa]]|].
      apply (hw_hle (Some ga) (Some (out_put outb (set_z (ZDef d') ga))) s3 s3); [| reflexivity| exact HHa].
      apply (hle_trans _ (Some (set_z (ZDef d') ga))); [| hle_tac].
      apply (hle_set_z ga d d' Ez). pose proof (DPAR_BLK d (s_aout (g_strm ga)) lv st) as K. rewrite Ep in K. exact K. }
  intros [g2 r2]. apply ospecP_pointwise. intros s4 mo4 [[Er2 [Ea2 Ga2]] HH2].
  cbn [fst snd] in Er2, Ea2, Ga2. subst r2.
  change (0 =? -1) with false. cbv iota.
  apply ospecP_ret. intros s mo [-> ->]. apply fin_row_w.
  - change (alpha (set_strategy st (set_level lv g2))) with (cs_strategy st (cs_level lv (alpha g2))).
    rewrite Ea2. reflexivity.
  - wh_by HH2. hle_tac.
  - exact (Ga2 Hag1).
Qed.

Theorem uw_printf_w_ok : uw_printf_w dblocks iblocks (hd_dsinv dsinv dlive dbud) obound wcost strerror vsnprintf
  d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid.
Proof.
  ltac2:(KReplay.run1z (kr_t_MWUniqW ()) [] "#RlIp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp'2p'3p'4p'5g0000S10g000PS11O1Q!s3%n!s0$Q11O1g002BS12g002\S13!s>'O1S14p,9vsnprintff2f1O2g003>S15!sM'f0O2S16O3g003`S17g004<S18Q11!sV&5MS19g005kS1:Q!s%'g006PS1;!s1%75S1<!tC%=O1S1>O1S1?O1S1@!s<%AO2S1BpB1000i203outpB1120!uH%7ZS1CO1Q11g008kg00:>S1Dp,2DSp,2ISO3S1Eg00;Qg00<AS1Fg00=US1GQ!sM/Q15Q1Ef2O2S1HQ1AO5g00>nS1I!sJ43O2S1J!uo$@BS1Kf2g00ATS1L!sx0f4O4S1Mf3!sP$BeS1N!sC,g00D7S1O!s8,p,4dbudp,3HB0p,2DWO5S1Pg00EOS1Qp,2FK!sC/3S1Rf3!ta&5O2S1SQ1Af6O8g00FfS1T!t&/7dblocksp,7i!s0%!s`&6O2S1Uf4O6Q12!vd%H6S1V!uA17O4g00IJS1W!uD$IhS1Xp,5gfuelO1Q17Q1Wg00JM!s;,O2S1Yg00JmS1ZQ19!xl$!xY&[!s6';!s%-!sB&\O1S1]O1S1^!s7%_O2S1`g00KUS1aQ1WQ1[O2S1b!tE%Q1_O2Q!s?$g00L1S1cQ1[!s<$S1dO2!yQ%S1e!s/'f!s^'!sl$gg00LNS1hg00LjS1i!sc%f1O3pB0!z3$12HapB0121S1jQ1gQ1h!si'!t-+!zR$1S1kf1g00MNS1lg00Mhg00NN!t<'O2S1mQ1beS1nO1S1oQ1eg00NoS1pg00OOS1q!}W&q!}W$P;S1r!}d'PYS1s!s3'Q7S1tg00Q[S1u!s;'RFS1vg00ReS1wQ1wg00SES1xg00SeS1y!xN%TPS1zQ11Q1WO2S1{g00U3S1|Q!s<&!}$$}!x`$UZS1~O7g00V:Q!t6&Q1xO2S20g00V\S21f0f2Q!ud$WNS22g00WnS23O2S24Q12Q!s9$XNf0f2O2Q23O3dg00Y:!tP%f1O3S25O4S26i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!wJ'AO2S27f0i257__arith!sG$5i266__sat4!s6$6i27!s6%3!s6$7!s<'84cstr!s4$8Q27g00YYS28!u0%Z5S29!{t19O4S2:!sE%[NS2;Q1Fp,2nsg00\aS2<Q13Q1EO1S2=Q11O2S2>Q1Fg00]AS2?g00^7S2@!}#$Ff1f:!|b$^RS2Ap,4CE__!}qAg00_f!sI&5dsinvp,5dlive!#3K%O4S2Bp,5ISI__Q1Pf>f=!~N&<O2S2Cf1f0O=O2i292mo!{B$9i2:1s!s1$!uQ&a<S2DQ1FQ2>O2S2EQ!u~3:O4S2Fg00bKS2G!sP%g00c]S2HQ!uq$!tC&:O2S2Ig00d=S2JO4!uf$eXS2KQ1FQ1E!s^%fkS2LQ!tA$O1!t80g00h?!v968strerror!#:M-p,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i_endO>S2Mf:g00iSS2Ng00jdS2O!#<$,2PO8!uG$!uP$2<Q1E!xp&QQ2>Q22!uV%Q2QO2S2Rg00kFS2Sg00kcS2T!v~10O4!}Z%2Ug00m6S2V!v=8Q2Mf0O6S2WQ!wM&QQ2H!tI%f0Q1WO4S2XO3n010!s#$20000S2Y!sO$!tr&Q2Ef0!to$EQ2Sf0g00nKS2Z!#7>$2S2[!t''>Q!xM2!sE$\g00niS2]!u:11O4S2^O4S2_O3S2`!v8'Q!xb$10;S2a!uK;!#9B&f1O7S2b!t|<[Q!s~,!sF$22O2S2c!t1%1XS2d!t1IeQ2c!si+!t1-g012oS2fQ2fg013MS2gQ2SQ2^Q2NO2O1S2hf0O2Q!s=%!#<'21!x5+i!vh%jQ!{_-Q!{Z:Q2Mf1g013kS2kQ!#BV+g015CO2S2lO8S2m!sk$!w^:0O2S2nQ!wY30O4O4S2oO3S2pi2;2gb!~U$;S2qO5S2r!vv'fQ2hQ2iO2S2s!w%$<!tS'!wH%Q!#Dc+!sB1O2S2t!#Dq/IfHO2!zS$!sK+g016bS2ug0183S2vQ2vg019ES2wQ1Dg01:XS2x!v222!uf$Sg01;iS2y!#3%-1=;S2z!ua12O4O3!wC$g01>NS2{!#3^11?bS2|Q1WO1f2O5f2!|23}O4!sc$A7S2~g01ATS30Q30g01B1S3!wz3}O4Q!te/Q!t`2!sH$O3O2S32Q!~N2!sB$S33O2Q19!},&Q1WO3Q3!s-+g01CDS34!v^%CaS35!s1%D@S36g01D`S37Q!#HT$0O2S38Q2~Q33!sy,O2O1f0O3g01E=S39!#<v$Q1p!#4r$3S3:O3O3Q38O4S3;!w{1Q!wn$Q!wi$Q!wd;!ux@f1O4O3S3<!w]$Q!wX2Q!wS'1O5f1!wS23=O4O2!uF$0!s%$!wD23=!wDC!sh$!wD$>!wD4!t+&!wA3>!s-%!#5_&4S3?i2<1xn10112<00021112001!#32'E]S3@Q!s%%2S!#7$$2S3Ag01F:S3B!s8&O2S3Cg01FWS3Df0!x}5!vmH3O4S3E!{L&!vm<3O5f!#8N23FO4S3GO2!#4h&g01G4S3Hf1!w&>F!w&DF!w&%Q3G!vm/!vo%2O1O2S3I!#4b:g01HES3J!yI2Q3FO5S3K!sk%4S3LO3!#8@&c!sl$!#80Cg01IYS3M!t{20g01JmS3Ng01L?S3O!sF2KO4!#RJ$g01MOS3P!sf3!v'BKO4O3f0O2Q3KO5O5O7S3Q!#9]9f0!#8g0!#>k&1EO2S3R!#9U8Q!uI32~Q3NQ!u?2!}+$1S3Sf!w`$P!sY5<f3O2f1O5O5S3T!#:Q%O1S3U!#:@=Q3TQ2kQ2lO8S3V!xC&1EQ3T!#?T/100!uJ$pi2=2g7pB012=S3WO5!#9a&!#9V$!y&42\!{F%!#@K3i2>3vr5n0112>!t2&1i2?2x0i2@2g5n200112?00012112@12>!tF$<S3YO5!tk01S3Zi2A4inb2i2B3len!se&<!se'A12B!tP01!sh1i2C2gvi2D2vr!tI3C12D!tI%!tF0001i2E2g1i2F2r1!s\3E12F!s\;G2g0i2H2r0!s\3G12H!s\'i2I1g!s3$I!si3Q2>!w1$?g01NcS3[Q1E!wh$@Q12Q2=g01O=S3\!wM%f3O3Q2nO3S3]!sI$h!s+&12g01OZS3^g01PmS3_!z34S3`Q3\Q3^!x=$2Q2<!s2%O2S3af5Q2H!sB&!sb3?O4S3bQ2JO4!s[+Q3ag01R@S3cp,6dvalidg01SUS3dQ2NQ3b!#4{$2Q3aQ2[!t'+f1g01TjS3ef1!#7j$f!sz2V=S3g!sz+f!tm$h!so,3f!s2&!#7{&!#A1-11!#@y/HfGO2Q38!#9%&!#8w-012000S3i!#7T$3BQ!s1&O2Q3DQ3ig01WRS3j!tv$!uB$!u9+!#5P%k!s9+g01XfS3l!#4s$Z:S3mf1O1Q3i!~#$2Q3iO4!|E1!y_3J2a2i2K2r2!{W3J12K!sT3L2a1!sN3L12F!sN1O3O3!#Xb$!y<$!#\uB2nf2!#\k&!#Ga3!#Lp%3S3nO2S3oO2O2O2i2M2g'!{@$MO2!#Qt$!#Qo$i2N1r!s1$NO6i2O1!#FX$OQ2:Q22Q1lQ22!#AM$p!#WA$Q2Ff0O3!sC$!s6%!#RB1<O4!sG%!#U;'!|J+Q!#Tq,=O3S3qQ!#ToIQ!#TL0Af@!#I$%?O2S3r!#TL&S3s!uS/S3t!#8v%1!#Ii;!s\$u!|D$!#;h'!#K,C=Q2NQ!#Qp1!#Qe$Y!#N2G!sR%!#N^H!#=D$!#N#:Q2jQ!#KF+!#K;D!#K'0LfKO2Q3;Q3?!#B|53Z!#7{R!#7oL!#7cL!#7W>!#7R&S3v!#7U9Q!#7P-!#733Q3^Q!#6m13af6!#6b<BO4S3w!yD$S3x!#5i-Q!#6`,Q!#6[%w!#6[0!#6B0Q!#6,ZKfJ!#6,Cy!#6,+y!#6,-yQ!#6$,!#5p,Q3lQ30Q!#5f&y!#5f&y!#5f@!#5ZD!#5T6S3z!#5W;!#4`&!#4Z6!#4U+P3EnwpB112Pf1!#469;O4S3{Q23O3g01[MS3|!#4?-!#Ah+C!#;y$!#4P3<O3!#4MY@f?!#3d%>O2S3}!#4M+~!uF/!zc[!z[;AO4!#4v%!vmN!tP'~!uq,2f=!uq\Af@Q3rf2f1O=Q!#A\3Q!#AW&!#7+2AO2S40!#7+'nO3!u{B3x!#;|T4O6Q3nO2S41!v41f0!up&4f?!yD$\dS4!s7$@!v=$!v$XEfD!uS&CO2S43f0f5!v2PEO2S44!v2N!y/<FO4S45!y2E1000!zY'!ujXDfC!u3&BO2f@f4O=g01]BS46!ulKDO2S47!ulgE!{u5!y?JB!y?&!v>/fCg01]\S48!u7<43!u,'43!u,9!tp2DO4S49!uA649!sp&S4:!u3'S4;!u6H43fAO6S4<Q!#DP8C!#DP&4=O2S4>O2S4?O!#Cq$=Q43O2Q48Q1hQ4?g01^7S4@Q48Q4;Q4>!uA$lQ3^Q4:O2i2Q2_!#<z$Q!sI$<Q4=f<f;O4!s$'!sC%f5f0O6i2R1!sT%Rf1f0O!#Gh$00001012!#8^%!sF%!#4U-O!#R\$P!#85%3{g01^SS4A!}`$_3f<f0O2!uc%g01`\S4B!#Eh3g01aoS4C!sZ$cDS4D!#8Z-3tQ3v!#74Y3z!#6mWs!{p&1Ff2f>!#6m[BfA!|F&@O2!#6t%!#HGA5O3!vi$?f0f4O3O2i2S3mo!#J<$Si2T2s!s2%TS4E!#G7JA!#G7~!#G7~!#G71PfO!#G7~!#G7~!#G7/!#?AZ!#FN?45!#FNwOfN!#FNB4F!#FN'!s1&!#FN$4F!#FNG4F!#FN%4F!#FNv!#F=Q!#?T,@O3Q!#?O$A!#?O\FfEQ47!#?E%!~[B3!~[-8O3S4G!tr&S!~Q%!~NKE!~N~!~N~!~N4TfS!~N~!~N~!~N~!~N+!#@=2JO4!~_xSfRO2S4H!~bBI!~b,I!~b/I!~bII!~b'I!~b~!~bK!$B<&U2s1!s:$U!#K+]43fA!#H9%daQ11fFfEfDfCfBf5Q1A!}Y~!}YzQ4H!}J~!}J~!}J-S4J!}K&!#OX<f2!#LQI!}]PHO4S4K!}`xQfP!#=ACL!}],L!}]/L!}]IL!}]'L!}]~!#OrM1!#Or5!s-&!~+&f7f;f0fAf@f?f>f=f!|<%FQ2?!#NA%!#KW22O4Q4C!#Ik[JfIQ1J!#Id%!$Ml84O2S4MQ1AO5Q!$Mg0SO3Q1Kf5Q!$MS26O4fJO3Q!$MK-Q1PQ1Rf6!s|&7O2S4NQ1AfMO8Q!$L^I8O2f7!#nn;9O4S4OQ1W!#@#$!#S'5:O4S4P!{R:OO4S4QO2!#A~$3^!sM:PO4S4RO!sH$!tV%3ef0O1Q2NO3i2V1c!x9$VS4SQ1l!}%$NO2!sm4;O4f0!uA+!$842;O4!sv$Q28!u>7<O4S4TQ3^!#C&B>!#C&,=O3!#970!#7D02Q2RQ2S!$//2f=O4S4U!}?%!$@Q==O6!$@N5=Q1WO4!#~~2!#C]~!#C]s`f_O2S4V!#9<~!#9<~<!#CXrf5!#8\hQ4V!#8MAW!#8M+W!#8M-W!#8MHW!#8M&W!#C+~!#C+8!#d+'!#7~$O6!~s%g01fB!#7N5!#77$!#5P6!$5X&!$P;9!$\H2fSfRf<fPf;f:Q1Af9fHf7!xb$!#>l$uQ2nO3g01gWQ2=!xx$=!$RO$Q1Ef0f0f?i2W1o!wU%W!wU'I00i2X1e!u<$XQ3}Q2\!#4m'Ef>f1!#3o$1Ef?!#?p$8Q1Ef@!s~$Kf@!#8p30O4S4XfUO3!sy$Gf9f3f0!vE&Rf0O1pB212Ri2Y1E!s;$Y!sO&4f8OJQ2@g01h4S4Y!vl&Q34Q1Cg01iES4Z!#9DA2CO5S4[fSO3f;f:O4!sv%jXS4\!w]0!w97f<O6!#B^&2g01kkS4]f;!uY4<O4S4^!#:,$2!#fC&Kf;Q4^fP!s5&7!$=?&!$8B4<O4O1S4_g01mBS4`!sA03O2Q1AO2g01nWS4aO2!su/g0200S4b!t:$O2Q!$c0@f<O6O2Q!$c+4Q1AO4S4cO2fRO2Q1afRg021CS4d!#@R&!s$%Q2@Q!wO2Q!wJD3uO5S4efTO3!#ff$!sl$!wEF=!wE-Q4]f<!w@4=O4S4f!w@4<Q4ffQ!w@E=!w@%gQ!w;0=!w;+Q!w63Q4b!t'$!w1E=O6S4hO2Q!vt$S!vt%SQ!vo1!#=kB?!#=k,>!#=kX>O4S4i!#=kC>!#=k7>!#=k~!#=k~!#=k+af`O2S4j!#=k~!#=k~!#=ks!#E93C!$Nl$!#=}fj!#=}Ak!#=}+k!#=}-k!#=}Hk!#=}&k!#=}~!#=}If0!#5`UrO5S4lfVO3f>f=!#5`L@!#5`1?!#5`3@O4S4m!#5`3?Q4mfT!#5`D@!#5`$n!#5`0@!#5`@?Q4m!#5`D@O6!#5]&V!#5]$V!#5]3!u|IA!u|2!#?S4AO4S4o!u|4@Q4ofU!u|EA!u|%p!u|1A!u|A@Q4o!u|EA!u|,W!u|%W!u|0!#8YBC!#8Y,B!#8YXBO4S4q!#8YCB!#8Y7B!#8Y~!#8Y~!#8Y+efdO2S4r!#8Y~!#8Y~!#8Y~!#8Y$G!#8Ylr!#8YAs!#8Y+s!#8Y-s!#8YHs!#8Y&s!#8Y~!#8YM!#4mEC!#4m1C!#4m3DO4S4t!#4m3CQ4tfX!#4mDD!#4m$u!#4m0D!#4m@CQ4t!#4mDD!#4m+Z!#4m$Z!#4m1!uO-D!uO4EO4S4v!uO4DQ4vfY!uOEE!uO%w!uO1E!uOADQ4v!uOEE!uO,[!uO%[!uO-!#7<BG!#7<,F!#7<XFO4S4x!#7<CF!#7<7F!#7<~!#7<~!#7<+ifhO2S4y!#7<~!#7<~!#7<~!#7<$K!#7<ly!#7<Az!#7<+z!#7<-z!#7<Hz!#7<&z!#7<~!#7<L!#4@'F!#4@3GO4S4{!#4@3G!sO4HO4S4|f\!#4TDH!#4T$}!#4T0H!#4T@GQ4|!#4TDH!#4T+^!#4T$^!#4T/!u2$H!u24IO4S4~f]!u2EI!u2$50!u21I!u2AHQ4~!u2EI!u2,!%=X$f_!u2+!#6^BK!#6^,J!#6^XJO4S51!#6^CJ!#6^7J!#6^~!#6^~!#6^+mflO2S52!#6^~!#6^~!#6^t4Q!#6Mi5!$$dA53!#6M'!s1&!#6M$53!#6MG5!$x8$2Q53!#6M~!#6MMKfJ!#3j3KO4S54f_!#3jDL!#3j$5!#3j0L!#3j@K!t?4L!%+-$!#3{@L!#3{+b!#3{$b!#3{,!tvAM!tv%6!tv1M!tvAL!tv4MO4S57!tyEM!ty,c!ty%c!ty&!#5tBO!#5t,N!#5tXNO4S58!#5tCN!#5t7N!#5t~!#5t~!#5t+qfpO2S59!#ET~!#ET~!#ET~!#ET$SO4S5:!#60j9!#60A;!#60+;!#60-;!#60H;!#60&;!#60~!#60M!#3m=O!#3m$<!#3m0O!#3m@O!#3m3PO4S5=!#3mDP!#3m+f!#3m$f!#3m'!t21P!t24QO4S5>!t2EQO6S5?!t5'g!t5%g!t5$!#4zBS!#4z,R!#4zXRO4S5@!#4zCR!#4z7R!#4z~!#4z~!#4z+uftO2S5A!#4z~!#4z~!#4z~!#4z$W!#SPk5A!#4wAB!#4w+B!#4w-B!#4wHB!#4w&B!#4w~!#4wU4bfR!~~4SO4S5C!~~ES!#42+i!~{%j!~{$g022[fUfTg024:S5Dg024US5E!st/!#e'8UO6Q2@g025lS5F!tb-!#rM$g027?S5!$F,0fU!#vx$!%b7$!#7A5U!#7A$H!th$8XS5I!t#1!vQ%fAO3fLO4g029mS5J!t{/!$Eo;UO2S5KfTO6fB!#g\GV!#g\$!v&GW!sQ&!u}/W!#Hf$!ux3W!uxBW!ux%LO2Q!us0WO3S5MO!#TkGY!#7y,XO3O2S5N!#7|TXO4S5O!#7|CX!#7|7X!#7|~!#7|~!#7|+{fzO2S5P!#7|~!#7|~!#7|~!#7|$]!#7|lP!#7|AQ!#7|+Q!#7|-Q!#7|HQ!#7|&Q!#7|~!#7|L!#3[FY!#3[5Z!#3[8Z!#3[AZ!#3[$R!#3[2ZO3S5S!#3[&!t:2[!t:9[!t:B[O4O1!t73[!#7a$!#4gB]!#4g,\!#4g$T!#4gT\O4S5!$RmD\!#4g7\!#4g~!#4g~!#4g'p+01@f~O2S5V!#4j~!#4j~!#4j~!#4j$aO4S5W!#4mj!$S,A5X!#4m+X!#4m-X!#4mHX!#4m&X!#4m~!#4mM!#3--]!#3-8^!#3-A^!#3-6^!#3-&!sv5_!svB_!sv7_O3!#3|Da!#3|,`!#3|$Y!#3|T`O4S5Z!#3|C`!#3|7`!#3|~!#3|~!#3|/Dp+01CO2S5[!#4#~!#4#~!#4#~!#4#$e!#Akl[!#3|A\!#3|+\!#3|-\!#3|H\!#3|&\!#3|~!#3|MG!#7i3!~p@b!#A+$]!~s3b!~s%!s`>c!s`%^!s`3cO!%]?Ce!#3S,d!#3S$_!#3STdO4S5`!#3SCd!#3S7d!#3S~!#3S~!#3S/Hp+01GO2S5a!#3S~!#3S~!#3S~!#3S$i!#3Sla!#3SAb!#3S+b!#3S-b!#3SHb!#3S&b!#_>~!#_>O!~Z9e!#?-6fO3f=!#NtGg!$DZ'!$~H5h!$~H'@g02;=S5c!sG5!sB$<TS5d!sB:=nS5e!sB:?FS5f!sB:@^S5g!u8Eh!#`g&B5S5h!so0!$#P$2Q22g02CMS5i!#bp3hO4O1!%_,%2DeS5j!v&&!#592hO4S5kQ!$~I&11Q5kg02E?S5l!sy5!#a0%!s$,!#7-Bj!#7-,i!#7-$m!#7-TiO4S5n!#7-Ci!#7-7i!#7-~!#7-~!#7-/Mp+01LO2S5o!#7-~!#7-~!#7-~!#7-$n!#7-lo!#7-Ap!#7-+p!#7--p!#7-Hp!#7-&p!$Cp~!$CpO!#6#5j!#6#+Q!#5z2k!#C}$!#5u2!s='e!s=9f!s=9!#5fEk!#_n%!#5a-k!#5a,Q!#5\5k!#5\'Q!#5W;kO4S5q!#5W/qQ!#5R2k!#5R8!v45l!v49l!v49l!v49l!v4Ml!v46l!v4BlO4S5r!v7D!sM$s!v70s!v74!sK$t!v:3!#8dBn!#8d,m!#8d$u!#8dTmO4S5v!#8dCm!#8d7m!#8d~!#8d~!#8d/Qp+01PO2S5w!#8d~!#8d~!#8d~!#8d$r!#8dlw!#8dAx!#8d+x!#8d-x!#8dHx!#8d&x!#UA~!#UAM!#541n!#548o!#548o!#548o!#54Lo!#545o!#54Ao!#8BEoO4S5y!#51/y!#513o!#8B4!us7p!us9p!us9p!usMp!us6p!usBpO4S5z!uvD!sM${!uv0{!uv4!sK$|!uy1!#8#Br!#8#,q!#8#$}!#8#TqO4S5~!#8#Cq!#8#7q!#8#~!#8#~!#8#/Up+01TO2S60!#8#~!#8#~!#8#~!#8#$v!#8#k60!#8#@61!#8#'!s1&!#8#$61!#8#G61!#8#%61!#8#~!#8#M!#4s1r!#4s8s!#4s8s!#4sLs!#4s5s!#4sAsO4S62!#4sC!sM$3!#4s-63!#4s3s!#7k2g02FR!%Ia+2DKp,6DK_pos!%Bt%6FK_rng!$<f,p,6HB0_nnp,5DW_geQ1Ap+01AO!&'c$7g02GhS64p!%CS&2S65Q4cO2S66!#]z%!s4%7!#9;$66Q67!#6KBw!#6K,vO3O2S68!#6KTvO4S69!#6KCv!#6K7v!#6K~!#6K~!#6K/Zp+01YO2S6:!#6K~!#6K~!#6K~!#6K${!#6Kl:!#6KA!$WK+6!$WK-6!$WKH6!$WK&6!$WK~!$WKM!~'$g02HE!&u}'x!#5'3yO4S6<O3!~l'bfxQ6<!#4@%I^S6=!#6K/!sm%zf;O5!sX'!$X4-zO3O2!$Jm%z!t:4{O4S6!$VmE{!%QE$1g02K6S6?!#4<+!#3Y@|!&c}%!#3V>|!#3V7|!#3V7S6@!#3Y~!#3Yv`p+01_O2S6!$V,~!$V,~2<!#9h4}O3S6B!#9k'|!#9k$C!#9k-S6DQ2Q!sa,2@g02LNS6E!%o{G!#>f9!#<[-+01!s'$@f~f2f1f0O@!tr&3a!~q-!#4m0Q3\!yy&2O3S6FO4g02MiS6G!s=,O4S6H!#5Z>!tD$O4O2O3g02NFS6I!s9$Q6F!#Lm%!$Q[H!sV$f1O6S6J!#3D%!v\&i2Z1p!s1$ZS6K!#7x~!uD%B!#7{l!$ZOA6!%y8+6!%y8-6!%y8H6!%y8&6L!#7{~!#7{Gg02O_S6M!#5e-6@!{Y/Q6B!%Q3T!$Wf$~O2S6NO5p+01VO3!{F$4!ypG6Nf1O6!ye1Q6DQ6Kg02Q6p+01Tf|f{fRfdO5!t|&6C!~=,2f~!#E#'!~I$!uB&!sD%3!{c%3!uNZ!#G5$2S6O!uQ%XO3f3f2!uQJOf3O6!&T@-!su%!&;m%!{/$Q1F!u2&!t-$B!u521p+01DO3S6P!u8^EO2S6Q!u8%\O3S6Rf1f6!u;JQ!wf'1!yf+!u$&!uE/2?!uE%!ya+1!uY'D!u9&!u6-6R!s:$!y9LQ!si%!y<+Q48!t10C!s'$O3S6S!vD^DO2S6T!vD%[O3!t#+BO4S6U!twHT!tW%6Q48Q6SQ6UQ1l!tr'O2fsO4f]O4!&PP$!uA$R!s20!&PW0!~F$!s/%!sF%!|1/O9!#>m0!#N182@Q!#:_oX!x`$p+01@!#:b4!#9{DA!#9{$Q!#9v$A!#9v+!#9F2!#Aj~!#Ajsap+01`O!%5`~!%5`z!#=@~!#=@$DO4O2S6V!#=Cf!w?3b!wD$O2S6W!#=[A!$R?+6!$R?-6!$R?H6!$R?&6!$R?~!$R?M!{U%!&[=0!~R|[p!$MR'!#L_+3f2O4S6Y!#FFSQ6YO3S6ZO4Q!#FB&!s9$O4S6[Q6V!~|+DQ6Z!#EtQZ!#Et&\O2S6]!#3W0!#3I~!#3ISQ6W!#34~!#34e!~x~!~x&G!~x%^!~xwep+01dO!%A~A6_!~u,_!~u/_!~uI_!~u'_!~u~!~uI!#G>&]!~`w\p+0!#AY%!~`,4f!}j$`f2f1!~`R`O3S6a!~`0`!~`%b!yKCE!#?$/EQ6a!#3&QaO2f2O6S6c!#Aj14!~2&Q2Sf4!yK'O2S6d!#[6&!'0<-S!&Ag35O4S6eO4O3S6f!#3i0!'WHD5O7!#@X~!#@XJ!|J%!#@X~!#@Xg!#4J~!#4J$!%^Yk!w$3ip+01h!#4GCg!#4G+g!#4G-g!#4GHg!#4G&g!#@>~!#@>L!#4?r^p+01Gp+01F!#4?+6!}9%hf4f3!#4?QhO3S6i!#4?/h!#4?$jQ6^!#3u'GQ6i!#3u%!uHs_p!$\B'!uH,7f6O4S6kf5f4!uHRkO3S6l!uH0k!uH%m!{bCH!#6a/HQ6l!#6_N!tQ+!u<+8f7!#5l$nO2f6O6S6o!#xpB9O3S6pQ!&l>2S6q!#7J+8!#7J-r!#7J65Q1Ef9O2S6s!#7T39O4S6t!tf%u!#7TR9!#7T~!#7TLjp+01i!#7T~!#7T~!#7TmO!#7Tzmp+01l!#7TCv!#7T+v!#7T-v!#7THv!#7T&v!#7T~!#7TI!sQ%f0!#55pap+01Jp+01I!~w,9f8O4S6wf7f6!#55$!#`JX!#3z5:!~?%xO3S6yO2!#`b$bO3!#4;$Q2!%A-GQ6y!$bJ&R[S6z!#>a1Q6y!sq%17!#z/A!so%!sJA!sy$O6!#9Q$!$2a$4]f8!#{J2!sM%4S6!%si2!$WN$bf8Q6{O2Q4b!w8$!s3$!$WN%!$36&!#8`+!v=$|!so$S6}!sE'|!#6W'3S6~!#;2%}!u~%T6S7!$Xc&!#|+1!wL6;f:O4S71O3S72!'6g%O1!se'!'c~>72O4O3S73!sM@p+01L!sO%4O3!#hq&!t~$~!t4&7!$5_$!s@,12g02TOS75g02UdS76!tU>6yO4O3Q!sJ?!wW'77O!$g{$W6S78Q6{!wF$f8!$Xm4!xQ+!#=`>!vN$!wp+71O3O4S79!#5`BL!#=R/LQ72!#=R`<f;O4S7:O3O2S7;f:O6S7<!#=U:3qQ!#|Q&<!sX%=!#=U/7>!#=U+<!#=U,7?!#=U53u!#=K3=O4S7@!x_%A!#=KR=!#=K~!#=KLnp+01m!#=K~!#=K~!#=KmS!#=Ky21p+020!#=KB7!%Y?+7!%Y?-7!%Y?H7!%Y?&7B!#=K~!#=KO!#=Q'!#<5S7;!#;h$dO3!#<%$!#;hJ!#384=f<O4S7CO3S7DO6S7!yO$!#<'2NQ7D!#<'J!sm%F!#<-EN!#<-3;!#<-6NO4S7G!#<-9;Q7G!#<-'M!s3$!#<-:!u[%H!#<-$7I!#9h&H!#<-,7JO2S7KQ2@Q7I!s+$!#<+L>!#5F$LO3S7M!#<+PMO4S7NO3S7O!#</COO4S7PO3S7Q!#<207J!uH'O!#<23Q75!#;\?!xM$S7R!#<'E!wT$SO3O3Q78Q7G!w>$f;!#;~:!zTG7M!$Mt$!z43O!v8$!z4JM!#C9GO!z14<!z17!w'$T!z1:<Q7T!z1+N!s3$!z1<!x|$U!z1&V!wg'U!z1/W!t_%7V!z-R?f>O4S7XO3S7Y!z-QY!#=&$Z!z'DP!sO%[!z$2W!u?'Z!z$E7N!yk37P!yT+T!va$!#?d$O!#BRSY!#BR/X!#BR$\!#:gBP!#BR/PQ7YO!#BR_@f?O4S7]O3S7^O2f>O6S7_!#Y%BA!$Rs,@O3!#Y/17`!#BX+@!#BX-a!#BX540!#BX3AO4S7b!x'%c!#BXRA!#BX~!#BXK22p+021!#BX~!#BX~!#BXmW!#BXz5p+024!#BXCd!#BX+d!#BX-d!#BXHd!#BX&d!#BX~!#BXX!#:<G^O6S7e!#:?6R!~m6Af@O4S7fO3S7g!#:\KgO6S7h!#:_ER!#:_3?!#:_6RO4S7i!#:_9?Q7i!#:_'Q!s3$!#:_;!u>$j!#:_%k!#8F&j!#:_-lO2S7mQ2@Q7k!#:bQB!#4X$nO3S7o!#:bPoO4S7pO3S7q!#:eCSO4S7rO3S7s!#:h1l!uH'q!#AjUgO4S7t!#AjE!wT$u!#;<'i!w>$f?!#;<8!y{3!ub%!y^Jo!#A<GS!y[4@!y[7!vU$v!y[:@Q7v!y[+R!s3$!y[<!xN$w!y[&x!w9'w!y[/y!#A<%x!yXRCfBO4S7zO3S7{!yXQ{!#;f$|!yUDT!sO%}!yR2y!u?'|!#A<Ep!#A<3r!x~+v!va$!#>E$O!#A:Q{!#A:/z!#A:$~!#9IBT!#A:/TQ7{O!#A:_DfCO4S80O3S81O2fBO6S8!$|TCE!#A:,D!#A:383!#A:+D!#A:,84!#A:64!#A:3EO4S85!x%$86!#A:RE!#A:~!#A:L6p+025!#A:~!#A:~!#A:m[O4S87!#A=x9p+028!#A=B88!#A='!s1&!#A=$88!#A=G88!#A=%88!#A=~!#A=X!#9i2UQ81!#9iJ!~k5EfDO4S89O3S8:O6S8;!#:1EV!#:13C!#:16VO4S8<!#:19CQ8<!#:1'U!s3$!#:1:!tl%=!#:1$8>!sE&8=!#:1,8?O2S8@Q2@Q8>!#:4QF!#4+$AO3S8B!#:4O8BO4S8CO3S8D!#:7CWO4S8EO3S8F!#::08!'Z[&8D!#@fT8:O4S8G!#@fE!wT$H!#:f&8<!w>$fC!#:f7!y_D8B!#@JGW!y?4D!y?7!v9$I!y?:DQ8I!y?+V!s3$!y?<!x2$J!y?&K!vu'J!y?/L!t_%8K!y<RGfFO4S8MO3S8N!y<QN!#:v$!#aeDX!sO%P!y62L!u?'!#abE8C!xy38E!xb+I!va$!#=U$!#@HO!uh$!w,,MO3O4S8Q!#8WBXO4S8R!#@K,XQ8N!#@K`HfGO4S8SO3S8TO2fFO6S8U!#@KBI!#@K,H!#@K4V!#@K+H!#@K-W!$4h;IO2S8X!#@U3IO4S8!#`?$8Z!#@URI!#@U~!#@UL:p+029!#@U~!#@U~!#@Um_O4S8[!#@Ux=p+02<!#@UC!%|t+8!%|t-8!%|tH8!%|t&8\!#@U~!#@UX!#9ZETO6S8]!#9]EY!#9]3G!#9]6ZO4S8^!#9]9GQ8^!#9]'Y!s3$!#9]:!#4;'IfHO4S8_O3S8`!#9l%a!#7S&`!#9l-bO2S8cQ2@Q8a!#9oQJ!#3\$dO3S8e!#9oPeO4S8fO3S8g!#9rC[O4S8hO3S8i!#9u1b!uH'g!#@,T!uE+!vC%jO4S8k!#@;E!wq$l!#:W'^!w[$fG!#:W7!x`%H!x`7!uK$m!x`:HQ8m!x`+Z!s3$!#??;!wD$n!xQ&o!v/'n!xQ/p!#??%o!xNRKfJO4S8qO3S8r!xNQr!#9`$s!xKD\!sO%t!xH2p!u?'s!#??Ef!#??3h!wf+m!va$!#<I$!#?=Nr!#?=/q!#?=$u!#7?B\O4S8v!#?=,\Q8r!#?=`LfKO4S8wO3S8xO2fJO6S8y!#?=BM!#?=,L!#?=4z!#?=+L!#?=-{!#?=;MO2S8|!#?=3MO4S8}!x2%~!#?=RM!#?=~!#?=L>p+02=!#?=~!#?=~!#?=mcO4S90!#?=xAp+02@!#?=B9!%Uo+9!%Uo-9!%UoH9!%Uo&91!#?=~!#?=Y!#8^&J!#8^6]O4S92!#8^9K!sX7^O4S93!#8u']Q93!#>WEMfLO4S94O3S95!#9+$9!+'S&95!#9+,97O2S98Q2@Q96!#9/QN!~v$99O3S9:!#9/O9:O4S9;O3S9<!#92C_O4S9=O3S9>!#95097!uH'<!#>W]!vC%?O4S9@!#>WE!wV$A!#9o&93!w[$fK!#9o5!xC%L!xC7!uI$B!xC+^Q9B!xC=!w#%C!x4&D!uj'C!x4/E!tD%9D!x1ROfNO4S9FO3S9G!x1QGO!vW$H!x-D`!sO%I!x'2E!u?'H!x'E9;!w`39=!wI+B!va$!#;F$!#>8K!ud$!w%,FO3O4S9J!#6:B`O4S9K!#>8,`Q9G!#>8`PfOO4S9LO3S9MO2fNO6S9N!#>8BQ!#>8,P!#>839O!#>8+P!#>8,9P!#>8;QO2S9Q!#>83QO4S9R!x0%S!#>8RQ!#>8~!#>8LBp+02A!#>8~!#>8~!#>8mgO4S9T!#>8xEp+02D!#>8CU!#>8+U!#>8-U!#>8HU!#>8&U!#>8~!#>8[!#8A$N!#8A6aO4S9V!#8A'`Q9V!#=^EQfPO4S9WO3S9X!#8P%Y!#67&X!#8P-ZO2S9[Q2@Q9Y!#8SQR!~D%\O3S9]!#8SP]O4S9^O3S9_!#8VCcO4S9`O3S9a!#8Y1Z!uH'_!#=^^!v;$bO4S9c!#=^E!sO$d!#9;&!ww6!sG$e!x%$!':~$!#9R+!#=:5!v[$!+1J$S9g!uF'f!wh/h!#=:%g!weR!'8r$9iO3S9j!weQj!#7_$k!wbDd!sO%l!w_2h!u?'k!#=:E^!#=:3`!v}>!x|$m!w/$!#:_$!#=OJj!#=O/!v4$nO4S9o!#5TBdO4S9p!#=R,dQ9j!#=R`TfSO4S9qO3S9rO2fRO6S9s!#=RBU!#=R,T!#=R4t!#=R+T!#=R-u!#=R55K!#=H3UO4S9v!x>%w!#=HRU!#=H~!#=HLFp+02E!#=H~!#=H~!#=HmkO4S9x!#=HxIp+02H!#=HC!,:~+9!,:~-9!,:~H9!,:~&9y!$H_~!$H_Y!#7n4!~%$z!#7n%{!#5U&z!#7n+!#OE-!#=F4UfTO4S9|O3S9}!sl&~!#8>QV!}y$:0O3S:1!#8>O:1O4S:2O3S:!$urDgO4S:4O3S:5!#8D0!uj&}!uj,!s9&:3!#=5^|O3S:6O4S:7!#=5EfO4S:8!#96=fO4p+01efS!#931!w^/!vc%9!u,$!wLRWfVO4S::O3S:;!wLQ;O!vu$!#X$DhO4S:=O3S:>!wI7:9!wI5!#X8E:2!v~3:4!vg>!xv$?!vq$!#:+$!#<uG!v2$!w-,!vE$@O4S:A!#5%B!uk$B!#<u,hQ:;!#<u`XfWO4S:CO3S:DO2fVO6S:E!#<u7!'CS%!#<[&:F!#<[+!#Gu+2S:G!#S/;YO2S:H!#<e3YO4S:IO4S:JO3S:K!#<hRY!#<h~!#<hLJp+02I!#<h~!#<h~!#<hmoO4S:L!#<hxMp+02L!#<hB:M!#<h'!s1&!#<h$:M!#<hG:M!#<h%:M!#S2~!#S2^!#3F+CO3!#7KVYfXO4S:NO3S:O!#7KPOO4S:PO3S:Q!#7NCjO4S:RO3S:S!#7N6!u=,NO3!#7Y3!tU@!uI5Z!#3P$TO3O4S:UO!#<bE:P!#8?3R!#8?=!uD$Vp+01ifW!#8?/!uB0T!uBe[fZO4S:WO3S:XO4!uBHU!#>[EkO4S:Y!uY>!sG$Z!uc$!'Ts$!#:pFX!#:p/W!wG%[!#3-BlO4S:\!#:m,lQ:X!#:m`\f[O4S:]O3S:^O2fZO6S:!$rB8!'IY%!#:m'!$r$,\!#:m-a!#:m;]O2!#:j3]O4S:!$r/$:!$r/S]!#:g~!#:gLNp+02M!#:g~!#:g~!#:gl2!{,$dO2S:e!#:jvQp+02!,-iC:f!#:j+f!#:j-f!#:jHf!#:j&f!#:j~!#:jh]!#67d]f!$5G$:gO4S:h!#67%S:i!#6:@h!#6:EnO4S:j!#6:=!sG$kp+01m!'Vy$Q!#OPQ!u<+^f]O4O3O!%FdFoO4S:l!te>!sG$m!to$!+?}'!#7w@!t_5_f^O4S:nO3S:o!#8</n!#8<$p!|[C0O4S:q!#8<+20Q:o!#8<``f_!xZ%rO2f^O6S:!#aw8!'Mn%!#89'!#a],`!#89-u!#89;aO2S:v!#8<3aO4S:wO4S:xO3S:y!#8?Ra!#8?~!#8?LRp+02Q!#8?~!#8?~!#8?m7O4S:z!#L$xUp+02T!#8<C{!#8<+{!#8<-{!#8<H{!#8<&{!#8<~!#8<[!#5`B:rO4S:|!#5LD21O4S:}!#5L<22O4S:~!sQ$!+?S'!#5LRb!~@$;0O3S;1!#5L-;0O3O4Q:e!#4|'3Q;1O!#[GH!t65cfbO4S;2O3S;3!t60!&Om$;4!zxC4O4S;5!#6\,4Q;3!#6Z^dfcO4O3O2fbO6S;6!#6W8_!#6W/;7!#6W+d!#6W,;8!#6W;e!#Gj5eO4S;9O4O3S;:!#6QRe!#6Q~!#6QLV!~Q$!#6Q~!#6Q~!#6Qm;O4S;;!#6QxYp+02XO2S;<!#6T@;=!#6T'!s1&!#6T$;=!#6TG;=!#6T%;=!%lx~!%lxR!#3mSefdO4S;>O!#3j0!s6%!x6B6!%,`-27!t+6f!}o%?O3S;@!#4%^gffO4S;AO3S;BO2feO6fS!${B229!'Pp%Q12Q1Dg02XJS;C!#3P0iO4Q!s:2p+02:O4!$Iv/B!s\5!s:2!s\&S;D!s_/!#9l1!s_$!#:$5!s_$E!s_+2<Q1D!{<'O2S;Fg02Y]S;G!u36G!st9H!tU/!&y:2iO4!s:3!s_+I!s_-g02[0S;J!tE6J!sd9K!sd1\ES;!uy6;!uy:M!sd1]YS;N!sd6N!sd9O!sd1_0S;P!sd6P!sd9Q!sd1`CS;R!sd6R!sd9S!w5/!'Z[5iO4O!s?7!z''1S;TO3!#eu;!t6+!%V?$O1S;V!sP9fjO4S;W!sg7;O4S;X!#3P&O2!s$5!#=Y8m!#=Y-!#=V+i!#=V+!#=S;jO2S;Y!#=V3jO4O!-E=+!#=PKj!#=P~!#=PL[p+02Z!#=P~!#=P~!#=Pm@O4S;Z!#=Px^p+02]!#L{B;[!#=M+[!#=M-[!#=MH[!#=M&[!&U5~!&U5M2Q1D!#:/2fk!#:C8<!#:C@l!#:C8=O4S;\!#8l/r!#:26!sN$!+rF&2Q;F!#9a2!t/$!#9u5!s_$^!t/0t!#9d6!sN$_!sN/!#9_2l!#9_8!s_$`!s_0L!s_6!uI:a!s_0N!s_6N!s_9b!s_0P!s_6P!s_9c!s_0R!s_6R!s_9d!#9KAl!#9K==O4O1!#9HA!t3$e!#x#05v!sP7>O4S;f!#91@!zF;m!zF9!sy$g!uX/!#Ac2m!#Ac8!s_$h!zW?m!zW9!s_$i!zW0l!s_5!zh6!s_$j!zh?m!zh9!s_$k!zh?m!zh9!s_$l!zh?m!zh9!s_$m!zh?m!zh9!s_$n!zh?m!zh9!s_$o!zhBm!zh>>!#A5$p!zk/;f!#@v'q!z~9fnO4S;r!zk7?O4S;s!zk=!#@t8u!#@t8m!#@tEn!#WI5n!#@qXn!#@q~!#@qL_p+02^!#@q~!#@q~!#@qmDO4S;t!#@qxbp+02a!#@qCu!#@q+u!#@q-u!#@qHu!#@q&u!#@q~!#@qP!#8s4o!#8s8@O4S;v!#7Y/z!#8b6AO4S;w!#8b>p!#8b8!s_$x!t/0|!#8Q6!sN$y!#8Q>p!#8Q8!s_$z!#8Q>p!#8Q8!s_${!#8Q>p!#8Q8!s_$|!#8Q>p!#8Q8!s_$}!#8Q>p!#8Q8!s_$~!#8QAp!#8Q=A!#@;EAO4S<0!#@;1~!sP7BO4S<1!#8N>!tu'!#?X2qO4S<2!yw7!sz$3!yw?!sb$!yz8!sb$5!yz0l!sb66!z67B!#IZ0!z33!s_$7!z67!tC$8!z6?!sb$9!z97!sb$:!z9?!sb$;!z<7!sb$<!z<?q!z<9!s_$=!z<?q!z<9!s_$>!z<Bq!z<>BO4O1S<?!z?/<1!#?g&<@!zR9frO4S<A!z?7CO4S<B!z?;!#?e8}!#?e-S<C!#?h+q!#p6,<D!#?k;r!#?k5r!#?k$S<E!#?nRr!#?n~!#?nLcp+02b!#?n~!#?n~!#?nmHO4S<F!#?nx!s'$e!#?nB<G!#?n'!s1&!#?n$<G!#?nG<G!#?n%<G!#?n~!#?nR6!#8<7D!#6t,!#895tO4S<H!#896E!#7U0!#862!s_$I!#866E!#86@!s_$J!#866!s_3L!s_6K!#836!s_3N!s_6L!#806!s_3P!s_4!#8,6!s\3R!s\6R!s\C!#8#5t!#8#=E!#?=EEO4S<M!#?=0!#882uO4S<N!sd7FO4S<O!#88<!yX;!sx$P!yX7F!yXA!s_$Q!yX7F!yXA!s_$R!yX7F!yXA!s_$S!yX7F!yXA!s_$T!yX7F!yXA!s_$U!y[7F!y[A!s_$V!y^7F!y^Du!#>C$W!ya:F!sE%X!#>b/O!yM169!y97GO4S<Y!y99!$z'Bv!$z',u!$z'3<Z!#>c+u!#>c-!/^o<v!#>c5v!#>c&\!#>cRv!#>c~!#>cLgp+02f!#>c~!#>c~!#>cmLO4S<]!#>cxjp+02i!#>cC^!#>c+^!#>c-^!#>cH^!#>c&^!#>c~!#>cO!#7d5w!#VJ8H!#7a@xO4S<_!#7a6I!#7a@!s_$`!#7a6I!#7a@!s_$a!#7a6I!#7a@!s_$b!#7a6I!#7a@x!#>;8I!#7^@x!#>;8I!#7[Cx!#>;=I!#>;EIO4S<c!#>;@yO4S<d!sd7JO4S<e!#8$:!xu;!sv$f!xu7J!xuA!s_$g!xu7J!xuA!s_$h!xu7J!xuA!s_$i!xu7J!xuA!s_$j!xx7J!xxA!s_$k!x{7J!x{Dy!x{>J!#=U$l!#=U/e!xgAzO4S<m!xg7KO4S<n!xg7!#=gBz!#=g,y!#=g4o!#=g+y!#=g-p!#=g;z!#=g5z!#=g&q!#=gRz!#=g~!#=gLkp+02j!#=g~!#=g~!#=gmPO4S<r!#=gxnp+02m!#=gC!-5++<!-5+-<!-5+H<!-5+&<s!#UL~!#ULR!#7:2{!#~68L!#77@|O4S<t!#776M!#77@!s_$u!#776M!#77@!s_$v!#776M!#77@|!#=-8M!#74@|!#=-8M!#71C|!#71=!,o2$<w!#=1A!&uN4!#7E1}O4S<x!sa7NO4S<y!#7E8!x:;!st$z!x:7N!x:A!s_${!x:7N!x:A!s_$|!x:7N!x:A!s_$}!x=7N!x=A!s_$~!x@7N!x@D}!x@>N!x@$=0!#<K/y!x+A~O4S=!xg8OO4S=2!x+5!#<IB!'}a+0f}!#<I3=!&UY,!%A3+2S=!&UY66N!#<B3~!#<B%=5!#<BR~!#<B~!#<BLop+02n!#<B~!#<B~!#<BmTO4S=6!#<Bw32p+031!#<BB=7!#<B'!s1&!#<B$=7!#<BG=7!#<B%=7!#<B~!#<BR!#6941@!$%I8P!#6P?p!'~+$S=8!#6S6Q!#6S?!sb+9!#6V6Q!#6V?!sb&!#6V6Q!#6V?!s_+R!s_C!#6=71A!#6Y=Q!#Q{EQO4S=:!#6m?p!+,b%=;!sg7RO4S=<!#6p6!wi>!su$=!wi7R!wiD!sb$>!wi7R!wiDB!wi9R!wiDB!wi9R!wiG!#~`$=?!wl:R!sE%@!wo/=<!wXDCO4S=!$##7SO4!wU3!#;EA!sv%!#;H'!u'%!#;K3B!#;K'!sG$!#;N-C!#Pq:!t$%2S=D!#;[2!u:+E!#;a$F!#;aQ!sf%!#;d~!#;dJ33p+032!#;d~!#;d~!#;dmXO4S=G!#;dx6p+035!#;dCH!#;d+H!#;d-H!#;dHH!#;d&H!#;d~!#;dS!#6@4DO!$=N7T!#6=CEO4S=I!#6=6U!#6=CE!#6=8U!#6=CE!#6=8U!#6=FE!#;$=U!#;$EU!#OrAp+01FO4S=J!sd7VO4S=K!#6N4!w$>!ss$!$%37V!w$DF!w$9V!w$DF!w$9V!w$G!#z=$=M!w':V!sE%N!#:?/K!vrDGO4S=O!vr7WO4S=P!vr1!#:@EG!#:@0F!#:@4Q!#:@/F!#:@-R!#:@>GO2S=S!#:@6G!#Nx&T!#:=UG!#:=~!#:=L7p+036!#:=~!#:=~!#:=m\O4S=U!#:=x:p+039!#:=CV!#:=+V!#:=-V!#:=HV!#:=&V!#:=~!#:=S!#5Z4HO!$P+7X!#5WCI!#5W8Y!#5WCI!#5W8Y!#5WFI!#9Y=Y!#5T$W!#9\AY!#9\EJO4S=X!sd7ZO4S=!$1]1!vE@J!vE9Z!vEDJ!vE9Z!vEG!#u^$=Z!vH:!-%E$=[!#8v/Y!v4DKO4S=\!v47[!#L70!#8qEK!#8q0J!#8q4]!#8q/J!#8q-^!#8q>KO2S=_!#8q6K!#8q&`!#8qUK!#8q~!#8qL;p+03:!#8q~!#8q~!#8qm`O4S=a!#8qx>p+03=!#8qC!,g8+=!,g8-=!,g8H=!,g8&=b!#8q~!#8qS!#4q4L!#4q8\!#4qCM!#4q8]!#4qFM!#88=]!#4n$c!#88A]!#88ENO4S=!$1m7^O4S=!$1m/!ub@N!ub9^!ubG!#ph%f!ue:^!#MR2=e!uNDOO4S=g!uN7_!#7R-!#7PEO!#7P0N!#7P4h!#7P/N!#7P-i!#7P>O!$-S4!u1&!#7M$j!#7MUO!#7M~!#7ML?p+03>!#7M~!#7M~!#7MmdO4S=k!#7MxBp+03A!#7MCl!#7M+l!#7M-l!#7MHl!#7M&l!#7M~!#7MS!#404P!#408`!#40FQ!#6l=a!#ZYEa!#6iERO4S=!$;o7bO4S=!$;o,!t|C!#kO%o!u#:b!#6-3n!tkDSO4S=p!tk7cO4S=q!wl+!#6/DS!#6/0R!#6/2!#6+/R!#6++!#6%>S!#6%8S!%+lW!s`%!#5~~!#5~KC!}~$!#5~~!#5~~!#5~mhO4S=rO2S=s!#6%vFp+03E!#6%Ct!#6%+t!#6%-t!#6%Ht!#6%&t!#6%~!#6%R!#3J8T!#5H=d!#5HEe!#5HEVO4S=u!sd7fO4S=v!uF+4!#7z$P!sN9w!~i$!t3%!s+%S!#8N6W!t`%2Q1Wf!w710!s^?2gO4S=!,j^%1W!tT7!sH$y!sy1S=zO3i2[1z!w7$[!u:'R!u:9{!u:33AQ1WQ!s|3Q=zO!/v,$[!0,0&!u0'={!tq+=w!s\1O2!v-7VO4f5O6!#L@6VO4f9!0,p'!,IW-!sD%3!s:32fO3O3S=|eQ=|f_p+02]!xh+!00s1!wR-!0-[$!%dI,8R!sD'3a!#9AEY!#9A0!-hZ$=!$~B0=~!#9G/X!#9GHY!#9G8YO4O4S>0O3S>1!#9MU!&L0~!&L0L3Ip+03H!#9M~!#9MgS>2!#9Pdf5!#9#vLp+03K!#9#B>!/=~+>!/=~->!/=~H>!/=~&>!/=~~!/=~J!s-$Z!&aG'!}_$!}{%!s6-!|k'!-L62=~Q!x;]!wj%!}7$]!}u/!%p_9p!'3I%>4Q3eQ>4O1O4S>5!xi1!12K+Q>!+1D3!xwNJ!|^$!xwD6!xw,6!xw/6!xwI6!xw'6!xwc!#>dRr!xL,!&|K$!#:g%1WQ!#:P&f!%>M$S>7Q!&QQ=p!'IK%>8!#>V08t!&PjB2lO4O3!&Pd,!tD%1!z'-!t@&!&QZA]O4O3S>!&cr$S>:!su,3a!yd@]O4S>;f2!%v|DmO4S><O2S>=O3!#:`E^!#:`0]!#L{;f3!#:WH^!#:W8^!#:W$>!#L{W^!#:T~!#:TLNp+03MO2S>?!#L~~!#L~~!#L~A!zG$6r!zJ,90Q3eQ90!#4q$@!#4q;!'K24!#4qMO!v{$!#4qCA!#4q+A!#4q-A!#4qHA!#4q&A!#4q~!#4q5i2\3Hu!1qW$\i2]3Ha!s3%]i2^3Hs!s3%^!sU$HS>B!#3S%!#:{%S>C!#5+B[O4S>!'w}$S>EO1S>F!#52&i!#52Ck!#52&S>G!#55-Q!#<;-S>H!#6++!t6%I!#4k88!,uo$!#4UBlO4S>JO2S>KO3g02aVQ><Q>;Q1Wg02c8S>L!s}0!s@$O4Q>=!1Bq$l!xN$0!'6g$2l!%=S6mO4S>M!,lZC!sQ%6O2S>NO2!#9c+aQ>NO3S>OeQ>OQ!1yc0YQ1`Q1fQ1jQ1kQ1oQ1eQ1pQ!1v:-Q!1v5%Q!1v0'2cTS>P!1ts+vQ1w!s%$xQ1t!s=9y!wN${g02d8S>Q!1uv%!#7,'O4Q1~O7O6Q20Q26!1td$!1tX$!1tO%>Hg02d_S>R!wt%f0!1tG$S>S!1t&$!1t6-!1t-$i2_6heq_C!0F<$_O5!xh&3eQ>;O!s-%!y'$f3!wN&1WO2S>TO1!zgC^O4S>!+Wb%>V!#TH+!za/9AO3S>W!zvDn!zv'!tCC_O4S>!'<F%>Y!tC+9>!t1D!-:F$!#<4F`!#<40_!#q:3>Z!#;=U`!#;=~!#;=LPp+03!0~F~!0~FZ!#a+fg!#4U>1eO4S>[!#:y]Q!v_$!#:yC!'w%+>!'w%->!'w%H>!'w%&>!'w%U!#`DT!|{?aO4S>]!#H/0!~=1dO3S>^!}2C32!}2%g02e<!s@13p+01cp+020g02fYS>_!sG52EO4p+02Afqf0f=O:!,$L$goS>`!u'4cO4!-vz2!s=&!#3d$!sY6d!sY9dO4!#34Ee!#340d!#HB4!#31S!&KS~!&KSL3Up+03T!#31~!#31~!#31_jO!#Tt^V!v\$!#3-Ca!#3-+a!#3--a!#3-Ha!#3-&a!#3-~!#3-&!|E6f!|E9gO4!#3\+:!1uG$O1S>bQ4!&ZhCp+039O4S>cO3Q7!#@;&75Q11f0f0Q1Wi2`3offi2a5bytesn!vv0`2012a12!+&9$!u5$Ip+02BQ28!#4l3!#U&5iO4S>dO3S>e!tG$0Q>7O!1$S$[S>ff!1qV1>cO3f6O6O1!uL1>dO3fw!#ii'!1uL1!t7&!#@S%gei2b1!'5;$bQ>bQ>g!#nf&8!+b_F!st%!/Gc3!s=%3S>!{v$!wm6!ua$i!|;$!-yS9!sL+jO1O2S>k!-y\/!t/+lO2S>mO2S>nO2p+01XQ48Q>hQ>ng02iG!xL2!s^$fwp+02K!,up$>iQ>mf1!s1$kQ>l!#J/13!&`66!y<%o!#J/F39!#J/$p!#J/-mQ>pO3S>qeQ>q!#J/F1!ta$9Q1qg02j]S>rg02kIS>s!&J9$l2S>t!s1&[Q!#IO-S>ug02m<S>v!sF%meS>wQ>wg02nDS>xO1O1S>yO2S>zO3S>{Q!s{$Q!sV$Q>wQ!sI$2S>|!s9'xO2S>}O3S>~O3g02ncS?0O2!#K}&O3!#L#&g02oOS?!u3$!s+/!#L>%f2g02omS?2Q11f2O2S?3O4f2!sF'O4f!sR+O4!#Ll+30KS?4!#LlSg030oS?5!tP$<O2S?6Q>QQ!s7&:!2HQ&<!v/$?7O1S?8O2S?9!#M2%Q2OQ1wO1Q!tJVQ1{Q1|Q!sr5!s[G6!s[&S?:O8O8!#N`:i2c4__x!#36$ci2d4__x!#6W$d!yX&!z?$f0f1O3S?;!}1%!w?%<Q?<!~W%!s++12c!s+$df0!}U93?!#|F<1oO4O1S?=f!'>`%!2EM$5!#P9:!#P/$!275$O4O4!/alF!#4&&!-AJ4!#@vGjO7S?>!#@y~!#@yJZp+03Y!#@y~!#@yW!#EG7jO3S??!#EJ-!/+`$?@!#EM-S?AQ!-?g0Q2@g031RS?B!,O1l3Tp!,Rw&kp+021!-+6%A!#:'3mO3!s:0Q!&`P&f3O3O3S?C!{^%O!&or,6H!#C/Bm!+hx/m!-+q<!#@Y$S?D!#Dkq!'EH4!#DWM[!z:$O2S?E!#DZ@?!1OJ+?!1OJ-?!1OJH?!1OJ&?F!#DZ~12NQ!->N0?>!z@0??!-6N]lO2S?GO5S?Hp+03S!->TN?G!->T5?AQ?Dg032jp!#U3%!,_&$hp!,Hg&Y!#tM%!#6{8:O4!#3d$17Q30f0!$-Y3kO3!0&>%!#Dp$!st&!sM23:O3!sl+!t9:;O!28F%!st/!#A]19!#A]6:O4S?IO2S?J!#A`E:O6O2S?KO2S?L!#Ac+nQ?KO3S?M!#A_>f1Q1mO1S?N!#Af+11!#dx3!#?l%3f1Q!#?\$3O2S?OO4S?P!#?G&Q!#?BX4JS?Q!t+$!s+%6!#?@,!#Bh$?RO3S?SQ1}O3Q1|!sF';!sF+T!#>\O?S!sk$!s['S?U!#>Z%!2\t$24Q25O4S?V!#>i4!#>a$!#>Y$i2e4__x!#Ku$!vY/!/{S%f0f!tk$!-da$f2O2!z0&!#C9%X!vb%Y!#>v4!s+$ef0Q4a!z44@O3!z':@O4O1p!$KS$!#>rF!{^4jO3fCO6!#?~9jO4S?ZO1S?[fEO6g034mS?!#?S0!#>a$!#?[<jf0O8!|]&?I!vK$2Q22Q4]p+01i!$#&%Q23!$:>&p+01MQ:VfeO6!s^17!|P+1i!1jK$!+USCkO6S?]!#L[$o!~;2?JQ!~p-!sL5?LQ?MeS?^Q!|]A!#K>/!|V7!|<`Q?R!zy0!{VP!|l+TO3S?_!#nw&!#G=;!{R/!{J5!{+'`Q17Q?X!{>%3!#9\$!{6<!#4yD@O6S?a!#s5E0O6S?b!#6B%!,5C6!{v$2S?cp!$>K$!{yH!ym%!#6sF1jO6!y;%nO2e!zH&hQ?I!s;%IO6!zu'!yJU!s%139Q1qQ>r!#Pm3!s%+yO1S?dO1S?eO1S?fO1S?gO2S?h!sZ0?fO2S?i!s:1eO2S?j!s:%g036CS?k!s1&lS?!#sa$AO2!sU'dO2S?mO3!sk&!sR$Q!sM&9Q!2wG,Q1]O1S?nO1!s$&2S?oQ>z!sa3oQ>|O3Q>}O3!s$,Q!#Ru8Q!#Rp4!#:'$6O2S?pf4!#R_,2!sM68O2S?qf8!sM-!s2-S?rO4f!t3=7O2S?s!sd;f3!sM&5O2S?tO4!#T#+!#;^Y7US?u!tM$!#So-!2uU'?vO1S?wO2S?x!#;`4?w!w9%y!#T2f!tO,;Q!tE%z!t+%{g0388S?!#4A6!t7X!#4R$SQ?y!uF&{!s}h!ve$!2tG%9!#WS-}O2S?~!tF'!u]%\O2S@0!s4&?vO2S@1!zS$1|Q?x!#Wzl@0!srh!uL+!#AB$@2!t&$1!#8pR!x2/O8!s$,!#8lLi2f4__x!s@%fi2g4__x!1ap$gi2h4__x!$D,$hi2i4__x!2%;$ii2j4__x!-~;$jS@!#G|$!s%87Q64f5!#B-$6!0=y$8f3!#B7&Q30f2f3O2S@4f8O2f9!s@%64Q?}Q30f7f6O2O2f8!s>%1W!s0+!v]%!s5%aQ30f6!~M$@5f8!#:o,!s+A!#;51!s+$f!s+$g!s+$h!s+$i!s+$jS@6f0p+03VQ4c!#9J$!#9U'KQ4dQ?aQ?cp+028p!'$5&\!/'#&!/'8,!/'c%O>!#:}Ha!#J6$4dO2eO:!#OK%?!-bH,2!#A_$!#ur&!#W`&Q!-d{3l!-d{_nO2S@7O5S@8p+03U!-d~N@7!-d~6m!-d~-nQ!-d~0n!u821!#?$$!u8^22O2S@9O5S@:p+03YO3S@;!-d~L@9!-d~@m!-d~-n!#T9+1!uY&20!u95@;!s:$!#ScJ@9!#A~%!#Sf&!-d~2o!s'$O3S@<!vG^1O2S@=O5p+03X!-d~$!t#$nO4S@>!twH=!tW%6Q48Q@<Q@>!-d~+o!#BM$dO4fx!-e%~!-e%52@Q!#_yoUp!#Wf&l!yw$!#_y;nO3Q!#_]Xn!#_]/n!-eP^!#fXqQ?E!#fC~!#fCO!$$6~!wN$21O4O2S@?!#b`[]p+03\!$$9B@@!#b]'!s1&!#b]$@@!#b]G@@!#b]%@@!$$9~!$$9&!z-%!-cU<!|~sXp!-#M%1op+025Q!-cN%!}#421!#iz26a!$|633aQ6[Q@?!'Lc'1!-c@+6\O2S@A!|o1!#p;~!#p;7\p+03[!#p;~!#p;=!|br;5O2S@B!|N\`p+03_O2S@C!|QBD!|Q,D!|Q/D!|QID!|Q'D!#l0~!-a1+@A!|<zYp!,q3&0p+026Q!-a&%!|<52!#s8:Q!'Tb'5f4O!2Q:,!|S0b!#6;B2!'VZ/2!-a3+!-`[<6dQ!-_t+!|u%!373D5O7S@E!#;#k@C!}/~!}/~!}/1!wV68O4S@F!#vM]dp+03cO2S@G!}CB!%nM+@!%nM-@!%nMH@!%nM&@H!#:n~!#:n&!};v[p+024!}@+8Q!-]~%!};54!#:Q3l!||8jQ@B!'lt,!-]p-!u3s\p!,yS&3p+029Q!-]i%!u355!u34n!u38m!zYC5!#31/5!-][&!-\i3!-\@'6rQ!-[O+!#3/J9O7!#3+lG!#3+~!#3+~!#3+A<O4S@I!#3+]hp+03gO2S@J!#3+AK!#3++K!#3+-K!#3+HK!#3+&K!#3+~!${T%1!'kc$!|zs^p+027!}#+;Q!-YV%!|z57!|z4y!|z1!tfp_p!#]h&6!y'$Q6xf8f7!tf68!tf37!&Dv'!~`,79!z5C9!~`09!-Ri&!-Qt3!-QK'7?Q!-Pd+!~`K=!~`oJ!#Ho~!#Ho~!#Ho/Z!~I^lp+03kO2S@L!~IB!+T$+@!+T$-@!+T$H@!+T$&@M!~I~!~I/!~O+!|dpap!,_4&!|i$>Q7:f:f9OAQ!-d|\7D!-d_%3b!23c,Q7E!$?6$8_S@N!|y1;!-O4+!$'[%!-N772;O4S@O!$'p+!sX$!$'U%f;Q@OO2Q7FO2p+02?!$m1%!-MR,!$Sb$!%?11Q!-M2'!sF'P!sF:O!+Ul-7!%E29;O4O1S@P!sE6!u[$O1S@Q!#?q%!u0$@Q!$/t/Q7!1iM$30Q@P!%@53!-LD%Q!,$/-!$V^/7RO!/qp,EQ7D!s]+Q78Q@Op+029!-M49!#6G2<!#6G3Y!#6G5\!#6GB=!#6G/=!-F^&!-Ei3!-E:'7aQ!-DS+!#6GJA!#6GnL!#6G~!#6G~!#6G/t!#6G\40p+03oO2S@R!#6GAS!#6G+S!#6G-S!#6GHS!#6G&S!#6G~!#6G3!#6M'!#5;ZY!#5;&dO3!-]K$Q2@Q!-Bu$!#562>Q7^!#561>Q;h!#4w9>Q;h!$9LCQ7^!$2d%2B!~o2!+0?'7]O3S@!-V4$S@U!sE&@!,,H+!$|,%@U!#5t=g!#5tAg!#5t8;p!#5X7^!#5X$V!#5X/V!#5X1^!#5X&;p!#5X3>!#5XB!+C02!tA$!#5j0^!so+Q78Q;hp+02<!2?-$!#5j32!-[xI!0]n%!xh3?Q!-HB'!xh'!$9$62?O4S@W!y#:?Q@WO2Q7h!x^%C!#:x%!-F`,!x&:o!x&Bo!#:xN?!x%%X!xF8g!sC%Y!xF0Y!xF2g!#:x'X!xF4?!#:xCt!x42g!s]+Q78Q@Wp+02=!-FB7!#:v2@!#:v3{!#:v5~!#:vB!/\;/2A!-@B&!-?M3!->v'84Q!->7+!#:vJE!#:vnR!#:v~!#:v~!#:v-<!#ah]44p+043O2S@Z!#:vA!++B+@!++B-@!++BH@!++B&@[!#:v~!#:v<!#4dG{!#4d8B!-<]+!#4d&BQ<3!#4M9BQ<3!#:ND81!#:N&F!#:N:80O3S@\!#:N%]!#:N&\!#:N3]!#5J<8:!#5J@!sF+!#5J1<!&`d6!u}$O1S@^!#5-/^!#5-081!#5-&<?!#5-3B!#:NR!tA$!#5@/81!so+Q78Q<3p+02@!2@{$O!#:L3!x:3C!ui%!x:/!-@W62CO4S@_!xQ:CQ@_O2Q8;!x0%G!t9%!-?r-!wT:B!wTBB!#9xNC!wS%`!wp8!+@M$@!1b9/@!$Wk0Q8:!#9x'`!wp4C!wpC8G!w^2:!s]+Q78Q@_p+02A!-?T5!#9v2D!#9v28N!#9v48Q!#9vB!/W1/2E!-9m&!-8x3!-8I'8WQ!-7X+!#9vJI!#9vnZ!#9v~!#9v~!#9v/]!#9v]8p+047O2S@b!#9vAc!#9v+c!#9v-c!#9vHc!#9v&c!#9v~!#9v<!#462!z^$!#460F!#466FO4S@d!#469FQ@dO2Q8!$^c$2J!#9@;SO3S@!&;M$S@f!#9@&e!#9@3f!#4j=j!#4jAj!#9@9!#GH78T!#4N$g!#4N/!2e70Q8T!#9@'!#GH4F!#9@ST!#9@3T!so+Q78Q@dp+02D!2C#$O!#9>1!wl+!-9]62GO4S@!#Qw:GQ@!#QwE8!$]]&2K!#9E%!-92,!wY:e!wYBe!#9ENG!wX%i!wu8j!sC%j!wu0j!wu2j!#9E'i!wu4G!#9ECk!wc2j!s]+!wc$h!|D$!-8^3!#9C2H!#9C3r!#9C5u!#9CBI!#9C/I!-3s&!-2~3!-2O'8{Q!-1^+!#9CJM!#9Cnb!#9C~!#9C~!#9C/r!#9C]<p+04;O2S@k!#9CA!&@s+@!&@s-@!&@sH@!&@s&@l!#9C~!#9C<!#4;'I!#4;6I!~t'!#483!-0/62JO4S@!2evDQ8x!#4O&N!#9^;wO3S@!-Aj%@!-Aj&@n!#9^3o!#5'<9?!#5'@!sF+!#9^2l!#4g7x!#4g$p!#4g/!#_-0Q8x!#9^'l!#4g3J!#9^Sx!#9^3x!so+Q78Q@mp+02H!2F#$O!#9\0!wp'!-4G62KO4S@q!wpE9?!wp'O!s}%!-3t-!w<:!#P6A9:!#9ANK!w;%r!wX79!#^w%s!wX0s!wX19?!#9A'r!wX4K!wXC9@!wF19?!s]+!wF$q!|4$!-3H1!#9?2L!#9?29G!#9?49J!#9?BM!#9?/M!--z&!--,3!-,V'9PQ!-+e+!#9?JQ!#9?nk!#9?~!#9?~!#9?-!'Ec4!#9?M@p+04?O2S@t!#9?A!+I}+@!+I}-@!+I}H@!+I}&@u!#9?~!#9?=!#3v&M!#3v6!zz$!#3sCG!#3s&Q!#8e:9LO3S@!/-#$S@w!#8e&v!#8e3w!#4O=b!#4OAb!#4O8=!%7x6Q9!'X~$@x!#43/x!#431M!#43&=!%9Q32N!#8eR!tA$!#4E0M!so+!,4z9NO4S@yp+02L!2I/$!#8z-!--9-!vR:]!vRB]!#7{N!2?n$@z!vn8!1^;$@{!vn0{!vn2b!#7{'z!vn4O!#7{Cc!v\2b!s]+!v\:OO4S@|!{/$!-,e/!#882P!#883j!#885o!#88BQ!#88/Q!-%`&!-$k3!-$<'9uQ!-#U+!#88JU!#88nt!#88~!#88~!#88/G!#88]Dp+04CO2S@}!#88A~!#88+~!#88-~!#88H~!#88&~!#of~!#of=!|c'9n!~q/9!#Hj39{!#3W<:6!#3W@!sF+!#7'2@!#3;7rO4O1SA0!#3;-A!#6i0Q9r!#7''@!#3;3R!#7'Sr!#7'3r!so+!#3M9RO4SA1p+02P!2K8$!#7%,~!vJ>1!vJB1!#6{NS!vI%2!vf7:6!sC%3!vf0!&TC0Q:6!vf'A2!vf4S!vfC:7!vT1:6!s]+!vT:SO4SA4p+02Q!-#V,!#6y2T!#6y2:;!#6y4:A!#6yBU!#6y/U!,{d&!,zo3!,zZ':GQ!,yf+!#6yJY!#6yn}!#6y~!#6y~!#6y/U!#6y]Hp+04GO2SA5!#6y@A!&MD+A!&MD-A!&MDHA!&MD&A6!#ZL~!#ZL?11Q:@!|O%!#37<D!#37AD!#6[9N!~s8!$GC$A7!~s07!~s2!$GC'=N!~s4V!#6[R!tA$!#3,0D!so+!#3,9V!&,/$TfV!#3&'!#5]>!2K5$A8!uh8!#Ew$A9!uh09!uh2O!#5]'8!uh4W!uh6:Q!uG0O!sN+!uG:W!uG%U!,xv'!#5I2X!#5I3X!#5I5[!#5IBY!#5I/Y!,v@&!,uK3!,u6':aQ:!$I|S]!#5ImA5!#5I~!#5I~!#5I/a!#5I]Lp+04KO2SA!191AA!191+A!191-A!191HA!191&A;!#VV~!#VV?=!&$`6Q:XO!1{6$!}X+!sK7^O4O!%e}0Q:!$FD'=[!}o4Z!#4YS!$FD3:^!so+!~8:Z!~8%Xf!t<-!u9=g!u96!$C7'!#538[!sY4!s<%!uR/:i!t~'g!sC+!t~:[!t~%Y!,tA%!#462\!#463o!#465p!#46B]!#46/]!,r:&!,qH3!,q3':uQ!,p?+!#46Ja!#46n:!#46~!#46~!#46/kO2SA<!#49[Pp+04OO2SA=!#49A>!#49+>!#49->!#49H>!#49&>!#ci~!#ciB!}Y7o!}Y6o!#3l'c!}@4]!#3lB:|!#3Z1rp+02^!}Z>^O4SA?!}E$!2Jk$!#4qL!%1B4af!-xF$A@!#532A@p+02_!tW>_O4SAA!u\$f_!~x2p+02`!#342;3!#344;4!#34BaO4SA!-KP,2aQ;!vs%!,n$3!,mk';8Q!,l}+!#37Je!#37n=!#37~!#37~!#37/!$&8^Tp+04SO2SA!%<TAA!%<T+A!%<T-A!%<THA!%<T&AD!#^e~!#^eE!}2@;3!|p3;3!{E%!|p=b!#<}$`fb!|m6c!|m4@!|m5!vQ,!|g1Q;@!,lF/?O3O4QA<!|s+dQ;@!#@@'!sqBB!sq0A!,m9$!~3Ae!#>A/eQ;B!,lt^hfgO!,yw$fO6!&TmAfi!wG%2?f0fhO!&`u2A!%>t&2Sfh!#cn'!,Ih<iO!+ZU4iO4SAF!#6V$G!#44Ri!#44n!%?\~!%?\~!%?\/>J!#44]Xp+04WO!%S2AA!%?B+A!%?B-A!%?BHA!%?B&AH!%3<~!%3<0!}LB!|45ifhO4SAI!,wy0!s6&!}fBg!}f0h!t+6jfi!}:%!}}]kfj!}}&iO6!&Tk%!#5l5jO4SA!&'8$!$:2&k!&+k4SAK!38|4p+04:O4SALp+01f!&T[$!si%jQAL!sj,!tL=kO4SAM!sC$!$%?&l!&,YEfnO6O2SANp+030!xQ&[!$%z74;O4SAOp+01gO6!t5,kQAO!t6EmO6SAP!$&<$oO2!u?=lO4Q11Q78f0!uN$fm!vY'f!&9L64<O4SAQp+01hO6Q78Q!s3$2jflO3g03:3!te/!#4{$!%/#:+02mfofsfCf[f;f9O=!3-,GoO6fX!$R43n!2+g&1!,jQ7qO!,jQ7oO!'Yj/!,Q<2q!,Q<8!s\2!,J@8!sK/;FQ!,J%8!sp3!,Ij7!sK3!,IV7!sK3!,I?7!sK3!,I$7!sK%!'Mi>oO4SAR!|5$O!&m3&!,Fx730O!+Fw3!s$%!#=51!,F^'<DQ!,Es+!#;sJr!#;sl!#9/2]p+04\O2!%H`~!%H`~!%H`@35O!&ic]4ap+04`O2SAS!#<GAT!#<G+T!#<G-T!#<GHT!#<G&T!%hS~!%hS'!#3H7s!#3H731!#3H@t!#3H7!&ul$!s\,!#3E1ftO4SAU!#3\5!s_0;FQ!,EL7!t+3!,E87!sK4!,D|6!sK4!,Dh6!sK4!+BG6!sK&!#3\=32O4SAV!#3\1!,BD633O4SAW!#3_:!wQ;uO4SAX!wT73!wTA!s_$Y!wT73!wT2!,CH6!t+3!,C47!sK4!,Bx6!sK4!,Bd6!sK4!,BP6!sK&!wT+AW!w=1!,@H734!#7s8!#7q2!,?l&<[Q!,?%+!#7qJv!#LfnS!#7\~!#7\~!#7\A9O4SA!%Ms]4ep+04dO2SA!2|HAA!'-O+A!'-O-A!'-OHA!'-O&A\!#7_~!#7_-!~V5w!#7%85!~SAxO!-#S636!~P1!,>H2xO!#Cm6!s\011Q!,>47!sK4!,=x6!sK4!,=d6!sK4!,=P6!sK&!#77>!$<A'!#74'!+0N637O4SA]!~x9!tQ'6!0or637!vkAyO4SA^!vn77!uW2!,<,6!sK4!,;q6!sK4!,;]6!sK4!,;I6!sK&!#6Q+!'5S1!,90738!#6Q6!#6O2!,8T&<pQ!,7i+!#6OJz!#6On[!#6O~!#6O~!#6OA=O4SA_!#6O]ip+04hO2SA`!#6OA!'1p+A!'1p-A!'1pHA!'1p&Aa!#6O~!#6O06>Q>o!}_?|!#5L8!-RS1!,6c2|!,6c7!s\3!,6O7!sK4!,6;6!sK4!,6#6!sK&!#5]>!/uD3!,3l73;O4SAb!~+7!vU;}O4SAc!vX7;!vXA!s_$d!v[7!s_2!,4p7!sK4!,4\6!sK4!,4H6!sK&!#5J+b!vG1!,2/73<O!+ucB!,1S'=4Q!,0o+!#5HJ~!#5Hn`!#5H~!#5H~!#5HAAO4SAe!#5H]mp+04lO2SAf!#5HA!1b`+A!1b`-A!1b`HA!1b`&Ag!#5H~!#5H,!}`5p!,-z&!}`5=!}`@p!,+y%!}`6>!s_1!,0<5AO!,0<6!s_3!,/}7!sK4!,/f6!sK&!#5Q>>!#5Q2!,,G73?O4SAh!~35!v4>B!v49?!v4DB!v49!s_2!,-H7!sK4!,-16!sK&!#5&+h!ux2!#cn7@!#5&2!#5$2!,'0&=CQ!,&6+!#5$Ip!,&6&!#5'jf!#5'~!#5'~!#5'AEO4SAi!#5'\51p+050O2SA!4rFAA!4rF+A!4rF-A!4rFHA!4rF&Ak!#CM~!#CM0!}<6D!}<9A!}<DE!}<9!-9T2L!s_9L!s_C!,%D7!sK&!#4^>!0j/3!,#$73CO4SAl!}g3!ue>F!ue9C!ueDF!ue9!s_2!,$%7!sK&!#47+l!uQ2!+}_63DO!+kg>!+|}'=RQ!+|-+!#45MG!#45nj!#45~!#45~!#45AIO4SAm!#45]5p+054O2SAn!#45Ao!#45+o!#45-o!#45Ho!#45&o!#45~!#450!|m6H!|m9E!|mDI!|m9!-,_@!s_+N!s_:!#3h>F!#3h3!+y463GO4SAp!}@1!u>>J!u>9G!u>DJ!u>9G!#3A1p!u&2!+x&63HO!+gV<!+wK'=^Q=`!#3?UK!#3?nn!#3?~!#3?~!#3?AMO4SAq!#3?]9p+058O2SA!4z;AA!,l5+A!,l5-A!,l5HA!,l5&As!#3?~!#3?1!|F5L!|F9I!|FDM!|F9J!~^DJ!~^4!#j27KO4SAt!|]/!t[>N!t[9K!}{2t!tG2!+rS63L!}{,!}y3!+qt&=iQ!+q$+!}yNO!}yor!}y~!}y~!}yDQO4SAu!}y^=p+05!0vjCA!2+W+A!2+W-A!2+WHA!2+W&Av!}v~!}v3!{`5P!{`9M!}=D!1-R3!+n-73O!{t/!$@P93O!$@P$!sn%7vf0O!$@O&E!$@O6_O4SA!'nB'!s\&iQAwO3Q!3#I6p+01SQ5D!3Hy2p!+nK%AxQ2!3F23!sC&!s@$e!s]9y!sC$f!s]<!38ID!sT%!38L3!s=%!#6>&!38O$7vO!38;2=!#?;$!s4,!#Pn5SO!38&/SAz!s,%{g03;HSA|!sd&!#}54!u=$!3]o&AxQA{O2f~O3O3!3'57!u&&O2fXp+01j!y-+!+`A5!6g9%!+`A3!~+51U!03>$T!+`UJV!$Uk+!se%!$Un3}!#5|&!t-%!$UqD!s}%!+Ly7V!+rs0!#7qMV!$A#{5@p+05?O!$A#~!$A#<SA~!#81d!+_N2!#7cMDp+05CO2SB!3F+AB!0o;+B!0o;-B!0o;HB!0o;&B1!$V$~!$V$%!+^l3T!~X-!s6%!{,'!+@r2A}Q!wY]!wK%!{Q$Z!|7/!v1'87Q3eQ87O1O4!wmPBp+05!,+~CB2!wj,2!wj/2Q3j!tE%2!t]21WO4!wy5!sR$QB2O2Q87O2QB2!w{A!#<ORp!wP,!+G:$!+]p/!+]c$!#<q%!+pK4Y!%7a?!sH/O!%7c&!$[y@!sY&SB3f1!$[XC3VO4SB4O2SB5O!+GGFZ!#6`0Y!#6`2!#6]'f2!#6ZHZ!#6Z8ZO4SB6!#6]YZ!#GPmB0!#GP~!#GPs!}j&f7!}g8[!}g$[O1O4SB7!}jPFp+05!,$gCB!1XY+B!1XY-B8!}j$[!}j4[!}j<[O1QB8O2Q8[O2QB8!}jpi2k3Hu1pB112ki2l4Hse!s4%l!sI$FSB9Q>C!}p@X!}pD!sH'O2SB!+gJ98!4rt$!}]CUO4SB;O2SB<O3g03;cQB4QB3Q1WQ!+YX1!s;$O4QB5!+YX54e!#Gy6f!%f+E!sN%6O2SB=O!+6L+3ZQB=O3SB>eQB>!'chE>Si2m7__sat0!'ef$mi2n!s7&!'VV$n!s=%!'Ql-!+Wc-B3!+Wc$B!,+j$!'x5%e!vU7!%C{$B?Q!#J~&f0Q2N!#J~&SB@!sd?4!%7/$B@p+04[QB?p!'fp$!sT91ZO!'x6$!#KZ&B6!6/\$!t0%!#M35XO4Q>fp+01gQ>Df9!s0$O1O6Q>FQ70Q>IO1SBAQ5jQ>:!s{$Ep+01]!w<$!z5+!+?G5^!z5&fh!sJ&>!$P,$g03=E!s]=_!s]'2f0O1!|N&Yf0!#IB%!+m'$p+03[!uL&Ep+0!$lm$!&`IS2nO5p+05D!'Os$^!uO$O4!49oG1O6!$gd23_f2O4!$k&'p+01a!{O650O4SBBO2SBC!$kGB3!%nZ%3dO2!~h?f5!~e@!sE+!#=T+!%Kh93!%j#$BD!sE6f5!sB%E!']}+!sJ5!%Zj$BF!#NW/f!%Z['!tC9c!%>x63cO!%KH73dO3SBG!s=0f8!#6w'!#?~@f8O4SBH!#5EG!%#>/3ff9!$t>F2Ip!$o<%!$nDF;!,3\+^!yA79!#XRCjO4SB!1a~$!#RM'4i!sP7k!#XU,!3WQ5!&d/$!sg%!6>F2!&-Q1!#4%4f@O4SBJO!#5Y:mO4!+zw,7b!#4C$!uN+!5k4$3O1!ua-!%-~=fCO4O3SB!,zJ1!#3T1fDO4SB!$w-$pB112bi2o4Hsz!#<Q$oi2p6Herr1'!s6$pi2q5!s6$!s5$qi2r4Hag!s4%ri2s4Hsk!s4%si2t4E!so'ti2u4Efd!s4%ui2v4Hwa!s4%vi2w3HH2!s3$wi2x3G!#>-%x!#>4&y4Hws!s:%yi2z4Hp!t4&zi2{3Hp!s3%{!#>U$i2|3HC!su%|i2}3H!sS&}i2~3Hw!s3%~i303Ho!sM$3!#?Z$E!'^v\3\O2SBM!#6%$C!#6%$]p!,%5$!+P-I3]!#6+5^!s'$!#6/1`!#>X6o!#>XH3_!#6+&c!#6+@p+03a!#AnB!sH+!#62Da!#5J$NQBN!#5q'BD!#4~3b!#Bb$OQBO!#5+5cO3QBG!#MsJ3dO4SBPQ1WO4SB!&Ur0BP!#4e,e!s'$!%&$Kp+03f!'cP$g!#4rHp+03g!6J`+!#e04hO!$^B658!#51C!+WI&!~?+BIQBI!#4r=p+03j!#4u<p!#5[$!#4x@p+03lO4SBRO1SBSQBS!sS+!#P/43mO4!#4y1!u>6n!u>,!#55Gp+03!$|,$!s\%p+028!6=W$012!7=Y$!7hs$!3]9$q!s+$!7=~$!7;h$t!s+$!/\&$v!s+$w!s+$x!s+$k!s+$y!s+$!,H]${!s+$!#K;$|!s+$!,Dc$~pB013!+t3$!#Sq$Op+01Kp+01Gf`f7frfnfhf6fcfbf^f<f=f;f:f5f4f3f2OJ!sl$Yf0O!#Q'$!#MA%!s-$11!#L~&bQBA!#7i8!#Bo&1!0[J+!+OP-!#T;M]O7SBT!#cuzGp+05F!#cu~!#cu,!#X`7]O3SBUQ!#Xc,!4}g$BV!s[$!#hH&BWQ2c!sg,!s%%!2u<_22f2O3SBXO2SBYO5SBZ!#Gy%!+GC$Q2!&{xHBXO6SB[!'7z$=dSB\!xx4`QBXO5Q!#nP'4]f!#3w61`O4SB!$dg$!&Iy41QB]!&7{D!t\%^!#9D$!&gj&!tC$!%:J$!ul%Q4AO3SB_!uZ$!#7u,QBXO3SB`!tG,!7[}2BXO!7[}ABX!#pD$SBa!#3Z5!uZ%b!$#9-!%Ux5!sj$1SBc!#:V81`!#Bt%!sj+!t72!sg$SBdQB!/sl%78QB]p+01^f1O3!+ed3`!s:2!y9,!+Sh$B!8#Z%O2!s$7!tU&3!6Z;3!tU&fQ9K!#:u&!xz%!s]%!#:wCBYf1O6SBg!#P\%!+T?0Bh!#]|_!#]NHIp+05HO2SBi!#]QAjQ!#]Q'!s1%!#]Q%jQ3j!#UG6bO4SBk!#]h2BkQ!#]h9BkO1QBjO2QBkO2QBj!#]h2!#]ZO!+St/cQBT!#3b/BU!+&w]_O2SBl!#EL'!+SqLBl!+Sq5BWQBhg03?8SBmp+05Ap!#FE&[p!#Ec%1If1Q5D!#Bx2!#6Z$n!~C$G!#:=7!~E%!+o%;]O!4iY4!s~&O2O2SBoQA|!+pxJ]!#}A$BnQBoO2f\O3O3Q!+L'Q]f\!+L''!#H=5jO4SBp!sC$!#6f%p+01\!%FU4f_Q92f:!+L?'!s[&!#IE,\!+L?I!'9s&3_!w~&!+V[24iQBp!#aUGj!#aU$q!#aU-^QBqO3SBreSBsQBr!+FBR!+VA8!s+%2Q11f4O2SBt!+nv-SBuf1Q?OO4SBv!+M@`!+Lc-TQ@1O3O!+UF%Bw!+;\'Bw!+;$N!s+$f!u[17Q?WQ@4!#L0$!+Lv$3!uO%x!#Lq&pB!+8j8f!+M#E50O6SBy!x=&oQ!#^@$z!y3FcO6QBCfdO5!+8i,m!#e{:!z>0[!yLJ1]!z?'^O2e!{<'!yBK@3Q!+;K%5F!+;K9ByQBzp!'as%4Kp+04L!+;KI!u`>a!{C%!+;K$;!#6z%BV!#=g&!+;K%^O3SB{!#DJ%!#D\+|Q!+;Q3_!+;Q_aO2SB}!#7X$E!+;NNB}!+;N6`O3SB~!+;Q+aQ!+;Q0aO3SC0Q!+;T21c!u;`eO2SC1!u;%IO3SC2!+;QLC1!+;Q@`O3SC!+;T,aQ!+;T31c!u95C!x4$c!#;FJC!u|&!+;T;!|$$bO3SC4!vG^dO2SC5!vG%H!#[\$!#ii$O4SC6!twH!x5$b!+;T$C4QC6!+;T+b!#W&$TO4fg!+;Tl!#Od-!$#K8!#M$8!#LB$E!#LB-B[!s+$!#Kl4a!#Kl69V!#KU;9VO2Q!#K1&!#IH%!#Jq$!#J_'BaQ>]!#Ib-!#IH;a!#IH2BdQ>]!#I3'9Vp+0!8H[$!#?t3aO3Q!#HoJBf!#Ea6!xh$7!#Hq'a!#Hq+!#HI2!#T3wHp+05G!#T3~2C12D!#JL~!#JL%Kp+05!7g,CC!$$t+C!$$t-C8Q3jQ9p!#J229p!#J2:9pO1QC8O2Q9pO2QC8!#J2_!+;I&22!+;I@!#VuaQ!%f%$22!3wb%C9O3SC:O2SC;O5SC<!#4G%!#W,PC:O6SC=Q!~:9!sF$!#W$EdO4SC>!~Q<C!4I&D!tW&?!~u%e!#W$6QC9!#W%&C!vo$!#W%/C:O3SCA!tH,!#W%2C:!#W%BC:!#W%%CB!#W%6!u[$C!#W%A!sj$1SCD!#4_9d!#W%BC:O4SCEQCC!#4t'C>p+01b!#4t7d!#W%:!yE,!3rG$CFO3SCGO3SCH!#W<X!th%IQ9p!#5I'!y6$!s]%!#;DD;f1O6SCJO2SCK!#5t0!$83Yi!#5Qm!#5=~!#5=%Np+05M!#5=C!4EG+C!4EG-CLQ3jQ9T!#5=3T!#5=;TO1QCLO2Q9TO2QCL!#XI`!v<%CKQ!#5$bCGO2SCMO5SCN!#EM%f2f1!#4cMGO6SCOQ!#4c8eQCG!#4c1!%mA61eO4SCP!#4c92QCP!#4cE!tW$Q!#4c$f!#4c8F!#4c'RQ!#4c3!}F$SQ!#4c<G!#4cCG!#4c&T!#4c6!u[$U!#4cB!'=a$CV!#4c9e!#4cCGO4SCWQCU!#4c+Pp+01cf2!#4c5e!#4cD!+E>'SCX!#4]Y!tb$YQ>[!#4]'!y0$!#4]JMf2O6SCZ!#G`1!4#M+f!s%$gQ2SQ6e!8Tx&C[f4O!8Tx:!$3\%2SC\!$Ci$KQ!7]5F5!8AZ&Q2qO!8A%'fQC[QC\O2SC]Q6f!#DkQMp+05LO!8SZ1Q2u!8N`e6O4O3SC!/t3%!8Jq:6O5f6!#4>0SC_!%p$$!8J\:C_!{uD_!{u'`!zd5_O4SCaO!8Nc3C`!s-+34!|2$5!s+$6Q37Q38Q2~QCa!8R`4Q!8RH,!vf3!vcd!3$w$Cb!vcA5O5f5!vc3c!vcBc!vcD!121%SC!$q]3!sB%!v`5!'Q$&!$L,%4!#=&5!zv%!#;q$3CQ!8Qj]!3z-$Ce!v:A7O5f7!v:3fO4SCg!#3@$!}Z$!8Qe@Cf!vJDf!vJ%QCgO!8Qe8!$SN:Q!8Q]4CfO5SCh!sc%!$SLT!8O23!$?#7QCh!$Fs%!8O04!8QFB!sa$!8QF$Ch!8QF$Q!8L~4!#BZ~!#BZYRp+05Q!#BZC!8H#+C!8H#-CiQ3jQ9x!#BZ3xQ!#BZ:xO1QCiO2Q9xO2QCi!#Pqd!#PTq!40=$CjO3SCkO2O5SClp+05KO3!#JQ$!#BlKkO6SCm!#Bl9gQCk!#Bl14Q:?Q!#BU84Q:?!#BUE!t@$!,cC$3h!#BU8j!#BU'o!#BU4kO3SCp!#BU=k!~UD!5Lh%SCq!#BU6gO4SCr!#BUBk!#BU$s!#BU9!sk$tO1SCu!#B[?kO4SCvQCr!#B['!1yc$ef4!#B[5g!#B[D!43~$CwO3SCxO3SCy!#BaY!th$zQ9T!#Ba'!x}$!s]+!#Jb]x!zq%{!#@V$3!#D_$!zqLxO6SC|!zq:hQCx!zq25!#J_6hO4SC}!{0:5QC}!{0F!tW$~!{0%i!{09w!{0'D0!{05xO3SD1!{0>x!{0Dx!{0&D2!{07hO4SD3!{0C!'S<$D4!{0:h!#J_CxO4SD5QD3!#J_+}p+01ff5!{&6h!{&E!49l&D6O3SD7!{#Z!te$8Q:!+_P'!y3%2!&GPLD6!4;<%D9!#Jh1!4:k+!#Jh-t!#Jh&D:f8!#@4'!7g{$2SD;!#JWN9!#JW9D:QD;O2SD<Q6u!#JWQQp+05PO!#JWw:!wx%=!#C^@:O5f:!#C^1D>!#Fr@D>!{mC!sh$!{m$?!z\4D>O4SD@!#Fu4D?!s-+!#JW:D@!#JW~!#JW5!1Ro$DA!vcA9O5f9!vc3B!vcBB!vcDB!vc'C!vc5B!#JW6D!2dc$!#JW~!#JW,!28E$DD!v:A;O5f;!v:3EO4SDFO!#JWJDE!vJDE!#JW%DF!#JWdDEO5SDG!#JW~ISQDG!#JW[!sa$!#JW$DG!#JW~!#JWrVp+05!-29CD!&\r+D!&\r-DHQ3jQ:L!#JW2:LQ!#JW9:LO1QDHO2!,ng$DH!#JWa!sQ%!#J]$!#JZk!4C@$DIO3SDJO2O5SDKp+05NO3!#Dk$!#BgJDJO6SDL!#Bg9jQDJ!#Bg17Q:!$#A:7Q:V!#BPD!t@%M!#BP$k!#BP7DI!#BP'N!#BP3DJO3SDO!#BP<DJ!~XDJ!#5|&P!#BP6jO4SDQ!#BPA!sj$1SDRQ?[!#B7>DJO4SDSQDQ!#J;+Vp+01hf7!#B75j!#B7D!4H%$DTO3SDUO3SDV!#B:B!z5ZDU!yp%Wp+05O!4I2RDUO6SDX!yp:kQDU!yp28Q:Z!yp:8Q:Z!ypF!t@$Y!yp%l!yp9T!yp+Z!yp5!vl$[!yp>U!ypDU!yp'!%\Z61kO4SD]!ypC!6hs$D^!#IB9!sk$_O1SD`!z7@UO4SDaQD!$0\+!28=$if8!z76k!z7E;!#DN&bO3SDc!z4=Q!#IF;DbO4SDdQ:\!#IF'lQD!8~4$!&ipO!tf/!8[%$!w<$ef:O6SDf!#I`1!4Fv+!#I`,7@!#I`'gf<O!#mJ:=!#mJ&Dh!#IqN=!#Iq:gQDhO2SDiQ7A!#IqQUp+05TO!#Iqw>!xI%j!#Bx@>O5f>!#Bx2k!#F4A!#ZjCD!#Zj&Dl!{,5!{U$m!#F75l!s-+!#Iq;m!#Iq~!#Iq5=!vc%n!vcA=O5f=!vc3o!vcBo!vcD!5ru%SD!/C,3!sB%!v`5!%R%%!#Iq~!#Iq+?!v:%q!v:A?O5f?!v:3rO4SDsO!#IqKr!vJDr!#Iq&s!#IqerO5SDt!#Iq~ISQDt!#Iq\t!#Iq+t!#Iq~!#IqrZp+05Y!#IqC!'}i+D!'}i-DuQ3jQ:d!#Iq3!6Qv$!#Iq6dO1QDuO2Q:dO2QDu!#Iqg!#Iw'!#BeSDeO5SDv!#pH$!4P#W!#;m-!4P#$DwO3SDxO6SDy!#Bz9nQD!#eU2;Q:!6Gq%!#Bz3;Q:k!#BzE!t@$z!#Bz$o!#Bz8!#e>+{!#Bz4xO3SD|!#Bz=!#e>CD!#e>'}!#Bz6nO4SD~!#BzB!#e>$E!%7~91n!sE%!#eA?DxO4SE2QD~!#Bw+kp+01lf;!#Bw5n!#BwD!4Q_$E3O3SE4O3SE5!#Bz@!yVGE4O6SE6!y9:oQE4!y92<Q:m!y9:<Q:!+?UE!t@%7!y9$40!y98E3!y9'E8!y94!uq%9!y9=E4!y9CE!$4b$2SE:!y97oO4SE;!y9B!sj$1SE<Q?=!xu?E4O4SE=QE;!xu,mp+01mf<!xu6o!xuE?!#CK%E>O3SE?!xr;Q!#Hl;E>O4SE@Q:q!'3s'0QE>O!#Hl_@!#>8%EA!4Ma%EB!#Hl2!2Z0'!#Hl-b!#Hl&ECf@O!#Hl:A!#Hl&ED!#HlNA!#Hl9ECQEDO2SEEQ7c!#HlQYp+05XO!#HlwB!va%F!#As@BO5f!#=J00SEG!#E/@E!$@/CE!$@/&EH!{'5GO4SEI!#E24EH!s-+!#Hl:EI!#Hl~!#Hl5A!vc%J!vcAAO5fA!vc3K!vcBK!vcDK!vc'L!vc5K!#Hl6E!';W&!#Hlj!%Dl$!uo=CO5fC!uo3MO4SE!+jv$!#HIFEM!v#DM!#HI%EN!#HIdEMO5SEO!#HI~ISQEO!#HI[!sa$!#HI$EO!#HI~!#HIr^p+05!2'~CEPQ!#HI&!s1&!#HI$EPQ3jQ:z!#HI3zQ!#HI:zO1QEPO2Q:zO2QEP!#HIp!#A$GAO6SEQ!#A$822!#:y5!4Up$ERO3SES!#AE1?Q:~Q!#AE8?Q:!7utDQESO6SET!#AE$3!#AE8R!#AE'U!#AE4SO3SEV!#AE=S!}bD!&$W%SE!2:#72O4SEX!#AEB!+4w$EY!#GX822!$,pBESO4SEZQEX!#A^+~p+020f?!#A^422!#A^D!4WJ$E[O3SE\O3SE]!#Aa>!xz63QE\!x]2!4Su623O4SE^!xt:@QE!8YODQE\O6SE_!xt%4!xt9[!xt+`!xt5!uW$a!xt>\!xtD\!xt'b!xt7!u[$c!xtC\!xt%d!xt:3!xtD\O4SEeQEc!xt+E^p+021f@!xt63!xtEC!#B3&fO3SEg!xq9Q!#GR<fO4SEhQ;5!#GR'4QEfO!#GR_D!%[/%Ei!4Sy%Ej!#GR1!4SJ+!#GR,85!#GR'kfDO!#GR:E!#GR'l!#GRNE!#GR:kQElO2SEmQ86!#GRQ]p+05\O!#GRw!'a2$E!#e[AFO5fF!#@|2!#e[AE!#e[CE!#e[&E!#e[4EoO4SEq!#Cp5p!s-+!#GR;q!#GR~!#GR5!0nJ$Er!vcAEO5fE!vc3s!vcBs!vcD!6LJ%SEt!vc5s!#GR7!8FY&!#i@~!#i@'!3qL$Eu!v:AGO5fG!v:3vO4SE!9dv%!#GuFv!vJDv!#Gu&w!#GuevO5SEx!#Gu~ISQEx!#Gu\x!#Gu+x!#Gu~!#Gurbp+05!23&CE!3U^+E!3U^-EyQ3jQ;;!#Gu2;!/Z4%!#Gu4;;O1QEyO2Q;;O2QEy!#Gup!#AJ55QEi!#AJ1!,A]76O4SE!3US$!#AJ4CQEz!#AJD!#;~4!4]7$E{O3SE|O6SE}!#Ag$7!#Ag8{!#Ag'~!#Ag4|O3SF0!#Ag=|!}JD|!#4n%F!%dL6!ux$F2!#AgB|O4O1SF!-s8926!#AgC|O4SF4QF2!#Ag+zp+024fC!#Ag56!#AgD!4^A$F5O3SF6O3SF7!#Aj?!xr%!4Zi627O4SF8!xr:DQF8!xrEF6O6SF9!xU%8!xU8F5!xU'F:!xU4!u8%;!xU=F6!xUCF6!xU'<!xU7!u[$=!xUB!sj$1SF>!xU:7!xUCF!yd$?QF=!xU+F8!}F$fD!xU67!xUEG!#Aw%F@O3SFA!xR7Q!#G<;F@O4SFBQ@F!#G<'8QF!+$Z$!#G<[H!#<`$!4Zg%FC!#G92!4Z8'!#G9-Y!#G9&FD!:JY$!#G97!,/`%2SFE!#G9NI!#G99FDQFEO2SFFQ8Z!#G9Qap+05`O!#G9w!9kC$FG!#@@@JO5fJ!#@@1FH!#CT@FH!|5DH!|5'I!z|5HO4SFJ!#CW4FI!s-+!#G9:FJ!#G9~!#G95I!vc%!#dtAIO5fI!vc3L!vcBL!vcDL!vc'M!vc5L!#G96F!2&'$!#G9~!#G9,K!v:%N!v:AKO5fK!v:3OO4SFPO!#G9JFO!vJDO!#G9%FP!#G9dFOO5SFQ!#G9~ISQFQ!#G9[!sa$!#G9$FQ!#G9~!#G9r!s'$!2:MCFRQ!#G9&!s1&!#G9$FR!%m582?O4SFS!#GP2FSQ!#GP9FSO1QFRO2QFSO2QFR!#GPp!#A?'!,TZ79O4SF!5Pd2!#A?&GQ;E!#G3V!4bO$FUO3SFVO6SFW!#A\$;!#A\8U!#A\'X!#A\4VO3SFY!#A\=V!}DDV!#4h&ZQ;!%9~B!sS$1SF[Q;T!#A+?VO4SF\Q;!%9e+;Ep+028fG!#A+5:!#A+D!4do$F]O3SF^O3SF_!#A/;!wf'H!-5F$!#F#B^O6SF`!wI%<!wI9]!wI+a!wI5!t\$b!wI>^!wID^!wI'cQ;!#kvB!sS$1SFdQ@P!wI@^O4SFeQ;!#k]+!-53&H!wI6;!wIEK!#@5&fO3SF!#eg5Q!#EM<fO4SFhQ@I!#EM'<QF!#ecaL!#:t&i!4`z%F!#ec3z!#EP6}!#EP'kfLO!#EP:M!#EP'!#ecOM!#EP:kQFlO2SFmQ8~!#EPQep+05dO!#EPwNO4SFnO3SFo!#>Z@NO5fN!#>Z2p!#AnAp!{aDp!{a'!%'l3!sB$SFr!#Aq5q!s-+!#ES;r!#ES~!#ES5MO4SFsO3SFt!vfAMO5fM!vf3u!vfBu!vfDu!vf'!2yN3!sB%!vc5!5JE&!#EV~!#EV'O!}`%w!v:AOO5fO!v:3xO4SFyO!#EVK!$DVCF!$DV%QFy!#EVexO5SFz!#EV~ISQFz!#EV\z!#EV+z!#EV~!#EVrjp+05!2A@CF!3Y]+F!3Y]-F{!#EV9CO4SF|!#EV3!z@$!#EV7|O1QF{O2QF|O2QF{!#EVq!#@<&JQ;!&=]EFiO6SF!#dl%>!#@<7!#;f'!4i6$F~!#@K&G!%4L4!#<C'F~O3SG1O3SG2!#@Y<G1!|jCG1!#46%G3Q;f!#@YA!sS$1SG4Q;p!#@Y>G1O4SG5Q;f!#D|+!-?z%K!#@Y5>!#@YD!4k<$G6O3SG7O3SG8!#@\;!vy/G6!vj+9!vj4!so%:!v\>7!v\D7!v\';Q;s!v\C7!v\%<Q@X!v\@7O4SG=Q;s!#D7+!->J%L!v\6?!v\EOf!5@[$G>O3SG!$KN3!#D5<G>O4SG@Q;Z!#D5'@QG!$KFa!4fz$GAO3!4fw%G!$KF2!4fH+!#D5,9R!#D5&GCfP!#D5;Q!#D5&G!$KFOQ!#D59GCQGDO2SGEQ9S!#D5Qip+05h!#D5x!4hl$G!$KFARO5fR!#=61G!$KFAG!$KFCG!$KF&G!$KF4GGO4SG!$KF5GH!s-+!#D2:G!$KF~!$KF6Q!vc%!$KFAQO5fQ!vc3!$KFAG!$KFCG!$KF&G!$KF4G!$KF7GL!#D/~!#D/2SO4SGMO3SG!#bbASO5fS!v=3!~@$!#bbLG!#bbCG!#bb&G!#bbeGOO5SG!#bb~!u%$!#bb\G!#bb+G!#bb~!#bbsnp+05!2GcCG!#bb+G!#bb-G!#bb:GO4SG!#bb3G!#bb;GSO1QGRO2QGSO2QG!#bbw!#?L+A!#?L'T!#C8<!#;F'Qf!61j$GUO3SG!$J-=G!%-\CG!%-\&GWQ<1!#?fB!%-E$GXQ<?!#?f?UO4SGYQ<1!#?f'!-Hp&O!#?f5B!#?fDR!#6h&ZO3SG[!#?f6!#Bx0Z!#f8-!v54Z!v5DZ!#33%<B!v2CZO4O1Q@!%1/?!t?$<B!#Bl+!-G>%P!v+6C!v+E!#=S'\!zB'!#BgE\O4SG]Q;t!#Bg'DQG\!#Bg`TfS!tW%^!4l4%G!,L%2!4k]+!#Bg-v!#Bg'`fT!#Bg;U!#Bg'a!#BgNU!#Bg:`QGaO2SGbQ9w!#BgQmp+05l!#Bgx!1ze$!#;h?VO5fV!#;h2!%sYAG!%sYCG!%sY&G!%sY4GcO4SGe!#?&5d!s-+!#Bd;e!#Bd~!#Bd5UO4SGfO3SGg!vfAUO5fU!vf3h!vfBh!vfD!8D\%SG!'-23!sB%!vc5i!#Bg~!#Bg2W!ywEWO5fW!v73jO4SGk!#BaLj!vGD!,#u%QGk!#BaejO5SGl!#Ba~ISQGl!#Ba\l!#Ba+l!#Ba~!#Baq62p+061!#BaCm!#Ba+m!#Ba-m!#Ba9KO4SGn!#Ba3n!#Ba;nO1QGmO2QGnO2QGm!$gfq!#>n/^!#>n>!#;?4Uf!636$G!$V=CG!$V=%Q<O!#?0BoO4O1Q<!#Zy@oO4Q<O!#?0+!-Qf%S!#?05F!#?0DVfU!u>%p!#?07!#At8!#rACG!#rA%Q<Y!ujC!3Q2$@i!uj@pO4Q<Y!uj,!-Om%T!uj6G!ujEW!#<`$SGq!uj1!#Ar=qO4Q<!$A6+HQGq!#Ao`X!#7;$SGr!4q-$!#Al1!4pn+!#Al,:I!#Al'sfX!#Al;Y!#Al't!#AlNY!#Al:sQGtO2SGuQ:K!#AlP61p+060!#AlxZ!#:sDZO5fZ!#:s2v!#>+A!$Z=CG!$Z=%SGw!zh5vO4SGx!#>/5w!s-+!#Al;x!#Al~!#Al5!5zN$Gy!vcAYO5fY!vc3z!vcBz!vcDz!vc'{!vc5z!#Ai7{!#Ai~!#Ai2[!ytE[O5f[!v73|O4SG}!#AiL!$VwCG!$Vw%QG}!#Aie|O5SG~!#Ai~ISQG~!#Ai\~!#Ai+~!#Ai~!#Air6p+06!2T/CH0!#Ai'!s1&!#Ai$H0!#Ai9OO4SH1!#Ai2H1!#Ai:H1O1QH0O2QH1O2QH0!#zXv!{'4!%SbCG!%Sb&<!$yKB!#;p4Yf!654$H2!#AT$l!#>h>H2O4Q<e!#>h+!-Y\%W!#>h5J!#>hDZ!#5z%H3!#>h7!u99H3!#@a$r!tw@3O4Q<n!tw,!-W5%X!tw6K!twE[!#;U$SH!+Qi1!#@_:H4O4Q<]!#@_'LQH4!#@_`\!#61$SH5!4vx$!#@_2!%CV6:!%CV'H6f\!#@_;!'F{%2SH7!#@_N]!#@_9H6QH7O2Q:!%CSQ65p+064!#@\x^!#9fD^O5f^!#9f1H8!#<w@H8!}QC!sh$3O2SH!,9_3!sB$SH:!#<z4H9!s-+!#@\:H:!#@\~!#@\5]!v`E]O5f]!v`3;!v`B;!v`D!%n$&H!$gZ3!sB%!v]5<!#@Y~!#@Y2!4p5$H!&7#A_O5f_!v:3>O4SH?!#@\KH!&77CH!&77%QH?!#@\dH>O5SH@!#@\~ISQH@!#@\[!sa$!#@\$H@!#@\~!#@\r:p+06!2ZNCH!1[D+H!1[D-HA!#@\9SO4SHB!#@\3B!#@\;BO1QHAO2QHBO2QHA!#w&s!#=X95!#?Q$w!#=X>!#;I4!5#d%O4Q<y!#=o+!-`H%[!#=o5N!#=oD!4~J%SHC!#=o5!#?>6CO4Q=!$xn+!-^9&\!tM6O!tME_!#:7$SHD!tM,!#?<=DO4Q<r!#?<'PQHD!#?<`!4}{&HE!4}{$!#?<2!#sc6:w!#?<'Ff`!#?<;a!#?<'G!#?<Na!#?<:FQHGO2Q:y!#?<Q9p+068!#?<xbO4SHHO3SHI!#8L@bO5fb!#8L2J!#;`A!&5jCH!&5j&HK!zg5JO4SHL!#;c5K!s-+!#?B;L!#?B~!#?B5a!zC%M!vcAaO5fa!vc3N!vcBN!vcDN!vc'!+tT3!sB%!v`5O!#?E~!#?E2cO4SHPO3SHQ!v=AcO5fc!v=3RO4SHS!#?HLR!vMDR!#?H&S!#?HeRO5SHT!#?H~ISQHT!#?H\T!#?H+T!#?H~!#?Hr>p+06!2`}CH!6$E+H!6$E-HU!#?H9WO4SHV!#?H3V!#?H;VO1QHUO2QHVO2QHU!#?Hv!}l4EO4Q=:!#=:'!-g~&_!#=:5R!#=:Db!#4M$!#=7078Q!-eO&`!s}6S!s}Ecf!5KP$H!5PI2!#>76WO4Q=6!#>7'TQHW!#>7`!5,X/!#>41!5,@+!#>4,;9!#>4'Xfd!#>4;e!#>4'Y!#>4Ne!#>4:XQHYO2Q;:!#>4Q=p+06<!#>4xfO4SHZO3SH[!#78@fO5ff!#782\!#:OA!%[bCH!%[b&H]!{a5\O4SH^!#:R5]!s-+!#>4;^!#>4~!#>45eO!#VPCeO5fe!v`3!'-nAH!'-nCH!'-n&H!'-n4!t+&!v]3`!#>1~!#>12gO4SHaO3SH!'-HAgO5fg!v=3cO4SHd!#>1L!$9}CH!#31%QHd!#>1ecO5SHe!#>1~ISQHe!#>1\e!#>1+e!#>1~!#>1rBp+06!+aaCH!5WX+H!5WX-Hf!#>19[O4SHg!#>13g!#>1;gO1QHfO2QHgO2QHf!#>1p!-In8!+od$2S!-In$!#<{1V!#<{Df!#4;$SHh!#<{EhO4QH!8MJ'2WQHhO!#V3+!sX6!t>5gff!t>%iO4Q=G!sr+XQHi!#=m^!-IN>!-Hw+!#=m,AF!#=m'jfh!#=m;i!#=m'k!#=mNi!#=m:jQHkO2QAG!#=mQAp+06@!#=mxjO4SHlO3SHm!#6t@jO5fj!#6t2n!#:3An!#6dCn!#:3&o!#:34nO4SHp!#:65o!s-+!#=m;p!#=m~!#=m5i!{@%!&PCAiO5fi!vc3r!vcB!#{OCH!#{O%SHs!vc5r!#=p7s!#=p~!#=p2kO4SHtO3SH!%i@AkO5fk!v=3vO4SH!%i@LH!$6%CH!%i@&H!%i@eHvO5SH!%i@~!u%$!%i@\H!%i@+H!%i@~!%i@r6Fp+06!+mgCH!%i@+H!%i@-Hy!#=p9_O4SH!&2N3H!&2N;HzO1QHyO2QHzO2QHy!&vdj!#;|Ji!9rU%4!uD7!$?V$!#<5$[!sc6!-SuY!si/!-Su04!%K,$A!sI$!'x781!-_$%mO!-_$+!6PZ%!+xV4!#=+,!-^^2mO4SH{!#=@'|!{&$!#=@8m!#=@'}!#=@Nm!#=@:|QH}!~e=fmO2SH~QH{!~P%!#=cOEp+06D!#=cxnO4SI0O3SI1!#6g@nO5fn!#6g1I2!#9~@I2!#6WB!sh$3O2SI3!#8x3I2O4SI!#:%/SI!6t;$QI3!s-+!#=f:I4!#=f~!#=f5mO!#TUCmO5fm!vc36!vcB!%l[CI!%l[&I7!vc56O4SI8!#=f4I7!s-$SI9!#=i~!#=i,oO4SI:O3SI;!vCAoO5fo!vC3<O4SI=!#=iKI<!vSD<!#5<%I=!#=idI<O5SI>!#=i~ISQI>!#=i[!sa$!#=i$I>!#=i~!#=irJp+06!2nACI?!#=i'!s1&!#=i$I?!#=i9cO4SI@!#=i2I@!#=i:I@O1QI?O2QI@O2QI?!#=ic012D!-dq<]O4QAKfS!+eB6jO4SIAfz!-h20IA!~6%!%`9$!s~$A!,$3$7QANp!-YL$!tE$[!-i475kO4SIBf{!-g?0IBO2Q!-ft%4_O!-ft&AAQ!-f`,^!-f`A5lO4SICf|!-f]$IC!uY$flO3f4f{O!,Hg9f!0WH'!<36$ABQ4Sfv!x=3fpO4f6!<2I;pO!+fS$f\!&+H6bfq!&+G'!-Z?5rO!-fa7c!~B%!$-z&!-J<2r!-fa8!s\2!vE2!s\$!xx6!s\/!-8?5!tp$G!t:C!-8<2r!4KS8!s\2!,kF1!t:%J!s\D!uN6;L!s\DN!s\6N!s\DP!s\6P!s\DR!s\6R!s\:!+lS'=!+zu'!s6%6!#@@3p!3Kz%ID!$hR2!s$,!#G$Bs!#G$,r!#G$UsO4SIE!#G$&IFQ4A!#G%;s!#G%&I!$3@Os!#G%9IFQIG!#G%=sO2QI!,qw%!#F~OKp+06J!#F~xt!#C;DtO5ft!#?v2!&#aAI!&#aCI!&#a&I!&#a4IHO4SI!&#a5II!s-+!#Fu;!&#a~!&#a6!z0$KO3SIL!vfAsO5fs!vf3M!vfB!&eJCI!&eJ%SI!-fV3!sB%!vc5NQ!#]`~!#]`1u!ywEuO5fu!v73OO4SI!%C}LI!%C}CI!%C}&I!%C}eIOO5SI!%C}~!u%$!%C}\I!%C}+I!%C}~!%C}r6Pp+06O!#FoC!%C}+I!%C}-I!%C}:iO4SI!%C}3I!%C};ISO1QIRO2QISO2QIR!'xqd!#BA8t!#BA8e!#=I0!-ps72f!sK2!-p_6!sK0!-p_:!sp3!54m8!sK3!54Y7!sK3!54E7!sK3!5417!sK3UQ=!$O//<VQ={!#@0/!%o=$!#@0+!52K7gO4SIT!#@0>!t/'!#FV2v!#FV8g!tv1!#FV2v!#FV8g!w]1!#FV2v!#FV8!t:2!#FV2v!#FV8!s\2!#FV2v!#FV8!s\3!uN6;L!s\DN!s\6N!s\DP!s\5=!5Zy0R!sH6x!x|/IT!x|1!xy2fwO4SIU!y87hO!/009!#F=9!:$o%!#E{L!tI$V!#E{'W!#E{>w!#E{'X!#E{Nw!#E{:WQIX!#E{=wO2QI!4AF%!#E{OOp+06N!#E{x!0MZ'!#?&<xO5fx!#?&2Y!#B;AY!#>rCYO!#B;%Z!#B;4YO4SI[!#B>5Z!s-+!#E{;[!#E{~!#E{5!z0$\O3SI]!vfAwO5f!3[h1SI^!vfB!&4TCI!&4T&I_!vf5^!#E{7!0vl&!#E{~!#E{'yO4O3SI`!v:AyO5f!3`X2IaO4SI!=\I%!#E~Fa!vJD!$I|$2QIb!#E~eaO5SIc!#E~~ISQIc!#E~\cO!#E~'c!#E~~!#E~rTp+06S!#E~C!8_5+I!8_5-IdQ3j!3=B$!#Eg/><Q!#Eg9><O1QIdO2Q><O2QId!#Egh!#@t4x!#@t8i!#=806<QAJ!#@O-!/#<72j!s\1!5<C8!sK3!5</7!sK3!5;s7!sK3!5;_7!sK3!5;K7!sK3!5;77!sK%!,L\=2!7P>3!5:L8kO4SIe!#?[<!#E2:zO4QAMO!#Dv=z!#Dv8kO!#Dv?z!#Dv8!s\2!#Dv2z!#Dv8!s\3!u:6!x96!s\3N!s\6N!s\DP!s\6P!s\DR!s\6R!s\:!#EF+!5@:A{O4SIf!xl7lO!/NPH!#d[3{!#d[,z!#d[U!ta$g!#E^'h!#E^>{!#E^'i!#E^N{!#E^:hQIi!#E^={O2QI!#J4%!#E^OSp+06R!#E^x|!t^$!#>b?|O5f|!#>b2j!#AvA!%^nCI!$2n%SIk!#Av4jO4SIl!#Ay5k!s-+!#E^;l!#E^~!#E^5!z0$m!vcC{O5f{!vc3!$FwAI!$FwCI!$Fw&I!$Fw4!t+&!v`3!<Zs&!#E[~!#E['}!ytE}O5f}!v73pO4SI!%W,$!#EXG!%ZTCI!%ZT&Iq!#EXepO5SIr!#EX~ISQIr!#EX\rO!#EX'r!#EX~!#EXrXp+06W!#EXC!-],+I!-],-Is!#dX831O4SIt!#dX3tQ!#dX:tO1QIsO2QItO2QIs!#Eoj!#@{2|O4Q>!#@{/!/7P7!3\l$!#=d+!/7<7!sK3!5E-8!sK3!5Dr7!sK3!5D^7!sK3!5DJ7!sK3!5D67n!#?\0!#?55n!#EJ2=1QAR!#?H9!,Qb$AR!--u%DQ=1fMO6!#e',!604&!tB?1@!tB,!,lDJ1AO4SIuO!,lG&SIv!t\'V!xm$!%Pr6p!5/6$!t&D!'GQ$IwO2f!/r1+XQ=;fPO6i313_H!z5$3!,m]$Q!,Ws6@O4SIxeQIxfJp+01EO1QIv!uS&!tf6!-{p&!{R&!$I,<!52B+ff0!#BM8!u^'!#BP$y!#BPM!s`$!#BS9!t9%=!$%U&QIyO2Q=F!#B@QZp+06Y!#B@w!zA$O4SIzO3SI{!#;S?!sR%5!s,$!#;Y2|!#>jA!%_TCI|O4SI}!#>m$!6?h3!sE%J0!#;d-SJ!|7%QI!'Zy$SJ2QI~!#BX;J0!#BXtIw!vODC!vO%!'fI2J3!vOAJ3!vOCJ3O4SJ4O3SJ5O2SJ6!vR4!sH%7!#BD4J6!vO&8!#BG~!#BG+!~&%!#BJB!sL%!vL$!'L42J9O4SJ:!#BPKJ9!v\D9!#Eq%J;QJ!%Sn/SJ<!#BVXJ9O5SJ=!#BV~ISQJ=!#BV[!sa$!#BV$J=!#BVOSJ>!#BY~!#BYE_p+06^O2SJ?!#B\@J!2`9+J!2`9-J@!#B\98O4SJA!#B\2JAQ!#B\9JAO1QJ@O2QJAO2QJ@!#B\_SJB!$H&%O!-Fc&N!s+$!#:^:!{f%f0!#9H/!zc5=!:T|$3Q!x$3Q!t?+[g03@!+4cA!z['!'kl9!&cs,p+01Bfpf2Q!3n@11Bf\O4f1O?Q!+-kI!#3ZKBO4SJCO3SJD!#3`CB!#3`$!'}#2JEO!1B5,!&fNA!sS$!sJA!t9%6!#E++0Q1CO1!+TSJJEO2O5!,^EMBO2SJFO!6Rg%!+2:5BQJE!$JO+!%S{7J!5?q$=!&J70!#3P?!']#$JGQJ!70h/!#9x3EO4SJHQ=!+/|%3[!w+$1Q!7E&5J4O3Q2|f0O!>}B$12`O!&/1=JEO4QJGO2SJIQ=;O!-63&!s4%!#a\-!%~>$O1!$,U>!zUGJ3!yAO3!yAHC!yA^3!yAI=D!y4>CQJ3!y4C!%pc$!s@5!u6%!'M$1J5QI!$2R/J7Q=A!xlEI}!xl=J6Q=A!xO,!s4$!xO/{!xO@!#fQ:6!>1k$!-3u%C!#fK4!#HqO[p+06Z!#HqRJ9O4O2QJ!%hd%J;!s-+!#FD;!%lKPJ2!#Ch~!#Ch0!'Q_$JJ!#71CF!#71$!'l^2JKO4SJLO!#CkK!&e=CJ!'39$JMO2SJNQJL!#_CdJKO5SJ!+-b~!u/$!+-b\J!+-b+J!+-bP!#CL~!#CL%`p+06_!#_#BJ!+-F+J!+-F-JPQ3jQAZ!#C22AZ!#C2:AZO1QJPO2QAZO2QJP!#^hd!#8xG9!#8xNK!#8xGF!#8x]K!#?;QFO2!#9&=F!{k$!#9&@K!#?8$!7Di-QJMQJJ!s70LQ=J!#8iD!{H3!#4?K!'rx$JQ!#4?CG!#4?$!'r~2JRO4SJS!#:7=NQ=J!#:7+!s4$!#:7,!tH%!#:7=!y8KR!y8HG!y8^R!#?2IS!y->GQJR!y-CR!#?2=!,^4$J!'K10!xQ/JSO3SJUQJ!7J4-!#EJ4RO4Q=O!yn~H!yn%V!ynDH!yn%H!yn3WO4SJXO!#FmORO4QJUO2SJYQ=O!z3,!s4$!z3/V!z3>!$$mA!u&%!/$&/G!#ANQQJ?!#c+yI!#\/GI!w9%!'a&2JZ!#_UA!&mmCJ!&mm%SJ[!z15ZO4SJ\!#_O5[!s-+!#CW;\!#bukJW!u[BW!u[3J!4vb$J!%[u4!sr&!uF3!-QM&!#E&~!#E&-!'Q:$J^!xfDJ!xf%!'jO2J_O4SJ`O!#E&K!%[hCJ!%{]$JaO2SJbQJ`!#E&e_O5SJ!$Cy~!u/$!$Cy\J!$Cy+Jc!#E&~!#E&Vdp+06c!#E&C!$C]+J!$C]-JdQ3jQA_!#E&3_Q!#E&:_O1QJdO2QA_O2QJ!$C]k!#>DBZ!#>DGI!#>D]_!#DVQJ!#DV?J!{?$!#>N@_!#DV$Z!#DE/aQJ!7Q`/J`Q=X!#=fj77O3SJe!#3WCK!#3W$!'p/2JfO4SJg!#DB=bQ=X!#=5+!s4$!#=5-e!#=5?!w}Xf!#CCI_!ws>KQJf!wsCf!#CC=K!#[O2!#9^0gO3SJhQJe!#C@?fO4Q=\!xX^74!xFDL!xF%L!xF3iO4SJj!#BrPfO4QJhO2SJkQ=\!xc,!s4$!xc-74!xc<!#BpEL!#Bp0K!#]@acp+06bO!$#3zM!#C,G!-|}$1!'^Y2Jl!#@PAl!#=5Cl!#C,&!$Nu3!sB$SJn!#@e5m!s-+!#C,;n!#C,li!u[Bi!#C,3j!uI%!$A<4!sr&!uF3!$A<~Q7SO3SJp!xRD!;PL%!'gm2JqO4SJ!2B-$!#BqGq!xbDq!#Bq$sO2SJtQJr!#BqeqO5SJu!#Bq~ISQJu!#Bq\u!#Bq+u!#Bq~!#BqVhp+06g!#BqC!/l,+J!/l,-JvQ3jQAe!#Bq3eQ!#Bq:eO1QJvO2QAeO2QJv!#Bqh!#<uQl!#AtQM!#At?N!zB$!#=#@!7Gf$=f!#Ac/sQJ!'_F/JrQ=d!#<B^!#^~D!;YC%!'l;2JwO4SJx!#Ab=tQ=d!#;}+!s4$!#;}-!#^~<!vS:OQJw!vSCw!#@T=O!#@T@xO3SJyQ7!#\n@wO4Q=g!w8_[!w8DP!w8%P!w83zO4SJ{!#@TPwO4QJyO2SJ|Q=g!wU,!s4$!wU/[!wU:!#@REP!#@R0O!#@Ragp+06f!#@R{Q!#@RG!;_g%!'Z|2J}!#=uA!?g;CJ!?g;&J!$@V4J}O4SK0!#>25~!s-+!#@R:K!$@PlJ!'#,AJ!'#,3J{!uI$K!|?6!&~s7K!$B{%!#@RyuO3SK2!xRDR!xR%!'d52K3O4SK4!#@RKK!$BlCK3O4O3SK5O2SK6QK4!#@RdK3O5SK7!#@R~ISQK7!#@R[!sa$!#@R$K7!#@R~!#@RVlp+06k!#@RBK!-cK+K!-cK-K8Q3jQAi!#@R3!<e|$!#@R6iO1QK8O2QAiO2QK!-cKe!#;g5QQJ}!#;gA!zH$1Q=!7y4/K5QK2!s704Q=m!#;&^s!}2DS!}2%!'gE2K9O4SK:!#;&<K6Q=m!#:e'!s4%!#:e-s!#:e;!v4?9!#>u=S!#>u?K:O3SK;Q7s!#>u>K9O4Q=p!vq_}!vqD!;ot%T!vq3<O4SK=!#>uO!t~$K;O2SK>Q=!4x&'Q!s4%!w6/}!w68!#>sET!#>s0S!#>sakp+06j!#>s{U!#>sGU!wH%!'W02K?!#<>@K?!#97C?!#>s%K@!yr5?O4SKA!#<S5@!s-+!#>s;A!#>skK<!u[B!%tq3K=!uI%!-l/3!sr'!uF3BQ!#>s}8HO3SKC!xRDV!xR%!'`D2KDO4SKE!#>sLD!xbDD!#>s$FO2SKGQKE!#>seDO5SKH!#>s~ISQKH!#>s\H!#>s+H!#>s~!#>sU70p+06o!#>sC!?8;+K!?8;-KIQ3jQAm!#>s3!<l3$!#>s6mO1QKIO2QAmO2QKI!#t:j!wz7!5$z>U!#;H2KFQKC!s70EQ=u!#:|]8F!}-DW!}-%!'cS2KJO4SKK!#>o=GQ=u!#:_+!s4$!#:_,!tH%!#:_5!#>+8KO3SKLQ8F!#>+?JO4!s;3!u9%4SKM!vE_P!vEDX!vE%X!vE3NO4SKO!#>CPJO4QKLO2SKPQKM!vb,!s4$!vb/P!vb6!#>AEX!#>A0W!#>Aaop+06n!#>A{!'Da$K!#^oDY!wI%!'Sc2KR!#;gA!&vBC!sh$3SKSO2SK!-sH3!sE$SKU!#<#5T!s-+!#>G;U!#>Gl!&|IAK!&|I3KO!#>G$V!uI5!&|77K!-9L&!#>Gxl!#CpEZ!xR%!'\t2K!~A$X!#>DLW!xbDW!#D$&YQKX!#>AeWO5SKZ!#>A~ISQKZ!#>A\Z!#>A+Z!#>A~!#>AV4p+073!#>AC!3X]+K!3X]-K[Q3jQAq!#>A3!<rM$!#>A6qO1QK[O2QAqO2QK[!#>AjKSQK!#i_/K!0q[61ZO4SK!$':^8i!|YD[!|Y%!'_Y2K]O4SK^!#=o=YQK!$&u+!s4%!#:3-i!#:37!#=J;]O4Q>D!ua_t!uaD\!ua%\!ua3_O4SK`!#=3P]!#6D3^!#3-$aQ>D!v5,!s4$3QB!,2;,!#=0E\!#=00[!#=0`73p+072!#=0[>9!vxD]!vx%!'Ol2Kb!#:&Ab!#6~Cb!#6~&c!yJ5bO4SKd!#:?5c!s-+!#<_;d!#<_l!&zwAK!$F53K!=h%$Ke!uI5!&ze7K!$:6$!#<_l!0@}$!x@@^!x@%!'Xh2KfO4SK!-~SLK!-~SCK!-~S%SKhQK!-~VeKfO5SKi!#<P~ISQKi!#<P\i!#<P+i!#<P~!#<PV8p+077!#<PC!/sP+K!/sP-KjQ3jQAu!#<P3uQ!#<P:uO1QKjO2QAuO2QKj!#<Pk!0{<61!6qf'!#9YW9>!|ED_!|E%!'[92KkO4SKl!#<<=hQ>U!#9,+!s4$!#<<,9!5gP&!#9=-!u<[I!u<D`!u<%`!u<3mO4SKn!#;oP!-Jq3Kl!~M%oQ>!$HZ+!s4%!uh/I!uh2!#;}1>!,C{Q77p+076O!#QUza!#hpGa!vw%!'L=2K!+}TAK!%VcCK!+}T&K!+}T4KpO4SK!+}T5Kq!s-+!#;n;!+}TlKm!u[Bm!y@4n!uI%!&xc4!sr&!uF3!&xcr>!$]rDb!x@%!'U<2KtO4SKu!#;nLt!xPD!sx$!=1:$KwQKu!#;qetO5SK!&xI~!u/$!&xI\K!&xI+Kx!#;q~!#;qV<p+07;!#;qC!&x,+K!&x,-KyQ3jQB!,bG3B!,bG;B;O1QKyO2QB;O2QKy!#;qd!#96>Kv!#:L=w!#<K6bO4SKz!#7y+wQKz!#7y/a!#7y3!#9+:!#:K+a!}8Dc!}8%!'XR2K{!|`D{!#62&|!uE7cO4SK}!uE,|QK}!uE0l!uE0!#O=Ed!#O=0c!#O=a;p+07:!#:p{e!#:pGe!wD%!'H|2K~!#8;A~!wdD~!wd&L!#7G4K~O4SL1!#8P4L0!s-+!#:p:L1!#:pk!zd,l!vFDd!vF%d!vF2L!&zRAL!&zRCL!&zR&L!&zR4!t+&!vC3!%aZ$!#f>y:8O3SL!$`zDf!v/%!'S/2L5O4SL6!#<#KL5!v?D5!v?'7QL6!#;|dL5O5SL8!#;|~ISQL8!#;|[!sa$!#;|$L8!#;|~!#;|V@p+07?!#;|BL!#\a%3BQ!s1&!#;|$L9!%U?9YO4SL:!#<;2L:Q!#<;9L:O1QL9O2QL:O2QL9!#Q-e7QL0QC!#O++L7!#9M6fO4SL!%L3/:5!#9?1!|f'!s?%!|T@g!|T%!'Ud1!sf'!#Qf&!s%'1Ef0!st?jO5SL<!s0$!sw5!0t$F0O6SL=!uN&!$uf@f1O6SL>!$v4ElO6O3SL!;S]$!$[>KHO5SL@!$[9MmO2O5SLAO3SLB!-eC7f3O5SLC!uU&!}k5f!-\>$LDQ?=O3SL!0yA&Cb!#<[B20O4SLFO3SLGO3SL!6\2&!yV2f6O4SLI!ym621O4SLJO3SLK!#UmNf8O4SLL!#Cq5SLM!#B{8f8!#6p2LLO3SLNO2SLOQEcO2SLPg03B5SLQ!wDJ24O2SLR!#6s%!zi%:!zi>24!{_$2!}l32O6i325HhavepB1132i335Hsrc!0n0$3i343Hs!s3%4i353Ha!s3%5i363Hp!s3%6i373Hk!s3%7i383Hb!s3%8i394Ho!s4&9i3:3Hw!s3%:i3;2g2pB213;!|wAiO!u^$!|9+L>Q?]O3SLS!{K/L@Q?HO3SLT!zM7m!zM%!4^&&LDQE1O3SLV!z4::lO3SLWO3SLX!sZ'!ya8!zJ$YO3SLZQ!xs%LOQEXO2SL[g03CFSL\!xEAp+023!x+?!u0$]Q!@cY$!&e]4QL]!&e^83O4SL!%#f+22Q2!=P%3!sc%!#5O$SQE!4?7$SL_O3SL`!#H`&3Q1DO1g03D_SLa!#Cc6L!>ha$!sC8!tY+bO2SLcO3SLd!t$1!s^%g03F1SLe!t$>Le!t$9fO2SLgO3SLh!t$'DQ3\Q!9hu+!&'32!s~%3!sKA!t-+iO3SLjO3SLk!v24GCSLlQ;F!tA4O2SLmg03GgSLn!tK64Q!s^+LmQ!sI2!tI&O4SLoO3SLp!{Q-g03I9SLq!ymAg03JLSLr!yj/z!uz7O5Q!srCQ!sm?!vD+sO!zh$tO3SLuO2SLvO2SLwO2SLxO2SLyO2Q1l!uf$^O2Q48QL`QLy!A-<$QL_!s:&dQLx!sN$!y3'c!s?&hQLw!s?0g!s?&kQLv!t$'j!s:&pQLu!sS0o!tL&!#35&tO2!6?G&!wS$5!yr8f!#@I$R!~b&!|/%3SLzQ12g03K!~:-O2SL{!vHD!xA$|O3g03Lo!sc1}!#A{&!tC'O9pB0132!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$!sV%:!#6S$p+01i!#67%LSQLTQLUQLVQLXQ!#4Z$L[g03NB!xiB!#9k'3O2!@ML$!t_[n0112O01!#Gy$fSfOfKfGfCf?f;f7f3O9pB212OQ!#;OK1hO2Q2nO6SL~eQL~Q2SQ>e!#CNQkO5SM0!s0$!#CN4!#9k-!#B[DmO6O3SM1!#:61@8O3SM2!-yg7f3O5SM3!#:6+!$Em720!$Em$SM4!#:O:}O3O3SM5!#:L+EXO3SM6!#:5+!#:]54O4SM7O2SM8!w=M25O2Q6sO6SM9Q!'W?8!w>%;!#:u>6!#?{$!0&I1!'W_73fO4SM:O3i3<2L!#?#$<!#@@$!#@7$!#@0$!#@%$!#?z$!#?s$!#?l$!#?d$!#?]$!#?W'L<!|&'?QLBQLCQLEQLHQLK!|&$P!v,ELR!u{$fz!{K$<!|%YSM;!}e,jQ1EQ!s7'!|=2TfPfLfHfDf@f<f8f4f1O:!|?&!#Pt'L:O3SM<eQM<Q2SQ:S!{rR!0km$1l!{ocnO6!#`M$!{l-!#J{Lo!%#6%!'C;50f3!1HK'!|;<!,_F$M=!tQ&!#JrG2O4SM>O3SM?!s]+LI!-_~$!|O?5O4SM@O2!|LN6!|L&!w}&4P!{X7!&V>$!tV%!&<O1!x7&<!|k?8!|k%8!|k41WO3i3=4Eal!|J%=!|\hM!y;'M1QM2QM3QM4QM5Q!#4,$M8Q!#30'4PQM:O3fv!{f$=!|JaA!|J,k!|J$A!|J8UfQfMfIfEfAf=f9f5f2f1O;!|L,!w'5f!<rv&SMBeQMBg03OX!#6q1YO3SM!$_+$g03P:SM!;M8&M!/gd&S!s1&2!#H/$!#gmBlO4SM!A]K+2Q!sx+!s`C!'\p'!AI&$Ef1!~F?oO5SM!5t\$!~Ib21!#;:$G!~L2@:O3SMH!-m}7!#;:$I!}}C4!#;:&J!}}M!#cE$3SMK!}z,F2O3SML!}}@8O4SMMO2SMN!~$N9!#;N'O!~'@!;;R$MP!z%:!:~b&SMQ!sH&!#rA7f>!~P?<!~P%<!~P:>3Ag!~=%>!~Ul1!zZ7:jO3SM!375$SMSQMF!~x'GQMHQMIQMJQMKQ!wW%MNQMOQMPQMQQ>T!~5$>!~we!~t&B!1V0'70QMS!{a&!t]Jfjf=O1!t`vbf0O1i3?1nn10212O12N01!#md$X1113?fW!#GC3!1<5$<!#4`$!s+$N!yA9f3!yc+TeQMT!1[7;!#3r$UQ>ff!/_z3f4O4SMVf>!&ST-M!%jn&g03P]!|1/!&:x?f5fWf0O9!#S?&1!Aq;$!#s+8f!5^]$2Q64Q1!%h,3f5O4SMWO!$}V%2@!B4L$QMWO2Q1aQMWQ!B4R%9Q1^O1SMXO2SM!5DE$!#|,$1WQCbO!66&%!vZ4!tL&!sV+!t}D6!t}0LI!ti4LI!ti%LIQ!tV4^!tV<6O4SM!5wQ&!#{qDo!#{q0n!#{qaFp+07EO!#{qPf8O4O2SM[!#t+%!#6e4f8O4SM!%m25LO!s-+!#y~:M!%m2kf7!#y:?f7O4QCeO2SM!%ly3f7O4SM!+Io5M!%l{hf9O4SM_O!#wtI!sU%`QDAO2QM_!#wRcf9O5SMa!#wQ~ISQMa!#wQ[!sa$!#wQ$Ma!#wQ80!#wQ~!#wQ?Kp+07!0rICM!8=R+M!8=R-MbQ3jQBP!x'&BQ!$4A6PO1QMbO2QBPO2QMb!%k5k8Q11QM[!#4v'M\!#6a4!BD:%M_!#4v3!z>$!s1%M`!#6;+!sa+!{L3:O4SM!?w_$QMc!su5=!#5m;:!#6l%!#5hC23!#5h/22!#5haJp+07I!#5hR!%+S@f!'zEB!sf$3SMdO2SM!$Wd3f<O4SMf!#4;5e!s-+!#6L;f!#6Lk!,,P@f;O4QDDO2SM!2J}3f;O4SMh!u76g!#6LX4U!#68K=O4SMiQDnO2!s]$!#68b=O5SMj!#68~ISQMj!#68\j!#68+j!#68~!#68VOp+07!7_MCM!2p1+M!2p1-Mk!$-c9hO4SMl!$-c2MlQ!$-c9MlO1QMkO2QMlO2QMk!#6]d!#6<+!?y7$QMf!#5E4n!#6<+i!sA2j!#5`;!0DD%!#5^C7!#5^06!#5^aNp+07M!#5^R@!#3&@@!#5^B!=G?$MmO2SMn!#3M3@O4SMo!#3M5n!s-+!#5^;o!#5^k!%@D@f?O4QDqO2SM!/;F3f?O4SM!/;E5M!/y}hfAO4SM!%m|K!sU%sQEJO2QM!%mWdfAO5SM!/xT~2ISQM!/xT\M!/xT+Mt!#5r~!#5rVSp+07RO2SMu!#5uA!%mY+M!%mY-MvQ3jQBR!#5^2BR!#5^:BRO1QMvO2QBRO2QM!%mYf!#55$m!#5@+sO!+2l&;U!v2$!#4xC;!#4x0:!#4xaRp+07QO2SMw!#4{PD!~G1BL!#4j@!%En$MxO2SMy!}Q4DO4SMz!|r/SM!,`q%My!s-+!#4m;z!#4mkC!#4m@CO4QBKO2SM!$Tk3fCO4SM}!#4m5|!s-$SM~!#4pcEO4SN0!#4pKEO4QErO2QN0!#4mdEO5SN1!#4m~ISQN1!#4m[!sa$!#4m$N1!#4m~!#4mVWp+07V!#CaBN2!#4j'!s1&!#4j$N2f5!#4d0!#Cm440O4SN3!#4{:N3O1QN2O2QN3O2QN2!#4{a!s-$[SN4!#4l%4qQN4!ul3Qp+07PO2SN5Q1!2F1$4!wg$12Q14QMw!}_$!vW/2Q1!sl4Tp+07SO2!sS%!sP/f2Q16O3Q!Bwd&pB112!$^QE2?!#6B0>!#6B2SN!/WVBf!#D%Q!+5A@f!+5@B!sf$3SN7O2SN8!~v4HO4SN9!#6=/N!9K0$QN!/A}$SN;QN8!#6@;N9!sa/<!#6Ca!-U$@fGO4QEuO2SN=!u@4GO4SN>!u@1!0eY%N!<}R%N@!#6FcIO4SNA!#6FKIO4QFKO2QNA!#6FdIO5SNB!#6F~ISQNB!#6F\B!#6F+B!#6F~!#6FFf7!#60AC!#60+C!#60-!0hl3fLO4SND!#6EC4O4SNE!wc$SNF!#6H6EO1SNGQNCO2QNEO2QNC!#6Kai3@2HvpB113@i3A2E!s2%Af1!#5p@Up+07TO!#5\&!sQ/!z=$!s7%f2O2SNH!#6%6!B|H%Q14QNH!{7%!BfY&!s[$I!78-$!wb,8!7IU&NJ!w?,J!w?/JQ!|g'2Q!BLr'!sg24O2SN!6O0+N!6O0-NKQ5!|j$f0O!BML,!sh26O2SN!1Lu+N!1Lu-NLQ!xV%!sh%!#8[CE!#8[0!=?=3!#3X'f1!#34'!#8=BMO4SNM!#5[>MO4QFtO2SN!+BQ3!sd%O!#5[0!1KM%N!+BV$SNQQNN!#7u5!v=%7O2SNRQ2~QNO!#GA17!#7|'SNSQNP!#4sUQNSfMO5SN!,Lz~!t6$!8aZ$NR!#4uV!5er$!sb$N!,L|&2!2:K7f!BdD3!Bd9O!zR':O2SNU!ty62~Q3<QN!<Le$5O5SNV!$V%%O1!'O'=QNV!'O%+G!tn&NV!?#%/100Q!BclGQNUO!?#d3!Bcc0!#7y%!1fY'!BcW+!$l32!#87^!BP<=p!4I5%NW!#6}%X!#6}6WO!#q_%f<O2SNYO2QNWO2QNY!#7+cB2EtpB113B!BM<'!#3~15O2SNZ!#3~+Z!#3~-!+2=3fKO4SN!C6U$N\!+b4$!BMl9!|w9!#3lA!/PD@f!/PCB!sf$3SN]O2SN^QND!#3x0!+0K%N^!s-+!#3u4NLQ2~QND!#3k16!#3k,`fLO5SN!#|=&SNb!#7+7D!#7+0CO3O2SNc!#Hd0d!z8[!z0>9!}B%4!yDPSNe!tV&Nc!u?,2!#9E0!uN+!tz/1!BID>!xoSQ!xoAQO4QGJO2SN!'yi3fQO4SN!%L#/!xU&f!s-+!#9T:;O2SNh!xg$g!xg2;!xg+fQO5!#8m,!A~3DNX!wH-!BQ$<p!-He%!2%;&2HQ1!2%;-2H!w7~fU!w7AUO4QGgO2SN!-ZZ3fUO4SNj!|q1!'wC%Ni!s-+!w:;?O2SNl!w:$j!w:2?!|{-mfUO5SNn!|{+oO!BO{_!/2D$!|/F1!|/+!wR&!wo,6!wRzTO4SNp!wU?T!#5WB!si$qO3SNrO2SN!%C83!sG%t!|46s!s-+!wx;>O2SNu!wx$t!wx2>!|4,TO5SNv!|7P!wr?=!wr52!B'~Gp+02J!B+%5!w[SSO4SNw!w[?SO4QGNO2SN!4'53!sd%y!w56x!s-+!w5;=O2SNz!w5$y!w52=!w5,SO5SN{Q!BW;=!zI%N{O2SN|!w\'N|!w\9!$`:1NvO4!wnI<O4SN}!wq+SN~!wt%SO!wwIN|p+02IO6S!#OW%!$X&4N!=iR&SO2O!5Mo$!><?$!BW_$N|O!BW_&O4Q!BWZ$O0QO3Q1hfRQN~!2@`$Q!s>$1QO2Q5DQO1!2VL$R3SO5!t:/!$kN$SDSO6!s=2O2g03TUSO7!uIB!$Or'KO2SO8!uY'!s'$g03UiSO9!siBO8!sl%fSO2QN|fRQ!$y%BfSQ!x}+!$x_5!vb$!+_S2SO4SO!;%l+!$x\8!wD'!sC$N!%Gi$SO;O3SO<!#>o&!$wZ-!|W3!sg$!$wU'NwO2SO=O3SO>!sd8!$x;2!sd0!sC2f!xu$SO?O3S!>aj'!$x5C!sx$!$x5A!v9%AO3SOBO3SOC!tz3!$wM<!t-%!$wp?!u-$4SODO3SO!%-c$!$Xt&!$vt^!uP&!$wcSGMO3O5SOFO3SOGO2SOHO2SOIO2SOJO2SOKO!$wL&O:!|z%O<QOK!$wL%O;!s:&>QOJ!$v^-O=!s?&@QOI!s?0?!s?&CQOH!t$'B!s:&EQOG!sS0DO!$wL/OF!$wL@fS!$wI3!zt%3SOLQ12Q!$w82NqO3SOMQ!$vk6O9Q1lg03W@SONg03XUSOO!#4_$1O2p+01OO;O3fP!t^,!sa%!2?p=10!Bcz?!#[-1Nd!#g-+23!#ZU+N`QN_O!#XA6Nb!#Wl{a!#Wl$L!#WlV!%`/$!sb$Na!#Wl~!#Wl&9O2SOP!#Wl;OP!#Wl'OQ!#WlGOQ!#Wl4OQ!#WlYOP!#WlmNeO6epB013!?Tg$2QN\Q4A!#bU$22!#8-+3@!zK%!sC&!s=&f!s6%SOR!s6&1!s6&S!#G7&SOTQ2@QOS!sG&0!sG&!%BK%!t$%!3P?$!s?%!1A_%QOV!t4,!/71$QOR!s|'g03Yh!t_%f1!|-+0!#j0$0000i3C2b2!uO$Ci3D2b!$_c$DSOW!uP&OTpB113C!s+$DSOXf0!#X5%N!+uj+!s1&O2SOYQ3DQNRQNOO2SOZf1!#;D-OY!tp%!s4&Z!s4$O!v]0!#Y7+8O2SO!&-h+O!&-h'!si-3DQO[Q58!w7+!#fAC!:$>02F!#fA;Q4A!#fBKO!#OR@OO4QFwO2SO!$a+4OO4SO]!#OR/O!#Y=%O!6^|%O_QO\!#FL5OPQ2~QO]!#FB19!#OK+O`QO^O!#f5UO`fOO5SO!$W@~!t6$!#5G$!#3L7!#5GB!sb$3!sb%O!#5G~3SQNY!#f'<Y!#5=+b!#5=Hb!#5=5b!#f'ZY!#f'~!#f'H!#eP4}O1QNuO2QN}O2QNu!#^rQ!$Xw&!~p+N!-77+NU!~f9NhQNg!s<'OWQOXf0!sa$!Afb$SOc!sd$!s4'df2!#4H/c!#4H/d!#4H32SQN!,iR%!tF/B!s<1!#4-DM!#4-0L!#4-HNmQNk!#?s8o!#?s{n!#?s$l!#?sV!+De$!sb$Nn!#?s~!#?s&BO2SOe!#?s<e!}\,f!}\If!}\6f!#?sZe!}\~!}\[!#Vk5BO4SOg!#pE'DO2SOhO2QOgO2QOh!}}]!#=l'!-^u%!|T3!sC%A!sC1!$2\$!}8,!#B9-!$uy&f2f1!%\I+SOi!s@,1f0O!+K\%!se%!#Av-j!#Av&j!sW,3f2!sq,g03ZI!#Ar@E1ypB013!BNP$<!u#&OipB1!s;$112<f0!uR&CO2SOk!8`?$!%^Z,!s9$!tu%!ue13B!ue/?`!uW'lQ17!8IJ$!sO,!uO/m!uO'mQ17!8-G$!uG,j!uG?!uB7l!uB8EO2SOnQ1W!B{<$7Q1WQOnO2Q28!#74%!sN%FO2SOoQ5!5}@%OU!t'$Of:g03[JSOpQ5UQOoO2SOqg03[gQ!sT&!,Xz'Oq!xz8Op!v;/1a!8D5$!vA'rQ1a!8Le%Os!sX,!vD/t!vD'tQ1a!81e%Ou!vG+\H!vGSr!vG2!#Cn2^O4SOv!v6&HO2SOw!BU|$aQOwQOvO!+Rz&=P!u`'!$\t$!#D}4`!#hzB`!}^$2SOxO2Q17QOxf0!}`+!2}s27!,]K67T!#a6$!%3PB7TO6O2SOy!zL%11p+06HQOyO3SOzeQOz!2wh@ZQ1[QMXO2SO{Q!D4s'MXO2!$`T&Y!xE,|!s/'}!D3~&i!se%!D4N+!uX$1SO~!D4H/!sk,!we$1SP0Q1oQO|f4Q1nO1SP1!3#\/!8Fi1?m!8F&&{!8DO%!8DG;!8Mm`!8mF%RO!3#H%P2!8?V`6Q>QQ1!8@J&SP3!suC?U!sH'g03\hSP!u;]S!tD+5Q?UO7SP6!8=`R!wW,!x5$!~-$P!=fB%!Cay$3Q17Q@4!2RD$!|@'B!{\&Bx!$L9$!xh+!s+/!8O{4!}g2p!8Wh$!|wAh!#co$1!s<4fWfdfjO!u]%5i3F!3hl$84pB213Fi3G!s7&!%d{$Gi3H!s7&1!s7$H!s='I!s=&!vC$3I!se%p!3#n-!#3o2_O4SP8!5RW$!#3K=_O4QH=O2SP!8@,%P9QP8!#G~$!#m;$WQ1!$[kF!9i-02X!#FOB3A!#Q@O!#T$AaO4O2SP:!#T'<aO4QHMO2SP!4i/3faO4SP<O!#sK3P;!s-+!#sK:KO2SP=Q2~QP<!#T/1K!#sK+aO5SP!,sn~2ISQP>O4O1QP=!#HwU!sb$3!sb%P>!#Hw~!#Hw&NO2SP?!#Hw;P?!#Hw'P@!#HwGP@!#Hw4P@!#HwYP?!#Hw~!#HwlNO4SPA!#Hw'PO2SPBO2QPAO2QPB!#HwS!#>Y%!||B`!||%C!||&OxQ5Z!|L/SP!9V9$QOx!s-+!|O;JO2SPEQ2~Q5Z!|O2J!#]X+PF!#sH&g03]LQP:QP;QP<fK!#@U2!5LZ67V!#@UIVO6O2SPG!#@U-JQPGO3SPHeSPIQPH!#@X?O{QO}QO~Q!#?A&Q!#?:1!8eXTP6!#=E'P6!#;~X!#8O'?WO2SPJQ17Q?!9+`$PK!#;z-?XO2SPLQ?!#A`0!#;j2;WQHm!#6`3jO4f:!8c`-!#:@$3G!#:i-!#:^;!vz\p-0!vw8!#>]$O2SPM!w%D!#@nX?!91K-PNg03^iSPO!s[7f3O6O!8XMI!8Y&$!t$+!xaCi3J4__p!#kx$J!v+&2!%%5%f0O2SPP!#P5$!8VX+1!xM53Jf0Q1aQ;!#GN$Q;Wf]O3!x;~!x;8Q!#HH7>t!s+$u!8es+SPQ!8elA3!99'-SPR!3I5`!98q$u!tm$!8]y$[O2SPSQ?R!3I@+PT!}`,T!}`I!}Z'!zk$0!%=Z$f1O2!#B'$11f1!s:&2O!7zO'!}I/!}C%18!xb$!#7R7jO4O2O2fa!x;[O!>/U&38!t7&P:O2O3SPUeQPUg03_M!#6V-!$%<4!%PtA!&5B-b!%M+$Ef0!$-5$!1ruG!$cw3bO5SPV!+KEM!sS$!&7,Ab!+,j\PV!'jtMfbO2SPW!'jt9fbQPV!'R[APVO4O1Q5!<Xq+1!+cQAPVO4SPXO3QH!<k'-!$3j3PVO!'8@3!-wN$Q!&6A5!sw$!s80HHO3O!4U],O2!#9t$!xUW2fcO5SPY!xUOY!xUEc!xU^Y!xUOc!'pH;fcQPY!xRCY!xR%^!xRMYO4SPZO3QH!'li?PY!xR6c!xR<Z!xR4P!xR3!#PLE!&}_02!&}_5!#MHv!yi33fdO5SP!6L2$!#Kc7!#M^C!/eO$!sb$P[!#M^~!#M^&QO2SP\!#M^<\!#M^+]!#M^H]!#M^5]!#M^Z\!#M^^!#MP~QO4SP^O!#MP&SO2SP_O2QP^O2QP_!#oIV!#4tV4feO5!#4qM!sf35ffO5SP`!#5/Df!#5/]`!#5/Nf!#5/<fQP`!#5/B`O!'N`8ffO!'c#>!}@4`O4SPaO3QH!2QC?P`!#5E5f!#5E;a!#5E3Z!#5E4!x:Z6fgO5SPb!x:Eg!x:^b!x:Og!x:=gQPb!x:Cb!x:;g!x:QbO4SPcO3QHb!x:@b!x:6g!x:<!>7V3Ha!x:1!#:WE!9}=02_!#:W~!#:W<7fhO5SPd!w5$!#5#$RO2SPe!#:aVd!#:a$eO2QPd!#:a~!#:a&UO2SPf!#:a<f!#:a+g!#:aHg!#:a5g!#:aZf!#:a~!#:a^UO4SPh!x`+WO2SPiO2QPhO2QPi!$'+Y!#4fT8fiO5!#4cDi!#4c\!t@39fjO5SPj!#4yH;Y!#4r:jQPj!#4rBj!#4r:j!#4rPjO4SPkO3QHm!#4r?jO4Q;W!#4a9!>sJ3Hl!#4a2!v~g:fkO5SP!+=cNfk!#8y<kQPl!w,C!<~p:!AZv$!w,MlO4SPmO3QH!33g?PlO4Q5q!w,:m!w,4t!w,/!#8fE!&za02c!#8f~!#8f<;flO5SPn!#8f,VO2SPo!#8fV!$<z$!sb$P!$<z~!$<z'YO2SPp!#8f<p!#8f+q!#8fHq!#8f5q!#8fZp!#8f~!#8f^YO4SPr!x`+[O2SPsO2QPrO2QPs!#8fZ!#3Y`<fmO5!#3VHH~!#3O:n!s}4=fnO5SPt!#3eB!<Z':fn!#3ePtO4SPuO3QI!1cJ?PtO4Q;r!#3e9u!#3e2I0!#3e0!up5o!up4>foO5SPv!upCv!up;o!upQvO4SPwO3QI;!up@vO4Q5y!up:w!up4:!up,!#6UEh!#6U0g!#6U~!#6U<?fpO5SPx!#6U,ZO2SPy!#6UV!-Cl$!sb$Px!#6U~!#6U&]O2SPz!#6U<z!#6U+{!#6UH{!#6U5{!#6UZz!#6U~!#6U^]O4SP|!x`+_O2SP}O2QP|O2QP}!#6UV!~D3q!z%4@fqO5!~AB!sZ3AfrO5SP~!~W;r!~WQ~O4SQ0O!>OA@frO4SQ!9VX$!~z=~O4Q<A!~z9!t1$!s811!~z/!uwNBfsO5SQ2!uw;s!uwPQ2O4SQ3O3QIL!uT?Q2O4Q63!uT:3!#5P3K!uT'!#5NEl!#5N0k!#5N~!#5N<CftO5SQ4!#5N,^O2SQ5!#5NU!sl$3Q!sb$Q4!#5N~!#5N&aO2SQ6!#5N;Q6!#5N'Q7!#5NGQ7!#5N4Q7!#5NYQ6!#5N~!#5N^aO4SQ8!x`+cO2SQ9O2QQ8O2QQ9!#Ve\!z0FDfuO!04<%W!}gL!sk3EfvO5SQ:O4SQ;!#4vBvO4SQ<!#4v@Q:O4Q69!~H:!?+c3!su%!#4t0!u7PFfwO5SQ=O4SQ>O3QI]!tl@=O4QIU!tl:>!#463\!tl%!#44D30!#440o!#44~!#44<GfxO5SQ?!#44,bO2SQ@!#44V!60r$!sb$Q?!#44~!#44&eO2SQA!#44<A!#44+B!#44HB!#445B!#44ZA!#44~!#44^eO4SQC!x`+gO2SQDO2QQCO2QQD!#44\!}@PHfyO!6ZM$I!14_?!s^3IfzO5SQEO4Q<m!}P9!zY4!,~'$!sJ?f!0gl$3!#3_/!tXBJf{O5SQFO4QIf!tXJF!tX5Im!#5y$!#3:C4!#3:/33!#3:~!#3:<Kf|O5SQG!#3:,fO2SQH!#3:V!5{Z$!sb$QG!#3:~!#3:&iO2SQI!#3:<I!#3:+J!#3:HJ!#3:5J!#3:ZI!#3:~!#3:^iO4SQK!x`+kO2SQLO2QQKO2QQL!#3:]!|sBLf}O5O4Q<x!|pI!sf3Mf~!#3m%!~]@!'`H$3!se4Np+01@!'Fy$!%KIC!%L4&38O2SQMQ6O!%Sc$1@Q!'EUE1A!tL4O!s=$O5SQN!%Kn<QN!'EO71AO4SQ!>$}+2!%Kq7Q!5qk%!sC7!sk+!+Oj$SQQO3SQR!#4D&!%L0?QN!%KJ,!sC2!s~&O2SQSO3SQT!sx8!%LD2!sx0!'EY4!sx'UO3SQ!4f1'!%LGB!s{$!'EVD!t'$3SQWO3SQX!t}3!%LG=!t-$!'E9B!t+$4SQYO3SQ!?;P$!%LJg!uS%!%LJSIuO3O5SQ[O3SQ\O2SQ]O2SQ^O2SQ_O2SQ`O!%LJ&QOO2Q48QQRQQ`!%LJ%QQ!s:&TQQ_!%K\-QS!s?&VQQ^!s?0U!s?&XQQ]!t$'W!s:&ZQQ\!sS0YO!%LJ/Q[!'DpC1A!%LM3!{9%3Q!%LJ5JCO3!%LG7!'$`D!~N$O6e!sRGQM!sR$!~|%!#7;'QKO3f!@z;&!$Zt2!'/r&Q!:pF5IzO3Q75Q3!'Y>/f1!'Xr3!s-$Ip+01J!sh13EO3!E=L$!'Z%M!#Vx$!t23g03`a!#8x%nO2SQaQ1Ap,2DW!$aY18!0/I689!$aYH8!:l6$Qb!$aY-mQQbO3SQceSQdQQc!$aY`!$ym:!:@+-?}O2SQe!:?h4Qe!:?h0!$XtE!s1&Of3!$Y#+O!:>,_!$Xx%!::%2=O2SQf!$Y%$3!$]z/!:9veQf!srg!$_b%R!sr4:!$zT_!:7Z'2f!&30&!&SV%f3O2SQg!$`'-3O2QQg!$zMH!z[,K!z`%!4z,<6!$[EXQ!{8a!$el1!$ebD!$_nB1|Q1}!$_X&Qh!wh+Qh!wdC!wR%f0!&8p$17f!F7>%Qi!v~/!%4K'wO2SQjftO2!vWY!6,t$!B>f&QaO2Q65!%\z$h!$JIFp!-$~$!#P$+!6/A5G!Bf2<!sE'2!62p7!s@'e!s@<f!s@<!62mHG!62m8G!#DI-!BD>4!t6&O!63%3!Dt/+!s4%!63%5!1vR%!s$1Q1!'sc7HO4SQk!}%$:!s%=;!'3Q$Ql!:O]'!s$-SQm!%~d'!wc8I!wcAJ!wc<J!wc<J!wc<J!wcPJ!wc9J!wcEJ!wc7X!wc0X!wc7J!wc8!v89K!v8<K!v8<K!v8<K!v8PK!v89K!v826{!u|5\!u|0\!u|7K!u|5!z_:LO4Q!yw&!v@6M!v@<N!v@<N!v@<N!v@PN!v@9N!v@27G!v@5d!v@0!-oG61N!v@6!u`9O!u`<O!u`<O!u`PO!u`9O!u`3T!u`5g!u`0g!u`7O!u`3!xx:PO4SQn!x{+!v#5Q!v#<R!v#<R!v#PR!v#9R!v#3i!v#5m!v#0m!v#7R!v#42@QAyQAz!v0:T!|&-!uk5U!uk<V!ukPV!uk9V!uk28<!uk5u!uk0u!uk7V!uk1!u$:W!u$PW!u$9W!u$3I!u$4KM!u$/KM!u$7W!u$/!w`:X!w`-!uD5Y!uDPZ!uD9Z!uD3^!uD5!#70/K!#707Z!uD0!tdM[!td9[!td3m!td->!+-^&>D!tY7[!tY,Q17Q>8!va+!taI]!ta9^!ta293!ta/!+%3&>U!ta7^!ta-!t%6_!t%3B!t%/!?s/&>!#>G7!0gB%!ub%Bb!ub+!t12a!t13e!xU5z!xU0z!t<7b!t<+!ss0m!ss5}!ss0}!ss7!0e~&17QCCQ!#D,+!s{%CP!s{4L;!s{/L;!s{7!4k1&!'Am%7Q1Wg03aOSQoQCtO1SQpO2Q1aQQp!'3G,!sQ-bbSQq!sQ&r!tl%Qr!'CT%CrO2SQs!s\0g03d5SQtQ4aO1QCu!uG&uQ4a!sN&g03dRSQu!#FS6gO4SQvO1Q2@QQuQ:?!s1%!t^'!t@$Q1aQCr!t|59Q?wO1SQw!u~7!t#$!%N1%Qx!v|$!sc%Qu!6rG6!65$$!sE$g03ejSQy!sJ=!vL-g<SQz!tK9{!w-&{!'VH+Q!FeJ$Q|!t[,g03hPSQ}!t`BibSQ~!sJ?!6hS6!sE0N!t0Bk5SR0!ujE!6=d6gO4SR1!ue%R1Q!uU,!zg%!6>`5gO4Q2!sC$2SQR!0Ij%1W!#WZ&!#sC0!}q%Qu!6G46!tn5:5!tW%:5!'Z`,:Q1:!yD%R2O1SR3O1SR4O2SR5!{i6lISR!#ag-:4O3SR7!yc%R7Q!{h0!s^-m\SR8!s^49!v7&9Q!t;&!%e;'Qvg03noSR:!%e@$7Q!se1=O3!}/&D3O!%V1'!tH%!sk+Cr!~s$O!&A<'8!vu$w!#nr9hO!'\U'!wG+!}N6hO4QR:O2SR;!w['Q!,,B2!td%!&H4+g040CSR<!x\8!tk5!#oe5!tk4R;!x0'!y+4!tL61WSR!%Tb$!y%$PPQ1af0!#TD/R3!:|a+!#gn%VSR>Q6G!#pKAgO!x;$!-qE&!#g@%QR?O2QR4O2QQu!#}Z2!z^+O2!s$QQ17QD3!#8`$I!{@,QoQ>jO1SR@!yh&@!#7h5QQqQ?ZO1SR!'SR%RA!yZ'QO2SRB!sW1!#7^&?[!sT%?[!#7^+Q!#7Y8jO4SRC!#7Y+V!}72DQ!tm%DQ!tm4!#7Q8!sw$D!t|&D!#7QCj!#5+,!#7L5j!~p4!#7G5!tA$E!ve&E!#4`,QuQ!#725!tA0~!sE@!#7,5j!#7,@!sE/!#7$5j!#7$F!uF$F!uF&F!#7$Fj!#7$/F!#7$\!tn5:!E;8$Q:SQ!#6]4Q!#6X0RO3SRG!xj&GQ!z]0!sY,8!sY4H!ub&H!#6S3RCQ!#6N:YO3SRI!{u']O2SRJ!#6T9DQ!#6TOk!#6THkO4SRK!#6W%L!#6W=]!#51/Q!#6R5j!#6RJ!ti4RL!#6R=!tG3=!sX$!#5vE!'z6$RM!#5v2M!#5v@j!#5vW!#5F1D_O1SR!6;-%RNQRJO!#5;7D`!#6Z%`!#5;0RK!#4|+Z!#4|2]!#4|%]!#4|I!xR$O!tZ&O!#4|Ck!#4|@k!#4|F!tA$P!{x&P!#4|Ck!#4|@k!#4|@k!#4|@k!#4|@k!#4|F!uF$!#9<%RQ!#4|Fk!#4|/Q!#4|\!tn5MC!tW%MC!#4|DYO3SRR!xj&R!zF1!sY,!'wn%RI!#4j4K!#4j:ME!#D:'MUO!#D::D]!#4dOl!#4dHl!#D:'S!#4a<!td$!#4a@k!#4aJ!tf4RS!#4a<!tG4!#4aKk!#4a$T!#4a2T!#4a@k!#4aTQ17QMU!#U9&!#4i-!$E?1p!+6=%1SRU!y]&UQ!+$O7!sP&SRV!t1&!#5D3E!%_K%E1!#CYCnO4SRW!#5[+k!#5[2~!#5[%~!#5[I!sw$X!u8&X!#5[Cn!#5[@n!#5[F!tA$Y!|i&Y!#5[Cn!#5[@n!#5[@n!#5[@n!#5[@n!#5[F!uF$!E6n$QRZ!#5[Fn!#5[/Z!#5[\!tn5M!E[a$QMR!#5[DjO3SR!#Jm%R[!#BL&~!ze0!sa,8!sa4\!uj&\!#5u4W!#Ca;lO3SR]!t;&E;O2SR^!#5{:~!#5{Oo!#5{HoO4SR_!#5~%`!#5~<E;!#5~Cn!#5~J!ti4R`!#5~<!tG4!#5~Kn!#5~$a!#5~2a!#5~@n!#5~U!#4s3?!'}Y%?=!#C91_!#4\+m!zk2E;!yX%E;!#4\I!x&$!+71%Rb!#4\Co!#4\@o!#4\F!tA$!+$H%Rc!#4\Co!#4\@o!#4\@o!#4\@o!#4\@o!#4\F!uF$d!uF&d!#4\Fo!#4\/d!#4\\!tn5L!sq$aQLW!#4\DlO3SRe!xj&eQR^O!#4T6!#I{%R]!#4B4_!#4B:LF!#C9'L!zE$!#4<7E;!#4<N20!#4<G20O4SRf!#4<%g!#4<<!tg$!#4<@o!#4<I!ti5Rg!#4<<!tG4!#4<Ko!#4<$h!#4<2h!#4<@o!#4<RQ17QLY!#C:0!#4D&M!#4D%M=!#B9B22O4SRi!#4[+~!#4[2!&DC%EX!#4[H!sw%!'}e%Rj!#4[B!4CC$Q!#4[:!sE,!#4[=!tA%k!{i&k!#4[B!tA1~!sE@!/xW52!#4[?!sE0!#4[4!uF6!/xp5!uF$l!uF&l!#4[E22!#4[/l!#4[[!tn6M?!tW%M?!#4[CM>O3SR!'uR%Rm!#@|&!65$&!#4c28!sa4n!uj&n!#4u4i!#4u;sO3SRo!t;'cO2SRp!#4{:X!#4{<L!0N\$!#4gA3O4SRq!#4g%r!#A}=c!#4gB!wz$!tU6f!tU1Rr!#Ai=c!#4SY!xU$3SRs!#4S2s!#4S?!y4%O2!s$M!{o'q!{z+E^!#3g2!#?L%Ec!#3gI!wI$t!y{&t!#3gC3!#3g@3!#3gF!tA$u!z[&u!#3gC3!#3g@3!#3g@3!#3g@3!#3g@3!#3gF!uF$v!uF&v!#3gF3!#3g/v!#3g\!tn5!$t'/!~+%w!ti&w!#3yC!sV%!$%~%RxQRpO!#3q6o!sw&o!#3_4q!#3_;|!#]i+7O!#AV4Lz!#AKJ4!#AKH4!#]^'y!#]^=7!#3_C3!#AHJ!tf4Ry!#]^=7!#3sGLiO3SRz!#3_2z!#3_@3!#3_PQ17QM7!#A2&!#@g85!|6-Ez!z22F!sk$aQF2!#3{I6O4SR{!y}&{!#3{C6!#3{@6!#3{F!tA$|!zw&|!#3{C6!#3{@6!#3{@6!#3{@6!#3{@6!#3{F!uF$}!uF&}!#3{F6!#3{/}!#3{\6!#3{@2!wC:~O3SS0!u$%S0!#4:C!sV%!#c\%S!&?0%!z%$O2!#A5A!sa%!zS&S2!#4T3!{F66!#34$!#4h6!uF67O4SS3O3SS4!tf'=O2SS5!#A`9F2!#O]O7!#58H!tT$6!#5;$S7!#5;<F=!#5;C6!#5;J!ti4S7!#5;<!tG4!#B0K!64_$S8!#5O1S8!#5O@6!#5OQ!{I%F8!#4~2=!#4~%=!#4~I!wP$!&ba%S9!#4~C7!#4~@7!#4~F!tA$:!{I&:!#4~C7!#4~@7!#4~@7!#4~@7!#4~@7!#4~F!uF$!#`Y%S;!#4~F7!#4~-S;!#4~\7!#4~@!~G%<!ti&<!#4gC!sV%!#V2%S=QS!sV/!sY+S4!sw&4!#4M3!~2%!#49I!79{$!#B7%MO!#\g:F=!#40O8!#40H8!#BB&S>!#BB=M!#4,C7!#4,J!tf4S>!#BB=M!#4,Z7!#4,$!$=U2S!$=U@!y_%O2!s$IQ17QMM!#BT,FT!|43U!y9%;U!#456;I!sj%;I!#3v1K!#3b>:!#3bF:O4SS!$>u%S@!#3bC:!#3b@!sE/;M!s1,O!#3:>!tv5;!$+Q%;!$+Q5S!zd,;!$+=\!tC6!#@gB!vH$AO3SSB!vM&B!~~E!sV$C!~~&C!}r&;U!y,&!#@g>!sa%D!t9&D!#3@3;D!#3@M;O4SSEO3SSF!tR'XO2SSG!#3I0!@:o'!#39A;!#39H!tD$H!#3<%I!#3<<;X!#3<C:!#3<J!ti4SI!#3<<!tG4!#3<9HO3SSJ!#3$2J!#3$@:!#3$O!{e0!#g`%;!#g`J!w/$K!y|&K!#?zC;!#?z@;!#3>F!tA$L!z\&L!#3>C;!#3>@;!#?z@;!#?z@;!#?z@;!#?zF!uF$M!uF&M!#?zF;!#?z/M!#49\;!#?zA!}n$N!ti&N!#3zD!sV$!$?N%SOQSGO!#3r5S!$J2%SF!#?z4H!#3`M<!#?z,!$4742<O4SSPO!#@9:;X!#@9O<!#3~H!tC$Q!#3~%R!#3~<!tg$!#3~@;!#3~J!ti4SR!#3~<!tG4!#@<K!60R$SS!#4:2S!#4:@;!#4:L!yL$P!$:03;e!#4B%e!#@/7!#te%;!#te2k!#3o>>!#3oF>O4SST!zk&T!#3oC>!#3o@!sE/;l!s1,m!#3G>!tv5;!#p~%;n!#304o!#@/,n!~t]>!#@/S!vH$UO3SS!FYH$QSV!#33D!sV$W!xe&W!#>[&f!xz&!#@/?!sa$!#:I%SX!#@/4g!#3MM?O4SSYO3SSZ!tR'sO2SS[!#@/1q!#3/H?!#3/H!tD$\!#3/%]!#@/=s!#3/C>!#3/J!ti4S]!#@/=s!#3/HiO3SS^!~s3^!~sA>!~sN!#?gA!vg$_!y\&_!#?gC?!#?g@?!~vG!tA$`!z<&`!~vD?!~vA?!#?g@?!#?g@?!#?g@?!#?gF!uF$a!uF&a!#?gF?!#?g/a!#3q\?!#?gA!}N$!F6/$QSb!#3ZD!sV$c!x|&cQS[O!#3R5S!$F@%SZ!#?g4\!#3@M@!#?g@@O4SSdO!#?g;s!#?gO@!#3^5;v!#3G%e!#?P=d!#3GC?!#3GJ!tR4Se!#?P=d!#?PZ?!#?P$f!#3[2f!#3[@?!#3[J!y3$d!$6D1wQ;y!#?0%y!#3L0<8!#38>B!#38FBO4SS!F-=$QSg!#38CB!#38@!sE/<:!s1,<!~h?!tv5<!#hN%<=!~Q4<>!y{,<=!~=]B!#?0S!vH$hO3SS!E}g$QSi!~TE!sV$!#D6%Sj!}H&<!xz&Q!#?0?!sa$!$9=%Sk!#qzFB!#qzOC!#3&,<BO!~k2!@9T'!~[BC!#?;HC!#dW'l!~o=!tT$!~oAB!~oK!tf4Sl!~o=!tG4!~o9<5O3SSm!~[3m!~[AB!~[L!%4$'<!/Oj%!s4+!#?D5!x,%!%=_72DO4SS!%EK%!Bje&S!:pC&!%d|/9!%d|699O4SS!=R7G9!%e#$S!=R7-7mQSpO3SSqeSSrQSq!%\m~!%\m0!']s,!%\xFzQ11!vD$SSs!%]'&St!%\xF>7!%\q$QmO!'B&/f0Q<yf9O!%\dY!t/$!8@y+!w|$!xj6!xN$uO3Q!v}\!'G]&!'BK4zQ>~O3SSv!%hJ@!=Tl&!=T|3!=$A6!%h|&!=U'-!s2F!%i?d!=U2-;Q1;QR2!=+-%SwO!%h?H!'J<9!'I_94O6SS!tdBSwQ1|Q!z0+!tQ-St!%htN!'Ie'11Q?;Q2@f3Q17f2!{8&yO2QSy!z[+!%hQ5!'Ik$!#L,:NO4SSzO2QSz!{:$f<!7f<-!{<Y!'pV,21100!8+q$i3K3_H!,q>$Ki3L2!H#9$3L!+Bq'1!s[&!+Bq1i3M3_H!,q}$M!sSEN3_H!,rX$N!sSEO3_H2!sS$O!sSEP3_H!'NA$P!sSC!sL$1!sLG2Q!sL=i3Q4Hsw!to%Q!vX%!sT+0!tH>M!sLHN!sLHO!sLH!v0ji3R4Hok!uh%R!v^c!zW$RQ17Q=J!|>$g042!#Ag,!&0>7!'L7B!E,x0!#;m+!E,j2f6!#>y$fpO2SS{Q30QC^QS{O2SS|fP!'xQ&O!1LM%BQLIf8O6f!'k[017!=Cf$30QCe!sw&qO2SS}O2SS~!#A2$1[QM^O!%<j&[!t%,!sg'Q1WQ!sS,f0!sR4JQ!sR0!tA$!t1$T0!t1+Qk!s]-!%}E1:!%}E6!3h#%!%}EC;O6O2ST1!#?D,6oQT1O3ST2eST3QT2!#;E`1!%}K?>zQPQO3ST4O3ST5!==aF!#;O8!s<'4!s64BtO4O4!=>,-O4ST6!7yp%!']RY!#:<96O6ST7!#;zA!%~2-!%pT$:Q1\O1ST8O1ST9O1O2ST:Q?6O3ST;Q!=I:-!%}Va?RQ!=<mkT:!'{>0T<!#DII!{V%{Q?SO!&$u$uQ11QPS!=K2$T=!ua'!&#8Q!s+$fp!#=N1!s%%2@f!8Lr%f3f0!=Sf$O2QOu!{\%f!Bd{%T>!}>,Bx!}j+5O2!#E[,!s+/!=7l;!#>8&!'xd7p!%i,%T?Q7!#]<$T?QQn!#3i%yO2ST@Q7[f_f`p+01LO8!#>UXQC^f<O6!#54%QMZf3O6Q!~2\!vm'!#JS2!'a2C!+&?,!#JSE!+$b'!'`qOP!#JN%?X!#JN0!'`V'T@QDqfcO!'eJZ!vUa!#N#S?:!&0'/!&'AF!'h^%QP7!#MG1T@fc!#MGZ!#:C&T!t2&T0!=b|,STA!sF&!&Pr4p!9i-%1QTA!z2e!s%7!=RI:?gO1STBO2STC!#9f&!=R:&!=R/'!=Q|&Q?mQSvO3STDO3O3STE!&7}E!s+4!#9d&9!s<'2Q!+_`$f9!'jD,TFO4!s7/!#:a'!se3!#:k,s!#Nd$f!t>A!s6-p!sU$3!tg;!s+%q!tf1Gf5!#O{0!#O}bR!&3N0TH!#:T`!#Pt3?zO1STI!#;p$JO!&;+k!t2&@O2STK!s}g!#;3$TJQTK!#;3%!#><,T9O2STL!=PK&nO2STM!'oV'!#=3`M!vQ-]O2STN!s}hL!s},T8O2STO!vDm!vJ&OQTNO3!=WK+!#@;4U!=Q%-!#>aX2!HzD$h!s+$i!s+$ji3S4__x!-E,$SQ!#3z7!s%%Q!;00$1f1f8!#aZ$1Wf:!#hS$30f:f;O2Q30f8f9O2!#H%&f:f8O3STPQTP!#?M%30f9f:O2STQ!=Q]$8!sj+7!=QJ&!#?^7!s+;!#?v;!=Pd6pB113S!=u%457O!5y:95!$Q?$!sV274!sV;74!sV78D!sV;8D!sV%aQT@!#9I9!79E$vp+02Zp!>$%%4Gp!7v%&Pp+07dO@!#;3YJTp!CC>$QBFf@O6OHQ2!'pMI!&eN4BF!#Q%$TR!&bw3S|f6O5O5STS!+>?'3!8CgBQ!sS$!&A$&C!%28$!s\D!#KZ$T!s^+S|!#j'%!#rP%!'?]PTS!'KzIU!'?J:6QTS!'1#ATS!#>v$!&/g+1!&nFA!sX$3QS|!#lB'!&^R2TSO4QLI!&/p4!xKZ!'/]5!|'%!#Ti$U!xa5~f7!xa%V!xaOV!xa/e!xaJ7!s[-S~!x^`!'|II4NO5STW!xa97QT!'|BBT!'|B$TU!xaM!2\=$S~!xa=VO4QM^!&2f0!&qGC@!sv%!&qG&?O!&qG~!&qG&f8O4O1STX!#Oj%rO2STY!&q38LNQTYO2f8!&pi~!&pi&uO2STZ!&pi;TZ!&pi'T[O!&piFT[!&pi4T[!&piYTZO!&pi~!&pi\55O4ST\O1QQjO2QT\O2QQjO4O!'uKx!yyH9!yy%]!xH&sO2ST^!yy9DAQT^O2f9!yy$!#4\L!tWI!$][$!tT%tO2ST_O2ST`!tW8=Q!sD%af:!y|%b!#51,D=!#5fI:!s[-Ta!#5f_!'r=I2I!#;F::QT!'r6BT!'r6$T`!#5cL!+2C$Ta!#5c<bO4QMc!&AK2!xEn!$Ug$TZO2STc!x;8D!sD&df;!x;%e!x;/D!x;J;!x;/d!x;`e!'eWN;O2STf!xE;;QTe!xECe!v@%c!xEM!/]R$Td!xE=eO4QMh!&BJ-!#;$C!,_?03C!#;$u4_!~>&vO2STg!#3l8MdQTgO2f<!#:g~SQT@!#:]<@!#:]+h!#:]Hh!#:]5h!#:]Z@!#:]~!#:]^9O4STi!#7L'{O2STjO2QTiO2QT!#:gW!#3pZ4g!#<2$!#3W6n!sA$STkf!22I$!#3T,n!#3T&4h!#34+k!#34^!#5\H>!#:{,xO2STlO2STm!u58jQ!sD%nf>!zB%o!#4>H3}!#44:>QTo!#44B!%\N$Tm!#44Lo!#44$n!#44<oO4Q4i!&OX0!w${?!#@V$p!}t$STq!vy8q!sD&rf?!vy%s!vy%l!vV9?QTs!vVCs!vV%q!vVMs!vV%r!vV=sO4QMq!&Or+!#7bC!1d$03G!#7bv!#t7&zO2STt!#7b9mQTtO2f@!#KK~!#KK&}O2STu!#7l<u!#7l+v!#7lHv!#7l5v!#7lZu!#7l~!#7l^=O4STw!#4=&p+0!#iO$xO2QTwO2QTx!#7oW!~6g4pQT!#7|9EJ!sA$fA!yq$!#V|H0!#5g:B!#3[IB!#3[$y!z0&|O2ST!{f${!tq8FQ!sD%|fB!z6%!1%#BT!@vE$T{!#3DL!2f7$T!#]i=}O4Q4!#3D,!uu5C!uuJ!<}=$T~!|Z$SU0!uk7BK!sD&1fC!uk$U2!ukBU!%aT$U0!ukL!sX$3QU1!uk<U2O4QM}!&\d&!#6/C!1W?03K!#6/vu!yL&~O2SU3!#6/9xQU3O2fD!#6/~!#6/%p!2Aj%U4!#62;U4!#62'U5!#62GU5!#624U5!#62YU4!#62~!#62^AO4SU6!#62-DO2SU7O2QU6O2QU7!#62V!}N3!#5j8wQTx!#5j9r!sA$fE!yT$!'t]A!~PH!@[~$U8!u^,AO2SU9O2SU:!tQ8nQ!sD%;fF!yN%<!~<%:!~<M!%&U$U;!~<=<O4Q4x!&gz/!u\_!2'5$U=!{V$SU>!uO8u!sD&?fG!uO%@!uO%>!uOM!$l=$U?!uO=@O4QN!9f>$!#4cD!1KP03O!#4cv}!xh,CO2SUA!z89N7QUAO2fH!#4f~!#4f,FO2SUB!#4f<B!#4f+C!#4fHC!#4f5C!#4fZB!#4f~!#4f^EO4SUD!#4f-HO2SUEO2QUDO2QUE!#CrZ!}5K50QU7O2SUF!y^7FK!sD$fI!y^$!|n$F!|nL!~KI!8-]$UG!uy,EO2SU!'bb9FGQU!vA$IfJ!yf%!:Uj$UI!}{=JO4Q5!<W+'!u/l!<t9$UKQ!{_830QFN!sA$SULfK!tz%!1o$$UL!tz=MO4QN[O!'gjF!1@R03S!#3uu55!w\,GO2SUN!#3u9]QUNO2fL!#3u~!#3u,JO2SUO!#3u<O!#3u+P!#3uHP!#3u5P!#3uZO!#3u~!#3u^IO4SUQ!#3u-LO2SURO2QUQO2QUR!#3u\!|`S56QUE!|G:t!sA$SUSfM!#4#%3QUS!|D<!}fI!@TK$UT!us,IO2SUU!tR:oQUUO2fN!tO%Q58O3!u=8!z,%!si8w!zH%OO5!'hD$!}v&!3k~40!-3e5!A;|1!$xK1!sY$!s:3!sY3XQ5!7m0+!3IF50!3IF4!sj3!$i71!sY$!s:3!A=v2J!t46J!sYAL!sY6L!sYAN!sY6N!sYAP!sY6P!sYAR!sY6R!sY7!%##'!z[2f!#4/%!%1m+!sG31O4QNg!}''O2!s$3!s]&!34p21O!3ly68VO4O3f:!z#:2!z#6R!z#A3!z#6S!sY1!ti33O4Q5C!z8?3O4QOA!z#?3!z#6S!z#A3!z#6S!z#A3!z#6S!z#A3!z#6S!z#A3!z#6S!z#A3!z#6S!z#'OL!yc+MVQNt!yR>!xE<4!xE6!A4911!<$E3fTO4SUV!xH?4!#3Z5!s\$W!x\?4!x\6T!x\A4!x\6T!x\A4!x\6!A6}@!sY%N!sYAP!sY6P!sYAR!sY6R!sY7!#3]'N!?|~%UX!xj,WQNj!xj;!x2'!ue25O4SU!3}q68ZO4SUZO3!'Ys:f6!yH6V!~gA7!#4R4fWO4SU[!yY?7!yY6W!t71!yB37!yV6W!yVA7!yV6W!yVA7!yV6W!yVA7!yV6W!yVA7!yV6W!yVA7!yV6W!yV1!#9l2!wM$\!#:80M\Q5!B:;B!xT68O4SU]!s=4!A,P-!xT68!xT6X!xTA8!xT6X!xTA8!xT6X!xTA8!xT6X!xTA8!xT6!A0G@!sY%P!sYAR!sY6R!sY7!xT+5!B9Y1M!,hQ4YO!3aW:!xL99O4SU!:G%68^O4!#35,!s^3:!~Z6ZO4SU_!y+?;!y+6[!y+A;!y+6[!y+A;!y+6[!y+A;!y+6[!y+A;!y+6[!y+A;!y+6[!y+A;!y+6[O!~Z@[!#Ei2MfQ5U!y+:!tG&!#Dz4\O!+3r7m!t}1!#9$2\!3rp7!s\3!yO3\!#Fk7!s\0!yc6\O!3nn6!t:3!yR3\!3nn7!s\3!yU3\O!3nn6!s\4!uN6;L!s\DN!s\6N!s\DP!s\6P!s\DR!s\6R!s\:!yx+RV!#LR@]O4QD~!#LRC4f!#3n6bO4O3fj!zE:^!zE9o!zEA_O4QRf!z1?_!z1820!z1A_!z18!s\0!z16_!3uy80!z1A_!z18!s\4!uN6;L!s\DN!s\6N!s\DP!s\6P!s\DR!s\6R!s\:!z1+L!A@615ZQLJ!#LxV`!4$28!<=O1!y53`!y591!y5A`!y591!y5A`!y591!y5A`!y591!y5A`!y591!y5A`!y591!y5A`!y591!y5A`!y591!y52J!y51P<QEX!#MCA4o!#4,6fO4!#M+=bO4QRq!y@?c!y@94!y@Ac!y@94!y@Ac!y@94!y@Ac!y@94!y@Ac!y@94!y@Ac!y@94!y@Ac!y@94!y@Ac!y@94!y@1M7!#3O1`QM@!#LtTd!xU95!xUAd!xU95!xUAd!xU95!xUAd!xU95!xUAd!xU95!xUAd!xU95!xUAd!xU95!xUAd!xU95!xU2@!#@1@eO!7tr$!#M1=4v!~~7!/~I%!y,:fO4QF8!xq?g!xq98!xqAg!xq98!xqAg!xq98!xqAg!xq98!xqAg!xq98!xqAg!xq98!xqAg!xq9!:cP1M!Bk~15!4/#3p!>rm%!#LyP!s\&!s=64!#@y1!#?N59!#?e7!s_3FT!z964!#Ec@!te+G!t+C!y_69!yv84!#Ei@!t@+J!s_DL!s_9L!s_DN!s_9N!s_DP!s_9P!s_DR!s_9R!s_:!#S}:!sH&!zA1;!4[;641!zA;!#4;-~!#4;6n!s`$+02O!zi=;!zi92!um1SQ!zU73!sK1!#;75<!#;N7!s_0!zi9<!zi93!ziD<!zi93!ziD<!zi93!ziD<!zi93!ziD<!zi93!ziD<!zi93!ziD<!zi93!ziD3!zi4e!sM74O4SU`!#N6F;\!yg7!#CI2]!yS7!#GR2!4OE6!sp4!<SK6!sK4!<SK6!sK4!<SK6!sK4!<SK6!sK4c!x37!sK3d!ww7!#F31U`!wc2!4IC645O4!#LaA57!w669!~i$!#@a'S!x#86!u+1!~h6@!~h97!x;2G!s_8!xO67!t@1!~h6@!~h9!s_2!~h6!BEP8!s_4!uZ9;L!s_DN!s_9N!s_DP!s_9P!s_DR!s_9R!s_:!~h?7!~h3<!-YG648O4SUa!#MOD;w!y+78!y+2x!xp7!#D42y!x\7!sK3!4<<6!sK4!4<<6!sK4!4<<6!sK4!4<<6!sK4!4<<64!#F+1Ua!w<2!wc8!#F+<!s\%5>!~?7!}s$!~?+@_QAL!}JBD!}J9;!uO1S!+G}6!sK3!}66D!}69!s_3L!s_9L!s_DN!s_9N!s_DP!s_9P!s_DR!s_9R!s_:!}6?!Dsx3<M!sM7<!xx<!4@X%UQ1!sh&f0!y'7:!sg%012[SUb!%u'&!w:5EO4SUcQ!sI+AQ!s2,IC!s2,SoQUb!%s~%SoO2!5JJ$4JO6!=23%oO6QUcf1O6QAUf=O6QUVfI!-WV$3Pi3T1D!s1$T!%}S~!%}S+!tE'U1B!s1$U!tE~!tE6V1A!s1$V!tE~!tE-!yb&4X!#Je6!BC,%8Q11!%%~'30QGJQUR!#3c$1!%'aGf2!%&|,G!9iK$!s[ERO6!%{8-fCQ30!sl,JO2SUd!s6+!t_%SUeg043O!sJ'QURO3!5R\'L>QUd!tI%5?QU!%M#'!%{T&3!u{8W!%{TH3ZO6O2!t^+!$J<'!I>b&11Q!J^b%!$Mg4KO4SUfQ3^Q!$NP%!$N;%!&8y$!sp'OO2SUg!+tO%!$N^>LO4SUhO1QUgO2QUh!&A5$012VQ!K2]$!sc+Uf!t//N!tw$UfO2SUiO2Q5:fQ!14}'!t62f3O4QUiO3!,4sDBM!%;K%TO2SUjQ4MfS!/YADT!$NNI!/}k$U!%8u9Nr!sA$fT!$Tu$k!,5K<U!D$}5!$?Y$!HT5/!,5H5U!;?Z%!/8O$!2Gh$SUmO3SUn!#8Y&!,51?Uk!yy$!/Z;%pO2SUoO3SUp!sd8!,4u2!sd0!sC2!v<$2SUqO3SUr!su'!,4rB!sx$!,4r2UWO3SUsO3SUt!tf3!,4^=!sr$!/Z#@TO4O4SUuO3SU!4R&$!,4[g!u<%!,4[FOMO5SUwO3SUxO2SUyO2SUzO2SU{O2SU|O!,4L&Ul!,3J$UnQU|!,4L%Um!s:&pQU{!,3^-Uo!s?&rQUz!s?0q!s?&tQUy!t$'s!s:&vQU!1S+/UuO!,4L/Uw!/YpAT!,4I,UXQ!,4>5Gf!,4>[!}t$!,4>IBM!sR$!;CW4!?oP;!$`hlSO2SU}!$`h<}!$`h+~O!$`hG~!$`h5~!$`hZ}O!$`h[!$fB7]O3SV0Q!$fE,!;DK$V!4\9$!$fH%SV2Q!;DKDBZp+094!:vICf8!:vF6U!;Bu<U]!:vF%!Jj+$!:vC6M\!#P0-BcQT!7JN/BdQM!2Zg%78QU]p+03!;@74f8!:v#PBHO3Q6I!uF%!sE%!;?09V3!$e+~RO4SV4!#<~-UO2SV5O2QV4O2QV5O!$e+P!;=R1@E!xi0V!9Z?4TWp+093!;<zN4!H%C6V2QV3QBmp+091f5p+03[f2fK!#J/%NjQ>f!s2&L;!&A=%aQNjfWO6QMWf6O6fQ!&+J&0QGg!v1,PO2SV6!#EP%af0!/7^%!&@`,L4!sB%!&@Z$!s_+Q!xG$!sT-!&@W'!#D+'[QUZO2SV7!#CsE]!#Cs/V6O2O2SV8!#Sv&f2QV8O3SV9eSV:QV9!&An2Z!#E@6[!&AnI[O6O2SV!4II'p+07OQV;O3SV<eSV=QV<!&AnvjQT5!&-]B!&@j$!&+]-!st%!&AX;?O!&AX2!&Ad0!&+z`!&'}':QT8!&Us%V>!&TP/!&UyY!&BHB!&Ar$V>O!&ArJ!&-fD!&@sKSQ?|g0448Q11QPSg044[Q1^O!;?@+!&%5^!&@p4SyQ2@f5!&#d%4f1O2f!+sN&f3!,=&%!{~$!4e-%V?!}X&4f5!}M+1!&#m$!s+5!&@w[20O4SV@QL!'7v$V@QLY!~q,!~K$AQLGfYp+01@p+!H@?%l!1i$%!%~ASi3W!AWs$!/<y$WQGgf[O6QCbf7!;Gk'UZ!vT$!#;z%p+03!;HH5p+02`QUYf4!s^37!#4_+!;HK$TT!w4%!#5-%!#3u$!~b\!xF0!~k8TD!~`A!;G>$!~`4?r!@bb/!&8B,!&8~38!#3A78Q?pO4!sC+!s=-s!#G5,!#34_!&2h$R!&J3%@!#3F,R3O1O2O3SVBO!&6I3QlO2SVC!s:&VB!sf,QfO3SVDO3!&6WhVC!&:&21;Q?7!+kJ&SVE!t4hE!t4$!@qp]_Q!uj$!&Mab!&5~6Q!z^;!#4&$1Q64f3f7O2SVFO2Q30f6Q30QVF!s?%4!#D1'!#4>$7f!1iG&1f7f4O3Q17QBx!#>V$f3f5O2Q64!@_J$O!&NGS!&5O6f0QH=!#^9B_O6Q?bQV!,X2&!#?vCgO6SVG!s}C?O6!#3A%!<6_68dO4SVHO2SVIf=fup+02N!1d|%!&g<U213W!#4]%!#B1Cf5O6!&Rw$e!#5K&!#4vz!#4y/E!&H:L!#@@+TG!@qk4p!&H%/!s2-!&Gd;5QTF!#5R,!s+&s!sn=O!,ZUg!;V^$SVJ!&XK+?TQ1}O3SV!&EKh!~g/{!&C5&I!#6;$L!#4NgK!&GT,?O2SVM!u/h!#6U'>!#6K$NQ?!,\ij!#8h%LQVM!#95$VN!#6\P!vm%SQVJO3!te0!&E`tp!&EXC!@oC$2f3!#5s$!J<T$O2Q!;\E$@5!s1%64f4!&E/$!,';$f;f!,'|%30QTQf;O2f!'mM%!#6l$5f!#Mj$!&EU$!&EWI!&EKWp+09:Q4c!#N&Ed!#61&8cQVHO2Q4d!#7='VGQVIfZp+02ip+07\p+08?p+08@!;[#-!#65Vaf2!;[<1V1!#XW&!0Zx$3!B/q+!#[J&!#U0%!sJ%3p+03!;[6W6sO5p+095!HUQOs!;[%53`!0Xi,3!;Z~13a!u$2!u=$!;Z{7e!',b$3SVO!;ZKL3u!;ZK?!tj'2?!tj%!#Xg'1!t~'c!t^5VO!s:$!#XlJ3u!si%!;ZH:3b!s'$O3SV!HX<5[p+098O3!sO+aO4SVQ!tGG2C!t#%6Q48QVPQVQQ1!;Yp%3b!#~I%!%kMOf\O2O5SVR!s^,!t}1!|c%9!t|%!vX$bO4i3X1lpB013XSVS!tD/LAQ!s71!tUIp!<Fh$SVTO5QVSp+03WQLAp+02GO6QVRfnO6Q4[fJO6O4Q!0OLCVT!vI'!s'$f7Q1lQONQO!xV$bO!0DN$2hO;!;]:~!;]:M!}K$!#eoA9!#eo7^!#eo<^!#eo&6!#eo;_!#eo2]!#eo2_!#eo+^p+03!;\s4f9!;\p_f9O4SVU!#f'$9!;\jP!#mplTO2SVV!#mp;VV!#mp'VWO!#mpFVW!#mp4VW!#mpYVV!#mpV!#iL~TO4SVXO!#iL,WO2SVYO2QVXO2QVYO!%ORV!xN$!;\lOC<!#6M%!|M,!;[M7f<!;[J64!|M=4^O2QC?!#@v%2@Q!;ZK$!;Z9'CB!1[n$!|<+CDQ4!E##/CEQM!8r&+4!|M$!;XL4f<O3Q!;WrJCIQ4!;-C$!uF%!sE%CJO2SVZ!|<1!|-hV5!{y=5!{y,!&NeHV!&Ne5V!&NeZ!#pE$!{y?!{e~5WO4SV\O1QVAO2QV\O2QVA!#q~R!#D/%ZQ!{C=N!#<l%!;VV+!;V,7f=!;V&6!KTg3!{C'2!KSh$CQO2f:!{C&R!s+$!;Tq&CT!1k/$!{2,VQ4!E%U/CWQ4!9@E+4fp+03!;S+4f=O3Q!;RXJCY!#8j3!=dO$6I!uW%!{T&!;R%:f4!{T_BE!#4z+YO2SV]!{a9CbQV]O2f5!{a%^!{aI^!{a6^!{a?!;Rk%!{a41SQV]!{a~!{aD[O4SV_!#8H-^O2SV`O2QV_O2QV`!#8HV!{f:lp+09;!;CP-!;C#7f?!;B|6!#^I1f?O4SVa!{z:4QVaO2QCn!#Qu%2@Q!;BP$!;B>'CqQMq!{z0sQT!4K8/CvQMq!{z+Vap+03!;@K4f?O3Q!;?qJCzQ3b!{i%?!;?YBC{p+09<!;?'-!;>Z7f@!;>W64!:Qm:5!KQ<$C~O2f!9g/%!;=X$!;=F'D2QMo!v8/D4Q4!E14/D5QMo!#34+mp+03!;;Y4f@O3Q!;;&JD8QBJ!v8%@!;:j&!;::;f8!~y_!&]v&p+01]O2SVb!~y9DAQVb!&]y&SVc!~yIc!~y6c!~y?!;;5%!~y46sQVb!~y~!~yD_O4SVd!~y/bO2SVeO2QVdO2QVe!~yT!sQ%!#3#$!{V3DKp+09>!;'r-!;'I7fB!;'F6!~|3BO4SV!#;x:7QVfO2QDMO2f!@aH%!;&r$!;&`'DPQ4!~|0DRQT!6O-/DSQ4!~|-fp+03!;%44fBO3Q!;$ZT!'_~$?!;$+-!;#[7fC!;#X6!v&3CO4SVg!v&:8QVgO2QDYO2!:W8$@Q!;#+$!:~r'D\QM}!v&0^QT!E&p/DaQM}!v&,gp+03!:}#4fCO3Q!:|PHDdQ49!~l%D!:|8&!:{F;f<!~l_4!$3~,aO2SVh!~l:nQVhO2!&VE$SVi!~lIi!~l6i!~l@!:|0$!~l43uQVh!~l~!~lDcO4SVj!~l/fO2SVkO2QVjO2QVk!~lZ!~r+!{k4vp+09A!:m:-!:lL7fF!:lI6!{k3FO4SVl!{k:;QVlO2QDzO2f!<&&%!:ku$!:kc'D}Q4x!{k/E0QU!E/%/E2Q4x!{k,lp+03!:is4fFO3Q!:iAB!:hp7fG!:hm6!KHc3!uI'<Q4{O2QE7O2!:At$@Q!:h,$!:gs'E:QN>!uI0<QU!:f\/E=QN>!#=~+{p+03!:fG4fGO3Q!:epFE@Q4!<[B$fH!:eX&!:df;f@!~4`p!zf,eO2SVm!~49EJQVm!&PX&SVn!~4In!~46n!~4?!:eP%!~4440QVm!~4~!~4DgO4SVo!~4/jO2SVpO2QVoO2QVp!~4c!:Vz7fJQ!:VZ5!}i3JO4SVq!{F:?QVqO2QETO2f!@Q0%!:V-$!:Ut'EWQ51!{F0YQUG!{F0ZQ51!}i,qp+04!:T/4fJO3Q!:SUOfK!:SR654!uA:@Q54O2QE_O2!:+D$@Q!:RS$!:RA'EbQN[!uA0dQU!Eo5-QEe!&7q%!uA$54p+04!:PT4fKO3Q!:O}DEh!#Ti3L!#Ti&L!:Ov&!:O+;fD!}p`w!zJ,iO2SVr!}p:rQVr!&L^&SVs!}pIs!}p6s!}p@!:On$!}p54QVr!}p~!}pDkO4SVt!}p/nO2SVuO2QVtO2QVu!}pc!{;3M!:ACEfNO4SVv!{O:CQVvO2QE}O2f!0EL%!:@;$!:@%'F1!1'J$!{>+F3QU!5Ri/F!&5u%!}j&vp+04!:><4fNO3Q!:=bXfOO4SVw!u9:DQVwO2QF9O2!9pV$@Q!:<w$!:<e'F<QO!;FL/F>Q5!EEK/F?QO!;EV+Vwp+04!::x4fOO3Q!::IBFBQ4R!}O%P!::1&!:9B;fH!}O_5!$Sn,mO2SVx!}O9FKQVx!&I=&SVy!}OIy!}O6y!}O?!::+%!}O48XQVx!}O~!}ODoO4SVz!}O-22O2SV{O2QVzO2QV{!}Oc!zz+FQ5!<Ke:!Kep4RO4SV|O2QFWO2f!9'Q%!:&=$!:&''FZQ5@!zz0[!$qD6RO!/N<1F\Q5@!{8,|p+04!:%+4fRO3Q!:$RG5CO2QF`O2!9];$@Q!:#j$!:#X'FcQNy!tv0!:eZ6f!4iG3FeQN!8R8+5Cp+04!9~Y4fSO3Q!9~&@F!#;h4T!#;h&T!9}{&!9}1;fL!}?`6!yq,1O2SV!$iy9FtQV}O2!&FU$SV!$iyHV!$iy5V!$iy?!9}s%!}?5|QV}!}?~!}?C63O4SW!$|J-26O2SW1O2QW0O2QW1!}?d!zp'!K`v4!1f3$F}!LIZ%2@Q!9nH$!9n$'G!3hR3fVO4SW2!{=/G!;zY6fV!{=3G5QW!8Y$+!tY3!?tK$4!9mN4fVO3Q!9lt:!9l[$!9lI'G;QU!$k~/G<Q5!/YC/G=QU!$k~,[p+04!9k4%MQ!9jO>G@!|Z4X!|Z'X!9jH&!9iV;fP!#{[_!v|5!Co<$!yJ+5O2SW3!|p9GJQW3O2fQ!|p$W4!|pHW4!|p5W4!|p?!9jV%!|p49QQW3!|p~!|pD7O4SW5!vL/:O2SW6O2QW5O2QW6!|pc!9[S$!9[#'G!2nO4ZO4SW7!zX0XQ5!'Zv/GYQW7!zX,_p+04!9Y~%SQ!9YA8!v/&!ui1!9Wk$!zj3[!zj'[QGZ!{@2]!sT4\!sT'\QG\O2Q!9V,;fT!#8r_H!wZ,9O2SW8!{$:gQW8O2fU!{$%9!{$I9!{$69!{$@!9Vo$!{$45KQW8!{$~!{$D;O4SW:!{$/>O2SW;O2QW:O2QW;O!#oJ[!yZ:o!yZ6^!y+'_QGp!7|oLGq!x%$!7|X>!9A~&!$2Za!#5}4Y!#5}0=O2SW<!y{:yQW<O2fY!y{%=!y{I=!y{6=!y{@!9B~$!y{4:HQW<O4SW>!y~p!yl>?O4SW?!v=/BO2SW@O2QW?!+Ve,!yeESWA!$EX%>!6{T<XO4SWB!6L8&!x@5f!=rZ%2O2SW!?LK$!&yYBf!=|J,f!=|G9f0!w36!$Jf$ZO2SW!DlB3fZO!%]U%!s]4WD!|y&!wg1!wYm@O4SWE!wY/CO2O2QWE!wV,SWF!$-_J!25h0:JQ:FQW!M=v$?Q5N!vh,2fZO3SWG!vk&1fYO3SWH!uF01!MS3?^O2SWI!vj4^!vj'!1}S/WF!2-E%SWJ!u;,!$T]+f\O3SW!%'&$Ff]!|f$!$TZ$f]O3SWL!tgHPW!t]4b!t]8!wdKDO4SWM!wd/!$wr$WM!|<4SWN!wd/1!wd+!u?&!uY&O!2+2>:x!tx\CO4SWP!tx/FO2SWQO2QWPO2SW!6nn'!s|$!M-;E_!2%8,SWS!uS'f`Q!1~pBf`O2SWT!wR4`!wR&WT!uX85W!uX@BO4SWU!uX/EO2SWVO2QW!-D#,SWW!uXHWTf^O6SW!3vG&!#4J2`!#4J$3SWYO2SWZO2SW[O2SW\Q!1~s$WTO2SW!3uX$hQW[!1~v%WWQWZQ1h!%MF8fjO4Q3!%M@%f0Q!w]%012VffQ5Wf;!#6T%Q!sq$XQWYQ5DQWXQ2@Q!2#L/!vb$!2#G/WTO3O2f8O3f9p+02W!$l#&SW!}J$!s~$!1s\^!#3b0W>!#3b5WGQ!#3JIWIQW@!}P,!~t2!~h1!~\MWQ!sy-!}F;!}:A!#=5+vQWV!su-!{hJW!&vZ+2DO2!{W,W\QW]Q!wRin0!3\8-pB212O!#<$B!5'r,!@F|$!ss$!%B<&W_!#@<%W!E%K;fXO2SW`QWB!#;s:`!uq,<O2SWa!#<$4SWb!#<'l>O4SWc!~q/AO2SWdO2QWcO2SWe!#GHOef!'~~$!vg1!v8'fW!#F$qXO4O1QWa!#Es8!'#1>!#W-%WaO2fX!#F;$!1a%HW!1a%5W!1a%9Wb!#L]pWeQWd!#K|Sei3Y3H!+eW%Yi3Z2G!s2%Zi3[3Ea!s3%[!|MHQi3\4Evr!sZ%\!%b51!sZ4i3]3HC!sS%]!sSE^3H0!sS%^!sSE_3Hk!sS%_!sSE`3Hw!sS%`!sSEa3Ho!sS%a!sSC!sF'10!sFYi3b3m!t;&bi3c2s!s2%c!MjU%!%O[$@!wb-12Z!sm%12I12Oi3d1a!sY$dO;i3e2L!1PM$ei3f3Ea!s3%fi3g2!%:2%gi3h4Hob!s@%hi3i4Efd!s4%ii3j2g!s2%ji3k3Hs!+kD$ki3l3Ha!s3%l!uKEm3Hp!sS%m!sS+!w5<n3Hk!sS%n!wbEo3Hb!sS%o!t$C!sL$h!tNEp3Hw!sy%p!tN?213di3q4Hwnt!s4$qi3r3Hdl!s3$ri3s5Hsrc!w+%si3t3Eo!s3%ti3u4Eal!s4%ui3v2L!s2%vi3w2g!s2%wi3x4Hsr!+o%$xi3y3Hs!s3%y!}RCi3z3Ha!sS%z!sSE{3Hp!sS%{!w8E|3Hk!sS%|!sSE}3Hb!sS%}!sSE~4Ho!sT&~!sTD403Hw!sS$40!wmD413Hl2pB214!#=q$A!'@WD2!5Bh02W!#Ry8!1WK%!7Pd$!#=|8!/vs2QPFf`O5SWgO!1U;~SQW!/17$P!':n9!';a?!sb$3!sb%WgO!'k_~!'k_%MO2SWh!$hE;Wh!$hE'W!$GyHW!$Gy5W!$Gy?!$hE=W!$GyC!'At>!tA0!1U;~4MO4SW!$HK'fOO2SWkO2QWjO2QW!$HHTeQ3HQPFQPDO2g0459QPCfJ!1Tu$!%Wk17!&Jk67U!%WkH7UO6O2SWlO2SWm!#PP$p+06IQWlO3SWn!%>3K?N!1kl%mO1SWo!%Wn0!+gUT!s=:5QSx!%7T,P5!%6o$!CApBpB!%S602@QPJf2O2QPL!#ow'!,'=73!1c,4iO4SWpQHqO2SWqQ5nO2QHqQWpf9!1Sa[WmQ!w2SQ!w'%+!CKS$2dO1!#yr/p!1%p$SWrp+02jQ>TO1SW!N%h'!&/;64!2CB%!'H$&!&0#5!sH'O2SWtp+04e!t#&uQ2!D&o?6!Gl3O!sW&O!H$zC7!18T%O2SWvp-0!%Xa21!C:lFwQTB!/h?%Ww!%O&%Wx!sV0WwO2SWy!1s[-SWz!t&3!s[+Wy!s/&!+hL+i!+{=,|!u%$!/y3+SW{!sq&!sz+!s/,!sAd!%G}'!s$9!%H;1!%G?&!%HK>5!s64!+|O%!%VM-5!sg6!s+&t!sO2!s2;!sU&3!s1,O!+ht4O!%H_`Sw!1[k/!%E6_!+gg$!,:TK!D7~VSw!+|`/O6!%dfYPN!,$N:7!1^E/!u1QP3O6SW|!%Hs`6Q>Q!%f0+!vcwV>!vcR!stF!%[U11=!#3V$}!#3T$~!uD~W~!uDR!tJn!ul%W}O2SX0!tU2SX1!%MmH!u7%X0!s`'8!u7C!t#-!{\QX1!{\;8!1f{LP!%Sa$!1f{+!s$9!#?~J!%Oo43Ji424__p2pB0142!#:v81af!3Lf%7Q1Wf5O2QV?Q!DC:&Q2!1h,&3!+mj&2Q11f!#=w%!sM+!s<%5!+o&$!s2$9!sH8:f9!sH+:!sH1SX2QX!t-'<f!A;`+!s8%;!sv2!#?g&f<!s?1f!3{/&[f<O!+oYP!s+A!%QRA3JpB114!#wj&!#@#DQ!#@#G!9Y$%SX3Q1aQ5sQMYO2SX4QPoQID!&Ii6TO!5qa66QO4SX5Q5sf=f@fBf_fgfvp!KQJ%!Bp$$ip!D:_%4`f1OC!#EZ+2^!s+$li434HflvpB2143!#Et~!#Et1!%zi:T4!%a%:!>7+D!%xX<?U!#=Wa@1Q>QQ!,95'!%[\Q?T!%\D$!CLz'!~e[!,9s9PK!}}-!,9M$3O2!%jK$30!25t%f5!|K4!%w_FWqO2!#Qs$!,a}8fi!,`:%5n!#L[&f`O7p!#L]~!#L]BWrQWsQWtQWuQ!#It5!1yd2!#EX-!s+-!#FC&3Q?OO4!0B@-!D-^B!#@mZ?!2>8-X!#=ED:!sHC!#BPD!1|,]!0BG'!#<$95!#D^]!vHAR!#@fQ!#@O\1:Q?8O1O2!#@Q37!#?PZ7QT!&,D-!#HU<X6!#?&2!#39P3J!#>d8OsQ!2Ay'2!#<r5aQ1Wf4!%Vm%T>!#>/27!#=M:8!#=M1!%Eh%!sv%7!%h2$!%ga%!#==b!#=1,X3QX4QX5Q5sQPo!#;Q+!#;;&<p!#;;3p!#;3WO8O6i443Hnx!sg$4i452Eg!s2$!t,%R!s2%i462E!t3%!%l]$Ri472Ez!s8$7!sP'0!sD$0147!#m#>213B!sX-!#t+$B!sXM3B!$&#0f!N#,%!sJ&Oi484Hv8!s^$48!#kLE!+{H02?!#kL<!3L:'N!68|+N!68|-NIQN!,4q$!#hk$!2pr$!3g`:NIQ!3gP%2!28i+X8QN:!#k|$!2oCPX8fHO5SX9!#la~ISQX!6N4$NI!#laU!sb$3!sb%X9!#la~SQN!+}]<N!+}]+X!@@S%!#lWAX:!#lW4X:!#lWYNZ!#lW~!#lWH!3gY&OYQO!7]y%!#lh%!#l_45O4SX!5WF;X;!3\P&X;O2QN!8qZb!#87$@!s+$!CO<$0!,t-'4QMuQ2PO!3f&22P!3tv7!$Q@$2!$~I$!~f0N6!~4/f0Q3!I{5'QN>!}x1N@QN?!}HWN@fGO5SX<!}H+SX=!}Kz!+Kc$!3r5&!}PV!Gcj%!sg+X!+tU~3S!ty>!}Z%!sF+!}_'>!}_I>!}_6>!}_Z!3u|'!}d[SX?O5SX@!}jpf5!zl0DO2SXAO2Q!3p{4NG!w,-NEO!7g_,SXB!}\`!s-$O!|pFf0QX=Q!uyrQ23Q!uj'!u?~!u?'X=!t~_f5!tum!3d'P!2RR=FO4O!31R=FO4QEnO2SXC!%DY$!-3n%O2SX!2Rk%X!IGr%XEfFO5SXF!#5<%SXG!#BE7>!#BE0!6\4$X!Kg6$!$Eg&XIQ!$$Gb!#:]43O4SX!M`\$SX!?a[PSXL!t\&XH!uE,2!#DU%!uE&!uT+!$Y=K!wpP!;VW@fKO4QFNO2SXM!%<E$!wp+!wm&!'Oa$fK!3b+R!EDk-!3b+@A!3b+-!K^l12B!v7`O_fO!u/R!xy?8!#9:$!$,x@1!xs+!u>&!u[,6!xOw!6N7@fNO4QFoO2SXN!%9E$!xO3!3zo$fNO5SXO!vIl7!vI52!3^GKD!3^GFNQfMO5SXP!$\JCQXPO2SXQ!uQ'XQ!uQ9!$oD1XO!3\<J6!uc-SX!#lZ'S!uiHXQp+02CO6SXT!{}$!3\94X!+FJ&SXUO2SXVO2SXWO!3\9&X!1+]%1hQXW!$\A%XSQXVQ1hfLQXR!3\9,XTQXUQ5DQX!3GA$!$[f-!v6$!$[f/XQO3O2Q!3\&LEO2SXX!uJ'!s'$!'%eDXXQ8|QXQfL!'%[DMQ!x_+!'$a5!vG$!'$a2MO4SX!N+Y&!#=>$!'$a4!w%'!'$a$!=}b%XZO3SX[!#7a&!'$a?XP!'$a-MO2SX\O3SX]!sd8!'$a2!sd0!'$a2MO4O2SX^O3SX_!su'!'$aB!sx$!3[vBM!#Jt$`O3SXa!tw3!'$r=!t'$!'$r@MO4O4SXbO3SXc!s~$!'$rg!uM%!16OSF!5TA$XdO3SXeO2SXfO2SXgO2SXhO2SXiO!'%%&XY!|\%X[QXi!'%%%XZ!s:&]QXh!'$;-X\!s?&_QXg!s?0!5U/%XaQXf!t$'`!s:&cQXe!sS0bO!'%%/Xd!'%%AM!3[s4!0yI+!'%42Fn!'%49O9!&>;-2C!&>;%1IO;O3fJ!tN,!sW%!3[ckX!Or;,XGO3SXjQXLO6e!#Hi%!#Ke,4xO2SXkO2g046TSXlQXkO1O6!3\F2XEQXD!#Sk'SXmO2QXlQXm!sS+!#PA'!~9&nQ23!s}$72QXn!sM$!tt5!#`H0XnQ3B!sm0O2SXoQXkO2Q!tA%j!#TNyF!#TNbF!#TN2F!#TN%X?!#[ZrXo!#Po/!-0A$XK!#[B6J!uK0XJ!#Pq-!#[Ll!4EN$W!59Q%3X01f0p!4^t$pB213ApB212W!#fjE:!#KK09!#fj4!7{P@N5Q!4Q+3M~QM|!#f]5!4^Y%}!#C7+O!4O<`B!#DW@BO4QEFO2SXp!%x>$!#DW2!4l4YMzO!#^N-f1QM{O!#^MTf1fDO5SXqO!#hn~SQXqO!4N8Z!sa$!4N8$Xq!|m&!4]X~!4]XOV!$Q9$!4]XAX!=+>%3BQ!s1&!#nX$Xr!#c^'!#G-<3oO4SXsQ!#fh:sO1QXrO2QXsO2QXr!~BcQ;UfLO6QBI!#:T$6i495Hoff!s]$49i4:5Ha2nn!s5$:!$a]C4;5Hsz!8md$4;!sUE<3Hl!s3$4<!#t-@2Ri4=4Hsz!$`0$=i4>3Eo!s3%>pB213!s+%=!s+$<!s+$!5GI$!-R%$2!$fxG3!$b1B!sL$4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!$d^B!#89D1B!#89/1A!${D3Xt!#8<A!}826Yp+06!=[E7J8QJ6!#8Q;J7!#8Qj!8Y[$!#8R&JIQJH!#864JI!#86XJ0!#862J1!#86WQI|O5SX!7k0~2ISQX!7k0\X!7k0+X!7k0PSXv!#8:~!#8:$6^p+06!=TJCXw!#8:+w!#8:-w!53O97O4SX!>dP3X!>dP;XxO1QXwO2QXxO2QXw!#8?_SXyO6e!#Hs2!;2R,4A!#sE5p!8}j+2SXz!zF8JFQ!GH$%X!O|E2!tB&]!sz7SX{!Np+$!t`@gQXz!{f%!#uF-!#t0;!t&$!#t2+!8~85X!:Hi'X|Q!uH=X{!uH8!#Ia1!uV&fQX|Q4A!#L~$PQX|O1O6i4?6Hflat!$FJ$?i4@4Hro!s4%@i4A5Hszv!$/O$!'eX$Pi4B4EfdvpB014B!#7RG1!sLG!'ef3!#<O5C5Herr!tl%Ci4D4Hag!s4%Di4E3Hm!s3%Ei4F3H!$~Z$4Fi4G3H!@:=$4GfkfKO!B,wC!29s,f!29p3SX}!wv-!%Kk:lO4SX~!x5'Y0fk!#67'!%>Q2l!zz'Y1!y\Nfl!yY:Y0QY!#73=flO2QX~O4O3SY2!#:~QD!%DB$!#:~5I9QI7!#:~;I8!#:~k2!6VdFfl!|$$!#`{$!5gm8flO5f!5xJ1SY3!#MW?QY3O!6OzA!sh$3O2SY!$Q53!sB%!#<{3Y4!#<{XI4!#<{2I5!#<{Y2O5SY5!#<{~ISQY5!#<{[!sa$!#<{$Y5!#<{O!#5p?!#=<~!#=<$Ip+06!IxICY!Bia+Y!Bia-Y6!#=<82bO4SY!@Y;3Y7!#=<:Y7O1QY6O2QY7O2QY6!#NUbi4H3HH!#8R$Hi4I2G!s2%Ii4J3Ea!s3%J!#axF4!%-}$E!#NIDK4Hsz!t$%K!sTEL3Hp!sS%L!#9tBi4M3Hb!sS%M!sSEN4Hws!sT%N!sTEO3Evr!sS$O!#;LF4F!sLHG!tGEP3Hk!tt%P!sSEQ3Hw!sS%Q!sSER3Ho!w|%R!sSC!sF'!%>I[4S3m!t;&Si4T2!%8K$4T!%>I%!@+K$C!x}-!%>I1pB!%>D%4U!#@w$1pB214UpB212o!s+$!Pxf$q!#>R1!FOX'4AQ!FNd+!#5hIp!FNd&!$:w7!?[:cCp+05!F`_~!F`_0SY!60$0!#67`4AQ>5!#6CN5Ep+05!JF0CY!6`g+Y!6`g-Y9Q3j!FI7$!#6+/>4!#6+:>4O1QY9O2!FIK$Y!6`P3SY!>th01!#i0V!@9G%!@sZ$f0fnf\O8i4V3Er!#]4$V!/:r+p!@uF/!@W>'!#kE%B9!#s#%!#nu,3SY;Q!@]O=!#?S'QB<O!4uH2>0!{e$!xSX>5!v'P!t1&=}!#HM+2p!@hz/!us$Y!$2A@!FEi$!$-LDB7!$3xJ1\!$3x,1!%g_-!s6$!$3xNp!&g0$!#Pp6!%gl-SY<!vyC@!u4,SY=!$3^J!uA%!$3^EB}!tr7aO!%i`C!$/f3BkQ3eQBkO1O4SY>!u,/!#M~$!$2BG1_!$2B5p+01!%gQD!sL$O2SY@!uI7!%gW&Y@!uI8C7!uI6C7Q3eQC7!$Hz$SYA!uI,B!uIHY@p!@'y$SY!6ff&!#Wn5!%gE'YDO2SYEO2SYF!$1|'Y@!$1|'YF!$1|%YBQYE!u3$lQ3^QYA!vH&Q!sC$CQYDQ5DQYCQ!$2%2!ut$!$2%/Y@O3O2fcO3f;!#~X{!Fdy+3Q>1Q!#9Ro23Q>5Q!#7D{p!#7='!ur-!/Bs,!@^YBRO4!<%b$pB212!Q8:$s!s+$!@K;$tpB!/?{5!v}8!/?{3!sL9N!sLH!#EpG3P!sLG2u!srH!#[Xi!s+$vi4W3Hm!#C_$W!s9$|i4X3H0!#q4$X!#`L2!A2f+fk!$$%,Y2!#ClQfl!#Ci{4Wp+04VO!BL&~!BL&~!BL&A2o!#Y]$!}k%!AuVS[p+04Z!#D?C!Hi[+Y!Hi[-Y!Hi[HY!Hi[&Y!Hi[U!#3yW!@Vl/!#6bGypB014Wi4Y5Hain!#Df$Y!saH!%^P'!#yf>2{!}^Hl!srCi4Z3H!#FU%Z!syH|!sLG4X!srH}!sLH~!#4gG0!sLC!wCC!sfK!#Rp<[3mo!yd$4[i4\2s!s2%\!#Rp%!F#i$!#YE-!#Rp0[p!#Rp']4Hwa!#lJ$]i4^!#R~$!s6%^i4_4Hro!tC$4_i4`4Hs!s4&`!uY?!%bH$a3Ea!sS%ai4b4Hsz!s4%b!saEc5Herr!tT%!E2-2BW!#TB+!#cd9!#Hl$!#H;7]O4O4SYHO3SYI!#89&!F-uM!J6-~!J6-L3Mp+03LO!FHm~!FHmXSYJ!#U}pY>!#9I;Bk!#95MQ>!9f;AY!5WN+Y!5WN-Y!E#XHY!E#X&Y!E#XUSYL!#F+e\!s+$!M$z$!KFA%0fpflfcO9i4d2E!#ba$d!#VQ0X!#VQ;>BQY;Q!Fgs1!sC'!s[,!Fgg=!#V_+>K!#V_3YH!~&$!y5CY?!#V@L!@I6$B{QB|!sv0!#S\-Y=!#UK6!@GT3C0!#U3Pf!#3v8f!#S?U9TQ3e!@'e$!$axKC!#U4HC!@qA61e!tsV!#CV41fO4SYMQ3eQYM!u222!#UEKc!#UE9d!#UE>C5!uM7d!uM&C5!uM8>[!uM6>[Q3eQ>[!#U8&!DOu'SYO!u<H!@Hh'SYP!#U8<d!#U8'QO2SYRO2SYS!#U8'C5!#U8+S!#U8&OQYR!#U8,N!#U8/PQYQQ5DQYPQ!#U82!ut$!#U8/C5O3O2fkO3f<!#U8{!#=='23QYIQ!#8eo23QY>Q!#62~lfc!7+y$!#6+$!uz-!#U@-=sfaO6i4e5Hag0'pB214ei4f5Hskp!#@L$fi4g4E!#A1&gi4h3Ep!s3%h!v~Ci4i4Ese!sT%i!sTEj4Esk!sT%j!#FFGK!sLHM!sLHN!sLH!#Vcii4k4Efd!ub%k!szH!#Vki!$2SB!3Sp,fg!%=892Sfg!#Vq,!$0q:h!#9H4fh!#7P&!#F7Ofh!#F4~!#F4<Q;<!#Ew~!#EwW!#X3t!G%V@>!#X34!sc/!Hl]\\p+02[!#XNC!B}O+Y!B}O-Y!B}OHY!B}O&Y!B}OU!sHA!GC~Uei4l3H!/~o$4li4m3Gu!~b%!J#x$\!#5zDn3Hm!sY%ni4o4Hsi!s4%o!#;3G]!sLH!&BA'!#XX<p3Hr!tG%p!#5BDq3Hl!uj%q!sSEr3H0!sS%r!sSEs4Hob!tV%s!sTEt3H!#9U%t!sSEu3Hw!sS%!#g3Ci4v3Ho!u'%v!sSC!sFK!#Y1<w3m!t;&!#_R$U!#Y'%!%2A$!$/{+!#Y'=x2!G/{$4xi4y3Hsk!s3$yi4z4Hfl!#>8$zi4{4Hwc!u{%{i4|3Hwc!s3$|!y]?!%PN'1i4}3Hf!#Ns$!&>3D4~3Hok!sS$!#]\G!$GQE503HflpB0150i514Hx!#@I$51!{nCi523Hro!sS$2!sSE33Hs!sS%3!sSE42H!x#$54!veCi553HH!s3$55i562HW!s_$6i572HC!s2$7!t?E82Hp!sR$8!sRE94Hon'!sT$!$\qCi5:2!:Pg$5:!sRE;3Hwa!sS$;!sSE<2H!vn%<!xSA3!Pp::QO!-t8$!$LT8!L}c%!+%_'!#?t-!N%H&M!<79%!N%7=<O!N%76!:zs$!&o<4!#@NE!tP%!OG7~!OG7H_f^O2SYU!#A4~!#A4e!sP3!N5a~!y|8V!%o#%!#AUeQYU!#A@A!HI^+Y!HI^-Y!HI^HY!HI^&Y!HI^~!HI^Jei5=4HerrpB215=i5>3Ea1!~P$!%O9$ri5?3Wh!s9%?i5@5Hca!4h|$5@i5A4Ho!#s0$5Ai5B5Hlow!s5%Bi5C6Hroom!s6%Ci5D4Hown!s4$!z1$4Wi5E4mo1!#5>$!56I$!58k$EOD!#M8B!/Km,f7O!-iI81!$W]BD!Q5}'4J!zj~!zj/I!zjm!#32/Rf!@JjCY!PmR+Y!PmR-Y!PmRHY!PmR&Y!PmR~!PmR9!,'p1!zy$F5Hown!#;@$F!#\`R!#C<+i5G2Hm!{h$G!s:$P!%k882P!s+$Og0480SYXQVUO1g049Kf9f1O2!$`Y<6p!Q#pY=f<QTf!uE$=!u}1SYY!#9L&:g04:jSYZ!%[l;!#Uk-6s!QQq$7g04<:SY[!s\<!|LD9!Q?K-!so>!#=h/UQ2WQ!tz?QQ2XO7!#=LK!umB_O7SY\!tlF!#>+>!sgB!#>AD!w+Em!vb$!uBAoO7SY!#bB$;O9!#?;+Y\!#?;Ag04=K!x5<HfGO7!#?I;!t4%3I!tkB3LO7!vCE!R+W>!vBE2Q3RQ3UQ3V!t[?1EQ3T!yW0101!v|$!vY%=!vY2!uNB!zJ4!%nyK9!#BX7!#C0f9!#C0K9!#C0K!#3^$I!sX3Q!#k#^YX!#;E3>O4SY^O!#p9,Y^!R%I3!#<55Y^!#;|wGfF!#;|C!Mw9+Y!Mw9-Y!Mw9HY!Mw9&Y!Mw9w!sH1!#<2R!#:O1YYg04>!#g-CQ6sf>f!|V$!y3Wg04@7!xN+!wU/QY^fCfBO5!#>JTH2HkpB215Hi5I4Hag!#>U$Ii5J3Wh!s3%Ji5K4Hca!#T4$Ki5L3Ho!#Eg$Li5M4Hlo!#Uh$Mi5N5Hroom!s5$Ni5O2s!sj%O!tB$!+TO$Ii5P1!#UU$Pi5Q1Y!s1$!%5Y$@i5R4args!s:$Ri5S3fmt!s3$Sg04AM!#>M5!Q-o<Q2B!Q>%$!RU8~!RU88!$3|',2ns!w|+OGeo").
Qed.

(* ------------------------------------------------------------------------- *)
(* gzclose_w's progress from the warm heap (PROG_G's UC_CLOSE_W) *)
(* ------------------------------------------------------------------------- *)

(** gzclose_w: its pending seek and its Z_FINISH flush ([cw_seek_w], [cw_comp_w], as gzflush's row), then
    deflateEnd, the buffers and the tail from the warm heap at the handle the flush returns (GzM/MUniqCW's
    [prog_wbuf_tail], given deflateEnd's [u_dend_w]).  zlib 1.4: the flush's Z_FINISH takes
    the reserve [rsv] (3 * HB0) and no flush markers, so the room premise is [3 * HB0] (1.3.1: [9 * FK]). *)
Lemma prog_gzclose_w_w : u_dend_w dblocks d_end ns -> forall Y (g : G) s0,
  g_mode g = GZ_WRITE -> wa_ok dsinv dlive dbud g -> wr_roomb s0 (g_fd g) 0 = true ->
  x_pos (g_x g) + skp g <= POS_MAX -> flen s0 (g_fd g) + obound g + 3 * HB0 < WFILE_MAX ->
  prog ns (DPREW g s0 Y) (gzclose_w gops gfuel (Some g)).
Proof.
  intros UD Y g s0 Hm Hwa H0 Hpos Hcap.
  unfold gzclose_w. cbn [gbind gret gzops]. rewrite Hm, Z.eqb_refl. cbn [negb].
  apply (ospecP_prog ns _ _ (fun _ _ _ => True)).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g (proj1 (proj2 (proj1 Hwa)))) as Hsk.
  set (C1 := flen s0 (g_fd g) + obound g).
  eapply ospecP_bind.
  { apply (cw_seek_w Y g s0 C1 (proj1 Hwa) ltac:(lia) (wa_ain31 gfuel dsinv dlive dbud g Hwa) H0
             ltac:(unfold C1; lia) ltac:(unfold C1; lia)). }
  intros [g1 r1]. apply ospecP_pointwise.
  intros s2 mo2 [[[(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1] Hu1] HH1].
  cbn [fst snd] in *.
  pose proof (seek_wa gfuel dsinv dlive dbud g g1 Hwa Hp1 Hw1 Hain1 Hws1) as Hwa1.
  pose proof Hk1 as (_ & _ & Efd1 & _).
  cbv zeta.
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_comp_w Y g1 s2 (C1 + 3 * HB0) Z_FINISH Hw1 ltac:(unfold Z_FINISH, Z_BLOCK in *; lia)
               (wa_ain31 gfuel dsinv dlive dbud g1 Hwa1)).
      + rewrite Efd1. exact H02.
      + rewrite Efd1. change (fcost FK Z_FINISH) with 0. change (rsv HB0 Z_FINISH) with (3 * HB0). lia.
      + unfold C1. lia.
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH1]. }
  intros [g2 r2]. apply ospecP_pointwise. intros s3 mo3 [_ HH2]. cbn [fst snd] in HH2. cbv zeta.
  apply ospecP_of; [apply ospec_true|]. intros s mo [-> _].
  refine (prog_wbuf_tail dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
            i_reset i_end ns UD g2 s3 _ (proj1 HH2) _ s3 mo eq_refl).
  intros g3 rc s' mo' _. exact I.
Qed.

End TrackW.
