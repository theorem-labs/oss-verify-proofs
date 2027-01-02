(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (module paths qualified against the K5.AS twins). *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/colorfill_fuzzer/proofs/lib/K5/A08/RT_init_mem.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 184 of its 1218 lines of code are new or changed and 144 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import PropExec ShapeAlg SpinAlg AsanAcct AxSymExec3 AxSymExec3Sound AsanPlanCore AsanPlan AsanPlanSound AsanPlanSoundSums AsanNodesAux CatExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_iface D_defs R_sizeclass R_cache_defs R_prim_defs
  R_thread R_m2s R_poison R_setshadow R_leaves R_depot_defs R_fs_defs R_glue_defs R_sec_defs R_tlsgetaddr R_intalloc RT_state RT_usage RT_rep
  HandoffKit HandoffImage HandoffCLX RT_frame RT_init RT_init_img RT_init_vis TopA_iodefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_init_mem () := KReplay.lz_vm "#$@3I47Corelib4Init5Logic2eq00!s@29Datatypes4bool00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A;RT_init_mem:hs_zero_okK!tCA1C!sF;9andb_prop!sI<4andb!u+m8sym!u,$!sya7!sy&3eSBC56Stdlib6ZArith6BinInt1Z3add!sC=pow!vV,7Numbers7BinNums1Z02!sD=8positive!sKI3!sKG1!tx=mul!vLi2eT!t4=su!xUolit_word!syc_glue_defs<i_sec_chunks!{X<3nat!w\/!sE71!vli4ePAB!sqa:HandoffCLX;hs_rw_cells!vSm:!vS%nre!vQ=4list02I!tC^3Lib5Cells4cel!#5=o3zw8!}^@1!uOB1!vlm;!vl%mutex!uXob1K!wCn5I45stdpp9bitvector;definitions2bv00!vp>N02C!sg@7Z_to_bv!zdpq_global!s{rc!wr$!v|o3!}Stpage!#3MaR!so$!za-ran!s{c!#6z5sorted!#>i+5Lists7ListDef6repeat!uAsbylog!s{l=i_gstat_alloc!s}l8sec_name!#DH73and!#DI-!#4t50!#=/;2l!x7eprim!tv$7ri_lock!#:UhKit2mH!tlm5rinfo!svm6RIS_of!swa8RT_state4l_SB!srj3lay!sqa!#?l&6sigma0!y9qcor!z3rtai!#8&a6RT_rep9cache_rep!suh7sec!ssl8quar!ste!#DD/i!#DD'I!#@v@!xq`3Lib4Step8!#EZf3Lib6ImageA5aseg!#ER2!#5l,!#Le<>pow_pos_nonneg!#5v=t!#6s74True!#6V=:pow!t&&I4!sJ&9micromega:ZM!s1';!s_%!uz$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula04!sh6=Ring!uA+7!sQ'0C!su;5eKind!z&=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vt8!sI22!sIE7!sIE!tZF5!sIE4!usD3Op2!#K~>!w&$1!wi<8B!v[&!sH6!zv-CZ!sT$Checker_sound!}?82eq!t<8!sr-=!sr0C!zh<4findC:!#3A\2AS?AxSymExec3Sound4AX2S2uEC!u276eq_ind!#IXn!#NKo2!sso4!vx_!#Q'04Zero:zero!#8=h!tu%7cell_wf!sti8!th$_wfK!#8-<!}i7!#7b:3!}OD5Psatz!#3T7!s{;2!s{K6!s{N1!#8<E8!sJF5!#49H3!sqF3!#4];6option02!~u6;ZifyClasses;rew_iff_rev!#=+;6of_nat!sqB5mkrel!~o88!t0%fl!siB6mkapp!u&C3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#<C;3na!#CFe!|C%:!|C%siz!#QB82ex!t9e3Arr6u32arr!#mO;6length!#V+;firstn!sE;3ma!#Hbh3cpw!#;<9x!#aR`!#4W3!#XJ`!vv$Mem5wr!spj8byte!teg!u\%;!u\%!s{$!yWg4u32!#iaa!#SV,_T!sqj2ca!spj7ca_ini!#^Pa;R!~'$class8MaxCoun!syn9ClassSize!|}h:p!s|$!#Rce!#_C+7!#dT$d!#4dh64arrI!xPi5sec!#T%b!#\P-s_mb!vUl8!#h's9!#h%i!ts3junk!sxl:name!#FS%!#>_7!#JP$_r!#Kma:!#Km+3AX26edeno!}Od!#Hp+9!#|1&8!szm5zw_uE!sv_2AS8PropExec9u64!x}&!#s7?;bv_unsigne!}zh4u64!#9xdMem<!#;g&_nil!#GQH5!yj83notI!#GFB0C4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!ufg2wa!#F#A7!#Hr%!sMB9and_morph!#H4Beq!su$!~;l!#f,$list!wO23Nat3mul!#Ef;3app!t|+!#EC$4List9app_nil_r!}rnu64s!$4Ue!#9_+l_!$,Cc!ss+!#t[$re!#B[ksec!#W@q;!#W@+!$;Y=prod!#<kk2ql!y574la!z&4!yk-fst!s\7:fold_righ!sb>sn!$55m6qchain!v'lg".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Local Instance rim_fx : PropExec.FPState := PropExec.fx0.

Lemma u64_lit : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite u_lit64. unfold two64. apply Z.mod_small. exact Hz. Qed.

Definition sa_of (e : expr) (off : Z) : saddr := let '(b, o) := split_lit e in SA b (o + off).

Definition below47 (ch : acs) (e : expr) (off n : Z) : bool :=
  let '(b, o) := split_lit e in
  match base_range (kn ch) b with
  | Some (lo, hi) => (Z.leb 0 (lo + o) && Z.ltb (hi + o) (2 ^ 64) && Z.leb 0 (lo + o + off) && Z.leb (hi + o + off + n) (2 ^ 47))%bool
  | None => false
  end.

Definition sym_wr (ch : acs) (e : expr) (off n : Z) : bool :=
  (below47 ch e off n && Z.leb 0 n && let '(b, o) := split_lit e in kwritable (kn ch) (kn ch) b (o + off) n)%bool.

Definition sym_cells (ch : acs) (e : expr) (off : Z) (cs : list cell) : bool :=
  (cells_wfb cs && sym_wr ch e off (Z.of_nat (cells_size cs))
   && let '(b, o) := split_lit e in
      match kread_bytes asegs (cells_size cs) (kn ch) b (o + off) with
      | Some zs => blist_eqb (cells_bytes cs) (map (Z_to_bv 8) zs)
      | None => false
      end)%bool.

Definition sym_word (ch : acs) (e : expr) (off : Z) (w : nat) (v : expr) : bool :=
  (Nat.leb w 8 && sym_wr ch e off (Z.of_nat w)
   && match kw_at ch e off w with Some v' => expr_eqb v' v | None => false end)%bool.

Definition sym_zero (ch : acs) (e : expr) (off n : Z) : bool :=
  (sym_wr ch e off n && let '(b, o) := split_lit e in kzero_x (kn ch) (kn ch) b (o + off) (ELit n))%bool.

Section Prim.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').
#[local] Notation M := (APS.Mr A argH E ch model FULL).

Lemma rim_know : know_ok asegs E M (kn ch).
Proof. exact (APS.co_know _ _ _ _ _ _ _ _ _ _ _ _ HC). Qed.

Lemma sa_of_start : forall e off, let '(b, o) := split_lit e in 0 <= uE E b + o < 2 ^ 64 -> estart E (sa_of e off) = uE E e + off.
Proof.
  intros e off. unfold sa_of. destruct (split_lit e) as [b o] eqn:Hs. intros Hr.
  pose proof (APS.split_lit_denot E e b o Hs) as D. unfold estart, uE in *. cbn [a_base a_off]. rewrite D.
  rewrite u64_lit by lia. lia.
Qed.

Lemma below47_sound : forall e off n, below47 ch e off n = true ->
  0 <= estart E (sa_of e off) /\ estart E (sa_of e off) + n <= 2 ^ 47 /\ estart E (sa_of e off) = uE E e + off.
Proof.
  intros e off n H. pose proof (sa_of_start e off) as S. unfold below47 in H. unfold sa_of in *.
  destruct (split_lit e) as [b o] eqn:Hs. destruct (base_range (kn ch) b) as [[lo hi]|] eqn:Hb; [|discriminate].
  apply andb_prop in H as [H H2]. apply andb_prop in H as [H H1]. apply andb_prop in H as [H0 H0'].
  apply Z.leb_le in H0. apply Z.ltb_lt in H0'. apply Z.leb_le in H1. apply Z.leb_le in H2.
  destruct (base_range_sound asegs E M (kn ch) b lo hi rim_know Hb) as [B1 B2].
  unfold estart, uE in *. cbn [a_base a_off] in *. specialize (S ltac:(lia)). lia.
Qed.

Lemma rim_wview : forall a : word, wview asegs M a <> None -> bv_unsigned a < 2 ^ 47 -> wview asegs m a <> None.
Proof.
  intros a Hw Hlt. unfold wview in *. destruct (M a) as [bb|] eqn:Hm.
  - rewrite (hk_mr_some asegs A nx0 LIMIT SINV argH FS0 HULL_ok E ch R FULL model HC A' HA' a ltac:(rewrite Hm; discriminate) Hlt), Hm.
    discriminate.
  - destruct (APS.in_hull A (bv_unsigned a)) eqn:Hin.
    + destruct (hk_hull asegs A nx0 LIMIT SINV argH FS0 HULL_ok argH_high E ch R FULL model HC A' HA' a Hin) as [E1 E2].
      rewrite E1, <- E2, Hm. exact Hw.
    + rewrite (SEGS_in_hull a Hin) in Hw. exfalso. apply Hw. reflexivity.
Qed.

Lemma sym_wr_sound : forall e off n, sym_wr ch e off n = true ->
  wr_at asegs m (uE E e + off) n /\ 0 <= uE E e + off /\ uE E e + off + n <= 2 ^ 47.
Proof.
  intros e off n H. unfold sym_wr in H. apply andb_prop in H as [H Hk]. apply andb_prop in H as [Hb Hn]. apply Z.leb_le in Hn.
  destruct (below47_sound e off n Hb) as (B1 & B2 & B3). rewrite <- B3.
  unfold sa_of in *. destruct (split_lit e) as [b o] eqn:Hs.
  destruct (APSX.kwritable_sound asegs E M (kn ch) (kn ch) b (o + off) n rim_know rim_know Hk Hn) as (W & _ & _).
  split; [|split; lia]. split; [lia|]. split; [lia|]. intros i Hi.
  pose proof (store_ok_wview asegs M _ _ (Z.to_nat i) W ltac:(lia)) as Wi.
  rewrite u64_lit in Wi by lia. rewrite Z2Nat.id in Wi by lia.
  apply rim_wview; [exact Wi|]. rewrite wa_unsigned by lia. lia.
Qed.

Lemma sym_cells_sound : forall e off cs, sym_cells ch e off cs = true -> rw_cells asegs m (uE E e + off) cs.
Proof.
  intros e off cs H. unfold sym_cells in H. apply andb_prop in H as [H Hr]. apply andb_prop in H as [Hwf Hw].
  destruct (sym_wr_sound e off _ Hw) as (W & W1 & W2).
  pose proof (sym_wr_sound e off _ Hw) as _.
  unfold sym_wr in Hw. apply andb_prop in Hw as [Hw _]. apply andb_prop in Hw as [Hb _].
  destruct (below47_sound e off _ Hb) as (B1 & B2 & B3).
  unfold sa_of in B1, B2, B3. destruct (split_lit e) as [b o] eqn:Hs.
  destruct (kread_bytes asegs (cells_size cs) (kn ch) b (o + off)) as [zs|] eqn:Hk; [|discriminate].
  apply blist_eqb_eq in Hr.
  destruct (APSX.kread_bytes_sound asegs E M (kn ch) (cells_size cs) b (o + off) zs rim_know Hk B1 ltac:(lia)) as (Hrd & Hlen & _).
  rewrite rdn_AS_Lib in Hrd. apply rdn_bytes_at in Hrd; [| rewrite u64_lit by lia; lia].
  rewrite u64_lit in Hrd by lia. rewrite B3 in Hrd.
  split; [split; [exact (cells_wfb_sound cs Hwf)|]|exact W].
  rewrite Hr. apply (hk_bytes_at asegs A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA');
    [rewrite length_map, Hlen; lia | exact Hrd].
Qed.

Lemma sym_word_sound : forall e off w v, sym_word ch e off w v = true ->
  bytes_at asegs m (uE E e + off) (word_to_le_bytes w (edenot E v)) /\ wr_at asegs m (uE E e + off) (Z.of_nat w).
Proof.
  intros e off w v H. unfold sym_word in H. apply andb_prop in H as [H Hv]. apply andb_prop in H as [Hw8 Hw]. apply Nat.leb_le in Hw8.
  destruct (sym_wr_sound e off _ Hw) as (W & W1 & W2). split; [|exact W].
  unfold sym_wr in Hw. apply andb_prop in Hw as [Hw _]. apply andb_prop in Hw as [Hb _].
  destruct (below47_sound e off _ Hb) as (B1 & B2 & B3).
  destruct (kw_at ch e off w) as [v'|] eqn:Hk; [|discriminate]. apply expr_eqb_eq in Hv. subst v'.
  unfold kw_at in Hk. unfold sa_of in B1, B2, B3. destruct (split_lit e) as [b o] eqn:Hs.
  apply kw_find_in in Hk.
  pose proof (hk_kword asegs A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ w v Hk ltac:(lia)) as X.
  rewrite B3 in X. exact X.
Qed.

Lemma sym_zero_sound : forall e off n, sym_zero ch e off n = true ->
  wr_at asegs m (uE E e + off) n /\ 0 <= uE E e + off /\ uE E e + off + n <= 2 ^ 47
  /\ forall i, 0 <= i < n -> m (Z_to_bv 64 (uE E e + off + i)) = Some (Z_to_bv 8 0).
Proof.
  intros e off n H. unfold sym_zero in H. apply andb_prop in H as [Hw Hz].
  destruct (sym_wr_sound e off _ Hw) as (W & W1 & W2). split; [exact W|]. split; [exact W1|]. split; [exact W2|].
  unfold sym_wr in Hw. apply andb_prop in Hw as [Hw _]. apply andb_prop in Hw as [Hb Hn]. apply Z.leb_le in Hn.
  destruct (below47_sound e off _ Hb) as (B1 & B2 & B3).
  unfold sa_of in B1, B2, B3. destruct (split_lit e) as [b o] eqn:Hs.
  destruct (APSX.kzero_x_sound asegs E M (kn ch) (kn ch) b (o + off) (ELit n) rim_know rim_know Hz) as (Z1 & _ & _).
  rewrite (APS.elenZ_lit E n) in Z1 by lia. intros i Hi. specialize (Z1 i Hi). rewrite B3 in Z1.
  rewrite (hk_mr_some asegs A nx0 LIMIT SINV argH FS0 HULL_ok E ch R FULL model HC A' HA'); [exact Z1 | rewrite Z1; discriminate|].
  rewrite u64_lit by lia. lia.
Qed.

Lemma sym_zero_bytes : forall e off n, sym_zero ch e off n = true -> bytes_at asegs m (uE E e + off) (repeat (Z_to_bv 8 0) (Z.to_nat n)).
Proof.
  intros e off n H. destruct (sym_zero_sound e off n H) as (_ & W1 & W2 & Z).
  assert (Hn : 0 <= n) by (unfold sym_zero, sym_wr in H; repeat match type of H with (_ && _)%bool = true => apply andb_prop in H as [H ?X] end;
                           match goal with X : Z.leb 0 n = true |- _ => apply Z.leb_le in X; exact X end).
  split; [lia|]. split; [rewrite repeat_length; lia|]. intros i Hi. rewrite repeat_length in Hi.
  rewrite nth_error_repeat by lia. unfold mrd. unfold wa. rewrite (Z (Z.of_nat i) ltac:(lia)). reflexivity.
Qed.

Lemma sym_zero_cells400 : forall e off, sym_zero ch e off 400 = true ->
  rw_cells asegs m (uE E e + off) [CB 400 (repeat (Z_to_bv 8 0) 400)].
Proof.
  intros e off H. pose proof (sym_zero_bytes e off 400 H) as Hb. destruct (sym_zero_sound e off 400 H) as (W & _ & _ & _).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [apply repeat_length | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hb.
  - cbn [cells_size csize]. exact W.
Qed.

End Prim.

Definition lit_word (ch : acs) (a : Z) (w : nat) (v : expr) : bool :=
  (Nat.leb w 8 && Z.leb 0 a && Z.leb (a + Z.of_nat w) (2 ^ 47) && seg_rw_ok asegs a (Z.of_nat w)
   && match kw_at ch (ELit 0) a w with Some v' => expr_eqb v' v | None => false end)%bool.

Lemma rw_cells_of : forall (m : mem) a cs, cells_wf cs -> bytes_at asegs m a (cells_bytes cs) -> wr_at asegs m a (Z.of_nat (cells_size cs)) ->
  rw_cells asegs m a cs.
Proof. intros m a cs Hwf Hb Hw. split; [split; assumption | exact Hw]. Qed.

Section Prim2.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').

Lemma lit_word_sound : forall a w v, lit_word ch a w v = true ->
  bytes_at asegs m a (word_to_le_bytes w (edenot E v)) /\ wr_at asegs m a (Z.of_nat w).
Proof.
  intros a w v H. unfold lit_word in H.
  repeat match type of H with (_ && _)%bool = true => apply andb_prop in H as [H ?X] end.
  match goal with X1 : Nat.leb w 8 = true, X2 : Z.leb 0 a = true, X3 : Z.leb (a + _) _ = true, X4 : seg_rw_ok _ _ _ = true,
                  X5 : match kw_at _ _ _ _ with _ => _ end = true |- _ =>
    apply Nat.leb_le in X1; apply Z.leb_le in X2; apply Z.leb_le in X3; rename X4 into Hs; rename X5 into Hk end.
  split; [| exact (proj1 (seg_rw_ok_sound asegs a _ Hs m))].
  destruct (kw_at ch (ELit 0) a w) as [v'|] eqn:Hf; [|discriminate]. apply expr_eqb_eq in Hk. subst v'.
  unfold kw_at in Hf. cbn [split_lit] in Hf. apply kw_find_in in Hf.
  pose proof (hk_kword asegs A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ w v Hf) as X.
  unfold estart in X. cbn [a_base a_off edenot] in X. rewrite u64_lit in X by lia. rewrite !Z.add_0_l in X.
  exact (X ltac:(lia)).
Qed.

Lemma lit_word8 : forall a v, lit_word ch a 8 v = true -> rw_cells asegs m a [C8 (edenot E v)].
Proof.
  intros a v H. destruct (lit_word_sound a 8 v H) as [B W]. apply rw_cells_of; [repeat split| |exact W].
  change (cells_bytes [C8 (edenot E v)]) with (le8 (edenot E v) ++ []). rewrite app_nil_r. exact B.
Qed.
Lemma lit_word4 : forall a v, lit_word ch a 4 v = true -> rw_cells asegs m a [C4 (edenot E v)].
Proof.
  intros a v H. destruct (lit_word_sound a 4 v H) as [B W]. apply rw_cells_of; [repeat split| |exact W].
  change (cells_bytes [C4 (edenot E v)]) with (le4 (edenot E v) ++ []). rewrite app_nil_r. exact B.
Qed.
Lemma sym_word8 : forall e off v, sym_word ch e off 8 v = true -> rw_cells asegs m (uE E e + off) [C8 (edenot E v)].
Proof.
  intros e off v H. destruct (sym_word_sound A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' e off 8 v H) as [B W].
  apply rw_cells_of; [repeat split| |exact W].
  change (cells_bytes [C8 (edenot E v)]) with (le8 (edenot E v) ++ []). rewrite app_nil_r. exact B.
Qed.

Lemma zw_uE : forall e, Z_to_bv 64 (uE E e) = edenot E e.
Proof. intros e. unfold uE. apply Z_to_bv_bv_unsigned. Qed.

End Prim2.

Lemma wr_at_merge : forall (m : mem) a n1 n2, wr_at asegs m a n1 -> wr_at asegs m (a + n1) n2 -> 0 <= n1 -> 0 <= n2 -> wr_at asegs m a (n1 + n2).
Proof.
  intros m a n1 n2 (A1 & A2 & W1) (B1 & B2 & W2) H1 H2. split; [lia|]. split; [lia|]. intros i Hi.
  destruct (Z.ltb_spec0 i n1); [apply W1; lia|]. replace (a + i) with (a + n1 + (i - n1)) by lia. apply W2. lia.
Qed.

Lemma rw_cells_cons : forall (m : mem) a c cs, rw_cells asegs m a [c] -> rw_cells asegs m (a + Z.of_nat (csize c)) cs ->
  rw_cells asegs m a (c :: cs).
Proof.
  intros m a c cs [[Hw1 Hb1] W1] [[Hw2 Hb2] W2]. cbn [cells_wf cells_bytes cells_size] in *. rewrite app_nil_r in Hb1.
  rewrite Nat.add_0_r in W1. split; [split; [split; [exact (proj1 Hw1) | exact Hw2]|]|].
  - apply bytes_at_app. split; [exact Hb1|]. rewrite cbytes_length by exact (proj1 Hw1). exact Hb2.
  - rewrite Nat2Z.inj_add. apply wr_at_merge; [exact W1 | exact W2 | lia | lia].
Qed.

Lemma edenot_eaddz : forall E e z, edenot E (eaddz e z) = Z_to_bv 64 (uE E e + z).
Proof.
  intros E e z. unfold eaddz. rewrite mkAlu_denot. apply bv_eq. rewrite u_add64. cbn [edenot]. rewrite u_lit64, Z_to_bv_unsigned.
  unfold uE, two64, bv_wrap, bv_modulus. cbn [Z.of_N]. rewrite Z.add_mod_idemp_r by lia. reflexivity.
Qed.

Definition zw8 (z : Z) : cell := C8 (Z_to_bv 64 z).
Definition zw4 (z : Z) : cell := C4 (Z_to_bv 64 z).
Definition zb1 (z : Z) : cell := C1 (Z_to_bv 8 z).

Definition consts_lit : list (Z * list cell) :=
  [ (i_spacebeg + 8, [zw8 0xffffffff]); (i_premapped, [zb1 0]);
    (0xc6130, [zw8 0x15ef20]); (0xc6140, [zw8 0x160fa8]); (0x15ef20, [zw8 4096]); (0x161038, [zw8 0]); (0x1610ac, [zb1 0]);
    (g_tsd_key_inited, [zb1 1]); (g_tsd_key, [zw4 0]); (pth_tsd, [zw8 g_pthread_tsd_main]);
    (0xc6150, [zw8 0xcf478; zw8 0xd0168; zw8 0xd0170; zw8 0xd0160]); (0xcf478, [zw8 SHB]); (0xd0160, [zw8 kHighMemEnd; zw8 0; zw8 0]);
    (g_got_real_memset, [zw8 g_real_memset]); (g_real_memset, [zw8 musl_memset_entry]);
    (g_can_poison, [zb1 1]); (g_cf_clear_shadow_mmap_threshold, [zw8 0xffffffffffffffff]); (0xd017c, [zw4 30]);
    (0xccc38, [zw8 (2 ^ 40)]); (0xccc40, [C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 2048)]); (0x1516e2, [zb1 0]); (0x160fca, [zb1 1]);
    (0xc6148, [zw8 0xccc78]); (0xccc78 + 44, [zw4 4096]); (0xccc78 + 52, [zw4 190]); (0xccc78 + 85, [zb1 1]); (0x602418 + 16, [zw4 0]);
    (0xc6da8, [zw8 16]); (0x160f40, [zw8 0]); (0xcecdc, [zb1 1]);
    (0x160f48, [zw8 0]); (0xcc130, [zw8 0x10000000; zw8 0xE666661; zw8 0x100000]); (0xccca8, [zw4 0]);

    (0xc6190, [zw8 1]); (0x161083, [zb1 1]); (0x16109c, [zb1 1]); (0xc6de0, [zw8 0x622458]); (0x6226d8, [zw8 4096]) ].

Definition consts_ro : list (Z * list cell) :=
  [ (g_GOT_shadow_offset_cell, [zw8 g_shadow_memory_dynamic_address]); (g_shadow_memory_dynamic_address, [zw8 SHB]);
    (g_GOT_detect_uar, [zw8 g_detect_stack_use_after_return]); (g_detect_stack_use_after_return, [zw4 1]);
    (0x16109d, [zb1 0]); (0x1610a4, [zb1 1]); (0xc6148, [zw8 0xccc78]); (0xc6178, [zw8 0xc7fc0]); (0xc7fc0, [zw8 0xbf1d0]);
    (0xccc95, [zb1 1]); (0x160fca, [zb1 1]); (0xc6dc8, [zw8 0xc5e80]); (0xc6de0, [zw8 0x622458]);
    (0xc6cb8, [zw8 0xd0159]); (0xd0159, [zb1 1]); (0xc7fc8, [zw8 0xbf604]); (0xc7e80, [zw8 0xbf0d4]); (0xc7f70, [zw8 0xbfa8c]);
    (0xc7e58, [zw8 0xbf850]); (0x1610a3, [zb1 1]) ].

Definition hs_consts_ok (ch : acs) : bool :=
  (forallb (fun p => hs_rw_cells ch (fst p) (snd p)) consts_lit && forallb (fun p => hs_cells ch (fst p) (snd p)) consts_ro
   && lit_word ch i_spacebeg 8 (eSB ch) && lit_word ch i_regioninfo 8 (eaddz (eSB ch) (2 ^ 37))
   && lit_word ch g_pthread_tsd_main 8 (eTCX ch) && sym_word ch (eTCX ch) 0x98 8 (eT ch)
   && sym_word ch (eT ch) off_t_stack_top 8 (eTop ch) && sym_word ch (eT ch) (off_t_stack_top + 8) 8 (eaddz (eTop ch) (-0x800000))
   && sym_cells ch (eT ch) off_t_stack_switching [zb1 0] && sym_cells ch (eT ch) 0xc60 [zb1 0]
   && sym_cells ch (eTCX ch) 8 [zw4 0] && sym_zero ch (eT ch) 2768 400
   && sym_word ch (eT ch) 0 8 (eTCX ch)

   && forallb (fun p => hs_rw_cells ch (fst p) (snd p)) io_rw && forallb (fun p => hs_cells ch (fst p) (snd p)) io_ro)%bool.

Ltac in_lit := repeat (first [ left; reflexivity | right ]).

Section Consts.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').
#[local] Notation L := (lay0 A E ch model).

Lemma lit_cells_in : forall l, forallb (fun p => hs_rw_cells ch (fst p) (snd p)) l = true ->
  forall a cs, In (a, cs) l -> rw_cells asegs m a cs.
Proof.
  intros l H a cs Hin. apply (hi_rw_cells A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA').
  exact (proj1 (forallb_forall _ _) H (a, cs) Hin).
Qed.
Lemma ro_cells_in : forall l, forallb (fun p => hs_cells ch (fst p) (snd p)) l = true ->
  forall a cs, In (a, cs) l -> ro_cells asegs m a cs.
Proof.
  intros l H a cs Hin. apply (hi_ro_cells A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA').
  exact (proj1 (forallb_forall _ _) H (a, cs) Hin).
Qed.

Lemma rim_consts : hs_consts_ok ch = true -> consts_rep L m.
Proof.
  intros H. unfold hs_consts_ok in H.
  apply andb_prop in H as [H Wio2]. apply andb_prop in H as [H Wio1].
  apply andb_prop in H as [H W13]. apply andb_prop in H as [H W12]. apply andb_prop in H as [H W11].
  apply andb_prop in H as [H W10]. apply andb_prop in H as [H W9]. apply andb_prop in H as [H W8]. apply andb_prop in H as [H W7]. apply andb_prop in H as [H W6].
  apply andb_prop in H as [H W5]. apply andb_prop in H as [H W4]. apply andb_prop in H as [H W3]. apply andb_prop in H as [Hlit Hro].
  pose proof (lit_cells_in consts_lit Hlit) as LC. pose proof (ro_cells_in consts_ro Hro) as RC.
  pose proof (lit_word8 A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA') as LW.
  pose proof (sym_word8 A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA') as SW.
  unfold consts_rep. cbn [l_SB l_TCX l_T l_top lay0].
  split.
  { unfold inst_cells, RIS_of. split; [|apply LC; in_lit].
    apply rw_cells_cons; [rewrite zw_uE; exact (LW _ _ W3)|]. apply rw_cells_cons; [apply LC; in_lit|].
    cbn [csize]. pose proof (LW _ _ W4) as Yris.
    rewrite edenot_eaddz in Yris. unfold i_spacebeg, i_regioninfo in *. replace (g_instance + 32 + Z.of_nat 8 + Z.of_nat 8) with (g_instance + 48) by lia.
    exact Yris. }
  split.
  { unfold mm_gcells. split; [apply LC; in_lit|]. split; [apply LC; in_lit|]. split; [apply LC; in_lit|]. split; apply LC; in_lit. }
  split.
  { unfold thread_cells, tsd_cells. split; [split; [apply LC; in_lit|]; split; [apply LC; in_lit|]; split; [apply LC; in_lit| rewrite zw_uE; exact (LW _ _ W5)]|].
    rewrite zw_uE. exact (SW _ _ _ W6). }
  split.
  { unfold m2s_cells. split; [apply LC; in_lit|]. split; apply LC; in_lit. }
  split.
  { unfold ps_cells. split; [apply LC; in_lit|]. split; [unfold m2s_cells; split; [apply LC; in_lit|]; split; apply LC; in_lit|].
    split; [unfold setshadow_cells; split; apply LC; in_lit|]. split; apply LC; in_lit. }
  split.
  { unfold stack_cells. split.
    - apply rw_cells_cons; [rewrite zw_uE; exact (SW _ _ _ W7)|].
      cbn [csize]. pose proof (SW _ _ _ W8) as Y. rewrite edenot_eaddz in Y.
      replace (uE E (eT ch) + off_t_stack_top + Z.of_nat 8) with (uE E (eT ch) + (off_t_stack_top + 8)) by lia. exact Y.
    - exact (sym_cells_sound A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ _ W9). }
  split.
  { unfold client_consts. split; [apply RC; in_lit|]. split; [apply RC; in_lit|]. split; apply RC; in_lit. }
  unfold icells_rep. cbn [l_T lay0].
  split; [exact (sym_cells_sound A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ _ W10)|].
  split; [apply RC; in_lit|]. split; [apply RC; in_lit|]. split; [apply RC; in_lit|]. split; [apply RC; in_lit|].
  split; [apply RC; in_lit|]. split; [apply RC; in_lit|]. split; [apply LC; in_lit|]. split; [apply RC; in_lit|].
  repeat (split; [first [apply RC; solve [in_lit] | apply LC; solve [in_lit]]|]).
  split; [exact (sym_cells_sound A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ _ W11)|].
  split.
  { eapply rw_cells_stk; [| exact (sym_zero_cells400 A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ W12)].
    cbn [cells_size csize Nat.add]. lia. }
  split; [pose proof (SW _ _ _ W13) as Y; rewrite Z.add_0_r in Y; rewrite zw_uE; exact Y|].
  split; [apply LC; in_lit|]. split; [apply LC; in_lit|]. split; [apply LC; in_lit|].
  split; [apply LC; in_lit|]. split; [apply LC; in_lit|]. split; [apply LC; in_lit|]. split; [apply LC; in_lit|]. split; [apply LC; in_lit|].
  split; apply Forall_forall; intros [a cs] Hin; [exact (lit_cells_in io_rw Wio1 a cs Hin) | exact (ro_cells_in io_ro Wio2 a cs Hin)].
Qed.

End Consts.

Definition hs_zero_ok (ch : acs) : bool :=
  (sym_zero ch (eSB ch) (2 ^ 37 + 128) (128 * 31)
   && sym_zero ch (eT ch) 0x50 (0xc60 - 0x50)
   && lit_word ch i_sec_chunks 8 (ePAB ch) && hs_rw_cells ch i_sec_nres [zw8 0; zw8 0] && hs_rw_cells ch i_sec_mutex [zb1 0]
   && hs_rw_cells ch (i_sec_mutex + 1) [CB 3 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]]
   && hs_rw_cells ch i_q_global [zw8 0; zw8 0; zw8 0; zw8 0] && hs_rw_cells ch i_q_cmutex [zb1 0; zb1 0; C2 (Z_to_bv 64 0)]

   && hs_rw_cells ch i_sec_page [zw8 4096] && lit_word ch i_sec_range 8 (ePAB ch)
   && hs_rw_cells ch i_sec_sorted [CB 40 (repeat (Z_to_bv 8 0) 40)] && hs_rw_cells ch i_sec_bylog [CB 512 (repeat (Z_to_bv 8 0) 512)]
   && hs_rw_cells ch i_gstat_alloc [zw8 0; zw8 0] && hs_rw_cells ch 0xc6138 [zw8 0xc8000] && hs_rw_cells ch 0xc8000 [zw8 sec_name])%bool.

Lemma u64s_zero : forall n, u64s (repeat (Z_to_bv 64 0) n) = repeat (Z_to_bv 8 0) (8 * n).
Proof.
  induction n as [|n IH]; [reflexivity|]. replace (8 * S n)%nat with (8 + 8 * n)%nat by lia.
  cbn [repeat u64s]. rewrite IH, repeat_app. reflexivity.
Qed.

Section Zero.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').
#[local] Notation Σ0 := (sigma0 A E ch model).

Lemma zero_cells : forall e off n o cs, sym_zero ch e off n = true -> cells_wf cs -> 0 <= o -> o + Z.of_nat (cells_size cs) <= n ->
  cells_bytes cs = repeat (Z_to_bv 8 0) (cells_size cs) -> rw_cells asegs m (uE E e + off + o) cs.
Proof.
  intros e off n o cs H Hwf Ho Hle Hz.
  destruct (sym_zero_sound A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' e off n H) as (W & W1 & W2 & Z).
  split; [split; [exact Hwf|]|].
  - rewrite Hz. split; [lia|]. split; [rewrite repeat_length; lia|]. intros i Hi. rewrite repeat_length in Hi.
    rewrite nth_error_repeat by lia. unfold mrd, wa. replace (uE E e + off + o + Z.of_nat i) with (uE E e + off + (o + Z.of_nat i)) by lia.
    rewrite (Z (o + Z.of_nat i) ltac:(lia)). reflexivity.
  - destruct W as (_ & _ & W). split; [lia|]. split; [lia|]. intros i Hi.
    replace (uE E e + off + o + i) with (uE E e + off + (o + i)) by lia. apply W. lia.
Qed.

Lemma zero_cells0 : forall e off n cs, sym_zero ch e off n = true -> cells_wf cs -> Z.of_nat (cells_size cs) <= n ->
  cells_bytes cs = repeat (Z_to_bv 8 0) (cells_size cs) -> rw_cells asegs m (uE E e + off) cs.
Proof. intros e off n cs H Hw Hl Hz. rewrite <- (Z.add_0_r (uE E e + off)). apply (zero_cells e off n 0 cs H Hw); lia || exact Hz. Qed.

Lemma rim_zero : hs_zero_ok ch = true ->
  (forall c, 1 <= c <= 31 -> ri_lock m (rinfo (RIS_of (l_SB (lay Σ0))) c) 0
              /\ ri_core m (rinfo (RIS_of (l_SB (lay Σ0))) c) 0 0 0 0
              /\ ri_tail m (rinfo (RIS_of (l_SB (lay Σ0))) c) (Z_to_bv 64 0) (Z_to_bv 8 0) [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0] 0 0 0 0 0 0)
  /\ cache_rep Σ0 m /\ sec_rep Σ0 m /\ quar_rep Σ0 m.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_init_mem ()) [] "#&+kp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000JS11g000jp,2chO1g002?S12O3g002_S13g003BS14Q!s%Fg003`S15!ss$g0053S16!t$,6=S17g006ZS18g0077S19g007US1:g008:S1;O1O1S1<Q!s@$8_S1=Q1:Q!s+&:Q!sG'>O1!s/%?O1S1@O2S1AQ19!sL'!s%+>O1S1BO1S1CO1S1DO1S1EO1S1FO1S1GO2S1Hg009DS1IQ1G!si$=!s%-!t=&J!t='KO2S1LO4S1MQ!u_,9aS1N!u_&!tT4=!u-,!s$,S1Og00:jS1P!u,7=!uh-:!tW/QO1S1RO1S1S!su1T!s,%UQ1OO2S1VO4S1WO2S1Xg00;GS1Y!t{'<ZS1Zg00>1S1[Q!s%7g00>PS1\!sy%]O1S1^!t8,_O1S1`g00>oS1a!ul&O4S1bO2S1cg00@:S1d!t='AOS1eg00BdS1fg00CDS1gg00DQS1hg00E_S1iO1Q1fQ1gQ1hQ1i!yD$F=S1jQ1gO1O3O3S1kO3S1lO2S1mQ!t+,F]S1n!sb%g00H3S1o!sg$Q!sb+S1pO3S1qO2S1r!s`'Q17Q1n!w@$;O1O2S1s!sk+IAS1tQ1^Q!t}$JNS1ug00K1S1vQ!ya%wO1S1xg00KOS1yQ1wQ1iO2S1z!sj$xQ!s/0jQ1xO1S1{O3!u?%|O2S1}!to/~O3S20O2S21!uQ-L5S22!v51!s43k!sx$2!s'$4O2S25!sf-MJS26!sX'o!sf0!s4/g00N_Q1yQ1vQ!|%$27!uE%28!ve029!t;%:O3S2;O2S2<!t;-OlS2=!tm-!{95F!zl-2!}u$!t'/?O3S2@O2S2AQ!zi,QAS2BQ1`Q!y~/2CO2S2D!tK-RVS2E!tK'tQ!{<:!s%m`!}1/!uG%F!s93!sI5G!s95Hg00SmS2I!yC&2HO3O2!v6/JO3S2KO2S2L!ug-TLS2M!ug~!ug3!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%P2H!#814N!s95O!s95P!s93!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$`S2QQ!#Be+QO3S2R!#Bh0SO3S2TO2S2U!#Bh,UaS2VQ1kO3S2WO2S2X!#K%+9!#O73=!s5-T!tU9Y!#Gk?!s%A=Q1R!s|7!t23Z!#HJ0[O3S2\O2S2]!u3+2Z!tV+g00W8S2^!s[1_O3S2`f0O3g00XJS2aQ10Q11Q2]Q12O3S2b!s7'`!s7&cO2Q2aQ2bQ2cQ2ag00XeS2d!s1%YCS2e!#NO&f0O2S2fQ2ef0Q1KO2S2gO2S2h!sR&_g00[1p,4FULLp,5modelp,2A'O3S2ig00\=g00]Mg00^^g00_jg00a5p,1Ap,1E!uZ$!s^'O4S2jO1S2kO1S2lO1f1O2S2mQ1iO3!t?%bBQ2iQ!s9$!s%+O6g00cT!s?&28Q1zQ1|!sH/!sN&;O2O2S2npB1000i201cpB1120S2o!t,%dfQ2jQ2iO2S2p!s9%f5!s9,qg00gB!s6,rO2S2sO2S2tO2S2uf0!vr&13Q2XQ2\f1!u/$!wF'X!wF&v!s7'\!s7&w!wW&vQ2wQ!sn%!s1$13Q2UQ2W!sn2U!s]&x!s7'W!s7&y!sn&xQ2y!sn&!s1$13Q2LQ2T!sn2L!s]&z!s7'T!s7&{!sn&zQ2{!sn&!s1$13Q2DQ2K!sn2D!s]&|!s7'K!s7&}!sn&|Q2}!sn&!s1$13Q2AQ2C!sn2A!s]&~!s7'C!s7%30!sn&~Q30!sn&!s1$13Q2<Q2@!sn2<!s]&1!s7'@!s7&2!sn%31Q32!sn%!s1%13Q25Q2;!sn25!s]&3!s7';!s7&4!sn&3Q34!sn&!s1$13Q21Q24!sn21!s]&5!s7'4!s7&6!sn&5Q36!sn&!s1$13Q1rQ20!sn11r!s]&7!sn'0!s7&8!sn&7Q38!sn&!s1$13Q1mQ1q!sn2m!s]&9!s7'q!s7&:!sn&9Q3:!sn&!s1$13Q1cQ1l!sn2c!s]&;!s7'l!s7&<!sn&;Q3<!sn&!s1$13Q1XQ1b!sn2!{~&3=!s7'b!s7&>!sn&=Q3>!sn&!s1$13Q1MQ1!{~21M!s]&?!s7'!{~&3@!sn&?Q3@!sn&?Q3@g00hP!#49$3nx0p,5LIMITp,4SINVp,4argHp,3FS0p,<SEGS_in_hullp,7HULL_okp,9argH_high!#5$,1R!#5k4HCp,2A'p,3HA'OAQ2dg00ieS3AQ1gO!zk'!#8G%f1f0O3!u6$g00jES3Bg00kSS3CQ2if2f1O4!#4w&12cspB1121i221a!s1$2g00l`S3DQ2oQ2tQ2dQ2hg00m;S3EQ1<Q1@O2S3Fg00mcS3GQ1iQ1<O2S3HQ2e!s4$@O2Q!s?&AO2!t;%!s+%S3I!sK'!sY$Jg00n?S3Kg00n[S3L!t/%f1O3pB0!tr$32HapB0123S3MQ3JQ3K!si'!t'/!sF$N!t|$dQ1jg00o?S3OO1Q3AQ3OO1g00okS3P!v\$10IS3QQ2df2O2f1g010gS3RQ2dO1O4S3Sg011ES3T!s8$g011cS3Ug012GS3V!s;'32S3Wg013QS3XQ3Xg0141S3Yg014QS3Z!t9%5<S3[Q2dQ!s+$g015_S3\!tu$;O2S3]!s?+6BS3^!s1&eS3_!sJ$!vF$`Q1vQ1?O1O3S3aQ!sA&GO2S3bO3O3S3cg017HS3!uv$3bg017kS3e!s4$!t;%!#i9%2S3f!sg'!#dk'3g!sl%hO3S3ig018NS3jQ!u--Q3]Q3aO3Q!t0'Q3fO3O3O4g0195S3kO7g019UQ!v>&Q3YO2S3lg01:7f0f2g01:iS3m!zj$2O2!zu%g01;Cf0f!s7$2O3dg01;o!tl$if1O3O4S3ni244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!yM$7i284__x2!s4$8!y8'0!s+$7Q17f0Q1HO2S3oQ!#mX%Pf1!v:,O2S3pO2S3q!sU,AO2!sR%f!v[$rO2O3!zB$7!s+$8f0f4g01<NS3sp,1EQ!#pS'O2S3tO2i297__arith!u%$9i2:7__sat15!s7$:i2;!s7&6!s7$;!u%/Q3t!u&&uQ3pO2!s<-AO2S3vQ!tb%g01=eS3w!s_&3u!uX,2!uX1xO2S3y!v;$aQ3BQ!#33$0!#h/&1>AS3zQ28O1S3{!#Dt,3|O4!sY/!v?&9Q1CO1S3}O!#iv&3{!s/H3|O3S3~O3S40O3S41O3S42O3S43O4!t46EO1S44!t4'g01?NS45!tw%46!s<+@[S47Q1zO1S48!#G>&}Q43O3S49O3S4:O3S4;O4O2O2i2<1z!yE$<Q3D!tD,3yQ!uf6!s=$}O2S4<Q43O4S4=!sE344O2S4>Q4;O4S4?O2g01AhS4@!y/,Q1HQ1LQ3xQ3|f5Q3Dg01CBS4AQ3{O1S4Bg01DPS4C!wC+1g01E_S4DQ4DO4S4EQ3FQ3IQ3MQ3Np-!yD%fQ3Og01F;g01FgS4F!s<$\O2S4Gg01GPg01H<Q2dQ4GQ!sD&]!yQ&HeO!}L$jQ3O!x[$4H!#6K&Q!#6;$1O2S4IQ!#5}+IQS4J!~`,WQ3X!s%$Yg01J5S4K!sB7Q3U!s=9ZQ2dQ3gg01JYS4LQ3]O4Q!#3o%K@!sZ7f3O6S4MO7S4Ng01KdS4OQ3XO1!t2B!#5e$iO2S4PQ4L!#5;,!#6@$]Q!#5x%4Q!tQ&O8Q3lQ3n!#4A$!#45$!#4+$!#3|&=4__p!#42$=!wU&2aQ2f!vT%R!#:c%3p!#:c/!#3G$=f0Q2ef5Q1KO2f5f4O3S4S!#30$!~}%!~r%g01LFS4T!sr$7Q3xg01M1S4UQ1`O1S4VO2S4WQ1LO2!sI+!|E$BO1S4XO2S4Y!sD$g01MQS4Z!#5t%2eQ2df0i2>1x!u7$>!s9%!#::$N6S4[Q2ef1f0O2O1i2?1y!sM$?!sS%S4\Q4WQ4Yg01NTS4]!s}'!s%-17!t1$!t+'!s18!sJ$!wF$m!tH%O:S4^!tV+O]S4_Q17!tV&4O2i2@1m!sc$@i2A1n!s1$AS4`!|f$x!sn%Q3xO2Q4VQ4Xg01PAS4ag01PfS4b!tm,4UQ4U!te:4b!so&4Uf0O1O2!ul'cQ1`Q4X!sD'!v~$dO<OBQ1L!~;$!s>$1LO2S4eO<!}f6!|p-!|f,Q!|a9Q!|\:4M!{SB]!{H$!{Y%KO2S4f!{:'7S4gQ!|@I[!t}$Q!sn&!ub%hO3!|K04fO3S4i!|@J!|82f1Q2gO2S4j!zy'p!t5$!v^$!|@:!#V|'5!|E,k!|E5O4!{t,4Ug01QES4lQ3|O1S4mO1!t3&eQ3mQ3A!#~<$4n!#\L+4mO3O2O:Q3DQ4=Q4?!x8/!yW&!#64%!#6/+S!x=+!vwF3c!s/'h!w$&!#9X$oO3O3Q!#Bx+iQ!s9$!w#%!v}F!#A533o!vy&!t-%!#?2%3q!s6$!#@c35Q3tO2S4q!vr5!sy-u!vy&!si$2Q4<O3Q!#?j/7!#?m+3!#?m/4r!tV&sO2!uV$!#?o+43O4!u9$<Q!#;}54sQ43f6!wW$BQ4CQ42O1Q4D!s7-1O1S4t!s:10O1S4u!s:03~!s_2!y+%vQ4DQ4EO4O4S4wO4S4x!s2%y!}|dN!}$I!#:7%!}-'4oO3S4z!|jW!#9r'4!#9r=6!#9r$6f5O3S4{!x_6!#9m'4sQ4UQ2NO1S4|O2S4}!#9h-4s!#d5&SO!wJ$~O2S50!sI%!#9h2!#6k&eQ4\Q4}Q50Q!#94^4`!tk$s!#78&sO2Q4|Q4~Q4aQ!#8=KcQ2NQ4~!sk'~O2!#7z,!#7og!#6sPz!#6s&~O2!#6p$!#6bX!#6X'4p!sr$!#6XG6!y'+51!y'5!#6X'!y&%4lQ43O1S52!#6S0!#6K-52!#6K%!#L2%uQ4rO2S53!~i$f0O6i2B1H!t-$B!#6g~!#6g%44O2S54!#6g3!s9$!#6ge!t-%5!#6g'44!#6g2Q!#6^I!s`$2Q4>!#6^44r!t6&6!#6G4;!#6G>56Q4;!#6G%AQ46O1S57Q4CQ4:!#5n+AQ48O1S58!s?$9!s?/1}O1!s<$3O1!xX$bQ1^O2Q4yO4O4O4!#6+~!#6+=54O3S59!#6+_55!|+7Q!#5r@56Q4UQ2OO1S5:O2S5;!#5r-56!#s%0J!#r@'5<O2S5=!#5|E5;Q5=!#5|b56Q56!#57%!yJ$5:Q5<!#5|ROQ5<!sk'<!#5|~!#5|E59!~-&!tX$!#5|f55!sr$!#5|9Q!#5e?!xu%4lQ4;O1S5>!#5e=>!#5e+53!}|$f0O!#[J$B!|P$17Q3v!#\m%2O2!sF/!#W@217Q2l!#]E$3rO2S5?!#Wg75?Q3}O2Q!#YZ2Q5?!tO$Q!#Xg&eQ2nei2C2Hc!vB$C!s+$0Q3DQ2pQ2s!y>$h!#Y&/!#7|%!#^E%N!#^E+5@!#{e3=Q1Q!#{-/5AO2S5B!uc$Of!s\$CO2S5D!#Za%45Q1yQ27Q4UQ1\!s}%EO1S5F!sG'6!#\@$5GO3S5HO4g01RVS5IQ3AQ1uQ27O1S5JO1S5KQ5KQ2ag01S0S5L!u50!tQ+2O2S5MO2S5N!#:=&4!#m^%4bg01T;S5OQ5Jf0O2S5PQ2FO3S5QQ10Q5Kg01T[S5RQ5JQ1\f0O3S5Sg01U:S5T!zi$Jg01UVS5Uf2!#}B$2dO1O4!y$$2i2D3chs!w9$DS5VO2!#;Tt!#fh'!#P+$OO2S5WO3S5X!sB'b!#OE%5WQ3fO3S5YO3S5Z!#;s/!sl15A!}7$!sO%[!#<1]!#a'$!tb$\!s6$GQ!x}%]!#d0&f0!t<$!s=&^!#ek4Q5@O2!#7V5!#e2-5@!t3&_Q!t$$5D!#<N-5_!tI'!xu$`!#<N35H!#<N/!$Uk+OQ1VQ5`Q5Hf4!#;t%5F!#;t$5G!#<2'57Q!#K3-!#;v~!#;v:!xR0]O3O3S5a!#<%`]!#<%8!#]i5!#<%,`Q4UQ2FO1S5bO2S5cQ1V!#<%+`!#P9$5d!s<%!#;j@cQ5d!#;jc!s%$!#:}%`O2Q5bQ3}!#;jRFQ3}!#\v&}!#;j&VQ1V!#[d&VO2S5!#;u~!#;u8a!#P`$5f!xv$!#c|$!~c%UO2Q!~c%g!#<-`]!wx&h!u[$!x~7!#ZJ>!x}%4lQ5HO1S5i!#<1$V!#<16i!#<1%5N!#;a+g01V_S5jQ5KQ5VQ2IQ5JQ28!#7H%k!}1$!#8C,5D!#;Y$5k!#8/,Q5OQ5JQ5kO2S5l!sa&m!#8'$Q!#7~&Q5kO3Q!#7w&Q5Uf1!#7r-S5nO3S5oO2!~}8h!$U&+2P!$:-,P!$Um15pf3Q3D!tf&2P!sH$Q3K!#HB%2PO2S5qQ4DO4Q4CQ5pO1S5re!#3U~!#3U45f!#3<`h!#WE<4!#WE$4f3O3!#3K?h!}E$PO1S5sO2S5t!#3K/h!#M=%u!}-&v!#3NAtQ5u!#3NchQ5h!#3N&hO2Q5sQ44!#3NRPQ44!#W8&4!#3N/!#3C~!#3C9fQ54!#H2$!#3&[5v!#VxB4!x^=!#3'+h!#3'&!{W$wO1S5x!#3-;w!#fE&!#Fq-_!w[&p!~W$g01W9S5y!sG1dO2S5z!sJ$g01XHS5{!sG&5zQ5xO4Q!#Do:3O2O2!#3a+f0Q!t&2!sV%1G!sV&4!sV+!tb,Q5rg01YRS5|!sa?5!sa-g01Z_S5}!v6&~O4Q!u%+!sc86!tF0!uH?7!uH1!x4%f0Q5rQ!tnA8!t10!taE9!ta43D!t10!td/:O2S60!sV&S61g01\1Q5kO1S62!t9/61!sX$9Q1>O1Q4UQ5lO1O2S63!#B[0!~E'!#H-_!#Gm'5ZQ!#l:25[!#l:b5\!zy%17Q5^!vG%!#G#2=!#G#9S64!sn-!wA-!vb+O2Q61O3S65!#G23!wj-;O2S66!sY+S67!uQ$|!#GD'62!#GD&f2!x',67!s?$e!x4,!sk+S68!#R>,64Q!tO+!t&&{!t&,!#m9'f1Q!s]/O4i2E2Xw!sC$Ei2F2Xb!s2$Fi2G2_H!s2$G!#y=$n211100001012!s/$0!#6u$B!sF=i2H1X!t9$H!zR$mQ5o!#<w&FO2Q3mQ5KQ5nO2!#^C$!#T0417g01]:Q2!z_$9Q5AO2S6:Q5C!$/g'!#RJ-5O!#{H$^ES6;Q2jf!zp$<O2O1O2!$rC'!sX+11!sU%_OQ2jO1S6=g01`^!#@#$ii2I4initn0112I00020000!sn-3z!sn/Q!sd$b1!sd&!s\7!$w[+!{6$5IQ!#Sd&!#3L26:Q5M!xX&!#SR&!#S5&!#B0%!ub$Q!u]%!yi$>!sQ$!#BA02O1Q6>!#S0&!wv$DO2O2eg01cEQ69f1Q6=Q6<Q2iO5e!sG$!#Wc&2peQ3DQ2qQ2r!s/$!wa/Z!uz3!#Wp&!$t='2S6?O2S6@!up04S6A!sp1e!$4\3zQ5EO1S6B!vP04S6C!s]-!$zy%Q48!t+1DO2S6EO2!#:B$dUQ2iO1S6F!v`$!w7,g01efS6G!|w'?!#WX,!#?L$5PO1S6H!$RJ$!w?&SQ5Tg01g1S6IQ5JQ6I!ut%g01h@!$%&$i2J1!#W2$JS6JQ1jQ6IO1O4S6K!#WU&K2w!sH%KS6LO2S6M!t_%iL!t{&N!s6%j^S6O!tl%O2S6P!s<%l1!sL&Qg01mC!s3&RO2S6SO2S6TO2S6UO2S6VO2Q3DQ6AQ6Eg01nWS6W!#YB$o5!ws5XQ5J!xO8f0!$X-/6YO4i2L1!#30$Lg020JS6Z!$I+~!$I+=!tw$!u='f6ODQ6@g021^!uW5[O6!v,$CQ6Df0!z7$kf;O3f0!yd$pf@O3!#VY$DQ6FQ6Vf0Q1sQ1~fEO3!s;$MQ6UQ!#MA$6LQ1jQ5JO1S6\!sC$!ya,Q6\O4S6]!ye1O!yG$\O2O1S6^!ym$S6_!#M;26\O3Q6KO3S6`O2g022nQ6XO1Q2a!#It$g024@Q27Q6XO2S6aO2S6bQ3GQ6aQ18Q1<!#I0$6cO2S6d!xp%!#9F+ag024jS6eQ6\!zT%f!#>1,aQ1IQ4X!#al,6gO4g0263!sI,!#>:-!$L#$!t?%hQ!$Ko'44O!$Ko&6c!$Ko16i!$K2%!$KZ$44!$KZ+!yg$3S6j!$KT/!sh0!sF$kQ!#?W5!$25[!#[EF!$;f&S6l!$2bBg027DS6mQ3^!s7$`Q27O3S6n!si+oO7!#Jc'!tb:!t5EQ4LQ!sz+!#JtDQ2d!yX+f0O2S6pQ3Gf0!v|$S6q!$T=$!sE%!xf$rQ2ef1!sE$!#P{0f0Q6af5!#Ac6i2M!$H%%7!s7$Mi2N!s7&8!s7$N!|k&b!t;'7Q6aQ6gO2S6s!tY&!$Rw$aQ!to+g!#Ag$ug027kS6vQ10g028D!$3E$6wg028fS6x!z`%g029cS6y!t&%f1O2O1O3Q4O!sU&zO3O1!uF%i2O1i!uK$OS6{O!#g\06hQ6iQ6jQ6k!#NJ%!z/l6lQ4M!xr-6l!$7hQQ6pf1O2Q6r!#P%76d!wh%!#Ov5!w]%!wR%!wP$tQ6{Q4TQ6t!wV,!~b%1iO2S6|O2S6}!wa$!#UX@6sQ6}!#UXb6aQ6a!#Tk%6aO2Q6gQ6|!s|:I!s|FI!sS&!#Uf%!$@q%Q4_Q1I!$@l+!sT$@!s+$AS6~Q4X!s%$d!#5^&Q1i!#W+Q1\Q1i!#c?&iO2S70O<S71OBOBQ6cQ6c!u\'cO2!#W<0!z8~Q4MQ!#4+/!#o`F]!#ij%4hQ4PO3S7!#y'%!#4'+!$?eS!#3u$eQ17f1Q6|O2!#822!{2-b!{2HO4!vk$ug02:j!|0$rQ3Gf1!#3b$73!#55$!s;+|O2O2S74g02;QQ6rQ73!sC+!{d%!y[/iO1S75O2S76O2g02<:Q6r!sV$mp-0Q6rO2Q10!s1%Q6rO3eO3!|;,3G!ss/!s4$!vm$[!t=$!$I_$!sC$!$IZ%f1f1!y3%!~B%gQ76!{h`!{7775Q!zK$<O6f0O4Q74!zAR3P!u;$If1Q!$`l'!#<n}!#d^&!zpBfQ6mQ72!#;\'!#<U+M!#6aT!#9u%!yB$f!z\:vQ10Q6wQ!#9t&Q!#9o'7!#9o%!#9g$f7!{&Ei2P3Hi0!s3$Pi2Q2Hi!tc$Q!s+$O!#R~+!#C976^!#4z$e!#E_,aQ6\O4eQ6]ei2R2R!$`c$RQ3DQ6_Q6`Q70!#T1%6K!#T1&!sC$NQ6Tf0Q2=Q2?fT!#F{%PQ6SQ6WQ5JQ!#JJ12BQ6Y!#Va%LQ!#J%~!#J%@2B!#J%,YODQ6@Q6[O6Q6Pe!u9$QQ6!ut$5!#cp$xQ5IQ4nQ4nQ5IQ5J!s%$!s/=!uf,!%G8&47f5!#Ud'1tQ1_f!$^q'Q3zf3!#V%,f!#V6-f1O1Q6YO3S77O3S78O3S79O3S7:O3O4i2S2w!vn%SO2i2T2w3!s4$TO2i2U2w!#:Q$UO2i2V2w!#3F$VO2i2W1j!s3$W!#:t%LS7;!#5S$!#Vk-!#qk%!#p'%!yG+2Mf0!$UD$X2bl!sf$XS7<O2S7=!v-@VQ77O4i2Y2g!$U|$YO2i2Z2g!$mw$ZS7>O2S7?O2Q5jQ1xQ7;Q1zQ5j!wDa8Q!vM%!vG'!vA'!v;'!v5'!v0%!#iV+1_O3S7@Q5j!tEZ!x_-Q7@O2S7AQ79!#WL$!t[AQ28!tE?!t<>7A!#Xv+78!#\2&!t<9!t49!t'J!t4,7!t4&!t64!t-0!s}S!s/+!{f%B!t33Q28g02<`!sy&2J!s|641O3S7CO3f0!sJ%f^!#4T$!$Aq$7CO!$Aq,7AO1Q4t!#bW%1_O2Q!$Ps$!#o^%5}Q2JO1O2O7!#be&!#5`&7=Q7?!#UH%7<!#{c,PO3S7!t/$!#{G-7DO2S7E!|e4Q7DO4S7FQ5qf0Q2MQ2Sfc!${o$!#oL'!s<$O4S7G!#8++2M!#ql%2!%]%$4S7H!~+%7GQ7HQ7Ff0Q7GQ2aQ4C!sK$S7I!#UD+2M!uR$S!s`%J!sX%!#nF'7IQ!s:%6W!#r\-g02>4Q1`Q2PO2O3S7K!sD$a!s}/f0O4S7L!tw0!#V8'7E!vj$4S7MO2i2[1!#3P$[Q3wQ4ng02>KQ1xQ2RQ1{O3Q4nQ7L!sH%f1Q2Rg02>h!sG%O2O6!uD02R!#oC12MQ7KO4Q7Mf0f1O4i2\2HbpB212\Q6eQ7DO1g02?FQ2PO1O6Q7Fei2]2H!#ii$]!s+$\!s+$!#i]_^1r!tC$^!yO$!|%%7>!|5:VQ7B!{S&YQ28f0Q2VQ1kfh!#\m$!si$6QeQ!$>+-!%:['!#eF'2Z!#gz1!$?H,2!#et32^!sT3f0Q2YQ2[fm!|T%ZQ2_fr!sn$6Re!{o02aQ!#fz?g02@Z!#ki$7N!td4!#fk8!sa,Ag!#kC$7O!#jy6!#^x$6Ig02C7!sO&PO2S7Q!#lA&!#gI-Q6DO2!#Ic%!#fp2!}G,7N!#fk06HQ7O!#fc+R!x+$Q!#jj&!#fh%JQ7P!#jf/K!t6&N!s+$O!t#%O2Q6SO2!s$'eQ2q!#jc$!u{-5_!u[&6BQ40O3S7RO4S7SQ3!sy&!sS/22Q!sE%T!sE$S7U!sB-6!#5q248Q!%b'$O4S7!#f}%!t#$g02DB!$/|37Rf1!#5{%6BO1Q!$`A$4wO4!$+W%4UQ2GO1S7W!$+L+9Q1DO1S7X!$+I$7Y!#Uo@7WQ7X!$'KRGQ7!$l\&7XO2O<!$'I9!#K^4!#KS$!#yrI_!t/'!$'$/!#JG:Q7Yf0!#I:4!$&B$!#7N$7RO1S7ZO1!$&787Z!yV$8!$3E$3DQ7UQ7V!s/$TQ3Kf0Q22Q23fJO3!sI$f0Q26Q2:fO!#hh%!}@37Q69Q1O!#EJ,!|E/g02E]S7!#Tv$AQ!s/%2dO2S7\O1S7]O2S7^g02F=!|h&_!#v$1!#r<+AQ7^!vL$_Q1i!sq&7]Q2df1f1i2_1pi2`2l0n200112_00012012L12`S7`i2a2bsn10112a!#uk$2012_12[!t=6g02GGS7aQ2dQ5T!tH%g02G`!tD%O2S7bQ7_O4Q1!$:1$!sg6H=S7c!sV$^!u1&!#}%%9Q1:Q!%jE%!sH&\Q7!%1A$!s_$\S7!zf&f1O3f0!~N&2i2b1!#ux$b!uz$!sK$7]f1O3O5O2f0O2i2c3ac!$O&$!s+%LS7e!sT$_O5!#xS53O4g02I9S7fQ2!sL$2!~b8!#5l7!x&$JJ!x&&g!x&Eg!tX$`!wMKQ!wH1Q7bQ7g!w;=Q!w6,!ui%g!ui;Q!ud&g!ud$7V!#6%%r!#9m%i2d2LC!|l$di2e2Zt!vi$ei2f4Zri!#v:$f!#=F>212Bi2g2W!#MM$g!#=X10!sX;h2W!#=/$h!sXKi2W5!sR$i!sXKj3W5p!sS$j!sY2!u?<k2W!#WM$k!t3Kl2W!#Wy$l!sXKm2W8!sR$m!sXKn2W9!sR$n!sXKo3W1!#85$o!uqKp3W1!#R>$p!sYKq3W1!}i%q!tgKr3W1!yA%r!t4Ks3W1!yB%s!t4I!sL%o").
Qed.

End Zero.

Definition E4_lo : Z := 0x2008fff7000.
Definition E4_len : Z := 0xdfff0001000.
Definition is_E4 (mp : amap) : bool :=
  (expr_eqb (am_base mp) (ELit E4_lo) && expr_eqb (am_len mp) (ELit E4_len) && mkind_eqb (am_kind mp) KRWLAZY)%bool.

Definition prim_q (ch : acs) : expr := eaddz (eSB ch) (2 ^ 32).
Definition prim_qlen : Z := 31 * 2 ^ 32.

Definition slice_p (k : list kentry) (p : expr * expr) : bool :=
  (expr_eqb (eadd (fst p) (snd p)) e_band && match xhi_each k (snd p) with Some h => Z.ltb h 4096 | None => false end)%bool.

Definition hs_primsh_ok (A : atable) (ch : acs) : bool :=
  let k := kn ch in
  let '(qb, qk) := split_lit (prim_q ch) in
  let '(sb, sk, sn) := shadow_of A k (prim_q ch) (ELit prim_qlen) in
  (below47 ch (prim_q ch) 0 prim_qlen && existsb is_E4 (a_maps ch)
   && xinside k sb sk sn (ELit 0) E4_lo (ELit E4_len)
   && forallb (fun p => let '(pb, pk) := split_lit (fst p) in

                        ((if flat_x k pb pk (snd p) then true else flat_xe k pb pk (snd p))
                         && (if (if ranges_apart_x k qb qk (ELit prim_qlen) pb pk (snd p) then true
                                 else shadow_apart_each k qb qk (ELit prim_qlen) pb pk (snd p)) then true
                             else slice_p k p)
                         && (if ranges_apart_x k sb sk sn pb pk (snd p) then true else shadow_apart_each k sb sk sn pb pk (snd p)))%bool)
              (a_vis ch))%bool.

Lemma shadow_of_len : forall (A : atable) E M k b n sb sk sn, know_ok asegs E M k -> shadow_of A k b n = (sb, sk, sn) ->
  elenZ E sn = uE E n / 8.
Proof.
  intros A E M k b n sb sk sn HK H. unfold shadow_of in H.
  destruct (split_lit (eadd (mkSrl k b 3) (ELit (shadow_off A)))) as [sb' sk'] eqn:Hss. injection H as <- <- <-.
  unfold elenZ. rewrite (mkSrl_denot asegs E M k n 3 (Z_to_bv 64 3) HK) by (rewrite u64_lit by lia; reflexivity).
  rewrite u_srl64. rewrite u64_lit by lia. reflexivity.
Qed.

Lemma shadow_of_den : forall (A : atable) E M k b n sb sk sn, know_ok asegs E M k -> shadow_of A k b n = (sb, sk, sn) ->
  0 <= shadow_off A <= 2 ^ 47 -> 0 <= estart E (SA sb sk) < 2 ^ 64 ->
  estart E (SA sb sk) = shadow_off A + uE E b / 8 /\ elenZ E sn = uE E n / 8.
Proof.
  intros A E M k b n sb sk sn HK H Hoff Hst. unfold shadow_of in H.
  destruct (split_lit (eadd (mkSrl k b 3) (ELit (shadow_off A)))) as [sb' sk'] eqn:Hss. injection H as <- <- <-.
  assert (Usrl : forall e, bv_unsigned (edenot E (mkSrl k e 3)) = uE E e / 8).
  { intros e. rewrite (mkSrl_denot asegs E M k e 3 (Z_to_bv 64 3) HK) by (rewrite u64_lit by lia; reflexivity).
    rewrite u_srl64. rewrite u64_lit by lia. reflexivity. }
  split; [|unfold elenZ; apply Usrl].
  pose proof (APS.split_lit_denot E _ sb' sk' Hss) as D. unfold eadd in D. rewrite mkAlu_denot in D. cbn [edenot] in D.
  apply (f_equal bv_unsigned) in D. rewrite u_add64, Usrl, u_lit64 in D. rewrite u64_lit in D by (unfold estart in Hst; cbn [a_base a_off] in Hst; lia).
  pose proof (u64_range (edenot E b)) as Rb. unfold two64 in D. rewrite (Z.mod_small (shadow_off A)) in D by lia.
  assert (Hb8 : 0 <= uE E b / 8 < 2 ^ 61).
  { unfold uE. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
  rewrite Z.mod_small in D by lia. unfold estart. cbn [a_base a_off]. lia.
Qed.

Section PrimSh.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Hypothesis Hsegtop : img_hi A = SEGTOP_A.
Hypothesis Hshoff : shadow_off A = SHB.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).

#[local] Notation m := (mH FULL model A').
#[local] Notation M := (APS.Mr A argH E ch model FULL).

Lemma rim_primsh : hs_primsh_ok A ch = true -> uE E (prim_q ch) + prim_qlen + 4096 <= uE E e_band ->
  forall z, shad (uE E (prim_q ch)) <= z < shad (uE E (prim_q ch) + prim_qlen) ->
  page_allowedb A' (page_base (Z_to_bv 64 z)) = true ->
  m (Z_to_bv 64 z) = Some (Z_to_bv 8 0).
Proof using argH_high Hsegtop Hshoff HC.
  intros Hok Hbd z Hz Hpa.
  pose proof (rim_know A nx0 LIMIT SINV argH FS0 E ch R FULL model HC) as HK.
  assert (HQL : prim_qlen = 31 * 2 ^ 32) by reflexivity.
  unfold hs_primsh_ok in Hok. cbv zeta in Hok.
  destruct (split_lit (prim_q ch)) as [qb qk] eqn:Hq.
  destruct (shadow_of A (kn ch) (prim_q ch) (ELit prim_qlen)) as [[sb sk] sn] eqn:Hsh.
  apply andb_prop in Hok as [Hok Hall]. apply andb_prop in Hok as [Hok Hin]. apply andb_prop in Hok as [Hb47 He4].
  (* the prim range: its split base, below 2^47 *)
  assert (B47 : 0 <= estart E (sa_of (prim_q ch) 0) /\ estart E (sa_of (prim_q ch) 0) + prim_qlen <= 2 ^ 47
                /\ estart E (sa_of (prim_q ch) 0) = uE E (prim_q ch) + 0)
    by (eapply below47_sound; eassumption).
  unfold sa_of in B47. rewrite Hq in B47. cbv beta iota in B47. rewrite !Z.add_0_r in B47.
  destruct B47 as (B1 & B2 & B3).
  assert (HL : uE E (ELit prim_qlen) = prim_qlen) by (unfold uE; cbn [edenot]; apply u64_lit; rewrite HQL; lia).
  assert (HLe : elenZ E (ELit prim_qlen) = prim_qlen) by (unfold elenZ; cbn [edenot]; apply u64_lit; rewrite HQL; lia).
  assert (HL8 : prim_qlen / 8 = 31 * 2 ^ 29) by (rewrite HQL; reflexivity).
  assert (D1 : (uE E (prim_q ch) + prim_qlen) / 8 = uE E (prim_q ch) / 8 + 31 * 2 ^ 29).
  { rewrite HQL. replace (31 * 2 ^ 32) with (31 * 2 ^ 29 * 8) by reflexivity. apply Z.div_add. lia. }
  (* the E4 map (rw-lazy) holds the prim shadow range *)
  apply existsb_exists in He4 as (mp & Hmp & He).
  unfold is_E4 in He. apply andb_prop in He as [He Hk]. apply andb_prop in He as [Hmb Hml].
  apply expr_eqb_eq in Hmb. apply expr_eqb_eq in Hml. apply APS.mkind_eqb_eq in Hk.
  destruct (AX2S.xinside_sound asegs E _ (kn ch) sb sk sn (ELit 0) E4_lo (ELit E4_len) HK Hin) as [X1 X2].
  assert (Hs0 : estart E (SA (ELit 0) E4_lo) = E4_lo).
  { unfold estart. cbn [a_base a_off edenot]. rewrite (u64_lit 0) by lia. lia. }
  assert (Hl4 : elenZ E (ELit E4_len) = E4_len) by (unfold elenZ; cbn [edenot]; apply u64_lit; unfold E4_len; lia).
  rewrite Hs0 in X1. rewrite Hs0, Hl4 in X2.
  assert (Hst : 0 <= estart E (SA sb sk) < 2 ^ 64).
  { pose proof (u64_range (edenot E sn)). unfold elenZ in X2. unfold E4_lo, E4_len in X1, X2. lia. }
  destruct (shadow_of_den A E _ (kn ch) (prim_q ch) (ELit prim_qlen) sb sk sn HK Hsh ltac:(rewrite Hshoff; unfold SHB; lia) Hst)
    as [S1 S2].
  rewrite Hshoff in S1. rewrite HL, HL8 in S2.
  unfold shad in Hz. rewrite D1 in Hz.
  assert (Hzs : estart E (SA sb sk) <= z < estart E (SA sb sk) + elenZ E sn) by lia.
  assert (Hz4 : E4_lo <= z < E4_lo + E4_len) by lia.
  assert (Hua : bv_unsigned (Z_to_bv 64 z) = z) by (apply u64_lit; unfold E4_lo, E4_len in Hz4; lia).
  assert (Hlt : bv_unsigned (Z_to_bv 64 z) < 2 ^ 47) by (rewrite Hua; unfold E4_lo, E4_len in Hz4; lia).
  (* every visible range lies apart from the prim shadow range and from the prim range *)
  assert (Hpv : forall p, In p (a_vis ch) ->
            (bv_unsigned (edenot E (fst p)) + bv_unsigned (edenot E (snd p)) <= estart E (SA sb sk)
             \/ estart E (SA sb sk) + elenZ E sn <= bv_unsigned (edenot E (fst p)))
            /\ (bv_unsigned (edenot E (fst p)) + bv_unsigned (edenot E (snd p)) <= uE E (prim_q ch)
                \/ uE E (prim_q ch) + prim_qlen <= bv_unsigned (edenot E (fst p)))).
  { intros p Hp. pose proof (proj1 (forallb_forall _ _) Hall p Hp) as Hx. cbv beta in Hx.
    destruct (split_lit (fst p)) as [pb pk] eqn:Hps.
    apply andb_prop in Hx as [Hx Hp2]. apply andb_prop in Hx as [Hfl Hp1].
    assert (Fl : 0 <= estart E (SA pb pk) /\ estart E (SA pb pk) + bv_unsigned (edenot E (snd p)) <= 2 ^ 64
                 /\ estart E (SA pb pk) < 2 ^ 64)
      by (eapply APS.flat_x_or_e_sound; [exact HK | exact Hfl]).
    assert (HP : bv_unsigned (edenot E (fst p)) = estart E (SA pb pk)).
    { rewrite (APS.split_lit_denot E _ pb pk Hps). unfold estart in Fl |- *. cbn [a_base a_off] in Fl |- *.
      apply u64_lit. lia. }
    pose proof (u64_range (edenot E (snd p))) as Nr.
    rewrite HP. split.
    - assert (Hp2' : (ranges_apart_x (kn ch) sb sk sn pb pk (snd p) || shadow_apart_each (kn ch) sb sk sn pb pk (snd p))%bool = true)
        by exact Hp2.
      apply orb_prop in Hp2' as [Ra|Ra].
      + destruct (AX2S.ranges_apart_x_sound asegs E _ (kn ch) sb sk sn pb pk (snd p) HK Ra) as [C|C]; unfold elenZ in *; lia.
      + unfold shadow_apart_each in Ra. destruct (xhi_each (kn ch) (snd p)) as [h|] eqn:Hh; [|discriminate].
        apply andb_prop in Ra as [Rh Ra]. apply Z.ltb_lt in Rh. unfold two64 in Rh.
        assert (Nh : bv_unsigned (edenot E (snd p)) <= h) by (eapply APS.xhi_each_sound; [exact HK | exact Hh]).
        destruct (AX2S.ranges_apart_x_sound asegs E _ (kn ch) sb sk sn pb pk (ELit h) HK Ra) as [C|C];
          unfold elenZ in *; cbn [edenot] in C; try (rewrite (u64_lit h) in C by lia); lia.
    - rewrite <- B3.
      assert (Hp1' : ((ranges_apart_x (kn ch) qb qk (ELit prim_qlen) pb pk (snd p)
                       || shadow_apart_each (kn ch) qb qk (ELit prim_qlen) pb pk (snd p)) || slice_p (kn ch) p)%bool = true)
        by exact Hp1.
      apply orb_prop in Hp1' as [Hp1'|Ra]; [apply orb_prop in Hp1' as [Ra|Ra]|].
      + destruct (AX2S.ranges_apart_x_sound asegs E _ (kn ch) qb qk (ELit prim_qlen) pb pk (snd p) HK Ra) as [C|C];
          rewrite ?HLe in C; unfold elenZ in C; lia.
      + unfold shadow_apart_each in Ra. destruct (xhi_each (kn ch) (snd p)) as [h|] eqn:Hh; [|discriminate].
        apply andb_prop in Ra as [Rh Ra]. apply Z.ltb_lt in Rh. unfold two64 in Rh.
        assert (Nh : bv_unsigned (edenot E (snd p)) <= h) by (eapply APS.xhi_each_sound; [exact HK | exact Hh]).
        destruct (AX2S.ranges_apart_x_sound asegs E _ (kn ch) qb qk (ELit prim_qlen) pb pk (ELit h) HK Ra) as [C|C];
          rewrite ?HLe in C; unfold elenZ in C; cbn [edenot] in C; try (rewrite (u64_lit h) in C by lia); lia.
      + unfold slice_p in Ra. apply andb_prop in Ra as [R1 R2]. apply expr_eqb_eq in R1.
        destruct (xhi_each (kn ch) (snd p)) as [h|] eqn:Hh; [|discriminate]. apply Z.ltb_lt in R2.
        assert (Nh : bv_unsigned (edenot E (snd p)) <= h) by (eapply APS.xhi_each_sound; [exact HK | exact Hh]).
        assert (Hband : uE E e_band = (bv_unsigned (edenot E (fst p)) + bv_unsigned (edenot E (snd p))) mod 2 ^ 64).
        { rewrite <- R1. unfold uE, eadd. rewrite mkAlu_denot. apply u_add64. }
        rewrite HP in Hband. right.
        destruct (Z.eq_dec (estart E (SA pb pk) + bv_unsigned (edenot E (snd p))) (2 ^ 64)) as [Heq|Hne].
        * rewrite Heq, Z.mod_same in Hband by lia. lia.
        * rewrite Z.mod_small in Hband by lia. lia. }
  (* the byte is not hidden by A' and lies below 2^47 *)
  assert (Hm : mH FULL model A' (Z_to_bv 64 z) = FULL (Z_to_bv 64 z)).
  { unfold mH, mrestrict, HID, mkH. rewrite Hpa. cbn [negb]. rewrite andb_false_r. cbn [orb].
    replace (2 ^ 47 <=? bv_unsigned (Z_to_bv 64 z)) with false by (symmetry; apply Z.leb_gt; exact Hlt). reflexivity. }
  rewrite Hm.
  assert (Hza : bv_unsigned (edenot E (am_base mp)) <= bv_unsigned (Z_to_bv 64 z)
                < bv_unsigned (edenot E (am_base mp)) + bv_unsigned (edenot E (am_len mp))).
  { rewrite Hmb, Hml, Hua. cbn [edenot]. rewrite (u64_lit E4_lo) by (unfold E4_lo; lia).
    rewrite (u64_lit E4_len) by (unfold E4_len; lia). exact Hz4. }
  destruct (proj1 (Forall_forall _ _) (APS.co_kinds _ _ _ _ _ _ _ _ _ _ _ _ HC) mp Hmp Hk (Z_to_bv 64 z) Hza) as [Hna Hlz].
  assert (Hnf : is_fog mp = false) by (unfold is_fog, is_tok_kind; rewrite Hk; reflexivity).
  assert (Hm1 : APS.in_ivs (bv_unsigned (Z_to_bv 64 z)) (vm_maps (m_vmmaps model)) = true)
    by (eapply APS.in_ivs_maps_match; [exact (APS.co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC) | exact Hmp | exact Hnf | exact Hza]).
  assert (Hsw : APS.in_sw (bv_unsigned (Z_to_bv 64 z)) = true).
  { unfold APS.in_sw. rewrite Hua. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt];
      unfold SW_LO, KHI, E4_lo, E4_len in *; lia. }
  destruct (APS.hid A argH E ch model (Z_to_bv 64 z)) eqn:Hh.
  { (* hidden for the certificate: lazy, not protected, hence zero *)
    exact (APS.co_zero _ _ _ _ _ _ _ _ _ _ _ _ HC (Z_to_bv 64 z) Hh Hm1 Hna Hlz (or_intror Hsw)). }
  (* visible for the certificate: then it is in a visible range or its shadow, which Hpv excludes *)
  unfold APS.hid in Hh. apply orb_false_iff in Hh as [_ Hvis]. apply negb_false_iff in Hvis. unfold APS.vis in Hvis.
  assert (Hih : APS.in_hull A (bv_unsigned (Z_to_bv 64 z)) = false).
  { unfold APS.in_hull. apply andb_false_iff. right. apply Z.ltb_ge. rewrite Hsegtop, Hua. unfold SEGTOP_A, E4_lo in *. lia. }
  pose proof (APS.alloc_top_cs _ _ _ _ _ _ _ _ _ _ _ _ HC) as HaC. unfold CEIL, ATOPMAX in HaC.
  assert (Hat : (alloc_top (m_vmmaps model) <=? bv_unsigned (Z_to_bv 64 z)) = false).
  { apply Z.leb_gt. rewrite Hua. unfold E4_lo, E4_len in Hz4. lia. }
  rewrite Hih, Hat, Hm1, Hna, Hlz in Hvis. cbn [negb orb andb] in Hvis.
  exfalso. unfold APS.in_allow in Hvis. rewrite Hua in Hvis. apply orb_prop in Hvis as [Hv|Hs].
  - unfold APS.in_vis in Hv. apply existsb_exists in Hv as (p & Hp & Hpz).
    apply andb_prop in Hpz as [P1 P2]. apply Z.leb_le in P1. apply Z.ltb_lt in P2. unfold APS.uE in P1, P2.
    destruct (Hpv p Hp) as [[C|C] _]; lia.
  - unfold APS.in_sh in Hs. apply existsb_exists in Hs as (p & Hp & Hpz).
    apply andb_prop in Hpz as [P1 P2]. apply Z.leb_le in P1. apply Z.ltb_lt in P2.
    unfold APS.sh_lo, APS.sh_hi, APS.uE in P1, P2. rewrite Hshoff in P1, P2.
    destruct (Hpv p Hp) as [_ [C|C]].
    + assert ((bv_unsigned (edenot E (fst p)) + bv_unsigned (edenot E (snd p))) / 8 <= uE E (prim_q ch) / 8)
        by (apply Z.div_le_mono; lia). lia.
    + assert ((uE E (prim_q ch) + prim_qlen) / 8 <= bv_unsigned (edenot E (fst p)) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

End PrimSh.

Definition eFSBsh (ch : acs) : expr := eaddz (mkSrl (kn ch) (eFSB ch) 3) SHB.
Definition eDTVB (ch : acs) : expr := kwv ch (eDTV ch) 24 8.
Definition eTB (ch : acs) : expr := kwv ch (eT ch) 48 8.
Definition eTE (ch : acs) : expr := kwv ch (eT ch) 56 8.

Definition tga_lit : list (Z * list cell) :=
  [ (0xd0158, [zb1 1]); (g_real_tls_get_addr, [zw8 musl_tls_get_addr_entry]); (g_dtv_ptr, [zw8 g_dtv]); (g_dtv1, [zw8 dtv1_val]);
    (R_tlsgetaddr.g_got_common_flags, [zw8 g_common_flags]); (g_intercept_tls_get_addr, [zb1 1]);
    (g_got_verbosity, [zw8 g_current_verbosity]); (g_current_verbosity, [zw4 0]);
    (g_tls_index, [zw8 1; zw8 0xfffffffffffff800]); (g_got_dtls_off, [zw8 8]) ].

Definition hs_fs_ok (ch : acs) : bool :=
  (sym_cells ch (eFSB ch) 0x58 [zw8 20; zb1 0] && sym_zero ch (eFSB ch) 0 0x58 && sym_zero ch (eFSB ch) 0x1000 0xb08000
   && sym_zero ch (eFSBsh ch) 0x1200 0x15ff80 && lit_word ch tpA 8 (eFSB ch)
   && forallb (fun p => hs_rw_cells ch (fst p) (snd p)) tga_lit
   && lit_word ch g_tls_dtls 8 (eDTV ch) && sym_word ch (eDTV ch) 24 8 (eDTVB ch) && fact_ok (kn ch) (KRange (eDTVB ch) 1 (2 ^ 64 - 1))
   && sym_word ch (eT ch) 48 8 (eTB ch) && sym_word ch (eT ch) 56 8 (eTE ch) && fact_ok (kn ch) (KAlign (eFSB ch) 8))%bool.

Section FS.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').
#[local] Notation Σ0 := (sigma0 A E ch model).

Lemma uE_eFSBsh : uE E (eFSB ch) < 2 ^ 48 -> uE E (eFSBsh ch) = shad (uE E (eFSB ch)).
Proof.
  intros Hb. pose proof (rim_know A nx0 LIMIT SINV argH FS0 E ch R FULL model HC) as HK.
  unfold eFSBsh. unfold uE at 1. rewrite edenot_eaddz. rewrite u_lit64. unfold two64. unfold uE at 1.
  rewrite (mkSrl_denot asegs E _ (kn ch) (eFSB ch) 3 (Z_to_bv 64 3) HK) by (rewrite u64_lit by lia; reflexivity).
  unfold shad. rewrite u_srl64, (u64_lit 3) by lia. change (2 ^ (3 mod 64)) with 8. unfold uE in *.
  pose proof (u64_range (edenot E (eFSB ch))) as R0. apply Z.mod_small. unfold SHB.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma zero_u8arr : forall e off n o k, sym_zero ch e off n = true -> 0 <= o -> o + Z.of_nat k <= n ->
  u8arr asegs m (uE E e + off + o) (repeat (Z_to_bv 8 0) k).
Proof.
  intros e off n o k H Ho Hk.
  destruct (zero_cells A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' e off n o [CB k (repeat (Z_to_bv 8 0) k)] H
              ltac:(cbn; rewrite repeat_length; split; [reflexivity | exact I]) Ho ltac:(cbn; lia) ltac:(cbn; rewrite app_nil_r, Nat.add_0_r; reflexivity)) as [[_ B] W].
  split; [cbn in B; rewrite app_nil_r in B; exact B|]. cbn in W. rewrite repeat_length. rewrite Nat.add_0_r in W. exact W.
Qed.

Lemma rim_fs : hs_fs_ok ch = true -> fs_rep Σ0 m.
Proof.
  intros H. unfold hs_fs_ok in H.
  apply andb_prop in H as [H W11]. apply andb_prop in H as [H W10]. apply andb_prop in H as [H W9]. apply andb_prop in H as [H W8].
  apply andb_prop in H as [H W7]. apply andb_prop in H as [H W6]. apply andb_prop in H as [H W5]. apply andb_prop in H as [H W4].
  apply andb_prop in H as [H W3]. apply andb_prop in H as [H W2]. apply andb_prop in H as [W0 W1].
  pose proof (zero_cells A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA') as ZC.
  pose proof (sym_zero_sound A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ _ W2) as (_ & F1 & F2 & _).
  assert (HFsh : uE E (eFSBsh ch) = shad (uE E (eFSB ch))) by (apply uE_eFSBsh; lia).
  assert (HF8 : uE E (eFSB ch) mod 8 = 0).
  { pose proof (APS.fact_ok_sound asegs E _ (kn ch) _ (rim_know A nx0 LIMIT SINV argH FS0 E ch R FULL model HC) W11) as K. cbn [kentry_ok] in K.
    unfold uE. lia. }
  unfold fs_rep. cbn [lay sigma0 sigma_init l_FSB l_DTV l_T lay0 fs0 fs2 fs4].
  assert (CLS : forall c, c = 0 \/ c = 2 \/ c = 1 -> fs_cls_rep (uE E (eFSB ch)) c (fs0_init c) m).
  { intros c Hc. unfold fs_cls_rep, fs0_init. cbn [fss_hint fss_flags].
    assert (HNF : 0 < NF c <= 2 ^ 14) by (destruct Hc as [Hc | [Hc | Hc]]; subst c; unfold NF; cbn; lia).
    split; [|split].
    - unfold fs_hint. replace (uE E (eFSB ch) + 8 * c) with (uE E (eFSB ch) + 0 + 8 * c) by lia.
      apply (ZC _ _ _ _ _ W1); [repeat split | lia | cbn; destruct Hc as [-> | [-> | ->]]; lia | reflexivity].
    - unfold fs_flags, fl_base. rewrite map_repeat. change (b8 0) with (Z_to_bv 8 0).
      replace (uE E (eFSB ch) + 0x1000 + flags_off c) with (uE E (eFSB ch) + 0x1000 + flags_off c) by lia.
      apply (zero_u8arr _ _ _ _ _ W2); [destruct Hc as [Hc | [Hc | Hc]]; subst c; cbv [flags_off]; lia
                                        | rewrite Z2Nat.id by lia; destruct Hc as [Hc | [Hc | Hc]]; subst c; cbv [flags_off NF]; lia].
    - unfold fs_free_frames. intros p Hp _. split.
      + exists (repeat (Z_to_bv 8 0) (Z.to_nat (fsz c))). unfold frame_addr.
        replace (uE E (eFSB ch) + 0x9000 + c * 2 ^ 20 + p * fsz c) with (uE E (eFSB ch) + 0x1000 + (0x8000 + c * 2 ^ 20 + p * fsz c)) by lia.
        assert (Hfr : 0 <= 0x8000 + c * 2 ^ 20 + p * fsz c /\ 0x8000 + c * 2 ^ 20 + p * fsz c + fsz c <= 0xb08000 /\ 0 < fsz c).
        { destruct Hc as [Hc | [Hc | Hc]]; subst c; cbv [fsz NF] in *; lia. }
        apply (ZC _ _ _ _ _ W2); [cbn; rewrite repeat_length; split; [reflexivity | exact I] | lia
                                 | cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia; lia
                                 | cbn; rewrite app_nil_r, Nat.add_0_r; reflexivity].
      + exists (repeat (Z_to_bv 8 0) (Z.to_nat (fsz c / 8))). unfold frame_addr, shad.
        assert (Hfr : 0 <= c * 2 ^ 20 + p * fsz c /\ (c * 2 ^ 20 + p * fsz c) / 8 + fsz c / 8 <= 0x15ff80 /\ 0 < fsz c /\ fsz c mod 8 = 0).
        { Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
          destruct Hc as [Hc | [Hc | Hc]]; subst c; cbv [fsz NF] in *; lia.
          Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
        assert (E8 : (uE E (eFSB ch) + 0x9000 + c * 2 ^ 20 + p * fsz c) / 8 + SHB
                     = uE E (eFSBsh ch) + 0x1200 + ((c * 2 ^ 20 + p * fsz c) / 8)).
        { rewrite HFsh. unfold shad.
          Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
          Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
        rewrite E8.
        apply (ZC _ _ _ _ _ W3); [cbn; rewrite repeat_length; split; [reflexivity | exact I] | apply Z.div_pos; lia
                                 | cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by (apply Z.div_pos; lia); lia
                                 | cbn; rewrite app_nil_r, Nat.add_0_r; reflexivity]. }
  split; [exact (sym_cells_sound A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ _ W0)|].
  split; [apply CLS; left; reflexivity|]. split; [apply CLS; right; left; reflexivity|]. split; [apply CLS; right; right; reflexivity|].
  split; [rewrite zw_uE; exact (lit_word8 A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ W4)|].
  split.
  - exists (uE E (eDTVB ch)). split.
    + pose proof (APS.fact_ok_sound asegs E _ (kn ch) _ (rim_know A nx0 LIMIT SINV argH FS0 E ch R FULL model HC) W8) as K. cbn [kentry_ok] in K. unfold uE. lia.
    + pose proof (lit_cells_in A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ W5) as LC.
      unfold tga_cells, dtls_cells. split; [apply LC; in_lit|]. split; [apply LC; in_lit|]. split; [apply LC; in_lit|].
      split; [apply LC; in_lit|]. split; [apply LC; in_lit|]. split; [apply LC; in_lit|]. split; [apply LC; in_lit|].
      split; [apply LC; in_lit|]. split; [apply LC; in_lit|]. split; [apply LC; in_lit|].
      split; [rewrite zw_uE; exact (lit_word8 A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ W6)|].
      rewrite zw_uE. exact (sym_word8 A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ _ W7).
  - split; [|unfold fs_busy; cbn [frames sigma0 sigma_init]; constructor].
    exists (edenot E (eTB ch)), (edenot E (eTE ch)). unfold ttls_cells.
    apply rw_cells_cons; [exact (sym_word8 A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ _ W9)|].
    cbn [csize]. replace (uE E (eT ch) + 48 + Z.of_nat 8) with (uE E (eT ch) + 56) by lia.
    exact (sym_word8 A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ _ W10).
Qed.

End FS.

Definition hs_dep_ok (ch : acs) : bool :=
  match lit_of (eH1 ch), lit_of (ef0 ch) with
  | Some h1, Some f0 =>
      (forallb (fun b => (Z.leb 0 b && Z.ltb b (2 ^ 20) && hs_rw_cells ch (d_tab + 4 * b) [zw4 (tab_of [h1] b)])%bool) (DEP_BK h1)
       && hs_rw_cells ch d_nuniq [zw4 1] && lit_word ch d_map1 8 (eDNB ch)
       && sym_word ch (eDNB ch) 16 8 (eH1 ch) && sym_cells ch (eDNB ch) 24 [zw4 0; zw4 1] && sym_zero ch (eDNB ch) 32 (2 ^ 20 - 32)
       && lit_word ch s_total 8 (ef0 ch) && lit_word ch s_data0 8 (eSSB ch) && lit_word ch s_stored0 4 (ef0 ch)
       && Z.leb 0 f0 && Z.ltb f0 (2 ^ 20) && sym_zero ch (eSSB ch) (8 * f0) (2 ^ 23 - 8 * f0))%bool
  | _, _ => false
  end.

Section Dep.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').
#[local] Notation Σ0 := (sigma0 A E ch model).

Lemma zero_stk : forall e off n, sym_zero ch e off n = true -> stk asegs m (uE E e + off) (uE E e + off + n).
Proof.
  intros e off n H.
  destruct (sym_zero_sound A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' e off n H) as ((_ & _ & W) & W1 & W2 & Z).
  split; [lia|]. split; [lia|]. intros a Ha. split.
  - replace a with (uE E e + off + (a - (uE E e + off))) by lia. apply W. lia.
  - exists (Z_to_bv 8 0). unfold mrd, wa. replace a with (uE E e + off + (a - (uE E e + off))) by lia. rewrite Z by lia. reflexivity.
Qed.

Lemma lit_uE : forall e z, lit_of e = Some z -> uE E e = z.
Proof.
  intros e z H. destruct e; try discriminate. cbn in H. injection H as <-. unfold uE. cbn [edenot]. rewrite u_lit64. reflexivity.
Qed.

Lemma rim_dep : hs_dep_ok ch = true -> dep_rep (lay Σ0) (dep Σ0) m.
Proof.
  intros H. unfold hs_dep_ok in H.
  destruct (lit_of (eH1 ch)) as [h1|] eqn:Hh1; [|discriminate]. destruct (lit_of (ef0 ch)) as [f0|] eqn:Hf0; [|discriminate].
  apply andb_prop in H as [H W11]. apply andb_prop in H as [H W10]. apply andb_prop in H as [H W9]. apply andb_prop in H as [H W8].
  apply andb_prop in H as [H W7]. apply andb_prop in H as [H W6]. apply andb_prop in H as [H W5]. apply andb_prop in H as [H W4].
  apply andb_prop in H as [H W3]. apply andb_prop in H as [H W2]. apply andb_prop in H as [Wtab Wn].
  apply Z.leb_le in W9. apply Z.ltb_lt in W10.
  pose proof (lit_uE _ _ Hh1) as Uh. pose proof (lit_uE _ _ Hf0) as Uf.
  pose proof (hi_rw_cells A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA') as LC.
  pose proof (lit_word8 A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA') as LW8.
  unfold dep_rep, depot_rep, d_n, sigma0, sigma_init, dep0. cbn [lay dep lay0 l_DNB l_SSB d_hs d_tot length].
  change (hash_of [uE E (eH1 ch)] 1) with (uE E (eH1 ch)). rewrite Uh. rewrite Uf.
  split.
  { intros b Hb. pose proof (proj1 (forallb_forall _ _) Wtab b Hb) as X. cbv beta in X.
    apply andb_prop in X as [X Y]. apply andb_prop in X as [X1 X2]. apply Z.leb_le in X1. apply Z.ltb_lt in X2.
    split; [lia | exact (LC _ _ Y)]. }
  split; [exact (LC _ _ Wn)|].
  split; [rewrite zw_uE; exact (LW8 _ _ W2)|].
  split.
  { intros i Hi. assert (i = 1) by lia. subst i. exists (Z_to_bv 64 1).
    apply rw_cells_cons; [rewrite <- Uh, zw_uE; exact (sym_word8 A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ _ W3)|].
    cbn [csize]. replace (uE E (eDNB ch) + 16 * 1 + Z.of_nat 8) with (uE E (eDNB ch) + 24) by lia.
    exact (sym_cells_sound A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ _ W4). }
  split.
  { replace (uE E (eDNB ch) + 16 * (Z.of_nat 1 + 1)) with (uE E (eDNB ch) + 32) by lia.
    replace (uE E (eDNB ch) + 2 ^ 20) with (uE E (eDNB ch) + 32 + (2 ^ 20 - 32)) by lia. exact (zero_stk _ _ _ W5). }
  split; [rewrite <- Uf, zw_uE; exact (LW8 _ _ W6)|].
  split; [rewrite zw_uE; exact (LW8 _ _ W7)|].
  split; [rewrite <- Uf, zw_uE; exact (lit_word4 A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ W8)|].
  replace (uE E (eSSB ch) + 2 ^ 23) with (uE E (eSSB ch) + 8 * f0 + (2 ^ 23 - 8 * f0)) by lia. exact (zero_stk _ _ _ W11).
Qed.

End Dep.

Definition hs_ia_ok (ch : acs) : bool :=
  (hs_rw_cells ch g_ia_word [zw4 0] && hs_rw_cells ch IAP [zb1 0] && hs_rw_cells ch (IAP + 0x81008) [CB 40 (repeat (Z_to_bv 8 0) 40)]
   && hs_rw_cells ch 0xc6130 [zw8 0x15ef20] && hs_rw_cells ch 0x15ef20 [zw8 4096])%bool.

Lemma u8arr_of_seg : forall (m : mem) a n, seg_rw_ok asegs a n = true -> 0 <= n -> exists bs, Z.of_nat (length bs) = n /\ u8arr asegs m a bs.
Proof.
  intros m a n H Hn. destruct (seg_rw_ok_sound asegs a n H m) as [W S].
  destruct (stk_bytes asegs m a (Z.to_nat n) ltac:(rewrite Z2Nat.id by lia; exact S)) as (bs & Hl & B).
  exists bs. split; [rewrite Hl; apply Z2Nat.id; lia|]. split; [exact B|]. rewrite Hl, Z2Nat.id by lia. exact W.
Qed.

Section IA.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').
#[local] Notation Σ0 := (sigma0 A E ch model).

Lemma rim_ia : hs_ia_ok ch = true -> ia_rep Σ0 m.
Proof.
  (* plain proof (the replayed one overflowed the stack at 1.4): the allocator is not yet inited
     (b = false); the five cells come from hs_ia_ok's checks, the three free arrays from RT_init_img's seg_rw_IAP1-3
     (picked by the goal's address: a failed exact would unfold seg_rw_ok into Z.to_nat 0x40000 steps) *)
  intros H. unfold hs_ia_ok in H.
  repeat match type of H with andb _ _ = true => apply andb_prop in H as [H ?H] end.
  assert (LC : forall a cs, In (a, cs) [(g_ia_word, [zw4 0]); (IAP, [zb1 0]);
                                        (IAP + 0x81008, [CB 40 (repeat (Z_to_bv 8 0) 40)]);
                                        (0xc6130, [zw8 0x15ef20]); (0x15ef20, [zw8 4096])] -> rw_cells asegs m a cs).
  { apply (lit_cells_in A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA').
    cbn [forallb fst snd].
    repeat match goal with Hx : hs_rw_cells _ _ _ = true |- _ => rewrite Hx; clear Hx end.
    reflexivity. }
  exists false. hnf.
  repeat match goal with |- _ /\ _ => split end.
  all: try solve [apply LC; in_lit].
  all: try solve [eexists; apply LC; in_lit].
  all: apply u8arr_of_seg; [| lia];
       match goal with
       | |- seg_rw_ok _ (IAP + 8) _ = true => exact seg_rw_IAP1
       | |- seg_rw_ok _ (IAP + 0x40040) _ = true => exact seg_rw_IAP2
       | |- seg_rw_ok _ (IAP + 0x40dc0) _ = true => exact seg_rw_IAP3
       end.
Qed.

End IA.

Fixpoint kknown_at (k : list kentry) (cur : Z) : option Z :=
  match k with
  | [] => None
  | KZero (SA (ELit b) o) (ELit n) :: r =>
      if (Z.leb 0 b && Z.ltb b (2 ^ 64) && Z.leb 0 n && Z.ltb n (2 ^ 64) && Z.leb (b + o) cur && Z.ltb cur (b + o + n))%bool
      then Some (b + o + n) else kknown_at r cur
  | KFill (SA (ELit b) o) (ELit n) _ :: r =>
      if (Z.leb 0 b && Z.ltb b (2 ^ 64) && Z.leb 0 n && Z.ltb n (2 ^ 64) && Z.leb (b + o) cur && Z.ltb cur (b + o + n))%bool
      then Some (b + o + n) else kknown_at r cur
  | KWord (SA (ELit b) o) w _ :: r =>
      if (Z.leb 0 b && Z.ltb b (2 ^ 64) && Z.leb (b + o) cur && Z.ltb cur (b + o + Z.of_nat w))%bool
      then Some (b + o + Z.of_nat w) else kknown_at r cur
  | _ :: r => kknown_at r cur
  end.
Fixpoint known_cover (k : list kentry) (cur hi : Z) (fuel : nat) : bool :=
  match fuel with
  | O => false
  | S f => if Z.leb hi cur then true else match kknown_at k cur with Some h => known_cover k h hi f | None => false end
  end.

Definition kzero2 (k : list kentry) (sb : expr) (sk : Z) (sn : expr) : bool :=
  existsb (fun K1 => match K1 with
    | KZero (SA b1 o1) n1 =>
        (expr_eqb b1 sb && Z.eqb o1 sk
         && existsb (fun K2 => match K2 with
                               | KZero (SA b2 o2) n2 =>
                                   (expr_eqb (eadd (eaddz b1 o1) n1) (eaddz b2 o2) && expr_eqb (eadd (eaddz b2 o2) n2) (eadd (eaddz sb sk) sn))%bool
                               | _ => false
                               end) k)%bool
    | _ => false
    end) k.

Definition kzero2L (k : list kentry) (sb : expr) (sk : Z) (sn : expr) : bool :=
  let tgt := eadd (eaddz sb sk) sn in
  existsb (fun K1 => match K1 with
    | KZero (SA b1 o1) n1 =>
        if (expr_eqb b1 sb && Z.eqb o1 sk)%bool then
          let t1 := eadd (eaddz b1 o1) n1 in
          existsb (fun K2 => match K2 with
                             | KZero (SA b2 o2) n2 =>
                                 if expr_eqb t1 (eaddz b2 o2) then expr_eqb (eadd (eaddz b2 o2) n2) tgt else false
                             | _ => false
                             end) k
        else false
    | _ => false
    end) k.
Lemma existsb_ext_rim : forall {X} (f g : X -> bool) l, (forall x, f x = g x) -> existsb f l = existsb g l.
Proof. intros X f g l H. induction l as [|x l IH]; [reflexivity|]. cbn [existsb]. rewrite H, IH. reflexivity. Qed.

Lemma kzero2L_eq : forall k sb sk sn, kzero2L k sb sk sn = kzero2 k sb sk sn.
Proof.
  intros k sb sk sn. unfold kzero2L, kzero2. apply existsb_ext_rim. intros K1.
  destruct K1 as [|[b1 o1] n1| | | | | | | |]; reflexivity.   (* [andb] is [if]: definitionally equal *)
Qed.

Lemma kzero2_sound : forall E M k sb sk sn, know_ok asegs E M k -> kzero2 k sb sk sn = true ->
  0 <= estart E (SA sb sk) -> estart E (SA sb sk) + elenZ E sn < 2 ^ 64 ->
  forall i, 0 <= i < elenZ E sn -> M (Z_to_bv 64 (estart E (SA sb sk) + i)) = Some (Z_to_bv 8 0).
Proof.
  intros E M k sb sk sn HK H H0 H1 i Hi. unfold kzero2 in H. apply existsb_exists in H as (K1 & HK1 & H).
  destruct K1 as [|[b1 o1] n1| | | | | | | |]; try discriminate.
  apply andb_prop in H as [H H2]. apply andb_prop in H as [Hb Ho]. apply expr_eqb_eq in Hb. apply Z.eqb_eq in Ho. subst b1 o1.
  apply existsb_exists in H2 as (K2 & HK2 & H2). destruct K2 as [|[b2 o2] n2| | | | | | | |]; try discriminate.
  apply andb_prop in H2 as [E1 E2]. apply expr_eqb_eq in E1. apply expr_eqb_eq in E2.
  pose proof (proj1 (Forall_forall _ _) HK _ HK1) as Z1. pose proof (proj1 (Forall_forall _ _) HK _ HK2) as Z2.
  cbn [kentry_ok] in Z1, Z2. destruct Z1 as [(F1a & F1b & F1c & F1d) Z1]. destruct Z2 as [(F2a & F2b & F2c & F2d) Z2].
  apply (f_equal (fun e => bv_unsigned (edenot E e))) in E1. apply (f_equal (fun e => bv_unsigned (edenot E e))) in E2. cbv beta in E1, E2. unfold eadd in E1, E2.
  unfold eaddz in E1, E2. rewrite !mkAlu_denot, !u_add64 in E1. rewrite !mkAlu_denot, !u_add64 in E2. cbn [edenot] in E1, E2.
  rewrite !u_lit64 in E1, E2. unfold two64 in E1, E2. unfold estart in *. cbn [a_base a_off] in *. unfold elenZ, uE in *.
  set (S0 := bv_unsigned (edenot E sb) + sk) in *. set (S2 := bv_unsigned (edenot E b2) + o2) in *.
  assert (AM : forall x kk, 0 <= x + kk < 2 ^ 64 -> (x + kk mod 2 ^ 64) mod 2 ^ 64 = x + kk).
  { intros x kk Hx. rewrite Z.add_mod_idemp_r by lia. apply Z.mod_small. exact Hx. }
  rewrite (AM (bv_unsigned (edenot E sb)) sk) in E1, E2 by (fold S0; lia).
  rewrite (AM (bv_unsigned (edenot E b2)) o2) in E1, E2 by (fold S2; lia). fold S0 S2 in E1, E2.
  destruct (Z_lt_le_dec i (bv_unsigned (edenot E n1))) as [Lt|Ge]; [exact (Z1 i ltac:(lia))|].
  clearbody S0 S2.
  assert (HS2 : S2 = S0 + bv_unsigned (edenot E n1) /\ i - bv_unsigned (edenot E n1) < bv_unsigned (edenot E n2)).
  { destruct (Z.eq_dec (S0 + bv_unsigned (edenot E n1)) (2 ^ 64)) as [X|X]; [lia|].
    rewrite Z.mod_small in E1 by lia. subst S2. split; [reflexivity|].
    destruct (Z.eq_dec (S0 + bv_unsigned (edenot E n1) + bv_unsigned (edenot E n2)) (2 ^ 64)) as [Y|Y].
    - lia.
    - rewrite (Z.mod_small (S0 + bv_unsigned (edenot E n1) + bv_unsigned (edenot E n2))) in E2 by lia.
      rewrite Z.mod_small in E2 by lia. lia. }
  destruct HS2 as [HS2 Hl]. replace (S0 + i) with (S2 + (i - bv_unsigned (edenot E n1))) by lia. apply Z2. lia.
Qed.

Fixpoint sh_scan (k : list kentry) (g hi : Z) (fuel : nat) : bool :=
  match fuel with
  | O => true
  | S f => match know_byte_lit asegs k (ELit 0) (g + SHB) with
           | Some z => ((z =? 0) || ((0 <? z) && (z <? 8) && (Z.min hi (8 * g + 8) - 1 - 8 * g <? z))) && sh_scan k (g + 1) hi f
           | None => false
           end
  end.
Definition static_rng_ok (ch : acs) (r : Z * Z) : bool :=
  let lo := fst r in let hi := snd r in
  sh_scan (klit_cut (shad lo) (shad hi + 1) (kn ch)) (lo / 8) hi (Z.to_nat ((hi - 1) / 8 - lo / 8 + 1)).
Definition hs_static_ok (ch : acs) : bool := forallb (static_rng_ok ch) CS_ACC.

Lemma sh_scan_nth : forall k f g hi, sh_scan k g hi f = true -> forall j, (j < f)%nat ->
  exists z, know_byte_lit asegs k (ELit 0) (g + Z.of_nat j + SHB) = Some z
    /\ (z = 0 \/ (0 < z < 8 /\ Z.min hi (8 * (g + Z.of_nat j) + 8) - 1 - 8 * (g + Z.of_nat j) < z)).
Proof.
  intros k f. induction f as [|f IH]; intros g hi H j Hj; [lia|]. cbn [sh_scan] in H.
  destruct (know_byte_lit asegs k (ELit 0) (g + SHB)) as [z|] eqn:Hk; [|discriminate]. apply andb_prop in H as [H1 H2].
  destruct j as [|j].
  - exists z. replace (g + Z.of_nat 0) with g by lia. split; [exact Hk|]. apply orb_prop in H1 as [X|X]; [left; apply Z.eqb_eq; exact X|].
    right. apply andb_prop in X as [X X3]. apply andb_prop in X as [X1 X2]. apply Z.ltb_lt in X1, X2, X3. lia.
  - destruct (IH (g + 1) hi H2 j ltac:(lia)) as (z' & Hz' & Hc). exists z'. replace (g + Z.of_nat (S j)) with (g + 1 + Z.of_nat j) by lia. split; assumption.
Qed.

Definition hs_shadow_ok (A : atable) (ch : acs) : bool :=
  (let '(sb, sk, sn) := shadow_of A (kn ch) e_band e_bandlen in
   ((if kzero_x (kn ch) (kn ch) sb sk sn then true else kzero2L (kn ch) sb sk sn) && kwritable_x (kn ch) (kn ch) sb sk sn))
  && kwritable (kn ch) (kn ch) (ELit 0) 0x7fffa000 0xc2800 && known_cover (kn ch) 0x7fffa000 0x800bc800 (S (length (kn ch)))
  && hs_static_ok ch.

Lemma kknown_at_sound : forall E M k cur h, know_ok asegs E M k -> kknown_at k cur = Some h ->
  cur < h /\ forall z, cur <= z < h -> mrd asegs M (wa z) <> None.
Proof.
  intros E M k cur h HK. induction k as [|K r IH]; intros H; [discriminate|].
  apply Forall_cons_iff in HK as [HKK HKr].
  destruct K as [[b o] w v|[b o] n| | | | | |  |[b o] n c|]; cbn [kknown_at] in H; try exact (IH HKr H).
  - destruct b as [bz| | | | | | |]; try exact (IH HKr H).
    destruct (Z.leb 0 bz && Z.ltb bz (2 ^ 64) && Z.leb (bz + o) cur && Z.ltb cur (bz + o + Z.of_nat w))%bool eqn:X; [|exact (IH HKr H)].
    injection H as <-. repeat match type of X with (_ && _)%bool = true => apply andb_prop in X as [X ?Y] end.
    repeat match goal with Y : Z.leb _ _ = true |- _ => apply Z.leb_le in Y | Y : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in Y end.
    apply Z.leb_le in X. split; [lia|]. intros z Hz. cbn [kentry_ok] in HKK. destruct HKK as (Hw & Hfl & Hr).
    rewrite rdn_AS_Lib in Hr. unfold flat, estart in Hfl. cbn [a_base a_off edenot] in Hfl. rewrite u_lit64 in Hfl. unfold two64 in Hfl.
    rewrite Z.mod_small in Hfl by lia.
    apply rdn_bytes_at in Hr; [|unfold adenot, v_addi; cbn [a_base a_off edenot]; rewrite u64_lit; [rewrite u_lit64; unfold two64; rewrite Z.mod_small by lia; lia|
                                  rewrite u_lit64; unfold two64; rewrite Z.mod_small by lia; lia]].
    destruct Hr as (_ & Hlen & Hr). rewrite length_N_to_le_bytes in Hlen.
    assert (Ha : bv_unsigned (adenot E (SA (ELit bz) o)) = bz + o).
    { unfold adenot, v_addi. cbn [a_base a_off edenot]. rewrite u64_lit; [rewrite u_lit64; unfold two64; rewrite Z.mod_small by lia; reflexivity|].
      rewrite u_lit64; unfold two64; rewrite Z.mod_small by lia; lia. }
    rewrite Ha in Hr. specialize (Hr (Z.to_nat (z - (bz + o))) ltac:(rewrite length_N_to_le_bytes; lia)).
    replace (bz + o + Z.of_nat (Z.to_nat (z - (bz + o)))) with z in Hr by lia. rewrite Hr.
    rewrite nth_error_nth' with (d := Z_to_bv 8 0) by (rewrite length_N_to_le_bytes; lia). discriminate.
  - destruct b as [bz| | | | | | |]; try exact (IH HKr H). destruct n as [nz| | | | | | |]; try exact (IH HKr H).
    destruct (Z.leb 0 bz && Z.ltb bz (2 ^ 64) && Z.leb 0 nz && Z.ltb nz (2 ^ 64) && Z.leb (bz + o) cur && Z.ltb cur (bz + o + nz))%bool eqn:X;
      [|exact (IH HKr H)].
    injection H as <-. repeat match type of X with (_ && _)%bool = true => apply andb_prop in X as [X ?Y] end.
    repeat match goal with Y : Z.leb _ _ = true |- _ => apply Z.leb_le in Y | Y : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in Y end.
    apply Z.leb_le in X. split; [lia|]. intros z Hz. cbn [kentry_ok] in HKK. destruct HKK as [_ Hz0].
    unfold estart, elenZ in Hz0. cbn [a_base a_off edenot] in Hz0. rewrite !u_lit64 in Hz0. unfold two64 in Hz0.
    rewrite !Z.mod_small in Hz0 by lia. unfold mrd, wa. replace z with (bz + o + (z - (bz + o))) by lia. rewrite Hz0 by lia. discriminate.
  - destruct b as [bz| | | | | | |]; try exact (IH HKr H). destruct n as [nz| | | | | | |]; try exact (IH HKr H).
    destruct (Z.leb 0 bz && Z.ltb bz (2 ^ 64) && Z.leb 0 nz && Z.ltb nz (2 ^ 64) && Z.leb (bz + o) cur && Z.ltb cur (bz + o + nz))%bool eqn:X;
      [|exact (IH HKr H)].
    injection H as <-. repeat match type of X with (_ && _)%bool = true => apply andb_prop in X as [X ?Y] end.
    repeat match goal with Y : Z.leb _ _ = true |- _ => apply Z.leb_le in Y | Y : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in Y end.
    apply Z.leb_le in X. split; [lia|]. intros z Hz. cbn [kentry_ok] in HKK. destruct HKK as [_ Hz0].
    unfold estart, elenZ in Hz0. cbn [a_base a_off edenot] in Hz0. rewrite !u_lit64 in Hz0. unfold two64 in Hz0.
    rewrite !Z.mod_small in Hz0 by lia. unfold mrd, wa. replace z with (bz + o + (z - (bz + o))) by lia. rewrite Hz0 by lia. discriminate.
Qed.

Lemma known_cover_sound : forall E M k fuel cur hi, know_ok asegs E M k -> known_cover k cur hi fuel = true ->
  forall z, cur <= z < hi -> mrd asegs M (wa z) <> None.
Proof.
  intros E M k fuel. induction fuel as [|f IH]; intros cur hi HK H z Hz; cbn [known_cover] in H; [discriminate|].
  destruct (Z.leb_spec0 hi cur); [lia|].
  destruct (kknown_at k cur) as [h|] eqn:Hk; [|discriminate].
  destruct (kknown_at_sound E M k cur h HK Hk) as [Hlt Hcov].
  destruct (Z.ltb_spec0 z h); [apply Hcov; lia | exact (IH h hi HK H z ltac:(lia))].
Qed.

Section Shadow.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Hypothesis Hshoff : shadow_off A = SHB.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').
#[local] Notation M := (APS.Mr A argH E ch model FULL).
#[local] Notation Σ0 := (sigma0 A E ch model).
#[local] Notation sp0 := (bv_unsigned (vm_init_sp (m_vmmaps model))).

Lemma rim_readable : forall z, 0 <= z < 2 ^ 47 -> M (Z_to_bv 64 z) <> None -> mrd asegs m (wa z) = M (Z_to_bv 64 z).
Proof.
  intros z Hz H. unfold mrd, wa. rewrite (hk_mr_some asegs A nx0 LIMIT SINV argH FS0 HULL_ok E ch R FULL model HC A' HA'); [|exact H|rewrite u64_lit by lia; lia].
  destruct (M (Z_to_bv 64 z)); [reflexivity | exfalso; apply H; reflexivity].
Qed.

Lemma rim_shadow : hs_shadow_ok A ch = true -> sp0 mod 16 = 0 -> shadow_rep (lay Σ0) m.
Proof.
  intros H Hsp16. pose proof (rim_know A nx0 LIMIT SINV argH FS0 E ch R FULL model HC) as HK. unfold hs_shadow_ok in H.
  apply andb_prop in H as [H Hstat].
  destruct (shadow_of A (kn ch) e_band e_bandlen) as [[sb sk] sn] eqn:Hsh.
  apply andb_prop in H as [H Hcov]. apply andb_prop in H as [H Hiw]. apply andb_prop in H as [Hz Hw].
  destruct (APSX.kwritable_x_sound asegs E M (kn ch) (kn ch) sb sk sn HK HK Hw) as (W1 & Z2 & Z3).
  pose proof (ri_band A nx0 LIMIT SINV argH FS0 E ch R FULL model HC) as Hb. pose proof (ri_sp0 A nx0 LIMIT SINV argH FS0 E ch R FULL model HC) as (Hsp & Hlo & Hhi).
  assert (Hbl : uE E e_bandlen = 2 ^ 47 + 0x800000 - sp0).
  { unfold e_bandlen, esub, uE. rewrite mkAlu_denot, u_sub64. cbn [edenot]. rewrite u_lit64. unfold two64. rewrite Hsp. unfold uE.
    unfold sp_window_lo, sp_window_hi in *. rewrite (Z.mod_small (2 ^ 47 + 8388608)) by lia.
    pose proof (u64_range (edenot E e_sp0)). unfold uE in Hsp. rewrite Z.mod_small; lia. }
  pose proof (shadow_of_len A E M (kn ch) _ _ sb sk sn HK Hsh) as S2. rewrite Hbl in S2.
  assert (Hst : 0 <= estart E (SA sb sk) < 2 ^ 64).
  { unfold sp_window_lo, sp_window_hi in *.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
  destruct (shadow_of_den A E M (kn ch) _ _ sb sk sn HK Hsh ltac:(rewrite Hshoff; unfold SHB; lia) Hst) as [S1 _].
  rewrite Hshoff, Hb in S1.
  unfold shadow_rep, sigma0, sigma_init. cbn [lay]. unfold l_ACEIL, STACK_WIN, lay0. cbn [l_sp0].
  set (S0 := estart E (SA sb sk)) in *.
  assert (HS0 : shad (sp0 - 0x800000) = S0) by (unfold shad; lia).
  assert (HL : (2 ^ 47 - (sp0 - 0x800000)) / 8 = elenZ E sn).
  { rewrite S2. f_equal. lia. }
  assert (Hq : exists q, sp0 = 16 * q).
  { pose proof (Z.div_mod sp0 16 ltac:(lia)) as D. rewrite Hsp16 in D. exists (sp0 / 16). lia. }
  assert (HE : shad (2 ^ 47) = S0 + elenZ E sn).
  { rewrite <- HL, <- HS0. destruct Hq as [q Hq]. rewrite Hq. unfold shad.
    replace (16 * q - 8388608) with (8 * (2 * q - 1048576)) by lia. replace (2 ^ 47 - 8 * (2 * q - 1048576)) with (8 * (2 ^ 44 - (2 * q - 1048576))) by lia.
    rewrite !(Z.mul_comm 8), !Z.div_mul by lia. change (2 ^ 47 / 8) with (2 ^ 44). lia. }
  assert (Hrng : S0 + elenZ E sn <= 2 ^ 47) by (rewrite <- HE; unfold shad, SHB; change (2 ^ 47 / 8) with (2 ^ 44); lia).
  assert (Z1 : forall i, 0 <= i < elenZ E sn -> M (Z_to_bv 64 (S0 + i)) = Some (Z_to_bv 8 0)).
  { destruct (kzero_x (kn ch) (kn ch) sb sk sn) eqn:Hz1; [exact (proj1 (APSX.kzero_x_sound asegs E M (kn ch) (kn ch) sb sk sn HK HK Hz1)) |].
    rewrite kzero2L_eq in Hz. exact (kzero2_sound E M (kn ch) sb sk sn HK Hz Z2 ltac:(lia)). }
  split; [|split; [|split]].
  - unfold l_ceil. cbn [l_vsh length Z.of_nat]. rewrite app_nil_r. replace (2 ^ 47 - 8 * 0) with (2 ^ 47) by lia.
    split; [unfold sp_window_lo, sp_window_hi in *; lia|].
    rewrite HS0, HL. split; [lia|]. split; [unfold zrun; rewrite repeat_length; rewrite Z2Nat.id by (pose proof (u64_range (edenot E sn)); unfold elenZ; lia); lia|].
    intros i Hi. unfold zrun in Hi. rewrite repeat_length in Hi. unfold zrun. rewrite nth_error_repeat by exact Hi.
    assert (Hi' : 0 <= Z.of_nat i < elenZ E sn) by (rewrite <- (Z2Nat.id (elenZ E sn)) by (pose proof (u64_range (edenot E sn)); unfold elenZ; lia); lia).
    rewrite rim_readable; [rewrite (Z1 (Z.of_nat i) Hi'); reflexivity | lia | rewrite (Z1 (Z.of_nat i) Hi'); discriminate].
  - rewrite HS0, HE. split; [lia|]. split; [lia|]. intros a Ha. split.
    + pose proof (W1 (Z.to_nat (S0 + elenZ E sn - S0)) ltac:(rewrite Z2Nat.id by lia; lia)) as St.
      pose proof (store_ok_wview asegs M _ _ (Z.to_nat (a - S0)) St ltac:(lia)) as Wi.
      rewrite u64_lit in Wi by lia. rewrite Z2Nat.id in Wi by lia. replace (S0 + (a - S0)) with a in Wi by lia.
      apply (rim_wview A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA'); [exact Wi|]. rewrite wa_unsigned by lia. lia.
    + exists (Z_to_bv 8 0). rewrite rim_readable; [|lia|]; replace a with (S0 + (a - S0)) by lia; rewrite (Z1 (a - S0)) by lia; [reflexivity|discriminate].
  - change (pg_dn (shad 0x10000)) with 0x7fffa000. change (shad SEGTOP_A) with 0x800bc800.
    destruct (APSX.kwritable_sound asegs E M (kn ch) (kn ch) (ELit 0) 0x7fffa000 0xc2800 HK HK Hiw ltac:(lia)) as (St & _ & _).
    unfold estart in St. cbn [a_base a_off edenot] in St. rewrite u_lit64 in St. change (0 mod two64 + 0x7fffa000) with 0x7fffa000 in St.
    split; [lia|]. split; [lia|]. intros a Ha. split.
    + pose proof (store_ok_wview asegs M _ _ (Z.to_nat (a - 0x7fffa000)) St ltac:(lia)) as Wi.
      rewrite u64_lit in Wi by lia. rewrite Z2Nat.id in Wi by lia. replace (0x7fffa000 + (a - 0x7fffa000)) with a in Wi by lia.
      apply (rim_wview A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA'); [exact Wi|]. rewrite wa_unsigned by lia. lia.
    + pose proof (known_cover_sound E M (kn ch) _ _ _ HK Hcov a Ha) as Hn.
      rewrite (hk_mrd asegs A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' (wa a) Hn) by (rewrite wa_unsigned by lia; lia).
      destruct (mrd asegs M (wa a)) as [bb|]; [exists bb; reflexivity | exfalso; apply Hn; reflexivity].
  -
    unfold static_acc. apply Forall_forall. intros [qlo qhi] qHin. unfold hs_static_ok in Hstat. pose proof (proj1 (forallb_forall _ _) Hstat _ qHin) as qX.
    unfold static_rng_ok in qX. cbn [fst snd] in qX |- *.
    assert (qHr : 0x10000 <= qlo /\ qlo < qhi /\ qhi <= 0x623cf8).
    { unfold CS_ACC in qHin. repeat (destruct qHin as [qHin|qHin]; [injection qHin as <- <-; lia|]). destruct qHin. }
    pose proof (know_ok_filter asegs E M (klit_keep (shad qlo) (shad qhi + 1)) (kn ch) HK) as qHK.
    intros qi qHi. set (qa := qlo + qi).
    assert (qHa : 0 <= qa / 8 - qlo / 8 < (qhi - 1) / 8 - qlo / 8 + 1).
    { unfold qa. split; [assert (qlo / 8 <= (qlo + qi) / 8) by (apply Z.div_le_mono; lia); lia
                        | assert ((qlo + qi) / 8 <= (qhi - 1) / 8) by (apply Z.div_le_mono; lia); lia]. }
    destruct (sh_scan_nth _ _ _ _ qX (Z.to_nat (qa / 8 - qlo / 8)) ltac:(apply Nat2Z.inj_lt; rewrite !Z2Nat.id by lia; lia)) as (qz & qHz & qHc).
    rewrite Z2Nat.id in qHz, qHc by lia. replace (qlo / 8 + (qa / 8 - qlo / 8)) with (qa / 8) in qHz, qHc by lia.
    assert (qB : 0 <= qa / 8 + SHB /\ qa / 8 + SHB + 1 <= 2 ^ 47) by (unfold SHB; pose proof (Z.div_pos qa 8 ltac:(unfold qa; lia) ltac:(lia));
      assert (qa / 8 <= 0x623cf8) by (apply Z.div_le_upper_bound; unfold qa; lia); lia).
    assert (qFl : flat E (SA (ELit 0) (qa / 8 + SHB)) 1) by (unfold flat, estart; cbn [a_base a_off edenot]; rewrite u_lit64; unfold two64; rewrite Z.mod_0_l by lia; lia).
    destruct (know_byte_lit_sound asegs E M _ _ _ _ qHK qHz qFl) as (qRd & qzr).
    rewrite rdn_AS_Lib in qRd. apply rdn_bytes_at in qRd; [|rewrite (flat_u E _ _ qFl); unfold estart; cbn [a_base a_off edenot]; rewrite u_lit64; unfold two64; rewrite Z.mod_0_l by lia; lia].
    rewrite (flat_u E _ _ qFl) in qRd. unfold estart in qRd. cbn [a_base a_off edenot] in qRd. rewrite u_lit64 in qRd. unfold two64 in qRd. rewrite Z.mod_0_l, Z.add_0_l in qRd by lia.
    exists (Z_to_bv 8 qz). split.
    + unfold shad. apply (hk_bytes_at asegs A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA'); [cbn; lia | exact qRd].
    + unfold sh_ok. assert (qU : bv_unsigned (Z_to_bv 8 qz) = qz) by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 8) with 256; apply Z.mod_small; lia).
      rewrite qU.
      destruct qHc as [Y|Y]; [left; exact Y | right].
      pose proof (Z.div_mod qa 8 ltac:(lia)) as D. pose proof (Z.mod_pos_bound qa 8 ltac:(lia)) as B. split; [lia|].
      assert (qa mod 8 <= Z.min qhi (8 * (qa / 8) + 8) - 1 - 8 * (qa / 8)) by (unfold qa in *; lia). lia.
Qed.

End Shadow.

Definition hs_rt_ok (A : atable) (ch : acs) : bool :=
  (hs_lay_ok ch && hs_consts_ok ch && hs_zero_ok ch && hs_primsh_ok A ch && hs_fs_ok ch && hs_dep_ok ch && hs_ia_ok ch
   && hs_shadow_ok A ch && hs_vis_ok A ch)%bool.

Lemma page_allowed_range : forall l lo hi (x : word), In (pg_dn lo, pg_up hi) l -> lo <= bv_unsigned x < hi ->
  page_allowedb l (page_base x) = true.
Proof.
  intros l lo hi x Hin Hx. unfold page_allowedb. apply existsb_exists. exists (pg_dn lo, pg_up hi). split; [exact Hin|].
  cbn [fst snd]. destruct (page_base_le' x) as (P1 & P2 & P3). unfold pg_dn, pg_up, page_size.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  apply andb_true_intro; split; apply Z.leb_le; lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Section Init.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Hypothesis Hsegtop : img_hi A = SEGTOP_A.
Hypothesis Hshoff : shadow_off A = SHB.
Hypothesis Hlim : LIMIT = VMLIMIT.
(* ARTM_A's form (F2): the table's bounds on the launch's reservation tail (the vDSO pair) *)
Hypothesis Hnresx : (n_resx A <= 2)%nat.
Hypothesis Hresxb : resx_bytes A <= 81920.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Hypothesis HT : hs_rt_ok A ch = true.

#[local] Notation Σ0 := (sigma0 A E ch model).
#[local] Notation A0 := (rtA_allow (sigma0 A E ch model)).
#[local] Notation m := (mH FULL model (rtA_allow (sigma0 A E ch model))).
#[local] Notation sp0 := (bv_unsigned (vm_init_sp (m_vmmaps model))).

Lemma ri_tests : hs_lay_ok ch = true /\ hs_consts_ok ch = true /\ hs_zero_ok ch = true /\ hs_primsh_ok A ch = true
  /\ hs_fs_ok ch = true /\ hs_dep_ok ch = true /\ hs_ia_ok ch = true /\ hs_shadow_ok A ch = true /\ hs_vis_ok A ch = true.
Proof.
  pose proof HT as H. unfold hs_rt_ok in H.
  apply andb_prop in H as [H T9]. apply andb_prop in H as [H T8]. apply andb_prop in H as [H T7]. apply andb_prop in H as [H T6]. apply andb_prop in H as [H T5].
  apply andb_prop in H as [H T4]. apply andb_prop in H as [H T3]. apply andb_prop in H as [T1 T2].
  repeat split; assumption.
Qed.

Lemma ri_HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A0 p = true.
Proof. exact (ri_allow A E ch model). Qed.

Lemma ri_prim : prim_rep Σ0 m.
Proof.
  pose proof ri_tests as (T1 & _ & T3 & T4 & _).
  pose proof (rim_zero A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A0 ri_HA' T3) as (RI & _).
  pose proof (ri_layout_ok A nx0 LIMIT SINV argH FS0 E ch R FULL model HC T1) as HL.
  assert (Hq : uE E (prim_q ch) = uE E (eSB ch) + 2 ^ 32).
  { unfold prim_q, uE at 1. rewrite edenot_eaddz. rewrite u64_lit; [reflexivity|]. unfold layout_ok in HL. cbn [lay0 l_SB l_PRB] in HL.
    destruct HL as (_ & _ & _ & _ & (P1 & P2 & P3 & P4 & P5) & _ & Hsb & _). unfold l_ACEIL, STACK_WIN in P3. cbn [lay0 l_sp0] in P3.
    pose proof (u64_range (edenot E (eSB ch))). pose proof (u64_range (vm_init_sp (m_vmmaps model))). unfold uE in *. lia. }
  assert (SH : forall z, shad (uE E (eSB ch) + 2 ^ 32) <= z < shad (uE E (eSB ch) + 2 ^ 37) ->
             page_allowedb A0 (page_base (Z_to_bv 64 z)) = true -> m (Z_to_bv 64 z) = Some (Z_to_bv 8 0)).
  { intros z Hz Hpz. rewrite <- Hq in Hz.
    apply (rim_primsh A nx0 LIMIT SINV argH FS0 argH_high Hsegtop Hshoff E ch R FULL model HC A0 T4);
      [ rewrite Hq, (ri_band A nx0 LIMIT SINV argH FS0 E ch R FULL model HC); unfold prim_qlen; unfold layout_ok in HL;
        destruct HL as (_ & _ & _ & _ & (P1 & P2 & P3 & P4 & P5) & _ & Hsb & _); unfold l_ACEIL, STACK_WIN in P3; cbn [lay0 l_sp0 l_SB l_PRB] in *; lia
      | rewrite Hq; rewrite Hq in Hz; unfold prim_qlen; replace (uE E (eSB ch) + 2 ^ 32 + 31 * 2 ^ 32) with (uE E (eSB ch) + 2 ^ 37) by lia; exact Hz
      | exact Hpz ]. }
  unfold prim_rep. intros c Hc. cbn [pr sigma0 sigma_init]. unfold reg_rep, reg0. cbn [r_st r_fl r_mfa r_muser length]. cbn [lay lay0 l_SB].
  destruct (RI c Hc) as (R1 & R2 & R3).
  rewrite Z.mul_0_r. split; [exact R1|]. split; [exact R2|]. split; [eexists _, _, _, _, _, _, _, _, _; exact R3|].
  change (l_SB (lay Σ0)) with (uE E (eSB ch)).
  assert (HSB : 0 <= uE E (eSB ch) < 2 ^ 47).
  { unfold layout_ok in HL. destruct HL as (_ & _ & _ & _ & (P1 & P2 & P3 & P4 & P5) & _ & Hsb & _). unfold l_ACEIL, STACK_WIN in P3. cbn [lay0 l_sp0 l_SB l_PRB] in *.
    pose proof (u64_range (edenot E (eSB ch))). pose proof (u64_range (vm_init_sp (m_vmmaps model))). unfold uE in *.
    pose proof (ri_sp0 A nx0 LIMIT SINV argH FS0 E ch R FULL model HC) as (_ & _ & Hhi). unfold sp_window_hi in Hhi. lia. }
  unfold rb, fa. split.
  { exists []. split; [|split; reflexivity]. unfold fl_arr, u32arr, fa, rb. change (u32s []) with (@nil byte). cbn [length Z.of_nat].
    split; [apply bytes_at_nil; lia|]. split; [lia|]. split; [lia|]. intros i Hi; lia. }
  split; [split; [lia|]; split; [lia|]; intros a Ha; lia|].
  split.
  { change (farun ((0 - 0) / 8)) with (@nil byte). apply bytes_at_nil. unfold shad, SHB.
    assert (0 <= (uE E (eSB ch) + c * 2 ^ 32 + 0) / 8 <= 2 ^ 61) by (split; [apply Z.div_pos | apply Z.div_le_upper_bound]; lia). lia. }
  assert (B1 : 0 <= (uE E (eSB ch) + c * 2 ^ 32) / 8) by (apply Z.div_pos; lia).
  assert (B2 : (uE E (eSB ch) + 2 ^ 37) / 8 <= 2 ^ 61) by (apply Z.div_le_upper_bound; lia).
  assert (WIN : forall lo hi, In (pg_dn lo, pg_up hi) (allow_prims (uE E (eSB ch)) 31) ->
                shad (uE E (eSB ch) + c * 2 ^ 32) <= lo -> hi <= shad (uE E (eSB ch) + c * 2 ^ 32 + 2 ^ 32) ->
                stk asegs m lo hi).
  { intros lo hi Hw Hlo Hhi.
    assert (Hin : shad (uE E (eSB ch) + 2 ^ 32) <= shad (uE E (eSB ch) + c * 2 ^ 32)
                  /\ shad (uE E (eSB ch) + c * 2 ^ 32 + 2 ^ 32) <= shad (uE E (eSB ch) + 2 ^ 37)).
    { unfold shad. split; apply Z.add_le_mono_r; apply Z.div_le_mono; lia. }
    assert (B3 : 0 <= shad (uE E (eSB ch) + c * 2 ^ 32) /\ shad (uE E (eSB ch) + 2 ^ 37) <= 2 ^ 64)
      by (unfold shad, SHB; lia).
    split; [lia|]. split; [lia|]. intros a Ha.
    assert (Ha64 : 0 <= a < 2 ^ 64) by lia.
    assert (Hp : page_allowedb A0 (page_base (Z_to_bv 64 a)) = true).
    { unfold rtA_allow, sigma0, sigma_init. cbn [aw lay app]. apply APS.page_allowedb_app_r.
      apply (page_allowed_range _ lo hi); [|rewrite (u64_lit a Ha64); lia].
      unfold allow_main. cbn [lay0 l_SB]. right. right. right. right. exact Hw. }
    assert (Hz : m (wa a) = Some (Z_to_bv 8 0)) by (apply SH; [lia | exact Hp]).
    unfold mrd. rewrite Hz. split; [unfold wview; rewrite Hz; discriminate | exists (Z_to_bv 8 0); reflexivity]. }
  unfold shw_rep, fa, rb, USERWIN. split.
  - apply WIN; [exact (in_allow_prims_u (uE E (eSB ch)) 31 c ltac:(change (Z.of_nat 31) with 31; lia)) | lia |].
    unfold shad. apply Z.add_le_mono_r. apply Z.div_le_mono; lia.
  - apply WIN; [exact (in_allow_prims_f (uE E (eSB ch)) 31 c ltac:(change (Z.of_nat 31) with 31; lia)) | | lia].
    unfold shad. apply Z.add_le_mono_r. apply Z.div_le_mono; lia.
Qed.

Lemma ri_art : ART_A Σ0 m.
Proof.
  pose proof ri_tests as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9).
  pose proof (rim_zero A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A0 ri_HA' T3) as (_ & Zc & Zs & Zq).
  pose proof (ri_layout_ok A nx0 LIMIT SINV argH FS0 E ch R FULL model HC T1) as HL.
  apply ART_intro.
  - exact (ri_rt_wf A nx0 LIMIT SINV argH FS0 E ch R FULL model HC T1).
  - exact (rim_consts A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A0 ri_HA' T2).
  - exact ri_prim.
  - exact Zc.
  - unfold chunk_rep. cbn [pr sec sigma0 sigma_init r_st reg0]. split; [intros c i st _ Hn; destruct i; discriminate | intros k s' Hk; destruct k; discriminate].
  - exact Zs.
  - exact Zq.
  - exact (rim_dep A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A0 ri_HA' T6).
  - exact (rim_fs A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A0 ri_HA' T5).
  - exact (rim_ia A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A0 ri_HA' T7).
  - apply (rim_shadow A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high Hshoff E ch R FULL model HC A0 ri_HA' T8).
    unfold layout_ok in HL. cbn [lay0 l_sp0] in HL. exact (proj1 (proj2 HL)).
  - (* glue window 10: the shadow reservations' allowed bytes (A/RT_init_vis) *)
    assert (Tsl : hs_shlazy_ok ch = true) by (unfold hs_lay_ok in T1; apply andb_prop in T1 as [_ Tsl]; exact Tsl).
    intros a Hs Hp Hlo Hx.
    exact (rim_vis A nx0 LIMIT SINV argH FS0 Hsegtop Hshoff E ch R FULL model HC A0 T9 Tsl a Hs Hp Hlo
             (vis_premise_filter (vm_maps (m_vmmaps model)) _ Hx)).
Qed.

Theorem rt_init_glue :
  (forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb (rtA_allow Σ0) p = true)
  /\ A_wf (rtA_allow Σ0) /\ MInv (rtA_allow Σ0) model /\ ARTM_A Σ0 model /\ rtA_sp0 Σ0 = sp0
  /\ ART_A Σ0 m /\ sigma0_ok RTA Σ0 (sp0 - USP_OFF).
Proof.
  pose proof ri_tests as (T1 & _).
  split; [exact ri_HA'|]. split; [exact (ri_awf A nx0 LIMIT SINV argH FS0 E ch R FULL model HC T1)|].
  split; [exact (ri_minv A nx0 LIMIT SINV argH FS0 E ch R FULL model HC T1 Hlim)|].
  split; [exact (ri_artm A nx0 LIMIT SINV argH FS0 E ch R FULL model HC T1 Hlim Hsegtop Hnresx Hresxb)|].
  split; [reflexivity|]. split; [exact ri_art|]. exact (ri_sig A nx0 LIMIT SINV argH FS0 E ch R FULL model HC).
Qed.

End Init.
