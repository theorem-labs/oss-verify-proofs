(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSlow6.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored4.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored5.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored6.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored7.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSafeF.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSafeI3.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSafeI4.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSafeL0.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSafeL2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSafeL3.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSafeL4.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSafeL5.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSafeI6.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeE1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import DeflateTaintTrees.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefCompress2Spec.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflProgress () := KReplay.lz_vm "#$NpI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C!tw~ate<cs_avail_out!t:~tate7ds_strm!t5~tate:ds_pending!w=>t!sB<3add!wZ@2!sD=8positive!sKI3!tS=pow!vFu@!vF&TaintBitsCflush!vM'_shape!tEu5Trees8bi_!t=$!uk=minI!w@?0!sD,4Init5Logic2ex00!~/~tate5cstrm!tO:3and!tj<q00!vpu9!tj&Lz=!x00!|i~tate?set!yC+!#37~!#37$;!t=-!t9~tate8set!#4K$!z[<sub!tSu6ZIface3arr!uX~!uX$cs_inp!w{~!w{%:cs_next_in!y5~!y5$!#:Z'!t9w!w`&7zlength!vT~!vT'out_rev!#3N8or00C!#4'7no!xA~!xA$>!#<@+_out!to29Datatypes4list00C4!|Q&5Lists4List:rev_append!wq|9arr_slice!v-~!v-3buf!#=>~!#=>&!#<&&!tF+le!x|88eq_ind_rK!#:G;1K!#:G:1!#5S;8min_spec!sH<>pow_pos_nonneg!{'84Tru!#G3>:pow!sf&K!yzA1I!yz'9micromega:ZM!s1';!t#%!wR$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'!|e,!su35eKind!}L=uni!t\?4ki!y+%!t|D5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp22K!v>A!uvG3!sj<6option!yF8!tW24!x6<8B!t7&!sH6!{C-CZ!sT$Checker_sou!xk?bool00K!sFA1!t@A=!t@0C!{[<4find!}pB!v@7!}p;2!xlD5Psatz06!sOK4!wf>3Pol!#5s-!#KF53!t6K!z+=3nat!sEC1!vBN!zvG6!|TI1!#QiF!}HJ5K!#<q~!#YW3!#Xu~tate9ds!t8$us!t7~tateC!#?A0_siz!#@\~!#Z5&wrap!va~!va'gzhead!#Gq~!#[F%gzindex!uI~!uI'metho!uI~!uI$=ds_last!#Y6%!uL~!uL&w!z7~!z7+!t7%bits!t7~!t7,mask!t7~!t7+ind!#`Jv!#KH3!t7%!#3$~!#3$-prev!t5~!t5'!~~~!~~'8ds_ins_!|V~!|V$<ds_hash!wh~!wh+!t:+!|\~!|\'!t:+!|_~!|_'=!vb+hif!#X5~!#X5&block_star!t<~!t<$?ds_match_!#\O~!#\O'=!}z&!tB%!t;~tateB!uR+availabl!{g~!{g$;!#sb$!x#~!x#+>!uS+!t<~!t<+<ds_looka!#5p~!#5p%>!y:'!zP~!zP,C!vf$x_chain!tA~!tA-A!tA&lazy!{o~!{o,8ds_level!{e~!{e-ategy!#3O~!#3O%good!v^~!v^,=ds_nice!t;~!t;,?ds_dyn_ltree_fc!t=~!t=5dl!t=~!t=/d!uT~!uT6d!uT~!uT-=ds_bl_!uR~!uR-!t;/!uP~!uP,l!#6#$ode!t;~!t;'d!t;~!t;0!#BN$!t<~!t<0;!t<%coun!$4W~!$4W&he!#YH~!uH+heap_len!t9~!t90ma!#YK~t!#;y%dep!#>J~!z<+lit_buf!#N_~!#N_%;ds_sym_nex!$&_~t!#^>%sym_!#|Yw!t84opt!z>~!z>'=!#eV%ic!t;~!t;':!#IW&e!#]/~!#]/&inse!#Jd~!t7+bi!$$;x!#6d4i_vali!#dC~!#dC&high_water!}v~!}v+elf_bl!#XB~!#XB&!#`j%!t;~!t;&;!#OY&!t9~!t9-head!t9~!t9'B!#pT1blk".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Definition HF (flush : Z) (s : deflate_state) : Prop :=
  flush = Z_FINISH \/ (flush = Z_NO_FLUSH /\ 0 < cs_avail_in (ds_strm s)).

(* [comment removed for export] *)
Definition BPOST (flush : Z) (s : deflate_state) (r : deflate_state * block_state) : Prop :=
  snd r <> block_done
  /\ (snd r = finish_done -> flush = Z_FINISH)
  /\ (snd r = need_more \/ snd r = finish_started ->
      cs_avail_out (ds_strm (fst r)) = 0
      \/ cs_avail_in (ds_strm (fst r)) < cs_avail_in (ds_strm s)
      \/ cs_avail_out (ds_strm (fst r)) < cs_avail_out (ds_strm s)).

(* [comment removed for export] *)
Definition LPROG (flush : Z) (s' : deflate_state) : Prop :=
  cs_avail_out (ds_strm s') = 0 \/ (flush = Z_NO_FLUSH /\ cs_avail_in (ds_strm s') = 0).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma st_fill_prog : forall c0 s flush, C0OK c0 -> DC c0 s -> dmode s <> 0 -> ds_status s <> FINISH_STATE ->
  match snd (st_fill s flush) with
  | Some (LRet _) => LPROG flush (fst (st_fill s flush))
  | Some LBreak => flush <> Z_NO_FLUSH
  | _ => True
  end.
Proof.
  intros c0 s flush HC0 HDC Hm Hst. unfold st_fill.
  destruct (Z.ltb_spec (ds_lookahead s) MIN_LOOKAHEAD) as [Hlt|Hge]; [| cbn [snd]; exact I].
  pose proof (DC_fill_window c0 s HC0 HDC Hm Hst Hlt) as FW. cbv zeta in FW.
  destruct FW as (_ & _ & _ & _ & _ & _ & HX & _).
  destruct (Z.ltb_spec (ds_lookahead (fill_window s)) MIN_LOOKAHEAD) as [L1|L1].
  - destruct (Z.eqb_spec flush Z_NO_FLUSH) as [F|F]; cbn [andb fst snd].
    + right. split; [exact F | exact (proj1 (HX L1))].
    + destruct (ds_lookahead (fill_window s) =? 0); cbn [fst snd]; [exact F | exact I].
  - cbn [andb]. destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [E0|E0]; cbn [fst snd]; [| exact I].
    exfalso. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in L1. lia.
Qed.

(* [comment removed for export] *)
Lemma st_bflush_prog : forall flush s b,
  match snd (st_bflush s b) with
  | LRet _ => LPROG flush (fst (st_bflush s b))
  | LBreak => False
  | LCont => True
  end.
Proof.
  intros flush s b. unfold st_bflush. destruct b; [| cbn [snd]; exact I].
  unfold flush_block.
  destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_block_only s 0))) 0) as [A|A]; cbn [fst snd]; [left; exact A | exact I].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section FastP.
  Variable c0 : cstrm.
Variable s0 : deflate_state.
Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Notation FTI := (RefDeflSafeL2.FTI c0 s0).

  Lemma st_body_prog : forall s, FTI s ->
    match snd (st_body s flush) with
    | LRet _ => LPROG flush (fst (st_body s flush))
    | LBreak => flush <> Z_NO_FLUSH
    | LCont => True
    end.
  Proof.
    intros s HF. pose proof HF as (HDC & HK & Hp & Hm & Hst & Ho).
    pose proof (st_fill_prog c0 s flush HC0w HDC ltac:(rewrite Hm; lia) Hst) as P.
    unfold st_body. destruct (st_fill s flush) as [s1 [o|]]; cbn [fst snd] in P |- *.
    - destruct o; cbn [fst snd]; exact P.
    - destruct (st_hash s1) as [s2 hh]. destruct (st_tally (st_match s2 hh)) as [s7 bf].
      pose proof (st_bflush_prog flush s7 bf) as Q. destruct (snd (st_bflush s7 bf)); [exact Q | destruct Q | exact Q].
  Qed.

  Lemma fast_loop_prog : forall fuel s, FTI s -> lz_meas s < Z.of_nat fuel ->
    match snd (deflate_fast_loop fuel s flush) with
    | Some _ => LPROG flush (fst (deflate_fast_loop fuel s flush))
    | None => flush <> Z_NO_FLUSH
    end.
  Proof.
    induction fuel as [|f IH]; intros s HI Hmz.
    { exfalso. pose proof (FTI_facts c0 s0 s HI) as (D & _ & V & _). pose proof (sv_ain _ _ V). pose proof (df_look _ D).
      unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite loop_step. pose proof (fast_step c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC]. pose proof (st_body_prog s HI) as P.
    destruct (snd (st_body s flush)).
    - destruct HC as [HI' Hm']. exact (IH _ HI' ltac:(lia)).
    - cbn [fst snd]. exact P.
    - cbn [fst snd]. exact P.
  Qed.
End FastP.

Lemma deflate_tail_finish : forall s r, deflate_tail s Z_FINISH = r ->
  (snd r = finish_started /\ cs_avail_out (ds_strm (fst r)) = 0) \/ snd r = finish_done.
Proof.
  intros s r <-. unfold deflate_tail. change (Z_FINISH =? Z_FINISH) with true. cbv beta iota.
  unfold flush_block. change (negb (1 =? 0)) with true. cbv beta iota.
  destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_block_only s 1))) 0) as [A|A]; cbn [fst snd].
  - left. split; [reflexivity | exact A].
  - right. reflexivity.
Qed.

Lemma BPOST_of_tail : forall flush s s1, flush = Z_FINISH -> BPOST flush s (deflate_tail s1 flush).
Proof.
  intros flush s s1 ->.
  destruct (deflate_tail_finish s1 _ eq_refl) as [[E A]|E]; unfold BPOST; rewrite E.
  - split; [intros X; discriminate X|]. split; [intros X; discriminate X|]. intros _. left. exact A.
  - split; [intros X; discriminate X|]. split; [intros _; reflexivity|]. intros [X|X]; discriminate X.
Qed.

Lemma BPOST_of_LPROG : forall flush s s' bs, HF flush s -> LPROG flush s' -> bs = need_more ->
  BPOST flush s (s', bs).
Proof.
  intros flush s s' bs HH LP ->. unfold BPOST; cbn [fst snd].
  split; [intros X; discriminate X|]. split; [intros X; discriminate X|]. intros _.
  destruct LP as [A|[F A]]; [left; exact A|]. right; left.
  destruct HH as [F'|[_ Hai]]; [exfalso; rewrite F in F'; discriminate F'|]. rewrite A. exact Hai.
Qed.

Lemma deflate_fast_prog : forall c0 s flush, C0OK' c0 -> RefDeflSafeL2.FTI c0 s s -> HF flush s ->
  BPOST flush s (deflate_fast s flush).
Proof.
  intros c0 s flush HC0 HF HH. pose proof HF as (HDC & _). pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  pose proof (fast_loop_prog c0 s flush HC0 (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as LP.
  pose proof (fast_loop c0 s flush HC0 FB_CALL_ok (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [_ LR].
  unfold deflate_fast. destruct (deflate_fast_loop (lz_fuel s) s flush) as [s' [bs|]]; cbn [fst snd] in LP, LR.
  - destruct LR as (_ & _ & _ & E). exact (BPOST_of_LPROG flush s s' bs HH LP E).
  - apply BPOST_of_tail. destruct HH as [F|[F _]]; [exact F | exfalso; exact (LP F)].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section SlowP.
  Variable c0 : cstrm.
Variable s0 : deflate_state.
Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Notation STI := (RefDeflSafeL5.STI c0 s0).

  Lemma st_sbody_prog : forall s, STI s ->
    match snd (st_sbody s flush) with
    | LRet _ => LPROG flush (fst (st_sbody s flush))
    | LBreak => flush <> Z_NO_FLUSH
    | LCont => True
    end.
  Proof.
    intros s HS. pose proof HS as (HDC & HK & Hp & Hm & Hst & Ho).
    pose proof (st_fill_prog c0 s flush HC0w HDC ltac:(rewrite Hm; lia) Hst) as P.
    unfold st_sbody. destruct (snd (st_fill s flush)) as [o|].
    - destruct o; cbn [fst snd]; exact P.
    - unfold st_srest.
      match goal with |- context [st_decide ?x] => set (s4 := x) end. clearbody s4. unfold st_decide.
      destruct (dist_cond s4).
      + pose proof (st_bflush_prog flush (fst (st_sdist s4)) (snd (st_sdist s4))) as Q.
        destruct (snd (st_bflush (fst (st_sdist s4)) (snd (st_sdist s4)))); [exact Q | destruct Q | exact Q].
      + destruct (negb (ds_match_available s4 =? 0)).
        * unfold st_slit. destruct (tr_tally_lit s4 (arr_get (ds_window s4) (ds_strstart s4 - 1))) as [s1 b]. cbv zeta.
          match goal with |- context [(_, if ?c then LRet need_more else LCont)] => destruct c eqn:A end; cbn [fst snd]; [| exact I].
          left. apply Z.eqb_eq in A. exact A.
        * unfold st_avail. cbn [snd]. exact I.
  Qed.

  Lemma slow_loop_prog : forall fuel s, STI s -> lz_meas s < Z.of_nat fuel ->
    match snd (deflate_slow_loop fuel s flush) with
    | Some _ => LPROG flush (fst (deflate_slow_loop fuel s flush))
    | None => flush <> Z_NO_FLUSH
    end.
  Proof.
    induction fuel as [|f IH]; intros s HI Hmz.
    { exfalso. pose proof (STI_facts c0 s0 s HI) as (D & _ & V & _). pose proof (sv_ain _ _ V). pose proof (df_look _ D).
      unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite sloop_step'. pose proof (sstep c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC]. pose proof (st_sbody_prog s HI) as P.
    destruct (snd (st_sbody s flush)).
    - destruct HC as [HI' Hm']. exact (IH _ HI' ltac:(lia)).
    - cbn [fst snd]. exact P.
    - cbn [fst snd]. exact P.
  Qed.
End SlowP.

Lemma deflate_slow_prog : forall c0 s flush, C0OK' c0 -> RefDeflSafeL5.STI c0 s s -> HF flush s ->
  BPOST flush s (deflate_slow s flush).
Proof.
  intros c0 s flush HC0 HS HH. pose proof HS as (HDC & _). pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  pose proof (slow_loop_prog c0 s flush HC0 (lz_fuel s) s HS (lz_fuel_meas s Hmz)) as LP.
  pose proof (sloop c0 s flush HC0 FB_CALL_ok (lz_fuel s) s HS (lz_fuel_meas s Hmz)) as [_ LR].
  rewrite deflate_slow_eq. destruct (snd (deflate_slow_loop (lz_fuel s) s flush)) as [bs|]; cbn [fst snd] in LP, LR.
  - destruct LR as (_ & _ & _ & E). exact (BPOST_of_LPROG flush s _ bs HH LP E).
  - cbv zeta. apply BPOST_of_tail. destruct HH as [F|[F _]]; [exact F | exfalso; exact (LP F)].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma MIN_le_l : forall a b, MIN a b <= a.
Proof. intros a b. unfold MIN. destruct (Z.ltb_spec b a); lia. Qed.
Lemma MIN_le_r : forall a b, MIN a b <= b.
Proof. intros a b. unfold MIN. destruct (Z.ltb_spec b a); lia. Qed.
Lemma MIN_nonneg : forall a b, 0 <= a -> 0 <= b -> 0 <= MIN a b.
Proof. intros a b Ha Hb. unfold MIN. destruct (Z.ltb_spec b a); lia. Qed.

(* [comment removed for export] *)
Lemma flush_pending_avail : forall s, 0 <= cs_avail_out (ds_strm s) -> 0 <= ds_pending s -> ds_pending s + 2 < 2 ^ 32 ->
  cs_avail_in (ds_strm (flush_pending s)) = cs_avail_in (ds_strm s)
  /\ cs_avail_out (ds_strm (flush_pending s)) <= cs_avail_out (ds_strm s)
  /\ (0 < ds_pending s -> 0 < cs_avail_out (ds_strm s) -> cs_avail_out (ds_strm (flush_pending s)) < cs_avail_out (ds_strm s)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflProgress ()) [] "#%HZp%1p%2p%3p%4p%5p'2g0000S10g001_S11g002;S12g002YS13g004ES14f0O1O1S15O2Q11Q!sG$5lS16f1O1O2g007VS17g0082S18Q16f2O1g008OS19g008mS1:g009RS1;!sr%<!s^$:7Q1<Q19Q1:!s%1!sL$!s$'S1=O2S1>!sY%Tf3f2f1f0O4g00<KS1?f3O1Q!u>$=lS1@Q13Q14f4O1O1Q16!u5$2g00>IS1Ag00>gS1BQ1A!s%$Bg00?AS1CQ1Cg00@hS1Dg00ACS1E!sz%A]S1Ff7!uH$CGS1Gg00E6S1Hg00FaS1If3f0!t/$HIS1JQ16f3O1f2O2S1KO2f1O2O3Q1DQ1Eg00HfS1Lg00JCS1Mf0O1Q1MQ14f7!ub$!sN&Q!tv$KkS1N!sI%N!sI:MUS1O!sI%O!sI7Q13!sD%J!v3&!sG$S1Pf2!td,!sq%O@S1Q!s1%PaS1R!vU%S1SQ18Q!s@$Q1R!si-TO2!sk-D!y0%f2!y:$f2!u|&O!s6$Dg00RKS1U!tf-KQ12O3S1V!s7%f1!s6&WO2Q!sO$g00ReS1XQ1VO1!s_+f2Q1PO3!s[,8g00S>S1Yf7!w;%O3!tC&!sW,!t#$Z!sZ,!sR$!sN%O2Q1XQ1ZO1!we%TlS1[Q1AO1Q1Rf1!xc$ULS1\!v8%UkS1]!s1%WNS1^f4O!sv$8O1f3O4!v@&8!v@%_O3O3pB1000!t9%!s$,i202stpB0120O2i212po!s4$1O2i223lenpB2122i232s'!s2$3Q!zt-Q!zo$!u\'0Q1Ff6O1Q1GQ1HQ1IQ1?f6O1f0O2!xj$6!s7&O1S1`Q!|1+!s8&aQ1`O2S1bO2S1c!zq1Q1LQ!zg06!yy4!zb/!sD5!z]/6!z]>aQ1b!zR0Q!z95!sf%2!sP/!z7&!s9$!s1$b!uC$!xp&!z0/c!xw&dQ!y{,!xk$d!yv-!sf$a!yw0Q1Y!vz%b!ys4!sT$!s{$e!yt/6!yt2e!yt$Q!yo1Q!yj$Q!ye$Q1^Q1?!|h%!z]&!wk$P!x$&!~5%2O4Q1T!yk=!ye'!y_%!wI/Q14Q1Ff5!x]%f!wV+5!wV-1!y&$!sB$3!sB,2Q17!v}$6!s7$!s5+a!s1&3!t%&!tp%1Q1PO2!tl%!tr,f0!zr<8!zr28!zr3!|Y&g!zr,!s8&hQ1gO2S1iO2S1j!zrB8!zr@8!zr@8!zr>hQ1i!zr>_O2!sG/!zi+i!zi&i!u:$!zi6j!yl&k!zi3k!zi0iQ1h!zi4!vq$i!zi6i!s{&l!zi/8!zi2l!ziJ9!zi'9!zi&!wb$!s<$S1m!x'&!s5&nO2S1o!#5t'!s<&p!{/E!yJ99!yJ29!yJ-nQ1oO2S1q!#:;/!y#59!y#@9!y#@!u6&r!y&:m!tQ$!y&<pO2!sG/!y&+o!y&&oQ1n!y&8q!x,&sQ1Z!y&0s!y&0oQ1m!y&+2!y&&!vQ$o!y&6o!s{&t!sW,!sT$!y&0t!y&J:!y&':!y&/!s<$S1u!y&&!s5$!#4y$R!sE+!xyC!wP/!#3w%!wL&vO1Q!wQ+!#4i$!s9$mO!#4h,9!#4h-uO!#4h0!#EA%!t|&!#Eu%w!#4t8!zG1;!zG2;!#4k2!ss&x!v'$wQ1xO2S1yO2S1zO2f4!z^>;!z^@;!z^@!sD5!z[,wQ1y!#<SB!sf%2!sP/!zd+y!zd&y!uC$!zd6z!yg&{!yg&4!s6$!zn0{!zn0yQ1w!zn+4!zn&!vx$y!zn6y!t,&|!sW,!sT$!zn0|!znJ<!zn'<!zn/!s<$S1}!x2&!s5&~O2S20!zt+!s<%2!zw>!y@0<!y@2<O1f1!y@&~Q20O2S22O2f5!y%41!y%+<!y%61!y%+!sD5O!sD%O!sD93!sD%JQ1}!tN$!sC0!x{&!#OE$!y5,21O2!sS/!y+'!#7Q$1Q20Q1~!y+72!#HR%2!xV'5!y+423!y+/20Q1}O!sT-8!wm'!tM%!y+120!t,&4!sW,!sT$!y+/24!y+42!y+8=!y+'=!y+/!s<$S25!y+&!s5$!#4t,!s6%!x{:!w[/!#3{%!su&6!wh+=!wh-1Q13Q!sB$25O!#4u,=!#4u-!td$>!sm%7O!#5%0?O!#5%-!s4$S28!#5%8!za'>!za2>O1f3O!#4{,!t:&9Q1@Q27Q29!uS%f7!zr44!zr+?!zr64!zr+!sD5O!sD%O!sD93!sD%JQ28!tS$8!th&!uW&:O2S2;!{1:4!{11!w|%!t1%2Q!s\-!{:+;!{:&;Q2:!{:71JQ2:!sM&!z;$<!z;&8!{B5<!{B0;Q28!{B+8!{B&?O1!tU&!{B2;!t,&=!sW,!sT$!{B0=!{B45!{B8@!{B'@!{B/!s<$S2>!vm&!s5&?O2S2@!{H+!s<&A!{KC!xp$5!xp+@!xp65!xp+!sD5O!sD%O!sD93!sD%JQ2>Q2@!xY:5!#4d1AO2!sS/!xP+@!xP&@Q2?!xP;?!sM&!wI$B!wI&9!xP5B!xP0@Q2>!xP+9!xP&@O1!tU&!xP2@!t,&C!sW,!sT$!xP0C!xP46!xP8A!xP'A!xP/!s<$S2D!xP&!s5$!#4l,!s6%!xG8!wa/!#3d%!ss&E!wn+AO!#4j2EO1Q2DO!#4j,A!#4j3B!}3&!#4g-CO!#4g-!s4$S2F!#4g;!z&$7!z&+B!z&68!z&+C!z&68!u:+!sD53!sD%JQ2FQ1@!s+$!v[$!td&GO2S2H!zA:8!#3t6!t1%2Q!s\-!zJ+H!zJ&HQ2G!zJ;G!sM&!yC$I!yC&<!zJ5I!zJ0HQ2F!zJ+<!zJ&CO1!tU&!zJ2H!t,&J!sW,!sT$!zJ0J!zJ49!zJ8D!zJ'D!zJ/!s<$S2K!vm&!s5&LO2S2M!zP+!s<&N!zSDN!tJ%N!s[+!xP29!xP+!sD53!sD%JQ2KQ2M!x9:9!#3T1NO2!sS/!x0+M!x0&MQ2L!x0;L!sM&!w%$O!w%&=!x05O!x00MQ2K!x0+=!x0&DO1!tU&!x02M!t,&P!sW,!sT$!x00P!x04:!x08E!x0'E!x0/!s<$S2Q!x0&!s5$!#3T,!s6%!x#6!w_/!~O&!sq&R!wl+EO!#3R2RO1Q2QO!#3R,E!#3R3FO!#3R4GO!#3R-!s4$S2S!#3R;!yb$;!yb+F!yb6<!tt+G!yb6<!yb&SQ1@!s+$!v;$!tF&TO2S2U!yy:<!#346!t1%2Q!s\-!z&+U!z&&UQ2T!z&;T!sM&!x{$!#k'&@!z&5!#j{-!sx$S!z&+@!z&&GO1!tU&!z&2U!t,&W!sW,!sT$!z&0W!z&4=!z&8H!z&'H!z&/!s<$S2X!vm&!s5&YO2S2Z!z0+!s<&[!z3C!tH%O!sY+!x02=!x0&XQ2Z!wq:=!~l2[O2!sS/!wh+Z!wh&ZQ2Y!wh;Y!sM&!va$\!va&A!wh5\!wh0ZQ2X!wh+A!wh&HO1!tU&!wh2Z!t,&]!sW,!sT$!wh0]!wh4>!wh8I!wh'I!wh/!s<$S2^!wh&!s5$!~l-!s6%!w_4!w]/!}g&!so&_!wj+IO!~j3_O1Q2^O!~j-I!~j4JO!~j5KO!~j/!s4$S2`!~j?Of?!tV+J!yB6@!yB&`!~L$`!us&!t$&aO2S2b!yY:@!~L7!to%2Q2!#o?42!#o?%2bQ2a!yb;a!sM&!x[$c!x[&D!yb5c!yb0bQ2`!yb+D!yb&KO1!tU&!yb2!#oQ%2d!sW,!sT$!yb0d!yb4A!yb8L!yb'L!yb/!s<$S2e!vm&!s5&fO2S2g!yh+!s<&h!yk@3!tF%JQ2eQ2g!wQ:A!~+2hO2!sS/!wH+g!wH&gQ2f!wH;f!sM&!vA$i!vA&E!wH5i!wH0gQ2e!wH+E!wH&LO1!tU&!wH2g!t,&j!sW,!sT$!wH0j!wH4B!wH8M!wH'M!wH/!s<$S2k!wH&!s5$!~+-!s6%!w?2!v#-!~&'!sm&l!|R+MO!~&3lO1Q2kO!~&-M!~&4N!sm%!#fK&!~,'OO!~,/!s4$S2n!~,?3fC!x}&m!}g$!#n`&N!uV&!y69D!}a7!tK%2!sm$n!sm&!tQ&oO2S2p!yV5p!yV&pQ2o!yV;o!sM&!xO$q!xO&H!yV5q!yV0pQ2n!yV+H!yV&OO1!ss$!yV4p!t,&r!sW,!sT$!yV0r!yV4E!yV8P!yV'P!yV/!s<$S2s!v7&!s5&tO2S2u!y\+!s<&v!y_>!wI'E!}Y2vO2Q2u!w%5u!w%&uQ2t!w%;t!sM&!uz$w!uz&I!w%5w!w%0uQ2s!w%+I!w%&PO1!tU&!w%2u!t,&x!sW,!sT$!w%0x!w%4F!w%8Q!w%'Q!w%/!s<$S2y!w%&QO!}Y1!s6%!vx0!u}-!}W'!sk&z!}W+!s]&!vq'3Q!sB$2yO!}W-Q!}W4R!sm%{O!}W1SO!}W/!s4$S2|!}W?!x^'G!}%7R!}%-{!um&!s:&!xx41@Q2|!sJ&!tG&}O2S2~!y7&~Q2}!y7;}Q!sM%2O3S3!ti&fL!y7430!y70~Q2|!y7+L!y7&SO1!ss$!y74~!t,&1!sW,!sT$!y7/31!y74I!y78T!y7'T!y7/!s<$S32!u|&!s5&3O2S34!y=+T!y=:!vf'34!vO%34Q33!vO:33!sM&!uH$5!uH&M!vO55!vO/34Q32!vO+M!vO&TO1!ss$!vO33!#sH$S36!sW,!sT$!vO06!vO4J!vO8U!vO'U!vO/!s<$S37!vO&UO!|`1U!vI3!|^6!si&!#\?+!s[&!|^,!sB$3!#kq&!|^$U!|^4V!sm%9O!|^1WO!|^/!s4$S3:!|^9!{o-39!uH&!s}&;O2S3<!xF&<Q3;!xF:!s[%!t5&=!sp$:Q3=O2S3>!x]+?!wV&P!x]5?!x]0>Q3:!x]+P!x]&WO1Q3>!x]6>!t,&@!sW,!sT$!x]0@!x]4M!x]8X!x]'X!x]/!s<&6!sH+S3A!x]-X!x]3g00Y<!si%!v{%6!s3$3A!vh&!#ND$!s;%1<!tu%g00[3S3BQ10!#pe/YO1fNO!#pe,Y!tO%C!tm,!s8&DQ3CO2S3EO2S3FO2fRO2S3G!sw$!z=0f0!uF%!s2$Z!sc%H!z8,5!s}&!s@&I!z?/ZO1O2S3J!zB0[!sO%KO2S3L!zE+f2!z@-\!sI%M!z@5i241dpB0124Q3B!tr,!uK&N!s8$!u5&f0Q!tw/3fOO1Q!to$3JQ!tI'fQO1Q!t8951z!t8$5!t8'JQ3DQ!vO%O!t7/Q3H!t8-f0!t31f2!t-8!t%%g00[QS3!#_4%Q3NQ3N!u%+3OQ3DO2S3Q!vq,Y!vq%R!s8&3IO2S3S!s4$JQ3K!|[$!#d&&!w0&TO2S3UO2Q3K!tU1S3V!y`%lS3W!tM%O2Q3PQ3QQ3Vg00\FS3XQ!yA&!}7'7!s7,!u&%EQ3D!}X%!u+%C!u+$!sD-C!}<'@Q3I!tj&!yE$O2!$F&$\hQ1<Q1!~`$Y!ub'!#3O%12!s?$!s<'>!u93Z!sK'<O2S3[g00]PS3\g00]l!s|%f1O3pB0000i262Ha!w@$6S3]Q3[Q3\!sf'!t$/!sF$^p-!$>X$Ag00^PS3_g00_0S3`O1Q1[Q3`O1g00_\S3a!sK%`:S3bQ1Af2O2S3cf1g00`XS3dQ1AO1O4g00a6S3e!s5$g00aTS3fg00b8S3g!s;'bcS3hg00cBS3iQ3ig00cbS3jg00dBS3kQ!sQ&Q3hQ!sG$Q!sB%fS3l!sB:eJS3m!tq%f5!uI$!to$ng00fXS3og00g?S3p!sA$!$R=%2S3q!u$$gbS3rO7g00hBS3s!t17f4O6!sH%fS3tQ3iO1Q!t[9Q!tV'iH!y4$!tA%;O2S3uQ3qO3S3vQ3oQ3uO4Q3rO7O8g00i!uk-jO2S3wg00jMf0f2Q3Wg00k?S3xg00k_S3y!z:%!s6$l?f0f2O2Q3yO3dg00lk!uu%f1O3O4S3zi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!yZ$:i2;4__x!~&%;i2<4__p!sB%<!yS+!#;y'f1O!$Q7&Q1Jf1f2!$DE$!z4-:!s+$;!s+$<f0Q11f3!|?&^!|?%f3!#5z%!s6$f7O4i2=7__arith!tr$=i2>7__sat34!s7$>i2?!s7&5!s7$?i2@3z33!s3$@i2A3H!s3&AQ3RQ3SQ3XQ3KQ3T!~T0!s7'!~6%UQ3K!~T/TQ3K!sD0T!~T-M!u;&\!~T+Q3YQ3ZQ3]Q!|v$!s%%!vO'!}&&mJS3{Q3`g00mjS3|g00nVS3}!sD%o?!s-&h!s-$10I!zw&g010gS3~!s=%1PS40Q!s%'g011oS41O1O1S42O1S4!$U]$3S44Q!t%$Q!s`$Q4!yM$!s7/0Q!s^$2!s6'1O2S45O3O3O3g012NS46O2Q!u%$Q3|!sc&!s}33O2Q!s\%Q!sU%_Q3`!#>O$!#3[&Q3a!sW$cf!s1+!#3H$f3Q!#3f$4O2O4O4Q!#3Q%Q3f!~X913:!}<9!#3L7Q!~<:6O6!~,@Q3qg013^S47!}o-7!t4R7!t4EQ47!#39$g014ES48Q48!$_s&2S49!tI+O7Q!#46'!v98!t8Bng014jS4:!uF,!swbQ4:!#5D%!u%'2S4;!t&Kk!tAU4;Q3oQ!v2+!w<;8O6!tN/!u;@vQ!v//O8!s$%Q3wQ3z!#6>$!#62$!#6%$!#5y$!#5q&B4__x3!s4$Bi2C4__x4!s4$C!#6,$i2D4__p!#6I$Di2E4__p!sV%E!~~8!#4G$f!$<B&1f0!#4<%f!#P7&1f3!#41&7!#6}%!s0&4!#4e&f5f6O2f!#L~&Jf4f5!$Fy$!#?K-!s+2!#7M0B!s+$C!#7Y$!s+$D!s+$Ef0!#IC$Q1?f`!#3v$!$%V$6f`!#I@'Q11Q4<!#7y%!sL&!#@|%4=Q4<O2!sE$!sY$f3Q4=f4f5f6f7O;!#8;$!#80$!#7}$!#7v$!#7o$!#@s$i2F2Hp!s2$FO4O4Q13fNO1f:O6Q1O!s1$>O6!#Ig1g015QS4>g017@S4?Q4>Q!s++!#Jq&!#Lp%!s2$g018iS4@!sC-Y!s2,3Cg01:\S4A!sW/<CS4B!s7/=lS4C!s7/?VS4D!s7/A?S4E!s7/BlS4F!s7/DUS4G!s7/F>S4H!s7/GgS4I!s7/IPS4J!s7/K>S4K!s7/LeS4L!s7/NLS4M!s7/P4S4N!s7/Q`S4O!s7/SLS4P!s7/U8S4Q!s7/VeS4R!s7/XSS4S!s7/ZBS4T!s7/[oS4U!s7/]aS4V!s7/_LS4W!s7/a:S4X!s7/bfS4Y!s7/dTS4Z!s7/fGS4[!s7/h8S4\!s7/i`S4]!s7/kKS4!y40m8S4_!s7/neS4`!s7-20TS4a!s7/2CS4b!s7/42S4c!s7/5aS4d!s7/7NS4e!s7/9;S4f!s7/:hS4g!s7/<US4h!s7/>CS4i!s7/?nS4j!s7/AUS4k!s7/C@S4l!s7/DkS4m!s7/FSS4n!s7/HAS4o!s7/IlS4p!s7/KVS4q!s7/M@S4r!s7/NmS4s!s7/PWS4t!s7/R@S4u!s7/SiS4v!s7/UTS4w!s7/WAS4x!s7/XlS4y!s7/ZYS4z!s7/\DS4{!s7/]oS4|!s7+fNOrS4}!#37$!s-$4@!s-%1Y!s-%3FQ4A!sA&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&!uA&4Z!s-&[!s-&\!s-&]!s-&!uy'_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&g!s-&h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&s!s-&t!s-&u!s-&v!s-&w!s-&x!s-&y!s-&z!s-&{!s-&|!s-%14!s-$OrS4~!xx&~O!xx%~O1fRQ16!s8&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&!ux'_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&g!s-&h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&s!s-&t!s-&u!s-&v!s-&w!s-&x!s-&y!s-&z!s-&{!s-&|!s-%14!s-$OrO1S50O1!#^+-13Q!s9%DO2!#Q=%!#hr'!#?h-!#?n'[O!#?n+!s2%!#?i$!s>&Y!s2,3TQ!#?d$!sM&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2-H!s2-I!s2-J!s2-K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!s2-R!s2-S!s2-T!s2-U!s2-V!s2-W!s2-X!s2-!vM-!#>?$!s2&[!s2-\!s2-]!s2-!wI/_!s2-`!s2-a!s2-b!s2-c!s2-d!s2-e!s2-f!s2-g!s2-h!s2-i!s2-j!s2-k!s2-l!s2-m!s2-n!s2-o!s2-p!s2-q!s2-r!s2-s!s2-t!s2-u!s2-v!s2-w!s2-x!s2-y!s2-z!s2-{!s2-|!s2+fPOrS51!{f%!s-$4@!s-%1Y!s-&JQ3TQ3UO2S52Q4A!sL&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&!uL&4Z!s-&[!s-&\!s-&]!s-&!v+'_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&g!s-&h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&s!s-&t!s-&u!s-&v!s-&w!s-&x!s-&y!s-&z!s-&{!s-&|!s-%14!s-$OrS53!y'&3O!y'%3O1fTQ16!s8&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&!ux'_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&g!s-&h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&s!s-&t!s-&u!s-&v!s-&w!s-&x!s-&y!s-&z!s-&{!s-&|!s-%14!s-$OrO1O1!#rP3O2O2e!#UE1Q3GO1S54!#<|44!#<|9!#yg-[O1fPO2Q52O2fTO2!tE?FfYO1fJO6i2G2BLpB212Gi2H3_H!#[>$Hi2I4Hlen!s4$If1f0O2n20110!s#$12!s/&i2J1H!sK$Ji2K3_H!#k;$K!sX=!sS'L3Ea!%:%$L!sSEM3Eai!s3$M!sSEN3_H!s3%N!sSEO2_!u6%O!sREP1E!s1$P!sQC!s+$0!sL%i2Q1x!sQ112Q!sQ11!sw7!sL%i2R2SH!wh$Ri2S3P3!wh%Si2T2P!sk%Ti2U2A!s2%Ui2V1s!s1$Vo").
Qed.

Section StoredP.
  Variable c0 : cstrm.
Variable s0 : deflate_state.
Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Notation SI := (RefDeflSafeL0.SI c0 s0).

  (* [comment removed for export] *)
  Lemma trip_prog : forall t mb, SI t -> sb_broke t flush mb = false ->
    let t' := st_trip t flush in
    SI t' /\ cs_avail_in (ds_strm t') <= cs_avail_in (ds_strm t) /\ cs_avail_out (ds_strm t') < cs_avail_out (ds_strm t).
  Proof.
    intros t mb HS Hb t'. subst t'. pose proof HS as (HDC & HK & Hm & Hst & Ho & Hp).
    pose proof (SI_facts c0 s0 HC0 t HS) as (D & X & V & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & Hins & Hinsw & Hhw).
    unfold sb_broke in Hb. apply Bool.orb_false_iff in Hb. destruct Hb as [Hb _]. apply Z.ltb_ge in Hb.
    pose proof (sb_len_range t ltac:(clear - Hai; lia) Hb) as (Rl1 & Rl2 & Rl3).
    pose proof (sb_len1_eq t ltac:(clear - Hai; lia)) as (_ & _ & Rl4).
    pose proof (sb_hdr_eq t ltac:(clear - Hbv; lia)) as [Ehdr Hh5].
    assert (Eleft : sb_left t = ds_strstart t - ds_block_start t) by (unfold sb_left; apply wrap32_id; clear - Hbs Hstr Sw; lia).
    unfold st_trip.
    pose proof (emit_stage c0 s0 flush HC0 t HS Hb) as E. cbv zeta in E. destruct E as (HS3 & ESF3 & ELZ3 & Ebs3 & Eao3 & Eai3 & Eni3 & Ein3).
    pose proof (LZS_fields _ _ ELZ3) as (Ew3 & Estr3 & _).
    set (t3 := st_emit1 t flush) in *. clearbody t3.
    unfold st_copy. rewrite Eleft in Rl4 |- *.
    destruct (Z.eqb_spec (ds_strstart t - ds_block_start t) 0) as [L0|L0]; cbn [negb fst snd].
    - destruct (Z.eq_dec (sb_len t) 0) as [N0|N0].
      + rewrite N0. unfold st_rdo. cbn [negb Z.eqb]. split; [exact HS3|]. rewrite Eai3, Eao3, Ehdr. clear - Hh5. lia.
      + pose proof (rdo_stage c0 s0 HC0 t3 (sb_len t) HS3 ltac:(rewrite Eai3; clear - Rl1 Rl3 Rl4 L0 N0; lia) ltac:(rewrite Eao3; exact Rl2)) as R. cbv zeta in R.
        destruct R as (HS5 & _ & _ & _ & Eao5 & Eai5 & _).
        split; [exact HS5|]. rewrite Eai5, Eao5, Eai3, Eao3, Ehdr. clear - Rl1 Hh5. lia.
    - set (l := lc_len (ds_strstart t - ds_block_start t) (sb_len t)).
      assert (Hl : 0 <= l <= sb_len t /\ l <= ds_strstart t - ds_block_start t /\ sb_len t - l <= cs_avail_in (ds_strm t)).
      { subst l. unfold lc_len. destruct (Z.ltb_spec (sb_len t) (ds_strstart t - ds_block_start t)) as [l0|l0]; clear - l0 Rl1 Rl3 Rl4 Hbs Hai; lia. }
      pose proof (lcopy_stage c0 s0 HC0 t3 l HS3 ltac:(clear - Hl; lia) ltac:(rewrite Ebs3, Estr3; clear - Hl; lia) ltac:(rewrite Eao3; clear - Hl Rl2; lia)) as C. cbv zeta in C.
      destruct C as (HS4 & _ & _ & _ & Eao4 & Eai4 & _).
      set (t4 := st_lcopy t3 l) in *. clearbody t4.
      destruct (Z.eq_dec (sb_len t - l) 0) as [N0|N0].
      + rewrite N0. unfold st_rdo. cbn [negb Z.eqb]. split; [exact HS4|]. rewrite Eai4, Eao4, Eai3, Eao3, Ehdr. clear - Hh5 Hl. lia.
      + pose proof (rdo_stage c0 s0 HC0 t4 (sb_len t - l) HS4 ltac:(rewrite Eai4, Eai3; clear - Hl N0; lia) ltac:(rewrite Eao4, Eao3; clear - Hl Rl2; lia)) as R. cbv zeta in R.
        destruct R as (HS5 & _ & _ & _ & Eao5 & Eai5 & _).
        split; [exact HS5|]. rewrite Eai5, Eao5, Eai4, Eao4, Eai3, Eao3, Ehdr. clear - Hl Hh5 Rl1. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma loop_prog : forall fuel t mb, SI t ->
    let r := deflate_stored_loop fuel t flush mb in
    SI (fst r) /\ cs_avail_in (ds_strm (fst r)) <= cs_avail_in (ds_strm t) /\ cs_avail_out (ds_strm (fst r)) <= cs_avail_out (ds_strm t).
  Proof.
    induction fuel as [|f IH]; intros t mb HS r; subst r.
    - cbn [deflate_stored_loop fst]. split; [exact HS | lia].
    - rewrite sloop_S'. destruct (sb_broke t flush mb) eqn:Hb; [cbn [fst]; split; [exact HS | lia]|].
      pose proof (trip_prog t mb HS Hb) as T. cbv zeta in T. destruct T as (HS1 & Hai1 & Hao1).
      destruct (sb_lastv t flush =? 0).
      + pose proof (IH (st_trip t flush) mb HS1) as T. cbv zeta in T. destruct T as (HS2 & Hai2 & Hao2). split; [exact HS2 | lia].
      + cbn [fst]. split; [exact HS1 | lia].
  Qed.

  (* [comment removed for export] *)
  Lemma loop_last : forall fuel t mb, flush <> Z_FINISH -> snd (deflate_stored_loop fuel t flush mb) = 0.
  Proof.
    induction fuel as [|f IH]; intros t mb Hnf.
    - reflexivity.
    - rewrite sloop_S'. destruct (sb_broke t flush mb); [reflexivity|].
      rewrite (sb_lastv_nf t flush Hnf). cbn [Z.eqb]. apply IH. exact Hnf.
  Qed.

  (* [comment removed for export] *)
  Lemma loop_facts : forall f t mb, SI t ->
    let r := deflate_stored_loop (S f) t flush mb in
    SI (fst r) /\ cs_avail_in (ds_strm (fst r)) <= cs_avail_in (ds_strm t)
    /\ (cs_avail_out (ds_strm (fst r)) < cs_avail_out (ds_strm t) \/ (fst r = t /\ snd r = 0))
    /\ (snd r <> 0 -> flush = Z_FINISH).
  Proof.
    intros f t mb HS r. subst r. rewrite sloop_S'.
    destruct (sb_broke t flush mb) eqn:Hb.
    - cbn [fst snd]. split; [exact HS|]. split; [lia|]. split; [right; split; reflexivity|]. intros X. exfalso. exact (X eq_refl).
    - pose proof (trip_prog t mb HS Hb) as T. cbv zeta in T. destruct T as (HS1 & Hai1 & Hao1).
      destruct (Z.eqb_spec (sb_lastv t flush) 0) as [El|El].
      + pose proof (loop_prog f (st_trip t flush) mb HS1) as T. cbv zeta in T. destruct T as (HS2 & Hai2 & Hao2).
        split; [exact HS2|]. split; [lia|]. split; [left; lia|].
        intros Hl. destruct (Z.eq_dec flush Z_FINISH) as [F|F]; [exact F|]. exfalso. apply Hl. apply loop_last. exact F.
      + cbn [fst snd]. split; [exact HS1|]. split; [lia|]. split; [left; lia|].
        intros _. destruct (Z.eq_dec flush Z_FINISH) as [F|F]; [exact F|]. exfalso. apply El. apply sb_lastv_nf. exact F.
  Qed.

  (* [comment removed for export] *)
  Lemma slide3_bs : forall t have,
    let r := st_slide3 t have in
    (fst r = t /\ snd r = have /\ ((have <? cs_avail_in (ds_strm t)) && (ds_w_size t <=? ds_block_start t)) = false)
    \/ (ds_block_start (fst r) = ds_block_start t - ds_w_size t /\ ((have <? cs_avail_in (ds_strm t)) && (ds_w_size t <=? ds_block_start t)) = true).
  Proof.
    intros t have r. subst r. unfold st_slide3.
    destruct ((have <? cs_avail_in (ds_strm t)) && (ds_w_size t <=? ds_block_start t)) eqn:C.
    - right. split; [| reflexivity]. cbv zeta. cbn [fst]. dsred.
      destruct (ds_matches t <? 2); dsred; destruct (ds_strstart t - ds_w_size t <? ds_insert t); dsred; reflexivity.
    - left. cbn [fst snd]. repeat split; reflexivity.
  Qed.

  (* [comment removed for export] *)
  Lemma final_prog : forall t, SI t ->
    let r := st_final t flush in
    cs_avail_in (ds_strm (fst r)) = cs_avail_in (ds_strm t)
    /\ cs_avail_out (ds_strm (fst r)) <= cs_avail_out (ds_strm t)
    /\ ((t_mb t <= ds_strstart t - ds_block_start t \/ (flush = Z_FINISH /\ cs_avail_in (ds_strm t) = 0)) ->
        0 < cs_avail_out (ds_strm t) -> cs_avail_out (ds_strm (fst r)) < cs_avail_out (ds_strm t))
    /\ (snd r = finish_started \/ snd r = need_more).
  Proof.
    intros t HS r. subst r. pose proof HS as (HDC & HK & Hm & Hst & Ho & Hp).
    pose proof (SI_facts c0 s0 HC0 t HS) as (D & X & V & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & Hins & Hinsw & Hhw).
    unfold st_final. cbv zeta.
    assert (Hleft : wrap32 (ds_strstart t - ds_block_start t) = ds_strstart t - ds_block_start t) by (apply wrap32_id; clear - Hbs Hstr Sw; lia).
    rewrite Hleft.
    pose proof (t_have_eq t ltac:(clear - Hbv; lia) ltac:(rewrite Epbs; clear - Sl; lia)) as (Eh & Rh & Rhdr).
    assert (Hmb : t_mb t <= t_have t /\ t_mb t <= ds_w_size t) by (unfold t_mb; split; [apply MIN_le_l | apply MIN_le_r]).
    match goal with |- context [if ?c then _ else (t, need_more)] => destruct c eqn:Hcond end.
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [lia|]. split; [| right; reflexivity].
        intros HC Hao0. exfalso. apply orb_false_iff in Hcond as [C1 C2]. apply Z.leb_gt in C1.
        destruct HC as [HC|[HF0 Hai0]]; [clear - HC C1; lia|].
        rewrite HF0, Hai0 in C2.
        replace (Z_FINISH =? Z_FINISH) with true in C2 by reflexivity.
        replace (negb (Z_FINISH =? Z_NO_FLUSH)) with true in C2 by reflexivity.
        rewrite orb_true_r in C2. change (0 =? 0) with true in C2. cbn [andb] in C2.
        apply Z.leb_gt in C2. clear - C1 C2 Hmb. lia. }
    set (len := MIN (ds_strstart t - ds_block_start t) (t_have t)).
    assert (Hlen : 0 <= len <= t_have t) by (subst len; split; [apply MIN_nonneg; [clear - Hbs; lia | clear - Rh; lia] | apply MIN_le_r]).
    set (last := if (flush =? Z_FINISH) && (cs_avail_in (ds_strm t) =? 0) && (len =? ds_strstart t - ds_block_start t) then 1 else 0). clearbody last.
    pose proof (k_tr_stored_block ds_strm true true keeps_strm eq_refl t (Some (ds_block_start t)) len last) as Est1.
    pose proof (tr_stored_block_pending t (Some (ds_block_start t)) len last) as Ep1.
    pose proof (bi_windup_pending_mono (send_bits t (Z.shiftl STORED_BLOCK 1 + last) 3)) as B1.
    pose proof (send_bits_pending_mono t (Z.shiftl STORED_BLOCK 1 + last) 3) as B2.
    set (X1 := tr_stored_block t (Some (ds_block_start t)) len last) in *. clearbody X1.
    set (X2 := set_block_start X1 (ds_block_start X1 + len)).
    assert (Est2 : ds_strm X2 = ds_strm t) by (subst X2; dsred; exact Est1).
    assert (Ep2 : ds_pending X2 = ds_pending X1) by (subst X2; dsred; reflexivity).
    clearbody X2.
    pose proof (flush_pending_avail X2 ltac:(rewrite Est2; clear - Hao; lia) ltac:(rewrite Ep2, Ep1; clear - B1 B2 Hp Hlen; lia)
                  ltac:(rewrite Ep2, Ep1; clear - B1 B2 Hp Hlen Rh; lia)) as (Fai & Fao & Fdec).
    cbn [fst snd]. rewrite Fai, Est2. split; [reflexivity|]. split; [rewrite <- Est2; exact Fao|].
    split; [| destruct (negb (last =? 0)); [left | right]; reflexivity].
    intros _ Hao0. rewrite <- Est2. apply Fdec; [rewrite Ep2, Ep1; clear - B1 B2 Hp Hlen; lia | rewrite Est2; exact Hao0].
  Qed.
End StoredP.

Lemma deflate_stored_prog : forall c0 s flush, C0OK' c0 -> RefDeflSafeL0.SI c0 s s -> HF flush s -> 0 < cs_avail_out (ds_strm s) ->
  BPOST flush s (deflate_stored s flush).
Proof.
  intros c0 s flush HC0 HS HH Hao0. pose proof (c0'_ok _ HC0) as HC0w.
  pose proof HS as (HDC & _ & Hm & Hst & _ & Hp). pose proof HDC as [[D X] V].
  pose proof (SI_facts c0 s HC0 s HS) as (_ & _ & _ & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & _).
  rewrite deflate_stored_eq. cbv zeta.
  set (mb := wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))). clearbody mb.
  set (fuel := Z.to_nat (cs_avail_out (ds_strm s) + 1)).
  destruct fuel as [|f] eqn:Ef.
  { exfalso. subst fuel. clear - Ef Hao0. lia. }
  clear Ef.
  pose proof (loop_facts c0 s flush HC0 f s mb HS) as LF. cbv zeta in LF. destruct LF as (HSL & HaiL & Hprog & Hlast).
  set (sL := fst (deflate_stored_loop (S f) s flush mb)) in *. clearbody sL.
  set (last := snd (deflate_stored_loop (S f) s flush mb)) in *. clearbody last.
  pose proof (SI_facts c0 s HC0 sL HSL) as (DL & XL & VL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HaiL2 & _).
  assert (Eused : wrap32 (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL)) = cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL))
    by (apply wrap32_id; clear - HaiL Hai HaiL2; lia).
  rewrite Eused.
  pose proof (sv_inlen _ _ V) as Il. pose proof (sv_inlen _ _ VL) as IlL. pose proof (sv_nin _ _ V) as Ni.
  pose proof (wupd_stage c0 s HC0 sL (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL)) HSL ltac:(clear - HaiL Il IlL Ni; lia)) as W. cbv zeta in W.
  destruct W as (HSW & EstrmW & HbsW).
  set (sW := st_wupd sL (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL))) in *. clearbody sW.
  pose proof (hw_stage c0 s HC0 sW HSW) as (HS2 & Estrm2 & Estr2 & Ebs2 & Ewsz2 & Ews2 & _).
  set (s2 := hw_st sW) in *. clearbody s2.
  pose proof (SI_facts c0 s HC0 s2 HS2) as (D2 & X2 & V2 & Sw2 & _ & _ & Hl02 & Hbs2 & _ & _ & Hstr2 & Ewsz2' & _ & _ & _ & _ & _ & Hai2 & _).
  destruct (Z.eqb_spec last 0) as [El|El]; cbn [negb].
  2:{ unfold BPOST; cbn [fst snd]. split; [intros HH'; discriminate HH'|]. split; [intros _; exact (Hlast El)|]. intros [HH'|HH']; discriminate HH'. }
  match goal with |- context [if ?c then (s2, block_done) else _] => destruct c eqn:Hcond end.
  { exfalso. destruct HH as [F|[F _]]; rewrite F in Hcond; cbn in Hcond; discriminate Hcond. }
  clear Hcond.
  assert (Ehave : wrap32 (ds_window_size s2 - ds_strstart s2) = 2 * ds_w_size s2 - ds_strstart s2) by (rewrite Ewsz2'; apply wrap32_id; clear - Hstr2 Hbs2 Sw2; lia).
  rewrite Ehave.
  pose proof (slide3_stage c0 s HC0 s2 _ HS2 eq_refl) as SL3. cbv zeta in SL3. destruct SL3 as (HS3 & Estrm3 & Ehave3 & Ews3).
  pose proof (slide3_bs s2 (2 * ds_w_size s2 - ds_strstart s2)) as SB. cbv zeta in SB.
  destruct (st_slide3 s2 (2 * ds_w_size s2 - ds_strstart s2)) as [s3 have]. cbn [fst snd] in *.
  pose proof (SI_facts c0 s HC0 s3 HS3) as (_ & _ & _ & _ & _ & _ & _ & Hbs3 & _ & _ & Hstr3 & _ & _ & _ & _ & _ & _ & Hai3 & _).
  assert (Hfm : 0 <= fmin have (cs_avail_in (ds_strm s3)) <= cs_avail_in (ds_strm s3) /\ fmin have (cs_avail_in (ds_strm s3)) <= 2 * ds_w_size s3 - ds_strstart s3).
  { unfold fmin. rewrite Ehave3, Ews3. destruct (Z.ltb_spec (cs_avail_in (ds_strm s3)) (2 * ds_w_size s2 - ds_strstart s3)) as [l|l]; clear - l Hai3 Hstr3 Hbs3 Ews3; lia. }
  pose proof (fillw_stage c0 s HC0 s3 (fmin have (cs_avail_in (ds_strm s3))) HS3 (proj1 Hfm) (proj2 Hfm)) as FW. cbv zeta in FW.
  destruct FW as (HS4 & Estr4 & Ebs4 & Ews4 & Eai4 & Eao4 & _).
  set (n := fmin have (cs_avail_in (ds_strm s3))) in *.
  assert (Hn : n = 0 -> cs_avail_in (ds_strm s3) = 0 \/ (have = 0 /\ 0 < cs_avail_in (ds_strm s3))).
  { subst n. unfold fmin. destruct (Z.ltb_spec (cs_avail_in (ds_strm s3)) have) as [l|l]; intros E0; [left; exact E0|].
    destruct (Z.eq_dec (cs_avail_in (ds_strm s3)) 0) as [A|A]; [left; exact A | right; split; [exact E0 | clear - A Hai3; lia]]. }
  clearbody n.
  set (s4 := st_fillw s3 n) in *. clearbody s4.
  pose proof (hw_stage c0 s HC0 s4 HS4) as (HS5 & Estrm5 & Estr5 & Ebs5 & _ & Ews5 & _).
  set (s5 := hw_st s4) in *. clearbody s5.
  pose proof (final_prog c0 s flush HC0 s5 HS5) as FN. cbv zeta in FN. destruct FN as (Eaif & Haof & Hdecf & Hbsf).
  destruct (st_final s5 flush) as [sf bs]. cbn [fst snd] in *.
  unfold BPOST; cbn [fst snd].
  split; [destruct Hbsf as [-> | ->]; intros HH'; discriminate HH'|].
  split; [destruct Hbsf as [-> | ->]; intros HH'; discriminate HH'|].
  intros _.
  assert (Eai5 : cs_avail_in (ds_strm s5) = cs_avail_in (ds_strm sL) - n).
  { rewrite Estrm5, Eai4, Estrm3, Estrm2, EstrmW. reflexivity. }
  assert (Eao5 : cs_avail_out (ds_strm s5) = cs_avail_out (ds_strm sL)).
  { rewrite Estrm5, Eao4, Estrm3, Estrm2, EstrmW. reflexivity. }
  destruct Hprog as [Hlt | [EsL _]].
  - right; right. rewrite <- Eao5 in Hlt. clear - Hlt Haof. lia.
  - subst sL.
    destruct (Z.eq_dec n 0) as [N0|N0].
    2:{ right; left. rewrite Eaif, Eai5. clear - N0 Hfm. lia. }
    right; right.
    assert (Hao5 : 0 < cs_avail_out (ds_strm s5)) by (rewrite Eao5; exact Hao0).
    rewrite <- Eao5. apply Hdecf; [| exact Hao5].
    destruct (Hn N0) as [A0 | [Hv0 Aip]].
    + (* [comment removed for export] *)
      right. destruct HH as [F|[F Aip]]; [| exfalso; rewrite Estrm3, Estrm2, EstrmW in A0; clear - A0 Aip; lia].
      split; [exact F|]. rewrite Eai5, N0. rewrite Estrm3, Estrm2, EstrmW in A0. clear - A0. lia.
    + (* [comment removed for export] *)
      left. rewrite Estr5, Ebs5, Estr4, Ebs4, N0, Z.add_0_r.
      assert (Hmb5 : t_mb s5 <= ds_w_size s5) by (unfold t_mb; apply MIN_le_r).
      rewrite Ews5, Ews4 in Hmb5.
      assert (Hbs3w : ds_block_start s3 <= ds_w_size s3).
      { rewrite Ews3. destruct SB as [(Es3 & Ehv & C) | (Ebs3' & C)].
        - subst s3. apply andb_false_iff in C. destruct C as [C|C].
          + apply Z.ltb_ge in C. exfalso. clear - C Hv0 Aip Ehv. subst have. lia.
          + apply Z.leb_gt in C. clear - C. lia.
        - rewrite Ebs3'. clear - Hbs2 Hstr2. lia. }
      clear - Hmb5 Hbs3w Ehave3 Hv0 Ews3. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Local Notation Hst := stored_bf_spec.
Local Notation Hhf := (huff_bf_spec FB_CALL_ok).
Local Notation Hrl := (rle_bf_spec FB_CALL_ok).
Local Notation Hfa := (fast_bf_spec FB_CALL_ok).
Local Notation Hsl := (slow_bf_spec FB_CALL_ok).

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma strategy_put_byte : forall s b, ds_strategy (put_byte s b) = ds_strategy s. Proof. reflexivity. Qed.
Lemma strategy_putShortMSB : forall s w, ds_strategy (putShortMSB s w) = ds_strategy s.
Proof. intros s w. unfold putShortMSB. rewrite !strategy_put_byte. reflexivity. Qed.
Lemma strstart_putShortMSB : forall s w, ds_strstart (putShortMSB s w) = ds_strstart s. Proof. reflexivity. Qed.
Lemma strategy_set_status : forall s v, ds_strategy (set_status s v) = ds_strategy s. Proof. reflexivity. Qed.
Lemma strategy_set_strm : forall s v, ds_strategy (set_strm s v) = ds_strategy s. Proof. reflexivity. Qed.
Lemma strategy_zhdr_st : forall s, ds_strategy (zhdr_st s) = ds_strategy s.
Proof.
  intros s. unfold zhdr_st. cbv zeta. rewrite !strstart_putShortMSB, strategy_set_status, strategy_set_strm.
  destruct (negb _); rewrite !strategy_putShortMSB; reflexivity.
Qed.
Lemma strategy_gzhdr_st : forall s, ds_strategy (gzhdr_st s) = ds_strategy s.
Proof. intros s. unfold gzhdr_st. cbv zeta. rewrite strategy_set_status, !strategy_put_byte, strategy_set_strm. reflexivity. Qed.
Lemma strategy_flush_pending : forall c0 s, C0OK c0 -> DC c0 s -> ds_strategy (flush_pending s) = ds_strategy s.
Proof.
  intros c0 s HC0 HDC. destruct (DC_flush_pending c0 s HC0 HDC) as (_ & _ & _ & C2 & _).
  pose proof (dx_core2_fields _ _ C2) as (_ & _ & _ & _ & _ & E & _). exact E.
Qed.

(* [comment removed for export] *)
Lemma dmode_strategy0 : forall s, ds_strategy s = 0 -> dmode s = 0 \/ dmode s = 3 \/ dmode s = 4.
Proof.
  intros s Hsg. unfold dmode. rewrite Hsg. change (0 =? Z_HUFFMAN_ONLY) with false. change (0 =? Z_RLE) with false.
  destruct (ds_level s =? 0); [left; reflexivity|]. destruct (ds_level s <=? 3); [right; left | right; right]; reflexivity.
Qed.

(* [comment removed for export] *)
Lemma ao_mono : forall c0 a b, SV c0 a -> SV c0 b -> OUTLE a b -> cs_avail_out (ds_strm b) <= cs_avail_out (ds_strm a).
Proof.
  intros c0 a b Va Vb Ho. pose proof (sv_out _ _ Va) as A. pose proof (sv_out _ _ Vb) as B. pose proof (OUTLE_len _ _ Ho) as L.
  unfold zlen in A, B. lia.
Qed.

Section CoreP.
  Variable c0 : cstrm.
Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  Local Notation ST := (RefDeflSafeI4.ST c0 s0).

  (* [comment removed for export] *)
  Definition HFc (flush : Z) : Prop := flush = Z_FINISH \/ (flush = Z_NO_FLUSH /\ 0 < cs_avail_in c0).

  (* [comment removed for export] *)
  Definition PRG (s : deflate_state) : Prop :=
    0 < cs_avail_out c0
    /\ (cs_avail_out (ds_strm s) = 0 \/ cs_avail_in (ds_strm s) < cs_avail_in c0 \/ cs_avail_out (ds_strm s) < cs_avail_out c0).

  Definition RES (r : deflate_state * Z) : Prop := ST (fst r) /\ (snd r = Z_OK -> PRG (fst r)).

  Lemma ST_aout_le : forall s, ST s -> 0 <= cs_avail_out (ds_strm s) <= cs_avail_out c0.
  Proof.
    intros s [[[D X] V] K]. pose proof (sv_out _ _ V) as A. pose proof (sv_aout _ _ V) as B. pose proof (c0_out _ HC0w) as O0.
    rewrite O0 in A. unfold zlen in A. cbn [length Z.of_nat] in A. pose proof (Zle_0_nat (length (cs_out_rev (ds_strm s)))). lia.
  Qed.

  Lemma RES_noprog : forall s rc, ST s -> rc <> Z_OK -> RES (s, rc).
  Proof. intros s rc HS Hrc. split; [exact HS | intros E; exfalso; exact (Hrc E)]. Qed.
  Lemma RES_err : forall s e, ST s -> e <> Z_OK -> RES (err_return s e).
  Proof. intros s e HS He. split; [exact (ST_err_return c0 s0 s e HS) | cbn [snd err_return]; intros E; exfalso; exact (He E)]. Qed.

  (* [comment removed for export] *)
  Lemma blocks_prog : forall s flush, ST s -> ds_pending s = 0 -> ds_strategy s = 0 -> 0 <= flush <= 5 -> HFc flush ->
    cs_avail_in (ds_strm s) = cs_avail_in c0 -> 0 < cs_avail_out c0 ->
    (ds_status s = FINISH_STATE -> cs_avail_in (ds_strm s) = 0) ->
    let r := deflate_blocks s flush in
    ST (fst r)
    /\ (snd r = Some Z_OK -> PRG (fst r))
    /\ (snd r = None -> ds_pending (fst r) = 0 /\ (flush = Z_FINISH -> ds_status (fst r) = FINISH_STATE) /\ (flush <> Z_FINISH -> PRG (fst r))).
  Proof.
    intros s flush HS Hp Hsg Hfl HH Eai Hao0 Hfin r. subst r. pose proof HS as [H K]. pose proof H as [[D X] V].
    unfold deflate_blocks.
    match goal with |- context [if ?c then _ else (s, None)] => destruct c eqn:Hcond end.
    2:{ cbn [fst snd]. split; [exact HS|]. split; [intros HH'; discriminate HH'|]. intros _. split; [exact Hp|].
        apply orb_false_iff in Hcond as [Hcond C3]. apply orb_false_iff in Hcond as [C1 C2].
        split.
        - intros Hf. apply andb_false_iff in C3. destruct C3 as [C3|C3].
          + exfalso. rewrite Hf in C3. cbn in C3. discriminate C3.
          + destruct (Z.eqb_spec (ds_status s) FINISH_STATE); [assumption | discriminate C3].
        - intros Hnf. exfalso. destruct HH as [F|[F Hai]]; [exact (Hnf F)|].
          destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A|A]; [| discriminate C1]. rewrite Eai in A. clear - A Hai. lia. }
    assert (Hst0 : ds_status s <> FINISH_STATE).
    { intros Ef. rewrite (Hfin Ef), (dx_fin _ X Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    assert (HHs : HF flush s) by (destruct HH as [F|[F Hai]]; [left; exact F | right; split; [exact F | rewrite Eai; exact Hai]]).
    destruct (bf_call _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s0 HC0 s flush HS Hp Hst0 Hfl) as [_ HPOST].
    assert (PRE : BFPRE c0 s flush) by (split; [exact HC0|]; split; [exact H|]; split; [exact Hp|]; split; [exact Hst0 | exact Hfl]).
    assert (HB : 0 < cs_avail_out (ds_strm s) -> BPOST flush s (run_compress_func s flush)).
    { intros Hao. rewrite run_compress_func_dmode.
      destruct (dmode_strategy0 s Hsg) as [Em|[Em|Em]]; rewrite Em.
      - apply (deflate_stored_prog c0 s flush HC0); [| exact HHs | exact Hao].
        split; [exact H|]. split; [reflexivity|]. split; [exact Em|]. split; [exact Hst0|]. split; [apply OUTLE_refl | exact Hp].
      - apply (deflate_fast_prog c0 s flush HC0); [| exact HHs].
        split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Em|]. split; [exact Hst0 | apply OUTLE_refl].
      - apply (deflate_slow_prog c0 s flush HC0); [| exact HHs].
        split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Em|]. split; [exact Hst0 | apply OUTLE_refl]. }
    destruct (run_compress_func s flush) as [s1 bst]. cbv beta iota zeta.
    unfold BFPOST in HPOST. cbn [fst snd] in HPOST. destruct HPOST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof H1 as [[D1 X1] V1].
    pose proof (ao_mono c0 s s1 V V1 O1) as AO1. pose proof (ST_aout_le s HS) as AOs. pose proof (ST_aout_le s1 HS1) as AOs1.
    unfold BPOST in HB. cbn [fst snd] in HB.
    set (s2 := if block_state_eqb bst finish_started || block_state_eqb bst finish_done then set_status s1 FINISH_STATE else s1) in *.
    assert (HS2 : ST s2 /\ ds_pending s2 = ds_pending s1 /\ ds_strm s2 = ds_strm s1
                  /\ (block_state_eqb bst finish_started || block_state_eqb bst finish_done = true -> ds_status s2 = FINISH_STATE)
                  /\ (block_state_eqb bst finish_started || block_state_eqb bst finish_done = false -> s2 = s1)).
    { subst s2. destruct (block_state_eqb bst finish_started || block_state_eqb bst finish_done) eqn:Eb.
      - assert (Hl : ds_lookahead s1 = 0).
        { apply Pfin. destruct bst; cbn in Eb; try discriminate Eb; [left | right]; reflexivity. }
        destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity) ltac:(intros _; exact Hl)) as (H2 & K2 & S2).
        split; [split; [exact H2 | rewrite K2, K1; exact K]|].
        split; [reflexivity|]. split; [exact S2|]. split; [intros; reflexivity | intros HH'; discriminate HH'].
      - split; [exact HS1|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros HH'; discriminate HH' | intros; reflexivity]. }
    clearbody s2. destruct HS2 as (HS2 & P2 & S2 & Fin2 & NFin2).
    destruct (block_state_eqb bst need_more || block_state_eqb bst finish_started) eqn:Enm.
    { assert (Hnm : bst = need_more \/ bst = finish_started) by (destruct bst; cbn in Enm; try discriminate Enm; [left | right]; reflexivity).
      assert (HP : PRG s2).
      { split; [exact Hao0|]. rewrite S2.
        destruct (Z.eq_dec (cs_avail_out (ds_strm s)) 0) as [A0|A0].
        - left. clear - A0 AO1 AOs1. lia.
        - destruct (HB ltac:(clear - A0 AOs; lia)) as (_ & _ & HB3). destruct (HB3 Hnm) as [B|[B|B]].
          + left; exact B.
          + right; left. rewrite <- Eai. exact B.
          + right; right. clear - B AOs. lia. }
      cbn [fst snd]. destruct (cs_avail_out (ds_strm s2) =? 0).
      - split; [apply (ST_set_last_flush c0 s0); [exact HS2 | lia]|]. split; [intros _; exact HP | intros HH'; discriminate HH'].
      - split; [exact HS2|]. split; [intros _; exact HP | intros HH'; discriminate HH']. }
    destruct (block_state_eqb bst block_done) eqn:Ebd.
    + assert (Eb : bst = block_done) by (destruct bst; cbn in Ebd; try discriminate Ebd; reflexivity). subst bst.
      (* [comment removed for export] *)
      assert (A0 : cs_avail_out (ds_strm s) = 0).
      { destruct (Z.eq_dec (cs_avail_out (ds_strm s)) 0) as [A0|A0]; [exact A0|]. exfalso.
        destruct (HB ltac:(clear - A0 AOs; lia)) as (HB1 & _). exact (HB1 eq_refl). }
      destruct (Pbd eq_refl) as (Hp1 & Hnf & Hma1). cbn in NFin2. rewrite (NFin2 eq_refl).
      destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & B2 & B3 & _).
      assert (HSb : ST (bdone_st s1 flush)) by (split; [exact B1 | rewrite B2, K1; exact K]).
      destruct (ST_flush_pending c0 s0 HC0 _ HSb) as (HSf & _).
      pose proof (DC_flush_pending c0 (bdone_st s1 flush) HC0w B1) as FP. cbv zeta in FP. destruct FP as (Bf & _ & Of & _).
      pose proof (ao_mono c0 (bdone_st s1 flush) (flush_pending (bdone_st s1 flush)) (proj2 B1) (proj2 Bf) Of) as AOf.
      rewrite B3 in AOf. pose proof (ST_aout_le _ HSf) as AOf0.
      match goal with |- context [flush_pending ?b] => replace b with (bdone_st s1 flush) by (unfold bdone_st; reflexivity) end.
      assert (HP : PRG (flush_pending (bdone_st s1 flush))) by (split; [exact Hao0 | left; clear - A0 AO1 AOf AOf0; lia]).
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0) as [Ea|Ea]; cbn [fst snd].
      * split; [apply (ST_set_last_flush c0 s0); [exact HSf | lia]|]. split; [intros _; exact HP | intros HH'; discriminate HH'].
      * exfalso. apply Ea. clear - A0 AO1 AOf AOf0. lia.
    + (* [comment removed for export] *)
      assert (Eb : bst = finish_done) by (destruct bst; cbn in Enm, Ebd; try discriminate Enm; try discriminate Ebd; reflexivity). subst bst.
      cbn [fst snd]. split; [exact HS2|]. split; [intros HH'; discriminate HH'|].
      intros _. split; [rewrite P2; exact (Pfd eq_refl)|]. split; [intros _; apply Fin2; reflexivity|].
      intros Hnf. split; [exact Hao0|]. rewrite S2.
      destruct (Z.eq_dec (cs_avail_out (ds_strm s)) 0) as [A0|A0]; [left; clear - A0 AO1 AOs1; lia|].
      exfalso. destruct (HB ltac:(clear - A0 AOs; lia)) as (_ & HB2 & _). exact (Hnf (HB2 eq_refl)).
  Qed.

  (* [comment removed for export] *)
  Lemma trailer_prog : forall s, ST s -> ds_pending s = 0 -> ds_status s = FINISH_STATE -> 0 < ds_wrap s -> 0 < cs_avail_out c0 ->
    RES (deflate_trailer s).
  Proof.
    intros s HS Hp Hfs Hw Hao0. pose proof HS as [H K].
    destruct (finish_stage c0 s0 HC0 Hs0 D0 s Z_FINISH HS Hp ltac:(unfold Z_FINISH; lia) ltac:(intros _; exact Hfs)) as [_ HT].
    pose proof (HT eq_refl Hw) as HSt.
    split; [exact HSt|].
    revert HSt. rewrite deflate_trailer_eq. cbv zeta.
    destruct (trailer_facts c0 s H Hp) as ((Ht & _ & _) & Kt & _).
    assert (HSh : ST (trailer_st s)) by (split; [exact Ht | rewrite Kt; exact K]).
    destruct (ST_flush_pending c0 s0 HC0 _ HSh) as (HSf & _ & Hor & _).
    set (f := flush_pending (trailer_st s)) in *. clearbody f.
    intros _. cbn [fst snd].
    assert (Es : ds_strm (if 0 <? ds_wrap f then set_wrap f (- ds_wrap f) else f) = ds_strm f /\ ds_pending (if 0 <? ds_wrap f then set_wrap f (- ds_wrap f) else f) = ds_pending f).
    { destruct (0 <? ds_wrap f); dsred; split; reflexivity. }
    destruct Es as [Es Ep]. rewrite Ep. intros Hrc.
    destruct (Z.eqb_spec (ds_pending f) 0) as [P0|P0]; [cbn in Hrc; discriminate Hrc|].
    split; [exact Hao0|]. left. rewrite Es. destruct Hor as [X|X]; [exfalso; exact (P0 X) | exact X].
  Qed.

  (* [comment removed for export] *)
  Definition core_fin (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_blocks s flush in
    match r with Some rc => (s, rc) | None =>
    if negb (Z.eqb flush Z_FINISH) then (s, Z_OK)
    else if Z.leb (ds_wrap s) 0 then (s, Z_STREAM_END)
    else deflate_trailer s
    end.

  Lemma fin_prog : forall s flush, ST s -> ds_pending s = 0 -> ds_strategy s = 0 -> 0 <= flush <= 5 -> HFc flush ->
    cs_avail_in (ds_strm s) = cs_avail_in c0 -> 0 < cs_avail_out c0 ->
    (ds_status s = FINISH_STATE -> cs_avail_in (ds_strm s) = 0) ->
    RES (core_fin s flush).
  Proof.
    intros s flush HS Hp Hsg Hfl HH Eai Hao0 Hfin.
    pose proof (blocks_prog s flush HS Hp Hsg Hfl HH Eai Hao0 Hfin) as B. cbv zeta in B. destruct B as (HSr & HZ & HN).
    unfold core_fin. destruct (deflate_blocks s flush) as [b r]. cbn [fst snd] in HSr, HZ, HN.
    destruct r as [rc|].
    { split; [exact HSr | cbn [fst snd]; intros ->; exact (HZ eq_refl)]. }
    destruct (HN eq_refl) as (Hpb & Hfs & Hnf).
    destruct (Z.eqb_spec flush Z_FINISH) as [F|F]; cbn [negb].
    2:{ split; [exact HSr | cbn [fst snd]; intros _; exact (Hnf F)]. }
    destruct (Z.leb_spec (ds_wrap b) 0) as [W|W].
    { apply RES_noprog; [exact HSr | intros X; discriminate X]. }
    exact (trailer_prog b HSr Hpb (Hfs F) W Hao0).
  Qed.

  (* [comment removed for export] *)
  Definition core_tail (s : deflate_state) (flush : Z) : deflate_state * Z :=
    if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
    then err_return s Z_BUF_ERROR
    else
    let s := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
    let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    core_fin s flush
    end end.

  Lemma tail_prog : forall s flush, ST s -> ds_pending s = 0 -> ds_strategy s = 0 -> 0 <= flush <= 5 -> HFc flush ->
    cs_avail_in (ds_strm s) = cs_avail_in c0 -> 0 < cs_avail_out c0 ->
    RES (core_tail s flush).
  Proof.
    intros s flush HS Hp Hsg Hfl HH Eai Hao0. pose proof HS as [H K].
    unfold core_tail.
    destruct ((ds_status s =? FINISH_STATE) && negb (cs_avail_in (ds_strm s) =? 0)) eqn:Efa.
    { apply RES_err; [exact HS | intros X; discriminate X]. }
    assert (Hnf : ~ (ds_status s = FINISH_STATE /\ cs_avail_in (ds_strm s) <> 0)).
    { intros [A1 A2]. rewrite A1 in Efa. cbn in Efa. destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0); [exact (A2 ltac:(assumption)) | discriminate Efa]. }
    cbv zeta.
    set (v := if (ds_status s =? INIT_STATE) && (ds_wrap s =? 0) then set_status s BUSY_STATE else s).
    assert (HV : ST v /\ ds_pending v = 0 /\ ds_strategy v = 0 /\ cs_avail_in (ds_strm v) = cs_avail_in c0
                 /\ (ds_status v = FINISH_STATE -> ds_status s = FINISH_STATE)).
    { subst v. destruct ((ds_status s =? INIT_STATE) && (ds_wrap s =? 0)) eqn:E.
      - apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2.
        destruct (DC_set_status c0 s BUSY_STATE H ltac:(unfold BUSY_STATE; lia) ltac:(intros; exfalso; lia) ltac:(unfold BUSY_STATE, FINISH_STATE; intros; lia)) as (G1 & KG1 & _).
        split; [split; [exact G1 | rewrite KG1; exact K]|]. dsred. split; [exact Hp|]. split; [exact Hsg|]. split; [exact Eai|].
        unfold BUSY_STATE, FINISH_STATE. intros; lia.
      - split; [exact HS|]. split; [exact Hp|]. split; [exact Hsg|]. split; [exact Eai|]. intros X0; exact X0. }
    clearbody v. destruct HV as (HSv & Hpv & Hsgv & Aiv & Finv). pose proof HSv as [Hv Kv].
    (* [comment removed for export] *)
    destruct (Z.eqb_spec (ds_status v) INIT_STATE) as [Ei|Ei].
    - rewrite deflate_zlib_header_eq. cbv zeta.
      destruct (hdr_zlib c0 s0 HC0 Hs0 D0 v HSv Hpv Ei) as (_ & HSz & Stz & Horz & Aiz & _).
      pose proof (strategy_flush_pending c0 (zhdr_st v) HC0w (proj1 (proj1 (zhdr_facts c0 v Hv Hpv Ei)))) as Sgz.
      rewrite strategy_zhdr_st in Sgz.
      set (z := flush_pending (zhdr_st v)) in *. clearbody z.
      destruct (Z.eqb_spec (ds_pending z) 0) as [Pz|Pz]; cbn [negb].
      + rewrite Stz. change (BUSY_STATE =? GZIP_STATE) with false. cbv beta iota.
        apply fin_prog; [exact HSz | exact Pz | rewrite Sgz; exact Hsgv | exact Hfl | exact HH | rewrite Aiz; exact Aiv | exact Hao0 |].
        rewrite Stz. unfold BUSY_STATE, FINISH_STATE. intros; lia.
      + split; [apply (ST_set_last_flush c0 s0); [exact HSz | lia]|]. cbn [fst snd]. intros _.
        split; [exact Hao0|]. left. dsred. destruct Horz as [X0|X0]; [exfalso; exact (Pz X0) | exact X0].
    - cbn [negb].
      (* [comment removed for export] *)
      destruct (Z.eqb_spec (ds_status v) GZIP_STATE) as [Eg|Eg].
      + rewrite deflate_gzip_header_eq. cbv zeta.
        destruct (hdr_gzip c0 s0 HC0 Hs0 D0 v HSv Hpv Eg) as (_ & HSz & Stz & Horz & Aiz & _).
        pose proof (strategy_flush_pending c0 (gzhdr_st v) HC0w (proj1 (proj1 (gzhdr_facts c0 v Hv Hpv Eg)))) as Sgz.
        rewrite strategy_gzhdr_st in Sgz.
        set (z := flush_pending (gzhdr_st v)) in *. clearbody z.
        destruct (Z.eqb_spec (ds_pending z) 0) as [Pz|Pz]; cbn [negb].
        * apply fin_prog; [exact HSz | exact Pz | rewrite Sgz; exact Hsgv | exact Hfl | exact HH | rewrite Aiz; exact Aiv | exact Hao0 |].
          rewrite Stz. unfold BUSY_STATE, FINISH_STATE. intros; lia.
        * split; [apply (ST_set_last_flush c0 s0); [exact HSz | lia]|]. cbn [fst snd]. intros _.
          split; [exact Hao0|]. left. dsred. destruct Horz as [X0|X0]; [exfalso; exact (Pz X0) | exact X0].
      + apply fin_prog; [exact HSv | exact Hpv | exact Hsgv | exact Hfl | exact HH | exact Aiv | exact Hao0 |].
        intros Ef. rewrite Aiv, <- Eai. destruct (Z.eq_dec (cs_avail_in (ds_strm s)) 0) as [A|A]; [exact A|]. exfalso. apply Hnf. split; [exact (Finv Ef) | exact A].
  Qed.

  (* [comment removed for export] *)
  Lemma core_prog : forall flush, ST s0 -> ds_strategy s0 = 0 -> 0 <= flush <= 5 -> HFc flush ->
    RES (deflate_core s0 flush).
  Proof.
    intros flush HS Hsg Hfl HH. pose proof HS as [H K]. pose proof H as [[D X] V].
    unfold deflate_core.
    destruct (deflateStateCheck s0 || (Z_BLOCK <? flush) || (flush <? 0)) eqn:Echk.
    { apply RES_noprog; [exact HS | intros X0; discriminate X0]. }
    destruct ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)).
    { apply RES_err; [exact HS | intros X0; discriminate X0]. }
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s0)) 0) as [Hao|Hao].
    { apply RES_err; [exact HS | intros X0; discriminate X0]. }
    assert (Hao0 : 0 < cs_avail_out c0) by (rewrite <- Hs0; pose proof (ST_aout_le s0 HS); lia).
    cbv zeta.
    pose proof (ST_set_last_flush c0 s0 s0 flush HS ltac:(lia)) as HSu.
    assert (Eu : ds_strm (set_last_flush s0 flush) = c0 /\ ds_pending (set_last_flush s0 flush) = ds_pending s0 /\ ds_strategy (set_last_flush s0 flush) = 0).
    { dsred. split; [exact Hs0 | split; [reflexivity | exact Hsg]]. }
    set (u := set_last_flush s0 flush) in *. clearbody u. destruct Eu as (Esu & Epu & Hsgu).
    pose proof HSu as [Hu Ku]. pose proof Hu as [[DWu Xu] Vu].
    destruct (Z.eqb_spec (ds_pending u) 0) as [Ep|Ep]; cbn [negb].
    - (* [comment removed for export] *)
      destruct ((cs_avail_in (ds_strm u) =? 0) && (RANK flush <=? RANK (ds_last_flush s0)) && negb (flush =? Z_FINISH)).
      + unfold err_return. cbn [negb]. apply RES_err; [exact HSu | intros X0; discriminate X0].
      + apply tail_prog; [exact HSu | exact Ep | exact Hsgu | exact Hfl | exact HH | rewrite Esu; reflexivity | exact Hao0].
    - (* [comment removed for export] *)
      destruct (ST_flush_pending c0 s0 HC0 u HSu) as (HSf & _ & Hor & _ & _ & _ & _ & Aif).
      pose proof (strategy_flush_pending c0 u HC0w Hu) as Sgf. rewrite Hsgu in Sgf.
      set (f := flush_pending u) in *. clearbody f.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm f)) 0) as [Ea|Ea]; cbn [negb].
      + split; [apply (ST_set_last_flush c0 s0); [exact HSf | lia]|]. cbn [fst snd]. intros _. split; [exact Hao0|]. left. dsred. exact Ea.
      + assert (Hpf : ds_pending f = 0) by (destruct Hor as [X0|X0]; [exact X0 | exfalso; exact (Ea X0)]).
        apply tail_prog; [exact HSf | exact Hpf | exact Sgf | exact Hfl | exact HH | rewrite Aif, Esu; reflexivity | exact Hao0].
  Qed.
End CoreP.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

