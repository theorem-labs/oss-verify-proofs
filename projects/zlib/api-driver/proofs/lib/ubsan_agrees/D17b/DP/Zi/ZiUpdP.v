(*         (Part D,           ): writes into the inflate state struct on the set-16 PLAIN image, for ZI_P's writing calls
   (inflateUndermine, inflateValidate, inflatePrime, ...): the twin of pc-inflate's             , over IS6P / ZiRepP.
   Made by                               (token renames; every name here carries a Pu suffix). As U:
   - fupdPu / is6_fupdPu: the scalar list after a write [a, a + k), field by field;
   - srep_inf_at_updPu: srep_inf_at after a write inside the struct's scalar part, given the scalars at the new state;
   - seq_upd_*Pu: SEQ across the same core-field update on both sides;
   - struct_blkPu: the struct's block is one of LB's. NEW. *)
(*                      (         's G10 speed helper,      /     (2),     (3)): SPEED-ONLY SUPERSEDES of          's
   d4c8bc7c (                   row l.200, 2.054 s u). Statements unchanged; the only change: in srep_inf_at_updPu's window
   case, the side goals of `eapply ZRepLawsP.cells_agree_in` are each proved by lia over the window / update-range facts
   (clear -), not over the whole context. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require HookP.   (*      HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiLawsP.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiUpdP () := KReplay.lz_vm "#$$mI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX?0C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Malloc<!s,%Blocks5block!t:>Z00I:!t:U8ZlibSpec6zmodel6ZIface5zstrm!syi<InflateState=i!s3%_state00C;!t/U4D17b2DP2Zi6ZiRepP;srep_inf_at!wx25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!yg>Z01!s`>t!sB<3pow!s}@2!tz82or!ty>3add!s]9eq!z,Y3Lib3Mem2wa!se[5Frame5wmonoC:!x@]5DPImg5psegs!}UG1!yUi7IS_SIZE!stb4IS6P;is6_scalarsK!vmWJ6S8ISLayout7is_ptrs01C!}?s9iset_headC!#3=l3arr!txt7is_lens!t#xwork!t#t8is_codes!w|w_window!t%g4Prog3bl!uxu;is_self_!t'w=!u{+!t,x7is!{~%!#3bg:isk_ranges!#4[iisk_inv!#6f_ZRepP8zsrep_hz!sqfgzh_addr!#6Af:is6_arraysC!#=c7not!#:HV2E16MemRel5cell!#9X,!#Cb13nat!#DN-!sE71!#65m7arr_len!sysget!z2i=isk_blocks!yEiHOOK_HDR!tmi6isk_wr!ssi9isk_apar!#C_<6modulo!z[9iffK!#JSB2!#9iwwbits!t$ysize!t$ynext!t$yhave!#FOZ4Step8rw_!#3/@4list02I!#G]ZCells4cell00K!skf1C!#S@?7Z_to_bv!uFB!#51n;zs_total_i!#55n<!s}+out!vXg2!tkrdata_type!s~n8zs_adler!#Of9x00!#7Ad5zmsgP!u+n6zs_msg!#5jC!#Sj<3oppC4!sC&9micromega;ZifyClasses7rew_iff!sj<4of_N!skB5mkrel!#7|77iff_sym!t-34Znat3N2Z7inj_!#8I4!#TI+1!sa<9is_nonneg!tn69SatDivModCZ_mod!sP&!sW'!ue;>pow_po!t#'!yG84True!#Vh=:pow!t6C7div_mod!x&=mul!sC=div!sC<=mod!u9$bound!sMAneg!sM25!v\$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vS=1!#9NZ9LiaTuning9zify_done!#bA;:comparison!wm>7!sL%eI!yS5:ZM!{N,!s\$!ty$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sRN3!tOK5!sOK7!sOK4!sO67EnvRing3Pol01!#a>?!#h4<!#=#$!wv76VarMap1t!un8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vBC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!yB8!t|37!sJF4K!uHL1!xf>5PExpr!sI8!st13Op2!y7/!us8!t8F2!sIE3!sIE5!t~I3!sMI5!w6F!sJG3!sJF6!uSE7!z@<8B!sm&!sH6!#3w,CZ!sT$Checker_sou!zu?bool!#tY-!sF81!t@A=!t@0!sR6!}e&4f!|P5!#:Q$5False!#m2`5wr_a!#;X83and!#JQX!#EO&9ZRepLawsP;!#]$$!sE$!#Bf78eq_ind_r!t>i>cells!sE%_in!#CC8or02!#@Q<sub!#U~<of_nat!zVE4!uEW5WorldLSrc_zlib_checksum_fuzzer_dsl1M?loaded_segment!#_785proj2!yr+!u=&:!s,%_dec;Z_le_gt_dec!yz26Specif7sum!{U%!v+<2gt!w#<1!#L#d;grant_at!#]8g<o!su/!#um_?!|J$_transport".
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** ** cells of the struct (ZiKillU's helpers, here so that the zi_libDU calls do not need KILL_INF_U's files) *)
Lemma wr_at_subPu : forall (m : mem) A n A' n', wr_at psegs m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' -> wr_at psegs m A' n'.
Proof.
  intros m A n A' n' (H0 & H1 & H) L1 L2 L3. split; [lia|]. split; [lia|]. intros j Hj.
  replace (A' + j) with (A + (A' - A + j)) by lia. apply H. lia.
Qed.

(** an is6 cell inside the struct's writable range is an rw cell *)
Lemma cell_rw_C8Pu : forall (m : mem) a v A n, MemRel.cell psegs m a 8 v -> wr_at psegs m A n -> A <= a -> a + 8 <= A + n ->
  rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C8 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subPu; [exact W| lia| lia| lia].
Qed.
Lemma cell_rw_C4Pu : forall (m : mem) a v A n, MemRel.cell psegs m a 4 v -> wr_at psegs m A n -> A <= a -> a + 4 <= A + n ->
  rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subPu; [exact W| lia| lia| lia].
Qed.

(** SEQ's core tuple keeps the mode and the two block ids *)
Lemma seq_core3Pu : forall s s', InflateIeq.SEQ s s' ->
  is_mode s' = is_mode s /\ is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s.
Proof. intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

(** the record's projections through its setters *)
Ltac ispPu := cbn [iset_sane iset_wrap iset_hold iset_bits iset_head
  is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
  is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits].

(** ** a field list after one write [a, a + k) *)
Fixpoint fupdPu (a k : Z) (m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: t, v' :: t' =>
      ((v' = v /\ (A + o + Z.of_nat w <= a \/ a + k <= A + o)) \/ MemRel.cell psegs m' (A + o) w v') /\ fupdPu a k m' A L' t t'
  | _, _, _ => False
  end.

Lemma fields_fupdPu : forall (m m' : mem) a k A L vs vs' size,
  MemRel.fields psegs m A L vs -> MemRel.layout_within L size = true ->
  (forall x, 0 <= x < 2^64 -> x < a \/ a + k <= x -> m' (wa x) = m (wa x)) ->
  fupdPu a k m' A L vs vs' -> 0 <= A -> A + size <= 2^64 -> MemRel.fields psegs m' A L vs'.
Proof.
  intros m m' a k A L. induction L as [|[o w] L IH]; intros vs vs' size HF HL AG HU A0 A1.
  - destruct vs; [|destruct HF]. destruct vs'; [exact I| destruct HU].
  - destruct vs as [|v vs]; [destruct HF|]. destruct vs' as [|v' vs']; [destruct HU|].
    destruct HF as [C HF]. destruct HU as [HU1 HU].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs vs' size HF HL' AG HU A0 A1)].
    destruct HU1 as [[-> D] | C']; [| exact C'].
    apply (ZRepLawsP.cell_agree m m' _ w _ C); [intros x Hx; apply AG; lia | lia | lia].
Qed.

Lemma is6_fupdPu : forall (m m' : mem) a k S p s s',
  IS6P.is6_scalars m S p s -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < a \/ a + k <= x -> m' (wa x) = m (wa x)) ->
  fupdPu a k m' S IS6P.is6_layout (IS6P.is6_vals s p S) (IS6P.is6_vals s' p S) ->
  IS6P.is6_scalars m' S p s'.
Proof.
  intros m m' a k S p s s' SC S0 S1 AG HU. unfold IS6P.is6_scalars in *.
  unfold IS_SIZE, ISLayout.isl_SIZE in S1.
  exact (fields_fupdPu m m' a k S _ _ _ 7176 SC IS6P.is6_layout_within AG HU S0 S1).
Qed.

(** discharge a computed [fupdPu]: the unchanged fields by disjointness, the written ones by the given cells *)
Ltac fupd_goPu Cs :=
  repeat match goal with
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ \/ _ => first [left; split; [reflexivity| cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia] | right; Cs]
  end.

(** the scalars after a store of the sane flag (+7144) / the wrap word (+16) *)
Lemma is6_set_sanePu : forall (m m' : mem) S p s h v,
  IS6P.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < S + 7160 \/ S + 7160 + 4 <= x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 7160) 4 v ->
  IS6P.is6_scalars m' S p (iset_head (iset_sane s v) h).
Proof.
  intros m m' S p s h v SC S0 S1 AG C.
  eapply is6_fupdPu; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdPu].
  fupd_goPu ltac:(exact C).
Qed.

Lemma is6_set_wrapPu : forall (m m' : mem) S p s h v,
  IS6P.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < S + 16 \/ S + 16 + 4 <= x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 16) 4 v ->
  IS6P.is6_scalars m' S p (iset_head (iset_wrap s v) h).
Proof.
  intros m m' S p s h v SC S0 S1 AG C.
  eapply is6_fupdPu; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdPu].
  fupd_goPu ltac:(exact C).
Qed.

(** the scalars after stores of hold (+80, 8 bytes) and bits (+88, 4 bytes): one write range [S + 96, S + 108) *)
Lemma is6_set_hold_bitsPu : forall (m m' : mem) S p s h vh vb,
  IS6P.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < S + 96 \/ S + 96 + 12 <= x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 96) 8 vh -> MemRel.cell psegs m' (S + 104) 4 vb ->
  IS6P.is6_scalars m' S p (iset_head (iset_bits (iset_hold s vh) vb) h).
Proof.
  intros m m' S p s h vh vb SC S0 S1 AG CH CB.
  eapply is6_fupdPu; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdPu].
  fupd_goPu ltac:(first [exact CH| exact CB]).
Qed.

(** zlib 1.4 (                 ; ZiUpdU's twins): the requested wrap's cell (S + 20; ISLayout's entry 32), and the
    scalars after stores of the wrap word and the requested wrap (inflateValidate at 1.4): one write range
    [S + 16, S + 24) *)
Lemma is6_reqwrap_cellPu : forall (m : mem) S p s, IS6P.is6_scalars m S p s -> MemRel.cell psegs m (S + 20) 4 (is_reqwrap s).
Proof. intros m S p s H. exact (MemRel.fields_nth psegs m S _ _ 32 20 4%nat _ H eq_refl eq_refl). Qed.

Lemma is6_set_wrap_reqwrapPu : forall (m m' : mem) S p s h v v2,
  IS6P.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < S + 16 \/ S + 16 + 8 <= x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 16) 4 v -> MemRel.cell psegs m' (S + 20) 4 v2 ->
  IS6P.is6_scalars m' S p (iset_head (iset_reqwrap (iset_wrap s v) v2) h).
Proof.
  intros m m' S p s h v v2 SC S0 S1 AG C C2.
  eapply is6_fupdPu; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdPu].
  fupd_goPu ltac:(first [exact C| exact C2]).
Qed.

(** the one-cell munch the stepper leaves, as pointwise agreement *)
Lemma munch_one_agPu : forall a k (m m' : mem), munch [(a, a + k)] m m' ->
  forall x, 0 <= x < 2^64 -> x < a \/ a + k <= x -> m' (wa x) = m (wa x).
Proof.
  intros a k m m' MU x Hx Ho. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
Qed.

(** ** srep_inf_at after one write into the struct's scalars *)
Lemma srep_inf_at_updPu : forall (m m' : mem) L HA pv z s s2 S W h a k,
  srep_inf_at m L HA pv z s S W h ->
  (forall x, 0 <= x < 2^64 -> x < a \/ a + k <= x -> m' (wa x) = m (wa x)) -> wmono psegs m m' ->
  S <= a -> 0 <= k -> (a + k <= S + 168 \/ S + 7160 <= a) -> a + k <= S + IS_SIZE ->
  IS6P.is6_scalars m' S (ISLayout.ISP pv W) (iset_head s2 h) ->
  is_lens s2 = is_lens s -> is_work s2 = is_work s -> is_codes s2 = is_codes s -> is_window s2 = is_window s ->
  is_self_blk s2 = is_self_blk s -> is_window_blk s2 = is_window_blk s -> is_head s2 = is_head s ->
  isk_ranges s2 -> isk_inv s2 S W ->
  srep_inf_at m' L HA pv z s2 S W h.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiUpdP ()) [] "#1E0p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<!sa%=pB1!t@$>Q1>g002]S1?Q1;g003;O1!sD%g004IS1@Q1;Q1@!s<'Q1@g004gg006:S1AQ1AQ1@!s%/g007[S1Bf<f:f9f8f7f6f4f3f2O9!sE%8mS1Cg009HS1Dg009dS1Ef0O2g00:BS1Ff0g00:^S1Gg00;;S1H!uw$!uo&IQ1HQ!ua%JO2S1KO2!sa$;YS1LQ1Ff1f4O2Q!t%$<3S1Mf4f3O2f1!sN&<PS1NQ1=f?g00<jS1Of2O1O1f@Q!s1'O3!ud%!s+%i201xpB1120g00=ig00>mS1Pf>f=O3Q1Df7!t@&Q1Ef4O2S1QQ1L!s6$Mf6f5O2S1RQ1Mf9Q!uA&!x=&@5S1S!s4$S!uX/TO1S1UO1S1V!t\$!s;$WO2!t2&!sn2!sc$!s%5!s>%!sx&XO1S1YO1S1Z!sx'!s$,S1[O2f6!t--7f6O2S1\Q1Mf:g00@ZS1]!v]&AhS1^fBf;g00C8S1_f?f:!s@$DCS1`f<f9O2O4Q1Ng00E^S1ag00FmS1bf=O1Q1bf>O1O3Q1NQ!sA$HFS1cf>O1Q1cf?!sA0I_S1df?O1Q1df@!sA0K9S1ef@O1Q1efA!sA&g00LTS1fg00MaS1gfAO1Q1gfB!sa+;Q1fO1g00O>S1hfBO1Q1hfC!sF+@g00P]S1ifCO1Q1ifDO1O3g00R6S1jfD!sb$SGS1kfEfDfCO3Q!{1$TUS1l!w[-S!w^-2!w[1!w|2!wg&m!wQ'nO1S1o!wk5!sD%p!xg1!t;/!s5/n!sf9O1S1qfMfIfEfHO6!u1%U`S1rfJQ1ifGO1!uI&Q1^fMfEQ1_fIfDO2Q1`fGfC!xG%Cg00VkS1sfMfEfG!uz'X:S1t!vd%fDQ1EO3!vL$XSS1uQ1PfNfE!u4$!s=%YWS1vg00Z6S1w!s8$ZUS1xQ1@Q1efHO1!yi$[hS1y!s:/O7!#46&CQ1jfGO1!tK%];S1zg00^OS1{fKfGfEfDO5!sC%_ZS1|fM!s;%fI!s='`gS1}!v'$DfGO4Q1k!s]&3O2!s$1Q1BfMfLfKfJfIfGfF!sM$9f@Q1lQ1pQ1qfO!tC$J!vt$Q1rfMQ1ifJO1fF!vo+PfHQ1_fLfG!vo%JfF!vo&Q1sfPfHfJ!sR&!ve'G!ve&Q!v`%QfH!v`'Q1vQ1wO1Q!vQ+KO1O2Q!vL+K!vL6J!vL$Q1zQ1{fNfJfHfG!v'$Q1|fP!s6%fL!s8&}fL!s6$J!v8%!sS%!v86!ud$NQ1ifKO1!x|&Q1^fQfIQ1_fMfH!ud%KfG!ud-QfIfK!ud2H!ud1RfI!ud=L!ud1L!ud6K!ud/OfKfIfH!ud+Q!s6%fM!ud+M!s6$K!ud%!sS%3!xt5QfPfOfNfM!xz&HO9f0Q1rfPQ1ifMO1fI!ux+TfLQ1_fPfK!ux%NfJ!ux-TfLfN!ux2K!ux1UfL!ux=O!ux1O!ux6N!ux/RfNfLfK!ux+T!s6%fP!ux+P!s6$N!ux%!sS%3!x\6^fUfMQ1_fQfL!uO%OfK!uO-UfMfO!uO2L!uO1VfM!uO=P!uO1P!uO6O!uO/SfOfM!zu+|fU!s6%fQ!uO+Q!s6$O!uO%!sS%3!xG3UfTfSfRfQ!xM&L!xG%^fWfOQ1_fSfN!uc%QfM!uc-XfPfR!uc2O!uc1YfP!uc=S!uc1S!uc6R!uc/VfRfPfO!uc+X!s6%fT!uc+T!s6$R!uc%!sS%3!x24sfYfQfS!u/2P!u/1ZfQ!u/=T!u/1T!u/6S!u//WfSfQ!z'+|fY!s6%fU!u/+U!s6$S!u/%!sS%3!wj1YfXfWfVfU!wp&P!wj%sf[fSfU!uC2S!uC1]fT!uC=W!uC1W!uC6V!uC/ZfVfTfS!uC+\!s6%fX!uC+X!s6$V!uC%!sS%3!wJ2!tw'T!tw1^fU!tw=X!tw1X!tw6W!tw/[fWfU!y3+|f]!s6%fY!tw+Y!s6$W!tw%!sS%3!w:/]f\f[fZfY!w@&T!w:%!u3'V!u31`fW!u3=Z!u31Z!u36Z!u3/^fZfXfW!u3+`!s6%f\!u3+\!s6$Z!u3%!sS%3!w&0jf[!sx/_f[fY!wl+|fa!s6%f]!sx+]!s6$[!sx%!sS%3!v',af`f_f^f]!v1&X!v'%jf]!t4/bf^f\f[!t4+d!s6%f`!t4+`!s6$^!t4%!sS%3!u+-!sl$cf_f]!ub+|fe!s6%fa!sl+a!s6$_!sl%!sS%3!tx'efdfcfbfa!t~&\!tx%!t$$e!s<%!t$+hfb!uN$d!t$+d!s6$b!t$%!sC$!t$'!sW$ifc!v%$e!sW+e!s6$c!sW%!sC$O3!tW%ifhfgfffe!t]&`!tW%|fk!s9&g!sk+h!u&$f!sk%ffdfc!sk%!sC$i!uI$g!sC%gfefdO3Q1Bfmflfkfjfi!t4&d!t-%}fk!s7$i!sW%jfhfgO3f0Q1kfkfifh!#34%!#Ij%b7S1~fj!zz$5O1S20O2!{@$!sK$CQ1FQ1EfjO2S21!#OA+jQ1]O2S22!#Hd6!s%28!#H_92!uY$D!shF!s%%!#Ic$!#O+%S24!s}9O1S25!t~%6!x#+DQ22Q1GQ!#SH%!#K['TO1S27O1S28O1S29O1S2:O2S2;!s_$g00bWS2<!~P&i!v6$S2=!#Mg,Q1hflO1g00c0S2>!s:$!x&+tQ2=O1S2?!vj'DQ1Eg00cRS2@fm!~s%DQ!s2%Q1HQ!tU%A!u-+NQ1@!#3L+!sW$S2B!u@&!si'!wq+!wg12BO2S2CQ!w,$!v&'DQ2CQ2;!#30&!#40,L!y$+dlS2DflO1!ue&E!t&$?!t\&!sA'!tc'l!tQ%!u%+tQ2EO1S2F!ug%g00fFS2G!uX$2D!uk+g00g`S2H!s>0!t_+2FQ1FQ!sD2!tO'GfnO1Q2Hfn!#WU2!uM'!~i'rfqfpfofn!|8'!|0%!vt%~flQ!{S9mO2S2I!vj,m!{S&JQ!zq'25!sK%K!yx/JQ!yM&Q!yH+l!va&L!yH2oO1Q!yC6LO1S2M!yC/Q2@fp!y>-pO1Q!y6<!sO$S2N!y6,p!y61!uJ02NO2S2O!y6&K!y6+O!y6@Q2D!u4$!uN%P!s}$M!sA2!t^'o!y15PO1S2Q!vP'G!uF%D!uY-H!s90!y#,Q!y#&!sW1!y#'q!y#%q!y#A!xQ-nO2S2R!v,,n!xQ&S!xQ/!sK$T!xQ/S!xQ5m!v%&U!xQ2p!xQ9UO1S2V!xQ3q!xQ-q!xQ?!sO$S2W!xQ,q!xQ1!uJ02WO2S2X!xQ&T!xQ+X!xQDp!xQ+Y!s}$V!sA12N!xE1YO1S2Z!xE,!u:$D!uM-H!s90!xE,Z!xE&!sW1!xE'r!xE%r!xE=Q1Bfvfuftfsfr!~J&m!~D%!xY'pO2!v2,p!xV$!xS/p!y4-!sI$q!sI&!xW3p!v/&[!xW2s!xW9[O1S2\!xW3t!xW-t!xW?!sO$S2]!xW,t!xW0!uR%q!uR/qQ2!{&$^!uU/q!uU'DQ2^!xeDs!xe+_!ur$\!sA2!tl's!~85_O1S2`!xq,!uT$D!ug-H!s90!xq,`!xq&!sW1!xq'u!xq%u!xq?!x$'r!x$:q!uJ&a!x$2t!x$9aO1S2b!x$3u!x$-u!x$?!sO$S2c!x$,u!x$6r!x$/rQ2cO2S2d!x$/r!x$-d!x$Dt!x$+e!ur$b!sA12]!wt1eO1S2f!wt,!uH$D!u[-H!s90!wt,f!wt&!sW1!wt'v!wt%v!wt;Q1Bfzfyfxfwfv!}k&q!}e%!v#$t!x0:t!uR&g!x02w!x09gO1S2h!x03x!x0-x!x0?!sO$S2i!x0,x!x06u!x0/uQ2iO2S2j!x0/u!x0-j!x0Dw!x0+k!ur$h!sA2!tl'w!}25kO1S2l!x<,!uT$D!ug-H!s90!x<,l!x<&!sW1!x<'y!x<%y!x<=!wi-u!u3&m!wi2x!wi9mO1S2n!wi3y!wi-y!wi?!sO$S2o!wi,y!wi6v!wi/vQ2oO2S2p!wi/v!wi-p!wiDx!wi+q!ur$n!sA12i!w]1qO1S2r!w],!uH$D!u[-H!s90!w],r!w]&!sW1!w]'z!w]%z!w]9Q1Bf~f}f|f{fz!|w&u!|q$!wq+w!#Fq%!wn0z!wn8!sW%x!sW$O1S2s!wx3|!wx-|!wx?!sO$S2t!wx,|!wx6y!wx/yQ2tO2S2u!wx/y!wx-u!wxD{!wx+v!wx$s!sA2!tl'{!|c5vO1S2w!x+,!uT$D!ug-H!s90!x+,w!x+&!sW1!x+'}!x+%}!x+;!w=-y!w=+x!w=3}!w=-}!w=?!sO$S2y!w=,}!w=6z!w=/zQ2yO2S2z!w=/z!w=-z!w=D|!w=+{!w=$x!sA12t!w11{O1S2|!w1,!uH$D!u[-H!s90!w1,|!w1&!sW1!w1'~!w1%~!w17Q1Bp+01Cp+0!s0%Ap+01@f~!|G&y!#`{0{!wQ&!wN2!sZ$!wQ,!s5&!wT<!sU+S2}!wW+!s;+!wZ2|!wZ/|Q2}O2S2~!wZ/|!wZ-~!wZC!tj'!w]$30!z#0|!uT+!sS22}!wo030O1S31!wo+!vV$!wA$!s0&!wu'!s?6!te+31!w{%!sc8!x%&!w\$!x+$!s0&!x/5ff!#yx'p+01!sY$Cf~!sV%!#}w%i:S32Q1Pp+01HQ1Mp+01!#\^$nO1S33O2g00j@S34g00j`S35g00keS36g00ljS37Q19!v&%2O1g00mPS38Q35O1O3!#oo$!t-7JO2Q34Q35Q36Q!sj$Q1pO2O1Q!sc+S39!sf=!$-_14O1S3:!#]r%3;O1S3<!t06q!t03=!t0IU!s~%>O1S3?O1S3@!t'6E!t'3A!t'@6O1S3B!sn4g00n0S3!}'$C!y'$!sz-!sw?!tl%D!sw7oGS3E!swT!uu+27O1S3F!v|'G!t1'g010_S3H!t6'11dS3I!t6]12Q1XO1S3JO1S3KO1S3L!tA%M!uL613<S3N!t<=g014PS3OQ1!$91$!#3o$!$9d$g014jS3Pg0162S3Q!tZ$O1!s?$7DQ1@f0O2S3RO3!u&,I!u&&E!w3$LO1S3S!te4f0!xs3TO4O2i212mapB012!}y$CQ3OQ1:Q1:!s/H!vY/M!tU&I!z/$!tM+f4!tE1U!w82!s],20!s],Hf3!s]1V!s]<1HQ!wY%W!tD/!uc2X!se?1!y]$Y!tL/1!se1ZO4!sb;!y7+Y!#i9'3[!tX/0!sq1\O4!#89&i222rs!wC$!s4$32ao!s4$3O2i242n!s4%!wm$52ai!s4$5O2i262n!s4%6!#8,%!#:t&!}U-Q1F!s5,Q1!#ct+!sR+E!sR1E!sR?N!sR1N!sR:g017f!#ks3!$84%O2S3]O1S3^Q!}D-!sv$!s5'Q3]!sv+FQ1!ta$DO!#<|-~!s9$!#f{-D!}j,!#=+$!|1$_O2!tk&!s$?!#?0%Hp!#9|&Fp+0!tE&p!#?D2O9f0!xu,J!tE&FQ33!|}4!sb$!#3p?K!se&G!#9i%9!sF<!#9#$=!sF=@O2Q!#7z3!sF-!#7r4!y/&F!#5dA!sj-!#7e4!yG&!sjNG!|p-!sj'I!sjR!#6o4!zK&!sj;!#6e7Q3PQ!#6[$GO!~I$!#6O/L!t=&HQ!#6G$TO4O2!#5zgP!t$&L!#5z%!#5c2!sF,!#5c$V!sF<!#5D$X!sF=YO2Q!#4f0!sC-[O2Q!#48-!#42&!#4+&!#3~&!#3x&!#3r=F!#3r0F!#3r>F!#3r0F!#3r>F!#3r0!sR7!#3N'F!#3N0F!#3N8G!#3N4G!#3N6GQ!#3CKC!yK7!~-9!yk-!~-8!sF-!~-8!sF-!~-<G!|VB!sj-!~-<!sjN!~-<!sjN!~-<G!~-YH!~-6!#=G+!~-sQ!t$&M!~-:!sF,!~-9!sF,!~-9!sF-!~-5!sC-!~-nG!~-1G!~-?G!~-1G!~-?G!~-1G!~-?G!~-1G!~-9H!~-5H!~-7H!~-I!#>I%Lp+01Kp+01Jp+01!tO$Hp!#>X4C!#>L0N!t;&J!~]:O!sF&K!~]:!sF-!~]8!sF-!~]<J!},B!sj-!~]<!sjN!~]<!sjN!~]<J!~]YK!~]6!#;>,!~]rT!t$&P!~]:!sF,!~]9!sF,!~]9!sF-!~]5!sC-!~]nJ!~]1J!~]?J!~]1J!~]?J!~]1J!~]?J!~]1J!~]9K!~]5K!~]7K!~]KC!yI8!}d8!sF-!}d8!sF-!}d<K!|4B!sj-!}d<!sjN!}d<!sjN!}d<K!}dYL!}d6!#:t,!}drU!t$&Q!}d:!sF,!}d9!sF,!}d9!sF-!}d5!sC-!}dnK!}d1K!}d?K!}d1K!}d?K!}d1K!}d?K!}d1K!}d9L!}d5L!}d7L!}dG!#=A%!vw$Op+01!tt$!sf%p!#=P4G!#=A0R!t9&N!~;:S!sF&O!~;:!sF-!~;<N!|cB!sj-!~;<!sjN!~;<!sjN!~;<N!~;YO!~;6!#:R,!~;rX!t$&T!~;:!sF,!~;9!sF,!~;9!sF-!~;5!sC-!~;nN!~;1N!~;?N!~;1N!~;?N!~;1N!~;?N!~;1N!~;9O!~;5O!~;7O!~;IC!yG8!}B8!sF-!}B<O!{jB!sj-!}B<!sjN!}B<!sjN!}B<O!}BYP!}B6!#:0,!}BrY!t$&U!}B:!sF,!}B9!sF,!}B9!sF-!}B5!sC-!}BnO!}B1O!}B?O!}B1O!}B?O!}B1O!}B?O!}B1O!}B9P!}B5P!}B7P!}BE!#<U%Tp+01Sp+01Rp+01!yg%p!#<d4K!#<U0V!t7&R!}q:W!sF&S!}q>R!|AB!sj-!}q<!sjN!}q<!sjN!}q<R!}qYS!}q6!#9f,!}qr\!t$&X!}q:!sF,!}q9!sF,!}q9!sF-!}q5!sC-!}qnR!}q1R!}q?R!}q1R!}q?R!}q1R!}q?R!}q1R!}q9S!}q5S!}q7S!}qGC!yE8!|x<S!{HB!sj-!|x<!sjN!|x<!sjN!|x<S!|xYT!|x6!#9D,!|xr]!t$&Y!|x:!sF,!|x9!sF,!|x9!sF-!|x5!sC-!|xnS!|x1S!|x?S!|x1S!|x?S!|x1S!|x?S!|x1S!|x9T!|x5T!|x7T!|xC!#;i%Xp+01Wp+01Vp+01Up!#;}&!#;x1O!#;i0Z!t5&V!}O>U!{wB[!sj&W!}O>V!sjM!}O<!sjN!}O<V!}OYW!}O6!#8z,!}Or`!t$&\!}O:!sF,!}O9!sF,!}O9!sF-!}O5!sC-!}OnV!}O1V!}O?V!}O1V!}O?V!}O1V!}O?V!}O1V!}O9W!}O5W!}O7W!}OE!#?\8!|2<W!{FB!sj-!|2<!sjN!|2<W!|2YX!|26!#84,!|2ra!t$&]!|2:!sF,!|29!sF,!|29!sF-!|25!sC-!|2nW!|21W!|2?W!|21W!|2?W!|21W!|2?W!|21W!|29X!|25X!|27X!|2A!#:Y%\p+01[p+01Zp+01Yp!#:m&!#:h1S!#:Y0^!t3&Z!|a>Y!{uB_!sj&[!|a>Z!sjM!|a<Z!|aY[!|a6!#7F,!|ard!t$&`!|a:!sF,!|a9!sF,!|a9!sF-!|a5!sC-!|anZ!|a1Z!|a?Z!|a1Z!|a?Z!|a1Z!|a?Z!|a1Z!|a9[!|a5[!|a7[!|aC!#=~8!{D<[!{DB!sj-!{D<[!{DY\!{D6!#6X,!{Dre!t$&a!{D:!sF,!{D9!sF,!{D9!sF-!{D5!sC-!{Dn[!{D1[!{D?[!{D1[!{D?[!{D1[!{D?[!{D1[!{D9\!{D5\!{D7\!{D?!#8}%`p+01_p+01^p+01]p!#99&!#941W!#8}0b!t1&^!{s>]!{sBc!sj&_!{s>^!{sY_!{s6!#5j,!{srh!t$&d!{s:!sF,!{s9!sF,!{s9!sF-!{s5!sC-!{sn^!{s1^!{s?^!{s1^!{s?^!{s1^!{s?^!{s1^!{s9_!{s5_!{s7_!{sA!#<H8!zV<_!zVY`!zV6!#4|,!zVri!t$&e!zV:!sF,!zV9!sF,!zV9!sF-!zV5!sC-!zVn_!zV1_!zV?_!zV1_!zV?_!zV1_!zV?_!zV1_!zV9`!zV5`!zV7`!zV=!#7I%dp+01cp+01bp+01ap!#7]&!#7X1[!#7I0f!t/&b!{,>a!{,Yc!{,6!#46,!{,rl!t$&h!{,:!sF,!{,9!sF,!{,9!sF-!{,5!sC-!{,nb!{,1b!{,?b!{,1b!{,?b!{,1b!{,?b!{,1b!{,9c!{,5c!{,7c!{,?!yhEd!yh6!#3H,!yhrm!t$&i!yh:!sF,!yh9!sF,!yh9!sF-!yh5!sC-!yhnc!yh1c!yh?c!yh1c!yh?c!yh1c!yh?c!yh1c!yh9d!yh5d!yh7d!yh;!#5m%hp+01gp+01fp+0!%&n$dp!#5|4_!#5m$!z?Bf!z?6k!tX&g!z?s20!t$&l!z?9!sF-!z?8!sF-!z?8!sF/!z?4!sC/!z?nf!z?1f!z??f!z?1f!z??f!z?1f!z??f!z?1f!z?9g!z?5g!z?7g!z?=!xi^1!t+&m!xi:!sF,!xi9!sF,!xi9!sF-!xi5!sC-!xing!xi1g!xi?g!xi1g!xi?g!xi1g!xi?g!xi1g!xi9h!xi5h!xi7h!xi9!#4$%lp+01kp+01jp+01ip!#4<&!#471c!#4$'!y@X3!t[&o!y@:!sF,!y@9!sF,!y@9!sF-!y@5!sC-!y@nj!y@1j!y@?j!y@1j!y@?j!y@1j!y@?j!y@1j!y@9k!y@5k!y@7k!y@;!ur4k!ur1k!ur?k!ur1k!ur?k!ur1k!ur?k!ur1k!ur9l!ur5l!ur7l!ur7!|2%20p+01op+01np+01mp!|F'!|A2g!%`-'!vI-m!vI1m!vI?n!vI1n!vI?n!vI1n!vI?n!vI1n!vI9o!vI5o!vI7o!vI9!uD4o!uD1o!uD?o!uD1o!uD?o!uD1o!uD8!u-%!uD020!uD620!uD5!xe&4p+023p+022p+021!xy+!xt2k!xe2!tM$1!us021!us>22!us022!us>!sR-!s5'!us73!us53!us73!us7!tn43!tn13!tn?3!tn13!tn94!tn54!tn74!tn3!wa&8p+027p+026p+025p!wu'!wp2o!wa2!u6$5!uE15!uE?6!uE16!uE97!uE57!uE77!uE5!t@47!t@17!t@98!t@58!t@78!t@1!v]&<p+02;p+02:p+029p!vq'!vl23!v]-!to+9!to19!to9;!to5;!to7;!to3!sj-<!sj5<!sj7<!sj/!uY&@p+02?p+02>p+02=p!um'!uh27!uY%!tA'>!tA5?!tA7?!tA1!sX1@!sX7@!sX,!tq&Dp+02Cp+02!s5$Ap!u,'!u$2;!tq%!t/-B!t/7C!t//C!&6{$p+02H!tO+!$40$IQ1v!&7/&O1S3`!%C1+3?O!%C+%a!&7:&b!t>$O1O2O7!s};!%O=1!s+$3JO!&-:03b!tK%!t>0;!sC'c!t>'c!t>0!t;J!&Xb+!sv'dO!&17$4O1S3e!uh&3`O1S3fO1S3g!so-!&S2'SQ!%MF&!so,h!tg'd!tg-!x1+Hp+02Gp+02Fp+02!yY$!xE$!x@2?O9p!$5z$!uH'!%AX%2B!w\+3`Q!w=2D!w=6K!x\,!vo,!v]2E!v]3!s[-dO2Q3eQ3gQ!uQ2E!uQ,!t=-!%4<%2D!t=>F!t=3!s[-!t=<!s[+!vH$L!tt$p+02Jp+02Ip!vz'!vu2!%,o$!t7+!%,o%2F!tl>H!tl3!%'$%2G!tl>I!s['!#YZ$!|q'I!ws$S3if!}5$Ff0Q1MQ3i!%Ro3SQ!&7+0S3j!#56$S3k!uC$f1g018CS3l!~7$fQ1g!uy$O1!s0&LO!&\n,18jS3m!sJ,O1S3nQ!s8+!%Sv%oO3S3pg019HS3qQ1?!u5$NQ1?O1!sS$N!#[n$1?Q1?g019!s9&Q3m!%O:$mf0!tD+?f1f0O3g01:J!s1$2O3i271ypB0127!s+$0S3r!u/-3ng01:kS3s!s{$nO2!tn,Q3oQ!s>&oO2O<p+029O4S3tQ!u%$;ES3u!uE1v!#=K&oO2S3wQ!sF+N!sF%x!sF'm!s>/O2S3yg01;hS3zp+02!%9U$S3{!sU%!s9$O2!sb&!sA%|!s4&!#6[$!$lL$O2!%_~-S3}g01<YS3~!%M\'4!#9,%Q1IO2S41Q3|!s7&3_!sd'S4!s/+3!t3'!sT$4g01=AS45g01=]S46!s}%f1O3pB0000i282H!%V{$8S47Q44Q45!uh'_O2S48!to+!sI$9Q!tj&:O2S4:Q41!uZ':!zj$!s1$;!tg,;!s/'<!t&&!tR&:!tR,!tL'=!tL02;O2S4>!tL1?!tL&1JO2S4@!tL,1J!tL+1K!tL,A!s/'B!tL01J!tL5C!tL01KO2S4D!tL1EQ!xZ%!$>i$S4F!xZ,XO2Q!xO2Z!xO74G!v^'@p+02W!y`$4H!ve-!s>$X!s>%I!uI'!%ia+2Y!sA%J!t#3K!v~1!sR$ZO1!u_5L!u_1G!sU0O2S4M!t%-!sX$Ng01>AS4Op+02!$7{$S4P!%iu'Q20Q1EO3S4QO1S4R!s<%p+02\Q1Mg01>bS4SQ20g01??S4T!sA%!v<%!vK&!s5'!%hv&S4Ug01?\S4V!sE,S4W!yx'!s4$X!#64&!w9'!$GR$S4Y!x{%4Y!wI0S4Zg01@CS4[!sS/\Q1F!u9&2S4]!#DI%20!sz&^!sM&^!~+%4^!sO$!sz,_g01@jS4`!sS/aQ4Q!v;&!ue%!$&>,!s_'bg01APS4c!sF,S4d!s_,!tM%!#{G$S4e!s3$!sd,fg01B6S4gg01BRS4h!sS/ieS4jQ4iQ!wy%!u`'kQ!wc/^Q1MQ!w^$!tr&^!wY'4^!wO/lQ!wJ%!uR'mQ!w?5!u5'n!w?&n!w?2oQ!w:%!sN'pQ!w//4e!vz&e!vz2qQ!vu%!uN'r!vu3a!vu5sQ!vp%!sA%S4t!vp3b!s?&u!s3$!s_,vQ4gQ!vf%!sI'weS4xQ4wf4Q3sg01C^S4yg01DDS4z!zF'O2Q4XeS4{O1S4|!v83!#xH$S4}!v8&}!sZ&S4~f;Q!s[$50!s[3!#e7$S5!#Lp%51!s['52f2!~C$4f@f0f1O2i291!#7f$9S53Q44!~66iO1!vt&!sL$4fAQ3sQ4yQ!u;%1I!u;%1eS55O1S56!#4:/!sd$!#475j!s|+000S57f5!th&F!th%!tc'8Q44Q4D!tL'9fGQ!t5%:Q4Af8!s[&K!s[1;!s[$>!s['<fL!s[&=Q4;f;!s[&P!s[1>!s[$8!s['?fQ!s[&@Q42p-0!xr$!s%@34g01DeS5Ag01EQS5Bg01F=S5C!#AW$FfS5D!sR$v!s%63gO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO2S5LQ!sw$Q!sr%3gO2S5M!s4&1wO2S5NO3S5OO3g01GOS5PO2S5QQ34Q5AQ5B!se05JO2S5R!s:1FO2S5SQ!sn%TO3Q!si%U!si91vQ5KO1S5VO2S5W!sq1EO2S5X!sq&Y!sq+Z!sq4!uL15GO2S5[!s^&\!s^+]!u<:HO2S5^!s:'X!th,1wO1O2S5_O3S5`!sn+a!sn'!s/+!t`+]!sA4!s/+!uw+Q!sS4Z!s\=!ty+!tn/!x0/fO2S5b!s4'`O2S5cO3O3!t|+d!sq'd!t4;g01H;S5e!w_3!s%%5VO1S5fO1S5!y{$hO2S5i!sR'SQ5MO3S5jO3S5k!t~+g01Hg!s-%IPQ1!#V-%!wW%l!sI+J9S5m!s1&b!s-%KC!&~\$2S5n!y9-hO1S5oO2S5pO3S5q!x/1IO2S5r!s:'m!s+$nQ5XO3S5sQ!v-'!v0&O2S5t!v}4L!w-4_!t}&u!vj-v!s^'eQ!uc-Q!uI'Q!tg,!t\+s!s/'MQ5bO3S5w!t\4x!t\Fb!s/'c!te&y!xS0z!si'!uP+!ty/!vJ/!~P${!s:'RQ5rO3S5|O3!uE7!vi+iO3S5}!sp1!z8$~!sQ4LO3S60!ul-_O3S61!ul362!{m4!tx+~!vd-^O3S63!tmB{O3!s:'W!sC4RO3S64!vg-!t_$5!t_46!tV'U!vb4t!tz3!u4,!sJ=!y;E!u^+s!tc&7!ta28!ta4!vB+!x1+X!yn$!v?9}!v4=MO3!tC$!t@29!t7'!ss+pQ!#6y+6:!sE4iQ!#6`+6;!v='!sN'!s8Q!seb!tk+!#4x:oO1S6<O1S6=O1S6>O2S6?Q5j!ytB!sl'6>O1O2O3S6@!t/06<O2S6AQ!x,4B!tq4!s84!tz26=O2S6C!xS-~O3S6D!tpA6?!{f+6A!xj,!}'6E!t`4E!wL=!sSG!uY>!utF!t^~!t^5!yka!t^6!swb!|y+!~;'!~M,!#3I'!#7u3!#655!#8A4!sw+6!sS3!#4f>!#9:'x!sJ=!#@/4!#?ED!#AU6!#A:'U!s\=!#AUF!sJ5!#BE-8Q5AO!{k+!s$~!s$~!s$~!s$&g01KaS6F!vK$g01LAS6GQ1@Q!s+4g01L_S6HQ1@f:O2S6If;g01M=S6JQ1@O1O4f4Q!sF%8O2S6KO4f2!sh'!s=$6O2S6Lf;Q!sX+O4f1!t95!sU&;O2S6M!sU/f5!sA&9O2S6NO4f3!sX07O2S6O!t/1O4S6Pg01M[S6Q!s<$g01N9S6Rg01N]S6S!s;'OHS6Tg01OgS6UQ6Ug01PGS6VQ6RQ!sL&Q6TQ!sB$Q6Vg01PgS6W!sB:QKS6X!sB;oS6Y!vr%RZS6ZQ!#GK%S6[g01S=S6\Q!s<%1EO2S6]O4g01SdS6^O7O6S6_Q2>Q6UO1Q!t29Q!t,'TDS6`!so$4O2S6aQ6\g01TgS6!#HB%UJS6c!v`$[Q!sP&SQ15!#;3$!s8'UO2S6dO3S6eO4Q!tS$8S6f!tS,!v?8!s=<!u4I!t]-!#J3$6gQ6\Q!u/$Q!u&36!t}/YO2S6hO3S6i!t}-j!t}[!tr@]g01UmS6k!tK&2!zB$l!tF&S6m!ubJ]g01VTS6n!sn&3JO2S6o!u6-p!u6Bg01W;S6q!u;V!vq%a!z2'WO2S6rO3S6sQ!uO+13O2S6t!t_&!swBtQ6n!s}'s!s}&3jO2S6uO3!uJ'7!wWD!t2@h!x|$]!w0+v!sua]!u%$g!uV'!yBZW!tHV!v}%2!{M+w!uO0O6S6x!t],!xM:!s=:mg01W_S6y!sE7f=O6O7Q!yHX!u&%TO2S6z!t}$!zh'!tpS!wZFw!xQ+{g01XCS6|!srV!zK%wQ6zO3S6}!{?$!#6w$!{?$~!{?I!sX%5O2S70!si$!tk+71!{9$!seA}Q6kg01XgS72!sv,1IO2S73Q11Q29O1O3S74!|3+!s$$8!{Ba!~>2!$,;42Q!'Y82S7!u[$6O3S77Q6kQ!ta+!tYD!xX]a!vk+8Q!xSW!tx%!x:J!x/&!tB,9O7O7S7:!w2ad!#4E07;!vN[!{K]g!xW-oO1S7<O2S7=O3S7>!uj0!vlHg!#7V+!u8;!#4ND!x;W>!|o0!|hF!tz1!yV]!tAPa!}`/8!|,/!{nZkQ!#<T'S7?!sVBtQ6nQ!#3R$73Q19O3S7@!t`+S7AO8!s$/S7B!s1'g01YJ!t%,VO2S7Cg01Ylf0f2!#t#$Z^S7Dg01[>S7EO2Q1NQ!s6%^f0f2O2Q7EO3dg01\J!z-$Ef1O3O4S7Fi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__x!#po$>i2?4__x3!s4$?i2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x6!s4$Bi2C4__x!$1C$Ci2D4__x8!s4$Di2E4__x9!s4$Ei2F5__x1!$$:$Fi2G!s5$!t\%Gi2H4__p!s4%H!#r-G4Qg01\iS7G!#tU%7H!#xZ$f4!#{D'f;O2S7If6!#{;,7JQ!sP17If:!sF/K!#uy$f8O2S7L!#ut$f:O2S7M!sI'N!$7:'f6!#CQ$7Of3!$77$3!sz$OQ!$6n&!t9&<!$%~$7P!sw&7O2S7!#z\%f7!$B#$!uA'!t+$!#y,%f=O2fBO!$Ch+f;f>O!&o50!tx$!'9T,8!un%!';w/!sJ$!'9]'7S!&o:5!sb$:Q!#:3$U!'+X'!t2%!s3$!t/';!sK&V!t0/;!uf0>!uf&W!si$!s_'<Q7<O2f=!s[%1Mf=!sp$f<!s`-;!v'6L!sU,<O2S7Xf<!si+<f?O2S7Yf=!sk%!sR'>!ts&Z!sR'7Yf>!uh/!uU&D!uU+Ff;!$Gv%!sG%!s+b12=!s+$!#{1$?!s+$@!s+$A!s+$B!s+$C!s+$!#|2$E!s+$F!s+$G!s+$H!'16$2@p+034!&uV%S7[!$%[$32!#R1$7\!s6&6!s6&]!$#T$!s6+^!#}u-34O1O2S7_!s}-!sU%!su'`!&vU-!sU'a!sH$!s|$p+031fYfDfJf:fXfcfgp!$f&&mp!$R^&5p+02:OGi2I7__arithpB212Ii2J7__sat17!s7$Ji2K!s7&6!s7$Ki2L2z!sT%Li2M!sC&5!s7$Mi2N!s7&4!s7$N!sN'O!s=&3!s7$Oi2P!s7&2!s7$P!sN'Q!s=&0!s7$Qi2R6!s7$9!s6$R!sM'S2H!sH%Si2T2H!ti%T!yJ,!$9N$fJ!yJ&S7bei2U3H!s~&Ui2V2H!sz%Vi2W2H8!s2$Wi2X2H!up%X!sz%i2Y2H!uT%Yi2Z2H!uO%Zi2[2H!uD%[i2\2H!u?%\i2]2H1!s2$]!tp'^1H!s1$^!u;-Qi2_!ub&!sT%_!s+$!v#%O!s+$!v[%M!s+$K!s+$Ji2`!s[&!u#%`i2a5cstr!uN%ai2b4cstr!s4$bi2c4ESB!sB%cQ3tQ3pQ3vQ3wQ3xQ3yQ3{Q3}Q40Q43Q47Q49Q4:Q4<Q4=Q4?Q4@Q4BQ4CQ4EQ4FQ4GQ4HQ4KQ4LQ4NQ4PQ4UQ4WQ4ZQ4\Q4_Q4aQ4bQ4dQ4fQ!$4w%kQ4lQ4mQ4oQ4pQ4qQ4rQ4sQ4tQ4vQ4xQ4wQ4|Q4~Q50Q!$04&53Q54Q56Q!$-[&58Q59Q!$-7,5;Q5<Q!$,k,5>Q5?Q!$,G&!#:BG!s%%!#d^%!#mu'~!#rO,7c!sE&!s/>!s`,WQ5O!s`+d!s`E!s/,d!sr4LQ61!sr+e!t97!$&o'7f!sE'e!#tD,!sm'5RO!#ut9q!#rH3W!#pV'5RQ5M!#dP&!#pM&7g!t~'!s/+!tI'!tq+!s8,!sS=!tZ,!#~e'[!$$5%!uH&h!sP@w!sP-i!t''h!ta=h!tX4!sS>!w~5h!s8=!sS>!tg4!#o`+!s/a!#yr/!xs,j!t>'!s/~!s/N!udk!s/k!v>~!v>~!v>E!z/>!#3e4!{1?!sS5!~15!|W>!sS>!}Y>!#3Wi!}t?!#6tE!sSB!#vE~!#vE~!#vE~!#vE4Q!#v@%Q!#v;9!#tN%<O2f=Q!#v-/I!#u|-Kf6!#urI=!sp25Q6M!#ue-Nf7!#u[17kQ!#uV%!#qe~Q1XO2S7lQ6\Q!#s3-7m!#s3~1@Q!#hU%!#rO,7n!tADp!#cRwbQ1@Q7lQ6rO3S7o!#Zp/!#ZmF!sg&oQ!#p;P!#ofgz!#\h'p!#oi~!#oi2a!#oY27q!#oY[Q!#oT9?!#oTbmO2S7r!#oT^!#iMY!#l-'7!yh$s!#i[0!#i-$!ul;@O6!#bz&S7t!#l&|7!#{9&!uX^7lQ!#n/$u!#l5S!tM+!#c}$!{rD!#k]E!#sk_gO3S7w!th$o!~YI!#3<'!#l%$[O2S7xO3!#h_/O7S7y!#mf~!#mf8zQ!#mS$z!w00!w]B!x2%z!#4n+!wP;q!#mSwz!#oONs!tz4!tAWu!tAT!zt0!#mS0!wtWt!#{u/!tOBw!#:6/O7S7{O8S7|!#mG0!s$%Q7CQ7FpB212:!s+$;!s+$<!#ku$!#km$!#ke$!#k]$!#kU$!#kM$!#kE$!#k=$!#k5$!#k+$!#j{&d5__x1!#lZ$di2e!s5$!#l[$e!#k9$i2f4__p!sI%f!#X-P!#jm'6!#k?+=O2S7}f8!#jw-~!sP27}f<!sF-8!#hQ$Ef!$s4'f<O2S8!+`2%S8!#f,'Mf8!#k<$83!#k</83!#k<+7!$l~%f9O2S84!tF&9!#k/=?O2f!'Ec-f=f@!#k/'7M!#h#+:f=!'zF0:O2S85O2O2fE!#h/-S86Q1CQ81!#iw/5!sc1<!sX%S87!tE&?!#jX$88!t@/;O2S89!#iM$!+^s/>Q1[O2f:O!%1|&!#iu,!v]$:f?!sS+?!#j1$8;!#j#$!u^'!t?&<!#k:8?!#kz$>!tA,fAO2S8=f?!#k70@!#l:$!sO&8=f@!#k42LQ1Ff;!#l&/=O2!#mP$!#k,[!#k9rd!s+$e!#kE$!s+$f!'u[&p+031Q7aO2S8>!#p/$7[Q7\Q7]Q7^Q!#jp/7`Q!#jQ3p+02np+02o!#j[8!#jV,h!#j[$J!~c$I!#eo$!#e{,L!#f5,N!s8-!#fS$P!s8-Q!s+$R!s8-S!s+$T!wU&Jp+02`!wX'!s3$p+02_O2fJO2O2e!sT$U!s+$V!s+$W!s+$!#i1%!s+$Y!s+$Z!s+$[!s+$\!s+$]!t>-!#hf/!s+$!#h[G!s+$`!s+$a!s+$b!s+$cO3i2g2HxpB012g!s+$0Q1@Q3k!{<$=p+02QQ1Of1O1O!vu$R!s4+!'c8,1!%BD$UQ1|!sX$p!%1|&!%1w+!+YC$g01]FS8?!%19%Rp!%5X$]!%Tt$!${6&!s`$!|]$O1Q!sS+S!sS&!#pb+2MO1O2O4!|}&!s}1NQ7<O4O!%7H&R!tg+!%2[$!sI$p!%3y5O9f!sq-T!sI$!tp8L!tp4V!tb$!tp0P!tp9U!t\$!tp+!t#1M!t#4W!t|$!t#0Q!t#9!tQ$R!t#$!uo&V!t>+!uB$!vd$!v'$!u~2M!%6Q$!tV-O!tV4Y!s^$!tV0S!tV9!sP$U!tV$g01^HS8@!'iD-!sF%V!tZ+U!+dJ&p+02WQ1i!t%&!t>$O3S8A!sE$^!sa+RQ1_!si+QO2Q1!|~$!uT$PO2O4S8B!sY$s!sY,!sz%3S8C!w83Q!u`&S8D!%8n+Z!t6&!+Qi9p+02TO1O2S8E!+Qo'!s;+!+Qr&S8!+Cm$j!uG&!s3$zQ1{p+02Xp!wW0QO5S8G!sH$|!u++!sE-p+02VO5S8H!sJ$}p!va0!sE$SO4S8IQ1k!t$33S8JO2S8KO2S8LO2S8MO2S8NO2S8OO2S8PO2S8QO2g01^cp!uu'!wm3p+02:!ua$CQ1Dp+02W!%;I-!s7$!#;x%RO2O2p+02Nf1Q!%:}1U!%:}'V!%:}+!%7g+!'kw$8S!s8,V!s8%TO3S8UQ!%:s>!%:$'UO1Q8S!%9c%8SO2!sq,Q8T!s>'T!%9{&CO4S8VQ8U!%9V+!tC&W!#@h$!sR$S8X!sF,X!sF%Y!sF&!t{+X!%9v%8Z!%4=%!&U4$S8[!sP%!s9$!%4=4!%/r0!yU'\!#xBG!t6%!%&4%8]!t6,b!t65!%tG$S8^!t93_!%5P/a!u:%`!%5P2!%|Q'!%$<1cO1!u45a!%5J5d!%5J58b!%5J;d!s~2!sU$c!%0G%!&1\$S8d!%0G/f!%0G2f!%+v&!ux%!s5%S8e!#G^-f!%0T%!sC'g!%0T5!%pa$S8hO2S8iQ1FQ8h!w|0S8j!%0W%!sQ'k!%0W/!%,G$DQ51!%0W08l!%0W%!%,o%8m!%0W2!%}M%!%0W,8n!%0W%!sA%S8o!%0W2j!s?&p!s3$!s_,q!%0W+!sI'reS8sQ8r!vv&!u4't!vv0h!vv3!us'!uN$!t-,u!vi&!uC'v!vi6!u''wO2S8x!vi$w!vi2y!vi&!sQ'z!vi08p!#GH%p!vi2{!vi&!uQ'|!vi3!%ij$S8}!vl0~!vl&!sD&90!vl3!%gU$S91!s3$!s_+92!vl,!sI'3eS94Q93Q!%3u4!%uY$S95O2S96Q1FQ95!un&S97Q!%3q-7`!|w%7`!sG+8!$&V'!%3N633O!%3N-99Q!%30033!}r-7!%Es+9:!$'DXQ1!#R3B!#qT$!$%#'6?Q!$rC9!$sr'!$rt+}!$w_59!$mv&!$w_/!#|U'N!sR+S9<!sP&!sY+!s85!sk6[!s/'b!%#g$9=O3S9>!s|+?!s|4?!s/4;!s8=!tcF!sSQ!t^~!t^~!t^~!t^~!t^9!%$:-6!%$/B!%%A&64!{C7!$4S4!%/H'R!{C1A!tK4iQ!%-\:!$2^'!%&&&60!tK7B!tK4W!tT-!tK/C!uy'!sY>^Q!%11$!sY&D!sY3!s85!sk9!s/%bQ!%3f$!sv+E!vH=S!tH1F!t6'!v{5WQ!~7-G!tpE!s86!v%5!$y1W!sw,!tU+!t}'!u7+!s\6D!tLE!tp5!yR+!t1,@!sA4!uW4!u&?D!sJ=!wD4!w-5!vPcC!t^<!s8?!w-=!yr+!xxb!w-0!$,r~!$,r~!$,r~!$,r>P!$+0C!$w9Dj!$&3~!$&3=g!$%}S7>!#r-+!$%P_!$dC&!$^e+<!vv%kQ!$^j'!t0+!$^_+!#pE~!#p#$!#D[G7JQ7KQ!$Zu&f5!#nT-f5Q7!#lR%Q1DQ1Mf6!%u=,8<Q7!#Kn%f8!#n[=>O2S9HfCO!#n^,<f?!#n^'84!#kN+9f<O2S9I!#m|-9O2S9J!tS'9I!$Z]77V!#iJ$87Q88!t#$!sy$7X!#lB&7Z!$Xs%7P!#mB58:!$Z7-f@O2S9K!#n$&!sH%;!sH'9K!#mT$!$YB6<!v[%<!$YBn!#T0&!$YHq>!$YH&9L!$Y8%!%}u$S9M!s6&!%+c%9N!$Xq%!s6'O!#Lm/>O1O2S9P!s}-!sU%!su'Q!$YH/!sU&R!sH$!s|$p+03;!#mk,lfmfqp!&7[%!&,>$;p!&#6&DO!$UA$!#mmx7b!#mI~!#mI]Q!#^d$8WQ8XQ8YQ8ZQ8[Q!#]>I8]Q8_Q8`Q8aQ8bQ8cQ8dQ8fQ8gQ8jQ8kQ8lQ8mQ8nQ8oQ8qQ!#W:$8tQ8uQ8vQ8yQ8zQ8{Q8|Q8~Q90Q92Q!#Sp'!#SE$!#S&,!#R_$!#R<Z!$VZ]!%K<'SQ9=O!#Ec+S!sP4!$Tp'[Q5OO3S9!%[Q'9!%=9&9U!t-=XQ61O3S9V!s\+W!s\'W!s\4!%M^'MQ!%O>$!sY&X!sY3!s/,!tR>!%X&-!u0$!$YD'9!%?L&!s/,!t$5!tC>!se4!uo8!vw0[!sY'[!sb=!#J@'r!$W'/9\!tO4\!ts=\!s}@!$WX,9]!st4!s/+!sA5!v55!td>!w[+!ye46CQ!yW-^!sN'^!sN4AQ!yI-_!sN'!s/>!sr>CQ!xi-`!sN'`!s{F_!sS4!s/>!snY!u-4!udY!snl!v>~!v>~!v>E!zI'!z[,!|eX!|D~!#3\'!#32<!#4^j!#654!swQ!se5S!#PQ~!#PQ~!#PQ~!#PQ?!$U[D!$TWD!$S^~!$S^?z!#PQTz!#PQL!$JQD!uLD!$MvD!$K_g!$C]D7u!#R52!t<;y!t<al!$Ke/!#SK+!$Dt7!#SY~!#SY%d!s+$!$Df%!s+$!$D^R~Q80Q!$CU&f7!#St/7!#St+7WQ84Q86!#R-&DQ89Q7ZO!%,_-!#S1$a!$@6$!$AO/?!$AO$;!s9&f@f!&NK&!$@>,<O2fA!sY+A!$@O$@!sY$88!$AE8A!s\%@!s\+@fCO2S9bfAO!$AE/B!st+Q1DQ9bfBO!$AE6=!$B8/?!%/D$!#S<o!#SBl!$AQA;Q9R!,81&9LQ9MQ9NQ9OQ!#Rv/9QQ!#RW3p+038p+039!#Ra,!#R_-!#RZ'31p!$B1&4!#Ri$!#Qs$!$AX~Jp+02jO!$AX,jp+02i!$AX~!$AXg!}S$!$AR%O7Q8@Q8AQ8Qg01`5S9c!}E$ip!$8G$!s3$rp+02Xf0p!$6x$i2h1z!se$hp+026!$:|0?O6!sy$BQ8Pp+02F!s4$CQ8OQ9cQ1a!&Oi%!t&$a!|Q$!$:>'!ve&S!$O+$9dQ!&PK0f0O2S9e!&PF1!s\,3bO2S9fQ!&MD7!$:x$9g!&MG-!sa-dO2S9h!&MJ8!sa&iO7S9j!};%0129!uE'c!uE<!u84!ur&!'m4$7S9k!sW3!u3-!u_$!t>7d!t>1!sk@!ux/!tD&!sQ0!uh-9eO7!t;-8@!sO,!'vN%2R!w_&l!uM9!vF&m!wg2!sd,!wg%n!uZ-gO7S9o!sR8!wX$p!tn-!wF$qO2g01`SS9!zS$!$=j$Q!t`/9mQ9lQ3jf?f9!$==2S!$=='T!$==6SO1O1S9s!s8,T!s8%tO3S9u!$==HSO1Q9s!$<}%9sO2!sq,Q9t!s>'t!$==&AO4S9vQ9u!$<u+!tC&w!#df$!sR$S9x!#]w%!$;_$!+6C$S9y!sJ%!s9$!$;_4W!$4-/!s+%S9z!$<oM!&A=%9!&Pr,`!t6/4u!t+3|!$<b/_!y%%}!$<b2`!$<b9a!$<b59~!$<b5b!$<b5:0!$<b;b!$<b5:1!$8j%!&Ag%:2!$8j/d!$8j2!$?M$O2Q8!&F'-:3!$8j%!$?l%:4!$8j5!$=l%:5!uk%:5!w_0S:6!$8g%!sN'7!$8g0!&F'%8!&F'1:8!$8g%!$=x%:9!$8g2!'/X,!sZ':!$8d%!$;W%:;!sZ,51p+02h!sR,<!$8W+!$;@%:=eS:>Q:=!#dUG!$8{4!$:&%:?!v#&!&hQ$O2S:@Q!&Ek33!&u,$S:A!sT&A!sT+B!$9,@1!x]%S:!#@F$9S:D!$9021!z@932!y@/S:E!$9?\!#S#%!#y:+HQ1@f1O2S:F!#yDC!%_o\!#Nc+!$tD83O6O7S:G!#KD+!s{Ck!#wn&t!$|F$:H!#OA&!#JrF!#vi'!%OY&0!-E5$S:I!x$'Mf1!#9P$:!&Vb-!#Ep&Hf0!#Gd'p+03:!$dZ2!s;$!w{$+03!&ol$O!%F\$!#D,y!u+&!{7%!u/%K!#Cv~!#Cv_S:LQ!#9W$9wQ!#9='9yQ!#8WI9{Q9|Q9}Q9~Q:0Q:1Q:2Q:3Q:4Q:6Q:7Q:8Q:9Q::Q:;Q:<Q!~}P!~U%!~,-!}_%!},X!}&7!|xF!$$NEtQ76!$$C%!%jh4!sfE:HQ6uO3S:M!$%-/!|LC!|C$DQ1Mf0!{X&;!#K3&Q:JQ3jO2!&bX,!|?%f0!{j+5O!%O<$!{j}MQ:K!%xi$:N!tX$!{h~!{haO!#734!%6_$!y4,!#5[D7!%2/&!w};Q44f!%Qf$IS:P!}'~!}'~!}'s!vu?:HQ6kQ!#9D'!{tM!#6q$QQ:Q!{d$!{^,O!%W5$!{Y|:KQ!#88~!#88ag01ahS:RQ1DQ3!'wZ%!}^%1MQ9lQ4SQ1Ig01bBS:S!sH$!$g0$!#Aa$TO2g01b_S:U!'#6$:VO2!s`&!~C%!w<$X!{>~!{>~!{>~!{>4!#9+%!#8J'cQ1@Q73g01c?S:!sI%!&/}$aO2!%x>,!&+r$:Z!#mO%7!$;/%:M!|/QQ1MQ:QQ:TO2Q1I!x2%:Q!x2&[!|@~!|@7!t]&K!t]-:N!|P~!|PaQ:XeO3O@Q8@Q9oQ9qQ!#Ve0!#Wa/!#Ve%;f9Q:LQ:OQ!#8B~!#8B~!#8B~!#8B8!#Jn+!{n%bO2O3S:\!{OO:Q!#8[$3bO2S:]!#8X~!#8X8!#Iw&!tO%^!{;~!{;c!#8`$c!#8`2n!#8`$Q:S!sC$!#8[-_O2Q:VO2Q!#8C$`!#8C~!#8C~!#8C~!#8C=\!#8C'Q!#8>/cO2Q!#8-h]Q!wj$!#6O$!#7{~!#7{=^!tR/!#7{~!#7{b`!#7{$!#7r0!#h%/!#7r%:!#7r'!#JNe!xb&eO2S:a!#JYB!#VR$3eO2!#Ja&!#9B~!#9B~!#9B~!#9BFd!#9B$b!#9BWdO2S:c!#9B~!#9BA!tO$d!#9B~!#9Bgh!#9B2pQ4SQ3eQ:S!sC$!#9B-eO2Q:UQ3!'l'$!#9G$f!#9G~!#9G~!#9G~!#9G=b!#9G%:a!#9G0h!#9G-:a!#9G]cQ!wo$3e!#9G~!#9GAd!tR/!#9G~!#9GbfeO3O@O4O4!#|}%!$%2%CO6!#|[%!s7&DO6!#{c%!s7&EO6Q8CeQ8@Q8FQ8N!#}k&!%;o&!s3$!%<w,R!%<w&:gQ1ug01cbS:hp+02[!s|$!%<|8!#j~$i!$%m%!%<l,!#}s&Dp+01Ff0O!--]5!#~g$Q!$]c&2U!--]@!sU%S:j!#vo/!$#S$!&>N/!uE$O2!#l:-2RQ:jO2S:k!#l=02RO!$dH':k!$bs,!t|6V!t|1V!t|B!sU$S:l!t|0V!t|9S!t|2SQ:lO2S:m!t|2S!t|-m!t|+Q1uQ!wq%\p+02T!%Ao?!-pc0!s8+O7!'bE$4I!uX,X!uXB!'H=$:nQ4J!uI5V!uI2VQ:nO2S:o!uI2V!uI-o!uI-!t?7!'HS$:pQ4M!t?5W!t?2WQ:pO2S:q!t?2W!t?-q!t?&!v`,`!uo$!v`@[!v`4[!v`,!u&4\!sT%!xr-\!xr9Z!u62Z!sm0]!#;'&r!uE2Z!uE-r!uE+!t%1[!t%2[!t%0^!t%'s!t%2[!t%-s!#m'%!vF'd!u@$!vF@_!vF4_!z$/!tl+]!tl2]!sl0`!tl%!ti2]!ti,!s[%^!s[0!$'d%!u&$g01eK!t/0d!%GN$:tp!%V83!%\N$:u!sM$!t0%!#5z,_!%NU&1C!sw0e!sw$!st6!tb/!%C+%S:v!sY$!s2%w!sn0a!tM$!sn-!sR%a!sR%x!#q8'+01hf!,O~%!sf%!uB%_!tL/_!tL0!$,n%S:y!uQ-!sa%u!sa-!sE%`!v|'CQ:wQ:x!xe,i!tu%!xe?d!xe4d!xe,!uc-g!vS+b!u,/b!ss0e!u,%!sV$!u&-!x6+!vM&c!sh/c!sh0f!sh,!ul%!#N[$mp+02l!sl%!uD?gO1O2S:z!uG0!s;$!sb%:zp+02=!/?Z$!%N[,e!%N[2e!s}0h!s}%{!w/%p+02af1!$4y%!$/W&!$4i%!t?%2Q3|Q8x!$3v/:}!$5k<!$51,!+#a$!$5-1!'}X'!$,l10!vM&!t6-!$5'431!$5'4!sL&:C!$4i-!$4f%!'RQ$!$4c/oQ!$4c1o!$4c&!$16$!s5%S:~!$4p+!$4m%!+%G%4XQ:B!s?'[!$1;+Q!'WM33!'P1$S;!wX$DQ;0!$4L/!$4I$!sK&!$3j+7\!$4<,!$49$!&P,%!%Et13!'}m$!s0$!sV,!$4=%!sC&S;1eQ;1!$3n43!'|b$S;!up$FQ;!t1%O2f1!w:$4f9!'O-/;!$3N99!w}+129f:!'OB$;4!xa/39!xa::!xa/f!xZ%4f>!tF15Q59f?!s~&6Q4Af7!sO&C!sO17Q5<fD!sO&8Q4;!$S_;!$`/$!$l}+R!$l},OO!$l}';!'>04LQ!'Nv+;!&=>&!s/,9!s/3!'1<+]!sA4U!sJ<!'Ox5!tq+^!%=-/;;!tR4!s/+;!$b^J!&8,8!#[T$f2!$7;%4O2!&7Y4Lf3!&7L,7!s='Of5!&7E0!&7B~1!&$a$!'%q4lO3Q6z!&3j+8!$a,w!'$]$:O2S;<Q!&5bX;<!&/a$;=!ty'7S;>!t|D!&+0^76O3S;?Q6kQ;<!u#H;=!$_3/!%4da!st%!&vs~!&vs%!uT-|!tu[!&1aO!t?+O7S;@!uQ}!&&},S;A!$@X:9O6!wpc?!wph{!wFY?!wF1!'#l%!uF_!&B$%]!uF3!&sR2!$g5m!%;P<!&'\'2!#?{'f7O2f3!#?b,1CQ1Df6f!#<1$f1Q1R!#Ef/f3!$d\$7!#E`%\f!-]3%!sC$8!s>$!&mg&!%;208!#LK&!%:}&CQ7L!&#I,7!$<B-CQ!&oN/!$E7,!&oB&!u?$:!%<x$!#?R&f9O2S;BQ1Ff9!%:3b!$e]N!%9a/A!#VL%!%9N%!$Mg$S;Cp+03>!#GC-3!-_V$!s\,!#A`$?!#BE'?fIf@fHfJfOfPfXp!+8a&>p+02BOA!y5$I!#_S,!#__$!#aC$!#_q$_!s8-!#ag5Q1CQ9HQ1Ff>!vN&!#aX$!#a4kQ:|Q!#I51!#I%-lO1O2S;D!#I+2m!#CI8!#IY$!xC1S;E!$W45o!$W45;F!$W4;o!s~2!sU$G!#IL%!%eI%;H!#IO/m!#IO2m!#IO&95!$W4,;I!#IE%!%el%;J!$W45!#JV$S;K!#GC%!-/g$!t^'S;L!$W4%!sN'M!#Is/:~!|R%:~!$W40;N!$W4%!#K&%;O!$W413!+K+,!sZ'P!#Iy%!$U@%;Q!sZ,;0p+03!&&s'S;R!#Iu+!#KA&SeS;TQ;SQ4|Q98!#IS$!#IB:7!w;%S;U!#IE$S;VQ!#IA17!#IA98!wv/S;W!#ID$;5Q5<Q;6!#H[$!$u?>!#Fn2W!#Fw,!#Ha-!%&`&!s/>!%7M8!s/%!'m8'c!'b5$;Y!#G%%!t+%!%+;&!s/,!t+GRQ!sm%!sk&[!sP?!%<s-;!%-f&!s/,[!s/4!sJ8!#IN^!#Hq&4!#I0,!#I[&5!#I[6Kf8!sQ-3Q6L!#II];A!$YKL!'Ic&15O2S;]!#I>K!#Gbx!'5T$!#GTPa!#GTL!#An9!#C]8:O6Q!#E3G!uG@rQ6\Q;]!#C``!#ER<;!#ERF!'?6a!%,#%7!u:K|!t1[6s!xfH!#Mw%aQ!&R;5!#F5`aQ!%-J8{O!%-F~B!%-$LQQ7Q!#8M$!#F1%8!#F1,Mf8!/~O$!#F7-5!#F7$9!#EG'9f7O2f5!#Ec%f;!sQ,:!#F'+!&Ie$!#EE%9f:!#ED$;B!%+;$!#Fb1!#E},!%Zb+!t\$9O2Q7U!t]/9!&Lm$Mf;!%/50;!%/5$9!s9&f<!sN%LQ1F!&J=$Q1DQ9a!&J#$!#FJI!#Fbf!%,A$!%+{/!#<z$<!#Fn&!#oO&39!#F=$9!#=I/<!#=a$!#F},<!#F},<O1p!$^f%!&Gi$7fDf4fCfEfKfOfSp!+XX&op+030p+032OD!y}$I!#ER,!#FmC!ve$<!#Cy$!#ji,o!#E3$!'9V%!#G&e!%'Z0!#ig%!$sS%;^!#@r$!s9$!#ig%i!w`/S;_!#GX;j!#GX$!&5J3k!#GX9l!#GX6!&5J6m!#GX6!&5J<m!#GX6!&5J&!&/>%;!&5J0k!#GX+8}O2Q:?!#GN-e!#GN%!$t?%;f!#GN/9!uT&91!#GA1g!#GA%!#Hs&h!#GA/95!|>&5!#GA1i!#GA%!#Hd&j!$wO2n!#GA4k!$wO%!#HT&l!sZ,:!#l:$!sR,m!$wO+!#HL&neS;oQ;nQ4|Q:B!#GA@5O!#i],S;p!#G>25!#G>96!#G>0q!#G>6Q!$k\W!$tM,7?!$smO!$s\&!#j[$!#4$1!$sQ27!#3$/!#kx%!$s`1!%/;$+037fI!$s]/!~bJ!}2'o!~HhQ;^Q!}f2!#tO-;DQ;EQ;FQ;GQ;HQ;IQ;JQ;LQ;MQ;NQ;OQ;PQ;QQ;RQ!#MN6!#M$$!#LN-9Q!#nT,;7!xG$8Q4;!#;^%!$GL3!&{,,!#p|$!#H&'S;r!$qAh6wO3S;sQ!$qDT!s[&!$q6J!#?0$!#>@&DQ1M!#qI$S;t!$qA,f1f2O!$q?4!#;/$f0!yw0?O!#{#$3<fM!ya0!#YF[DQ8>!$q1,!#Y?l!$Lne:Z!#c`'!$Lc?!$D['!$Lh'!{J5;`Q;aQ;bQ;cQ;dQ;eQ;fQ;gQ;hQ;iQ;jQ;kQ;lQ;mQ!#5K6!#5$$!#4N5Q!$B~^tQ!#ox/!$BJEf0f0!#6e%!$B8%7!$B8/!xcKp!#?&&!#3Zhg01efQ:zQ1EO2g01fMS;uQ1D!s9/mS;v!s6'O2Q!sF&{!$I}$;v!s1+!#6\%!$&r,i!#?%$w!sF$S;!+b{$!-v[%2fQ4!$@Q+:SQ;w!$JZ-!$JW$!+Gw&1S;yO2!s_+;w!sI%f0Q;xg01gI!tH3!#@K%!u'%S;{!tH0g!tH3z!tH2!t;-gQ;zO2O2S;|!%>P2iO!%>P&j!%>P6i!u-%}!s8,j!s8%~O3S<0!%>PHiO1Q;}!%>8%;}O2!sq,Q;~!s>'~!%>P&WO4S<1Q<0!%>P+!tC%<!#4a$E!sR$S<3!sF,l!sF%!#>4&!t{+l!&Tg%<5!#E&%!#Ae%<6!#:v+k!#E&$96!#C{/<7!#:B0!$O<-!$/w8!'T~%<8Q41Q;q!sn'9!$/N57!#Dk5<:!sO&;U!#DT/<;!u1%3!+~D$S<<!u1+38!%A%33:!sL&=!#FC1<>!#EC$39!sG&?!#EC-3:!#eu1!sn&O2Q<=!#EM,<@!#EM$!t5+A!#eu43!+~L$S<B!#BR$<B!#EZ0<C!$0g%!sN'D!#EZ0Q!#EZ%Q!#EZ0<E!$0`%!%~y%<F!#eu2=!#EZ3<G!#eu%!sA%S<H!$0s2>!s?&I!s3$!s_,J!#f&+!sI'KeS<LQ<K!vf&!u4'M!vf0<!vf,9MO2!uD$!s|,N!v\&!u9'O!v\6!ty'P!v\&P!v\2Q!v\&!sN'R!v\0<I!v\%<I!v\2S!v\&!uD'T!#hw,C!vR0U!vR&!#q@%<V!sP,9!up$@!sR,W!vE,!&+/%<XeS<YQ<X!$4C5!%@M$S<Z!uQ&!+ku&S<[!%A35F!sT&\!sT&!+h~&S<]!+_x'A!$3'/<^!#J=8G!#J=/<_fB!$3N$<`!sS&!sM-!#JD5H!#JD/<a!$Y>=?Q5=Q42!$Y>+<Q5@!#j~'!#ZC/!#=M2!#E5b!#=d$!'wb'<b!#~K]!#ai84O6O7S<c!t#Dx!sHD!s_E!#eHO5O6!sXR6!sX=<c!s[;7!':-+!tw+<b!#`eS!#`A%i2i4__p!#XH$ii2j4__p!'rz$j!yF61Df!$?G$!~K&1Ef2!$#s$!#_T%3Q!&;m1!s<$4!s<3Cf7Q1Cf!&:f$!sp'5!0`a$!#_,$!{Q'Q1D!se%!#9@/!s+2!#^R0!#^-%!s+$i!s+$j!%d7-O!#Jl/R!#;v$dO2S<e!#KX%NQ1@Q<d!}60!-\1$!$$E+!s=/Q!#_>'R!$VT,LQ1DQ<e!#Rg1OO!#Rg%OQ<dfXfafmp+02CO!wu%!$aS^!#Ee$Q!s8-!$aS-!uj-C!uj%f!vu$!'#%~!'#%ak1l!zH$kf0O1Q;vQ!#F~%Q:RQ;{Q;|Q!#C$$<2Q<3Q<4Q<5Q<6Q!#AlI<8Q<9Q<:Q<;Q<<Q<>Q<?Q<@Q<AQ<CQ<DQ<EQ<FQ<GQ<HQ<JQ!#<f$<MQ<NQ<OQ<QQ<RQ<SQ<TQ<UQ<VQ<WQ!#9k'!#9C$!#8s&<^Q<_Q<`Q!#7^W!#7RE!#UJE!#UP'!$iy$Z!$iy&w!$iq,Z!#nP$;s!#NMG!#U14Q1Mf0!#J10f1!#J01!s4+Q;t!#O,&!#U>'<d!|2&!t6$!{s}!#L-%3@!#L-1<f!t|<!sW'<fO!%mm~!%mm`Q;|eO3i2l1!#i<$lf0O1i2m1sn200112m00021112k1112li2n2s!#V/$nO@i2o3AP!#@W$oi2p3AP!+';$p!,6a$!sj$0!s#$12!s/&i2q2a!sh%qi2r3WHI!sY$ri2s3WLO!s3$s!sf'1!sf4!sF$^i2t4WLEN!s4$t!t<+1!sT;u3WB!ti%u!sS?!tc%v3WNZ!sS$v!#R2%!$m]%BO6Q8FeQ8@!'&$,8Mp+02>Q8@Q8GQ8LQ9c!#Q_+TO1!s3$Cg01gcS<g!'&Q%Y!%qM$SQ1]O5g01i1S<h!sB'Q1h!sb&p+02RQ8EO5O2i2w1b!td$w!t1$!/~P'!t6+!s8'CQ!t6,!tV&U!sr%!t>%S<iQ!t<,!tX%!t4,x1!/bi$x!$p37CQ!sc0!tM&U!'6S'x!%rP%O!,bK&9p!-9I$!vf3!s_%!s7&@O6!%kN+p+02AO6Q8G!$qg$HQ8K!tZ:!'1^'Z!uT+4Q1CQ:g!sA,!$qh%:i!'2<4!s\$W!'4m%O!%pR,!'2^0R!s~+8D!sc2RQ:j!s~'S<j!s_2V!t%$S<kO2g01j@S<l!sc/!t'+f5p+02K!%w|$<jQ<kQ8DQ!sS+[!t=0f2f0!vC%LO!+6%$vQ!s~6VQ7<!xI%KO7!$v2$!{14H!w#%IQ8J!w#:!#?{$8!'3z%!#vK,!w2$2p!$mY&Q:g!sU,!sH%X!$cY'!s_2:iO2S<m!sJ$!#A0,!sE%T!s~+!s\&!sO%T!#Ci-!yp/Z!uM6I!s8$=!$U>$!s$/!'9A%!v>$Xp!':/&!'9P+!'4S1PO9ei2y2W!~k%yi2z2WW!s2$z!#57<!#3y&{2WS!s2${!sR?2!sR$|3AG!$C0$|!tr&!':o,p!'=t/!'?q+!,Nf$!tr$}2C!$&7$}i2~2WK!s2$~!#5mC302LNpB0130!sR=i313PVH!sM$1i323PV8!s3$2!uzD333PV!s3$33!sSE44_H!'QM$34!u1E54_H!+>/$35!sTE64_H!+>l$36!sTE73_H9!sS$7!sSE83_H!v/%8!#:T'!sS<93_H!}k$39!sSE:3_H6!sS$:!tUE;3_H5!sS$;!sSE<3_H4!sS$<!sSE=3_H3!sS$=!sSE>3_H!x2%>!sSE?3_H!x1%?!v+E@3_H!x0%@!sSEA2_!zp%A!tT?!#B-$013Ai3B2WP!s2$B!t+EC2WE!sR$C!uZED3S!#@p$3D!sSEE3S!#A8$3E!tTEF2S!z6%F!uZCi3G2IV!sR$Gi3H3APt!s3$H!s_+!}K<I3WRb!sS$I!sSEJ3BLK!sS$J!sSEK2RG!sR$K!sREL2W!#4V$L!sREM3ARR!sS$M!w7EN2SC!sR$N!sREO2GZ!sR$O!sREP2ZS!sR$P!x6=i3Q3IV!|;%Qi3R3RG!s3%Ri3S3EHD!s3$Si3T3EWB!s3$Ti3U3ES!s3%Ui3V3E!v7&Vi3W3E!#8T$3Wi3X3E!#8U$3Xi3Y3E!#86%Yi3Z3SC!t6%Zi3[2A!{0%[i3\2A!vV%\i3]2K!|z%]i3^2A!s2%^i3_2WM!s2$_i3`2A!x/%`i3a3SA!yj%ai3b1k!s1$!#F+$9i3c1h!s7$ci3d1W!s1$di3e1!vA%ei3f2s!ta%f!sY$m!s+$hi3g2pv!s>$gi3h2HA!s2$hi3i1L!s1$ii3j2m'!s2$ji3k1!s`$3ko").
Qed.

(** ** SEQ across the same update on both sides *)
Lemma seq_upd_sanePu : forall s1 s2, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (iset_sane s1 1) (iset_sane s2 1).
Proof.
  intros s1 s2 SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HV).
  split; [unfold InflateIeq.icoreq in *; ispPu; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact LW|]. split; [exact LE|]. split; [exact LB|].
  split; [exact LD|]. split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact A4|]. split; [exact LN|]. split; [exact CL|]. split; [exact CD|]. split; [exact WD|].
  split; [unfold InflateIeq.WDW in *; destruct WDW as (W1 & _ & W3); split; [exact W1|]; split; [reflexivity| exact W3]| exact HV].
Qed.

Lemma seq_upd_wrapPu : forall s1 s2 v, InflateIeq.SEQ s1 s2 ->
  (InflateIeq.live_check (iset_wrap s1 v) = true -> InflateIeq.live_check s1 = true) ->
  InflateIeq.SEQ (iset_wrap s1 v) (iset_wrap s2 v).
Proof.
  intros s1 s2 v SQ LC. unfold InflateIeq.SEQ in *.
  apply (InflateIeq.SEQX_mono (InflateIeq.live_check s1)); [exact LC|].
  unfold InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HV).
  split; [unfold InflateIeq.icoreq in *; ispPu; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact LW|]. split; [exact LE|]. split; [exact LB|].
  split; [exact LD|]. split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact A4|]. split; [exact LN|]. split; [exact CL|]. split; [exact CD|]. split; [exact WD|].
  split; [exact WDW| exact HV].
Qed.

Lemma seq_upd_hold_bitsPu : forall s1 s2 vh vb, InflateIeq.SEQ s1 s2 ->
  InflateIeq.SEQ (iset_bits (iset_hold s1 vh) vb) (iset_bits (iset_hold s2 vh) vb).
Proof.
  intros s1 s2 vh vb SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HV).
  split; [unfold InflateIeq.icoreq in *; ispPu; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact LW|]. split; [exact LE|]. split; [exact LB|].
  split; [exact LD|]. split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact A4|]. split; [exact LN|]. split; [exact CL|]. split; [exact CD|]. split; [exact WD|].
  split; [exact WDW| exact HV].
Qed.

(** zlib 1.4: SEQ does not read the requested wrap, so the two sides may store different values *)
Lemma seq_upd_reqwrapPu : forall s1 s2 v v', InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (iset_reqwrap s1 v) (iset_reqwrap s2 v').
Proof.
  intros s1 s2 v v' SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HV).
  split; [unfold InflateIeq.icoreq in *; unfold iset_reqwrap; ispPu; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact LW|]. split; [exact LE|]. split; [exact LB|].
  split; [exact LD|]. split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact A4|]. split; [exact LN|]. split; [exact CL|]. split; [exact CD|]. split; [exact WD|].
  split; [exact WDW| exact HV].
Qed.

(** ** isk_ranges / isk_inv across the two updates *)
(** walk a conjunction hypothesis and the goal's conjunction in step: each piece is the old one, or by lia *)
Ltac conj_mapPu H :=
  lazymatch type of H with
  | ?A /\ ?B => let H1 := fresh in let H2 := fresh in destruct H as [H1 H2]; split; [first [exact H1 | lia] | conj_mapPu H2]
  | _ => first [exact H | lia]
  end.

Lemma isk_ranges_sanePu : forall s, isk_ranges s -> isk_ranges (iset_sane s 1).
Proof.
  intros s RG. unfold isk_ranges in *. ispPu. conj_mapPu RG.
Qed.

Lemma isk_ranges_wrapPu : forall s v, isk_ranges s -> -2^31 <= v < 2^31 -> isk_ranges (iset_wrap s v).
Proof.
  intros s v RG V. unfold isk_ranges in *. ispPu. conj_mapPu RG.
Qed.

Lemma isk_ranges_hold_bitsPu : forall s vh vb, isk_ranges s -> 0 <= vh < 2^64 -> 0 <= vb < 64 -> vh < 2 ^ vb ->
  isk_ranges (iset_bits (iset_hold s vh) vb).
Proof. intros s vh vb RG H1 H2 H3. unfold isk_ranges in *. ispPu. conj_mapPu RG. Qed.

Lemma isk_inv_hold_bitsPu : forall s vh vb S W, isk_inv s S W -> isk_inv (iset_bits (iset_hold s vh) vb) S W.
Proof. intros s vh vb S W IV. exact IV. Qed.

(** zlib 1.4: neither isk_ranges nor isk_inv reads the requested wrap *)
Lemma isk_ranges_reqwrapPu : forall s v, isk_ranges s -> isk_ranges (iset_reqwrap s v).
Proof. intros s v RG. exact RG. Qed.
Lemma isk_inv_reqwrapPu : forall s v S W, isk_inv s S W -> isk_inv (iset_reqwrap s v) S W.
Proof. intros s v S W IV. exact IV. Qed.

Lemma isk_inv_sanePu : forall s S W, isk_inv s S W -> isk_inv (iset_sane s 1) S W.
Proof. intros s S W IV. exact IV. Qed.

Lemma isk_inv_wrapPu : forall s v S W, isk_inv s S W -> isk_inv (iset_wrap s v) S W.
Proof. intros s v S W IV. exact IV. Qed.

(** ** the stored int: a cell is its value mod 2^32; the values inflateValidate stores *)
Lemma cell_eqm32Pu : forall (m : mem) a v v', MemRel.cell psegs m a 4 v -> v mod 2^32 = v' mod 2^32 -> MemRel.cell psegs m a 4 v'.
Proof.
  intros m a v v' C E. unfold MemRel.cell in *. rewrite C. f_equal.
  rewrite <- (Z_to_le_bytes_mod 4 v 32) by (cbn; lia). rewrite <- (Z_to_le_bytes_mod 4 v' 32) by (cbn; lia).
  rewrite E. reflexivity.
Qed.

(** [lwu ; andi -5 ; sw] *)
Lemma and_path_valPu : forall w,
  bv_unsigned (Z_to_bv 64 (Z.land (bv_unsigned (zx32 (Z_to_bv 64 w))) 18446744073709551611)) mod 2^32
  = Z.land w (Z.lnot 4) mod 2^32.
Proof.
  intros w. unfold zx32. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  replace 18446744073709551611 with (Z.lnot 4 mod 2^64) by reflexivity.
  apply Z.bits_inj'. intros n Hn. destruct (Z.lt_ge_cases n 32) as [Lt|Ge].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.land_spec. rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** [ori 4 ; sw] on the sign-extended int *)
Lemma or_path_valPu : forall w,
  bv_unsigned (Z_to_bv 64 (Z.lor (Z.land w 18446744073709551615) 4)) mod 2^32 = Z.lor w 4 mod 2^32.
Proof.
  intros w. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply Z.bits_inj'. intros n Hn. destruct (Z.lt_ge_cases n 32) as [Lt|Ge].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.lor_spec. rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** an int masked or flagged below bit 31 stays an int *)
Lemma land_signed32Pu : forall w k, -2^31 <= w < 2^31 -> Z.shiftr k 31 = -1 -> -2^31 <= Z.land w k < 2^31.
Proof.
  intros w k Hw Hk.
  assert (E : Z.land w k / 2^31 = w / 2^31).
  { rewrite <- !Z.shiftr_div_pow2 by lia. rewrite Z.shiftr_land, Hk, Z.land_m1_r. reflexivity. }
  lia.
Qed.

Lemma lor_signed32Pu : forall w k, -2^31 <= w < 2^31 -> Z.shiftr k 31 = 0 -> -2^31 <= Z.lor w k < 2^31.
Proof.
  intros w k Hw Hk.
  assert (E : Z.lor w k / 2^31 = w / 2^31).
  { rewrite <- !Z.shiftr_div_pow2 by lia. rewrite Z.shiftr_lor, Hk, Z.lor_0_r. reflexivity. }
  lia.
Qed.

(** the live check across a wrap update that keeps a zero wrap zero *)
Lemma live_check_wrapPu : forall s v, (v <> 0 -> is_wrap s <> 0) ->
  InflateIeq.live_check (iset_wrap s v) = true -> InflateIeq.live_check s = true.
Proof.
  intros s v H LC. unfold InflateIeq.live_check in *. cbv zeta in *. cbn [iset_wrap is_mode is_wrap is_flags] in LC.
  (* SEQ respec: the wrap test now sits under the mode / flags test; the DICT / header part is the same on both sides *)
  destruct (Z.eqb_spec v 0) as [EV|NV].
  - cbn [negb] in LC. rewrite andb_false_r, orb_false_r in LC. rewrite LC. reflexivity.
  - rewrite (proj2 (Z.eqb_neq (is_wrap s) 0) (H NV)).
    cbn [negb] in LC |- *. rewrite andb_true_r in LC |- *. exact LC.
Qed.

(** ** the struct's block is one of LB's *)
Lemma struct_blkPu : forall (L : N -> option block) (LB : list block) s S,
  grant_at L (is_self_blk s) S IS_SIZE ->
  (forall b blk, In b (LibInvD.inf_blks s) -> L b = Some blk -> In blk LB) ->
  exists blk, In blk LB /\ blk_addr blk <= S /\ S + IS_SIZE <= blk_addr blk + blk_size blk.
Proof.
  intros L LB s S (blk & EL & ES & EH) IBL. exists blk.
  split; [apply (IBL (is_self_blk s)); [apply ZiLawsP.in_inf_self| exact EL]|].
  unfold HookP.HOOK_HDR, ZRepP.HOOK_HDR in ES. lia.
Qed.

(** ** the window's block is one of LB's *)
Lemma window_blkPu : forall (L : N -> option block) (LB : list block) s W n,
  ogrant_at L (is_window_blk s) W n -> W <> 0 ->
  (forall b blk, In b (LibInvD.inf_blks s) -> L b = Some blk -> In blk LB) ->
  exists blk, In blk LB /\ blk_addr blk <= W /\ W + n <= blk_addr blk + blk_size blk.
Proof.
  intros L LB s W n G WNZ IBL. unfold ogrant_at, ogrant_at_hz in G. destruct (is_window_blk s) as [b|] eqn:EB; [|exfalso; exact (WNZ G)].
  destruct G as (blk & EL & ES & EH). exists blk.
  split; [apply (IBL b); [exact (ZiLawsP.in_inf_win s b EB)| exact EL]|].
  unfold HookP.HOOK_HDR, ZRepP.HOOK_HDR in ES. lia.
Qed.
