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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2 Require LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require HookP.   (*      HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require Import ZiRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require ZiLawsP.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZiUpdP () := KReplay.lz_vm "#$$7I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX?0C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees6Malloc<!s,%Blocks5block!t9>Z00I:!t9T8ZlibSpec6zmodel6ZIface5zstrm!sxh<InflateState=i!s3%_state00C;!t-T4D17b2DP2Zi6ZiRepP;srep_inf_at!wt25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!yc>Z01!s`>t!sB<3pow!s}@2!tz82or!ty>3add!s]9eq!z%X3Lib3Mem2wa!sdZ5Frame5wmonoC:!x=\5DPImg5psegs!}NG1!yQh7IS_SIZE!ssa4IS6P;is6_scalarsK!viVJ6S8ISLayout7is_ptrs01C!}7r9iset_headC!#33k3arr!tvs7is_lens!s~wwork!s~s8is_codes!wwv_window!t$f4Prog3bl!uut;is_self_!t&v=!ux+!t+w7is!{u%!#3Uf:isk_ranges!#4Mhisk_inv!#6V^ZRepP8zsrep_hz!spegzh_addr!#61e:is6_arraysC!#=N7not!#:4U2E16MemRel5cell!#9E,!#CH13nat!#D4-!sE71!#5~l7arr_len!sxrget!z'h=isk_blocks!y?hHOOK_HDR!tkh6isk_wr!srh9isk_apar!#CC<6modulo!zT9iffK!#J3B2!#9Wvwbits!t#xsize!t#xnext!t#xhave!#F0Y4Step8rw_!~|A4list02I!#G=YCells4cell00K!sje1C!#Rq?7Z_to_bv!uDB!#4|m;zs_total_i!#5$m<!s|+out!vUf2!tiqdata_type!s}m8zs_adler!#O>9x00!#72c5zmsgP!u&m6zs_msg!#5\C!#S@<3oppC4!sC&9micromega;ZifyClasses7rew_iff!sj<4of_N!skB5mkrel!#7n77iff_sym!t-34Znat3N2Z7inj_!#8;4!#Sw+1!sa<9is_nonneg!u4<>pow_po!sN'!xl84True!#Ue=:pow!t6'!u~59SatDivModCZ_mod!sP&!tgC7div_mod!x&=mul!sC=div!sC<=mod!uj$bound!sMAneg!sM25!uL$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!w+=1!#9DY9LiaTuning9zify_done!#aj;:comparison!xE>7!sL%eI!xB5:ZM!{M,!s\$!tx$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sRN3!tOK5!sOK7!sOK4!sO67EnvRing3Pol01!#`k?!#g]<!#<w$!wv76VarMap1t!un8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vBC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!yB8!t|37!sJF4K!uHL1!xf>5PExpr!sI8!st13Op2!y7/!us8!t8F2!sIE3!sIE5!t~I3!sMI5!w6F!sJG3!sJF6!uSE7!z@<8B!sm&!sH6!#3w,CZ!sT$Checker_sou!zu?bool!#t&-!sF81!t@A=!t@0!sR6!}e&4f!|P5!#:P$5False!#l__5wr_a!#;V83and!#JHW!#EK&9ZRepLawsP;!#\f$!sE$!#Bc78eq_ind_r!t=h>cells!sE%_in!#C?8or02!#@M<sub!#Ul<of_nat!zSE4!uDV5WorldLSrc_zlib_checksum_fuzzer_dsl1M?loaded_segment!#^u85proj2!yn+!u<&:!s,%_dec;Z_le_gt_dec!yv26Specif7sum!{Q%!v'<2gt!v~<1!#Kxc;grant_at!#\yf<o!st/!#u=^?!|D$_transport".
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
  ltac2:(KReplay.run1z (kr_t_ZiUpdP ()) [] "#1Cup%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<!sa%=pB1!t@$>Q1>g002]S1?Q1;g003;O1!sD%g004HS1@Q1;Q1@!s<'Q1@g004fg0068S1AQ1AQ1@!s%/g007XS1Bf<f:f9f8f7f6f4f3f2O9!sE%8iS1Cg009DS1Dg009`S1Ef0O2g00:>S1Ff0g00:ZS1Gg00;7S1H!uw$!uo&IQ1HQ!ua%JO2S1KO2!sa$;US1LQ1Ff1f4O2Q!t%$;oS1Mf4f3O2f1!sN&<LS1NQ1=f?g00<fS1Of2O1O1f@Q!s1'O3!ud%!s+%i201xpB1120g00=dg00>gS1Pf>f=O3Q1Df7!t@&Q1Ef4O2S1QQ1L!s6$Mf6f5O2S1RQ1Mf9Q!uA&!x=&?nS1S!s4$S!uX/TO1S1UO1S1V!t\$!s;$WO2!t2&!sn2!sc$!s%5!s>%!sx&XO1S1YO1S1Z!sx'!s$,S1[O2f6!t--7f6O2S1\Q1Mf:g00@SS1]!v]&A`S1^fBf;g00BoS1_f?f:!s@$D9S1`f<f9O2O4Q1Ng00ESS1ag00FaS1bf=O1Q1bf>O1O3Q1NQ!sA$H9S1cf>O1Q1cf?!sA0IQS1df?O1Q1df@!sA0JjS1ef@O1Q1efA!sA&g00LDS1fg00MPS1gfAO1Q1gfB!sa+;Q1fO1g00NlS1hfBO1Q1hfC!sF+@g00PJS1ifCO1Q1ifDO1O3g00QbS1jfD!sb$S2S1kfEfDfCO3Q!{1$T?S1l!w[-S!w^-2!w[1!w|2!wg&m!wQ'nO1S1o!wk5!sD%p!xg1!t;/!s5/n!sf9O1S1qfMfIfEfHO6!u1%UIS1rfJQ1ifGO1!uI&Q1^fMfEQ1_fIfDO2Q1`fGfC!xG%Cg00VSS1sfMfEfG!uz'WaS1t!vd%fDQ1EO3!vL$X:S1uQ1PfNfE!u4$!s=%Y=S1vg00Y\S1w!s8$Z;S1xQ1@Q1efHO1!yi$[MS1y!s:/O7!#46&CQ1jfGO1!tK%\_S1zg00^2S1{fKfGfEfDO5!sC%_<S1|fM!s;%fI!s='`HS1}!v'$DfGO4Q1k!s]&3O2!s$1Q1BfMfLfKfJfIfGfF!sM$9f@Q1lQ1pQ1qfO!tC$J!vt$Q1rfMQ1ifJO1fF!vo+PfHQ1_fLfG!vo%JfF!vo&Q1sfPfHfJ!sR&!ve'G!ve&Q!v`%QfH!v`'Q1vQ1wO1Q!vQ+KO1O2Q!vL+K!vL6J!vL$Q1zQ1{fNfJfHfG!v'$Q1|fP!s6%fL!s8&}fL!s6$J!v8%!sS%!v86!ud$NQ1ifKO1!x|&Q1^fQfIQ1_fMfH!ud%KfG!ud-QfIfK!ud2H!ud1RfI!ud=L!ud1L!ud6K!ud/OfKfIfH!ud+Q!s6%fM!ud+M!s6$K!ud%!sS%3!xt5QfPfOfNfM!xz&HO9f0Q1rfPQ1ifMO1fI!ux+TfLQ1_fPfK!ux%NfJ!ux-TfLfN!ux2K!ux1UfL!ux=O!ux1O!ux6N!ux/RfNfLfK!ux+T!s6%fP!ux+P!s6$N!ux%!sS%3!x\6^fUfMQ1_fQfL!uO%OfK!uO-UfMfO!uO2L!uO1VfM!uO=P!uO1P!uO6O!uO/SfOfM!zu+|fU!s6%fQ!uO+Q!s6$O!uO%!sS%3!xG3UfTfSfRfQ!xM&L!xG%^fWfOQ1_fSfN!uc%QfM!uc-XfPfR!uc2O!uc1YfP!uc=S!uc1S!uc6R!uc/VfRfPfO!uc+X!s6%fT!uc+T!s6$R!uc%!sS%3!x24sfYfQfS!u/2P!u/1ZfQ!u/=T!u/1T!u/6S!u//WfSfQ!z'+|fY!s6%fU!u/+U!s6$S!u/%!sS%3!wj1YfXfWfVfU!wp&P!wj%sf[fSfU!uC2S!uC1]fT!uC=W!uC1W!uC6V!uC/ZfVfTfS!uC+\!s6%fX!uC+X!s6$V!uC%!sS%3!wJ2!tw'T!tw1^fU!tw=X!tw1X!tw6W!tw/[fWfU!y3+|f]!s6%fY!tw+Y!s6$W!tw%!sS%3!w:/]f\f[fZfY!w@&T!w:%!u3'V!u31`fW!u3=Z!u31Z!u36Z!u3/^fZfXfW!u3+`!s6%f\!u3+\!s6$Z!u3%!sS%3!w&0jf[!sx/_f[fY!wl+|fa!s6%f]!sx+]!s6$[!sx%!sS%3!v',af`f_f^f]!v1&X!v'%jf]!t4/bf^f\f[!t4+d!s6%f`!t4+`!s6$^!t4%!sS%3!u+-!sl$cf_f]!ub+|fe!s6%fa!sl+a!s6$_!sl%!sS%3!tx'efdfcfbfa!t~&\!tx%!t$$e!s<%!t$+hfb!uN$d!t$+d!s6$b!t$%!sC$!t$'!sW$ifc!v%$e!sW+e!s6$c!sW%!sC$O3!tW%ifhfgfffe!t]&`!tW%|fk!s9&g!sk+h!u&$f!sk%ffdfc!sk%!sC$i!uI$g!sC%gfefdO3Q1Bfmflfkfjfi!t4&d!t-%}fk!s7$i!sW%jfhfgO3f0Q1kfkfifh!#34%!#Ij%aWS1~fj!zz$5O1S20O2!{@$!sK$CQ1FQ1EfjO2S21!#OA+jQ1]O2S22!#Hd6!s%28!#H_92!uY$D!shF!s%%!#Ic$!#O+%S24!s}9O1S25!t~%6!x#+DQ22Q1GQ!#SH%!#K['TO1S27O1S28O1S29O1S2:O2S2;!s_$g00b7S2<!~P&i!v6$S2=!#Mg,Q1hflO1g00bPS2>!s:$!x&+tQ2=O1S2?!vj'DQ1Eg00c2S2@fm!~s%DQ!s2%Q1HQ!tU%A!u-+NQ1@!#3L+!sW$S2B!u@&!si'!wq+!wg12BO2S2CQ!w,$!v&'DQ2CQ2;!#30&!#40,L!y$+dKS2DflO1!ue&E!t&$?!t\&!sA'!tc'l!tQ%!u%+tQ2EO1S2F!ug%g00edS2G!uX$2D!uk+g00g=S2H!s>0!t_+2FQ1FQ!sD2!tO'GfnO1Q2Hfn!#WU2!uM'!~i'rfqfpfofn!|8'!|0%!vt%~flQ!{S9mO2S2I!vj,m!{S&JQ!zq'25!sK%K!yx/JQ!yM&Q!yH+l!va&L!yH2oO1Q!yC6LO1S2M!yC/Q2@fp!y>-pO1Q!y6<!sO$S2N!y6,p!y61!uJ02NO2S2O!y6&K!y6+O!y6@Q2D!u4$!uN%P!s}$M!sA2!t^'o!y15PO1S2Q!vP'G!uF%D!uY-H!s90!y#,Q!y#&!sW1!y#'q!y#%q!y#A!xQ-nO2S2R!v,,n!xQ&S!xQ/!sK$T!xQ/S!xQ5m!v%&U!xQ2p!xQ9UO1S2V!xQ3q!xQ-q!xQ?!sO$S2W!xQ,q!xQ1!uJ02WO2S2X!xQ&T!xQ+X!xQDp!xQ+Y!s}$V!sA12N!xE1YO1S2Z!xE,!u:$D!uM-H!s90!xE,Z!xE&!sW1!xE'r!xE%r!xE=Q1Bfvfuftfsfr!~J&m!~D%!xY'pO2!v2,p!xV$!xS/p!y4-!sI$q!sI&!xW3p!v/&[!xW2s!xW9[O1S2\!xW3t!xW-t!xW?!sO$S2]!xW,t!xW0!uR%q!uR/qQ2!{&$^!uU/q!uU'DQ2^!xeDs!xe+_!ur$\!sA2!tl's!~85_O1S2`!xq,!uT$D!ug-H!s90!xq,`!xq&!sW1!xq'u!xq%u!xq?!x$'r!x$:q!uJ&a!x$2t!x$9aO1S2b!x$3u!x$-u!x$?!sO$S2c!x$,u!x$6r!x$/rQ2cO2S2d!x$/r!x$-d!x$Dt!x$+e!ur$b!sA12]!wt1eO1S2f!wt,!uH$D!u[-H!s90!wt,f!wt&!sW1!wt'v!wt%v!wt;Q1Bfzfyfxfwfv!}k&q!}e%!v#$t!x0:t!uR&g!x02w!x09gO1S2h!x03x!x0-x!x0?!sO$S2i!x0,x!x06u!x0/uQ2iO2S2j!x0/u!x0-j!x0Dw!x0+k!ur$h!sA2!tl'w!}25kO1S2l!x<,!uT$D!ug-H!s90!x<,l!x<&!sW1!x<'y!x<%y!x<=!wi-u!u3&m!wi2x!wi9mO1S2n!wi3y!wi-y!wi?!sO$S2o!wi,y!wi6v!wi/vQ2oO2S2p!wi/v!wi-p!wiDx!wi+q!ur$n!sA12i!w]1qO1S2r!w],!uH$D!u[-H!s90!w],r!w]&!sW1!w]'z!w]%z!w]9Q1Bf~f}f|f{fz!|w&u!|q$!wq+w!#Fq%!wn0z!wn8!sW%x!sW$O1S2s!wx3|!wx-|!wx?!sO$S2t!wx,|!wx6y!wx/yQ2tO2S2u!wx/y!wx-u!wxD{!wx+v!wx$s!sA2!tl'{!|c5vO1S2w!x+,!uT$D!ug-H!s90!x+,w!x+&!sW1!x+'}!x+%}!x+;!w=-y!w=+x!w=3}!w=-}!w=?!sO$S2y!w=,}!w=6z!w=/zQ2yO2S2z!w=/z!w=-z!w=D|!w=+{!w=$x!sA12t!w11{O1S2|!w1,!uH$D!u[-H!s90!w1,|!w1&!sW1!w1'~!w1%~!w17Q1Bp+01Cp+0!s0%Ap+01@f~!|G&y!#`{0{!wQ&!wN2!sZ$!wQ,!s5&!wT<!sU+S2}!wW+!s;+!wZ2|!wZ/|Q2}O2S2~!wZ/|!wZ-~!wZC!tj'!w]$30!z#0|!uT+!sS22}!wo030O1S31!wo+!vV$!wA$!s0&!wu'!s?6!te+31!w{%!sc8!x%&!w\$!x+$!s0&!x/5ff!#yx'p+01!sY$Cf~!sV%!#}w%hVS32Q1Pp+01HQ1Mp+01!#\^$nO1S33O2g00i[S34g00j;S35g00k?S36g00lCS37Q19!v&%2O1g00liS38Q35O1O3!#oo$!t-7JO2Q34Q35Q36Q!sj$Q1pO2O1Q!sc+S39!sf=!$-_14O1S3:!#]r%3;O1S3<!t06q!t03=!t0IU!s~%>O1S3?O1S3@!t'6E!t'3A!t'@6O1S3B!sn4g00mIS3!}'$C!y'$!sz-!sw?!tl%D!sw7n_S3E!swT!uu+27O1S3F!v|'G!t1'g0106S3H!t6'11:S3I!t6]12Q1XO1S3JO1S3KO1S3L!tA%M!uL612QS3N!t<=g013dS3OQ1!$91$!#3o$!$9d$g014>S3Pg015ES3Q!tZ$O1!s?$6VQ1@f0O2S3RO3!u&,I!u&&E!w3$LO1S3S!te4f0!xs3TO4O2i212mapB012!}y$CQ3OQ1:Q1:!s/H!vY/M!tU&I!z/$!tM+f4!tE1U!w82!s],20!s],Hf3!s]1V!s]<1HQ!wY%W!tD/!uc2X!se?1!y]$Y!tL/1!se1ZO4!sb;!y7+Y!#i9'3[!tX/0!sq1\O4!#89&i222rs!wC$!s4$32ao!s4$3O2i242n!s4%!wm$52ai!s4$5O2i262n!s4%6!#8,%!#:t&!}U-Q1F!s5,Q1!#ct+!sR+E!sR1E!sR?N!sR1N!sR:g0178!#ks3!$84%O2S3]O1S3^Q!}D-!sv$!s5'Q3]!sv+FQ1!ta$DO!#<|-~!s9$!#f{-D!}j,!#=+$!|1$_O2!tk&!s$?!#?0%Hp!#9|&Fp+0!tE&p!#?D2O9f0!xu,J!tE&FQ33!|}4!sb$!#3p?K!se&G!#9i%9!sF<!#9#$=!sF=@O2Q!#7z3!sF-!#7r4!y/&F!#5dA!sj-!#7e4!yG&!sjNG!|p-!sj'I!sjR!#6o4!zK&!sj;!#6e7Q3PQ!#6[$GO!~I$!#6O/L!t=&HQ!#6G$TO4O2!#5zgP!t$&L!#5z%!#5c2!sF,!#5c$V!sF<!#5D$X!sF=YO2Q!#4f0!sC-[O2Q!#48-!#42&!#4+&!#3~&!#3x&!#3r=F!#3r0F!#3r>F!#3r0F!#3r>F!#3r0!sR7!#3N'F!#3N0F!#3N8G!#3N4G!#3N6GQ!#3CKC!yK7!~-9!yk-!~-8!sF-!~-8!sF-!~-<G!|VB!sj-!~-<!sjN!~-<!sjN!~-<G!~-YH!~-6!#=G+!~-sQ!t$&M!~-:!sF,!~-9!sF,!~-9!sF-!~-5!sC-!~-nG!~-1G!~-?G!~-1G!~-?G!~-1G!~-?G!~-1G!~-9H!~-5H!~-7H!~-I!#>I%Lp+01Kp+01Jp+01!tO$Hp!#>X4C!#>L0N!t;&J!~]:O!sF&K!~]:!sF-!~]8!sF-!~]<J!},B!sj-!~]<!sjN!~]<!sjN!~]<J!~]YK!~]6!#;>,!~]rT!t$&P!~]:!sF,!~]9!sF,!~]9!sF-!~]5!sC-!~]nJ!~]1J!~]?J!~]1J!~]?J!~]1J!~]?J!~]1J!~]9K!~]5K!~]7K!~]KC!yI8!}d8!sF-!}d8!sF-!}d<K!|4B!sj-!}d<!sjN!}d<!sjN!}d<K!}dYL!}d6!#:t,!}drU!t$&Q!}d:!sF,!}d9!sF,!}d9!sF-!}d5!sC-!}dnK!}d1K!}d?K!}d1K!}d?K!}d1K!}d?K!}d1K!}d9L!}d5L!}d7L!}dG!#=A%!vw$Op+01!tt$!sf%p!#=P4G!#=A0R!t9&N!~;:S!sF&O!~;:!sF-!~;<N!|cB!sj-!~;<!sjN!~;<!sjN!~;<N!~;YO!~;6!#:R,!~;rX!t$&T!~;:!sF,!~;9!sF,!~;9!sF-!~;5!sC-!~;nN!~;1N!~;?N!~;1N!~;?N!~;1N!~;?N!~;1N!~;9O!~;5O!~;7O!~;IC!yG8!}B8!sF-!}B<O!{jB!sj-!}B<!sjN!}B<!sjN!}B<O!}BYP!}B6!#:0,!}BrY!t$&U!}B:!sF,!}B9!sF,!}B9!sF-!}B5!sC-!}BnO!}B1O!}B?O!}B1O!}B?O!}B1O!}B?O!}B1O!}B9P!}B5P!}B7P!}BE!#<U%Tp+01Sp+01Rp+01!yg%p!#<d4K!#<U0V!t7&R!}q:W!sF&S!}q>R!|AB!sj-!}q<!sjN!}q<!sjN!}q<R!}qYS!}q6!#9f,!}qr\!t$&X!}q:!sF,!}q9!sF,!}q9!sF-!}q5!sC-!}qnR!}q1R!}q?R!}q1R!}q?R!}q1R!}q?R!}q1R!}q9S!}q5S!}q7S!}qGC!yE8!|x<S!{HB!sj-!|x<!sjN!|x<!sjN!|x<S!|xYT!|x6!#9D,!|xr]!t$&Y!|x:!sF,!|x9!sF,!|x9!sF-!|x5!sC-!|xnS!|x1S!|x?S!|x1S!|x?S!|x1S!|x?S!|x1S!|x9T!|x5T!|x7T!|xC!#;i%Xp+01Wp+01Vp+01Up!#;}&!#;x1O!#;i0Z!t5&V!}O>U!{wB[!sj&W!}O>V!sjM!}O<!sjN!}O<V!}OYW!}O6!#8z,!}Or`!t$&\!}O:!sF,!}O9!sF,!}O9!sF-!}O5!sC-!}OnV!}O1V!}O?V!}O1V!}O?V!}O1V!}O?V!}O1V!}O9W!}O5W!}O7W!}OE!#?\8!|2<W!{FB!sj-!|2<!sjN!|2<W!|2YX!|26!#84,!|2ra!t$&]!|2:!sF,!|29!sF,!|29!sF-!|25!sC-!|2nW!|21W!|2?W!|21W!|2?W!|21W!|2?W!|21W!|29X!|25X!|27X!|2A!#:Y%\p+01[p+01Zp+01Yp!#:m&!#:h1S!#:Y0^!t3&Z!|a>Y!{uB_!sj&[!|a>Z!sjM!|a<Z!|aY[!|a6!#7F,!|ard!t$&`!|a:!sF,!|a9!sF,!|a9!sF-!|a5!sC-!|anZ!|a1Z!|a?Z!|a1Z!|a?Z!|a1Z!|a?Z!|a1Z!|a9[!|a5[!|a7[!|aC!#=~8!{D<[!{DB!sj-!{D<[!{DY\!{D6!#6X,!{Dre!t$&a!{D:!sF,!{D9!sF,!{D9!sF-!{D5!sC-!{Dn[!{D1[!{D?[!{D1[!{D?[!{D1[!{D?[!{D1[!{D9\!{D5\!{D7\!{D?!#8}%`p+01_p+01^p+01]p!#99&!#941W!#8}0b!t1&^!{s>]!{sBc!sj&_!{s>^!{sY_!{s6!#5j,!{srh!t$&d!{s:!sF,!{s9!sF,!{s9!sF-!{s5!sC-!{sn^!{s1^!{s?^!{s1^!{s?^!{s1^!{s?^!{s1^!{s9_!{s5_!{s7_!{sA!#<H8!zV<_!zVY`!zV6!#4|,!zVri!t$&e!zV:!sF,!zV9!sF,!zV9!sF-!zV5!sC-!zVn_!zV1_!zV?_!zV1_!zV?_!zV1_!zV?_!zV1_!zV9`!zV5`!zV7`!zV=!#7I%dp+01cp+01bp+01ap!#7]&!#7X1[!#7I0f!t/&b!{,>a!{,Yc!{,6!#46,!{,rl!t$&h!{,:!sF,!{,9!sF,!{,9!sF-!{,5!sC-!{,nb!{,1b!{,?b!{,1b!{,?b!{,1b!{,?b!{,1b!{,9c!{,5c!{,7c!{,?!yhEd!yh6!#3H,!yhrm!t$&i!yh:!sF,!yh9!sF,!yh9!sF-!yh5!sC-!yhnc!yh1c!yh?c!yh1c!yh?c!yh1c!yh?c!yh1c!yh9d!yh5d!yh7d!yh;!#5m%hp+01gp+01fp+0!%&n$dp!#5|4_!#5m$!z?Bf!z?6k!tX&g!z?s20!t$&l!z?9!sF-!z?8!sF-!z?8!sF/!z?4!sC/!z?nf!z?1f!z??f!z?1f!z??f!z?1f!z??f!z?1f!z?9g!z?5g!z?7g!z?=!xi^1!t+&m!xi:!sF,!xi9!sF,!xi9!sF-!xi5!sC-!xing!xi1g!xi?g!xi1g!xi?g!xi1g!xi?g!xi1g!xi9h!xi5h!xi7h!xi9!#4$%lp+01kp+01jp+01ip!#4<&!#471c!#4$'!y@X3!t[&o!y@:!sF,!y@9!sF,!y@9!sF-!y@5!sC-!y@nj!y@1j!y@?j!y@1j!y@?j!y@1j!y@?j!y@1j!y@9k!y@5k!y@7k!y@;!ur4k!ur1k!ur?k!ur1k!ur?k!ur1k!ur?k!ur1k!ur9l!ur5l!ur7l!ur7!|2%20p+01op+01np+01mp!|F'!|A2g!%`-'!vI-m!vI1m!vI?n!vI1n!vI?n!vI1n!vI?n!vI1n!vI9o!vI5o!vI7o!vI9!uD4o!uD1o!uD?o!uD1o!uD?o!uD1o!uD8!u-%!uD020!uD620!uD5!xe&4p+023p+022p+021!xy+!xt2k!xe2!tM$1!us021!us>22!us022!us>!sR-!s5'!us73!us53!us73!us7!tn43!tn13!tn?3!tn13!tn94!tn54!tn74!tn3!wa&8p+027p+026p+025p!wu'!wp2o!wa2!u6$5!uE15!uE?6!uE16!uE97!uE57!uE77!uE5!t@47!t@17!t@98!t@58!t@78!t@1!v]&<p+02;p+02:p+029p!vq'!vl23!v]-!to+9!to19!to9;!to5;!to7;!to3!sj-<!sj5<!sj7<!sj/!uY&@p+02?p+02>p+02=p!um'!uh27!uY%!tA'>!tA5?!tA7?!tA1!sX1@!sX7@!sX,!tq&Dp+02Cp+02!s5$Ap!u,'!u$2;!tq%!t/-B!t/7C!t//C!&6{$p+02H!tO+!$40$IQ1v!&7/&O1S3`!%C1+3?O!%C+%a!&7:&b!t>$O1O2O7!s};!%O=1!s+$3JO!&-:03b!tK%!t>0;!sC'c!t>'c!t>0!t;J!&Xb+!sv'dO!&17$4O1S3e!uh&3`O1S3fO1S3g!so-!&S2'SQ!%MF&!so,h!tg'd!tg-!x1+Hp+02Gp+02Fp+02!yY$!xE$!x@2?O9p!$5z$!uH'!%AX%2B!w\+3`Q!w=2D!w=6K!x\,!vo,!v]2E!v]3!s[-dO2Q3eQ3gQ!uQ2E!uQ,!t=-!%4<%2D!t=>F!t=3!s[-!t=<!s[+!vH$L!tt$p+02Jp+02Ip!vz'!vu2!%,o$!t7+!%,o%2F!tl>H!tl3!%'$%2G!tl>I!s['!#YZ$!|q'I!ws$S3if!}5$Ff0Q1MQ3i!%Ro3SQ!&7+0S3j!#56$S3k!uC$f1g017US3l!~7$fQ1g!uy$O1!s0&LO!&\n,18<S3m!sJ,O1S3nQ!s8+!%Sv%oO3S3pg018ZS3qQ1?!u5$NQ1?O1!sS$N!#[n$1?Q1?g019!&4h&3m!%O:$mf0!tD+?f1f0O3g019\!s1$2O3i271ypB0127!s+$0S3r!u/-3ng01:=S3s!s{$nO2!tn,Q3oQ!s>&oO2O<p+029O4S3tQ!u%$:WS3u!uE1v!#=K&oO2S3wQ!sF+N!sF%x!sF'm!s>/O2S3yg01;:S3z!%bf'2O!s@%{!#88$Q1IO2S3|!sh&!sI%!&Pr%!sF%!%cI+2Q!xz$2!%`5-S3}!sa&!so%~g01;bS40g01<>S41!sd,RO1f1O3pB0000i282H!%VP$8S42Q3~Q40!sp'G!s[0!tA0!sU$3g01<bS44!uF$Q20O2S45!sd%!uY%2!uF'!sA$6!t#'~!u<$!s<$!u=247Q!vC&!sX$8Q3|Q46!uz&3_!sT'S49!s/':!u&&!uY&0!uR,!uL';!uL03_O2S4<!u@1=!tD':O2S4>Q!wO,:!wH+2;!tL,?!s/'@!tL1:!tL5A!tL02;O2S4B!tL1C!tL&1JO2S4D!tL,1J!xn,K!tL,E!s/'F!tL01J!tL5G!x@1KO2S4H!tL1IQ!x/%Z!w:&J!x/,ZO2Q!w|2!$/1$S4K!x#3Lg01=SS4Mp+02!$7u$S4N!%io'Q20Q1EO3S4OO1S4P!s<%!sx%1Mg01>4S4QQ20g01>QS4R!t;,O2Q4KO2!%hf&S4Sg01>nS4T!t_/U!wm'!s4$V!#5|&!u-'!$GB$S4W!vp%4W!z<0S4Xg01?US4Y!sS/!&5I$!u/$2S4[!#D9%20!sz&^!sM&\!{N%4!$Qz$!sz,]g01@<S4^!sS/_Q4O!v1&!u[%!$&-,!s_'`g01@bS4a!sF,S4b!s_,!tM%!#{7$S4c!s3$!sd,dg01AHS4eg01AdS4f!sS/geS4hQ4gQ!wo%!u`'iQ!wY/^Q1MQ!wT$!tr&^!wO+\!wO/jQ!wJ%!uR'kQ!w?5!u5'l!w?&l!w?2mQ!w:%!sN'nQ!w//4c!vz&c!vz2oQ!vu%!uN'p!vu3a!vu5qQ!vp%!sA%S4r!vp3b!s?$!s0$!s\,sQ4eQ!vc%!sF%S4teS4uQ4tf4Q3sg01BoS4vg01CUS4w!zC'O2Q4VeS4xO1S4y!v53!#x5$S4z!v5&z!sZ&S4{f;Q!s[%|!s[3!#d|$S4}!s[&}!s[+~f2Q40Q3~fAf0f1O2i291!#7~$9S50!~d$H!~P$9S51fBQ3sQ4vQ!t|%1I!t|$3|eS52O1S53Q4Ef5!sw&F!sw%!sr'4!sr$B!sr'5fGQ!s[%6Q4?f8!s[&K!s[17!s[$<!s['8fL!s[&9Q49f;!s[&Q!s[1:Q3~Q!#:%332!#:%'!sL$;fR!sr&<!#6b&!sM,!#<'433!#:h-S5=p-0!xo$!s%@34g01D6S5>g01DbS5?g01ENS5@!#AD$F7S5!'#I$v!s%63gO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO2S5IQ!sw$Q!sr%3gO2S5J!s4&1wO2S5KO3S5LO3g01F`S5MO2S5NQ34Q5>Q5?!se05GO2S5O!s:1CO2S5PQ!sn%QO3Q!si%R!si91vQ5HO1S5SO2S5T!sq1BO2S5U!sq&V!sq+W!sq4!uL15DO2S5X!s^&Y!s^+Z!u<:EO2S5[!s:'U!th,1wO1O2S5\O3S5]!sn+^!sn'!s/+!t`+Z!sA4!s/+!uw+N!sS4W!s\=!ty+!tn/!x0/fO2S5_!s4'`O2S5`O3O3!t|+a!sq'a!t4;g01GLS5b!w_3!s%%5SO1S5cO1S5dO1S5eO2S5f!sR'PQ5JO3S5gO3S5h!t~+g01H8!s-&aQ1!#Us%!wW%i!sI+IJS5j!s1%J3!s-&T!&~I$2S5k!y9-eO1S5lO2S5mO3S5n!x/1FO2S5o!s:'j!s+$kQ5UO3S5pQ!v-'!v0&O2S5q!v}4I!w-4\!t}&r!vj-s!s^'bQ!uc-Q!uI'Q!tg,!t\+p!s/'JQ5_O3S5t!t\4u!t\F_!s/'`!te&v!xS0w!si'!uP+!ty/!vJ/dO2S5x!s:'OQ5oO3S5yO3!uE7!vi+fO3S5z!sp1cO2S5{!sQ4IO3S5|!ul-!|L$}!ul4~!{m4!tx+{!vd-[O3S60!tmBxO3!s:'T!sC4OO3S61!vg-\O3S62!t_363!tV'R!vb4q!tz4~!sJF!y;D!u^+p!tc&4!ta25!ta4!vB+!x1+U!yn$!v?9z!v4=JO3!tC$!t@26!t7'!ss+mQ!#6y+67!sE4fQ!#6`+68!sE&!sN+!s8Q!seb!tk+!#4x:lO1S69O1S6:O1S6;O2S6<Q5g!ytB!sl'6;O1O2O3S6=!t/069O2S6>Q!x,4?!tq4!s84!tz26:O2S6@!xS-{O3S6A!tpA6<!{f+6>!xj-!}'46B!t`4B!wL=!sSG!uY>!utF!t^~!t^5!yka!t^6!swb!|y+!~;'!~M,!#3I'!#7u4~!sJF!sw+3!sS4!#4f=!#9:'u!sJ=!#@/4!#?ED!#AU6!#A:'R!s\=!#AUF!sJ5!#BE-8Q5>O1!{k'!s$~!s$~!s$~!s$&g01K2S6C!vK$g01KRS6DQ1@Q!s+4g01L0S6EQ1@f:O2S6Ff;g01LNS6GQ1@O1O4f4Q!sF%8O2S6HO4f2!sh'!s=$6O2S6If;Q!sX+O4f1!t95!sU&;O2S6J!sU/f5!sA&9O2S6KO4f3!sX07O2S6L!t/1O4S6Mg01LlS6!#g6$g01MJS6Og01MnS6P!s;'NYS6Qg01O8S6RQ6Rg01OXS6SQ6OQ!sL&Q6QQ!sB$Q6Sg01P8S6T!sB;\S6U!sB:Q@S6V!vr%QkS6WQ!#GK%S6Xg01RNS6YQ!s<%1EO2S6ZO4g01S5S6[O7O6S6\Q2>Q6RO1Q!t29Q!t,'SUS6]!so$4O2S6^Q6Yg01T8S6_!sG%T[S6`!v`$XQ!sP&SQ15!#;3$!s8'UO2S6aO3S6bO4Q!tS$8S6c!tS,!v?8!s=<!u4I!t]-!#J3$6dQ6YQ!u/$Q!u&36!t}/YO2S6eO3S6f!t}-g!t}[!tr@Zg01U>S6h!tK&2!zB$i!tF&S6j!ubJ!sn$eS6k!sn&3JO2S6l!u6-m!u6Bg01VLS6n!u;V!vq%^!z2'WO2S6oO3S6pQ!uO+13O2S6q!t_&!swBqQ6k!s}'p!s}&3jO2S6rO3!uJ'7!wWD!t2@e!x|$Z!w0+s!suaZ!u%$d!uV'!yBZT!tHV!v}%2!{M+t!uO0O6S6u!t],!xM:!s=:jg01W0S6v!sE7f=O6O7Q!yHX!u&%TO2S6w!t}$!zh'!tpS!wZFt!xQ+xg01WTS6y!srV!zK%tQ6wO3S6z!{?$!#6w$!{?${!{?I!sX%5O2S6|!si$!tk,}!{9$!seAzQ6hg01X8S6~!sv,1IO2S70Q11Q29O1O3S71!|3+!s$$8!{Ba!~>2!$,$42Q!'X}2S72O2S73O3S74Q6hQ!ta+!tYD!xX]^!vk'75Q!xSW!tx%!x:K!x/%!tB,6O7O7S7!#4Eaa!#4E078!vN[!{K]d!xW-oO1S79O2S7:O3S7;!uj0!vlHd!#7V+!u8;!#4ND!x;W;!|o0!|hF!tz1!yV]!tAP^!}`/8!|,/!{nZhQ!#<T'S7<!sVB!#<W$~!u3$0Q19O3S7=!t`+S7>O8!s$/S7?!s1'g01X[!t%,SO2S7@g01Y=f0f2!#t#$YoS7Ag01ZOS7BO2Q1NQ!s6%of0f2O2Q7BO3dg01[[!z-$Ef1O3O4S7Ci2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__x!#q`$>i2?4__x3!s4$?i2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x6!s4$Bi2C4__x!$10$Ci2D4__x8!s4$Di2E4__x9!s4$Ei2F5__x1!$$e$Fi2G!s5$!t\%Gi2H4__p!s4%H!#r-G4Og01\:S7D!#rf%7E!#xW$f4!#{A'f;O2S7Ff6!#{8,7GQ!sP17Ff:!sF/H!#t2$f8O2S7I!#t,$f:O2S7J!sI'K!$7#'f6!#CQ$7Lf3!$6|$3!sz$LQ!$6[&!t9&<!$%q$7M!sw&7O2S7N!sC&7!$Al$!uA'!t+$!#y,%f=O2f!y-$!$CU%f;f>O!&nz0!tx$O!&n}+8!un%P!&n|-!sJ$Q!t_%DQ7P!&o#5!sb$:Q!#:3$R!'+E'!t2%!s3$!t/';!sK&!'<n/;!uf0>!uf&T!si$!s_'<Q79O2f=!s[%1Mf=!sp$f<!s`-;!v'6L!sU,9O2S7Uf<!si+<f?O2S7Vf=!sk%!sR'>!ts&W!sR'7Vf>!uh/!uU&D!uU+Ff;!$Gc%!sG%!s+b12=!s+$>!s+$?!s+$@!s+$A!s+$!#|o$C!s+$D!s+$E!s+$F!s+$G!s+$H!'0{$!#{>$4!&uC%S7X!$%X$32!#R1$7Y!s6&6!s6&Z!$#T$!s6+[!#|-/4O1O2S7\!s}-!sU%!su']!&vB-!sU'^!sH$!s|$p+031fYfDfJf1fXfcfgp!$eo&mp!$RK&5p+02:OGi2I7__arithpB212Ii2J7__sat18!s7$Ji2K!s7&7!s7$Ki2L2z!sT%Li2M!sC&5!s7$Mi2N!s7&4!s7$N!sN'O!s=&3!s7$Oi2P!s7&2!s7$P!sN'Q!s=&1!s7$Qi2R!s7&0!s7$R!sN'S2H!s8%Si2T2H6!s2$T!yK,!$7A$fJ!yK&S7_ei2U3H!sn&Ui2V2H9!s2$Vi2W2H!ue%Wi2X2H!u`%X!sz%i2Y2H!uU%Yi2Z2H!uP%Zi2[2H!uE%[i2\2H!u@%\i2]2H!u5%]!tp'^1H!s1$^i2_6!uF$!tI%_!s+$!uK%Q!s+$!v#%O!s+$!v[%Mi2`!uz&!u\%`!s+$K!s+$Ji2a5cstr!uM%ai2b4cstr!s4$bi2c4ESB!sB%cQ3tQ3pQ3vQ3wQ3xQ3yQ3{Q3}Q42Q43Q45Q47Q48Q4:Q4;Q4=Q4>Q4@Q4AQ4CQ4DQ4FQ4GQ4IQ4JQ4LQ4NQ4SQ4UQ4XQ4ZQ4]Q4_Q4`Q4bQ4dQ!$4t%iQ4jQ4kQ4mQ4nQ4oQ4pQ4qQ4rQ4sQ4uQ4tQ4yQ4{Q4|Q!$04&50Q51Q!$/L,54Q55Q!$/$,57Q58Q!$-\,5:Q5;Q5<Q5=p-0!#:BG!s%%!#d^%!#mu'{!#rO,7`!sE&!s/>!s`,TQ5L!s`+a!s`E!s/,a!sr4IQ5}!sr+b!t97!$&o'7c!sE'b!#tD,!sm+OO!#ut9n!#rH3T!#pV'5OQ5J!#dP&!#pM&7d!t~'!s/+!tI'!tq+!s8,!sS=!tZ,!#~e'X!$$5%!uH&e!sP@t!sP-f!t''e!ta=e!tX4!sS>!w~5e!s8=!sS>!tg4!#o`+!s/a!#yr/!xs,g!t>'!s/~!s/N!udk!s/k!v>~!v>~!v>E!z/>!#3e4!{1?!sS5!~15!|W>!sS>!}Y>!#3Wi!}t?!#6tE!sSB!#vE~!#vE~!#vE~!#vE4Q!#v@%Q!#v;9!#tN%<O2f=Q!#v-/F!#u|-Hf6!#urI=!sp25Q6J!#ue-Kf7!#u[17hQ!#uV%!#qe~Q1XO2S7iQ6YQ!#s3-7j!#s3~1@Q!#hU%!#rO,7k!tADm!#cRw_Q1@Q7iQ6oO3S7l!#Zp/!#ZmG!sg%lQ!#p;P!#ofgw!#\h'm!#oi~!#oi2^!#oY27n!#oY[Q!#oT9?!#oTbmO2S7o!#oT^!#iMY!#l-'7!yh$p!#i[0!#i-$!ul;@O6!#bz&S7q!#l&|7!#{9&!uX^7iQ!#n/$r!#l5S!tM+!#c}$!{rD!#k]E!#sk_dO3S7t!th$l!u=I!#3<'!#l%$[O2S7uO3!#h_/O7S7v!#mf~!#mf8wQ!#mS$w!w00!saA!x2&w!#4n+!wP;n!#mSww!#oONp!tz4!tAWr!tAT!zt0!#mS0!wtWq!#{u/!tOBt!#:6/O7S7xO8S7y!#mG0!s$%Q7@Q7CpB212:!s+$;!s+$<!#ku$!#km$!#ke$!#k]$!#kU$!#kM$!#kE$!#k=$!#k5$!#k+$!#j{&d5__x1!#lZ$di2e!s5$!#l[$e!#k9$i2f4__p!sI%f!#X-P!#jm'6!#k?+=O2S7zf8!#jw-{!sP27zf<!sF/!$oY%f!$p~'f<O2S7}!sF'~!#k<+8!#k<$80!#k</80!#k<+7T!sj&9O2S8!'Xz%f9!#k/=?O2f!'EP-f=f@!#k/'7J!#h#+:f=!'z30:O2S8!tE$fE!#h/-S8!se$7}!#iw/2!sc1<!sX%S84!tE&?!#jX$85!t@/;O2S86!#iM$!+^`/>Q1[O2f:O!%1i&!#iu,!uq$7f?!sS+?!#j1$88!#j#$!u^'!t?&9!#k:8?!#kz$>!tA,fAO2S8:f?!#k70@!#l:$!sO&8:f@!#k42LQ1Ff;!#l&/=O2!#mP$!#k,[!#k9rd!s+$e!#kE$!s+$f!'uH&p+031Q7^O2S8;!#p/$7XQ7YQ7ZQ7[Q!#jp/7]Q!#jQ3p+02np+02o!#j[8!#jV,h!#j[$J!~c$I!#e^$!#ej,L!#f5$!#fA,!s8%!#fS$P!s8-!#fq$R!s8-S!s+$T!wU&Jp+02`!wX'!s3$p+02_O2fJO2O2e!sT$U!s+$V!s+$W!s+$!#i0%!s+$Y!s+$Z!s+$[!s+$\!s+$]!t>-^!s+$!#h[G!s+$!#hP/!s+$a!s+$b!s+$cO3i2g2HxpB012g!s+$0Q1@Q3k!{<$=p+02QQ1Of1O1O!vu$R!s4+!'b},1!%B1$UQ1|!sX$p!%1i&!%1d+!+Y0$g01\WS8<!%0~%Rp!%5E$]!%Ta$!${%&!s`$!|]$O1Q!sS+S!sS&!#pb+2MO1O2O4!|}&!s}1NQ79O4O!%75&R!tg+!%2H$!sI$p!%3f5O9f!sq-T!sI$!tp8L!tp4V!tb$!tp0P!tp9U!t\$!tp+!t#1M!t#4W!t|$!t#0Q!t#9!tQ$R!t#$!uo&V!t>+!uB$!vd$!v'$!u~2M!%6>$!tV-O!tV4Y!s^$!tV0S!tV9!sP$U!tV$g01]XS8=!'i1-!sF%V!tZ+U!+d7&p+02WQ1i!t%&!t>$O3S8>!sE$^!sa+RQ1_!si+QO2Q1!|~$!uT$PO2O4S8!+Do$s!sY,!sz%3S8@!w83Q!u`&S8A!%8[+Z!t6&!+QV9p+02TO1O2S8B!+Q\'!s;+!+Q_&S8!#;b$j!uG&!s3$zQ1{p+02Xp!wW0QO5S8D!sH$|!u++!sE-p+02VO5S8E!sJ$}p!va0!sE$SO4S8FQ1k!t$33S8GO2S8HO2S8IO2S8JO2S8KO2S8LO2S8MO2S8NO2g01^3p!uu'!wm3p+02:!ua$CQ1Dp+02W!%;6-!s7$!#;x%OO2!$~@$Nf1Q!%:j1U!%:j'V!%:j+!%7T+!'kd$8P!s8,V!s8%!u>$RQ!%:`>!%9m'UO1Q8P!%9P%8PO2!sq,Q8Q!s>'Q!%9h&CO4S8SQ8R!%9C+!tC&T!#@h$!sR$S8U!sF,X!sF%V!sF&!t{+X!%9c%8WQ!%9^-Y!s;%XQ!%9S1!&C1'!%881!&@o$!%2;08Y!%5=0!sO$\!%9>-pB0128S8Z!%98;\!tV%[!t%-!sX$\!%4,%!&eP$S8]!sb%!u1%!%4,3!%3_$!tm3^!#z4H!t6$!%ud$S8_!t6,d!t65f!sL&`!t93a!%0G%!&1L$S8b!%0G/f!%0G2f!%+y&8`!#GT,8c!%0G%!t5'd!%0G5!%pD$S8e!wm%8e!uq0S8f!%0G%!sN'g!%0G0}!#>T$4}!%0G08h!%0G%!%,b%8i!%0G2!%},%!%0G,8j!%0G%!sA%S8k!%0G2j!s?&l!s3$!s_,m!%0J+!sI'neS8oQ8n!vf&!u4'p!vf0h!vf3h!vf'4}!vf/q!vf&!uC'r!vf6!u''sO2S8t!vi$s!vi2u!vi&!sQ'v!vi08l!#G;%l!vi2w!vi&!uQ'x!vi3!%iJ$S8y!vl0z!vl&!sD'{!vl3!%5y$S8|!s3$!s_,}!vl,!sI'~eS90Q8~Q!%3h4!%u9$S9!~E&91!uk&S92Q!%3a-7]!sG%7]!sG+3!$&F^!%1k7<!~\$94!%1n'95Q!%1g1<!#4?83=!sa%6!w>+97!%1jIQ!$%+-6<Q!$rH9!$sw'!$ry+z!$wd59!$m{&!$wd/!s/%fQ5K!sR+S99!sP&!sY+!s85!sk6X!s/'_!%#l$9:O3S9;!s|+<!s|4<!s/48!s8=!tcF!sSQ!t^~!t^~!t^~!t^~!t^9!%$?-!%'M:!%$4'!%%F&61!{C7=!sy'!$3&-!s/%O!{C1>!tK4fQ!%-a:!$2c'!%&/'|!tK7?!tK4T!tT-!tK/!~5'!sY?[Q!%16$!sY&A!sY3!s85!sk9!s/%_Q!%3k$!sv+B!vH=P!tH1C!t6'!v{5TQ!~7-D!tpE!s86!v%5!$y6W!sw,!tU+!t}'!u7+!s\6A!tLE!tp5!yR+!t1,=!sA4!uW4!u&?A!sJ=!wD4!w-5!vPc@!t^<!s8?!w-=!yr+!xxb!w-0!$,w~!$,w~!$,w~!$,w>M!$+5C!$w>Dg!$&8~!$&8=d!$&&S7;!#r3+!$%U_!$dH'!$^j'<!vv%hQ!$^o'!t0+!$^d+!#pJ~!#p+$!#D[G7GQ7HQ!$Zz&f5!#nY-f5Q79O!$X-%DQ1Mf6!%u/,89Q7!#I5%f8!#n`=>O2S9EfCO!#nc,<f?!#nc'8!+x`,9f<O2S9F!#n%-9O2S9G!tS'9F!$Zb77!+o\%84Q8!,$?$!sy$7U!#lG&7W!$Xx%7M!#mG587!$Z<-f@O2S9H!#n,&!sH%8!sH'9H!#mY$!$YG6<!v[%<!$YGn!#V1&!$YMq>!$YM&9I!$Y=%!%}g$S9J!s6&!%+h%9K!$Xv%!s6'L!#Kl/>!#Kl$M!s}-!sU%!su'!#dv/!sU'O!sH$!s|$p+03;!#mp,lfmfqp!&7M%!&,0$;p!&#$&DO!$UE$!#mrx7_!#mN~!#mN]Q!#^i$8TQ8UQ8VQ8WQ8XQ8YQ8ZQ8\Q8]Q!#[QI8_Q8aQ8bQ8cQ8dQ8fQ8gQ8hQ8iQ8jQ8kQ8mQ!#WL$8pQ8qQ8rQ8uQ8vQ8wQ8xQ8zQ8{Q8}Q!#T&'!#SZ$!#S?`!#Rq$97!$V_`!#H8'PQ9:O!#Ec+P!sP4!$Tu'XQ5LO3S9!%[V'9!%=>&9R!t-=UQ5}O3S9S!s\+T!s\'T!s\4!%Mc'JQ!%OC$!sY&U!sY3!s/,!tR>!%X/-!u0$!$YI'9!%?Q&!s/,!t$5!tC>!se4!uo8!vw0X!sY'X!sb=!#J@'o!$W0/9Y!tO4Y!ts=Y!s}@!$W],9Z!st4!s/+!sA5!v55!td>!w[+!ye46@Q!yW-[!sN'[!sN4>Q!yI-\!sN'!s/>!sr>@Q!xi-]!sN']!s{F\!sS4!s/>!snY!u-4!udY!snl!v>~!v>~!v>E!zI'!z[,!|eX!|D~!#3\'!#32<!#4^j!#654!swQ!se5P!#PQ~!#PQ~!#PQ~!#PQ?!$U`D!$T\D!$Sc~!$Sc?w!#PQTw!#PQL!$JVD!uLD!$M{D!$Kdg!$CbD7r!#R52!t<;v!t<ai!$Kj/!#SK+!$Dy7!#SY~!#SY%d!s+$!$Dk%!s+$!$DcR{Q7|Q!$CZ&f7!#St/7!#St+7TQ81Q83!#R-&DQ86Q7WO!%,d-!#S1$^!$@;$!$AT/?!$AT$;!s9&f@f!&N=&!$@C,9O2fA!sY+A!$@T$@!sY$85!$AJ8A!s\%@!s\+@fCO2S9_fAO!$AJ/B!st+Q1DQ9_fBO!$AJ6=!$B=/?!%/I$!#S<o!#SBl!$AVA;Q9O!,7{&9IQ9JQ9KQ9LQ!#Rv/9NQ!#RW3p+038p+039!#Ra,!#R_-!#RZ'31p!$B6&4!#Ri$!#Qs$!$A]~Jp+02jO!$A],jp+02i!$A]~!$A]g!}S$!$AW%O7Q8=Q8>Q8Ng01_DS9`!}E$ip!$8L$!s3$rp+02Xf0p!$6}$i2h1z!se$hp+026!$;%0?O6!sy$?Q8!&K{%8=Q8@Q8LQ9`Q1a!&O[%!t&$a!|Q$!$:C'!ve&S!$O1$9aQ!&P=0f0O2S9b!&P81!s\,3bO2S9cQ!&M67!$:}$9d!&M9-!sa-dO2S9e!&M<8!sa&fO7S9g!};%0129!uE'c!uE<!u84!ur&!'l~$7S9h!sW3!u3-!u_$!t>7d!t>1!sk@!ux/!tD&!sQ0!uh-9bO7!t;-8=!sO,!'v@%2R!w_&i!uM9!vF&j!wg2!sd,!wg%k!uZ-dO7S9l!sR8!wX$m!tn-!wF$nO2g01_bS9!~_$!$=o$Q!t`/9jQ9iQ3jf?f9!$=B2S!$=B'T!$=B6SO1O1S9p!s8,T!s8%qO3S9r!$=BHSO1Q9p!$=&%9pO2!sq,Q9q!s>'q!$=B&AO4S9sQ9r!$<z+!tC&t!#df$!sR$S9u!#]w%!$<t-W!w7%v!$<t2X!s>%w!$<w5!$=O$9x!$9x19y!$<z5Z!$<z59z!$<z;Z!t%%{O!$<z09|!$;j%!&GC$S9!&Pb%!u7%!$;j3Y!$6D/!tm'~!$<zM!&B-%:0!t6,b!t65!$=H%:1!t92:2!$9:%!&B&%:3!$9:/d!$9:2!sn%O2Q:1!$9:,:4!$9:%!t5'5!$9:5!$>+%:6O2Q1FQ:6!uq0S:7!$97%!sN'8!$970!$TP%8`!$970:9!$97%!$>E%::!$972!'/`,!sZ';!$94%!$<#%:<!sZ-}p+02h!sR,=!$9#+!$;h%:>eS:?Q:>!#dkG!$9K4!$:R%:@O2S:A!v&$!#jn$O2S:BQ!&F133!&u8$S:C!vX&C!sT+D!$9[s:O!&DH-:E!$9X2:!$9X9;O!&DA-:F!#G0%!#S=%!#yP+EQ1@f1O2S:G!#yZC!%`2\!#Ny+!$t_83O6O7S:H!#KZ+!s{Ch!#x+&q!$|a$:I!#OW&!#K0F!#w#'!%Ot&0!-E=$S:!&V$%Q1Mf1!#9f$:!&Um-!#F-&Hf0!#Gz'!wM$!$du2!wb%2O2!s/$p+029O!%Fv$!#DCy!u+&!{7%!u/%L!#D4~!#D4_S:MQ!#9m$9tQ!#9S'9vQ9yQ9zQ9|Q9}Q!#6uI:0Q:2Q:3Q:4Q:5Q:7Q:8Q:9Q::Q:;Q:<Q:=Q!~}P!~R%!~&a!}_%:F!}&7!|xF!$$dEqQ7!$$Y&!%k'4!sfE:IQ6rO3S:N!$%D/!|LC!|C$DQ1Mf0!{X&;!#KI&Q:KQ3jO2!&`e,!|?%f0!{j+5O!%OV$!{j}MQ:!%]A$S:O!tX$!{h~!{haP!#734!%6z$!y4,!#5[D70!xj'!w}:Q3~f!%R%$IS:Q!}'~!}'~!}'s!vu?:IQ6hQ!#9D'!{tM!#6q$RQ:R!#=D%!{^'O!%W}$!{Y|:LQ!#88~!#88ag01a6S:SQ1DQ3!'wb%!}^%1MQ9iQ4QQ1Ig01aPS:T!sH$!$gK$!#B-$UO2g01amS:V!'#>$:WO2!s`&!~C%XO2S:Y!{>~!{>~!{>~!{>4!#9+%!#8J'`Q1@Q70g01bMS:Z!sC$!&0@$aO2!%xY,!&,5$:[!#me%70!#9j$:N!|/QQ1MQ:RQ:UO2Q1I!x2%:R!x2&\!|@~!|@7!t]&L!t]-:O!|P~!|PaQ:YeO3O@Q8=Q9lQ9nQ!#V{0!#Ww/!#V{%;f9Q:MQ:PQ!#8B~!#8B~!#8B~!#8B8!#Jn+!{n%bO2O3S:]!{OO:R!#8[$3bO2S:^!#8X~!#8X8!#Iw&!tO%_!{;~!{;c!#8`$c!#8`2k!#8`$Q:T!sC$!#8[-`O2Q:WO2Q!#8C$a!#8C~!#8C~!#8C~!#8C=]!#8C'Q!#8>/cO2Q!#8-h^Q!wj$!#6O$!#7{~!#7{=_!tR/!#7{~!#7{ba!#7{$!#7r0!#h?/!#7r%:!#7r'!#JNe!xb&eO2S:b!#JYB!#VR$3eO2!#Ja&!#9B~!#9B~!#9B~!#9BFd!#9B$c!#9BWdO2S:d!#9B~!#9BA!tO$e!#9B~!#9Bgh!#9B2mQ4QQ3eQ:T!sC$!#9B-fO2Q:VQ3!'l3$!#9G$g!#9G~!#9G~!#9G~!#9G=c!#9G%:b!#9G0h!#9G-:b!#9G]dQ!wo$3e!#9G~!#9GAe!tR/!#9G~!#9GbgeO3O@O4O4!#};%!$%H%CO6!#|q%!s7&DO6!#{y%!s7&EO6Q8@eQ8=Q8CQ8K!#~%&!%<2&!s3$!%=:,R!%=:&:hQ1ug01c0S:ip+02[!s|$!%=?8!#j~$j!$&'%!%=/,!#~1&Ap+01Ff0O!--e5!#~}$Q!$]y&2U!--e@!sU%S:k!#xq/!$#i$!&>i/!uE$O2!#l:-2RQ:kO2S:l!#l=02RO!$d^':l!$c1,!t|6V!t|1V!t|B!sU$S:m!t|0V!t|9S!t|2SQ:mO2S:n!t|2S!t|-n!t|+Q1uQ!wq%\p+02T!%B2?!-pk0!s8+O7!'bM$9w!uX,X!uXB!#~7$:oQ9x!uI5V!uI2VQ:oO2S:p!uI2V!uI-!-@|+!t?9!#~M$:qQ9{!t?5W!t?2WQ:qO2S:r!t?2W!t?-r!t?&!v`,`!uo$!v`@[!v`4[!v`,!u&4\!sT$8[!u#5Z!u#2Z!s^0]!#:t&s!u62Z!u6-s!u6+!t%1[!t%2[!t%0^!t%'t!t%2[!t%-t!#lt%!v7'd!uC$!v7@_!v74_!yq/!tl+]!tl2!&Bg/2`!tl%!ti2]!ti,!s[%^!s[0a!s[';O2g01dX!t/0d!%GZ$:up!%VD3!%\Z$:v!sM$!t0%!#5k,_!%Na&1C!sw0e!sw$!st6!tb/c!w,'w!sY$!s2%x!sn0a!tM$!sn-!sR%a!sR%y!#q%'+01hf!,Ow%!sf%!uB%_!tL/_!tL0b!tL'z!uQ-!sa%v!sa-!sE%`!v|'CQ:xQ:y!xe,!s'$a!xe@d!xe4d!xe,!uc-g!vS+b!u,/b!ss0e!u,%!sV$!u&-!x6+!sB&c!sh/c!sh0f!sh,!ul%!#NL$mp+02l!sl%!uD?g!#3j${!uG0!s;$!sb%:{p+02=!/?S$!%Ng,e!%Ng2e!s}0h!s}%!-AU%p+02af1!$68/i!sH%}!$682!+,?'!$521k!u^&!$30/~!$625l!$625;0!$62;l!s~2!sU$1!$4w%!%Dg%;!wD%!~+$i!$4w$:A!tX0;3!$5i<!v=$n!$2P$!$4w-oQ!$4w1o!$4w&!$1J$!s5%S;4!$5++!$5%%!+%c%4VQ:!$Lw&4Y!$1L+Q!'Wy33!%DS$S;5!y_%;5!$4`/!$4]$!sK&!$3~+7Y!$4P,!$4M$!&P\%!%FX13!'~1$!s0$!sV,!$4Q%!sC&S;6eQ;6!$4&43!'|~$S;7!xf%;!'zo$O2f1Q!'PN$9!'PN/;8Q51f:!'P'$;9Q4Ef4!sO&>!sO1:Q55f?!sO&;Q4?f7!sO&D!sO1<!$3~8?!y1+129fE!so&=!zm/!sJ%!$4&5@!ym0!$T1:!$`Y$!$mO+O!$mO,LO!$mO';>!sP4IQ!'OM+;!%2~&!s/,>!s/3!'1k+Z!sA4R!sJ<!'PO5!tq+[!%=X/;@!tR4!s/+@!$c0J!&8\8!#[h$f2!$7O%4O2!&804If3!&7{,7!s='Lf5!&7t0!&7q~1!&%8$!'&H4iO3Q6w!&4A+8!$aWw!'%4$:O2S;AQ!&69X;A!&08$;B!ty'7S;C!t|D!&+_^73O3S;DQ6hQ;A!u#H;B!$_]/!%56a!st%!&wJ~!&wJ%!uT-y!tu[!&28O!t?+O7S;E!uQ}!&'T,S;F!$@l:9O6!wpcD!wphx!wFYD!wF2}!%<Hdw!&=R/!$ge+>!$g_{!%;z<!&+3'2!#?{'f7O2f3!#?b,1CQ1Df6f!#;7$f1Q1R!#F1/f3!$e-$7!#F'%\f!-]O%!sC$8!s>$!&n>&!%;\08!#Ln&!%;O&CQ7I!&#x,7!$<V-CQ!&o}/!$EK,!&oq&!u?$:!%=J$!#?R&f9O2S;GQ1Ff9!%:]b!$f/N!%:3/A!#V`%!%9x%!+7V$S;Hp+03>!#Gf-3!-_r$!s\,!#A`$?!#BE'?fIf@fHfJfOfPfXp!+8}&>p+02BOA!y5$I!#_a,!#a{-!#`,$Q!s8-!#`K$_!s8-SQ1CQ9EQ1Ff>!vN&!#al$!#aHkQ:}Q:~Q;0Q;1Q;2Q!#Gi2Mp!%d>+;I!#G`/m!#G`2m!#G`&91!$UY,;J!#GV%!%da%;K!$UY5!#Hg$S;L!#ET%!,{V$!y4'S;M!$UY%!sN'N!#H+/;!/jY%;4!$UY0;O!$UY%!#I;&P!$UY13!+IY,!sZ'Q!#H2%!$Sb%;R!sZ,;5p+03!&%['S;S!#H-+!#IR&TeS;UQ;TQ4yQ93!#Gd$;8Q55Q;9Q4?!#GL'?!#F{0VQ:Ef@!#F[%WQ:F!$s:A!#D?2T!#DH,!#F2-!%&%&!s/>!%5H8!s/%!'k8'`!'`5$;Y!#DR%!t+%!#FD'Z!t+OOQ!sm%!sk&[!sP?!%:n-;!%-e&!s/,[!s/4!sJ8!#Fw^!#FB&4!#FY,!#G+&5!#G+6Hf8!sQ-3Q6I!#Fr];F!$W0L!'Gc&15O2S;]!#FgK!#E3x!'3T$!#D}P^!#D}L!#??9!#A-8:O6Q!#B\G!uG@oQ6YQ!vv+!tpZ!#B{<;!#B{F!'=6a!%&z%4!u:Ky!t1[6p!#GKH!#KH$^Q!&P;5!#C^`^Q!%+E8xO!%+A~B!%'{LQQ7N!#CZ/8!#CZ,Mf8!/|<$!#C`-5!#C`$9!#Bp'9f7O2f5!#C4%f;!sQ,:!#CT+!&Ge$!#Bn%9f:!#Bm$;G!%&6$!#D31!#CN,!%X]+!t\$9O2Q7!#u7-!sr$2Q1Mf;!%,00;!%,0$9!s9&f<!sN%LQ1F!&H=$Q1DQ9^!&H#$!#D,[!#D3T!%'<$!%&v/!#Ca$<!#D?&!#mC&3!#gY$39Q94!#D?/<!#D?,<O1p!$\<%!&EZ$7fDf1fCfEfKfOfSp!+V6&op+030p+032OD!yn$I!#Bf,!$#+-!#D/7!vV$<!so$O!#hN,op+02n!'7G&!#DDe!%%F0!#gL/!#hm$;^!#gL2h!#gL9i!#gL5;_!#gL5j!#gL6`!#gL;j!#gL6a!#gL%!$qi%;b!s_%!u-%2Q46Q8t!tX1c!#Fa5!&,<%;d!#Fa/k!#Fa+8yO2Q:@!#FW-e!#FW%!$qm%;f!#FW/8|!v:%8|!#FJ1g!#FJ%!#G|&h!#FJ/!&,$$DQ91!#FJ1i!#FJ%!#Gm&j!$t}2n!#FJ4k!$t}%!#G]&l!#FJ,!vS$o!sR,!&2l,!#GU&neS;oQ;!$2W$D!#FJ9;V!#f688!#f6-S;pQ;W!yS/!sF%!#f259!xS/S;q!$s69!$i2D!$q{,7<!$qCO!$q2&f!${[-!$q#:7!#3$/!$u|%!$q61!%,#$+037fI!$q3/!~bJ!{7'o!~HhQ;^Q;_Q;`Q;aQ;bQ!{w3!#pE,;IQ;JQ;KQ;MQ;NQ;OQ;PQ;QQ;RQ;SQ!#LW71Q!#l},;:!yD$!#le+!#lT-!&3<%129Q!#l>1=!y2-9M!wK'!#<$%!$ES3!&yO,!#no$!#HL'S;r!$oHh6tO3S;sQ!$oKT!s[&!$o=J!#?R$!#>b&DQ1M!#P6$S;t!$oH,f1f2O!$oF4!#;Q$f0!zP0?O!#y=$3<fM!z:0!#W9[DQ8;!$o8,!#W2l!$Jue:[!wd'!$Jj@!$Bb'!$Jo'!{{A;dQ;eQ;fQ;gQ;hQ;iQ;jQ;kQ;lQ;mQ!#5|G!#5Y$;qQ!$A,^qQ!#mk/!$@QEf0f0!|v&!$@?%7!$@?/!#41Jp!#?[&!#43hg01e3Q:{Q1EO2g01eZS;uQ1D!s9-f:S;v!s6'O2Q!sF&|!$H+$;v!s1+!#75%!$%0,!$$f$;w!sF$S;!+a2$!-tj%2fQ4!0,l+:TQ;w!$Ha-!$H^$!+FA&1S;yO2!s_+;w!sI%f0Q;xg01fV!tH3j!tH%z!tH&{!tH0g!tH3z!tH2!t;-gQ;zO2O2S;|!%<m2iO!%<m&j!%<m6i!u-%}!s8,j!s8%~O3S<0!%<mHiO1Q;}!%<U%;}O2!sq,Q;~!s>'~!%<m&WO4S<1Q<0!%<m+!tC%<!$'<%!sR$S<3!sF,l!sF%4!sF&!t{+l!&S1%<5!#E[/!/w[$<6!#E[2n!#E[9o!#E[5<7!#E[430!#E[5<8!#E[:30!#E[5<9!#E[%!#B{%<:Q!#=J'm!%;z-;4!t`3;!#<j0!$O:-!%=$23!+}I$S<<!t++38!%=$33:!sL&=!t93>!#Fj$39!sG&?!#Fj-3:!#fM1!sn&O2Q<=!#Ft,<@!#Ft$!t5+A!#fM43!+}Q$S<B!w`%<B!#G%0<C!$/P%!sN'D!#G%0N!#G%%N!#G%0<E!$/I%!%~4%<F!#fM2=!#G%3<G!#fM%!sA%S<H!$/\2>!s?&I!s3$!s_,J!#fZ+!sI'KeS<LQ<K!vf&!u4'M!vf0<!vf,9JO2!uD$!s|,N!v\&!u9'O!v\6!ty'P!v\&P!v\2Q!v\&!sN'R!v\0<I!v\%<I!v\2S!v\&!uD'T!#J',H!vR0U!vR&!#p%%<V!sP,9Lp+03@!sR,W!vE,!&'B%<XeS<YQ<X!$3+5A!sI&Z!uQ&!+iM$O2S<[!%@,5F!sT&\!sT&!+h@&S<]!$V~=8Q56Q49!$V~+5Q59Q4?!%@,@P!#Ku/<^!%@,2!+rM93!+rM/S<_!#[=$!#[C/!#>'2!#Ekb!#>B$!'vb'<`!#|t]!#bi84O6O7S<a!t#Du!sHD!s_E!#fHO5O6!sXR6!sX=<a!s[;7!'9-+!tw+<`!#aeS!#aA%i2i4__p!#YW$ii2j4__p!'qz$j!yF61Df!+o<$!~3&1Ef2!#~D$!#`T%3Q!&:h1!s<$4!s<3Cf7Q1Cf8!sm$!sp'5!0_N$!#`,$!#Mp+D!se%!#9$/!s+2!#_R0!#_-%!s+$i!s+$j!%c2-O!#KJ/R!#=R$bO2S<c!#L6%NQ1@Q<b!|[0!+zg$!#~n+!s=/Q!#`>'R!$U9,LQ1DQ<c!#Sv1!&m~&3OQ<bfXfafmp+02CO!wu%!$`8|!uj-C!uj%!,zw$!&~%~!&~%ak1l!zH$kf0O1Q;vQ!#G\%Q:SQ;{Q;|Q!#C^$<2Q<3Q<4Q<5Q<6Q<7Q<8Q<9Q<:Q!#@SI<<Q<>Q<?Q<@Q<AQ<CQ<DQ<EQ<FQ<GQ<HQ<JQ!#<N$<MQ<NQ<OQ<QQ<RQ<SQ<TQ<UQ<VQ<WQ!#9S'!#9'$!#8[`!#88$<_!#7RE!#V$E!#V-'!$h^$[!$h^&t!$hV,[!#oP$;s!#O'G!#Ug4Q1Mf0!#Jg0f1!#Jf1!s4+Q;t!#Oc&!#Ut'<b!|2&!t6$!$i,~!~j%@!#Ld1<d!t|<!sW'<dO!%lh~!%lh`Q;|eO3i2l1!#jK$lf0O1i2m1sn200112m00021112k1112li2n2s!#Ve$nO@i2o3AP!$+#$oi2p3AP!+&;$p!,5N$!sj$0!s#$12!s/&i2q2a!sh%qi2r3WHI!sY$ri2s3WLO!s3$s!sf'1!sf4!sF$^i2t4WLEN!s4$t!t<+1!sT;u3WB!ti%u!sS?!tc%v3WNZ!sS$v!#Rh%!$lB%BO6Q8CeQ8=!'%$,8Jp+02>Q8=Q8DQ8IQ9`!#R=+TO1!s3$Cg01g0S<e!'%Q%Y!%pH$SQ1]O5g01h=S<f!sB'Q1h!sb&p+02RQ8BO5O2i2w1b!td$w!t1$!/}='!t6+!s8'CQ!t6,!tV&U!sr%!t>%S<gQ!t<,!tX%!t4,x1!/aV$x!$np7CQ!sc0!tM&U!'5S'x!%qK%O!,a8&9p!-86$!vf3!s_%!s7&@O6!%jI+p+02AO6Q8D!$pL$EQ8H!tZ:!'0^'Z!uT+4Q1CQ:h!sA,!$pM%:j!'1<4!s\$W!'3m%O!%oM,!'1^0R!s~+8A!sc2RQ:k!s~'S<h!s_2V!t%$S<iO2g01iKS<j!sc/!t'+f5p+02K!%vw$<hQ<iQ8AQ!sS+[!t=0f2f0!vC%LO!+5%$vQ!s~6VQ79!xI%KO7!$to$!{14E!w#%FQ8G!w#:!#?{$8Op!$p3&!#wZ&!w2$2p!$l>&Q:h!sU,!sH%X!$bM'!s_2:jO2S<k!sJ$!#A0,!sE%T!s~+!s\&!sO%T!#Ci-!yp/Z!uM6F!s8$=!$Sg$!s$/!'8A%!v>$Xp!'9/&!'8P+!'3S1PO9ei2y2W!~k%yi2z2WW!s2$z!#57<!#3y&{2WS!s2${!sR?2!sR$|3AG!$AY$|!tr&!'9o,p!'<t/!'>q+!,MS$!tr$}2C!$'7$}i2~2WK!s2$~!#5mC302LNpB0130!sR=i313PVH!sM$1i323PV8!s3$2!uzD333PV!s3$33!sSE44_H!'PM$34!u1E54_H!+=/$35!sTE64_H!+=l$36!sTE73_H9!sS$7!sSE83_H!v/%8!#:T'!sS<93_H!}k$39!sSE:3_H6!sS$:!tUE;3_H5!sS$;!sSE<3_H4!sS$<!sSE=3_H3!sS$=!sSE>3_H!x2%>!sSE?3_H!x1%?!v+E@3_H!x0%@!sSEA2_!zp%A!tT?!#B-$013Ai3B2WP!s2$B!t+EC2WE!sR$C!uZED3S!#@p$3D!sSEE3S!#A8$3E!tTEF2S!z6%F!uZCi3G2IV!sR$Gi3H3APt!s3$H!s_+!}K<I3WRb!sS$I!sSEJ3BLK!sS$J!sSEK2RG!sR$K!sREL2W!#4V$L!sREM3ARR!sS$M!w7EN2SC!sR$N!sREO2GZ!sR$O!sREP2ZS!sR$P!x6=i3Q3IV!|;%Qi3R3RG!s3%Ri3S3EHD!s3$Si3T3EWB!s3$Ti3U3ES!s3%Ui3V3E!v7&Vi3W3E!#8T$3Wi3X3E!#8U$3Xi3Y3E!#86%Yi3Z3SC!t6%Zi3[2A!{0%[i3\2A!vV%\i3]2K!|z%]i3^2A!s2%^i3_2WM!s2$_i3`2A!x/%`i3a3SA!yj%ai3b1k!s1$!#F+$9i3c1h!s7$ci3d1W!s1$di3e1!vA%ei3f2s!ta%f!sY$m!s+$hi3g2pv!s>$gi3h2HA!s2$hi3i1L!s1$ii3j2m'!s2$ji3k1!s`$3ko").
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
