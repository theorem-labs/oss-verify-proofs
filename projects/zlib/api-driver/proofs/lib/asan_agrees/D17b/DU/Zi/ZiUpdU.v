(* pc-inflate (Part D B-lib,           ): writes into the inflate state struct, for zi_libDU's writing calls
   (inflateUndermine, inflateValidate, inflatePrime, ...). Each call stores a few scalar cells and nothing else, so its
   post rebuilds srep_inf from:
   - fupd / is6_fupd: the scalar list after a write [a, a + k), field by field (a field keeps its value and misses the
     write, or reads its new value);
   - srep_inf_at_upd: srep_inf_at after a write inside the struct's scalar part (before the arrays at +152, or from the
     tail at +7144), given the scalars at the new state;
   - seq_upd_*: SEQ across the same core-field update on both sides;
   - struct_blk: the struct's block is one of LB's (so the write is a client write, and in X_state's footprint). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zi Require Import ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zi Require ZiLawsU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZiUpdU () := KReplay.lz_vm "#$$AI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX?0C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees6Malloc<!s,%Blocks5block!t9>Z00I:!t9T8ZlibSpec6zmodel6ZIface5zstrm!sxh<InflateState=i!s3%_state00C;!t-T4D17b2DU2Zi6ZiRepU;srep_inf_at!wt25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!yc>Z01!s`>t!sB<3pow!s}@2!tz82or!ty>3add!s]9eq!z%X3Lib3Mem2wa!sdZ5Frame5wmonoC:!x=\5DUImg5psegs!}NG1!yQh7IS_SIZE!u/[3J6U3IS6;is6_scalarsK!vfVJ6S8ISLayout7is_ptrs01C!}4r9iset_headC!#30k3arr!tvs7is_lens!s~wwork!s~s8is_codes!wwv_window!t$f4Prog3bl!uut;is_self_!t&v=!ux+!t+w7is!{u%!#3Rf:isk_ranges!#4Jhisk_invC<!ss\3Tr22Sp5ZRepU8zsrep_hz!swlgzh_addr!#6<b:is6_arraysC!#=V7not!#:<U2E16MemRel5cells!tu\D6U6Segs6u8s6u_!#:A0!#DD13nat!#E0-!sE71!#6}l7arr_len!sxrget!{&h=isk_blocks!z7iHookU8HOOK_HDR!trh6isk_wr!srh9isk_apar!#DF<6modulo!{O9iffK!#K6B2!#:]vwbits!t#xsize!t#xnext!t#xhave!#G3Y4Step8rw_cell!#3'<4list02I!#H@YCells4cell00K!sje1C!#St?7Z_to_bv!uDB!#5'm;zs_total_i!#5/m<!s|+out!vUf2!tiqdata_type!s}m8zs_adler!#PA9x00!#>Jj5zmsgU!u1m6zs_msg!#5cC!#TJ<3oppC4!sC&9micromega;ZifyClasses7rew_iff!sj<4of_N!skB5mkrel!#7u77iff_sym!t-34Znat3N2Z7inj_!#8B4!#U%+1!sa<9is_nonneg!u4<>pow_po!sN'!xs84True!#Vo=:pow!t6'!u~59SatDivModCZ_mod!sP&!tgC7div_mod!x&=mul!sC=div!sC<=mod!uj$bound!sMAneg!sM25!uL$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!w+=1!#9KY9LiaTuning9zify_done!#bt;:comparison!xE>7!sL%eI!xB5:ZM!{M,!s\$!tx$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sRN3!tOK5!sOK7!sOK4!sO67EnvRing3Pol01!#au?!#hg<!#<~$!wv76VarMap1t!un8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vBC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!yB8!t|37!sJF4K!uHL1!xf>5PExpr!sI8!st13Op2!y7/!us8!t8F2!sIE3!sIE5!t~I3!sMI5!w6F!sJG3!sJF6!uSE7!z@<8B!sm&!sH6!#3w,CZ!sT$Checker_sou!zu?bool!#u4-!sF81!t@A=!t@0!sR6!}e&4f!|P5!#:P$5False!#mi_5wr_a!#;V83and!#l0ad7ZdLawsU;!#]m$!sF$!#Bd78eq_ind_r!t>i>cells!sF%_in!#CA8or02!#@O<sub!#Uu<of_nat!zUE4!uc85proj2!x`+!t+&:!s,%_dec;Z_le_gt_dec!xh26Specif7sum!zC%!ts<2gt!un<1!#Jqj;grant_at!#c9m<o!s{/!#uG^?!{D$_transport".
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** ** cells of the struct (ZiKillU's helpers, here so that the zi_libDU calls do not need KILL_INF_U's files) *)
Lemma wr_at_sub : forall (m : mem) A n A' n', wr_at psegs m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' -> wr_at psegs m A' n'.
Proof.
  intros m A n A' n' (H0 & H1 & H) L1 L2 L3. split; [lia|]. split; [lia|]. intros j Hj.
  replace (A' + j) with (A + (A' - A + j)) by lia. apply H. lia.
Qed.

(** an is6 cell inside the struct's writable range is an rw cell *)
Lemma cell_rw_C8 : forall (m : mem) a v A n, MemRel.cell psegs m a 8 v -> wr_at psegs m A n -> A <= a -> a + 8 <= A + n ->
  rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C8 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_sub; [exact W| lia| lia| lia].
Qed.
Lemma cell_rw_C4 : forall (m : mem) a v A n, MemRel.cell psegs m a 4 v -> wr_at psegs m A n -> A <= a -> a + 4 <= A + n ->
  rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_sub; [exact W| lia| lia| lia].
Qed.

(** SEQ's core tuple keeps the mode and the two block ids *)
Lemma seq_core3 : forall s s', InflateIeq.SEQ s s' ->
  is_mode s' = is_mode s /\ is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s.
Proof. intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

(** the record's projections through its setters *)
Ltac isp := cbn [iset_sane iset_wrap iset_hold iset_bits iset_head
  is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
  is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits].

(** ** a field list after one write [a, a + k) *)
Fixpoint fupd (a k : Z) (m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: t, v' :: t' =>
      ((v' = v /\ (A + o + Z.of_nat w <= a \/ a + k <= A + o)) \/ MemRel.cell psegs m' (A + o) w v') /\ fupd a k m' A L' t t'
  | _, _, _ => False
  end.

Lemma fields_fupd : forall (m m' : mem) a k A L vs vs' size,
  MemRel.fields psegs m A L vs -> MemRel.layout_within L size = true ->
  (forall x, 0 <= x < 2^64 -> x < a \/ a + k <= x -> m' (wa x) = m (wa x)) ->
  fupd a k m' A L vs vs' -> 0 <= A -> A + size <= 2^64 -> MemRel.fields psegs m' A L vs'.
Proof.
  intros m m' a k A L. induction L as [|[o w] L IH]; intros vs vs' size HF HL AG HU A0 A1.
  - destruct vs; [|destruct HF]. destruct vs'; [exact I| destruct HU].
  - destruct vs as [|v vs]; [destruct HF|]. destruct vs' as [|v' vs']; [destruct HU|].
    destruct HF as [C HF]. destruct HU as [HU1 HU].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs vs' size HF HL' AG HU A0 A1)].
    destruct HU1 as [[-> D] | C']; [| exact C'].
    apply (ZdLawsU.cell_agree m m' _ w _ C); [intros x Hx; apply AG; lia | lia | lia].
Qed.

Lemma is6_fupd : forall (m m' : mem) a k S p s s',
  IS6.is6_scalars m S p s -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < a \/ a + k <= x -> m' (wa x) = m (wa x)) ->
  fupd a k m' S IS6.is6_layout (IS6.is6_vals s p S) (IS6.is6_vals s' p S) ->
  IS6.is6_scalars m' S p s'.
Proof.
  intros m m' a k S p s s' SC S0 S1 AG HU. unfold IS6.is6_scalars, Segs6u.s6u_segs in *.
  unfold IS_SIZE, ISLayout.isl_SIZE in S1.
  exact (fields_fupd m m' a k S _ _ _ 7176 SC IS6.is6_layout_within AG HU S0 S1).
Qed.

(** discharge a computed [fupd]: the unchanged fields by disjointness, the written ones by the given cells *)
Ltac fupd_go Cs :=
  repeat match goal with
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ \/ _ => first [left; split; [reflexivity| cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia] | right; Cs]
  end.

(** the scalars after a store of the sane flag (+7144) / the wrap word (+16) *)
Lemma is6_set_sane : forall (m m' : mem) S p s h v,
  IS6.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < S + 7160 \/ S + 7160 + 4 <= x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 7160) 4 v ->
  IS6.is6_scalars m' S p (iset_head (iset_sane s v) h).
Proof.
  intros m m' S p s h v SC S0 S1 AG C.
  eapply is6_fupd; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6.is6_layout, IS6.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupd].
  fupd_go ltac:(exact C).
Qed.

Lemma is6_set_wrap : forall (m m' : mem) S p s h v,
  IS6.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < S + 16 \/ S + 16 + 4 <= x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 16) 4 v ->
  IS6.is6_scalars m' S p (iset_head (iset_wrap s v) h).
Proof.
  intros m m' S p s h v SC S0 S1 AG C.
  eapply is6_fupd; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6.is6_layout, IS6.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupd].
  fupd_go ltac:(exact C).
Qed.

(** the scalars after stores of hold (+80, 8 bytes) and bits (+88, 4 bytes): one write range [S + 96, S + 108) *)
Lemma is6_set_hold_bits : forall (m m' : mem) S p s h vh vb,
  IS6.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < S + 96 \/ S + 96 + 12 <= x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 96) 8 vh -> MemRel.cell psegs m' (S + 104) 4 vb ->
  IS6.is6_scalars m' S p (iset_head (iset_bits (iset_hold s vh) vb) h).
Proof.
  intros m m' S p s h vh vb SC S0 S1 AG CH CB.
  eapply is6_fupd; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6.is6_layout, IS6.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupd].
  fupd_go ltac:(first [exact CH| exact CB]).
Qed.

(** zlib 1.4 (                 ): the requested wrap's cell (S + 20; ISLayout's entry 32), and the scalars after
    stores of the wrap word and the requested wrap (inflateValidate at 1.4): one write range [S + 16, S + 24) *)
Lemma is6_reqwrap_cell : forall (m : mem) S p s, IS6.is6_scalars m S p s -> MemRel.cell psegs m (S + 20) 4 (is_reqwrap s).
Proof. intros m S p s H. exact (MemRel.fields_nth Segs6u.s6u_segs m S _ _ 32 20 4%nat _ H eq_refl eq_refl). Qed.

Lemma is6_set_wrap_reqwrap : forall (m m' : mem) S p s h v v2,
  IS6.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < S + 16 \/ S + 16 + 8 <= x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 16) 4 v -> MemRel.cell psegs m' (S + 20) 4 v2 ->
  IS6.is6_scalars m' S p (iset_head (iset_reqwrap (iset_wrap s v) v2) h).
Proof.
  intros m m' S p s h v v2 SC S0 S1 AG C C2.
  eapply is6_fupd; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6.is6_layout, IS6.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupd].
  fupd_go ltac:(first [exact C| exact C2]).
Qed.

(** the one-cell munch the stepper leaves, as pointwise agreement *)
Lemma munch_one_ag : forall a k (m m' : mem), munch [(a, a + k)] m m' ->
  forall x, 0 <= x < 2^64 -> x < a \/ a + k <= x -> m' (wa x) = m (wa x).
Proof.
  intros a k m m' MU x Hx Ho. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
Qed.

(** ** srep_inf_at after one write into the struct's scalars *)
Lemma srep_inf_at_upd : forall (m m' : mem) L HA pv z s s2 S W h a k,
  srep_inf_at m L HA pv z s S W h ->
  (forall x, 0 <= x < 2^64 -> x < a \/ a + k <= x -> m' (wa x) = m (wa x)) -> wmono psegs m m' ->
  S <= a -> 0 <= k -> (a + k <= S + 168 \/ S + 7160 <= a) -> a + k <= S + IS_SIZE ->
  IS6.is6_scalars m' S (ISLayout.ISP pv W) (iset_head s2 h) ->
  is_lens s2 = is_lens s -> is_work s2 = is_work s -> is_codes s2 = is_codes s -> is_window s2 = is_window s ->
  is_self_blk s2 = is_self_blk s -> is_window_blk s2 = is_window_blk s -> is_head s2 = is_head s ->
  isk_ranges s2 -> isk_inv s2 S W ->
  srep_inf_at m' L HA pv z s2 S W h.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiUpdU ()) [] "#3:#p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<!sa%=pB1!t@$>Q1>g002]S1?Q1;g003;O1!sD%g004HS1@Q1;Q1@!s<'Q1@g004fg0068S1AQ1AQ1@!s%/g007XS1Bf<f:f9f8f7f6f4f3f2O9!sE%8iS1Cg009DS1Dg009`S1Ef0O2g00:>S1Ff0g00:ZS1Gg00;7S1H!uw$!uo&IQ1HQ!ua%JO2S1KO2!sa$;US1LQ1Ff1f4O2Q!t%$;oS1Mf4f3O2f1!sN&<LS1NQ1=f?g00<fS1Of2O1O1f@Q!s1'O3!ud%!s+%i201xpB1120g00=dg00>gS1Pf>f=O3Q1Df7!t@&Q1E!s0%L!s3$Mf6f5O2Q1Mf9Q!u;&!x7&?nS1Q!s4$Q!uR/RO1S1SO1S1T!tV$!s;$UO2!t+&!sn2!sc$!s%5!s>%!sx&VO1S1WO1S1X!sx'!s$,S1YO2f6!t--7f6!u#%:g00@SS1Z!vT&A`S1[fBf;g00BlS1\f?f:!s@$D6S1]f<f9O2O4Q1Ng00EPS1^g00F^S1_f=O1Q1_f>O1O3Q1NQ!sA$H6S1`f>O1Q1`f?!sA0INS1af?O1Q1af@!sA0JgS1bf@O1Q1bfA!sA&g00LAS1cg00MMS1dfAO1Q1dfB!sa+;Q1cO1g00NiS1efBO1Q1efC!sF+@g00PGS1ffCO1Q1ffDO1O3g00Q_S1gfD!sb$RoS1hfEfDfCO3Q!{$$T<S1i!wX-!wU>2Q!wG%S1j!s,%k!wU7l!ss=!s;+j!s_5!sc%mfMfIfEfHO6!tm%UMS1nfJQ1ffGO1!u,&Q1[fMfEQ1\fIfDO2Q1]fGfC!x'%Cg00V^S1ofMfEfG!u^'WiS1p!vH%fDQ1EO3S1q!v3$XBS1rg00YES1sfNfE!u7$3!sB$ZQS1tg00[0S1u!s8$[OS1vQ1@Q1bfHO1!yU$\aS1w!s:/O7!#3q&CQ1gfGO1!tS%^3S1xg00_FS1yfKfGfEfDO5!sC%`WS1zfM!s;%fI!s='acS1{!v3$DfGO4Q1h!s]&3O2!s$1Q1BfMfLfKfJfIfGfF!sM$9f@Q1iQ1lQ1mfO!tC$J!v|$Q1nfMQ1ffJO1fF!vw+PfHQ1\fLfG!vw%JfF!vw&Q1ofPfHfJ!sR&!vm'G!vm$O1Q1rQ1sfQfH!v`'Q1tQ1uO1Q!vQ+KO1O2Q!vL+K!vL6J!vL$Q1xQ1yfNfJfHfG!v'$Q1zfP!s6%fL!s8&{fL!s6$J!v8%!sS%!v86!ud$NQ1ffKO1!y+&Q1[fQfIQ1\fMfH!ud%KfG!ud-QfIfK!ud2H!ud1RfI!ud=L!ud1L!ud6K!ud/OfKfIfH!ud+Q!s6%fM!ud+M!s6$K!ud%!sS%3!xt5QfPfOfNfM!xz&HO9f0Q1nfPQ1ffMO1fI!ux+TfLQ1\fPfK!ux%NfJ!ux-TfLfN!ux2K!ux1UfL!ux=O!ux1O!ux6N!ux/RfNfLfK!ux+T!s6%fP!ux+P!s6$N!ux%!sS%3!x\6[fUfMQ1\fQfL!uO%OfK!uO-UfMfO!uO2L!uO1VfM!uO=P!uO1P!uO6O!uO/SfOfM!zu+zfU!s6%fQ!uO+Q!s6$O!uO%!sS%3!xG3UfTfSfRfQ!xM&L!xG%[fWfOQ1\fSfN!uc%QfM!uc-XfPfR!uc2O!uc1YfP!uc=S!uc1S!uc6R!uc/VfRfPfO!uc+X!s6%fT!uc+T!s6$R!uc%!sS%3!x24ofYfQfS!u/2P!u/1ZfQ!u/=T!u/1T!u/6S!u//WfSfQ!z'+zfY!s6%fU!u/+U!s6$S!u/%!sS%3!wj1YfXfWfVfU!wp&P!wj%of[fSfU!uC2S!uC1]fT!uC=W!uC1W!uC6V!uC/ZfVfTfS!uC+\!s6%fX!uC+X!s6$V!uC%!sS%3!wJ2!tw'T!tw1^fU!tw=X!tw1X!tw6W!tw/[fWfU!y3+zf]!s6%fY!tw+Y!s6$W!tw%!sS%3!w:/]f\f[fZfY!w@&T!w:%!u3'V!u31`fW!u3=Z!u31Z!u36Z!u3/^fZfXfW!u3+`!s6%f\!u3+\!s6$Z!u3%!sS%3!w&0gf[!sx/_f[fY!wl+zfa!s6%f]!sx+]!s6$[!sx%!sS%3!v',af`f_f^f]!v1&X!v'%gf]!t4/bf^f\f[!t4+d!s6%f`!t4+`!s6$^!t4%!sS%3!u+-!sl$cf_f]!ub+zfe!s6%fa!sl+a!s6$_!sl%!sS%3!tx'efdfcfbfa!t~&\!tx%!t$$e!s<%!t$+hfb!uN$d!t$+d!s6$b!t$%!sC$!t$'!sW$ifc!v%$e!sW+e!s6$c!sW%!sC$O3!tW%ifhfgfffe!t]&`!tW%zfk!s9&g!sk+h!u&$f!sk%ffdfc!sk%!sC$i!uI$g!sC%gfefdO3Q1Bfmflfkfjfi!t4&d!t-%{fk!s7$i!sW%jfhfgO3f0Q1hfkfifh!#34%!#IV%c2S1|fj!zz$5O1S1}O2!{@$!sK$CQ1FQ1EfjO2S1~!#O#+jQ1ZO2S20!#N60!s%88!#Hg92!{z$D!shF!s%5Q!#O2,22!sw'3O1S24!s2%5!tD;6!uC$27!xD+DQ20Q1GQ!#SH%!#Jx'RO1S28O1S29O1S2:O1S2;O2S2<!s_$g00cRS2=!~m&i!#Iv$2>!#Mp,Q1eflO1g00ckS2?!s:$!xG+pQ2>O1S2@!w/'DQ1Eg00dMS2Afm!#38$DQ!s2%Q1HQ!tU%B!u-+NQ1@!#3i+!sW$S2C!u@&!si'!x6,!x+02CO2S2DQ!wJ$!v&'DQ2DQ2<!#3M&!#4M,L!yE+efS2EflO1!ue&FQ1CQ2@!t\&!sA'!tc'l!tQ%!u%+pQ2FO1S2G!ug%g00g?S2H!uX$2E!uk+g00hXS2I!s>0!t_+2GQ1FQ!sD2!tO'HfnO1Q2Ifn!#WU2!uM'!#3-&rfqfpfofn!|U'!|M%!vt%|flQ!{p9mO2S2J!vj,m!{p&KQ!{6'26!sK%L!yx/KQ!yM&Q!yH+l!va&M!yH2oO1Q!yC6MO1S2N!yC/Q2Afp!y>-pO1Q!y6<!sO$S2O!y6,p!y60!uJ12OO2S2P!y6&L!y6+P!y6@Q2E!u4$!uN%Q!s}$N!sA2!t^'o!y15QO1S2R!vP'H!uF%E!uY-I!s90!y#,R!y#&!sW1!y#'q!y#%q!y#A!xQ-nO2S2S!v,,n!xQ&T!xQ/!sK$U!xQ/T!xQ5m!v%&V!xQ2p!xQ9VO1S2W!xQ3q!xQ-q!xQ?!sO$S2X!xQ,q!xQ1!uJ02XO2S2Y!xQ&!#_3'2Y!xQDp!xQ+Z!s}$W!sA12O!xE1ZO1S2[!xE,!u:$E!uM-I!s90!xE,[!xE&!sW1!xE'r!xE%r!xE=Q1Bfvfuftfsfr!~J&m!~D%!xY'pO!#bt,p!xV$!xS/p!y4-!sI$q!sI&!xW3p!v/&\!xW2s!xW9\O1S2]!xW3t!xW-t!xW?!sO$S2^!xW,t!xW0!uR%q!uR/qQ2^O2S2_!uU/q!uU'DQ2_!xeDs!xe+`!ur$]!sA2!tl's!~85`O1S2a!xq,!uT$E!ug-I!s90!xq,a!xq&!sW1!xq'u!xq%u!xq?!x$'r!x$:q!uJ&b!x$2t!x$9bO1S2c!x$3u!x$-u!x$?!sO$S2d!x$,u!x$6r!x$/rQ2dO2S2e!x$/r!x$-e!x$Dt!x$+f!ur$c!sA12^!wt1fO1S2g!wt,!uH$E!u[-I!s90!wt,g!wt&!sW1!wt'v!wt%v!wt;Q1Bfzfyfxfwfv!}k&q!}e%!v#$t!x0:t!uR&h!x02w!x09hO1S2i!x03x!x0-x!x0?!sO$S2j!x0,x!x06u!x0/uQ2jO2S2k!x0/u!x0-k!x0Dw!x0+l!ur$i!sA2!tl'w!}25lO1S2m!x<,!uT$E!ug-I!s90!x<,m!x<&!sW1!x<'y!x<%y!x<=!wi-u!u3&n!wi2x!wi9nO1S2o!wi3y!wi-y!wi?!sO$S2p!wi,y!wi6v!wi/vQ2pO2S2q!wi/v!wi-q!wiDx!wi+r!ur$o!sA12j!w]1rO1S2s!w],!uH$E!u[-I!s90!w],s!w]&!sW1!w]'z!w]%z!w]9Q1Bf~f}f|f{fz!|w&u!|q$!wq+w!#Fq%!wn0z!wn8!sW%x!sW$O1S2t!wx3|!wx-|!wx?!sO$S2u!wx,|!wx6y!wx/yQ2uO2S2v!wx/y!wx-v!wxD{!wx+w!wx$t!sA2!tl'{!|c5wO1S2x!x+,!uT$E!ug-I!s90!x+,x!x+&!sW1!x+'}!x+%}!x+;!w=-y!w=+y!w=3}!w=-}!w=?!sO$S2z!w=,}!w=6z!w=/zQ2zO2S2{!w=/z!w=-{!w=D|!w=+|!w=$y!sA12u!w11|O1S2}!w1,!uH$E!u[-I!s90!w1,}!w1&!sW1!w1'~!w1%~!w17Q1Bp+01Cp+0!s0%Ap+01@f~!|G&y!#a@0{!wQ&!wN2!sZ$!wQ,!s5&!wT<!sU+S2~!wW+!s;+!wZ2|!wZ/|Q2~O2S30!wZ/|!wZ,30!wZC!tj'!w]$31!z#0|!uT+!sS22~!wo031O1S32!wo+!vV$!wA$!s0&!wu'!s?6!te+32!w{%!sc8!x%&!w\$!x+$!s0&!x/5ff!#z='p+01Gp+01Cf~!sV%!#~D%j1S33Q1Pp+01HQ1Mp+01DQ1HQ23O1S34O2g00k6S35g00kVS36g00lZS37g00m^S38Q19!v&%2O1g00nDS39Q36O1O3!#p4$!t-7JO2Q35Q36Q37Q!sj$Q1lO2O1Q!sc+S3:!sf=!$-e14!#]o'3;O1S3<!t,6m!t,3=!t,IS!s~%>O1S3?O1S3@!t'6E!t'3A!t'@6O1S3B!sn4g00ndS3!}$$C!y$$!sz-!sw?!tl%D!sw610:S3E!swT!uu+28O1S3F!v|'G!t1'g011QS3H!t6+2US3I!t6]12Q1VO1S3JO1S3KO1S3L!tA%M!uL73lS3N!t<=g015?S3OQ1!$9-$!#3l$!$9a$g015YS3Pg016gS3Q!tZ$O1!s?$88Q1@f0O2S3RO3!u&,I!u&&E!w3$LO1S3S!te4f0!xs3TO4O2i212mapB01!#4F$CQ3OQ1:Q1:!s/H!vY/M!tU&I!z/$!tM+f4!tE1U!w82!s]-}!s],Hf3!s]1V!s]=HQ!wY%W!tD/!uc2X!se?17O1S3Y!tL/1!se1ZO4!sb;!y7+W!~E,[!tX/0!sq1\O4!#86&i222rs!wC$!s4$32ao!s4$3O2i242n!s4%!wm$52ai!s4$5O2i262n!s4%6!#8&%!#:q&!}U-Q1F!s5,Q!$>j$!sR1E!sR1E!sR?N!sR1N!sR:g018Z!#kp2!#ll&O2S3]O1S3^Q!}D-!sv$!s5'Q3]!sv+FQ1!ta$DO!#<y-|!s9$!#fx-D!}j,!tF%}O2S3_O2!tk&!s$?!#?,%Hp!#9y&Fp+0!tE&p!#?A2O9f0!xu,J!tE&FQ34!|}4!sb$!#3p?K!se&G!#9f%:!sF<!#9#$=!sF=@O2Q!#7z3!sF-!#7r4!y/&F!#5dA!sj-!#7e4!yG&!sjNG!|p-!sj'I!sjR!#6o4!zK&!sj;!#6e7Q3PQ!#6[$GO!~I$!#6O/L!t=&HQ!#6G$TO4O2!#5zgP!t$&L!#5z%!#5c2!sF-}O2Q!#5L3!sF,!#5D$X!sF=YO2Q!#4f0!sC-[O2Q!#48-!#42&!#4+&!#3~&!#3x&!#3r=F!#3r0F!#3r>F!#3r0F!#3r>F!#3r0!sR7!#3N'F!#3N0F!#3N8G!#3N4G!#3N6GQ!#3CKC!yK7!~-9!yk-!~-8!sF-!~-8!sF-!~-<G!|VB!sj-!~-<!sjN!~-<!sjN!~-<G!~-YH!~-6!#=G+!~-sQ!t$&M!~-:!sF-!~-8!sF,!~-9!sF-!~-5!sC-!~-nG!~-1G!~-?G!~-1G!~-?G!~-1G!~-?G!~-1G!~-9H!~-5H!~-7H!~-I!#>I%Lp+01Kp+01Jp+01!tO$Hp!#>X4C!#>L0N!t;&J!~]:O!sF&K!~]:!sF-!~]8!sF-!~]<J!},B!sj-!~]<!sjN!~]<!sjN!~]<J!~]YK!~]6!#;>,!~]rT!t$&P!~]:!sF-!~]8!sF,!~]9!sF-!~]5!sC-!~]nJ!~]1J!~]?J!~]1J!~]?J!~]1J!~]?J!~]1J!~]9K!~]5K!~]7K!~]KC!yI8!}d8!sF-!}d8!sF-!}d<K!|4B!sj-!}d<!sjN!}d<!sjN!}d<K!}dYL!}d6!#:t,!}drU!t$&Q!}d:!sF-!}d8!sF,!}d9!sF-!}d5!sC-!}dnK!}d1K!}d?K!}d1K!}d?K!}d1K!}d?K!}d1K!}d9L!}d5L!}d7L!}dG!#=A%!vw$Op+01!tt$!sf%p!#=P4G!#=A0R!t9&N!~;:S!sF&O!~;:!sF-!~;<N!|cB!sj-!~;<!sjN!~;<!sjN!~;<N!~;YO!~;6!#:R,!~;rX!t$&T!~;:!sF-!~;8!sF,!~;9!sF-!~;5!sC-!~;nN!~;1N!~;?N!~;1N!~;?N!~;1N!~;?N!~;1N!~;9O!~;5O!~;7O!~;IC!yG8!}B8!sF-!}B<O!{jB!sj-!}B<!sjN!}B<!sjN!}B<O!}BYP!}B6!#:0,!}BrY!t$&U!}B:!sF-!}B8!sF,!}B9!sF-!}B5!sC-!}BnO!}B1O!}B?O!}B1O!}B?O!}B1O!}B?O!}B1O!}B9P!}B5P!}B7P!}BE!#<U%Tp+01Sp+01Rp+01!yg%p!#<d4K!#<U0V!t7&R!}q:W!sF&S!}q>R!|AB!sj-!}q<!sjN!}q<!sjN!}q<R!}qYS!}q6!#9f,!}qr\!t$&X!}q:!sF-!}q8!sF,!}q9!sF-!}q5!sC-!}qnR!}q1R!}q?R!}q1R!}q?R!}q1R!}q?R!}q1R!}q9S!}q5S!}q7S!}qGC!yE8!|x<S!{HB!sj-!|x<!sjN!|x<!sjN!|x<S!|xYT!|x6!#9D,!|xr]!t$&Y!|x:!sF-!|x8!sF,!|x9!sF-!|x5!sC-!|xnS!|x1S!|x?S!|x1S!|x?S!|x1S!|x?S!|x1S!|x9T!|x5T!|x7T!|xC!#;i%Xp+01Wp+01Vp+01Up!#;}&!#;x1O!#;i0Z!t5&V!}O>U!{wB[!sj&W!}O>V!sjM!}O<!sjN!}O<V!}OYW!}O6!#8z,!}Or`!t$&\!}O:!sF-!}O8!sF,!}O9!sF-!}O5!sC-!}OnV!}O1V!}O?V!}O1V!}O?V!}O1V!}O?V!}O1V!}O9W!}O5W!}O7W!}OE!#?\8!|2<W!{FB!sj-!|2<!sjN!|2<W!|2YX!|26!#84,!|2ra!t$&]!|2:!sF-!|28!sF,!|29!sF-!|25!sC-!|2nW!|21W!|2?W!|21W!|2?W!|21W!|2?W!|21W!|29X!|25X!|27X!|2A!#:Y%\p+01[p+01Zp+01Yp!#:m&!#:h1S!#:Y0^!t3&Z!|a>Y!{uB_!sj&[!|a>Z!sjM!|a<Z!|aY[!|a6!#7F,!|ard!t$&`!|a:!sF-!|a8!sF,!|a9!sF-!|a5!sC-!|anZ!|a1Z!|a?Z!|a1Z!|a?Z!|a1Z!|a?Z!|a1Z!|a9[!|a5[!|a7[!|aC!#=~8!{D<[!{DB!sj-!{D<[!{DY\!{D6!#6X,!{Dre!t$&a!{D:!sF-!{D8!sF,!{D9!sF-!{D5!sC-!{Dn[!{D1[!{D?[!{D1[!{D?[!{D1[!{D?[!{D1[!{D9\!{D5\!{D7\!{D?!#8}%`p+01_p+01^p+01]p!#99&!#941W!#8}0b!t1&^!{s>]!{sBc!sj&_!{s>^!{sY_!{s6!#5j,!{srh!t$&d!{s:!sF-!{s8!sF,!{s9!sF-!{s5!sC-!{sn^!{s1^!{s?^!{s1^!{s?^!{s1^!{s?^!{s1^!{s9_!{s5_!{s7_!{sA!#<H8!zV<_!zVY`!zV6!#4|,!zVri!t$&e!zV:!sF-!zV8!sF,!zV9!sF-!zV5!sC-!zVn_!zV1_!zV?_!zV1_!zV?_!zV1_!zV?_!zV1_!zV9`!zV5`!zV7`!zV=!#7I%dp+01cp+0!$sw$ap!#7]&!#7X1[!#7I0f!t/&b!{,>a!{,Yc!{,6!#46,!{,rl!t$&h!{,:!sF-!{,8!sF,!{,9!sF-!{,5!sC-!{,nb!{,1b!{,?b!{,1b!{,?b!{,1b!{,?b!{,1b!{,9c!{,5c!{,7c!{,?!yhEd!yh6!#3H,!yhrm!t$&i!yh:!sF-!yh8!sF,!yh9!sF-!yh5!sC-!yhnc!yh1c!yh?c!yh1c!yh?c!yh1c!yh?c!yh1c!yh9d!yh5d!yh7d!yh;!#5m%hp+01gp+01fp+01ep!#6%&!#5|1_!#5m$!z?Bf!z?6k!tX&g!z?s20!t$&l!z?9!sF/!z?7!sF-!z?8!sF/!z?4!sC/!z?nf!z?1f!z??f!z?1f!z??f!z?1f!z??f!z?1f!z?9g!z?5g!z?7g!z?=!xi^1!t+&m!xi:!sF-!xi8!sF,!xi9!sF-!xi5!sC-!xing!xi1g!xi?g!xi1g!xi?g!xi1g!xi?g!xi1g!xi9h!xi5h!xi7h!xi9!#4$%lp+01kp+01jp+01ip!#4<&!#471c!#4$'!y@X3!t[&o!y@:!sF-!y@8!sF,!y@9!sF-!y@5!sC-!y@nj!y@1j!y@?j!y@1j!y@?j!y@1j!y@?j!y@1j!y@9k!y@5k!y@7k!y@;!ur4k!ur1k!ur?k!ur1k!ur?k!ur1k!ur?k!ur1k!ur9l!ur5l!ur7l!ur7!|2%20p+01op+01np+0!%=&$!|F$!|A2g!%`''!vI-m!vI1m!vI?n!vI1n!vI?n!vI1n!vI?n!vI1n!vI9o!vI5o!vI7o!vI9!uD4o!uD1o!uD?o!uD1o!uD?o!uD1o!uD820!uD420!uD620!uD5!xe&4p+023p+022p+021!xy+!xt2k!xe2!tM$1!us021!us>22!us022!us>!sR-!s5'!us73!us53!us73!us7!tn43!tn13!tn?3!tn13!tn94!tn54!tn74!tn3!wa&8p+027p+026p+025p!wu'!wp2o!wa2!u6$5!uE15!uE?6!uE16!uE97!uE57!uE77!uE5!t@47!t@17!t@98!t@58!t@78!t@1!v]&<p+02;p+02:p+029p!vq'!vl23!v]-!to+9!to19!to9;!to5;!to7;!to3!sj-<!sj5<!sj7<!sj/!uY&@p+02?p+02>p+02=p!um'!uh27!uY%!tA'>!tA5?!tA7?!tA1!sX1@!sX7@!sX,!tq&Dp+02Cp+02!s5$Ap!u,'!u$2;!tq%!t/-B!t/7C!t//CQ1r!#A4%H!tO+1UO2Q1IQ1t!&7I&O1S3`!%C1+3?O!%C+%a!&7T&_!t>$O1O2O7!s};!%O:1!s+$3JO!&-703b!tK%!t>0;!sC'c!t>'`!t>0!t;J!&Xe+!sv'dO2!sQ$4O1S3e!uh&3`O1S3fO1S3g!so-!&SL,!%MF&!so,h!tg'a!tg-!x1+Hp+02Gp+02Fp+02!yY$!xE$!x@2?O9p!#u0$!uH'!%AX%2B!w\+3`Q!w=2D!w=6K!x\,!vo,!v]2E!v]3!s[-dO2Q3eQ3gQ!uQ2E!uQ,!t=-!%4<%2D!t=>F!t=3!s[-!t=<!s[+!vH$L!tt$p+02Jp+02Ip!vz'!vu2!%,o$!t7+!%,o%2F!tl>H!tl3!%'$%2G!tl>I!s['!#YZ$!|q'I!ws$S3if0O2Q1Ff0Q1MQ3i!%Ro3!&Zd,S3j!#51$S3k!u>$f1g0197S3l!~2$cQ1d!ut$O1!s0&LO!&\o,19^S3m!sJ,O1S3nQ!s8+!%Sq%oO3S3pg01:<S3qQ1?!u0$NQ1?O1!sS$N!#[i$1?Q1?g01:a!#3V%3m!%O5$mf0!tD+?f1f0O3g01;>!s1$2O3i271ypB0127!s+$0S3r!u/-3ng01;_S3s!s{$nO2!tn,Q3oQ!s>&oO2O<p+029O4S3tQ!u%$<9S3u!uE1v!#=F&oO2S3wQ!sF+N!sF%x!sF'm!s>/O2S3yg01<\S3z!%b^'2O!s@%{!#83$Q1IO2S3|!sh&!sI%!&Q/%!sF%!%cA+2Q!xu$2!%`,-S3}!sa&!so%~g01=DS40g01=`S41!sd,RO1f1O3pB0000i282H!%VK$8S42Q3~Q40!sp'G!s[0!tA0!sU$3g01>DS44!uF$Q1}O2S45!sd%!uY%2!sq'!sA$6!s4'|!u<$!s<$!u=247Q!vC%!sX%8Q3|Q46!uz&3_!sT'S49!s/':!u&&!uY%1}!uR,!uL';!uL03_O2S4<!u@1=!tD&2;O2S4>Q!wO,;!wH+2<!tL,?!s/'@!tL02;!tL5A!tL02<O2S4B!tL1C!uj'JO2S4D!tL,1J!xn,K!tL,E!s/'F!ur1J!tL5G!x@1KO2S4H!tL1IQ!x/%Z!w:&J!x/,ZO2Q!w|2!$/+$S4K!x#3Lg01?5S4Mp+02!$7p$S4N!%ig'Q1}Q1EO3S4OO1S4P!s<%!sx&Mg01?VS4QQ1}g01@3S4R!t;,O2Q4KO2!%h^&S4Sg01@PS4T!t_/U!vG'!s4$V!#5w&!u-'!$G=$S4W!vp%4W!z<0S4Xg01A7S4Y!sS/Z!sz$!u/$2S4[!#D4&}!sz&^!sM&\!{N%4!$Qu$!sz,]g01A^S4^!sS/_Q4O!v1&!u[%!$&%,!s_'`g01BDS4a!sF,S4b!s_,!tM%!#{2$S4c!s3$!sd,dg01BjS4eg01CFS4f!sS/geS4hQ4gQ!wo%!u`'iQ!wY/^Q1MQ!wT$!tr&^!wO+\!wO/jQ!wJ%!uR'kQ!w?5!u5'l!w?&l!w?2mQ!w:%!sN'nQ!w//4c!vz&c!vz2oQ!vu%!uN'p!vu3a!vu5qQ!vp%!sA%S4r!vp3b!s?$!s0$!s\,sQ4eQ!vc%!sF%S4teS4uQ4tf4Q3sg01DQS4vg01E7S4w!zC'O2Q4VeS4xO1S4y!v53!#x0$S4z!v5&z!sZ&S4{f;Q!s[%|!s[3!#dw$S4}!s[&}!s[+~f2Q40Q3~fAf0f1O2i291!#7~$9S50!~d$H!~P$9S51fBQ3sQ4vQ!t|&I!t|$3|eS52O1S53Q4Ef5!sw&F!sw%!sr'4!sr$B!sr'5fGQ!s[%6Q4?f8!s[&K!s[17!s[$<!s['8fL!s[&9Q49f;!s[&Q!s[1:Q3~Q!#:%332!#:%'!sL$;fR!sr&<!#6b&!sM,!#<'433!#:h-S5=p-0!xo$!s%@35g01EXS5>g01FDS5?g01G0S5@!#AD$GYS5!'#A$t!s%63gO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO2S5IQ!sw$Q!sr%3gO2S5J!s4&1uO2S5KO3S5LO3g01HBS5MO2S5NQ35Q5>Q5?!se05GO2S5O!s:1CO2S5PQ!sn%QO3Q!si%R!si91tQ5HO1S5SO2S5T!sq1BO2S5U!sq&V!sq+W!sq4!uL15DO2S5X!s^&Y!s^+Z!u<:EO2S5[!s:'U!th,1!&=L$5\O3S5]!sn+^!sn'!s/+!t`+Z!sA4!s/+!uw+N!sS4W!s\=!ty+!tn/!x0/fO2S5_!s4'`O2S5`O3O3!t|+a!sq'a!t4;g01HnS5b!w_3!s%%5SO1S5cO1S5dO1S5eO2S5f!sR'PQ5JO3S5gO3S5h!t~+g01IZ!s-%JC!su$}O2!wW&i!sI+JlS5j!s1%KU!s-%L6!&Z|$2S5k!y9-eO1S5lO2S5mO3S5n!x/1FO2S5o!s:'j!s+$kQ5UO3S5pQ!v-'!v0&O2S5q!v}4I!w-4\!t}&r!vj-s!s^'bQ!uc-Q!uI'Q!tg,!t\+p!s/'JQ5_O3S5t!t\4u!t\F_!s/'`!te&v!xS0w!si'!uP+!ty/!vJ/dO2S5x!s:'OQ5oO3S5yO3!uE7!vi+fO3S5z!sp1cO2S5{!sQ4IO3S5|!ul-!|L$}!ul4~!{m4!tx+{!vd-[O3S60!tmBxO3S61!s='T!sF4OO3S62!vj-\O3S63!tb364!tY'R!ve4q!t}4~!sJF!y>D!ua+p!tc&5!ta26!ta4!vE+!x4+U!yq$!vB9z!v4=JO3!tC$!t@27!t7'!ss+mQ!#6|+68!sE4fQ!#6c+69!sE&!sN+!s8Q!seb!tk+!#4{:lO1S6:O1S6;O1S6<O2S6=Q5g!ywB!sl'6<O1S6>O2S6?O3S6@!t506:O2S6AQ!x34B!tw4!s84!u$26;O2S6C!xY-{O3S6D!tvA6=O3!s:&6A!xp-!}446E!t`4E!wR=!sSG!uY>!utF!t^~!t^5!yqa!t^6!swb!}#+!~A'!~S,!#3O'!#7~4~!sJF!sw+4!sS4!#4l=!#9C'u!sJ=!#@84!#?ND!#A^6!#AC'R!s\=!#A^F!sJ5!#BN-9Q5>O1!{k'!s$~!s$~!s$~!s$&g01LTS6F!vK$g01M4S6GQ1@Q!s+4g01MRS6HQ1@f:O2S6If;g01N0S6JQ1@O1O4f4Q!sF%8O2S6KO4f2!sh'!s=$6O2S6Lf;Q!sX+O4f1!t95!sU&;O2S6M!sU/f5!sA&9O2S6NO4f3!sX07O2!t+1O4S6Og01NNS6P!s<$g01NlS6Qg01OPS6R!s;'P;S6Sg01PZS6TQ6Tg01Q:S6UQ6QQ!sL&Q6SQ!sB$Q6Ug01QZS6V!sB:R>S6W!sB;bS6X!vo%SMS6YQ!#GQ%S6Zg01T0S6[Q!s<&EO2S6\O4g01TWS6]O7O6S6^Q2?Q6TO1Q!t29Q!t,'U7S6_!so$4O2S6`Q6[g01UZS6a!sG%V=S6b!v]$ZQ!sP&QQ15O1O2O3!s8'SO2S6cO3S6dO4Q!tS$8S6e!tS,!v?8!s=<!u4I!t]-!#J9$6fQ6[Q!u/$Q!u&36!t}/WO2S6gO3S6h!t}-i!t}[!tr@\g01V`S6j!tK&28O2!tC&S6k!u_J\g01WGS6l!sk&3JO2S6m!u3-n!u3Bg01WnS6o!u8V!vn%`!z/'UO2S6pO3S6qQ!uL+13O2S6r!t_&!swBrQ6l!s}'q!s}&3jO2S6sO3!uJ'7!wTD!t2@g!xy$\!w0+t!sua\!u%$f!su+u!yB[V!tKV!w$%2!{M+v!uR0O6S6w!t],!xP:!s=:kg01XRS6x!sE7f=O6S6yO7S6zQ!yQX!u0%RO2S6{!u'$!zq'S6|!tyS!wfFv!t++}g01Y6S6~!srV!zW%vQ6{O3S70!{K$!zb$21O2S71!{KI!sX%6O2S72!si$!tk'O7O7S73!seA!tE$g01YZS74!sv,1IO2S75Q11Q2:O1O3S76!uj'7!t$$O7O8!{Qa!~M2!$,50!'5]-S78O2S79O3S7:Q6jQ!tZ+!tOD!xQ]`!ue+;Q!xLW!tx&!x3I!x$&!tB,<!#4Gdc!#4G07=!vK[!{A]f!xJ,24O1S7>O2S7?O3S7@!ug0!viG!#5k'O7!u8<!#4MD!x8W@!|e0!|^F!tz/S7A!yV^!tDQ`!tD-BO7O8!yZ/!{qZjQ!#<\'S7C!sVBrQ6lQ!#3N$75Q1!}h$D!#4=+8!s$%S7E!s/'F!s:'g01Z=!t%,UO2S7Gg01Z_f0f2!#t2$[QS7Hg01\1S7IO2Q1NQ!s6%Qf0f2O2Q7IO3dg01]=!z4$Ef1O3O4S7Ji2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__x!#qk$>i2?4__x3!s4$?i2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x6!s4$Bi2C4__x!$1;$Ci2D4__x8!s4$Di2E4__x9!s4$Ei2F5__x1!$$p$Fi2G!s5$!t\%Gi2H4__p!s4%H!#r9G4Og01]\S7K!#rq%7!&kG%f4!#{L'f;O2S7Mf6!#{C,7NQ!sP17Mf:!sF/O!#t=$f8!#t5&f:O2S7P!sF'Q!$7&'f6!#CV$7Rf3!sS$f3!sw$RQ!$6c&!t6&<!$%y$7S!sw&7O2S7T!sC&7!$Ao$!u>'!t+$!#y5%f=O2fBO!$CX+f;f>O!&nz08O2S7U!&n}+8!uk%V!&n|-8!t\%S7WQ1DQ7V!&o#5!sb$:Q78!'+B,!t/%!su$X!t/,;!sK$S7Y!t0/;!uf0>!uf&Z!sl$!s_'<Q7>O2f=!s[%1Mf=!sp$f<!s`-;!v'1S7[!si0=!si$S7\f<!sl+<f?O2S7]f=!sn%!sR'>!tv&^!sR'7]f>!uk/!u[&D!u[&Q1Ff;!$Gi%!sG%!s+b12=!s+$>!s+$?!s+$@!s+$A!s+$!#|z$C!s+$D!s+$E!s+$F!s+$G!s+$H!'0~$!#{I$4!&uF%S7_!$%c$32!#R6$7`!s6&6!s6&a!$#_$!s6+b!#|9/4O1O2S7c!s}-!sU%!su'd!&vE-!sU'e!sH$!s|$p+031fYfDfJf1fXfcfgp!$eu&mp!$RQ&5p+02:OGi2I7__arithpB212Ii2J7__sat18!s7$Ji2K!s7&7!s7$Ki2L2z!sT%Li2M!sC&5!s7$Mi2N!s7&4!s7$N!sN'O!s=&3!s7$Oi2P!s7&2!s7$P!sN'Q!s=&1!s7$Qi2R!s7&0!s7$R!sN'S2H!s8%Si2T2H6!s2$T!yK,!$7L$fJ!yK&S7fei2U3H!sn&Ui2V2H9!s2$Vi2W2H!ue%Wi2X2H!u`%X!sz%i2Y2H!uU%Yi2Z2H!uP%Zi2[2H!uE%[i2\2H!u@%\i2]2H!u5%]!tp'^1H!s1$^i2_6!uF$!tI%_!s+$!uK%Q!s+$!v#%O!s+$!v[%Mi2`!uz&!u\%`!s+$K!s+$Ji2a5cstr!uM%ai2b4cstr!s4$bi2c4ESB!sB%cQ3tQ3pQ3vQ3wQ3xQ3yQ3{Q3}Q42Q43Q45Q47Q48Q4:Q4;Q4=Q4>Q4@Q4AQ4CQ4DQ4FQ4GQ4IQ4JQ4LQ4NQ4SQ4UQ4XQ4ZQ4]Q4_Q4`Q4bQ4dQ!$5#%iQ4jQ4kQ4mQ4nQ4oQ4pQ4qQ4rQ4sQ4uQ4tQ4yQ4{Q4|Q!$0?&50Q51Q!$/W,54Q55Q!$/3,57Q58Q!$-g,5:Q5;Q5<Q5=p-0!#:BG!s%%!#d`%!#mw'{!#rW,7g!sE&!s/>!s`,TQ5L!s`+h!s`E!s/,h!sr4IQ5}!sr+i!t97!$&z'7j!sE'b!#tL,!sm+OO!#u|9n!#rP3T!#pX'5OQ5J!#dR&!#pO&7k!t~'!s/+!tI'!tq+!s8,!sS=!tZ,!#~p'X!$$@%!uH&l!sP@t!sP-m!t''l!ta=l!tX4!sS>!w~5l!s8=!sS>!tg4!#ob+!s/a!#yz/!xs,n!t>'!s/~!s/N!udk!s/k!v>~!v>~!v>E!z/>!#3e4!{1?!sS5!~15!|W>!sS>!}Y>!#3Wi!}t?!#6tE!sSB!#vG~!#vG~!#vG~!#vG4Q!#vB%Q!#v=9!#tP%<O2f=Q!#v0/I!#u~-Kf6!#utI=!sp25Q6M!#ug-Nf7!#u`17oQ!#u[%!#qj~Q1VO2S7pQ6[Q!#s8-7q!#s8~1@Q!#hT%!#rT,7r!tADn!#cUwaQ1@Q7pQ6pO3S7s!#Zp/!#ZmF!sg&sQ!#pCP!#ong{!#\h't!#on~!#on2`!#o^27u!#o^[Q!#oY9?O6S7vO7!#oV]22O2S7w!#oV07x!tqR!#iVY!#l,'7wO3S7y!#id0!#i7$S7z!uu;@O6!#m\&S7{!#l6|7p!{Q+!u[\7pQ!#n;$|!#lAS!tM+!v,%}!u_C!#klE!#sp_fO3S7~!th$s!~bI!#3E'!#l8$Y!$$m$!#sm/S80!#mr~!#mr8{Q7?O3S81!w,0!wZB!x/$!#3\'!#m_<!~NF!u0V!tz%!#o[Jy!tz2S82!#m_X|!tDT!zt-S83!#m_2!wzWr!#{}/!tRB~!#:B/O7O8S84!#m?&!s$/Q7GQ7JpB212:!s+$;!s+$<!#k~$!#kv$!#kn$!#kf$!#k^$!#kV$!#kN$!#kF$!#k>$!#k5$!#k+&d5__x1!#lc$di2e!s5$!#ld$e!#kB$i2f4__p!sI%f!#X7P!#jv'6!#kH+=O2S85f8!#k$,86!sP285f<!sF/7!#_F%:!#kH'<O2S88!sF'9!#kH+8!#kH$8:!#kH/8:!#kH+7!$l;$Ef9O2S8;!tF&9!#h618<!#k>/?O2f!'Eb-f=f@!#k>'7P!#h3+:f=!'zB0:!tE%fE!#h8-S8=Q1CQ88!#j'/8!s`1!uZ$>O2O2S8?!tE&?!#jg$8@!t@/;O2S8A!#iY$!+^u/>Q1YO2!tQ%!#jU/>!#jU$8Bf?!sS+?!#j=$8C!#j3$!u^'!t?&D!v9-E!sr0?!#l4$>!tD,fAO2S8Ff?!#kF0@!t/&G!sR'8Ff@!#kF2LQ1Ff;!#l</!yH$H!#mh$!#kB[!#kNrd!s+$e!#kZ$!s+$f!'u`&p+031Q7e!#pG&7_Q7`Q7aQ7bQ!#k&/7dQ!#jc3p+02np+02o!#jm8!#jh,h!#jm$!~x%I!#ep$!#e|,L!#fG$!#fS,!s8%!#fe$P!s8-!#g'$R!s8-S!s+$T!wU&Jp+02`!wX'!s3$p+02_O2fJO2O2e!sT$U!s+$V!s+$W!s+$!#iB%!s+$Y!s+$Z!s+$[!s+$\!s+$]!t>-^!s+$!#hmG!s+$!#hb/!s+$a!s+$b!s+$cO3i2g2HxpB012g!s+$0Q1@Q3k!{B$=p!%#b$Of1O1O!vu$R!s4+!'c:,1!%BI$UQ1z!sX$p!%2%&!%1|+!+Yb$g01^9S8I!%1>%Rp!%5]$Z!%Ty$!${F&!s`$!|c$O1Q!sS+S!sS&!#pt+2MO1O2O4!tV%Q!s}1NQ7>O4O!%7M&R!tg+!%2`$!sI$p!%3~5O9f!sq-T!sI$!tp8L!tp4V!tb$!tp0P!tp9U!t\$!tp+!t#1M!t#4W!t|$!t#0Q!t#9!tQ$R!t#$!uo&V!t>+!uB$!vd$!v'$!u~2M!%6V$!tV-O!tV4Y!s^$!tV0S!tV9!sP$U!tV$g01_:S8J!'iF-!sF%V!tZ+U!+di&p+02WQ1f!t%&!t>$O3S8K!sE$[!sa+RQ1\!si+QO2Q1]p!uT'PO2O4S8L!sY$o!sY,!sz%3S8M!w83Q!u`&S8N!+R&$p+02Z!t6&!+R09p+02TO1O2S8O!+R6'!s;+!+R9&S8P!t;$g!uG&!s3$xQ1yp+02Xp!wW0QO5S8!$%`$z!u++!sE-p+02VO5S8!+>_${p!va0!sE$SO4S8SQ1h!t$33S8TO2S8UO2S8VO2S8WO2S8XO2S8YO2S8ZO2S8[O2g01_!yD$Zp!wm6p+02:!ua$CQ1Dp+02W!%;N-!s7$!#;~%\O2!$~]$Nf1Q!%;/1U!%;/'V!%;/+!%7q+UO1O1S8]!s8,V!s8%^O3S8_Q!%:}>!%:2'UO1Q8]!%9m%8]O2!sq,Q8^!s>'^!%:,&CO4S8`Q8_!%9`+!tC&a!#@n$!sR$S8b!sF,!+ql$8c!sF&!t{+!+vM$2S8dQ!%9{-Y!s;%eQ!%9p1!&CI'!%8U1!&A/$!%2X08f!%5Z0!sO$\!%9[-pB0128S8g!%9U;\!tV%h!t%-!sX$i!%4J%!&eh$S8j!sb%!u1%!%4J3!%3|$!tm3k!#zFH!t6$!%u|$S8l!t6,d!t65f!sL&m!t93n!%0d%!&1d$S8o!%0d/f!%0d2f!%,>&8m!#G]-p!%0d%!t5'q!%0d5!%p\$S8r!wm%8r!uq0S8s!%0d%!sN't!%0d0}!#>T$4}!%0d08u!%0d%!%-#%8v!%0d2!%}E%!%0d,8w!%0d%!sA%S8x!%0d2j!s?&y!s3$!s_,z!%0g+!sI'{eS8|Q8{!vf&!u4'}!vf0h!vf3h!vf'4}!vf/~!vf&!uC&90!vf6!u'&9!{U&91!vf192!vf&!sN'3!vf08y!#G8%y!vf194!vf&!uN&95!vf3k!vf496!vf&!sA%S97!vf3!%68$S98!s3$!s_,9!vf,!sI':eS9;Q9:Q!%4#4!%uK$S9<!uh&!%Wa$O2S9=Q!%3x-7d!sG%7d!sG+>!$&R^!%2&7<O!%2&-9?Q!%1{1<!#4683=!#46-S9@!%1{IQ!$%2-6=Q!$rP9!$t#'!$s%+z!$wr59A!sy'!$wr-!s/%f!%#/$9B!#|e&9C!sS&!s\+!s85!sn6X!s/'_!sw&DO3S9E!s|+F!s|4F!s/4A!s8=!tcF!sSQ!t^~!t^~!t^~!t^~!t^9!%$P-!%'a:!%$E'!%%W&62!{F7G!sy'!$33-!s/%O!zM$!zE+H!tK4fQ!%-u:!$2l'!%&@'|!tK7I!tK4T!tT-!tK/J!uy'!sY>[Q!%1J$!sY&K!sY3!s85!sk9!s/%_Q!%4#$!sv+L!vH=P!tH1M!t6'!v{5TQ!~7-N!tpE!s86!v%5!$yAW!sw,!tU+!t}'!u7+!s\6K!tLE!tp5!yR+!t1,G!sA4!uW4!u&?K!sJ=!wD4!w-5!vPcJ!t^<!s8?!w-=!yr+!xxb!w-0!$-$~!$-$~!$-$~!$-$>O!$+>C!$wLDi!$&A~!$&A=f!$&3S7@!#t2+!$%^_!$dW&!$^s+<!vv%jQ!$^x'!t0+!$^m+!#pJ~!#p+$!#D^G7NQ7OQ!$[-&f5!#nY-f5Q7!$VC%Q1DQ1Mf6!%u>,8DQ7U!#I2$f8!$Zu=>O2fCO!#n],<f?O3S9O!sL&8;!#kM+9f<O2S9P!#n%-9!tP,9!+rb6DQ7!+mN$Q8?Q8!#Xp$!sv$7\!#l;&7^!$X~%7S!tr1!sN$8B!$ZE-f@O2S9Q!#n#&!sH%C!sH'9Q!#mP$!$YM6!#K3$f<!$YMn!#U}&!$YSq>!$YS&9R!$YC%!#M8$S9S!s6&!%+s%9T!$X|%!s6'U!#Ki/>O1O2S9V!s}-!sU%!su'W!$YS/!sU&X!sH$!s|$p+03;!#md,lfmfqp!&7Y%!&,<$;p!&#4&DO!$UK$!#mfx7f!#mB~!#mB]Q!#^]$8aQ8bQ8cQ8dQ8eQ8fQ8gQ8iQ8jQ!#[EI8lQ8nQ8oQ8pQ8qQ8sQ8tQ8uQ8vQ8wQ8xQ8zQ!#W@$8}Q8~Q90Q92Q93Q94Q95Q96Q97Q99Q!#S|'!#ST$!#S9`!#Rn$9@!$Ve`!#H5'PQ9DO!#E`+Y!sP4!$T{'XQ5LO3S9Z!sS+[!#>{&[!t-=UQ5}O3S9\!s\+]!s\']!s\4!%Mq'JQ63O3S9^!s\+_!s\3!s/,!tU>!%XC-!u3$`!sw+!#C=&!s/,!t$5!tC>!se4!ur8!vz0b!sY'b!sb=!#J@'o!$W9/9c!tO4c!ts=c!s}@!$Wf,9d!st4!s/+!sA5!v55!td>!w[+!yh46CQ9ZO3S9e!tS&f!sQ'f!sQ4AQ!yO-!$M+&!s/?!sr>CQ9`O3S9h!su&!$Nt&!s/,!t/Gi!s/F!snY!u14!ugY!snl!v>~!v>~!v>E!zO'!za,!|kX!|J~!#3b'!#38<!#4dj!#6;4!swQ!se5Y!#PW~!#PW~!#PW~!#PW?!$UoD!$TkD!$Sr~!$Sr?{!#PWS81!#PWL!$RbC!$S+D!$N%D!$Kjg!$CeD7|!#R;2!sr:!$JzE!t<@p!$Ks/!sr+!$E#&S9j!$E-~!$E-2!s+$d!s+$!$Dt%!s+$!$DlQ86Q87Q!$Cc&f7!#S}/7!$'P$9k!#Qj$ZQ8;Q8=!#R=&DQ8AQ7^O!$?d,;!#S=$l!$@A$!$A]/?!$A]$;!s9&f@f!%-n&!$@I,>O2fA!sY+A!$@Z$9m!$@P$Q8@!#S;5!sN%!tu$nf@!sb+@fCO2S9ofAO!$AV/B!sz&p!sR'9ofBO!$AV6=!$BL/?!%/j$!#STo!#SZl!$A_A;Q9X!$A_&9RQ9SQ9TQ9UQ!#S6/9WQ!#Ro3p+038p+039!#Ry,!#Rw-!#Rr'31p!$BB&4!#S%$!#R3$!$Ai~Jp+02jO!$Ai,jp+02i!$Ai~!$Aig!}_$!$Ac%O7Q8JQ8KQ8[g01`gS9q!}Q$fp!$8X$!s3$np+02Xf0p!$71$i2h1z!se$hp+026!$;50?O6!sy$LQ8Zp+02F!s4$MQ8YQ9qQ1^!&P#%!t&$^!|W$!&LD&!'k5%2S!$OF$9rQ!&Pa0f0O2S9s!&P\1!s\,3bO2S9tQ!&MZ7!$;1$9u!&M]-!sa-dO2S9v!&M`8!sa&wO7S9x!};%0129!uE'`!uE<!u84!ur&!'mJ$7S9y!sW3!u3-!u_$!t>7a!t>1!sk@!ux/!tD&!sQ0!uh-9sO7!t;-8J!sO,!'vd%2R!w_&z!uM9!vF&{!wg2!sd,!wg%|!uZ-uO7S9}!sR8!wX$~!tn-wO7S:0O2g01aES:!z'$!$={$Q!t`/9{Q9zQ3jf?f9!$=N2S!$=N'T!$=N6!,&L$:2!s8,T!s8%3O3S:4!$=NHSO1Q:2!$=6%:2O2!sq,Q:3!s>'3!$=N&AO4S:5Q:4!$=-+!tC&!$9>&:3O2S:7!#^7%!$=$-W!w7$:8!$=$2X!s>%9!$='5!$=[$::!$:+1:;!$=-5Z!$=-5:<!$=-;Z!t%%=O!$=-0:>!$;v%!&Gl$S:?!sb%!u7%!$;v3Y!$6S/!tm'@!$=-M!&BW%:A!t6,b!t65!$=T%:B!t93C!$9F%!&BS%:D!$9F/d!$9F2!$5H&Q:B!$9F,:E!$9F%!t5'F!$9F5!$>8%:GO2Q1FQ:G!uq0S:H!$9F%!sN'I!$9F0m!#9q$8m!$9F0:J!$9F%!$>Q%:K!$9F2!'0+,!sZ'L!$9F%!$<3%:M!sZ-}p+02h!sR,N!$99+!$;t%:OeS:PQ:O!#e'G!$9]4!$:d%:Q!v#&!&UD&S:RQ!&FW33!&uY$S:S!sT&S!sT+T!$9js:!$9j/:U!$9j2:!$9j9;!$9j/:V!#G9%!#SI%!#yb+HQ1@f!|E$W!#ylC!%`P\!#O,+!$tq83O6O7S:X!#Kf+!s{Cj!#x>&r!$||$:Y!#Oc&!#K9F!#w9'!%P=&0!-E[$S:Z!wJ'Mf1!#9c$:[!#3V/!#F'$Hf0!#Gz'!wM$!$e/2!wb%2O2!s/$p+029O!%G9$!#D@y!u+&!{4&!u/$\!#D1~!#D1_S:]Q!#9j$:6Q!#9P':8Q:;Q:<Q:>Q:?Q!#6rI:AQ:CQ:DQ:EQ:FQ:HQ:IQ:JQ:KQ:LQ:MQ:NQ!~zP!~R%!~&a!}_%:V!}&7!|xF!$$vErQ79!$$k%!%kI4!sfE:YQ6sO3S:^!$%V/!|LC!|C$DQ1Mf0!%Yl-DQ1MQ:[Q3jO2!&a3,!|?%f0!{j+5O!%Oq$!{j}MQ:\!%yO$:_!tX$!{h~!{ha`!#734!%7=$!y4,!#5[D75!xj'!w}:Q3~f!%RD$IS:a!}'~!}'~!}'s!vu?:YQ6jQ!#9D'!{tM!#6q$bQ:b!#=D%!{^'O!%X@$!{Y|:\Q!#88~!#88ag01bZS:cQ1DQ3!'x'%!}^%1MQ9zQ4QQ1Ig01c4S:d!sH$!$gT$!#B-$eO2g01cQS:f!'#_$:gO2!s`&!~C%hO2S:i!{>~!{>~!{>~!{>4!#9+%!#8J'bQ1@Q75g01d1S:j!sC$!&0c$aO2!%~F,!&,U$:k!#mq%75!#9j$:^!|/QQ1MQ:bQ:eO2Q1I!x2%:b!x2&l!|@~!|@7!t]&\!t]-:_!|P~!|PaQ:ieO3O@Q8JQ9}Q:0Q!#Vx0!#Wt/!#Vx%;f9Q:]Q:`Q!#8B~!#8B~!#8B~!#8B8!#Jn+!{n%bO2O3S:m!{OO:b!#8[$3bO2S:n!#8X~!#8X8!#Iw&!tO%o!{;~!{;c!#8`$c!#8`2|!#8`$Q:d!sC$!#8[-pO2Q:gO2Q!#8C$q!#8C~!#8C~!#8C~!#8C=m!#8C'Q!#8>/cO2Q!#8-hnQ!wj$!#6O$!#7{~!#7{=o!tR/!#7{~!#7{bq!#7{$!#7r0!#h</!#7r%:!#7r'!#JNe!xb&eO2S:r!#JYB!#VR$3eO2!#Ja&!#9B~!#9B~!#9B~!#9BFd!#9B$s!#9BWdO2S:t!#9B~!#9BA!tO$u!#9B~!#9Bgh!#9B2~Q4QQ3eQ:d!sC$!#9B-vO2Q:fQ3!'lT$!#9G$w!#9G~!#9G~!#9G~!#9G=s!#9G%:r!#9G0h!#9G-:r!#9G]tQ!wo$3e!#9G~!#9GAu!tR/!#9G~!#9GbweO3O@O4O4!#}8%!$%E%CO6!#|n%!s7&DO6!#{v%!s7&EO6Q8MeQ8JQ8PQ8X!#}~&!%<;&!s3$!%=C,R!%=C&:x!#|#+[!sw$!%=C8!#jy$y!$%{%!%=3,!#~%&Np+01Ff0O!--~5!#~u$Q!$^1&2U!--~@!sU%S:z!#xi/!$#a$!&?&/!u@$O2!#l5-2RQ:zO2S:{!#l802RO!$cA':!-3c-!t|6V!t|1V!t|B!sU$S:|!t|0V!t|9S!t|2SQ:|O2S:}!t|2S!t|-}!t|+!wq,\p+02T!%B6?!-qI0!s8+O7!'bi$:9!uX,X!uXB!#~/%~Q::!uI5V!uI2VQ:~O2S;0!uI2V!uI,;!-3P+!t?9!#~E$;1Q:=!t?5W!t?2WQ;!sT$!#qr12W!t?-!#i\$!v`/!|]$X!v`@[!v`4[!v`,!u&4\!sT$8h!u#5Z!u#2Z!s^0!+R1$2S;3!u62Z!u6-3!u6+!t%1[!t%2[!t%0^!t%'4!t%2[!t%-4!#lo%!v7'd!uC$!v7@_!v74_!yq/!tl+]!tl2]!sl0`!tl%!ti2]!ti,!s[%^!s[0a!s['<O2g01dT!t/0d!$A=$;5p!%VH3!$A'$;!t2$d!t0%!#5f,_!%Ne&1C!sw0e!sw$!st6!tb/c!w,'7!sY$!s2%8!sn0a!tM$!sn-!sR%a!sR%9!#p|'+01hf!,P;%!sf%!uB%_!tL/_!tL0b!tL':!uQ-!sa%6!sa-!sE%`!v|'CQ;8Q;9!xe,i!tu%!xe?d!xe4d!xe,!uc-g!vS+b!u,/b!ss0e!u,%!sV$!u&-!x6+!vM&c!sh/c!sh0f!sh,!ul%!#NG$mp+02l!sl%!uD?g!#3j$;!uG0!s;$!sb%;;p+02=!/?u$!%Nk,e!%Nk2e!s}0h!s}%!#55%p+02a!%Nz4hO!$8R&i!$8R6hO1O1S;=!s8,i!s8%>O3S;?!$8RHhO1Q;=!$8:%;=O2!sq,Q;>!s>'!|=$@!$8U$VO4S;AQ;?!$8U+!tF&B!wJ$E!sU&C!sF,k!sF%D!sF&!t~+!'f7$2S;E!$8{/l!s;%F!$8{2!+'c'!$7u1n!xQ&!$5s-;G!$8u5o!$8u5;H!$8u;o!tV%I!#{+/8S;J!$7e%!%Em%;K!sb%!u1%!$7e3n!$6&/!tm'L!#Jr0!#K2-!$8u23!'z|$S;M!t6+37!t6439!sL&N!t93O!$8u$3!'zQ$S;P!$8u-39Q!$8u0!sn&O2Q;N!$8u,;Q!$8u$!t5+R!$8u43:!sB&SO2S;TQ1FQ;S!ut0S;U!$8x$!sQ+VQ!'\o33!'zY$S;W!#4B%W!$9,0;X!$9,$!sN+Y!$8Q+9S!$8{-;Z!$8{$!$z{&;[!%KC13=!s?&\!s3$!s_,]!$90'!sI+^eS;_Q;^!vl&!u7'`!vl0;!vl3;!vl+W!vl/a!vl&!u9'b!vl09!'`]%9!'`]1;c!v\&!uF'd!v\0;!'`@%;!'`@1;e!vO&!uA'f!$<V13>!s?$!vY0g!vY&!sA%S;h!vY3!'}@$!s0$!s\,i!vV,!sF%S;jeS;kQ;j!$<</9U!uX&!,T$$O2S;l!$</5!'c~%;m!sT%;m!sT+n!#S$=8Q56Q49!#S$+5Q59Q4?!$</@!'nx$;o!#Q4%9S;p!$<22!sI&q!$<55P!sA%r!w;,s!$\N$!%O&N!$v+'!'D%'>O1S;tO2S;u!$sL&=Q5VO!$v?';v!sc36!$tj,!%E#-;w!sP3!sz+5\!sz1x!sP&!sY+!t4+!s8,!sJ5!sSP!sJ=!tm6[!u?1y!sb4!s8Y!seby!u#6!%Rx+;z!sW4!s8Y!seb!s8+!xCYv!t^=!swbv!swjw!swi!'N|:;tO1S;{O1S;|O1S;}O2S;~Q5gO3S<0!}j-!'O#<;!-co%S<1!t20;{O2S<!'Uy'`!'O&'!yZ&O2S<3!u#35bQ!tE8!t&+!sw+6?!sw74!sw3!t15!sJ5!sSP!sJ>!tLY!sJ5!tLY!sJ6!{{~!{{~!{{~!{{1!x]b!t^5!yV~!yV~!yV~!yV~!yV~!yVK!#;K~!#;KW!#>y~!#>yU!yV~!yVY!v>~!v>X!t^~!t^X!{6~!{6X!t^~!t^W!#@'M=!sJ'p!'gQ,!#@6,5!t33!t&M5pQ9^!sw46!sw6!#Bl/|O!sg+TQ5I!sc%!#Ce<;~O3!tH4_!sL35{O!'oW-!t^-7!t^4!#Lg4UQ!'xY-<8!w~<!sb5!#Om+CQ!'}40<9!sd3!t#5!sv+!ww,1!uZ4`!%oG2S<:!t%45!s/3!sA,!sS5!v24!tz5!sA>!se66!t^<!~D5!sS5!#3as!ui5!#5A=!sS?!t^k6!t^O!v>~!v>~!v>z!}d6o!#WM/<;!stE!sJ5!~#?=!|~+!t0&<!uS<!tK6!sS4!}66!sJ'!~o5!sS68!tCE!sSP!v=?!#<f~!#<f~!#<f~!#<f,!{_H!|'s!s8?!t^~!t^R!%O1~!%O1~!%O1~!%O14!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$'!&%&~!&%&~!&%&0v!&%&T0!%WQK7B!sHDA!sHD!t4E3!v8D|!sHDw!sHD!',QD!'vc[!'h>D!'t~<!%4C8>O6!''o;3Q7vO!'q12!'dz&!s$7!&,:~!%XJ+i2i4__p!%Mw$i!#{0M!&,T14!%XU/4f7O2S<!']@17!'^F$5!$7J&f5f8O2f7!#SM$>!sO&9k!0Ql$!sH$6f9!sH,?!sn'f:O2S<@!&o-%WQ9!$$_%f:!&-K2!s<$B!s<%!%7^$=O2Q!&s1%!&++&CO2!0Fs$CfI!$Ah-f>O2S<A!tf&8F!&-Y-!sA$BO2!%S@&!#~m&!sP$G!'b91A!u|+9m!sk/A!s`%Q1q!$?/-fB!$?}$<C!&0K$!s:$C!$?w$<D!%Yr$!uP&A!&135L!sX,>!'e,&!s}%fEO2S<!uf$!w]/D!w]%!sO&<EfDO!%Z|1!vG'!u>$FfA!&/Mt!s+A!&/kg!s+$f!s+$i!%[1-!&lR/3QO1O2S<F!$Db%S<G!$/R%<F!$+U/!sN&HO3S<IQ!&0l'Q!&0l&<J!$0`%!-bT%!s3%!-MR&|!s3-<H!sb-!s@%!sZ&<F!s3$!sR$!tx$!%\A,Zf[f_f`fdflp!/CV&Ep!,%9&Jp!&my&Rp+02WO!$V\$!&0L~!&0L~!&0LZ!$@+$;BQ;CQ;DQ;EQ;FQ;GQ;HQ;JQ;KQ!$<lI;MQ;OQ;PQ;QQ;RQ;UQ;VQ;XQ;YQ;ZQ;[Q;]Q!$8a$;`Q;aQ;bQ;cQ;dQ;eQ;fQ;gQ;hQ;iQ!$5U'!$5:$!$4j`!$4D$!$3dI!#M]$!#W:5=Q5QO!#W/+K!sP<5`!sP1!&I,&!sY+!s8P!t-9Y!t--M!sP3!#h@5z!#d?2N!s[<5`!sd'!&^2-JO3S<O!si0P!ty'!srF5_Q!sd2Q!sd<!u_,!&^2'J!&0c%!sd+R!sd3!s/,!sA5!t94!u15!vc+!wtb!s8,K!swj!tg+!u3>!uW5!v>~!v>~!v>~!v>~!v>~!v>~!v>~!v>~!v>~!v>+!s8G!v>P!t1P!v>~!v>~!v>~!v>~!v>~!v>~!v>~!v>~!v>~!v>~!v><!#@<-9h!#?~'S!tt3!sN+!#u&'5`Q5]!#@Y,T!tz3!sY6U!$'d%!sY&U!uU4!v3+S!tn7e!s`+V!sW4!si+!s{5T!uC<!#E8+!#DR-!#C2&!+}`1S<!+fk&!s/,R!t24!tV>!sS+!u4+S!u=`!se,S!t^a!se+!vua<!,/P3!#Gg+!vu+!,15'[!v~5X!sx4X!sx3!#G{+!so/YO3S<!#Jj-Z!sg3!s8,R!s83!t&BQ!tq0[!sm4[!s/F!sS5!t]=!s/?R!sAX!sSG!{8~!{8~!{8~!{8:!y:,mQ!z00\!sb4\!s/FR!sAX!sn~!sn|!vz5!x?PN!sAF!x?GT!t^~!t^`!~o~!~oX!#5?{!#<kG!#7#-!+;S%S<!#?T+!sz'X!sz<5_Q!sV>!tv,!s8+!z^~!z^~!z^~!z^2!t^~!t^R!$25~!$25~!$25~!$25~!$25~!$25~!$25~!$25~!$25~!$25~!$25~!$25>!+:C4!%^2$f4Q6N!+;#$L!+:m-HQ1@f5O2!+:N+K!+:N2!$3/C!$2Cx`!$2CTy!$2CK8!$15C82!$1yCz!sHDx!sHD!$15C!+8L[!+7^u;O6!+7[=!sZ9<!$23=zQ6yO!+|>I!&fZ,!&c}6!$2Ow!&cg&!$2;MDQ!+l#$Q8;!$'F$!$2?'!%<b$f1Q!$26%<>Q<?Q1CQ7!%G|&<@!$/D-7!$/D&NQ1@f;f=O3Q8<Q7XQ!+id%!$,m&@!+ll'f!s<%!+#i,7]!sy%!+#X$!$-Y0Q1CQ!$1U'7^!sO%!$1K$Q1DQ9lQ8C!$/O'8HQ1Mf@!&e90!+5j$!+k`&DfA!'8;$!$0T&9n!$/|&9p!&dE&!uC$@!$1-:<C!&ed-fDO2S<^!$1i&!sH%D!sH'<^!$1@$!$0x-LQ1F!&dj$!sj&?!v<$>!$0}}!$0kZ!$0_2<GQ<IQ<J!$/70!$/&3p+03Kp+03LfY!$/0'!$/-'!$/%+!sO$Dp+03Ep+03G!$/-$!|,%!&dQ~Jp+03!'>S'!s3$p+03<!&dQ~!&dQs!%J_2f!%J_'g!%J_6fO1O1S<_!s8,g!s8%`O3S<a!%J_HfO1Q<_!%JG%<_O2!sq,Q<`!s>'`!&\3&TO4S<bQ<a!%J<+!tC&!'r;&<`O2S<d!$1v%!%J6-j!$6{$!'r53k!%J69l!%J65<!'r56m!%J65<!'r5<m!s~2!sU$h!%J3%!'j:%<i!s_%!u-%!%H{,98!t`3j!%J%M5!t+&k!t++35!%J%4!%JO%<l!t93m!%F;%!+v7%<n!%F;/7!%F;2!sn%O2Q<l!%F;,<o!%F;%!t5'p!%J%5!%K3%<q!w`%<q!sq&!sj'r!%FH%!sN's!%FH0N!}@%;N!%FH0<t!%FH%!%KL%<u!%FH2!%He%<v!%FK-<!'r'%!sD+!'r',;Wp+03;!sR,y!%FA+!%Hl%<zeS<{Q<z!$8ZG!&[{3!%Gi&<|!v&&|!v&&S<}!%Fr5C!sT&~!sT&~!sT'=0!%FrsM!{0+129S=1!%Fo2M!|h93N!{h/S=2!&[{9!&QwD!&Zh-!#DT9!+UcVr!+Uc2=!#G^+7C!#BTI!&[B&:Z!#>=%1!#>=0S=4!vK%f!#=<4!&[E:L!$EL/!%Jn$=5!&[W3L!x_%!s2%f^fjO!+{x$!&[Y}p!#;F$!$CZ~!$CZ^!#9&$<cQ!#8h'<eQ<fQ<gQ<hQ<iQ!#6EI<kQ<mQ<nQ<oQ<pQ<rQ<sQ<tQ<uQ<wQ<xQ<yQ!~JP!}z%!}Ra!}/%!|U$!#H|2!&2%3!#R],2O2f!&2;'O4S=7!&epZ!#Lq84O6S=8!+UG^rQ6vO3S=9Q!,G>S!+PY,!#RtC=3!#PzY!s_/!v9P5O6S=:!s[R6O6S=;!s[R7O6S=<!vQA!v~&6!vQ-!#QQ0!scF!&`g+!#QKO!#Py/i2j4__p!,AP$j!{461Cf!$W$,0f1O2S==!#PL-!13D&=4!#6s%2!#N23f6Q1Cf7Q1Cf8!sp&3f4O2S=>!'ac7=>!&bH0!#Lt<!#LJ/!s+$j!%tZ03LO2S=?Q=6!#Oz&Q=5Q;o!%wt$;qQ!$Uh'O!%{s+=?Q=5!#7p'p+02@O!,4&$!&-Q}p!%`}$!#9c,!11P$2!&cr~!&crb!&@Gf:k!&@<H!&84'!&@A'!#9Y~!#9Y~!#9YOQ!&7{^r!#ca0!&7GEf0f0!#E6%!&75%L!&75~!%v{$!#Ti$=!&cq~!&cqbdoQ;;Q1EO2g01eVS=@Q1D!s9-f6S=A!s6'O2Q!sF&<!s6$Q=A!s1+!#6K%!%yQ,i!#E'$B!sF$S=!#J{$!0mO%2fQ4!1~k+:dQ=B!&@}-!&@z$!-?'&1S=DO2!s_+=!'CD%f0Q=Cg01fR!tH3!#TN$=E!tH&F!tH0g!tH3E!tH2!t;-gQ=!um$S=G!#Wy2i!#Wy'j!#Wy,;>!#Wj+!2<I$=HO3S=I!#WjH!%{3%;@!si,Q=H!#Wb%=H!#Wb&WO4S=JQ=I!#Wb+!t;&!%xP%!sR$S=L!sF,l!sF%!%w`%!ts,l!%{@%=N!#X0/!1o~$=O!#X02n!#NF,!%z-/000S=P!#Wy430!#Wy5=Q!#Wy:30!#Wy5=R!#Wy%!+AR%=SQ!#JH&2m!%{-4o!#U8/!tj'T!#X'M!#Ub%=U!t6+38!t6%;T!s|1V!#Wn%!#U]%=W!#Wn/:!#Wn+<vO2Q;S!#Wd,=X!#Wd%!#Ub%=Y!#Wd/!%yk$FQ;!%vy1=Z!#WW%!#Uj%=[!#WW/!%wX$DQ9!%zJ1=\!#WW%!%wX%=]!#WW2!%w:$!#WT-=^!#WT%!%wU%=!-Xj,<!#VO$!sR,`!#WT+!#Ve%=aeS=bQ=a!vB&!u#'c!vB0<!vB,9SO2!u7$!s|,d!vB&!u+'e!vB1\!vB&\!vB2f!vB&!u/'g!vB0!#XN$DQ<|!vB2h!vB&!u7'i!vB3?!vB5j!vB&!%y\%=k!%~B,Up+03@!sR,l!vB,!'zs%=meS=nQ=m!#ZL5A!sI&o!u[%=!{>'S=p!#ZL5F!sT&!#]~%=!#]~&S=r!#ZLg!%yH%129S=s!#Z=2!-j$-<H!vo,t!#PWE!#P;E!#>JE!,n%'=!%&nD!#Le9}Q=8O7S=v!sgDw!#OLY!%'yD!#O1<!#Nn<=vQ=<!#N%3=u!#w~S!#wT0!#MQ;Df0!#>1%!%#F&2O2!%&]$NQ1@f3Q!%%;64!#MU4!#MP&!%%$,5!2UX$!+0H&!sR'D!se%!#MQ8!#MWM!#KW&O!#KW/R!#;3$wO2S=x!%%q%!#Mi$w!#::/!-ps$3!}0,!s=-Q!#N/'R!&J|,LQ1DQ=x!#_;1O!uQ$!tU$=wfXfafmp+02CO!we%!#NK|!uj-C!uj%!+Xg$!+sp~!+spak1l!zH$kf0O1Q=AQ!#D~%Q:cQ=FQ=GQ!#A?$=KQ=LQ=MQ=NQ=OQ=PQ=QQ=RQ=SQ!#>9I=UQ=VQ=WQ=XQ=YQ=ZQ=[Q=\Q=]Q=^Q=_Q=`Q!#:m$=cQ=dQ=eQ=fQ=gQ=hQ=iQ=jQ=kQ=lQ!#7u'!#7M$!#6}`!#6i$=t!#6:E!&^DJ6r!&^D&k!&^D&v!&^<,k!&^<$=9!#MsG!#3D$!~x+!#H4$f0!#H10f1!#H01!s4+Q==!#NS&!}s%f0Q=w!|2&!t6$!&^k~!~j%@!#J-2y!t|<!sW'=yO!#|x~!#|x`Q=GeO3i2l1!#|{$lf0O1i2m1sn200112m00021112k1112li2n2s!#Vy$nO@i2o3AP!']$$oi2p3AP!,x<$p!/'Z$!sj$0!s#$12!s/&i2q2a!sh%qi2r3WHI!sY$ri2s3WLO!s3$s!sf'1!sf4!sF$^i2t4WLEN!s4$t!t<+1!sT;u3WB!ti%u!sS?!tc%v3WNZ!sS$v!#P2%!&b$%BO6Q8PeQ8J!+vo,8Wp+02>Q8JQ8QQ8VQ9q!#O_+TO1!s3$Cg01flS=z!+w@%Y!'f'$SQ1ZO5g01h@S={!sB'Q!,,<$T!,%G&8OO5O2i2w1b!td$w!t1$!1sA'!t6+!s8'CQ!t6,!tV&U!sr%!t>%S=|Q!t<,!tX%!t4,x1!1W]$x!&dV7CQ!sc0!tM&U!,'B'v!'g-%O!/W?&9p!0-=$!vf3!s_%!s7&@O6!tw&!s7&AO6Q8Q!&f2$RQ8U!tZ:!+~M'Z!uT+4Q1CQ:x!sA,!&f8%:y!,#'4!s\$W!,%\%O!'e0,!,#M0R!s~+8N!sc2RQ:z!s~'S=}!s_2V!t%$S=~O2g01iUS>0!sc/!t'+f5p+02K!'lZ$=}Q=~Q8NQ!sS+[!t=0f2f0!vC%LO!-'&$vQ!s~6VQ7>!xI%KO7!&jU$!{14R!w#%SQ8T!w#:!$9E%\p!&ev&!#AK%!w2%2p!&b%&Q:x!sU,!sH%X!&X8'!s_2:yO2S>!tT$X!#A0,!sE%T!s~+!s\&!sO%T!#Ci-!yp/Z!uM6S!yq$=!$G6$!s$/!,-0%!v>$X!u2$p+!,-?-!,%B1PO9ei2y2W!~k%yi2z2WW!s2$z!#57<!#3y&{2WS!s2${!sR?2!sR$|3AGA!s3$|!tr&!,/^,p!,2c/!,4`+!/CZ$!tr$}2C!$A@$}i2~2WK!s2$~!#5mC302LNpB0130!sR=i313PVH!sM$1i323PV8!s3$2!uzD333PV!s3$33!sSE44_H!,FE$34!u1E54_H!-30$35!sTE64_H!-3m$36!sTE73_H9!sS$7!sSE83_H!v/%8!#:T'!sS<93_H!}k$39!sSE:3_H6!sS$:!tUE;3_H5!sS$;!sSE<3_H4!sS$<!sSE=3_H3!sS$=!sSE>3_H!x2%>!sSE?3_H!x1%?!v+E@3_H!x0%@!sSEA2_!zp%A!tT?!#B-$013Ai3B2WP!s2$B!t+EC2WE!sR$C!uZED3S!#@p$3D!sSEE3S!#A8$3E!tTEF2S!z6%F!uZCi3G2IV!sR$Gi3H3APt!s3$H!s_+!}K<I3WRb!sS$I!sSEJ3BLK!sS$J!sSEK2RG!sR$K!sREL2W!#4V$L!sREM3ARR!sS$M!w7EN2SC!sR$N!sREO2GZ!sR$O!sREP2ZS!sR$P!x6=i3Q3IV!|;%Qi3R3RG!s3%Ri3S3EHD!s3$Si3T3EWB!s3$Ti3U3ES!s3%Ui3V3E!v7&Vi3W3E!#8T$3Wi3X3E!#8U$3Xi3Y3E!#86%Yi3Z3SC!t6%Zi3[2A!{0%[i3\2A!vV%\i3]2K!|z%]i3^2A!s2%^i3_2WM!s2$_i3`2A!x/%`i3a3SA!yj%ai3b1k!s1$!#F+$9i3c1h!s7$ci3d1W!s1$di3e1!vA%ei3f2s!ta%!#\>$m!s+$hi3g2pv!s>$gi3h2HA!s2$hi3i1L!s1$ii3j2m'!s2$ji3k1!s`$3ko").
Qed.

(** ** SEQ across the same update on both sides *)
Lemma seq_upd_sane : forall s1 s2, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (iset_sane s1 1) (iset_sane s2 1).
Proof.
  intros s1 s2 SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HV).
  split; [unfold InflateIeq.icoreq in *; isp; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact LW|]. split; [exact LE|]. split; [exact LB|].
  split; [exact LD|]. split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact A4|]. split; [exact LN|]. split; [exact CL|]. split; [exact CD|]. split; [exact WD|].
  split; [unfold InflateIeq.WDW in *; destruct WDW as (W1 & _ & W3); split; [exact W1|]; split; [reflexivity| exact W3]| exact HV].
Qed.

Lemma seq_upd_wrap : forall s1 s2 v, InflateIeq.SEQ s1 s2 ->
  (InflateIeq.live_check (iset_wrap s1 v) = true -> InflateIeq.live_check s1 = true) ->
  InflateIeq.SEQ (iset_wrap s1 v) (iset_wrap s2 v).
Proof.
  intros s1 s2 v SQ LC. unfold InflateIeq.SEQ in *.
  apply (InflateIeq.SEQX_mono (InflateIeq.live_check s1)); [exact LC|].
  unfold InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HV).
  split; [unfold InflateIeq.icoreq in *; isp; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact LW|]. split; [exact LE|]. split; [exact LB|].
  split; [exact LD|]. split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact A4|]. split; [exact LN|]. split; [exact CL|]. split; [exact CD|]. split; [exact WD|].
  split; [exact WDW| exact HV].
Qed.

Lemma seq_upd_hold_bits : forall s1 s2 vh vb, InflateIeq.SEQ s1 s2 ->
  InflateIeq.SEQ (iset_bits (iset_hold s1 vh) vb) (iset_bits (iset_hold s2 vh) vb).
Proof.
  intros s1 s2 vh vb SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HV).
  split; [unfold InflateIeq.icoreq in *; isp; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact LW|]. split; [exact LE|]. split; [exact LB|].
  split; [exact LD|]. split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact A4|]. split; [exact LN|]. split; [exact CL|]. split; [exact CD|]. split; [exact WD|].
  split; [exact WDW| exact HV].
Qed.

(** zlib 1.4: SEQ does not read the requested wrap, so the two sides may store different values *)
Lemma seq_upd_reqwrap : forall s1 s2 v v', InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (iset_reqwrap s1 v) (iset_reqwrap s2 v').
Proof.
  intros s1 s2 v v' SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HV).
  split; [unfold InflateIeq.icoreq in *; unfold iset_reqwrap; isp; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact LW|]. split; [exact LE|]. split; [exact LB|].
  split; [exact LD|]. split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact A4|]. split; [exact LN|]. split; [exact CL|]. split; [exact CD|]. split; [exact WD|].
  split; [exact WDW| exact HV].
Qed.

(** ** isk_ranges / isk_inv across the two updates *)
(** walk a conjunction hypothesis and the goal's conjunction in step: each piece is the old one, or by lia *)
Ltac conj_map H :=
  lazymatch type of H with
  | ?A /\ ?B => let H1 := fresh in let H2 := fresh in destruct H as [H1 H2]; split; [first [exact H1 | lia] | conj_map H2]
  | _ => first [exact H | lia]
  end.

Lemma isk_ranges_sane : forall s, isk_ranges s -> isk_ranges (iset_sane s 1).
Proof.
  intros s RG. unfold isk_ranges in *. isp. conj_map RG.
Qed.

Lemma isk_ranges_wrap : forall s v, isk_ranges s -> -2^31 <= v < 2^31 -> isk_ranges (iset_wrap s v).
Proof.
  intros s v RG V. unfold isk_ranges in *. isp. conj_map RG.
Qed.

Lemma isk_ranges_hold_bits : forall s vh vb, isk_ranges s -> 0 <= vh < 2^64 -> 0 <= vb < 64 -> vh < 2 ^ vb ->
  isk_ranges (iset_bits (iset_hold s vh) vb).
Proof. intros s vh vb RG H1 H2 H3. unfold isk_ranges in *. isp. conj_map RG. Qed.

Lemma isk_inv_hold_bits : forall s vh vb S W, isk_inv s S W -> isk_inv (iset_bits (iset_hold s vh) vb) S W.
Proof. intros s vh vb S W IV. exact IV. Qed.

(** zlib 1.4: neither isk_ranges nor isk_inv reads the requested wrap *)
Lemma isk_ranges_reqwrap : forall s v, isk_ranges s -> isk_ranges (iset_reqwrap s v).
Proof. intros s v RG. exact RG. Qed.
Lemma isk_inv_reqwrap : forall s v S W, isk_inv s S W -> isk_inv (iset_reqwrap s v) S W.
Proof. intros s v S W IV. exact IV. Qed.

Lemma isk_inv_sane : forall s S W, isk_inv s S W -> isk_inv (iset_sane s 1) S W.
Proof. intros s S W IV. exact IV. Qed.

Lemma isk_inv_wrap : forall s v S W, isk_inv s S W -> isk_inv (iset_wrap s v) S W.
Proof. intros s v S W IV. exact IV. Qed.

(** ** the stored int: a cell is its value mod 2^32; the values inflateValidate stores *)
Lemma cell_eqm32 : forall (m : mem) a v v', MemRel.cell psegs m a 4 v -> v mod 2^32 = v' mod 2^32 -> MemRel.cell psegs m a 4 v'.
Proof.
  intros m a v v' C E. unfold MemRel.cell in *. rewrite C. f_equal.
  rewrite <- (Z_to_le_bytes_mod 4 v 32) by (cbn; lia). rewrite <- (Z_to_le_bytes_mod 4 v' 32) by (cbn; lia).
  rewrite E. reflexivity.
Qed.

(** [lwu ; andi -5 ; sw] *)
Lemma and_path_val : forall w,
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
Lemma or_path_val : forall w,
  bv_unsigned (Z_to_bv 64 (Z.lor (Z.land w 18446744073709551615) 4)) mod 2^32 = Z.lor w 4 mod 2^32.
Proof.
  intros w. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply Z.bits_inj'. intros n Hn. destruct (Z.lt_ge_cases n 32) as [Lt|Ge].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.lor_spec. rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** an int masked or flagged below bit 31 stays an int *)
Lemma land_signed32 : forall w k, -2^31 <= w < 2^31 -> Z.shiftr k 31 = -1 -> -2^31 <= Z.land w k < 2^31.
Proof.
  intros w k Hw Hk.
  assert (E : Z.land w k / 2^31 = w / 2^31).
  { rewrite <- !Z.shiftr_div_pow2 by lia. rewrite Z.shiftr_land, Hk, Z.land_m1_r. reflexivity. }
  lia.
Qed.

Lemma lor_signed32 : forall w k, -2^31 <= w < 2^31 -> Z.shiftr k 31 = 0 -> -2^31 <= Z.lor w k < 2^31.
Proof.
  intros w k Hw Hk.
  assert (E : Z.lor w k / 2^31 = w / 2^31).
  { rewrite <- !Z.shiftr_div_pow2 by lia. rewrite Z.shiftr_lor, Hk, Z.lor_0_r. reflexivity. }
  lia.
Qed.

(** the live check across a wrap update that keeps a zero wrap zero *)
Lemma live_check_wrap : forall s v, (v <> 0 -> is_wrap s <> 0) ->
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
Lemma struct_blk : forall (L : N -> option block) (LB : list block) s S,
  grant_at L (is_self_blk s) S IS_SIZE ->
  (forall b blk, In b (LibInvD.inf_blks s) -> L b = Some blk -> In blk LB) ->
  exists blk, In blk LB /\ blk_addr blk <= S /\ S + IS_SIZE <= blk_addr blk + blk_size blk.
Proof.
  intros L LB s S (blk & EL & ES & EH) IBL. exists blk.
  split; [apply (IBL (is_self_blk s)); [apply ZiLawsU.in_inf_self| exact EL]|].
  unfold HookU.HOOK_HDR in ES. lia.
Qed.

(** ** the window's block is one of LB's *)
Lemma window_blk : forall (L : N -> option block) (LB : list block) s W n,
  ogrant_at L (is_window_blk s) W n -> W <> 0 ->
  (forall b blk, In b (LibInvD.inf_blks s) -> L b = Some blk -> In blk LB) ->
  exists blk, In blk LB /\ blk_addr blk <= W /\ W + n <= blk_addr blk + blk_size blk.
Proof.
  intros L LB s W n G WNZ IBL. unfold ogrant_at, ogrant_at_hz in G. destruct (is_window_blk s) as [b|] eqn:EB; [|exfalso; exact (WNZ G)].
  destruct G as (blk & EL & ES & EH). exists blk.
  split; [apply (IBL b); [exact (ZiLawsU.in_inf_win s b EB)| exact EL]|].
  unfold HookU.HOOK_HDR in ES. lia.
Qed.
