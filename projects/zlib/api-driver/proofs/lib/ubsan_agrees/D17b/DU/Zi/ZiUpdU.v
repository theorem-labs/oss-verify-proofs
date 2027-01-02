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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiLawsU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiUpdU () := KReplay.lz_vm "#$$wI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX?0C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Malloc<!s,%Blocks5block!t:>Z00I:!t:U8ZlibSpec6zmodel6ZIface5zstrm!syi<InflateState=i!s3%_state00C;!t/U4D17b2DU2Zi6ZiRepU;srep_inf_at!wx25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!yg>Z01!s`>t!sB<3pow!s}@2!tz82or!ty>3add!s]9eq!z,Y3Lib3Mem2wa!se[5Frame5wmonoC:!x@]5DUImg5psegs!}UG1!yUi7IS_SIZE!u1\3J6U3IS6;is6_scalarsK!vjWJ6S8ISLayout7is_ptrs01C!}<s9iset_headC!#3:l3arr!txt7is_lens!t#xwork!t#t8is_codes!w|w_window!t%g4Prog3bl!uxu;is_self_!t'w=!u{+!t,x7is!{~%!#3_g:isk_ranges!#4Xiisk_invC<!st]3Tr22Sp5ZRepU8zsrep_hz!sxmgzh_addr!#6Lc:is6_arraysC!#=k7not!#:PV2E16MemRel5cells!tw]D6U6Segs6u8s6u_!#:U0!#D_13nat!#EK-!sE71!#75m7arr_len!sysget!{2i=isk_blocks!z>jHookU8HOOK_HDR!tti6isk_wr!ssi9isk_apar!#Dc<6modulo!{W9iffK!#KWB2!#:pwwbits!t$ysize!t$ynext!t$yhave!#GSZ4Step8rw_cell!#36<4list02I!#HaZCells4cell00K!skf1C!#TD?7Z_to_bv!uFB!#58n;zs_total_i!#5<n<!s}+out!vXg2!tkrdata_type!s~n8zs_adler!#Pj9x00!#>`k5zmsgU!u3n6zs_msg!#5qC!#Tu<3oppC4!sC&9micromega;ZifyClasses7rew_iff!sj<4of_N!skB5mkrel!#8'77iff_sym!t-34Znat3N2Z7inj_!#8P4!#UT+1!sa<9is_nonneg!tn69SatDivModCZ_mod!sP&!sW'!ue;>pow_po!t#'!yN84True!#Ws=:pow!t6C7div_mod!x&=mul!sC=div!sC<=mod!u9$bound!sMAneg!sM25!v\$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vS=1!#9UZ9LiaTuning9zify_done!#cL;:comparison!wm>7!sL%eI!yS5:ZM!{N,!s\$!ty$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sRN3!tOK5!sOK7!sOK4!sO67EnvRing3Pol01!#bI?!#i?<!#=-$!wv76VarMap1t!un8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vBC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!yB8!t|37!sJF4K!uHL1!xf>5PExpr!sI8!st13Op2!y7/!us8!t8F2!sIE3!sIE5!t~I3!sMI5!w6F!sJG3!sJF6!uSE7!z@<8B!sm&!sH6!#3w,CZ!sT$Checker_sou!zu?bool!#ud-!sF81!t@A=!t@0!sR6!}e&4f!|P5!#:Q$5False!#n=`5wr_a!#;X83and!#lZbd7ZdLawsU;!#^0$!sF$!#Bg78eq_ind_r!t?j>cells!sF%_in!#CE8or02!#@S<sub!#V/<of_nat!zXE4!ud85proj2!xc+!t+&:!s,%_dec;Z_le_gt_dec!xk26Specif7sum!zF%!ts<2gt!un<1!#Jwk;grant_at!#cVn<o!s|/!#uw_?!{I$_transport".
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
  ltac2:(KReplay.run1z (kr_t_ZiUpdU ()) [] "#3:9p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<!sa%=pB1!t@$>Q1>g002]S1?Q1;g003;O1!sD%g004IS1@Q1;Q1@!s<'Q1@g004gg006:S1AQ1AQ1@!s%/g007[S1Bf<f:f9f8f7f6f4f3f2O9!sE%8mS1Cg009HS1Dg009dS1Ef0O2g00:BS1Ff0g00:^S1Gg00;;S1H!uw$!uo&IQ1HQ!ua%JO2S1KO2!sa$;YS1LQ1Ff1f4O2Q!t%$<3S1Mf4f3O2f1!sN&<PS1NQ1=f?g00<jS1Of2O1O1f@Q!s1'O3!ud%!s+%i201xpB1120g00=ig00>mS1Pf>f=O3Q1Df7!t@&Q1E!s0%L!s3$Mf6f5O2Q1Mf9Q!u;&!x7&@5S1Q!s4$Q!uR/RO1S1SO1S1T!tV$!s;$UO2!t+&!sn2!sc$!s%5!s>%!sx&VO1S1WO1S1X!sx'!s$,S1YO2f6!t--7f6!u#%:g00@ZS1Z!vT&AhS1[fBf;g00C5S1\f?f:!s@$D@S1]f<f9O2O4Q1Ng00E[S1^g00FjS1_f=O1Q1_f>O1O3Q1NQ!sA$HCS1`f>O1Q1`f?!sA0I\S1af?O1Q1af@!sA0K6S1bf@O1Q1bfA!sA&g00LQS1cg00M^S1dfAO1Q1dfB!sa+;Q1cO1g00O;S1efBO1Q1efC!sF+@g00PZS1ffCO1Q1ffDO1O3g00R3S1gfD!sb$SDS1hfEfDfCO3Q!{$$TRS1i!wX-!wU>2Q!wG%S1j!s,%k!wU7l!ss=!s;+j!s_5!sc%mfMfIfEfHO6!tm%UdS1nfJQ1ffGO1!u,&Q1[fMfEQ1\fIfDO2Q1]fGfC!x'%Cg00W6S1ofMfEfG!u^'XBS1p!vH%fDQ1EO3S1q!v3$X[S1rg00Y_S1sfNfE!u7$3!sB$ZlS1tg00[KS1u!s8$[jS1vQ1@Q1bfHO1!yU$]=S1w!s:/O7!#3q&CQ1gfGO1!tS%^PS1xg00_dS1yfKfGfEfDO5!sC%a6S1zfM!s;%fI!s='bCS1{!v3$DfGO4Q1h!s]&3O2!s$1Q1BfMfLfKfJfIfGfF!sM$9f@Q1iQ1lQ1mfO!tC$J!v|$Q1nfMQ1ffJO1fF!vw+PfHQ1\fLfG!vw%JfF!vw&Q1ofPfHfJ!sR&!vm'G!vm$O1Q1rQ1sfQfH!v`'Q1tQ1uO1Q!vQ+KO1O2Q!vL+K!vL6J!vL$Q1xQ1yfNfJfHfG!v'$Q1zfP!s6%fL!s8&{fL!s6$J!v8%!sS%!v86!ud$NQ1ffKO1!y+&Q1[fQfIQ1\fMfH!ud%KfG!ud-QfIfK!ud2H!ud1RfI!ud=L!ud1L!ud6K!ud/OfKfIfH!ud+Q!s6%fM!ud+M!s6$K!ud%!sS%3!xt5QfPfOfNfM!xz&HO9f0Q1nfPQ1ffMO1fI!ux+TfLQ1\fPfK!ux%NfJ!ux-TfLfN!ux2K!ux1UfL!ux=O!ux1O!ux6N!ux/RfNfLfK!ux+T!s6%fP!ux+P!s6$N!ux%!sS%3!x\6[fUfMQ1\fQfL!uO%OfK!uO-UfMfO!uO2L!uO1VfM!uO=P!uO1P!uO6O!uO/SfOfM!zu+zfU!s6%fQ!uO+Q!s6$O!uO%!sS%3!xG3UfTfSfRfQ!xM&L!xG%[fWfOQ1\fSfN!uc%QfM!uc-XfPfR!uc2O!uc1YfP!uc=S!uc1S!uc6R!uc/VfRfPfO!uc+X!s6%fT!uc+T!s6$R!uc%!sS%3!x24ofYfQfS!u/2P!u/1ZfQ!u/=T!u/1T!u/6S!u//WfSfQ!z'+zfY!s6%fU!u/+U!s6$S!u/%!sS%3!wj1YfXfWfVfU!wp&P!wj%of[fSfU!uC2S!uC1]fT!uC=W!uC1W!uC6V!uC/ZfVfTfS!uC+\!s6%fX!uC+X!s6$V!uC%!sS%3!wJ2!tw'T!tw1^fU!tw=X!tw1X!tw6W!tw/[fWfU!y3+zf]!s6%fY!tw+Y!s6$W!tw%!sS%3!w:/]f\f[fZfY!w@&T!w:%!u3'V!u31`fW!u3=Z!u31Z!u36Z!u3/^fZfXfW!u3+`!s6%f\!u3+\!s6$Z!u3%!sS%3!w&0gf[!sx/_f[fY!wl+zfa!s6%f]!sx+]!s6$[!sx%!sS%3!v',af`f_f^f]!v1&X!v'%gf]!t4/bf^f\f[!t4+d!s6%f`!t4+`!s6$^!t4%!sS%3!u+-!sl$cf_f]!ub+zfe!s6%fa!sl+a!s6$_!sl%!sS%3!tx'efdfcfbfa!t~&\!tx%!t$$e!s<%!t$+hfb!uN$d!t$+d!s6$b!t$%!sC$!t$'!sW$ifc!v%$e!sW+e!s6$c!sW%!sC$O3!tW%ifhfgfffe!t]&`!tW%zfk!s9&g!sk+h!u&$f!sk%ffdfc!sk%!sC$i!uI$g!sC%gfefdO3Q1Bfmflfkfjfi!t4&d!t-%{fk!s7$i!sW%jfhfgO3f0Q1hfkfifh!#34%!#IV%cSS1|fj!zz$5O1S1}O2!{@$!sK$CQ1FQ1EfjO2S1~!#O#+jQ1ZO2S20!#N60!s%88!#Hg92!{z$D!shF!s%5Q!#O2,22!sw'3O1S24!s2%5!tD;6!uC$27!xD+DQ20Q1GQ!#SH%!#Jx'RO1S28O1S29O1S2:O1S2;O2S2<!s_$g00d3S2=!~m&i!#Iv$2>!#Mp,Q1eflO1g00dLS2?!s:$!xG+pQ2>O1S2@!w/'DQ1Eg00dnS2Afm!#38$DQ!s2%Q1HQ!tU%B!u-+NQ1@!#3i+!sW$S2C!u@&!si'!x6,!x+02CO2S2DQ!wJ$!v&'DQ2DQ2<!#3M&!#4M,L!yE+fHS2EflO1!ue&FQ1CQ2@!t\&!sA'!tc'l!tQ%!u%+pQ2FO1S2G!ug%g00gbS2H!uX$2E!uk+g00i<S2I!s>0!t_+2GQ1FQ!sD2!tO'HfnO1Q2Ifn!#WU2!uM'!#3-&rfqfpfofn!|U'!|M%!vt%|flQ!{p9mO2S2J!vj,m!{p&KQ!{6'26!sK%L!yx/KQ!yM&Q!yH+l!va&M!yH2oO1Q!yC6MO1S2N!yC/Q2Afp!y>-pO1Q!y6<!sO$S2O!y6,p!y60!uJ12OO2S2P!y6&L!y6+P!y6@Q2E!u4$!uN%Q!s}$N!sA2!t^'o!y15QO1S2R!vP'H!uF%E!uY-I!s90!y#,R!y#&!sW1!y#'q!y#%q!y#A!xQ-nO2S2S!v,,n!xQ&T!xQ/!sK$U!xQ/T!xQ5m!v%&V!xQ2p!xQ9VO1S2W!xQ3q!xQ-q!xQ?!sO$S2X!xQ,q!xQ1!uJ02XO2S2Y!xQ&!#_3'2Y!xQDp!xQ+Z!s}$W!sA12O!xE1ZO1S2[!xE,!u:$E!uM-I!s90!xE,[!xE&!sW1!xE'r!xE%r!xE=Q1Bfvfuftfsfr!~J&m!~D%!xY'pO!#bt,p!xV$!xS/p!y4-!sI$q!sI&!xW3p!v/&\!xW2s!xW9\O1S2]!xW3t!xW-t!xW?!sO$S2^!xW,t!xW0!uR%q!uR/qQ2^O2S2_!uU/q!uU'DQ2_!xeDs!xe+`!ur$]!sA2!tl's!~85`O1S2a!xq,!uT$E!ug-I!s90!xq,a!xq&!sW1!xq'u!xq%u!xq?!x$'r!x$:q!uJ&b!x$2t!x$9bO1S2c!x$3u!x$-u!x$?!sO$S2d!x$,u!x$6r!x$/rQ2dO2S2e!x$/r!x$-e!x$Dt!x$+f!ur$c!sA12^!wt1fO1S2g!wt,!uH$E!u[-I!s90!wt,g!wt&!sW1!wt'v!wt%v!wt;Q1Bfzfyfxfwfv!}k&q!}e%!v#$t!x0:t!uR&h!x02w!x09hO1S2i!x03x!x0-x!x0?!sO$S2j!x0,x!x06u!x0/uQ2jO2S2k!x0/u!x0-k!x0Dw!x0+l!ur$i!sA2!tl'w!}25lO1S2m!x<,!uT$E!ug-I!s90!x<,m!x<&!sW1!x<'y!x<%y!x<=!wi-u!u3&n!wi2x!wi9nO1S2o!wi3y!wi-y!wi?!sO$S2p!wi,y!wi6v!wi/vQ2pO2S2q!wi/v!wi-q!wiDx!wi+r!ur$o!sA12j!w]1rO1S2s!w],!uH$E!u[-I!s90!w],s!w]&!sW1!w]'z!w]%z!w]9Q1Bf~f}f|f{fz!|w&u!|q$!wq+w!#Fq%!wn0z!wn8!sW%x!sW$O1S2t!wx3|!wx-|!wx?!sO$S2u!wx,|!wx6y!wx/yQ2uO2S2v!wx/y!wx-v!wxD{!wx+w!wx$t!sA2!tl'{!|c5wO1S2x!x+,!uT$E!ug-I!s90!x+,x!x+&!sW1!x+'}!x+%}!x+;!w=-y!w=+y!w=3}!w=-}!w=?!sO$S2z!w=,}!w=6z!w=/zQ2zO2S2{!w=/z!w=-{!w=D|!w=+|!w=$y!sA12u!w11|O1S2}!w1,!uH$E!u[-I!s90!w1,}!w1&!sW1!w1'~!w1%~!w17Q1Bp+01Cp+0!s0%Ap+01@f~!|G&y!#a@0{!wQ&!wN2!sZ$!wQ,!s5&!wT<!sU+S2~!wW+!s;+!wZ2|!wZ/|Q2~O2S30!wZ/|!wZ,30!wZC!tj'!w]$31!z#0|!uT+!sS22~!wo031O1S32!wo+!vV$!wA$!s0&!wu'!s?6!te+32!w{%!sc8!x%&!w\$!x+$!s0&!x/5ff!#z='p+01Gp+01Cf~!sV%!#~D%jVS33Q1Pp+01HQ1Mp+01DQ1HQ23O1S34O2g00k\S35g00l<S36g00mAS37g00nFS38Q19!v&%2O1g00nlS39Q36O1O3!#p4$!t-7JO2Q35Q36Q37Q!sj$Q1lO2O1Q!sc+S3:!sf=!$-e14!#]o'3;O1S3<!t,6m!t,3=!t,IS!s~%>O1S3?O1S3@!t'6E!t'3A!t'@6O1S3B!sn4g00oLS3!}$$C!y$$!sz-!sw?!tl%D!sw610cS3E!swT!uu+28O1S3F!v|'G!t1'g012;S3H!t6+3@S3I!t6]12Q1VO1S3JO1S3KO1S3L!tA%M!uL74XS3N!t<=g015lS3OQ1!$9-$!#3l$!$9a$g016FS3Pg017US3Q!tZ$O1!s?$8gQ1@f0O2S3RO3!u&,I!u&&E!w3$LO1S3S!te4f0!xs3TO4O2i212mapB01!#4F$CQ3OQ1:Q1:!s/H!vY/M!tU&I!z/$!tM+f4!tE1U!w82!s]-}!s],Hf3!s]1V!s]=HQ!wY%W!tD/!uc2X!se?17O1S3Y!tL/1!se1ZO4!sb;!y7+W!~E,[!tX/0!sq1\O4!#86&i222rs!wC$!s4$32ao!s4$3O2i242n!s4%!wm$52ai!s4$5O2i262n!s4%6!#8&%!#:q&!}U-Q1F!s5,Q!$>j$!sR1E!sR1E!sR?N!sR1N!sR:g019I!#kp2!#ll&O2S3]O1S3^Q!}D-!sv$!s5'Q3]!sv+FQ1!ta$DO!#<y-|!s9$!#fx-D!}j,!tF%}O2S3_O2!tk&!s$?!#?,%Hp!#9y&Fp+0!tE&p!#?A2O9f0!xu,J!tE&FQ34!|}4!sb$!#3p?K!se&G!#9f%:!sF<!#9#$=!sF=@O2Q!#7z3!sF-!#7r4!y/&F!#5dA!sj-!#7e4!yG&!sjNG!|p-!sj'I!sjR!#6o4!zK&!sj;!#6e7Q3PQ!#6[$GO!~I$!#6O/L!t=&HQ!#6G$TO4O2!#5zgP!t$&L!#5z%!#5c2!sF-}O2Q!#5L3!sF,!#5D$X!sF=YO2Q!#4f0!sC-[O2Q!#48-!#42&!#4+&!#3~&!#3x&!#3r=F!#3r0F!#3r>F!#3r0F!#3r>F!#3r0!sR7!#3N'F!#3N0F!#3N8G!#3N4G!#3N6GQ!#3CKC!yK7!~-9!yk-!~-8!sF-!~-8!sF-!~-<G!|VB!sj-!~-<!sjN!~-<!sjN!~-<G!~-YH!~-6!#=G+!~-sQ!t$&M!~-:!sF-!~-8!sF,!~-9!sF-!~-5!sC-!~-nG!~-1G!~-?G!~-1G!~-?G!~-1G!~-?G!~-1G!~-9H!~-5H!~-7H!~-I!#>I%Lp+01Kp+01Jp+01!tO$Hp!#>X4C!#>L0N!t;&J!~]:O!sF&K!~]:!sF-!~]8!sF-!~]<J!},B!sj-!~]<!sjN!~]<!sjN!~]<J!~]YK!~]6!#;>,!~]rT!t$&P!~]:!sF-!~]8!sF,!~]9!sF-!~]5!sC-!~]nJ!~]1J!~]?J!~]1J!~]?J!~]1J!~]?J!~]1J!~]9K!~]5K!~]7K!~]KC!yI8!}d8!sF-!}d8!sF-!}d<K!|4B!sj-!}d<!sjN!}d<!sjN!}d<K!}dYL!}d6!#:t,!}drU!t$&Q!}d:!sF-!}d8!sF,!}d9!sF-!}d5!sC-!}dnK!}d1K!}d?K!}d1K!}d?K!}d1K!}d?K!}d1K!}d9L!}d5L!}d7L!}dG!#=A%!vw$Op+01!tt$!sf%p!#=P4G!#=A0R!t9&N!~;:S!sF&O!~;:!sF-!~;<N!|cB!sj-!~;<!sjN!~;<!sjN!~;<N!~;YO!~;6!#:R,!~;rX!t$&T!~;:!sF-!~;8!sF,!~;9!sF-!~;5!sC-!~;nN!~;1N!~;?N!~;1N!~;?N!~;1N!~;?N!~;1N!~;9O!~;5O!~;7O!~;IC!yG8!}B8!sF-!}B<O!{jB!sj-!}B<!sjN!}B<!sjN!}B<O!}BYP!}B6!#:0,!}BrY!t$&U!}B:!sF-!}B8!sF,!}B9!sF-!}B5!sC-!}BnO!}B1O!}B?O!}B1O!}B?O!}B1O!}B?O!}B1O!}B9P!}B5P!}B7P!}BE!#<U%Tp+01Sp+01Rp+01!yg%p!#<d4K!#<U0V!t7&R!}q:W!sF&S!}q>R!|AB!sj-!}q<!sjN!}q<!sjN!}q<R!}qYS!}q6!#9f,!}qr\!t$&X!}q:!sF-!}q8!sF,!}q9!sF-!}q5!sC-!}qnR!}q1R!}q?R!}q1R!}q?R!}q1R!}q?R!}q1R!}q9S!}q5S!}q7S!}qGC!yE8!|x<S!{HB!sj-!|x<!sjN!|x<!sjN!|x<S!|xYT!|x6!#9D,!|xr]!t$&Y!|x:!sF-!|x8!sF,!|x9!sF-!|x5!sC-!|xnS!|x1S!|x?S!|x1S!|x?S!|x1S!|x?S!|x1S!|x9T!|x5T!|x7T!|xC!#;i%Xp+01Wp+01Vp+01Up!#;}&!#;x1O!#;i0Z!t5&V!}O>U!{wB[!sj&W!}O>V!sjM!}O<!sjN!}O<V!}OYW!}O6!#8z,!}Or`!t$&\!}O:!sF-!}O8!sF,!}O9!sF-!}O5!sC-!}OnV!}O1V!}O?V!}O1V!}O?V!}O1V!}O?V!}O1V!}O9W!}O5W!}O7W!}OE!#?\8!|2<W!{FB!sj-!|2<!sjN!|2<W!|2YX!|26!#84,!|2ra!t$&]!|2:!sF-!|28!sF,!|29!sF-!|25!sC-!|2nW!|21W!|2?W!|21W!|2?W!|21W!|2?W!|21W!|29X!|25X!|27X!|2A!#:Y%\p+01[p+01Zp+01Yp!#:m&!#:h1S!#:Y0^!t3&Z!|a>Y!{uB_!sj&[!|a>Z!sjM!|a<Z!|aY[!|a6!#7F,!|ard!t$&`!|a:!sF-!|a8!sF,!|a9!sF-!|a5!sC-!|anZ!|a1Z!|a?Z!|a1Z!|a?Z!|a1Z!|a?Z!|a1Z!|a9[!|a5[!|a7[!|aC!#=~8!{D<[!{DB!sj-!{D<[!{DY\!{D6!#6X,!{Dre!t$&a!{D:!sF-!{D8!sF,!{D9!sF-!{D5!sC-!{Dn[!{D1[!{D?[!{D1[!{D?[!{D1[!{D?[!{D1[!{D9\!{D5\!{D7\!{D?!#8}%`p+01_p+01^p+01]p!#99&!#941W!#8}0b!t1&^!{s>]!{sBc!sj&_!{s>^!{sY_!{s6!#5j,!{srh!t$&d!{s:!sF-!{s8!sF,!{s9!sF-!{s5!sC-!{sn^!{s1^!{s?^!{s1^!{s?^!{s1^!{s?^!{s1^!{s9_!{s5_!{s7_!{sA!#<H8!zV<_!zVY`!zV6!#4|,!zVri!t$&e!zV:!sF-!zV8!sF,!zV9!sF-!zV5!sC-!zVn_!zV1_!zV?_!zV1_!zV?_!zV1_!zV?_!zV1_!zV9`!zV5`!zV7`!zV=!#7I%dp+01cp+0!$sw$ap!#7]&!#7X1[!#7I0f!t/&b!{,>a!{,Yc!{,6!#46,!{,rl!t$&h!{,:!sF-!{,8!sF,!{,9!sF-!{,5!sC-!{,nb!{,1b!{,?b!{,1b!{,?b!{,1b!{,?b!{,1b!{,9c!{,5c!{,7c!{,?!yhEd!yh6!#3H,!yhrm!t$&i!yh:!sF-!yh8!sF,!yh9!sF-!yh5!sC-!yhnc!yh1c!yh?c!yh1c!yh?c!yh1c!yh?c!yh1c!yh9d!yh5d!yh7d!yh;!#5m%hp+01gp+01fp+01ep!#6%&!#5|1_!#5m$!z?Bf!z?6k!tX&g!z?s20!t$&l!z?9!sF/!z?7!sF-!z?8!sF/!z?4!sC/!z?nf!z?1f!z??f!z?1f!z??f!z?1f!z??f!z?1f!z?9g!z?5g!z?7g!z?=!xi^1!t+&m!xi:!sF-!xi8!sF,!xi9!sF-!xi5!sC-!xing!xi1g!xi?g!xi1g!xi?g!xi1g!xi?g!xi1g!xi9h!xi5h!xi7h!xi9!#4$%lp+01kp+01jp+01ip!#4<&!#471c!#4$'!y@X3!t[&o!y@:!sF-!y@8!sF,!y@9!sF-!y@5!sC-!y@nj!y@1j!y@?j!y@1j!y@?j!y@1j!y@?j!y@1j!y@9k!y@5k!y@7k!y@;!ur4k!ur1k!ur?k!ur1k!ur?k!ur1k!ur?k!ur1k!ur9l!ur5l!ur7l!ur7!|2%20p+01op+01np+0!%=&$!|F$!|A2g!%`''!vI-m!vI1m!vI?n!vI1n!vI?n!vI1n!vI?n!vI1n!vI9o!vI5o!vI7o!vI9!uD4o!uD1o!uD?o!uD1o!uD?o!uD1o!uD820!uD420!uD620!uD5!xe&4p+023p+022p+021!xy+!xt2k!xe2!tM$1!us021!us>22!us022!us>!sR-!s5'!us73!us53!us73!us7!tn43!tn13!tn?3!tn13!tn94!tn54!tn74!tn3!wa&8p+027p+026p+025p!wu'!wp2o!wa2!u6$5!uE15!uE?6!uE16!uE97!uE57!uE77!uE5!t@47!t@17!t@98!t@58!t@78!t@1!v]&<p+02;p+02:p+029p!vq'!vl23!v]-!to+9!to19!to9;!to5;!to7;!to3!sj-<!sj5<!sj7<!sj/!uY&@p+02?p+02>p+02=p!um'!uh27!uY%!tA'>!tA5?!tA7?!tA1!sX1@!sX7@!sX,!tq&Dp+02Cp+02!s5$Ap!u,'!u$2;!tq%!t/-B!t/7C!t//CQ1r!#A4%H!tO+1UO2Q1IQ1t!&7I&O1S3`!%C1+3?O!%C+%a!&7T&_!t>$O1O2O7!s};!%O:1!s+$3JO!&-703b!tK%!t>0;!sC'c!t>'`!t>0!t;J!&Xe+!sv'dO2!sQ$4O1S3e!uh&3`O1S3fO1S3g!so-!&SL,!%MF&!so,h!tg'a!tg-!x1+Hp+02Gp+02Fp+02!yY$!xE$!x@2?O9p!#u0$!uH'!%AX%2B!w\+3`Q!w=2D!w=6K!x\,!vo,!v]2E!v]3!s[-dO2Q3eQ3gQ!uQ2E!uQ,!t=-!%4<%2D!t=>F!t=3!s[-!t=<!s[+!vH$L!tt$p+02Jp+02Ip!vz'!vu2!%,o$!t7+!%,o%2F!tl>H!tl3!%'$%2G!tl>I!s['!#YZ$!|q'I!ws$S3if0O2Q1Ff0Q1MQ3i!%Ro3!&Zd,S3j!#51$S3k!u>$f1g019fS3l!~2$cQ1d!ut$O1!s0&LO!&\o,1:MS3m!sJ,O1S3nQ!s8+!%Sq%oO3S3pg01:kS3qQ1?!u0$NQ1?O1!sS$N!#[i$1?Q1?g01;P!#3V%3m!%O5$mf0!tD+?f1f0O3g01;m!s1$2O3i271ypB0127!s+$0S3r!u/-3ng01<NS3s!s{$nO2!tn,Q3oQ!s>&oO2O<p+029O4S3tQ!u%$<hS3u!uE1v!#=F&oO2S3wQ!sF+N!sF%x!sF'm!s>/O2S3yg01=KS3zp+02!%9P$S3{!sU%!s9$O2!sb&!sA%|!s4'|p!y1%}O2O2!%_v-S3}g01><S3~!%MW'4!#9$%Q1IO2S41Q3|!s7&3_!sd'S4!s/+3!t3'!sT$4g01>dS45g01?@S46!s}%f1O3pB0000i282H!%Vv$8S47Q44Q45!uh'_O2S48!to+!sI$9Q!tj%2;O2S4:Q41!sT&!#<t$!tg$2<!tg,;!s/'<!t&&!tR%2;!tR,!tL'=!tL02<O2S4>!tL1?!tL&1JO2S4@!tL,1J!tL+1K!tL,A!s/'B!tL01J!tL5C!tL01KO2S4D!tL1EQ!xZ%!$>d$S4F!xZ,XO2Q!xO2Z!xO74G!v^'Ap+02W!y`$4H!ve-!s>$X!s>%I!uI'!%iY+2Y!sA%J!t#3K!v~1!sR$ZO1!u_5L!u_1G!sU0O2S4M!t%-!sX$Ng01?dS4Op+02!$7v$S4P!%im'Q1}Q1EO3S4QO1S4R!s<%p+02\Q1Mg01@ES4SQ1}g01@bS4T!sA&!v<$!vK&!s5'!%hn&S4Ug01A?S4V!sE,S4W!v/'!s4$X!#6/&!w9'!$GM$S4Y!x{%4Y!wI0S4Zg01AfS4[!sS/\!sz$!u9$2S4]!#DD&}!sz&^!sM&^!~+%4^!sO$!sz,_g01BMS4`!sS/aQ4Q!v;&!ue%!$&9,!s_'bg01C3S4c!sF,S4d!s_,!tM%!#{B$S4e!s3$!sd,fg01CYS4gg01D5S4h!sS/ieS4jQ4iQ!wy%!u`'kQ!wc/^Q1MQ!w^$!tr&^!wY'4^!wO/lQ!wJ%!uR'mQ!w?5!u5'n!w?&n!w?2oQ!w:%!sN'pQ!w//4e!vz&e!vz2qQ!vu%!uN'r!vu3a!vu5sQ!vp%!sA%S4t!vp3b!s?&u!s3$!s_,vQ4gQ!vf%!sI'weS4xQ4wf4Q3sg01EAS4yg01EgS4z!zF'O2Q4XeS4{O1S4|!v83!#xC$S4}!v8&}!sZ&S4~f;Q!s[$50!s[3!#e2$S5!#Lk%51!s['52f2!~C$4f@f0f1O2i291!#7f$9S53Q44!~66iO1!vt&!sL$4fAQ3sQ4yQ!u;&I!u;%1eS55O1S56!#4:/!sd$!#475j!s|+000S57f5!th&F!th%!tc'8Q44Q4D!tL'9fGQ!t5%:Q4Af8!s[&K!s[1;!s[$>!s['<fL!s[&=Q4;f;!s[&P!s[1>!s[$8!s['?fQ!s[&@Q42p-0!xr$!s%@35g01FHS5Ag01G4S5Bg01G`S5C!#AW$HIS5D!sR$t!s%63gO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO2S5LQ!sw$Q!sr%3gO2S5M!s4&1uO2S5NO3S5OO3g01I2S5PO2S5QQ35Q5AQ5B!se05JO2S5R!s:1FO2S5SQ!sn%TO3Q!si%U!si91tQ5KO1S5VO2S5W!sq1EO2S5X!sq&Y!sq+Z!sq4!uL15GO2S5[!s^&\!s^+]!u<:HO2S5^!s:'X!th,1!&=_$5_O3S5`!sn+a!sn'!s/+!t`+]!sA4!s/+!uw+Q!sS4Z!s\=!ty+!tn/!x0/fO2S5b!s4'`O2S5cO3O3!t|+d!sq'd!t4;g01I^S5e!w_3!s%%5VO1S5fO1S5!y{$hO2S5i!sR'SQ5MO3S5jO3S5k!t~+g01JJ!s-%K3!su$}O2!wW&l!sI+K\S5m!s1%LE!s-&f!&[7$2S5n!y9-hO1S5oO2S5pO3S5q!x/1IO2S5r!s:'m!s+$nQ5XO3S5sQ!v-'!v0&O2S5t!v}4L!w-4_!t}&u!vj-v!s^'eQ!uc-Q!uI'Q!tg,!t\+s!s/'MQ5bO3S5w!t\4x!t\Fb!s/'c!te&y!xS0z!si'!uP+!ty/!vJ/!~P${!s:'RQ5rO3S5|O3!uE7!vi+iO3S5}!sp1!z8$~!sQ4LO3S60!ul-_O3S61!ul362!{m4!tx+~!vd-^O3S63!tmB{O3S64!s='W!sF4RO3S65!vj-!tb$6!tb47!tY'U!ve4t!t}3!u7,!sJ=!y>E!ua+s!tc&8!ta29!ta4!vE+!x4+X!yq$!vB9}!v4=MO3!tC$!t@2:!t7'!ss+pQ!#6|+6;!sE4iQ!#6c+6<!v='!sN'!s8Q!seb!tk+!#4{:oO1S6=O1S6>O1S6?O2S6@Q5j!ywB!sl'6?O1S6AO2S6BO3S6C!t506=O2S6DQ!x34E!tw4!s84!u$26>O2S6F!xY-~O3S6G!tvA6@O3!s:&6D!xp,!}46H!t`4H!wR=!sSG!uY>!utF!t^~!t^5!yqa!t^6!swb!}#+!~A'!~S,!#3O'!#7~3!#6>5!#8J4!sw+7!sS3!#4l>!#9C'x!sJ=!#@84!#?ND!#A^6!#AC'U!s\=!#A^F!sJ5!#BN-9Q5AO!{k+!s$~!s$~!s$~!s$&g01MDS6I!vK$g01MdS6JQ1@Q!s+4g01NBS6KQ1@f:O2S6Lf;g01N`S6MQ1@O1O4f4Q!sF%8O2S6NO4f2!sh'!s=$6O2S6Of;Q!sX+O4f1!t95!sU&;O2S6P!sU/f5!sA&9O2S6QO4f3!sX07O2!t+1O4S6Rg01O>S6S!s<$g01O\S6Tg01P@S6U!s;'PkS6Vg01QJS6WQ6Wg01QjS6XQ6TQ!sL&Q6VQ!sB$Q6Xg01RJS6Y!sB;nS6Z!sB:SRS6[!vo%T=S6\Q!#GQ%S6]g01T`S6^Q!s<&EO2S6_O4g01UGS6`O7O6S6aQ2?Q6WO1Q!t29Q!t,'UgS6b!so$4O2S6cQ6^g01VJS6d!sG%VmS6e!v]$]Q!sP&QQ15O1O2O3!s8'SO2S6fO3S6gO4Q!tS$8S6h!tS,!v?8!s=<!u4I!t]-!#J9$6iQ6^Q!u/$Q!u&36!t}/WO2S6jO3S6k!t}-l!t}[!tr@_g01WPS6m!tK&28O2!tC&S6n!u_J_g01X7S6o!sk&3JO2S6p!u3-q!u3Bg01X^S6r!u8V!vn%c!z/'UO2S6sO3S6tQ!uL+13O2S6u!t_&!swBuQ6o!s}'t!s}&3jO2S6vO3!uJ'7!wTD!t2@j!xy$_!w0+w!sua_!u%$i!su+x!yB[Y!tKV!w$%2!{M+y!uR0O6S6z!t],!xP:!s=:ng01YBS6{!sE7f=O6S6|O7S6}Q!yQX!u0%RO2S6~!u'$!zq'S70!tyS!wfFy!t++1g01YfS72!srV!zW%yQ6~O3S73!{K$!zb$21O2S74!{KI!sX%6O2S75!si$!tk'O7O7S76!seA!tE$g01ZJS77!sv,1IO2S78Q11Q2:O1O3S79!uj+:!t&%O8!{Qa!~M2!$,H0!'5p-S7;O2S7<O3S7=Q6mQ!tZ+!tOD!xQ]c!ue+>Q!xLW!tx&!x3I!x$&!tB,?!#4Gdf!#4G07@!vKZ!{A^i!xJ,24O1S7AO2S7BO3S7C!ug0!viG!#5k'O7!u8<!#4MC!x8XC!|e0!|^F!tz/S7D!yV^!tDQc!tD-EO7O8!yZ/!{qZmQ!#<\'S7F!sVBuQ6oQ!#3N$78Q19O3S7G!#4=+8!s$%S7H!s/'I!s:'g01Zm!t%,XO2S7Jg01[Of0f2!#t2$\AS7Kg01\aS7LO2Q1NQ!s6$]Af0f2O2Q7LO3dg01]m!z4$Ef1O3O4S7Mi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__x!#pz$>i2?4__x3!s4$?i2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x6!s4$Bi2C4__x!$1N$Ci2D4__x8!s4$Di2E4__x9!s4$Ei2F5__x1!$$E$Fi2G!s5$!t\%Gi2H4__p!s4%H!#r9G4Qg01^LS7N!#t`%7O!#xe$f4!#{O'f;O2S7Pf6!#{F,7QQ!sP17Pf:!sF/R!#v+$f8!#u|&f:O2S7S!sF'T!$7='f6!#CV$7Uf3!sS$f3!sw$UQ!$6v&!t6&<!$&-$7V!sw&7O2S7!'7a%f7!$B&$!u>'!t+$!#y5%f=O2fBO!$Ck+f;f>O!&o508O2S7X!&o8+8!uk%Y!&o7-8!t\%S7ZQ1DQ7!'9]6!sb$:Q7;!'+U,!t/%!su$[!t/,;!sK$S7\!t0/;!uf0>!uf&!#~R$!s_'<Q7AO2f=!s[%1Mf=!sp$f<!s`-;!v'1S7^!si0=!si$S7_f<!sl+<f?O2S7`f=!sn%!sR'>!tv&a!sR'7`f>!uk/!u[&D!u[&Q1Ff;!$G|%!sG%!s+b12=!s+$!#{<$?!s+$@!s+$A!s+$B!s+$C!s+$!#|=$E!s+$F!s+$G!s+$H!'19$2Ap+034!&uY%S7b!$%f$32!#R6$7c!s6&6!s6&d!$#_$!s6+e!#~$-34O1O2S7f!s}-!sU%!su'g!&vX-!sU'h!sH$!s|$p+031fYfDfJf:fXfcfgp!$f0&mp!$Rd&5p+02:OGi2I7__arithpB212Ii2J7__sat17!s7$Ji2K!s7&6!s7$Ki2L2z!sT%Li2M!sC&5!s7$Mi2N!s7&4!s7$N!sN'O!s=&3!s7$Oi2P!s7&2!s7$P!sN'Q!s=&0!s7$Qi2R6!s7$9!s6$R!sM'S2H!sH%Si2T2H!ti%!~\+Ef!$9Y$fJ!yJ&S7iei2U3H!s~&Ui2V2H!sz%Vi2W2H8!s2$Wi2X2H!up%X!sz%i2Y2H!uT%Yi2Z2H!uO%Zi2[2H!uD%[i2\2H!u?%\i2]2H1!s2$]!tp'^1H!s1$^!u;-Qi2_!ub&!sT%_!s+$!v#%O!s+$!v[%M!s+$K!s+$Ji2`!s[&!u#%`i2a5cstr!uN%ai2b4cstr!s4$bi2c4ESB!sB%cQ3tQ3pQ3vQ3wQ3xQ3yQ3{Q3}Q40Q43Q47Q49Q4:Q4<Q4=Q4?Q4@Q4BQ4CQ4EQ4FQ4GQ4HQ4KQ4LQ4NQ4PQ4UQ4WQ4ZQ4\Q4_Q4aQ4bQ4dQ4fQ!$5&%kQ4lQ4mQ4oQ4pQ4qQ4rQ4sQ4tQ4vQ4xQ4wQ4|Q4~Q50Q!$0?&53Q54Q56Q!$-f&58Q59Q!$-B,5;Q5<Q!$,v,5>Q5?Q!$,R&!#:BG!s%%!#d`%!#mw'~!#rW,7j!sE&!s/>!s`,WQ5O!s`+k!s`E!s/,k!sr4LQ61!sr+l!t97!$&z'7m!sE'e!#tL,!sm'5RO!#u|9q!#rP3W!#pX'5RQ5M!#dR&!#pO&7n!t~'!s/+!tI'!tq+!s8,!sS=!tZ,!#~p'[!$$@%!uH&o!sP@w!sP-p!t''o!ta=o!tX4!sS>!w~5o!s8=!sS>!tg4!#ob+!s/a!#yz/!xs,q!t>'!s/~!s/N!udk!s/k!v>~!v>~!v>E!z/>!#3e4!{1?!sS5!~15!|W>!sS>!}Y>!#3Wi!}t?!#6tE!sSB!#vG~!#vG~!#vG~!#vG4Q!#vB%Q!#v=9!#tP%<O2f=Q!#v0/L!#u~-Nf6!#utI=!sp25Q6P!#ug-Qf7!#u`17rQ!#u[%!#qj~Q1VO2S7sQ6^Q!#s8-7t!#s8~1@Q!#hT%!#rT,7u!tADq!#cUwdQ1@Q7sQ6sO3S7v!#Zp/!#ZmF!sg&vQ!#pCP!#ong~!#\h'w!#on~!#on2c!#o^27x!#o^[Q!#oY9?O6S7yO7!#oV]22O2S7z!#oV1{!tqR!#iVY!#l,'7zO3S7|!#id0!#i7$S7}!uu;@O6!#m\&S7~!#l6|7s!ta+!u[\7sQ7<O3S80!#lAS!tM+!v,$81!u_C!#klD!#sp`iO3S82!th$v!~bI!#3E'!#l8$Y!$$m$!#sm/S83!#mr~!#mr8~Q7BO3S84!w,0!saA!x/%!#3\'!#m_<!~NE!u0W!tz%!#o[J|!tz2S85!tDY0!tDT!zt-S86!#m_1!wzXu!#{}/!u#B2!#:B/O7O8S8!#mS'!s$/Q7JQ7!#Z/$:!s+$;!s+$<!#k~$!#kv$!#kn$!#kf$!#k^$!#kV$!#kN$!#kF$!#k>$!#k5$!#k+&d5__x1!#lc$di2e!s5$!#ld$e!#kB$i2f4__p!sI%f!#X7P!#jv'6!#kH+=O2S88f8!#k$,89!sP288f<!sF/:!#_G%:!#kH'<O2S8!$sA&8<!#kH+8!#kH$8=!#kH/8=!#kH+7]!sj&9O2S8!+2A$@f9!#h618?!#k>/?O2f!'Eu-f=f@!#k>'7!'}b,:f=!'zU0:!tE%fE!#h8-S8@Q1CQ8;!#j'/;!s`1!uZ$AO2O2S8B!tE&?!#jg$8!#iy,:f;O2S8!#iY%!+_0/>Q1YO2!tQ%!#jU/>!#jU$8!uO$!s:&?!#j=$8F!#j3$!u^'!t?&G!v9-H!sr0?!#l4$>!tD,f!t&$If?!#kF0@!t/&J!sR'8If@!#kF2LQ1Ff;!#l</!yH$K!#mh$!#kB[!#kNrd!s+$e!#kZ$!s+$f!'us&p+031Q7h!#pG&7bQ7cQ7dQ7eQ!#k&/7gQ!#jc3p+02np+02o!#jm8!#jh,h!#jm$J!~l$I!#f%$!#f5,L!#fG,N!s8-!#fe$P!s8-Q!s+$R!s8-S!s+$T!wU&Jp+02`!wX'!s3$p+02_O2fJO2O2e!sT$U!s+$V!s+$W!s+$!#iC%!s+$Y!s+$Z!s+$[!s+$\!s+$]!t>-!#hx/!s+$!#hmG!s+$`!s+$a!s+$b!s+$cO3i2g2HxpB012g!s+$0Q1@Q3k!{B$=p+02QQ1Of1O1O!vu$R!s4+!'cM,1!%B\$UQ1z!sX$p!%2<&!%27+!+Yu$g01^iS8L!%1Q%Rp!%5p$Z!%U4$!${S&!s`$!|c$O1Q!sS+S!sS&!#pt+2MO1O2O4!tV%Q!s}1NQ7AO4O!%7`&R!tg+!%2s$!sI$p!%495O9f!sq-T!sI$!tp8L!tp4V!tb$!tp0P!tp9U!t\$!tp+!t#1M!t#4W!t|$!t#0Q!t#9!tQ$R!t#$!uo&V!t>+!uB$!vd$!v'$!u~2M!%6i$!tV-O!tV4Y!s^$!tV0S!tV9!sP$U!tV$g01_kS8M!'iY-!sF%V!tZ+U!+d|&p+02WQ1f!t%&!t>$O3S8!+>G$[!sa+RQ1\!si+QO2Q1]p!uT'PO2O4S8O!sY$o!sY,!sz%3S8P!w83Q!u`&S8Q!+R=$p+02Z!t6&!+RC9p+02TO1O2S8R!+RI'!s;+!+RL&S8S!t;$g!uG&!s3$xQ1yp+02Xp!wW0QO5S8!#v&$z!u++!sE-p+02VO5S8U!sJ${p!va0!sE$SO4S8VQ1h!t$33S8WO2S8XO2S8YO2S8ZO2S8[O2S8\O2S8]O2S8^O2g01`Fp!uu'!wm3p+02:!ua$CQ1Dp+02W!%;a-!s7$!#;~%_O2O2p+02Nf1Q!%;B1U!%;B'V!%;B+!%8++UO1O1S8`!s8,V!s8%aO3S8bQ!%;8>!%:E'UO1Q8`!%:$%8`O2!sq,Q8a!s>'a!%:@&CO4S8cQ8b!%9s+!tC&d!#@n$!sR$S8e!sF,!+r#$8f!sF&!t{+!+v`$2S8g!%4Z%!&UL$S8h!sP%!s9$!%4Z4!%070!yU'i!#xTG!t6%!%&Q%8j!t6,b!t65!%t_$S8k!t93l!%5m/a!u:%m!%5m2!%|i'!%$Y1cO1!u45n!%5g5d!%5g58o!%5g;d!s~2!sU$p!%0d%!&1t$S8q!%0d/f!%0d2f!%,;&!ux%!s5%S8r!#Gg-s!%0q%!sC't!%0q5!%py$S8u!ux%8u!wy0S8v!%0q%!sN'w!%0q/!%,a$DQ51!%0q08x!%0q%!%-1%8y!%0q2!%}b%!%0q,8z!%0q%!sA%S8{!%0q2j!s?&!s3%!s_,}!%0q+!sI'~eS90Q8~!vs&!u4&91!vs0h!vs3h!vs'51!vf-92!vf&!uC&93!vf6!u'&94!vf%94!vf195!vf&!sN'6!vf08|!#GB%|!vf197!vf&!uN&98!vf3k!vf499!vf&!sA%S9:!vf3!%gd$S9;!s3$!s_,<!vf,!sI'=eS9>Q9=Q!%414!%uh$S9?O2S9@!uk$!%Vf$O2S9AQ!%4,-7g!v4%7g!sG+B!$&_'!%3b63!$Sk$9CO!%3e&9DQ!%3G033!}l-7f!vQ,E!$'PXQ1!#R6B!#q`$!$%3'6@Q!$rQ9!$t$'!$s&+}!$ws59F!sy'!$ws-!#|a'NO3S9G!#|f&9!$pT&!s\+!s85!sn6[!s/'b!sw&IO3S9J!s|+K!s|4K!s/4F!s8=!tcF!sSQ!t^~!t^~!t^~!t^~!t^9!%$Q-6!%$FB!%%X&65!{F7L!sy'!$34,!s/&R!zM$!zE+M!tK4iQ!%-v:!$2m'!%&A&60!tK7N!tK4W!tT-!tK/O!uy'!sY>^Q!%1K$!sY&P!sY3!s85!sk9!s/%bQ!%4$$!sv+Q!vH=S!tH1R!t6'!v{5WQ!~7-S!tpE!s86!v%5!$yBW!sw,!tU+!t}'!u7+!s\6P!tLE!tp5!yR+!t1,L!sA4!uW4!u&?P!sJ=!wD4!w-5!vPcO!t^<!s8?!w-=!yr+!xxb!w-0!$-%~!$-%~!$-%~!$-%>R!$+?C!$wMDl!$&B~!$&B=i!$&4S7C!#t3+!$%__!$dX&!$^t+<!vv%mQ!$^y'!#qr+I!#pK~!#pK&!#p,$!#D^G7QQ7RQ!$[/&f5!#nZ-f5Q7AO!$X;%DQ1Mf6!%uR,8GQ7X!#I%$f8!$Zv=>O2fCO!#n^,<f?O3S9!tA%CQ8>!#kN+9f<O2S9U!#n&-9!tP,9U!$Zl77\!#iD$8BQ8!tG%!sv$7_!#l<&7a!$Y#%7V!tr1!sN$8E!$ZF-f@O2S9V!#n$&!sH%F!sH'9V!#mQ$!$YN6<!vX%<!$YNn!#T&&!$YTq>!$YT&9W!$YD%!%~/$S9X!s6&!%+t%9Y!$X}%!s6'Z!#Lp/>!#Lp$[!s}-!sU%!su'\!$YT/!sU&]!sH$!s|$p+03;!#me,lfmfqp!&7m%!&,P$;p!&#H&DO!$UM$!#mgx7i!#mC~!#mC]Q!#^^$8dQ8eQ8fQ8gQ8hQ!#]8I8jQ8lQ8mQ8nQ8oQ8pQ8qQ8sQ8tQ8vQ8wQ8xQ8yQ8zQ8{Q8}Q!#W7$91Q92Q93Q95Q96Q97Q98Q99Q9:Q9<Q!#Ss'!#SH$!#S,,!#R_$!#R<Z!$Vf]!%KP'SQ9IO!#E`+^!sP4!$T|'[Q5OO3S9_!sS+`!#>{&`!t-=XQ61O3S9a!s\+b!s\'b!s\4!%Mr'MQ66O3S9c!s\+d!s\3!s/,!tU>!%XD-!u3$e!sw+f!s\'f!t$=!tC>!se4!ur8!vz0g!sY'g!sb=!#J@'r!$W:/9h!tO4h!ts=h!s}@!$Wg,9i!st4!s/+!sA5!v55!td>!w[+!yh46FQ9_O3S9j!tS&!$Lx&9!$\w36DQ!yO-!$M~&!s/?!sr>FQ9eO3S9m!su&!$O/&!s/,!t/Gn!s/F!snY!u14!ugY!snl!v>~!v>~!v>E!zO'!za,!|kX!|J~!#3b'!#38<!#4dj!#6;4!swQ!se5^!#PW~!#PW~!#PW~!#PW?!$UpD!$TlD!$Ss~!$Ss?~!#PWS84!#PWL!$RcC!$S,D!$N&D!$Kkf!$CfE80!#R;2!t^;3!t<`7s!$Kt/!sr+!$E$&S9o!$E/~!$E/2!s+$d!s+$!$Du%!s+$!$DmQ89Q8:Q!$Cd&f7!#S}/7!$'Q$9p!#Qj$]Q8>Q8@!#R=&DQ8DQ7aO!$?e,;!#S=$q!$@B$!$A^/?!$A^$;!s9&f@f!%-o&!$@J,AO2fA!sY+A!$@[$9r!$@Q$Q8C!#S;5!sN%!tu$sf@!sb+@fCO2S9tfAO!$AW/B!sz&u!sR'9tfBO!$AW6=!$BM/?!%/k$!#STo!#SZl!$A`A;Q9]!$A`&9WQ9XQ9YQ9ZQ!#S6/9\Q!#Ro3p+038p+039!#Ry,!#Rw-!#Rr'31p!$BC&4!#S%$!#R3$!$Aj~Jp+02jO!$Aj,jp+02i!$Aj~!$Ajg!}_$!$Ad%O7Q8MQ8NQ8^g01aYS9!#WN$fp!$8Y$!s3$np+02Xf0p!$72$i2h1z!se$hp+026!$;60?O6!sy$OQ8]p+02F!s4$PQ8\Q9vQ1^!&P;%!t&$!%7P$!&LX&!'kI%2S!$OG$9wQ!&Pu0f0O2S9x!&Pp1!s\,3bO2S9yQ!&Mn7!$;2$9z!&Mq-!sa-dO2S9{!&Mt8!sa&|O7S9!$+V%0129!uE'`!uE<!u84!ur&!'m^$7S9~!sW3!u3-!u_$!t>7a!t>1!sk@!ux/!tD&!sQ0!uh-9xO7!t;-8M!sO,!'vx%2R!w_%:0!uM9!vF%:1!wg2!sd,!wg$:!&RW,9zO7S:3!sR8dO2S:4!tn-|O7S:5O2g01b7S:6p!$=|'Q!t`/:1Q:0Q3jf?f9!$=O2S!$=O'T!$=O6!,&`$:7!s8,T!s8%8O3S:9!$=OHSO1Q:7!$=7%:7O2!sq,Q:8!s>'8!$=O&AO4S::Q:9!$=/+!tC&;!#d~$!sR$S:<!#^7%!$;q$!+6m$S:=!sJ%!s9$!$;q4W!$4F/!s+%S:>!$=%M!&Al%:?!t6,`!t6/4u!t+3@!$<t/_!y%%A!$<t2`!$<t9a!$<t5:B!$<t5b!$<t5:C!$<t;b!$<t5:D!$9#%!&B>%:E!$9#/d!$9#2!$?_$O2Q8k!$9#,:F!$9#%!$?~%:G!$9#5!$=~%:H!uk%:H!w_0S:I!$9#%!sN'J!$9#0r!#9[$8r!$9#0:K!$9#%!$>2%:L!$9#2!'0&,!sZ'M!$9#%!$;l%:N!sZ,51p+02h!sR,O!$8r+!$;U%:PeS:QQ:P!#dmG!$9>4!$:E%:R!v#&R!v#&S:SQ!&FB33!&uW$S:T!sT&T!sT+U!$9H@1O!&F+-:V!$9E21!z=932!y=/S:W!$9T\!#S3%!#yL+KQ1@f!{s$X!#yVC!%`;\!#No+!$t\83O6O7S:Y!#KP+!s{Cm!#x$&u!$|g$:Z!#OM&!#J{F!#v{'!%P$&0!-EY$S:[!w}'Mf1!#9M%\!}W0!#Em$Hf0!#Gd'p+03:!$dr2!s;$!w{$+03!&p;$O!%F}$!#D&y!u+&!{4&!u/$]!#Cs~!#Cs_S:^Q!#9T$:;Q!#9:':=Q!#8TI:?Q:@Q:AQ:BQ:CQ:DQ:EQ:FQ:GQ:IQ:JQ:KQ:LQ:MQ:NQ:OQ!~zP!~R%!~&-!}_%!},X!}&7!|xF!$$`EuQ7<!$$U%!%k44!sfE:ZQ6vO3S:_!$%@/!|LC!|C$DQ1Mf0!%YW-DQ1MQ:\Q3jO2!&c+,!|?%f0!{j+5O!%O]$!{j}MQ:]!%y:$:`!tX$!{h~!{haa!#734!%7$$!y4,!#5[D78!xj'!w}:Q44f!%R/$IS:b!}'~!}'~!}'s!vu?:ZQ6mQ!#9D'!{tM!#6q$cQ:c!#=w%!{^'O!%WV$!{Y|:]Q!#88~!#88ag01cMS:dQ1DQ3!'x%%!}^%1MQ:0Q4SQ1Ig01cgS:e!sH$!$g?$!#B-$fO2g01dDS:g!'#]$:hO2!s`&!~C%iO2S:j!{>~!{>~!{>~!{>4!#9+%!#8J'eQ1@Q78g01ddS:k!sC$!&0N$aO2!%~1,!$XS$:l!#m[%78!#9j$:_!|/Q!wz$cQ:fO2Q1I!x2&c!x2&m!|@~!|@7!t]&]!t]-:`!|P~!|PaQ:jeO3O@Q8MQ:3Q:5Q!#Vb0!#W^/!#Vb%;f9Q:^Q:aQ!#8B~!#8B~!#8B~!#8B8!#Jn+!{n%bO2O3S:n!{OO:c!#8[$!#\@$o!#8X~!#8X8!#Iw&!tO%p!{;~!{;c!#8`$c!#8`22!#8`$Q:e!sC$!#8[-qO2Q:hO2Q!#8C$r!#8C~!#8C~!#8C~!#8C=n!#8C'Q!#8>/cO2Q!#8-hoQ!wj$!#6O$!#7{~!#7{=p!tR/!#7{~!#7{br!#7{$!#7r0!#g~/!#7r%:!#7r'!#JNe!xb&eO2S:s!#JYB!#VR$3eO2!#Ja&!#9B~!#9B~!#9B~!#9BFd!#9B$t!#9BWdO2S:u!#9B~!#9BA!tO$v!#9B~!#9Bgh!#9B24Q4SQ3eQ:e!sC$!#9B-wO2Q:gQ3!'lR$!#9G$x!#9G~!#9G~!#9G~!#9G=t!#9G%:s!#9G0h!#9G-:s!#9G]uQ!wo$3e!#9G~!#9GAv!tR/!#9G~!#9GbxeO3O@O4O4!#|z%!$%/%CO6!#|X%!s7&DO6!#{`%!s7&EO6Q8PeQ8MQ8SQ8[!#}h&!%;~&!s3$!%=-,R!%=-&:y!#{i+[!sw$!%=-8!#jy$z!$%e%!%<v,!#}k&Qp+01Ff0O!--|5!#~_$Q!$]s&2U!--|@!sU%S:{!#vg/!$#K$!&>m/!u@$O2!#l5-2RQ:{O2S:|!#l802RO!$c'':|!$c',!t|6V!t|1V!t|B!sU$S:}!t|0V!t|9S!t|2SQ:}O2S:~!t|2S!t|-~!t|+!wq,\p+02T!%Ay?!-qG0!s8+O7!'bg$4I!uX,X!uXB!'Hd$;0Q4J!uI5V!uI2VQ;0O2S;1!uI2V!uI,;1!uI-!t?7!'Hz$;2Q4M!t?5W!t?2WQ;2O2S;3!t?2W!t?-3!t?&!v`,!|]$X!v`@[!v`4[!v`,!u&4\!sT%!xr-\!xr9Z!u62Z!sm0!+R>$2S;4!uE2Z!uE-4!uE+!t%1[!t%2[!t%0^!t%'5!t%2[!t%-5!#l~%!vF'd!u@$!vF@_!vF4_!z$/!tl+]!tl2]!sl0`!tl%!ti2]!ti,!s[%^!s[0!$'\%!u&$g01eG!t/0d!$A6$;!sp$!%VB0!$@|$;7!sM$!t0%!#5u,_!%N_&1C!sw0e!sw$!st6!tb/!%C6%S;8!sY$!s2%9!sn0a!tM$!sn-!sR%a!sR%:!#q3'+01hf!,PH%!sf%!uB%_!tL/_!tL0!$,f%S;;!uQ-!sa%7!sa-!sE%`!v|'CQ;9Q;:!xe,i!tu%!xe?d!xe4d!xe,!uc-g!vS+b!u,/b!ss0e!u,%!sV$!u&-!x6+!vM&c!sh/c!sh0f!sh,!ul%!#NV$mp+02l!sl%!uD?gO1O2S;<!uG0!s;$!sb%;<p+02=!/@&$!%Ne,e!%Ne2e!s}0h!s}%=!w/%p+02a!%Nt4hO!$8K&i!$8K6hO1O1S;>!s8,i!s8%?O3S;@!$8KHhO1Q;>!$83%;>O2!sq,Q;?!s>'?O2S;A!$8N$VO4S;BQ;@!$8N+!tF&!#;u&!sU%D!sF,k!sF%E!sF&!t~+!'fD$2S;F!$7d%!%Dw%;G!sP%p!$F-%!$7d'9;!$6i1;H!#I,0!#IE-!$8j-!$80+!%CC%;I!$801!&Oh$!$0q5!&zf$!tE2J!$80436!$805;K!$80:36!tV%L!#|A/8S;M!v&%3!'{#$S;N!v&+37!$;x339!sL&O!tp3P!$8z$3!'zT$S;Q!$8z-39Q!$8z0!sn&O2Q;O!$8z,;R!$8z$!t5+S!$8z43:!sB&TO2S;UQ1FQ;!$5N&!sm'V!$8}$!sQ+WQ!'\b33!'z\$S;X!#48%X!$920;Y!$92$!sN+Z!$8V+9X!$9$-;[!$9$$!$zj&;\!%K%13=!s?&]!s3$!s_,^!$95'!sI+_eS;`Q;_!vl&!u7'a!vl0;!vl3;!vl+X!vl/b!vl&!u9'c!vl09\!z>%9\!v\2d!v\&!uF'e!v\0;]!vO&]!vO2f!vO&!uA'g!$<[13>!s?$!vY0h!vY&!sA%S;i!vY3!%M[$!s0$!s\,j!vV,!sF%S;keS;lQ;k!$<A/9Z!uX&!'gM&S;m!$<45!'cq%;!'_?%;!'_?&S;o!'[P'A!'XT/;p!$<E8F!}r+!sL$qfB!'Xk$;r!~Y0F!~Y:G!}Y%s!vr,t!#TE=?Q5=Q42!#TE+<Q5@Q4;!$\O$!%O'N!$v,'!'D''AO1S;uO2S;v!$sM&@Q5YO!$v@';w!sc36!$tk,!%E$-;!'O[3!sz+5_!sz1y!sP&!sY+!t4+!s8,!sJ5!sSP!sJ=!tm6^!u?1z!sb4!s8Y!sebz!u#6!%Ry+;{!sW4!s8Y!seb!s8+!xCYw!t^=!swbw!swjx!swi!'N~:;uO1S;|O1S;}O1S;~O2S<0Q5jO3S<1!}j-!'O%<;~O1O2O3S<2!t20;|O2S<!&[{'c!'O+'!yZ&O2S<4!u#35eQ!tE8!t&+!sw+6B!sw75!sw3!t15!sJ5!sSP!sJ>!tLY!sJ5!tLY!sJ6!{{~!{{~!{{~!{{1!x]b!t^5!yV~!yV~!yV~!yV~!yV~!yVK!#;K~!#;KW!#>y~!#>yU!yV~!yVY!v>~!v>X!t^~!t^X!{6~!{6X!t^~!t^W!#@'M@!sJ's!'gS,!#@6,6!t33!t&M5sQ9!'w$3<7!sw6!#Bl/}O!#B}'WQ5L!sc%!#Ce<<0O3!tH4b!sL35~O!'oY-!t^-8!t^4!#Lg4XQ!'x[-<9!w~<!sb5!#Om+FQ!'}60<:!sd3!t#5!sv+!ww,4!uZ4c!%oH2S<;!t%46!s/3!sA,!sS5!v24!tz5!sA>!se67!t^<!~D5!sS5!#3as!ui5!#5A=!sS?!t^k7!t^O!v>~!v>~!v>z!}d6r!#WM/<<!stE!sJ5!~#?@!|~+!t0&=!uS<!tK6!sS4!}66!sJ'!~o5!sS69!tCE!sSP!v=?!#<f~!#<f~!#<f~!#<f,!{_H!|'s!s8?!t^~!t^R!%O2~!%O2~!%O2~!%O24!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$'!&%'~!&%'~!&%'0y!&%'T!'+-L7E!sHDD!sHD:!sHD6!sHD0!vZDz!sHD!',SD!'ve[!'ugD!'u$<!%4Z8>O6!&zS;6Q7yO!'q32!'d|&!s$7!&,;~!%XK+i2i4__p!%Mx$i!#{0M!&,U14!%XV/4f7O2S<!&&h-!%Xl$;O2!0S`$!s7$5f8O2f7!#SM$?!sO&9p!0R%$!sH$6f9!sH,!$}$&7f:O2S<A!&o0%ZQ9T!$$q$f:!&-L2!s<$B!s<%!%7u$=O2Q!&s3%!&+,&CO2!0G0$CfI!$Ap-f>O2S<B!tf&8I!&-Z-!sA$CO2!%SA&!$#H&!sP$J!'b;1A!u|+9r!sk/!&0q'q!$?7-fB!$@,$<D!&0L$!s:$C!$@#$<E!%Ys$!uP&A!&145L!sX,A!'e/&!s}%fEO2S<FfC!w]1D!w]%!sO&<FfDO!%Z}1!vG'!u>$FfA!&/Nt!s+A!&/lg!s+$f!s+$i!%[2-!&lT/3QO1O2S<G!$Dj%S<H!$/d%<G!$,0/!sN&IO3S<JQ!&0m'Q!&0m&<K!$0r%!-bi%!s3%!-Mg&|!s3-<!sy-!s@&!sZ&<G!s3$!sR$!tx$!%\B,Zf[f_f`fdflp!/Ck&Ep!,%N&Jp!&m{&Rp+02WO!$Vs$!$YG^!$Wi$Q!s8-!$YG&!&0M~!&0M`!$@4$;CQ;DQ;EQ;FQ;GQ!$>pI;IQ;JQ;KQ;MQ;NQ;PQ;QQ;RQ;SQ;VQ;WQ;YQ;ZQ;[Q;\Q;^Q!$8s$;aQ;bQ;cQ;dQ;eQ;fQ;gQ;hQ;iQ;jQ!$5g'!$5L$!$4|&;pQ;qQ;rQ!$3d|!#M]$!#W:5@Q5TO!#W/+L!sP<5c!sP1!&H>&!sY+!s8P!t-9\!t--N!sP3!#h@5}!#d?2O!s[<5c!sd'!&^3-MO3S<P!si0!&KV&!srG5bQ!sd2R!sd<!u_,!&^3'M!&0d%!sd+S!sd3!s/,!sA5!t94!u15!vc+!wtb!s8,L!swj!tg+!u3>!uW5!v>~!v>~!v>~!v>~!v>~!v>~!v>~!v>~!v>~!v>+!s8G!v>P!t1P!v>~!v>~!v>~!v>~!v>~!v>~!v>~!v>~!v>~!v>~!v><!#@<-9m!#?~'T!tt3!sN+!#u&'5cQ5`!#@Y,U!tz3!sY6X!$'d%!sY&V!uU4!v3+T!tn7j!s`+W!sW4!si+!s{5U!uC<!#E8+!#DR-!#C2&!+}b1S<X!so'X!tM4U!tVF!sS+!u4+T!u=`!se,T!t^a!se+!vua!v5+!#Gg5!vu+!,17'^!v~5Y!sx4Y!sx3!#G{+!so/\O3S<Z!sp-[!sg3!s8,S!s83!t&BT!tq0\!sm4\!s/F!sS5!t]=!s/?S!sAX!sSG!{8~!{8~!{8~!{8:!y:,pQ!z00]!sb4]!s/FS!sAX!sn~!sn|!vz5!x?PO!sAF!x?GU!t^~!t^`!~o~!~oX!#5?{!#<kG!#7#-!+;U%S<^!|}+!sz'Y!sz<5bQ!sV>!tv,!s8+!z^~!z^~!z^~!z^2!t^~!t^R!$25~!$25~!$25~!$25~!$25~!$25~!$25~!$25~!$25~!$25~!$25~!$25>!+:E4!%^I$f4Q6Q!+;%$O!+:o-KQ1@f5O2!+:P+N!+:P2!$3/C!$2Cxc!$2CT|!$2CK8!$15C85!$1WC}!sHD{!sHD!$15C!+8N[!+7`u;O6!+7]=!sZ9<!$23=}Q6|O!+|@I!&f[,!&c~6!$2Ow!&ch&!$2;MDQ!+l%$Q8!,t4%!$2?'!%01$f1Q!$26%<?Q<@Q1CQ7W!$,c%<A!$/D-7!$/D&NQ1@f;f=O3Q8?Q7[Q!+if%!$,m&@!+ln'f!s<%!+#k,7`!sy%!+#Z$!$-Y0Q1CQ!$1U'7a!sO%!$1K$Q1DQ9qQ8F!$/O'8KQ1Mf@!&e:0!+5l$!+kb&DfA!'8<$!$0T&9s!$/|&9u!&dF&!uC$@!$1-:<D!&ee-fDO2S<_!$1i&!sH%!$0U%DQ<_!$1@$!$0x-LQ1F!&dk$!sj&?!v<$>!$0}}!$0kZ!$0_2<HQ<JQ<K!$/70!$/&3p+03Kp+03LfY!$/0'!$/-'!$/%+!sO$Dp+03Ep+03G!$/-$!$+Z$!$/-x1!&dR'3!'>T'!s3$p+03<!&dR~!&dRs!%Jg2f!%Jg'g!%Jg6fO1O1S<!'r],g!s8%aO3S<!'r]IfO1Q<!'r]&<!'r]+gO1Q<!'r]&<!'r]'TO4S<cQ<!'r],!tC&!'r]&<aO2S<e!$1v%!%J>$!&U'%<!'ra%!s9$!%G:-8|!%G,1<g!%J>S!%KY$<h!%J>22!%>c,!'fy%!t6-i!%J/54!%J/5<j!%J//!'gA+!|W$8S<k!%Iu%5!ua&l!ua+35!%Iu4!%JC%<m!t^3n!%F/%!+us%<o!%F//7!%F/2!sn%O2Q<m!%F/,<p!%F/%!t5'q!%Iu5!%K#%<r!v<%<r!sq&!sj's!%F<%!sN't!%F<0O!|z%;O!%F<0<u!%F<%!%K@%<v!%F<2!%HY%<w!%F?-<x!%F?%!sD'!'r9,;Xp+03;!sR,z!%F5+!%H`%<{eS<|Q<{!$8<G!&[t3!%G]&<!,{?%<!,{?'<~!%Ff5C!sT%=!%V$$Q=0!sT'=1!$8h'!%FU7D!%FU/=2Q!%FN1D!%FN9E!%R%-S=3!$9eXQ1!&QpV!&Za-!#D69!+UGVu!+UG2=4!$Mu+F!#B6I!&[;&:[!#=w%1!#=w0S=!}f&f!#<v4!&[>:L!$E-/OO1O2S=6!&[P3L!x_%7!s2$f^fjO!+{]$!#;&y!#3Q&=!%uE~!%uE`!#8d$<dQ!#8J'<fQ!#7nI<hQ<iQ<jQ<kQ<lQ<nQ<oQ<pQ<qQ<sQ<tQ<uQ<vQ<xQ<yQ<zQ!~JP!}z%!}R-!}/%!|U[!#H^2!&1z3!#R?,2O2f!&24'O4S=8!&eiZ!#LS84O6S=9!+U'^uQ6yO3S=:Q!,FzS!+P=,!#RVC!~<-!#P\P!s_/!v9P5O6S=;!s[R6O6S=<!s[R7O6S==!vQA!v~&9!vQ-!#Q30!scF!&``+!#Q,O!#P[/i2j4__p!,A4$j!{461Cf!$Vb,0f1O2S=>!#P--!13;&=5!#6s%2!#Ml3f6Q1Cf7Q1Cf8!sp&3f4O2S=?!'aF7=?!&bA0!#LV<!#L+/!s+$j!%tD03LO2S=@Q=7!#O\&Q=6!#<;/!04|$3!#=k+!s=-Q!$Uh'O!%|2+=@Q=6!#86'p+02@O!,5P$!#8;|!#L0$!#:%/!11e$2!&d1~!&d1b!&@^f:l!&@SH!&8K'!&@X'!#9w~!#9w~!#9wOQ!&8:^u!#ca0!&7^Ef0f0!#F/%!&7L%L!&7Le!{b?p!#Ti&=!&d0~!&d0bebQ;<Q1EO2g01fIS=AQ1D!s9/iS=B!s6'O2Q!sF&=!s6$Q=B!s1+!#6i%!%yY,i!#EI$C!sF$S=D!~n%!%z+%fQ4!&78+:eQ=C!&A<-!&A9$!-?,&1S=!t0$!s_&=!#]L%f0Q=Dg01gE!tH3j!tH%F!tH&G!tH0g!tH3F!tH2!t;-gQ=F!#GF$H!#Wy2i!#Wy'j!#Wy,;?!#Wj+!2<^$=IO3S=J!#WjH!%{;%;A!si,Q=I!#Wb%=I!#Wb&WO4S=KQ=J!#Wb+!t;&!wK%E!sR$S=M!sF,l!sF%!%wr%!ts,l!%{H%=O!#X0%!',F%=PQ!#Hz&2k!#UM$9@!#U8/=Q!#X$S!,Kj$=R!#X$25!#P=,!%z-/!t6$S!#X$57!#X$5=T!%{1;7O!%|10!sU$U!#X7%!#Un%=V!uh+38!uh%;U!tX1W!#Wz%!#Ui%=X!#Wz/:!#Wz+<wO2Q;T!#Wp,=Y!#Wp%!#Un%=Z!#Wp/!%yk$FQ;X!#Wc0=[!#Wc%!#Uv%=\!#Wc/!%wX$DQ9\!#Wc0=]!#Wc%!%wX%=^!#Wc2!%w:$!#W`-=_!#W`%!%wU%=`!sZ,<}p+03>!sR,a!#W`+!#Vq%=beS=cQ=b!vB&!u#'d!vB0<!vB,9XO2!u7$!s|,e!vB&!u+'f!vB1]!vB&]!vB2g!vB&!u/'h!vB0!#XZ$DQ<}!vB2i!vB&!u7'j!vB3?!vB5k!vB&!%y\%=l!%~B,Zp+03@!sR,m!vB,!'zb%=neS=oQ=n!#ZX5A!sI&p!u[%=p!u[&S=q!#ZX5F!sT&!#^2%=!#^2&S=s!#ZX4!%y6%129S=t!#ZI2G!#ZI9H!#ZI0u!#Prx!#PVE!#>GE!,n$'=v!#N\C!#vH91Q=9O7S=!#x{Dz!#OgY!%'vD!#OL<!#O1<=wQ==!#ND3=v!#w{S!#wQ0!#Ml;Df0!#>-%!%#C&2O2!%&Z$NQ1@f3Q!%%864!#Mp4!#Mk&!%$},5!2Uj$!+0F&!sR'D!se%!#Ml8!#MrM!#KT&O!#KT/R!#:2$xO2S=y!%%n%!#N+$x!{v0R!#N+8R!#N+0R!&K8,LQ1DQ=y!#_V1O!uQ$!tU$=xfXfafmp+02CO!we%!#NH|!uj-C!uj%z!vu$!+so~!+soak1l!zH$kf0O1Q=BQ!#D{%Q:dQ=GQ=HQ!#A<$=LQ=MQ=NQ=OQ=PQ!#@$I=RQ=SQ=TQ=UQ=VQ=WQ=XQ=YQ=ZQ=[Q=\Q=]Q=^Q=_Q=`Q=aQ!#:|$=dQ=eQ=fQ=gQ=hQ=iQ=jQ=kQ=lQ=mQ!#8+'!#7\$!#74,!#6x$!#6FW!#6:E!&^XJ6u!&^X&l!&^X&y!&^P,l!&^P$=:!#MpG!#3D$!~x+!#H1$f0!#H-0f1!#H,1!s4+Q=>!#NP&!}s%f0Q=x!|2&!t6$!#W=}!~j&@!#J'2z!t|<!sW'=zO!#|u~!#|u`Q=HeO3i2l1!#|x$lf0O1i2m1sn200112m00021112k1112li2n2s!#Vv$nO@i2o3AP!&:2$oi2p3AP!,x;$p!/'l$!sj$0!s#$12!s/&i2q2a!sh%qi2r3WHI!sY$ri2s3WLO!s3$s!sf'1!sf4!sF$^i2t4WLEN!s4$t!t<+1!sT;u3WB!ti%u!sS?!tc%v3WNZ!sS$v!#P/%!&b<%BO6Q8SeQ8M!+vn,8Zp+02>Q8MQ8TQ8YQ9v!#O\+TO1!s3$Cg01g_S={!+w?%Y!'f%$SQ1ZO5g01i4S=|!sB'Q!,,;$T!,%F&8RO5O2i2w1b!td$w!t1$!1sS'!t6+!s8'CQ!t6,!tV&U!sr%!t>%S=}Q!t<,!tX%!t4,x1!1Wo$x!&dj7CQ!sc0!tM&U!,'A'v!'g+%O!/WQ&9p!0-O$!vf3!s_%!s7&@O6!tw&!s7&AO6Q8T!&fF$UQ8X!tZ:!+~L'Z!uT+4Q1CQ:y!sA,!&fL%:z!,#&4!s\$W!,%[%O!'e-,!,#L0R!s~+8Q!sc2RQ:{!s~'S=~!s_2V!t%$S>0O2g01jJS>1!sc/!t'+f5p+02K!'lX$=~Q>0Q8QQ!sS+[!t=0f2f0!vC%LO!-'%$vQ!s~6VQ7A!xI%KO7!&ji$!{14U!w#%VQ8W!w#:!$9B%!&k%%!$3'+!w2%2p!&b=&Q:y!sU,!sH%X!&X='!s_2:zO2S>!s@$X!#A0,!sE%T!s~+!s\&!sO%T!#Ci-!yp/Z!uM6V!yq$=!$G3$!s$/!,-/%!v>$X!u2$p+!,->-!,%A1PO9ei2y2W!~k%yi2z2WW!s2$z!#57<!#3y&{2WS!s2${!sR?2!sR$|3AGA!s3$|!tr&!,/],p!,2b/!,4_+!/Cl$!tr$}2C!$A=$}i2~2WK!s2$~!#5mC302LNpB0130!sR=i313PVH!sM$1i323PV8!s3$2!uzD333PV!s3$33!sSE44_H!,FD$34!u1E54_H!-3/$35!sTE64_H!-3l$36!sTE73_H9!sS$7!sSE83_H!v/%8!#:T'!sS<93_H!}k$39!sSE:3_H6!sS$:!tUE;3_H5!sS$;!sSE<3_H4!sS$<!sSE=3_H3!sS$=!sSE>3_H!x2%>!sSE?3_H!x1%?!v+E@3_H!x0%@!sSEA2_!zp%A!tT?!#B-$013Ai3B2WP!s2$B!t+EC2WE!sR$C!uZED3S!#@p$3D!sSEE3S!#A8$3E!tTEF2S!z6%F!uZCi3G2IV!sR$Gi3H3APt!s3$H!s_+!}K<I3WRb!sS$I!sSEJ3BLK!sS$J!sSEK2RG!sR$K!sREL2W!#4V$L!sREM3ARR!sS$M!w7EN2SC!sR$N!sREO2GZ!sR$O!sREP2ZS!sR$P!x6=i3Q3IV!|;%Qi3R3RG!s3%Ri3S3EHD!s3$Si3T3EWB!s3$Ti3U3ES!s3%Ui3V3E!v7&Vi3W3E!#8T$3Wi3X3E!#8U$3Xi3Y3E!#86%Yi3Z3SC!t6%Zi3[2A!{0%[i3\2A!vV%\i3]2K!|z%]i3^2A!s2%^i3_2WM!s2$_i3`2A!x/%`i3a3SA!yj%ai3b1k!s1$!#F+$9i3c1h!s7$ci3d1W!s1$di3e1!vA%ei3f2s!ta%!#\>$m!s+$hi3g2pv!s>$gi3h2HA!s2$hi3i1L!s1$ii3j2m'!s2$ji3k1!s`$3ko").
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
