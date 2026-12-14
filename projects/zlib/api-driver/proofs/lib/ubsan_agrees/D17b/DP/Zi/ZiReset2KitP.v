(*         (Part D, ZI_RESET2_P,           ): the PLAIN-build twins of the U lemmas ZI_RESET2 uses, over DPImg / AddrP /
   ZRepP / ZiRepP / IS6P / ZRepLawsP (                  whole-token renames, nothing else):
   - pc-inflate's reset kit (DU/Zi/ZiResetU*, their envz8 kit section): is6_dmax, rw_cells_split8 / join44, fupdW /
     fields_fupdW / is6_fupdW / fupdW_go, zsrep_upd, srep_inf_at_updW (names + P);
   -        's DU/Zi/ZiSetdictRep: is6_arrays_agree, win_agree, srep_inf_at_agree (names + P);
   - hand-written (the block below): ZiUpdU.cell_rw_C4 / C8 / cell_eqm32, ZiCopyWalkULem.rw_cells_cons2 /
     rpres_of_munch', ZiEndWalkUProof.zs4_cells_split / strm_mode_split (names + P).
   Re-point to the owners' P twins when they exist. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP ZRepP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiEndWalkU.   (* zs4_cells: an image-free cell list *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiReset2KitP () := KReplay.lz_vm "##ZEI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface5zstrm!t?/!ta24list00C9!tAU3Lib5Frame3ivlC!u'V4D17b2DP5ZRepP5zsrep!tx25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!xJ>Z01!s`>t!sB<3pow!s}@2!vTa7outside!uh82eq!w\]3Mem2wa!t#9or!vh>3add!{JG1!ti[4Step8rw_cells!yK`DPImg5psegsK!{EA2I!wo[Cells4cell00K!skf1C!#4U?7Z_to_bvC!~`m;zs_total_in!vEB1!tEn<!tE+out!{H:x00!#3<fmsgP!u0n6zs_msgK!#7kB1!x~g2!w9rdata_type!s~n8zs_adler!#3<<opp!sC<6modulo!sF=of_natC!vl`:cells_size!yi_9ZRepLawsP>!#4Q&!sH%!u434Znat5Nat2Z9is_nonneg!uY<>pow_po!sN'!{u84True!#7@=:pow!t6'4!sJ&9micromega9SatDivModCZ_mod!sP&!tgC7div_modC!#<c7no!#;c=mul!sC=div!sC<=mod!v'$bound!sMAneg!sM25!ue$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!wE=!#:u[9LiaTuning9zify_doneK!#=n:1!#Bl;:comparison!xy>7!sL%eI!xv5:ZM!s1';!s\%!u;$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!#6K;3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@1I!sD?!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#IE<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!z6F3Op203K!usA1!smI5!t_E3!#>BC2!skE7!sIE!u$J1!y'<8B!w,&!sH6!|8-CZ!sT$Checker_sou!y`?bool!#S:-!sF81!t@A=!t@0!sR6!|P&4find!#6-73and!t48;ZifyClasses7rew_iff!sMB9and_morph!#;678iff_refl!smB5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`EappI!#6D?!#4PF6!sJF3!#:u9x!~AG6".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ZRepP ZiRepP.   (* zsrep; srep_inf_at and its parts, unqualified *)
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** ** hand-written twins (ZiUpdU, ZiCopyWalkULem, ZiEndWalkUProof) *)
Lemma wr_at_subP : forall (m : mem) A n A' n', wr_at psegs m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' -> wr_at psegs m A' n'.
Proof.
  intros m A n A' n' (H0 & H1 & H) L1 L2 L3. split; [lia|]. split; [lia|]. intros j Hj.
  replace (A' + j) with (A + (A' - A + j)) by lia. apply H. lia.
Qed.
Lemma cell_rw_C8P : forall (m : mem) a v A n, MemRel.cell psegs m a 8 v -> wr_at psegs m A n -> A <= a -> a + 8 <= A + n ->
  rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C8 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subP; [exact W| lia| lia| lia].
Qed.
Lemma cell_rw_C4P : forall (m : mem) a v A n, MemRel.cell psegs m a 4 v -> wr_at psegs m A n -> A <= a -> a + 4 <= A + n ->
  rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subP; [exact W| lia| lia| lia].
Qed.
Lemma cell_eqm32P : forall (m : mem) a v v', MemRel.cell psegs m a 4 v -> v mod 2^32 = v' mod 2^32 -> MemRel.cell psegs m a 4 v'.
Proof.
  intros m a v v' C E. unfold MemRel.cell in *. rewrite C. f_equal.
  rewrite <- (Z_to_le_bytes_mod 4 v 32) by (cbn; lia). rewrite <- (Z_to_le_bytes_mod 4 v' 32) by (cbn; lia).
  rewrite E. reflexivity.
Qed.
Lemma rw_cells_cons2P : forall m A c1 c2 cs,
  rw_cells psegs m A (c1 :: c2 :: cs) <-> rw_cells psegs m A [c1] /\ rw_cells psegs m (A + Z.of_nat (csize c1)) (c2 :: cs).
Proof.
  intros. change (c1 :: c2 :: cs) with ([c1] ++ (c2 :: cs)). rewrite rw_cells_app. cbn [cells_size].
  rewrite Nat.add_0_r. reflexivity.
Qed.
Lemma rpres_of_munch'P : forall LB SP (X : Z -> Prop) W (m m' : mem),
  munch W m m' -> wmono psegs m m' ->
  (forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> ~ X a -> outside W a) -> rpres LB SP X m m'.
Proof.
  intros LB SP X W m m' MU WM H a Ha HC HX. split.
  - apply MU. rewrite wa_unsigned by lia. apply H; assumption.
  - intros W0. apply WM. exact W0.
Qed.
Lemma zs4_cells_splitP : forall m pv state za zf opq,
  rw_cells psegs m (pv + 56) (ZiEndWalkU.zs4_cells state za zf opq) <->
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 state)] /\ rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)]
  /\ rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] /\ rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)].
Proof.
  intros. unfold ZiEndWalkU.zs4_cells. rewrite !rw_cells_cons2P. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
  replace (pv + 56 + 8) with (pv + 64) by lia. replace (pv + 64 + 8) with (pv + 72) by lia.
  replace (pv + 72 + 8) with (pv + 80) by lia. reflexivity.
Qed.
Lemma strm_mode_splitP : forall m S strm mode,
  rw_cells psegs m S [C8 (Z_to_bv 64 strm); C4 (Z_to_bv 64 mode)] <->
  rw_cells psegs m S [C8 (Z_to_bv 64 strm)] /\ rw_cells psegs m (S + 8) [C4 (Z_to_bv 64 mode)].
Proof. intros. rewrite rw_cells_cons2P. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]. reflexivity. Qed.

(** ** ported chunks *)

(** IS6 has no read lemma for dmax (+28): the scalar list's seventh field *)
Lemma is6_dmaxP : forall mem S p s, IS6P.is6_scalars mem S p s -> MemRel.cell psegs mem (S + 32) 4 (is_dmax s).
Proof.
  intros mem S p s H. unfold IS6P.is6_scalars, IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals in H.
  cbn [MemRel.fields] in H. destruct H as (_ & _ & _ & _ & _ & _ & C & _). exact C.
Qed.

(** ** two adjacent 4-byte fields as one 8-byte cell (the code stores mode / last, flags / dmax, sane / back with one sd) *)
Lemma le_bytes_addP : forall n k z, Z_to_le_bytes (n + k) z = Z_to_le_bytes n z ++ Z_to_le_bytes k (Z.shiftr z (8 * Z.of_nat n)).
Proof.
  induction n as [|n IH]; intros k z.
  - cbn [Nat.add app Z.of_nat Z.mul]. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Nat.add Z_to_le_bytes app]. f_equal. rewrite IH. f_equal. f_equal.
    rewrite Z.shiftr_shiftr by lia. f_equal. lia.
Qed.

Lemma le8_splitP : forall v, Z_to_le_bytes 8 v = Z_to_le_bytes 4 v ++ Z_to_le_bytes 4 (v / 2^32).
Proof.
  intros v. change 8%nat with (4 + 4)%nat. rewrite le_bytes_addP. change (8 * Z.of_nat 4) with 32.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma rw_cells_split8P : forall (m : mem) A v, rw_cells psegs m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegs m A [C4 (Z_to_bv 64 v); C4 (Z_to_bv 64 (v / 2^32))].
Proof.
  intros m A v H. eapply rw_cells_recast; [exact H| cbn; repeat split; reflexivity| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv, !CellBridge.le4_Z_to_bv. symmetry. apply le8_splitP.
Qed.

Lemma rw_cells_join44P : forall (m : mem) A a b, rw_cells psegs m A [C4 (Z_to_bv 64 a); C4 (Z_to_bv 64 b)] ->
  rw_cells psegs m A [C8 (Z_to_bv 64 (a mod 2^32 + 2^32 * (b mod 2^32)))].
Proof.
  intros m A a b H. eapply rw_cells_recast; [exact H| cbn; repeat split; reflexivity| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv, !CellBridge.le4_Z_to_bv, le8_splitP.
  pose proof (Z.mod_pos_bound a (2^32) ltac:(lia)). pose proof (Z.mod_pos_bound b (2^32) ltac:(lia)).
  f_equal.
  - rewrite <- (Z_to_le_bytes_mod 4 (a mod 2^32 + 2^32 * (b mod 2^32)) 32) by (cbn; lia).
    rewrite <- (Z_to_le_bytes_mod 4 a 32) by (cbn; lia). f_equal.
    rewrite (Z.mul_comm (2^32)), Z.mod_add by lia. apply Z.mod_mod. lia.
  - rewrite <- (Z_to_le_bytes_mod 4 b 32) by (cbn; lia). f_equal.
    rewrite (Z.mul_comm (2^32)), Z.div_add by lia. rewrite Z.div_small by lia. lia.
Qed.

(** ** the scalar list after writes to a list of ranges Wr (ZiUpdU.fupd with a write list; plain twin) *)
Fixpoint fupdWP (Wr : list (Z * Z)) (m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: t, v' :: t' =>
      ((v' = v /\ disjoint_from Wr (A + o) (Z.of_nat w)) \/ MemRel.cell psegs m' (A + o) w v') /\ fupdWP Wr m' A L' t t'
  | _, _, _ => False
  end.

Lemma fields_fupdWP : forall (m m' : mem) Wr A L vs vs' size,
  MemRel.fields psegs m A L vs -> MemRel.layout_within L size = true ->
  (forall x, 0 <= x < 2^64 -> outside Wr x -> m' (wa x) = m (wa x)) ->
  fupdWP Wr m' A L vs vs' -> 0 <= A -> A + size <= 2^64 -> MemRel.fields psegs m' A L vs'.
Proof.
  intros m m' Wr A L. induction L as [|[o w] L IH]; intros vs vs' size HF HL AG HU A0 A1.
  - destruct vs; [|destruct HF]. destruct vs'; [exact I| destruct HU].
  - destruct vs as [|v vs]; [destruct HF|]. destruct vs' as [|v' vs']; [destruct HU|].
    destruct HF as [C HF]. destruct HU as [HU1 HU].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs vs' size HF HL' AG HU A0 A1)].
    destruct HU1 as [[-> D] | C']; [| exact C'].
    apply (ZRepLawsP.cell_agree m m' _ w _ C); [intros x Hx; apply AG; [lia| eapply disjoint_outside; [exact D| exact Hx]]| lia | lia].
Qed.

Lemma is6_fupdWP : forall (m m' : mem) Wr S p s s',
  IS6P.is6_scalars m S p s -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> outside Wr x -> m' (wa x) = m (wa x)) ->
  fupdWP Wr m' S IS6P.is6_layout (IS6P.is6_vals s p S) (IS6P.is6_vals s' p S) ->
  IS6P.is6_scalars m' S p s'.
Proof.
  intros m m' Wr S p s s' SC S0 S1 AG HU. unfold IS6P.is6_scalars in *.
  unfold IS_SIZE, ISLayout.isl_SIZE in S1.
  exact (fields_fupdWP m m' Wr S _ _ _ 7176 SC IS6P.is6_layout_within AG HU S0 S1).
Qed.

(** discharge a computed fupdWP: unchanged fields by disjointness, written ones by the given cells *)
Ltac fupdWP_go Cs :=
  repeat match goal with
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ \/ _ =>
      first [left; split; [reflexivity| cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ];
                            repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia]
            | right; Cs]
  end.

(** ** the z_stream after writes to its counters (total_in / total_out / msg / data_type / adler), the rest untouched.
    zlib 1.4: the reset also stores data_type (pv + 88), so its cell is a premise at m' like the other four. *)
Lemma zsrep_updP : forall (m m' : mem) pv S z z'' Wr,
  zsrep m pv S z ->
  (forall x, 0 <= x < 2^64 -> outside Wr x -> m' (wa x) = m (wa x)) ->
  (forall x, pv <= x < pv + 16 \/ pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 88 \/ pv + 104 <= x < pv + 112 -> outside Wr x) ->
  rw_cells psegs m' (pv + 16) [C8 (Z_to_bv 64 (zs_total_in z''))] ->
  rw_cells psegs m' (pv + 40) [C8 (Z_to_bv 64 (zs_total_out z''))] ->
  (exists ma, ZRepP.zmsgP (zs_msg z'') = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]) ->
  rw_cells psegs m' (pv + 88) [C4 (Z_to_bv 64 (zs_data_type z''))] ->
  rw_cells psegs m' (pv + 96) [C8 (Z_to_bv 64 (zs_adler z''))] ->
  0 <= zs_total_in z'' < 2^64 -> 0 <= zs_total_out z'' < 2^64 -> 0 <= zs_adler z'' < 2^64 ->
  -2^31 <= zs_data_type z'' < 2^31 ->
  zsrep m' pv S z''.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiReset2KitP ()) [] "#-Qlp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<!sa%=pB1!t@$>Q1>g002]S1?Q1?g003;S1@Q1@g004NS1Ag004nO1g0060S1Bf6f4f3f2O4!sU%78S1Cg007SS1Dg007oS1Ef0O2S1Fg008MS1Gf0g008iS1Hg009FS1I!uE$!u=&JQ1IQ!u/%KO2S1LO2S1MO2g009dS1Nf3f1!s4$:jS1OQ1=f9g00;DS1Pf2O1O1f:Q!s1'O3!uO%!s+%i201xpB1120!t{%<CS1QQ1CQ1Df7!ts%RQ!tn&<]S1Sf7!t[$!vn$TO2S1UO2O2Q!s['Q!sH+!wW,=:S1V!uC+W!s,%XO1S1YO2f0O2!t/$!s`4Q1V!u{/ZO1S1[!s2%\O1S1]O2!tIA!sg$!tG,^!uu$1S1_O1S1`!tIDZ!sV%!sZ%a!t;'!t8=W!sV/b!t,;!tK$cO1S1d!sy%!t#'Nf4f1O2!wd+120g00=_S1eg00>eS1ff8Q1Ug00?mS1gg00@MS1hg00ARS1ig00BWS1jQ19g00C=S1kf4O1O2!zX$DTS1lQ1hO1O3O4Q1eQ1ff9Q1Sf8Q1]O2Q1gQ1hQ1iQ!sh'E4S1mf5!sh%Q!sc-g00FLS1nQ!{v$!v0$OQ1;Q1?!t8$FfS1og00GnS1pf7O1!s<$I@Q1?!yf%qO3!tN&;Q1Sf:!v8'!y$$rO1S1s!t^4f0!tT1S1tO4O2i212mapB0121O2!s|2a!sl'g00IbS1u!uQ+JgS1v!ti$!uQ2!sh&<Q1Sf;!tf'r!x@%w!vC7L?S1xf8!sp7!y?%EQ1kf9O!tl$G!s2&Q1L!yb/EQ1mf:!sI+!s2$!sI5xf;!sI+!s2$!sI0g00MSQ1HQ!#32%!{_%!{X$S1yO1S1zO2S1{O1S1|Q1vf<!ss+!s2$Q1{!ss+!uy$BQ1Sf@Q1`!wQ5?!ub8!s\0K!s\4!|<-V!}Q-!s/+VQ1c!|N,!s$0!xg2}!t?7!}A24O1S1~!}D+20!t^?!#3u1!s5/_!ta:!tc321!tc=\!tQ%2!tQ6E!sm3!vk8T!s`6kf>!z2:!sa0!~75Q1m!saI!|L+Q!|G'Q1v!saI!|85Q1x!sa<!#3N7Q1oQ1pf?O1O1Q!#38,CQ1SfAQ!#3$$!~a$!~[,!sr%:!s%$!s/G!u,'GQ1SfE!wT$!u,+f4!w_14!u^/!sW'I!#>p$25!vI-f3!s_16!s_7Y!t8/!xq27!t8:7O1S28!t8/1!s_19!#4m'!s\'b!t5/0!sT1:O4!#9q&i222rs!vf$!s4$32ao!s4$3O2i242n!s4%4O2i252ai!s4$5O2i262n!s4%6!wF&!#5J,>!#5J,>O!#4\/!#5M,!sL,m!sL<x!sL-x!sL9|!zZ+!#5%%!sL$!#5%+GQ1Ef@!s3&O!#@x$N0S2;f@Q!x,%EO3!#=o%@!#6E%25O2S2<O2!t=&!s$?Q1BfBfAf@f>O4f;!wN&!su$B!#6B7A!|T=EQ1SfC!#6B%}!s@620O2Q!#3x0!s@'2O2Q2!st8!#3K8A!~,?!sa'!#3K8!saH!#3K8!saH!#3K8A!#3KUB!#3K2FQ1SfD!#3KpJQ1SfH!#3K$!#340!s@&!y}$!~m1!sZ'YO2Q!~V1!sZ'8O2Q!~7-!sW'bO2Q!}x/!}r'!}l'!}f'!}`'!}Z;A!}Z-A!}Z<!sL,m!sL<x!sL-x!sL9|!xi+!}Z&A!}Z6CO!}Z,Q2;fC!}U4CQ!}JLC!x^2!|`5!s@&!|`6!s@'!|`5!st'!|`9B!{B?!sa'!|`9!saH!|`9!saH!|`9B!|`VC!|`3!#9h&!|`oKQ1SfI!|`7!s@&!|`6!sZ'!|`5!sZ'!|`2!sW'!|`kB!|`-B!|`<!sL,m!sL<x!sL-x!sL9|!xi+!|`&B!|`6DO!|`1D!|`4D!|`IQ1BfFfEfDfBO4f0!v_&HQ1SfF!|j7IQ1SfG!|j7!s@'!|j5!s@&!|j:E!{L?!sa'!|j9!saH!|j9!saH!|j9E!|jVF!|j3!#8C&!|joNQ1SfL!|j7!s@&!|j6!sZ'!|j5!sZ'!|j2!sW'!|jkE!|j-E!|j<!sL,m!sL<x!sL-x!sL9|!xi+!|j&E!|j6GO!|j1G!|j4G!|jKC!x\1!|D6!s@'!|D5!y8'!|D9F!z~?!sa'!|D9!saH!|D9!saH!|D9F!|DVG!|D3!#8#&!|DoOQ1SfM!|D7!s@&!|D6!sZ'!|D5!sZ'!|D2!sW'!|DkF!|D-F!|D<!sL,m!sL<x!sL-x!sL9|!xi+!|D&F!|D6HO!|D1H!|D4H!|DGQ1BfJfIfHfF!#:-,LQ1SfJ!|N7MQ1SfK!|N7!s@&!|N:I!{0?!sa'!|N9!saH!|N9!saH!|N9I!|NVJ!|N3!#7c&!|NoRQ1SfP!|N7!s@&!|N6!sZ'!|N5!sZ'!|N2!sW'!|NkI!|N-I!|N<!sL,m!sL<x!sL-x!sL9|!xi+!|N&I!|N6KO!|N1K!|N4K!|NIC!xZ1!|$6!xt'!|$9J!zb?!sa'!|$9!saH!|$9!saH!|$9J!|$VK!|$3!#7G&!|$oSQ1SfQ!|$7!s@&!|$6!sZ'!|$5!sZ'!|$2!sW'!|$kJ!|$-J!|$<!sL,m!sL<x!sL-x!sL9|!xi+!|$&J!|$6LO!|$1L!|$4L!|$EQ1BfNfMfLfJ!#9N,PQ1SfN!|27QQ1SfO!|2;M!zl?!sa'!|29!saH!|29!saH!|29M!|2VN!|23!#7'&!|2oVQ1SfT!|27!s@&!|26!sZ'!|25!sZ'!|22!sW'!|2kM!|2-M!|2<!sL,m!sL<x!sL-x!sL9|!xi+!|2&M!|26OO!|21O!|24O!|2GC!xX2!{d9N!zF?!sa'!{d9!saH!{d9!saH!{d9N!{dVO!{d3!#6g&!{doWQ1SfU!{d7!s@&!{d6!sZ'!{d5!sZ'!{d2!sW'!{dkN!{d-N!{d<!sL,m!sL<x!sL-x!sL9|!xi+!{d&N!{d6PO!{d1P!{d4P!{dCQ1BfRfQfPfN!#8n,TQ1SfR!{n;P!zP?UQ1SfS!{n;Q!saG!{n9!saH!{n9Q!{nVR!{n3!#6K&!{noZQ1SfX!{n7!s@&!{n6!sZ'!{n5!sZ'!{n2!sW'!{nkQ!{n-Q!{n<!sL,m!sL<x!sL-x!sL9|!xi+!{n&Q!{n6SO!{n1S!{n4S!{nE!#<:1!{#:R!zD?!sa'!{#9!saH!{#9R!{#VS!{#3!#5f&!{#o[Q1SfY!{#7!s@&!{#6!sZ'!{#5!sZ'!{#2!sW'!{#kR!{#-R!{#<!sL,m!sL<x!sL-x!sL9|!xi+!{#&R!{#6TO!{#1T!{#4T!{#AQ1BfVfUfTfR!#7m,XQ1SfV!{1;T!zN?YQ1SfW!{1;U!saG!{19U!{1VV!{13!#5%&!{1o^Q1Sf\!{17!s@&!{16!sZ'!{15!sZ'!{12!sW'!{1kU!{1-U!{1<!sL,m!sL<x!sL-x!sL9|!xi+!{1&U!{16WO!{11W!{14W!{1C!#;02!zB9V!zB?!sa'!zB9V!zBVW!zB3!#4D&!zBo_Q1Sf]!zB7!s@&!zB6!sZ'!zB5!sZ'!zB2!sW'!zBkV!zB-V!zB<!sL,m!sL<x!sL-x!sL9|!xi+!zB&V!zB6XO!zB1X!zB4X!zB?Q1BfZfYfXfV!#6K,\Q1SfZ!zL;X!zL?]Q1Sf[!zL;Y!zLVZ!zL3!#3_&!zLobQ1Sf`!zL7!s@&!zL6!sZ'!zL5!sZ'!zL2!sW'!zLkY!zL-Y!zL<!sL,m!sL<x!sL-x!sL9!zL$!sL,!s2$!zL4[O!zL1[!zL4[!zLA!#9d2!y]9Z!y]V[!y]3!~z'!y]ocQ1Sfa!y]7!s@&!y]6!sZ'!y]5!sZ'!y]2!sW'!y]kZ!y]-Z!y]<!sL,m!sL<x!sL-x!sL9!y]$!sL,!s2$!y]4\!y]2\!y]4\!y]=Q1Bf^f]f\fZ!#5%,`Q1Sf^!yg;\!ygV^!yg3!~='!ygofQ1Sfd!yg7!s@&!yg6!sZ'!yg5!sZ'!yg2!sW'!ygk]!yg-]!yg<!sL,m!sL<x!sL-x!sL9!yg$!sL,!s2$!yg4_!yg2_!yg4_!yg?!xxB_!xx3!}X'!xxogQ1Sfe!xx7!s@&!xx6!sZ'!xx5!sZ'!xx2!sW'!xxk^!xx-^!xx<!sL,m!sL<x!sL-x!sL9!xx$!sL,!s2$!xx4`!xx2`!xx4`!xx;Q1Bfbfaf`f^!#3_$!y&?a!y&3eQ1Sfc!y&qjQ1Sfh!y&7!s@&!y&6!sZ'!y&5!sZ'!y&2!sW'!y&ka!y&-a!y&<!sL,m!sL<x!sL-x!sL9!y&$!sL,!s2$!y&4c!y&2c!y&4c!y&=!x&[kQ1Sfi!x&7!s@&!x&6!sZ'!x&5!sZ'!x&2!sW'!x&kb!x&-b!x&<!sL,m!sL<x!sL-x!sL9!x&$!sL,!s2$!x&4d!x&2d!x&4d!x&9Q1Bfffefdfb!~++!x4UmQ1Sfk!x47!s@&!x46!sZ'!x45!sZ'!x42!sW'!x4]!uRXnQ1Sfl!uR7!s@&!uR6!sZ'!uR5!sZ'!uR2!sW'!uRY!yj1kff!z^-f!z^<!sL,m!sL<x!sL-x!sL9!z^$!sL,!s2$!z^4h!z^2h!z^4h!z^=jfifhffO4!$~Z$f0!x2TpQ1Sfn!x27!s@&!x26!sZ'!x25!sZ'!x22!sW'!x2S!uAQqQ1Sfo!uA%!#I8&f5O!#I',S2=!t|/!sW&!uX6!sq'!uX5!sZ'!uX2!sW'!uXQ!yh1kfj!z\-j!z\<!sL,m!sL<x!sL-x!sL9!z\$!sL,!s2$!z\4l!z\2l!z\4l!z\=nfmflfj!z\M!w''sQ1Sfq!x827O!#\@9!sT&!x56!sn'!x55!sZ'!x52!sW'!x5K!uDHtQ1Sfr!uD28!zV1>!tk/!sW&!w0%!#_D%!$ym2?!sW6!u^6!sq'!u^2!sW'!u^I!yq1kfn!ze-n!ze<!sL,m!sL<x!sL-x!sL9!ze$!sL,!s2$!ze4p!ze2p!ze4p!ze=rfqfpfn!zeD!vr'vQ1Sft!x>2:!z\;!sT&!x;16!sTB!x86!sn'!x82!sW'!x8C!uG?wQ1Sfu!uG2;!tq;!sT&!uG17!sTB!uG$!t&+3!t&C!u[2!sk'!u[A!yq1kfr!ze-r!ze<!sL,m!sL<x!sL-x!sL9!ze$!sL,!s2$!ze4tO!ze1t!ze4t!ze=vfuftfr!ze;!va'yQ1Sfw!x;2=!#3C0@!w:/!sW&!x>19!sW1A!sW6!zb%=!sq7!x,2!sW'!x,;!u<6zQ1Sfx!u<2>!yM;!sT&!u91:!sTB!zQ16!t&C8!t&/!#aA3!t#0!u^9!yi1kfv!z]-v!z]<!sL,m!sL<x!sL-x!sL9!z]$!sL,!s2$!z]4xO!z]1x!z]4x!z]=zfyfxfv!z]2!vd'|Q1Sfz!x>2@!y{1B!w=/!sW&!xA1<!sW1C!sW6!zT%>!sq7!zT$?!wt+!sW'!wt3!s_,}Q1Sf{!u'2A!tR1D!t8/!sW&!u'1!}22E!sW6!zI1!}22F!t07!zL05!zL8!t&'b!t&/1!sQ1!uh-!zX-z!zX-z!zX<!sL,m!sL<x!sL-x!sL9!zX$!sL,!s2$!zX4|O!zX1|!zX4|!zX=~f}f|fz!zX/eQ1fp+01@Q1Sf}!xP2C!wF1G!wF-p+01AQ1Sf~!xS2!{12H!sZ9!xV1!{42I!t6:!xY08!xY7!t0/!{4$4!xH0!sI'BQ1S!uk%!u21!{82J!tV2!s],!|j%@!sF<!|p%A!te/!sc-b!#8}%!z07~!z0-~!z0<!sL,m!sL<x!sL-x!sL9!z0$!sL,!s2$!z03!vq$O!z30!w+%!z62!s;&!z9:p+01C!u}$!sN$f~!zB7!sm'B!w]2!zE2K!w=2E!s]&C!w]&B!sF<!w]%C!w]/!sc-b!#6-%!yE4F!sJ&D!t/&D!t/2!sF,!t/%E!t//!sc-!t/$FO4!xd4!tO$!xg,!s5&!xj9!sR1m!sR?x!sR1x!sR<|Q1v!sR1!s5'!x|7E!x|5E!x|7E!x|@G!v;$!sN$!t:%!y#6H!sp&F!w?&!#4/2I!sF&G!w?&H!w?/!sC,!w?%I!w?+!sH'J!sH&!%>C&J!se/!sC,!se%!~K'!w|1G!w|1G!w|?G!w|1G!w|?G!w|1G!w|?G!w|1G!w|9I!w|5I!w|7I!w|@K!v9$!sN$!t:%!w|6L!sp&J!vu&K!vu/M!sC&K!vu&B!vu8J!vu1J!vu?J!vu1J!vu?J!vu1J!vu?J!vu1J!vu9L!vu5L!vu7!$js9!ur6K!ur1K!ur?K!ur1K!ur?K!ur1K!ur?K!ur1K!ur9M!ur5M!ur7M!ur7!yg&Op+01N!sL$!t8%4f0!v03M!v01M!v0?N!v01N!v0?N!v01N!v0?N!v01N!v09P!v05P!v07!$_#7!uD6O!uD1O!uD?O!uD1O!uD?O!uD1O!uD9Q!uD5Q!uD7Q!uD5!xL&!sE$R!sJ$!t6%!xL1!uK$Q!uZ1Q!uZ?R!uZ1R!uZ?R!uZ1R!uZ9T!uZ5T!uZ7!$S05!tn6S!tn1S!tn?S!tn1S!tn9U!tn5U!tn7U!tn3!wH&Wp+01V!sH$!t4%!wH1!tu$U!u+1U!u+?V!u+1V!u+9X!u+5X!u+7!$GW3!t@6W!t@1W!t@9Y!t@5Y!t@7Y!t@1!vD&[p+01Z!sF$!t2%!vD-!tV'Y!tV1Y!tV9\!tV5\!tV7!$<D1!sj0]!sj5]!sj7]!sj/!u@&_p+01^!sD$!uO$!u@%!t$'_!t$5`!t$7!$1O/!sX3a!sX7a!sX,!tX&cp+01b!sB$!tI%!tX$!sn-c!sn7!$#i,Q!$2Q%AQ1hO1!#?%+jf2f0O4S2L!su%g00NPS2Mg00O0S2Nf1O1O1f2O3S2O!{O%f4O2S2P!t5%f5f4!t1&S2QQ!$3\%R!%y=+f6!w['N!t>%!%y%1S2Rg00P9p+01op+01nf7f5f4!sq'Df8!%z6/8Q2MQ2Nf6O!%o<$2O2p+01if1g00QNQ2N!%wi$S2S!}N&!sV%!s;$O2S2Tg00R3S2U!%db+V!xC%Q1JO2S2W!s^'!sB$X!sB&2<!u-'S2Y!s/'Z!~Y'!s_$[g00R[S2\g00S7S2]!t0%f1O3pB0000i272H!%xL$7S2^Q2[Q2\!t<'<O2S2_!v9-7S2`Q!tu%1KO2S2aQ!tj+!%Qu$!u'%L!tg,b!s/'c!t&&!tR%1K!tR,!tL'd!tL0!x-%e!tL1f!tL'zO2S2g!tL-z!tL,{!tL,h!s/'i!tL1z!tL5j!tL1{O2S2k!tL1lg00S[S2mp+026!wT&n!sX%!s9$O2Q2X!v\';p+028!sL&o!yy-!t_$pg00TLS2qp+027!sL&rg00Tm!|T'5!|J$S2sO1S2t!s<%!sz%1Sg00UFS2uQ25g00UcS2v!t=,O2Q2oO2!&,}&S2wg00V@S2x!ta/y!y]'!s4$z!#5f&!u0'9!s?&{!vw%2!#`|$!vy,|g00VgS2}!sS/~!sQ$!u/$2S3!#6b$!s7$!sz%:!sM%31O2Q1DQ31!sO$!sz+32g00WNS33!sS/4Q2s!v1'!u[$;!#3_+!s_'5g00X4S36!sF,S37!s_-!tM$<!s?$!s0$!sa,8g00XZS39g00Y6S3:!sP,S3;eS3<Q3;f4g00ZBS3=g00Z\S3>g00[BS3?!v`'O2Q2zeO1S3@!vh3=!ss&A!vh%3!#YR$O2S3Bf1!zS$[f:f0f1O2i281!}D%8S3C!zP$k!z<$8S3Df;Q3=Q3>Q!tD%1J!tD%WeS3EO1S3FQ2hf4!sw&?!sw%!sr'G!sr$e!sr'Hf@Q!s[%IQ2bf7!s[&D!s[1J!s[$_!s['KfE!s[&LQ2Y!#7e&!s%+gg00[cS3Mg00\OS3Ng00];S3!#7j%]dS3P!s1%^MS3QQ!s%-g00^lS3RO1O1S3SO1S3TO1S3UO1S3VO2Q!sk$Q!sf$Q3U!s73SO2!s1'RO2S3WO3S3XO3O3g00_KS3!#bl%3MQ3N!sa1QQ3VO1S3Z!sz3TO2S3[Q3WO3O3Q!sh%lQ3MO1!s7$1A!s2$g00`7S3\!sY$!s+,g00`US3]Q1?f3O2S3^f5g00a3S3_Q1?O1O4f2!sW'!sL$5O2f5Q!sD+S3`O4f1!sz/!sO&4O2S3a!sR/!s2/O4g00aQS3b!s7$g00aoS3cg00bSS3d!s;'c>S3eg00c]S3fQ3fg00d=S3gg00d]S3hQ!sQ&Q3eQ!sG$Q!sB$eAS3i!sB;eS3j!uq%fPS3k!y%$[O2S3lg00g3S3mQ!s<&!v0$n!ty$gZS3oO7Q!s}9Q!sx$Q3ng00h:S3pg00haS3q!s<$l!sv'!|k$rO3O4Q3oO7O7g00iDS3sQ3fO1Q3c!t&9!tA@!t12~O2S3tO3Q3mg00ifS3u!ub%jIS3v!sI$JO2S3wQ19O3S3x!tZ&Q!tS`!t#%EO2S3yQ3mQ3l!s}hrg00jlS3zQ3t!swhyQ3p!vH'!&>k%2S3{!t&&S3|!t,,h!t,YmQ3n!su+}!yEC!t]$!wI'S3~O7O8!s$'g00kS!sd,gO2S40g00l5f0f2Q3=g00lgS41g00mGS42O2Q1OQ!s6%gf0f2O2Q42O3dg00nS!wh%f1O3O4S43i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#6}$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__x5!s4$@Q!#702CQ1Df4!#Ez/4f!#N@&2Q!#GZ%6!uP%1?f5f6O3!#>L$f5O2S44!#:a'f5!sk%5!#JK%!#@S-!s+812<!s+$=!s+$>!s+$?!s+$@f0fRfQ!#F{%PO1O1S45p+02HfJfIfLfMfNfXO:i2A7__arith!vE$Ai2B7__sat15!s7$Bi2C!s7&4!s7$Ci2D2z!sT%Di2E!sC&3!s7$Ei2F!s7&2!s7$F!sN'G!s=&1!s7$Gi2H!s7&0!s7$H!sN'I2H!sI%I!v6,?!v6%?!v6&ei2J2H!tm%Ji2K2H!th%Ki2L2H!tW%Li2M2H!tR%M!sv%i2N2H!t<%Ni2O6!tM$9!s6$O!tR-G!u--E!s+$C!s+$Bi2P4cstr!s4$Pf2f1Q2SQ2TQ2VQ2ZQ2^Q2`Q2aQ2cQ2dQ2fQ2gQ2iQ2jQ2lQ2nQ2pQ2rQ2wQ2yQ2|Q2~Q32Q34Q35Q37Q38Q3<Q3;Q3@Q!#@:&3CQ3DQ!#?R,3GQ3HQ!#?-,3JQ3KQ!#>b9!#<r0[Q3X!#<L3!#<J&!#;C0af2Q!#;[&^O4Q!#;$%!#4_;!#3oVnQ3mQ!#4f+46!sVB{Q3p!#8y&nQ3l!#9y,!#6O`lQ3z!#6O&!&MS%2S47!#7Ss4O2!sz4!vW9!v&R47!v&-!#6w$Q40Q4!{o%!{G%:!s+$;!#5R$!#5J$!#5B$!#5:$!#52>0f!#ZJ$f1Q1Sf0f!#~C'!#4}%3O3Q!#4s&f3!#Ue$Gf4Q1Sf3f5!#TQ%!#4lSQ!#4\&QfJfRfIfNfXO8!u<$A!}E%!}Q-D!}c-F!s8-!~%%H!s8-!#3[%fG!#3Z,SfGfF!tv%e!sK$J!s+$K!s+$L!s+$!#3H%!s+$N!s+$!#38G!s+$PO2O3i2Q2Hx!w,$Q!s+$0O6i2R2HO!s4$Ri2S2A!#:9$Si2T2A!#S1$Ti2U2En!s2$Ui2V1H!s1$Vi2W2c!&@Q$Wi2X1!sH%Xi2Y1A!s1$!~l+!#[7%2LQ2OQ2PQ2QQ2R!#[F+nf7f5!#t#&!#9`?W!s+$X!s+$Yg00o2S48!so,g!#\b%fQ1`O2S49!$,h'!$t]$p+01e!$t[0S4:!#yz1!sk-KO2S4;Q1}O4S4<!sL:20O2S4=Q21O4S4>!sL;2O2S4?Q23O4S4@!t@;!%Lx7p+01cO!$vd3S4A!sm;!%<x7!sm<B!sm;!%-B7!sm<C!sm;!$y-7!sm<D!sm$!$m6=p+01d!$m91p+01h!t@&g!$m?6S4E!s~'!$Y+C!$BQ2p+01l!t'&!$c66!sF125O!$Ss1!sf2!$L/3!sf2!$DQ0!sc2!$Y<P!s-&6S4FO2S4G!tA$!#mB'!yo,S4HQ1G!s8,!#_r$4IO2S4J!s[1!y],S4K!s[$m!s[1!s'$M!s[1!x\,S4N!s[$x!s[1OO2S4P!s[-|!z$/S4QQ!#kn'c!#kn%S4RO2S4S!sX$!#j-&fO2S4T!yL'!#hg&f!#\-+S4U!t-$!}M'!#hj&S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2f0Q49Q2M!#X;&Z!#Fw$eO1S4fQ4:p+01SQ3=Q1?Q4!u#$g!t|'MQ2NQ4:!{C$4fO3e!#C]0!#CQ-!#Ci-!wH$!$\n$S4h!#b}'1l!#b}31!$c<$S4i!#b}14jQ2qp+01m!sG&kQ!#b`,1nQ1SQ2uQ25!#_y$!sn&O2Q4i!#bV,4lQ2x!t5/mQ!#bF31!$b5$S4nO2Q1GQ4!sq'!sj'oQ2}!sN/pQ!#b640!sB&qO2Q1DQ4q!#b604rQ!#b1$!sN's!#b121!s?&t!#b4-4uQ!#b/$!sD'v!#b/22!s?&w!s3$!s_,xQ39Q!#b$$!sI'yeS4zQ4yQ!#aV43!sI&!#e@%4!#e@&S4|!#HB+HQ3FQ2b!#HB+DQ3IQ2h!#HB8!#Gr$!#Gp+]Q1?f!|I$}!#G`C!#DlE!#T:'4~!#Dg+!#TrE!#GQ'!#X$$`O2O3S50!#DX&!#DRA!sZ$GQ!&qo%51!#3U&Sf1!#=x$5!#C]-12<f0p+02>fNO2S5!s}%!#C/^N!t?+!w|%!tB%4!#C%&!#B{@V!s+$!#C%G!#N{G4hQ4jQ4kQ4lQ4mQ4oQ4pQ4rQ4sQ4uQ4vQ4xQ!z/+!y_/!#N{P!y_2!yUc!xo+u!s/$wQ1<!#e6$m!#ZO,55!ykJ!st$50!ye&!|S$56O3S57!sw0!ynHDQ1Sf0!#8P,58!s;%Q5!}y%!#u+,!yt1IO2S5!s}%!yteSQ54!t=,!yos!#MW&!#AQ+!{%$:!#[q-Q5:Q4fO!#ze'af1g00oMS5;!sc0h!sc&<f1O2S5=!#NM&Q5<!#:f$5>O2S5?O2Q1CQ!sF1!#56$O2S5@g0104S5AQ5=Q5?!sN21?f!#K;$0Q25O1S5BO2S5CO2g010]S5DQ5=O1g011;S5EQ!#DR%G!s^/!s4$!y>$D!t$$!&tt$i2Z1y!sH$Z!sN%S5Ff1f1!#<v$!uH%GQ5>Q5Cg011`S5HQ1?!s%4S!t80!s19!#aY$?!t$%g012F!s7%g012iQ1S!ta&4O2i2[1m!s]$[!s+$XS5IQ5<Q5<!#>]%5<O2Q4fQ5Bg013MS5Jg0142S5K!tb,2MQ2M!tZ:5K!so&2Mf0O!#rG&0S5LQ4eQ25!sD'5O2O<S5MOBO<O6f0O4Q5@!#?bM!#=A%5N!#?b+o!#{a4!#<D%5O!#?b15P!#?b$!#=D&5Q!#?b-21!#?b+4tO2Q5O!#?X,5R!#?X$!t'+S!#?X/4w!#<Q%!$fD$!#>_'5T!#?K$!#=D&5U!#?K/!#=0$DQ4{!#?>05V!#?>%!#=X%5W!#?>2!~&'!#?;+5X!#?;%!sA%S5Y!#?;25!s?$!s0$!s\,Z!#?8+!sF%S5[eS5\Q5[!#?85!$$&%5]!ue%5!$2}$O2S5^!#?8Up-0p-0!yy'!#?A2!#tJ,2O2f1!#ts,5_!#`5v50!#`505`!#]1F57!#`&3g014QS5a!sb7g0155S5b!sB7f4O6S5cQ!s`9!#bYX!#AP1Y!#AP$d!u`2e!#boP!sr%]O2!#_s,S5f!u/R!v~I!tD3a!tD2gQ!vk:5O6O7!sJ%h!#a\Hi2\4__p!#]1$\i2]4__p!#4z$]!zj1C!#=n'!#:J$i!#an-Q5i!#:#'Q1Qf3!'44/1!wK$S5jf!sE$Gf2!s<&!'4a%S5k!sV,52!sL3!'3r%S5l!#b{&S5m!#>|-!#bE,\!s+$]!$?9+Sp+02AQ1bO2fJ!s~%J!s<,!'3z%S5n!sV%!s=$!sN6T!sN'ofJ!sJ%HO5S5!#t8$!#@8aQ!tI,6!#c=-!#4'$!tI'!vo/!s@&YO2!sV6]!sV<`!sV8!'7p2!s=&b!sS8!'7J/S5q!#B3qi2^3Hx!#qz$^!#<A%!#d~&8Q48Q4<Q4df0Q4;Q4fQ1}p+01OQ!#U<11}!#U<Q!#Iv[!#PW_!#IvD!#Ox`K!#5N$r!#I0M!#On1KO2S5s!#Hx0Q!#Ocv!t7$t!#Oc~!#Oc~!#Ocx!#NxQrQ!#Nm$u!#NmS!#N[+s!#B@%!#N[1Q!#NPnt!t2,!#NP~!#NP$!yn$v!#NP0v!#NP2Q!#NK4!s^$w!#L%$x!#;&+w!#NK%yO2S5z!#62$!sF1!#;J&S5{Q5AQ5xQ5z!sI2!#N6$|O2Q5DQ5xO1Q!#N+<!#M_%5GQ5yQ5|Q!#MP^5I!tL$w!#Ln&w!#Ln&Q!#Kc0{!#61G5NQ5PQ5QQ5RQ5SQ5TQ5UQ5VQ5WQ5XQ5YQ5ZQ!#Gx'!#GPt!#G4yr!#DR/!#G1Gu!$$54!#BZJ!#BR$!#BJA!zI$}!#BJ0}!#BJ+!#A?BQ!#@2g!#>#s!s+$!#=x8>Q4cf0Q4=Q4fQ21p+01K!#=x221!#=x~!#=x~!#=xn20!#=x$~!#=x[20O2S60!#=x~!#=x$!t7%1!#=x~!#=x~!#=x~!#=xK~!#=x$62!#=x\60!#=x~!#=x$61!#=x~!#=x1!yn%3!#=x/63!#=xD!s^%4f1O2S65!#6X'64!#=x$66O2S67!#=x$!sF1!#=x'68Q5AQ65Q67!sI25BO2S69!#=x$65!#=xI66Q69!#=xb64Q64!#=x%64!#=x868!#=x~!#=x~!#=xe~!#=xS62!#=x~0!zI&:!#=x/6:!#=x~!#=x~!#=xF@Q4bf0Q4?Q4fQ23p+01G!#=x33!#=x~!#=x~!#=xo2O2O3S6;!#=x\2O2S6<!#=x~!#=x%!t7$=!#=x~!#=x~!#=x~!#=xJ6;!#=x%>!#=x]<!#=x~!#=x%=!#=x~!#=x2!yn$?!#=x0?!#=xE!s^$@!#=x$A!#6X+@!#=x%BO2S6!'Se%!sF1!#=x+DQ5AQ6AQ6!sI3!#=x$E!#=x%A!#=xJBQ6E!#=xc@Q6@!#=x&@!#=x9D!#=x~!#=x~!#=xd6;!#=xT>!#=x~0!zI&F!#=x0F!#=x~!#=x~!#=xFAQ4ap+01^!s4$BQ4`p+01]!s4$CQ4_p+01[!s4$DQ4^p+01Z!s4$EQ4]p+01\!s4$GQ4\g015YS6GQ1:Q4FfkQ!s1%!$J<Lk!~p&jQ!%X~0oO!%W:1!sZ82!$JP7!sz-!$JP7!sf-!$JP4!sc-!$JPPfg!us@!tN-j!t1&i!uj2n!uj>!sZ,!#8&$!%U#&j!sZH!u~9!sz-!u~5!sc-!u~Ifc!uv7!t=-i!#8K'1EO2S6H!up,m!u<>!s],25O2S6I!us,i!s]H1YO2S6J!t<,e!t<I8O2S6K!v52!s}-bO2S6L!v8>f_!v0-!t2-!$Su,!v#$M!ti,l!ti>!s],!v#%N!v#,h!s]H!v#%O!t<,d!t<I!v#$P!t<,`!s]3!t96!v;$Q!v;6f[Q!$\g9!v&$R!tl,k!t5/S6SO!$\\:!v,%T!to,g!s`1UO4S6V!sc:!v3%W!tE,c!sc1XO4S6Y!tH;!v9$Z!tH,_!sc1[O4S6\!tE8!v?$]!tE,[!s`1^O4S6_O2S6`O2S6aO2f0Q6RQ4fQ6SfW!#NN26S!#NN~!#NN~!#NNiyO3S6b!#|:\!z;$c!#NF~!#NF$!t7%d!#NF~!#NF~!#NF~!#NFKb!#NF%e!#NF]c!#NF~!#NF%d!#NF~!#NF%6M!#N90M!#N9<6H!#N+$f!#Fd+H!#N+%gO2S6!&C{%!sF1!#N++iQ5AQ6fQ6h!sI2!#N+$j!#N+%f!#N+JgQ6j!#N+cHQ6H!#N+&H!#N+9i!#N+~!#N+PQ!#N%~!#N%3b!#N%Te!#N%5!$A8O!$~GR!$4z$T!$A8/!tA;!$Bm<5gQ5c!$AQ%6k!#P%O!#}l7EO2S6l!#Ox0l!#Ox+!+PA'1!$@Z2!$=d,!$A'$5lf3!|P'!#PV;f0Q5n!$?`+4S6n!t~$!#P`~!#P`o6VQ6af0Q6TQ2MQ3UO1S6oQ6Uf!$kt&6oO2S6p!#@B0UO1O1Q6o!#@B~!#@B~!#@Ba!#:c$q!#gb\5O2S6r!#gb~!#gb%!t7$s!#@B~!#@B~!#@B~!#@BKq!#5A&I!+Nm$6tO2S6uO3S6v!#@U]rQ6t!#@U~1SQ6s!t2,!#@U|N!#@U0NQ6o!#@U:I!#@U$w!#7A+I!#3f%xO2S6y!#@U%!sF1t!#7'&zQ5AQ6wQ6y!sI2!#?C,6tO1S6{O2S6!$=_%6w!#@eJxQ6!$=_c6!s%$!#68%IO2Q6oQ6{Q5JQ!$cEKLQ3UQ6t!sk'tO2O<S6}!#AN-z!#AN~!#AN~!#ANbq!#ANTv!#AN4!#?Ne!#6W$~!#?N0~!zk+Q!#>p<Q!#>`~!#>`wYQ6`f0Q6WQ4fQ6Xf!$U,36X!#Wi~!#Wi~!#Wi_5d!#>?V5j!#WQ~!#WQ%YO2S70!$=k~!$=k~!$=k~!$=kKd!#Cl$71!$Te]j!#WQ~!#WQ$70!#WQ~!#WQ&O!#=z0O!#WQ=Jf1O2S7!#5m,J!#WQ$73O2S7!&>}%!sF1!#WQ'75Q5AQ72Q74!sI25BO2S76!#=j$72!#=jI73Q76!#=jcJQ6J!#<}&J!#WQ875!#~W~!#~W~!#~WG!$qJH71!#~,~0!#5,%7!#<c/77!#~,~!#~,~!#~,E6\Q6_f0Q6ZQ6oQ6[fKQ!#T82[!#T8~!#T8~!#T8h!$<|%8O2O3S78!#T@\8O2S79!#T@~!#T@%!t7$:!#=1~!#=1~!#=1~!#=1J78Q6uO3S7;!#=1\79!#T,~!#T,$7:!#T,~!#T,&P!#=10P!#T,=K!#=1$<!#<F+K!#T,$7=O2S7>!#=1%!sF1!#T,&7?Q5AQ7<Q7>!sI3{O2S7@!#=1%<!#=1J=Q7@!#=1cKQ6!%7U&6K!#Su'!#S4/7?!$<b~!$<b~!$<bd78!#S7S7;!$<b~0!#5W%A!#=[0A!#S@+!#=[~!#=[~!#=[7f0Q6]Q4fQ6^fJ!#S=3^!%%D~!%%D~!%%Dob!#=R$B!$+0\bO2S7C!#S]~!#S]%!t7$D!#=R~!#=R~!#=R~!#=RKB!#S]%E!#=R]C!#S]~!#S]%D!#S]~!#S]&Q!#=R0Q!#S]=L!#=R$F!#<g+L!#S]%GO2S7!+c1%!sF1!#S]+IQ5AQ7FQ7H!sI2!#S]$J!#=R%F!#=RJGQ7J!#=RcLQ6L!#=R&L!#S]9I!#i`~!#i`~!#i`a7B!#=O/S7K!#=RGE!$+3K!%Hh<!$'2?!uB:!tmI!#8H2d!$+j/!s$&!$+0cbO2S7L!#?F0L!$+0-!%FB$!$'k&!sb&7C!$+?2!%AH/!$+->!%Dh,!&4=$!#@%~!#@%kO4!s$3Q48Q4JQ4!$UV$HQ4I!#?|~!#?|M!xV'!#::S!}0;}!%M}:3O6S7M!&1_-}!zOH\S7N!tt'CQ1!$\@%D!&@C$2S7O!yV4\S7Pf!%__$kp+02!,RF&!s5,p+021O!#@Tm!t#$0O!%'r~!%'r~!%'rC!y=s7MQ3~!xz/~!xzKQ!xz+f1Q!&x0$Gf1!#@?3!xw'Rf0!wj0!,XN%!xwvG!xt,!#@iv!#3J%MQ4!$al$KQ4L!#LH~!#LHN7NQ!}$+m!}$1m!w/-0!}$om!}$~!}$~!}$LQ7QQ!z|/m!z|-!vsvG!vp,!z|~PQ4Y!s/$NQ4O!z|~!z|\x!z|1x!w/,1o!z|ox!z|~!z|~!z|\x!z|-!vsvG!vp,!z|~SQ4X!s/$QQ4R!#CF~!#CF~!#CFB!#K1=g0163Q1?!&%s,1Q1yO1O3S7SO!%BA$!&0h'7TQ!#Cu/7T!#=yH!#Cr,DQ1|f0O2!#Cy'|f1!#=}6!}s&v!}s+{O2!s5,p+01n!}sl!&=_%!}s~!}s'!yj~!yj~!yj67M!#QxAnQ3pQ7S!yP+U!yM/U!yMRf1!#[<%!'-z%Gf1!&|@,!yM3!x@-!#4M%!yMvG!yJ,!tY$!#4MxTQ4W!#ib~!#ib~!#ib24~!#hzJG!#Oo%!#hou!&HS%23!~Gu48Q4UQ4V!wv~!wvT!#_fWc!#9<S!#ni&!#v7+!#Oj&!sr\56!sr4}O8O8!t%anQ3zQ3y!#4D'V!suD!&s,+7V!&ajL!wC&7O!&3f'f!#^T-00!'9L%f1Q!'9A$!{Y$3O!&ad&3!&1T,!s+2!#_8'!&>%%!&0l%>Q25O2fAfJfNO!&la$!|9bOQ1?!&3d%3!#qx~!#qx~!#qx~O1Q55!#q@Nf1!&CP+!#q?yp!$5K$!t4'!#:3s!s$A!'A{%gp+0!%'L$ep+01cO4ei2_3AGR!sm$_i2`3PV!&ex$`i2a3PV8!s3$a!&?]$n20010!s#$12!s/&!sF$Vi2b3PV!s3%b!sSEc3_H7!s3$c!sS+1!sS;d3_H6!s3$d!sSEe3_H!&{/$e!sSEf3_H!&{j$f!sSEg3CRS!s3$gi2h3CA!&io$h!ud21!s`5i3CN!sS%i!sSEj3CAI!s3$j!tb2!sS6k3CN!sS%k!sSC!s+$2!sL712!sL23!sLH4!sLH5!sLH6!sLC!sF'1!we<l3_H!'%4$l!sSEm3_H!#m]$m!xgEn3_H!&94$n!sSEo3_H!s3%o!sSEp2_!|{%p!sREq3COP!s3$q!sSEr3CZF!s3$r!v'Es3CZ!&q&$s!sSEt3CST!s3$t!tU=i2u2R!|g%ui2v2R!w_%vi2w2R!w>%wi2x2R!vu%xi2y2AD!s2$yi2z3DTC!s3$zi2{2M!}'%{i2|2T!|U%|i2}2T!{_%}i2~3OU!tb%~i302AGpB0130i312Z!sc$31i322Wr!s2$2i333z''!s3$3i341z!s1$4i351!sU%5i362pv!s2$6i372m!sT%!#4a$[o").
Qed.

(** ** srep_inf_at after writes to a list of ranges (the struct's scalars and the z_stream's), with a new z_stream
    and a new header witness given by the caller (ZiUpdU.srep_inf_at_upd for several writes) *)
Lemma srep_inf_at_updWP : forall (m m' : mem) L HA pv z z' s s2 S W h h' Wr,
  srep_inf_at m L HA pv z s S W h ->
  (forall x, 0 <= x < 2^64 -> outside Wr x -> m' (wa x) = m (wa x)) -> wmono psegs m m' ->
  (forall x, S + 168 <= x < S + 7160 -> outside Wr x) ->
  (W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> outside Wr x) ->
  zsrep m' pv S z' -> gzh_addr HA (is_head s2) h' ->
  IS6P.is6_scalars m' S (ISLayout.ISP pv W) (iset_head s2 h') ->
  is_lens s2 = is_lens s -> is_work s2 = is_work s -> is_codes s2 = is_codes s -> is_window s2 = is_window s ->
  is_self_blk s2 = is_self_blk s -> is_window_blk s2 = is_window_blk s ->
  isk_ranges s2 -> isk_inv s2 S W ->
  srep_inf_at m' L HA pv z' s2 S W h'.
Proof.
  intros m m' L HA pv z z' s s2 S W h h' Wr SAt AG WM OA OW ZS' GZ SC2 ELN EWK ECD EWN ESB EWB RG2 IV2.
  destruct SAt as (ZS & _ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
  pose proof IV as (S8 & SLO & SHI & WE & WP & _).
  unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA in ARR, WN.
  destruct ARR as (LN & WK & CD).
  unfold isk_apart in APt. unfold IS_SIZE, ISLayout.isl_SIZE in *.
  assert (AGA : forall x, S + 168 <= x < S + 168 + 6992 -> m' (wa x) = m (wa x)) by (intros x Hx; apply AG; [lia| apply OA; lia]).
  pose proof WRb as (WS & WW & WZ).
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact ZS'.
  - exact GZ.
  - exact SC2.
  - unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA.
    rewrite ELN, EWK, ECD. split; [|split].
    + eapply ZRepLawsP.cells_agree_in; [exact LN | exact AGA | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZRepLawsP.cells_agree_in; [exact WK | exact AGA | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZRepLawsP.cells_agree_in; [exact CD | exact AGA | lia | lia | lia | lia | right; cbn; lia].
  - rewrite EWN. intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
    eapply ZRepLawsP.cells_agree_in with (lo := W) (len := arr_len (is_window s));
      [exact (WN WNZ) | intros x Hx; apply AG; [lia| apply (OW WNZ); lia] | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (is_window s)) 0); [left; lia| right; cbn; lia].
  - exact RG2.
  - unfold isk_blocks, isk_blocks_hz. rewrite ESB, EWB, EWN. exact BLK.
  - unfold isk_wr. rewrite EWN. split; [| split].
    + eapply wr_at_transport; [exact WS| exact WM].
    + intros WNZ. eapply wr_at_transport; [exact (WW WNZ)| exact WM].
    + eapply wr_at_transport; [exact WZ| exact WM].   (* isk_wr r7: the z_stream *)
  - unfold isk_apart. rewrite EWN. exact APt.
  - exact IV2.
Qed.

(** the arrays (lens / work / codes, S + 168 .. S + 7160) under agreement *)
Lemma is6_arrays_agreeP : forall (m m' : mem) S s,
  IS6P.is6_arrays m S s -> (forall x, S + 168 <= x < S + 7160 -> m' (wa x) = m (wa x)) -> 0 <= S -> S + 7176 <= 2^64 ->
  IS6P.is6_arrays m' S s.
Proof.
  intros m m' S s ARR AG S0 SH.
  unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA in *.
  destruct ARR as (LN & WK & CD).
  assert (AGA : forall x, S + 168 <= x < S + 168 + 6992 -> m' (wa x) = m (wa x)) by (intros x Hx; apply AG; lia).
  split; [|split].
  - eapply ZRepLawsP.cells_agree_in; [exact LN | exact AGA | lia | lia | lia | lia | right; cbn; lia].
  - eapply ZRepLawsP.cells_agree_in; [exact WK | exact AGA | lia | lia | lia | lia | right; cbn; lia].
  - eapply ZRepLawsP.cells_agree_in; [exact CD | exact AGA | lia | lia | lia | lia | right; cbn; lia].
Qed.

(** the window's cells under agreement *)
Lemma win_agreeP : forall (m m' : mem) W n f,
  MemRel.cells psegs m W 1 1 n f -> (forall x, W <= x < W + n -> m' (wa x) = m (wa x)) -> 0 <= W -> W + n <= 2^64 ->
  MemRel.cells psegs m' W 1 1 n f.
Proof.
  intros m m' W n f C AG W0 WH. 
  eapply ZRepLawsP.cells_agree_in with (lo := W) (len := n); [exact C | exact AG | lia | lia | lia | lia |].
  destruct (Z_le_gt_dec n 0); [left; lia| right; cbn; lia].
Qed.

Lemma srep_inf_at_agreeP : forall (m m' : mem) L HA pv z s S W h,
  srep_inf_at m L HA pv z s S W h ->
  (forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)) ->
  (forall x, S <= x < S + IS_SIZE -> m' (wa x) = m (wa x)) ->
  (W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> m' (wa x) = m (wa x)) ->
  srep_inf_at m' L HA pv z s S W h.
Proof.
  intros m m' L HA pv z s S W h SAt AP AS AW.
  destruct SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
  pose proof IV as (S8 & SLO & SHI & WE & WP & _).
  unfold IS_SIZE, ISLayout.isl_SIZE in *.
  pose proof WRb as (WS & WW & WZ).
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact (ZRepLawsP.zsrep_agree m m' pv S z ZS AP).
  - exact GZ.
  - unfold IS6P.is6_scalars in *.
    eapply ZRepLawsP.fields_agree_in; [exact SC| exact IS6P.is6_layout_within| | |];
      [intros x Hx; apply AS; unfold IS6P.is6_SIZE in Hx; cbn in Hx; lia| lia| unfold IS6P.is6_SIZE; cbn; lia].
  - eapply is6_arrays_agreeP; [exact ARR| intros x Hx; apply AS; lia| lia| lia].
  - intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
    eapply win_agreeP; [exact (WN WNZ)| exact (AW WNZ)| lia| lia].
  - exact RG.
  - exact BLK.
  - unfold isk_wr. split; [| split].
    + eapply ZRepLawsP.wr_at_agree; [exact WS| intros x Hx; apply AS; unfold IS_SIZE, ISLayout.isl_SIZE in *; lia].
    + intros WNZ. eapply ZRepLawsP.wr_at_agree; [exact (WW WNZ)| exact (AW WNZ)].
    + eapply ZRepLawsP.wr_at_agree; [exact WZ| exact AP].   (* isk_wr r7: the z_stream *)
  - exact APt.
  - exact IV.
Qed.

