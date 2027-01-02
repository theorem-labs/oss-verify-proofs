(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Arr Tac InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg ABase ALayout FsKit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AFake_iface () := KReplay.lz_vm "#$/~I:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothW5ABase7alayout00I47Corelib4Init9Datatypes4list00!t`~!t`06ablock00I45stdpp9bitvector;definitions2bv00K!u&+7Numbers7BinNums1N02!sD=8positive!sKI3!v:<6option00C9!v<x3Lib5Frame3ivlC;!wI~!wI$;AFake_iface7CANSEC25AFAKE!uy25Logic3and00C:!te~!te4:afake_geom!tG~!tG6;!tG%cells!v+82ex!xw~ib4Step8rw!tQ%!us~!us&4BImg5bseg!t;~!t;'!#4='_fakeK!#4;@2I!|}~Cells4cell00K!t6~!t6-1!t6~!t6/5!vv<3nat!#5c-!sE71!w\B1C56Stdlib6ZArith6BinInt1Z3add!#7R=Z!#7,H1C!#8`?7Z_to_bv!vj~!vj/4!uG@1!|@~!|@'FsKit5dc_at!w@=sub!#5}~!#5}46FAKESZ!#5^y4Spec9AsanEmbed4shad!t9~!t9-5shlenI!xc?0!wM<2le!sB>t!wh~!wh67FK_NCLS!#=N~!#=N5fk_nframe!#<+:q!#<+~b3Mem2wa!w1~!w17fk_flagK!#DoB1C!#B>7notC4!yN&5Lists4List2InK!#H]~!#H]51!t?~!t?3kind02!wp~!wp68fk_!z\$!tE~!tE;size!#J_~Frame5munch!t5~!t5&wmono!#Kp~!#Kp<?!#Hp$untouched!#6q;6modulo!#FT~!#FT-4ablk!w@~8RunConst4ATOP!uL~!uL&7ALayout7al_dtl!#J<~!#J</4sclr!t;~!t;1i!t;~!t;4al_t!#;]8or!#Sh~!#Sh&!tU%8ablk_lin!#OV~!#OV/AIMG_HI!#F><pow!#3S~!#3S<Ddisjoint_from_Forall!#<{6;!sA%_impl!#_'<prod00C!#Mw;snd!sC=fst!#7_~Frame=!uf0K!#?u7and!#Qb~!#Qb/2!uh~!uh%B!#YA&_transpor!#M^<6of_na!wL~!ur&:!t_%size!#PP~!#PP-A!{O1sub!u\z6Common7RunDraw:atop_rangeI!|e'9micromega:ZM!s1';!wR%!tW$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!~k=uni!t\?4ki!|w$!tXL!sQ77EnvRing5PExpr02!stD3Op203!spE!sIF!#[p=!uq$1!vX<8B!uJ&C!y%@CZ!sT$Checker_soundK!#Pd:1!wO=bool!#m]-!sF81!tZA=!tZ0C!z?<4find!z|@!#[{~!#[{/:dc_at_any2!{yF8!sJF5!sJF6!#RdC2!x2:x!v9~!v929!v9+!#T@78eq_ind_r!#@@<div!sC<7div_mo!#K`<3mul!sC<=mod_pos_bound!sMAneg!sM25!w[$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!|W<:comparison!#^D=7!sL%!#^I<>pow!uW$nonneg!#G774True!t3>:pow!sf&K!}n@!#9M/3!#5uC5Psatz06!sOK4!#5}=3Pol!#5{-!#b&5!t_L2!u\N2!s{K5!sOK7!tLN1!#5S?3!#3HE7!teD3Op2!#;UF!#4^F3!t<I5!ze85Fals!zf?6shift!#3N<?!sF%_div_pow!#^M~!#^M5=!#c?%!#B~$!#5a76!#5a$!#N\~!#N\<Cmunch_outside!tt%!xdE7".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition FAKESZ : Z := 11571200.                 (* [comment removed for export] *)
Definition FK_NCLS : Z := 11.                      (* [comment removed for export] *)
Definition fk_nframes (c : Z) : Z := 2 ^ (14 - c). (* [comment removed for export] *)
Definition fk_fsize (c : Z) : Z := 2 ^ (6 + c).    (* [comment removed for export] *)
Definition fk_flags (L : alayout) (c : Z) : Z := al_fake L + 4096 + (32768 - 2 ^ (15 - c)).
Definition fk_frames (L : alayout) (c : Z) : Z := al_fake L + 36864 + c * 1048576.
Definition fk_flag (L : alayout) (c pos : Z) : Z := fk_flags L c + pos.
Definition fk_frame (L : alayout) (c pos : Z) : Z := fk_frames L c + pos * fk_fsize c.
(* [comment removed for export] *)
Definition fflag (L : alayout) (c F : Z) : Z := fk_flags L c + (F - fk_frames L c) / fk_fsize c.
(* [comment removed for export] *)
Definition fk_hint (L : alayout) (c : Z) : Z := al_fake L + 8 * c.

Lemma fk_fsize_pos : forall c, 0 <= c -> 0 < fk_fsize c.
Proof. intros c Hc. unfold fk_fsize. apply Z.pow_pos_nonneg; lia. Qed.
Lemma fk_nframes_pos : forall c, c <= 14 -> 0 < fk_nframes c.
Proof. intros c Hc. unfold fk_nframes. apply Z.pow_pos_nonneg; lia. Qed.
Lemma fk_class_bytes : forall c, 0 <= c <= 14 -> fk_nframes c * fk_fsize c = 1048576.
Proof.
  intros c Hc. unfold fk_nframes, fk_fsize. rewrite <- Z.pow_add_r by lia.
  replace (14 - c + (6 + c)) with 20 by lia. reflexivity.
Qed.
Lemma fk_flags_off : forall c, 0 <= c <= 14 -> 0 <= 32768 - 2 ^ (15 - c) /\ 32768 - 2 ^ (15 - c) + 2 ^ (14 - c) <= 32768 - 2 ^ (14 - c).
Proof.
  intros c Hc. assert (E : 2 ^ (15 - c) = 2 * 2 ^ (14 - c)).
  { replace (15 - c) with (Z.succ (14 - c)) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
  rewrite E. assert (0 < 2 ^ (14 - c)) by (apply Z.pow_pos_nonneg; lia).
  assert (2 ^ (14 - c) <= 2 ^ 14) by (apply Z.pow_le_mono_r; lia). change (2^14) with 16384 in *. lia.
Qed.
Lemma fflag_frame : forall L c pos, 0 <= c -> fflag L c (fk_frame L c pos) = fk_flag L c pos.
Proof.
  intros L c pos Hc. unfold fflag, fk_frame, fk_flag. f_equal.
  pose proof (fk_fsize_pos c Hc). replace (fk_frames L c + pos * fk_fsize c - fk_frames L c) with (pos * fk_fsize c) by lia.
  apply Z.div_mul. lia.
Qed.

(* [comment removed for export] *)
Lemma fk_flag_range : forall L c pos, 0 <= c < FK_NCLS -> 0 <= pos < fk_nframes c ->
  al_fake L + 4096 <= fk_flag L c pos < al_fake L + 36864.
Proof.
  intros L c pos Hc Hp. unfold fk_flag, fk_flags, FK_NCLS, fk_nframes in *.
  pose proof (fk_flags_off c ltac:(lia)). lia.
Qed.
Lemma fk_frame_range : forall L c pos, 0 <= c < FK_NCLS -> 0 <= pos < fk_nframes c ->
  fk_frames L c <= fk_frame L c pos /\ fk_frame L c pos + fk_fsize c <= fk_frames L c + 1048576
  /\ al_fake L + 36864 <= fk_frame L c pos /\ fk_frame L c pos + fk_fsize c <= al_fake L + FAKESZ.
Proof.
  intros L c pos Hc Hp. unfold fk_frame, fk_frames, FK_NCLS, FAKESZ in *.
  pose proof (fk_class_bytes c ltac:(lia)) as CB. pose proof (fk_fsize_pos c ltac:(lia)).
  assert (pos * fk_fsize c + fk_fsize c <= 1048576) by nia. nia.
Qed.
(* [comment removed for export] *)
Lemma fk_frames_disjoint : forall L c1 p1 c2 p2,
  0 <= c1 < FK_NCLS -> 0 <= p1 < fk_nframes c1 -> 0 <= c2 < FK_NCLS -> 0 <= p2 < fk_nframes c2 ->
  (c1, p1) <> (c2, p2) ->
  fk_frame L c1 p1 + fk_fsize c1 <= fk_frame L c2 p2 \/ fk_frame L c2 p2 + fk_fsize c2 <= fk_frame L c1 p1.
Proof.
  intros L c1 p1 c2 p2 H1 P1 H2 P2 NE.
  pose proof (fk_frame_range L c1 p1 H1 P1) as (A1 & B1 & _). pose proof (fk_frame_range L c2 p2 H2 P2) as (A2 & B2 & _).
  destruct (Z.eq_dec c1 c2) as [<-|NC].
  - assert (p1 <> p2) by congruence. unfold fk_frame. pose proof (fk_fsize_pos c1 ltac:(lia)). nia.
  - unfold fk_frames in *. nia.
Qed.
(* [comment removed for export] *)
Lemma fk_flags_disjoint : forall L c1 p1 c2 p2,
  0 <= c1 < FK_NCLS -> 0 <= p1 < fk_nframes c1 -> 0 <= c2 < FK_NCLS -> 0 <= p2 < fk_nframes c2 ->
  (c1, p1) <> (c2, p2) -> fk_flag L c1 p1 <> fk_flag L c2 p2.
Proof.
  intros L c1 p1 c2 p2 H1 P1 H2 P2 NE. unfold fk_flag, fk_flags, FK_NCLS, fk_nframes in *.
  destruct (Z.eq_dec c1 c2) as [<-|NC]; [assert (p1 <> p2) by congruence; lia|].
  pose proof (fk_flags_off c1 ltac:(lia)) as [X1 Y1]. pose proof (fk_flags_off c2 ltac:(lia)) as [X2 Y2].
  (* [comment removed for export] *)
  assert (MONO : forall a b, 0 <= a -> a < b -> b <= 14 -> 32768 - 2 ^ (15 - a) + 2 ^ (14 - a) <= 32768 - 2 ^ (15 - b)).
  { intros a b Ha Hab Hb.
    assert (E : 2 ^ (15 - a) = 2 * 2 ^ (14 - a)) by (replace (15 - a) with (Z.succ (14 - a)) by lia; rewrite Z.pow_succ_r by lia; reflexivity).
    assert (2 ^ (15 - b) <= 2 ^ (14 - a)) by (apply Z.pow_le_mono_r; lia). lia. }
  destruct (Z.lt_ge_cases c1 c2).
  - pose proof (MONO c1 c2 ltac:(lia) ltac:(lia) ltac:(lia)). lia.
  - pose proof (MONO c2 c1 ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition afake_geom (L : alayout) : Prop :=
     al_fake L mod 4096 = 0 /\ ablk (al_fake L) (al_fake L + FAKESZ) /\ al_fake L + FAKESZ <= ATOP
  /\ al_dtls L mod 4096 = 0 /\ (sclr (al_dtls L) 4096 /\ iclr (al_dtls L) 4096 /\ 4096 <= al_dtls L) /\ al_dtls L + 4096 <= ATOP
  /\ (sclr (al_t L) 4096 /\ iclr (al_t L) 4096 /\ 4096 <= al_t L) /\ al_t L + 4096 <= ATOP
  /\ (al_fake L + FAKESZ <= al_dtls L \/ al_dtls L + 4096 <= al_fake L)
  /\ (al_t L + 4096 <= al_dtls L \/ al_dtls L + 4096 <= al_t L)
  /\ (al_t L + 4096 <= al_fake L \/ al_fake L + FAKESZ <= al_t L).

(* [comment removed for export] *)
Definition afake_cells (L : alayout) (m : amem) : Prop :=
     rw_cells bsegs m 0xd3188 [C8 (Z_to_bv 64 0xc82d0)]                                 (* [comment removed for export] *)
  /\ rw_cells bsegs m 0x65cd30 [C8 (Z_to_bv 64 0x65cd58); C8 (Z_to_bv 64 (al_fake L))]   (* [comment removed for export] *)
  /\ rw_cells bsegs m 0x65cd40 [C8 (Z_to_bv 64 (al_dtls L))]                              (* [comment removed for export] *)
  /\ rw_cells bsegs m 0x65cd60 [C8 (Z_to_bv 64 0x65d538)]                                 (* [comment removed for export] *)
  /\ rw_cells bsegs m (al_dtls L + 24) [C8 (Z_to_bv 64 0x65cd38)]                         (* [comment removed for export] *)
  /\ rw_cells bsegs m 0x16b731 [C1 (Z_to_bv 8 1)]                                         (* [comment removed for export] *)
  /\ rw_cells bsegs m 0x169618 [C4 (Z_to_bv 64 0)]                                        (* [comment removed for export] *)
  /\ dc_at m (al_t L + 48) 16.                                                              (* [comment removed for export] *)

End CANSEC1.
Notation FKB c F n := (mkABlock (ABFake c) F n).

Section CANSEC2. Context {rc : runConstT}.
Definition AFAKE (L : alayout) (LB : list ablock) (m : amem) : Prop :=
     afake_geom L
  /\ afake_cells L m
  (* [comment removed for export] *)
  /\ (exists (h0 h1 h2 : word) (hs : list byte), rw_cells bsegs m (al_fake L) [C8 h0; C8 h1; C8 h2; CB 64 hs])
  /\ rw_cells bsegs m (al_fake L + 88) [C8 (Z_to_bv 64 20)]
  /\ rw_cells bsegs m (al_fake L + 96) [C1 (Z_to_bv 8 0)]
  (* [comment removed for export] *)
  /\ dc_at m (al_fake L + 4096) (FAKESZ - 4096)
  /\ dc_at m (shad (al_fake L)) (shlen FAKESZ)
  (* [comment removed for export] *)
  /\ (forall c pos b, 0 <= c < FK_NCLS -> 0 <= pos < fk_nframes c ->
        m (wa (fk_flag L c pos)) = Some b -> b <> Z_to_bv 8 0 ->
        In (FKB c (fk_frame L c pos) (fk_fsize c)) LB)
  /\ (forall c F n, In (FKB c F n) LB ->
        0 <= c < FK_NCLS /\ n = fk_fsize c /\
        exists pos, 0 <= pos < fk_nframes c /\ F = fk_frame L c pos /\ m (wa (fk_flag L c pos)) = Some (Z_to_bv 8 1)).

(* [comment removed for export] *)
Definition afake_rng (L : alayout) (RNG : footprint) : Prop :=
  rng RNG (al_fake L) FAKESZ /\ rng RNG (shad (al_fake L)) (shlen FAKESZ) /\ rng RNG (al_dtls L) 4096.

Lemma afake_rng_mono : forall L R R', fp_le R R' -> afake_rng L R -> afake_rng L R'.
Proof.
  intros L R R' LE (A & B & C).
  assert (M : forall lo n, rng R lo n -> rng R' lo n).
  { intros lo n (R1 & R2 & R3). split; [exact R1|]. split; [exact R2|]. intros b j Hb Hj. apply LE. apply R3; assumption. }
  repeat split; try apply M; try assumption; destruct A, B, C; tauto.
Qed.

(* [comment removed for export] *)
Definition afake_untouched (L : alayout) (W : list (Z * Z)) : Prop :=
  Forall (fun iv => (snd iv <= al_fake L \/ al_fake L + 11571200 <= fst iv)
                 /\ (snd iv <= shad (al_fake L) \/ shad (al_fake L) + shlen 11571200 <= fst iv)
                 /\ (snd iv <= al_dtls L \/ al_dtls L + 4096 <= fst iv)
                 /\ (snd iv <= 0xd3188 \/ 0xd3188 + 8 <= fst iv)
                 /\ (snd iv <= 0x65cd30 \/ 0x65cd30 + 16 <= fst iv)
                 /\ (snd iv <= 0x65cd40 \/ 0x65cd40 + 8 <= fst iv)
                 /\ (snd iv <= 0x65cd60 \/ 0x65cd60 + 8 <= fst iv)
                 /\ (snd iv <= 0x16b731 \/ 0x16b731 + 1 <= fst iv)
                 /\ (snd iv <= 0x169618 \/ 0x169618 + 4 <= fst iv)) W.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma disjoint_from_Forall : forall W A n,
  Forall (fun iv : Z * Z => snd iv <= A \/ A + n <= fst iv) W -> disjoint_from W A n.
Proof. induction W as [|[lo hi] W IH]; intros A n H; cbn; [exact I|]. inversion H; subst. cbn in *. split; [lia| apply IH; assumption]. Qed.

Lemma munch_outside_range : forall W m m' A n a,
  munch W m m' -> disjoint_from W A n -> A <= a < A + n -> 0 <= a < 2^64 -> m' (wa a) = m (wa a).
Proof.
  intros W m m' A n a MU D Ha Hr. apply MU. rewrite wa_unsigned by lia. eapply disjoint_outside; eauto.
Qed.

(* [comment removed for export] *)
Lemma afake_frame : forall L LB m m' W,
  AFAKE L LB m -> munch W m m' -> wmono bsegs m m' -> afake_untouched L W -> AFAKE L LB m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_AFake_iface ()) [] "#-G-p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000g001bS10g002BS11O1g0043S12g004VS13g0054S14Q!s%1g005YS15O1O1S16O1S17O1S18!s7%9O1S1:O1S1;g006>Q12Q13Q!sJ%<O1S1=O1S1>pB1000S1?Q1?Q!tU$6`!tR$8ES1@f4f3f2O3g00:AS1Ag00:\S1Bp,2rcf5O2Q!s:$<US1Cf5f3!s7'>OS1DQ1;!s%$!s/80Q!tO%EQ1Eg00>iS1Fg00@RS1Gf7g00B?S1Hf9!tZ$CoS1Ig00DOS1Jg00F7S1Kf3O1Q1IQ1JQ1Kf2!s3/1!s3'g00G_S1Lg00IGS1MQ!s%~!s%~!s%%g00IfS1N!xO%OO1S1PO1S1QO1S1RO1!s>%SO1S1TO1S1UO1S1V!s>%!s$~!s$+S1Wf0O2g00JES1XQ1JO1O3S1YO3S1ZO3S1[O3S1\O4i202hspB0120O2i212h2!s4$1O2i222h1!s4$2O2i232h0!s4$!ys%Q1FQ1Gf3g00JeS1]Q1Hf5!y;$KBS1^!|,/K`S1_Q1_!s7$!|6&`O1S1aO1S1b!s7%cO1S1dO2!yS+g00LES1eQ1:Q!sv,!s^$f!u^$!z$$!uT,gO4!te-Q!t`+!sc-!s%+_!tV+hO1S1iO1S1jO1S1k!s<%l!tV'g00LkS1mQ1eQ1<g00NSS1nO2S1o!tL1p!tL$g00O1S1q!tNC4Q19!wx1rO1S1s!w{$P_g00Q<S1tQ1sO2S1uO3!uP$q!w4$S1S1v!t&&!w6$T\S1wQ1tO1!sN$g00VHS1xQ1xQ1=!s7&fS1yQ1nf2O2S1zg00WBS1{f2g00W^S1|O!s?$}!t5$zQ!s@&YTS1~f3!w1$2S20g00[MS21Q1>f8g00[gS22g00]IS23f:f4f3O3!tc&_?S24Q1=!t@$25O3g00_aS26Q21Q1=f3Q1oO3O1S27g00`:S28Q11g00`QS29g00bBS2:f6!ss$d3S2;f<f6f!so%ejS2<f6O1O3f;O3!#69$!s+5i241bpB1124i253pos!s3$5i261c!s1$6Q!vF&xQ!tN$Q29Q2:f2O1f1f0O3S2=f7!wD&AQ!va%3O2S2>Q1{f3Q!vW&2?Q1A!uO$xf1Q2<!vR$3S2@Q1D!t0'!sh-0O2S2AQ1{f0Q1~f4!w#'B!sl,3Q2;!vp$0O3O3Q!w:&Q22Q!w0&0!w0%Q!w'$!z\%!z#$5O1O2S2CO2S2DO3O2O!~/%5O2!s2%!v7%71n!uw$7i281F!s1$8!v0%!sN%!s$'g00gaS2Ef2!xL%g00iHS2!|r$5f4!s7$joS2Gf8f4O2Q1@f9f8f6!w[7f0Q!#:O&7!#3I%C!sR$!s2%!#:E@E!s%$!tF$:Q1Hf<O1Q1\O4!#4j&!#4d&!#4^&!#4X46!}I&8O1Q!#3o$!#38/!sE0!~^$!~1%Q1q!sB1sO2Q!}I-6Q!}D%8!wU$!}?/Q!}:,}Q20!x3&;!x3&=!|=,Q25O3Q27!zB06O1Q2;f?!{[%Q!{V+>!{V=!{Q%!{J%!{E:=f:!tj%!zq&!z`1!z@4=!z@2!u3/!z@+!y}<!yx%!ys=!xq&9!x}+!xqL;Q1Hf=!xqT7!x6&9!xq9!sE0!xq2!sB0!xq27!xq&9!xqJ<!vd&>!xqI@!xq3?!xqb;!xqO>!xq2!u3/!xqcQ2Ef6f8f7O3Q!#3Z$9f8O3Q2Gf<f8!#3U$=f<f:!#3U:Cf;f9!ySS>Q1Hf@!yST:!xp&<!yS9!sE0!yS2!sB0!yS2:!yS&<!ySJ?!wF&A!ySIC!yS3B!ySb>!ySOA!yS2!u3/!ySd!xcP?Q1HfA!xcT;!x$&=!xc9!sE0!xc2!sB0!xc2;!xc&=!xcJ@!vV&B!xcID!xc3C!xcb?!xcOB!xc2!u3/!xcaQ2Ef:f<f;!#36'=f<!#36$@f<!#36$Af@!#;j8f0!yENAQ1HfC!yEL!s~LBQ1HfD!s~H!y|,?!y`&A!zC9!sE0!zC2!sB0!zC2?!zC&A!zCJD!x6&F!zCIH!zC3G!zCbC!zCOF!zC2!u3/!zCe>f@!{z$!zC%Af@!zC%Df@!zC%EfD!#6g>f0!yCHDQ1HfF!yCB!smEEQ1HfGO!#Z5,4O1Q1[O3!s|;!yr,C!yV&E!z99!sE0!z92!sB0!z92C!z9&E!z9JH!x+&J!z9IL!z93K!z9bG!z9OJ!z92!u3/!z9eBfD!{p$!z9%EfD!z9%HfD!z9%IfHfF!z9P!yA-GQ1HfI!yA/6!yA<!sk<HQ1HfJ!sk/7!s3/3O1Q1ZO3!sz5!yn,G!yR&I!z59!sE0!z52!sB0!z52G!z5&I!z5JL!x$&N!z5IP!z53O!z5bK!z5ON!z52!u3/!z5eFfH!{l$!z5%IfH!z5%LfH!z5%MfLfJ!z5G!y?-JQ1HfL!y2/9!s3/5!y?6!si3KQ1HfM!s\/:!z|4!#hh/Y!sv$!sx+!yj,K!yN&M!z19!sE0!z12!sB0!z12K!z1&M!z1JP!w|&R!z1IT!z13S!z1bO!z1OR!z12!u3/!z1eJfL!{h$!z1%MfL!z1%PfL!z1%QfPfN!z1A!y='MQ1HfO!x{/<!s3/8O!#;c2!y=+!xp,N!xT&P!y79!sE0!y72!sB0!y72N!y7&P!y7JS!w&&U!y7IW!y73V!y7bR!y7OU!y72!u3/!y7b!w?+O!v{&Q!w^9!sE0!w^2!sB0!w^2O!w^&Q!w^JT!uQ&V!w^IX!w^3W!w^bS!w^OV!w^2!u3/!w^_Q2EfNfPfO!}m+QfP!}m%TfP!}m%UfTfR!#N_:!sZ%!w]&S!x@9R!sE&T!x@6!sB0!x@2R!x@&T!x@JW!v3&Y!x@I[!x@3Z!x@bV!x@OY!x@2!u3/!x@`!w=+S!vy&U!w=6!sB0!w=2S!w=&U!w=JX!u0&Z!w=I\!w=3[!w=bW!w=OZ!w=2!u3/!w=]Q2EfRfT!~2$!|U%UfT!|U%XfT!|U%YfX!#7r8!|U+U!w[&W!ww6V!sB&X!ww6V!ww&X!wwJ[!uj&]!wwI_!ww3^!wwbZ!wwO]!ww2!u3/!ww^!vX%W!vt&Y!vt6W!vt&Y!vtJ\!tg&^!vtI`!vt3_!vtb[!vtO^!vt2!u3/!vt[Q2EfVfX!}F$!{k%YfX!{k%\fX!{k%]f\!#6e8f0Q1qfY!wV&[!wV6Z!wV&\!wVJ_!uI&a!wVIc!wV3b!wVb^!wVOa!wV2!u3/!wV\!vV%[!vV&]!vVJ`!tI&b!vVId!vV3c!vVb_!vVOb!vV2!u3/!vVYQ2EfZf\!|]$!{+%]f\!{+%`f\!{+%af`!#5[8!{+%]!w8&_!w8Jc!u'&e!w8Ig!w83f!w8bb!w8Oe!w82!u3/!w8Z!v6;d!t%&f!v6Ih!v63g!v6bc!v6Of!v62!u3/!v6WQ2Ef^f`!{u$!zF%af`!zF%df`!zF%efd!#4U8f0!vp9f!tc&h!vpIj!vp3i!vpbf!vpOi!vp2g!u3&i!vp^afc!{U$!vp%d!xQ$2GfgfcO2f`!$4]'h!zT%!t[$g00m5S2HQ1Hfi!#:6'n!u@$g00mUS2I!s\$!sG+]!s0+tO2S2J!~Y&yQ2Jg00oBS2K!sW$O1!t5-Q2Hg010kS2L!t54!t8$12]S2MQ!sE0Ag014JS2N!s=1yQ1s!s8&O!#@}+yQ1]!sN/S2OQ!tX21AQ2Mg0167S2P!t6/Q2NQ!s80!t1%P!t18!sN,S2Q!t12g017dS2R!v,%!ts+!s5$O!vV&!su'!sL&Q!sL3!tE,!sI,!s`'!s~'!th-!s$3Q1@fjfifgO3f0!wC+Q1Hfk!w>3!xH-l!xH+l!xH+S!xH,SQ!xC:Q2L!sX%!x>1Q!x9%l!w%2!s8/!x4'l!x48!sN'S2T!x48Q2P!t+4P!t+4P!t+8!sN,S2U!uO4R!ug'!ti&!s5$T!v8&!x&2U!sL3!t@,!sI,!s`'!s~'!tc-!x&5!w[0m!w[+m!w[+V!w[,V!w[?m!w[<m!w[4m!w[4m!w[8!sN'S2W!w[<!t+3P!t+4P!t+8!sN,S2X!w[:V!ti+!s5$W!v8&!w[2X!sL3!t@,!sI,!s`'!s~'!tc-!wY3@fnfmfk!|]%!wc,o!wc+o!wc&!w`+!s=%p!wz+Y!wo?p!wo<p!wo4p!wo4p!wo8!sN'S2Z!wo<!t+3P!t+4P!t+8!sN,S2[!wo:Y!ti+!s5$Z!v,&!wo2[!sL3!t@,!sI,!s`'!s~'!tc-!wo3!wB-q!wB+\!wB?q!wB<q!wB4q!wB4q!wB8!sN'S2]!wB<!t+3P!t+4P!t+8!sN,S2^!wB:\!ti+!s5$!v,'!wB2^!sL3!t@,!sI,!s`'!s~'!tc-!w@1@frfqfo!|1$!wJ+s!wJ&!wG?t!wG<t!wG4t!wG4t!wG8!sN'S2_!wG<!t+3P!t+4P!t+8!sN,S2`!wG9!us%t!z?+a!tx+!ve$_!sD&!wV2`!sL3!tO,!sI,!s`'!s5$a!tr0!wV1!w'1u!w'<u!w'4u!w'4u!w'8!sN'S2b!w'<!t+3P!t+4P!t+8!sN,S2c!w'?u!w'+d!tx+!v:$b!sD&!w'2c!sL3!tO,!sI,!s`'!s5$d!tr0!w%/@fvfufs!#BC02Lfw!w3<x!w34x!w34x!w38!sN'S2e!w3<!t+3P!t+4P!t+8!sN,S2f!w3?x!w3+g!tx+!vB$e!sD&!w32f!sL3!tO,!sI,!s`'!s5$g!tr0!w3/!vd-y!vd4y!vd4y!vd8!sN'S2h!vd<!t+3P!t+4P!t+8!sN,S2i!vd?y!vd+j!tx+!us$h!sD&!vd2i!sL3!tO,!sI,!s`'!s5$j!tr0!vb,@fzfyfw!#7J$!vl'{!vl4{!vl4{!vl8|!uf+k!vl<|!vl4|!vl4|!vl8!t+,l!vl?|!vl+m!tb&!u{&k!sD&!vl2l!sL3!tO,!sI,!s`'!s5$m!tr0O2!v$6}!tz+n!v$<}!v$4}!v$4}!v$8!t+,o!v$?}!v$+p!tb&!u7&n!sD&!v$2o!sL3!tO,!sI,!s`'!s5$p!tr0!tx'@f~f}f{!#>8,2Lp+01@!uU'!v0:p+01A!v33!s;1!v6&!s;&!v95!sT/S2q!v<>!sP+!v?$r!tq&A!uQ'!u'+!st,s!s\,!vW2q!sd32!ts2!sO,!si-!s8$r!uD3!uJ-!v5-B!v57B!v57B!v5;!sT'S2t!v5BB!v5+u!uO&B!v54!st,v!s\,!v52t!sd32v!ts1!sO,!si-!s8$u!uD3!t%%@p+01C!s?$p!yg$!#4g,!sV$D!vF7D!vF7D!vF;!$IB&S2w!vFBE!vF+x!u`&E!vF4!st,y!s\,!vF2w!sd32y!tZ,!vF/w!si/!s8$x!sO1!uH9F!tR+z!uHBF!uH+{!tb&F!uH4!st,|!s\,!uH2z!sd32|!tZ,!uH/z!si/!s8${!sO1!xf-G!s=$p!x&$!#3a,!sT$HO!#3a8!uV2I!uV+}!tp&I!uV4!$G{&S2~!s\,!uV1!tE+!sR+30!sv32~!sJ,!uh-30!s{/!sO$}!sO1!t94!sV%J!u1'31!t9&J!u14J!t]+2!s\,!u1:!sR,3!sv332!sJ,!u1/3!s{/!s8$1!sO1!wq+K!s;$p!w_$3f0!uB3L!uB&!tG&L!u?4L!}h+!sV'!u<:!$Ee&S34!sa&M!ss4!$F1'!sY+!uK/4!t2&!s^/!s8+!tt&!s^/!tU8N!tU+5!tC&N!tU4N!tU1N!tU15!tC&N!tU4N!tU1!s^'!w/%O!s9$p!vB$!w/0!sS%!$Bk'!tQ%P!tc4P!tc1P!tc0!sm+Q!wU1Q!tr4Q!tr1!sG$O2g018>!}E$!sM&RO1!sZ,!s3$!%+e7!s%5_!s/1cO1!s$ES36O2S37fQ!$2p%yg019oS38!tO,O!#6&'n!s;637!#3U0!ug$37!u+$7O1S39!uZ$;_S3!%15'!%0A$3;!s6$!%2/$a!t^'<O2S3=O!#7L0!t]+S!t]7!s;0]!s;,Q!uS%>!to7>Q39O2Q!t8'!y@&T!s`$!wd%!#6<%!tI+U!tI7V!tI7V!tI+?!tI7?!tI3!sy1W!sy7W!sy+@!sy7@!sy/!uB&X!s^$!u0%!#8X&!t2'Y!t27Z!t2+A!t27A!t21!sb1[!sb+B!sb7B!sb,!tl&\!s\$!tZ%!#^;-p+01]!ss&!sp6!sJ+^!sJ'!t#-!#NZ%p+01_!}C+!#N]%!s;1!#N`%!s;&!vS-`!s9$!tS%3fR!sw,a!sw7b!sw7bO!#7-+!sO'c!sO7!uN&!tF$d!s7$!t7%3f0!s`,e!s`7f!x,'!#CY'g!tm2!s;2!#CY,g!uf0h!s9$!t7%!uf'!sM$i!sw7j!sw7j!uf1!s:$k!sO7k!uf-l!s7$!t7%!uf'!sK$m!s`7nO1O2g01<<S3C!s`$!xt&o!xt$g01>GS3Dg01>g!#~w$O2S3EQ3EQ!#9}&g01?GS3F!sE%f0O3S3G!sl%20!yw/!s8'!yt$g01?dS3H!s\/IO2O2S3J!t%+Q3!$b,%!sr'1S3K!sw+3KQ1wQ36O1S3LO2Q!sf%!sc0!xC$!tT0!s8+!v&%!sZ6!#8c/_!s21!s5;_Q1hO!#8aCO1S3M!u5,M!|p$S3N!tT&S3O!tW=!t?5!s85_!s>-iO1S3PO1S3Q!tK,R!tZ1S!s/'T!s</U!tp,U!tR$8O1S3VO2S3W!tx+X!tx@!t`'3SO1S3YO1S3Z!tI1[!t3,[!u}&\!t'+]!t'C_Q3Y!sv/O1S3^!sx,^!sx&_!sx+`!sx4!x8>_!v}4_Q!%G%%3a!tE1!s$3S3b!tU,b!%>+,3c!tZ+d!z%=_!u]3!tN,4Q!tJEe!tJ,e!t&$!|%$fO2S3g!tM+hO!#Ng'S3i!s/'ji292ivpB0129Q3EQ3J!s2-j!v]-!~F'1O3S3!#34%21!~F41!#:U'lQ!~D+!sZ$m!t@%n!sz-k!~D,!uA&o!uA,oQ3LO2S3pQ!sa%!s^0!~,%1!~?41!~?&S3q!s]7!}='3N!sD&S3r!sG1!{l&3W!sG+s!sG1!{$&3\!sG+t!sG1!zO&3_!sG+u!sG1!yA&3c!sG+v!sD-!x;&3g!sD+w!x$/xO!#I4,!wZ'2O3S3!#U?%22!wZ42!wZ+z!wZ,!sZ${O2O2!#I6'!sv+3O3S3!#Sm%23!sv43!sv+}!sv,!sZ$~!w82!sw'4O3S40!x\,4!x\$4!t#,41!x\%42!sx,!s[$3!sx14!#RO%!sh$!xi14!xi'44Q!s]6!xi-!sD7!xf,!sD7!xc,!sD7!x`,!sD7!x],!sD&!sA,!xZ,!sA%!xW-45!vi:5O3S46!vi,!#Ip$47!vi,7!vi&8!vi,!s[$9!tj26!vW&5!vi45!vi+:Q!s]6!vi/!sD6!vi-!sD6!vi-!sD6!vi-!sD6!vi-9!vi/6!vi09!vi3;!|@56O3S4<!va&6!{H46!{H'4=!vc,!sZ$>O!|@87O3S4?!w\,7!w\%@!w\,@!w\&A!sw,!s[$B!xV:8O3S4C!wW&8!wi4!%L^&S4D!sw,!sZ$E!vV2C!wv0!sD6!wv-!sD6!wv-!sD6!wv-!sD6!wv-E!wv/C!wv0E!wv3F!v/89O3S4!#Ca&9!v/4!%It&S4H!v/,!sZ$!#Cq14G!v/0!sD6!v/-!sD6!v/-!sD6!v/-!sD6!v/-I!v//G!v/0I!v/3J!v&3:O3S4K!z&&:!z}4:!z}+L!v&,!sZ$MO!z}8;O3S4!#M7%2;!vz4;!vz+O!sv,!sZ$PO!z|9<O3S4Q!#<^/H!sA/R!v:2Q!w<0!sD6!w<-!sD6!w<-!sD6!w<-R!w</Q!w<0R!w<3S!uN6=O3S4T!uN8!sA$U!sa%V!tO-T!uQ0U!tm2T!uQ0!sD6!uQ-!sD6!uQ-U!uQ/T!uQ0U!uO1W!uL3>O3S4X!yS&>!ye4>!#Up'H!sW/YO!yb8?O3!v>8?!$Of$S4Z!vv6@O3S4[!#B]/H!sA/\!uq2[!vU0!sD6!vU-!sD6!vU-\!vU/[!vU0\!vU1]!u-6AO3S4^!u-8!sA$_!sa%!#KN,4^!u10_!tk2^!u10!sD6!u1-_!u1/^!u10_!u//a!u+3BO3S4b!xL&B!x^4B!x^4!sW$cO!x^8CO3!uv8C!x^'d!vV6DO3S4e!#Gt/H!sA/f!uo2e!v50!sD6!v5-f!v5/e!v50f!v5/g!tf6EO3S4h!tf8!sA$i!sa%!#M/,4h!ti0i!ti2h!ti0i!ti/h!ti0i!tg,k!td3FO3S4l!wd&F!wv4F!wv4!sW$m!wv9GO3!uV8G!wv'n!v66HO3S4o!#LK/H!sA/p!um2o!um0p!um/o!um0p!um,q!tF6IO3S4r!tF8!sA$s!sa%!#NA,4r!tI0s!tI/r!tI0s!tG'u!tD3JO3S4!#CQ&J!w64J!w64!sW$w!w69KO3!u68K!w6'x!un6LO3S4y!#P:/H!sA/z!uM/y!uM0z!uM'{!s~6MO3S4|!s~8!sA$}!sa%~!t%'|!t%0!sD%5!uY4NO3S51!v<&!#sQ32N!vN4!sW$2!vN9OO3!tn8O!vN&53!sX3PO3!#S>/H!s>,!sX%4fMi2:2X9pB012:i2;2X8!s2$;f1f0O2n211100001012!s/$00i2<1H!sK$<i2=2X7!s2$=!sW=!sR'>2X6!s2$>!sRE?2X5!s2$?!sRE@2X!%AQ$@!sREA2X3!s2$A!sR'0!sR<B2X!$el$B!s~EC2X!&#^$C!sRC!s+$!#\5$!#gZ+Q!#gH'!#ZY'3l!#ec6!#[O&3p!#]W&55!sG0!#[G13q!sl'!#]r'5!wK%9S57f0O1Q3n!$h=$i2D1apB112Dep+01kfvO6O4g01@AS58!#j'4O3Q!#jB$lQ3KQ3LQ3DQ3EQ57!s+$5!u_,56!tq-!#^a&!#Z,'3z!#]$6!#P@'2O1O1S59!|J+59!#P@$5:!#[P&5;!sa0!uy%2!#H|32!#H|&5<!t@'!#[}0y!tD,3!tD%=!tD,=!tD&>Q!#[d2!#[W&4!~?44!#K6&5?Q!#[J240Q!#WC&48Q!#Zn;!#W''4:!sK'!#XQ2!#XD-6!u-%!#Sf+5!#Sf%5AQ!#X7;6!vI46!vI+B!s]'!#V+,4<Q!#Tp&4AQ!#UQ1!#UD-!&8^$5C!t\,C!t\&DQ!#U72!#U&'!#Qy'4H!#R}&!#RX0!#RK':!u-4:!u-+E!#PX&!#P3'4K!tg,;!tg%F!tg,F!tg&GQ!#Or1!#Oe'<!t<4!%p&&S5HQ!#OX%!#M3$4VQ!#Jk'4X!tE,?!tE%I!tE,I!tE&JQ!#JU'4ZQ!#Gy$4`Q!#Ey'4b!sl,C!sl%!#rW+5K!sl$Q!#E`'4dQ!#CL$4jQ!#Al'4l!si,G!si%L!si,L!si&!#AS&4nQ!#?_$4tQ!#>G'4v!si,K!si%!#qv+5M!si&!#>-&4xQ!#<Z$4~Q!#;b'51!si,O!si%N!si,N!si%!#;I'53Q54fIpB012:!s+$;!#6^G=!sLH>!sLH?!sLH@!sLH!#9lC!s+$B!srH!#9`b!#7#/!#9`4!#6p&5:!#y?<!si+5<!#:,'O!#9`,P!tQ%S5Qf0O1Q5;!$zw,!#9[$lfwO6O4Q!#9V$!#9?%!#9O'm!#:m+Q1s!#9V&Q!s+$O!uU,5PQ!#9V4!#ke'3}!#9V6!#8%&5>!#pU<3!~P43!~P+R!#9s'S!#9<3!sR%!#8]'44!#9%;5!#9%35!#9%'T!#9%6!#8$&5A!#9%<!#7u'5B!#9%=!#7h-!#8g:7!uw47!uw+U!#8g8!sM%!#en'4D!#8n>9!~_%V!t3+5V!#5f%W!#8n<!#8D'5E!#8nA!#`?'4O!#8\6!#7}15H!#8I;=!u~4!%{h&S5X!#8I?!sT%@!sf4!$SB&S5Y!#8HD!sY%D!sk4!$Lw'!#8GC!sV%H!sh4!$H6'!#8FC!sV%!$Ca32!$Ca'!#8EC!sV%!$@B32!$@B'!#8D1E!~?$!#8D80!#8DG0!#8DG0!#8DG0!#8DG0!#8DG0!#8DG0!#8DG0!#8DQ!#5m/!#8D5!#5m,!#8D:!si+5R!#J{4Z!tN%S5[!#8A$S!#8A3mfx!#8A,!#810!#8H'n!$2,$!#8A&[!uF$!#8A-!#d[-k!#HO25?!#7{6!#|E&42!#8A<!#7[/!#JB8!#fB-!#7}9!#7$'4=!#In7!#6y,!#7k:!#6y'5U!#7k=!#H%&5D!#7k<!#72/!#7Y6!#rT-!#7R<:!#7R$\O!}t'5\!#7R%]!#7R<!#7$/!#7R?!#7,/!#7R4!tr/!#7K9>!#3`3>!#6c'^!#7K?!t'/!#72B!sR/!#6tB!sR/!#6^B!sR/!#6HB!sR-!#621A!|0$!#GP~!#GP~!#GP~!#GP^!#3^/!#5l4!#3^-!#62:!#3^/!#622_!tN%S5`!#Z/$r!#623nfy!#62,!#5s%!#6''oQ3UQ3V!#6'&`!u?$X!uK,5_Q!#6'4!#EQ'5T!#6'7!#WB+!#6';!#WB-!#6':!#og,!#6'9!#E;-!s8+!#G&%a!#G&7!#5K,!#6=:!#5K/!#6=<!#EP%5W!#6=<!#W5/!#6=7!#zd,!#6=3!#Va&5G!#5{<!#5Q/!#5{?!#E^'5X!#5{7!tX-!#5{9?!#5{3?!#5{'b!#5{@!t'-!#5{C!sR-!#5{C!sR-!#5{C!sR-!#5{C!sR,!#5{1=!|$$!#5{~!#5{~!#5{~!#5{^!#3V/!#5{5!#3V,!#5{:!#3V/!#5{2c!tN%S5d!#5{$s!#5{3ofz!#5{,!#5k%!#5{&20!$M0$!#5{&d!u?$]!uK,5cQ!#5{4!#CO/!#VC5!#T<+!#5{;!#T<-!#5{:!#yl,!#5{98!#5{38!#5{'e!#5{7!#51,!#5{:!#51/!#5{<!#Cy%5]!#5{<!#TB/!#5{7!$'a,!#E:<<!#E:$f!ua+5f!#E:%g!#6=<!#5k/!#6=?!#DP'5^!#6=7!tr-!#6=9!#Tw'5Y!#6'@!sq-!#6'C!sR-!#6'C!sR-!#6'C!sR-!#6'C!sR,!#6'1!#xi%!s+$!#6'~!#6'~!#6'~!#6'X!#3^/!#T45!#3^,!#6':!#3^/!#6'2h!tN%S5i!#6'$t!#6'220f{!#6'+!#5s&!#6''1!$[;$!#6'&i!u?$`!uK,5hQ!#6'4!#Qi+a!#E$7!#RT+!#6';!#RT-!#6':!$+a,!#6'99!#6'39!#6''j!#6'7!#59,!#6':!#59/!#6'<!#Cv,!#6':!#Rs/!#6'7!$5N,!#6'<=!#6'$k!ua+5k!#6'%l!#6'<!#5Y/!#6'?!#DX'5b!#6'7!tr-!#6'9!%6;32!%6;'5m!#6=@!t'-!#6=C!sR-!#6=C!sR-!#6=C!sR-!#6=C!sR,!#6=1!$%<$!#6=~!#6=~!#6=~!#6=^!#3p/!#EB5!#3p,!#6=:!#3p/!#6=2n!tN%S5o!#6=$u!#6=31f|!#6=,!#6,%!#6='2!$h{,!#6B&o!uD$d!uP,5!$f01!#Cn05e!#EG7!#RY+!#6B;!#RY-!#6B:!$8U,!#6B9!#5E'4L!#607!#5>,!#60:!#5>/!#60<!#Ct%5g!#60<!#S$/!#607!$@$,!#60<>!#60$p!sR%1]Q5p!$$A%!#6,:!#5[/!#6,?!#DH/!#6,5!to-!#6,9!%B332!%CW'!#6&?!t$-!#6&C!sR-!#6&C!sR-!#6&C!sR-!#6&C!sR,!#6&1!$;G$!#6&~!#6&~!#6&~!#6&^!#3X/!#EA5!#3X,!#6&:!#3X/!#6&2q!tN%S5r!#6&$v!#6&32f}!#6&,!#5r-!#6/'3Q3eQ3f!#6&&r!uD$h!uP,5!$L2-k!#Cm25j!#6&7!#R`+!#6&;!#R`-!#6&:!$G#,!#6&9!$`g-!s8+!$Hh%!#695!#5G,!#69:!#5G/!#69<!#D&%5l!#69<!#R|/!#697!$KN,!#cE4!$9a%5J!#5z<!#5P/!#5z?!#D?'5m!#5z7!tX-!#5z9C!#5z3C!#5zG!t$-!#5zC!sR-!#5zC!sR-!#5zC!sR-!#5zC!sR,!#5z1!~R%!#5z~!#5z~!#5z~!#5z^!#3P/!#5z5!#3P,!#5z:!#3P/!#5z0!tK%!#5t$w!#5t33f~!#5t,!#5_%O3g01B0S5s!&6O&p+028!tH%1C!s3$p+025O2S5t!s;$!'&nJ!t{$!#_V+!'&tES5uO2S5v!t5$!si'5!#bh01dO2S5wQ1gO4S5x!sQ@lO2S5yQ1pO4S5z!sQ$q!sN7sO2S5{Q1uO3S5|!sN/5C!&DB+S5!'NA$x!s%$!&=C/p+02:!&;9$p+02!'Dm2S5~!&=L8p+02!'Ds2p+02!'DvOS6!&?$'!&=U+!t`$O3S61!yY$!&=[F!u0'0O3O3S62!uQ<0O3O1S63!&=jQS64O2S65O2S66O2S67O2S68O2S69O2S6:O2p+020Q5sQ5tQ6:!xJ06Q3M!&m^'Q!'Vx2!%65'!%6;3!s%+!%;U+!s$:!'WY06;!&dE,!tO&U!tO@!tF$!%;50O2O1S6<!s]4!#Af+!tB/!&oy/!tA&[!sb3!#A_,!sb0!s`4^!t{E1!%?<4!%<R$R!vC<1!vG5=!tJ4!#;z'!|l$^Q1jO1S6>O2!taB!%?u-!t43?!uX5b!su'mQ!#=4$!sT,@!sT5e!sT%g01B!tM+n!t43AO4!~Z&!u<%P!u</kO1S6BO2Q3V!{\%!s$'!#6#%9!s^$!{+$1l!tJ,8Q3MQ!ye49!ye,!y7;;!y7D9!y7<;!y7B9Q3^Q!x%49!x%,;O1Q!wy$!w@49Q3bQ!w$49Q3eQ!v^-9!v^,!sq$!vV9!sg-:!v/E<!v/D:!v/<<!v/B:!v/8:!v/,<!v/<:!v/8:!v/2:!v/,<!v/9!y]&!#7b%2!&h:&!sX$!v;E>!v;D=!v;<?!v;B=!v;8=Q!$'b/!v;9=!v;8=!v;2=!v;,?!v;;!se->!u@<@!u@B>!u@8>!u@,@!u@<>!u@8>!u@2>!u@,@!u@7!xS&A!sR$!xS1@!uL<B!uLBA!uL8A!#L'0!uL9A!uL8A!uL2A!uL,C!uL9!sc-B!t\8B!t\,D!t\<B!t\8B!t\2B!t\,D!t\5!w$&E!vW%!w$0D!th8E!th,G!th<E!th8E!th2E!th,G!th7!sa-F!tD,H!tD<F!tD8F!tD2F!tD,H!tD3!v+&I!sN$!v+1H!tP,J!tP<I!tP8I!tP2I!tP,K!tP5!s_-J!su8J!su2J!su,L!su1!uE&M!u'%!uE0L!t%8M!t%2M!t%,O!t%3!s]-N!s]2N!s],P!s]/!t^&Q!sJ$!t^1P!si2Q!si,S!si05s!s[,Q!#>k7Q!#8MDT!#8M4S6CO4S6D!sq3!#3k9!sh4S6EO4S6F!sf3!|Q%S6G!s?2!yd+T!yd&S6H!yg$S6I!sj3!wp%S6J!s?3!vQ%S6K!vT5T!vT&S6L!vW$S6MO2S6NO2S6OO2S6PO2S6QO2S6RO2g01D3S6S!wT'p+02R!w%-fIp+01^p+01]fQ!#Rt%PQ3Mg01EgS6Tg01FGS6UQ6;O1O1O3eO:Q5sQ6DQ6RQ!t#9UQ6CfE!t#-P!t#,UQ6TQ6UQ6C!su1FQ6Q!su:[Q6EfA!su-O!su,[!su'E!su1GQ6P!su:^Q6=f=!su-N!su,^!su'=!su1IQ6O!su9!xK$f9!su,g01H3S6V!sx%!xy,1s!sR$TQ1SO1S6WfRg01ImS6X!%nI%!xr$y!%b'9!s%V_!s%:!sA>!s%5!%S]$6Y!#Lm3!s$&S6!#OQ'S6[!sL;!s$E!%qH-S6\Q1y!s8,!v1~!v1&_Q6ZO1S6]!twE!s$AS6^O2O2S6_Q1xQ1Xg01K^S6`O1Q10Q!+5E$1LJS6aQ1xf!ub$bg01LhS6cQ1x!sE$MFS6dg01MjS6e!s;'NUS6fg01O4S6gQ6gg01OTS6hg01P4S6iQ1xg01P_S6j!tH$5O2S6kg01QBS6lg01QiS6mQ1xQ!s<$RLS6n!s4$>O2O3S6oO4g01RoS6pO7g01SOQ!tK&Q6hO2S6qg01T1f0f2g01TcS6rg01U=S6sg01U]S6tO2Q21Q!s6$V=f0f2O2Q6tO3dg01Vi!td$nf1O3O4S6ui2E4__ffpB212Ei2F8__varmap!s8$Fi2G5__wit!s5$Gi2H4__x!#ta$!%5-$yf0Q1]f0!#6b%vO2pB112Hf!#lC&V!wW%wi2I7__arith!ss$I!s+$<Q!}/,!wt'Q!wo/Q6bQ!w[&Q6d!v+,fQ!wG$Q6hQ!w=$Q!vu&oQ!vp%39O2S6xO3Q6l!sB'k!sB&1sO2S6yO3S6zO4Q6pO7Q6qQ6u!u}%!uq%!uh%!u`/Q1]Q6v!%z/$!ui$!sn%{!ui'Q6w!uP>!uM1g01WHS6|!uD&!uWH!u2%nO2S6}!uL$x!u3B!u&$n!u#$f0!ti/S6~O9!#6m'!#5f$6UQ6?!|M$!#6m'JQ6N!#7d9bQ6@f5!#7d,M!#7d+b!su'@!su1KQ6M!su:eQ6Af1!su-L!su,e!su'A!su+g01Wf!#8L-LQ3Vf0!sa$!yZAg01YYS70!w-7g01Z=S71!wJ9!wa@y!wV$k!wV&g01ZaS72!soVz!so$!xX%!#6m1rO1S73!#59'74O2S75!xq+!yQF^!#7EY3PO1!s$GS76O2S77!v'0S78O7!v2$[ES79Q6gO1Q!v::!wBX}!~@66BO2O3S7:!v=I!sc$7:!#3A&VO2!#3>$!v}+!shC!uj%!t=+O7O8!#3XE!#?O$sf0!#z8'6{Q74!#p`$76f0O2S7;O2!sE&!&2e']f!#ER%7<O!#xf&7<!u-$!se$!sg'Q7<O!#iz0Hf0!#F>%UO1fWO2!~t%O7O4!s$/!#Jg%T!|l$O2ei2J2C!%Ey$Ji2K2C!%ET$K!#t/'0!#s~%!#t/1i2L2C!%A/$L!#t[1!sR6M2C!$>7$M!sREN2C!#qv$N!sREO2C!%ET$O!sREP2C!#mV$P!sREQ2C!#;P$Q!sR=Q5sQ5vQ69g01[gS7=Q1;Q5up+01eQ!s4%!#tc@8!$&:,!#M@&p+01hO!'qP@p+01a!t01!t#17!t#&:!t#2g!s62cO!'kL:!#6m$7=!t$36!#yV+!sp0f!s62b!s62^O!'eM4p+01Y!#9'+4!t-$p!#v5$!#v2+!sk-e!s62a!s62]!s6,LQ!&;E$YO2!#c//3O3S7>p!&;i&Bp+01AQ!#Ji$4!tE-36!s3-6T!+OFU!s%:W!#6iD!s$3f8!#B#lk!#7f/!#APFf0f0!#D#,!yo+O1S7?!#AJ=!#Ctc!#CX'dO2S7@O3S7A!#8]536O2S7BO3S7C!#CwPf0!t&&D!s3%!sp%E!#Cy'!uU@!uR3!#CtO}Q6lQ7@!#CiH1d!#Ci2!#Cf'4!zc16UQ7>!yJ$3eO:!#8?'5sQ5xQ68!|y95wQ!&>C$T!{wC5wQ6W!zKt7A!zKPQ7D!wgI!z>c7AQ!#K%&!yoSQ7D!#Jh$!yc>!#Hs+4!vw$!x+$1g!x++!w|$zQ67!w|:yQ1pp+01P!w|Dy!#4n&N!#3Sx!}d2l!#B|$F!xDQ!}D%lO2S7G!xN~!xN/F!#Ga,!&;I$7H!x^[G!sl,Q!#3H~!#3H1H!#3HI!tj'!#3M;!y;%6UQ1p!z@1|Q66g01\AS7I!z=/{Q1up+01L!z8&!waM!#N^8Q78Q!#J_&!#H\E!#U2'!#HZF7;!#GY%1]f!$6C$!#G^3!#:t'fT!#G^&!vB&7!u}$}Q65Q!ux1!$6o'p+0!se$1Ag01^3S7J!#[p$^QS7K!}B/:Q!&XD+!#a'$7L!#IG$x!to+!#_oS!#_7DS7Mf0O2O2i2R1z!v5$Rg01^nS7N!tm/9O2Q!+_@%xQ39Q1nO3S7OO1!s9&!#D#,]g01_OS7PQ39Q!u[+9!sl&O2!'Fy$!s:1!$8x&g01_lS7Q!sG2Q1{!#Wv&S7!#M#,!sp+:!sO&S7S!sT%7S!t$&!s~+`SS7T!sU2Q1{!uC&!#q-$!s4$!s{+;!s{+!%%R%7U!$0{$!s{,a:S7V!sU2Q7O!v3&!us+<!t>+n!u`-a`S7W!sH3!sc+!tU+=!sc+!s5'!sj'!t/,!sJ,!s_->!s;-7!%-P,!$Iw$!x<+1s!x<&XO1S7Y!tM'!$#n'1]Q7PQ1sQ7K!s</!%u$%H!s:4!tl,Q!sB2!x5&1sO2S7Z!x50!sO%!$ig'7[!x5&[!}I0Q7T!sP2!sy$!u7$2S7\!x3&1s!sy,!&vh'7]!x3&]!x30Q7V!sP2Q7X!x-,!sA%!$ML'!x-,Q7W!sC3!s^+!tK+!%P@'!s5+!x%/!sJ2!s_/!+@`+!x%$!x>%!&sA&Q!wk+!s>%G!wk2!s<-s!}#1G!wk8!sB1Q!w`2!sD%!%Qp&S7^!w`&^!w`4!sP1Q!wU2!sD%!&rQ'7_!wU&_!wU4!sP1!wU0!sA%J!wU9!sC2!wU/!sA%K!s^+!s5'!|X5K!wU1!s;%!&p_+xf5Q6rg01bFS7`g01blS7a!{<'!v\$eS7bO!$F/$!+kH&!sA$f=Q!s?'!v{$!+\m${f8!sF'EQ6rQ7`Q!sv%!#6'%7Re!sZ/@!sZ%@!sE'!#<J-g01cMQ3;Q3<!|z+3;O2S7c!x=&!s?/=!w9'S7d!u{&!sK&!sY$eg01d5S7fg01dQ!s|%f!vN$0000i2S2HapB012SQ7eQ7f!sc'=!#<,/Sf1!uK1!#]k$7ceO1Q7dp-!$Ik,!s%0IQ6`g01e5g01eaS7g!#;}$fJS7h!s1%g3!s-&T!#C$'ig01h2S7!#q9$UO2O3Q!s`$Q!s9&TO2!s71SO2S7kQ!sz$Q7i!s='!#G6%2S7l!#Uo&g01h[S7mQ!tY'iGS7n!s1%j!u<$!#8y$o!sj'NO2S7p!tP3V!tP,k!s@1OO2S7qQ!sz$Q7oQ!tI,!tK$jYS7rO2O2S7s!v=%Q!s/~!s/~!s/~!#E/%!vV,!s$Y!#qa,kES7t!wW$!s+-!#y3$6O2f7!#Hg&O4f2!sD07O2f4!sD,O4f1!sF'!s:%f3!sP&5O2O4O4!#G%C!#nx:kcS7u!#j\Uyg01lGS7vQ6}!#GV&6!#H5H!#{&%_!}/+wQ7v!#MP$g01lnS7!}{$6y!sP'f!#jv$!s3%4!s]+yO3!#Hx+!#m8'!uv:1!uv:mQS7z!sB7f9O6!u>H7O2S7{g01n5S7|!#v\+O7!tcD!s=:!wVWxQ!wQW!wA-Q!w<&xQ6kO3Q7{!v|N!#oJFw!st&S7}!v6D!#uXVm!wY,6YO2S7~Q6yO3S80!tM0!#TmGwQ7BO3S81!sa$~!x?M!u/V!tn%!yb&hO2S82!tyN82!u\&3!ty~!ty+!v-$!tnJ!t`&w!v[~!v[+!#zEN!$4U>S84O2S8!#{cv!s%+_!s%Q!#}P+!s$[S86O2S87!y7~!y7+!xb$!v^J!t`%!yd+!t`E!#3l@y!#5W/!#[7Om!x=,7MO2Q6k!#5R,!s$5!#[\@i2T4__x!#uB$Ti2U4__x!#y>$Ui2V4__x!#tR$Vi2W4__x!#zZ$Wi2X4__x!#{<$Xi2Y4__x!#{v$Yi2Z4__p!#y+$Z!#Fu;7Xg01n\S88!#H`%!$iN&!#OE&f7O2f!#N}-1Af8Q1{f6!#JN'OQ!sd25!sd&39f3O2f8!sd/yQ76f5!$#l'1]!#KT%S89!,5L$!s:$6Q36!s`&!sP-9!sP$f8O2S8:Q1yQ89f9!sI18!s_%9O2Q8:!s?/;!#Me$8!$%%%86f;O2O2S8;Q8;!u-&:!'`>%!#^;&7Mf:O!#`+-!s+Y12H!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!'54&fFO2f9fF!$%z+!#TW%UO!&JN&UO1f8fGf>f5fLfofsftfxf[fc!#y`$B!#ao$i2[7__sat16!s7$[i2\!s7&5!s7$\!s=']3H14!s3$]i2^2H!#et$^i2_2H!sQ%_i2`3H1!s?%`i2a2r1!s2$ai2b2q!s2%bi2c3H13!s3$ci2d3H1!#cK$di2e3H1!sM%e!sk'f2H9!s2$fi2g2r!t'%gi2h2q!s2%hi2i2H8!s2$ii2j2H7!s2$ji2k2H!uL%k!tn'l2H!u:%li2m1r!s1$mi2n1q!s1$ni2o2H!tj%oi2p2H!ti%pi2q2H!th%!sP%^!s+$<g01o!$w4&8O1Q7LO2g01oY!s:0!#jjs!#3a%LO!#<$+!#jr?7L!#jm33O6!{1&5CO2e!#ga$60Q64!~]'!$w2&5~Q27g020BS8<p!$vZ&f3f2O5!#U_&!$xG&!#`\+3!sP+O3S8=!#U>$8=!sQ2!$7oL6!#:0@>O2O2O2g022>!$v^%=!$v^+@f7f6O3S8?O1S8@O1Q1>!$w/$f0!,D>$f6O2O3i2r1opB012rf2p+02>Q8@O1S8Ag022ZS8Bp+02!u{$!t1&!uB%@!#tl$8?p+01Jf@!#my4!#m|4!#N\-2O2S8Cf!xz+O!#N=D!$9WVzQ6lQ7y!#<;G7yQ7|!#v-28>O2S8D!#:k+!#<Q,!t_Wk!t_T!#uD'!#p\D!#;v$S8E!wG'!zi$6{f1!#]J$1!#wn$!yQ'!sF%f1f!s2${f2!#q8$3!+RN%!#7V4S8Ff0!yw&B!,<u$S8!%,i&BO1f2O3!}%-^!y'0!#<a0!#V/$m!#Yw0Q!#Z9+lQ7pO3O3Q7rO2!sU:R!#\:2P!s7,q!sf&!sh+!#W?+!zN2!zT/3O2f3!#VP,1Q8C!zX\!#Rr95!#RrI6O2S8H!#5R+6^O!#CnL!zZX!#Nw&6y!$N9%k!#I;Hk!|F,7wQ!|;:!#EfU!#MB%H!#Ef2!uj;}!}Qa}!ujSg024dQ!#Fv'3;O2Q1:!ut-!#FlH!}l%!#F\$!#Et$S8I!|<1Af3Q1yf2!xs%2!#9z'f2!#D0$!~>/2!~>-!sJ$3!#D1$!$Er+4!sh,nf4O2S8JQ1{f4!#{I,9O1!~c2!#CMHZS8Kf0Q6!+3#,!~},Q8Gf1f2fTf\O8!#3--O:O!#ua$>Q8A!#:<%5O2O3p+01Mf8f7f6f5f4f0f2O7i2s2Hb!s`$s!#=q$i2t2N!&<6$t!s+$si2u2Hp!s2$ui2v2H!%vK$!'?E$!#JZ$!#JR$!+K8,61p+01Gf3f2f1f0!$jY$!%4`=!%4H-;Q!%45;!w1$AQ!w&'!,[T$Q!%5H'2Q2<f4O1O3!t10!#nz-~f5!wU%!s\,4!%5~%>f5!+L^-p+02<!#>C+!sD'!+Ld8!t5&!xu%5!yX%5!tn43Q2<!tN$!tn?6!tn35!%9K,!tn=!sD'!+NT:f0!to,6!to%6!to45Q2<f7!toB8!to37!to&Af8!to3?!to,!sD'!v_=!st%6Q2<!t2$!tR?9!tR38!tR&Bf9!tR3@!tR,!sD'!tR7!x109O2S8LQ1{f9!vC47Q2<!tO$!to?:!to39!to&Cf:!to>!sD'!x4>!uf+<!t3$!tS?<!tS3;!tS&Ef<!tS3C!tS,!sD'!vD9!t<<=!t<3<!t<&Ff=!t<3D!t<,!sD'!t<5!wX0!#Iz$f=!wU4;Q2<!tJ$!v$?>!tj3=!tj&Gf>!tj>!sD'!|c?!t<6?!t<3>!t<&Hf?!t<3F!t<,!sD'!t</!uz0!#:9+~f@!t23?!t2&If@f1!t21G!t2,!sD'!t2,!t00A!t0%A!w+4?Q2<fA!w+BB!tb3A!tb&KfB!un3H!tb,!sD'!#4i@!,lq'!t66B!t6&LfCf4!t61J!t6,!sD'!ur1!sh%C!sh&MfDf5!sh1K!sh,!sD'!sh'!vZ0E!vZ%E!vZ4CQ2<fE!vZBF!uJ3E!t`&OfF!vZ3L!t`,!sD'!#37C!su/7!su1N!su,PfGf8!uW/5s!uW,H!uW%H!uW4FQ2<fHO1O3S8M!uZ>I!uZ3H!tc&RfI!uZ3O!tc,!sD'!uZ5S8NO2S8OO2fAQ5sQ8MQ8Of=Q7=Q1xQ8Nf9!u7&!#7r'~!tv$!tS0G!tS&QfHf9O3O3S8P!v;8!sG&S8Q!tY+S8RO2f5!tJ$PQ8Rf1Q!#X4$!sR$fAf5!#X44!'uW'8Q!vo$Q8Q!sC1!#EJ'7J!tS&P!v'1:O3S8SO1S8T!#W31DO!#fY$rf1!vc%!sH$!#Vw$Np!$n,&O!t;&R!#Vw%Sp+01\fR!#Vw08EQ!#QZ,TfKf<O3S8U!sc&T!#QZAQ8IQ!#F?:!tc$Uf1f2fffn!#F?4!#Ea$!$e_+!uJ$si2w2HF!s2$w!%[F'!$eI$!%ZR8u!sLH5!sL%i2x1x!%\?012x!sQ+i2y2H!%x%$y!%\kGv!sL?212Di2z3Hi!sy%!$EB$!#j}$!$h/$6!$hY0O4i2{2D!v8%{i2|2D!#de$|i2}2D!#bu$}i2~2D!wY%~i302D2pB2130i312D1!s2$1i322DD!s2$2i332DS!s2$3i342DF!s2$4i352G!t\$35i363G7i!s3$6!vo2!$g44373G7s!sS$7!uw2!sS-i382G5!sL$8i393G5!t-%9!t-E:3G5!t-%:!t-?;3GL!yM$3;i3<3GL!{~$3<!sZ=!t/'=3GL2!sS$=!sSE>3GL1!sS$>!sS?212<!'r0%Rp+01Qp+01OO3ei3?3G1!sh%?i3@3G1!t&$3!%d5+!v$<A2G9!sR$!&f`Ci3B2G!ym$3B!sRC!sL$5!tL+!sx<C2G6!sR$C!sxH8!sxED2G!wx%D!uFEE2G!x?%E!sREF2G!x>%F!sREG2G!wS%G!x=Ci3H2UT!sR$Hi3I2WM!s2$Ii3J2MU!s2$Ji3K2LV!s2$Ki3L2FL!s2$!$rbD3M3D!$q7$3M!u'EN3D!$q8$3!$rdD3O3NGC!sS$O!t$EP3LOG!sS$P!sSEQ2HS!sR$Q!s8$0!sX2!#6P3!s+$1!sLH2!sLH3!sLC!v<ER2CE!u:$R!ufES1!v9%S!sQET1W!sQ$Ti3U2m'!s2$Ui3V1m!s1$Vi3W2LB!s2$Wi3X1!y>%Xo").
Qed.

(* [comment removed for export] *)
Lemma afake_blocks : forall L LB LB' m,
  AFAKE L LB m -> (forall c F n, In (FKB c F n) LB' <-> In (FKB c F n) LB) -> AFAKE L LB' m.
Proof.
  intros L LB LB' m (G & CE & HS & LOG & NGC & DC1 & DC2 & FL & LV) EQ.
  split; [exact G|]. split; [exact CE|]. split; [exact HS|]. split; [exact LOG|]. split; [exact NGC|].
  split; [exact DC1|]. split; [exact DC2|]. split.
  - intros c pos b Hc Hp Hb NZ. apply (proj2 (EQ _ _ _)). eapply FL; eauto.
  - intros c F n Hin. apply LV. apply (proj1 (EQ _ _ _)). exact Hin.
Qed.

Lemma afake_heap_cons : forall L LB m p A n, AFAKE L LB m <-> AFAKE L (HB p A n :: LB) m.
Proof.
  intros L LB m p A n. split; intros H; eapply afake_blocks; [exact H| | exact H|]; intros c F k; cbn; split; intros X;
    [destruct X as [X|X]; [discriminate| exact X] | right; exact X | right; exact X | destruct X as [X|X]; [discriminate| exact X]].
Qed.

(* [comment removed for export] *)
Lemma fk_frame_al64 : forall L c pos, al_fake L mod 4096 = 0 -> 0 <= c -> fk_frame L c pos mod 64 = 0.
Proof.
  intros L c pos AL Hc. unfold fk_frame, fk_frames, fk_fsize.
  assert (E : 2 ^ (6 + c) = 64 * 2 ^ c) by (rewrite Z.pow_add_r by lia; reflexivity). rewrite E.
  replace (al_fake L + 36864 + c * 1048576 + pos * (64 * 2 ^ c))
     with (al_fake L + 64 * (576 + c * 16384 + pos * 2 ^ c)) by lia.
  rewrite Z.add_mod by lia. rewrite Z.mul_comm, Z.mod_mul by lia.
  replace (al_fake L mod 64) with 0; [reflexivity|].
  symmetry. apply Z.mod_divide; [lia|]. apply Z.mod_divide in AL; [|lia].
  destruct AL as [k Hk]. exists (k * 64). lia.
Qed.

Lemma afake_lb : forall L LB m c F n, AFAKE L LB m -> In (FKB c F n) LB ->
  0 <= c < FK_NCLS /\ n = fk_fsize c /\ 0 < n /\ F mod 64 = 0
  /\ al_fake L + 36864 <= F /\ F + n <= al_fake L + FAKESZ
  /\ ablk F (F + n) /\ F + n <= ATOP                                  (* [comment removed for export] *)
  /\ exists pos, 0 <= pos < fk_nframes c /\ F = fk_frame L c pos /\ fflag L c F = fk_flag L c pos
     /\ al_fake L + 4096 <= fflag L c F < al_fake L + 36864.
Proof.
  intros L LB m c F n (G & _ & _ & _ & _ & _ & _ & _ & LV) Hin.
  destruct (LV c F n Hin) as (Hc & Hn & pos & Hp & HF & _). pose proof (fk_frame_range L c pos Hc Hp) as (R1 & R2 & R3 & R4).
  destruct G as (G1 & G2 & G3 & _). pose proof (ablk_lin _ _ G2) as (GL1 & GL2 & GL3 & GL4). unfold AIMG_HI in GL1. pose proof (fk_fsize_pos c ltac:(lia)).
  pose proof (fk_frame_al64 L c pos G1 ltac:(lia)). pose proof (fflag_frame L c pos ltac:(lia)).
  pose proof (fk_flag_range L c pos Hc Hp). unfold FAKESZ in *. subst F n.
  repeat lazymatch goal with |- _ /\ _ => split end; try lia.
  { eapply ablk_sub; [exact G2 | lia | lia]. }
  exists pos. repeat split; lia.
Qed.

(* [comment removed for export] *)
Lemma afake_lb_disjoint : forall L LB m c1 F1 n1 c2 F2 n2,
  AFAKE L LB m -> In (FKB c1 F1 n1) LB -> In (FKB c2 F2 n2) LB -> FKB c1 F1 n1 <> FKB c2 F2 n2 ->
  F1 + n1 <= F2 \/ F2 + n2 <= F1.
Proof.
  intros L LB m c1 F1 n1 c2 F2 n2 AF H1 H2 NE.
  destruct AF as (G & _ & _ & _ & _ & _ & _ & _ & LV).
  destruct (LV _ _ _ H1) as (C1 & N1 & p1 & P1 & E1 & _). destruct (LV _ _ _ H2) as (C2 & N2 & p2 & P2 & E2 & _). subst.
  apply fk_frames_disjoint; try assumption. intros E. injection E as <- <-. apply NE. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma afake_flag : forall L LB m c F n, AFAKE L LB m -> In (FKB c F n) LB ->
  rw_cells bsegs m (fflag L c F) [C1 (Z_to_bv 8 1)].
Proof.
  intros L LB m c F n AF Hin. pose proof (afake_lb L LB m c F n AF Hin) as (Hc & _ & _ & _ & _ & _ & _ & _ & pos & Hp & HF & EF & FR).
  destruct AF as (G & _ & _ & _ & _ & DC1 & _ & _ & LV). destruct (LV _ _ _ Hin) as (_ & _ & pos' & Hp' & HF' & B1).
  assert (pos' = pos) as ->.
  { subst F. unfold fk_frame in HF'. pose proof (fk_fsize_pos c ltac:(lia)). nia. }
  rewrite EF. destruct G as (G1 & G2 & G3 & _). pose proof (ablk_lin _ _ G2) as (GL1 & GL2 & GL3 & GL4). unfold AIMG_HI in GL1. unfold FAKESZ in *.
  (* [comment removed for export] *)
  destruct (dc_split m (al_fake L + 4096) (fk_flag L c pos - (al_fake L + 4096)) (11571200 - 4096 - (fk_flag L c pos - (al_fake L + 4096))) ltac:(replace (fk_flag L c pos - (al_fake L + 4096) + (11571200 - 4096 - (fk_flag L c pos - (al_fake L + 4096)))) with (FAKESZ - 4096) by (unfold FAKESZ; lia); exact DC1) ltac:(lia) ltac:(lia)) as [_ D2].
  replace (al_fake L + 4096 + (fk_flag L c pos - (al_fake L + 4096))) with (fk_flag L c pos) in D2 by lia.
  destruct (dc_split m (fk_flag L c pos) 1 (11571200 - 4096 - (fk_flag L c pos - (al_fake L + 4096)) - 1) ltac:(replace (1 + (11571200 - 4096 - (fk_flag L c pos - (al_fake L + 4096)) - 1)) with (11571200 - 4096 - (fk_flag L c pos - (al_fake L + 4096))) by lia; exact D2) ltac:(lia) ltac:(lia)) as [D3 _].
  destruct (c1_of_dc m _ D3) as [b Hb].
  assert (b = Z_to_bv 8 1) as ->.
  { destruct Hb as [[WF [B0 [B1' BR]]] WR]. specialize (BR 0%nat ltac:(cbn; lia)). cbn in BR. rewrite Z.add_0_r in BR.
    unfold mrd in BR. rewrite B1 in BR. congruence. }
  exact Hb.
Qed.

(* [comment removed for export] *)
Lemma afake_release : forall L LB m c F n,
  AFAKE L (FKB c F n :: LB) m -> ~ In (FKB c F n) LB ->
  AFAKE L LB (write_to_mem m (wa (fflag L c F)) [Z_to_bv 8 0]).
Proof.
  intros L LB m c F n AF NI.
  pose proof (afake_lb L _ m c F n AF ltac:(left; reflexivity)) as (Hc & Hn & Npos & _ & _ & _ & _ & _ & pos & Hp & HF & EF & FR).
  pose proof (afake_flag L _ m c F n AF ltac:(left; reflexivity)) as FB. rewrite EF in FB |- *.
  destruct AF as (G & CE & HS & LOG & NGC & DC1 & DC2 & FL & LV). destruct G as (G1 & G2 & G3 & Grest). pose proof (ablk_lin _ _ G2) as (GL1 & GL2 & GL3 & GL4). unfold AIMG_HI in GL1.
  pose proof Grest as (_ & _ & _ & (_ & G7i & _) & _). unfold iclr, AIMG_LO, AIMG_HI in G7i. unfold FAKESZ in *.
  set (m' := write_to_mem m (wa (fk_flag L c pos)) [Z_to_bv 8 0]).
  assert (MU : munch [(fk_flag L c pos, fk_flag L c pos + 1)] m m').
  { subst m'. apply munch_write; [apply munch_refl| lia| cbn; lia| cbn; lia]. }
  assert (WM : wmono bsegs m m') by (subst m'; apply wmono_write, wmono_refl).
  assert (OUT : forall a, 0 <= a < 2^64 -> a <> fk_flag L c pos -> m' (wa a) = m (wa a)).
  { intros a Ha NE. apply MU. rewrite wa_unsigned by lia. cbn. lia. }
  assert (AT : m' (wa (fk_flag L c pos)) = Some (Z_to_bv 8 0)).
  { subst m'. rewrite write_to_mem_spec by (cbn; lia). rewrite wa_unsigned by lia.
    replace (fk_flag L c pos <=? fk_flag L c pos) with true by (symmetry; apply Z.leb_refl).
    cbn [length andb]. rewrite Z.sub_diag.
    replace (fk_flag L c pos <? fk_flag L c pos + Z.of_nat 1) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
  split; [exact (conj G1 (conj G2 (conj G3 Grest)))|].
  split.
  { destruct CE as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8). unfold afake_cells.
    repeat lazymatch goal with |- _ /\ _ => split end;
      try (eapply rw_cells_transport; [eassumption| exact MU| exact WM| cbn; lia]).
    eapply dc_at_any2; [exact X8| exact WM| clear -G7i; lia]. }
  split.
  { destruct HS as (h0 & h1 & h2 & hs & HS). exists h0, h1, h2, hs. eapply rw_cells_transport; [exact HS| exact MU| exact WM| cbn; lia]. }
  split; [eapply rw_cells_transport; [exact LOG| exact MU| exact WM| cbn; lia]|].
  split; [eapply rw_cells_transport; [exact NGC| exact MU| exact WM| cbn; lia]|].
  split; [eapply dc_at_any; [exact DC1| exact WM| lia]|].
  split.
  { eapply dc_at_any; [exact DC2| exact WM|]. unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations; lia. }
  split.
  - intros c' pos' b Hc' Hp' Hb NZ.
    destruct (Z.eq_dec (fk_flag L c' pos') (fk_flag L c pos)) as [EQ|NE].
    + exfalso. rewrite EQ, AT in Hb. congruence.
    + pose proof (fk_flag_range L c' pos' Hc' Hp'). rewrite OUT in Hb by lia.
      destruct (FL c' pos' b Hc' Hp' Hb NZ) as [E|IN]; [|exact IN].
      exfalso. injection E as <- EF' _. apply NE. subst F. unfold fk_frame in EF'. pose proof (fk_fsize_pos c ltac:(lia)).
      assert (pos' = pos).   (* [comment removed for export] *)
      { match goal with HS : 0 < fk_fsize c |- _ => apply (Z.mul_cancel_r pos' pos (fk_fsize c)); [clear - HS; lia | clear - EF'; lia] end. }
      subst pos'. reflexivity.
  - intros c' F' n' Hin. destruct (LV c' F' n' ltac:(right; exact Hin)) as (Hc' & Hn' & pos' & Hp' & HF' & B1).
    split; [exact Hc'|]. split; [exact Hn'|]. exists pos'. split; [exact Hp'|]. split; [exact HF'|].
    destruct (Z.eq_dec (fk_flag L c' pos') (fk_flag L c pos)) as [EQ|NE].
    + exfalso. apply NI.
      destruct (Z.eq_dec c' c) as [EC|NC]; [| exfalso; refine (fk_flags_disjoint L c' pos' c pos Hc' Hp' Hc Hp _ EQ); congruence].
      destruct (Z.eq_dec pos' pos) as [EP|NP]; [| exfalso; refine (fk_flags_disjoint L c' pos' c pos Hc' Hp' Hc Hp _ EQ); congruence].
      subst c' pos'. rewrite HF, Hn. rewrite <- HF', <- Hn'. exact Hin.
    + pose proof (fk_flag_range L c' pos' Hc' Hp'). rewrite OUT by lia. exact B1.
Qed.
End CANSEC2.
(* [comment removed for export] *)
