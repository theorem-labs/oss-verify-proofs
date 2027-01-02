(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/A/RT_malsec_art.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 19 of its 378 lines of code are new or changed and 13 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit R_sizeclass R_cache_defs R_prim_defs
  R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc R_asan_defs
  RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_freelift RT_geo0 RT_fkit RT_freeA RT_malart RT_maltail RT_malcore_p RT_sys_stmt
  RT_vis RT_malsec_state RT_malsec_front RT_malsec_front2 RT_malsec_rev RT_malsec_B RT_malsec_T RT_malsec_wf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_malsec_art () := KReplay.lz_vm "##OZI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A8RT_state3l_T!sqlay!u$<3addK!uc?2!sD=8positive!sKI3!uF_3Lib5Frame=disjoint_from!tG,4Init9Datatypes4list02I!sF<prod00K!sFA1!uOG1!tSB1C:!x7_=RT_malsec_art9MalSecArt6ms_geo!uX25Logic3and00!yWeiface8SEGTOP_A!zOj4smsz!srj7l_ACEIL!sua6Shadow3SHB!soh4shad!}&=pow!}&@3!xB82or!xAg!vU$5l_PAB!ssmDN!ssnSS!ssb<R_cache_defs4INS!#6Ia;!}8,T3W_S!we84True!wgc!t8/8sl_apart!vxk!sspl_TCX!zLnR!}0cLayout?K_LOW_SHADOW_lo!s{h@K_HIGH!s|'hiK!#6r;1I4!~T&9micromega:ZM!s1';!~i%!tW$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!#:T;3nat!sEC1!u2N1I!#;f@!u~76VarMap1t03!sD@2!sD@!wT7!sD,!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!w88!t|34K!t|L!su77EnvRing5PExpr!w@8!sI2!zUE3Op203K!urA!#Ax<6option!t78!ut36!sJF3!wk<8B!sJ&!sH6!{@-CZ!sT$Checker_sound!~m82eq!{`?bool!#EU>!sF$1I!t$;0!ttA=!tt0C!{l<4fin!#Iv@!y>F1!#@x;>pow_pos_nonneg!#MN=t!sB<:pow!sf&!tYE7!uB>N!#5&3!#=O-1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Section FKitX.
Variables (Σ : rtsA) (W : list ivl) (TZ IZ : list ivl).
Hypothesis HG : geo_ok Σ.
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
Hypothesis HW_img : forall a n, 0x10000 <= a -> a + n <= SEGTOP_A -> disjoint_from IZ a n -> disjoint_from W a n.
Hypothesis HW_T : forall a n, T <= a -> a + n <= T + 4096 -> disjoint_from TZ a n -> disjoint_from W a n.
Hypothesis HW_grantx : forall i b gn a n, nth_error (startup_grants L) i = Some (b, gn) -> (i = 3 \/ i = 4 \/ i = 5)%nat ->
  b <= a -> a + n <= b + gn -> disjoint_from W a n.
Hypothesis HW_fshad : forall a n, shad (l_FSB L) <= a -> a + n <= shad (l_FSB L + 0xb09000) -> disjoint_from W a n.

Lemma kvx_consts : Forall (fun r => disjoint_from IZ (fst r) (snd r - fst r)) CONSTS_LITS -> disjoint_from TZ T 0x30 ->
  forall x, in_rngs (consts_rngs L) x -> x <> T + 0xc60 -> outside W x.
Proof using HW_img HW_T HW_grantx.
  intros HZ HTZ x Hx Hne. unfold in_rngs in Hx. apply Exists_exists in Hx as (r & Hr & Hrx). cbv beta in Hrx.
  destruct (consts_rngs_kind L r Hr) as [Hl|[(H1 & H2)|[Er|(H1 & H2)]]].
  - pose proof (proj1 (Forall_forall _ _) HZ r Hl) as Dr.
    assert (Hrng : 0x10000 <= fst r /\ snd r <= SEGTOP_A) by (unfold CONSTS_LITS in Hl; repeat (destruct Hl as [<-|Hl]; [cbn; unfold SEGTOP_A; lia|]); destruct Hl).
    apply (disjoint_outside W (fst r) (snd r - fst r)); [apply HW_img; [lia | lia | exact Dr] | lia].
  - apply (disjoint_outside W x 1); [apply HW_T; [lia | lia | exact (dsj_sub TZ T 0x30 x 1 HTZ ltac:(lia) ltac:(lia))] | lia].
  - rewrite Er in Hrx. cbn [fst snd] in Hrx. lia.
  - apply (disjoint_outside W x 1); [|lia].
    apply (HW_grantx 3 (l_TCX L) 0x10000); [reflexivity | lia | lia | lia].
Qed.

Lemma fkx_fsb : forall a n, l_FSB L <= a -> a + n <= l_FSB L + 0xb09000 -> disjoint_from W a n.
Proof using HW_grantx.
  intros a n H1 H2. exact (HW_grantx 5 (l_FSB L) 0xb09000 a n eq_refl ltac:(lia) H1 H2).
Qed.

Lemma kvx_fs_cls : forall k, (k = 0 \/ k = 2 \/ k = 1)%nat -> fs_cls_avoid W (l_FSB L) (Z.of_nat k) (fs_of Σ k).
Proof using HG HW_grantx HW_fshad.
  intros k Hk. pose proof HG as (_ & _ & _ & HF). destruct HF as (F0 & F2 & F4 & _).
  assert (Hwf : flags_ok (Z.of_nat k) (fss_flags (fs_of Σ k))) by (destruct Hk as [ -> | [ -> | -> ] ]; [exact (proj1 F0) | exact (proj1 F2) | exact (proj1 F4)]).
  destruct Hwf as [Hlen _].
  assert (Hc : Z.of_nat k = 0 \/ Z.of_nat k = 2 \/ Z.of_nat k = 1) by (destruct Hk as [ -> | [ -> | -> ] ]; cbn; lia).
  pose proof (g_grant Σ HG (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
  pose proof (g_aceil Σ HG) as (_ & X & _). pose proof (fl_flags_range _ Hc) as (R1 & R2).
  unfold fs_cls_avoid. split; [apply fkx_fsb; destruct Hc as [ -> | [ -> | -> ] ]; lia|]. split.
  - rewrite Hlen. apply fkx_fsb; unfold fl_base; lia.
  - intros p Hp _. pose proof (frame_addr_range (l_FSB L) (Z.of_nat k) p Hc Hp) as (A1 & A2). unfold kFakeStackSize in A2.
    assert (Hfz : 0 < fsz (Z.of_nat k)) by (unfold fsz; destruct Hc as [ -> | [ -> | -> ] ]; cbn; lia).
    split; [apply fkx_fsb; lia|].
    pose proof (fk_shad_le2 (frame_addr (l_FSB L) (Z.of_nat k) p) (fsz (Z.of_nat k)) ltac:(lia) ltac:(lia)) as E.
    pose proof (fk_shad_mono (l_FSB L) (frame_addr (l_FSB L) (Z.of_nat k) p) ltac:(lia)) as E1.
    pose proof (fk_shad_mono (frame_addr (l_FSB L) (Z.of_nat k) p + fsz (Z.of_nat k)) (l_FSB L + 0xb09000) ltac:(lia)) as E2.
    apply HW_fshad; lia.
Qed.

Lemma kvx_fs : Forall (fun r => disjoint_from IZ (fst r) (snd r)) fs_lits -> disjoint_from TZ (T + 48) 16 -> fs_avoid W Σ.
Proof using HG HW_img HW_T HW_grantx HW_fshad.
  intros HZ HT. pose proof (g_grant Σ HG (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & _).
  unfold fs_avoid. split; [apply fkx_fsb; lia|].
  split; [exact (kvx_fs_cls 0%nat ltac:(lia))|]. split; [exact (kvx_fs_cls 2%nat ltac:(lia))|]. split; [exact (kvx_fs_cls 1%nat ltac:(lia))|].
  split.
  { apply Forall_forall. intros r Hr. apply HW_img; [| | exact (proj1 (Forall_forall _ _) HZ r Hr)];
      unfold fs_lits in Hr; repeat (destruct Hr as [<-|Hr]; [cbn [fst snd]; unfold tpA, g_real_tls_get_addr, g_dtv_ptr, g_dtv1,
      g_got_common_flags, g_intercept_tls_get_addr, g_got_verbosity, g_current_verbosity, g_tls_index, g_got_dtls_off, g_tls_dtls, SEGTOP_A; lia|]);
      destruct Hr. }
  split; [apply (HW_grantx 4 (l_DTV L) 4096); [reflexivity | lia | lia | lia]|].
  split; [apply HW_T; [lia | lia | exact HT]|].
  apply Forall_forall. intros [f k] Hin. cbn [fst snd]. destruct (g_frame Σ HG f k Hin) as (X1 & X2 & X3). apply fkx_fsb; lia.
Qed.
End FKitX.

Section MalSecArt.
Variables (Σ : rtsA) (mA m' : mem) (B n lo P : Z) (D' : depot).
Hypothesis Hn : 64512 < n <= 0x8000000.
Hypothesis HA : ART_A Σ mA.
Hypothesis HG : sgrant_ok Σ P (smsz n).
Hypothesis LOW : l_ACEIL (lay Σ) <= lo.
Hypothesis LOR : lo + 0x1000 <= B + -144.
Hypothesis SPT : B + 2144 <= USTACK_TOP.
Hypothesis WF : rt_wf (mal_sec Σ P n D').
#[local] Notation L := (lay Σ).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation TCX := (l_TCX (lay Σ)).
#[local] Notation PAB := (l_PAB (lay Σ)).
#[local] Notation PRB := (l_PRB (lay Σ)).
#[local] Notation DNB := (l_DNB (lay Σ)).
#[local] Notation SSB := (l_SSB (lay Σ)).
#[local] Notation msz := (smsz n).
#[local] Notation Σk := (mal_sec Σ P n D').
#[local] Notation W := (W_S Σ B n P).
#[local] Notation DS := [length (sec Σ)].
#[local] Notation TZ := [(l_T (lay Σ) + 2768, l_T (lay Σ) + 3168)].
#[local] Notation IZ := [(INST + 0x70, INST + 0x2d0); (0x1a1348, 0x5b1370)].

Lemma ms_geok : geo_ok Σk.
Proof using WF.
  exact (geo_of_wf Σk WF).
Qed.

Lemma ms_geo :
  SEGTOP_A <= P /\ P + msz <= l_ACEIL L /\ SHB <= shad P /\ shad (P + msz) <= 2 ^ 44 + SHB /\ shad P <= shad (P + msz)
  /\ 2 ^ 44 + SHB + 8 <= l_ACEIL L /\ l_ACEIL L <= B + -16 /\ B + -16 <= 2 ^ 47
  /\ (T + 4096 <= 0x10000 \/ SEGTOP_A <= T) /\ T + 4096 <= l_ACEIL L /\ SEGTOP_A <= PAB /\ PAB + 0x800000 <= l_ACEIL L
  /\ SEGTOP_A <= DNB /\ DNB + 2 ^ 20 <= l_ACEIL L /\ SEGTOP_A <= SSB /\ SSB + 2 ^ 23 <= l_ACEIL L
  /\ INST + 0x2d0 <= 0x1a1348.
Proof using Hn HA HG LOW LOR SPT.
  pose proof (sl_geo Σ mA B n lo P Hn HA HG LOW LOR SPT) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14
                                                               & G15 & G16 & G17 & G18 & G19 & G20 & G21 & G22).
  pose proof (sl_shad Σ mA B n lo P Hn HA HG LOW LOR SPT) as (H1 & H2 & H3 & H4 & _).
  pose proof (Z.div_pos msz 8 ltac:(lia) ltac:(lia)).
  pose proof (sl_objs Σ mA B n lo P Hn HA HG LOW LOR SPT) as (_ & _ & _ & O4).
  unfold INST, g_instance, USTACK_TOP in *. repeat split; first [exact O4 | lia].
Qed.

Lemma ms_grant : forall i b gn a k, nth_error (startup_grants L) i = Some (b, gn) -> (i = 0 \/ i = 3 \/ i = 4 \/ i = 5)%nat ->
  b <= a -> a + k <= b + gn -> disjoint_from W a k.
Proof using Hn HA HG LOW LOR SPT.
  intros i b gn a k Hi Hir H1 H2. pose proof ms_geo as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17).
  pose proof (geo_grant Σ mA HA b gn (nth_error_In _ _ Hi)) as (B1 & B2 & B3 & B4 & B5).
  pose proof (rv_grant_apart Σ mA P n HA HG b gn (nth_error_In _ _ Hi)) as AP.
  assert (Hj : forall j g, (j = 1 \/ j = 2 \/ j = 6 \/ j = 7)%nat -> nth_error (startup_grants L) j = Some g -> apart b gn (fst g) (snd g)).
  { intros j g Hj Hg. assert (i <> j) by lia. destruct (Nat.lt_ge_cases i j) as [X|X].
    - exact (geo_apart Σ mA HA i j _ _ X Hi Hg).
    - pose proof (geo_apart Σ mA HA j i _ _ ltac:(lia) Hg Hi) as Y. unfold apart in *. cbn [fst snd] in *. lia. }
  pose proof (Hj 1%nat _ ltac:(lia) eq_refl) as A1. pose proof (Hj 2%nat _ ltac:(lia) eq_refl) as A2.
  pose proof (Hj 6%nat _ ltac:(lia) eq_refl) as A6. pose proof (Hj 7%nat _ ltac:(lia) eq_refl) as A7. cbn [fst snd] in A1, A2, A6, A7.
  unfold W_S. cbn [disjoint_from]. unfold apart, SEGTOP_A, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, INST, g_instance in *.
  split; [clear - AP H1 H2; destruct AP; lia|]. split; [clear - B4 H1 H2 K3 K4; destruct B4; lia|].
  split; [clear - A2 H1 H2; destruct A2; lia|]. split; [clear - B1 B5 H1 H2 K17; destruct B5; lia|].
  split; [clear - B1 B5 H1 H2; destruct B5; lia|]. split; [clear - A6 H1 H2; destruct A6; lia|]. split; [clear - A7 H1 H2; destruct A7; lia|].
  split; [clear - A1 H1 H2; destruct A1; lia|]. split; [clear - B3 H2 K7; lia | exact I].
Qed.

Lemma ms_img : forall a k, 0x10000 <= a -> a + k <= SEGTOP_A -> disjoint_from IZ a k -> disjoint_from W a k.
Proof using Hn HA HG LOW LOR SPT.
  intros a k H1 H2 HZ. pose proof ms_geo as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17).
  cbn [disjoint_from] in HZ. destruct HZ as (Z1 & Z2 & _).
  unfold W_S. cbn [disjoint_from]. unfold SEGTOP_A, SHB in *.
  split; [lia|]. split; [lia|]. split; [destruct K9; lia|]. split; [exact Z1|]. split; [exact Z2|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [lia | exact I].
Qed.

Lemma ms_T : forall a k, T <= a -> a + k <= T + 4096 -> disjoint_from TZ a k -> disjoint_from W a k.
Proof using Hn HA HG LOW LOR SPT.
  ltac2:(KReplay.run1z (kr_t_RT_malsec_art ()) [] "#%&op%1p%2p%3p%4p%5p'2g0000S10Q10g000NS11g000jg0025S12p,2ΣO1O1S13f1O2Q!sF$3@S14f2!s7%4Q13g003]S15g004;S16Q!s%Cg004`S17!t%%8O1S19O1S1:O1!s$1S1;O1S1<O2S1=O2g005ES1>g006YS1?g0079Q!u6$O2S1@g007YS1A!s9%!tk%Q15!tI289S1B!s4$BQ!s/,6Q!t^'CO1S1D!tY3O1S1EO2S1F!s~8!sv1!s5+!sy&GO1S1H!s2%I!s|3JO2S1KO4S1Lg008^S1MQ1@O1S1NO3f3f2O3g009>g00:[S1O!wL%;6S1Pp,1PO2S1QQ!s=$Q14p,1Pg00<FS1Rp,1nO1O2S1Sg00=RQ!x@0TO2S1UQ!sv'>aS1Vg00?jS1W!s~$!s`$X!t$'WQ1SO1S1YQ14g00A4S1Z!uz'!u\&[!v2-BQ!vf%\O1S1]O1S1^O1S1_O2S1`Q1VO2S1aO2S1b!t/+!tC%Q1YO2S1c!uH+Q1a!s~$9O!z/$!u,$d!sD'T!ui%Bg00AQQ!yW$2S1eO2S1f!sJ'eQ1ZQ!tk&!wh%!tc$g!u'%hO2S1iO2S1jQ1Og00AoS1k!s_$=!xR4!zL$l!x#'mO1S1n!{}$Q1PQ13O2O2S1o!tG'=!t|&p!s7'Pg00BI!wM1qO2S1r!ud-q!yp7!s%%!t?$s!tM't!yY,uO2S1v!t=&w!t=/CV!t=1xO2S1y!t=-x!v<-6Q1DO1S1zO1S1{O2S1|O2S1}!t#&~!t#/Dc!t#020O2S21!t#,20!t#-gO1S22O2S23O2S24!sw%25!sR%g00F0S26!uo4BQ!yQ$27O!|=,28O2S29!sR1B!s/1B!s84!sP/GO1S2!#3q3!s$7S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2!vA$QQ2KQ1>g00G@!vc$p,1Bp,1n!{k$4S2Lf6f5O3f0!sR'OQ1UQ2JQ1>Q2Lf:f9!sC%!s:%OQ1XQ2I!sC&>f=!sC%!s:%OQ1bQ2H!sC&BfA!sC%!s:%OQ1cQ2G!sC&FfE!sC%!s:%OQ1dQ2F!sC&JfI!sC%!s:%OQ1fQ2E!sC&NfM!sC%!s:%OQ1jQ2D!sC&RfQ!sC%!s:%OQ1oQ2C!sC&VfU!sC%!s:%OQ1pQ2B!sC&ZfY!sC%!s:%OQ1rQ2A!sC&^f]!sC%!s:%OQ1wQ2@!sC&bfa!sC%!s:%OQ1yQ2?!sC&ffe!sC%!s:%OQ1~Q2>!sC&jfi!sC%!s:%OQ21Q2=!sC&nfm!sC$!s:&OQ25Q2<!sC&rfq!sC%!s:%OQ!#3O%4fuftO2Q1F!#33%KfuO2O2g00HNS2M!se&vfuO3fq!s\,wfv!s\1wO2O2Q2Mg00Hj!yN&2mA!yO'p,2Hnp,2HAp,2HGO7!#5$$J=S2Np,1PQ!#8b&Q13Q1<O4S2O!u:$!sD1g00KJ!~<1PQ1nO4S2Q!sU6Q1x!}D$tO1S2RO4S2S!sL720Q1uO4S2T!tA9LW!tA/!#5[<6!~/4!s2/tO!~6FO4S2U!u@8q!tr&V!sD%!vF%Q!uu+W!s=01xQ!uf%X!sT1!u_'Y!s=&!se$!sT,Z!s=0!sT+[!sk'xQ2R!s=,\!s='qQ1u!w~,]!s=0!to+^!sT1!tA'_!sT1!t&'`!zb/!sT&2S2ag00MdS2b!#Cx&O9S2cQ1xO2O2S2d!s\0!ss%2S2eQ!sW&Q2cQ20!sR%f!sR-S!sG-!#@G$O2S2g!sH-=!si/!#<=%2h!t=1!u`$2!t:0!sp$!sL-v!sm0q!sD%o!st%iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2!u]$vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|!tW%2OQ2|!~4&{fz!~s%!s:%OQ2QQ2{!sC%p+01@f~!sF%!s=%OQ2SQ2z!sF,Dp+01C!sI%!s@%OQ2TQ2y!sI,Hp+01G!sI%!s@%OQ2UQ2x!sI,!s'$K!sI%!s@%OQ2VQ2w!sI,Pp+01O!sI%!s@%OQ2WQ2v!sI,Tp+01S!sI%!s@%OQ2XQ2u!sI,Xp+01W!sI%!s@%OQ2YQ2t!sI,\p+01[!sI%!s@%OQ2ZQ2s!sI,`p+01_!sI%!s@%OQ2[Q2r!sI,dp+01c!sI%!s@%OQ2\Q2q!sI,hp+01g!sI%!s@%OQ2]Q2p!sI,lp+01k!sI%!s@%OQ2^Q2o!sI+20p+01o!sI%!s@%OQ2_Q2n!sI,4p+023!sI%!s@%OQ2`Q2m!sI,8p+027!sI%!s@%OQ2dQ2l!sI,<p+02;!sI%!s@%OQ2fQ2k!sI,@p+02?!sI%!s@%OQ2gQ2j!sI,Dp+02!yF&!s@%OQ2hQ2i!sI,Hp+02!yF&hQ2ig00POS2}!|u+p+02Kp+0!#@C$~!}d%!}{%!sA$!|Z$30Q!}&+2~!#I7'!sO&Y!sO-1!sO1!#:n'!sI-2!sI14!#Cf3!#CN4!s%/!s8%H!#8IDS33!#E=6!#Ni'34O1S35!sU,6O2S37!u$&4Q33Q28O2S38!u3-9!u302;!sT&5!u%:!#Ex=BQ!#Fk-!s$=S3:!tN-;!v[1x!tN&}!sI-<!tq10!#5v%4!sI-=!sl1q!uj+!#KY%sO1S3>O2S3?!s\-@!s\1T!s\&e!sI-AQ2MO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2!#8x+13O2S3I!s4$=!#RD%3J!z^0L!t0&S3K!z^3LO2O2f}Q3Ip-0!#Uc&!s%%?g00PjS3Lg00QVS3Mg00RBS3N!#XR$RkS3O!s1%STS3PQ3Pg00T3S3Q!w=%RO2S3SQ!sV$Q!sQ$Q3PQ!sD$2S3T!s9'QO2S3UO3O3S3Vg00TRS3WO2Q1MQ3LO1O3S3Xg00U>S3Y!s8$g00U^S3Z!sd$Z!tP%V<S3[Q10f!v'$\f4g00VZS3]Q10O1O4f1!sQ%Q!sL%4O2S3^f2Q!sG+S3_O4g00W8S3`!s:$g00WVS3ag00X:S3b!s;'XeS3cg00YDS3dQ3dg00YdS3eg00ZDS3fQ!sQ&Q3cQ!sG$Q!sB%hS3g!t{%[SS3h!s1%\6S3i!w4$!|e&2S3jQ!s9&!|K$kO3S3lg00\YS3m!sA'!y1$n!u$$]@S3oO7g00]`S3pQ3dO1Q3a!tU7Q!tl9Q!tg$Q3nQ!t/,7O2S3qO4Q3oO7S3rQ!t$&g00^BS3s!u\:^fS3t!sB7f6O6S3u!tPBl!tP$!tE'O7O8O8g00_J!s[,eO2S3vg00_lf0f2g00`^g00a8S3wg00aXS3xO2g00b8Q!s8$bRf0f2O2Q3xO!wt$c>!wB%c]S3yf1O3O4S3zi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__p!s^%7!}&41Q14f1f!~j${f3!}`$f4!#av$kf6!sG&3!{#%|f2O2O2pB1000!s++123!s+$4!s+$5!s+$6!s+$7f0!~r,Np+0!#3r$}!~r'3!#IT'p,1P!sK$f1!#3'$7i287__arith!uw$8i291H!u<$9f!w_$J!uC33XQ!}h&!}20!uR$~!}G,^f3!}=,O4S40Q!}8&!{+Yh!{2%g00d;S41!t[$<O2S42O3S43!yx$j!yx&Q!|>`!t8%q!|A'!#`l%!t5$4Q3mQ43!t54s!t5U!sr%!u%-uO7S45O8S46O8Q3vQ3z!zs%!zg%!z^%!zV%!zN%!zF%!z>%!z6?3!vG&7!|=$11Q3{Q14f4!s=$!#9i+4f2f3O2S48f4O2f6!z@OS49!zC&S!yv$!z5$!z+'M!z1-KO7!y~%!yy,n20010!s#$211000!s'$Q2}Q31Q3H!#M0+!#RnM!#?L1!s%@34O1S4!#^L9S4;!s?9!sK1!v~$=Q1!#TcL!t|5!s%Jl!t^E!s$AS4>!#?C$4?!vz&3K!#F97!#?&$1Q4=g00d^S4@Q1[Q1_O2S4Ag00eFS4BQ3yQ1[O2S4C!sq$y!sG$Q!s?&`!y[1S4D!sK'!sY$E!#Zg$ebS4F!t&%f1O3pB0000i2:2Ha!y=$:S4GQ!sS$!sd'!s~/!sF$H!#@u4Q3LQ3M!#@63RO1S4IO2S4JQ3VO3Q!#?|14K!#55'!#4aa!#4C$!#4Y$4<O2!#4Kf!#5O%!y{U!{-ILO2S4M!#6J846O8!#4Gm47!v3$!s1$L!#;Y%Q48Q14f5!#4_%N!#4K'3|f5O2f7!#4B3!#;bJ!{7$!#;T&!{R&p+02O!s>$f3p!#Ph&MO8!#;O&;6__sat5!s6$;i2<!s6%6!s6$<!#;j,4?Q4AQ4DQ4GQ!zH2!yd-!#FX,Q3~!#;d-!#;{+\!s=/S4OO4!z@a!z:%>O2!xA$n!#;egk!sr$!#Fg%fFS4P!zW-!~5$Qg00fiS4RQ1^O1O3Q4MO3!tJKr!#<DC!#E_85O6S4S!u2H!#F~'4T!#Eb$!{=T!{721Q4>!#<K%f!#~P$`Q4L!#<K$1f4!sA%!#Cn$f4f3!#Cd5!{-=!#Cd/P!zr$O2S4U!#7Y/3!{H'!{0%<!#<s$!#<Y'212;!zt3n211!#<e92Q3Gp+01C!s4$9Q3FQ!#8J%hO2S4VQ!#8:+h!#8:+i!#8:2W!#7Z%!#8&%h!#8&+!#7|&X!#7|0i!#7|2Y!|f/!tR&22O2S4Z!tR,22!tR+23!tR3[!tR022!tR5\!tR0!sh0!sF$]!ur'{O2S4^!ur-{!ur,|!tF3_!ur1{!tF5`!ur1|!tF3aQ10!s%4!#:s:PQ4IO1S4bO1O2S4c!sG&4JQ3TO3!#;''!se1!sM+!sn%4bO2S4d!sXISQ!#U2$!sMA4d!sM1!#<S&!s$%S4e!#5s8!#5b&6!#5y,2!s='!s8%f6!#K=%5O2O4!#6A-!sL3^O4f6!sc:6!sc%O4S4f!#6ge!#=,P!#^3'I!#=0DO1S4gO2S4h!#Tz+4:!#?9'S4i!#?<`!s}-35!s}-j!s}l2!t|/k!s}D!#MgU!#Nv%!#Ns$9O2S4lQ!#P'$m!#Bf+1n!#Bf,!u2E4l!#WZ'S4n!u+w!#Om%!u2$4l!tt'EO2!#;x,!ulE!s`,JO2O3!#Ye1S4o!x6a!#RU$m!x-+p!sua!#[U0S4q!#SOf!u~%!u{$33O2S4r!s4'6!vkS!s`'28!vk6!#>n$!s$'!#G5Ri2=4__x!s4%=i2>4__x!#GK$>Q!#8?51Q4gf5O2S4sQ!s%%!#G7$4N!#xS$4sO2S4t!#Tr+4f5O2Q14f6!y\%!#i8%f6!y1$f4O2O2S4u!s<&5f6!sT%7!#Uc%S4vQ11f8f6O2S4w!s~,7f8O2S4xQ!#lx&38f7!#@W;!s+;!#Hw<=!s+$>f0Q20Q1xQ1qQ13p+02Sp+02T!#vy'\!#uO'lp!#w{%2Qp+02RO=S4y!#I2&?7__sat!wU&?i2@!s7&2!s7$@i2A!s7&3!s7$Ai2B!s7&4!s7$Bi2C!s7&!#Iw$Ci2D!s7&!#Ix$Di2E!s7&!#BG$Ei2F!s7&!#BR$FQ2}Q3;Q3EQ4VQ4WQ4XQ!#@b2ZQ4[Q4\Q4]Q4^Q4_Q4`Q!#>:7!#;s,!#:KD!#8^D!#8%D!#7LD!#5hD!#4#D!#3RD!~}h!~/&;!#8LJ!#3@$:!#MO%!~\k!~T%!~L<!~B+4tQ4uQ4vQ!}8+4x!#vS'3:!}/wQ!|J'!|?%!|4%!|%%!{v%!{k%!{`%!{U%!{J-<Q3D!#`7,xO2S4zQ11Q2a!#\Z%{!#\Z,!#wD/!#\T$aQ4z!{g/!#hCD_f1Q3\O4!#g|fk!#>g%|Q!#glk!z5&|!sr345!#Y<\S4}Q!#e?'}!#Wx-x!#Wr2M!#Oc&i2G!#W]$!#5>$Gi2H!s6%!#5=$!#lY-4{!wH<!wE44Of1Q3~O4S4~!wHgj!}X'R!#<a'k!wMJ4T!~~C!#UmC!tR+!#Wq$QQ4RQ1z!#Kp$!~_6!#V'b14f1!u`$!#V2&3f1O2S50Q1kf!$IH%f3Q1|!sH%!#kOG!#U}%4U!|m&!y''!x~&NO!#:S$!~=%G!xj3!#kJ==Q3C!~9,20O2S51!~9$e!~9%5!#`3'K!$&41!~9%]Q51!#;-0!{+,!sN%!{+&20!{+<!u+9Q52!t#/!zp;!z`q1u!z`4S53!zc~!zc@g!zc~f1!uc$f2O2S54Q!z]323!z]X!y9%!x\'!z]d@Q3B!z]'v!zO&!tr%=Q1qO2S56!#9p,!$1H%!$15$!z]%MQ55!yP]!xh~!xh6!#?|$>!#K\9!x``!xO63>!xOU3}!w'&3Q1qp!$#Q-!xO+!}t,6!~i/!wZ%N!sb/!#y/\AQ2M!#HBR!#?YD!s+/^f4!#]40!#l;-!#?}b!#WX$!#?oK!#Gj,!#?E^!#?B+ep+02T!wQ&Tp!#ND/hp+02Q!#?E+I!#La$1!}q%Ii2J!s7&9!s7$Ji2K!#M'%!tY%K!s+$!#E7;g00gG!#_{$!s$/Q1OQ!$Ad$!$AA$!$@|426Q36O2S5!#QV%29p!$<-&Q3FO!{-$O2eQ1>Q1?Q1@Q!$i[&!$Qv$SO4!s>2!$d~/!sC+L!sL357Q29!sc52;Q3:!sz6xQ1}!sT60Q24!sT6qQ3?!s=6TQ1eO4Q1N!#dy&!s$,p!$EN+3e!$F-+!s9+i2L4_H1!xm%Li2M3A2!#hb$Mf1f0O2n20!#m-&12!s/&!}&%i2N4_H1!yV%N!sTEO4_H1!z2%O!sT'1!sT<P4_H1!$5V$P!t&EQ4_H1!s4%Q!t&ER3_H9!s3$R!sSES3_H!#3l$S!sSET3A!v/&T!sSEU3_H7!s3$U!sSEV3_H!}O%V!sSEW3_H!~&%W!sSEX2A!v'%X!sREY2A!v&%Y!sREZ3_H!yn%Z!sSE[3_H!vW%[!x\E\3_H!y_%\!t$E]3_H!y^%]!t$E^3_H!s3%^!sSE_2_!#?{$_!sRE`2A!tS%`!sR?212!wQ%_i2a2Z!sX%a!uZ+0!sX3i2b3K1!yZ%bi2c3K1!y:%c!t`Ed3K1!y:%d!sSEe3K!#3&%e!sSEf3K!{k&f!sSEg3K!~s&g!sSEh3K!~r&h!sSEi3K!~q&i!sSEj2K!w@%j!yhEk2K!{k%k!s~El2K!we%l!sREm2K!x+%m!sREn2K!x'%n!sREo2K!x&%o!sREp2K!x%%p!sREq2K!x$%q!sREr2K!x#%r!sR?2!sR$s2HZ!sR$si2t2!~H&ti2u2!~#&ui2v1k!s1$vi2w1!$7}$wo").
Qed.

Lemma ms_prb : forall a k, PRB <= a -> a + k <= PRB + 0x2000011000 -> disjoint_from W a k.
Proof using Hn HA HG LOW LOR SPT.
  intros a k H1 H2. exact (ms_grant 0 PRB 0x2000011000 a k eq_refl ltac:(lia) H1 H2).
Qed.

Lemma ms_ris : forall a k, RIS_of SB <= a -> a + k <= RIS_of SB + 4096 -> disjoint_from W a k.
Proof using Hn HA HG LOW LOR SPT.
  intros a k H1 H2. pose proof (fk_prb Σ (geo_of_ART Σ mA HA)) as (P0 & P1 & P2 & P3 & P4). unfold RIS_of in *. apply ms_prb; lia.
Qed.

Lemma ms_fa : forall c a k, 1 <= c <= 31 -> ~ In c [] -> fa SB c <= a -> a + k <= fa SB c + kFaCap -> disjoint_from W a k.
Proof using Hn HA HG LOW LOR SPT.
  intros c a k Hc _ H1 H2. pose proof (fk_prb Σ (geo_of_ART Σ mA HA)) as (P0 & P1 & P2 & P3 & P4).
  unfold fa, rb, RIS_of, kFaCap in *. apply ms_prb; lia.
Qed.

Lemma ms_slot : forall c i st a k, 1 <= c <= 31 -> nth_error (r_st (pr Σk c)) i = Some st -> ~ In (c, i) [] ->
  p_abeg SB c i <= a -> a + k <= p_abeg SB c i + ClassSize c -> disjoint_from W a k.
Proof using Hn HA HG LOW LOR SPT WF.
  intros c i st a k Hc Hi _ H1 H2. pose proof (fk_slot Σ (geo_of_ART Σ mA HA) c i st Hc Hi) as (S1 & S2 & S3 & S4).
  pose proof (fk_prb Σ (geo_of_ART Σ mA HA)) as (P0 & P1 & P2 & P3 & P4). unfold rb, kUserCap in *.
  assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. apply ms_prb; lia.
Qed.

Lemma ms_shad_app0 : forall lo' hi a k, 0 <= lo' -> hi <= 2 ^ 47 ->
  (forall k0 s, nth_error (sec Σk) k0 = Some s -> In k0 DS -> hi <= s_mb s \/ s_mb s + smsz (s_n s) <= lo') ->
  shad lo' <= a -> a + k <= shad hi -> disjoint_from W a k.
Proof using Hn HA HG LOW LOR SPT.
  intros lo' hi a k H0 H47 HDS H1 H2. pose proof ms_geo as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17).
  assert (Hnew : nth_error (sec Σk) (length (sec Σ)) = Some (sec_new P n)).
  { cbn [mal_sec sec]. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
  pose proof (HDS _ _ Hnew (or_introl eq_refl)) as Ap. cbn [sec_new s_mb s_n] in Ap.
  assert (Ysh : shad hi <= shad P \/ shad (P + msz) <= shad lo') by (destruct Ap as [Y|Y]; [left | right]; apply fk_shad_mono; exact Y).
  pose proof (shad_lo lo' H0) as Q1. pose proof (shad_hi hi H47) as Q2.
  pose proof (sl_apart Σ mA n P Hn HA HG) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A17 & A18 & A19 & A20 & _ & A22).
  unfold W_S. cbn [disjoint_from]. unfold SEGTOP_A, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, INST, g_instance in *.
  split; [clear - A19 H1 H2 Q1 Q2; destruct A19; lia|]. split; [clear - Ysh H1 H2; destruct Ysh; lia|].
  split; [clear - A20 H1 H2 Q1 Q2; destruct A20; lia|]. split; [lia|]. split; [lia|].
  split; [clear - A17 H1 H2 Q1 Q2; destruct A17; lia|]. split; [clear - A18 H1 H2 Q1 Q2; destruct A18; lia|].
  split; [clear - A22 H1 H2 Q1 Q2; destruct A22; lia|]. split; [lia | exact I].
Qed.

Lemma ms_shad_app : forall lo' hi a k, 0 <= lo' -> hi <= 2 ^ 47 -> (hi <= l_PRB (lay Σk) \/ l_PRB (lay Σk) + 0x2000011000 <= lo') ->
  (forall k0 s, nth_error (sec Σk) k0 = Some s -> In k0 DS -> hi <= s_mb s \/ s_mb s + smsz (s_n s) <= lo') ->
  shad lo' <= a -> a + k <= shad hi -> disjoint_from W a k.
Proof using Hn HA HG LOW LOR SPT.
  intros lo' hi a k H0 H47 _ HDS. exact (ms_shad_app0 lo' hi a k H0 H47 HDS).
Qed.

Lemma ms_shad_slot : forall c i st a k, 1 <= c <= 31 -> nth_error (r_st (pr Σk c)) i = Some st -> ~ In (c, i) [] ->
  shad (p_abeg SB c i) <= a -> a + k <= shad (p_abeg SB c i + ClassSize c) -> disjoint_from W a k.
Proof using Hn HA HG LOW LOR SPT WF.
  intros c i st a k Hc Hi _ H1 H2. pose proof (fk_slot Σ (geo_of_ART Σ mA HA) c i st Hc Hi) as (S1 & S2 & S3 & S4).
  pose proof (fk_prb Σ (geo_of_ART Σ mA HA)) as (P0 & P1 & P2 & P3 & P4). unfold rb, kUserCap in *.
  pose proof (fk_aceil Σ (geo_of_ART Σ mA HA)) as (X1 & X2).
  assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia.
  apply (ms_shad_app0 (p_abeg SB c i) (p_abeg SB c i + ClassSize c)); [lia | lia | | exact H1 | exact H2].
  intros k0 s Hk0 [<-|[]]. cbn [mal_sec sec] in Hk0. rewrite nth_error_app2 in Hk0 by lia. rewrite Nat.sub_diag in Hk0. cbn in Hk0.
  injection Hk0 as <-. cbn [sec_new s_mb s_n].
  pose proof (rv_grant_apart Σ mA P n HA HG PRB 0x2000011000 ltac:(unfold startup_grants; left; reflexivity)) as Ap. unfold apart in Ap. lia.
Qed.

Lemma ms_shad_reg : forall c a k, 1 <= c <= 31 -> ~ In c [] ->
  shad (rb SB c + ClassSize c * Z.of_nat (length (r_st (pr Σk c)))) <= a -> a + k <= shad (rb SB c + 2 ^ 32) -> disjoint_from W a k.
Proof using Hn HA HG LOW LOR SPT WF.
  intros c a k Hc _ H1 H2. pose proof (fk_prb Σ (geo_of_ART Σ mA HA)) as (P0 & P1 & P2 & P3 & P4).
  assert (Hau : 0 <= ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) by (apply Z.mul_nonneg_nonneg; pose proof (ClassSize_range c Hc); lia).
  unfold rb in *. pose proof (fk_aceil Σ (geo_of_ART Σ mA HA)) as (X1 & X2).
  assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia.
  apply (ms_shad_app0 (SB + c * 2 ^ 32 + ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) (SB + c * 2 ^ 32 + 2 ^ 32)); [lia | lia | | exact H1 | exact H2].
  intros k0 s Hk0 [<-|[]]. cbn [mal_sec sec] in Hk0. rewrite nth_error_app2 in Hk0 by lia. rewrite Nat.sub_diag in Hk0. cbn in Hk0.
  injection Hk0 as <-. cbn [sec_new s_mb s_n].
  pose proof (rv_grant_apart Σ mA P n HA HG PRB 0x2000011000 ltac:(unfold startup_grants; left; reflexivity)) as Ap. unfold apart in Ap.
  assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
Qed.

Lemma ms_secmap : forall k0 s a k, nth_error (sec Σk) k0 = Some s -> ~ In k0 DS -> s_mb s <= a -> a + k <= s_mb s + smsz (s_n s) ->
  disjoint_from W a k.
Proof using Hn HA HG LOW LOR SPT WF.
  intros k0 s a k Hk0 HD H1 H2. pose proof ms_geo as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17).
  assert (Hold : nth_error (sec Σ) k0 = Some s).
  { cbn [mal_sec sec] in Hk0. destruct (Nat.lt_ge_cases k0 (length (sec Σ))) as [X|X]; [rewrite nth_error_app1 in Hk0 by exact X; exact Hk0|].
    exfalso. rewrite nth_error_app2 in Hk0 by exact X. destruct (k0 - length (sec Σ))%nat as [|j] eqn:E; [apply HD; left; lia | cbn in Hk0; destruct j; discriminate]. }
  pose proof (fk_map Σ (geo_of_ART Σ mA HA) k0 s Hold) as (Hn' & Y1 & Y3 & Y5 & Yp & Yf & YG & Yr & Yr2 & _).
  pose proof (proj1 (Forall_forall _ _) YG (T, 4096) ltac:(unfold startup_grants; right; right; left; reflexivity)) as YT.
  pose proof (proj1 (Forall_forall _ _) YG (DNB, 0x100000) ltac:(unfold startup_grants; do 6 right; left; reflexivity)) as YD.
  pose proof (proj1 (Forall_forall _ _) YG (SSB, 0x800000) ltac:(unfold startup_grants; do 7 right; left; reflexivity)) as YS.
  pose proof (proj1 (Forall_forall _ _) YG (PAB, 0x800000) ltac:(unfold startup_grants; right; left; reflexivity)) as YP.
  pose proof (geo_wf Σ mA HA) as (_ & _ & _ & HS & _). destruct HS as (_ & _ & _ & HSF & _).
  pose proof (proj1 (Forall_forall _ _) HSF s (nth_error_In _ _ Hold)) as (_ & (_ & _ & _ & Y4 & _) & _).
  pose proof HG as (_ & Hap).
  pose proof (proj1 (Forall_forall _ _) Hap (secmap s) ltac:(unfold rt_maps; apply in_or_app; left;
    apply in_map; apply (proj1 (in_rev (sec Σ) s)); exact (nth_error_In _ _ Hold))) as YN.
  unfold secmap in YN. cbn [fst snd] in YN. rewrite !unsigned_lit in YN by (clear - Y1 Y3 K7 K8 Yr Yr2 Hn'; lia).
  cbn [fst snd] in *.
  unfold W_S. cbn [disjoint_from]. unfold apart, SEGTOP_A, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, INST, g_instance in *.
  split; [clear - YN H1 H2; destruct YN; lia|]. split; [clear - Y4 H1 H2 K3 K4; destruct Y4; lia|].
  split; [clear - YT H1 H2; destruct YT; lia|]. split; [clear - Y5 H1 H2 Hn'; destruct Y5; lia|].
  split; [clear - Y5 H1 H2 Hn'; destruct Y5; lia|]. split; [clear - YD H1 H2; destruct YD; lia|].
  split; [clear - YS H1 H2; destruct YS; lia|]. split; [clear - YP H1 H2; destruct YP; lia|]. split; [lia | exact I].
Qed.

Lemma ms_fshad : forall a k, shad (l_FSB L) <= a -> a + k <= shad (l_FSB L + 0xb09000) -> disjoint_from W a k.
Proof using D' Hn HA HG LOW LOR SPT.
  intros a k H1 H2. pose proof (geo_grant Σ mA HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; do 5 right; left; reflexivity))
    as (B1 & _ & B3 & _).
  pose proof (fk_aceil Σ (geo_of_ART Σ mA HA)) as (X1 & X2).
  apply (ms_shad_app (l_FSB L) (l_FSB L + 0xb09000)); [lia | lia | | | exact H1 | exact H2].
  - pose proof (fk_fsb_off Σ (geo_of_ART Σ mA HA)) as X. cbn [lay mal_sec]. exact X.
  - intros k0 s Hk0 [<-|[]]. cbn [mal_sec sec] in Hk0. rewrite nth_error_app2 in Hk0 by lia. rewrite Nat.sub_diag in Hk0. cbn in Hk0.
    injection Hk0 as <-. cbn [sec_new s_mb s_n].
    pose proof (rv_grant_apart Σ mA P n HA HG (l_FSB L) 0xb09000 ltac:(unfold startup_grants; do 5 right; left; reflexivity)) as Ap.
    unfold apart in Ap. lia.
Qed.

Lemma ms_frames : forall f k a n', In (f, k) (frames Σ) -> shad f <= a -> a + n' <= shad (f + fs_size k) -> disjoint_from W a n'.
Proof using D' Hn HA HG LOW LOR SPT.
  intros f k a n' Hin H1 H2. destruct (g_frame Σ (geo_of_ART Σ mA HA) f k Hin) as (X1 & X2 & X3).
  pose proof (fk_shad_mono (l_FSB L) f ltac:(lia)). pose proof (fk_shad_mono (f + fs_size k) (l_FSB L + 0xb09000) ltac:(lia)).
  apply ms_fshad; lia.
Qed.

Lemma ms_grantx : forall i b gn a k, nth_error (startup_grants L) i = Some (b, gn) -> (i = 3 \/ i = 4 \/ i = 5)%nat ->
  b <= a -> a + k <= b + gn -> disjoint_from W a k.
Proof using Hn HA HG LOW LOR SPT.
  intros i b gn a k Hi Hir. apply (ms_grant i b gn a k Hi). lia.
Qed.

Lemma ms_client : forall x, aclient (live Σ) (frames Σ) (B + -16) x -> outside W x.
Proof using D' Hn HA HG LOW LOR SPT WF.
  intros x Hx. pose proof ms_geo as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17).
  destruct Hx as [H|[H|[H|[H|H]]]].
  - apply (disjoint_outside W x 1); [|lia]. unfold W_S. cbn [disjoint_from]. unfold INST, g_instance, SEGTOP_A, SHB in *.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [lia | exact I].
  - destruct H as ((lo' & hi' & Hin & Hlh) & Hrt).
    assert (Hx : 0x10000 <= x /\ x + 1 <= SEGTOP_A /\ (x + 1 <= INST + 0x70 \/ INST + 0x2d0 <= x) /\ (x + 1 <= 0x1a1348 \/ 0x5b1370 <= x)).
    { unfold CLIENT_STATIC in Hin. repeat (destruct Hin as [E|Hin]; [injection E as <- <-; unfold SEGTOP_A, INST, g_instance; lia|]). destruct Hin. }
    destruct Hx as (X1 & X2 & X3 & X4).
    apply (disjoint_outside W x 1); [|lia]. apply ms_img; [exact X1 | exact X2|]. cbn [disjoint_from]. split; [exact X3|]. split; [exact X4 | exact I].
  - destruct H as (p & k & Hin & Hpx). apply (disjoint_outside W x 1); [|lia].
    destruct (geo_live Σ mA HA p k Hin) as [(c & i & Hc & Hi & Ep & X1 & X2 & X3 & X4 & X5)|(s & Hs & Hq & Hsn & Ep & X1 & X5)].
    + apply (ms_slot c i (CkAlloc k)); [exact Hc | exact Hi | intros [] | lia | lia].
    + destruct (In_nth_error _ _ Hs) as (k0 & Hk0).
      apply (ms_secmap k0 s); [cbn [mal_sec sec]; rewrite nth_error_app1 by (apply nth_error_Some; rewrite Hk0; discriminate); exact Hk0
                              | intros [E|[]]; pose proof (proj1 (nth_error_Some (sec Σ) k0) ltac:(rewrite Hk0; discriminate)); lia
                              | unfold s_ubeg in Ep; lia | unfold s_ubeg in Ep; rewrite Hsn; lia].
  - destruct H as (f & k & Hin & Hfx). apply (disjoint_outside W x 1); [|lia].
    destruct (g_frame Σ (geo_of_ART Σ mA HA) f k Hin) as (Y1 & Y2 & Y3).
    apply (ms_grant 5 (l_FSB L) 0xb09000); [reflexivity | lia | lia | lia].
  - destruct H as (f & k & Hin & Hfx). apply (disjoint_outside W x 1); [|lia]. apply (ms_frames f k x 1 Hin); lia.
Qed.

Lemma ms_schunk : forall (m : mem),
  shdr m P msz (needed2 n) (Z.of_nat (length (sec Σ))) -> stk asegs m P (P + msz) -> stk asegs m (shad P) (shad (P + msz)) ->
  ahdr m (P + 4096 + 2032) n -> lch m (P + 4096) (P + 4096 + 2032) ->
  bytes_at asegs m (shad P) (farun 512) -> bytes_at asegs m (shad (P + 4096)) (farun (2048 / 8)) ->
  bytes_at asegs m (shad (P + 4096 + 2048)) (ushadow n) ->
  bytes_at asegs m (shad (P + 4096 + 2048 + ru8 n)) (farun ((smsz n - 4096 - 2048 - ru8 n) / 8)) ->
  schunk (length (sec Σ)) (sec_new P n) m.
Proof using Hn HA HG.
  intros m HD SK SS HH HL SH1 SH2 US TL. unfold schunk. cbn [sec_new s_mb s_n s_quar].
  pose proof (msec_size n Hn) as (K1 & K2 & K3 & K4). pose proof (rz_size_big n ltac:(lia)) as RZ.
  pose proof (rv_shad Σ mA P n HA HG Hn) as (S1 & S2 & S3 & S4 & S5 & S6 & S7).
  pose proof (rv_map Σ mA P n HA HG Hn) as (M1 & M2 & _).
  assert (E1 : needed n + rz_size n = needed2 n) by (unfold needed2; rewrite K4; reflexivity).
  split; [rewrite E1; exact HD|]. split; [exact (stk_wr_at' m _ _ SK)|]. split; [exact HL|]. split; [exact HH|].
  split; [exact SS|].
  split.
  { change ((4096 + 2048) / 8) with 768. replace 768 with (512 + 256) by reflexivity. unfold farun. rewrite Z2Nat.inj_add by lia.
    rewrite repeat_app. apply bytes_at_app. split; [exact SH1|]. rewrite repeat_length. change (Z.of_nat (Z.to_nat 512)) with 512.
    assert (P8 : P mod 8 = 0) by (apply (mod8_of P 4096); [lia | exact M2 | exists 512; reflexivity]).
    rewrite (shad_add8 P 4096 P8 eq_refl) in SH2. change (4096 / 8) with 512 in SH2. exact SH2. }
  split; [exact US | exact TL].
Qed.

Theorem mal_sec_ART : forall (m : mem),
  munch W mA m -> wmono asegs mA m -> vis_rep L (shw P n :: rtA_allow Σ) mA ->
  shdr m P msz (needed2 n) (Z.of_nat (length (sec Σ))) -> stk asegs m P (P + msz) -> stk asegs m (shad P) (shad (P + msz)) ->
  ahdr m (P + 4096 + 2032) n -> lch m (P + 4096) (P + 4096 + 2032) ->
  bytes_at asegs m (shad P) (farun 512) -> bytes_at asegs m (shad (P + 4096)) (farun (2048 / 8)) ->
  bytes_at asegs m (shad (P + 4096 + 2048)) (ushadow n) ->
  bytes_at asegs m (shad (P + 4096 + 2048 + ru8 n)) (farun ((smsz n - 4096 - 2048 - ru8 n) / 8)) ->
  sec_core m PAB 0x4000 (Z.of_nat (length (sec Σ)) + 1) -> sec_pad m -> sec_junk m ->
  (exists ws, u64arr asegs m PAB ws /\ Z.of_nat (length ws) = 0x4000
              /\ firstn (length (sec Σ) + 1) ws = map (fun s => Z_to_bv 64 (s_mb s)) (sec Σ ++ [sec_new P n])) ->
  depot_rep D' (DEP_BK (hash_of (d_hs (dep Σ)) 1)) DNB SSB m -> hash_of (d_hs D') 1 = hash_of (d_hs (dep Σ)) 1 ->
  ART_A Σk m.
Proof using Hn HA HG LOW LOR SPT WF.
  intros m MU WM VIS HD SK SS HH HL SH1 SH2 US TL SC PAD SJ WS DR Dh.
  pose proof ms_geok as HGk.
  pose proof ms_geo as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17).
  assert (HDS0 : forall k s, nth_error (sec Σ) k = Some s -> ~ In k DS).
  { intros k s Hk [E|[]]. pose proof (proj1 (nth_error_Some (sec Σ) k) ltac:(rewrite Hk; discriminate)). lia. }
  pose proof (kv_reg Σk W [] HGk (ris_of_whole (l_SB (lay Σk)) W [] ms_ris) ms_fa ms_shad_reg) as KR.
  pose proof (kv_pchunk Σk W [] HGk ms_slot ms_shad_slot) as KP.
  pose proof (kv_schunk Σk W DS HGk ms_shad_app ms_secmap) as KS.
  apply ART_intro; [exact WF | | | | | | | | | | |]; cbn [lay pr ca ca_init sec sec_nres aw ql qg dep fs0 fs2 fs4 ia_init credit live frames mal_sec].
  -
    apply (consts_rep_frame L mA m (ART_consts Σ mA HA)); [|exact WM].
    intros a Ha. apply MU. destruct (Z.eq_dec (bv_unsigned a) (T + 0xc60)) as [E|NE].
    + apply (disjoint_outside W (T + 0xc60) 1); [|lia]. apply ms_T; [lia | lia|]. cbn. split; [lia | exact I].
    + apply (kvx_consts Σ W TZ IZ ms_img ms_T ms_grantx); [apply dsjb_all; vm_compute; reflexivity | cbn; split; [lia | exact I]
                                                                                | exact Ha | exact NE].
  - intros c Hc. exact (reg_rep_transport W _ c _ mA m (ART_prim Σ mA HA c Hc) MU WM (KR c Hc ltac:(intros []))).
  - intros c Hc. exact (pclass_rep_transport W _ c _ _ mA m (ART_cache Σ mA HA c Hc) MU WM
                          (kv_pclass Σk W TZ ms_T c Hc ltac:(cbn; unfold pc_addr; split; [lia | exact I]))).
  - destruct (ART_chunk Σ mA HA) as [Pc Sc]. split.
    + intros c i st Hc Hi. exact (pchunk_transport W _ c i st mA m (Pc c i st Hc Hi) MU WM (KP c i st Hc Hi (fun X => X))).
    + intros k s Hk. cbn [sec] in Hk. destruct (Nat.lt_ge_cases k (length (sec Σ))) as [X|X].
      * rewrite nth_error_app1 in Hk by exact X.
        exact (schunk_transport W k s mA m (Sc k s Hk) MU WM (KS k s ltac:(cbn [mal_sec sec]; rewrite nth_error_app1 by exact X; exact Hk)
                                                                  (HDS0 k s Hk))).
      * rewrite nth_error_app2 in Hk by exact X. destruct (k - length (sec Σ))%nat as [|j] eqn:Ej; [|cbn in Hk; destruct j; discriminate].
        cbn in Hk. injection Hk as <-. replace k with (length (sec Σ)) by lia.
        exact (ms_schunk m HD SK SS HH HL SH1 SH2 US TL).
  -
    pose proof (ART_sec Σ mA HA) as (_ & _ & _ & PG & SRG & _ & NM).
    assert (IMG : forall a k, 0x10000 <= a -> a + k <= SEGTOP_A -> (a + k <= INST + 0x70 \/ INST + 0x2d0 <= a) ->
                 (a + k <= 0x1a1348 \/ 0x5b1370 <= a) -> disjoint_from W a k).
    { intros a k H1 H2 H3 H4. apply ms_img; [exact H1 | exact H2|]. cbn [disjoint_from]. split; [exact H3|]. split; [exact H4 | exact I]. }
    unfold sec_rep, sec_page, sec_range, name_cells in *. destruct NM as (N1 & N2). cbn [lay sec sec_nres mal_sec].
    rewrite length_app. cbn [length]. rewrite Nat2Z.inj_add. cbn [Z.of_nat Pos.of_succ_nat].
    split; [exact SC|]. split; [exact PAD|].
    split; [destruct WS as (ws & W1 & W2 & W3); exists ws; split; [exact W1|]; split; [exact W2|]; rewrite Nat.add_1_r in W3 |- *; exact W3|].
    split; [apply (rw_cells_transport asegs _ mA m _ _ PG MU WM); cs_size; apply IMG; unfold i_sec_page, INST, g_instance, SEGTOP_A; lia|].
    split; [apply (rw_cells_transport asegs _ mA m _ _ SRG MU WM); cs_size; apply IMG; unfold i_sec_range, INST, g_instance, SEGTOP_A; lia|].
    split; [exact SJ|].
    split; [apply (rw_cells_transport asegs _ mA m _ _ N1 MU WM); cs_size; apply IMG; unfold SEGTOP_A, INST, g_instance; lia|].
    apply (rw_cells_transport asegs _ mA m _ _ N2 MU WM). cs_size. apply IMG; unfold SEGTOP_A, INST, g_instance; lia.
  - exact (quar_rep_transport W Σ mA m (ART_quar Σ mA HA) MU WM
             (kv_quar Σk W [] TZ IZ HGk ms_img ms_T ms_slot ltac:(cbn; unfold qcacheT, pc_addr; split; [lia | exact I])
                ltac:(apply dsjb_all'; vm_compute; reflexivity) ltac:(intros i' Hi' [])
                ltac:(pose proof (ART_wf Σ mA HA) as (_ & _ & _ & _ & HQw & _); exact (proj1 (proj2 (proj2 HQw)))))).
  - unfold dep_rep. rewrite Dh. exact DR.
  - exact (fs_rep_transport W Σ mA m (ART_fs Σ mA HA) MU WM
             (kvx_fs Σ W TZ IZ (geo_of_ART Σ mA HA) ms_img ms_T ms_grantx ms_fshad ltac:(apply dsjb_all'; vm_compute; reflexivity)
                ltac:(cbn; split; [lia | exact I]))).
  - exact (ia_rep_transport W Σ mA m (ART_ia Σ mA HA) MU WM (kv_ia W IZ ms_img ltac:(apply dsjb_all'; vm_compute; reflexivity))).
  - exact (shadow_rep_transport W _ mA m (ART_shadow Σ mA HA) MU WM (kv_shadow Σk W DS HGk ms_shad_app)).
  - exact (vis_rep_wmono _ mA m VIS WM).
Qed.

End MalSecArt.
