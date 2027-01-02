(*                          (api r2          ASAN, pin         , lps         ): D17b/DUA/Tr2/AsanW/F_afree_icpt.v
   (                             ,     's move       ), the r2 port of the 11-15 AsanW/F_afree_icpt (        copy md5
                                    =      , 14 replay lines: never read).     DONOR (                 ; the     's     
   approval       ): the UNREPLAYED               copy, md5                                  (0 replay lines; its statements
   =        's, 60 sentences,                  ; the same 11-15 AddrA; BYTECMP ___interceptor_free equal). Paths by
   port_r4 +            (         ); image values relabelled to the r2 names in the tier's spellings (           's
   F_afree_front / F_afree_iseg,             's F_afree_tail, ADepot_iface, LibA.Shadow.KHIGH) by                      ;
   no statement shape changed. Every proof rebuilt from zero on r2. Symbol plus offset only. *)
(* reloc14 6b4c7af1106112ee9b0e503ef7cbb722 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes Decode Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.   (*                addr! for the relabel sums *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.   (*                LibA.Shadow.KHIGH *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AQConst. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ADepot_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKitQ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_apoison. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_aalloc_s. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_aalloc1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_afree_iseg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_afree_front. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_afree_tail.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_F_afree_icpt () := KReplay.lz_vm "##QjI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib5Frame3ivlC<!sgT4D17b3DUA3Tr25AsanW9F_apoison<!s,%_cells!tl`5munch!siawmono!uYi4AImg5asegs!w[,5Lists7ListDef6Forall!w|?prod!sF/!yv4Z!sd45Logic2or00C56Stdlib6ZArith6BinInt1Z2le!zr>Z!zMI1C!u,;3fst!td83and00!s^=snd!u&<3addC!vh::!vh%_ind!xo`=disjoint_fromK!u974True01K!|wA!sFC2K!xaA1K!v]<1I4!v@&9micromega:ZM!s1';!vU%!up$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!u[=3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@!w47!sD,!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#3-<uni!t\?4kind!vD8!t|36!sJF4K!uHL!tA77EnvRing5PExpr!wd8!sI2!zYE3Op2!spG!}N>!va$!vAG5!sj<!#<u&2!x6<8B!sl&!sH6!{C-CZ!sT$Checker_sound!~p82eq01!y,=bool!#@,-!sF81I!t$;0!ttA=!tt0C!|7<4fi!u5/!#9f51!#7\Y4Step8rw!#>}$I!#8IYCells4cell00K!sje1C!#D`?7Z_to_bv!t8f4C!sj_8!vS$_at!slZ3Mem5wr_at!#=J;6of_n!t/\!tu%:!tu%size!uegwf!ue^8byte!vQ^!tX%;!tX%!sr$!so`7cell_wf!#B/;6length!#B2<powI!#<t?!#C325Peano2l!yK_3mrd!se^2w!#6<+!#D5$4List9nth_errorI4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!#M:bB!#4;&_transpor!|+=2ltC!#Cm7notC!u:J>Riscv!sE+5wview".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* [comment removed for export] *)
Local Ltac band_lin :=      (* [comment removed for export] *)
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.
(* [comment removed for export] *)
Local Ltac qlia := first [ LiaTuning.zify_prune; LiaTuning.zify_noeuclid; Z.euclidean_division_equations_cleanup; xlia zchecker
                         | LiaTuning.zify_prune; Zify.zify; xlia zchecker ].
Local Ltac leaf2 := first [ left; qlia | right; qlia | qlia ].
Local Ltac band_leaf :=
  first [ leaf2
        | match goal with B : sclr ?a _ |- context [?a] =>
            let B' := fresh "BB" in pose proof B as B'; unfold sclr, KLS in B'; destruct B' as [B'|B']; leaf2 end
        | match goal with B : iclr ?a _ |- context [?a] =>
            let B' := fresh "BB" in pose proof B as B'; unfold iclr, AIMG_LO, AIMG_HI in B'; destruct B' as [_ [B'|B']]; leaf2 end
        | match goal with B : ablk ?a _ |- context [?a] =>
            let B' := fresh "BB" in pose proof B as B'; unfold ablk, KLS, AIMG_HI in B'; destruct B' as [[? B']|[B' ?]]; leaf2 end
        | lia ].
Local Ltac band_disj := cbn [disjoint_from fst snd]; repeat match goal with |- _ /\ _ => split end; first [exact I | band_leaf].
(* [comment removed for export] *)
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof. intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= AddrA.img_lo + k * 18446744073709551616 /\ AddrA.img_hi * k <= a.
Proof. intros a n H G2. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma ablk_int {rc : runConstT} : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ AddrA.img_hi <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Ltac band_int H :=
  let k := fresh "k" H in let A := fresh "KA" H in let B := fresh "KB" H in let C := fresh "KC" H in let D := fresh "KD" H in
  let G1 := fresh "G" in let G2 := fresh "G" in
  lazymatch type of H with
  | sclr ?a ?n =>
      assert (G1 : 0 <= a) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia); assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (sclr_int a n H G1 G2) as (k & A & B & C); clear G1 G2
  | iclr ?a ?n =>
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | 4096 <= ?a /\ (?a + ?n <= _ \/ _ <= ?a) =>      (* [comment removed for export] *)
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | ablk ?lo ?hi => let E := fresh "KE" H in destruct (ablk_int lo hi H) as (k & A & B & E & C & D)
  end.


Ltac ub H := let X := fresh "Y" in pose proof H as X; unbox X.
(* [comment removed for export] *)
Local Ltac lia0f := zify_prune_relevant; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lk2f := zify_prune_keep2; zify_noeuclid; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lk3f := zify_prune_keep3; zify_noeuclid; Z.euclidean_division_equations_cleanup; xlia zchecker.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1. Context {rc : runConstT}.
Lemma rw_cells_of_u64arr : forall m A ws,
  u64arr asegs m A ws -> rw_cells asegs m A [CB (8 * length ws) (u64s ws)].
Proof.
  intros m A ws [B W]. split; [split|].
  - cbn. split; [apply u64s_length| exact I].
  - cbn [cells_bytes cbytes app]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize Nat.add]. replace (Z.of_nat (8 * length ws + 0)) with (8 * Z.of_nat (length ws)) by lia. exact W.
Qed.

(* [comment removed for export] *)
Lemma poison_cells_frame2 : forall m m' W,
  poison_cells m -> munch W m m' -> wmono asegs m m' ->
  Forall (fun iv => (addr! (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x80)) <= fst iv \/ (AddrA.d__ZN6__asanL19malloc_context_sizeE <= fst iv /\ snd iv <= (addr! (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x78))) \/ snd iv <= AddrA.a____interceptor_free_1) W -> poison_cells m'.   (* [comment removed for export] *)
Proof.
  ltac2:(KReplay.run1z (kr_t_F_afree_icpt ()) [] "#%Ojp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;Q10Q11Q!sG%9O1S1:O1S1;pB1!t:$<Q1<g002]S1=g003=S1>!sa$4>S1?f2!s2$5[S1@f1f3f2O3g006^S1Ag007aS1Bf4f3!s<$92S1Cg009SS1Dg00:3S1EQ1EO2S1FQ1Fg00:QS1Gg00:kS1Hg00;GS1I!uN/;eS1J!s4$J!s='J!s%42!s+-!s/%!v%$!s$5S1K!s3/L!s3/Mg00<JS1NQ!ts$f0O3S1OO2Q!to$<gS1PQ1HQ!tm,!tS5!s%/J!tb4J!te&S1QO1S1R!s2%SO1S1TO!tw4UO1S1V!s8/WQ!t]%Hg00=BS1X!tw/Y!tg-!s%%!uS0ZO2!sa$Q!sO62!ve4!uS8!u'$[O1S1\!tz3]!s71!s;%^O2O2O2i202ivpB0120S1_f3O3!u-%!t\$^f1O2S1`Q1G!uO&_S1af2!s=%bQ1WO2Q!w?&Zf!u:'bQ1M!t+%S1cg00><Q1FQ1_Q1=Q1FO1S1dg00>_S1ef0!zM%i211W!tT$1g00?jS1fQ1eg00@FS1g!s\$!{4%e!sq$D!tr'd!th%Q1MQ!y0+1O3S1h!y0$!tj'WQ!s7%HQ!w]+!sL$iQ!wA-iQ!v3'Q1C!u$%!sL%jQ1ef2f8f7O3!td&fS1kQ1F!u3%f9f8O3!}X%!s+/i221lpB1122f0!u$>g00AFS1l!th&2f1O4S1mO3S1n!u=3n!u=1Q!sM%o!u>/o!u>-!u1&;f:!~Q$AfS1p!tO'af<f;O2f5!s^$f4f<!sZ%ef3!s@$!xw+!s%%kg00BAS1qg00BmS1rg00CYS1s!u8%DBS1t!s1&kS1uQ!s%'g00EJS1v!z5%wO1S1xO1S1yO2Q!sc$Q!s^$Q1wO2S1z!s4'uQ!sY$2S1{O!#4^$EiS1|O2S1}Q1kQ1qQ1r!sg1uQ1yO1S1~O2S20!sB'!sx+vO2O3S21O3Q1|O2!sk=~O1O2Q!sO<!t%,!sX%xO2S22Q!tv%!sX9!st6}Q1gQ1qO1O3!s$,!|0$qO1g00FUS2!wH$!s+$g00G3S24Q1Ef4O2f2g00GQS25Q1EO1O4f1Q!sC%3O2O4g00GoS26!sC$g00HMS27g00I1S28!s;'I\S29g00J;S2:Q2:g00J[S2;g00K;S2<Q!sQ&Q29Q!sG$Q!sB%_S2=!sB:LCS2>!t|%LnS2?!s1%MQS2@!vH$3O2S2AQ!s4&!#8V%!w[$Bg00N4S2Cg00N[S2!~?%WO2S2E!uF$O>S2FO7g00O^S2G!tO7Q!tf9Q!ta$Q!sy&ZO2S2HQ2CQ2AO4Q2FO7!s^BB!sS$!sd%MO2S2I!s^&O7!t^$PBS2JQ2:O1Q27!tf\^O2S2K!tf2!s}B<!t<VI!t1$!wG%!#;8%2S2L!tA+!sz:!w7WE!t9$L!w+I!t`%4O2S2M!s^$H!w++!s`B!sU%K!w[-!vW,!v@WB!u,OM!wx0O7O8O8O8g00Pd!s],;O2S2Ng00QFf0!}q$R8g00RRS2Og00S2S2PO2g00SRS2QQ!s;%lf0f2O2Q2PO3dg00TX!|\%U7S2Rf1O3O4S2Si234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8i294__x4!s4$9!wc$!s%+!#95&0f!yS$T!#>E10!#9~$2T!#>E'Q!#?$&Q1Mf4!#:q0!s6%Hf5!#:a+f5!#:`,!t;'3f4!#:J+6f3O2O2!#<a4pB1126!s+$7!s+$8!s+$9f0f5f6f<f=f:f;f3O7i2:7__arith!v:$:f0O4Q1eQ1kQ1FQ!#<|'5f4O!#=|$<f;O3ei2;2IH!v5$;i2<2H!v]%<i2=2H!vw%=!#@W$i2>2hi!s2$>i2?2lo!s2$?f1f0O2i2@1pi2A1zn200112@01012112A12Ai2B1x!sU$Bf8f4O7i2C2HB!s8$Ci2D2HA!s2$Di2E1n!s1$Ei2F1!s<%F!wp'`Q1cQ1ef8!#As$!vH4E!s+$FQ1Pg00UUS2UQ1Bf7Q1^!#>-$VZS2Vg00W^S2Wg00XbS2XQ18!#E{0J!s+4K!#EH4O1O2O1S2YQ1kQ2VQ2WQ!sq9!#JU1J!s>7RO1S2Z!t38!t?4[!t?X!s%%T!t,?S2\!t0%]!t0C2Q1UO1S2^O!tj2_!s`@2Q!#K$-!sX%`!sXB!t2/S2a!s[%bQ1gQ2VO1O3S2cO3S2dO3S2eO3S2fO3S2gO3S2hO4S2iQ1PQ!xu+!t\2!#KE-!#Js62j!uFC!se+!w>5!u5%!xC4S2k!t84!uK$l!uK/mO4!u/<!t6-!sr5S2n!u&=!#N,7!sA22Q!#N/+S2o!t-3!s$+!u&$p!y@F!v84!s{Cq!v#/rO3S2s!v+12\!w]I!s%>J!s%O3!t~<!s$$S2t!sGA!uO'u!uO/v!uJ2a!uJ7J!s%~!u+F!s$@S2w!uO'x!u232R!s?%y!s?'y!uq/zO3S2{O3S2|!{M;!tv+!#5%=S!tnC}!tL%g00YH!tg$9!t0$3!u,'~!tc-30O4!tV,Z!wSi!v@$!s$E2O1S31!t[/2O4!#>n$O2O2S33!vC$iQ33O2f!tu'9Q1^Q2h!v`/:Q2jQ!#3B0:Q2nQ!|O1:Q2\Q!z>1:Q2aQ!wT1:Q2}Q!v4-:Q1ZQ!tg1!sS,;!tG'S34!s<0!tJ3;!tJ5;!tJ5;!tJ2;!tJ3S35!sT/!v#-34Q35O2O2f0!sE&=!v35>!tg5>!tg5>!tg5>!tg2>!tg3!sQ,?!t2'S36!s<0!t53?!t55?!t52?!t51S37!sR/!xu4?!uh/36Q37!s^%!v1+A!uv5B!tg5B!tg5B!tg2B!tg1!sO,C!su'S38!s<0!sx3C!sx2C!sx/S39!sP/!u_4C!xI5C!uQ/38Q39!wa'!ut+E!ua5F!tg5F!tg2F!tg/!sM,G!s`'S3:!s<0!sc0G!sc,S3;!sN/!uJ4G!uJ5G!wu5G!u:/3:Q3;!u]'!u_-I!uL5J!tg2J!tg,!sK,K!sK'S3<!s9+!sN&S3=!sO/!u54K!u55K!u55K!wI5K!t{/3<Q3=!uH,!uJ-M!u72N!tg,>Q1p!s<,!tg3N!#4Q+?!s<0!}\'@!s<0!z|'A!s<0!xY'B!s<0!vK'CQ3>O2S3DO2S3EO2S3FO2S3GO2Q1pg00ZLS3H!tm0g00[RS3I!s;'g00\SS3Jg00]3S3KQ2hO1O1S3LO4!sj%^;S3M!s=$g00_AS3N!sb-`ES3O!sC$S3P!sX'aNS3QQ2YO1Q3MQ2gO1Q1fQ1pQ3QQ2[!s<&f!s<0]!s<&e!s<0_!s<&d!s<0`!s<&c!s<0b!s<%!#:q&1S3R!sD$fO4!s$,Q1pQ1HQ2R!#[u$3SQ!#SK%aQ1^Q!u|$bSS3TQ1:Q3PO2S3UO1O2g00c3!#>j&3O1O1!s3$7O1O2S3VO2S3Wg00cPS3Xg00coS3Yf0Q3UO2Q2QQ1;g00dGS3ZQ1BfPg00eFS3[!tD+f!#=%%O3g00fDS3\!tN%f1O3!#Q%&i2G1ipB112GS3]O2Q1=g00fbS3^O1Q1=Q1>O1Q1<!s%$EQ1=!u}$Q2Uf5f3f1f!yE$_Q1@f5!#k9$S3`Q1Af7f5f4O3S3aQ1ef7f4Q3JQ3Kf!#EX$3S3b!|+$Hf9f6!#Tx$S3cQ3I!s6%!sS&4!w7%dO4S3eQ3If:f7f6!sC&5!sC%f!z:$gaf9f8f7!ss%f3f2!tj$:S3gf0n20010!s#$12!s-%0pB!s+9i2H2cspB012!#VI$Fi2I2m'!s2$Ii2J1m!s1$J!#VH&K4seg!sW%KS3hQ1=Q!vYA3_Q3`Q3aQ3bQ3e!#Xw7!#U[&H!#U[$!s+$I!s+$J!s+$1!s+$KS3i!t=Q!zS%2Rf5O2S3j!zc+f5Q3dO2Q!z1%k!se$!sQ'0O2S3lg00i1S3mf0Q3fO2!zy$iMS3n!zF+ifS3of;f8Q!z@$f7f!z:&Q2JQ1:O1S3pO3O1!uU-GS3qO2S3r!t9&6O2f:!x6;sf1n201!x6K!x0/!x&%!w}/!wu't!wuRj!wuauf0Q1BfOfQfP!#67$fGfMfLfJ!}g$L!#n7&!#n'&Q!#m\%Q!#mG%!#cyAK!#eF/Q2NQ2S!#b]$!#bQ$!#bH$!xa$^!#4W%vf0!#_J$Q3veS3w!tPE!#f7V?!tm'!#jp$!#M2'[O1S3x!}~%yO2O3S3z!u:$E!u:+!#iUVH!u~2!sS?!t?&!#mP-!vW=G!#7z,yO2S3{!#e70!vs&|Q1HQ3{!#e;'!w&+!sg0LO2S3}!sg+!s\&}!s\+eS3~O4O:i2L2H!sh%Li2M1H!s1$MS40Q1pQ3WQ3]!~dT3cQ3eQ3H!#6O$f5O4Q3g!|o$0!|op41!|oRc!|o`42!v$UMf4O1Q3N!#9o&Of4O1O4S43Q3N!#9g&Of5O1O4Q3s!#9DP!vCI4!u+Q43!vCa5!vCU!#8y0JQ!#@X%!vJ%2O1!#92&46Q3XQ!#@3$!sI'5O1O2S47!#@B&Q3Z!#8u-!#@6/Q!#@1%Of6O1!#@5-!u2$GS48O2S49!t\,6Q3JQ47!tP-:!tP56!t,$!tM-<f9!tM&8!tM:7!tM9;O2!xr'!#:$$1!xrk<!xrR9!xra=!xrT46Q48Q4:Q!#<xw4>!uvR6!uva?!#<x$QfSfR!#<x%IfOfNfL!#<x%3wQ!#6}$S4@pB212<!s+$=!#7-$!#7%$Q41Q42Q44Q45Q4<Q!vt];!ylzA!vtR8!vtaBQ!vK=!#M?+!#M4'3}!}j&C!t_$PQ3lQ!#E9$L!}f$!#E4&Q3oQ1BfPQ!#LJ&!#E1'!#E%54DO2Q!#;b$4CQ4DQ3hQ!#GNU3jQ3r!#3n/f!#3i'E!t}3JQ3Kf6!#d0%!u-0!#3q-!u+@F!#3`{G!urQ3r!xraH!w1UkQ3qQ4E!#3`&!#<LqI!uvRk!uvaJ!#3`$PfRfQ!#3`%HfNfM!#\Q$!#3`0K!#3Z5!zm%4GQ!vh]F!#@6yL!vhRq!vhaMQ!v?7!#3N,?Q3G!s/$H!#^U/Q!#\t&2j!}Q%Q2mO1O1S4N!s_&M!s8$Q!#\`&2jQ3O!s9$S4O!sI&QQ2lO1Q!#[3+!#[%+2jO2S4P!~{+!t6'TQ1:Q4OO2S4Q!#?w,R!#?w'4Q!#?k,!#5$-!sg$!#?m34O!#?i6SO2!y:&3tQ!#P`0!uv$fC!#P`%2jQ4N!#P`gD!s2$!ul$T!#PkH!sS%U!#Lg'4UeS4V!#Pk}4T!#Pk,5O1S4WO2S4XO3S4Y!#Paj!ut-!sS?!t?&!#PaP2jQ!u%%Z!#Pa1!vi%[Q1HQ4Z!#Pa=!x]$O2S4\!sg+!s\&\!#Pa,4]O4O:!|^/S4^Q1pQ4RQ4S!#@_54>Q!#Ac0!y{%E!#Ac%!y{%4VQ!t#%S4_!s|$!#AcH4AQ4BQ!sY=!~I,!||+4\!|d&`!#<r14N!#>q>2j!#<k?aO2Q!u}&`Q4a!#7&/4IQ!#7z0!uw%D!#7z%!uw4b!uq6!sv0LQ4MQ!sM7!#50,@Q3F!#50/!#n5%!#50'n!#50&s!#50$c!#50+s!#50-nQ3O!s9$S4d!#50+pO!#i`$rO!#i`-q!#5F/!#5H/nO2S4e!#5H,n!#5H,dO2S4f!#5H,g!#5H+f!#5H:n!#5H7d!#5H6h!#5H=nQ2sf?!#5H&nQ4c!#5Hm!ul$i!#5HI!sS$j!#5H+jeS4k!#5H~i!#5H,6O1S4lO2O3S4m!#5Eki!#5EHm!#5EVnQ4lO2S4n!#5E2!vf$o!~J$n!#5E>nQ4cO2S4p!#5E+!s\%p!#5E-q!#5E4r!~F$gQ4h!#5EG!yx$A!#5E&!yx$4kQ!t#%S4s!s|$!#5EO!sY<!#5E,!|y'4p!|a&t!#5E2c!#5E?n!#5E?uO2Q!u}&tQ4u!#5EA!uw$@!#5E&!uw3v!uq6!#5E5v!ue?3AQ3E!#5E/!#|A%!#5E'\!#5E&!$\Z$4w!#5E+v!#5E-\Q3O!s9$S4x!#5E+u!#CO:\O2S4y!#5,,\!#5,,xO2S4z!#5,,{!#5,+z!#5,:\!#5,7x!#5,6|!#5,=\Q2vf;!#5,&\Q4w!#5,m!ul$}!#5,I!sS$~!#5,+~eS50!#5,~}Q4XO3S51!#4uk}!#4uG!t?&!#4uQ\!#C<$52!#4u2\O2S53Q1HQ52!#4u>\Q4wO2S54!sg+!s\&4!#4u,55!#4u356!}v${Q4|!#4uG!yh$=!#4u&!yh$50Q!t#%S57!s|$!#4uN!sY=!#4u,!|i'54!|Q%58!#4u2w!#4u?\!#4u>59O2Q!u}%58Q59!#4uA!uw$<!#4u&!uw3:!uq6!#4u4!sM7!#4u,BQ3D!#4u/!$1}%!#4u'a!#4u&|O1O1S5;!#4u+|!#4u-aQ3O!s9$S5<!#4u+x!#C<%{!#C</yO1S5=!s?$z!s?+5=!#CP/!#5K/aO2S5>!#5K,a!#5K+5<O2S5?!#5K+5@!#5K'5?!#5K:a!#5K65<!#5K55A!#5K=aQ2|f7!#5K&aQ5;!#5Km!ul$B!#5KI!sS$C!}d+5CeS5D!#5K}5B!#CR+3xO1S5EO2O3S5F!#5[j!uq-!#5[?F!#5[VaQ5EO2S5G!#5[2!vf$H!~`$G!#5[>aQ5;O2S5I!#5[+!s\%I!#5[-J!#5[4K!{S$@Q5A!#5[G!yx$9!#5[&!yx$5DQ!t#%S5!s|%!#5[O!sY<!}+,!|y+5I!|a&M!#5[15;!#5[?a!#5[?NO2Q!u}&MQ5N!#5[A!uw$8!#5[&!uw3O!uq6!#5[5O!ue?3CQ!$?e$!#5['!$@3%!#5['}!#5[%30!#5[$P!#5['30!#5[-}Q3O!s9$S5Q!#5[+~!#CR:}O2S5R!#5,,}!#5,,QO2S5S!#5,,T!#5,+S!#5,:}!#5,7Q!#5,6U!#5,=}Q30f3!#5,&}Q5P!#5,m!ul$V!#5,I!sS$W!#5,+WeS5X!#5,~V!#QY,!$x_&5!#_uk!un-!#5&?!#_uW}!u',S5!#_z3!vh$[!~4$!#_z?}Q5PO2S5!#_z+!s\&!#_z-5!#_z45^!~0$TQ5U!#5/G!yz$5!#5/&!yz$5XQ!t#%S5!#_zT5!#_zE!|{+5!#_z%5!#_z25P!#5/?}!#5/?aO2Q!u}&`Q5!#_zB!uw$4!#5/&!uw3!#_zH5!#_z@!$Kv&!$M{$!#4~'1Z!#4~&2!#4~$!#_q+32!#4~,1ZQ3O!s9$S5!#_q+31!#4~91ZO2S5!#_Y,!t6&!#4~$dO2S5!#_Y,5!#_Y+5!#_Y:!sg$!#4~4!#_Y65!#_Y=!uv$f2!$?]&ZQ5!#_YhH!#4sH!v6%i!#4s+ieS5j!$?]~H!#QG%k!#4fj!ua-!#4f?k!#4fU1Z!#QG%l!$?@2!vV$m!}f$l!$?@>ZQ5cO2S5!#`#+!s\&n!#4a-o!#4a4p!}b$gQ5!#_>G!y]%4!$0B&!y]$5jQ!t#%S5q!s|$!#4aO!sY<!#4a,!|^'5n!|F&r!#4a2!#_>?1Z!#4a?sO2Q!u}&rQ5s!#4a@!uw%3!#~Y&!uw3t!uq6!#4a5t!ue;!s$/i2N2P7pB012Ni2O2P6!s2$O!%$=$n21!$,H+1!#~f'12Mi2P2P5!s2$P!sREQ2P!%,&$Q!sRER2P!%,d$R!sRES2P!%&g$S!sRET2P!$$<$T!sR=Q1?f6O1ei2U1D!vQ$Ui2V2H!%E;$Vi2W2WM!s2$Wi2X2MU!s2$Xi2Y2PC!s2$Y!s+$!t7%!$%_%o").
Qed.

(* [comment removed for export] *)
Definition ek_seps (ek : enq_kind) (L : alayout) (hm lst : Z) : Prop :=
  match ek with
  | EkAppend _ _ _ _ _ _ _ _ =>
         (hm + 24 <= lst \/ lst + 8192 <= hm)
      /\ (al_nodes L + 1048576 <= lst \/ lst + 8192 <= al_nodes L) /\ (al_store L + 8388608 <= lst \/ lst + 8192 <= al_store L)
  | EkNew full _ _ _ _ _ _ _ _ _ b _ =>
         (hm + 24 <= b \/ b + 8192 <= hm)
      /\ (al_nodes L + 1048576 <= b \/ b + 8192 <= al_nodes L) /\ (al_store L + 8388608 <= b \/ b + 8192 <= al_store L)
      /\ (full = true ->
             (hm + 24 <= lst \/ lst + 8192 <= hm)
          /\ (al_nodes L + 1048576 <= lst \/ lst + 8192 <= al_nodes L) /\ (al_store L + 8388608 <= lst \/ lst + 8192 <= al_store L))
  end.

Definition dk_seps (g : gqd) (L : alayout) (hm : Z) : Prop :=
  g_drain g = true -> g_full g = true ->
     (hm + 24 <= g_lst g \/ g_lst g + 8 <= hm)
  /\ (al_nodes L + 1048576 <= g_lst g \/ g_lst g + 8192 <= al_nodes L) /\ (al_store L + 8388608 <= g_lst g \/ g_lst g + 8192 <= al_store L).

(* [comment removed for export] *)
Lemma ek_pre_pure : forall ek RNG L t nb lst n hm m,
  ek_pre ek RNG t nb lst n hm m -> ek_seps ek L hm lst ->
  iclr t 4096 -> AIMG_HI <= hm -> AIMG_HI <= al_nodes L -> AIMG_HI <= al_store L ->
     (hm + 24 <= lst \/ lst + 8192 <= hm) /\ (hm + 24 <= ek_b ek lst \/ ek_b ek lst + 8192 <= hm)
  /\ (t + 4096 <= lst \/ lst + 8192 <= t \/ lst = 0) /\ (t + 4096 <= ek_b ek lst \/ ek_b ek lst + 8192 <= t)
  /\ (al_nodes L + 1048576 <= lst \/ lst + 8192 <= al_nodes L) /\ (al_store L + 8388608 <= lst \/ lst + 8192 <= al_store L)
  /\ (al_nodes L + 1048576 <= ek_b ek lst \/ ek_b ek lst + 8192 <= al_nodes L) /\ (al_store L + 8388608 <= ek_b ek lst \/ ek_b ek lst + 8192 <= al_store L)
  /\ 0 <= lst /\ lst + 8192 <= ATOP /\ 0 <= ek_b ek lst /\ ek_b ek lst + 8192 <= ATOP
  /\ (lst = 0 \/ (addr! LibA.Shadow.KHIGH) <= lst) /\ (addr! LibA.Shadow.KHIGH) <= ek_b ek lst.
Proof.
  intros ek RNG L t nb lst n hm m EK ES T0 H0 N0 R0. unfold AIMG_HI in *. band_lin.   (* [comment removed for export] *)
  destruct ek as [nx bsz cnt hs cnt24' maxc' csz' stj' | full nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs0]; cbn [ek_pre ek_seps ek_b] in *.
  - destruct EK as (NB1 & LB & CNT & BSZ & BSZN & NX & LA & LEN & LJ & L0 & L1 & DTL & DHL & CR' & STS' & RL). atop_facts. lia.
  - destruct EK as (FULL & SB & CR & CH & LCH & CNT & NTH & IXS & STS & HB & BJ & SBP & B0 & BL1 & DTB & DTL & DBL & DHB & DHL & RB).
    destruct ES as (S1 & S2 & S3 & S4). atop_facts.
    destruct full; [destruct FULL as (NB1 & LB & NX & BSZ & L0 & L1 & LA0 & LEN0 & RL); specialize (S4 eq_refl) | destruct FULL as [NB0 LST0]]; lia.
Qed.

Lemma dk_pre_pure : forall ek g RNG L t lst hm qb' m,
  dk_pre ek g RNG t lst hm qb' m -> dk_seps g L hm ->
  iclr t 4096 -> AIMG_HI <= hm -> AIMG_HI <= al_nodes L -> AIMG_HI <= al_store L ->
  (hm + 24 <= lst \/ lst + 8192 <= hm) -> (t + 4096 <= lst \/ lst + 8192 <= t \/ lst = 0) ->
  (al_nodes L + 1048576 <= lst \/ lst + 8192 <= al_nodes L) -> (al_store L + 8388608 <= lst \/ lst + 8192 <= al_store L) ->
  0 <= lst -> lst + 8192 <= ATOP -> (lst = 0 \/ (addr! LibA.Shadow.KHIGH) <= lst) ->
     (hm + 24 <= dk_glst g lst \/ dk_glst g lst + 8 <= hm) /\ (t + 4096 <= dk_glst g lst \/ dk_glst g lst + 8 <= t)
  /\ (al_nodes L + 1048576 <= dk_glst g lst \/ dk_glst g lst + 8 <= al_nodes L) /\ (al_store L + 8388608 <= dk_glst g lst \/ dk_glst g lst + 8 <= al_store L)
  /\ 0 <= dk_glst g lst /\ dk_glst g lst + 8 <= ATOP /\ (dk_glst g lst = 0 \/ (addr! LibA.Shadow.KHIGH) <= dk_glst g lst).
Proof.
  intros ek g RNG L t lst hm qb' m DK DS T0 H0 N0 R0 P1 P3 P5 P6 LNN LHI LZH. unfold AIMG_HI in *. band_lin.   (* [comment removed for export] *)
  unfold dk_pre, dk_seps, dk_glst in *.
  destruct DK as (MX & GC & GNB & GQB & GFST & GLST & DK').
  destruct (g_drain g); [| lia].
  destruct DK' as (QB1 & GQ & GFULL).
  destruct (g_full g); [destruct GFULL as (G1 & GLB & G3 & G4 & G5 & G6 & G7 & G8 & G9); specialize (DS eq_refl eq_refl) | destruct GFULL as [GNB0 GLST0]];
    atop_facts; lia.
Qed.

(* [comment removed for export] *)
Lemma outside_In : forall W x jv, outside W x -> In jv W -> ~ (fst jv <= x < snd jv).
Proof.
  induction W as [|[lo hi] W IH]; cbn; intros x jv Ho Hin; [tauto|].
  destruct Ho as [H1 H2]. destruct Hin as [<-|Hin]; [exact H1| exact (IH _ _ H2 Hin)].
Qed.
Lemma sub_fp_by_incl : forall W W',
  Forall (fun iv => Exists (fun jv => fst jv <= fst iv /\ snd iv <= snd jv) W') W -> sub_fp W W'.
Proof.
  intros W W' HF x Ho. induction HF as [|[lo hi] W HE HF IH]; cbn; [exact I|].
  split; [| exact IH]. apply Exists_exists in HE. destruct HE as (jv & Hin & H1 & H2). cbn in H1, H2.
  pose proof (outside_In W' x jv Ho Hin). lia.
Qed.
(* [comment removed for export] *)
End CANSEC1.
Ltac find_iv s :=
  first [ apply Exists_cons_hd; cbn [fst snd]; split; apply Z.le_refl
        | apply Exists_cons_hd; cbn [fst snd]; solve [clear - s; lia]
        | apply Exists_cons_tl; find_iv s ].
Ltac solve_sub_fp s :=
  apply sub_fp_by_incl; repeat (apply Forall_cons; [find_iv s|]); apply Forall_nil.

(* [comment removed for export] *)
Ltac reasm :=
  repeat (lazymatch goal with
          | |- rng _ _ _ => assumption
          | |- ex _ => eexists; eassumption
          | |- _ /\ _ => first [assumption | split; [first [assumption | lia | eexists; eassumption] | ]]
          | |- _ => first [assumption | lia | exact I]
          end).

Section CANSEC2. Context {rc : runConstT}.
Section Transport.
(* [comment removed for export] *)
Variables (L : alayout) (sp : word) (t hm lo : Z) (m m' : amem).
Hypothesis MU : munch [(bv_unsigned sp - 4096, bv_unsigned sp); (AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE, AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! (AddrA.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16))); (AddrA.d__ZN11__sanitizerL30internal_allocator_initializedE, AddrA.d__ZN11__sanitizerL30internal_allocator_initializedE + 4);
    (t + 3168, t + 3169); (hm, hm + 4); (hm + 16, hm + 24); (t + 2800, t + 2800 + 368);
    (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z m m'.
Hypothesis WM : wmono asegs m m'.
Hypotheses (CEIL : ATOP <= lo) (LO : lo <= bv_unsigned sp - 4096) (T0 : iclr t 4096) (T1 : t + 4096 <= ATOP)     (* [comment removed for export] *)
           (H0 : AIMG_HI <= hm) (DHT : hm + 24 <= t \/ t + 4096 <= hm) (N0 : AIMG_HI <= al_nodes L) (R0 : AIMG_HI <= al_store L)
           (DTN : t + 4096 <= al_nodes L \/ al_nodes L + 1048576 <= t) (DTS : t + 4096 <= al_store L \/ al_store L + 8388608 <= t).

Lemma ek_pre_front : forall ek RNG nb lst n,
  ek_pre ek RNG t nb lst n hm m -> ek_seps ek L hm lst -> ek_pre ek RNG t nb lst n hm m'.
Proof.
  intros ek RNG nb lst n EK ES. unfold AIMG_HI in *. band_lin.   (* [comment removed for export] *)
  destruct ek as [nx bsz cnt hs cnt24' maxc' csz' stj' | full nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs0]; cbn [ek_pre ek_seps] in *.
  - destruct EK as (NB1 & LB & CNT & BSZ & BSZN & NX & LA & LEN & [junkt LJ] & L0 & L1 & DTL & DHL & CR' & STS' & RL). atop_facts.
    destruct ES as (S1 & S2 & S3).
    xport LB MU WM ltac:(clear -CEIL LO T0 T1 H0 DHT N0 R0 DTN DTS L0 L1 DTL DHL S1 S2 S3; lia). xport LA MU WM ltac:(rewrite LEN; clear -CEIL LO T0 T1 H0 DHT N0 R0 DTN DTS L0 L1 DTL DHL CNT S1 S2 S3; lia). xport LJ MU WM ltac:(clear -CEIL LO T0 T1 H0 DHT N0 R0 DTN DTS L0 L1 DTL DHL CNT S1 S2 S3; lia).   (* [comment removed for export] *)
    xport CR' MU WM ltac:(clear -CEIL LO T0 T1 H0 DHT N0 R0 DTN DTS; lia). xport STS' MU WM ltac:(clear -CEIL LO T0 T1 H0 DHT N0 R0 DTN DTS; lia).
    reasm.
  - destruct EK as (FULL & SB & CR & CH & LCH & CNT & NTH & IXS & STS & HB & [junkb BJ] & SBP & B0 & BL1 & DTB & DTL & DBL & DHB & DHL & RB).
    destruct ES as (S1 & S2 & S3 & S4). atop_facts.
    xport SB MU WM ltac:(clear -CEIL LO T0 T1 H0 DHT N0 R0 DTN DTS; lia). xport CR MU WM ltac:(clear -CEIL LO T0 T1 H0 DHT N0 R0 DTN DTS; lia). xport CH MU WM ltac:(rewrite LCH; clear -CEIL LO T0 T1 H0 DHT N0 R0 DTN DTS; lia). xport STS MU WM ltac:(clear -CEIL LO T0 T1 H0 DHT N0 R0 DTN DTS; lia). xport BJ MU WM ltac:(clear -CEIL LO T0 T1 H0 DHT N0 R0 DTN DTS B0 BL1 DTB DHB S1 S2 S3; lia).
    split.
    + destruct full; [| exact FULL]. destruct FULL as (NB1 & LB & NX & BSZ & L0 & L1 & LA0 & LEN0 & RL). specialize (S4 eq_refl). destruct S4 as (S5 & S6 & S7).
      xport LB MU WM ltac:(clear -CEIL LO T0 T1 H0 DHT N0 R0 DTN DTS L0 L1 DTL DHL S5 S6 S7; lia). xport LA0 MU WM ltac:(rewrite LEN0; clear -CEIL LO T0 T1 H0 DHT N0 R0 DTN DTS L0 L1 DTL DHL S5 S6 S7; lia). reasm.
    + reasm.
Qed.

Lemma dk_pre_front : forall ek g RNG lst qb',
  dk_pre ek g RNG t lst hm qb' m -> dk_seps g L hm -> dk_pre ek g RNG t lst hm qb' m'.
Proof.
  intros ek g RNG lst qb' DK DS. unfold AIMG_HI in *. band_lin.   (* [comment removed for export] *)
  unfold dk_pre, dk_seps in *.
  destruct DK as (MX & GC & GNB & GQB & GFST & GLST & DK').
  xport MX MU WM ltac:(lia). xport GC MU WM ltac:(lia).
  do 6 (split; [assumption|]).
  destruct (g_drain g); [| exact DK'].
  destruct DK' as (QB1 & GQ & GFULL). split; [exact QB1|]. split; [exact GQ|].
  destruct (g_full g); [| exact GFULL].
  destruct GFULL as (G1 & GLB & G3 & G4 & G5 & G6 & G7 & G8 & G9). specialize (DS eq_refl eq_refl). destruct DS as (D1 & D2 & D3). atop_facts.
  xport GLB MU WM ltac:(lia). reasm.
Qed.
End Transport.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section WithDepot.
Variable DI : ADepotIface.

Notation free_W L sp t hm n lst ek g :=
  ([(bv_unsigned sp - 4096, bv_unsigned sp); (AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE, AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! (AddrA.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16))); (AddrA.d__ZN11__sanitizerL30internal_allocator_initializedE, AddrA.d__ZN11__sanitizerL30internal_allocator_initializedE + 4);
    (t + 3168, t + 3169); (hm, hm + 4); (hm + 16, hm + 24); (t + 2800, t + 2800 + 368);
    (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608);
    (shad (hm + 16), shad (hm + 16) + shlen (rup n 8)); (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792);
    (lst, lst + qsz lst); (ek_b ek lst, ek_b ek lst + 8192);
    ((AddrA.d__ZN6__asanL8instanceE + 0x370), (AddrA.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrA.d__ZN6__asanL8instanceE + 0x378), (AddrA.d__ZN6__asanL8instanceE + 0x378) + 32); (dk_glst g lst, dk_glst g lst + 8)]%Z) (only parsing).

Definition free_fast_post (L : alayout) (ek : enq_kind) (g : gqd)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t hm n nb fst0 lst qb b1 actx lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (id : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m' (sj' : list word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch (free_W L sp t hm n lst ek g) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ 0 < id < 2^31
    /\ rw_cells asegs m' hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)]
    /\ rw_cells asegs m' (hm + 16) [C8 (Z_to_bv 64 id)]
    /\ rw_cells asegs m' (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) (repeat (Z_to_bv 8 253) (Z.to_nat (shlen (rup n 8))))]
    /\ rw_cells asegs m' (t + 80) (tcache_post g (ek_nb ek nb) (ek_fst ek fst0) (ek_lst ek lst) (qb + ek_delta ek n))
    /\ ek_post ek t lst hm n m'
    /\ dk_post g (ek_nb ek nb) (ek_fst ek fst0) (ek_lst ek lst) (qb + ek_delta ek n) m'
    /\ u64arr asegs m' (t + 2800) sj' /\ length sj' = 46%nat
    /\ rw_cells asegs m' (t + 3168) [C1 (Z_to_bv 8 0)]
    /\ rw_cells asegs m' AddrA.d__ZN11__sanitizerL30internal_allocator_initializedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ stk asegs m' AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE (AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! (AddrA.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16)))
    /\ (forall j, 0 <= j < 32768 -> bytes_at asegs m' ((addr! (AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8)) + 8 * j) (le8 (Z_to_bv 64 0)))
    /\ ADEPOT DI L m'.

Lemma free_fast_spec : forall (L : alayout) (ia : bool) (ek : enq_kind) (g : gqd) RNG
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem)
    (t ctx hm n b1 actx lo top bot nb fst0 lst qb : Z) (uw : word) (sj : list word) (sjunk : list byte) (trt : list Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 4096 ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 (hm + 16) ->
  bv_unsigned sp mod 16 = 0 ->
  (* [comment removed for export] *)
  allocA_cells m ctx t -> poison_cells m ->
  rw_cells asegs m AddrA.d__ZN6__asanL19malloc_context_sizeE [C4 (Z_to_bv 64 30)] ->
  rw_cells asegs m (addr! (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x22)) [C1 (Z_to_bv 8 1)] ->
  rw_cells asegs m AddrA.a__ZN11__sanitizer18internal_allocatorEv_1 [C8 (Z_to_bv 64 AddrA.d__ZN11__sanitizer14PageSizeCachedE)] -> rw_cells asegs m AddrA.d__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)] ->
  rw_cells asegs m (addr! (AddrA.d__ZN11__sanitizerL7MFHooksE + 0x8)) [C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m (AddrA.d__ZN6__asanL8instanceE + 0x318) [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)] ->
  rw_cells asegs m (addr! (AddrA.a____interceptor_free_1 + 0x8)) [C8 (Z_to_bv 64 AFLAGS)] ->
  rw_cells asegs m (AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x2c) [C4 (Z_to_bv 64 0x1000); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)] ->
  (* [comment removed for export] *)
  rw_cells asegs m AddrA.d__ZN11__sanitizerL30internal_allocator_initializedE [C1 (Z_to_bv 8 (if ia then 1 else 0)); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  stk asegs m AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE (AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! (AddrA.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16))) ->
  (ia = true -> forall j, 0 <= j < 32768 -> bytes_at asegs m ((addr! (AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8)) + 8 * j) (le8 (Z_to_bv 64 0))) ->
  (* [comment removed for export] *)
  rw_cells asegs m (ctx + 8) [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m t [C8 (Z_to_bv 64 ctx); C8 (Z_to_bv 64 top); C8 (Z_to_bv 64 bot)] ->
  rw_cells asegs m (t + 40) [C1 (Z_to_bv 8 0)] -> rw_cells asegs m (t + 3168) [C1 (Z_to_bv 8 0)] ->
  u64arr asegs m (t + 2800) sj -> length sj = 46%nat ->
  rw_cells asegs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst0); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + 8192 < 2^62 -> 0 <= fst0 < 2^64 -> 0 <= lst < 2^64 ->
  0 < ctx -> sclr ctx 65536 -> ctx + 4096 <= ATOP ->
  sclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
  (* [comment removed for export] *)
  rw_cells asegs m hm [C1 (Z_to_bv 8 2); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)] ->
  rw_cells asegs m (hm + 16) [C8 uw] -> 0 <= b1 < 256 -> Z.land b1 3 = 1 -> 1 <= n <= Q_MAX -> hm mod 16 = 0 ->
  ablk hm (hm + 16 + rup n 8) -> hm + 16 + rup n 8 <= ATOP -> hm + 24 <= ATOP ->
  rw_cells asegs m (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) sjunk] ->
  (hm + 24 <= t \/ t + 4096 <= hm) -> (hm + 24 <= ctx \/ ctx + 4096 <= hm) ->
  (* [comment removed for export] *)
  ek_pre ek RNG t nb lst n hm m -> ek_seps ek L hm lst ->
  dk_pre ek g RNG t lst hm (qb + ek_delta ek n) m -> dk_seps g L hm ->
  (* [comment removed for export] *)
  ADEPOT DI L m ->
  sclr (al_nodes L) 1048576 -> al_nodes L + 1048576 <= ATOP -> sclr (al_store L) 8388608 -> al_store L + 8388608 <= ATOP ->
  (hm + 24 <= al_nodes L \/ al_nodes L + 1048576 <= hm) -> (hm + 24 <= al_store L \/ al_store L + 8388608 <= hm) ->
  (t + 4096 <= al_nodes L \/ al_nodes L + 1048576 <= t) -> (t + 4096 <= al_store L \/ al_store L + 8388608 <= t) ->
  (ctx + 4096 <= al_nodes L \/ al_nodes L + 1048576 <= ctx) -> (ctx + 4096 <= al_store L \/ al_store L + 8388608 <= ctx) ->
  (* [comment removed for export] *)
  afree_unw RNG lo m top sp s0 ra trt ->
  bv_unsigned s0 <> bv_unsigned sp + 8 ->
  In (AFREE_PC :: trt) (al_U L) ->
  0 <= bot -> bot < bv_unsigned sp -> bot < top -> 4096 <= top <= 2^47 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC ->
  (* [comment removed for export] *)
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 ->
  rng RNG (al_nodes L) 1048576 -> rng RNG (al_store L) 8388608 -> rng RNG hm 24 -> rng RNG (shad (hm + 16)) (shlen (rup n 8)) ->
  AIMG_HI <= ctx -> AIMG_HI <= al_nodes L -> AIMG_HI <= al_store L -> iclr t 4096 ->      (* [comment removed for export] *)
  evtF asegs RNG (free_fast_post L ek g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t hm n nb fst0 lst qb b1 actx lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom asegs)).
Proof.
  intros until trt.
  intros ST CEIL LO MI TP Ha0 SP16 AC PC MCS CF34 GPG PGC HK QK GF FLG FL IAS IAM CT8 TT0 SW UW STATS LSJ QC NB QB QBN FST LST
         CX0 C0 C1 T0 T1 TAL CT2 HD HUW B1 B13 N AL HLO HHI HCE SH DHT DHC EK ES DK DS DEP N0 N1 R0 R1 DHN DHS DTN DTS DCN DCS
         UNW S0NE TRU B0 BB BOTOP TOP RA4 RANE RIMG RSTK RCTX RT RNO RST RH RSH CI NI SI TI.
  band_int TI. pose proof (ablk_lin _ _ HLO) as (HL1 & HL2 & HL3 & HL4). unfold AIMG_HI in HL1. band_int HLO. band_lin. band_int C0. band_int T0. band_int N0. band_int R0.   (* [comment removed for export] *)
  pose proof (afree_unw_length _ _ _ _ _ _ _ _ UNW) as LTRT.
  pose proof (afree_unw_sp47 _ _ _ _ _ _ _ _ UNW ltac:(clear -TOP; lia)) as SP47.
  pose proof PC as PC'. destruct PC' as (GOT6 & _).
  assert (RUP : n <= rup n 8 <= n + 7 /\ rup n 8 mod 8 = 0) by (clear -N; unfold rup; Z.div_mod_to_equations; lia).   (* [comment removed for export] *)
  assert (SHB : (addr! (shad AddrA.img_hi)) <= shad (hm + 16) /\ shad (hm + 16) + shlen (rup n 8) <= (addr! LibA.Shadow.KHIGH) /\ 0 < shlen (rup n 8)).
  { clear -N HLO HL1 HHI HCE. atop_facts. unfold shad, shlen, ASHOFF, rup in *. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold Q_MAX in *. Z.div_mod_to_equations. lia. }
  pose proof (ek_pre_pure ek RNG L t nb lst n hm m EK ES TI ltac:(unfold AIMG_HI; lia) NI SI)
    as (PF1 & PF2 & PF3 & PF4 & PF5 & PF6 & PF7 & PF8 & PL0 & PL1 & PB0 & PB1 & PL2 & PB2).
  pose proof (dk_pre_pure ek g RNG L t lst hm (qb + ek_delta ek n) m DK DS TI ltac:(unfold AIMG_HI; lia) NI SI PF1 PF3 PF5 PF6 PL0 PL1 PL2)
    as (DF1 & DF2 & DF3 & DF4 & DG0 & DG1 & DG2).
  pose proof (qsz_int lst PL0 ltac:(clear -PL1; atop_facts; lia)) as (zq & QZ0 & QZ1 & QZ2 & QZ3).   (* [comment removed for export] *)
  unfold AIMG_HI, AFREE_SYM, AFREE_PC in *.
  word_range sp SPR.
  box DHT. box DHC. box DHN. box DHS. box DTN. box DTS. box DCN. box DCS. box CT2.
  box PF1. box PF2. box PF3. box PF4. box PF5. box PF6. box PF7. box PF8. box DF1. box DF2. box DF3. box DF4. box PL2. box DG2.
  (* [comment removed for export] *)
  eapply evtF_cut.
  { eapply (free_front_spec DI L ia RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
              t ctx hm n b1 actx lo top bot uw sj trt).
    all: try lazymatch goal with
         | |- stk _ _ _ _ => first [exact ST | exact IAS]
         | |- mem_inv _ _ => exact MI
         | |- allocA_cells _ _ _ => exact AC
         | |- ADEPOT _ _ _ => exact DEP
         | |- afree_unw _ _ _ _ _ _ => exact UNW
         | |- In _ _ => exact TRU
         | |- u64arr _ _ _ _ => exact STATS
         | |- _ = true -> _ => exact IAM
         | |- _ \/ _ => first [unboxed DHT | unboxed DHC | unboxed DHN | unboxed DHS | unboxed DTN | unboxed DTS | unboxed DCN | unboxed DCS | unboxed CT2]
         | |- rng _ _ _ => solve_rng
         | |- rw_cells _ _ _ [C1 _; C1 _; C2 _; C4 _; C8 _] => exact HD
         | |- rw_cells _ _ _ [C8 _; C8 _; C8 _] => exact TT0
         | |- rw_cells _ _ (_ + 16) _ => exact HUW
         | |- rw_cells _ _ (_ + 8) _ => exact CT8
         | |- rw_cells _ _ (_ + 40) _ => exact SW
         | |- rw_cells _ _ (_ + 3168) _ => exact UW
         end.
    all: try eassumption. all: try (unfold AIMG_HI, Q_MAX in *; lia).
    all: match goal with |- ?G => idtac "REMF" G end. }
  cbv beta. intros ms1 PFR. unfold free_front_post in PFR.
  destruct PFR as (id & t0a & t1a & t2a & a6a & a7a & t3a & t4a & t5a & t6a & m1 & sj1 & tb1 & junk2
                   & -> & MUf & WMf & MIf & STf & IDR & HD1 & FC1 & STATS1 & LSJ1 & UW1 & FL1 & IAS1 & IAM1 & SS1 & TB1 & LTB1 & FRS1 & DEP1).
  (* [comment removed for export] *)
  xport QK MUf WMf ltac:(lia). xport GF MUf WMf ltac:(lia). xport FLG MUf WMf ltac:(lia).
  xport QC MUf WMf ltac:(ub DHT; ub DTN; ub DTS; lia_keep3).
  xport SH MUf WMf ltac:(band_disj).   (* [comment removed for export] *)
  assert (PC1 : poison_cells m1).
  { eapply poison_cells_frame2; [exact PC | exact MUf | exact WMf |].
    repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
  assert (EK1 : ek_pre ek RNG t nb lst n hm m1).
  { eapply (ek_pre_front L sp t hm lo m m1); [exact MUf | exact WMf | ..]; try (unfold AIMG_HI; lia).
    all: first [exact TI | unboxed DHT | unboxed DTN | unboxed DTS | exact EK | exact ES]. }
  assert (DK1 : dk_pre ek g RNG t lst hm (qb + ek_delta ek n) m1).
  { eapply (dk_pre_front L sp t hm lo m m1); [exact MUf | exact WMf | ..]; try (unfold AIMG_HI; lia).
    all: first [exact TI | unboxed DHT | unboxed DTN | unboxed DTS | exact DK | exact DS]. }
  clear EK DK PC.
  (* [comment removed for export] *)
  name_sp sp (-2128).
  eapply evtF_cut.
  { eapply (put_tail_spec ek g t hm lst RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 n nb fst0 qb b1 actx lo sjunk).
    all: try lazymatch goal with
         | |- stk _ _ _ _ => rewrite Hsp; exact STf
         | |- mem_inv _ _ => exact MIf
         | |- poison_cells _ => exact PC1
         | |- ek_pre _ _ _ _ _ _ _ _ => exact EK1
         | |- dk_pre _ _ _ _ _ _ _ _ => exact DK1
         | |- @eq word _ _ => rewrite ?Esp; first [reflexivity | apply Z_to_bv_eqm; rewrite ?unsigned_lit by lia; lia]
         | |- _ \/ _ => ub DHT; lia_keep1
         | |- rng _ _ _ => solve_rng
         | |- rw_cells _ _ _ [C1 _; C1 _; C2 _; C4 _; C8 _] => exact HD1
         | |- rw_cells _ _ (shad _) _ => exact SH
         | |- rw_cells _ _ (_ + 80) _ => exact QC
         | |- iclr _ _ => exact TI
         end.
    all: try eassumption. all: try (unfold AIMG_HI, Q_MAX in *; lia).
    all: match goal with |- ?G => idtac "REMP" G end. }
  cbv beta. intros ms2 PP. unfold put_tail_post in PP.
  destruct PP as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & m2
                  & -> & MUp & WMp & MIp & STp & SH2 & HD2 & QC2 & EKP & DKP).
  unname_sp. rewrite ?unsigned_lit in MUp by lia. rewrite ?unsigned_lit in STp by lia.
  replace (ret_pc (Z_to_bv 64 (addr! (AddrA.f____interceptor_free + 0x1a8)))) with (Z_to_bv 64 (addr! (AddrA.f____interceptor_free + 0x1a8))) by (symmetry; apply ret_pc_even; [lia|reflexivity]).
  (* [comment removed for export] *)
  xport FC1 MUp WMp ltac:(ub DHT; ub PF1; ub PF2; ub DF1; lia_keep4).
  xport STATS1 MUp WMp ltac:(rewrite LSJ1; ub PF3; ub PF4; ub DF2; lia_keep3).
  xport UW1 MUp WMp ltac:(ub PF3; ub PF4; ub DF2; lia_keep3).
  xport FL1 MUp WMp ltac:(ub PL2; ub DG2; lia_keep2). xport IAS1 MUp WMp ltac:(ub PL2; ub DG2; lia_keep2).
  xport SS1 MUp WMp ltac:(lia). xport TB1 MUp WMp ltac:(rewrite LTB1; lia). xport FRS1 MUp WMp ltac:(lia).
  assert (IAM2 : forall j, 0 <= j < 32768 -> bytes_at asegs m2 ((addr! (AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8)) + 8 * j) (le8 (Z_to_bv 64 0))).
  { (intros j Hj; eapply bytes_at_agree; [exact (IAM1 j Hj)|];
    intros i Hi; apply MUp; cbn [outside]; rewrite length_le8 in Hi; rewrite wa_unsigned by lia; ub PL2; ub DG2; lia_keep2). }
  clear IAM1.
  assert (DEP2 : ADEPOT DI L m2).
  { eapply (adi_frame DI); [exact DEP1 | exact MUp | exact WMp |].
    (repeat (apply Forall_cons; [cbn [fst snd]; intros q Hq;
      first [lia0f | ub DTN; ub DTS; lk2f | ub PF5; ub PF6; ub PL2; lk3f | ub PF7; ub PF8; lk2f | ub DF3; ub DF4; ub DG2; lk3f | lia | ub DTN; ub DTS; lia_keep2 | ub PF5; ub PF6; ub PL2; lia_keep3 | ub PF7; ub PF8; lia_keep2 | ub DF3; ub DF4; ub DG2; lia_keep3] |]); apply Forall_nil). }
  clear DEP1.
  (* [comment removed for export] *)
  apply rw_cells_of_u64arr in TB1. rewrite LTB1 in TB1.
  eapply evtF_mono.
  { (eapply (ficptD_spec RNG sp gp tp); [exact STp | atop_facts; lia | lia | exact MIp
      | eexists; split; [exact SS1 | reflexivity]
      | eexists; split; [replace (bv_unsigned sp + -2112) with (bv_unsigned sp + -2128 + 16) by lia; exact TB1 | reflexivity]
      | exact FRS1 | exact RIMG | solve_rng ]). }
  cbv beta. intros ms3 [-> ST3].
  (* [comment removed for export] *)
  assert (MU : munch (free_W L sp t hm n lst ek g) m m2).
  { eapply munch_trans; [| eapply munch_weaken; [| exact MUp]].
    eapply munch_weaken; [| exact MUf].
    all: solve_sub_fp sp. }
  assert (WM : wmono asegs m m2) by (eapply wmono_trans; [exact WMf| exact WMp]).
  unfold free_fast_post. exists id. do 15 eexists. exists m2, sj1.
  split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MIp|]. split; [exact ST3|]. split; [exact IDR|].
  split; [exact HD2|]. split; [exact FC1|]. split; [exact SH2|]. split; [exact QC2|]. split; [exact EKP|]. split; [exact DKP|].
  split; [exact STATS1|]. split; [exact LSJ1|]. split; [exact UW1|]. split; [exact FL1|]. split; [exact IAS1|]. split; [exact IAM2|].
  exact DEP2.
  Unshelve. all: try exact STf; try exact STp.
Qed.
End WithDepot.
End CANSEC2.
