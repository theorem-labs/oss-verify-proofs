(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ADorecD.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; FrameShA is NOT ported to AU (                     ): its Require is re-pointed to the placed AU D17b.DUAU.Tr2.AsanW ARepFrame, AU's     home of shad_div (same statement and proof;                       ). REVIEW-HEX 0x7fff8000 / 0x10007fff8000 / 0x7fff7f800000: ASan shadow-layout constants (shadow offset 0x7fff8000, kHighMemBeg 0x10007fff8000, and the bounds derived from them; the same mapping on the AU runtime), kept with             rows as the DUA text's; REVIEW-DEC: 65536 =         (the image floor on AU as on DUA, or a size) and 1048576 = 2^20 are values, unchanged. VALUE CORRECTION (the AU build,       ;                        ): the RELRO page's shadow block, written in the DUA text as Z.shiftr (d_configuration_table - 736) 3 + 0x7fff8000 (.. + 1024; on ASan configuration_table - 736 lies in the RELRO page, seg2_lo + 0x300), is AU ARepFrame's rt3_hulls block (addr! (ASHOFF + AddrAU.seg2_lo / 8)) (.. + 1024): on AU configuration_table lies at seg2_lo + 0xd80, so the DUA spelling names another range (2 occurrence(s)). The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(* reloc14 68d84a6b3dbb1ca8b21dc4b2642c3e30 *)
(*            (W4's free-list piece (d), ADorecS r2 arep_secstepA): AREP with both holes off, across W8's footprint
   (lda_W), with no wmono (W8 unmaps the chunk). ARepExt.AREP_frame_ext's frame, munch-only:
   - every component of AREP is aknown, below ATOP, and apart from the instance window and the thread's stats;
   - every nonempty range of lda_W is at or above ATOP (the call's stack), inside the instance window, inside the
     stats, or nowhere aknown (the secondary pointer array, the chunk, its shadow, the chunks' header words: the
     clear lemmas of ASecFrame);
   - the instance cells and the stats are the caller's, at the new memory.
   The munch-only primitives are mmap-port's (F_alda.v), renamed and guarded at length 0; the component frames are
   ARepFrame's, munch-only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase ARep ARepQ AHeapP ASec ARecycleS ADorecS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout ACanary ARepFrame ARepExt ASecFacts ASecFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepFrame.   (* r2 ARepFrame imports shad_div from FrameShA (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*              addr! for the RELRO shadow block *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ADorecD () := KReplay.lz_vm "##E0C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr25AsanW4ARep7arep_rtI47Corelib5Lists7ListDef6Forall00!sG,4Init9Datatypes4prod!sF/7Numbers7BinNums1Z00C9!u/Z3Lib5Frame=disjoint_fromC!t];3fst!sC=snd!vbp9ARep!tm$8rt_hullsC46Std!vg+4List:!vd%_invK!vfA1K!vf?2!sD=8positive!sKI1!sKG3!t{=list02!vjp5ABase5ATP88!t#v4ATSDC5!wc&6ZArith6BinInt1Z3add!tCv6al_ctx!vfB1!yJ7?!yJ,_tail!}725Logic3and!|lb4Step8rw_cells!#3hqImg5asegsI!~_`Cells4cell00K!spk1C45stdpp9bitvector;definitions7Z_to_bv!}G>N02!yg=pow!tyl3!spl4!spl2!#4X?1!}xwal_tK!{m<!tAq7ADorecD<!{}$_munch!#3E<6of_natC!v{e:!t>%size!#>+t8!#>+%3!#;Ky9rt3!#;L$!#4\72ex!#?/>list00I!}L@2bv!~an5!#7?;3nat!{I/!sE7!{Jw?ARELRO_SH_BYTES!{:rCanaryApremap_c!s4$_any".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

(** ** munch-only primitives: outside W, munch keeps the memory, so the read and the writable views *)
Lemma wr_at_munchD : forall W m m' A n, wr_at asegs m A n -> munch W m m' -> (0 < n -> disjoint_from W A n) ->
  wr_at asegs m' A n.
Proof.
  intros W m m' A n (Ha & Hn & H) Hm Hd. split; [lia|]. split; [lia|].
  intros i Hi. unfold wview. rewrite Hm; [apply H; exact Hi|].
  eapply disjoint_outside; [exact (Hd ltac:(lia))|]. rewrite wa_unsigned by lia. lia.
Qed.
Lemma cells_munchD : forall W m m' A cs, rw_cells asegs m A cs -> munch W m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) -> rw_cells asegs m' A cs.
Proof.
  intros W m m' A cs [[Hwf Hb] Hw] Hm Hd. split; [split; [exact Hwf|]|].
  - eapply bytes_at_transport; [exact Hb| exact Hm|]. rewrite cells_bytes_length by assumption. exact Hd.
  - eapply wr_at_munchD; [exact Hw| exact Hm| intros _; exact Hd].
Qed.
Lemma junk_munchD : forall W m m' A n, junk_at m A n -> munch W m m' ->
  (0 < n -> disjoint_from W A n) -> junk_at m' A n.
Proof.
  intros W m m' A n [bs H] MU D. exists bs.
  pose proof H as H0. destruct H0 as [[[HL _] [B0 [B1 B]]] [W0 [W1 WR]]]. cbn in HL, B1, W1.
  destruct (Z.lt_ge_cases 0 n).
  - eapply cells_munchD; [exact H | exact MU |]. cbn [cells_size csize]. rewrite Nat.add_0_r.
    rewrite Z2Nat.id by lia. exact (D ltac:(lia)).
  - assert (bs = []) as -> by (destruct bs; [reflexivity| cbn in HL; lia]).
    split; [split; [cbn; lia|]|]; unfold bytes_at, wr_at; cbn.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.
Lemma fill_munchD : forall W m m' A n v, fill_at m A n v -> munch W m m' ->
  (0 < n -> disjoint_from W A n) -> fill_at m' A n v.
Proof.
  intros W m m' A n v H MU D. unfold fill_at in *.
  destruct (Z.lt_ge_cases 0 n).
  - eapply cells_munchD; [exact H | exact MU |]. cbn [cells_size csize]. rewrite Nat.add_0_r.
    rewrite Z2Nat.id by lia. exact (D ltac:(lia)).
  - pose proof H as HH. destruct HH as [[[HL _] [B0 [B1 B]]] [W0 [W1 WR]]]. cbn in HL, B1, W1.
    replace (Z.to_nat n) with 0%nat in * by lia. cbn [repeat] in *.
    split; [split; [cbn; lia|]|]; unfold bytes_at, wr_at; cbn.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.
Lemma u64arr_munchD : forall W m m' A ws, u64arr asegs m A ws -> munch W m m' ->
  disjoint_from W A (8 * Z.of_nat (length ws)) -> u64arr asegs m' A ws.
Proof.
  intros W m m' A ws [B Wr] Hm Hd. split.
  - eapply bytes_at_transport; [exact B| exact Hm|]. rewrite u64s_length. rewrite Nat2Z.inj_mul. exact Hd.
  - eapply wr_at_munchD; [exact Wr| exact Hm| intros _; exact Hd].
Qed.
Lemma u32arr_munchD : forall W m m' A ws, u32arr asegs m A ws -> munch W m m' ->
  (0 < 4 * Z.of_nat (length ws) -> disjoint_from W A (4 * Z.of_nat (length ws))) -> u32arr asegs m' A ws.
Proof.
  intros W m m' A ws [B Wr] Hm Hd. destruct ws as [|w ws'].
  - destruct B as (B0 & B1 & _). split; [split; [lia| split; [exact B1| intros i Hi; cbn in Hi; lia]]|].
    destruct Wr as (W0 & W1 & _). split; [lia|]. split; [exact W1|]. intros i Hi. cbn in Hi. lia.
  - assert (Hd' : disjoint_from W A (4 * Z.of_nat (length (w :: ws')))) by (apply Hd; cbn [length]; lia).
    split.
    + eapply bytes_at_transport; [exact B| exact Hm|]. rewrite u32s_length. rewrite Nat2Z.inj_mul. exact Hd'.
    + eapply wr_at_munchD; [exact Wr| exact Hm| intros _; exact Hd'].
Qed.
Lemma azero_munchD : forall W m m' A n, azero m A n -> munch W m m' ->
  (0 < n -> disjoint_from W A n) -> azero m' A n.
Proof.
  intros W m m' A n [Z0 WR] MU D. split.
  - intros i Hi. rewrite <- (Z0 i Hi). pose proof WR as (W0 & W1 & _).
    pose proof (MU (wa (A + i))) as E. rewrite wa_unsigned in E by lia. apply E.
    eapply disjoint_outside; [apply D; lia | lia].
  - eapply wr_at_munchD; [exact WR | exact MU | exact D].
Qed.
Lemma arelro_munchD : forall W m m', arelro m -> munch W m m' -> disjoint_from W ARELRO_LO (ARELRO_HI - ARELRO_LO) ->
  arelro m'.
Proof.
  intros W m m' R MU D i Hi. rewrite <- (R i Hi). apply MU. unfold ARELRO_LO, ARELRO_HI in *.
  rewrite wa_unsigned by lia. eapply disjoint_outside; [exact D| lia].
Qed.
End CANSEC1.

(** ** ARepFrame's component frames, munch-only *)
Section CANSEC2. Context {rc : runConstT}.
Section FramesD.
Variables (L : alayout) (W : list (Z * Z)) (m m' : amem).
Hypothesis MU : munch W m m'.

Ltac xcellD := eapply cells_munchD; [eassumption | exact MU | cbn -[Z.add Z.mul]; assumption].

Lemma arep_rt_munchD : arep_rt L m -> Forall (fun p => disjoint_from W (fst p) (snd p)) (rt_hulls L) -> arep_rt L m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_ADorecD ()) [] "#$^8p%1p%2p%3p%4p'2g0000S10p,1Lp,1mO2g001JS11g001kg002KS12Q12O2S13Q13g002iS14p,1Wg004:Q!sE$f0O3g004W!s5,O3i201ppB0120S15g0054p,1LO1!sR$6TS16Q13Q!sA$73S17!sc%g007SS18g0081S19Q!s%'g008VS1:Q!s%,9!s%:!sA%:g009;S1;O1O1S1<O1S1=O1!s4%>O1S1?!s4'@!s/%!s$1S1AQ18!s}-!so&BO1S1CO1S1DO4S1Eg009`S1F!uD$!u<&!s_1!tm5!t?&S1G!tB3H!sa1!u+$IO1S1JO1S1KO1O4S1LQ!t=B!v>%!t'4MQ!u&%N!sf@!w%8!s5%!vP+O!t%1!s='P!t/&Q!t/C9!t/-:Q!su;R!su&S!t~F!s~2!s%+>!s{3T!s73U!su'!xC$VO1S1WO4S1X!vDL!tM/!wM2!z0$S1Y!t?/Z!tP1!s='[!t/$=!xQ%\!tKI!s5+ZO1S1]O1S1^!t$5_!sd-!s[%!{2&`O1S1aO1S1b!tE%c!tE=:!tK1!t56d!sT$I!sp%e!sp7!xh2!sv+]!ss3O1S1f!sY$;!su%g!v-R!y$2YO1S1hO1S1i!t95!tA,j!z/&k!u}@!t95!s5+!t+0S1l!t/3m!uJ/nQ!#3<D:Q!sk'S1o!sn,p!sn/q!t|@!s\-r!s@$BO1S1sO4S1t!|fI!ta5:Q1h!uQ3u!s3/v!s,%w!sx'!z-&xO4S1y!umIuO1S1zO1S1{!t$/|!sU$J!up%}!wnF!si$~!si-20Q!uu$21!tWI!yg2!xi5aO1!s$ES2!{i+!v'$O4S23!tOI:!tO1!tg2!s+%`O1S24!t7%5O!tZD6!{O%27!tPF!t\5!s5-!t;3S28O1S29!tA5:Q1WO4S2;!#8jE!t++!ss$<!sm/!#=Y&2>!u9&?!sv::Q!sR,@!|=-2A!w<K!tG/!sp'B!tD&C!sk2g00:@S2D!sE&E!sE5;YS2F!sE&G!z8L!t`1!s53K!to3!s$7S2H!{W&I!td5=1S2Jg00=NS2K!#C#$Q1DO2S2L!s[&M!tz32JQ!sQ,!#374B!tL02S2N!uk&Og00>hS2PQ13O1S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3S2aO3S2bO3S2cO3S2dO3S2eO3S2fO3S2gO3S2hO3S2iO3S2jO3S2kO3S2lf0O5Q15Q1EO1g00?HS2m!ug$5Q1EQ2lf1O5Q11!s9&2lO3Q!#F:&Q1LQ2k!sg+LO1Q!sb,!sA$!sb1k!sb0NQ2j!sb+N!sb0!sA$!sb1j!sb0QQ2i!sb+Q!sb0!sA$!sb1i!sb0SQ2h!sb+S!sb0!sA$!sb1h!sb0XQ2g!sb+X!sb0!sA$!sb1g!sb0\Q2f!sb+\!sb0!sA$!sb1f!sb0cQ2e!sb+c!sb0!sA$!sb1e!sb0eQ2d!sb+e!sb0!sA$!sb1d!sb0gQ2c!sb+g!sb0!sA$!sb1c!sb0kQ2b!sb+k!sb0!sA$!sb1b!sb0nQ2a!sb+n!sb0!sA$!sb1a!sb0qQ2`!sb+q!sb0!sA$!sb1`!sb0tQ2_!sb+t!sb0!sA$!sb1_!sb0yQ2^!sb+y!sb0!sA$!sb1^!sb0}Q2]!sb+}!sb0!sA$!sb1]!sb/21Q2\!sb'21!sb/!sA%!sb1\!sb03Q2[!sb+3!sb0!sA$!sb1[!sb07Q2Z!sb+7!sb0!sA$!sb1Z!sb0;Q2Y!sb+;!sb0!sA$!sb1Y!sb0?Q2X!sb+?!sb0!sA$!sb1X!sb0AQ2W!sb+A!sb0!sA$!sb1W!sb0CQ2V!sb+C!sb0!sA$!sb1V!sb0EQ2U!sb+E!sb0!sA$!sb1U!sb0GQ2T!sb+G!sb0!sA$!sb1T!sb0IQ2S!sb+I!sb0!sA$!sb1S!sb0MQ2R!sb+M!sb0!sA$!sb1R!sb0OQ2Q!sb+O!sb0!sA$!sb1QO3g00?lS2ng00@GS2og00ARS2pp,1mQ1AQ1Fg00BjS2qg00D4S2rg00E>S2sg00EdS2t!#<u&V!#>3$uO1S2vQ26O2O1Q2PQ2qO1O3S2wO4S2xQ2nQ2oQ!t/'HQ1FQ2qQ2rQ2sQ2v!#Bt6!#AK$!#Ca3!t-$!sd3_!s<8j!s<8!t82{!t%B!#Aa1~!sUB|!uv1!s$,S2yO4S2z!v$2M!t?C!tt%T!u{6!w'-{O4S2|!t%2P!t%7:Q!#MD$!sh3}O4S2~!sh2R!sh4WO2S30!sa031O4S32!sa2U!w>C!#K,7!s2/:!#U3$!s$&S33!uy2!v'1!t<<:!t<::Q!sxB!x2-S34O4S35!uZ2[!tD2g00FBQ1x!tL'b!sr&!tn+g00F_S36Q!va$!sc%36!xg<2uO!up$7!s,%8O1S39O1O2S3:!sy-GiS3;!sk$t!#\D$3<!#KG'2O1S3=!wt/>!zM&3?O4S3@!uI2_!s|+I3S3A!yO1!s%}!#QZ$1S3B!wY;S3C!sA;!sI,D!x{0!u5/!vb$!sA:8!sA3!wd/AQ!w2$!~/4S3EO4S3F!v^2d!t/619Q!w}$!x#$G!tR4g00J=S3HO2S3IO1S3J!sj9!vL+!#T#$!s$&!#3t3S3KO4S3L!tg2fQ3>O4S3M!s>2j!}^@!s%F!w^E!#3q13NO4S3O!tV2m!tn&P!s>2p!s>&Q!s>2r!vC'J!t%/RO4S3S!sQ2w!sQ'=Q3>O3S3TO4S3U!sL2|!v#7!{'O!z<$!s$>S3V!#4Z2!x^%W!tn'W!#3z0XO3S3YO4S3Z!tz120!y|:BO1S3[!w85\O4S3]!sk22!sk';Q2sQ3<Q3H!#35$^!vN,!s/&^!yy3_O4S3`!sw26!uO-G!tO1aO4S3b!sV2:Q3XO4S3c!s>2>!zQc1!#Wv4!s%C!vT$!s$c!w<2dO4S3e!uS2@!{6&f!s>2B!z=c!s%%!yz$!s$E!tx2gO4S3h!t`2D!t`32F!s^3iO4S3j!s^2F!s^4!#Z]%!sd3kO4S3l!sd2HQ!}{%m!s>2L!s>&!s;0N!t92g00J[!t;9oO4S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;Q!#{H&2m'O2S4<fiQ2xQ4;!uf$zQ4:Q4<f0!s1&2nQ2|Q49!s:&!s1$2nQ2~Q48!s:&!s1$2nQ32Q47!s:%!s1%2nQ35Q46!s:&!s1$2nQ3@Q45!s:&!s1$2nQ3FQ44!s:&!s1$2nQ3LQ43!s:&!s1$2nQ3MQ42!s:&!s1$2nQ3OQ41!s:&!s1$2nQ3PQ40!s:&!s1$2nQ3QQ3~!s:&!s1$2nQ3SQ3}!s:&!s1$2nQ3UQ3|!s:&!s1$2nQ3ZQ3{!s:&!s1$2nQ3]Q3z!s:&!s1$2nQ3`Q3y!s:&!s1$2nQ3bQ3x!s:&!s1$2nQ3cQ3w!s:&!s1$2nQ3eQ3v!s:&!s1$2nQ3fQ3u!s:&!s1$2nQ3hQ3t!s:&!s1$2nQ3jQ3s!s:&!s1$2nQ3lQ3r!s:&!s1$2nQ3mQ3q!s:&!s1$2nQ3nQ3p!s:&nQ3pg00L3S4=!{N'2m'Q1AQ2wO!w]$!s</HQ2yO4S4>!s?3MQ2{O4S4?!s?3PQ2}O4S4@!s?3RQ31O4S4A!s?3UQ34O4S4B!s?3[Q3?O4S4C!s?3_Q3EO4S4D!s?3dQ3KO4S4E!s?3!#@&%4F!s?3jQ3NO4S4G!s?3!#>l%4H!s?3!#>m%4I!s?3r!#3F$4J!s?3wQ3TO4S4K!s?3|Q3YO4S4L!s?220Q3\O4S4M!s?32Q3_O4S4N!s?36Q3aO4S4O!s?3!#;I%4P!s?3>Q3dO4S4Q!s?3!#96%4R!s?3BQ3gO4S4S!s?3DQ3iO4S4T!s?3FQ3kO4S4U!s?3!#7&%4V!s?3!#7'%4W!s<0NQ3oO4S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4hO2S4iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2S4qO2g00LNS4rp,1Wp,1m!x6&AQ2wp+01Zp,2MUp+02TQ!$2s$Q1Ag00N0S4sg00NPS4tQ2wO1O1O3eO8Q4=Q4>Q4qQ!sz4HQ2yp+01V!sz+R!sz+HQ4sQ4tQ2y!sp1?Q4p!sp5MQ2{p+01R!sp+P!sp+M!sp'{!sp1@Q4o!sp5PQ2}p+01N!sp+N!sp+P!sp'}!sp1AQ4n!sp5RQ31p+01J!sp+L!sp+R!sp&31!sp1BQ4m!sp5UQ34p+01F!sp+J!sp+U!sp'4!sp1CQ4l!sp5[Q3?p+01B!sp+H!sp+[!sp'?!sp1DQ4k!sp5_Q3Ef}!sm+F!sm+_!sm'E!sm1EQ4j!sm5dQ3Kfy!sm+D!sm+d!sm'K!sm1FQ4i!sm5fQ3>fu!sm+B!sm+f!sm'>O1O1S4u!sp,GQ4h!sp5jQ3Nfq!sp+@!sp+j!sp'N!t_1HQ4g!sm5mQ3>fm!sm+>!sm+mQ!tR/IQ4f!sc5pQ3>fi!sc+<!sc+p!sc0JQ4e!sc5rQ3Rfe!sc+:!sc+r!u7'R!v%%v!sp,KQ4d!sp5wQ3Tfa!sp+8!sp+w!sp'T!v%1LQ4c!sm5|Q3Yf]!sm+6!sm+|!sm'Y!sm1MQ4b!sm420Q3\fY!sm+4!sm'20!sm'\!sm1NQ4a!sm52Q3_fU!sm+2!sm+2!sm'_!sm1OQ4`!sm56Q3afQ!sm+0!sm+6!sm'a!sm1PQ4_!sm5:Q3XfM!sm'1n!sm+:!sm'X!sm1QQ4^!sm5>Q3dfI!sm+l!sm+>!sm'd!sm1RQ4]!sm5@Q3>fE!sm+j!sm+@!z60SQ4\!sc5BQ3gfA!sc+h!sc+B!tR'g!tR1TQ4[!sm5DQ3if=!sm+f!sm+D!sm'i!sm1UQ4Z!sm5FQ3kf9!sm+d!sm+F!sm'k!sm1VQ4Y!sm5HQ3Rf5!sm+b!sm+HQ!|N/WQ4X!sc5LQ3Rf1!sc+`!sc+L!sc,!sZ3NQ3of0!sZ+^!sZ+N!u-'o!u-+O4!s$WQ4<ei213R28pB0121i223R27!s3$2f1f0O2n20010!s#$12!s/&i231H!sK$3i243R26!s3$4!sX'11!sX3!sS'53R25!s3$5!t,+!sS<63R24!s3$6!sSE73R23!s3$7!tUE83R22!s3$8!sSE93R21!s3$9!sSE:3R2!s3%:!sSE;3R19!s3$;!sSE<3R1!wm%<!sSE=3R1!x5%=!sSE>3R1!x0%>!sSE?3R1!x0%?!sSE@3R1!x0%@!sSEA3R1!x0%A!sSEB3R1!x0%B!sSEC3R1!x0%C!sSED3R1!s3%D!sSEE2R!x/%E!sREF2R!x-%F!sREG2R!x,%G!sREH2R!x+%H!sREI2R!x'%I!sREJ2R!x&%J!sREK2R!x%%K!sREL2R!x$%L!sREM2R!x#%M!sR=i2N3CLRpB212Ni2O3D26!s3$O!s9'P3D25!s3$P!s9'Q3D24!s3$Q!s9'R3D23!s3$!sr+S3D22!s3$S!s9'T3D21!s3$T!s9'U3D20!s3$U!s9'V3D19!s3$V!s9'W3D18!s3$W!s9'X3D17!s3$X!s9'Y3D1!u4%Y!s9'Z3D1!u4%Z!s9'[3D1!u4%[!s9'\3D1!u4%\!s9']3D1!u4%]!s9'^3D1!u4%^!s9'_3D1!u4%_!s9'`2D!u3%`!s8'a2D!u2%a!s8'b2D!u1%b!s8'c2D!u0%c!s8'd2D!u/%d!s8'e2D!u-%e!s8'f2D!u,%f!s8'g2D!u+%g!s8'h2D!u'%h!s8'i2D!u&%i!s8'j1D!s1$j!yE$Ni2k2RT!s2$ko").
Qed.

Lemma arep_rt2_munchD : arep_rt2 m -> disjoint_from W (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x104) 1 -> disjoint_from W (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x90) 8 -> disjoint_from W AddrAU.d__ZN14__interception11real_memchrE 8 ->
  arep_rt2 m'.
Proof. intros (R1 & R2 & R3) D1 D2 D3. split; [xcellD|]. split; xcellD. Qed.

Lemma arep_rt3_munchD : arep_rt3 m -> Forall (fun p => disjoint_from W (fst p) (snd p)) rt3_hulls -> arep_rt3 m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_ADorecD ()) [] "#$r>p%1p%2p%3p'2g00O^S10p,1mO1g001JS1!s-$kg002KS12Q12O2S13Q13g002iS14p,1Wg004:Q!sE$f0O3g004W!s5,O3i201ppB0120S15g00Q9!sL$6TS16Q13Q!s;$73S17!s]%g007SS18g0081S19Q!s%-g008VS1:Q1:!s:':!s%-9!s;-9Q1:g009;S1;O1O1S1<O1S1=O1!s4%>!s/%O1S1?!s,%@O1S1A!s='!sC'BQ18!tQ/Q!su'CO1S1DO1S1EO1S1FO4S1Gg009`S1H!uO$!uG&!sg4!s%%!t8$S1I!t;/J!sR$!s{$KO4S1LQ!sq?:Q!sd1MQ!s\%N!s\C9!s51?O1S1O!uo1!sx%P!sx&QQ!uIB!wF+!vc$R!sn3S!sn&T!thC!sn+:!s}1!t42!s/+;!t4/U!tC1V!tT1!s='W!tZ&XQ!wmE!t?/!su&S1Y!sx3Z!sx&[Q!xgH:!t%4!s+/!z_$S1\O1!s$?S1]!t+$!zC$^O4S1_!vyF!w,5!s%+!t>D`!sw$;O1O4S1a!t;I!x?5!s/+U!t27b!s73cQ!uS%d!z>I!uM59Q!~G,!s$7S1eQ!}q%f!v^O!|;8g!xu&h!yoI!uc4i!sf&j!y]IYO1S1k!si1l!si&m!uCF!sa2n!sa&o!w1F!xR;9!s87<O1S1p!t3%qO!uj2r!s71!s?,s!t]&t!t]I!#3x3u!sf&v!vkI!u35:!t24!s%>E!tC%wO1S1x!tQ'y!s,%z!s,%{O1!s$ES1|!to$y!|u%}g00>hS1~Q13O1S20O3S21O3S22O3S23O3S24O3S25O3S26O3S27O3S28O3S29O3S2:O3S2;O3S2<O3S2=O3S2>O3S2?O3S2@O3S2Af0O5Q15Q1GO1g00?HS2B!vQ$5Q1GQ2Af1O5Q11!s9&2AO3Q!#=P&Q1LQ2@!sg+LO1Q!sb,!sA$!sb1@!sb0NQ2?!sb+N!sb0!sA$!sb1?!sb0QQ2>!sb+Q!sb0!sA$!sb1>!sb0TQ2=!sb+T!sb0!sA$!sb1=!sb0XQ2<!sb+X!sb0!sA$!sb1<!sb0[Q2;!sb+[!sb0!sA$!sb1;!sb0_Q2:!sb+_!sb0!sA$!sb1:!sb0aQ29!sb+a!sb0!sA$!sb19!sb0dQ28!sb+d!sb0!sA$!sb18!sb0fQ27!sb+f!sb0!sA$!sb17!sb0hQ26!sb+h!sb0!sA$!sb16!sb0jQ25!sb+j!sb0!sA$!sb15!sb0mQ24!sb+m!sb0!sA$!sb14!sb0oQ23!sb+o!sb0!sA$!sb13!sb0tQ22!sb+t!sb0!sA$!sb12!sb0vQ21!sb+v!sb0!sA$!sb11!sb0}Q20!sb+}!sb0!sA$!sb1!#IW$?lS2Cg00@GS2Dg00ARS2Ep,1mQ1BQ1Hg00BjS2Fg00D4S2Gg00E>S2Hg00EdS2IQ1wO1S2J!#71,:!s+1!#<\1!s2%qO1O1S2K!#6>=2O1Q1HQ2FQ2GQ2HQ!t26!t/2:!sA1!s2%pO1S2LO1S2MO1S2N!t@>!tB&~Q2FO1O3O3S2OO4S2PQ2CQ2DQ!v6'J!tf=9!ul7!v52:Q2L!tT@!tX4S2QO4S2R!tV2M!v>@:!tG6!s2%!w=E!tG,SO4S2T!tG2P!w_F!uq;NO1S2U!tOMVO4S2W!tO2S!upC!wH89Q2UO1S2X!tJKYO4S2Z!tJ2W!xlC!s%M!#?,G!te5[O4S2\!te2Z!te7:!tG:!s>~!s>Cx!uT3S2]!s95^!s93!s$X!vV2_O4S2`!vV2]!vV%g00I3S2a!v[-;!sh5bO4S2c!sh2`!sh+Gi!se$I!#UL$2d!sm;eO4S2f!sm2c!x/'!tR&g00J=!s`3gO4S2h!s`2e!xi4i!#6<7g!#564iO4S2j!sv2g!ya=!|c2!#6y,2M!wMKkO4S2l!tB2i!tB7z!sc5mO4S2n!sc2l!}IO!zZ;9Q!z4J!t`2oO4S2p!t`2n!#3'l!s%M!uP>]!uNF!s$U!v$2qO4S2rQ2Cg00RZS2sg00S4g00STQ2dO!~7$tQ2t!vG/!#QF:!s8+!#Pc:2u!},+T7S2vg00UAS2wQ!s%7g00U`!si5xf0O2!u8/yO4i212cbpB0121O2S2z!xH2sQ!zB%{!s>2u!x`@:!s/-!s%-!#:%L|O4S2}!t?/|!t?'vQ!ul:!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%ux!#JM;!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$$g00V?!#c&0~O4S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AQ10p,2m'O1fUQ2PQ3AQ2CQ2RQ3@!sA-0!s8&2CQ2TQ3?!sA1!s8$2CQ2WQ3>!sA1!s8$2CQ2ZQ3=!sA1!s8$2CQ2\Q3<!sA1!s8$2CQ2`Q3;!sA1!s8$2CQ2cQ3:!sA1!s8$2CQ2fQ39!sA1!s8$2CQ2hQ38!sA1!s8$2CQ2jQ37!sA1!s8$2CQ2lQ36!sA1!s8$2CQ2nQ35!sA1!s8$2CQ2pQ34!sA1!s8$2CQ2rQ33!sA1!s8$2CQ2zQ32!sA1!s8$2CQ2{Q31!sA1!s8$2CQ2}Q30!sA1}Q30g00L3S3B!#gj&2m'Q1BQ2OO!tU%!s<-JQ2QO4S3C!s?3MQ2SO4S3D!s?3PQ2VO4S3E!s?3SQ2YO4S3F!s?3WQ2[O4S3G!s?3ZQ2_O4S3H!s?3]Q2bO4S3I!s?3`Q2eO4S3J!s?3cQ2gO4S3K!s?3eQ2iO4S3L!s?3gQ2kO4S3M!s?3i!#le$3N!s?3lQ2oO4S3O!s?3nQ2qO4S3!$+l$sQ!#oa/2m'Q2uQ2yO4!#n%'3Q!si3!#n&%3R!s?3uQ2|O4S3S!s<0|Q!~{%TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2g00LNS3ep,1Wp,1m!t@&BQ2Ofup,2MUp+01\Q!$U]$Q1Bg00N0S3fg00NPS3gQ2!$GM$3eO8Q3BQ3CQ3dQ!sw4JQ2Qfq!sw+Z!sw+JQ3fQ3gQ2Q!sm1DQ3c!sm5MQ2Sfm!sm+X!sm+M!sm'S!sm1EQ3b!sm5PQ2Vfi!sm+V!sm+P!sm'V!sm1FQ3a!sm5SQ2Yfe!sm+T!sm+S!sm'Y!sm1GQ3`!sm5WQ2[fa!sm+R!sm+W!sm'[!sm1HQ3_!sm5ZQ2_f]!sm+P!sm+Z!sm'_!sm1IQ3^!sm5]Q2bfY!sm+N!sm+]!sm'b!sm1JQ3]!sm5`Q2efU!sm+L!sm+`!sm'e!sm1KQ3\!sm5cQ2gfQ!sm+J!sm+c!sm'g!sm1LQ3[!sm5eQ2ifM!sm+H!sm+e!sm'i!sm1MQ3Z!sm5gQ2kfI!sm+F!sm+g!sm'k!sm1NQ3Y!sm5iQ2mfE!sm+D!sm+i!sm'mO1O1S3h!sp,OQ3X!sp5lQ2ofA!sp+B!sp+l!sp'o!t_1PQ3W!sm5nQ2qf=!sm+@!sm+n!sm'q!sm1QQ3Vg00Wb!sg$O1!s;$RQ3U!t&5sQ2mf5!t&$f}!t#+sQ!uS/SQ3T!s`5uQ2|f1!s`%{!s`+u!ta'|!ta-!sa3|Q2~f0!sa%y!sa+|!sa'~!sa+O4!s$E!#<a+ei223R19pB0122i233R18!s3$3f1f0O2n21110!s#$12!s/&i241H!sK$4i253R17!s3$5!sX=!sS'63R16!s3$6!sSE73R15!s3$7!sSE83R1!#:?$8!sSE93R13!s3$9!sSE:3R12!s3$:!sSE;3R11!s3$;!sSE<3R1!s3%<!sSE=2R!wl%=!sRE>2R!x3%>!sRE?2R!x,%?!sRE@2R!x+%@!sREA2R!x'%A!sREB2R!x&%B!sREC2R!x%%C!sRED2R!x$%D!sREE2R!x#%E!sR=i2F3CLRpB212Fi2G3D16!s3$G!s9'H3D15!s3$H!s9'I3D14!s3$I!s9'J3D13!s3$J!s9'K3D12!s3$K!s9'L3D11!s3$L!s9'M3D10!s3$M!s9'N2D9!s2$N!s8'O2D8!s2$O!s8'P2D7!s2$P!s8'Q2D!u0%Q!s8'R2D!u/%!uU+S2D!u-%S!s8'T2D!u,%T!s8'U2D!u+%U!s8'V2D!u'%V!s8'W2D!u&%W!s8'X1D!s1$X!w7$Fi2Y2RT!s2$Yo").
Qed.

Lemma ashadow_avail_munchD : forall st st' c,
  ashadow_avail L st m c ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  (0 < shlen (K_FREEARR_OFF - c_mapped_user (get_cls st c)) ->
     disjoint_from W (shad (aregion L c + c_mapped_user (get_cls st c))) (shlen (K_FREEARR_OFF - c_mapped_user (get_cls st c)))) ->
  (0 < shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c)) ->
     disjoint_from W (shad (afreearr L c + c_mapped_free_array (get_cls st c))) (shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c)))) ->
  ashadow_avail L st' m' c.
Proof.
  intros st st' c [Z1 Z2] E1 E2 D1 D2. unfold ashadow_avail. cbv zeta. rewrite E1, E2.
  split; [eapply azero_munchD; [exact Z1 | exact MU | exact D1] | eapply azero_munchD; [exact Z2 | exact MU | exact D2]].
Qed.

Lemma aregion_cells_munchD : forall st st' c,
  aregion_cells L st m c ->
  c_num_freed (get_cls st' c) = c_num_freed (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  disjoint_from W (aregion_info L c) 128 ->
  aregion_cells L st' m' c.
Proof.
  intros st st' c RC E1 E2 E3 E4 D. unfold aregion_cells in *. cbv zeta in *. rewrite E1, E2, E3, E4.
  destruct RC as (A1 & A2 & A3 & A4 & A5).
  pose proof (disjoint_from_sub W _ _ (aregion_info L c) 16 D ltac:(lia) ltac:(lia) ltac:(lia)) as Da.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 16) 48 D ltac:(lia) ltac:(lia) ltac:(lia)) as Db.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 64) 4 D ltac:(lia) ltac:(lia) ltac:(lia)) as Dc.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 68) 1 D ltac:(lia) ltac:(lia) ltac:(lia)) as Dd.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 72) 56 D ltac:(lia) ltac:(lia) ltac:(lia)) as De.
  split; [xcellD|]. split; [xcellD|]. split; [eapply junk_munchD; [exact A3 | exact MU | intros _; exact Dc]|].
  split; [xcellD|]. eapply junk_munchD; [exact A5 | exact MU | intros _; exact De].
Qed.

(** guarded at a zero-size free array (ARepFrame's afreearray_frame takes the range unguarded) *)
Lemma afreearray_munchD : forall st st' X c,
  afreearray L st X m c ->
  c_num_freed (get_cls st' c) = c_num_freed (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  Z.of_nat (length (xc_free (x_cls X c))) = c_num_freed (get_cls st c) -> 0 <= c_num_freed (get_cls st c) ->
  (0 < c_mapped_free_array (get_cls st c) -> disjoint_from W (afreearr L c) (c_mapped_free_array (get_cls st c))) ->
  4 * c_num_freed (get_cls st c) <= c_mapped_free_array (get_cls st c) ->
  (0 < shlen (c_mapped_free_array (get_cls st c)) ->
     disjoint_from W (shad (afreearr L c)) (shlen (c_mapped_free_array (get_cls st c)))) ->
  afreearray L st' X m' c.
Proof.
  intros st st' X c FA E1 E2 LEN POS D LE DS. unfold afreearray in *. cbv zeta in *. rewrite E1, E2.
  destruct FA as (A1 & A2 & A3).
  split; [| split].
  - eapply u32arr_munchD; [exact A1 | exact MU |]. rewrite length_map. intros Hp.
    eapply disjoint_from_sub; [exact (D ltac:(lia)) | lia | lia | lia].
  - eapply junk_munchD; [exact A2 | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact (D ltac:(lia)) | lia | lia | lia].
  - eapply junk_munchD; [exact A3 | exact MU | exact DS].
Qed.

Lemma acache_cells_munchD : forall st st' X c,
  acache_cells L st X m c ->
  c_count (get_cls st' c) = c_count (get_cls st c) -> a_cinit st' = a_cinit st ->
  disjoint_from W (acache_addr L c) 80 ->
  acache_cells L st' X m' c.
Proof.
  intros st st' X c [tail (A1 & A2 & A3)] E1 E2 D. unfold acache_cells. cbv zeta.
  rewrite E1, (max_count_eq st st' c E2), E2. exists tail.
  split; [| split; [| exact A3]].
  - eapply cells_munchD; [exact A1 | exact MU |]. cbn [cells_size csize Nat.add].
    eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - eapply u32arr_munchD; [exact A2 | exact MU |]. rewrite length_app, length_map. intros _.
    eapply disjoint_from_sub; [exact D | unfold acache_addr; lia | lia | lia].
Qed.

Lemma aslot_busy_munchD : forall b,
  aslot_busy L m b -> xb_fits b ->
  disjoint_from W (xb_alloc L b) (size_of_class (xb_class b)) ->
  aslot_busy L m' b.
Proof.
  intros b SB FIT D. unfold aslot_busy, xb_fits in *. cbv zeta in *. unfold xb_hdr, xb_user in *.
  set (AB := xb_alloc L b) in *. set (S := size_of_class (xb_class b)) in *. set (n := xb_n b) in *. set (rz := rz_size n) in *.
  destruct (xb_st b).
  - destruct FIT as (N & RZ & FIT). destruct SB as (LH & [stb [E HDR]] & UJ). split; [| split].
    + intros H16. destruct (LH H16) as [LC J]. split.
      * eapply cells_munchD; [exact LC | exact MU |]. cbn [cells_size csize Nat.add]. eapply disjoint_from_sub; [exact D | lia | lia | lia].
      * eapply junk_munchD; [exact J | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + exists stb. split; [exact E|]. eapply cells_munchD; [exact HDR | exact MU |]. cbn [cells_size csize Nat.add].
      eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + eapply junk_munchD; [exact UJ | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - destruct FIT as (N & RZ & FIT). destruct SB as (LH & [stb [E HDR]] & UJ). split; [| split].
    + intros H16. destruct (LH H16) as [LC J]. split.
      * eapply cells_munchD; [exact LC | exact MU |]. cbn [cells_size csize Nat.add]. eapply disjoint_from_sub; [exact D | lia | lia | lia].
      * eapply junk_munchD; [exact J | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + exists stb. split; [exact E|]. eapply cells_munchD; [exact HDR | exact MU |]. cbn [cells_size csize Nat.add].
      eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + eapply junk_munchD; [exact UJ | exact MU |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - eapply junk_munchD; [exact SB | exact MU | intros _; exact D].
Qed.

Lemma aslots_munchD : forall st st' X c,
  aslots L st X m c ->
  ndist st' c = ndist st c ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  (forall k, 0 <= k < ndist st c ->
       disjoint_from W (aslot_addr L c k) (size_of_class c)
    /\ (forall b, busy_of X c k = Some b -> xb_class b = c /\ xb_slot b = k /\ xb_fits b)) ->
  (0 < c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c) ->
   disjoint_from W (aregion L c + c_allocated_user (get_cls st c)) (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c))) ->
  aslots L st' X m' c.
Proof.
  intros st st' X c [SL UND] E0 E1 E2 OTH DU. unfold aslots. cbv zeta. rewrite E0, E1, E2. split.
  - intros k Hk. destruct (OTH k Hk) as (D & WFB). specialize (SL k Hk).
    destruct (busy_of X c k) as [b|].
    + destruct (WFB b eq_refl) as (C1' & K1 & FIT1).
      eapply aslot_busy_munchD; [exact SL | exact FIT1 |].
      unfold xb_alloc. rewrite C1', K1. exact D.
    + eapply junk_munchD; [exact SL | exact MU | intros _; exact D].
  - eapply junk_munchD; [exact UND | exact MU | exact DU].
Qed.

Lemma aslot_shadow_munchD : forall st st' X c,
  aslot_shadow L st X m c ->
  ndist st' c = ndist st c ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  (forall k, 0 <= k < ndist st c -> disjoint_from W (shad (aslot_addr L c k)) (shlen (size_of_class c))) ->
  (0 < shlen (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)) ->
   disjoint_from W (shad (aregion L c + c_allocated_user (get_cls st c))) (shlen (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)))) ->
  0 <= shlen (size_of_class c) ->
  aslot_shadow L st' X m' c.
Proof.
  intros st st' X c [SL UND] E0 E1 E2 OTH DU POS. unfold aslot_shadow. cbv zeta. rewrite E0, E1, E2. split.
  - intros k Hk. specialize (SL k Hk).
    eapply cells_munchD; [exact SL | exact MU |]. cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by exact POS.
    exact (OTH k Hk).
  - eapply fill_munchD; [exact UND | exact MU | exact DU].
Qed.
End FramesD.
End CANSEC2.

(** ** lda_W's ranges, and the disjointness every component of AREP needs from them *)
Section CANSEC3. Context {rc : runConstT}.
Section LdaW.
Variables (L : alayout) (st : astate) (cs : list achunk) (mb ms n : Z) (sp : word) (STK : Z).
Hypothesis SWF : asec_wf L st cs.
Hypothesis CIN : In (CSec mb ms n) cs.
Hypothesis HSTK : ATOP <= bv_unsigned sp - STK.

Let ALO : alayout_ok L := proj1 SWF.
Let WL := lda_W L st cs mb ms (AINSTANCE + 688) sp STK.

Lemma swf1_of : forall ch, In ch cs -> sec_wf1 L ch.
Proof. intros ch Hin. pose proof SWF as (_ & _ & _ & _ & _ & F & _). rewrite Forall_forall in F. exact (F ch Hin). Qed.

Lemma sec_ms_ge : forall mb0 ms0 n0, sec_wf1 L (CSec mb0 ms0 n0) -> 4096 <= ms0.
Proof.
  intros mb0 ms0 n0 W1. cbn [sec_wf1] in W1. destruct W1 as (G1 & G2 & G3 & G4 & G5 & G6 & _).
  pose proof (sec_facts n0 ltac:(unfold AREQMAX in *; lia) G6) as (_ & _ & _ & _ & _ & NSE & _ & MSR & _).
  rewrite <- G4 in MSR. pose proof (rounded_size_ge n0) as RG. lia.
Qed.

(** every nonempty range of lda_W *)
Lemma ldaW_class : forall iv, In iv WL -> fst iv < snd iv ->
     ATOP <= fst iv
  \/ (AINSTANCE <= fst iv /\ snd iv <= AINSTANCE + 728)
  \/ (al_t L + 2800 <= fst iv /\ snd iv <= al_t L + 3168)
  \/ (forall a, fst iv <= a < snd iv -> ~ aknown L a).
Proof.
  intros iv IN NE. unfold WL, lda_W in IN. apply in_app_iff in IN. destruct IN as [IN|IN].
  - pose proof SWF as (_ & PA & (NR1 & NR2) & _). pose proof (swf1_of _ CIN) as W1.
    cbn [In] in IN. destruct IN as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; cbn [fst snd] in *.
    + left. lia.
    + right; left. lia.
    + right; left. unfold AINSTANCE in *. lia.
    + right; right; right. intros a Ha K. apply (clear_ptr L ALO a); [lia| exact K].
    + right; right; left. lia.
    + right; right; right. intros a Ha K. exact (clear_chunk L ALO mb ms n a W1 Ha K).
    + right; right; right. intros a Ha K. apply (clear_chunk_shadow L ALO mb ms n a W1); [rewrite shlen_div in Ha; lia| exact K].
  - unfold sec_hdr_W in IN. apply in_flat_map in IN. destruct IN as (ch & CH & IN).
    destruct ch as [c0 n0|mb0 ms0 n0]; cbn in IN; [destruct IN|].
    destruct IN as [<-|[]]. cbn [fst snd] in *. right; right; right. intros a Ha K.
    pose proof (swf1_of _ CH) as W1. pose proof (sec_ms_ge _ _ _ W1) as MS.
    apply (clear_chunk L ALO mb0 ms0 n0 a W1); [lia| exact K].
Qed.

Let WF := List.filter nonempty WL.

(** a range of AREP's: aknown, below ATOP, apart from the instance window and the stats *)
Lemma Kd : forall A k, 0 < k -> A + k <= ATOP ->
  (A + k <= AINSTANCE \/ AINSTANCE + 728 <= A) -> (A + k <= al_t L + 2800 \/ al_t L + 3168 <= A) ->
  (forall a, A <= a < A + k -> aknown L a) -> disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2 K3 K4. apply ARepExt.disjoint_from_Forall. apply Forall_forall. intros iv IN.
  unfold WF in IN. apply List.filter_In in IN. destruct IN as [IN NE]. unfold nonempty in NE. apply Z.ltb_lt in NE.
  destruct (ldaW_class iv IN NE) as [C|[C|[C|C]]]; [lia|lia|lia|].
  destruct (Z_le_gt_dec (A + k) (fst iv)) as [D|D]; [left; exact D|].
  destruct (Z_le_gt_dec (snd iv) A) as [D'|D']; [right; exact D'|].
  exfalso. apply (C (Z.max A (fst iv))); [lia|]. apply K4. lia.
Qed.

(** the regions AREP lives in *)
Lemma Kimg : forall A k, 0 < k -> AIMG_LO <= A -> A + k <= AIMG_HI -> (A + k <= AINSTANCE \/ AINSTANCE + 728 <= A) ->
  disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2 K3. pose proof atop_range as ATR. pose proof (ao_t L ALO) as (_ & OT1 & OT2 & _ & OTi).
  apply Kd; [exact K0| unfold AIMG_HI in *; lia| exact K3| unfold iclr, AIMG_LO, AIMG_HI in *; lia|].
  intros a Ha. unfold aknown. left. left. split; [unfold AIMG_LO in *; lia| unfold AINSTANCE in *; lia].
Qed.
Lemma Kt : forall A k, 0 < k -> al_t L <= A -> A + k <= al_t L + 4096 -> (A + k <= al_t L + 2800 \/ al_t L + 3168 <= A) ->
  disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2 K3. pose proof (ao_t L ALO) as (_ & OT1 & OT2 & _ & OTi).
  apply Kd; [exact K0| lia| unfold iclr, AIMG_LO, AIMG_HI, AINSTANCE in *; lia| exact K3|].
  intros a Ha. unfold aknown. do 5 right. left. lia.
Qed.
Lemma Kctx : forall A k, 0 < k -> al_ctx L <= A -> A + k <= al_ctx L + 65536 -> disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2. pose proof (ao_ctx L ALO) as (_ & OC1 & OC2 & _ & OCi). pose proof (ad_t_ctx L ALO) as D.
  unfold adisj in D.
  apply Kd; [exact K0| lia| unfold iclr, AIMG_LO, AIMG_HI, AINSTANCE in *; lia| lia|].
  intros a Ha. unfold aknown. do 6 right. left. lia.
Qed.
Lemma Kres : forall A k, 0 < k -> al_res L <= A -> A + k <= al_res L + 137439023104 -> disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2. pose proof (ao_res L ALO) as (_ & OR1 & OR2 & _ & _). pose proof (ao_res_hi L ALO) as ORH.
  pose proof (ad_t_res L ALO) as D. unfold adisj in D.
  apply Kd; [exact K0| lia| unfold AINSTANCE; lia| lia|].
  intros a Ha. unfold aknown. do 7 right. left. lia.
Qed.
(*              the RELRO globals' shadow block in          's r2 spelling (ARep / ARepFrame / ARepExt: the shadow of
   configuration_table - 736, 1024 bytes); 11-15 had its numerals *)
Lemma Kgsh : forall A k, 0 < k -> (addr! (ASHOFF + AddrAU.seg2_lo / 8)) <= A ->
  A + k <= (addr! (ASHOFF + AddrAU.seg2_lo / 8 + 1024)) -> disjoint_from WF A k.
Proof.
  intros A k K0 K1 K2. pose proof atop_range as ATR. pose proof (ao_t L ALO) as (_ & OT1 & OT2 & OTs & _).
  apply Kd; [exact K0| lia| unfold AINSTANCE; lia| unfold sclr, KLS in OTs; lia|].
  intros a Ha. unfold aknown. left. right. left. split; [unfold KLS; lia|].
  rewrite shad_div. unfold AIMG_HI, ASHOFF. lia.
Qed.
(** the size classes' shadows (regions 1 .. 31) *)
Lemma Kregsh : forall X0 X1 A k, 0 < k -> al_space_beg L + K_REGION <= X0 -> X1 <= al_space_beg L + K_SPACE_SIZE ->
  shad X0 <= A -> A + k <= shad X1 -> disjoint_from WF A k.
Proof.
  intros X0 X1 A k K0 K1 K2 K3 K4. pose proof atop_range as ATR.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4). pose proof (ao_t L ALO) as (_ & OT1 & OT2 & OTs & _).
  assert (B0 : shad (al_space_beg L) + 536870912 <= shad X0).
  { rewrite !shad_div. unfold K_REGION, K_ALIGN in *. change (2^32) with 4294967296 in K1. clear -K1 SP3. Z.div_mod_to_equations. lia. }
  assert (B1 : shad X1 <= shad (al_space_beg L) + 17179869184).
  { rewrite !shad_div. unfold K_SPACE_SIZE, K_ALIGN in *. change (2^37) with 137438953472 in K2. clear -K2 SP3. Z.div_mod_to_equations. lia. }
  assert (B2 : shad (al_space_beg L) + 17179869184 <= 0x10007fff8000).
  { rewrite shad_div. unfold K_SPACE_SIZE, K_SPACE_EXTRA, ASHOFF in *. change (2^37) with 137438953472 in SP2.
    clear -SP2 SP4 ATR. Z.div_mod_to_equations. lia. }
  assert (B3 : 0x7fff8000 <= shad (al_space_beg L)).
  { rewrite shad_div. unfold ASHOFF. pose proof (Z.div_pos (al_space_beg L) 8 ltac:(lia) ltac:(lia)). lia. }
  apply Kd; [exact K0| lia| unfold AINSTANCE; lia| unfold sclr, KLS in OTs; lia|].
  intros a Ha. unfold aknown. right. left. lia.
Qed.
(** the stack's shadow above ATOP *)
Lemma Kstksh : forall k, 0 < k -> shad ATOP + k <= shad (al_top L) -> disjoint_from WF (shad ATOP) k.
Proof.
  intros k K0 K1. pose proof atop_range as ATR. pose proof ATOP_al16 as ATA.
  pose proof (ao_stack L ALO) as (S1 & S2 & S3 & S4). pose proof (ao_t L ALO) as (_ & OT1 & OT2 & OTs & _).
  assert (B1 : shad (al_top L) <= 0x10007fff8000).
  { rewrite shad_div. unfold ASHOFF. change (2^47) with 140737488355328 in S3. clear -S3. Z.div_mod_to_equations. lia. }
  assert (B2 : 0x7fff8000 + 0x7fff7f800000 / 8 <= shad ATOP).
  { rewrite shad_div. unfold ASHOFF. clear -ATR. Z.div_mod_to_equations. lia. }
  apply Kd; [exact K0| lia| unfold AINSTANCE; lia| unfold sclr, KLS in OTs; lia|].
  intros a Ha. unfold aknown. do 3 right. left. lia.
Qed.

(** the depot hole's frame condition, over every nonempty range of lda_W *)
Lemma depot_clear : Forall (fun iv => forall a, fst iv <= a < snd iv ->
                       ~ (AddrAU.d__ZN11__sanitizerL10stackStoreE <= a < AddrAU.d__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE18stacktrace_printer) /\ ~ (al_nodes L <= a < al_nodes L + 1048576)
                       /\ ~ (al_store L <= a < al_store L + 8388608)) WF.
Proof.
  apply Forall_forall. intros iv IN a Ha.
  unfold WF in IN. apply List.filter_In in IN. destruct IN as [IN NE]. unfold nonempty in NE. apply Z.ltb_lt in NE.
  pose proof atop_range as ATR.
  pose proof (ao_nodes L ALO) as ON. pose proof (aobj_img _ _ ON ltac:(lia)) as ONI. destruct ON as (_ & ON1 & ON2 & _).
  pose proof (ao_store L ALO) as OS. pose proof (aobj_img _ _ OS ltac:(lia)) as OSI. destruct OS as (_ & OS1 & OS2 & _).
  pose proof (ao_t L ALO) as (_ & OT1 & OT2 & _ & OTi).
  pose proof (ad_t_nodes L ALO) as DTN. pose proof (ad_t_store L ALO) as DTS. unfold adisj in DTN, DTS.
  destruct (ldaW_class iv IN NE) as [C|[C|[C|C]]].
  - unfold AIMG_HI in *. lia.
  - unfold AINSTANCE, AIMG_HI in *. lia.
  - unfold iclr, AIMG_LO, AIMG_HI in *. lia.
  - specialize (C a Ha). split; [| split]; intros Hd; apply C; unfold aknown.
    + left. left. unfold AIMG_HI, AINSTANCE. lia.
    + do 8 right. left. exact Hd.
    + do 9 right. left. exact Hd.
Qed.
End LdaW.

(** ** piece (d) *)
Theorem arep_secstep : arep_secstepA.
Proof.
  intros H L st X m m' cs mb ms n sp STK AR HL HDM SWF CIN HSTK MU0 INST' STATS'.
  pose proof SWF as (ALO & _).
  pose proof (munch_filter_nonempty _ m m' MU0) as MU. clear MU0.
  pose proof (Kimg L st cs mb ms n sp STK SWF CIN HSTK) as KI. pose proof (Kt L st cs mb ms n sp STK SWF CIN HSTK) as KT.
  pose proof (Kctx L st cs mb ms n sp STK SWF CIN HSTK) as KC. pose proof (Kres L st cs mb ms n sp STK SWF CIN HSTK) as KR.
  pose proof (Kgsh L st cs mb ms n sp STK SWF CIN HSTK) as KG. pose proof (Kregsh L st cs mb ms n sp STK SWF CIN HSTK) as KRS.
  pose proof (Kstksh L st cs mb ms n sp STK SWF CIN HSTK) as KSS. pose proof (depot_clear L st cs mb ms n sp STK SWF CIN HSTK) as DPC.
  set (WF := List.filter nonempty (lda_W L st cs mb ms (AINSTANCE + 688) sp STK)) in *.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_t L ALO) as OT. pose proof (ao_ctx L ALO) as OC. pose proof (ao_res L ALO) as ORS.
  pose proof (ao_res_hi L ALO) as ORH. unfold aobj, sclr, KLS in OT, OC, ORS. pose proof (ao_space L ALO) as RSP.
  pose proof atop_range as ATR.
  destruct AR as (WFX & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  pose proof WFX as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ & CINIT).
  split; [exact WFX|].
  split. { eapply arep_rt_munchD; [exact MU | exact RT |]. unfold rt_hulls, ATP88, ATSD.
           repeat (apply Forall_cons; [cbn [fst snd]; first [apply KI; clear; unfold AIMG_LO, AIMG_HI, AINSTANCE, GOT_PGSZ, GOT_CFLAGS, ATP; lia | apply KC; clear; lia] |]).
           apply Forall_nil. }
  split; [exact INST'|].
  split.
  { destruct THR as (T0 & T40 & CACHES & CSTATS & _ & UNW & TFS & TSH). unfold athread.
    split; [eapply cells_munchD; [exact T0 | exact MU | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KT; clear; lia]|].
    split; [eapply cells_munchD; [exact T40 | exact MU | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KT; clear; lia]|].
    split. { intros c Hc. eapply acache_cells_munchD; [exact MU | exact (CACHES c Hc) | reflexivity | reflexivity |].
             unfold acache_addr. unfold K_NUM_CLASSES in Hc. apply KT; clear -Hc; lia. }
    split; [eapply junk_munchD; [exact CSTATS | exact MU | intros _; apply KT; clear; lia]|].
    split; [exact STATS'|].
    split; [eapply cells_munchD; [exact UNW | exact MU | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KT; clear; lia]|].
    split; [destruct TFS as (fs & TF1 & TF2); exists fs; split; [eapply cells_munchD; [exact TF1 | exact MU | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KT; clear; lia] | exact TF2]|].
    eapply wr_at_munchD; [exact TSH | exact MU |]. intros POS. apply KSS; [exact POS|].
    pose proof ATOP_al16 as ATA. rewrite <- shad_add_shlen by (clear -ATA; Z.div_mod_to_equations; lia).
    replace (ATOP + (al_top L - ATOP)) with (al_top L) by lia. lia. }
  split.
  { intros c Hc. destruct (CLS c Hc) as (REG & FARR & SLOTS & SHADOW).
    destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & QLENF & QLENC & QCNTB & QND & QRANGE).
    pose proof (size_of_class_facts c Hc) as [QS QS16]. pose proof (aregion_mod L c SAL) as RM. unfold K_NUM_CLASSES in Hc.
    assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE
                 /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc RSP. lia. }
    assert (RL : al_space_beg L + K_REGION <= aregion L c) by (unfold aregion, K_REGION; change (2^32) with 4294967296; clear -Hc; lia).
    destruct RI as (RI1 & RI2 & RI3). unfold K_REGION, K_SPACE_SIZE in RI2, RI3, RL. change (2^37) with 137438953472 in RI2, RI3.
    change (2^32) with 4294967296 in RI2, RL.
    split; [| split; [| split]].
    - eapply aregion_cells_munchD; [exact MU | exact REG | reflexivity | reflexivity | reflexivity | reflexivity |].
      apply KR; unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE; change (2^37) with 137438953472; clear -Hc RSP; lia.
    - eapply afreearray_munchD; [exact MU | exact FARR | reflexivity | reflexivity | exact QLENF | exact Q5 | | clear -Q6; lia |].
      + intros POS. apply KR; unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX in *; [clear -POS; lia | clear -RI1; lia | clear -RI2 RI3 Q6; lia].
      + intros POS. apply (KRS (afreearr L c) (afreearr L c + c_mapped_free_array (get_cls st c))); [exact POS | | | lia |].
        * unfold afreearr, K_REGION, K_FREEARR_OFF. change (2^32) with 4294967296. clear -RL. lia.
        * unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_SPACE_SIZE in *. change (2^37) with 137438953472. clear -RI2 Q6. lia.
        * rewrite <- shad_add_shlen by (unfold afreearr, K_FREEARR_OFF; clear -RM; Z.div_mod_to_equations; lia). lia.
    - eapply (aslots_munchD L WF m m' MU st _ X c); [exact SLOTS | reflexivity | reflexivity | reflexivity | |].
      + intros k Hk. pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
        split.
        * apply KR; [clear -QS; lia | clear -P5 RI1; lia | clear -P4 Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF in *; lia].
        * intros b Hb. pose proof Hb as Hb'. unfold busy_of in Hb'. apply find_some in Hb'. destruct Hb' as [HIn HP].
          apply andb_true_iff in HP. destruct HP as [HP1 HP2]. apply Z.eqb_eq in HP1. apply Z.eqb_eq in HP2.
          split; [exact HP1|]. split; [exact HP2|]. exact (awf_fits L st X b WFX HIn).
      + intros POS. apply KR; [clear -POS; lia | clear -Q1 RI1; lia | clear -Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF in *; lia].
    - eapply (aslot_shadow_munchD L WF m m' MU st _ X c); [exact SHADOW | reflexivity | reflexivity | reflexivity | | | apply shlen_nonneg; clear -QS; lia].
      + intros k Hk. pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
        pose proof (slot_aligned L c k SAL ltac:(unfold K_NUM_CLASSES; clear -Hc; lia)) as AL.
        assert (SP : 0 < shlen (size_of_class c)) by (rewrite shlen_div; clear -QS; Z.div_mod_to_equations; lia).
        apply (KRS (aslot_addr L c k) (aslot_addr L c k + size_of_class c));
          [exact SP | unfold K_REGION; change (2^32) with 4294967296; clear -P5 RL; lia | | lia |].
        * unfold K_SPACE_SIZE. change (2^37) with 137438953472. clear -P4 Q1 Q2 RI2. unfold K_FREEARR_OFF in *. lia.
        * rewrite <- shad_add_shlen by (clear -AL; Z.div_mod_to_equations; lia). lia.
      + intros POS. apply (KRS (aregion L c + c_allocated_user (get_cls st c)) (aregion L c + c_mapped_user (get_cls st c)));
          [exact POS | unfold K_REGION; change (2^32) with 4294967296; clear -Q1 RL; lia | | lia |].
        * unfold K_SPACE_SIZE. change (2^37) with 137438953472. clear -Q1 Q2 RI2. unfold K_FREEARR_OFF in *. lia.
        * replace (aregion L c + c_mapped_user (get_cls st c))
            with (aregion L c + c_allocated_user (get_cls st c) + (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c))) by lia.
          rewrite <- shad_add_shlen by (pose proof (mod16_of_class _ _ Q3 QS16 ltac:(clear -QS; lia)) as AM; clear -AM RM; Z.div_mod_to_equations; lia).
          lia. }
  split; [exact I|].
  split; [exact I|].
  split; [exact (HDM L m m' WF HD MU DPC)|].
  split; [eapply arelro_munchD; [exact HRO | exact MU | apply KI; clear; unfold ARELRO_LO, ARELRO_HI, AIMG_LO, AIMG_HI, AINSTANCE; lia]|].
  split; [eapply arep_rt2_munchD; [exact MU | exact RT2 | | |]; apply KI; clear; unfold AIMG_LO, AIMG_HI, AINSTANCE, GOT_PGSZ, GOT_CFLAGS, ATP; lia|].
  split; [| eapply arep_rt3_munchD; [exact MU | exact RT3 |]; unfold rt3_hulls;
            repeat (apply Forall_cons; [cbn [fst snd]; first [apply KI; clear; unfold AIMG_LO, AIMG_HI, AINSTANCE, GOT_PGSZ, GOT_CFLAGS, ATP; lia | apply KG; clear; first [lia | apply Z.leb_le; vm_compute; reflexivity]] |]); apply Forall_nil].
  intros c Hc. destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _). unfold K_NUM_CLASSES in Hc.
  pose proof (aregion_mod L c SAL) as RM.
  assert (RI2 : aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE).
  { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc. lia. }
  assert (RL : al_space_beg L + K_REGION <= aregion L c) by (unfold aregion, K_REGION; change (2^32) with 4294967296; clear -Hc; lia).
  unfold K_REGION, K_SPACE_SIZE in RI2, RL. change (2^37) with 137438953472 in RI2. change (2^32) with 4294967296 in RI2, RL.
  eapply (ashadow_avail_munchD L WF m m' MU st); [exact (AVL c ltac:(unfold K_NUM_CLASSES; clear -Hc; lia)) | reflexivity | reflexivity | |].
  - intros POS. apply (KRS (aregion L c + c_mapped_user (get_cls st c)) (aregion L c + K_FREEARR_OFF));
      [exact POS | unfold K_REGION; change (2^32) with 4294967296; clear -Q1 RL; lia | | lia |].
    + unfold K_SPACE_SIZE, K_FREEARR_OFF. change (2^37) with 137438953472. clear -RI2. lia.
    + replace (aregion L c + K_FREEARR_OFF) with (aregion L c + c_mapped_user (get_cls st c) + (K_FREEARR_OFF - c_mapped_user (get_cls st c))) by lia.
      rewrite <- shad_add_shlen by (clear -RM Q4; unfold K_USER_MAP in *; Z.div_mod_to_equations; lia). lia.
  - intros POS. apply (KRS (afreearr L c + c_mapped_free_array (get_cls st c)) (afreearr L c + K_FREEARR_MAX)); [exact POS | | | lia |].
    + unfold afreearr, K_FREEARR_OFF, K_REGION. change (2^32) with 4294967296. clear -Q5 Q6 RL. lia.
    + unfold afreearr, K_SPACE_SIZE, K_FREEARR_OFF, K_FREEARR_MAX. change (2^37) with 137438953472. clear -RI2. lia.
    + replace (afreearr L c + K_FREEARR_MAX) with (afreearr L c + c_mapped_free_array (get_cls st c) + (K_FREEARR_MAX - c_mapped_free_array (get_cls st c))) by lia.
      rewrite <- shad_add_shlen by (unfold afreearr, K_FREEARR_OFF; clear -RM Q7; unfold K_FREEARR_MAP in *; Z.div_mod_to_equations; lia). lia.
Qed.
End CANSEC3.
