From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepQ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ASec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ADepot. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AInstance.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pLay. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pSh0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pSec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pDep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pFake.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_j2pHeap () := KReplay.lz_vm "##>;I<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr25AsanW5ABase7alayout00I47Corelib4Init9Datatypes4lis!sF@prod!sF/7Numbers7BinNums1Z00C46Stdlib5Lists4List4inclC:!uJ_3ASU9A_j2pHeap7RESV_of!t;72InK!u8A1!uX25Logic3and00C5!sx&6ZArith6BinInt1Z2le!sB>tK!sy72ex01C!t[;3fst!sC=sndK!tu<1C!y7o=AMalloc_iface4pcovC!z?vAIMG_LO!t%|HIK!zX?2!sD=8positive!sKI1!sKG3!yD<3mul!u{v4al_V!{`<3nat!uT/!sE71!u%=add!u%v<al_ptr_array!v1zt!s~v6al_ctx!t$v8al_nodes!t&zstore!}8wal_fake!#5]8or!#6r92eq!#9f3!sZ,!s@95False00!#6p9q!}U/!#;#72!sFB1!u;<2!#6u}8aresv_ok".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).
Local Notation AMALLOC_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC.
Local Notation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC.

Definition A_J2P_U : list (list Z) :=
  ArmStmtA.ATRACES_A
  ++ map (fun r => [AMALLOC_PC; r]) A_mainStmt.A_MN_MALLOC_RAS
  ++ map (fun r => [AFREE_PC; r]) A_mainStmt.A_MN_FREE_RAS
  ++ map (fun r => [AMALLOC_PC; r; A_mainStmt.A_MN_TR_RA]) SpineStmtA.A_TR_MALLOC_RAS
  ++ map (fun r => [AMALLOC_PC; r]) SpineStmtA.A_TR_MALLOC_RAS
  ++ [[AFREE_PC; SpineStmtA.A_TR_FREE_RA; A_mainStmt.A_MN_TR_RA]; [AFREE_PC; SpineStmtA.A_TR_FREE_RA];
      [AMALLOC_PC; A_mainStmt.A_DZ_MALLOC_RA]; [AMALLOC_PC]; [AFREE_PC]].

Lemma A_J2P_U_len : (length A_J2P_U <= 4096)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.
Lemma A_J2P_U_bud : 3 + ADepot.BUD A_J2P_U (fun _ => 0) 0 < 1048576.
Proof. apply Z.ltb_lt. vm_compute. reflexivity. Qed.
Lemma A_J2P_U_cnt : 1 + ADepot.CNT A_J2P_U (fun _ => 0) 0 < 65536.
Proof. apply Z.ltb_lt. vm_compute. reflexivity. Qed.

Definition RESV_of (L : ABase.alayout) : list (Z * Z) :=
  [(ABase.AIMG_LO, ABase.AIMG_HI); (0x7fff7000, 0x10007fff8000);
   (4096 * ABase.al_V L 221%nat, 4096 * ABase.al_V L 221%nat + 137439023104);
   (ABase.al_ptr_array L, ABase.al_ptr_array L + 0x800000);
   (ABase.al_t L, ABase.al_t L + 4096); (ABase.al_ctx L, ABase.al_ctx L + 65536);
   (ABase.al_nodes L, ABase.al_nodes L + 1048576); (ABase.al_store L, ABase.al_store L + 8388608);
   (ABase.al_fake L, ABase.al_fake L + 11571200); (4096 * ABase.al_V L 323%nat, 4096 * ABase.al_V L 323%nat + 4096);
   (4096 * ABase.al_V L 91%nat, 4096 * ABase.al_V L 91%nat + 0x10000);
   (4096 * ABase.al_V L 220%nat, 4096 * ABase.al_V L 220%nat + 0x38e000);
   (4096 * ABase.al_V L 258%nat, 4096 * ABase.al_V L 258%nat + 4096);
   (4096 * ABase.al_V L 503%nat, 4096 * ABase.al_V L 503%nat + 4096);
   (4096 * ABase.al_V L 584%nat, 4096 * ABase.al_V L 584%nat + 4096)].

Lemma aresv_of : forall L RESV, incl (RESV_of L) RESV -> AMalloc_iface.aresv_ok L RESV.
Proof.
  ltac2:(KReplay.run1z (kr_t_A_j2pHeap ()) [] "#$^$p%1p%2p%3p%4p%5p'2g0000g001Mg001mg002MS10Q10O2S11O1g002kQ11g003DS12f1O1f0O3Q!sK$g004XS13!sG%4oS14!s?%f1f0O4Q12f4O1O3S15!sT%5OS16g005jS17f3f0O2g006FS18f0f2O2!s6%bQ11!s%$6Q!t'$f0f7O3!s5$7g007<S19!t7&0O3f2O2Q18f2g007YS1:!sA,O!sy$i202ivpB0120Q!tq+4f3O4S1;g0086S1<!t9%Q1;f6!t:'Q!t5'Q1;O3f1!t6%1Q!t1'!s=$O2O2f5Q1;f2O2f0O4O4i212Hx!t?$1i221!s1%2g008QS1=f4f2f!v5$>ei233Hin!sG$3i242hi!s2$4i252lo!s2$5!t<'5Q1>pB1000pB1124!s+$5Q1<Q1=!uu$:1S1?g00;LS1@!u<&!s@%<gS1Ag00=ES1BQ!s%Cg00=jS1CQ!s%&BQ!s2,!s%Bg00>OS1DO1O1S1EO1!s$[S1FQ1AQ!t|F!s%-C!s%R!s}JD!ts=GO1S1H!sF;!s$KS1IO3S1J!wx-?4S1K!ux$!t1$Lg00?QS1Mf3g00@iS1NQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%9g00A!{td!s$~!s$>S1O!sKE!s$~!s$~!s$MS1PO1S1QO2O2S1Rg00AgS1SQ1R!#73KC!s2:!s%/!y9&S1T!tG,UO1!s$F2S1VO3S1W!#6%,BDS1Xf3O1Q1SQ!s0'!t|/!t%+S1YO2S1ZO3S1[!sh-CdS1\!sh+!s0&LO2S1]O3S1^!sQ-E<S1_!sQ+_!t;+TO1S1`O2S1aO3S1b!sY-FVS1c!sY+c!sY+U!uF%dO3S1e!sV-H2S1f!sV+!s0&!u/$gO3S1h!sQ-INS1i!sQ+i!uq5!s%>C!s/4!s5+!s8%D!wP@!s$72S1jO3S1k!tq'Q1KQ1LQ1Mf3!#3TU!s%~!s%~!s%nQ!w:F!s$JS1l!sKE!s$~!s$$S1m!#3`$n!zn$n!|s&oO3S1p!yJ8O!sV%q!sV$qQ!|p%rO3S1s!sV8P!sV%t!sV$t!#DpN!#DC4!#F<L2S1uO3S1v!tb8l!tb%w!tb$w!uj&xO3S1y!|6~!|6~!|6~!|6Y!s%~!s%~!s%Wm!zLF!s$~!s$~!s$~!s$WS1z!}m%{!}m${!}m&|O3S1}!}j~!}j~!}jrz!vcE!s$~!s$I!x0$~!x0$~!x0%20O3S21O2S22O2S23O2S24O2S25O2S26O2S27O2S28O2S29O2S2:O2S2;O2S2<O2S2=O2f0Q1?Q1@g00JiS2>g00KCS2?Q11!#\P'!sH%O4S2@Q2@O3g00K]S2AQ!sM3FQ1IO4S2B!sM$Q!sH6RQ1VO4S2C!sH<!#Fs%ZO4S2D!sL<!#FW%]O4S2E!sL<!#FR%aO4S2F!sL<!#FE%dO4S2G!sL<!#F;%gO4S2H!sL<!#F6%jO4S2I!sL<nQ1oO4S2J!sH<qQ1rO4S2K!sH<tQ1uO4S2L!sH<wQ1xO4S2M!sH<{Q1|O4S2N!sH<~Q20O4S2O!xg'L7S2P!#bl$!s$9g00LTS2QQ11Q2@O2O3!#bn%2@g00LnS2R!s4%Q!s/&B!s/'C!s/'D!s/'E!s/'F!s/'G!s/'H!s/'I!s/'J!s/'K!s/'L!s/'M!s/'N!s/'Og00MNQ11O1O3!s$?S2SO3e!u9+Q12f3O1O3eO3Q1<Q1JQ2=f!{a&g00MnS2T!vd&2@Q2B!vu/2B!s7$S2U!s:-C!sK3D!s73E!s73F!s73G!s73H!s73I!s73J!s73K!s73L!s73M!s73N!s73O!s7&!y7>S2VO2Q2>Q2UQ2VQ!y>&BO2O3!y@,BQ!w<0B!w<4WQ2<f!#3U%Q!w70C!w73CO3S2W!w71!s:$X!w:1C!w:3C!w:3C!w:3C!w:3C!w:3C!w:3C!w:3C!w:3C!w:3C!w:3C!w:3C!w:@S2YO2S2ZO2!vH$WQ2Z!wF$XQ2Y!wF'C!wF%!wH,C!wH1C!wH4[Q2;f!#7U,!wL1D!wL3DO3S2[!wL1!s:$\!wL1!s:$]!wO1D!wO3D!wO3D!wO3D!wO3D!wO3D!wO3D!wO3D!wO3D!wO3D!wO3D!wO>S2^O2S2_O2S2`!wR&[Q2`!s/$\Q2_!w[$]Q2^!w['D!w['!w],D!w]1D!w]4^Q2:f!#;f,!w]1E!w]3EO3S2a!w]1!s:$b!w]1!s:$c!w]1!s:$d!w`1E!w`3E!w`3E!w`3E!w`3E!w`3E!w`3E!w`3E!w`3E!w`3E!w`<S2eO2S2fO2S2gO2S2h!wc&aQ2h!s/$bQ2g!s/$cQ2f!wl$dQ2e!wl'E!wl,!wn,E!wn1E!wn4bQ29f!#@0,!wn1F!wn3FO3S2i!wn1!s:$j!wn1!s:$k!wn1!s:$l!wn1!s:$m!wq1F!wq3F!wq3F!wq3F!wq3F!wq3F!wq3F!wq3F!wq3F!wq:S2nO2S2oO2S2pO2S2qO2S2r!wt&iQ2r!s/$jQ2q!s/$kQ2p!s/$lQ2o!w}$mQ2n!w}'F!w}/!x#,F!x#1F!x#4eQ28f!#Dc,!x#1G!x#3GO3S2s!x#1!s:$t!x#1!s:$u!x#1!s:$v!x#1!s:$w!x#1!s:$x!x&1G!x&3G!x&3G!x&3G!x&3G!x&3G!x&3G!x&3G!x&8S2yO2S2zO2S2{O2S2|O2S2}O2S2~!x,&sQ2~!s/$tQ2}!s/$uQ2|!s/$vQ2{!s/$wQ2z!x6$xQ2y!x6'G!x61!x8,G!x81G!x84hQ27f!#IO,!x81H!x83HO3S30!x81!s:$1!x81!s:$2!x81!s:$3!x81!s:$4!x81!s:$5!x81!s:$6!x;1H!x;3H!x;3H!x;3H!x;3H!x;3H!x;3H!x;6S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=!x>%30Q3=!s/$1Q3<!s/$2Q3;!s/$3Q3:!s/$4Q39!s/$5Q38Q2>Q36Q37!xG'H!xG3!xI,H!xI1H!xI4kQ26f!#NL,!xI1I!xI3IO3S3>!xI1!s:$?!xI1!s:$@!xI1!s:$A!xI1!s:$B!xI1!s:$C!xI1!s:$D!xI1!s:$E!xL1I!xL3I!xL3I!xL3I!xL3I!xL3I!xL4S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3M!xO&>Q3M!s/$?Q3L!s/$@Q3K!s/$AQ3J!s/$BQ3I!s/$CQ3H!s/$DQ3G!xX$EQ3F!xX'I!xX5!xZ,I!xZ1I!xZ4pQ25f!#SZ%!xV1J!xV3JO3S3N!xV1!s:$O!xV1!s:$P!xV1!s:$Q!xV1!s:$R!xV1!s:$S!xV1!s:$T!xV1!s:$U!xV1!s:$V!xY1J!xY3J!xY3J!xY3J!xY3J!xY2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_!x\&NQ3_!s/$OQ3^!s/$PQ3]!s/$QQ3\!s/$RQ3[!s/$SQ3Z!s/$TQ3Y!s/$UQ3X!xe$VQ3W!xe'J!xe7!xg,J!xg1J!xg4sQ24f!#Xy%!xg1K!xg3KO3S3`!xg1!s:$a!xg1!s:$b!xg1!s:$c!xg1!s:$d!xg1!s:$e!xg1!s:$f!xg1!s:$g!xg1!s:$h!xg1!s:$i!xj1K!xj3K!xj3K!xj3K!xj0S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3s!xm&`Q3s!s/$aQ3!w2$3bQ3q!s/$cQ3p!s/$dQ3!}6$3eQ3n!s/$fQ3m!s/$gQ3l!s/$hQ3k!xv$iQ3j!xv'K!xv9!xx,K!xx1K!xx4vQ23f!#^Q%!xx1L!xx3LO3S3t!xx1!s:$u!xx1!s:$v!xx1!s:$w!xx1!s:$x!xx1!s:$y!xx1!s:$z!xx1!s:${!xx1!s:$|!xx1!s:$}!xx1!s:$~!x{1L!x{3L!x{3L!x{-S40O2S41O2S4!s5$3O2S44O2S45O2S46O2S47O2S48O2S49O2S4:!x~&tQ4!#=Y$uQ4!#=Y$vQ48!s/$wQ47!s/$xQ46!s/$yQ45!s/$zQ44!s/${Q43!s/$|Q4!sw%}Q41!y/$~Q40!y/'L!y/;!y1,L!y11L!y14yQ22f!#d:%!y11M!y13MO3S4;!y11!s:$<!y11!s:$=!y11!s:$>!y11!s:$?!y11!s:$@!y11!s:$A!y11!s:$B!y11!s:$C!y11!s:$D!y11!s:$E!y11!s:$F!y41M!y43M!y4+S4GO2S4HO2S4IO2S4JO2S4KO2S4LO2S4MO2S4NO2S4OO2S4PO2S4QO2S4R!y7%4;Q4R!s/$<Q4Q!s/$=Q4P!s/$>Q4O!s/$?Q4N!s/$@Q4M!s/$AQ4L!s/$BQ4K!s/$CQ4J!s/$DQ4I!s/$EQ4HQ2>Q4FQ4G!y@'M!y@=!yB,M!yB1M!yB4}Q21f!#j4%!yB1N!yB3NO3S4S!yB1!s:$T!yB1!s:$U!yB1!s:$V!yB1!s:$W!yB1!s:$X!yB1!s:$Y!yB1!s:$Z!yB1!s:$[!yB1!s:$\!yB1!s:$]!yB1!s:$^!yB1!s:$_!yE1N!yE&S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4hO2S4iO2S4jO2S4kO2S4l!yH&SQ4l!s/$TQ4k!s/$UQ4j!s/$VQ4i!s/$WQ4h!s/$XQ4g!s/$YQ4f!s/$ZQ4e!s/$[Q4d!s/$\Q4c!s/$]Q4b!s/$^Q4a!yQ$_Q4`!yQ'N!yQ?!yS,N!yS1N!yS/f!#p6%!yJ1O!yJ3OO3S4m!yJ1!s:$n!yJ1!s:$o!yJ1!s:$p!yJ1!s:$q!yJ1!s:$r!yJ1!s:$s!yJ1!s:$t!yJ1!s:$u!yJ1!s:$v!yJ1!s:$w!yJ1!s:$x!yJ1!s:$y!yJ1!s:$z!yM&{O2S4|O2S4}O2S4~O2S50O2S51O2S52O2S53O2S54O2S55O2S56O2S57O2S58!yM&mQ58!s/$nQ57!s/$oQ56!s/$pQ55!s/$qQ54!s/$rQ53!s/$sQ5!se%tQ51!s/$uQ5!x-$4vQ4~!s/$wQ4}!s/$xQ4!~m$4yQ4{!yV$zQ2P!yV'O!yVA!yX,O!yX1O!yX/O4!s$=g00NHf3f2O2ei261PpB2126i272HIpB0127i284RESV!s4$8i291L!s1$9o").
Qed.

Lemma rng0 : forall (RNG : footprint) x, (forall b, 0 <= b < 2 ^ 64 -> RNG b 0%nat) -> 0 <= x < 2 ^ 64 -> rng RNG x 0.
Proof.
  intros RNG x H0 Hx. split; [lia|]. split; [lia|]. intros b j H1 H2.
  assert (j = 0%nat) by lia. subst j. apply H0. lia.
Qed.

Section JHEAP.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (jL (bv_unsigned (en_sp en)) V A_J2P_U).

  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).

  Lemma j_inU : forall t, In t A_J2P_U -> In t (ABase.al_U LL).
  Proof. intros t H. exact H. Qed.

  Lemma j_amp_traces : ArmStmtA.atraces_okA LL.
  Proof. apply Forall_forall. intros t Ht. apply j_inU. unfold A_J2P_U. apply in_or_app. left. exact Ht. Qed.

  Lemma j_amp_mtr : forall r, In r A_mainStmt.A_MN_MALLOC_RAS -> In [AMALLOC_PC; r] (ABase.al_U LL).
  Proof.
    intros r Hr. apply j_inU. unfold A_J2P_U. apply in_or_app. right. apply in_or_app. left.
    apply (in_map (fun r => [AMALLOC_PC; r])). exact Hr.
  Qed.

  Lemma j_amp_ftr : forall r, In r A_mainStmt.A_MN_FREE_RAS -> In [AFREE_PC; r] (ABase.al_U LL).
  Proof.
    intros r Hr. apply j_inU. unfold A_J2P_U. do 2 (apply in_or_app; right). apply in_or_app. left.
    apply (in_map (fun r => [AFREE_PC; r])). exact Hr.
  Qed.

  Lemma j_amp_trm : forall r, In r SpineStmtA.A_TR_MALLOC_RAS ->
    In (AMALLOC_PC :: r :: SpineStmtA.atr_unw LL (Z_to_bv 64 (usp - 128)) (Z_to_bv 64 A_mainStmt.A_MN_TR_RA)) (ABase.al_U LL).
  Proof.
    intros r Hr. apply j_inU. unfold SpineStmtA.atr_unw. destruct (_ <? _).
    - replace (bv_unsigned (Z_to_bv 64 A_mainStmt.A_MN_TR_RA)) with A_mainStmt.A_MN_TR_RA by (vm_compute; reflexivity).
      unfold A_J2P_U. do 3 (apply in_or_app; right). apply in_or_app. left.
      apply (in_map (fun r => [AMALLOC_PC; r; A_mainStmt.A_MN_TR_RA])). exact Hr.
    - unfold A_J2P_U. do 4 (apply in_or_app; right). apply in_or_app. left.
      apply (in_map (fun r => [AMALLOC_PC; r])). exact Hr.
  Qed.

  Lemma j_amp_trf :
    In (AFREE_PC :: SpineStmtA.A_TR_FREE_RA :: SpineStmtA.atr_unw LL (Z_to_bv 64 (usp - 128)) (Z_to_bv 64 A_mainStmt.A_MN_TR_RA))
       (ABase.al_U LL).
  Proof.
    apply j_inU. unfold SpineStmtA.atr_unw. destruct (_ <? _).
    - replace (bv_unsigned (Z_to_bv 64 A_mainStmt.A_MN_TR_RA)) with A_mainStmt.A_MN_TR_RA by (vm_compute; reflexivity).
      unfold A_J2P_U. do 5 (apply in_or_app; right). cbn. tauto.
    - unfold A_J2P_U. do 5 (apply in_or_app; right). cbn. tauto.
  Qed.

  Lemma j_amp_zal : In [AMALLOC_PC; A_mainStmt.A_DZ_MALLOC_RA] (ABase.al_U LL) /\ In [AMALLOC_PC] (ABase.al_U LL)
                    /\ In [AFREE_PC] (ABase.al_U LL).
  Proof. jconj; apply j_inU; unfold A_J2P_U; do 5 (apply in_or_app; right); cbn; tauto. Qed.

  Lemma j_arelro : ARep.arelro m.
  Proof.
    intros i Hi. unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi.
    apply (j_img_none en inp w V m mo J ABase.ARELRO_LO ABase.ARELRO_HI ltac:(vm_compute; reflexivity)). rewrite wa_unsigned by lia. unfold ABase.ARELRO_LO, ABase.ARELRO_HI. lia.
  Qed.

  Lemma j_arng : forall RNG, (forall b, 0 <= b < 2 ^ 64 -> RNG b 0%nat) ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (ABase.al_t LL) 4096 -> rng RNG (ABase.al_ctx LL) 65536 ->
    rng RNG (ABase.al_nodes LL) 1048576 -> rng RNG (ABase.al_store LL) 8388608 ->
    rng RNG (ABase.al_space_beg LL + K_SPACE_SIZE) K_SPACE_EXTRA ->
    rng RNG (ABase.al_fake LL) 11571200 -> rng RNG (shad (ABase.al_fake LL)) (shlen 11571200) ->
    rng RNG (ALayout.al_dtls LL) 4096 ->
    rng RNG (shad (ABase.al_space_beg LL) - 4096) (shlen K_SPACE_SIZE + 4096) ->
    AHeapP.arng LL RNG (jst LL).
  Proof.
    intros RNG H0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10.
    pose proof (j_space_rng en inp w V m mo J A_J2P_U) as (S1 & S2).
    unfold AHeapP.arng. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [exact R5|]. split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [exact R9|].
    split.
    { intros c Hc. cbv zeta. unfold get_cls, jst, ainit. cbn [a_cls]. rewrite lookup_empty.
      cbn [default aclass0 c_mapped_user c_mapped_free_array].
      unfold ARep.afreearr, ARep.aregion, K_REGION, K_FREEARR_OFF, shlen, K_NUM_CLASSES in *.
      change (Z.shiftr 0 3) with 0. change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616 in H0.
      change (2 ^ 47) with 140737488355328 in S2.
      split; [|split; [|split]].
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616. lia.
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616.
        unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616. lia.
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616.
        unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    split.
    { unfold jst, ainit. cbn [a_nres]. apply rng0; [exact H0|].
      unfold ABase.al_ptr_array, jL. cbn [ABase.al_V]. rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
        ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]).
      pose proof (j_V _ _ _ _ _ _ J 226%nat) as B. change (2 ^ 64) with 18446744073709551616 in B |- *.
      jpvar V J 226%nat P. lia. }
    split; [constructor|].
    intros c Hc. eapply rng_sub; [exact R10| |].
    - unfold ARep.aregion, shad, ASHOFF, K_REGION, K_NUM_CLASSES in *. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. change (2 ^ 32) with 4294967296. Z.div_mod_to_equations. lia.
    - unfold ARep.aregion, shad, ASHOFF, shlen, UWIN, K_REGION, K_SPACE_SIZE, K_NUM_CLASSES in *.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. change (2 ^ 32) with 4294967296.
      change (2 ^ 37) with 137438953472. Z.div_mod_to_equations. lia.
  Qed.

  Lemma j_arep : ARep.AREP AInstance.AHI LL (jst LL) jX m.
  Proof.
    pose proof A_J2P_U_len as HU.
    unfold ARep.AREP. split; [eapply j_awf; eauto|]. split; [eapply j_arep_rt; eauto|].
    split; [eapply j_ainstance; eauto|]. split; [eapply j_athread; eauto|].
    split.
    { intros c Hc. split; [eapply j_aregion_cells; eauto|]. split; [eapply j_afreearray; eauto|].
      split; [eapply j_aslots; eauto | eapply j_aslot_shadow; eauto]. }
    split; [cbn [ARep.ah_quar AInstance.AHI]; eapply j_aquar; eauto|].
    split; [cbn [ARep.ah_sec AInstance.AHI]; eapply j_asec; eauto|].
    split; [cbn [ARep.ah_depot AInstance.AHI]; exact (j_adepot en inp w V m mo J HAT A_J2P_U HU A_J2P_U_bud A_J2P_U_cnt)|].
    split; [exact j_arelro|]. split; [eapply j_arep_rt2; eauto|].
    split; [intros c Hc; eapply j_ashadow_avail; eauto | eapply j_arep_rt3; eauto].
  Qed.

  Lemma j_aheap : forall RNG, (forall b, 0 <= b < 2 ^ 64 -> RNG b 0%nat) ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (ABase.al_t LL) 4096 -> rng RNG (ABase.al_ctx LL) 65536 ->
    rng RNG (ABase.al_nodes LL) 1048576 -> rng RNG (ABase.al_store LL) 8388608 ->
    rng RNG (ABase.al_space_beg LL + K_SPACE_SIZE) K_SPACE_EXTRA ->
    rng RNG (ABase.al_fake LL) 11571200 -> rng RNG (shad (ABase.al_fake LL)) (shlen 11571200) ->
    rng RNG (ALayout.al_dtls LL) 4096 ->
    rng RNG (shad (ABase.al_space_beg LL) - 4096) (shlen K_SPACE_SIZE + 4096) ->
    AHeapP.AHEAP_P AInstance.AHI LL RNG (jst LL) [] m.
  Proof.
    intros RNG H0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10. pose proof A_J2P_U_len as HU.
    unfold AHeapP.AHEAP_P. split; [exact (j_alayout_ok en inp w V m mo J HAT A_J2P_U HU)|].
    split; [exact (j_arng RNG H0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10)|].
    split; [exists jX; split; [exact j_arep | eapply j_ablocks; eauto]|].
    cbn [ARep.ah_fake AInstance.AHI]. exact (j_afake en inp w V m mo J HAT A_J2P_U HU).
  Qed.
End JHEAP.
