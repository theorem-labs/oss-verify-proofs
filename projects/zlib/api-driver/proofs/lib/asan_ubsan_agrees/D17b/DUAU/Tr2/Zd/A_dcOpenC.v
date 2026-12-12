(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan arm 12's DCOPY, layer C, r0           ): the source opened, at the call's entry (unit-d's ZdCopyU
   front, on the ASan image): from A_copyCS.copy_call_stmtA's source premises (srep_defA at the current block map, the
   stream in a block of LB, dest apart from the stream and the source's blocks), its twin dt at S / p / gh, the cells the
   walks read (layer D's src_dcA / src_zsA / src_arrsA as A_dcKitC.srcC), and where each of its six runs lies: in a
   block of the caller's list, apart from dest's 112 bytes, above the image. NEW. *)
(*           ED.2 (                            ;                    YES to proof-only SPEED editions), SUPERSEDES the            
   ed.1 bdb1587a: PROOF-ONLY. deq_coreC (              l.2183: l.47 at 2.41 s) and deq_symC no longer inject the whole 45-field
   dcoreq tuple: each projects only the fields it uses by one f_equal of a 45-slot pattern (memory
   dcoreq-injection-projection-speed; patterns by                    , 45 slots checked), then injects the small tuple. The
   five statements are unchanged; the kernel compare (kc_X both ways, old ed.1 vs this text under a private root) holds for all
   five names. No Section, no Definition, no module alias in this text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU ZdRdiDefU ZdTwinU.   (* model only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcSrcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_dcOpenC () := KReplay.lz_vm "##bCI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[2DU2Zd6ZdDeqU4DEQsI47Corelib4Init5Logic3and!t4^!uB3:!uB&Deq4DREL!u5b8ZdHzNewU4HZ14!u782eq00!s@,7Numbers7BinNums1Z!uTn!wp0:ds_pendingK!tM?1!tMy>!tM,_outC56Stdlib6ZArith6BinInt1Z2le!tO}block_start!t3y;ds_str!t0~<ds_lookahead!||i6dcells!t~y=ds_high_water!u#i7deq_gz!y?z9!x2$atus!t-}w_si!u6{<ds_hash!t1~>ds_lit_buf!t3}9ds_gz!{M`!t-@7ds_wrap!#7M19Datatypes4pro!#9cn4Prog3blk!t@<6option00!#=Cx5cstrm!#<,x6dcoreq!#;:8or!#:tz9MIN_MATCH!t-y?ds_match_length!|^}prev!t3~!t3%!uA%!#:=}=!u@'!t8$!t2l6ZIface7arr_len!#7?}indow!#3w|prev!t+}!#6'|!#CE-buf!|{}dyn_ltree_fc!t4~!t4+dl!t4~yn_d!uB~!uB,d!uB~!~3%bl_!u@~!t21!u>{;!t2%count!};~eap!t+y8ds_dep!#8om!#=W,5!sH$!#NV;3add!w\}sym_nex!w\{L_CODES!t+zD!t+~e8B!u3'!#X]7not!z&}level!#Wl9x!#CXm>!tG&InvHash6hc_inv!{Kw:prev!sM%!vn87f_equalK!#J2@1K!#]2;1C<!u,Z4D17b4DUAU3Tr2!#RL$RepA8dsk_symA!xWyC!#=p0!#PD$!uU76eq_sym!sB<ind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).

(** the twin's fields deflateCopy reads are the model state's *)
Lemma deq_coreC : forall s t, ZdDeqU.DEQs s t ->
  ds_status t = ds_status s /\ ds_w_size t = ds_w_size s /\ ds_hash_size t = ds_hash_size s
  /\ ds_lit_bufsize t = ds_lit_bufsize s /\ ds_gzhead t = ds_gzhead s /\ ds_wrap t = ds_wrap s.
Proof.
  ltac2:(KReplay.run1z (kr_t_A_dcOpenC ()) [] "#$+vp%1p%2p'2p'3g0000S10Q10g001Vf1f0O2g002aS11g003<S12f2f1O2Q!s7$4US13!s7/5bS14g006<S15g006ZS16f2O1g008;S17O3Q14Q!sB$8YS18f3O1Q17O3pB1000!sl%:>S19g00:ZS1:!sd&<?S1;f2O!t9%Q19Q17g00=aS1<!s=+g00?DS1=f2O1!sL';!sg&@QS1>!sP%g00B5S1?!u0%!s$/!s[$!tn&CCS1@!sp%@f3O1O3!sD/DcS1A!sD%A!sD5FCS1B!sD%B!sD5GfS1C!sD%C!sD5IKS1D!sD%D!sD'!sA&JkS1E!sA%E!sA%!u1,f0Q12f4f3!u<&3f5f4!uH-Q16f5!w3&!s8'8f6!wE3!vR$:!sP%;f5!w60Q1<!s8-=!sK%!w+'!s3$>!sF'?!tL%!vz5g00LIS1FQ!s%~!s%J5Q15O2S1G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&g!s-&h!s-&i!s-&j!s-&k!s-&lg00LiS1mO2S1ng00N;S1oQ1mO1O2S1pQ!s3-q!s3/r!s3/sg00N]S1tO2S1ug00P;S1v!yU%vf6!{t&g00QVS1wQ!~g$R0S1xg00SPS1y!sJ$2!z4$xg00U6S1z!s:%S1{O2!|;+V[S1|!{G%|f7O1!{K0{!sM+X@S1}!sM%}!sM4!}L,YdS1~!s1%[<S20!{O'~Q15Q20!tO%!~#-Q!sT'\\S21!sT11!sT=^:S22!sT12!sT=_XS23!sT13!sT=a=S24!sT14!sT=bcS25!sT15!sT=dIS26!sT16!sT=eoS27!sT17!sT=gUS28!sT18!sT=i9S29!sT19!sT=j]S2:!sT1:!sT=l?S2;!sT1;!sT,!sQ0m]S2<!sQ1<!sQ'!#5n0!#5x/g00o<S2=Q17Q1B!zU$!xo%Q!y,&4Q11Q!sF&>!s?%0!s,'!sF0!vA$g010VS2>!#89'!w[&!y>&Q!yT&!s[+C!s<%>!s0&g0113S2?!s[A7g012US2@!yf&Q!y|&!sG043S2A!y'&Q!yA&!sG05QS2B!xH&Q!x^&4g0170S2C!}='17IS2Df!#:T&!tp$8hS2EQ15p-0!}p'!s2/1g019BS2Ff0!uO$;f8!sd%2S2GQ1A!s5$22!s,%1!sC%Bf8O1O6g01:aS2Hf0Q!sQ-1!s,'7O1O5O2i203InspB0120O2!tF%!xM:!y;'@!u9%@!#3w$!s?-A!s?%A!s?4!xz%1B!s?4!wy%1C!s?4!vE&D!s?'!s<%E!s<%E!s<%!tk,f!s^%uQ1vf7!#72$8!sw+w!#6l$Q1yf9O!#6{'Q1z!s5%S2IO!#6v%Q1|f9!#6q$:!#6J02I!sH'}!sH%}!sH3!|}1Q20!tP$!#6b,9!}N8!wX&!sO,1!sO<2!sO12!sO<3!sO13!sO<4!sO14!sO<5!sO15!sO<6!sO16!sO<7!sO17!sO<8!sO18!sO<9!sO19!sO<:!sO1:!sO<;!sO1;!sO,!sL/<!sL1<!sL'!|S7!|W'!#5y'9!}u%9!}|+!#5y1!s?$0!s,'!sF0!v$$!~s$!s0%1!w3&!x_&!xu'!#5t,!sV'!s0&?!sVA7Q!#5j$!sB$4!sB4A!xL&!xb'!sB/B!wn&!x+'4Q!#5[&Q2D!t{%7O3O1Q!#5Q?Q!#5L,;!#5L'JQ1A!s5$22!s,%1!sC%Bf;O1O6Q!#5G$!sL,1!s,':!#5G$!#5@Dg01<@S2KQ1uQ1!s+%FQ1sQ1tQ1Kf0!s4$!#DC'Q1Kf1!s9$q!s95p!s95n!s95lQ1m!s4,k!yq$!s4'j!s40i!s40h!s40g!s40f!s40e!s40d!s40c!s40b!s40a!s40`!s40_!s40^!s40]!s40\!s40[!s40Z!s40Y!s40X!s40W!s40V!s40U!s40T!s40S!s40R!s40Q!s40P!s40O!s40N!s40M!s40L!s40K!s40J!s40I!s40H!s40G!s405!s4'g01<]S2L!sq&2L!sl&2L!sg&2L!sb&2!tV%5f1f6O4f8O4f>O4fHO4fhO4i213y78i222sti233y80n2001121000120122123i243y76i253y79!sH&4!sH$1!s%$5i263y75i273y77!sH&6!sH'4127i283y74i292wr!sG&8!sG'6129i2:3y72i2;2gz!sG&:!sG'812;i2<3y70i2=3y73!sH&<!sH':12=i2>3y69i2?3y71!sH&>!sH'<12?i2@3y67i2A2ws!sG&@!sG'>12Ai2B3y65i2C3y68!sH&B!sH'@12Ci2D3y63i2E3y66!sH&D!sH'B12Ei2F3y61i2G3y64!sH&F!sH'D12Gi2H3y60i2I3y62!sH&H!sH'F12Ii2J3y58i2K2h!tw'J!sG'H12Ki2L3y56i2M3y5!wZ'L!sH'J12Mi2N3y54i2O3y5!wZ'N!sH'L12Oi2P3y52i2Q3y55!sH&P!sH'N12Qi2R3y50i2S3y5!w:'R!sH'P12Si2T3y48i2U3y5!w:'T!sH'R12Ui2V3y46i2W3y4!tx'V!sH'T12Wi2X3y44i2Y3y4!tx'X!sH'V12Yi2Z3y42i2[3y4!tx'Z!sH'X12[i2\3y40i2]3y43n210112\!sH'Z12]i2^3y38i2_3y41!sH&^!sH'\12_i2`3y36i2a3y39!sH&`!sH'^12ai2b3y34i2c3y37!sH&b!sH'`12ci2d3y32i2e3y35!sH&d!sH'b12ei2f3y30i2g3y3!tx'f!sH'd12gi2h3y29i2i3y3!tx'h!sH'f12ii2j3y27i2k2lb!sG&j!sG'h12ki2l3y25i2m3y28!sH&l!sH'j12mi2n3y23i2o3y26!sH&n!sH'l12oi2p3y21i2q3y24!sH&p!sH'n12qi2r3y19i2s3y22!sH&r!sH'p12si2t3y17i2u3y20!sH&t!sH'r12ui2v3y15i2w3y1!tx'v!sH't12wi2x3y13i2y3y1!tx'x!sH'v12yi2z3y11i2{3y1!tx'z!sH'x12{i2|2y9i2}3y1!tw'|!sG'z12}i2~2y7i303y1!tv'~!sG'|130i312y5i322y!tt&31!sF'~132i332y3i342y!tr&33!sF&31134i352y1i362y!tp&35!sF'3136i371yi382y!tn&37!sE'5138i391xi3:2y!tl&39!sE'713:pB0139S2MQ1v!#B'$vf:O1f1O6Q14Q1KQ!sA+O1!s2&:O1O1O3Q2K!#:@'!#:>,5f0f0i3;1pi3<1!#78%3;!tC$013;13<i3=1e!tH$=Q!#:+NQ1@f:!#Nr$:!#DT$D!s/'A!s/'B!s/'C!s/&!t/S;!t/%;!t/'!s/&A!s/'B!s/'C!s/%S2Nf0!vL&5!tE&!sC'!vB>!#=Z,5f1f0!vF7!s:7!vU'N!uOT<!uO%<!uO'!s/&A!s/'B!s/'C!s/%S2O!xu+5!un&!sL'!uOL!#@',!u]P!uq?O!uqT=!uq%=!uq'!s/&A!s/'B!s/'C!s/%S2Pf2!uq,!vA$!sU'!uqZ!#Bv,!v#d!v;?P!v;T>!v;%>!v;'!s/&A!s/'B!s/'C!s/%S2Qf3!v;,!vl$!s^'!v;h!#F3,!vI8<!vIb!v]?Q!v]T?!v]%?!v]'!s/&A!s/'B!s/'C!s/%S2Rf4!v],E!wF'?!v]z1!v]~!v]4R!v]T@!ut%@!v]'!s/&A!s/'B!s/'C!s/%f5!vZ,!wC&!sk$!#Y@+!sz&@fA!#`|0A!t8%B!s</DfB!z{%C!s</AfC!~N%D!s</BfD!#5W$E!s</CfE!#8>$FO1O3g01==S2S!tZ,F!tZ%GO!#bq0A!s?%A!s?%S2T!sB-B!sB%B!sB'U!sB-!t6$Q1C!sB'V!sB-D!sB%D!sB'W!ur,!s?$E!s?'XO2S2YO2S2ZO2S2[O2f5Q2SQ2TQ2[f2!s1$UQ2Zf1!s1$VQ2Yf0!s1$WQ2Xf3f4O!s$+i3>3E30!xo$>i3?3E14!s3$?i3@2E9!s2$@i3A2E6!s2$Ai3B2E5!s2$Bi3C2E1!s2$Cf0O1i3D1HpB213Df0O1!s0Qi3E1P!s1$Ei3F2_H!s~$Fi3G1C!s1$G!$'N$n2111000010!#Qg$000!sQ'H2DR!s2$H!sR'00!sR8Di3I1t!s1$Ii3J1s!s1$Jo").
Qed.

(** zlib 1.4: the symbol run deflateCopy copies lies inside the twin's pending_buf (the model state's dsk_symA) *)
Lemma deq_symC : forall s t, ZdDeqU.DEQs s t -> ZdRepA.dsk_symA s -> ZdRepA.dsk_symA t.
Proof.
  ltac2:(KReplay.run1z (kr_t_A_dcOpenC ()) [] "##tNp%1p%2p'2p'3g0000S10Q10g001Vf1f0O2g002aS11g003<S12f2f1O2Q!s7$4US13!s7/5bS14g006<S15g006ZS16f2O1g008;S17O3Q14Q!sB$8YS18f3O1Q17O3pB1000!sl%:>S19g00:ZS1:!sd&<?S1;f2O!t9%Q19Q17g00=aS1<!s=+g00?DS1=f2O1!sL';!sg&@QS1>!sP%g00B5S1?!u0%!s$/g01=XS1@!te%!s,$!tg%f0Q12f4f3!tM&3f5f4!s2&4Q15Q16f5!uA&!s8'8f6!uS3!t`$:!sP%;f5!uD0Q1<!s8-=!sK%!u:'!s3$>!sF'?!tL%!s$/Q1@!t=%1Q!wH$LIS1AQ!s%~!s%J5Q15O2S1B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&gg00LiS1hO2S1ig00N;S1jQ1hO1O2S1kQ!s3-l!s3/m!s3/ng00N]S1oO2S1pg00P;S1q!y7%qf7O1O3!|=%QVS1rQ!||$R0S1sg00SPS1t!sJ$2!z;$sg00U6S1u!s:%S1vO2!}{+V[S1wf7O1Q1wf8O1!{R0v!sM+X@S1x!sM%x!sM41!sM+YdS1y!s1%[<S1zf6!tT%y!y^$z!tO%!u1$!|r'!sT&\\S1{!sT1{!sT=^:S1|!sT1|!sT=_XS1}!sT1}!sT=a=S1~!sT1~!sT=bcS20!sT020!sT=dIS21!sT11!sT=eoS22!sT12!sT=gUS23!sT13!sT=i9S24!sT14!sT=j]S25!sT15!sT=l?S26!sT16!sT,!sQ0m]S27!sQ17!sQ'!#5u0!#6#-1g00o<S28!#99$FCS29!zZ%|!s,'6O1O4Q11Q!sK$Q1>!s?%z!s,'!sF08f7O1g010VS2:!s5&Q1!u&&!yC&Q!yY&!s[&g00GfS2;!sA$2:Q!s0%g0113S2<!s`?!u&$12US2=!yp&Q!z-&!sG043S2>!y5&Q!yK&!sG05QS2?!xR&Q!xh&4g0170S2@!}G'17IS2A!t3%7O3!tp$8hS2BQ15p-0!}z'!s2/1g019BS2Cf0Q2:Q1;f9!sd%2S2Dg00DcS2E!s:%|!s,%{!s,$29f9O1O6g01:aS2Ff0Q2DQ!sQ'{!s,'8O1O5O2i203InspB0120O2!tK%!x\9@f7O1f!#4`$pQ1qf8O1Q1q!t<$!z<%r!#5=$Q1tf:O!#5L'Q1u!s5%S2GO!#5G%Q1wf:O1Q1wf;!#4s02G!sH'x!sH%x!sH3!{N1Q1z!tP$!#53,:!{w8!ur&!sO,{!sO<|!sO1|!sO<}!sO1}!sO<~!sO1~!sO;20!sO020!sO<1!sO11!sO<2!sO12!sO<3!sO13!sO<4!sO14!sO<5!sO15!sO<6!sO16!sO,!sL/7!sL17!sL'!zm7!zq%!#3}&29!yb%|!s,'9!#4E3!s?$z!s,'!sF08!s<$!#4@$!sF$!tn&!x_&!xu'!sV'2;!sV'!s0'<!sV@17Q!#41$!sB$~!sB4>!xL&!xb'!sB/?!wn&!x+'4Q!#3z&Q2A!sw%7O3O1Q!#3p?Q!#3k,<O!#3k&HQ2E!s5%|!s,%{!s,$29f<O1O6Q!#3a$!sL,{!s,';!#3a$!#3ZDg01<@S2IQ1pQ1C!s+$AQ1nQ1oQ1Cf0!s4$!#Bl'Q1Cf1!s9$l!s95k!s95i!s95gQ1h!s4,f!yq$!s4'e!s40d!s40c!s40b!s40a!s40`!s40_!s40^!s40]!s40\!s40[!s40Z!s40Y!s40X!s40W!s40V!s40U!s40T!s40S!s40R!s40Q!s40P!s40O!s40N!s40M!s40L!s40K!s40J!s40I!s40H!s40G!s40F!s40E!s40D!s40C!s40B!s405!s4'g01<]S2J!sG&2!te%5f0fhO4fjO4i213y81i223y83i232pbn2001121000120122123i243y79i253y82!sH&4!sH'1125i263y77i273y80!sH&6!sH'4127i283y75i293y78!sH&8!sH'6129i2:3y73i2;3y76!sH&:!sH$112812;i2<3y71i2=3y74!sH&<!sH':12=i2>3y69i2?3y7!tx'>!sH'<12?i2@3y67i2A3y7!tx'@!sH'>12Ai2B3y65i2C3y6!tx'B!sH'@12Ci2D3y63i2E3y6!tx'D!sH'B12Ei2F3y61i2G3y6!tx'F!sH'D12Gi2H3y59i2I3y6!tx'H!sH'F12Ii2J3y57i2K3y6!tx'J!sH'H12Ki2L3y55i2M3y5!tx'L!sH'J12Mi2N3y53i2O3y5!tx'N!sH'L12Oi2P3y51i2Q3y5!tx'P!sH'N12Qi2R3y49i2S3y5!tx'R!sH'P12Si2T3y47i2U3y5!tx'T!sH'R12Ui2V3y45i2W3y4!tx'V!sH'T12Wi2X3y43i2Y3y4!tx'X!sH'V12Yi2Z3y41i2[3y4!tx'Z!sH'X12[i2\3y39i2]3y42n210112\!sH'Z12]i2^3y37i2_3y40!sH&^!sH'\12_i2`3y35i2a3y38!sH&`!sH'^12ai2b3y33i2c3y36!sH&b!sH'`12ci2d3y31i2e3y34!sH&d!sH'b12ei2f3y29i2g3y3!tx'f!sH'd12gi2h3y28i2i3y3!tx'h!sH'f12ii2j3y27i2k2lb!sG&j!sG'h12ki2l3y25i2m2sn!sG&l!sG'j12mi2n3y23i2o3y2!u@'n!sH'l12oi2p3y21i2q3y2!u@'p!sH'n12qi2r3y19i2s3y2!u@'r!sH'p12si2t3y17i2u3y2!u@'t!sH'r12ui2v3y15i2w3y1!w:'v!sH't12wi2x3y13i2y3y1!tx'x!sH'v12yi2z3y11i2{3y1!tx'z!sH'x12{i2|2y9i2}3y1!tw'|!sG'z12}i2~2y7i303y1!tv'~!sG'|130i312y5i322y!tt&31!sF'~132i332y3i342y!tr&33!sF&31134i352y1i362y!tp&35!sF'3136i371yi382y!tn&37!sE'5138i391xi3:2y!tl&39!sE'713:pB0139S2KQ1q!#A_$qf;O1f1O6Q14Q1CQ!sA+O1!s2&;O1O1O3Q2I!#9J'!#9H,5f0f0i3;1pi3<1z!}%%3;!tC$013;13<i3=1e!tH$=Q!#9`3g01?2S2Lf;O1Q2;!t<$4Q2<!s/'!sV3Q2L!#Bo$;f<!sQ'!s/$S2Mf0!u=&5!sg&!sC'!u3>!#;U,5f1f0!u73<13<!uK7!uF'M!tq9=!tq%=!tq'!s/$S2N!w0+5!u8&!sL'!tqM1!tqSN!tq9>!tK%>!tq'!s/$f2!tn,!u<&!sP$!#K\'!s_'Lf?!s</;f?!su%@!s</<f@!wK%AO1O3g01@\S2O!sA&A!sA%BO1f0O4!sY,B!sY1A8S2P!sA&CO1!u6$!#ii%f0O2Q19!#K;%C!so$2Q2LfCO1O2!#HZ$3<Q!t@&;!t$%!sO%2!t@,!s7$!sE&O3Q!t;&;fD!t;1Q2<fE!#L?$9Q2:f0!s7,2LfD!t@7!tW$!sD&f4!t@,!s7$!tv'!t@+LfE!t@5F!t@,Q2;fF!v:%!s<$f0!t@,f>!t5'0O6i3>1HpB213>!v6,6!s7'!w8'!s7&i3?3E31!sm$?i3@3E30!s3$@i3A2E!t-%Af0O1!sV%!s07i3B1P!s1$BQ1@f:O1ei3C2_H!sc$Ci3D1C!s1$D!#rr$n21110!s#$!#Dt$000i3E2SY!sL$E!s]'F2DR!s2$F!s^'00!s^3!sF$>i3G1t!s1$Gi3H1s!s1$Ho").
Qed.

Lemma deq_blksC : forall s t, ZdDeqU.DEQs s t -> LibRepA.def_blksA t = LibRepA.def_blksA s.
Proof.
  intros s t DQ. pose proof (ZdTwinU.DEQs_def_blks s t DQ) as E.
  unfold LibInvD.def_blks, LibInvD.oblk in E. unfold LibRepA.def_blksA, LibRepA.oblkA. exact E.
Qed.

(** a range inside a block the map names, apart pointwise from [pd, pd + 112), is apart from it *)
Lemma apart_ptwC : forall a n pd, 0 < n -> (forall x, pd <= x < pd + 112 -> ~ (a <= x < a + n)) ->
  pd + 112 <= a \/ a + n <= pd.
Proof.
  intros a n pd N H. destruct (Z_le_gt_dec (pd + 112) a) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec (a + n) pd) as [L2|L2]; [right; exact L2|]. exfalso. apply (H (Z.max a pd)); lia.
Qed.

Theorem src_openC : forall (LB LBL : list ablk3) (bl : list (N * (aptrA * Z))) (m : mem) (HA : Z -> option Z) pv z ds pd,
  ZdRepA.srep_defA m (LibRepA.bmapA bl LBL) HA pv z ds ->
  (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
  (forall a, pd <= a < pd + 112 ->
     ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA bl LBL) (LibRepA.def_blksA ds) a) ->
  exists dt S p gh (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z0 z1 wsrc psrc hsrc bsrc : list byte),
    ZdDeqU.DEQs ds dt
    /\ ZdRepA.srep_defA_at_hz ZA0 ZF0 32 m (LibRepA.bmapA bl LBL) HA pv z dt S p gh
    /\ ZdRepA.dsk_ranges4A ds /\ ZdRepA.dsk_legalA ds /\ ZdRepA.dsk_symA ds /\ ZdRdiDefU.dsk_rdi ds z
    /\ srcC m pv S (dc_src dt p S (ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) z0 z1 (ds_w_size dt) (ds_hash_size dt)
         (ds_lit_bufsize dt) wsrc psrc hsrc bsrc
    /\ Forall (fun iv => (exists k, In k (LB ++ LBL) /\ ab3_addr k <= fst iv /\ fst iv + snd iv <= ab3_addr k + ab3_size k)
                         /\ (pd + 112 <= fst iv \/ fst iv + snd iv <= pd) /\ AddrAU.img_hi <= fst iv)
         (srcC_ivls pv S (dc_src dt p S (ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) (ds_w_size dt) (ds_hash_size dt)
            (ds_lit_bufsize dt))
    /\ ds_status dt = ds_status ds /\ ds_w_size dt = ds_w_size ds /\ ds_hash_size dt = ds_hash_size ds
    /\ ds_lit_bufsize dt = ds_lit_bufsize ds.
Proof.
  intros LB LBL bl m HA pv z ds pd SR (bv & IBV & BV1 & BV2) PDX.
  unfold ZdRepA.srep_defA, ZdRepA.srep_defA_hz in SR.
  change (ZRepA.hka_hdr ZRepA.HKA_FA) with 32 in SR.
  destruct SR as (dt & DQ & (S & p & gh & SAt) & R4 & LG & SY & RD).
  destruct (deq_coreC ds dt DQ) as (Est & Ews & Ehs & Elb & _ & _).
  pose proof (deq_blksC ds dt DQ) as EBK.
  pose proof SAt as (ZS & PS & S0 & S8 & SH & GZ & SC & ARR & TL & RG & DSZ & DB & WA & PA & HA' & PB & BLK & WR & AP & INV
                     & SHA).
  destruct (src_dcA m _ HA pv z dt S p gh SAt) as (b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & b13 & b14 & b15 & SDC).
  pose proof WR as (_ & _ & _ & _ & _ & WPV). rewrite PS in WPV.
  pose proof INV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & _ & _ & _ & WIH & _ & _ & _ & PIH & _ & _ & _ & HIH
                     & _ & _ & _ & BIH & _ & _ & VIH & _).
  rewrite PS in VIH.
  destruct (src_zsA m pv S z ZS WPV VIH) as (z0 & z1 & ZV).
  destruct (src_arrsA m _ HA pv z dt S p gh SAt) as (wsrc & psrc & hsrc & bsrc & WS & PSS & HS & BS).
  exists dt, S, p, gh, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, z0, z1, wsrc, psrc, hsrc, bsrc.
  split; [exact DQ|]. split; [exact SAt|]. split; [exact R4|]. split; [exact LG|]. split; [exact SY|].
  split; [exact RD|].
  split; [apply srcC_intro; cbn [c_win c_prv c_hd c_pb dc_src]; assumption|].
  split; [| repeat split; assumption].
  (* the six runs *)
  unfold ZdRepA.dsizesA in DSZ.
  destruct DSZ as (DZ1 & DZ2 & DZ3 & DZ4 & DZ5 & DZ6 & DZ7 & DZ8 & DZ9 & DZ10 & DZ11 & DZ12 & DZ13 & DZ14).
  assert (WS2 : 0 < 2 ^ ds_w_bits dt) by (apply Z.pow_pos_nonneg; lia).
  assert (HS2 : 0 < 2 ^ ds_hash_bits dt) by (apply Z.pow_pos_nonneg; lia).
  assert (LB2 : 0 < 2 ^ (ds_hash_bits dt - 1)) by (apply Z.pow_pos_nonneg; lia).
  destruct BLK as (GS & GW & GP & GH & GB & _).
  (* a grant of the source's map: its block, its run apart from dest *)
  assert (GR : forall b P n, In b (LibRepA.def_blksA ds) -> ZRepA.grant_atA 32 (LibRepA.bmapA bl LBL) b P n -> 0 < n ->
            (exists k, In k (LB ++ LBL) /\ ab3_addr k <= P /\ P + n <= ab3_addr k + ab3_size k)
            /\ (pd + 112 <= P \/ P + n <= pd)).
  { intros b P n IB ([[pb Ab] nb] & Lb & EP & EN) N0. cbn [fst snd] in EP, EN.
    split; [exists (pb, Ab, nb); split; [apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ Lb)|
                                      unfold ab3_addr, ab3_size; cbn [fst snd]; lia]|].
    apply apart_ptwC; [exact N0|]. intros x Hx Rx. apply (proj2 (PDX x Hx)).
    exists b, (pb, Ab, nb). split; [exact IB|]. split; [exact Lb| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
  pose proof (ZdRepLawsA.in_def_blks dt) as (IS & IW & IP & IH & IB).
  rewrite EBK in IS, IW, IP, IH, IB.
  unfold srcC_ivls. cbn [c_win c_prv c_hd c_pb dc_src].
  apply Forall_cons; [cbn [fst snd]|].
  { destruct (GR _ S ZdRepA.DS_SIZE_A IS GS ltac:(unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE; lia)) as (K & AP').
    unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in K, AP'. split; [exact K|]. split; [exact AP'| lia]. }
  apply Forall_cons; [cbn [fst snd]|].
  { split; [exists bv; split; [apply in_or_app; left; exact IBV| lia]|].
    split; [| lia]. apply apart_ptwC; [lia|]. intros x Hx Rx. apply (proj1 (PDX x Hx)). unfold LibRepA.fp_strmA. lia. }
  apply Forall_cons; [cbn [fst snd]|].
  { destruct GW as (bw & Ebw & Gw).
    destruct (GR bw _ _ (IW bw Ebw) Gw ltac:(lia)) as (K & AP').
    rewrite DZ10 in K, AP'. split; [exact K|]. split; [exact AP'| lia]. }
  apply Forall_cons; [cbn [fst snd]|].
  { destruct GP as (bp & Ebp & Gp).
    destruct (GR bp _ _ (IP bp Ebp) Gp ltac:(lia)) as (K & AP').
    rewrite DZ11 in K, AP'. split; [exact K|]. split; [exact AP'| lia]. }
  apply Forall_cons; [cbn [fst snd]|].
  { destruct GH as (bh & Ebh & Gh).
    destruct (GR bh _ _ (IH bh Ebh) Gh ltac:(lia)) as (K & AP').
    rewrite DZ12 in K, AP'. split; [exact K|]. split; [exact AP'| lia]. }
  apply Forall_cons; [cbn [fst snd]| apply Forall_nil].
  { destruct GB as (bb & Ebb & Gb).
    destruct (GR bb _ _ (IB bb Ebb) Gb ltac:(lia)) as (K & AP').
    rewrite DZ13 in K, AP'. split; [exact K|]. split; [exact AP'| lia]. }
Qed.
