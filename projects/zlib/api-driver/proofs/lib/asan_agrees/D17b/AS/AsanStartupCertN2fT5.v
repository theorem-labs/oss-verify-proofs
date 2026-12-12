(* SPDX-License-Identifier: MIT *)
(* Part 5 of 5 of the target-limit twin (LIMIT_T, XNS, the empty extra / block tables) of AsanStartupCertN2f's run on the ASan image for CONFIG_RSEQ = false (stage 2, startup2_plan),
   checked in the kernel piece by piece: every piece state is a plain Definition and every piece lemma is about the
   piece's own constant, so each piece is computed once; the pieces are joined by StartupHSMach.cut_step /
   check_split_*, AsanStartupCertNCm.split_both_c and StartupHSRunCut.rcut_prun_step. A state that the next part
   needs is read back once into a literal, with its equation. The literal table of StartupHSTab2_4.HST2L is forced once. The last part joins the paths: n2certT_f is the target-limit check statement with the computed shape n2sh_f. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan AsanPlanImages AsanNodesWJoin StartupPlan2Asan AsanHoleStates AsanHSChains AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartup StartupHSMach StartupHSTab2_4 StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartupCertN2fT1 AsanStartupCertN2fT2 AsanStartupCertN2fT3 AsanStartupCertN2fT4.
Import ListNotations. Import AX2. Import AP. Import AHS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_AsanStartupCertN2fT5 () := KReplay.lz_vm "#63HC47Corelib4Init5Logic8eq_transI;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b2AS8AsanPlan2AP4cres00C!sti5checkC:!ss\>!ss'Images5ASEGS!tk^?StartupHSTab2_45HST2L4IT2L!uij4ASANK!wq19Datatypes3nat02!sEA1!vN^:AsanLimitT7LIMIT_T!wDcNodesWJoin3XNS!st^;Asan!wF&3XE0!sqlB!zm_<AsanHSChains3AHC3HS!wg=4bool02!t>^=!z@+Mach3HSM5BFUEL!tA<6option02!~@j7loopctx0!wG_D!wG-CertN2fT16n2sa_1!s}vq!s}yst_2!s}s5n2q_2K!#74n1!z,^B!tr3Cm3NCM5lf_sh!urr37n2q_363!vrs4n2e2!xny3!xnx!uxx3!uxy4!uxx4!uxw4!uxy5!uxx5!uxw5!uxy6!uxx6!uxw6!uxy8!uxx8!uxw8!uxy9!uxx9!uxw!s{t7!ux$1!#AHvq!s}v5n2e!s|u!u{&3!u{y!#<Wve!s|u!u{&5!u{y!#9`ve!s|u!u{&9!u{y!#3ove1!~rz2!#ENvq!s}v5n2e!s|u!u{&!{uy2!{ux2!{uz28!u{y!#?`ve!s|u!u{%3!#U4w!s}v5n2e!s|u!u{&!#;ix3!#;iw3!#;iy3!~ry3!~rx3!~rz37!u{y7!u{x7!u{y4!#G]x4!#G]w4!#G]y4!~ry4!~rx4!~rz46!u{y!#WEve!s|u!u{&!#G]x4!#G]w4!#G]y5!#>fx5!#>fw5!#>fy54!u{y!#f0ve!s|u!u{&!#;ix5!#;iw5!#;iy5!~ry5!~rx5!~rz6!~ry6!~rx6!~rz6!#>fx6!#>fw6!#>fy6!#JZx6!#JZw6!#JZy6!#5ox6!#5ow6!#5oy6!#5ox6!#5ow6!#5oy7!#5ox7!#5ow7!#5oy7!#5ox7!#5ow7!#5oy7!#5ox7!#5ow7!#5oy7!#5ox7!#5ow7!#5oy7!#5ox7!#5ow7!#5oy8!#5ox8!#5ow8!#5oy8!#5ox8!#5ow8!#5oy8!#5ox8!#5ow8!#5oy8!#5ox8!#5ow8!#5oy8!#5ox8!#5ow8!#5oy9!#5ox9!#5ow9!#5oy9!#5ox9!#5ow9!#5oy9!#5ox9!#5ow9!#5oy9!#5ox9!#5ow9!#5oy9!#5ox9!#5ow!s|u8!u{$10!#3svq!s~w6n2e!s}v!u~'3!u~z3!u~y3!u~{5!u~z5!u~y5!u~{7!u~z7!u~y7!u~{9!u~z9!u~y!#5~z1!#5~y1!#5~x1!#5~z1!#5~y!$Rewe!s}v!u~'!#5~y!$Rhwe!s}v!u~'!#5~y1!#5~x1!#5~z1!#5~y!$Ukwe!s}v!u~&20!u~y2!$A've!s}v!u~'!#8~y2!#8~x2!#8~z2!#8~y2!#8~x2!#8~z2!#8~y!$[qwe!s}v!u~'!#8~y2!#8~x2!#8~z2!#8~y2!#8~x2!#8~z3!#5~y!$^wwe!s}v!u~'!#5~y!$^zwe!s}v!u~'!#5~y!$^}we!s}v!u~'!#5~y!$_$we!s}v!u~'!#5~y3!#5~x3!#5~z4!#5~y4!#5~x4!#5~z4!#5~y!$b-we!s}v!u~'!#5~y4!#5~x4!#5~z4!#5~y4!#5~x4!#5~z4!#5~y!$e4we!s}v!u~&5!#5~y!$e7we!s}v!u~'!#5~y5!#5~x5!#5~z5!#5~y5!#5~x5!#5~z5!#5~y!$h=we!s}v!u~'!#5~y!$h@we!s}v!u~&6!#5~y!$hCwe!s}v!u~'!#5~y!$hFwe!s}v!u~'!#5~y!$hIwe!s}v!u~'!#5~y!$hLwe!s}v!u~'!#5~y!$hOwe!s}v!u~&7!#5~y!$hRwe!s}v!u~'!#5~y!$hUwe!s}v!u~'!#5~y!$hXwe!s}v!u~'!#5~y!$h[we!s}v!u~'!#5~y!$h^we!s}v!u~&8!#5~y!$hawe!s}v!u~'!#5~y!$hdwe!s}v!u~'!#5~y!$hgwe!s}v!u~'!#5~y!$hjwe!s}v!u~'!#5~y!$hmwe!s}v!u~&9!#5~y!$hpwe!s}v!u~'!#5~y!$hswe!s}v!u~'!#5~y!$hvwe!s}v!u~'!#5~y!$hywe!s}v!u~'!#5~y!$h|we1!$g~z2!$g~y2!$g~x2!$g~z2!$g~y2!$g~x2!$g~z2!$g~y2!$g~x2!$g~z2!$g~y2!$g~x2!$g~z2!$g~y2!$g~x2!$g~z2!$g~y2!$g~x2!$g~z2!$g~y2!$g~x2!$g~z2!$g~y2!$g~x2!$g~z2!$g~y2!$g~x2!$g~z2!$g~y2!$g~x2!$g~z2!$d~y2!$d~x2!$d~z2!$d~y2!$d~x2!$d~z2!$d~y2!$d~x!s}yxs!&k+wxq!s}ye!s}t2!x{'!#6|r2!x{&!s~t!x{%7!u~{9!u~z9!u~y9!u~z!$e|s!u~&!s~u!u~$3!{~{!$e|s!u~'3!u~y3!u~{5!u~z5!u~y5!u~{!#5~y3!#5~x3!#5~z3!#5~y3!#5~x3!#5~z4!#5~y4!#5~x4!#5~z4!#5~y4!#5~x4!#5~z4!#5~y4!#5~x4!#5~z4!#5~y4!#5~x4!#5~z4!#5~y4!#5~x4!#5~z5!#5~y5!#5~x5!#5~z5!#5~y5!#5~x5!#5~z5!#5~y5!#5~x5!#5~z5!#5~y5!#5~x5!#5~z5!#5~y5!#5~x5!#5~z6!#5~y6!#5~x6!#5~z6!#5~y6!#5~x6!#5~z6!#5~y6!#5~x6!#5~z6!#5~y6!#5~x6!#5~z6!#5~y6!#5~x6!#5~z7!#5~y7!#5~x7!#5~z7!#5~y7!#5~x7!#5~z7!#5~y7!#5~x7!#5~z7!#5~y7!#5~x7!#5~z7!#5~y7!#5~x7!#5~z8!#5~y8!#5~x8!#5~z8!#5~y8!#5~x8!#5~z8!#5~y8!#5~x8!#5~z8!#5~y8!#5~x8!#5~z88!u~z8!u~y8!u~{!#8~y8!#8~x8!#8~z90!u~y!s~u!u~$!s}u!u~'!#;~y9!#;~x9!#;~z92!u~z2!u~y2!u~{!#>~y9!#>~x9!#>~z94!u~z4!u~y4!u~{!#A~y9!#A~x9!#A~z96!u~z6!u~y6!u~{!#D~y9!#D~x9!#D~z9!#D~y9!#D~x9!#D~z9!#D~y9!#D~x9!#D~y30!#D~x!s~v6n2e!s}v!u~'!#D~x!s~v!u~%!#D~y30!#D~x!s~v!u~%!#D~y30!#D~x!s~v!u~%!#D~y30!#D~x!s~v!u~%!#D~y30!#D~x!s~v!u~%!#D~y30!#D~x!s~v!u~%!#D~y30!#D~x!s~v!u~%!#D~y30!#D~x!s~v!u~%!#D~y30!#D~x!s~v!u~%!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z2!#D~y2!#D~x2!#D~z2!#D~y2!#D~x2!#D~z2!#D~y2!#D~x2!#D~z2!#D~y2!#D~x2!#D~z2!#D~y2!#D~x2!#D~z2!#D~y2!#D~x!s}xxs_!}|wxq!s}ye!s}t3!x{'!#E|r!,45%!s~u!x{%6!u~{7!u~z7!u~y7!u~{8!u~z8!u~y8!u~{9!u~z9!u~y9!u~z30!u~y!s~u!u~$!s}u!u~'1!u~z1!u~y1!u~{2!u~z2!u~y!#;~z!%R|s!u~'3!u~y3!u~{4!u~z4!u~y4!u~{5!u~z5!u~y5!u~{!#D~y3!#D~x3!#D~z3!#D~y3!#D~x3!#D~z3!#D~y3!#D~x3!#D~z3!#D~y3!#D~x3!#D~z4!#D~y4!#D~x4!#D~z4!#D~y4!#D~x4!#D~z4!#D~y4!#D~x4!#D~z4!#D~y4!#D~x4!#D~z4!#D~y4!#D~x4!#D~z4!#D~y4!#D~x4!#D~z4!#D~y4!#D~x4!#D~z4!#D~y4!#D~x4!#D~z4!#D~y4!#D~x4!#D~z4!#D~y4!#D~x4!#D~z5!#D~y5!#D~x5!#D~z5!#D~y5!#D~x5!#D~z5!#D~y5!#D~x5!#D~z5!#D~y5!#D~x5!#D~z5!#D~y5!#D~x5!#D~z5!#D~y5!#D~x5!#D~z5!#D~y5!#D~x5!#D~z5!#D~y5!#D~x5!#D~z5!#D~y5!#D~x5!#D~z5!#D~y5!#D~x5!#D~z6!#D~y6!#D~x6!#D~z6!#D~y6!#D~x6!#D~z6!#D~y6!#D~x6!#D~z6!#C~x!s}u5n2lf!x|s16n2sb!-R{x!s}yxs!-L5t!$Ew$!s}s5!{w$7!&jrxe_!#Jwz6!#Jwy6!#Jwx6!#Jwz6!#Jwy6!#Jwx6!#Jwz6!#Jwy6!#Jwx6!#Jwz6!#Jwy6!#Jwx6!#Jwz6!#Jwy6!#Jwx6!#Jwz7!#Gwy7!#Gwx7!#Gwz7!#Gwy7!#Gwx7!#Gwz7!#Gwy7!#Gwx7!#Gwz7!#;~y7!#;~x7!#;~z7!#8~y7!#8~x7!#8~z8!~~z8!~~y8!~~{8!#G~y8!#G~x8!#G~z8!{~z8!{~y8!{~{9!#>~y9!#>~x9!#>~z9!#wwy9!#Zwx9!#S~z9!#M~y9!#M~x9!#M~z9!#kwy9!#kwx9!#kwy40!#D~x!s~v6n2e!s}v!u~'!#D~x!s~v!u~%!#D~y40!#S~x!s~v!u~%!#S~y41!#D~x!s~v!u~$1!#D~y41!#D~x!s~v!u~%!#D~y41!#D~x!s~v!u~%!#D~y41!#;~x!s~v!u~%!#;~z2!~~z2!~~y2!~~{2!#G~x!s~v!u~%!#G~y42!#>~y2!#>~x2!#>~z!%<wy4!%<wx4!%<wz4!%9wy4!%9wx4!%9wz4!%6wy4!%6wx4!%6wz4!%3wy4!%3wx4!%3wz4!%0wy4!%0wx4!%0wz4!%,wy4!%,wx4!%,wz4!%&wy4!%&wx4!%&wz4!%#wy4!%#wx4!%#wz4!$|wy4!$|wx4!$|wz4!$ywy4!$ywx4!$ywz4!$vwy4!$vwx4!$vwz4!$swy4!$swx4!$swz4!$pwy4!$pwx4!$pwz4!$mwy4!$mwx4!$mwz4!$jwy4!$jwx4!$jwz4!$gwy4!$gwx4!$gwz4!$dwy4!$dwx4!$dwz4!$awy4!$awx4!$awz46!#5~y!$_wx!s}v!u~'!#5~y!$U~x4!$U~z4!$R~y4!$R~x4!$R~z46!#5~y6!#5~x6!#5~z!$O~y4!$O~x4!$O~z47!#5~y7!#5~x7!#5~z!$O~y4!$O~x4!$O~z4!$O~y4!$O~x4!$O~z47!#5~y7!#5~x7!#5~z!$R~y4!$R~x4!$R~z48!#5~y8!#5~x8!#5~z8!#5~y8!#5~x8!#5~z!$U~y4!$U~x4!$U~z48!#5~y8!#5~x8!#5~z9!#5~y9!#5~x9!#5~z!$X~y4!$X~x4!$X~z49!#5~y9!#5~x9!#5~z9!#5~y9!#5~x9!#5~z!$[~y4!$[~x4!$[~z50!#5~x!s~v6n2e!s}v!u~'!#5~x!s~v!u~%!#5~y5!$^~y5!$^~x5!$^~z50!#5~x!s~v!u~%!s}wxs_!$Z|vxq!s}ye!s}t4!x{'!#6|r4!x{&!s~t!x{%9!u~z!$b|s!u~&!s~u!u~$!s}u!u~'3!u~z3!u~y3!u~{5!u~z5!u~y5!u~{7!u~z7!u~y7!u~{!#5~y1!#5~x1!#5~z2!#5~y2!#5~x2!#5~z2!#5~y2!#5~x2!#5~z2!#5~y2!#5~x2!#5~z2!#5~y2!#5~x2!#5~z2!#5~y2!#5~x2!#5~z3!#5~y3!#5~x3!#5~z3!#5~y3!#5~x3!#5~z3!#5~y3!#5~x3!#5~z3!#5~y3!#5~x3!#5~z3!#5~y3!#5~x3!#5~z4!#5~y4!#5~x4!#5~z4!#5~y4!#5~x4!#5~z4!#5~y4!#5~x4!#5~z4!#5~y4!#5~x4!#5~z4!#5~y4!#5~x4!#5~z5!#5~y5!#5~x5!#5~z5!#5~y5!#5~x5!#5~z5!#5~y5!#5~x5!#5~z5!#5~y5!#5~x5!#5~z5!#5~y5!#5~x5!#5~z6!#5~y6!#5~x6!#5~z6!#5~y6!#5~x6!#5~z6!#5~y6!#5~x6!#5~z6!#5~y6!#5~x6!#5~z6!#5~y6!#5~x6!#5~z7!#5~y7!#5~x7!#5~z7!#5~y7!#5~x7!#5~z7!#5~y7!#5~x7!#5~z7!#5~y7!#5~x7!#5~z7!#5~y7!#5~x7!#5~z8!#5~y8!#5~x8!#5~z8!#5~y8!#5~x8!#5~z8!#5~y8!#5~x8!#5~z8!#5~y8!#5~x8!#5~z8!#5~y8!#5~x8!#5~z9!#5~y9!#5~x9!#5~z9!#5~y9!#5~x9!#5~z9!#5~y9!#5~x9!#5~z9!#5~y9!#5~x9!#5~z9!#5~y9!#5~x9!#5~y60!#5~x!s~v6n2e!s}v!u~'!#5~x!s~v!u~%!#5~y6!,0rs!u~'4!u~y!$a~y60!#8~x!s~v!u~%!#8~y60!#8~x!s~v!u~%!#8~y6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!$g~y6!$g~x6!$g~z6!+Cus!u~&!s~u!u~$!s}u!u~'!#8~y!$j~x!s}yxs_!#4|vxq!s}ye!s}t5!x{'!'Ayr!'yx$!s~v!x{%2!u~{3!u~z3!u~y3!u~{4!u~z4!u~y4!u~{5!u~z5!u~y!~~|6!u~z6!u~y6!u~{7!u~z7!u~y7!u~{8!u~z8!u~y8!u~{9!u~z9!u~y9!u~z!+Frs!u~&!s~u!u~$!s}u!u~'1!u~z1!u~y1!u~{!#D~y6!#D~x6!#D~z6!#D~y6!#D~x6!#D~z6!#D~y6!#D~x6!#D~z6!#D~y6!#D~x6!#D~z6!#D~y6!#D~x6!#D~z6!#D~y6!#D~x6!#D~z6!#D~y6!#D~x6!#D~z6!#D~y6!#D~x6!#D~z7!#D~y7!#D~x7!#D~z7!#D~y7!#D~x7!#D~z7!#D~y7!#D~x7!#D~z7!#D~y7!#D~x7!#D~z7!#D~y7!#D~x7!#D~z7!#D~y7!#D~x7!#D~z7!#D~y7!#D~x7!#D~z7!#D~y7!#D~x7!#D~z7!#D~y7!#D~x7!#D~z7!#D~y7!#D~x7!#D~z8!#D~y8!#D~x8!#D~z8!#D~y8!#D~x8!#D~z8!#D~y8!#D~x8!#D~z8!#D~y8!#D~x8!#D~z8!#D~y8!#D~x8!#D~z8!#D~y8!#D~x8!#D~z8!#D~y8!#D~x8!#D~z8!#D~y8!#D~x8!#D~z8!#D~y8!#D~x8!#D~z8!#D~y8!#D~x8!#D~z9!#D~y9!#D~x9!#D~z9!#D~y9!#D~x9!#D~z9!#D~y9!#D~x9!#D~z9!#D~y9!#D~x9!#D~z9!#D~y9!#D~x9!#D~z9!#D~y9!#D~x9!#D~z9!#D~y9!#D~x9!#D~z9!#D~y9!#D~x9!#D~z9!#D~y9!#D~x9!#D~z9!#D~y9!#D~x9!#D~y70!#D~x!s~v6n2e!s}v!u~'!#D~x!s~v!u~%!#D~y70!#D~x!s~v!u~%!#D~y70!#D~x!s~v!u~%!#D~y70!#D~x!s~v!u~%!#D~y70!#D~x!s~v!u~%!#D~y70!#D~x!s~v!u~%!#D~y70!#D~x!s~v!u~%!#D~y70!#D~x!s~v!u~%!#D~y70!#D~x!s~v!u~%!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z1!#D~y1!#D~x1!#D~z2!#D~y2!#D~x2!#D~z2!#D~y2!#D~x2!#D~z2!#D~y2!#D~x2!#D~z2!#D~y2!#D~x2!#D~z2!#D~y2!#D~x2!#D~z2!#C~x!s}u5n2lf2".
Open Scope Z_scope.

Local Notation HZ := StartupHSMach.HSM.HZ.
Local Notation ITv := StartupHSTab2_4.HST2L.IT2L.
Local Notation HSr := (AHC.HS2 false).
(* chk's step budget (AsanHoleStates.chk's bfuel, a nat count, not an address), StartupHSMach's named constant *)
Local Notation BF := StartupHSMach.HSM.BFUEL.
Local Notation CK F cs p := (check ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF F None cs p).

Definition n2wt : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTab2_4.HST2L.IT2L.
Lemma hz2 : HSr HZ = None.
Proof. vm_cast_no_check (@eq_refl (option acs) None). Qed.

Definition n2bc_652 := StartupHSRunCut.RCUT.rcut_bc OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xs_5.
Local Strategy expand [n2bc_652].
Definition n2kx_652 := StartupHSRunCut.RCUT.rcut_kx OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xs_5.
Local Strategy expand [n2kx_652].
Definition n2l_652_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 (StartupHSRunCut.RCUT.rcut_start OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xs_5).
Local Strategy expand [n2l_652_1].
Lemma n2w652_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_1.
Local Strategy expand [n2l_652_2].
Lemma n2w652_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_2.
Local Strategy expand [n2l_652_3].
Lemma n2w652_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_3.
Local Strategy expand [n2l_652_4].
Lemma n2w652_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_4.
Local Strategy expand [n2l_652_5].
Lemma n2w652_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_5.
Local Strategy expand [n2l_652_6].
Lemma n2w652_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_6.
Local Strategy expand [n2l_652_7].
Lemma n2w652_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_8 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_7.
Local Strategy expand [n2l_652_8].
Lemma n2w652_8 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_9 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_8.
Local Strategy expand [n2l_652_9].
Lemma n2w652_9 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_10 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_9.
Local Strategy expand [n2l_652_10].
Lemma n2w652_10 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_11 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_10.
Local Strategy expand [n2l_652_11].
Lemma n2w652_11 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_12 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_11.
Local Strategy expand [n2l_652_12].
Lemma n2w652_12 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_13 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_12.
Local Strategy expand [n2l_652_13].
Lemma n2w652_13 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_14 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_13.
Local Strategy expand [n2l_652_14].
Lemma n2w652_14 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_15 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_14.
Local Strategy expand [n2l_652_15].
Lemma n2w652_15 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_16 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_15.
Local Strategy expand [n2l_652_16].
Lemma n2w652_16 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_17 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_16.
Local Strategy expand [n2l_652_17].
Lemma n2w652_17 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_18 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_17.
Local Strategy expand [n2l_652_18].
Lemma n2w652_18 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_19 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_18.
Local Strategy expand [n2l_652_19].
Lemma n2w652_19 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_20 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) 40 n2l_652_19.
Local Strategy expand [n2l_652_20].
Lemma n2w652_20 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_652 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) (BF - (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat) n2l_652_20.
Local Strategy expand [n2fs_652].
Lemma n2wf652 : StartupHSMach.HSM.warm_ss n2fs_652 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_652 : list sentry := StartupHSMach.HSM.cl_log n2fs_652.
Local Strategy expand [n2lg_652].
Lemma n2wg652 : StartupHSMach.HSM.warm_list n2lg_652 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_652_8].
Definition n2xc_652_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 7 8 (length n2lg_652)) n2xc_652_8.
Local Strategy expand [n2xc_652_7].
Lemma n2wx652_7 : StartupHSMach.HSM.warm_pair n2xc_652_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 6 8 (length n2lg_652)) n2xc_652_7.
Local Strategy expand [n2xc_652_6].
Lemma n2wx652_6 : StartupHSMach.HSM.warm_pair n2xc_652_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 5 8 (length n2lg_652)) n2xc_652_6.
Local Strategy expand [n2xc_652_5].
Lemma n2wx652_5 : StartupHSMach.HSM.warm_pair n2xc_652_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 4 8 (length n2lg_652)) n2xc_652_5.
Local Strategy expand [n2xc_652_4].
Lemma n2wx652_4 : StartupHSMach.HSM.warm_pair n2xc_652_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 3 8 (length n2lg_652)) n2xc_652_4.
Local Strategy expand [n2xc_652_3].
Lemma n2wx652_3 : StartupHSMach.HSM.warm_pair n2xc_652_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 2 8 (length n2lg_652)) n2xc_652_3.
Local Strategy expand [n2xc_652_2].
Lemma n2wx652_2 : StartupHSMach.HSM.warm_pair n2xc_652_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 1 8 (length n2lg_652)) n2xc_652_2.
Local Strategy expand [n2xc_652_1].
Lemma n2wx652_1 : StartupHSMach.HSM.warm_pair n2xc_652_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 0 8 (length n2lg_652)) n2xc_652_1.
Local Strategy expand [n2xc_652_0].
Lemma n2wx652_0 : StartupHSMach.HSM.warm_pair n2xc_652_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE652 : AxSymExec3B.AX2B.mk_stxs n2bc_652 n2lg_652 AxSymExec3B.AX2B.nt_empty = n2xc_652_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_652 n2lg_652 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_652 := StartupHSMach.HSM.cl_scan n2bc_652 n2fs_652 n2xc_652_0.
Local Strategy expand [n2sc_652].
Lemma n2ws652 : StartupHSMach.HSM.warm_pair n2sc_652 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_652 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_652)) (fst n2xc_652_0).
Local Strategy expand [n2gl_652].
Lemma n2wl652 : AsanStartupCertN2k.N2K.warm_pt n2gl_652 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 0 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 0 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_0].
Lemma n2we652_0 : StartupHSMach.HSM.warm_list n2en_652_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 1 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 1 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_1].
Lemma n2we652_1 : StartupHSMach.HSM.warm_list n2en_652_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 2 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 2 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_2].
Lemma n2we652_2 : StartupHSMach.HSM.warm_list n2en_652_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 3 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 3 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_3].
Lemma n2we652_3 : StartupHSMach.HSM.warm_list n2en_652_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 4 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 4 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_4].
Lemma n2we652_4 : StartupHSMach.HSM.warm_list n2en_652_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 5 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 5 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_5].
Lemma n2we652_5 : StartupHSMach.HSM.warm_list n2en_652_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 6 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 6 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_6].
Lemma n2we652_6 : StartupHSMach.HSM.warm_list n2en_652_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 7 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 7 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_7].
Lemma n2we652_7 : StartupHSMach.HSM.warm_list n2en_652_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 8 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 8 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_8].
Lemma n2we652_8 : StartupHSMach.HSM.warm_list n2en_652_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 9 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 9 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_9].
Lemma n2we652_9 : StartupHSMach.HSM.warm_list n2en_652_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 10 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 10 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_10].
Lemma n2we652_10 : StartupHSMach.HSM.warm_list n2en_652_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 11 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 11 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_11].
Lemma n2we652_11 : StartupHSMach.HSM.warm_list n2en_652_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 12 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 12 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_12].
Lemma n2we652_12 : StartupHSMach.HSM.warm_list n2en_652_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 13 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 13 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_13].
Lemma n2we652_13 : StartupHSMach.HSM.warm_list n2en_652_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 14 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 14 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_14].
Lemma n2we652_14 : StartupHSMach.HSM.warm_list n2en_652_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 15 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 15 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_15].
Lemma n2we652_15 : StartupHSMach.HSM.warm_list n2en_652_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652 : list kentry := concat [n2en_652_0; n2en_652_1; n2en_652_2; n2en_652_3; n2en_652_4; n2en_652_5; n2en_652_6; n2en_652_7; n2en_652_8; n2en_652_9; n2en_652_10; n2en_652_11; n2en_652_12; n2en_652_13; n2en_652_14; n2en_652_15].
Local Strategy expand [n2en_652].
Lemma n2eE652 : AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (s_know n2fs_652) (fst (fst n2sc_652)) = n2en_652.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_652 (fst n2xc_652_0) n2gl_652 (s_know n2fs_652) (fst (fst n2sc_652)) 16 eq_refl). reflexivity. Qed.
Definition n2st_652 : acs := StartupHSMach.HSM.cl_mk 453 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xs_5 n2fs_652 (StartupHSMach.HSM.cl_kn n2fs_652 n2lg_652 (StartupHSMach.HSM.cl_sp n2bc_652 n2xc_652_0) n2en_652).
Local Strategy expand [n2st_652].
Lemma n2wt652 : StartupHSMach.HSM.warm_acs n2st_652 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_652 : plan := StartupHSMach.HSM.rest 1 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5.
Local Strategy expand [n2q_652].
Lemma n2gE652 : StartupHSMach.HSM.cl_log n2fs_652 = n2lg_652.
Proof. exact eq_refl. Qed.
Lemma n2xF652 : StartupHSMach.HSM.cl_stx n2bc_652 n2lg_652 = n2xc_652_0.
Proof. exact n2xE652. Qed.
Lemma n2sE652 : StartupHSMach.HSM.cl_scan n2bc_652 n2fs_652 n2xc_652_0 = n2sc_652.
Proof. exact eq_refl. Qed.
Lemma n2lE652 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_652)) (fst n2xc_652_0) = n2gl_652.
Proof. exact eq_refl. Qed.
Lemma n2eF652 : StartupHSMach.HSM.cl_en n2bc_652 n2fs_652 n2xc_652_0 (StartupHSMach.HSM.cl_scan n2bc_652 n2fs_652 n2xc_652_0) = n2en_652.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE652. rewrite n2lE652. exact n2eE652. Qed.
Lemma n2cc652 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_652 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xs_5 n2fs_652 = Some n2st_652.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_652 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xs_5 n2fs_652). rewrite n2gE652. rewrite n2xF652. rewrite n2eF652. exact eq_refl. Qed.
Lemma n2ra652 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 ++ STOPS ASAN) (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat (StartupHSRunCut.RCUT.rcut_start OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xs_5) = n2l_652_20.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_6; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_7; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_8; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_9; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_10; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_11; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_12; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_13; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_14; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_15; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_16; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_17; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_18; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_19; reflexivity|]. unfold n2l_652_20; reflexivity. Qed.
Lemma n2bk652 : StartupHSRunCut.RCUT.rcut_bc OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xs_5 = n2bc_652.
Proof. unfold n2bc_652. reflexivity. Qed.
Lemma n2kk652 : StartupHSRunCut.RCUT.rcut_kx OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xs_5 = n2kx_652.
Proof. unfold n2kx_652. reflexivity. Qed.
Lemma n2qr652 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 = PRun (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5) (AsanStartupCertNCm.NCM.pr_k OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5).
Proof. vm_cast_no_check (@eq_refl plan OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5). Qed.
Lemma n2fk652 : fresh_ok 453 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xs_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq652 : Nat.leb (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e652 : CK 2710 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xs_5 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5 = CK 2709 n2st_652 n2q_652.
Proof. pose proof n2cc652 as H0. unfold n2fs_652 in H0. refine (eq_trans (f_equal (fun p => CK 2710 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xs_5 p) n2qr652) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2709 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xs_5 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5) (AsanStartupCertNCm.NCM.pr_k OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5) (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat n2bc_652 n2kx_652 n2l_652_20 n2st_652 n2bk652 n2kk652 n2fk652 n2lq652 n2ra652 H0) as H. change (AsanStartupCertNCm.NCM.pr_k OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT4.n2xq_5) with n2q_652 in H. exact H. Qed.
Definition n2r_653 : cres := CK 2709 n2st_652 (StartupHSMach.HSM.cutl HZ 1 n2q_652).
Local Strategy expand [n2r_653].
Definition n2st_653 : acs := StartupHSMach.HSM.hole_st n2r_653 n2st_652.
Local Strategy expand [n2st_653].
Definition n2q_653 : plan := StartupHSMach.HSM.rest 1 n2q_652.
Local Strategy expand [n2q_653].
Lemma n2pc653 : n2r_653 = CErr 4 (PHandoff HZ) n2st_653.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_653)). Qed.
Lemma n2ln653 : StartupHSMach.HSM.lin 1 n2q_652 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e653 : CK 2709 n2st_652 n2q_652 = CK 2708 n2st_653 n2q_653.
Proof. pose proof n2pc653 as H0. unfold n2r_653 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2708 2709 None n2st_652 n2q_652 n2st_653 hz2 n2ln653 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_652) with n2q_653 in H. exact H. Qed.
Definition n2bc_654 := StartupHSRunCut.RCUT.rcut_bc n2st_653.
Local Strategy expand [n2bc_654].
Definition n2kx_654 := StartupHSRunCut.RCUT.rcut_kx n2st_653.
Local Strategy expand [n2kx_654].
Definition n2l_654_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_654 n2kx_654 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_653 ++ STOPS ASAN) 120 (StartupHSRunCut.RCUT.rcut_start n2st_653).
Local Strategy expand [n2l_654_1].
Lemma n2w654_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_654_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_654_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_654 n2kx_654 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_653 ++ STOPS ASAN) 120 n2l_654_1.
Local Strategy expand [n2l_654_2].
Lemma n2w654_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_654_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_654_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_654 n2kx_654 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_653 ++ STOPS ASAN) 120 n2l_654_2.
Local Strategy expand [n2l_654_3].
Lemma n2w654_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_654_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_654 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_654 n2kx_654 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_653 ++ STOPS ASAN) (BF - (120 + (120 + (120)))%nat) n2l_654_3.
Local Strategy expand [n2fs_654].
Lemma n2wf654 : StartupHSMach.HSM.warm_ss n2fs_654 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_654 : list sentry := StartupHSMach.HSM.cl_log n2fs_654.
Local Strategy expand [n2lg_654].
Lemma n2wg654 : StartupHSMach.HSM.warm_list n2lg_654 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_654_8].
Definition n2xc_654_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 7 8 (length n2lg_654)) n2xc_654_8.
Local Strategy expand [n2xc_654_7].
Lemma n2wx654_7 : StartupHSMach.HSM.warm_pair n2xc_654_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 6 8 (length n2lg_654)) n2xc_654_7.
Local Strategy expand [n2xc_654_6].
Lemma n2wx654_6 : StartupHSMach.HSM.warm_pair n2xc_654_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 5 8 (length n2lg_654)) n2xc_654_6.
Local Strategy expand [n2xc_654_5].
Lemma n2wx654_5 : StartupHSMach.HSM.warm_pair n2xc_654_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 4 8 (length n2lg_654)) n2xc_654_5.
Local Strategy expand [n2xc_654_4].
Lemma n2wx654_4 : StartupHSMach.HSM.warm_pair n2xc_654_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 3 8 (length n2lg_654)) n2xc_654_4.
Local Strategy expand [n2xc_654_3].
Lemma n2wx654_3 : StartupHSMach.HSM.warm_pair n2xc_654_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 2 8 (length n2lg_654)) n2xc_654_3.
Local Strategy expand [n2xc_654_2].
Lemma n2wx654_2 : StartupHSMach.HSM.warm_pair n2xc_654_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 1 8 (length n2lg_654)) n2xc_654_2.
Local Strategy expand [n2xc_654_1].
Lemma n2wx654_1 : StartupHSMach.HSM.warm_pair n2xc_654_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 0 8 (length n2lg_654)) n2xc_654_1.
Local Strategy expand [n2xc_654_0].
Lemma n2wx654_0 : StartupHSMach.HSM.warm_pair n2xc_654_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE654 : AxSymExec3B.AX2B.mk_stxs n2bc_654 n2lg_654 AxSymExec3B.AX2B.nt_empty = n2xc_654_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_654 n2lg_654 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_654 := StartupHSMach.HSM.cl_scan n2bc_654 n2fs_654 n2xc_654_0.
Local Strategy expand [n2sc_654].
Lemma n2ws654 : StartupHSMach.HSM.warm_pair n2sc_654 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_654 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_654)) (fst n2xc_654_0).
Local Strategy expand [n2gl_654].
Lemma n2wl654 : AsanStartupCertN2k.N2K.warm_pt n2gl_654 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 0 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 0 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_0].
Lemma n2we654_0 : StartupHSMach.HSM.warm_list n2en_654_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 1 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 1 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_1].
Lemma n2we654_1 : StartupHSMach.HSM.warm_list n2en_654_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 2 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 2 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_2].
Lemma n2we654_2 : StartupHSMach.HSM.warm_list n2en_654_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 3 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 3 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_3].
Lemma n2we654_3 : StartupHSMach.HSM.warm_list n2en_654_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 4 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 4 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_4].
Lemma n2we654_4 : StartupHSMach.HSM.warm_list n2en_654_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 5 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 5 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_5].
Lemma n2we654_5 : StartupHSMach.HSM.warm_list n2en_654_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 6 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 6 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_6].
Lemma n2we654_6 : StartupHSMach.HSM.warm_list n2en_654_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 7 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 7 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_7].
Lemma n2we654_7 : StartupHSMach.HSM.warm_list n2en_654_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 8 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 8 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_8].
Lemma n2we654_8 : StartupHSMach.HSM.warm_list n2en_654_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 9 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 9 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_9].
Lemma n2we654_9 : StartupHSMach.HSM.warm_list n2en_654_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 10 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 10 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_10].
Lemma n2we654_10 : StartupHSMach.HSM.warm_list n2en_654_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 11 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 11 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_11].
Lemma n2we654_11 : StartupHSMach.HSM.warm_list n2en_654_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 12 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 12 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_12].
Lemma n2we654_12 : StartupHSMach.HSM.warm_list n2en_654_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 13 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 13 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_13].
Lemma n2we654_13 : StartupHSMach.HSM.warm_list n2en_654_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 14 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 14 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_14].
Lemma n2we654_14 : StartupHSMach.HSM.warm_list n2en_654_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 15 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 15 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_15].
Lemma n2we654_15 : StartupHSMach.HSM.warm_list n2en_654_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654 : list kentry := concat [n2en_654_0; n2en_654_1; n2en_654_2; n2en_654_3; n2en_654_4; n2en_654_5; n2en_654_6; n2en_654_7; n2en_654_8; n2en_654_9; n2en_654_10; n2en_654_11; n2en_654_12; n2en_654_13; n2en_654_14; n2en_654_15].
Local Strategy expand [n2en_654].
Lemma n2eE654 : AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (s_know n2fs_654) (fst (fst n2sc_654)) = n2en_654.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_654 (fst n2xc_654_0) n2gl_654 (s_know n2fs_654) (fst (fst n2sc_654)) 16 eq_refl). reflexivity. Qed.
Definition n2st_654 : acs := StartupHSMach.HSM.cl_mk 453 n2st_653 n2fs_654 (StartupHSMach.HSM.cl_kn n2fs_654 n2lg_654 (StartupHSMach.HSM.cl_sp n2bc_654 n2xc_654_0) n2en_654).
Local Strategy expand [n2st_654].
Lemma n2wt654 : StartupHSMach.HSM.warm_acs n2st_654 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_654 : plan := StartupHSMach.HSM.rest 1 n2q_653.
Local Strategy expand [n2q_654].
Lemma n2gE654 : StartupHSMach.HSM.cl_log n2fs_654 = n2lg_654.
Proof. exact eq_refl. Qed.
Lemma n2xF654 : StartupHSMach.HSM.cl_stx n2bc_654 n2lg_654 = n2xc_654_0.
Proof. exact n2xE654. Qed.
Lemma n2sE654 : StartupHSMach.HSM.cl_scan n2bc_654 n2fs_654 n2xc_654_0 = n2sc_654.
Proof. exact eq_refl. Qed.
Lemma n2lE654 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_654)) (fst n2xc_654_0) = n2gl_654.
Proof. exact eq_refl. Qed.
Lemma n2eF654 : StartupHSMach.HSM.cl_en n2bc_654 n2fs_654 n2xc_654_0 (StartupHSMach.HSM.cl_scan n2bc_654 n2fs_654 n2xc_654_0) = n2en_654.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE654. rewrite n2lE654. exact n2eE654. Qed.
Lemma n2cc654 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_654 n2st_653 n2fs_654 = Some n2st_654.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_654 n2st_653 n2fs_654). rewrite n2gE654. rewrite n2xF654. rewrite n2eF654. exact eq_refl. Qed.
Lemma n2ra654 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_654 n2kx_654 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_653 ++ STOPS ASAN) (120 + (120 + (120)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_653) = n2l_654_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_654_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_654_2; reflexivity|]. unfold n2l_654_3; reflexivity. Qed.
Lemma n2bk654 : StartupHSRunCut.RCUT.rcut_bc n2st_653 = n2bc_654.
Proof. unfold n2bc_654. reflexivity. Qed.
Lemma n2kk654 : StartupHSRunCut.RCUT.rcut_kx n2st_653 = n2kx_654.
Proof. unfold n2kx_654. reflexivity. Qed.
Lemma n2qr654 : n2q_653 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_653) (AsanStartupCertNCm.NCM.pr_k n2q_653).
Proof. vm_cast_no_check (@eq_refl plan n2q_653). Qed.
Lemma n2fk654 : fresh_ok 453 n2st_653 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq654 : Nat.leb (120 + (120 + (120)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e654 : CK 2708 n2st_653 n2q_653 = CK 2707 n2st_654 n2q_654.
Proof. pose proof n2cc654 as H0. unfold n2fs_654 in H0. refine (eq_trans (f_equal (fun p => CK 2708 n2st_653 p) n2qr654) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2707 n2st_653 (AsanStartupCertNCm.NCM.pr_stops n2q_653) (AsanStartupCertNCm.NCM.pr_k n2q_653) (120 + (120 + (120)))%nat n2bc_654 n2kx_654 n2l_654_3 n2st_654 n2bk654 n2kk654 n2fk654 n2lq654 n2ra654 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_653) with n2q_654 in H. exact H. Qed.
Definition n2r_655 : cres := CK 2707 n2st_654 (StartupHSMach.HSM.cutl HZ 1 n2q_654).
Local Strategy expand [n2r_655].
Definition n2st_655 : acs := StartupHSMach.HSM.hole_st n2r_655 n2st_654.
Local Strategy expand [n2st_655].
Definition n2q_655 : plan := StartupHSMach.HSM.rest 1 n2q_654.
Local Strategy expand [n2q_655].
Lemma n2pc655 : n2r_655 = CErr 4 (PHandoff HZ) n2st_655.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_655)). Qed.
Lemma n2ln655 : StartupHSMach.HSM.lin 1 n2q_654 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e655 : CK 2707 n2st_654 n2q_654 = CK 2706 n2st_655 n2q_655.
Proof. pose proof n2pc655 as H0. unfold n2r_655 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2706 2707 None n2st_654 n2q_654 n2st_655 hz2 n2ln655 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_654) with n2q_655 in H. exact H. Qed.
Definition n2r_656 : cres := CK 2706 n2st_655 (StartupHSMach.HSM.cutl HZ 1 n2q_655).
Local Strategy expand [n2r_656].
Definition n2st_656 : acs := StartupHSMach.HSM.hole_st n2r_656 n2st_655.
Local Strategy expand [n2st_656].
Definition n2q_656 : plan := StartupHSMach.HSM.rest 1 n2q_655.
Local Strategy expand [n2q_656].
Lemma n2pc656 : n2r_656 = CErr 4 (PHandoff HZ) n2st_656.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_656)). Qed.
Lemma n2ln656 : StartupHSMach.HSM.lin 1 n2q_655 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e656 : CK 2706 n2st_655 n2q_655 = CK 2705 n2st_656 n2q_656.
Proof. pose proof n2pc656 as H0. unfold n2r_656 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2705 2706 None n2st_655 n2q_655 n2st_656 hz2 n2ln656 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_655) with n2q_656 in H. exact H. Qed.
Definition n2r_657 : cres := CK 2705 n2st_656 (StartupHSMach.HSM.cutl HZ 1 n2q_656).
Local Strategy expand [n2r_657].
Definition n2st_657 : acs := StartupHSMach.HSM.hole_st n2r_657 n2st_656.
Local Strategy expand [n2st_657].
Definition n2q_657 : plan := StartupHSMach.HSM.rest 1 n2q_656.
Local Strategy expand [n2q_657].
Lemma n2pc657 : n2r_657 = CErr 4 (PHandoff HZ) n2st_657.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_657)). Qed.
Lemma n2ln657 : StartupHSMach.HSM.lin 1 n2q_656 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e657 : CK 2705 n2st_656 n2q_656 = CK 2704 n2st_657 n2q_657.
Proof. pose proof n2pc657 as H0. unfold n2r_657 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2704 2705 None n2st_656 n2q_656 n2st_657 hz2 n2ln657 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_656) with n2q_657 in H. exact H. Qed.
Definition n2r_658 : cres := CK 2704 n2st_657 (StartupHSMach.HSM.cutl HZ 1 n2q_657).
Local Strategy expand [n2r_658].
Definition n2st_658 : acs := StartupHSMach.HSM.hole_st n2r_658 n2st_657.
Local Strategy expand [n2st_658].
Definition n2q_658 : plan := StartupHSMach.HSM.rest 1 n2q_657.
Local Strategy expand [n2q_658].
Lemma n2pc658 : n2r_658 = CErr 4 (PHandoff HZ) n2st_658.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_658)). Qed.
Lemma n2ln658 : StartupHSMach.HSM.lin 1 n2q_657 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e658 : CK 2704 n2st_657 n2q_657 = CK 2703 n2st_658 n2q_658.
Proof. pose proof n2pc658 as H0. unfold n2r_658 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2703 2704 None n2st_657 n2q_657 n2st_658 hz2 n2ln658 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_657) with n2q_658 in H. exact H. Qed.
Definition n2r_659 : cres := CK 2703 n2st_658 (StartupHSMach.HSM.cutl HZ 1 n2q_658).
Local Strategy expand [n2r_659].
Definition n2st_659 : acs := StartupHSMach.HSM.hole_st n2r_659 n2st_658.
Local Strategy expand [n2st_659].
Definition n2q_659 : plan := StartupHSMach.HSM.rest 1 n2q_658.
Local Strategy expand [n2q_659].
Lemma n2pc659 : n2r_659 = CErr 4 (PHandoff HZ) n2st_659.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_659)). Qed.
Lemma n2ln659 : StartupHSMach.HSM.lin 1 n2q_658 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e659 : CK 2703 n2st_658 n2q_658 = CK 2702 n2st_659 n2q_659.
Proof. pose proof n2pc659 as H0. unfold n2r_659 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2702 2703 None n2st_658 n2q_658 n2st_659 hz2 n2ln659 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_658) with n2q_659 in H. exact H. Qed.
Definition n2r_660 : cres := CK 2702 n2st_659 (StartupHSMach.HSM.cutl HZ 1 n2q_659).
Local Strategy expand [n2r_660].
Definition n2st_660 : acs := StartupHSMach.HSM.hole_st n2r_660 n2st_659.
Local Strategy expand [n2st_660].
Definition n2q_660 : plan := StartupHSMach.HSM.rest 1 n2q_659.
Local Strategy expand [n2q_660].
Lemma n2pc660 : n2r_660 = CErr 4 (PHandoff HZ) n2st_660.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_660)). Qed.
Lemma n2ln660 : StartupHSMach.HSM.lin 1 n2q_659 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e660 : CK 2702 n2st_659 n2q_659 = CK 2701 n2st_660 n2q_660.
Proof. pose proof n2pc660 as H0. unfold n2r_660 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2701 2702 None n2st_659 n2q_659 n2st_660 hz2 n2ln660 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_659) with n2q_660 in H. exact H. Qed.
Definition n2r_661 : cres := CK 2701 n2st_660 (StartupHSMach.HSM.cutl HZ 1 n2q_660).
Local Strategy expand [n2r_661].
Definition n2st_661 : acs := StartupHSMach.HSM.hole_st n2r_661 n2st_660.
Local Strategy expand [n2st_661].
Definition n2q_661 : plan := StartupHSMach.HSM.rest 1 n2q_660.
Local Strategy expand [n2q_661].
Lemma n2pc661 : n2r_661 = CErr 4 (PHandoff HZ) n2st_661.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_661)). Qed.
Lemma n2ln661 : StartupHSMach.HSM.lin 1 n2q_660 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e661 : CK 2701 n2st_660 n2q_660 = CK 2700 n2st_661 n2q_661.
Proof. pose proof n2pc661 as H0. unfold n2r_661 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2700 2701 None n2st_660 n2q_660 n2st_661 hz2 n2ln661 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_660) with n2q_661 in H. exact H. Qed.
Definition n2r_662 : cres := CK 2700 n2st_661 (StartupHSMach.HSM.cutl HZ 1 n2q_661).
Local Strategy expand [n2r_662].
Definition n2st_662 : acs := StartupHSMach.HSM.hole_st n2r_662 n2st_661.
Local Strategy expand [n2st_662].
Definition n2q_662 : plan := StartupHSMach.HSM.rest 1 n2q_661.
Local Strategy expand [n2q_662].
Lemma n2pc662 : n2r_662 = CErr 4 (PHandoff HZ) n2st_662.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_662)). Qed.
Lemma n2ln662 : StartupHSMach.HSM.lin 1 n2q_661 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e662 : CK 2700 n2st_661 n2q_661 = CK 2699 n2st_662 n2q_662.
Proof. pose proof n2pc662 as H0. unfold n2r_662 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2699 2700 None n2st_661 n2q_661 n2st_662 hz2 n2ln662 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_661) with n2q_662 in H. exact H. Qed.
Definition n2r_663 : cres := CK 2699 n2st_662 (StartupHSMach.HSM.cutl HZ 1 n2q_662).
Local Strategy expand [n2r_663].
Definition n2st_663 : acs := StartupHSMach.HSM.hole_st n2r_663 n2st_662.
Local Strategy expand [n2st_663].
Definition n2q_663 : plan := StartupHSMach.HSM.rest 1 n2q_662.
Local Strategy expand [n2q_663].
Lemma n2pc663 : n2r_663 = CErr 4 (PHandoff HZ) n2st_663.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_663)). Qed.
Lemma n2ln663 : StartupHSMach.HSM.lin 1 n2q_662 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e663 : CK 2699 n2st_662 n2q_662 = CK 2698 n2st_663 n2q_663.
Proof. pose proof n2pc663 as H0. unfold n2r_663 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2698 2699 None n2st_662 n2q_662 n2st_663 hz2 n2ln663 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_662) with n2q_663 in H. exact H. Qed.
Definition n2r_664 : cres := CK 2698 n2st_663 (StartupHSMach.HSM.cutl HZ 1 n2q_663).
Local Strategy expand [n2r_664].
Definition n2st_664 : acs := StartupHSMach.HSM.hole_st n2r_664 n2st_663.
Local Strategy expand [n2st_664].
Definition n2q_664 : plan := StartupHSMach.HSM.rest 1 n2q_663.
Local Strategy expand [n2q_664].
Lemma n2pc664 : n2r_664 = CErr 4 (PHandoff HZ) n2st_664.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_664)). Qed.
Lemma n2ln664 : StartupHSMach.HSM.lin 1 n2q_663 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e664 : CK 2698 n2st_663 n2q_663 = CK 2697 n2st_664 n2q_664.
Proof. pose proof n2pc664 as H0. unfold n2r_664 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2697 2698 None n2st_663 n2q_663 n2st_664 hz2 n2ln664 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_663) with n2q_664 in H. exact H. Qed.
Definition n2r_665 : cres := CK 2697 n2st_664 (StartupHSMach.HSM.cutl HZ 1 n2q_664).
Local Strategy expand [n2r_665].
Definition n2st_665 : acs := StartupHSMach.HSM.hole_st n2r_665 n2st_664.
Local Strategy expand [n2st_665].
Definition n2q_665 : plan := StartupHSMach.HSM.rest 1 n2q_664.
Local Strategy expand [n2q_665].
Lemma n2pc665 : n2r_665 = CErr 4 (PHandoff HZ) n2st_665.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_665)). Qed.
Lemma n2ln665 : StartupHSMach.HSM.lin 1 n2q_664 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e665 : CK 2697 n2st_664 n2q_664 = CK 2696 n2st_665 n2q_665.
Proof. pose proof n2pc665 as H0. unfold n2r_665 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2696 2697 None n2st_664 n2q_664 n2st_665 hz2 n2ln665 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_664) with n2q_665 in H. exact H. Qed.
Definition n2r_666 : cres := CK 2696 n2st_665 (StartupHSMach.HSM.cutl HZ 1 n2q_665).
Local Strategy expand [n2r_666].
Definition n2st_666 : acs := StartupHSMach.HSM.hole_st n2r_666 n2st_665.
Local Strategy expand [n2st_666].
Definition n2q_666 : plan := StartupHSMach.HSM.rest 1 n2q_665.
Local Strategy expand [n2q_666].
Lemma n2pc666 : n2r_666 = CErr 4 (PHandoff HZ) n2st_666.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_666)). Qed.
Lemma n2ln666 : StartupHSMach.HSM.lin 1 n2q_665 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e666 : CK 2696 n2st_665 n2q_665 = CK 2695 n2st_666 n2q_666.
Proof. pose proof n2pc666 as H0. unfold n2r_666 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2695 2696 None n2st_665 n2q_665 n2st_666 hz2 n2ln666 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_665) with n2q_666 in H. exact H. Qed.
Definition n2r_667 : cres := CK 2695 n2st_666 (StartupHSMach.HSM.cutl HZ 1 n2q_666).
Local Strategy expand [n2r_667].
Definition n2st_667 : acs := StartupHSMach.HSM.hole_st n2r_667 n2st_666.
Local Strategy expand [n2st_667].
Definition n2q_667 : plan := StartupHSMach.HSM.rest 1 n2q_666.
Local Strategy expand [n2q_667].
Lemma n2pc667 : n2r_667 = CErr 4 (PHandoff HZ) n2st_667.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_667)). Qed.
Lemma n2ln667 : StartupHSMach.HSM.lin 1 n2q_666 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e667 : CK 2695 n2st_666 n2q_666 = CK 2694 n2st_667 n2q_667.
Proof. pose proof n2pc667 as H0. unfold n2r_667 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2694 2695 None n2st_666 n2q_666 n2st_667 hz2 n2ln667 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_666) with n2q_667 in H. exact H. Qed.
Definition n2r_668 : cres := CK 2694 n2st_667 (StartupHSMach.HSM.cutl HZ 1 n2q_667).
Local Strategy expand [n2r_668].
Definition n2st_668 : acs := StartupHSMach.HSM.hole_st n2r_668 n2st_667.
Local Strategy expand [n2st_668].
Definition n2q_668 : plan := StartupHSMach.HSM.rest 1 n2q_667.
Local Strategy expand [n2q_668].
Lemma n2pc668 : n2r_668 = CErr 4 (PHandoff HZ) n2st_668.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_668)). Qed.
Lemma n2ln668 : StartupHSMach.HSM.lin 1 n2q_667 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e668 : CK 2694 n2st_667 n2q_667 = CK 2693 n2st_668 n2q_668.
Proof. pose proof n2pc668 as H0. unfold n2r_668 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2693 2694 None n2st_667 n2q_667 n2st_668 hz2 n2ln668 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_667) with n2q_668 in H. exact H. Qed.
Definition n2r_669 : cres := CK 2693 n2st_668 (StartupHSMach.HSM.cutl HZ 1 n2q_668).
Local Strategy expand [n2r_669].
Definition n2st_669 : acs := StartupHSMach.HSM.hole_st n2r_669 n2st_668.
Local Strategy expand [n2st_669].
Definition n2q_669 : plan := StartupHSMach.HSM.rest 1 n2q_668.
Local Strategy expand [n2q_669].
Lemma n2pc669 : n2r_669 = CErr 4 (PHandoff HZ) n2st_669.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_669)). Qed.
Lemma n2ln669 : StartupHSMach.HSM.lin 1 n2q_668 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e669 : CK 2693 n2st_668 n2q_668 = CK 2692 n2st_669 n2q_669.
Proof. pose proof n2pc669 as H0. unfold n2r_669 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2692 2693 None n2st_668 n2q_668 n2st_669 hz2 n2ln669 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_668) with n2q_669 in H. exact H. Qed.
Definition n2r_670 : cres := CK 2692 n2st_669 (StartupHSMach.HSM.cutl HZ 1 n2q_669).
Local Strategy expand [n2r_670].
Definition n2st_670 : acs := StartupHSMach.HSM.hole_st n2r_670 n2st_669.
Local Strategy expand [n2st_670].
Definition n2q_670 : plan := StartupHSMach.HSM.rest 1 n2q_669.
Local Strategy expand [n2q_670].
Lemma n2pc670 : n2r_670 = CErr 4 (PHandoff HZ) n2st_670.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_670)). Qed.
Lemma n2ln670 : StartupHSMach.HSM.lin 1 n2q_669 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e670 : CK 2692 n2st_669 n2q_669 = CK 2691 n2st_670 n2q_670.
Proof. pose proof n2pc670 as H0. unfold n2r_670 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2691 2692 None n2st_669 n2q_669 n2st_670 hz2 n2ln670 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_669) with n2q_670 in H. exact H. Qed.
Definition n2r_671 : cres := CK 2691 n2st_670 (StartupHSMach.HSM.cutl HZ 1 n2q_670).
Local Strategy expand [n2r_671].
Definition n2st_671 : acs := StartupHSMach.HSM.hole_st n2r_671 n2st_670.
Local Strategy expand [n2st_671].
Definition n2q_671 : plan := StartupHSMach.HSM.rest 1 n2q_670.
Local Strategy expand [n2q_671].
Lemma n2pc671 : n2r_671 = CErr 4 (PHandoff HZ) n2st_671.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_671)). Qed.
Lemma n2ln671 : StartupHSMach.HSM.lin 1 n2q_670 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e671 : CK 2691 n2st_670 n2q_670 = CK 2690 n2st_671 n2q_671.
Proof. pose proof n2pc671 as H0. unfold n2r_671 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2690 2691 None n2st_670 n2q_670 n2st_671 hz2 n2ln671 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_670) with n2q_671 in H. exact H. Qed.
Definition n2r_672 : cres := CK 2690 n2st_671 (StartupHSMach.HSM.cutl HZ 1 n2q_671).
Local Strategy expand [n2r_672].
Definition n2st_672 : acs := StartupHSMach.HSM.hole_st n2r_672 n2st_671.
Local Strategy expand [n2st_672].
Definition n2q_672 : plan := StartupHSMach.HSM.rest 1 n2q_671.
Local Strategy expand [n2q_672].
Lemma n2pc672 : n2r_672 = CErr 4 (PHandoff HZ) n2st_672.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_672)). Qed.
Lemma n2ln672 : StartupHSMach.HSM.lin 1 n2q_671 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e672 : CK 2690 n2st_671 n2q_671 = CK 2689 n2st_672 n2q_672.
Proof. pose proof n2pc672 as H0. unfold n2r_672 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2689 2690 None n2st_671 n2q_671 n2st_672 hz2 n2ln672 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_671) with n2q_672 in H. exact H. Qed.
Definition n2r_673 : cres := CK 2689 n2st_672 (StartupHSMach.HSM.cutl HZ 1 n2q_672).
Local Strategy expand [n2r_673].
Definition n2st_673 : acs := StartupHSMach.HSM.hole_st n2r_673 n2st_672.
Local Strategy expand [n2st_673].
Definition n2q_673 : plan := StartupHSMach.HSM.rest 1 n2q_672.
Local Strategy expand [n2q_673].
Lemma n2pc673 : n2r_673 = CErr 4 (PHandoff HZ) n2st_673.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_673)). Qed.
Lemma n2ln673 : StartupHSMach.HSM.lin 1 n2q_672 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e673 : CK 2689 n2st_672 n2q_672 = CK 2688 n2st_673 n2q_673.
Proof. pose proof n2pc673 as H0. unfold n2r_673 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2688 2689 None n2st_672 n2q_672 n2st_673 hz2 n2ln673 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_672) with n2q_673 in H. exact H. Qed.
Definition n2r_674 : cres := CK 2688 n2st_673 (StartupHSMach.HSM.cutl HZ 1 n2q_673).
Local Strategy expand [n2r_674].
Definition n2st_674 : acs := StartupHSMach.HSM.hole_st n2r_674 n2st_673.
Local Strategy expand [n2st_674].
Definition n2q_674 : plan := StartupHSMach.HSM.rest 1 n2q_673.
Local Strategy expand [n2q_674].
Lemma n2pc674 : n2r_674 = CErr 4 (PHandoff HZ) n2st_674.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_674)). Qed.
Lemma n2ln674 : StartupHSMach.HSM.lin 1 n2q_673 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e674 : CK 2688 n2st_673 n2q_673 = CK 2687 n2st_674 n2q_674.
Proof. pose proof n2pc674 as H0. unfold n2r_674 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2687 2688 None n2st_673 n2q_673 n2st_674 hz2 n2ln674 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_673) with n2q_674 in H. exact H. Qed.
Definition n2r_675 : cres := CK 2687 n2st_674 (StartupHSMach.HSM.cutl HZ 1 n2q_674).
Local Strategy expand [n2r_675].
Definition n2st_675 : acs := StartupHSMach.HSM.hole_st n2r_675 n2st_674.
Local Strategy expand [n2st_675].
Definition n2q_675 : plan := StartupHSMach.HSM.rest 1 n2q_674.
Local Strategy expand [n2q_675].
Lemma n2pc675 : n2r_675 = CErr 4 (PHandoff HZ) n2st_675.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_675)). Qed.
Lemma n2ln675 : StartupHSMach.HSM.lin 1 n2q_674 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e675 : CK 2687 n2st_674 n2q_674 = CK 2686 n2st_675 n2q_675.
Proof. pose proof n2pc675 as H0. unfold n2r_675 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2686 2687 None n2st_674 n2q_674 n2st_675 hz2 n2ln675 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_674) with n2q_675 in H. exact H. Qed.
Definition n2r_676 : cres := CK 2686 n2st_675 (StartupHSMach.HSM.cutl HZ 1 n2q_675).
Local Strategy expand [n2r_676].
Definition n2st_676 : acs := StartupHSMach.HSM.hole_st n2r_676 n2st_675.
Local Strategy expand [n2st_676].
Definition n2q_676 : plan := StartupHSMach.HSM.rest 1 n2q_675.
Local Strategy expand [n2q_676].
Lemma n2pc676 : n2r_676 = CErr 4 (PHandoff HZ) n2st_676.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_676)). Qed.
Lemma n2ln676 : StartupHSMach.HSM.lin 1 n2q_675 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e676 : CK 2686 n2st_675 n2q_675 = CK 2685 n2st_676 n2q_676.
Proof. pose proof n2pc676 as H0. unfold n2r_676 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2685 2686 None n2st_675 n2q_675 n2st_676 hz2 n2ln676 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_675) with n2q_676 in H. exact H. Qed.
Definition n2r_677 : cres := CK 2685 n2st_676 (StartupHSMach.HSM.cutl HZ 1 n2q_676).
Local Strategy expand [n2r_677].
Definition n2st_677 : acs := StartupHSMach.HSM.hole_st n2r_677 n2st_676.
Local Strategy expand [n2st_677].
Definition n2q_677 : plan := StartupHSMach.HSM.rest 1 n2q_676.
Local Strategy expand [n2q_677].
Lemma n2pc677 : n2r_677 = CErr 4 (PHandoff HZ) n2st_677.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_677)). Qed.
Lemma n2ln677 : StartupHSMach.HSM.lin 1 n2q_676 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e677 : CK 2685 n2st_676 n2q_676 = CK 2684 n2st_677 n2q_677.
Proof. pose proof n2pc677 as H0. unfold n2r_677 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2684 2685 None n2st_676 n2q_676 n2st_677 hz2 n2ln677 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_676) with n2q_677 in H. exact H. Qed.
Definition n2r_678 : cres := CK 2684 n2st_677 (StartupHSMach.HSM.cutl HZ 1 n2q_677).
Local Strategy expand [n2r_678].
Definition n2st_678 : acs := StartupHSMach.HSM.hole_st n2r_678 n2st_677.
Local Strategy expand [n2st_678].
Definition n2q_678 : plan := StartupHSMach.HSM.rest 1 n2q_677.
Local Strategy expand [n2q_678].
Lemma n2pc678 : n2r_678 = CErr 4 (PHandoff HZ) n2st_678.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_678)). Qed.
Lemma n2ln678 : StartupHSMach.HSM.lin 1 n2q_677 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e678 : CK 2684 n2st_677 n2q_677 = CK 2683 n2st_678 n2q_678.
Proof. pose proof n2pc678 as H0. unfold n2r_678 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2683 2684 None n2st_677 n2q_677 n2st_678 hz2 n2ln678 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_677) with n2q_678 in H. exact H. Qed.
Definition n2r_679 : cres := CK 2683 n2st_678 (StartupHSMach.HSM.cutl HZ 1 n2q_678).
Local Strategy expand [n2r_679].
Definition n2st_679 : acs := StartupHSMach.HSM.hole_st n2r_679 n2st_678.
Local Strategy expand [n2st_679].
Definition n2q_679 : plan := StartupHSMach.HSM.rest 1 n2q_678.
Local Strategy expand [n2q_679].
Lemma n2pc679 : n2r_679 = CErr 4 (PHandoff HZ) n2st_679.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_679)). Qed.
Lemma n2ln679 : StartupHSMach.HSM.lin 1 n2q_678 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e679 : CK 2683 n2st_678 n2q_678 = CK 2682 n2st_679 n2q_679.
Proof. pose proof n2pc679 as H0. unfold n2r_679 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2682 2683 None n2st_678 n2q_678 n2st_679 hz2 n2ln679 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_678) with n2q_679 in H. exact H. Qed.
Definition n2r_680 : cres := CK 2682 n2st_679 (StartupHSMach.HSM.cutl HZ 1 n2q_679).
Local Strategy expand [n2r_680].
Definition n2st_680 : acs := StartupHSMach.HSM.hole_st n2r_680 n2st_679.
Local Strategy expand [n2st_680].
Definition n2q_680 : plan := StartupHSMach.HSM.rest 1 n2q_679.
Local Strategy expand [n2q_680].
Lemma n2pc680 : n2r_680 = CErr 4 (PHandoff HZ) n2st_680.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_680)). Qed.
Lemma n2ln680 : StartupHSMach.HSM.lin 1 n2q_679 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e680 : CK 2682 n2st_679 n2q_679 = CK 2681 n2st_680 n2q_680.
Proof. pose proof n2pc680 as H0. unfold n2r_680 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2681 2682 None n2st_679 n2q_679 n2st_680 hz2 n2ln680 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_679) with n2q_680 in H. exact H. Qed.
Definition n2r_681 : cres := CK 2681 n2st_680 (StartupHSMach.HSM.cutl HZ 1 n2q_680).
Local Strategy expand [n2r_681].
Definition n2st_681 : acs := StartupHSMach.HSM.hole_st n2r_681 n2st_680.
Local Strategy expand [n2st_681].
Definition n2q_681 : plan := StartupHSMach.HSM.rest 1 n2q_680.
Local Strategy expand [n2q_681].
Lemma n2pc681 : n2r_681 = CErr 4 (PHandoff HZ) n2st_681.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_681)). Qed.
Lemma n2ln681 : StartupHSMach.HSM.lin 1 n2q_680 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e681 : CK 2681 n2st_680 n2q_680 = CK 2680 n2st_681 n2q_681.
Proof. pose proof n2pc681 as H0. unfold n2r_681 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2680 2681 None n2st_680 n2q_680 n2st_681 hz2 n2ln681 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_680) with n2q_681 in H. exact H. Qed.
Definition n2r_682 : cres := CK 2680 n2st_681 (StartupHSMach.HSM.cutl HZ 1 n2q_681).
Local Strategy expand [n2r_682].
Definition n2st_682 : acs := StartupHSMach.HSM.hole_st n2r_682 n2st_681.
Local Strategy expand [n2st_682].
Definition n2q_682 : plan := StartupHSMach.HSM.rest 1 n2q_681.
Local Strategy expand [n2q_682].
Lemma n2pc682 : n2r_682 = CErr 4 (PHandoff HZ) n2st_682.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_682)). Qed.
Lemma n2ln682 : StartupHSMach.HSM.lin 1 n2q_681 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e682 : CK 2680 n2st_681 n2q_681 = CK 2679 n2st_682 n2q_682.
Proof. pose proof n2pc682 as H0. unfold n2r_682 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2679 2680 None n2st_681 n2q_681 n2st_682 hz2 n2ln682 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_681) with n2q_682 in H. exact H. Qed.
Definition n2r_683 : cres := CK 2679 n2st_682 (StartupHSMach.HSM.cutl HZ 1 n2q_682).
Local Strategy expand [n2r_683].
Definition n2st_683 : acs := StartupHSMach.HSM.hole_st n2r_683 n2st_682.
Local Strategy expand [n2st_683].
Definition n2q_683 : plan := StartupHSMach.HSM.rest 1 n2q_682.
Local Strategy expand [n2q_683].
Lemma n2pc683 : n2r_683 = CErr 4 (PHandoff HZ) n2st_683.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_683)). Qed.
Lemma n2ln683 : StartupHSMach.HSM.lin 1 n2q_682 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e683 : CK 2679 n2st_682 n2q_682 = CK 2678 n2st_683 n2q_683.
Proof. pose proof n2pc683 as H0. unfold n2r_683 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2678 2679 None n2st_682 n2q_682 n2st_683 hz2 n2ln683 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_682) with n2q_683 in H. exact H. Qed.
Definition n2r_684 : cres := CK 2678 n2st_683 (StartupHSMach.HSM.cutl HZ 1 n2q_683).
Local Strategy expand [n2r_684].
Definition n2st_684 : acs := StartupHSMach.HSM.hole_st n2r_684 n2st_683.
Local Strategy expand [n2st_684].
Definition n2q_684 : plan := StartupHSMach.HSM.rest 1 n2q_683.
Local Strategy expand [n2q_684].
Lemma n2pc684 : n2r_684 = CErr 4 (PHandoff HZ) n2st_684.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_684)). Qed.
Lemma n2ln684 : StartupHSMach.HSM.lin 1 n2q_683 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e684 : CK 2678 n2st_683 n2q_683 = CK 2677 n2st_684 n2q_684.
Proof. pose proof n2pc684 as H0. unfold n2r_684 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2677 2678 None n2st_683 n2q_683 n2st_684 hz2 n2ln684 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_683) with n2q_684 in H. exact H. Qed.
Definition n2r_685 : cres := CK 2677 n2st_684 (StartupHSMach.HSM.cutl HZ 1 n2q_684).
Local Strategy expand [n2r_685].
Definition n2st_685 : acs := StartupHSMach.HSM.hole_st n2r_685 n2st_684.
Local Strategy expand [n2st_685].
Definition n2q_685 : plan := StartupHSMach.HSM.rest 1 n2q_684.
Local Strategy expand [n2q_685].
Lemma n2pc685 : n2r_685 = CErr 4 (PHandoff HZ) n2st_685.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_685)). Qed.
Lemma n2ln685 : StartupHSMach.HSM.lin 1 n2q_684 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e685 : CK 2677 n2st_684 n2q_684 = CK 2676 n2st_685 n2q_685.
Proof. pose proof n2pc685 as H0. unfold n2r_685 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2676 2677 None n2st_684 n2q_684 n2st_685 hz2 n2ln685 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_684) with n2q_685 in H. exact H. Qed.
Definition n2r_686 : cres := CK 2676 n2st_685 (StartupHSMach.HSM.cutl HZ 1 n2q_685).
Local Strategy expand [n2r_686].
Definition n2st_686 : acs := StartupHSMach.HSM.hole_st n2r_686 n2st_685.
Local Strategy expand [n2st_686].
Definition n2q_686 : plan := StartupHSMach.HSM.rest 1 n2q_685.
Local Strategy expand [n2q_686].
Lemma n2pc686 : n2r_686 = CErr 4 (PHandoff HZ) n2st_686.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_686)). Qed.
Lemma n2ln686 : StartupHSMach.HSM.lin 1 n2q_685 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e686 : CK 2676 n2st_685 n2q_685 = CK 2675 n2st_686 n2q_686.
Proof. pose proof n2pc686 as H0. unfold n2r_686 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2675 2676 None n2st_685 n2q_685 n2st_686 hz2 n2ln686 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_685) with n2q_686 in H. exact H. Qed.
Definition n2r_687 : cres := CK 2675 n2st_686 (StartupHSMach.HSM.cutl HZ 1 n2q_686).
Local Strategy expand [n2r_687].
Definition n2st_687 : acs := StartupHSMach.HSM.hole_st n2r_687 n2st_686.
Local Strategy expand [n2st_687].
Definition n2q_687 : plan := StartupHSMach.HSM.rest 1 n2q_686.
Local Strategy expand [n2q_687].
Lemma n2pc687 : n2r_687 = CErr 4 (PHandoff HZ) n2st_687.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_687)). Qed.
Lemma n2ln687 : StartupHSMach.HSM.lin 1 n2q_686 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e687 : CK 2675 n2st_686 n2q_686 = CK 2674 n2st_687 n2q_687.
Proof. pose proof n2pc687 as H0. unfold n2r_687 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2674 2675 None n2st_686 n2q_686 n2st_687 hz2 n2ln687 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_686) with n2q_687 in H. exact H. Qed.
Definition n2r_688 : cres := CK 2674 n2st_687 (StartupHSMach.HSM.cutl HZ 1 n2q_687).
Local Strategy expand [n2r_688].
Definition n2st_688 : acs := StartupHSMach.HSM.hole_st n2r_688 n2st_687.
Local Strategy expand [n2st_688].
Definition n2q_688 : plan := StartupHSMach.HSM.rest 1 n2q_687.
Local Strategy expand [n2q_688].
Lemma n2pc688 : n2r_688 = CErr 4 (PHandoff HZ) n2st_688.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_688)). Qed.
Lemma n2ln688 : StartupHSMach.HSM.lin 1 n2q_687 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e688 : CK 2674 n2st_687 n2q_687 = CK 2673 n2st_688 n2q_688.
Proof. pose proof n2pc688 as H0. unfold n2r_688 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2673 2674 None n2st_687 n2q_687 n2st_688 hz2 n2ln688 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_687) with n2q_688 in H. exact H. Qed.
Definition n2r_689 : cres := CK 2673 n2st_688 (StartupHSMach.HSM.cutl HZ 1 n2q_688).
Local Strategy expand [n2r_689].
Definition n2st_689 : acs := StartupHSMach.HSM.hole_st n2r_689 n2st_688.
Local Strategy expand [n2st_689].
Definition n2q_689 : plan := StartupHSMach.HSM.rest 1 n2q_688.
Local Strategy expand [n2q_689].
Lemma n2pc689 : n2r_689 = CErr 4 (PHandoff HZ) n2st_689.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_689)). Qed.
Lemma n2ln689 : StartupHSMach.HSM.lin 1 n2q_688 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e689 : CK 2673 n2st_688 n2q_688 = CK 2672 n2st_689 n2q_689.
Proof. pose proof n2pc689 as H0. unfold n2r_689 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2672 2673 None n2st_688 n2q_688 n2st_689 hz2 n2ln689 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_688) with n2q_689 in H. exact H. Qed.
Definition n2r_690 : cres := CK 2672 n2st_689 (StartupHSMach.HSM.cutl HZ 1 n2q_689).
Local Strategy expand [n2r_690].
Definition n2st_690 : acs := StartupHSMach.HSM.hole_st n2r_690 n2st_689.
Local Strategy expand [n2st_690].
Definition n2q_690 : plan := StartupHSMach.HSM.rest 1 n2q_689.
Local Strategy expand [n2q_690].
Lemma n2pc690 : n2r_690 = CErr 4 (PHandoff HZ) n2st_690.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_690)). Qed.
Lemma n2ln690 : StartupHSMach.HSM.lin 1 n2q_689 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e690 : CK 2672 n2st_689 n2q_689 = CK 2671 n2st_690 n2q_690.
Proof. pose proof n2pc690 as H0. unfold n2r_690 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2671 2672 None n2st_689 n2q_689 n2st_690 hz2 n2ln690 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_689) with n2q_690 in H. exact H. Qed.
Definition n2r_691 : cres := CK 2671 n2st_690 (StartupHSMach.HSM.cutl HZ 1 n2q_690).
Local Strategy expand [n2r_691].
Definition n2st_691 : acs := StartupHSMach.HSM.hole_st n2r_691 n2st_690.
Local Strategy expand [n2st_691].
Definition n2q_691 : plan := StartupHSMach.HSM.rest 1 n2q_690.
Local Strategy expand [n2q_691].
Lemma n2pc691 : n2r_691 = CErr 4 (PHandoff HZ) n2st_691.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_691)). Qed.
Lemma n2ln691 : StartupHSMach.HSM.lin 1 n2q_690 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e691 : CK 2671 n2st_690 n2q_690 = CK 2670 n2st_691 n2q_691.
Proof. pose proof n2pc691 as H0. unfold n2r_691 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2670 2671 None n2st_690 n2q_690 n2st_691 hz2 n2ln691 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_690) with n2q_691 in H. exact H. Qed.
Definition n2r_692 : cres := CK 2670 n2st_691 (StartupHSMach.HSM.cutl HZ 1 n2q_691).
Local Strategy expand [n2r_692].
Definition n2st_692 : acs := StartupHSMach.HSM.hole_st n2r_692 n2st_691.
Local Strategy expand [n2st_692].
Definition n2q_692 : plan := StartupHSMach.HSM.rest 1 n2q_691.
Local Strategy expand [n2q_692].
Lemma n2pc692 : n2r_692 = CErr 4 (PHandoff HZ) n2st_692.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_692)). Qed.
Lemma n2ln692 : StartupHSMach.HSM.lin 1 n2q_691 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e692 : CK 2670 n2st_691 n2q_691 = CK 2669 n2st_692 n2q_692.
Proof. pose proof n2pc692 as H0. unfold n2r_692 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2669 2670 None n2st_691 n2q_691 n2st_692 hz2 n2ln692 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_691) with n2q_692 in H. exact H. Qed.
Definition n2r_693 : cres := CK 2669 n2st_692 (StartupHSMach.HSM.cutl HZ 1 n2q_692).
Local Strategy expand [n2r_693].
Definition n2st_693 : acs := StartupHSMach.HSM.hole_st n2r_693 n2st_692.
Local Strategy expand [n2st_693].
Definition n2q_693 : plan := StartupHSMach.HSM.rest 1 n2q_692.
Local Strategy expand [n2q_693].
Lemma n2pc693 : n2r_693 = CErr 4 (PHandoff HZ) n2st_693.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_693)). Qed.
Lemma n2ln693 : StartupHSMach.HSM.lin 1 n2q_692 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e693 : CK 2669 n2st_692 n2q_692 = CK 2668 n2st_693 n2q_693.
Proof. pose proof n2pc693 as H0. unfold n2r_693 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2668 2669 None n2st_692 n2q_692 n2st_693 hz2 n2ln693 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_692) with n2q_693 in H. exact H. Qed.
Definition n2r_694 : cres := CK 2668 n2st_693 (StartupHSMach.HSM.cutl HZ 1 n2q_693).
Local Strategy expand [n2r_694].
Definition n2st_694 : acs := StartupHSMach.HSM.hole_st n2r_694 n2st_693.
Local Strategy expand [n2st_694].
Definition n2q_694 : plan := StartupHSMach.HSM.rest 1 n2q_693.
Local Strategy expand [n2q_694].
Lemma n2pc694 : n2r_694 = CErr 4 (PHandoff HZ) n2st_694.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_694)). Qed.
Lemma n2ln694 : StartupHSMach.HSM.lin 1 n2q_693 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e694 : CK 2668 n2st_693 n2q_693 = CK 2667 n2st_694 n2q_694.
Proof. pose proof n2pc694 as H0. unfold n2r_694 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2667 2668 None n2st_693 n2q_693 n2st_694 hz2 n2ln694 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_693) with n2q_694 in H. exact H. Qed.
Definition n2r_695 : cres := CK 2667 n2st_694 (StartupHSMach.HSM.cutl HZ 1 n2q_694).
Local Strategy expand [n2r_695].
Definition n2st_695 : acs := StartupHSMach.HSM.hole_st n2r_695 n2st_694.
Local Strategy expand [n2st_695].
Definition n2q_695 : plan := StartupHSMach.HSM.rest 1 n2q_694.
Local Strategy expand [n2q_695].
Lemma n2pc695 : n2r_695 = CErr 4 (PHandoff HZ) n2st_695.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_695)). Qed.
Lemma n2ln695 : StartupHSMach.HSM.lin 1 n2q_694 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e695 : CK 2667 n2st_694 n2q_694 = CK 2666 n2st_695 n2q_695.
Proof. pose proof n2pc695 as H0. unfold n2r_695 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2666 2667 None n2st_694 n2q_694 n2st_695 hz2 n2ln695 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_694) with n2q_695 in H. exact H. Qed.
Definition n2r_696 : cres := CK 2666 n2st_695 (StartupHSMach.HSM.cutl HZ 1 n2q_695).
Local Strategy expand [n2r_696].
Definition n2st_696 : acs := StartupHSMach.HSM.hole_st n2r_696 n2st_695.
Local Strategy expand [n2st_696].
Definition n2q_696 : plan := StartupHSMach.HSM.rest 1 n2q_695.
Local Strategy expand [n2q_696].
Lemma n2pc696 : n2r_696 = CErr 4 (PHandoff HZ) n2st_696.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_696)). Qed.
Lemma n2ln696 : StartupHSMach.HSM.lin 1 n2q_695 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e696 : CK 2666 n2st_695 n2q_695 = CK 2665 n2st_696 n2q_696.
Proof. pose proof n2pc696 as H0. unfold n2r_696 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2665 2666 None n2st_695 n2q_695 n2st_696 hz2 n2ln696 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_695) with n2q_696 in H. exact H. Qed.
Definition n2r_697 : cres := CK 2665 n2st_696 (StartupHSMach.HSM.cutl HZ 1 n2q_696).
Local Strategy expand [n2r_697].
Definition n2st_697 : acs := StartupHSMach.HSM.hole_st n2r_697 n2st_696.
Local Strategy expand [n2st_697].
Definition n2q_697 : plan := StartupHSMach.HSM.rest 1 n2q_696.
Local Strategy expand [n2q_697].
Lemma n2pc697 : n2r_697 = CErr 4 (PHandoff HZ) n2st_697.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_697)). Qed.
Lemma n2ln697 : StartupHSMach.HSM.lin 1 n2q_696 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e697 : CK 2665 n2st_696 n2q_696 = CK 2664 n2st_697 n2q_697.
Proof. pose proof n2pc697 as H0. unfold n2r_697 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2664 2665 None n2st_696 n2q_696 n2st_697 hz2 n2ln697 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_696) with n2q_697 in H. exact H. Qed.
Definition n2r_698 : cres := CK 2664 n2st_697 (StartupHSMach.HSM.cutl HZ 1 n2q_697).
Local Strategy expand [n2r_698].
Definition n2st_698 : acs := StartupHSMach.HSM.hole_st n2r_698 n2st_697.
Local Strategy expand [n2st_698].
Definition n2q_698 : plan := StartupHSMach.HSM.rest 1 n2q_697.
Local Strategy expand [n2q_698].
Lemma n2pc698 : n2r_698 = CErr 4 (PHandoff HZ) n2st_698.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_698)). Qed.
Lemma n2ln698 : StartupHSMach.HSM.lin 1 n2q_697 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e698 : CK 2664 n2st_697 n2q_697 = CK 2663 n2st_698 n2q_698.
Proof. pose proof n2pc698 as H0. unfold n2r_698 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2663 2664 None n2st_697 n2q_697 n2st_698 hz2 n2ln698 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_697) with n2q_698 in H. exact H. Qed.
Definition n2r_699 : cres := CK 2663 n2st_698 (StartupHSMach.HSM.cutl HZ 1 n2q_698).
Local Strategy expand [n2r_699].
Definition n2st_699 : acs := StartupHSMach.HSM.hole_st n2r_699 n2st_698.
Local Strategy expand [n2st_699].
Definition n2q_699 : plan := StartupHSMach.HSM.rest 1 n2q_698.
Local Strategy expand [n2q_699].
Lemma n2pc699 : n2r_699 = CErr 4 (PHandoff HZ) n2st_699.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_699)). Qed.
Lemma n2ln699 : StartupHSMach.HSM.lin 1 n2q_698 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e699 : CK 2663 n2st_698 n2q_698 = CK 2662 n2st_699 n2q_699.
Proof. pose proof n2pc699 as H0. unfold n2r_699 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2662 2663 None n2st_698 n2q_698 n2st_699 hz2 n2ln699 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_698) with n2q_699 in H. exact H. Qed.
Definition n2r_700 : cres := CK 2662 n2st_699 (StartupHSMach.HSM.cutl HZ 1 n2q_699).
Local Strategy expand [n2r_700].
Definition n2st_700 : acs := StartupHSMach.HSM.hole_st n2r_700 n2st_699.
Local Strategy expand [n2st_700].
Definition n2q_700 : plan := StartupHSMach.HSM.rest 1 n2q_699.
Local Strategy expand [n2q_700].
Lemma n2pc700 : n2r_700 = CErr 4 (PHandoff HZ) n2st_700.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_700)). Qed.
Lemma n2ln700 : StartupHSMach.HSM.lin 1 n2q_699 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e700 : CK 2662 n2st_699 n2q_699 = CK 2661 n2st_700 n2q_700.
Proof. pose proof n2pc700 as H0. unfold n2r_700 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2661 2662 None n2st_699 n2q_699 n2st_700 hz2 n2ln700 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_699) with n2q_700 in H. exact H. Qed.
Definition n2r_701 : cres := CK 2661 n2st_700 (StartupHSMach.HSM.cutl HZ 1 n2q_700).
Local Strategy expand [n2r_701].
Definition n2st_701 : acs := StartupHSMach.HSM.hole_st n2r_701 n2st_700.
Local Strategy expand [n2st_701].
Definition n2q_701 : plan := StartupHSMach.HSM.rest 1 n2q_700.
Local Strategy expand [n2q_701].
Lemma n2pc701 : n2r_701 = CErr 4 (PHandoff HZ) n2st_701.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_701)). Qed.
Lemma n2ln701 : StartupHSMach.HSM.lin 1 n2q_700 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e701 : CK 2661 n2st_700 n2q_700 = CK 2660 n2st_701 n2q_701.
Proof. pose proof n2pc701 as H0. unfold n2r_701 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2660 2661 None n2st_700 n2q_700 n2st_701 hz2 n2ln701 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_700) with n2q_701 in H. exact H. Qed.
Definition n2bc_702 := StartupHSRunCut.RCUT.rcut_bc n2st_701.
Local Strategy expand [n2bc_702].
Definition n2kx_702 := StartupHSRunCut.RCUT.rcut_kx n2st_701.
Local Strategy expand [n2kx_702].
Definition n2l_702_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_702 n2kx_702 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_701 ++ STOPS ASAN) 120 (StartupHSRunCut.RCUT.rcut_start n2st_701).
Local Strategy expand [n2l_702_1].
Lemma n2w702_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_702_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_702_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_702 n2kx_702 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_701 ++ STOPS ASAN) 120 n2l_702_1.
Local Strategy expand [n2l_702_2].
Lemma n2w702_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_702_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_702_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_702 n2kx_702 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_701 ++ STOPS ASAN) 120 n2l_702_2.
Local Strategy expand [n2l_702_3].
Lemma n2w702_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_702_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_702 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_702 n2kx_702 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_701 ++ STOPS ASAN) (BF - (120 + (120 + (120)))%nat) n2l_702_3.
Local Strategy expand [n2fs_702].
Lemma n2wf702 : StartupHSMach.HSM.warm_ss n2fs_702 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_702 : list sentry := StartupHSMach.HSM.cl_log n2fs_702.
Local Strategy expand [n2lg_702].
Lemma n2wg702 : StartupHSMach.HSM.warm_list n2lg_702 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_702_8].
Definition n2xc_702_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 7 8 (length n2lg_702)) n2xc_702_8.
Local Strategy expand [n2xc_702_7].
Lemma n2wx702_7 : StartupHSMach.HSM.warm_pair n2xc_702_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 6 8 (length n2lg_702)) n2xc_702_7.
Local Strategy expand [n2xc_702_6].
Lemma n2wx702_6 : StartupHSMach.HSM.warm_pair n2xc_702_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 5 8 (length n2lg_702)) n2xc_702_6.
Local Strategy expand [n2xc_702_5].
Lemma n2wx702_5 : StartupHSMach.HSM.warm_pair n2xc_702_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 4 8 (length n2lg_702)) n2xc_702_5.
Local Strategy expand [n2xc_702_4].
Lemma n2wx702_4 : StartupHSMach.HSM.warm_pair n2xc_702_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 3 8 (length n2lg_702)) n2xc_702_4.
Local Strategy expand [n2xc_702_3].
Lemma n2wx702_3 : StartupHSMach.HSM.warm_pair n2xc_702_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 2 8 (length n2lg_702)) n2xc_702_3.
Local Strategy expand [n2xc_702_2].
Lemma n2wx702_2 : StartupHSMach.HSM.warm_pair n2xc_702_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 1 8 (length n2lg_702)) n2xc_702_2.
Local Strategy expand [n2xc_702_1].
Lemma n2wx702_1 : StartupHSMach.HSM.warm_pair n2xc_702_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 0 8 (length n2lg_702)) n2xc_702_1.
Local Strategy expand [n2xc_702_0].
Lemma n2wx702_0 : StartupHSMach.HSM.warm_pair n2xc_702_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE702 : AxSymExec3B.AX2B.mk_stxs n2bc_702 n2lg_702 AxSymExec3B.AX2B.nt_empty = n2xc_702_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_702 n2lg_702 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_702 := StartupHSMach.HSM.cl_scan n2bc_702 n2fs_702 n2xc_702_0.
Local Strategy expand [n2sc_702].
Lemma n2ws702 : StartupHSMach.HSM.warm_pair n2sc_702 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_702 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_702)) (fst n2xc_702_0).
Local Strategy expand [n2gl_702].
Lemma n2wl702 : AsanStartupCertN2k.N2K.warm_pt n2gl_702 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 0 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 0 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_0].
Lemma n2we702_0 : StartupHSMach.HSM.warm_list n2en_702_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 1 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 1 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_1].
Lemma n2we702_1 : StartupHSMach.HSM.warm_list n2en_702_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 2 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 2 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_2].
Lemma n2we702_2 : StartupHSMach.HSM.warm_list n2en_702_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 3 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 3 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_3].
Lemma n2we702_3 : StartupHSMach.HSM.warm_list n2en_702_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 4 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 4 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_4].
Lemma n2we702_4 : StartupHSMach.HSM.warm_list n2en_702_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 5 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 5 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_5].
Lemma n2we702_5 : StartupHSMach.HSM.warm_list n2en_702_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 6 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 6 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_6].
Lemma n2we702_6 : StartupHSMach.HSM.warm_list n2en_702_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 7 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 7 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_7].
Lemma n2we702_7 : StartupHSMach.HSM.warm_list n2en_702_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 8 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 8 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_8].
Lemma n2we702_8 : StartupHSMach.HSM.warm_list n2en_702_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 9 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 9 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_9].
Lemma n2we702_9 : StartupHSMach.HSM.warm_list n2en_702_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 10 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 10 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_10].
Lemma n2we702_10 : StartupHSMach.HSM.warm_list n2en_702_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 11 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 11 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_11].
Lemma n2we702_11 : StartupHSMach.HSM.warm_list n2en_702_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 12 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 12 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_12].
Lemma n2we702_12 : StartupHSMach.HSM.warm_list n2en_702_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 13 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 13 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_13].
Lemma n2we702_13 : StartupHSMach.HSM.warm_list n2en_702_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 14 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 14 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_14].
Lemma n2we702_14 : StartupHSMach.HSM.warm_list n2en_702_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 15 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 15 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_15].
Lemma n2we702_15 : StartupHSMach.HSM.warm_list n2en_702_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702 : list kentry := concat [n2en_702_0; n2en_702_1; n2en_702_2; n2en_702_3; n2en_702_4; n2en_702_5; n2en_702_6; n2en_702_7; n2en_702_8; n2en_702_9; n2en_702_10; n2en_702_11; n2en_702_12; n2en_702_13; n2en_702_14; n2en_702_15].
Local Strategy expand [n2en_702].
Lemma n2eE702 : AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (s_know n2fs_702) (fst (fst n2sc_702)) = n2en_702.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_702 (fst n2xc_702_0) n2gl_702 (s_know n2fs_702) (fst (fst n2sc_702)) 16 eq_refl). reflexivity. Qed.
Definition n2st_702 : acs := StartupHSMach.HSM.cl_mk 453 n2st_701 n2fs_702 (StartupHSMach.HSM.cl_kn n2fs_702 n2lg_702 (StartupHSMach.HSM.cl_sp n2bc_702 n2xc_702_0) n2en_702).
Local Strategy expand [n2st_702].
Lemma n2wt702 : StartupHSMach.HSM.warm_acs n2st_702 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_702 : plan := StartupHSMach.HSM.rest 1 n2q_701.
Local Strategy expand [n2q_702].
Lemma n2gE702 : StartupHSMach.HSM.cl_log n2fs_702 = n2lg_702.
Proof. exact eq_refl. Qed.
Lemma n2xF702 : StartupHSMach.HSM.cl_stx n2bc_702 n2lg_702 = n2xc_702_0.
Proof. exact n2xE702. Qed.
Lemma n2sE702 : StartupHSMach.HSM.cl_scan n2bc_702 n2fs_702 n2xc_702_0 = n2sc_702.
Proof. exact eq_refl. Qed.
Lemma n2lE702 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_702)) (fst n2xc_702_0) = n2gl_702.
Proof. exact eq_refl. Qed.
Lemma n2eF702 : StartupHSMach.HSM.cl_en n2bc_702 n2fs_702 n2xc_702_0 (StartupHSMach.HSM.cl_scan n2bc_702 n2fs_702 n2xc_702_0) = n2en_702.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE702. rewrite n2lE702. exact n2eE702. Qed.
Lemma n2cc702 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_702 n2st_701 n2fs_702 = Some n2st_702.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_702 n2st_701 n2fs_702). rewrite n2gE702. rewrite n2xF702. rewrite n2eF702. exact eq_refl. Qed.
Lemma n2ra702 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_702 n2kx_702 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_701 ++ STOPS ASAN) (120 + (120 + (120)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_701) = n2l_702_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_702_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_702_2; reflexivity|]. unfold n2l_702_3; reflexivity. Qed.
Lemma n2bk702 : StartupHSRunCut.RCUT.rcut_bc n2st_701 = n2bc_702.
Proof. unfold n2bc_702. reflexivity. Qed.
Lemma n2kk702 : StartupHSRunCut.RCUT.rcut_kx n2st_701 = n2kx_702.
Proof. unfold n2kx_702. reflexivity. Qed.
Lemma n2qr702 : n2q_701 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_701) (AsanStartupCertNCm.NCM.pr_k n2q_701).
Proof. vm_cast_no_check (@eq_refl plan n2q_701). Qed.
Lemma n2fk702 : fresh_ok 453 n2st_701 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq702 : Nat.leb (120 + (120 + (120)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e702 : CK 2660 n2st_701 n2q_701 = CK 2659 n2st_702 n2q_702.
Proof. pose proof n2cc702 as H0. unfold n2fs_702 in H0. refine (eq_trans (f_equal (fun p => CK 2660 n2st_701 p) n2qr702) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2659 n2st_701 (AsanStartupCertNCm.NCM.pr_stops n2q_701) (AsanStartupCertNCm.NCM.pr_k n2q_701) (120 + (120 + (120)))%nat n2bc_702 n2kx_702 n2l_702_3 n2st_702 n2bk702 n2kk702 n2fk702 n2lq702 n2ra702 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_701) with n2q_702 in H. exact H. Qed.
Definition n2r_703 : cres := CK 2659 n2st_702 (StartupHSMach.HSM.cutl HZ 1 n2q_702).
Local Strategy expand [n2r_703].
Definition n2st_703 : acs := StartupHSMach.HSM.hole_st n2r_703 n2st_702.
Local Strategy expand [n2st_703].
Definition n2q_703 : plan := StartupHSMach.HSM.rest 1 n2q_702.
Local Strategy expand [n2q_703].
Lemma n2pc703 : n2r_703 = CErr 4 (PHandoff HZ) n2st_703.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_703)). Qed.
Lemma n2ln703 : StartupHSMach.HSM.lin 1 n2q_702 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e703 : CK 2659 n2st_702 n2q_702 = CK 2658 n2st_703 n2q_703.
Proof. pose proof n2pc703 as H0. unfold n2r_703 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2658 2659 None n2st_702 n2q_702 n2st_703 hz2 n2ln703 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_702) with n2q_703 in H. exact H. Qed.
Definition n2bc_704 := StartupHSRunCut.RCUT.rcut_bc n2st_703.
Local Strategy expand [n2bc_704].
Definition n2kx_704 := StartupHSRunCut.RCUT.rcut_kx n2st_703.
Local Strategy expand [n2kx_704].
Definition n2l_704_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_704 n2kx_704 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_703 ++ STOPS ASAN) 120 (StartupHSRunCut.RCUT.rcut_start n2st_703).
Local Strategy expand [n2l_704_1].
Lemma n2w704_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_704_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_704_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_704 n2kx_704 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_703 ++ STOPS ASAN) 120 n2l_704_1.
Local Strategy expand [n2l_704_2].
Lemma n2w704_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_704_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_704_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_704 n2kx_704 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_703 ++ STOPS ASAN) 120 n2l_704_2.
Local Strategy expand [n2l_704_3].
Lemma n2w704_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_704_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_704 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_704 n2kx_704 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_703 ++ STOPS ASAN) (BF - (120 + (120 + (120)))%nat) n2l_704_3.
Local Strategy expand [n2fs_704].
Lemma n2wf704 : StartupHSMach.HSM.warm_ss n2fs_704 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_704 : list sentry := StartupHSMach.HSM.cl_log n2fs_704.
Local Strategy expand [n2lg_704].
Lemma n2wg704 : StartupHSMach.HSM.warm_list n2lg_704 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_704_8].
Definition n2xc_704_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 7 8 (length n2lg_704)) n2xc_704_8.
Local Strategy expand [n2xc_704_7].
Lemma n2wx704_7 : StartupHSMach.HSM.warm_pair n2xc_704_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 6 8 (length n2lg_704)) n2xc_704_7.
Local Strategy expand [n2xc_704_6].
Lemma n2wx704_6 : StartupHSMach.HSM.warm_pair n2xc_704_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 5 8 (length n2lg_704)) n2xc_704_6.
Local Strategy expand [n2xc_704_5].
Lemma n2wx704_5 : StartupHSMach.HSM.warm_pair n2xc_704_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 4 8 (length n2lg_704)) n2xc_704_5.
Local Strategy expand [n2xc_704_4].
Lemma n2wx704_4 : StartupHSMach.HSM.warm_pair n2xc_704_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 3 8 (length n2lg_704)) n2xc_704_4.
Local Strategy expand [n2xc_704_3].
Lemma n2wx704_3 : StartupHSMach.HSM.warm_pair n2xc_704_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 2 8 (length n2lg_704)) n2xc_704_3.
Local Strategy expand [n2xc_704_2].
Lemma n2wx704_2 : StartupHSMach.HSM.warm_pair n2xc_704_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 1 8 (length n2lg_704)) n2xc_704_2.
Local Strategy expand [n2xc_704_1].
Lemma n2wx704_1 : StartupHSMach.HSM.warm_pair n2xc_704_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 0 8 (length n2lg_704)) n2xc_704_1.
Local Strategy expand [n2xc_704_0].
Lemma n2wx704_0 : StartupHSMach.HSM.warm_pair n2xc_704_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE704 : AxSymExec3B.AX2B.mk_stxs n2bc_704 n2lg_704 AxSymExec3B.AX2B.nt_empty = n2xc_704_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_704 n2lg_704 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_704 := StartupHSMach.HSM.cl_scan n2bc_704 n2fs_704 n2xc_704_0.
Local Strategy expand [n2sc_704].
Lemma n2ws704 : StartupHSMach.HSM.warm_pair n2sc_704 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_704 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_704)) (fst n2xc_704_0).
Local Strategy expand [n2gl_704].
Lemma n2wl704 : AsanStartupCertN2k.N2K.warm_pt n2gl_704 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 0 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 0 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_0].
Lemma n2we704_0 : StartupHSMach.HSM.warm_list n2en_704_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 1 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 1 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_1].
Lemma n2we704_1 : StartupHSMach.HSM.warm_list n2en_704_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 2 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 2 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_2].
Lemma n2we704_2 : StartupHSMach.HSM.warm_list n2en_704_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 3 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 3 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_3].
Lemma n2we704_3 : StartupHSMach.HSM.warm_list n2en_704_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 4 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 4 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_4].
Lemma n2we704_4 : StartupHSMach.HSM.warm_list n2en_704_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 5 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 5 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_5].
Lemma n2we704_5 : StartupHSMach.HSM.warm_list n2en_704_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 6 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 6 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_6].
Lemma n2we704_6 : StartupHSMach.HSM.warm_list n2en_704_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 7 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 7 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_7].
Lemma n2we704_7 : StartupHSMach.HSM.warm_list n2en_704_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 8 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 8 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_8].
Lemma n2we704_8 : StartupHSMach.HSM.warm_list n2en_704_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 9 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 9 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_9].
Lemma n2we704_9 : StartupHSMach.HSM.warm_list n2en_704_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 10 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 10 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_10].
Lemma n2we704_10 : StartupHSMach.HSM.warm_list n2en_704_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 11 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 11 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_11].
Lemma n2we704_11 : StartupHSMach.HSM.warm_list n2en_704_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 12 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 12 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_12].
Lemma n2we704_12 : StartupHSMach.HSM.warm_list n2en_704_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 13 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 13 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_13].
Lemma n2we704_13 : StartupHSMach.HSM.warm_list n2en_704_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 14 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 14 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_14].
Lemma n2we704_14 : StartupHSMach.HSM.warm_list n2en_704_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 15 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 15 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_15].
Lemma n2we704_15 : StartupHSMach.HSM.warm_list n2en_704_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704 : list kentry := concat [n2en_704_0; n2en_704_1; n2en_704_2; n2en_704_3; n2en_704_4; n2en_704_5; n2en_704_6; n2en_704_7; n2en_704_8; n2en_704_9; n2en_704_10; n2en_704_11; n2en_704_12; n2en_704_13; n2en_704_14; n2en_704_15].
Local Strategy expand [n2en_704].
Lemma n2eE704 : AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (s_know n2fs_704) (fst (fst n2sc_704)) = n2en_704.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_704 (fst n2xc_704_0) n2gl_704 (s_know n2fs_704) (fst (fst n2sc_704)) 16 eq_refl). reflexivity. Qed.
Definition n2st_704 : acs := StartupHSMach.HSM.cl_mk 453 n2st_703 n2fs_704 (StartupHSMach.HSM.cl_kn n2fs_704 n2lg_704 (StartupHSMach.HSM.cl_sp n2bc_704 n2xc_704_0) n2en_704).
Local Strategy expand [n2st_704].
Lemma n2wt704 : StartupHSMach.HSM.warm_acs n2st_704 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_704 : plan := StartupHSMach.HSM.rest 1 n2q_703.
Local Strategy expand [n2q_704].
Lemma n2gE704 : StartupHSMach.HSM.cl_log n2fs_704 = n2lg_704.
Proof. exact eq_refl. Qed.
Lemma n2xF704 : StartupHSMach.HSM.cl_stx n2bc_704 n2lg_704 = n2xc_704_0.
Proof. exact n2xE704. Qed.
Lemma n2sE704 : StartupHSMach.HSM.cl_scan n2bc_704 n2fs_704 n2xc_704_0 = n2sc_704.
Proof. exact eq_refl. Qed.
Lemma n2lE704 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_704)) (fst n2xc_704_0) = n2gl_704.
Proof. exact eq_refl. Qed.
Lemma n2eF704 : StartupHSMach.HSM.cl_en n2bc_704 n2fs_704 n2xc_704_0 (StartupHSMach.HSM.cl_scan n2bc_704 n2fs_704 n2xc_704_0) = n2en_704.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE704. rewrite n2lE704. exact n2eE704. Qed.
Lemma n2cc704 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_704 n2st_703 n2fs_704 = Some n2st_704.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_704 n2st_703 n2fs_704). rewrite n2gE704. rewrite n2xF704. rewrite n2eF704. exact eq_refl. Qed.
Lemma n2ra704 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_704 n2kx_704 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_703 ++ STOPS ASAN) (120 + (120 + (120)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_703) = n2l_704_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_704_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_704_2; reflexivity|]. unfold n2l_704_3; reflexivity. Qed.
Lemma n2bk704 : StartupHSRunCut.RCUT.rcut_bc n2st_703 = n2bc_704.
Proof. unfold n2bc_704. reflexivity. Qed.
Lemma n2kk704 : StartupHSRunCut.RCUT.rcut_kx n2st_703 = n2kx_704.
Proof. unfold n2kx_704. reflexivity. Qed.
Lemma n2qr704 : n2q_703 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_703) (AsanStartupCertNCm.NCM.pr_k n2q_703).
Proof. vm_cast_no_check (@eq_refl plan n2q_703). Qed.
Lemma n2fk704 : fresh_ok 453 n2st_703 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq704 : Nat.leb (120 + (120 + (120)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e704 : CK 2658 n2st_703 n2q_703 = CK 2657 n2st_704 n2q_704.
Proof. pose proof n2cc704 as H0. unfold n2fs_704 in H0. refine (eq_trans (f_equal (fun p => CK 2658 n2st_703 p) n2qr704) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2657 n2st_703 (AsanStartupCertNCm.NCM.pr_stops n2q_703) (AsanStartupCertNCm.NCM.pr_k n2q_703) (120 + (120 + (120)))%nat n2bc_704 n2kx_704 n2l_704_3 n2st_704 n2bk704 n2kk704 n2fk704 n2lq704 n2ra704 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_703) with n2q_704 in H. exact H. Qed.
Definition n2r_705 : cres := CK 2657 n2st_704 (StartupHSMach.HSM.cutl HZ 1 n2q_704).
Local Strategy expand [n2r_705].
Definition n2st_705 : acs := StartupHSMach.HSM.hole_st n2r_705 n2st_704.
Local Strategy expand [n2st_705].
Definition n2q_705 : plan := StartupHSMach.HSM.rest 1 n2q_704.
Local Strategy expand [n2q_705].
Lemma n2pc705 : n2r_705 = CErr 4 (PHandoff HZ) n2st_705.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_705)). Qed.
Lemma n2ln705 : StartupHSMach.HSM.lin 1 n2q_704 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e705 : CK 2657 n2st_704 n2q_704 = CK 2656 n2st_705 n2q_705.
Proof. pose proof n2pc705 as H0. unfold n2r_705 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2656 2657 None n2st_704 n2q_704 n2st_705 hz2 n2ln705 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_704) with n2q_705 in H. exact H. Qed.
Definition n2r_706 : cres := CK 2656 n2st_705 (StartupHSMach.HSM.cutl HZ 1 n2q_705).
Local Strategy expand [n2r_706].
Definition n2st_706 : acs := StartupHSMach.HSM.hole_st n2r_706 n2st_705.
Local Strategy expand [n2st_706].
Definition n2q_706 : plan := StartupHSMach.HSM.rest 1 n2q_705.
Local Strategy expand [n2q_706].
Lemma n2pc706 : n2r_706 = CErr 4 (PHandoff HZ) n2st_706.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_706)). Qed.
Lemma n2ln706 : StartupHSMach.HSM.lin 1 n2q_705 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e706 : CK 2656 n2st_705 n2q_705 = CK 2655 n2st_706 n2q_706.
Proof. pose proof n2pc706 as H0. unfold n2r_706 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2655 2656 None n2st_705 n2q_705 n2st_706 hz2 n2ln706 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_705) with n2q_706 in H. exact H. Qed.
Definition n2r_707 : cres := CK 2655 n2st_706 (StartupHSMach.HSM.cutl HZ 1 n2q_706).
Local Strategy expand [n2r_707].
Definition n2st_707 : acs := StartupHSMach.HSM.hole_st n2r_707 n2st_706.
Local Strategy expand [n2st_707].
Definition n2q_707 : plan := StartupHSMach.HSM.rest 1 n2q_706.
Local Strategy expand [n2q_707].
Lemma n2pc707 : n2r_707 = CErr 4 (PHandoff HZ) n2st_707.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_707)). Qed.
Lemma n2ln707 : StartupHSMach.HSM.lin 1 n2q_706 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e707 : CK 2655 n2st_706 n2q_706 = CK 2654 n2st_707 n2q_707.
Proof. pose proof n2pc707 as H0. unfold n2r_707 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2654 2655 None n2st_706 n2q_706 n2st_707 hz2 n2ln707 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_706) with n2q_707 in H. exact H. Qed.
Definition n2r_708 : cres := CK 2654 n2st_707 (StartupHSMach.HSM.cutl HZ 1 n2q_707).
Local Strategy expand [n2r_708].
Definition n2st_708 : acs := StartupHSMach.HSM.hole_st n2r_708 n2st_707.
Local Strategy expand [n2st_708].
Definition n2q_708 : plan := StartupHSMach.HSM.rest 1 n2q_707.
Local Strategy expand [n2q_708].
Lemma n2pc708 : n2r_708 = CErr 4 (PHandoff HZ) n2st_708.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_708)). Qed.
Lemma n2ln708 : StartupHSMach.HSM.lin 1 n2q_707 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e708 : CK 2654 n2st_707 n2q_707 = CK 2653 n2st_708 n2q_708.
Proof. pose proof n2pc708 as H0. unfold n2r_708 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2653 2654 None n2st_707 n2q_707 n2st_708 hz2 n2ln708 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_707) with n2q_708 in H. exact H. Qed.
Definition n2r_709 : cres := CK 2653 n2st_708 (StartupHSMach.HSM.cutl HZ 1 n2q_708).
Local Strategy expand [n2r_709].
Definition n2st_709 : acs := StartupHSMach.HSM.hole_st n2r_709 n2st_708.
Local Strategy expand [n2st_709].
Definition n2q_709 : plan := StartupHSMach.HSM.rest 1 n2q_708.
Local Strategy expand [n2q_709].
Lemma n2pc709 : n2r_709 = CErr 4 (PHandoff HZ) n2st_709.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_709)). Qed.
Lemma n2ln709 : StartupHSMach.HSM.lin 1 n2q_708 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e709 : CK 2653 n2st_708 n2q_708 = CK 2652 n2st_709 n2q_709.
Proof. pose proof n2pc709 as H0. unfold n2r_709 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2652 2653 None n2st_708 n2q_708 n2st_709 hz2 n2ln709 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_708) with n2q_709 in H. exact H. Qed.
Definition n2r_710 : cres := CK 2652 n2st_709 (StartupHSMach.HSM.cutl HZ 1 n2q_709).
Local Strategy expand [n2r_710].
Definition n2st_710 : acs := StartupHSMach.HSM.hole_st n2r_710 n2st_709.
Local Strategy expand [n2st_710].
Definition n2q_710 : plan := StartupHSMach.HSM.rest 1 n2q_709.
Local Strategy expand [n2q_710].
Lemma n2pc710 : n2r_710 = CErr 4 (PHandoff HZ) n2st_710.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_710)). Qed.
Lemma n2ln710 : StartupHSMach.HSM.lin 1 n2q_709 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e710 : CK 2652 n2st_709 n2q_709 = CK 2651 n2st_710 n2q_710.
Proof. pose proof n2pc710 as H0. unfold n2r_710 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2651 2652 None n2st_709 n2q_709 n2st_710 hz2 n2ln710 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_709) with n2q_710 in H. exact H. Qed.
Definition n2r_711 : cres := CK 2651 n2st_710 (StartupHSMach.HSM.cutl HZ 1 n2q_710).
Local Strategy expand [n2r_711].
Definition n2st_711 : acs := StartupHSMach.HSM.hole_st n2r_711 n2st_710.
Local Strategy expand [n2st_711].
Definition n2q_711 : plan := StartupHSMach.HSM.rest 1 n2q_710.
Local Strategy expand [n2q_711].
Lemma n2pc711 : n2r_711 = CErr 4 (PHandoff HZ) n2st_711.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_711)). Qed.
Lemma n2ln711 : StartupHSMach.HSM.lin 1 n2q_710 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e711 : CK 2651 n2st_710 n2q_710 = CK 2650 n2st_711 n2q_711.
Proof. pose proof n2pc711 as H0. unfold n2r_711 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2650 2651 None n2st_710 n2q_710 n2st_711 hz2 n2ln711 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_710) with n2q_711 in H. exact H. Qed.
Definition n2r_712 : cres := CK 2650 n2st_711 (StartupHSMach.HSM.cutl HZ 1 n2q_711).
Local Strategy expand [n2r_712].
Definition n2st_712 : acs := StartupHSMach.HSM.hole_st n2r_712 n2st_711.
Local Strategy expand [n2st_712].
Definition n2q_712 : plan := StartupHSMach.HSM.rest 1 n2q_711.
Local Strategy expand [n2q_712].
Lemma n2pc712 : n2r_712 = CErr 4 (PHandoff HZ) n2st_712.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_712)). Qed.
Lemma n2ln712 : StartupHSMach.HSM.lin 1 n2q_711 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e712 : CK 2650 n2st_711 n2q_711 = CK 2649 n2st_712 n2q_712.
Proof. pose proof n2pc712 as H0. unfold n2r_712 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2649 2650 None n2st_711 n2q_711 n2st_712 hz2 n2ln712 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_711) with n2q_712 in H. exact H. Qed.
Definition n2r_713 : cres := CK 2649 n2st_712 (StartupHSMach.HSM.cutl HZ 1 n2q_712).
Local Strategy expand [n2r_713].
Definition n2st_713 : acs := StartupHSMach.HSM.hole_st n2r_713 n2st_712.
Local Strategy expand [n2st_713].
Definition n2q_713 : plan := StartupHSMach.HSM.rest 1 n2q_712.
Local Strategy expand [n2q_713].
Lemma n2pc713 : n2r_713 = CErr 4 (PHandoff HZ) n2st_713.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_713)). Qed.
Lemma n2ln713 : StartupHSMach.HSM.lin 1 n2q_712 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e713 : CK 2649 n2st_712 n2q_712 = CK 2648 n2st_713 n2q_713.
Proof. pose proof n2pc713 as H0. unfold n2r_713 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2648 2649 None n2st_712 n2q_712 n2st_713 hz2 n2ln713 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_712) with n2q_713 in H. exact H. Qed.
Definition n2r_714 : cres := CK 2648 n2st_713 (StartupHSMach.HSM.cutl HZ 1 n2q_713).
Local Strategy expand [n2r_714].
Definition n2st_714 : acs := StartupHSMach.HSM.hole_st n2r_714 n2st_713.
Local Strategy expand [n2st_714].
Definition n2q_714 : plan := StartupHSMach.HSM.rest 1 n2q_713.
Local Strategy expand [n2q_714].
Lemma n2pc714 : n2r_714 = CErr 4 (PHandoff HZ) n2st_714.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_714)). Qed.
Lemma n2ln714 : StartupHSMach.HSM.lin 1 n2q_713 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e714 : CK 2648 n2st_713 n2q_713 = CK 2647 n2st_714 n2q_714.
Proof. pose proof n2pc714 as H0. unfold n2r_714 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2647 2648 None n2st_713 n2q_713 n2st_714 hz2 n2ln714 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_713) with n2q_714 in H. exact H. Qed.
Definition n2r_715 : cres := CK 2647 n2st_714 (StartupHSMach.HSM.cutl HZ 1 n2q_714).
Local Strategy expand [n2r_715].
Definition n2st_715 : acs := StartupHSMach.HSM.hole_st n2r_715 n2st_714.
Local Strategy expand [n2st_715].
Definition n2q_715 : plan := StartupHSMach.HSM.rest 1 n2q_714.
Local Strategy expand [n2q_715].
Lemma n2pc715 : n2r_715 = CErr 4 (PHandoff HZ) n2st_715.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_715)). Qed.
Lemma n2ln715 : StartupHSMach.HSM.lin 1 n2q_714 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e715 : CK 2647 n2st_714 n2q_714 = CK 2646 n2st_715 n2q_715.
Proof. pose proof n2pc715 as H0. unfold n2r_715 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2646 2647 None n2st_714 n2q_714 n2st_715 hz2 n2ln715 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_714) with n2q_715 in H. exact H. Qed.
Definition n2r_716 : cres := CK 2646 n2st_715 (StartupHSMach.HSM.cutl HZ 1 n2q_715).
Local Strategy expand [n2r_716].
Definition n2st_716 : acs := StartupHSMach.HSM.hole_st n2r_716 n2st_715.
Local Strategy expand [n2st_716].
Definition n2q_716 : plan := StartupHSMach.HSM.rest 1 n2q_715.
Local Strategy expand [n2q_716].
Lemma n2pc716 : n2r_716 = CErr 4 (PHandoff HZ) n2st_716.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_716)). Qed.
Lemma n2ln716 : StartupHSMach.HSM.lin 1 n2q_715 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e716 : CK 2646 n2st_715 n2q_715 = CK 2645 n2st_716 n2q_716.
Proof. pose proof n2pc716 as H0. unfold n2r_716 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2645 2646 None n2st_715 n2q_715 n2st_716 hz2 n2ln716 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_715) with n2q_716 in H. exact H. Qed.
Definition n2r_717 : cres := CK 2645 n2st_716 (StartupHSMach.HSM.cutl HZ 1 n2q_716).
Local Strategy expand [n2r_717].
Definition n2st_717 : acs := StartupHSMach.HSM.hole_st n2r_717 n2st_716.
Local Strategy expand [n2st_717].
Definition n2q_717 : plan := StartupHSMach.HSM.rest 1 n2q_716.
Local Strategy expand [n2q_717].
Lemma n2pc717 : n2r_717 = CErr 4 (PHandoff HZ) n2st_717.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_717)). Qed.
Lemma n2ln717 : StartupHSMach.HSM.lin 1 n2q_716 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e717 : CK 2645 n2st_716 n2q_716 = CK 2644 n2st_717 n2q_717.
Proof. pose proof n2pc717 as H0. unfold n2r_717 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2644 2645 None n2st_716 n2q_716 n2st_717 hz2 n2ln717 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_716) with n2q_717 in H. exact H. Qed.
Definition n2r_718 : cres := CK 2644 n2st_717 (StartupHSMach.HSM.cutl HZ 1 n2q_717).
Local Strategy expand [n2r_718].
Definition n2st_718 : acs := StartupHSMach.HSM.hole_st n2r_718 n2st_717.
Local Strategy expand [n2st_718].
Definition n2q_718 : plan := StartupHSMach.HSM.rest 1 n2q_717.
Local Strategy expand [n2q_718].
Lemma n2pc718 : n2r_718 = CErr 4 (PHandoff HZ) n2st_718.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_718)). Qed.
Lemma n2ln718 : StartupHSMach.HSM.lin 1 n2q_717 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e718 : CK 2644 n2st_717 n2q_717 = CK 2643 n2st_718 n2q_718.
Proof. pose proof n2pc718 as H0. unfold n2r_718 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2643 2644 None n2st_717 n2q_717 n2st_718 hz2 n2ln718 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_717) with n2q_718 in H. exact H. Qed.
Definition n2r_719 : cres := CK 2643 n2st_718 (StartupHSMach.HSM.cutl HZ 1 n2q_718).
Local Strategy expand [n2r_719].
Definition n2st_719 : acs := StartupHSMach.HSM.hole_st n2r_719 n2st_718.
Local Strategy expand [n2st_719].
Definition n2q_719 : plan := StartupHSMach.HSM.rest 1 n2q_718.
Local Strategy expand [n2q_719].
Lemma n2pc719 : n2r_719 = CErr 4 (PHandoff HZ) n2st_719.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_719)). Qed.
Lemma n2ln719 : StartupHSMach.HSM.lin 1 n2q_718 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e719 : CK 2643 n2st_718 n2q_718 = CK 2642 n2st_719 n2q_719.
Proof. pose proof n2pc719 as H0. unfold n2r_719 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2642 2643 None n2st_718 n2q_718 n2st_719 hz2 n2ln719 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_718) with n2q_719 in H. exact H. Qed.
Definition n2r_720 : cres := CK 2642 n2st_719 (StartupHSMach.HSM.cutl HZ 1 n2q_719).
Local Strategy expand [n2r_720].
Definition n2st_720 : acs := StartupHSMach.HSM.hole_st n2r_720 n2st_719.
Local Strategy expand [n2st_720].
Definition n2q_720 : plan := StartupHSMach.HSM.rest 1 n2q_719.
Local Strategy expand [n2q_720].
Lemma n2pc720 : n2r_720 = CErr 4 (PHandoff HZ) n2st_720.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_720)). Qed.
Lemma n2ln720 : StartupHSMach.HSM.lin 1 n2q_719 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e720 : CK 2642 n2st_719 n2q_719 = CK 2641 n2st_720 n2q_720.
Proof. pose proof n2pc720 as H0. unfold n2r_720 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2641 2642 None n2st_719 n2q_719 n2st_720 hz2 n2ln720 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_719) with n2q_720 in H. exact H. Qed.
Definition n2r_721 : cres := CK 2641 n2st_720 (StartupHSMach.HSM.cutl HZ 1 n2q_720).
Local Strategy expand [n2r_721].
Definition n2st_721 : acs := StartupHSMach.HSM.hole_st n2r_721 n2st_720.
Local Strategy expand [n2st_721].
Definition n2q_721 : plan := StartupHSMach.HSM.rest 1 n2q_720.
Local Strategy expand [n2q_721].
Lemma n2pc721 : n2r_721 = CErr 4 (PHandoff HZ) n2st_721.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_721)). Qed.
Lemma n2ln721 : StartupHSMach.HSM.lin 1 n2q_720 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e721 : CK 2641 n2st_720 n2q_720 = CK 2640 n2st_721 n2q_721.
Proof. pose proof n2pc721 as H0. unfold n2r_721 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2640 2641 None n2st_720 n2q_720 n2st_721 hz2 n2ln721 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_720) with n2q_721 in H. exact H. Qed.
Definition n2r_722 : cres := CK 2640 n2st_721 (StartupHSMach.HSM.cutl HZ 1 n2q_721).
Local Strategy expand [n2r_722].
Definition n2st_722 : acs := StartupHSMach.HSM.hole_st n2r_722 n2st_721.
Local Strategy expand [n2st_722].
Definition n2q_722 : plan := StartupHSMach.HSM.rest 1 n2q_721.
Local Strategy expand [n2q_722].
Lemma n2pc722 : n2r_722 = CErr 4 (PHandoff HZ) n2st_722.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_722)). Qed.
Lemma n2ln722 : StartupHSMach.HSM.lin 1 n2q_721 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e722 : CK 2640 n2st_721 n2q_721 = CK 2639 n2st_722 n2q_722.
Proof. pose proof n2pc722 as H0. unfold n2r_722 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2639 2640 None n2st_721 n2q_721 n2st_722 hz2 n2ln722 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_721) with n2q_722 in H. exact H. Qed.
Definition n2r_723 : cres := CK 2639 n2st_722 (StartupHSMach.HSM.cutl HZ 1 n2q_722).
Local Strategy expand [n2r_723].
Definition n2st_723 : acs := StartupHSMach.HSM.hole_st n2r_723 n2st_722.
Local Strategy expand [n2st_723].
Definition n2q_723 : plan := StartupHSMach.HSM.rest 1 n2q_722.
Local Strategy expand [n2q_723].
Lemma n2pc723 : n2r_723 = CErr 4 (PHandoff HZ) n2st_723.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_723)). Qed.
Lemma n2ln723 : StartupHSMach.HSM.lin 1 n2q_722 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e723 : CK 2639 n2st_722 n2q_722 = CK 2638 n2st_723 n2q_723.
Proof. pose proof n2pc723 as H0. unfold n2r_723 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2638 2639 None n2st_722 n2q_722 n2st_723 hz2 n2ln723 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_722) with n2q_723 in H. exact H. Qed.
Definition n2bc_724 := StartupHSRunCut.RCUT.rcut_bc n2st_723.
Local Strategy expand [n2bc_724].
Definition n2kx_724 := StartupHSRunCut.RCUT.rcut_kx n2st_723.
Local Strategy expand [n2kx_724].
Definition n2l_724_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_724 n2kx_724 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_723 ++ STOPS ASAN) 300 (StartupHSRunCut.RCUT.rcut_start n2st_723).
Local Strategy expand [n2l_724_1].
Lemma n2w724_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_724_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_724_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_724 n2kx_724 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_723 ++ STOPS ASAN) 300 n2l_724_1.
Local Strategy expand [n2l_724_2].
Lemma n2w724_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_724_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_724_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_724 n2kx_724 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_723 ++ STOPS ASAN) 300 n2l_724_2.
Local Strategy expand [n2l_724_3].
Lemma n2w724_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_724_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_724_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_724 n2kx_724 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_723 ++ STOPS ASAN) 300 n2l_724_3.
Local Strategy expand [n2l_724_4].
Lemma n2w724_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_724_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_724 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_724 n2kx_724 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_723 ++ STOPS ASAN) (BF - (300 + (300 + (300 + (300))))%nat) n2l_724_4.
Local Strategy expand [n2fs_724].
Lemma n2wf724 : StartupHSMach.HSM.warm_ss n2fs_724 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_724 : list sentry := StartupHSMach.HSM.cl_log n2fs_724.
Local Strategy expand [n2lg_724].
Lemma n2wg724 : StartupHSMach.HSM.warm_list n2lg_724 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_724_8].
Definition n2xc_724_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 7 8 (length n2lg_724)) n2xc_724_8.
Local Strategy expand [n2xc_724_7].
Lemma n2wx724_7 : StartupHSMach.HSM.warm_pair n2xc_724_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 6 8 (length n2lg_724)) n2xc_724_7.
Local Strategy expand [n2xc_724_6].
Lemma n2wx724_6 : StartupHSMach.HSM.warm_pair n2xc_724_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 5 8 (length n2lg_724)) n2xc_724_6.
Local Strategy expand [n2xc_724_5].
Lemma n2wx724_5 : StartupHSMach.HSM.warm_pair n2xc_724_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 4 8 (length n2lg_724)) n2xc_724_5.
Local Strategy expand [n2xc_724_4].
Lemma n2wx724_4 : StartupHSMach.HSM.warm_pair n2xc_724_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 3 8 (length n2lg_724)) n2xc_724_4.
Local Strategy expand [n2xc_724_3].
Lemma n2wx724_3 : StartupHSMach.HSM.warm_pair n2xc_724_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 2 8 (length n2lg_724)) n2xc_724_3.
Local Strategy expand [n2xc_724_2].
Lemma n2wx724_2 : StartupHSMach.HSM.warm_pair n2xc_724_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 1 8 (length n2lg_724)) n2xc_724_2.
Local Strategy expand [n2xc_724_1].
Lemma n2wx724_1 : StartupHSMach.HSM.warm_pair n2xc_724_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 0 8 (length n2lg_724)) n2xc_724_1.
Local Strategy expand [n2xc_724_0].
Lemma n2wx724_0 : StartupHSMach.HSM.warm_pair n2xc_724_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE724 : AxSymExec3B.AX2B.mk_stxs n2bc_724 n2lg_724 AxSymExec3B.AX2B.nt_empty = n2xc_724_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_724 n2lg_724 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_724 := StartupHSMach.HSM.cl_scan n2bc_724 n2fs_724 n2xc_724_0.
Local Strategy expand [n2sc_724].
Lemma n2ws724 : StartupHSMach.HSM.warm_pair n2sc_724 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_724 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_724)) (fst n2xc_724_0).
Local Strategy expand [n2gl_724].
Lemma n2wl724 : AsanStartupCertN2k.N2K.warm_pt n2gl_724 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 0 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 0 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_0].
Lemma n2we724_0 : StartupHSMach.HSM.warm_list n2en_724_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 1 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 1 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_1].
Lemma n2we724_1 : StartupHSMach.HSM.warm_list n2en_724_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 2 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 2 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_2].
Lemma n2we724_2 : StartupHSMach.HSM.warm_list n2en_724_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 3 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 3 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_3].
Lemma n2we724_3 : StartupHSMach.HSM.warm_list n2en_724_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 4 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 4 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_4].
Lemma n2we724_4 : StartupHSMach.HSM.warm_list n2en_724_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 5 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 5 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_5].
Lemma n2we724_5 : StartupHSMach.HSM.warm_list n2en_724_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 6 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 6 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_6].
Lemma n2we724_6 : StartupHSMach.HSM.warm_list n2en_724_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 7 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 7 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_7].
Lemma n2we724_7 : StartupHSMach.HSM.warm_list n2en_724_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 8 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 8 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_8].
Lemma n2we724_8 : StartupHSMach.HSM.warm_list n2en_724_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 9 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 9 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_9].
Lemma n2we724_9 : StartupHSMach.HSM.warm_list n2en_724_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 10 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 10 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_10].
Lemma n2we724_10 : StartupHSMach.HSM.warm_list n2en_724_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 11 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 11 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_11].
Lemma n2we724_11 : StartupHSMach.HSM.warm_list n2en_724_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 12 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 12 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_12].
Lemma n2we724_12 : StartupHSMach.HSM.warm_list n2en_724_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 13 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 13 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_13].
Lemma n2we724_13 : StartupHSMach.HSM.warm_list n2en_724_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 14 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 14 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_14].
Lemma n2we724_14 : StartupHSMach.HSM.warm_list n2en_724_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 15 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 15 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_15].
Lemma n2we724_15 : StartupHSMach.HSM.warm_list n2en_724_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724 : list kentry := concat [n2en_724_0; n2en_724_1; n2en_724_2; n2en_724_3; n2en_724_4; n2en_724_5; n2en_724_6; n2en_724_7; n2en_724_8; n2en_724_9; n2en_724_10; n2en_724_11; n2en_724_12; n2en_724_13; n2en_724_14; n2en_724_15].
Local Strategy expand [n2en_724].
Lemma n2eE724 : AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (s_know n2fs_724) (fst (fst n2sc_724)) = n2en_724.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_724 (fst n2xc_724_0) n2gl_724 (s_know n2fs_724) (fst (fst n2sc_724)) 16 eq_refl). reflexivity. Qed.
Definition n2st_724 : acs := StartupHSMach.HSM.cl_mk 453 n2st_723 n2fs_724 (StartupHSMach.HSM.cl_kn n2fs_724 n2lg_724 (StartupHSMach.HSM.cl_sp n2bc_724 n2xc_724_0) n2en_724).
Local Strategy expand [n2st_724].
Lemma n2wt724 : StartupHSMach.HSM.warm_acs n2st_724 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_724 : plan := StartupHSMach.HSM.rest 1 n2q_723.
Local Strategy expand [n2q_724].
Lemma n2gE724 : StartupHSMach.HSM.cl_log n2fs_724 = n2lg_724.
Proof. exact eq_refl. Qed.
Lemma n2xF724 : StartupHSMach.HSM.cl_stx n2bc_724 n2lg_724 = n2xc_724_0.
Proof. exact n2xE724. Qed.
Lemma n2sE724 : StartupHSMach.HSM.cl_scan n2bc_724 n2fs_724 n2xc_724_0 = n2sc_724.
Proof. exact eq_refl. Qed.
Lemma n2lE724 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_724)) (fst n2xc_724_0) = n2gl_724.
Proof. exact eq_refl. Qed.
Lemma n2eF724 : StartupHSMach.HSM.cl_en n2bc_724 n2fs_724 n2xc_724_0 (StartupHSMach.HSM.cl_scan n2bc_724 n2fs_724 n2xc_724_0) = n2en_724.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE724. rewrite n2lE724. exact n2eE724. Qed.
Lemma n2cc724 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_724 n2st_723 n2fs_724 = Some n2st_724.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_724 n2st_723 n2fs_724). rewrite n2gE724. rewrite n2xF724. rewrite n2eF724. exact eq_refl. Qed.
Lemma n2ra724 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_724 n2kx_724 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_723 ++ STOPS ASAN) (300 + (300 + (300 + (300))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_723) = n2l_724_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_724_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_724_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_724_3; reflexivity|]. unfold n2l_724_4; reflexivity. Qed.
Lemma n2bk724 : StartupHSRunCut.RCUT.rcut_bc n2st_723 = n2bc_724.
Proof. unfold n2bc_724. reflexivity. Qed.
Lemma n2kk724 : StartupHSRunCut.RCUT.rcut_kx n2st_723 = n2kx_724.
Proof. unfold n2kx_724. reflexivity. Qed.
Lemma n2qr724 : n2q_723 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_723) (AsanStartupCertNCm.NCM.pr_k n2q_723).
Proof. vm_cast_no_check (@eq_refl plan n2q_723). Qed.
Lemma n2fk724 : fresh_ok 453 n2st_723 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq724 : Nat.leb (300 + (300 + (300 + (300))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e724 : CK 2638 n2st_723 n2q_723 = CK 2637 n2st_724 n2q_724.
Proof. pose proof n2cc724 as H0. unfold n2fs_724 in H0. refine (eq_trans (f_equal (fun p => CK 2638 n2st_723 p) n2qr724) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2637 n2st_723 (AsanStartupCertNCm.NCM.pr_stops n2q_723) (AsanStartupCertNCm.NCM.pr_k n2q_723) (300 + (300 + (300 + (300))))%nat n2bc_724 n2kx_724 n2l_724_4 n2st_724 n2bk724 n2kk724 n2fk724 n2lq724 n2ra724 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_723) with n2q_724 in H. exact H. Qed.
Definition n2r_725 : cres := CK 2637 n2st_724 (StartupHSMach.HSM.cutl HZ 1 n2q_724).
Local Strategy expand [n2r_725].
Definition n2st_725 : acs := StartupHSMach.HSM.hole_st n2r_725 n2st_724.
Local Strategy expand [n2st_725].
Definition n2q_725 : plan := StartupHSMach.HSM.rest 1 n2q_724.
Local Strategy expand [n2q_725].
Lemma n2pc725 : n2r_725 = CErr 4 (PHandoff HZ) n2st_725.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_725)). Qed.
Lemma n2ln725 : StartupHSMach.HSM.lin 1 n2q_724 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e725 : CK 2637 n2st_724 n2q_724 = CK 2636 n2st_725 n2q_725.
Proof. pose proof n2pc725 as H0. unfold n2r_725 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2636 2637 None n2st_724 n2q_724 n2st_725 hz2 n2ln725 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_724) with n2q_725 in H. exact H. Qed.
Lemma n2hq2 : n2q_725 = PHandoff (StartupHSMach.HSM.leaf_h n2q_725).
Proof. vm_cast_no_check (@eq_refl plan n2q_725). Qed.
Definition n2ch_2 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h n2q_725)) n2st_725.
Local Strategy expand [n2ch_2].
Lemma n2hh2 : HSr (StartupHSMach.HSM.leaf_h n2q_725) = Some n2ch_2.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some n2ch_2)). Qed.
Lemma n2hp2 : StartupHSMach.HSM.ent_pre n2st_725 (Some n2ch_2) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_0 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_1 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_2 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_3 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_4 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_5 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_6 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_7 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_8 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_9 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_10 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_11 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_12 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_13 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_14 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_15 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2ha2 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite n2hw2_0, n2hw2_1, n2hw2_2, n2hw2_3, n2hw2_4, n2hw2_5, n2hw2_6, n2hw2_7, n2hw2_8, n2hw2_9, n2hw2_10, n2hw2_11, n2hw2_12, n2hw2_13, n2hw2_14, n2hw2_15. reflexivity. Qed.
Lemma n2lf2 : CK 2636 n2st_725 n2q_725 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_725).
Proof. refine (eq_trans (f_equal (fun p => CK 2636 n2st_725 p) n2hq2) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2635 n2st_725 (StartupHSMach.HSM.leaf_h n2q_725) n2ch_2 16 eq_refl n2hh2 n2hp2 n2ha2) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh n2q_725))). Qed.
Lemma n2pt_T_1 : CK 2998 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2sa_1 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2qa_1 = COk (AsanStartupCertNCm.NCM.lf_sh OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT3.n2q_363).
Proof. ltac2:(KReplay.run1z (kr_t_AsanStartupCertN2fT5 ()) [] "#'Q-p%1p%2p%3p%4p%5p%6g0000S10g000NS11g001\S12g002iS13g0049S14g005OS15g006[S16Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%tg007:S17O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$xS18g007YS19g008gQ13Q15Q18Q19O4S1:g00:5S1;g00;@S1<g00<KS1=g00=[S1>O1Q17g00>;S1?!~qV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%_8!$#+D!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$:S1@O1S1AO1S1BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO1S1fO1S1gO1S1hO1S1iO1S1jO1S1kO1S1lO1S1mO1S1nO1S1oO1S1pO1S1qO1S1rO1S1sO1S1tO1S1uO1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20O1S21O1S22O1S23O1S24O1S25O1S26O1S27O1S28O1S29O1S2:O1S2;O1S2<O1S2=!wI$2>!s,%?!s,%@!s,%A!s,%B!s,%C!s,%D!s,%E!s,%F!s,%G!s,%H!s,%I!s,%J!s,%K!s,%L!s,%M!s,%N!s,%O!s,%P!s,%Q!s,%R!s,%S!s,%T!s,%U!s,%V!s,%W!s,%X!s,%Y!s,%Z!s,%[!s,%\!s,%]!s,%^!s,%_!s,%`!s,%a!s,%b!s,%c!s,%d!s,%e!s,%f!s,%g!s,%h!s,%i!s,%j!s,%k!s,%l!s,%m!s,%n!s,%o!s,%p!s,%q!s,%r!s,%s!s,%t!s,%u!s,%v!s,%w!s,%x!s,%y!s,%z!s,%{!s,%|!s,%}!s,%~!s,$30!s,%!|f%32!s,%3!s,%4!s,%5!s,%6!s,%7!s,%8!s,%9!s,%:!s,%;!s,%<!s,%!y?%3!y?%3!y?%3!y?%3AO1S3BO1S3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;$O1S3c!s/'!y?%3e!s6'f!s/'g!s/'h!s/'!yG%3!yG%3!yG%3l!sD'm!s/'n!s/'o!s/'!yO$!s1%!yS%3r!s6'sO1S3tO1S3!yQ%3vO1S3wO1S3xO1S3yO1S3zO1g00?NS3{g00@0S3|!s8$AAg00BXO?Q12Q13Q14!$h3'Q1:Q1;Q1<Q1=Q!$gu%Q1?Q3zQ3{Q!sf&Cog00EFO?S3}g00F\g00Gjg00IBS3!zJ%40g00JZQ10Q11Q3}!t8Ny!t8-Kog00MFO?S41Q!sz$N\!sz&41!szNx!sz-P1g00QHO?S42!sz%R^!sz'2!szNw!sz-T3g00UJO?S43!sz%V`!sz'3!szNv!sz-X5g00YLO?S44!sz%Zb!sz'4!szNu!sz-\7g00]NO?S45!sz%^d!sz'5!szNt!sz-`9g00aPO?S46!sz%bf!sz'6!szNs!sz-d;g00eSO?S47!sz%fj!sz'7!szNr!sz-h@g00iXO?S48!sz%jo!sz'8!szNq!sz-lEg00m]O?S49!sz%o4!sz'9!szNp!sz,10Jg011bO?S4:!sz$139!sz':!szNo!sz-4Og015gO?S4;!sz%7>!sz';!szNn!sz-8Tg019lO?S4<!sz%;C!sz'<!szNm!sz-<Yg01>1O?S4=!sz%?H!sz'=!szNl!sz-@^g01B6O?S4>!sz%CM!sz'>!szNk!sz-Dcg01F;O?S4?!sz%GR!sz'!#6TNj!sz-Hhg01J@O?S4@!sz%KW!sz'@!szNi!sz-Lmg01NEO?S4A!sz%O!#6>'A!szNh!sz-Q2g01RJO?S4B!sz%Sa!sz'B!szNg!sz-U7g01VOO?S4C!sz%W!#3J'C!szNf!sz-Y<g01ZTO?S4D!sz%[k!sz'D!szNe!sz-]Ag01^YO?S4E!sz%`0!sz'E!szNd!sz-aFg01b^O?S4F!sz%d5!sz'F!szNc!sz-eKg01fcO?S4G!sz%h:!sz'G!szNb!sz-iPg01jhO?S4H!sz%l?!sz'H!szNa!sz-mUg01nmO?S4I!sz$20D!sz'I!szN`!sz,21Zg0232O?S4J!sz%4I!sz'J!szN_!sz-5_g0277O?S4K!sz%8N!sz'K!szN^!sz-9dg02;<O?S4L!sz%<S!sz'L!szN]!sz-=ig02?AO?S4M!sz%@X!sz'M!szN\!sz-Ang02CFO?S4N!sz%D]!sz'N!szN[!sz-F3g02GKO?S4O!sz%H!#@j'O!szNZ!sz-J8g02KPO?S4P!sz%Lg!sz'P!szNY!sz-N=g02OUO?S4Q!sz%Pl!sz'Q!szNX!sz-RBg02SZO?S4R!sz%U1!sz'R!szNW!sz-VGg02W_O?S4S!sz%Y6!sz'S!szNV!sz-ZLg02[dO?S4T!sz%];!sz'T!szNU!sz-^Qg02_iO?S4U!sz%a@!sz'U!szNT!sz-bVg02cnO?S4V!sz%eE!sz'V!szNS!sz-f[g02h3O?S4W!sz%iJ!sz'W!szNR!sz-j`g02l8O?S4X!sz%mO!sz'X!szNQ!sz-neg030=O?S4Y!sz$31T!sz'Y!szNP!sz,32jg034BO?S4Z!sz%5Y!sz'Z!szNO!sz-6og038GO?S4[!sz%9!#N2'[!szNN!sz-;4g03<LO?S4\!sz%=c!sz'\!szNM!sz-?9g03@QO?S4]!sz%Ah!sz']!szNL!sz-C>g03DWO?S4^!sz%E!#K>'^!szNK!sz-GFg03H!~N$_!sz%J7!sz'_!szNJ!sz-KNg03LgO?S4`!sz%N!#=v'`!szNI!sz-OVg03PoO?S4a!sz%RG!sz'a!szNH!sz-S^g03U7O?S4b!sz%V!|V+b!szNG!sz-Wfg03Y?O?S4c!sz%Z!#HJ'c!szNF!sz-[ng03]!{Z$d!sz%^_!sz'd!szNE!sz-`6g03aOO?S4e!sz%b!#;&'e!szND!sz-d>g03e!z^$f!sz%f!z^+f!szNC!sz-hFg03i!z^$g!sz%k!z^+g!szNB!sz-lNg03m!z^$h!sz%o!z^+h!szNA!sz,40Vg041!z^$i!sz$43!z^+i!szN@!sz-4^g046!z^$j!sz%7!z^+j!szN?!sz-8fg04:!z^$k!sz%;!z^+k!szN>!sz-<ng04>!z^$l!sz%?!z^+l!szN=!sz-A6g04B!z^$m!sz%C!z^+m!szN<!sz-E>g04F!z^$n!sz%G!z^+n!szN;!sz-IFg04J!z^$o!sz%L!z^+o!szN:!sz-MNg04N!z^$p!sz%P!z^+p!szN9!sz-QVg04R!z^$q!sz%T!z^+q!szN8!sz-U^g04W!z^$r!sz%X!z^+r!szN7!sz-Yfg04[!z^$s!sz%\!z^+s!szN6!sz-]ng04_!z^$t!sz%`!z^+t!szN5!sz-b6g04c!z^$u!sz%d!z^+u!szN4!sz-f>g04g!z^$v!sz%h!z^+v!szN3!sz-jFg04k!z^$w!sz%m!z^+w!szN2!sz-nNg04o!z^$x!sz$51!z^+x!szN1!sz,52Vg053!z^$y!sz%5!z^+y!szN0!sz-6^g058!z^$z!sz%9!z^+z!szM2~!sz-:fg05<!z^${!sz%=!z^+{!szN}!sz->ng05@!z^$|!sz%A!z^+|!szN|!sz-C6g05D!z^$}!sz%E!z^+!#pRM2{!sz-G>g05H!z^$~!sz%I!z^+~!szN!#r`,5KFg05L_O?S50!sz%N!z^'50!szN!#rJ,5ONg05PgO?S5!#rJ$5R!z^'5!#rJM2!#rJ,5SVg05ToO?S5!#rJ$5V!z^'5!#rJM2!#rJ,5W^g05Y7O?S5!#rJ$5Z!z^'5!#rJM2!#rJ,5[fg05]?O?S5!#rJ$5^!z^'5!#rJM2!#rJ,5_ng05aGO?S5!#rJ$5b!z^'5!#rJM2!#rJ,5d6g05eOO?S5!#rJ$5f!z^'5!#rJM2!#rJ,5h>g05iWO?S5!#rJ$5!#qN'5!#rJM2!#rJ,5lFg05m!z^$!#rJ$5o!z^+!#rJM2!#rJ,60Ng061!z^$!#rJ$63!z^+!#rJM2!#rJ,64Vg065!z^$!#rJ$67!z^+!#rJM2!#rJ,68^g06:!z^$!#rJ$6;!z^+!#rJM2!#rJ,6<fg06>!z^$!#rJ$6?!z^+!#rJM2!#rJ,6@ng06B!z^$!#rJ$6C!z^+!#rJM2!#rJ,6E6g06F!z^$!#rJ$6G!z^+!#rJM2!#rJ,6I>g06J!z^$!#rJ$6K!z^+!#rJM2!#rJ,6MFg06N!z^$!#rJ$6P!z^+!#rJM2!#rJ,6QNg06R!z^$!#rJ$6T!z^+!#rJM2!#rJ,6UVg06V!z^$!#rJ$6X!z^+!#rJM2!#rJ,6Y^g06[!z^$!#rJ$6\!z^+!#rJM2!#rJ,6]fg06_!z^$!#rJ$6`!z^+!#rJM2!#rJ,6ang06c!z^$!#rJ$6d!z^+!#rJM2!#rJ,6f6g06g!z^$!#rJ$6h!z^+!#rJM2!#rJ,6j>g06k!z^$!#rJ$6l!z^+!#rJM2!#rJ,6nFg06o!z^$!#rJ$71!z^+!#rJM2!#rJ,72Ng073!z^$!#rJ$75!z^+!#rJM2!#rJ,76Vg077!z^$!#rJ$79!z^+!#rJM2!#rJ,7:^g07<!z^$!#rJ$7=!z^+!#rJM2!#rJ,7>fg07@!z^$!#rJ$7A!z^+!#rJM2!#rJ,7Bng07D!z^$!#rJ$7E!z^+!#rJM2!#rJ,7G6g07H!z^$!#rJ$7I!z^+N!szZK>g07LUO?S5!#rJ$7M!#pR&5!#rJM2!#sF,7OCg07P\O?S5!#rJ$7R!$0F&5!#rJM2!#sF,7SKg07TdO?S5!#rJ$7V<!sz'!#rJM2!#sF,7WSg07XlO?S5!#rJ$7Z!#z~&5!#rJM2!#sF,7[[g07]4O?S5!#rJ$7^L!sz'!#rJM2!#sF,7_cg07a<O?S5!#rJ$7b!#m^&5!#rJM2!#sF,7ckg07eDO?S5!#rJ$7f!$,R&5!#rJM2!#sF,7h3g07iLO?S5!#rJ$7j!$9v&5!#rJM2!#sF,7l;g07mTO?S5!#rJ$7n!z^+!#rJM2!#sF,80Cg081!z^$!#rJ$83!z^+!#rJM2!#sF,84Kg085!z^$!#rJ$87!z^+!#rJM2!#sF,88Sg089!z^$!#rJ$8;!z^+!#rJM2!#sF,8<[g08>!z^$!#rJ$8?!z^+!#rJM2!#sF,8@cg08B!z^$!#rJ$8C!z^+!#rJM2!#sF,8Dkg08F!z^$!#rJ$8G!z^+!#rJM2!#sF,8I3g08J!z^$!#rJ$8K!z^+!#rJM2!#sF,8M;g08N!z^$!#rJ$8O!z^+!#rJM2!#sF,8QCg08R!z^$!#rJ$8T!z^+!#rJM2!#sF,8UKg08V!z^$!#rJ$8X!z^+!#rJM2!#sF,8YSg08Z!z^$!#rJ$8\!z^+!#rJM2!#sF,8][g08_!z^$!#rJ$8`!z^+!#rJM2!#sF,8acg08c!z^$!#rJ$8d!z^+!#rJM2!#sF,8ekg08g!z^$!#rJ$8h!z^+!#rJM2!#sF,8j3g08k!z^$!#rJ$8l!z^+!#rJM2!#sF,8n;g08o!z^$!#rJ$90!z^+!#rJM2!#sF,92Cg093!z^$!#rJ$95!z^+!#rJM2!#sF,96Kg097!z^$!#rJ$99!z^+!#rJM2!#sF,9:Sg09;!z^$!#rJ$9=!z^+!#rJM2!#sF,9>[g09@!z^$!#rJ$9A!z^+!#rJM2!#sF,9Bcg09D!z^$!#rJ$9E!z^+!#rJM2!#sF,9Fkg09H!z^$!#rJ$9I!z^+!#rJM2!#sF,9K3g09L!z^$!#rJ$9M!z^+!#rJM2!#sF,9O;g09P!z^$!#rJ$9Q!z^+!#rJM2!#sF,9SCg09T!z^$!#rJ$9V!z^+!#rJM2!#sF,9WKg09X!z^$!#rJ$9Z!z^+!#rJM2!#sF,9[Sg09\!z^$!#rJ$9^!z^+!#rJM2!#sF,9_[g09a!z^$!#rJ$9b!z^+!#rJM2!#sF,9ccg09e!z^$!#rJ$9f!z^+!#rJM2!#sF,9gkg09i!z^$!#rJ$9j!z^+!#rJM2!#sF,9l3g09m!z^$!#rJ$9n!z^+!#rJM2!#sF,:0;g0:1!z^$!#rJ$:2!z^+!#rJM2!#sF,:4Cg0:5!z^$!#rJ$:7!z^+!#rJM2!#sF,:8Kg0:9!z^$!#rJ$:;!z^+!#rJM2!#sF,:<Sg0:=!z^$!#rJ$:?!z^+!#rJN!#sF,:@[g0:B!z^$!#rJ$:C!z^+!#rJM1!#sF,:Dcg0:F!z^$!#rJ$:G!z^+!#rJM1!#sF,:Hkg0:J!z^$!#rJ$:K!z^+!#rJM1!#sF,:M3g0:N!z^$!#rJ$:O!z^+!#rJM1!#sF,:Q;g0:RTO?S6!#rJ$:S!z^'6!#rJM1!#sF,:UCg0:V\O?S6!#rJ$:X!z^'6!#rJM1!#sF,:YKg0:ZdO?S6!#rJ$:\!z^'6!#rJM1!#sF,:]Sg0:^lO?S6!#rJ$:`!z^'6!#rJM1!#sF,:a[g0:c4O?S6!#rJ$:d!z^'6!#rJM1!#sF,:ecg0:g<O?S6!#rJ$:h!z^'6!#rJM1!#sF,:ikg0:kDO?S6!#rJ$:l!z^'6!#rJM1!#sF,:n3g0:oLO?S6!#rJ$;0!z^'6!#rJM1!#sF,;2;g0;3!z^$!#rJ$;4!z^+!#rJM1!#sF,;6Cg0;7!z^$!#rJ$;9!z^+!#rJM1!#sF,;:Kg0;;!z^$!#rJ$;=!z^+!#rJM1!#sF,;>Sg0;?!z^$!#rJ$;A!z^+!#rJM1!#sF,;B[g0;D!z^$!#rJ$;E!z^+!#rJM1!#sF,;Fcg0;H!z^$!#rJ$;I!z^+!#rJM1!#sF,;Jkg0;L!z^$!#rJ$;M!z^+!#rJM1!#sF,;O3g0;P!z^$!#rJ$;Q!z^+!#rJM1!#sF,;S;g0;T!z^$!#rJ$;U!z^+!#rJM1!#sF,;WCg0;X!z^$!#rJ$;Z!z^+!#rJM1!#sF,;[Kg0;\!z^$!#rJ$;^!z^+!#rJM1!#sF,;_Sg0;`!z^$!#rJ$;b!z^+!#rJM1!#sF,;c[g0;e!z^$!#rJ$;f!z^+!#rJM1!#sF,;gcg0;i!z^$!#rJ$;j!z^+E!szZkkg0;mBO?S6!#rJ$;n!$Rf&6!#rJM1!#tB,<00g0<1IO?S6!#rJ$<2!$jZ&6!#rJM1!#tB,<48g0<5QO?S6!#rJ$<6i!sz'!#rJM1!#tB,<8@g0<9YO?S6!#rJ$<;!$]:&6!#rJM1!#tB,<<Hg0<=aO?S6!#rJ$<?!$u-&6!#rJM1!#tB,<@Pg0<AiO?S6!#rJ$<CA!sz'!#rJM1!#tB,<DXg0<F1O?S6!#rJ$<G!$gf&6!#rJM1!#tB,<H`g0<J9O?S6!#rJ$<KQ!sz'!#rJM1!#tB,<Lhg0<NAO?S6!#rJ$<O!z^+!#rJM1!#tB,<Q0g0<R!z^$!#rJ$<!$r:'6!#rJM1!#sF,<U8g0<V!z^$!#rJ$<W!z^+!#rJM1!#sF,<Y@g0<Z!z^$!#rJ$<\!z^+!#rJM1!#sF,<]Hg0<^!z^$!#rJ$<`!z^+!#rJM1!#sF,<aPg0<b!z^$!#rJ$<d!z^+!#rJM1!#sF,<eXg0<g!z^$!#rJ$<h!z^+!#rJM1!#sF,<i`g0<k!z^$!#rJ$<l!z^+!#rJM1!#sF,<mhg0<o!z^$!#rJ$=0!z^+!#rJM1!#sF,=20g0=3!z^$!#rJ$=4!z^+!#rJM1!#sF,=68g0=7!z^$!#rJ$=8!z^+!#rJM1!#sF,=:@g0=;!z^$!#rJ$==!z^+!#rJM1!#sF,=>Hg0=?!z^$!#rJ$=A!z^+!#rJM1!#sF,=BPg0=C!z^$!#rJ$=E!z^+!#rJM1!#sF,=FXg0=H!z^$!#rJ$=I!z^+!#rJM1!#sF,=J`g0=L!z^$!#rJ$=M!z^+!#rJM1!#sF,=Nhg0=P!z^$!#rJ$=Q!z^+!#rJM1!#sF,=S0g0=T!z^$!#rJ$=U!z^+!#rJM1!#sF,=W8g0=X!z^$!#rJ$=Y!z^+!#rJM1!#sF,=[@g0=\!z^$!#rJ$=^!z^+!#rJM1!#sF,=_Hg0=`!z^$!#rJ$=b!z^+!#rJM1!#sF,=cPg0=d!z^$!#rJ$=f!z^+!#rJM1!#sF,=gXg0=i!z^$!#rJ$=j!z^+!#rJM1!#sF,=k`g0=m!z^$!#rJ$=n!z^+!#rJM1!#sF,=ohg0>1!z^$!#rJ$>2!z^+!#rJM1!#sF,>!sm$5!z^$!#rJ$>6!z^+!#rJM1!#sF,>88g0>9!z^$!#rJ$>:!z^+!#rJM1!#sF,><@g0>=!z^$!#rJ$>?!z^+!#rJM1!#sF,>@Hg0>A!z^$!#rJ$>C!z^+!#rJM1!#sF,>DPg0>E!z^$!#rJ$>G!z^+!#rJM1!#sF,>HXQ3~O!#Qu$>J1g0>KHO6!s$~!s$~!s$~!s$~!s$ko").
Qed.
Lemma n2pt_T_2 : CK 2998 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2sb_1 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2qb_1 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_725).
Proof. ltac2:(KReplay.run1z (kr_t_AsanStartupCertN2fT5 ()) [] "#'Q-p%1p%2p%3p%4p%5p%6g0000S10g000NS11g001\S12g002iS13g0049S14g005OS15g006[S16Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%tg007:S17O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$xS18g007YS19g008gQ13Q15Q18Q19O4S1:g00:5S1;g00;@S1<g00<KS1=g00=[S1>O1Q17g00>;S1?!~qV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%_8!$#+D!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$:S1@O1S1AO1S1BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO1S1fO1S1gO1S1hO1S1iO1S1jO1S1kO1S1lO1S1mO1S1nO1S1oO1S1pO1S1qO1S1rO1S1sO1S1tO1S1uO1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20O1S21O1S22O1S23O1S24O1S25O1S26O1S27O1S28O1S29O1S2:O1S2;O1S2<O1S2=!wI$2>!s,%?!s,%@!s,%A!s,%B!s,%C!s,%D!s,%E!s,%F!s,%G!s,%H!s,%I!s,%J!s,%K!s,%L!s,%M!s,%N!s,%O!s,%P!s,%Q!s,%R!s,%SO1S2TO1S2U!s7%V!s,%W!s,%X!s,%Y!s,%Z!s,%[!s,%\!s,%]!s,%^!s,%_!s,%`!s,%a!s,%b!s,%c!s,%d!s,%e!s,%f!s,%g!s,%h!s,%i!s,%j!s,%k!s,%l!s,%m!s,%n!s,%o!s,%p!s,%q!s,%r!s,%s!s,%t!s,%u!s,%v!s,%w!s,%x!s,%y!s,%z!s,%{!s,%|!s,%}!s,%~!s,$30!s,%!|b%32!s,%3!s,%4!s,%5!s,%6!s,%7!s,%8!s,%9!s,%:!s,%;!s,%<!s,%!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3!y;%3S!s,%T!s,%!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?$O1S3d!s/'e!s/'f!s/'g!s/'h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'!yW$!s1%!y[%3q!s6'rO1S3sO1S3!yY%3uO1S3vO1S3wO1S3xO1S3yO1S3zg00?NS3{g00@0S3|O1g0>L^g0>N5O?Q12Q13Q14!$h3'Q1:Q1;Q1<Q1=Q!$gu%Q1?Q3zQ3{Q!sf&OLg0>PcO?S3}g00F\g00Gjg0>R:S3!zN%40g0>SRQ10Q11Q3}!t8Ny!t8-Tig0>VBO?S41Q!sz$WZ!sz&41!szNx!sz-Y1g0>ZJO?S42!sz%[b!sz'2!szNw!sz-]9g0>^RO?S43!sz%_j!sz'3!szNv!sz-aAg0>bZO?S44!sz%d2!sz'4!szNu!sz-eIg0>fbO?S45!sz%h:!sz'5!szNt!sz-iQg0>jjO?S46!sz%lB!sz'6!szNs!sz-mYg0>o2O?S47!sz$?0J!sz'7!szNr!sz,?1ag0?3:O?S48!sz%4!z^'48!szNq!sz-5ig0?7!z^$9!sz%8!z^+9!szNp!sz-:1g0?;!z^$:!sz%<!z^+:!szNo!sz->9g0??!z^$;!sz%@!z^+;!szNn!sz-BAg0?C!z^$<!sz%E!z^+<!szNm!sz-FIg0?G!z^$=!sz%I!z^+=!szNl!sz-JQg0?K!z^$>!sz%M!z^+>!szNk!sz-NYg0?P!z^$?!sz%Q!z^+!#6TNj!sz-Rag0?T!z^$@!sz%U!z^+@!szNi!sz-Vig0?X!z^$A!sz%Y!z^+A!szNh!sz-[1g0?\!z^$B!sz%]!z^+B!szNg!sz-_9g0?`!z^$C!sz%a!z^+C!szNf!sz-cAg0?d!z^$D!sz%f!z^+D!szNe!sz-gIg0?h!z^$E!sz%j!z^+E!szNd!sz-kQg0?l!z^$F!sz%n!z^+F!szNc!sz-oYg0@1!z^$G!sz$@2!z^+G!szNb!sz,@3ag0@5!z^$H!sz%6!z^+H!szNa!sz-7ig0@9!z^$I!sz%:!z^+I!szN`!sz-<1g0@=!z^$J!sz%>!z^+J!szN_!sz-@9g0@A!z^$K!sz%B!z^+K!szN^!sz-DAg0@E!z^$L!sz%G!z^+L!szN]!sz-HIg0@I!z^$M!sz%K!z^+M!szN\!sz-LQg0@M!z^$N!sz%O!z^+N!szN[!sz-PYg0@R!z^$O!sz%S!z^+O!szNZ!sz-Tag0@V!z^$P!sz%W!z^+P!szNY!sz-Xig0@Z!z^$Q!sz%[!z^+Q!szNX!sz-]1g0@^!z^$R!sz%_!z^+R!szNW!sz-a9g0@b!z^$S!sz%c!z^+S!szNV!sz-eAg0@f!z^$T!sz%h!z^+T!szNU!sz-iIg0@j!z^$U!sz%l!z^+U!szNT!sz-mQg0@n!z^$V!sz$A0!z^+V!szNS!sz,A1Yg0A3!z^$W!sz%4!z^+W!szNR!sz-5ag0A7!z^$X!sz%8!z^+X!szNQ!sz-9ig0A;!z^$Y!sz%<!z^+Y!szNP!sz->1g0A?!z^$Z!sz%@!z^+Z!szNO!sz-B9g0AC!z^$[!sz%D!z^+[!szNN!sz-FAg0AG!z^$\!sz%I!z^+\!szNM!sz-JIg0AK!z^$]!sz%M!z^+]!szNL!sz-NQg0AO!z^$^!sz%Q!z^+^!szNK!sz-RYg0AT!z^$_!sz%U!z^+_!szNJ!sz-Vag0AX!z^$`!sz%Y!z^+`!szNI!sz-Zig0A\!z^$a!sz%]!z^+a!szNH!sz-_1g0A`!z^$b!sz%a!z^+b!szNG!sz-c9g0Ad!z^$c!sz%e!z^+c!szNF!sz-gAg0Ah!z^$d!sz%j!z^+d!szNE!sz-kIg0Al!z^$e!sz%n!z^+e!szND!sz-oQg0B0!z^$f!sz$B2!z^+f!szNC!sz,B3Yg0B5!z^$g!sz%6!z^+g!szNB!sz-7ag0B9!z^$h!sz%:!z^+h!szNA!sz-;ig0B=!z^$i!sz%>!z^+i!szN@!sz-@1g0BA!z^$j!sz%B!z^+j!szN?!sz-D9g0BE!z^$k!sz%F!z^+k!szN>!sz-HAg0BI!z^$l!sz%K!z^+l!szN=!sz-LIg0BM!z^$m!sz%O!z^+m!szN<!sz-PQg0BQ!z^$n!sz%S!z^+n!szN;!sz-TYg0BV!z^$o!sz%W!z^+o!szN:!sz-Xag0BZ!z^$p!sz%[!z^+p!szN9!sz-\ig0B^!z^$q!sz%_!z^+q!szN8!sz-a1g0Bb!z^$r!sz%c!z^+r!szN7!sz-e9g0Bf!z^$s!sz%g!z^+s!szN6!sz-iAg0Bj!z^$t!sz%l!z^+t!szZmIg0Bn`O?S4u!sz$C07!sz'u!szN5!sz,C1Ng0C2gO?S4v!sz%4?!sz'v!szN4!sz-5Vg0C6oO?S4w!sz%8G!sz'w!szN3!sz-9^g0C;7O?S4x!sz%<O!sz'x!szN2!sz-=fg0C??O?S4y!sz%@W!sz'y!szN1!sz-Ang0CCGO?S4z!sz%D_!sz'z!szN0!sz-F6g0CGOO?S4{!sz%Hg!sz'{!szM2~!sz-J>g0CKWO?S4|!sz%Lo!sz'|!szN}!sz-NFg0CO_O?S4}!sz%Q!z^+!#pRM2|!sz-RNg0CS!z^$~!sz%U!z^+~!szN{!sz-VVg0CWoO?S50!sz%Y!z^'50!szN!#s\,CZ^g0C\7O?S5!#rJ$C]!z^'5!#rJM2!#sF,C^fg0C`?O?S5!#rJ$Ca!z^'5!#rJM2!#sF,Cbng0CdGO?S5!#rJ$Ce!z^'5!#rJM2!#sF,Cg6g0ChOO?S5!#rJ$Ci!z^'5!#rJM2!#sF,Ck>g0ClWO?S5!#rJ$Cm!z^'5!#rJM2!#sF,CoFg0D0_O?S5!#rJ$D2!z^'5!#rJM2!#sF,D3Ng0D4gO?S5!#rJ$D6!z^'5!#rJM2!#sF,D7Vg0D8!z^$!#rJ$D:!z^+!#rJM2!#sF,D;^g0D=!z^$!#rJ$D>!z^+!#rJM2!#sF,D?fg0DA!z^$!#rJ$DB!z^+!#rJM2!#sF,DCng0DE!z^$!#rJ$DF!z^+!#rJM2!#sF,DH6g0DI!z^$!#rJ$DJ!z^+!#rJM2!#sF,DL>g0DM!z^$!#rJ$DN!z^+!#rJM2!#sF,DPFg0DQ!z^$!#rJ$DS!z^+!#rJM2!#sF,DTNg0DU!z^$!#rJ$DW!z^+!#rJM2!#sF,DXVg0DY!z^$!#rJ$D[!z^+!#rJM2!#sF,D\^g0D^!z^$!#rJ$D_!z^+!#rJM2!#sF,D`fg0Db!z^$!#rJ$Dc!z^+!#rJM2!#sF,Ddng0Df!z^$!#rJ$Dg!z^+!#rJM2!#sF,Di6g0Dj!z^$!#rJ$Dk!z^+!#rJM2!#sF,Dm>g0Dn!z^$!#rJ$Do!z^+!#rJM2!#sF,E1Fg0E2!z^$!#rJ$E4!z^+!#rJM2!#sF,E5Ng0E6!z^$!#rJ$E8!z^+!#rJM2!#sF,E9Vg0E:!z^$!#rJ$E<!z^+!#rJM2!#sF,E=^g0E?!z^$!#rJ$E@!z^+!#rJM2!#sF,EAfg0EC!z^$!#rJ$ED!z^+!#rJM2!#sF,EEng0EG!z^$!#rJ$EH!z^+!#rJM2!#sF,EJ6g0EK!z^$!#rJ$EL!z^+!#rJM2!#sF,EN>g0EO!z^$!#rJ$EP!z^+!#rJM2!#sF,ERFg0ES!z^$!#rJ$EU!z^+!#rJM2!#sF,EVNg0EW!z^$!#rJ$EY!z^+!#rJM2!#sF,EZVg0E[!z^$!#rJ$E]!z^+!#rJM2!#sF,E^^g0E`!z^$!#rJ$Ea!z^+!#rJM2!#sF,Ebfg0Ed!z^$!#rJ$Ee!z^+!#rJM2!#sF,Efng0Eh!z^$!#rJ$Ei!z^+!#rJM2!#sF,Ek6g0El!z^$!#rJ$Em!z^+!#rJM2!#sF,Eo>g0F0!z^$!#rJ$F1!z^+!#rJM2!#sF,F3Fg0F4!z^$!#rJ$F6!z^+!#rJM2!#sF,F7Ng0F8!z^$!#rJ$F:!z^+!#rJM2!#sF,F;Vg0F<!z^$!#rJ$F>!z^+!#rJM2!#sF,F?^g0FA!z^$!#rJ$FB!z^+!#rJM2!#sF,FCfg0FE!z^$!#rJ$FF!z^+!#rJM2!#sF,FGng0FI!z^$!#rJ$FJ!z^+!#rJM2!#sF,FL6g0FM!z^$!#rJ$FN!z^+!#rJM2!#sF,FP>g0FQ!z^$!#rJ$FR!z^+!#rJM2!#sF,FTFg0FU!z^$!#rJ$FW!z^+!#rJM2!#sF,FXNg0FY!z^$!#rJ$F[!z^+!#rJM2!#sF,F\Vg0F]!z^$!#rJ$F_!z^+!#rJM2!#sF,F`^g0Fb!z^$!#rJ$Fc!z^+!#rJM2!#sF,Fdfg0Ff!z^$!#rJ$Fg!z^+!#rJM2!#sF,Fhng0Fj!z^$!#rJ$Fk!z^+!#rJM2!#sF,Fm6g0Fn!z^$!#rJ$Fo!z^+!#rJM2!#sF,G1>g0G2!z^$!#rJ$G3!z^+!#rJM2!#sF,G5Fg0G6!z^$!#rJ$G8!z^+!#rJM2!#sF,G9Ng0G:!z^$!#rJ$G<!z^+!#rJM2!#sF,G=Vg0G>!z^$!#rJ$G@!z^+!#rJM2!#sF,GA^g0GC!z^$!#rJ$GD!z^+!#rJM2!#sF,GEfg0GG!z^$!#rJ$GH!z^+!#rJM2!#sF,GIng0GK!z^$!#rJ$GL!z^+!#rJM2!#sF,GN6g0GO!z^$!#rJ$GP!z^+!#rJM2!#sF,GR>g0GS!z^$!#rJ$GT!z^+!#rJM2!#sF,GVFg0GW!z^$!#rJ$GY!z^+!#rJM2!#sF,GZNg0G[!z^$!#rJ$G]!z^+!#rJM2!#sF,G^Vg0G_!z^$!#rJ$Ga!z^+p!szZb^g0Gd5O?S5!#rJ$GeL!sz'!#rJM2!#tB,Gfcg0Gh<O?S5!#rJ$GiT!sz'!#rJM2!#tB,Gjkg0GlDO?S5!#rJ$Gm\!sz'!#rJM2!#tB,Go3g0H0LO?S5!#rJ$H1d!sz'!#rJM2!#tB,H3;g0H4TO?S5!#rJ$H5l!sz'!#rJM2!#sF,H7Cg0H8\O?S5!#rJ$H:4!sz'!#rJM2!#sF,H;Kg0H<dO?S5!#rJ$H><!sz'!#rJM2!#sF,H?Sg0H@lO?S5!#rJ$HBD!sz'!#rJM2!#sF,HC[g0HE4O?S5!#rJ$HF!z^+!#rJM2!#sF,HGcg0HI!z^$!#rJ$HJ!z^+!#rJM2!#sF,HKkg0HM!z^$!#rJ$HN!z^+!#rJN!#sF,HP3g0HQ!z^$!#rJ$HR!z^+!#rJM1!#sF,HT;g0HU!z^$!#rJ$HV!z^+!#rJM1!#sF,HXCg0HY!z^$!#rJ$H[!z^+!#rJM1!#sF,H\Kg0H]dO?S6!#rJ$H_!z^'6!#rJM1!#sF,H`Sg0HalO?S6!#rJ$Hc!z^'6!#rJM1!#sF,Hd[g0Hf4O?S6!#rJ$Hg!z^'6!#rJM1!#sF,Hhcg0Hj<O?S6!#rJ$Hk!z^'6!#rJM1!#sF,Hlkg0HnDO?S6!#rJ$Ho!z^'6!#rJM1!#sF,I13g0I2LO?S6!#rJ$I3!z^'6!#rJM1!#sF,I5;g0I6TO?S6!#rJ$I7!z^'6!#rJM1!#sF,I9Cg0I:\O?S6!#rJ$I<!z^'6!#rJM1!#sF,I=Kg0I>!z^$!#rJ$I@!z^+!#rJM1!#sF,IASg0IB!z^$!#rJ$ID!z^+!#rJM1!#sF,IE[g0IG!z^$!#rJ$IH!z^+!#rJM1!#sF,IIcg0IK!z^$!#rJ$IL!z^+!#rJM1!#sF,IMkg0IO!z^$!#rJ$IP!z^+!#rJM1!#sF,IR3g0IS!z^$!#rJ$IT!z^+!#rJM1!#sF,IV;g0IW!z^$!#rJ$IX!z^+!#rJM1!#sF,IZCg0I[!z^$!#rJ$I]!z^+!#rJM1!#sF,I^Kg0I_!z^$!#rJ$Ia!z^+!#rJM1!#sF,IbSg0Ic!z^$!#rJ$Ie!z^+!#rJM1!#sF,If[g0Ih!z^$!#rJ$Ii!z^+!#rJM1!#sF,Ijcg0Il!z^$!#rJ$Im!z^+!#rJM1!#sF,Inkg0J0!z^$!#rJ$J1!z^+!#rJM1!#sF,J33g0J4!z^$!#rJ$J5!z^+!#rJM1!#sF,J7;g0J8!z^$!#rJ$J9!z^+!#rJM1!#sF,J;Cg0J<!z^$!#rJ$J>!z^+!#rJM1!#sF,J?Kg0J@!z^$!#rJ$JB!z^+!#rJM1!#sF,JCSg0JD!z^$!#rJ$JF!z^+!#rJM1!#sF,JG[g0JI!z^$!#rJ$JJ!z^+!#rJM1!#sF,JKcg0JM!z^$!#rJ$JN!z^+!#rJM1!#sF,JOkg0JQ!z^$!#rJ$JR!z^+!#rJM1!#sF,JT3g0JU!z^$!#rJ$JV!z^+!#rJM1!#sF,JX;g0JY!z^$!#rJ$JZ!z^+!#rJM1!#sF,J\Cg0J]!z^$!#rJ$J_!z^+!#rJM1!#sF,J`Kg0Ja!z^$!#rJ$Jc!z^+!#rJM1!#sF,JdSg0Je!z^$!#rJ$Jg!z^+!#rJM1!#sF,Jh[g0Jj!z^$!#rJ$Jk!z^+!#rJM1!#sF,Jlcg0Jn!z^$!#rJ$Jo!z^+!#rJM1!#sF,K0kg0K2!z^$!#rJ$K3!z^+!#rJM1!#sF,K53g0K6!z^$!#rJ$K7!z^+!#rJM1!#sF,K9;g0K:!z^$!#rJ$K;!z^+!#rJM1!#sF,K=Cg0K>!z^$!#rJ$K@!z^+!#rJM1!#sF,KAKg0KB!z^$!#rJ$KD!z^+!#rJM1!#sF,KESg0KF!z^$!#rJ$KH!z^+!#rJM1!#sF,KI[g0KK!z^$!#rJ$KL!z^+!#rJM1!#sF,KMcg0KO!z^$!#rJ$KP!z^+!#rJM1!#sF,KQkg0KS!z^$!#rJ$KT!z^+!#rJM1!#sF,KV3g0KW!z^$!#rJ$KX!z^+!#rJM1!#sF,KZ;g0K[!z^$!#rJ$K\!z^+!#rJM1!#sF,K^Cg0K_!z^$!#rJ$Ka!z^+!#rJM1!#sF,KbKg0Kc!z^$!#rJ$Ke!z^+!#rJM1!#sF,KfSg0Kg!z^$!#rJ$Ki!z^+!#rJM1!#sF,Kj[g0Kl!z^$!#rJ$Km!z^+!#rJM1!#sF,Kncg0L0!z^$!#rJ$L1!z^+!#rJM1!#sF,L2kg0L4!z^$!#rJ$L5!z^+!#rJM1!#sF,L73g0L8!z^$!#rJ$L9!z^+!#rJM1!#sF,L;;g0L<!z^$!#rJ$L=!z^+!#rJM1!#sF,L?Cg0L@!z^$!#rJ$LB!z^+!#rJM1!#sF,LCKg0LD!z^$!#rJ$LF!z^+!#rJM1!#sF,LGSg0LH!z^$!#rJ$LJ!z^+!#rJM1!#sF,LK[g0LM!z^$!#rJ$LN!z^+!#rJM1!#sF,LOcg0LQ!z^$!#rJ$LR!z^+!#rJM1!#sF,LSkQ3~O!#Qu$LUDg0LV[O6!s$~!s$~!s$~!s$~!s$ko").
Qed.
Lemma n2pt_T : CK 3000 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2st_0 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2q_0 = COk (SCase OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2E_1 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2M_1 (AsanStartupCertNCm.NCM.lf_sh OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT3.n2q_363) (AsanStartupCertNCm.NCM.lf_sh n2q_725)).
Proof. exact (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2e1 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2sp1 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2E_1 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2M_1) n2pt_T_1 n2pt_T_2) (AsanStartupCertNCm.NCM.comb_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2E_1 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2M_1 (AsanStartupCertNCm.NCM.lf_sh OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT3.n2q_363) (AsanStartupCertNCm.NCM.lf_sh n2q_725))))). Qed.
Local Strategy expand [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2st_0 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2q_0].
Definition n2sh_f : shape := (SCase OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2E_1 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2M_1 (AsanStartupCertNCm.NCM.lf_sh OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT3.n2q_363) (AsanStartupCertNCm.NCM.lf_sh n2q_725)).
Local Strategy expand [n2sh_f].
Lemma n2certT_f : check ASEGS AHS.IT2n ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HS2 false) 0 400048 3000 None (AHC.st2 false) startup2_plan = COk n2sh_f.
Proof.
  rewrite StartupHSTab2_4.HST2L.IT2nL_eq. change (AHC.st2 false) with OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2st_0. change startup2_plan with OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2fT1.n2q_0.
  fold StartupHSMach.HSM.BFUEL. exact n2pt_T.
Qed.
