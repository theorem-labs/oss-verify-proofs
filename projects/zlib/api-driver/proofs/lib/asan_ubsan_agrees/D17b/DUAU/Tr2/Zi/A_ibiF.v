(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_ibiF.v (unit-d (               ),           ;             's cut
                                     ): the both re-walk of DUA/Zi/A_ibiF.v against       's Both/DUA/Zi/A_ibiStmt.
   The both inflateBackInit_ (203 instructions) adds UBSan's strm & 7 check after the window test and the
   grant's alignment check around the strm->state store (to `unimp`), closed on `pv mod 8 = 0` and the grant's
   `S mod 8 = 0`; the zalloc call is prepared in another order with the same instruction counts. Steps marked "both"
   differ from the template; the other comments are the template's. *)
(*                      (claim                         ;                    /       ): the AU r2 port by the Both route
   (port_r4 +             + retarget_r5 +            ; retarget_r5 changed nothing in this text). Dis check (            ,
   function-relative): the AU r2 inflateBackInit_ is 203 instructions, as this Both walk has it. The absolute addresses of
   the 11-15 comments are removed (symbol plus offset only). *)
(*        (arm 24 on ASan, (a) of           item 4; r0 PROOF           ): the walks of DUA/Zi/A_ibiStmt (r1),
   inflateBackInit_ on the set-17 dsl ASan image in the footprint form, with its shadow checks, in pc-inflate's A_iinitF
   recipe (disas:                                       ):
   - abiA_enter_ok: the prologue (48-byte frame, 5 saves), the checks (version, its shadow byte, stream_size, '1',
     windowBits, strm, window), msg := NULL, the hooks' and opaque's shadow checks, the call strm->zalloc;
   - abiA_za0_ok: NULL: return Z_MEM_ERROR;
   - abiA_zaS_ok: strm->state := S and the state's fields, return Z_OK. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.   (* sxb_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_ibiStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_ibiF () := KReplay.lz_vm "##N/I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C56Stdlib6ZArith6BinInt1Z2le!uZ>Z01!s`<3add!sa@!upH!t->pow!uM25Logic2or00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:!sqZ4D17b4DUAU6DAUImg5psegsK!wRA2I!u1_5Cells4cell00K!spk5!wL<6to_nat!uJB1!wU`5Frame5munchC<!wSd3Tr22Zi6A_ibiF4abiW!tmgwmono!w8l2!spl!wBa3TacA!{p'_split_CB!#3U;3nat!#5l-!sE72!sEA1K!~38eq01C!s_<app!u]d;mk_CB!~R&!y}sB!vb+uncons_at!uD,5Lists7ListDef6firstn!sE;5skipn!}G=of_natC!yUe5csize!#6a73and!#9K3!wo'x00I4!tl&9micromega:ZM!s1';!u%%!td$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#<3<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!}J4!uq31!vX<8B!uJ&C!y%@CZ!sT$Checker_sou!w5?bool!#3l=!sF%1!z]:q!xV8!tZ-=!tZ0C!z?<4findK!|,<!tN94True!#BN=>pow_pos_nonneg!#Bv=t!sB<:pow!sf&!|k@3!sD@1!|kF8!sJF6!yyI3!x=<!#Fa&2K!vo=!#?Gf=disjoint_from!z<=prod!z<?!sF$!t_g!#9&+transport!#;b9x01!#:Ps@!tL+!#:N&!t0s?!t0+app_at".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

(* a cell list at A as its head cell and its tail at B (and back) *)
Lemma rw_cells_uncons_at : forall segs m A c cs B,
  rw_cells segs m A (c :: cs) -> A + Z.of_nat (csize c) = B -> rw_cells segs m A [c] /\ rw_cells segs m B cs.
Proof.
  intros segs m A c cs B H E. subst B.
  pose proof (proj1 (Startup_kit.rw_cells_app segs m A [c] cs) H) as H'. cbn [cells_size] in H'.
  rewrite Nat.add_0_r in H'. exact H'.
Qed.

Lemma rw_cells_cons_at : forall segs m A c cs B,
  rw_cells segs m A [c] -> A + Z.of_nat (csize c) = B -> rw_cells segs m B cs -> rw_cells segs m A (c :: cs).
Proof.
  intros segs m A c cs B H1 E H2. subst B.
  apply (proj2 (Startup_kit.rw_cells_app segs m A [c] cs)). cbn [cells_size]. rewrite Nat.add_0_r. split; assumption.
Qed.

Lemma rw_cells_app_at : forall segs m A cs1 cs2 B,
  rw_cells segs m A cs1 -> A + Z.of_nat (cells_size cs1) = B -> rw_cells segs m B cs2 -> rw_cells segs m A (cs1 ++ cs2).
Proof.
  intros segs m A cs1 cs2 B H1 E H2. subst B. exact (proj2 (Startup_kit.rw_cells_app segs m A cs1 cs2) (conj H1 H2)).
Qed.

(* the stores' footprint *)
(* zlib 1.4 (                 ): the 1.4 groups: dmax S + 32; wbits / wsize / whave / wnext S + 68 .. S + 84; window
   S + 88; sane S + 7160 (           the 11-15 comment's absolute image range is removed, symbol plus offset only) *)
Definition abiW (pv S : Z) : list ivl :=
  [(pv + 56, pv + 64); (S + 32, S + 36); (S + 68, S + 84); (S + 88, S + 96); (S + 7160, S + 7164)].

(* the state after the walk: the four written field groups (at mf) and the grant's other bytes, unchanged since m
   (outside the stores' footprint), as abi_state_cells' thirteen cells. The walk carries only the small written cells:
   a 4000-byte cell in a transported hypothesis costs each store ~37 s *)
Lemma abi_state_rebuild : forall m mf pv S body (v32 v68 v72 v76 v80 v88 v7160 : word),
  0 <= S -> S + 7176 <= 2 ^ 64 -> (pv + 112 <= S \/ S + 7176 <= pv) ->
  rw_cells psegs m S [CB (Z.to_nat 7176) body] -> munch (abiW pv S) m mf -> wmono psegs m mf ->
  rw_cells psegs mf (S + 32) [C4 v32] ->
  rw_cells psegs mf (S + 68) [C4 v68; C4 v72; C4 v76; C4 v80] ->
  rw_cells psegs mf (S + 88) [C8 v88] ->
  rw_cells psegs mf (S + 7160) [C4 v7160] ->
  exists j0 j1 jp j3 j3' j4,
    rw_cells psegs mf S [CB 32 j0; C4 v32; CB 32 j1; C4 v68; C4 v72; C4 v76; C4 v80; CB 4 jp; C8 v88;
                         CB 4000 j3; CB 3064 j3'; C4 v7160; CB 12 j4].
Proof.
  ltac2:(KReplay.run1z (kr_t_A_ibiF ()) [] "#,l|p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18!sA%9g002;Q10Q11Q15!s;%:O1pB1!t7$;Q1;g002]S1<Q1<g003;S1=Q1:O1S1>Q19!s%5g003[S1?g0047S1@f8O2Q!s5%US1Af9g0052S1B!t}/5PS1CQ!u?4Q1C!s%$!u@&DO1!s/%EO1S1F!s4%!s$'S1GO2g0065Q!t&&!s\&H!s6$8O1S1IO2S1J!sM%RS1KQ1?Q1Af;!sH$FO1S1LO2f:!u#$Q1Af:Q1GO2f;O2!sZ%lS1Mg0087S1Nf>f;g009GS1Og009gS1Pg00;1S1Qg00<;Q1GO1S1Rf:!sc$<[S1SQ1PO1O3O4g00=;g00>DS1Tf=f<O2f?f>O3g00?ZQ1Nf@f?O3Q1M!s2$Q1Af>!tt$!x,$UO2Q1OQ!t?$@cS1Vf<O1Q!t,-!s^&AQ1Af?Q!w2,C!xT&!v8%W!sm'Q!sh'!s3';!s3/:!s3/9!t7/S1XO3!s$$!t@'BQ1Af@!t@-!x2+!wW,YO1S1Z!tU,[!uD-AmS1\!t31!t&+CQ1AfA!t&7!s%22!yK/]!y=3^!s1,_O2Q1X!wT$C7Q1NfEfB!tG'Q1RfA!s3,Og00DJS1`g00DiS1aQ!s%~ag00EH!tv,b!s1,c!s1,d!s1,eO1!s$AS1f!w&$`Q1b!s/'!s8+e!sA4c!s/'a!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Gf!$W?B!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$XS1g!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$5S1h!%X]&g!%Xx3dQ1SQ1`O1!%^G%!s$0S1if6g00EgS1j!sU$RO2O:!%]f%EfBg00FAS1kQ1P!%\Y+k!%^I$F^Q1ifAO2!%^I,!%ap$GkS1lQ1NfFfCQ1QQ1fg00IOS1mQ1:Q1ffBO3O2S1n!%`E&Q!u#$!sD%bg00InS1o!sR,S1pO3!%aB+QQ1f!sT'fQ!sO&bQ1pO3S1q!sP2e!sP'e!sP'fQ1qO3S1r!sP2!tP,!sP'eQ1rO3S1s!sP2c!sP'c!tL-sO3S1t!sP2h!sP'h!sP'cQ1tO3S1u!sP2g!sP'g!sP'hQ1uO3S1v!tvDgQ1vO3S1w!sP2d!sP'd!tv-w!wm$!w{1!y'2xQ1AfCQ1UO2S1yf0Q1jQ1<!s;$g00JLS1zg00JlS1{Q1n!zC$2O2O8g00L5S1|!yV&!xl$!t[%n!%d]5FQ1yQ1xO4O2Q!sZ+GfD!xU8fC!u'2!sl'GQ1AfDQ!%hA+!vB:!sh$S1}!y_G}O3S1~!y_G~O3S20!y_F20O3S21!y_F21O3S22!y_F22O3S23!y_F23O3S24!y_F24O3S25!y_F!sK$!y_@!~j$LPS26Q1>Q1>Q!s/P!xM%MfK!wt/f5O2S27!s9'VfI!%lj+!sF$4O2S28!sF,H!%m2-G!s3/F!s3/E!sm0bf3O2S29!s9'\fD!sF0hf2O2S2:!w</f1O2S2;!sy,C!sY0df0!vI/S2<!vN6!vT&i202j4pB0120O2i213j3'!s5$1O2i222j3!s4$2O2i232jp!s4$3O2i242j1!s4$4O2i252j0!s4$5O2f0!vp&IfF!vP/!|p,E!|p:JQ1AfG!|pGFO3S2=!|pF2=O3S2>!|pF2>O3S2?!|pG?O3S2@!|pG@O3S2A!|pGAO3S2B!|pGBO3S2C!|pGCO3S2D!|pGD!x~$!|p@Q!#<W$KQ1AfH!#7X$2E!wg<GO3S2FO!{D$G!wjC!x<$H!wjGHO3S2I!wjGIO3S2J!wjGJO3S2K!wjGKO3S2L!wjGLO3S2M!wjGMO3S2N!wjGN!wjAS2O!wa&!%{&-4!#CA'2PO2S2Qf0Q1<Q1Sg00LjS2RO1Q1=Q2RO1g00MVS2SQ1<!#3i$Tg00N4S2UQ1<!sE$NRS2Vg00O6S2W!s;'OaS2Xg00P@S2YQ2Yg00P`S2Zg00Q@S2[!&%d$QkS2\Q1<Q!s+$g00RNS2]!tY$!y:$^g00S1S2_!s9$!ys$`O3S2aQ!s9&B!uB$S2bO2S2cO3g00STS2d!sw%Q2^!sO&2PO2O3S2eO4g00T;S2fO7S2gg00T[Q!u,&Q2ZO2S2hg00U=S2if0f2Q1jg00UoS2jg00VOS2kO2S2lg00VoS2mQ!s>$WIf0f2O2Q2kO3dg00X5!tm$@f1O3S2nO4S2oi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#6M$9!u;$m!#A<$Q1Af0!v,&pQ2bO2!s8%!x:%qO3pB1129S2rf0fIO1i2:7__arith!t%$:!sp,2E!sf%2QO3eO8!#A>+KQ2E!z9&2G!#7;5KQ2QQ2O!#As0LQ1AfI!#7PF!}h$s!zw24!sm12PO!#7nCsO3S2t!#3&FtO3S2u!#3&FuO3S2v!#3&FvO3S2w!#3&FwO3S2x!#3&FxO3S2y!#3&FyO3S2z!#3&Fz!#3&@O4Q!#AY^RfP!y@'!#AO,N!#?e'!#AE-M!#A'-L!s3/K!s3/J!sc,!#A;,!#BJ+!#A1'!#A#-HO1Q!#@e>!#@_&!#@X&!#@R&!#@L&!#@F&!#@@3NQ1AfK!{=GJ!t8$!{:7OQ1AfL!{:G!ss+KO3O3S2{!{DG{O3S2|!{DG|O3S2}!{DG}O3S2~!{DG~O3S30!{DF30O3S31!{DF31O3S32!{DF!sK$!{DA!#@2$PQ1AfM!#5|$33!wFEL!wF$34O3O2S35!wIB34O3S36!wIF36O3S37!wIF37O3S38!wIF38O3S39!wIG9O3S3:!wIG:O3S3;!wIG;!wI?S3<!w@%1WO2S3=!#?R&Q!#?M-Q2TQ!#?9%Q2V!#=$+XQ2Y!s%$ZQ2[!#>h'Q2eQ2`O3S3>Q!#>'41WO2O3S3?O4Q2fO7S3@Q2hQ2o!#<h$!#<\$!#<S$!#<K52q!#<I$3!#<V&!u+$B!#<D'3Cf0fNO1!#<9233!#3$$3=!#<91P!sA$!v_$35!~y6PQ3=Q3<!#<90QQ1AfN!#36OM!w3%DO!#408!sx&!&?{-!{1;DO3S3E!{1GEO3S3F!{1GFO3S3G!{1GGO3S3H!{1GHO3S3I!{1GIO3S3J!{1GJ!{1?!#;paWfU!tM&!#;p-S!#;p7R!#;V-Q!s3/P!s3/O!#;p7N!#;p@M!#;pzSQ1AfP!ztPO!tC&!zq7TQ1AfQ!zqG!s~5P!s~%S3K!{-GKO3S3L!{-GLO3S3M!{-GMO3S3N!{-GNO3S3O!{-GOO3S3P!{-GP!vt4!xQ0!#;Z%UQ1AfR!#5:%Q!v}NQ!v}'RO3O2S3S!w$CRO3S3T!w$GTO3S3U!w$GUO3S3V!w$GVO3S3W!w$GWO3S3X!w$GX!w$=S3Y!vw&!#S|-2Q1Y!#pD,3ZO2S3[!#;Uf3?!#Ro,6O1S3\O2O3!#;b53Z!#;b$]!#;b'^!#;bM3BQ3\O!#P}%!u6%_!#;_+`f0fS!#;_5Q!s[%3[!#;_1UQ3Q!w'&3S!~]6UQ3[Q3Y!#;_0VQ1AfS!~rYR!wd'a!#3w9!t'&3ZO!#38CaO3S3b!{6GbO3S3c!{6GcO3S3d!{6GdO3S3e!{6GeO3S3f!{6Gf!{6=!#;>a\fZ!tK&!#;>-X!#;>7W!#:|-V!s3/U!s3/T!#;>7S!#;>@R!#;>zXQ1AfU!zSYT!tN+!zP7YQ1AfV!zPG!t1>U!t1'S3g!zpGgO3S3h!zpGhO3S3i!zpGiO3S3j!zpGjO3S3k!zpGk!vU4!x;-!#;$%ZQ1AfW!#4[%l!v\WV!v\,mO3O2S3n!v_CmO3S3o!v_GoO3S3p!v_GpO3S3q!v_GqO3S3r!v_Gr!v_;S3s!vV%1[O2S3t!#:Cg]Q2cO3S3u!#Nr6[!#:6$v!#:6'w!#:6N_Q2bO2S3x!#Nr%!u+$y!#:9+zf0fX!#:95l!#d,$3t!#:91ZQ3l!v[&3!#~z6ZQ3tQ3s!#:90[Q1AfX!}bbW!wI,{!~r:!t6&!&fV+!zG={O3S3|!zGG|O3S3}!zGG}O3S3~!zGG~O3S40!zGF!sK$!~$9!#9p`af_!tI&!#9p-]!#9p7\!#9V-[!s3/Z!s3/Y!#9p7X!#9p@W!#9pz]Q1AfZ!z2bY!tY-!z/7^Q1Af[!z/G!t<GZ!t<,S41!zZF41O3S42!zZF42O3S43!zZF4!tL$4!zZG4!v64!w}+!#9Z%_Q1Af\!#3|$45!v;`[!v;/6O3O2S47!v>C6O3S48!v>G8O3S49!v>G9O3S4:!v>G:!v>9S4;!v5&!&sV-2Q1]O1S4<!#Lu'4=O2S4>!#9Xgv!#Lu,5O1S4?!#Lu94=O!yA$@!#9e&4A!#9eNyQ4?O!#Lu%!u6%!#aV+4Cf0f]!#9b445!s[%4>!#9b1_Q4!#h'&47!}46_Q4>Q4;!#9b0`Q1Af]!}Ik\!z4/!#aw:!tA&4=!}gEDO3S4E!zOGEO3S4F!zOGFO3S4G!zOGG!zO9!#9Aaffd!tG&!#9A-b!#9A7a!#9#-`!s3/_!s3/^!#9A7]!#9A@\!#9AzbQ1Af_!yik^!td0!yf7cQ1Af`!yfG!tGP_!tG/S4!#goF4HO3S4!#goF4IO3S4!#goF4!#go:!#9'&dQ1Afa!#3E%K!uri`!ur1L!#96$M!uuCLO3S4N!uuGNO3S4O!uuGO!uu7S4P!ul%!#8b2!s%%8O!$O~04QO2S4R!#8if4@!#8i,!tE2!'-P'CQ!'4q&!tW3S!#8}$T!#9A6Q!sB%U!#9A'V!#9AM4BQ4SO2S4W!#9D%!ui$X!#9D+Yf0fb!#9D5K!s^$Q4R!#9D1dQ4!$EH&4M!}+6dQ4RQ4P!#9D0eQ1Afb!}Ata!zM1Z!~g:!tL'Q!}_EZO3S4[!zhG[O3S4\!zhG\!zh7!#8{akfi!#7a&!#8{,g!#8{7f!#8a-e!s3/d!s3/c!#8{7b!#8{@a!#8{zgQ1Afd!yHtc!to2!yE7hQ1Afe!yEG!tRYd!tR1S4]!z-G]O3S4^!z-G^!uP43!#8e,iQ1Aff!~f&_!uQre!uQ3`!#8p$a!uTC`O3S4b!uTGb!uT5S4c!uK%1_O2S4d!#7vgU!#7v6!'?N1Z!#7q6e!#7U$f!#\s6_!sB%g!#7q'h!#7qNXQ4eO2S4!x1$0!ud&j!#7q+kf0fg!#7q5_!s^$Q4d!#7q1iQ4!#Wd&4a!{o6iQ4dQ4c!#7q0jQ1Afg!|+}f!yY3l!}]:!tW&!'CJ$!ytAlO3S4m!ytGm!yt5!#7Papf!#fL&!#7P-l!#7P7k!#76-j!s3/i!s3/h!#7P7g!#7P@f!#7PzlQ1Afi!y#}h!tz4!x|7mQ1Afj!x|G!t]bi!t]3S4n!ypGn!u14!#7:+nQ1Afk!~/&o!u0{j!u05p!#7E$q!u3Cp!u33S4r!u&&!$#g-!'Mp+4sO2S4!#lEg4gQ2c!#Y[8s!#6M$u!#6M'v!#6MNj!$QQ,!t~%w!#6J+xf0fl!#6J5o!s[%4!#l?2nQ4o!vd&4q!z^6nQ4tQ4r!#6J0oQ1Afl!zs~!zs'k!xi5y!|W:!tb&4s!{9Ey!y+3!#6%aufs!#4g&!#6%,q!#6%7p!#5g-o!s3/n!s3/m!#6%7l!#6%@k!#6%zqQ1Afn!x^~!x^'m!u,6!x[7!}{$o!x[G!thkn!th6!tj2g00XTS4zQ!'`-'p!$Fp$4{Q1AfqQ1BQ1EO1S4|O2S4}O!'`<&qQ1IO2S4~fpO2!|v&!si$4{Q4{!sM+p!$My$50!sM%S51!sP0!t>%WO2S52!sZ-3ZO2S53!sZ'4!sZ6[O2S55!sZ-4=O2S56!sZ'7!sZ6_O2S58!sZ/sO2S59!sZ':g00XoS5;O2S5<O2S5!sz$>O2g00YKQ1H!uk%5?g00Z3S5@Q1@Q1H!sx&@!sD$Q!s<&JO2!'fX$!'f^%5A!sK'HO2S5BQ5;g00ZO!s|%f1O3pB0000i2;2Ha!{5$;S5CQ!sP$!sa'!s{/!sF$DQ1<!#8E5g00[3Q1<Q!$f&$2O2f!s:$QQ1<O1O4S5EQ!$f3+[oS5F!#8j6g00\SS5G!#9-8!$NXE!$f=$!'bl%2S5H!#Hk&LO2O3g00]7S5IQ2^!#9L%!s{H!#IX'GO2O3Q5IQ5H!sf&O7S5Jg00]^S5KQ2YO1Q!u4XaQ5I!t=&!u&+4|O2O3S5L!tzN!ug,I!sc%MQ!ue/O7O8!#<4@i2<4__x!#55$<!x['!}b'1!vg$!$wt$!s7$0!'jb$1!{6%N!sP0UO2Q1Af2!u?$S5O!s[+2!{<&P!s^%!yw-9!s+$<f0ftfsfhO3!#=9$i2=9__sat716!#=L$=i2>!s9+2!s9$>Q4zQ51Q5>Q!#?}@!wg^a!wQIe!w;2!#@GD!vV%2pQ2p!vE%2qf0!v;&129f0fq!#@>'4zQ54Q5=!u]|!$Wb'!sSA3]!u]]3B!u]%3_!u]@7Q5<!u]}v!u]H4@!u]^y!u]%4B!u]@:Q5;!u]|!#W7'!u]Bu!u]]4j!u]&w!u];g00^@S5QO4!s$'g00^\S5R!'q3$_!#HR$<O2S5Sg00`MS5T!s9%Q4}Q4~O4Q1OQ5SQ!s=,{Q50!s=552Q53!s=65Q56!s=68Q59O4Q1SQ5SO1S5!$@<'O3!#@$$3eQ5RQ1TfqfpO2!s:&S5VeQ5VQ!#@V,!#@2$!#?c$W!#@a$5XQ1Afr!#5V%Y!#5V'r!#5V%ZQ5W!#@Z0!sX%!$a:%5[!sX%5W!sN&S5\!sQ6WO2S5]!t'+q!#@[%^!s[+_!s[6[O2S5`!s[-!#@\$a!s[+b!s[6_O2S5c!s[/sO2S5d!s[+eQ!#@Y$fO2S5gO2S5hO2Q5?Q5AQ5CQ!#>{:Q!#>[+Q!#>V8Q5JQ!#<N^3>Q5IQ!#<8I!#;z%e!#;zK!#;r/!#;K,!#;N$!y%%i!#;V$!#;L&5PQ5i!#;C;uftfi!#;C&!s+$=!s+$!#;%$\Q5hQ!#34t!vB%!#;%Pe!#34S3A!#;%,Q2q!#35/r!#5l/_Q5g!u^|!#;&P!u^X!#;&+!u^AbQ5f!u^}!#;'O!u^Y!#;''!u^Ae!#;+x!u^%!#;+P!u^X!#;++!u^=!#;$-Q5R!#9e3YQ5Z!#9|5[Q5W!s=6]Q5^!s=6`Q5a!s=6cQ5dO4Q!#:a-Q!#:%$!#:b'rfqO2!s;'S5jeQ5j!#:c2r!#97%k!$LD$5lQ1Afs!#:c%m!#8L's!#:c%nQ5k!#:c1l!#;'%UO2S5o!#;=,!#5a$p!sX&S5q!s[6WO2S5r!#5|%k!sQ+s!sQ6[O2S5t!t--!#:c$u!s[+v!s[6_O2S5w!s[/sO2S5x!s[+y!#:c%zO2S5{O2S5|!#:c~!#:cMu!#:cS!$e@'!#:cb!y%%}!#dN$!#:c-}!#:c;vfufj!#:c;qQ5|Q!~kvu!#:cS!vB-!~kLx!#:c-3_!~k0s!#5K/sQ5{!u^|!#:cO!u^Y!#:c,!u^@vQ5z!u^}!#:cN!u^Z!#:c+!u^@y!#:cyu!#:cS!u^Y!#:c,!u^<!#:cBmQ5n!#9v5oQ5p!s=6rQ5k!s=6tQ5u!s=6wQ5x!#:c3kQ2b!#:c+sfrO2!s;'S5~eQ5~!#:c2s!#8Z$60!$;#$61Q1Aft!#:c$6!#fx+t!#:c$63Q60!#:c0!sX%s!#:c$64!#;=,2PO2S65!sX&S66!s[6WO2S67!s[-3ZO2S68!s[+9!s[6[O2S6!+J}%60!sQ+;!sQ6_O2S6<!t--4sO2S6=!s[+>!#:c$6?O2S6@O2S6A!#:c~!#:cL4T!#:cS!$S-'!#:cb!y%%!$A&$!#:c-6B!#:c;wfvfk!#:c:66Q6AQ!~ku!vB%!#:cO!vB-!~kK4W!#:c-4B!~k0t!#5K-69Q6@!u^|!#:cO!u^Y!#:c,!u^@;Q6?!u^}!#:cN!u^Z!#:c+!u^@>!#:cx!u^%!#:cO!u^Y!#:c,!u^<!#:cA62Q6!#a]564Q65!s=67Q68!s=6:Q6!#ba56<Q6=!#:c2!#:%$!#:c'tfsO2!s;'S6CeQ6C!#:c2t!$Bg$6D!$=q$6EQ1Afu!#:c%F!#8L'u!#:c%GQ6D!#:c1E!#;'%UO2S6H!#;=,!#:c$I!sX&S6J!s[6WO2S6K!s[-!#:c$L!s[+M!s[6[O2S6N!s[-!#6s$O!s[+P!s[6_O2S6Q!s[/sO2S6R!s[+S!#:m%TO2S6!uC$V!#:m~!#:mMf!#:mTU!#:mj!y3$W!$CF$!#:m-W!#:m;xfwfl!#:m;JQ6VQ!~uvf!#:mTU!~uUi!#:m/X!~u0u!#5U/MQ6U!u^|!#:mP!u^X!#:m-!u^?PQ6T!u^}!#:mO!u^Y!#:m,!u^?S!#:myf!#:mT!u^X!#:m-!u^;!#:mBFQ6G!#:$5HQ6I!s=6KQ6L!s=6NQ6O!s=6QQ6R!#:m3DQ4e!#:m+uftO2!s;'S6XeQ6X!#:m2u!#7}%YQ1BQ4<O1S6ZO2S6[Q1Afv!#:u%\!#8T'v!#:u%]Q6Y!#:u1[!#;=%UO2S6^!#;O,!#:u$_!sX&S6`!s[6WO2S6a!s[-!#:u$b!s[+c!s[6[O2S6d!s[-!#:u$e!s[+f!s[6_O2S6g!s[%6Y!sQ+h!#:k%iO2S6jO2S6k!#:k~!#:kL!$Gy%u!$2a%6!%H<$6l!#;%Tu!#;%j!yG$m!tY$!#;%/m!#;%;yfxfm!#;%;`Q6kQ!#31t!vB%!#;%Pu!#31S1AQ4w!v&$S6n!#;4/w!#3</v!#5t/cQ6j!ui|!#;4P!uiU6n!#;4/!u^?fQ6i!u^}!#;4O!u^Y!#;4,!u^?h!#;4x!u^%!#;4P!u^X!#;4-!u^;!#;4B\Q6]!#:G5^Q6_!s=6aQ6b!s=6dQ6e!s=6gQ6Y!#;43YQ6Z!#;4+vfuO2!s;'S6oeQ6og00`mS6pQ1NQ1TfwfvO2fyfxfvQ!$MS+!&8?,u!$Y&16qf_fifhf5!&Iy'xfvQ6qO4Q!s|+xfwO2fzfyQ1Afw!#;5%r!t/8!$Mu5v!uF&!tE0sfVfjfi!tE-yQ6rQ6s!tF/yfxO2f{fzQ1Afx!#;x%tQ!$Q]>!$OO?w!vz,!t\1ufMfkfj!t\-zQ6tQ6u!t\/zfyO2f|f{Q1Afy!#<y%!w,/!$rhcx!tn-!tr4wfDflfk!tr-{Q6vQ6w!tr/{fzO2f}f|Q1Afz!#Nj%x!tr-!$d2ly!t{2!t}2yf@fmfl!t}-|Q6xQ6y!t}/|f{O2f~f}Q1Af{!#<f%zQ!$UM~!$UM+z!u74!u;4{f;fnfm!u;-}Q6zQ6{O4g00bCS6|!$\I[p+01Ep+01!&MG&!$\O,p+01AO!$\R5p+01@O!$\;,~!s3/}!s3/|O!$\U6{O!$\U?zO!$\Un!#3}+{O3S6}Q!vMP!vD+Dp+01B!y+-!#3u+!vG%!$ia,!v@2!$`,-!vIG1V!v@/!vV-z!vVAy!vVh!#6D>{O3O3S6~O3S70!vgH!v^+C!vD$!v^<!&Ge/!vE0!#8$A!sc'3!sg1!vyG!z%&!w-5y!w-Ax!w-`!#8|>6~!w#$71O3S72!w#?!vv+B!uw$!vK8f~!v2<!#;uB!tV&!vs2!vfG!zF&!t6,!#;e?73!x%3\!v}$!wD>w!wDX!#;\>7!%%c$74O3S75!w<6!w3+Af~!w09}!vG<!w0C}!tJ%!&3F/!v{JV!vI-!w0E6!t7%!&4,/\!vl$!sh,!#>{?!sa$!wr/!w\/v!w\P!#>>5!wD%8O3S79!wI,!w@+@f}!w@9|!vW<!w@C|!v/%!%S1/!w3JV!vV2!w@A:!t7%!&6O/\!vP$!w@K;!sh%<!sh/!#A~9!sK$!uH0u!waH!sq'!#@r678!sR%S7=g00b]S7>Q1Nf~f|!w+&6}O2S7?!vd8!sG$70O2S7@!vxRV!vC2bQ72O2S7!#9='\!uS$!vd/75O2S7!#=>-gQ79O2S7!&g9'Vft!s[0dQ7=!#BP/7DO3S7EO3S7FO3S7GO3S7HO3S7I!vT'S7JO3S7KO3Q1Af|!#_u$7Lf5!&i$+|Q1zQ1{Q7?O1!&hv$Q!vU&Q7L!vB'7K!sQ%2PO2S7Mfm!#R<A2gQ2hQ!&QX%2lQ2nO4S7N!#Q3;2rf0f}!#Pj'!tO+MQ7@Q7J!tv&WO2S7Of4!tKB!&<<$!t<>3C!t</g00d?!t>&O!xhY!%+A,3O3Q7I!u#%3ZO2S7Pfl!u#C^!u#C`!v=9PQ7AQ7H!v=&[O2S7Qf3!t<Cw!t<Cz!t<9Q!{/'7G!t@%4=O2S7Rf!#`=B!%^:$!t@>4C!t@9RQ7BQ7F!t<&QO2S7Sf2!t<CV!t<CY!t<9SQ7CQ7E!vl&_O2S7Tf1!t<Ch!t<Ck!t<9T!~@'7D!uV&sO2f!#a=B!%/H$!t=?x!t=/f0O9!s$4!#ZU'O4i2?2T4!sR$?i2@3T3'!s3$@i2A2T!#ex$Ai2B2TP!s2$Bi2C2T!t'%Ci2D2T0!s2$Di2E2D!so%Ei2F3D!so&Fi2G2D!so%Gi2H2D!so%Hi2I2D!so%Ii2J2D!so%Ji2K2P!#8:$Ki2L2_H!s2$Lf1f0O2n211100001012!s/$00i2M1a!sc$Mi2N3SB!v%%Ni2O3P!&m-%O!se=!s`'P3SB7!sS$Pi2Q2P!&mY$Q!s_ER3SB6!sS$R!tyC!sY'S3SB5!sS$Si2T2PP!s2$T!s_EU3SB!v;%U!t:KV3SB!uB%Vi2W2P!&`>$W!s_EX3SB!#A>$X!t:KY3SB!t-%Yi2Z2P!&pk$Z!s_E[2SB!s2$[i2\5W716!sa%\i2]3W8!x@%]i2^3W6!s3%^i2_3W3!to%_i2`2WM!s2$`i2a2M!v=%!%%%$[i2b3SPV!s3$bi2c2S!yk%ci2d2S!t8%di2e5v!tG+ei2f3v!tG&fi2g3v8!s@%gi2h3v7!x`%hi2i3v7!tT%ii2j3v!tn&ji2k3v!tn&ki2l4body!s4$li2m1S!s1$mi2n2pv!s2$ni2o2mf!s2$oi2p1m!s1$po").
Qed.

Section Walk.
Context {rc : runConstT}.

Lemma abiA_za0_ok : abiA_za0.
Proof.
  unfold abiA_za0.
  intros RNG F fc sp lo pv Q m jk x1 x8 x9 x18 x19
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_IBI_RA_ZA, abiA_frame in *.
  unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  (* beqz a0 -> af3fc ; li a5,-4 ; mv a0,a5 ; the 5 restores ; add sp ; ret *)
  zstep. if_true. zstep. zstep. do 6 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 48)] => replace (a + 48) with sp by lia end.
  apply K. exact ST.
Qed.

Lemma abiA_enter_ok : abiA_enter.
Proof.
  unfold abiA_enter.
  intros RNG F fc sp lo pv Q m VER vk msg st zah zfh opq wb w
    x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SZP MR SR ZA ZA2 ZF ZO WBR WR VR VB VSH VOK VKR RV RVS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IBI, A_IBI_RA_ZA, IBI_STATE_SIZE, abiA_frame, abi_strm in *.
  unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, RVS, VSH |- *. unfold SHB in SZP, RPVS, RVS, VSH, SHV |- *.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 48)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVR : 0 <= Z.shiftr VER 3 + 2147450880 /\ Z.shiftr VER 3 + 2147450880 + 1 <= sp - 48)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SPA : Z.shiftr pv 3 + 2147450880 + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVA : Z.shiftr VER 3 + 2147450880 + 1 <= pv \/ pv + 112 <= Z.shiftr VER 3 + 2147450880)
    by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVV := Z.shiftr VER 3 + 2147450880) in *.
  assert (ESVV : id (SVV = Z.shiftr VER 3 + 2147450880)) by reflexivity. clearbody SVV.
  (* PROLOGUE: the frame, the 5 saves, li a5,-6 ; beqz a3 *)
  pose proof (munch_refl [(sp - 40, sp); (pv + 48, pv + 56)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7.
  zstep. carve_frame 48%nat ST. do 5 zstep.
  zstep. zstep. brF_f K0. clear K0.
  (* auipc ; ld GOT ; ld s0 = SHB ; srl a6,a3,3 ; add a6,a6,s0 ; lb a6 = shadow(VER) *)
  zstep. zstep. zstep. zstep. zstep.
  replace (Z.shiftr VER 3 + 2147450880) with SVV by (unfold id in ESVV; rewrite ESVV; reflexivity).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RDV : ov_read_bytes psegs mm (wa SVV) 1 = Some [Z_to_bv 8 vk])
      by (unfold u8ro in VSH; pose proof (bytes_at_read psegs mm SVV _ 0 1 VSH ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R);
    assert (RDB : ov_read_bytes psegs mm (wa VER) 1 = Some [Z_to_bv 8 49])
      by (pose proof (bytes_at_read psegs mm VER _ 0 1 VB ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R)
  end.
  zstep. rewrite (sxb_small vk) by (destruct VOK as [?|[? ?]]; lia).
  (* bnez a6: vk = 0 falls through; otherwise the slow path (and a7,a3,7 ; blt a7,a6) comes back *)
  destruct VOK as [V0|(V1 & V2)].
  - subst vk. zstep. if_false.
    (* li a6,112 ; bne a4,a6 ; lbu a3 = '1' ; li a4,49 ; bne *)
    zstep. zstep. if_false. zstep. zstep. zstep. if_false.
    (* addw a3,a1,-16 ; li a4,-8 ; li a5,-2 ; bltu a3,a4 : 8 <= windowBits <= 15 *)
    zstep. zstep. zstep. zstep.
    assert (EB : bv_ltu (Z_to_bv 64 (bv_swrap 32 (wb + -16))) (Z_to_bv 64 (-8)) = false).
    { rewrite bv_ltu_Z, !Z_to_bv_unsigned. apply Z.ltb_ge.
      unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. clear - WBR. Z.div_mod_to_equations. lia. }
    rewrite EB; cbv iota. clear EB.
    (* beqz a0 (strm) ; beqz a2 (window) *)
    zstep. brF_f K2. clear K2. zstep. brF_f K3. clear K3.
    (* both: and a3,a0,7 ; bnez -> unimp *)
    zstep. zstep. brF_f KTa. clear KTa.
    (* add a3,a0,48 ; srl a4,a3,3 ; add a4,a4,s0 ; lbu shadow(pv + 48) ; bnez ; sd zero -> msg *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_false. zstep.
    (* add a3,a0,64 ; srl a6 ; add a6 ; lbu shadow(pv + 64) ; bnez ; ld zalloc ; add a4,a0,80 ; bnez a5 (taken) *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false.
    zstep. zstep. zstep. brF_t K4. clear K4.
    (* add a5,a0,72 ; srl a7 ; add a7 ; lbu shadow(pv + 72) ; bnez ; ld zfree ; bnez t0 (taken) *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false.
    zstep. zstep. brF_t K5. clear K5.
    (* lbu a5,0(a6) (shadow(pv + 64) again) ; bnez ; mv s1,a1 ; srl a1,a4,3 ; add a1,a1,s0 ; lbu shadow(pv + 80) ; bnez *)
    zstep. zstep. if_false.
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
    (* mv s2,a2 ; mv s3,a0 ; ld a3 = zalloc ; ld a0 = opaque ; lui ; addw a2 = 7176 ; li a1,1 ; jalr a3 *)
    do 8 zstep.
    first [ rewrite ret_pc_even by lia | idtac ].
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (SZP1 : shz0 psegs mm pv 112)
        by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
            unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
      assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mm)
        by (apply (rt_cellsA_eq_on m mm RT); intros x Hx; apply MU; cbn [outside]; repeat split; try exact I; lia)
    end.
    eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1].
  - (* the slow path: and a7,a3,7 ; blt a7,a6 (VER mod 8 < vk) back to af218 *)
    zstep. brF_t K0. clear K0.
    zstep. zstep. replace (Z.land VER 7) with (VER mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z.mod_pos_bound VER 8 ltac:(lia)) as VM8.
    brF_t_by K0 ltac:(rewrite !signed_small64 in K0 by lia; lia). clear K0.
    zstep. zstep. if_false. zstep. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep.
    assert (EB : bv_ltu (Z_to_bv 64 (bv_swrap 32 (wb + -16))) (Z_to_bv 64 (-8)) = false).
    { rewrite bv_ltu_Z, !Z_to_bv_unsigned. apply Z.ltb_ge.
      unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. clear - WBR. Z.div_mod_to_equations. lia. }
    rewrite EB; cbv iota. clear EB.
    zstep. brF_f K2. clear K2. zstep. brF_f K3. clear K3.
    (* both: and a3,a0,7 ; bnez -> unimp *)
    zstep. zstep. brF_f KTa. clear KTa.
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_false. zstep.
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false.
    zstep. zstep. zstep. brF_t K4. clear K4.
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false.
    zstep. zstep. brF_t K5. clear K5.
    zstep. zstep. if_false.
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
    do 8 zstep.
    first [ rewrite ret_pc_even by lia | idtac ].
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (SZP1 : shz0 psegs mm pv 112)
        by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
            unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
      assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mm)
        by (apply (rt_cellsA_eq_on m mm RT); intros x Hx; apply MU; cbn [outside]; repeat split; try exact I; lia)
    end.
    eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1].
Qed.

Lemma abiA_zaS_ok : abiA_zaS.
Proof.
  unfold abiA_zaS.
  intros RNG F fc sp lo pv S Q m st wb w body jk x1 x8 x9 x18 x19
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR CS SZP WBR WR SB SZS S0 S8 SM SI SST SPV RS RSS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_IBI_RA_ZA, IBI_STATE_SIZE, abiA_frame in *.
  change (7176 / 8) with 897 in RSS.
  unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS |- *.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 48)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 48)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  (* lia splits every visible disjunction: each store group shows only the placements it needs (A_iinitF) *)
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  (* the state's written field groups as small cells of their own; the grant's whole cell SB stays at m, hidden from
     the stores, and abi_state_rebuild puts the twelve cells together at the end *)
  pose proof (rw_cells_CB_sub m S (Z.to_nat 7176) body 32 4 ltac:(lia) ltac:(lia) ltac:(lia) SB) as SW1.
  pose proof (rw_cells_CB_sub m S (Z.to_nat 7176) body 68 16 ltac:(lia) ltac:(lia) ltac:(lia) SB) as SW2.
  pose proof (rw_cells_CB_sub m S (Z.to_nat 7176) body 88 8 ltac:(lia) ltac:(lia) ltac:(lia) SB) as SW2b.
  pose proof (rw_cells_CB_sub m S (Z.to_nat 7176) body 7160 4 ltac:(lia) ltac:(lia) ltac:(lia) SB) as SW3.
  change (Z.to_nat 4) with 4%nat in SW1, SW3. change (Z.to_nat 16) with 16%nat in SW2.
  change (Z.to_nat 8) with 8%nat in SW2b.
  apply (rw_cells_split_CB psegs m (S + 68) [] 16 _ [] [4; 4; 4; 4]%nat) in SW2; [| reflexivity].
  cbn [app mk_CB_cells] in SW2.
  hide SB.
  pose proof (munch_refl [(pv + 56, pv + 64); (S + 32, S + 36); (S + 68, S + 84); (S + 88, S + 96);
                          (S + 7160, S + 7164)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  (* beqz a0 (S <> 0) *)
  zstep. brF_f K0. clear K0.
  (* add a1,s3,56 ; srl a2 ; add a2 ; lbu shadow(pv + 56) ; bnez ; sd a0 -> strm->state *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false.
  (* both: and a4,a0,7 (before the store) *)
  zstep.
  unhide PVM. unhide PVA. unhide SPV. zstep. hide PVM. hide PVA. hide SPV.
  (* both: bnez a4 -> unimp ; mv a2,s2 ; mv a3,s1 *)
  zstep. brF_f KTb. clear KTb. zstep. zstep.
  unhide SM. unhide SST. unhide SPV.
  (* add a1,a0,32 ; srl a2 ; add a2 ; lb shadow(S + 32) ; mv a2,s2 ; mv a3,s1 ; bnez ; lui a4,8 ; add a1,a0,68 ;
     sw -> dmax (both: the two moves came before) *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 32) 4. sh_rd SZS 4. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep. zstep. zstep.
  (* srl a4,a1,3 ; add ; lb shadow(S + 68) ; bnez ; sw a3 -> wbits *)
  zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep.
  (* add a1,a0,72 ; srl ; add ; lb shadow(S + 72) ; bnez ; li a1,1 ; sllw a3,a1,a3 ; add a1,a0,88 ; sw -> wsize *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 72) 9. sh_rd SZS 9. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep. zstep. zstep. zstep.
  (* srl a3,a1,3 ; add ; lbu shadow(S + 88) ; bnez ; sd a2 -> window *)
  zstep. zstep. sh_atx ESVS SVS S (S + 88) 11. sh_rd SZS 11. zstep. zstep. if_false. zstep.
  (* add a1,a0,80 ; srl ; add ; lb shadow(S + 80) ; bnez ; sw zero -> wnext *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS 10. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  (* add a1,a0,76 ; srl ; add ; lb shadow(S + 76) ; bnez ; sw zero -> whave *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  (* lui a1,2 ; addw a1,a1,-1032 ; add a0,a0,a1 ; srl a1,a0,3 ; add ; lb shadow(S + 7160) ; bnez ; li a5,0 ; li a1,1 ;
     sw -> sane ; j *)
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 7160) 895. sh_rd SZS 895. zstep.
  rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep. zstep. zstep. zstep.
  hide SM. hide SST. hide SPV.
  (* mv a0,a5 ; the 5 restores ; add sp ; ret *)
  zstep. do 6 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 48)] => replace (a + 48) with sp by lia end.
  (* the shadows unchanged; the state's twelve cells at mf *)
  lazymatch goal with |- Q (MS _ _ _ _ _ ?mf _) =>
    assert (SZPf : shz0 psegs mf pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZSf : shz0 psegs mf S 7176)
      by (unfold shz0; rewrite (nshz_al S 7176) by (Z.div_mod_to_equations; lia); change (Z.to_nat (7176 / 8)) with 897%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    pose proof (abi_state_rebuild m mf pv S body _ _ _ _ _ _ _ ltac:(lia) ltac:(lia) SPV SB MU WM SW1 SW2 SW2b SW3) as SC
  end.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact CS | | exact SZPf | exact SZSf].
  (* wsize: sllw a3,1,wbits *)
  rewrite (shl1_swrap wb) in SC by lia.
  destruct SC as (j0 & j1 & jp & j3 & j3' & j4 & SC). exists j0, j1, jp, j3, j3', j4. unfold abi_state_cells.
  exact SC.
Qed.

End Walk.
