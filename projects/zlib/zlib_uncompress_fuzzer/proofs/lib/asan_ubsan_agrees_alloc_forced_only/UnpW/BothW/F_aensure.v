(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *) (* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import MM_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg AProto ABase AKit AKit2 ARep ARepFrame RT_stubs F_apoison F_aalloc3 F_ammap.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_aensure () := KReplay.lz_vm "##^OI:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothW5ABase7alayout00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C9!v]x3Lib5Frame3ivlC;!wj~!wj$9F_aensure7CANSEC28m3_cells!ux25Logic3and00C:!tf~!tf+poison<!s,%!tb%!tG~!tG&7F_ammap:rmap!tC&!xY}4Step8rw!uT~!uT04BImg5bsegs!|y>Z!|TI1K!|2A2I!|2~Cells4cell00K!t6~!t6-4C!#4o?7Z_to_bv!v4B1!t|~!t|/2!xO@1C!#8M~!#8M,5ATP88!uj~!uj/!uL~!uL14ATSD!t;~!t;06al_ctxC56Stdlib6ZArith6BinInt1Z3add!uo~!uo1al_t!t;~!t;0<al_space_beg!#7+y4Spec8AsanCtrl<K_SPACE_SIZE!#=y~Frame5munch!t5~!t5&wmono!#=e+5Lists7ListDef6Forall!#A$>prod!sF/!#3V50!#>l72or00!zv<2le!y`~!y`07AIMG_HIC!uZ;3fst!sC=snd!tx~!tx6LO!t[<8list_ind!yN~!yN%=disjoint_fromK!xO74Tru!#>G?!yQ$1!y39eq00C!s@76eq_indI!t@=!z,95False!s{:9!sC$!vW$!sE77f_equal!sC88!t_%_r!u{83an!uZ$!{M&9micromega:ZM!s1';!{b%!wm$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!wt<3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@!w47!sD,!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eK!zf5!{d-uni!t\?4kind!vD8!t|35!sJF6!sJF4K!ulL!te77EnvRing5PExpr!sI8!st13Op2!xW8!sp2!z3=!vb%!vBG3!sj<!#U'&2!tWE3!xZ<8B!t7&!sH6!{g-CZ!sT$Checker_soundK!#5U:1!yQ=bool!#X^-!sF81!tZA=!tZ0!sR6!|A&4f!#9E~!#9E&B!#RE&_transport!#>Y;6of_natC!#JU~ells:!t_%size".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* [comment removed for export] *)
Local Ltac band_keep :=
  ltac2:(Ltac2.Control.enter (fun () =>
    let keep := [@CEIL; @LO; @HC; @MFA; @NF4; @SP1; @SP2; @RU1; @RU2; @LSJ; @CX1; @CX2; @T1; @T2; @SHF1; @SHF2; @SHF3; @Hsp; @H] in
    let ids := Ltac2.List.map_filter (fun h => let (id, body, ty) := h in
                 match body with
                 | Ltac2.Init.Some _ => Ltac2.Init.None
                 | Ltac2.Init.None =>
                     if Ltac2.List.exist (Ltac2.Ident.equal id) keep then Ltac2.Init.None
                     else match Ltac2.Env.get [id] with
                          | Ltac2.Init.Some _ => Ltac2.Init.None          (* [comment removed for export] *)
                          | Ltac2.Init.None => if Ltac2.Constr.equal (Ltac2.Constr.type ty) constr:(Prop) then Ltac2.Init.Some id else Ltac2.Init.None
                          end
                 end) (Ltac2.Control.hyps ()) in
    Ltac2.Std.clear ids)).
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.slia ::=
  first [ exact I
        | lazymatch goal with |- context [shad _] => idtac | |- ~ _ /\ _ => idtac end; band_keep; lia
        | lia | split; [lia|exact I] ].
(* [comment removed for export] *)
Local Ltac band_lin :=      (* [comment removed for export] *)
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.


Local Ltac ub H := let X := fresh "Y" in pose proof H as X; unbox X.
Local Ltac aload ST8 i AEXPR :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let RD := fresh "RD" in
    pose proof (u64arr_read bsegs mm A ws i (nth (Z.to_nat i) ws w0) (wa AEXPR) ST8
                  ltac:(apply nth_error_nth'; rewrite ?upd_length; lia) ltac:(lia) ltac:(f_equal; lia)) as RD;
    step; clear RD
  end.
Local Ltac astore ST8 i :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let SOK := fresh "SOK" in
    pose proof (u64arr_store_ok bsegs mm A ws i (wa (A + 8 * i)) ST8 ltac:(rewrite ?upd_length; lia) eq_refl) as SOK;
    step;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ (wa ?E) (le8 ?v)) _) =>
      let S2 := fresh "STATS" in
      pose proof (u64arr_write bsegs mm A ws i v ST8 ltac:(rewrite ?upd_length; lia)) as S2;
      replace (A + 8 * i)%Z with E in S2 by lia;
      clear ST8; store_done; try clear SOK; rename S2 into ST8
    end
  end.

Section CANSEC1. Context {rc : runConstT}.
Definition ensure_entry := 0x400cc.
End CANSEC1.
Notation ENSURE_STACK := 448 (only parsing).   (* [comment removed for export] *)    (* [comment removed for export] *)

(* [comment removed for export] *)
Section CANSEC2. Context {rc : runConstT}.
Definition m3_cells (L : alayout) (m : amem) : Prop :=
     poison_cells m /\ rmap_cells m
  /\ rw_cells bsegs m 0xd93e0 [C1 (Z_to_bv 8 1)] /\ rw_cells bsegs m 0xd93e4 [C4 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m ATP88 [C8 (Z_to_bv 64 ATSD)] /\ rw_cells bsegs m ATSD [C8 (Z_to_bv 64 (al_ctx L))]
  /\ rw_cells bsegs m (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))]
  /\ rw_cells bsegs m 0xd6538 [C8 (Z_to_bv 64 (al_space_beg L))]                      (* [comment removed for export] *)
  /\ rw_cells bsegs m 0xd6540 [C4 (Z_to_bv 64 4294967295)]                            (* [comment removed for export] *)
  /\ rw_cells bsegs m 0xd6548 [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]       (* [comment removed for export] *)
  /\ rw_cells bsegs m 0xd6550 [C1 (Z_to_bv 8 0)].                                      (* [comment removed for export] *)

Lemma m3_cells_frame : forall L m m' W, m3_cells L m -> munch W m m' -> wmono bsegs m m' ->
  Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv)) W -> m3_cells L m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_aensure ()) [] "#&Z{p%1p%2p%3p%4p%5p'2g0000g001bS10g002ES11g002cS12Q!s%1g003HS13O1O1S14O1S15O1S16!s7%7O1S18O1g003mQ10Q11Q!sG%9O1O1pB1000S1:Q1:g004OS1;g004oS1<!s[$6TS1=f3f2O2g008QS1>g008lS1?f3O1Q!s5$:eS1@!s5,<ZS1Ag00>CS1Bf3g00@0S1C!u/5@NS1DQ!s%0!sC%!s//D!s/'!uY&EO1S1F!s2%G!s,%HO1!s$,S1I!s/'J!s:,Kg00A3S1Lg00ASS1Mg00C;S1Ng00DcS1OQ19Q1C!t4%2!uq$EIS1PQ1MO1O3S1QO4Q1>Q1AQ1Bf3Q!uE,DQ!t6/RQ1LQ!t+$EiS1SQ1OQ18g00GQS1TO2S1UO1Q!s}-V!s}0g00GoS1W!sk+I]S1X!sk+KES1YO2!sh1Z!tg2Y!sc%Q!s^-M2S1[f4!uP%!sb,!tI3NaS1\Q!sP%Q!wv0!wM%4!w,1]O2!t95O>S1^!t9B!t&7!xi2!xo5FO1S1_!tH%`!tW1a!s5/!s9%b!th5PkS1c!thP!tq/!t2$S1dO1S1e!t8/f!t8'!xZ&!si$D!s%~!{n%!s$=S1g!sGAO1S1h!u}3S1i!wjA!uk0j!v}2Q1\Q!v{%g00R`S1kO2!w,5!w&:DQ1d!tl1l!t,'NQ!}O&T!t|3mO4!t1$!s$0g00TRS1nf2f4f3O3g00V9S1oQ1Bf5f4!s7$W`S1pg00XAS1qg00XaS1rQ1rO2S1sQ1s!#4q$Y?S1tg00YYS1ug00Z5g00[eS1vQ!sT$f0O3S1wO2Q!sE$\BS1x!s@/yg00\_O2O2S1zQ1tQ1uQ1y!vE$[f8O1Q1]O2S1{!sg$!s=/C!z;72!#5S'|!vG1}O2Q1w!us%i202ivpB0120f4O3Q1=f8f6O2!#82$!s+/f0Q1?f5O1!x_$@f6!s0&!wg$6Q1KQ!#5E06Q1RQ!#4Y06Q1WQ!#4&06!#4&4Q1[f7!}$?6!ur&7!v1&!sf4^!sfD!~I3Q1c!sZDfQ!{U16Q!{9;!tg$!{4=6Q1lQ!zK9!vz&7!vz/7!vz57!vz57!vz57!vz98!u^?7Q1{!vn6!sZC!vn7!sZC!vn37!vn<8!vnA7!vn;Q1nf6f8f7O3Q!~/%9f8O3Q1pQ!}m'Q!|x5<!|x+~!|x/!s=$!|J/!|D&!sw$=f<f:!|D;@f9!x>/:!x>5:!x>5:!x>5:!x>9;!w-?:!u4&;!|:=!sfC!xJ7!sZC!xJ3:!xJ<;!xJA:!xJ=!t&';!vn5;!vn5;!vn5;!vn9<!uR?;Q1~!vb6!sZC!vb7!sZC!vb3;!vb<<!vbA;!vb9Q1nf:f<f;!|++=f<!|+D@!|+'20!|+/@!|+:!sw$=f@f>!|+;!tq$=!x25>!x25>!x25>!x29?!vz?>!u&&?!{z=!sfC!x>7!sZC!x>3>!x><?!x>A>!x>;!t$'?!vY5?!vY5?!vY9@!u=??Q20!vM6!sZB!vM8!sZC!vM3?!vM<@!vMA?!vM7Q1nf>f@f?!{c+Af@!{cDD!{c+1!{c/D!{c:!sw$=fDfB!{c@A!wu5B!wu5B!wu9C!ve?B!to&C!{P=!sfC!x%7!sZC!x%3B!x%<C!x%AB!x%9!s~'C!vD5C!vD9D!u$?CQ21!v86!sZB!v88!sZC!v83C!v8<D!v8AC!v85Q1nfBfDfC!{9+EfD!{9DH!{9+2!{9/H!{9:!sw$=fHfF!{9@E!w`5F!w`9G!vP?F!t\&G!z~=!sfC!wl7!sZC!wl3F!wl<G!wlAF!wl7!s|'G!v/9H!tk?GQ2!u{7!sZB!u{8!sZC!u{3G!u{<H!u{AG!u{3Q1nfFfHfG!zg+IfH!zgDL!zg+3!zg/L!zg:!sw$=fLfJ!zg@I!wK9J!v;?J!tI&K!zT=K!sfB!wW7!sZC!wW3J!wW<K!wWAJ!wW5!sz'KQ23!uE6L!ti?K!uE9!sZC!uE3K!uE<L!uEAK!uE1Q1nfJfLfK!yt+MfL!ytDP!x:&!yq/P!yq:!st$=fPfN!yq@M!sm&N!y==N!vB?N!vv9O!sZB!vv3N!vv<O!vvAN!vv3!sx'O!tg9P!tg?O!tg5O!tg<P!tgAO!tg/Q1nfNfPfO!x]+QfP!x]DT!x]6T!x]:!st$=fTfR!x]@Q!v49R!v4?R!v45R!v4<S!v4AR!v41!sv'S!t15S!t1<T!t1AS!t1,Q1nfRfTfS!w=+UfT!w=DX!w=6X!w=:!st$=fXfV!w=@U!uV5V!uV<W!uVAV!uV/!st'W!st<X!stAW!st'Q1nfVfXfW!vJ+YfX!vJD\!vJ6\!vJ:!st$=f\fZ!vJ@Y!uA<Z!uAAZ!uA/Yf[fZ!uA+\f[!uAD_!uA6_!uA:!st$r!s%$uQ1Tf0O2S24!s^%f2f1O2!#p~92!#i{6!s%52Q1EO1S25O1S26!#j6,27!#jE-!s$3S28O2S29!tW$!tND!sq0S2:!s3/;f3O2S2<g00^OS2=Q1<Q1;Q1<O1!ve1!vb$28Q!#mH%Q1yQ2;O2O2S2>!w$3f!w$6f!w$:0O3g00_1S2?f1f6f5O3i212HWpB1121i221W!sQ$2!t^0!tC5e!tC&S2@!tF/e!tF9S2A!yp$<O1!tO$``S2BQ2?!s;'!#p{$e!sS$1!v3$q!xw'!v<6!t\5h!t\+C!t\/h!t\;Df0O3Q!uz$8f7O3!ut%!t3Bi!w-6i!t0;E!|z$<!zt$3S2F!t=$!s:&3f2O3S2G!#h`$!tJ%!}d%i231l!s7$3f0!uxPk!ux+H!tn/k!xv=!uu%;f:!uuJl!uu6l!t,9!u^%g00a<S2I!#u=%3f2O4!v+%J!#3<1!t;5m!t;6m!t;9g00a\S2K!vG$sO1S2Lf!#U%$<Q!tK+6f5O4f4O3S2MO3S2N!|t,1\f?f>O2f7!t;$f6f?!tF$2?f5!s@$!}i$O!#6M'2KQ2L!zw$!t;$P!t934f3O4!xP%QO3S2R!sX&!sP55f4O4f3O3S2SO3S2Tg00b6!sR&2L!uG%p-0f0g00bRg00bnS2Un1011230002!s%$!s#$i241!|N%4Q2BQ2Mf0O6S2VQ2Ug00cKS2WQ2Of0O2i252H0pB2125i261H!s\$6f0O1!s0%Q1s!tL$!#45-!#zd&!x,$X!w\&x!s;/Y!#4O'Z!s^'Y!x#&r!x;6r!x;'2X!x;%!y#Bt!sj6t!{C:1O3!wl'LQ1s!|~%!wC3<f;O4f:O!wE$[!sV0!wZ$!sV3=f<O4f;!sV%\g00cjS2]!ws$L!ws+Q2Lf0f5f0i271p!wo2127123!wj&!t8%5!#|f$!t81>f=O4f<O3!x1%^!tj%f!s9$S2_Q!tD%!wk&!tD$1sf0f7f1!t?E6f5!t?5?f>O4S2`f=O3f1O6S2aQ2K!sU$Q2`O3S2b!s6&7!s[,@f?O!|^$c!{z%1sf8!sD,Af@!sD%dg00dGS2e!u#$!sE'BfAO4S2f!s;$!uT$9fAO3S2g!xl$!yX4|!#54'h!xo/|!xo&S2i!y^K~!y^6~!#7k:j!#p-$!#30,NfMO2fF!#30$EfN!{X%kQ2?fD!sC$3S2lO2S2mpB1125!s+$6!#Bo&0127!uf&8f@O3S2nf0Q2gQ2eQ2LfB!},;!vW,EfDO4S2oO3S2p!}=1Q!s<%q!}>+r!so'q!u^&}!ur6}!}>+p!v^Gp+01!#rd+s!sp-!s@+!wV$t!}J7!vg/OfNO2fG!vg%FfOO!#6q%E!s@$3O2!v^10123!v9BDfCO4S2uO3S2v!v93!s<$w!v9+x!so'wQ!yh'2iQ2v!uy02jfCO3g00deS2yQ2kQ2lp-!#=,'!s%%Lg00e@S2zg00elS2{g00fXS2|Q1rg00gAS2}!s1&jS2~Q!s%'g00hIS30O1O1S3!s'$2O1S33O2S34Q!sf$Q!sa$Q3!v9$!s1%0O2O!$3n$hhS35O2Q1LQ2zQ2{!sY&!sb31!sb+2~Q!t=$!sg$Q!sb%PQ2zO1!s7$1;!s2$g00iTS36!sc$6!u0%j2S37Q1rf4O2f2g00jPS38Q1rO1O4f1Q!sC%!u0$9O4g00jnS3:!sF$g00kLS3;g00l0S3<!s;'l[S3=g00m:S3>Q3>g00mZS3?g00n:S3@Q!sQ&Q3=Q!sG$Q!sB%^S3A!sB:oBS3B!sB;fS3C!uC$10QS3D!v-$8O2S3Eg0114S3Fg011[S3G!xD$!$;;%2S3HO4g012>S3IO7Q!t/9Q!t&$Q!sb&4O2S3JQ3FQ!t6&;O2S3KO4Q3IO7O7g012^S3L!sp7f6O6!sH$3BS3MQ3>O1Q3;!tB9!tY@K!tN$!t_%!w_$N!tN&Q!s}^g013dS3O!t0$N!t,'2!vJ+PO3S3Q!tH$E!t=4A!u<V!sr%H!sr+!sS@!w9%!u^'O7O8O8O8g014G!s],?O2S3Rg014if0f2g015[S3Sg0165S3Tg016US3UO2Q2KQ!s6$75f0f2O2Q3UO3dg017a!um$Tf1O3O4S3Vi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x!#BK$;i2<4__x!#5}$<i2=4__x!#=J$=i2>4__x4!s4$>i2?4__p!s^%?!#473!#5r+!t|$1uf3!#5E%f4!#58%;f!#zX'f2f3O2!{j$!#7:+3!~?$!~w$uf6f3!#7e$!#VP2pB112;!s+$<!s+$=!s+$>!s+$?f0!sv%fFQ!#8m&2tfG!tV$FfGfNfOf2fKfLO8i2@7__arith!v8$@fCf0O1O4Q2mei2A2H!v4%Ai2B2H!un%Bf:f0O6!sV$A!s8$5f9!s8+5!#F?$!#FI$2!s00!sd&0!#NO$!s4%!sf%!sZ%!#9Y$i2C1x!s1$Cf3f2f1f0O4n2012!#B5$0002014112C!s7+Q2L!#=j%0Q2SO3S3W!#;0/>f=O2f6!vt%5f>!#;0&4!s@$3!w%,0123Q2QO1f0Q3S!s}$SO2O1S3X!u:%Q2?Q2Q!$1+$!#S2%i2D2I!#I8$D!s+$2i2E2hi!s2$Ei2F2lo!s2$F!uB$2i2G1zn200112701012112G12Gi2H1a!sP$Hfaf5O6i2I3HA!te%Ii2J2H!w6%Ji2K2Hk!s2$Ki2L1!s1%Li2M1!sH%M!zQ&24Q29Q2<Q2?fa!#G{$!yd:L!s+$MQ!#X_<!#CO4b!#?l&3Y!#@^-bO!#RO@Q3YQ1C!$W8$3Z!#T++!#XAEa!t@+[!t@/a!t@9!#X>+Q!#X9/Q3[Q3Z!#X;^d!tV+\!tV/d!upD\Q!uh,!#@r&AQ!#WB&2GQ2@!sH-!wf-!#W3Rg!tp+]!tp/g!tpD]!tp6DQ!#V-,2EQ!#Tj0Q2HQ3Z!#Tl,Q2H!|p'5!sC&3O2S3^!#To+RQ2TQ2VQ2UQ2WQ3^f0O2!#3F4!#Ri0!#KZ4n!#Gt5nO!#R4Pp!sj6pO!#R4=[Q2\Q2^Q2_Q2aQ2bQ!#N=$dQ!#Mw%!#Mh$!#M\9x!w]+_!t?/x!t?&S3`!u-Kz!sp+a!sp/z!u19S3b!#M_2Q3a!w}%!#Ma&Q3aO2O2S3cQ2?fD!sF&3S3dO2S3e!#Md<!#MX7!#Lj4y!w06yO!#LjOf{!ul+f!sm/{!ww>!ui0f!ui%!#Lc&Q3fO!#Ld&!sC&!#Lf;!#Kx-!x+'3`!#Kx23bfCO3Q2yQ3cQ3d!#>b0!#Ib$!#I^&!#IS$!#I1%2O2f1Q39O4Q!#I-%!#DM;!#Hh7Q!#FL95O6!#D#XHQ3FQ!#E?+D!u7$]O2O3S3g!#Ch%S3h!slB!sf2}O2O3!t#$P!#DS+!#Exa!t1%g!t1&3ZO2S3i!t42Q3hO7O8Q3RQ3V!#DS$!#DG$!#D>$!xS$;!s+$<!s+$=!s+$!#Ch1>f3!#B7%2Q1\f0!{30f0!uT$f1!x|'!z1'1\f!zq'j!z;%!#DJ'3jO!#Ce-!#CY6!#CS'Q28!zt,!#E'%FfG!{c&f2O5!#CG13e!#:}$!#>O$!#C;~!#]w&!#C691!#C68!#C%0!}~&j!~=+k!vJ%!#C:&Q3k!}_'4Q!sC%!#C=6Q!#C-0Q2C!#>#-!s+$!#C&%!s+$E!s+$!#Bv%!#Bq6!sF$Hf]f1O6Q2?f]!tv&`!tv&!t+$Q!#zJ'`!$cn6!#uc1!s>2_O1S3l!#uC13m!s,%n!s<1o!#y33C!t94!s+2!s/5!s+%!$b2'S3p!t1/q!t@/!s$+2O1!tICD!t=7!s2%`!sz8!t&cDQ!$ra0!s$1S3r!t$G!t{2!s>2G!s~7sO1S3t!s:-!t5C!sr$3s!sn0!sZE!t1/S3u!#~W1!s$+S3v!$&Y-`!$o3;!yi%!s$/S3w!w?F2Q1!zs5!sA$!zt3!s|'x!s5-!u+0S3y!tz@!s`/S3z!tk=!x~;D!sD325O1S3{!sy'!$jg/!s$2!x4F!tH5!vx%!s}D!w},S3}!uy13r!tDF!s%A!$rXC!wL3~!tQ2u!tQ7D!s%Oh!tOAS40!w$4UO1S4!s7'4!tn/42!vH$43!yC;!wK/I!t834!$\u%!{u=!{+-3qO1S45!sb'6!sq17!v6d!s%$!us$!s$E!wk148!$K;0=fbf`O2fZ!uP&bQ3oQ!~Z1cQ3wQ!|q1cQ3zQ!z11cQ3rQ!xq1cQ3uQ!w51cQ!vg1cQ47Q!tb3!sS'd!tG5d!tG5d!tG5d!tG5d!tG2d!tG3Q1=fffdO2!$5l'f!tM5g!tM5g!tM5g!tM5g!tM2g!tM5!sQ'h!t25h!t25h!t25h!t22h!t21Q1=fjfh!uW-j!t85k!t85k!t85k!t82k!t83!sO'l!su5l!su5l!su2l!su/Q1=fnfl!u,-n!s{5o!s{5o!s{2o!s{1!sM'p!s`5p!s`2p!s`,Q1=frfp!t[-r!sf5s!sf2s!sf/!sK't!sK2t!sK'Q1=fvft!t1-v!sQ2w!sQ,!st'x!#4>5!#Ck149!#9}H!s2/!#:-,!#CT-!s$7S4:!#3p2;!tp14:!tO62:!#4P4<!s^1!#4>3x!#7Y3!#;{,!#6s&!tj1=!$@3%!vK7!#6J$!#7I1>Q42!|G/zfxO2fn!sh&zQ49Q!uV1{Q4:Q!u11{!u15{Q!tY1{Q!t82!sO'|!su5|!su5|!su2|!su/Q1=f~f|!y_-~!s{4p+01@!s~4!s<%!t%0!s9&!t+/!sS-A!si8A!si5A!si,Q1=p+01C!s=$!ts,!s:$!su8D!su5D!su/!sQ-E!sQ5E!sQ'!tF&G!s;$!tF1G!s]5H!s]'S4?Q2yQ1?!s<$O!%-k%!s3/!sY,!$ta%S4@!s?3!$l=$S4A!s?3!$dC1!s<&!$\p5p+01!$\s3S4B!sc5\!sT,!#RY$4C!su4^!su:DO4S4E!sx3!$Q}5!sf:FO4S4G!sf3!$NN$S4H!s?3!$KC8!u3+!$KF3S4IO4S4J!sk0!$KO$S4KO2S4LO2S4MO2S4NO2S4O!#<U&S4PO2!x7$!s`,!z'&S4Q!tf2!#>=%S4R!s?3!#;}$S4S!s?3!#:7$S4T!s?3!#8s$S4U!s?2!#8%%S4V!s<0!#8/$S4WO2S4XO2S4YO2S4ZO2S4[O2g018@S4\!sW&!{3$I!uD-f5f\f[fYQ3og01:4S4]Q!$,w,!s%~!s%A3!%>m'S4^!#7M4_!s95!#U:@!s$8!#d=4!$-N$!#d-+!#a,?!#b/$TO2S4a!$'p+!#9%$!#OY$S4bO2S4c!#a:'!#a38Q1uQ1TQ4bO2f!$B2$@!tibO!to,3oO2S4dQ4c!#bp%E!t\G\Q3o!t_$Q28!tdlKQ3FQ4d!tNF2;!u-$!tF'O5Q2?!z~$!te$]g01:TS4eQ3v!x8$3eO:S4fQ2yQ4RQ4[Q!{W9wQ3yfQ!{W'wQ4]Q4^O1S4g!uOa!xm&i!xUI3Z!uO,S4h!xXnwO2S4iQ!#hJ'!xXKw!tb$!xXui!xXJw!xX9!wg%eQ3y!xS+!xP$SQ4Z!xP:zQ3}fM!xP'z!sg$_!~Gc!~<36O1S4jO2S4k!~7Jj!~7xzO2S4lQ4k!x]Rz!t_$!x]ul!x]Jz!x]9z!x]'}!x]1TQ4Y!x]:rQ3~fI!x]'rQ4gQ!|_prO2S4m!|_Ur!|_zm!w$Jr!w$9r!w$'~!w$1UQ4X!w$:uQ43fE!w$'u!sg$`!|_r3{O1S4nO2S4o!|_Jn!|_xuO2S4pQ4o!x]Ru!t_$!x]up!x]Ju!x]9!wt%eQ43!x]1VQ4W!x]944Q1QfA!x]&44Q!#D<$!$K#%4q!#6Fp!$Cw$4r!xbI!sX+!#<&+s!xjm44O2S4tQ4r!xjQ44!tg,!xout!xoI44!xo8!x-%4eQ1Q!x-%u!xr%!xi97Q48f@!xi'7!#6Jr47O2S4v!#6JS47!#6Jyv!vzJ7!vz97!|k'8!|k+O4!s$,!#UV+eQ2y!#UW,4P!#Pc1!#[g2!s<&!#Yv$S4wQ1>Q!#Q#3!#V}%S4xQ4?O2S4yO2S4zO2!xK:9Q4;f=!xK'9!xKt9O2S4{!xKU9!xKz{!xKJ9!xK99!xK';!#680wQ4z!w$::Q4<f9!w$':!w$t:O2S4|!w$U:!w$z|!w$J:!w$9:!w$'<!w$1QQ4yQ!#O0%xQ4?!w4:=Q1mf1!w4'=Q4qQ!#8\o=O2S4}!#8\T=!#8\~}!w9J=!w99=!#8\&!$1Q$4~!#8\>>Q42f0!w#'>!{5t>O2S50!{5U>!{5y50!vzJ>!vz9>!{5'2!#8\3!#8J+e!{<$@Q1>Q!#fV4!$'p@2!s27!$,7$!#nN/!s$=S5!$,4R!s%-!%-XA5!#eL253O4S5!#:r252Q4BO4S55Q4OO2S56O2S57!#:S:1KQ1Qfz!zB&1K!~Cs1KO2S58!~CT1K!~C~58!zGI1K!zG81KQ!#Cl&2yQ4AQ57!v{:RQ1Vfv!v{'RQ4]Q33O1S59!#I[p4O1S5:O2S5;!#I^H5!#9$,S5<!x^nRO2S5=Q5;!x^RR!tb$!xYu=!xYJR!xY9R!#7v&V!}=$!xc'54Q56!xc951Q53fr!xc&51!#7|r51O2S5>!#7|S51!#7|y>!w$I51!w$851!w$&5!#SG055Q4O!w$:2Q4Bfn!w$'2!w$t2O2S5?!w$U2!w$z?!w$J2!w$92!#;~&B!w$04EQ4N!#@$9CQ4Dfj!w$$X!#<o+C!so'D!so1GQ4M!#5X9bQ4Fff!#5X&b!wqs1bO2S5@!wqT1b!wqz@!#3uIb!#3u8b!w$'F!w$1HQ4L!w$:fQ1ifb!w$'fQ59Q!#7wofO2S5A!#7wTf!#7wyA!w$Jf!w$9f!#7w&i!w$1JQ4K!w$:jQ4If^!w$'j!{&tjO2S5B!{&Uj!{&zB!w$Jj!w$9j!{&'I!w$,!vw9lQ1mf]!vw'l!#ERslO2S5C!#ERTl!#ER~C!v|Jl!v|9lQ!#Pb%!#^G-O4O4Q4PeO4O4i2N2Q!$_\$Ni2O2Q!%#{$O!$]T&111!$_D$12!s/&!$`0$i2P2Q!$`0$P!sREQ2Q!$^Z$Q!sRER2Q!$_:$R!sR=i2S2P7!sL$Si2T2P!$ah$T!t+EU2P!ud%U!sREV2P!v+%V!sREW2P!v+%W!sREX2P!v+%X!sREY2P!v+%Y!v+?Z2DC!xk$Zi2[1D!s1$[!s]$1i2\2WM!s2$\i2]2MU!s2$]i2^2C9!s2$^i2_3C8'!s3$_!t621!tb5`2C!wB%`!sREa2C!wb%a!sREb2C!wb%b!$dj'!sR<c3C4!u#%c!sSEd2C!wc%d!sREe2C!wc%e!u#Ef3C1!tS%f!sSEg2RC!s2$g!tSEh2P!sR%h!sRC!s+$2i2i2m!tX%ii2j1m!s1$ji2k1L!s1$ko").
Qed.

Lemma m3_cells_frame_rc : forall L m m' W, m3_cells L m -> munch W m m' -> wmono bsegs m m' ->
  Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv)) W -> rmap_cells m'.
Proof. intros L m m' W MC MU WM HW. exact (proj1 (proj2 (m3_cells_frame L m m' W MC MU WM HW))). Qed.

(* [comment removed for export] *)
Definition ensure_ret (L : alayout) (RNG : footprint) (sp : word) (st : astate) (c nf lo : Z) (sj : list word) (m : amem)
    (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
  let r := get_cls st c in let FA := afreearr L c in let mfa := c_mapped_free_array r in
  fp_le RNG RNG' /\
  exists new sj',
     (   (4 * nf <= mfa /\ new = mfa /\ st2 = st /\ RNG' = RNG)
      \/ (mfa < 4 * nf /\ new = rup (4 * nf) K_FREEARR_MAP /\ st2 = put_cls c (cls_set_mapped_free_array new r) st
          /\ rw_cells bsegs m' (FA + mfa) [CB (Z.to_nat (new - mfa)) (repeat (Z_to_bv 8 0) (Z.to_nat (new - mfa)))]
          /\ fill_at m' (shad (FA + mfa)) (shlen (new - mfa)) 0xfa
          /\ rng RNG' (FA + mfa) (new - mfa) /\ rng RNG' (shad (FA + mfa)) (shlen (new - mfa)) /\ fp_bw RNG'))
  /\ 4 * nf <= new <= K_FREEARR_MAX /\ mfa <= new /\ new mod K_FREEARR_MAP = 0
  /\ munch [(bv_unsigned sp - ENSURE_STACK, bv_unsigned sp); (FA + mfa, FA + new); (shad (FA + mfa), shad (FA + mfa) + shlen (new - mfa));
            (al_t L + 2800, al_t L + 3168); (aregion_info L c + 24, aregion_info L c + 32)]%Z m m'
  /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
  /\ rw_cells bsegs m' (aregion_info L c + 16)
       [C8 (Z_to_bv 64 (c_num_freed r)); C8 (Z_to_bv 64 new); C8 (Z_to_bv 64 (c_allocated_user r)); C8 (Z_to_bv 64 0);
        C8 (Z_to_bv 64 (c_mapped_user r)); C8 (Z_to_bv 64 0)]
  /\ u64arr bsegs m' (al_t L + 2800) sj' /\ length sj' = 46%nat
  /\ azero m' (shad (FA + new)) (shlen (K_FREEARR_MAX - new))
  /\ m3_cells L m'.

Lemma rup18_facts : forall x, 0 <= x -> x <= rup x 262144 <= x + 262143 /\ rup x 262144 mod 262144 = 0 /\ (x mod 262144 = 0 -> rup x 262144 = x).
Proof. intros x Hx. unfold rup. Z.div_mod_to_equations. lia. Qed.

Lemma ensure_spec : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c nf lo : Z) (sj : list word),
  let r := get_cls st c in let RI := aregion_info L c in let FA := afreearr L c in let mfa := c_mapped_free_array r in
  stk bsegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - ENSURE_STACK ->
  mem_inv bsegs m -> tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 RI -> a2 = Z_to_bv 64 (aregion L c) -> a3 = Z_to_bv 64 nf ->
  m3_cells L m ->
  rw_cells bsegs m (RI + 16)
     [C8 (Z_to_bv 64 (c_num_freed r)); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 (c_allocated_user r)); C8 (Z_to_bv 64 0);
      C8 (Z_to_bv 64 (c_mapped_user r)); C8 (Z_to_bv 64 0)] ->
  u64arr bsegs m (al_t L + 2800) sj -> length sj = 46%nat ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  (* [comment removed for export] *)
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 -> 0 <= nf -> 4 * nf <= K_FREEARR_MAX ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  (* [comment removed for export] *)
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 -> rng RNG RI 128 ->
  AIMG_HI <= al_ctx L ->      (* [comment removed for export] *)
  iclr (al_t L) 4096 ->      (* [comment removed for export] *)
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      ensure_ret L RNG sp st c nf lo sj m st2 RNG' m' ->
      implS bsegs RNG' (aembed ATOP (k st2 true)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom bsegs))) ->
  implS bsegs RNG (aembed ATOP (ensure_free_array st c nf k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ensure_entry) fc None m (seg_rom bsegs)).
Proof.
  intros until sj. cbv zeta.
  intros ST CEIL LO MI TP -> -> -> -> MC REG STATS LSJ AZ SBE HC MFA MFAM NF NF4 SP1 SP2 SP3 CX0 CX1 T0 T1 TCX SCX TSP RIMG RSTK RCTX RT RRI CXI TIC KONT. band_lin.   (* [comment removed for export] *)
  box TCX. box SCX. box TSP.
  pose proof MC as MC0. destruct MC0 as (PC & RC & TI & TK & T88 & TSD & CT & ISB & IREL & ISE & IPRE).
  unfold AIMG_HI, AINSTANCE, ATP88, ATSD, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN, ensure_entry in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR.
  set (mfa := c_mapped_free_array (get_cls st c)) in *.
  assert (RIE : aregion_info L c = al_space_beg L + 137438953472 + c * 128) by (unfold aregion_info, K_SPACE_SIZE, ARI_STRIDE; change (2^37) with 137438953472; reflexivity).
  assert (FAE : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384) by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; change (2^32) with 4294967296; reflexivity).
  pose proof (munch_refl [(bv_unsigned sp - ENSURE_STACK, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  iprefix.
  carve_frame 48%nat ST.
  step. step. step. step. step. step.                          (* [comment removed for export] *)
  rewrite RIE in REG |- *. rewrite FAE in AZ.
  step.                                                        (* [comment removed for export] *)
  zstep. step.                                                 (* [comment removed for export] *)
  step. if_cases KE; zify_cond KE.                             (* [comment removed for export] *)
  { (* [comment removed for export] *)
    assert (KE' : 4 * nf <= mfa) by (rewrite Z.shiftl_mul_pow2, Z.mod_small in KE by (clear -NF NF4; lia); clear -KE; lia). clear KE.
    step. step. step. step. step. step. step. step.            (* [comment removed for export] *)
    lazymatch goal with FRM : rw_cells bsegs ?mm (bv_unsigned sp + -48) _, STK : stk bsegs _ lo _ |- _ => release_frame FRM STK (bv_unsigned sp) end.
    apply evtF_done. unfold ensure_free_array.
    replace (nf * 4 <=? c_mapped_free_array (get_cls st c)) with true by (symmetry; apply Z.leb_le; fold mfa; clear -KE'; lia).
    eapply KONT. unfold ensure_ret, K_FREEARR_MAX, K_FREEARR_MAP. cbv zeta. fold mfa. split; [apply fp_le_refl|].
    exists mfa, sj. split; [left; split; [exact KE'| split; [reflexivity| split; reflexivity]]|].
    split; [clear -KE' MFA NF4; lia|]. split; [clear; lia|]. split; [exact MFAM|].
    rewrite FAE, RIE.
    split. { eapply munch_weaken; [| exact MU]. unfold sub_fp. cbn [outside]. clear. intros x Hx. tauto. } split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [assumption|]. split; [assumption|]. split; [exact LSJ|].
    split.
    - eapply azero_frame; [exact AZ | exact MU | exact WM |]. intros Hp. cbn [disjoint_from].
      assert (SHR : 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)
                    /\ shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa) + shlen (536870912 - mfa) <= 0x10007fff8000).
      { rewrite shad_div, shlen_div. unfold ASHOFF. clear -SP1 SP2 HC MFA. Z.div_mod_to_equations. lia. }
      clear -SHR CEIL LO. split; [lia| exact I].
    - eapply m3_cells_frame; [exact MC | exact MU | exact WM |].
      apply Forall_cons; [cbn [fst snd]; clear -CEIL LO CX1; unfold AIMG_HI, AIMG_LO; lia | apply Forall_nil]. }
  (* [comment removed for export] *)
  assert (KE' : mfa < 4 * nf) by (rewrite Z.shiftl_mul_pow2, Z.mod_small in KE by (clear -NF NF4; lia); clear -KE; lia). clear KE.
  pose proof (rup18_facts (4 * nf) ltac:(clear -NF; lia)) as (RU1 & RU2 & RU3).
  set (new := rup (4 * nf) 262144) in *.
  zstep. zstep. zstep. zstep. zstep.                           (* [comment removed for export] *)
  setreg 8 (Z_to_bv 64 new) ltac:(rewrite Z.shiftl_mul_pow2, land_align2p18 by (clear -NF NF4; lia); f_equal;
                                   subst new; unfold rup; clear -NF NF4; Z.div_mod_to_equations; lia).
  zstep. zstep. step. if_cases KC; zify_cond KC. { exfalso. clear -KC RU1 RU2 NF4. Z.div_mod_to_equations. lia. }   (* [comment removed for export] *)
  lstep.                                                       (* [comment removed for export] *)
  zstep. zstep. zstep. zstep.                                  (* [comment removed for export] *)
  unfold aregion, K_REGION. change (2^32) with 4294967296.
  setreg 9 (Z_to_bv 64 (al_space_beg L + c * 4294967296 + 3758096384 + mfa)) ltac:(f_equal; clear; lia).
  step. if_lit.                                                (* [comment removed for export] *)
  step. zstep. step. step. step. step.                         (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  (* [comment removed for export] *)
  apply evtF_done. unfold ensure_free_array.
  replace (nf * 4 <=? c_mapped_free_array (get_cls st c)) with false by (symmetry; apply Z.leb_gt; fold mfa; clear -KE'; lia).
  replace (rup (nf * 4) K_FREEARR_MAP) with new by (subst new; unfold K_FREEARR_MAP; f_equal; clear; lia).
  replace (K_FREEARR_MAX <? new) with false by (symmetry; apply Z.ltb_ge; unfold K_FREEARR_MAX; clear -KC; lia).
  cbv iota. unfold ev. rewrite aembed_vis. cbn [aev_tree]. unfold PROT_RW, F_FIXED.
  unfold region_beg, K_REGION, K_FREEARR_OFF. change (2^32) with 4294967296. rewrite SBE. fold mfa.
  set (FAM := al_space_beg L + c * 4294967296 + 3758096384 + mfa) in *.
  assert (FAM8 : FAM mod 4096 = 0 /\ 0x10007fff8000 <= FAM /\ FAM + (new - mfa) <= al_space_beg L + 137438953472 /\ (new - mfa) mod 4096 = 0 /\ 0 < new - mfa).
  { subst FAM. clear -SP1 SP3 HC MFA MFAM KE' RU1 RU2 KC NF. Z.div_mod_to_equations. lia. }
  destruct FAM8 as (FA1 & FA2 & FA3 & FA4 & FA5).
  assert (FA0 : al_space_beg L + 4096 <= FAM) by (unfold FAM; clear -HC MFA; lia).
  name_sp sp (-48).
  eapply rmap_spec with (addr := FAM) (size := new - mfa) (lo := lo).
  all: try lazymatch goal with
       | |- stk _ _ _ _ => rewrite Hsp; eassumption
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- _ <= bv_unsigned _ - _ => rewrite Hsp; clear -LO; lia
       | |- mem_inv _ _ => assumption
       | |- rmap_cells _ => eapply m3_cells_frame_rc; [exact MC | exact MU | exact WM | apply Forall_cons; [cbn [fst snd]; clear -CEIL LO CX1; unfold AIMG_HI, AIMG_LO; lia | apply Forall_nil]]
       | |- rng_aimg _ => exact RIMG
       | |- rng _ _ _ => solve_rng
       | |- @eq word _ _ => reflexivity
       | |- _ mod 4096 = 0 => assumption
       | |- 0 < _ - _ => exact FA5
       end.
  all: try (unfold AIMG_HI; clear -FA1 FA2 FA3 FA4 FA5 SP2 CEIL LO; rewrite ?unsigned_lit by lia; lia).
  { (* [comment removed for export] *)
    intros a RNG' ms' NE P1 P2. unfold fixed_answer_ok, is_err, TWO64.
    replace (2 ^ 64 - 4096 <? a) with false by (symmetry; apply Z.ltb_ge; clear -P2 FA5; atop_facts; lia).
    replace (a =? FAM) with false by (symmetry; apply Z.eqb_neq; exact NE). cbn [negb orb]. rewrite aembed_aundef_. apply implF_ret_unr. }
  (* [comment removed for export] *)
  intros RNG' m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' RP.
  destruct RP as (FPLE & _ & MU2 & WM2 & MI2 & ST2 & ZNEW & GR1 & GR2 & BW & RC2). unname_sp.
  (* [comment removed for export] *)
  apply (rng_fp_le _ _ _ _ FPLE) in RIMG. apply (rng_fp_le _ _ _ _ FPLE) in RSTK. apply (rng_fp_le _ _ _ _ FPLE) in RCTX.
  apply (rng_fp_le _ _ _ _ FPLE) in RT. apply (rng_fp_le _ _ _ _ FPLE) in RRI.
  (* [comment removed for export] *)
  xport FR MU2 WM2 ltac:(clear -SPR CEIL LO FA2 FA3 SP2; lia).
  xport REG MU2 WM2 ltac:(clear -SPR CEIL LO FA2 FA3 SP2 HC; lia).
  xport STATS MU2 WM2 ltac:(rewrite LSJ; ub TSP; clear -SPR CEIL LO FA0 FA2 FA3 SP2 T0 T1 Y; lia).
  clear ST. rename ST2 into ST.
  assert (AZ2 : azero m2 (shad FAM) (shlen (536870912 - mfa))).
  { eapply azero_frame; [eapply azero_frame; [exact AZ | exact MU | exact WM |] | exact MU2 | exact WM2 |];
      intros _; cbn [disjoint_from]; subst FAM; rewrite ?shad_div, ?shlen_div; unfold ASHOFF;
      clear -SPR CEIL LO SP1 SP2 HC MFA KC RU1 KE'; Z.div_mod_to_equations; lia. }
  assert (MUF : munch [(bv_unsigned sp - ENSURE_STACK, bv_unsigned sp); (FAM, FAM + (new - mfa)); (shad FAM, shad FAM + shlen (new - mfa));
                       (al_t L + 2800, al_t L + 3168); (al_space_beg L + 137438953472 + c * 128 + 24, al_space_beg L + 137438953472 + c * 128 + 32)]%Z m m2).
  { eapply munch_trans; [eapply munch_weaken; [| exact MU] | eapply munch_weaken; [| exact MU2]]; unfold sub_fp; cbn [outside]; clear; intros x Hx; lia. }
  clear MU MU2. pose proof (wmono_trans _ _ _ _ WM WM2) as WMF. clear WM WM2.
  assert (WOK : Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv))
           [(bv_unsigned sp - ENSURE_STACK, bv_unsigned sp); (FAM, FAM + (new - mfa)); (shad FAM, shad FAM + shlen (new - mfa));
            (al_t L + 2800, al_t L + 3168); (al_space_beg L + 137438953472 + c * 128 + 24, al_space_beg L + 137438953472 + c * 128 + 32)]%Z).
  { ub TCX. ub SCX. unfold AIMG_HI, AIMG_LO.
    do 5 (apply Forall_cons; [cbn [fst snd]; clear -CEIL LO CX0 CX1 T0 T1 TIC SP1 SP2 HC MFA FA0 FA2 FA3 KC Y Y0;
                              with_band CX0 ltac:(rewrite ?shad_div, ?shlen_div; unfold ASHOFF; split; Z.div_mod_to_equations; lia) |]). apply Forall_nil. }   (* [comment removed for export] *)
  pose proof (m3_cells_frame L m m2 _ MC MUF WMF WOK) as MC2.
  clear TI TK T88 TSD CT ISB IREL ISE IPRE.
  pose proof MC2 as MC2'. destruct MC2' as (PC2 & _ & TI & TK & T88 & TSD & CT & ISB & IREL & ISE & IPRE). unfold ATP88, ATSD in T88, TSD.
  (* [comment removed for export] *)
  replace (ret_pc (Z_to_bv 64 262508)) with (Z_to_bv 64 262508 : word) by (symmetry; apply ret_pc_even; [lia|reflexivity]).
  iprefix.
  step. if_cases K1; zify_cond K1. { exfalso. clear -K1 FA2 FA3 SP2. rewrite ?unsigned_lit in K1 by lia. lia. }   (* [comment removed for export] *)
  step. step. if_cases K2; zify_cond K2. { exfalso. clear -K2. lia. }                                                (* [comment removed for export] *)
  step. step. step.                                            (* [comment removed for export] *)
  pose proof (azero_cb m2 _ _ (shlen (new - mfa)) AZ2 ltac:(rewrite !shlen_div; clear -MFA KC KE' RU1; Z.div_mod_to_equations; lia)) as SHCB.
  clear AZ2.
  assert (SHF : 0x2008fff7000 <= shad FAM /\ shad FAM + shlen (new - mfa) <= 0x10007fff8000 /\ 0 < shlen (new - mfa)).
  { rewrite shad_div, shlen_div. unfold ASHOFF. clear -FA2 FA3 FA4 FA5 SP2. Z.div_mod_to_equations. lia. }
  destruct SHF as (SHF1 & SHF2 & SHF3).
  step. with_band CX0 ltac:(with_band T0 ltac:(call_sp (poison_shadow_spec RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FAM (new - mfa) 250 lo))).   (* [comment removed for export] *)
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => first [assumption | unfold ablk; right; clear -FA2 FA3 SP2; lia]   (* [comment removed for export] *)
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => exact PC2
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => exact SHCB
       | |- rng _ (shad _) _ => exact GR2
       | |- rng _ _ _ => solve_rng
       end.
  all: try (atop_facts; clear -FA1 FA2 FA3 FA4 FA5 SP2 CEIL LO KC RU1 KE' MFA; rewrite ?shlen_div; first [lia | Z.div_mod_to_equations; lia]).
  (* [comment removed for export] *)
  step. with_band T0 ltac:(call_sp (thread_stats_spec RNG' (al_ctx L) (al_t L) lo)).   (* [comment removed for export] *)
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- rw_cells _ _ _ _ => assumption
       | |- rng _ _ _ => solve_rng
       end.
  all: try (unfold AIMG_HI; clear -CEIL LO CX0 CX1 T0 T1 CXI TIC; lia).
  all: match goal with |- ?G => idtac "REMT" G end.
  aload STATS 10 (al_t L + 2800 + 80). aload STATS 9 (al_t L + 2800 + 72).
  zstep. zstep.                                                (* [comment removed for export] *)
  snapshot [(al_t L + 2800, al_t L + 3168)]%Z MUs WMs.
  box CT. box ZNEW. box REG.
  lazymatch goal with P : rw_cells bsegs _ (shad FAM) _ |- _ => rename P into SHPO end. box SHPO.   (* [comment removed for export] *)
  astore STATS 9. astore STATS 10.
  carry SHPO MUs WMs ltac:(with_band T0 ltac:(lia)).
  carry REG MUs WMs ltac:(ub TSP; clear -HC T0 T1 SP1 SP2 Y; lia).
  carry CT MUs WMs ltac:(ub TCX; clear -HC CX0 CX1 T0 T1 Y; lia).
  carry ZNEW MUs WMs ltac:(ub TSP; clear -HC T0 T1 SP1 SP2 FA0 FA2 FA3 FA5 Y; lia).
  clear MUs WMs.
  snapshot [(al_space_beg L + 137438953472 + c * 128 + 24, al_space_beg L + 137438953472 + c * 128 + 32)]%Z MUr WMr.
  box CT. box ZNEW. box STATS.
  step. step.                                                  (* [comment removed for export] *)
  carry CT MUr WMr ltac:(ub SCX; clear -HC CX0 CX1 SP1 SP2 Y; lia).
  carry ZNEW MUr WMr ltac:(clear -HC SP1 SP2 FA0 FA2 FA3 FA5; lia).
  carry STATS MUr WMr ltac:(rewrite ?upd_length, LSJ; ub TSP; clear -HC T0 T1 SP1 SP2 Y; lia).
  clear MUr WMr.
  step. step.                                                  (* [comment removed for export] *)
  step. step. step. step. step. step. step.                    (* [comment removed for export] *)
  lazymatch goal with FRM : rw_cells bsegs ?mm (bv_unsigned sp + -48) _, STK : stk bsegs _ lo _ |- _ => release_frame FRM STK (bv_unsigned sp) end.
  apply evtF_done.
  unfold fixed_answer_ok, is_err, TWO64. rewrite Z.eqb_refl.
  replace (2 ^ 64 - 4096 <? FAM) with false by (symmetry; apply Z.ltb_ge; clear -FA3 FA5 SP2; lia). cbn [negb orb].
  eapply KONT. unfold ensure_ret, K_FREEARR_MAX, K_FREEARR_MAP. cbv zeta. fold mfa. split; [exact FPLE|].
  lazymatch goal with |- context [u64arr bsegs _ _ ?ws] => idtac | H : u64arr bsegs _ (al_t L + 2800) ?ws |- _ => exists new, ws end.
  rewrite FAE, RIE. fold FAM.
  split. { right. split; [exact KE'|]. split; [subst new; f_equal; clear; lia|]. split; [reflexivity|].
           split; [exact ZNEW|]. split; [assumption|]. split; [exact GR1|]. split; [exact GR2| exact BW]. }
  split; [clear -RU1 KC; lia|]. split; [clear -RU1 KE'; lia|]. split; [exact RU2|].
  split. { eapply munch_weaken; [| exact MUF]. unfold sub_fp, FAM. cbn [outside]. clear. intros x Hx. lia. }
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [assumption|]. split; [assumption|]. split; [rewrite ?upd_length; exact LSJ|].
  split.
  { pose proof (azero_split m _ _ (shlen (new - mfa)) AZ ltac:(rewrite !shlen_div; clear -MFA KC KE' RU1; Z.div_mod_to_equations; lia)) as AZT.
    replace (shad FAM + shlen (new - mfa)) with (shad (FAM + (new - mfa))) in AZT by (apply shad_add_shlen; clear -FA1; Z.div_mod_to_equations; lia).
    replace (shlen (536870912 - mfa) - shlen (new - mfa)) with (shlen (536870912 - new)) in AZT by (rewrite !shlen_div; clear -FA4 MFAM RU2 MFA; Z.div_mod_to_equations; lia).
    replace (al_space_beg L + c * 4294967296 + 3758096384 + new) with (FAM + (new - mfa)) by (unfold FAM; clear; lia).
    eapply azero_frame; [exact AZT | exact MUF | exact WMF |]. intros Hp. cbn [disjoint_from].
    pose proof (shad_add_shlen FAM (new - mfa) ltac:(clear -FA1; Z.div_mod_to_equations; lia)) as SE.
    assert (SHT : shad (FAM + (new - mfa)) + shlen (536870912 - new) <= 0x10007fff8000).
    { rewrite shad_div, shlen_div. unfold ASHOFF, FAM. clear -SP2 KC RU1 MFA HC KE'. Z.div_mod_to_equations. lia. }
    clear -SE SHT SHF1 SHF2 SHF3 CEIL LO FA2 FA3 FA5 T0 SP1 SP2 HC. with_band T0 ltac:(repeat split; lia). }   (* [comment removed for export] *)
  eapply m3_cells_frame; [exact MC | eassumption | eassumption | exact WOK].
Qed.
End CANSEC2.
