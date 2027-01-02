(* reloc-zl14c 5b0856b138d16e6b7b2b75f1060e54a2 *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import MM_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg AProto ABase AKit AKit2 ARep ARepFrame RT_stubs F_apoison F_aalloc3 F_ammap.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_aensure () := KReplay.lz_vm "##\oI:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanW5ABase7alayout00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C9!vWr3Lib5Frame3ivlC;!w^}9F_aensure7CANSEC28m3_cells!ul25Logic3and00C:!t`~F_apoison<!s,%!t\%!tA~W7F_ammap:rmap!t=&!xAw4Step8rw!uH~!uH&4AImg5asegs!|U>Z!|0I1K!{fA2I!{fxCells4cell00K!t0~!t0$4C!#4??7Z_to_bv!v$B1!tv~!tv%2!x=@1C!#7i~ABase5ATP88!u^~!u^%!u@~!u@'4ATSD!t5~!t5&6al_ctxC56Stdlib6ZArith6BinInt1Z3add!uc~!uc'al_t!t5~!t5&<al_space_beg!#6Bs4Spec8AsanCtrl<K_SPACE_SIZE!#<q}5munch!t/~5wmono!#<]+5Lists7ListDef6Forall!#?l>prod!sF/!~x60!#=d72or00!zX<2le!yH~!yH&7AIMG_HIC!uT;3fst!sC=snd!tr~!tr0LO!tU<8list_ind!y<~=disjoint_fromK!x=74Tru!#=E?!y?$1!xy9eq00C!s@76eq_indI!t@=!ys95False!s{:9!sC$!vQ$!sE77f_equal!sC88!t_%_r!u{83an!uZ$!{;&9micromega:ZM!s1';!{P%!wg$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!wt<3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@!w47!sD,!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eK!zf5!{d-uni!t\?4kind!vD8!t|35!sJF6!sJF4K!ulL!te77EnvRing5PExpr!sI8!st13Op2!xW8!sp2!z3=!vb%!vBG3!sj<!#S]&2!tWE3!xZ<8B!t7&!sH6!{g-CZ!sT$Checker_soundK!#5U:1!yQ=bool!#W8-!sF81!tZA=!tZ0!sR6!|A&4f!#9?~meB!#Q7&_transport!#>A;6of_natC!#Ie|:!tY%size".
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
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::=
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
    pose proof (u64arr_read asegs mm A ws i (nth (Z.to_nat i) ws w0) (wa AEXPR) ST8
                  ltac:(apply nth_error_nth'; rewrite ?upd_length; lia) ltac:(lia) ltac:(f_equal; lia)) as RD;
    step; clear RD
  end.
Local Ltac astore ST8 i :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let SOK := fresh "SOK" in
    pose proof (u64arr_store_ok asegs mm A ws i (wa (A + 8 * i)) ST8 ltac:(rewrite ?upd_length; lia) eq_refl) as SOK;
    step;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ (wa ?E) (le8 ?v)) _) =>
      let S2 := fresh "STATS" in
      pose proof (u64arr_write asegs mm A ws i v ST8 ltac:(rewrite ?upd_length; lia)) as S2;
      replace (A + 8 * i)%Z with E in S2 by lia;
      clear ST8; store_done; try clear SOK; rename S2 into ST8
    end
  end.

Section CANSEC1. Context {rc : runConstT}.
Definition ensure_entry := 0x400a4.
End CANSEC1.
Notation ENSURE_STACK := 448 (only parsing).   (* [comment removed for export] *)    (* [comment removed for export] *)

(* [comment removed for export] *)
Section CANSEC2. Context {rc : runConstT}.
Definition m3_cells (L : alayout) (m : amem) : Prop :=
     poison_cells m /\ rmap_cells m
  /\ rw_cells asegs m 0xd7e60 [C1 (Z_to_bv 8 1)] /\ rw_cells asegs m 0xd7e64 [C4 (Z_to_bv 64 0)]
  /\ rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] /\ rw_cells asegs m ATSD [C8 (Z_to_bv 64 (al_ctx L))]
  /\ rw_cells asegs m (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))]
  /\ rw_cells asegs m 0xd4fb8 [C8 (Z_to_bv 64 (al_space_beg L))]                      (* [comment removed for export] *)
  /\ rw_cells asegs m 0xd4fc0 [C4 (Z_to_bv 64 4294967295)]                            (* [comment removed for export] *)
  /\ rw_cells asegs m 0xd4fc8 [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]       (* [comment removed for export] *)
  /\ rw_cells asegs m 0xd4fd0 [C1 (Z_to_bv 8 0)].                                      (* [comment removed for export] *)

Lemma m3_cells_frame : forall L m m' W, m3_cells L m -> munch W m m' -> wmono asegs m m' ->
  Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv)) W -> m3_cells L m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_aensure ()) [] "#&[,p%1p%2p%3p%4p%5p'2g0000g001\S10g002?S11g002]S12Q!s%1g003BS13O1O1S14O1S15O1S16!s7%7O1S18O1g003gQ10Q11Q!sG%9O1O1pB1000S1:Q1:g004IS1;g004iS1<!s[$6HS1=f3f2O2g008?S1>g008ZS1?f3O1Q!s5$:MS1@!s5,<<S1Ag00=_S1Bf3g00?FS1C!u/5?dS1DQ1D!s:'D!s%42!s+-!uY&EO1S1FO1S1GO1S1HO1!s$1S1I!s/'J!s:,Kg00@IS1Lg00@iS1Mg00BKS1Ng00CmS1OQ19Q1C!t4%2!uq$DSS1PQ1MO1O3S1QO4Q1>Q1AQ1Bf3Q!uE,DQ!t6/RQ1LQ!t+$E3S1SQ1OQ18g00FUS1TO2S1UO1Q!s}-V!s}0g00G3S1W!sk+H[S1X!sk+J=S1YO2!sh1Z!tg2Y!sc%Q!s^-KdS1[f4!uP%!sb,!tI3MMS1\Q!sP%Q!wv0!wS%4!w,1]O2!t95MjS1^!t9B!t&7D!xo7!sG%HO1S1_!tJ1`!s5/!s9%a!t[5OQS1b!t[P!td/!t2$S1cO1S1d!t8/e!t8'!xM&!si$D!s%~!{a%!s$=S1f!sGAO1S1g!u}3S1h!w]A!uk0i!v}2Q1\Q!v{%g00Q@S1jO2!w,5!w&:DQ1c!tl1k!t,'NQ!}B&T!t|3lO4!t1$!s$0g00RlS1mf2f4f3O3g00TMS1nQ1Bf5f4!s7$UnS1og00VOS1pg00VoS1qQ1qO2S1rQ1r!#4d$WMS1sg00WgS1tg00XCg00YmS1uQ!sT$f0O3S1vO2Q!sE$ZJS1w!s@/xg00ZgO2O2S1yQ1sQ1tQ1x!vE$[f8O1Q1]O2S1z!sg$!s=/C!z;72!#5F'{!vG1|O2Q1v!us%i202ivpB0120f4O3Q1=f8f6O2!#7}$!s+/f0Q1?f5O1!x_$@f6!s0&!wg$6Q1KQ!#5806Q1RQ!#4L06Q1WQ!#3u06!#3u4Q1[f7!}$?6!ur&7!v1&!sf4^!sfD!~I3Q1b!sZDeQ!{U16Q!{9;!tg$!{4=6Q1kQ!zK9!vz&7!vz/7!vz57!vz57!vz57!vz98!u^?7Q1z!vn6!sZC!vn7!sZC!vn37!vn<8!vnA7!vn;Q1mf6f8f7O3Q!~/%9f8O3Q1oQ!}m'Q!|x5<!|x+}!|x/!s=$!|J/!|D&!sw$=f<f:!|D;@f9!x>/:!x>5:!x>5:!x>5:!x>9;!w-?:!u4&;!|:=!sfC!xJ7!sZC!xJ3:!xJ<;!xJA:!xJ=!t&';!vn5;!vn5;!vn5;!vn9<!uR?;Q1}!vb6!sZC!vb7!sZC!vb3;!vb<<!vbA;!vb9Q1mf:f<f;!|++=f<!|+D@!|++~!|+/@!|+:!sw$=f@f>!|+;!tq$=!x25>!x25>!x25>!x29?!vz?>!u&&?!{z=!sfC!x>7!sZC!x>3>!x><?!x>A>!x>;!t$'?!vY5?!vY5?!vY9@!u=??Q1~!vM6!sZC!vM7!sZC!vM3?!vM<@!vMA?!vM7Q1mf>f@f?!{c+Af@!{cDD!{c'20!{c/D!{c:!sw$=fDfB!{c@A!wu5B!wu5B!wu9C!ve?B!to&C!{P=!sfC!x%7!sZC!x%3B!x%<C!x%AB!x%9!s~'C!vD5C!vD9D!u$?CQ20!v86!sZB!v88!sZC!v83C!v8<D!v8AC!v85Q1mfBfDfC!{9+EfD!{9DH!{9+1!{9/H!{9:!sw$=fHfF!{9@E!w`5F!w`9G!vP?F!t\&G!z~=!sfC!wl7!sZC!wl3F!wl<G!wlAF!wl7!s|'G!v/9H!tk?GQ21!u{6!sZB!u{8!sZC!u{3G!u{<H!u{AG!u{3Q1mfFfHfG!zg+IfH!zgDL!zg+2!zg/L!zg:!sw$=fLfJ!zg@I!wK9J!v;?J!tI&K!zT=K!sfB!wW7!sZC!wW3J!wW<K!wWAJ!wW5!sz'KQ2!uE7L!ti?K!uE9!sZC!uE3K!uE<L!uEAK!uE1Q1mfJfLfK!yt+MfL!ytDP!x:&!yq/P!yq:!st$=fPfN!yq@M!sm&N!y==N!vB?N!vv9O!sZB!vv3N!vv<O!vvAN!vv3!sx'O!tg9P!tg?O!tg5O!tg<P!tgAO!tg/Q1mfNfPfO!x]+QfP!x]DT!x]6T!x]:!st$=fTfR!x]@Q!v49R!v4?R!v45R!v4<S!v4AR!v41!sv'S!t15S!t1<T!t1AS!t1,Q1mfRfTfS!w=+UfT!w=DX!w=6X!w=:!st$=fXfV!w=@U!uV5V!uV<W!uVAV!uV/!st'W!st<X!stAW!st'Q1mfVfXfW!vJ+YfX!vJD\!vJ6\!vJ:!st$=f\fZ!vJ@Y!uA<Z!uAAZ!uA/Yf[fZ!uA+\f[!uAD_!uA6_!uA:!st$q!s%$tQ1Tf0O2S23!s^%f2f1O2!#p~9!s%8!#oo42Q1EO1S24O1S25!#j4'26O1S27O1S28!#jM-!s$1S29O2S2:!t]$!tTD7!sa1;!s3/<f3O2S2=g00\QS2>Q1<Q1;Q1<O1!vk1!vh$29Q!#mN%Q1xQ2<O2O2S2?!w-3f!w-6f!w-:0O3g00]3S2@f1f6f5O3i212HWpB1121i221W!sQ$2!t^0!tC5e!tC&S2A!tF/e!tF9S2B!yv$<O1!tO$^\S2CQ2@!s;'!#q%$e!sS$1!v3$p!x}'!v<6!t\5h!t\+D!t\/h!t\;Ef0O3Q!uz$8f7O3!ut%!t3Bi!w-6i!t0;F!}$$<!zz$3S2G!t=$!s:&3f2O3S2H!#hf$!tJ%!}j%i231l!s7$3f0!uxPk!ux+I!tn/k!xv=!uu%;f:!uuJl!uu6l!t,9!u^%g00_8S2J!#uC%3f2O4!v+%K!#3B1!t;5m!t;6m!t;9g00_XS2L!vG$rO1S2Mf!#MD$<Q!tK+6f5O4f4O3S2NO3S2O!|t,1\f?f>O2f7!t;$f6f?!tF$2@f5!s@$!}i$P!#6S'2LQ2M!zw$!t;$Q!t934f3O4!xP%RO3S2S!sX&!sP55f4O4f3O3S2TO3S2Ug00`2!sR&2M!uG%p-0f0g00`Ng00`jS2Vn1011230002!s%$!s#$i241!|N%4Q2CQ2Nf0O6S2WQ2Vg00aGS2XQ2Pf0O2i252H0pB2125i261H!s\$6f0O1!s0%Q1r!tL$!#45-!#zj&!x,$Y!w\&w!s;/Z!#4O'[!s^'Z!x#&r!x;6r!x;'2Y!x;%!y#Bt!sj6t!{C:1O3!wl'LQ1r!|~%!wC3<f;O4f:O!wE$\!sV0!wZ$!sV3=f<O4f;!sV%]g00afS2^!ws$M!ws+Q2Mf0f5f0i271p!wo2127123!wj&!t8%5!#|l$!t81>f=O4f<O3!x1%_!tj%f!s9$S2`Q!tD%!wk&!tD$1rf0f7f1!t?E6f5!t?5?f>O4S2af=O3f1O6S2bQ2!sU%Q2aO3S2c!s6&7!s[,@f?O!|^$d!{z%1rf8!sD,Af@!sD%eg00bCS2f!u#$!sE'BfAO4S2g!s;$!uT$9fAO3S2h!xl$!yX4|!#54'i!xo/|!xo&S2j!y^K~!y^6~!#7k:k!#p4$!#30,NfMO2fF!#30$EfN!{X%lQ2@fD!sC$3S2mO2S2npB1125!s+$6!#Bu&0127!uf&8f@O3S2of0Q2hQ2fQ2MfB!},;!vW,EfDO4S2pO3S2q!}=1Q!s<%r!}>+s!so'r!u^&}!ur6}!}>+q!v^Gp+01!#rj'2t!sp-!s@+!wV$u!}J7!vg/OfNO2fG!vg%FfOO!#6q%E!s@$3O2!v^10123!v9BDfCO4S2vO3S2w!v93!s<$!#Az+!#F&&2xQ!yh'2jQ2w!uy02kfCO3g00baS2zQ2lQ2mp-!#=,'!s%%Lg00c<S2{g00chS2|g00dTS2}Q1qg00e=S2~!s1&fS30Q!s%'g00fES3!#DF$32O1S33O1S34O2S35Q!sf$Q!sa$Q33O2!s1'1O2O!$3t$fdS36O2Q1LQ2{Q2|!sY&!sb32!sb,0Q!t=$!sg$Q!sb%PQ2{O1!s7$1;!s2$g00gPS37!sX$7!u0%gnS38Q1qf4O2f2g00hLS39Q1qO1O4f1Q!sC%3O2S3:O4g00hjS3;!sF$g00iHS3<g00ilS3=!s;'jWS3>g00k6S3?Q3?g00kVS3@g00l6S3AQ!sQ&Q3>Q!sG$Q!sB%ZS3B!sB:m>S3C!sB;bS3D!uC%nMS3E!v?$9O2S3Fg00o0S3Gg00oWS3H!xD$!$;A%2S3IO4g010:S3JO7Q!t/9Q!t&$Q!sb&!x0$KQ3GQ!t6&<O2S3LO4Q3JO7O7g010ZS3M!sp7f6O6!sH$1>S3NQ3?O1Q3<!tB9!tY@L!tN$!t_%!w_$O!tN&Q!s}^g011`S3P!t0$O!t,'2!vJ+QO3S3R!tH$F!t=4B!u<V!sr%I!sr+!sS@!w9%!u^'O7O8O8O8g012!s]-@O2S3Sg012ef0f2g013WS3Tg0141S3Ug014QS3VO2Q2LQ!s6$51f0f2O2Q3VO3dg015]!um$Tf1O3O4S3Wi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x!#BK$;i2<4__x!#5}$<i2=4__x!#=J$=i2>4__x4!s4$>i2?4__p!s^%?!#473!#5r+!t|$1tf3!#5E%f4!#58%<f!#rK'f2f3O2!{j$!#7:+3!~?$5!sd%6f3!#7e$!#VV2pB112;!s+$<!s+$=!s+$>!s+$?f0!sv%fFQ!#8m&2ufG!tV$FfGfNfOf2fKfLO8i2@7__arith!v8$@fCf0O1O4Q2nei2A2H!v4%Ai2B2H!un%Bf:f0O6!sV$A!s8$5f9!s8+5!#F?$!#FI$2!s00!sd&0!#NO$!s4%!sf%!sZ%!#9Y$i2C1x!s1$Cf3f2f1f0O4n2012!#B5$0002014112C!s7+Q2M!#=j%0Q2TO3S3X!#;0/>f=O2f6!vt%5f>!#;0&4!s@$3!w%,0123Q2RO1f0Q3T!s}$TO2O1S3Y!u:%Q2@Q2R!$12$!#S2%i2D2I!#I8$D!s+$2i2E2hi!s2$Ei2F2lo!s2$F!uB$2i2G1zn200112701012112G12Gi2H1a!sP$Hfaf5O6i2I3HA!te%Ii2J2H!w6%Ji2K2Hk!s2$Ki2L1!s1%Li2M1!sH%M!zQ&23Q2:Q2=Q2@fa!#G{$!yd:L!s+$MQ!#X_<!#CO4b!#?l&3Z!#@^-bO!#RO@Q3ZQ1C!$W1$3[!#T++!#XAEa!t@+\!t@/a!t@9!#X>+Q!#X9/Q3\Q3[!#X;^d!tV+]!tV/d!upD]Q!uh,!#@r&BQ!#WB&2HQ2A!sH-!wf-!#W3Rg!tp+^!tp/g!tpD^!tp6EQ!#V-,2FQ!#Tj0Q2IQ3[!#Tl,Q2I!|p'5!sC&3O2S3_!#To+SQ2UQ2WQ2VQ2XQ3_f0O2!#3F4!#Ri0!#KZ4n!#Gt5nO!#R4Pp!sj6pO!#R4=\Q2]Q2_Q2`Q2bQ2cQ!#N=$eQ!#Mw%!#Mh$!#M\9x!w]+`!t?/x!t?&S3a!u-Kz!sp+b!sp/z!u19S3c!#M_2Q3b!w}%!#Ma&Q3bO2O2S3dQ2@fD!sF&3S3eO2S3f!#Md<!#MX7!#Lj4y!w06yO!#LjOf{!ul+g!sm/{!ww>!ui0g!ui%!#Lc&Q3gO!#Ld&!sC&!#Lf;!#Kx-!x+'3a!#Kx23cfCO3Q2zQ3dQ3e!#>b0!#Ib$!#I^&!#IS$!#I1%2O2f1Q3:O4Q!#I-%!#DM;!#Hh7Q!#FL95O6!#D#XIQ3GQ!#E?+E!u7$]O2O3S3h!#Ch%S3i!slB!sf2|O2O3!t#$Q!#DS+!#Exa!t1%h!t1&3[O2S3j!t42Q3iO7O8Q3SQ3W!#DS$!#DG$!#D>$!xS$;!s+$<!s+$=!s+$!#Ch1>f3!#B7%2Q1\f0!{30f0!uT$f1!x|'!z1'1\f!zq'k!z;%!#DJ'3kO!#Ce-!#CY6!#CS'Q29!zt,!#E'%FfG!{c&f2O5!#CG13f!#:}$!#>O$!#C;~!#]w&!#C691!#C68!#C%0!}~&j!~=+l!vJ%!#C:&Q3l!}_'4Q!sC%!#C=6Q!#C-0Q2D!#>#-!s+$!#C&%!s+$E!s+$!#Bv%!#Bq6!sF$Hf]f1O6Q2@f]!tv&`!tv&!t+$Q!#zP'`!$dv3!#ul32!#tJ'S3mO!#u:03n!#xr3!su5D!t+:!$p@1!$aq'S3o!s1,p!s,%q!tG1!s$$2O1!tLC!#ww4!s2+_!sx6!t&e!uV2F!su%S3r!t<?S3s!t?G2!t<:DQ!t,5S3tO1S3u!s:-!t0C!sp%t!sn0!sZE!t1/S3v!#~S1!s$+S3w!$&U-`!vl9!yv5x!u%E!sg,!ss1!s5&G!sy1!t#'y!s70!u+0S3z!tzA2Q!se1S3{!tuL!y=8!s8$24O1S3|!s{,}!tq0!s$/!w]@D!s+<!sxC!w},S3~!uy13s!uXC!s%D!$rTC!wL240!tQ2v!tQ7D!s%Og!tOAS41!v{4UO1S4!$<>&42!tn/!{?%44!yC;!tE+2Q!$}|&!t8,5!$\q%!yy7!se+!w|%!#5R%S46!si17!v-d!s%$4!th0!s$<!wc28!$K/0=fbf`O2fZ!uH&bQ3nQ!~R1cQ3xQ!|i1cQ3{Q!z%1cQ3sQ!xi1cQ3vQ!w,1cQ!v_1cQ47Q!tb3!sS'd!tG5d!tG5d!tG5d!tG5d!tG2d!tG3Q1=fffdO2!$5`'f!tM5g!tM5g!tM5g!tM5g!tM2g!tM5!sQ'h!t25h!t25h!t25h!t22h!t21Q1=fjfh!uW-j!t85k!t85k!t85k!t82k!t83!sO'l!su5l!su5l!su2l!su/Q1=fnfl!u,-n!s{5o!s{5o!s{2o!s{1!sM'p!s`5p!s`2p!s`,Q1=frfp!t[-r!sf5s!sf2s!sf/!sK't!sK2t!sK'Q1=fvft!t1-v!sQ2w!sQ,!st'x!#@sA!$:N8S49!#8kE!#;B7!s%$!#Cu+!s$9S4:!#4+2;!u+14:!tO62!$s?3S4<!s^1!#4R3x!#7e3!u&2DQ!#Eh$!tt7=!$@E%!vi<!#7g2>Q43!|e/zfxO2fn!sh&zQ49Q!u`1{Q4:Q!u;1{!u;5{Q!tY1{Q!t82!sO'|!su5|!su5|!su2|!su/Q1=f~f|!y}-~!s{4p+01@!s~4!s<%!t%0!s9&!t+/!sS-A!si8A!si5A!si,Q1=p+01C!s=$!ts,!s:$!su8D!su5D!su/!sQ-E!sQ5E!sQ'!tF&G!s;$!tF1G!s]5H!s]'S4?Q2zQ1?!s<$O!%-}%!s3/!sY,!$ts%S4@!s?3!$lO$S4A!s?3!$dU1!s<&!$]&5p+01!$],3S4B!sc5\!sT,!#Re$4C!su4^!su:DO4S4E!sx3!$R75!sf:FO4S4G!sf3!$N`$S4H!s?3!$KU8!u3+!$KX3S4IO4S4J!sk0!$Ka$S4KO2S4LO2S4MO2S4NO2S4O!#<s&S4PO2!x7$!s`,!z'&S4Q!tf2!#>[%S4R!s?3!#<C$S4S!s?3!#:U$S4T!s?3!#99$S4U!s?2!#8G%S4V!s<0!#8M$S4WO2S4XO2S4YO2S4ZO2S4[O2g016<S4\!sW&!{3$I!uD-f5f\f[fYQ3ng017jS4]Q!$-',!s%~!s%B!%CA'S4^!#7M4!#UO3S4!%B?3!s$E!#dI4!$-Z$!#d:+!#a9?!#b;$TO2S4a!$'|+!#9%$!#Oj$S4bO2S4c!#aF'!#a?8Q1tQ1TQ4bO2f!$B>$@!tibP!to,3nO2S4dQ4c!#b|%F!t\G\Q3n!t_$Q29!tdlLQ3GQ4d!tNF2<!u-$!tF'O5Q2@!z~$!te$]g018JS4eQ3w!x8$3eO:S4fQ2zQ4RQ4[Q!{W9xQ3zfQ!{W'xQ4]Q4^O1S4g!uOa!xm&j!xUI3[!uO,S4h!xXnxO2S4iQ!#hV'!xXKx!tb$!xXui!xXJx!xX9!wg%eQ3z!xS+!xP$SQ4Z!xP:{Q3~fM!xP'{!sg$_!~Gc!~<36O1S4jO2S4k!~7Jj!~7x{O2S4lQ4k!x]R{!t_$!x]ul!x]J{!x]9{!x]'~!x]1TQ4Y!x]:sQ40fI!x]'sQ4gQ!|_psO2S4m!|_Us!|_zm!w$Js!w$9s!w$&40!w$1UQ4X!w$:vQ44fE!w$'v!sg$`!|_r3|O1S4nO2S4o!|_Jn!|_xvO2S4pQ4o!x]Rv!t_$!x]up!x]Jv!x]9v!x]'4!x]1VQ4W!x]945Q1QfA!x]&45Q!#D<%1!#@[$q!#6Fp!$D'$4r!xbI!sX+!#<&+s!xjm45O2S4tQ4r!xjQ45!tg,!xout!xoI45!xo8!x-%4eQ1Q!x-%u!xr%!xi97Q48f@!xi'7!#6Jr47O2S4v!#6JS47!#6Jyv!vzJ7!vz97!|k'8!|k+O4!s$,!#UV+eQ2z!#UW,4P!#Pc1!#[g2!s<&!#Yv$S4wQ1>Q!#Q#3!#V}%S4xQ4?O2S4yO2S4zO2!xK:9Q4;f=!xK'9!xKt9O2S4{!xKU9!xKz{!xKJ9!xK99!xK';!#680wQ4z!w$::Q4<f9!w$':!w$t:O2S4|!w$U:!w$z|!w$J:!w$9:!w$'<!w$1QQ4yQ!#O0%xQ4?!w4:=Q1lf1!w4'=Q4qQ!#8\o=O2S4}!#8\T=!#8\~}!w9J=!w99=!#8\&l!#8\$~!#8\>>Q43f0!w#'>!{5t>O2S50!{5U>!{5y50!vzJ>!vz9>!{5'3!#8\3!#8J+e!{<$@Q1>Q!#fV4!#p{7D!s/-D!s;72Q!%,j+!s$AS51!#r?H!t65!sA$26!t-C!#eQ253O4S5!#:w252Q4BO4S55Q4OO2S56O2S57!#:X:1KQ1Qfz!zG&1K!~Hs1KO2S58!~HT1K!~H~58!zLI1K!zL81KQ!#Cq&2zQ4AQ57!v{:RQ1Vfv!v{'RQ4]Q34O1S59!#I`p!sz$:O2S5;!#IcH5!#9,,S5<!x^nRO2S5=Q5;!x^RR!tb$!xYu=!xYJR!xY9R!#7{&V!}=$!xc'54Q56!xc951Q53fr!xc&51!#8%r51O2S5>!#8%S51!#8%y>!w$I51!w$851!w$&53!w$15Q4O!w$:2Q4Bfn!w$'2!w$t2O2S5?!w$U2!w$z?!w$J2!w$92!#<'&B!w$04EQ4N!#@,9CQ4Dfj!w$$X!#<t+C!so'D!so1GQ4M!#5X9aQ4Fff!#5X&a!wqs1aO2S5@!wqT1a!wqz@!#3uIa!#3u8a!w$'F!w$1HQ4L!w$:eQ1hfb!w$'eQ59Q!#7woeO2S5A!#7wTe!#7wyA!w$Je!w$9e!#7w&h!w$1JQ4K!w$:iQ4If^!w$'i!{&tiO2S5B!{&Ui!{&zB!w$Ji!w$9i!{&'I!w$,!vw9kQ1lf]!vw'k!#ERskO2S5C!#ERTk!#ER~C!v|Jk!v|9kQ!#Pg%!#^L-O4O4Q4PeO4O4i2N2Q!$_m$Ni2O2Q!%$4$O!$]e&111!$_U$12!s/&!$`A$i2P2Q!$`A$P!sREQ2Q!$^k$Q!sRER2Q!$_K$R!sR=i2S2P7!sL$Si2T2P!$ay$T!t+EU2P!ud%U!sREV2P!v+%V!sREW2P!v+%W!sREX2P!v+%X!sREY2P!v+%Y!v+?Z2DC!xk$Zi2[1D!s1$[!s]$1i2\2WM!s2$\i2]2MU!s2$]i2^2C9!s2$^i2_3C8'!s3$_!t621!tb5`2C!wB%`!sREa2C!wb%a!sREb2C!wb%b!$d{'!sR<c3C4!u#%c!sSEd2C!wc%d!sREe2C!wc%e!u#Ef3C1!tS%f!sSEg2RC!s2$g!tSEh2P!sR%h!sRC!s+$2i2i2m!tX%ii2j1m!s1$ji2k1L!s1$ko").
Qed.

Lemma m3_cells_frame_rc : forall L m m' W, m3_cells L m -> munch W m m' -> wmono asegs m m' ->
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
          /\ rw_cells asegs m' (FA + mfa) [CB (Z.to_nat (new - mfa)) (repeat (Z_to_bv 8 0) (Z.to_nat (new - mfa)))]
          /\ fill_at m' (shad (FA + mfa)) (shlen (new - mfa)) 0xfa
          /\ rng RNG' (FA + mfa) (new - mfa) /\ rng RNG' (shad (FA + mfa)) (shlen (new - mfa)) /\ fp_bw RNG'))
  /\ 4 * nf <= new <= K_FREEARR_MAX /\ mfa <= new /\ new mod K_FREEARR_MAP = 0
  /\ munch [(bv_unsigned sp - ENSURE_STACK, bv_unsigned sp); (FA + mfa, FA + new); (shad (FA + mfa), shad (FA + mfa) + shlen (new - mfa));
            (al_t L + 2800, al_t L + 3168); (aregion_info L c + 24, aregion_info L c + 32)]%Z m m'
  /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
  /\ rw_cells asegs m' (aregion_info L c + 16)
       [C8 (Z_to_bv 64 (c_num_freed r)); C8 (Z_to_bv 64 new); C8 (Z_to_bv 64 (c_allocated_user r)); C8 (Z_to_bv 64 0);
        C8 (Z_to_bv 64 (c_mapped_user r)); C8 (Z_to_bv 64 0)]
  /\ u64arr asegs m' (al_t L + 2800) sj' /\ length sj' = 46%nat
  /\ azero m' (shad (FA + new)) (shlen (K_FREEARR_MAX - new))
  /\ m3_cells L m'.

Lemma rup18_facts : forall x, 0 <= x -> x <= rup x 262144 <= x + 262143 /\ rup x 262144 mod 262144 = 0 /\ (x mod 262144 = 0 -> rup x 262144 = x).
Proof. intros x Hx. unfold rup. Z.div_mod_to_equations. lia. Qed.

Lemma ensure_spec : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c nf lo : Z) (sj : list word),
  let r := get_cls st c in let RI := aregion_info L c in let FA := afreearr L c in let mfa := c_mapped_free_array r in
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - ENSURE_STACK ->
  mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 RI -> a2 = Z_to_bv 64 (aregion L c) -> a3 = Z_to_bv 64 nf ->
  m3_cells L m ->
  rw_cells asegs m (RI + 16)
     [C8 (Z_to_bv 64 (c_num_freed r)); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 (c_allocated_user r)); C8 (Z_to_bv 64 0);
      C8 (Z_to_bv 64 (c_mapped_user r)); C8 (Z_to_bv 64 0)] ->
  u64arr asegs m (al_t L + 2800) sj -> length sj = 46%nat ->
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
      implS asegs RNG' (aembed ATOP (k st2 true)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  implS asegs RNG (aembed ATOP (ensure_free_array st c nf k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ensure_entry) fc None m (seg_rom asegs)).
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
  pose proof (wmono_refl asegs m) as WM.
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
    lazymatch goal with FRM : rw_cells asegs ?mm (bv_unsigned sp + -48) _, STK : stk asegs _ lo _ |- _ => release_frame FRM STK (bv_unsigned sp) end.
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
  replace (ret_pc (Z_to_bv 64 262468)) with (Z_to_bv 64 262468 : word) by (symmetry; apply ret_pc_even; [lia|reflexivity]).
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
  lazymatch goal with P : rw_cells asegs _ (shad FAM) _ |- _ => rename P into SHPO end. box SHPO.   (* [comment removed for export] *)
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
  lazymatch goal with FRM : rw_cells asegs ?mm (bv_unsigned sp + -48) _, STK : stk asegs _ lo _ |- _ => release_frame FRM STK (bv_unsigned sp) end.
  apply evtF_done.
  unfold fixed_answer_ok, is_err, TWO64. rewrite Z.eqb_refl.
  replace (2 ^ 64 - 4096 <? FAM) with false by (symmetry; apply Z.ltb_ge; clear -FA3 FA5 SP2; lia). cbn [negb orb].
  eapply KONT. unfold ensure_ret, K_FREEARR_MAX, K_FREEARR_MAP. cbv zeta. fold mfa. split; [exact FPLE|].
  lazymatch goal with |- context [u64arr asegs _ _ ?ws] => idtac | H : u64arr asegs _ (al_t L + 2800) ?ws |- _ => exists new, ws end.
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
