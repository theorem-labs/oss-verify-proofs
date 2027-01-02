(*                      (                  helper, owner          ;                   , the AInstanceF chain): D17b/DUAU/Tr2/AsanW/F_aensure.v =
   relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text                                md5
                                     paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU by name. REVIEW decisions: REVIEW-DEC: values, kept: 1048576 (the node region's length), 65536 (a 64 KiB length; its image-low uses are AddrAU.img_lo, fix 3), 262144 / 262143 (the 2^18 mapping granularity and its mask); REVIEW-HEX: values, kept: the ASan runtime layout constants 0x10007fff8000 / 0x10007fef8000 / 0x2008fff7000 / 0x7fff8000 (high memory / shadow bounds, the same runtime on AU),         (the offset of the internal allocator placeholder's end; the same symbol size on AU, AU AQConst row),         (a 64 KiB object-size floor), 0xCC6E96B9CC6E96B9 (a magic value).
   Hand fixes: (1) FrameShA (not ported to AU) re-pointed to the placed AU                , AU's     home of the same shad_div: 1 Require, 0 qualified uses.
   The walks are kernel-checked against the AU image by the cold build. The DUA text's own header follows. *)
(*                          (                     ,           's W3-refill bundle       ,                           
           , layer 1; api r2          ASAN, pin         , lps         ): D17b/DUA/Tr2/AsanW/F_aensure.v = the r2 port of tree
   a1 D17b/AsanW/F_aensure.v (replay 0), names and statements kept. Base:           's               (7 LIT by symbol +
   offset, 2 LAYOUT, 7 BIGLIT left as they are) then              (11 From lines), run by my                     ONE hand
   relabel (              , a decimal literal relabel_a1 does not see): the return pc of the EnsureFreeArraySpace call,
   in 11-15 EnsureFreeArraySpace + 0xa0 written as a decimal number, now (addr! (AddrAU.f_<EnsureFreeArraySpace> + 0xa0)), with Lib/AddrEval
   imported for addr!; the other declines rows are sizes (65536, 262144), kept. One import added: D17b/DUA/Tr2/FrameShA for
   shad_div, which          's r2 ARepFrame imports from there (   ) instead of defining it (same statement). relabel_a1's
   sums (AddrAU.<sym> + 0x<off>) (4 here: instance + 0x20 .. 0x38) are wrapped as (addr! (..)) by my                    a
   sum elaborates to `lit + lit`, and the stepper's cell lookup compares one numeral (11-15 had the numeral). The proof pattern |- rng_aimg _ (r2 AImg's rng_aimg holds an addr! quotation, which a pattern refuses) is written |- rng _ AddrAU.img_lo _ (same case, before the generic rng case). Symbol plus
   offset only. *)
(* reloc14 4e8cd51f2e47fa742446886a30715ef3 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import MM_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase AKit AKit2 ARep ARepFrame RT_stubs F_apoison F_aalloc3 F_ammap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* r2: addr! for the return pc relabelled by symbol *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepFrame.   (* r2 (   ): shad_div, now FrameShA's, not ARepFrame's *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_F_aensure () := KReplay.lz_vm "##WSI<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr25AsanW5ABase7alayout00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C9!vHZ3Lib5Frame3ivlC=!w7n9F_aensure7CANSEC28m3_cells!uE25Logic3and00C<!tQrpoison<!s,%!tM%!t2p7F_ammap:rmap!t-&!wT_4Step8rw!tyv4AImg5asegs!{A>Z!ztI1K!zRA2I!zR`Cells4cell00K!spk4C!~S@7Z_to_bv!uPB1!t^l2!wM@1C!#5Vt5ATP88!u7l!tqw4ATSD!s~v6al_ctxC56Stdlib6ZArith6BinInt1Z3add!uEwal_t!s~v<al_space_beg!#3x[4Spec8AsanCtrl<K_SPACE_SIZE!#9Je5munch!sogwmono!#9,+5Lists7ListDef6Forall!#;m>prod!sF/!|}60!#:472or00!yJ<2le!xIv7AIMG_HIC!uE;3fst!sC=snd!tc|LO!tF<8list_ind!x^f=disjoint_fromK!w_74Tru!#9|?!xa$1!xC9eq00C!s@76eq_indI!t@=!y=95False!s{:9!sC$!v9$!sE77f_equal!sC88!t_%_r!u{83an!uZ$!z]&9micromega:ZM!s1';!zr%!wO$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!wt<3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@!w47!sD,!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eK!zf5!{d-uni!t\?4kind!vD8!t|35!sJF6!sJF4K!ulL!te77EnvRing5PExpr!sI8!st13Op2!xW8!sp2!z3=!vb%!vBG3!sj<!#O$&2!tWE3!xZ<8B!t7&!sH6!{g-CZ!sT$Checker_soundK!#5U:1!yQ=bool!#R[-!sF81!tZA=!tZ0!sR6!|A&4f!#9#hB!#MG&_transport!#=K;6of_natC!#G'd:!tA%size".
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
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.slia ::=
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
Definition ensure_entry := AddrAU.f__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm.
End CANSEC1.
Notation ENSURE_STACK := 448 (only parsing).   (* [comment removed for export] *)    (* [comment removed for export] *)

(* [comment removed for export] *)
Section CANSEC2. Context {rc : runConstT}.
Definition m3_cells (L : alayout) (m : amem) : Prop :=
     poison_cells m /\ rmap_cells m
  /\ rw_cells asegs m AddrAU.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] /\ rw_cells asegs m AddrAU.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]
  /\ rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] /\ rw_cells asegs m ATSD [C8 (Z_to_bv 64 (al_ctx L))]
  /\ rw_cells asegs m (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))]
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x20)) [C8 (Z_to_bv 64 (al_space_beg L))]                      (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x28)) [C4 (Z_to_bv 64 4294967295)]                            (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x30)) [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]       (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x38)) [C1 (Z_to_bv 8 0)].                                      (* [comment removed for export] *)

Lemma m3_cells_frame : forall L m m' W, m3_cells L m -> munch W m m' -> wmono asegs m m' ->
  Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv)) W -> m3_cells L m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_aensure ()) [] "#&[Ap%1p%2p%3p%4p%5p'2g0000g001MS10g0020S11g002NS12Q!s%1g0033S13O1O1S14O1S15O1S16!s7%7O1S18O1g003XQ10Q11Q!sG%9O1O1pB1000S1:Q1:g004:S1;g004ZS1<!s[$5aS1=f3f2O2g007IS1>g007dS1?f3O1Q!s5$9HS1@!s5,:hS1Ag00<3S1Bf3g00=KS1C!u/5=iS1D!s4$D!s%'!sF+!s>/!s/%!uY&EO1S1F!s2%GO1S1HO1S1IO1!s$,S1J!s/'K!s:,Lg00>NS1Mg00>nS1Ng00@8S1Og00ABS1PQ19Q1C!t7%2!ut$AhS1QQ1NO1O3S1RO4Q1>Q1AQ1Bf3Q!uH,DQ!t6/SQ1MQ!t+$BHS1TQ1PQ18g00CRS1UO2S1VO1Q!s}-W!s}0g00D0S1X!sk+EIS1Y!sk+FSS1ZO2!sh1[!tg2Z!sc%Q!s^-GkS1\f4!uP%!sb,!tI3IES1]Q!sP%Q!wy0!wP%4!w,1^O2!t95IbS1_!t9B!t&7!xr2!y/5FO1S1`!tP1a!s5/!s=,b!te5K:S1c!teP!s%2DQ!t<,S1dO1S1e!tB/f!tB'!xa&!ss$D!s%~!{x%!s$=S1g!sGAO1S1h!v/3S1i!wqA!uk0j!w/2Q1]Q!w,%g00LZS1kO2!w75!w4:DQ1d!tl1l!t,'OQ!}V&U!t|3mO4!t1$!s$0g00MnS1nf2f4f3O3g00O7S1oQ1Bf5f4!s7$P@S1pg00PaS1qg00QAS1rQ1rO2S1sQ1s!#4{$Q_S1tg00R9S1ug00RUg00T0S1vQ!sT$f0O3S1wO2Q!sE$TMS1x!s@/yg00TjO2O2S1zQ1tQ1uQ1y!vE$\f8O1Q1^O2S1{!sg$!s=/C!z?72!#5]'|!vG1}O2Q1w!us%i202ivpB0120f4O3Q1=f8f6O2!#8<$!s+/f0Q1?f5O1!x_$@f6!s0&!wg$6Q1LQ!#5L06Q1SQ!#4`06Q1XQ!#4106!#414Q1\f7!}2?6!ur&7!v1&!sf4_!sfD!~S3Q1c!sZDfQ!{U16Q!{9;!tg$!{4=6Q1lQ!zK9!vz&7!vz/7!vz57!vz57!vz57!vz98!u^?7Q1{!vn6!sZC!vn7!sZC!vn37!vn<8!vnA7!vn;Q1nf6f8f7O3Q!~/%9f8O3Q1pQ!}m'Q!|x5<!|x+~!|x/!s=$!|J/!|D&!sw$=f<f:!|D;@f9!x>/:!x>5:!x>5:!x>5:!x>9;!w-?:!u4&;!|:=!sfC!xJ7!sZC!xJ3:!xJ<;!xJA:!xJ=!t&';!vn5;!vn5;!vn5;!vn9<!uR?;Q1~!vb6!sZC!vb7!sZC!vb3;!vb<<!vbA;!vb9Q1nf:f<f;!|++=f<!|+D@!|+'20!|+/@!|+:!sw$=f@f>!|+;!tq$=!x25>!x25>!x25>!x29?!vz?>!u&&?!{z=!sfC!x>7!sZC!x>3>!x><?!x>A>!x>;!t$'?!vY5?!vY5?!vY9@!u=??Q20!vM6!sZB!vM8!sZC!vM3?!vM<@!vMA?!vM7Q1nf>f@f?!{c+Af@!{cDD!{c+1!{c/D!{c:!sw$=fDfB!{c@A!wu5B!wu5B!wu9C!ve?B!to&C!{P=!sfC!x%7!sZC!x%3B!x%<C!x%AB!x%9!s~'C!vD5C!vD9D!u$?CQ21!v86!sZB!v88!sZC!v83C!v8<D!v8AC!v85Q1nfBfDfC!{9+EfD!{9DH!{9+2!{9/H!{9:!sw$=fHfF!{9@E!w`5F!w`9G!vP?F!t\&G!z~=!sfC!wl7!sZC!wl3F!wl<G!wlAF!wl7!s|'G!v/9H!tk?GQ2!u{7!sZB!u{8!sZC!u{3G!u{<H!u{AG!u{3Q1nfFfHfG!zg+IfH!zgDL!zg+3!zg/L!zg:!sw$=fLfJ!zg@I!wK9J!v;?J!tI&K!zT=K!sfB!wW7!sZC!wW3J!wW<K!wWAJ!wW5!sz'KQ23!uE6L!ti?K!uE9!sZC!uE3K!uE<L!uEAK!uE1Q1nfJfLfK!yt+MfL!ytDP!x:&!yq/P!yq:!st$=fPfN!yq@M!sm&N!y==N!vB?N!vv9O!sZB!vv3N!vv<O!vvAN!vv3!sx'O!tg9P!tg?O!tg5O!tg<P!tgAO!tg/Q1nfNfPfO!x]+QfP!x]DT!x]6T!x]:!st$=fTfR!x]@Q!v49R!v4?R!v45R!v4<S!v4AR!v41!sv'S!t15S!t1<T!t1AS!t1,Q1nfRfTfS!w=+UfT!w=DX!w=6X!w=:!st$=fXfV!w=@U!uV5V!uV<W!uVAV!uV/!st'W!st<X!stAW!st'Q1nfVfXfW!vJ+YfX!vJD\!vJ6\!vJ:!st$=f\fZ!vJ@Y!uA<Z!uAAZ!uA/Yf[fZ!uA+\f[!uAD_!uA6_!uA:!st$r!s%$uQ1Uf0O2S24!s^%f2f1O2!#q0?!#i{1!#y%7EO1S25O1S26!#j4'27!#jC-!s$5S28O2S29!tW$!tND!ss0S2:!s3/;f3O2S2<g00VES2=Q1<Q1;Q1<O1!ve1!vb$28Q!#mH%Q1yQ2;O2O2S2>!w$3f!w$6f!w$:0O3g00VgS2?f1f6f5O3i212HWpB1121i221W!sQ$2!t^0!tC5e!tC&S2@!tF/e!tF9S2A!yp$<O1!tO$X8S2BQ2?!s;'!#p{$e!sS$1!v3$q!xw'!v<6!t\5h!t\+C!t\/h!t\;Df0O3Q!uz$8f7O3!ut%!t3Bi!w-6i!t0;E!|z$<!zt$3S2F!t=$!s:&3f2O3S2G!#h`$!tJ%!}d%i231l!s7$3f0!uxPk!ux+H!tn/k!xv=!uu%;f:!uuJl!uu6l!t,9!u^%g00XTS2I!#u=%3f2O4!v+%J!#3<1!t;5m!t;6m!t;9g00Y4S2K!vG$sO1S2Lf!#U%$<Q!tK+6f5O4f4O3S2MO3S2N!|t,1]f?f>O2f7!t;$f6f?!tF$2?f5!s@$!}i$O!#6M'2KQ2L!zw$!t;$P!t934f3O4!xP%QO3S2R!sX&!sP55f4O4f3O3S2SO3S2Tg00YN!sR&2L!uG%p-0f!uZ$jg00ZFS2Un1011230002!s%$!s#$i241!|N%4Q2BQ2Mf0O6S2VQ2Ug00ZcS2WQ2Of0O2i252H0pB2125i261H!s\$6f0O1!s0%Q1s!tL$!#45-!#zd&!x,$X!w\&x!s;/Y!#4O'Z!s^'Y!x#&r!x;6r!x;'2X!x;%!y#Bt!sj6t!{C:1O3!wl'MQ1s!|~%!wC3<f;O4f:O!wE$[!sV0!wZ$!sV3=f<O4f;!sV%\g00[BS2]!ws$L!ws+Q2Lf0f5f0i271p!wo2127123!wj&!t8%5!#|f$!t81>f=O4f<O3!x1%^!tj%f!s9$S2_Q!tD%!wk&!tD$1sf0f7f1!t?E6f5!t?5?f>O4S2`f=O3f1O6S2aQ2K!sU$Q2`O3S2b!s6&7!s[,@f?O!|^$c!{z%1sf8!sD,Af@!sD%dg00[_S2e!u#$!sE'BfAO4S2f!s;$!uT$9fAO3S2g!xl$!yX4|!#54'h!xo/|!xo&S2i!y^K~!y^6~!#7k:j!#p-$!#30,NfMO2fF!#30$EfN!{X%kQ2?fD!sC$3S2lO2S2mpB1125!s+$6!#Bo&0127!uf&8f@O3S2nf0Q2gQ2eQ2LfB!},;!vW,EfDO4S2oO3S2p!}=1Q!s<%q!}>+r!so'q!u^&}!ur6}!}>+p!v^Gp+01!#rd+s!sp-!s@+!wV$t!}J7!vg/OfNO2fG!vg%FfOO!#6q%E!s@$3O2!v^10123!v9BDfCO4S2uO3S2v!v93!s<$w!v9+x!so'wQ!yh'2iQ2v!uy02jfCO3g00\=S2yQ2kQ2lp-!#=,'!s%%Mg00\XS2zg00]DS2{g00^0S2|Q1rg00^YS2}!s1%_BS2~Q!s%'g00_aS30O1O1S3!s'$2O1S33O2S34Q!sf$Q!sa$Q3!v9$!s1%0O2O!$3n$`@S35O2Q1MQ2zQ2{!sY&!sb31!sb+2~Q!t=$!sg$Q!sb%QQ2zO1!s7$1;!s2$g00`lS36!sc$6!u0%aJS37Q1rf4O2f2g00ahS38Q1rO1O4f1Q!sC%!u0$9O4g00bFS3:!sF$g00bdS3;g00cHS3<!s;'d3S3=g00dRS3>Q3>g00e2S3?g00eRS3@Q!sQ&Q3=Q!sG$Q!sB$f6S3A!sB;ZS3B!sB:g>S3C!uC%giS3D!v-$8O2S3Eg00hLS3Fg00i3S3G!xD$!$;;%2S3H!uG$iVS3IO7Q!t/9Q!t&$Q!sb&4O2S3JQ3FQ!t6&;O2S3KO4Q3IO7O7g00j6S3L!sp7f6O6!sH%ZS3MQ3>O1Q3;!tB9!tY@K!tN$!t_%!w_$N!tN&Q!s}^g00k<S3O!t0$N!t,'2!vJ+PO3S3Q!tH$E!t=4A!u<V!sr%H!sr+!sS@!w9%!u^'O7O8O8O8g00k_!s],?O2S3Rg00lAf0!{2$m3S3Sg00mMS3Tg00mmS3UO2Q2KQ!s6$nMf0f2O2Q3UO3dg00o9!um$Uf1O3O4S3Vi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x!#BK$;i2<4__x!#5}$<i2=4__x!#=J$=i2>4__x4!s4$>i2?4__p!s^%?!#473!#5r+!t|$1uf3!#5E%f4!#58%;f!#zX'f2f3O2!{j$!#7:+3!~?$!~w$uf6f3!#7e$!#VP2pB112;!s+$<!s+$=!s+$>!s+$?f0!sv%fFQ!#8m&2tfG!tV$FfGfNfOf2fKfLO8i2@7__arith!v8$@fCf0O1O4Q2mei2A2H!v4%Ai2B2H!un%Bf:f0O6!sV$A!s8$5f9!s8+5!#F?$!#FI$2!s00!sd&0!#NO$!s4%!sf%!sZ%!#9Y$i2C1x!s1$Cf3f2f1f0O4n2012!#B5$0002014112C!s7+Q2L!#=j%0Q2SO3S3W!#;0/>f=O2f6!vt%5f>!#;0&4!s@$3!w%,0123Q2QO1f0Q3S!s}$SO2O1S3X!u:%Q2?Q2Q!$1+$!#S2%i2D2I!#I8$D!s+$2i2E2hi!s2$Ei2F2lo!s2$F!uB$2i2G1zn200112701012112G12Gi2H1a!sP$Hfaf5O6i2I3HA!te%Ii2J2H!w6%Ji2K2Hk!s2$Ki2L1!s1%Li2M1!sH%M!zQ&24Q29Q2<Q2?fa!#G{$!yd:L!s+$MQ!#X_<!#CO4b!#?l&3Y!#@^-bO!#RO@Q3YQ1C!$WB$3Z!#T++!#XAEa!t@+[!t@/a!t@9!#X>+Q!#X9/Q3[Q3Z!#X;^d!tV+\!tV/d!upD\Q!uh,!#@r&AQ!#WB&2GQ2@!sH-!wf-!#W3Rg!tp+]!tp/g!tpD]!tp6DQ!#V-,2EQ!#Tj0Q2HQ3Z!#Tl,Q2H!|p'5!sC&3O2S3^!#To+RQ2TQ2VQ2UQ2WQ3^f0O2!#3F4!#Ri0!#KZ4n!#Gt5nO!#R4Pp!sj6pO!#R4=[Q2\Q2^Q2_Q2aQ2bQ!#N=$dQ!#Mw%!#Mh$!#M\9x!w]+_!t?/x!t?&S3`!u-Kz!sp+a!sp/z!u19S3b!#M_2Q3a!w}%!#Ma&Q3aO2O2S3cQ2?fD!sF&3S3dO2S3e!#Md<!#MX7!#Lj4y!w06yO!#LjOf{!ul+f!sm/{!ww>!ui0f!ui%!#Lc&Q3fO!#Ld&!sC&!#Lf;!#Kx-!x+'3`!#Kx23bfCO3Q2yQ3cQ3d!#>b0!#Ib$!#I^&!#IS$!#I1%2O2f1Q39O4Q!#I-%!#DM;!#Hh7Q!#FL95O6!#D#XHQ3FQ!#E?+D!u7$^O2O3S3g!#Ch%S3h!slB!sf2}O2O3!t#$P!#DS+!#Exa!t1%g!t1&3ZO2S3i!t42Q3hO7O8Q3RQ3V!#DS$!#DG$!#D>$!xS$;!s+$<!s+$=!s+$!#Ch1>f3!#B7%2Q1]f0!{30f0!uT$f1!x|'!z1'1]f!zq'j!z;%!#DJ'3jO!#Ce-!#CY6!#CS'Q28!zt,!#E'%FfG!{c&f2O5!#CG13e!#:}$!#>O$!#C;~!#]w&!#C691!#C68!#C%0!}~&j!~=+k!vJ%!#C:&Q3k!}_'4Q!sC%!#C=6Q!#C-0Q2C!#>#-!s+$!#C&%!s+$E!s+$!#Bv%!#Bq6!sF$Hf]f1O6Q2?f!tv'`!tv&!t+$Q!#zJ'`!$g|B!s;5`!#V|$l!#tO'3m!s/'nO!#uY03o!#y33C!t,4!#vg-D!tB1!#w6-!$b2%S3p!t11qO1S3r!tG1!s$$2O1!tLC!tI>2Q1G!s{6!t/gDQ!$rp0!s$1S3s!t$G!wd8!t1%H!sy5tO1S3u!s:-!t0C!ss$3t!sn0!sZE!t1/S3v!#~Z1!s$+S3w!$&\-`!$k26DQ!yd5x!u%C!w+2!s%-!zm,!ss'y!s71!tz1S3z!tp>!t2'!sj3S3{!y#I!x-5!y<-25!sx/|!tu2!s$,!wU@D!t<:DQ!sxC!wu,S3}!u{13s!wGF!s%A!$rSC!wN3~!tQ2v!tQ7D!s%Oh!tOAS40!v{4VO1S4!s7'4!tn/42!vH$43!yE;!wI/J!t834!$\p%!#71<!se'!#58&S45!si16!v-d!s%$!uk$!s$E!wc147!$K-0=fbf`O2fZ!uH&bQ3oQ!~J1cQ3xQ!|k1cQ3{Q!z%1cQ3sQ!xi1cQ3vQ!w,1cQ!v_1cQ46Q!tb3!sS'd!tG5d!tG5d!tG5d!tG5d!tG2d!tG3Q1=fffdO2!$5_'f!tM5g!tM5g!tM5g!tM5g!tM2g!tM5!sQ'h!t25h!t25h!t25h!t22h!t21Q1=fjfh!uW-j!t85k!t85k!t85k!t82k!t83!sO'l!su5l!su5l!su2l!su/Q1=fnfl!u,-n!s{5o!s{5o!s{2o!s{1!sM'p!s`5p!s`2p!s`,Q1=frfp!t[-r!sf5s!sf2s!sf/!sK't!sK2t!sK'Q1=fvft!t1-v!sQ2w!sQ,!st'x!#<}8!s%&2Q!#Cu&!s$1S48!#=4K!sp'1!#AR-2Q!#C`0!t399!#412:!u1149!tT62:!#4i4;!s^1!#4W3x!#7j3!s/13q!to9<!$@D%!vi7!#6h$!#7g1=Q42!|e/zfxO2fn!sh&zQ48Q!u[1{Q49Q!u61{!u65{Q!tY1{Q!t82!sO'|!su5|!su5|!su2|!su/Q1=f~f|!y}-~!s{4p+01@!s~4!s<%!t%0!s9&!t+/!sS-A!si8A!si5A!si,Q1=p+01C!s=$!ts,!s:$!su8D!su5D!su/!sQ-E!sQ5E!sQ'!tF&G!s;$!tF1G!s]5H!s]'S4>Q2yQ1?!s<$O!%-|%!s3/!sY,!$tr%S4?!s?3!$lN$S4@!s?3!$dT1!s<&!$]%5p+01!$]+3S4A!sc5]!sT,!#Rj$4B!su4_!su:CO4S4D!sx3!$R65!sf:EO4S4F!sf3!$N_$S4G!s?3!$KT8!u3+!$KW3S4HO4S4I!sk0!$K`$S4JO2S4KO2S4LO2S4MO2S4N!#<s&S4OO2!x7$!s`,!z'&S4P!tf2!#>[%S4Q!s?3!#<C$S4R!s?3!#:U$S4S!s?3!#99$S4T!s?2!#8G%S4U!s<0!#8M$S4VO2S4WO2S4XO2S4YO2S4ZO2g00oXS4[!sW&!{3$I!uD-f5f\f[fYQ3og010nS4\Q!$-0,!s%~!s%A3!%>~'S4]!#7M4^!s95_!s93!s$E!#dN4!$-_$!#d?+!#a>?!#b@$UO2S4`!$+%+!#9%$26O1S4aO1S4bO2S4c!#aN'!#aG8Q1uQ1UQ4bO2f!$BF$@!tlbO!tr,3oO2S4dQ4c!#c+%E!t\G]Q3o!t_$Q28!tdlKQ3FQ4d!tNF2;!u-$!tF'O5Q2?!{%$!te$\g011NS4eQ3w!x;$3eO:S4fQ2yQ4QQ4ZQ!{Z9xQ3zfQ!{Z'xQ4\Q4]O1S4g!uOa!xp&i!xUI3Z!uO,S4h!xXnxO2S4iQ!#h^'!xXKx!tb$!xXui!xXJx!xX9!wg%eQ3z!xS+!xP$RQ4Y!xP:{Q3}fM!xP'{!sg$^!~Jc!~?3!~<$jO2S4k!~7Jj!~7x{O2S4lQ4k!x]R{!t_$!x]ul!x]J{!x]9{!x]'}!x]1SQ4X!x]:sQ3~fI!x]'sQ4gQ!|_psO2S4m!|_Us!|_zm!w$Js!w$9s!w$'~!w$1TQ4W!w$:vQ43fE!w$'v!sg$_!|_r!#;u$nO2S4o!|_Jn!|_xvO2S4pQ4o!x]Rv!t_$!x]up!x]Jv!x]9!wt%eQ43!x]1UQ4V!x]944Q1RfA!x]&44Q!#D?$!$K;%4q!#6Fp!$D3$4r!xbI!sX+!#<&+s!xjm44O2S4tQ4r!xjQ44!tg,!xout!xoI44!xo8!x-%4eQ1R!x-%u!xr%!xi96Q47f@!xi'6!#6Jr46O2S4v!#6JS46!#6Jyv!vzJ6!vz96!|k'7!|k+O4!s$,!#UY+eQ2y!#UZ,4O!#Pf1!#[j2!s<&!#Yy$S4wQ1>Q!#Q&3!#W$%S4xQ4>O2S4yO2S4zO2!xK:8Q4:f=!xK'8!xKt8O2S4{!xKU8!xKz{!xKJ8!xK98!xK':!#680wQ4z!w$:9Q4;f9!w$'9!w$t9O2S4|!w$U9!w$z|!w$J9!w$99!w$';!w$1PQ4yQ!#O0%xQ4>!w4:<Q1mf1!w4'<Q4qQ!#8\o<O2S4}!#8\T<!#8\~}!w9J<!w99<!#8\&m!#8\$~!#8\>=Q42f0!w#'=!{5t=O2S50!{5U=!{5y50!vzJ=!vz9=!{5'2!#8\3!#8J+e!{<$?Q1>Q!#fY4!$,B72!#q%9!#nN'!%y\7!s$3S5!$4ZLD!s%42Q!%-lC5!#eO253O4S5!#:r252Q4AO4S55Q4NO2S56O2S57!#:S:1LQ1Rfz!zB&1L!~Cs1LO2S58!~CT1L!~C~58!zGI1L!zG81LQ!#Cl&2yQ4@Q57!v{:SQ1Wfv!v{'SQ4\Q33O1S59!#I[p4O1S5:O2S5;!#I^H5:!#IY,5<!x^nSO2S5=Q5;!x^RS!tb$!xYu=!xYJS!xY9S!#7v&W!}=$!xc'54Q56!xc951Q53fr!xc&51!#7|r51O2S5>!#7|S51!#7|y>!w$I51!w$851!w$&5!#SG055Q4N!w$:2Q4Afn!w$'2!w$t2O2S5?!w$U2!w$z?!w$J2!w$92!#;~&A!w$04DQ4M!#@$9BQ4Cfj!w$$X!#<o+B!so'C!so1FQ4L!#5X9bQ4Eff!#5X&b!wqs1bO2S5@!wqT1b!wqz@!#3uIb!#3u8b!w$'E!w$1GQ4K!w$:fQ1ifb!w$'fQ59Q!#7wofO2S5A!#7wTf!#7wyA!w$Jf!w$9f!#7w&i!w$1IQ4J!w$:jQ4Hf^!w$'j!{&tjO2S5B!{&Uj!{&zB!w$Jj!w$9j!{&'H!w$,!vw9lQ1mf]!vw'l!#ERslO2S5C!#ERTl!#ER~C!v|Jl!v|9lQ!#Pb%!#^G-O4O4Q4OeO4O4i2N2Q!$_p$Ni2O2Q!%$7$O!$]h&111!$_X$12!s/&!$`D$i2P2Q!$`D$P!sREQ2Q!$^n$Q!sRER2Q!$_N$R!sR=i2S2P7!sL$Si2T2P!$a|$T!t+EU2P!ud%U!sREV2P!v+%V!sREW2P!v+%W!sREX2P!v+%X!sREY2P!v+%Y!v+?Z2DC!xk$Zi2[1D!s1$[!s]$1i2\2WM!s2$\i2]2MU!s2$]i2^2C9!s2$^i2_3C8'!s3$_!t621!tb5`2C!wB%`!sREa2C!wb%a!sREb2C!wb%b!$d~'!sR<c3C4!u#%c!sSEd2C!wc%d!sREe2C!wc%e!u#Ef3C1!tS%f!sSEg2RC!s2$g!tSEh2P!sR%h!sRC!s+$2i2i2m!tX%ii2j1m!s1$ji2k1L!s1$ko").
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
       | |- rng _ AddrAU.img_lo _ => exact RIMG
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
  replace (ret_pc (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm + 0xa0))))
    with (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm + 0xa0)) : word)
    by (symmetry; apply ret_pc_even; [lia|reflexivity]).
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
