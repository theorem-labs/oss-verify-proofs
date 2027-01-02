(* SPDX-License-Identifier: MIT *)
(* gzvprintf's vsnprintf call on gzio's ASan image at the harness's five gzprintf formats, in
   GzFPA's world.  IVsn.ivsnprintf_c with its two printf_common silence premises (the interceptor's own call, pcom_ok,
   and the vfprintf interceptor's inside REAL vsnprintf, vf_silent), the arguments (args_ok) and the "%f" fmt_fp calls
   (vsn_fp_ok) discharged for "%d" and "%c" of an int, "%f" of a promoted double, "%s" of a C string, and a text with
   no '%' (possibly empty, possibly on the caller's stack).  printf's model of the call is a premise: the bridge
   takes it from HGVS_A. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import SysStep ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.P Require Import Printf_sn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import FX_lib F_memset F_memcpy F_fwritex F_pop_arg F_printf_iface F_printf_core.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import F_printf_snsink F_sn_write F_towrite F_vfprintf F_vsnprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import F_pkit R_m2s I_consts I_qck F_achk F_fpA_kit FX_Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import I_pck I_pcbits I_pchead I_pcfmt I_pcseg I_vprintfw I_vfsnw I_vsnw2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require F_printf_snfp F_ifrexpl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.P Require F_printf_snfp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3B Require Import IWalk IVsn PcomSil PcomOk ISnFmt ISnS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_IVsnH () := KReplay.lz_vm "##o8I47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!t-=N02!sD=8positive!sKI3!tx<6option!uB>4list00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit5GzFPB1A5I_pck7cstr_at!s~m8I_pcbits3zb8K!uEA!vT>1Z!vrI1!t1B1C56Stdlib6ZArith6BinInt1Z2le!sB<3add!v1m9FX_Layout<STATIC_SPLIT!x:pqck6chk_ok!x9rhead4pctx!s~e4GzFP3Lib4Step8ro_cells!u#jA3Lib6ImageA5bsegsI!u$m5Cells4cell00K!s~y1C!#4X?7Z_to_bv!{7>t!{7=pow!#3b15Logic2or00!s]<6of_na!s}>mulC9!x,fC3B6ISnFmt6str_okC!#6%;length!tDr9dst_apar!#5`m5R_m2s>kHighShadowEnd!|Tn5Frame5munch!#9-<prod!#;$-!sF81!teuwmono!yO=sub!zN9eq!zN?modulo!#9,?1!y1r<pc!y0%_vsn!t&lPcomOk8!t&'!v&83and!#>1n!#9~+;GLOBALS_TOP!t-m6F_achk9SHADOW_LO!t%|HI!wOk5IWalk7pcom_ok!yo@3K!wk<1!y-r9cstr_keepC!tB8no!yH94True!|N54Znat5Nat2Z9is_nonneg!|s<>pow_po!sND:pow!sJ'4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&I!sW5:ZM!s1';!t8%!vf$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!#68;3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@1I!sD?!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#:H<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!z6F3Op2!#3H3!us3!uSG!sj=!#PS&2!t~E4!sIE!ulF3!t}F7!v8I5!yL<8B!sq&!sH6!|Y-CZ!sT$Checker_soundK!#?G:1!zC=bool!#Ae>!sF$1!tZA=!tZ0!sR6!}3&4f!{v5!ts%5False!#A?=7div_mod!#B?<di!#JH<=mod_pos_bou!}H>:comparison!v1>!sL/2K!#:4<!#E:n9LiaTuning9zify_done!z#I!{=F!#3EF6!#GWs7outside!#?0q5apart!{p9or02!#FOrchk_keep!w,E7!#N$mD_kit>!#VO&_agree!t,t!s|$_of_munchC!#U[r:!u2%size!#395;ZifyClasses7rew_iff!sMB9and_morph!#Ds78iff_refl!smB5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`Eapp!~ND!#CH%5!sOK7!#I;r!#Js%_s!t#utx!|t&!~6:!#Rcr>!#Rc'stack!#9P@neg!#9P$!sM+5!xV%PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#<a?!#Gp/3!x`K!#A=>3Pol!vem4IVsn9vf_silent".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Module ASF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A.F_printf_snfp.
Module PSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.P.F_printf_snfp.
Module AIX := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A.F_ifrexpl.

(* ------------------------------------------------------------------------- *)
(* Facts of the format, the arguments and printf's first pass                 *)
(* ------------------------------------------------------------------------- *)

(** a text has no fmt_fp call *)
Lemma fp_calls_nil : forall fuel s, fp_calls fuel s [] = [].
Proof.
  induction fuel as [|fuel IH]; intros s; [reflexivity|]. cbn [fp_calls].
  destruct s as [|c s']; [reflexivity|]. destruct (c =? 0); [reflexivity|].
  destruct (0 <? zlength (lit_run (c :: s'))); [apply IH|].
  destruct (skipn _ _) as [|c1 s2]; [reflexivity|]. destruct (parse_dir s2) as [[d s3]|]; reflexivity.
Qed.

Lemma lit_run_len : forall l, Forall (fun c => c <> 37) l -> (length (lit_run (l ++ [0%Z])) <= length l)%nat
  /\ exists r, skipn (length (lit_run (l ++ [0%Z]))) (l ++ [0]) = 0 :: r.
Proof.
  induction l as [|a l IH]; intros H; [split; [cbn; lia | exists []; reflexivity]|].
  inversion H as [|a' l' Ha Hl]; subst. cbn [app lit_run]. rewrite (proj2 (Z.eqb_neq a 37) Ha), orb_false_r.
  destruct (Z.eqb_spec a 0) as [A0|A0].
  - subst a. split; [cbn; lia | exists (l ++ [0]); reflexivity].
  - destruct (IH Hl) as [L [r E]]. split; [cbn [length]; lia | exists r; exact E].
Qed.

(** printf's first pass accepts a format with no '%' *)
Lemma pass1_ok_text : forall l, Forall (fun c => c <> 37) l -> zlength l <= INT_MAX -> pass1_ok (l ++ [0]) = true.
Proof.
  intros l H HL. destruct (lit_run_len l H) as [L [r E]]. unfold pass1_ok. rewrite E.
  rewrite (proj2 (Z.leb_le (zlength (lit_run (l ++ [0]))) INT_MAX)) by (unfold zlength in *; lia).
  reflexivity.
Qed.

(** the first slot of a va area, as one read-only cell *)
Lemma va_slot0 : forall (m : mem) VA w ws, va_area m VA (w :: ws) -> ro_cells bsegs m VA [C8 w].
Proof.
  intros m VA w ws H. unfold va_area in H. cbn [u64s] in H. apply bytes_at_app in H. destruct H as [H _].
  split; [split; exact I|]. cbn [cells_bytes cbytes]. rewrite app_nil_r. exact H.
Qed.

(** a C string through the first slot, after the interceptor's writes: printf_core's "%s" argument *)
Lemma sarg_arg_ok_v : forall m m' lo usp D dn (w : word) ws s slack,
  sarg m lo usp (bv_unsigned w) s slack -> munch [(lo, usp); (D, D + Z.of_nat dn)] m m' ->
  (bv_unsigned w + zlength s + 1 + zlength slack <= D \/ D + Z.of_nat dn <= bv_unsigned w) ->
  (D + Z.of_nat dn <= SHADOW_LO \/ SHADOW_HI <= D) ->
  kHighShadowEnd + 8 <= lo -> lo + 232 <= usp ->
  args_ok lo lo 0 m' lo usp lo (w :: ws) [PA_s s].
Proof.
  intros m m' lo usp D dn w ws s slack (BY & NZ & PAD & S0 & SEP & SH & CK) MU SD DSH HS LU.
  unfold kHighShadowEnd, SHADOW_LO, SHADOW_HI in *.
  pose proof (zlength_nonneg s). pose proof (zlength_nonneg slack).
  cbn [args_ok arg_ok]. split; [| destruct ws; exact I]. exists slack.
  split.
  { eapply bytes_at_transport; [exact BY | exact MU |]. cbn [disjoint_from].
    unfold zb, zlength in *. rewrite length_app, length_map in *. cbn [length] in *. lia. }
  split; [exact NZ|]. split; [exact PAD|]. split; [exact S0|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  apply (chkr_munch _ m m' _ _ CK MU). intros ?x ?Hx. cbn [outside]. unfold SHADOW_LO, SHADOW_HI in *. lia.
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

(* ------------------------------------------------------------------------- *)
(* printf_common's silence: the interceptor's own call and the vfprintf one   *)
(* ------------------------------------------------------------------------- *)

Local Ltac q16 := lazymatch goal with H : ?u mod 16 = 0 |- _ => clear - H; Z.div_mod_to_equations; lia end.
Local Ltac outs := intros ?x ?Hx; cbn [outside]; first [ split; [lia | exact I] | split; [lia|]; split; [lia | exact I] ].

(** "%d" / "%f" / "%c" (static): the interceptor's own printf_common call *)
Lemma pcom_v_dlast : forall lo A VA usp (m : mem) dl, dlast_stmt dl -> length dl = 2%nat ->
  cstr_at m A (zb8 dl) -> A + 3 <= lo -> chk_ok m A 3 -> pctx m ->
  lo <= usp - IVSN_DEPTH -> kHighShadowEnd + 8 <= lo -> usp <= 2^47 -> usp mod 16 = 0 -> 0 <= VA < 2^63 ->
  pcom_ok lo A VA (usp + -IVSN_FRAME) [(usp - IVSNW_DEPTH, usp)] m.
Proof using RIP.
  intros lo A VA usp m dl SEG LEN CS AB CK PX LO HS Q47 Q16 VA0. unfold IVSN_DEPTH, IVSN_FRAME in *.
  apply (pcom_ok_dlast RIP lo A VA (usp + -2160) [(usp - IVSNW_DEPTH, usp)] m dl); rewrite ?LEN; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
    first [ exact SEG | lia | exact CS | exact CK | exact PX | outs | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | (unfold kHighShadowEnd in *; lia) ].
Qed.

(** "%d" / "%f" / "%c" (static): the vfprintf interceptor's call, wherever REAL vsnprintf puts it *)
Lemma vf_v_dlast : forall lo A VA usp D dn (m : mem) dl, dlast_stmt dl -> length dl = 2%nat ->
  cstr_at m A (zb8 dl) -> 65536 <= A -> A + 3 <= STATIC_SPLIT -> A + 3 <= lo -> chk_ok m A 3 -> pctx m ->
  dst_apart lo usp D dn -> kHighShadowEnd + 8 <= lo -> 0 <= VA < 2^63 ->
  vf_silent lo A VA usp D dn m.
Proof using RIP.
  intros lo A VA usp D dn m dl SEG LEN CS A64 AS AB CK PX DA HS VA0.
  unfold vf_silent. intros usp' m' MU WM L1 L2 L3 L4.
  pose proof (pc_apart_vsn lo usp D dn DA HS) as PCW. pose proof DA as (DA1 & DA2 & _).
  unfold STATIC_SPLIT, GLOBALS_TOP in *.
  apply (pcom_ok_dlast RIP lo A VA (usp' + -48) [(usp' - IVFW_DEPTH, usp')] m' dl); rewrite ?LEN;
    cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
    first [ exact SEG | lia
          | (apply (cstr_keep _ m m' A _ MU CS); rewrite length_zb8, LEN; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; outs)
          | (apply (chk_keep _ m m' _ _ MU CK); first [lia | exact PCW])
          | exact (pctx_keep _ m m' MU WM PX PCW)
          | outs
          | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | (unfold kHighShadowEnd in *; lia) ].
Qed.

(** "%s" (static) of the C string the first va slot points to: the interceptor's own call *)
Lemma pcom_v_s : forall lo A VA usp (m : mem) S (str : list byte),
  cstr_at m A (zb8 [37; 115]) -> A + 3 <= lo -> chk_ok m A 3 -> pctx m ->
  ro_cells bsegs m VA [C8 (Z_to_bv 64 S)] -> usp <= VA -> VA + 8 < 2^63 -> str_ok m lo usp S str ->
  lo <= usp - IVSN_DEPTH -> kHighShadowEnd + 8 <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  pcom_ok lo A VA (usp + -IVSN_FRAME) [(usp - IVSNW_DEPTH, usp)] m.
Proof using RIP.
  intros lo A VA usp m S str CS AB CK PX SL QV VH (CSS & S0 & SSEP & SH & CKS) LO HS Q47 Q16.
  unfold IVSN_DEPTH, IVSN_FRAME in *.
  apply (pcom_ok_s RIP lo A VA (usp + -2160) [(usp - IVSNW_DEPTH, usp)] m S str);
    first [ exact CS | exact CK | exact PX | exact SL | exact CSS | exact S0 | exact SH | exact CKS | lia
          | (destruct SSEP; [left | right]; lia)
          | outs
          | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | (unfold kHighShadowEnd in *; lia) ].
Qed.

(** "%s" (static) of a C string at or above the va area: the vfprintf interceptor's call (REAL vsnprintf may call it
    at any stack pointer up to the va area, so the string must lie above that, as the caller's strings do) *)
Lemma vf_v_s : forall lo A VA usp D dn (m : mem) S (str : list byte) nslots,
  cstr_at m A (zb8 [37; 115]) -> 65536 <= A -> A + 3 <= STATIC_SPLIT -> A + 3 <= lo -> chk_ok m A 3 -> pctx m ->
  ro_cells bsegs m VA [C8 (Z_to_bv 64 S)] -> usp <= VA -> VA + 8 < 2^63 -> 1 <= nslots ->
  (D + Z.of_nat dn <= VA \/ VA + 8 * nslots <= D) ->
  str_ok m lo usp S str -> VA <= S -> (S + Z.of_nat (length str) + 1 <= D \/ D + Z.of_nat dn <= S) ->
  dst_apart lo usp D dn -> kHighShadowEnd + 8 <= lo ->
  vf_silent lo A VA usp D dn m.
Proof using RIP.
  ltac2:(KReplay.run1z (kr_t_IVsnH ()) [] "#&j3p%1p%2p%3p%4p%5p%6p'2p'3g0000S10Q!s%-g000NS11g000mS12g001PS13g001nS14Q!s%1g002SS15O1O1S16O1S17O1S18!s7%9O1S1:O1g0038Q12Q13Q17!sB%;O1pB1!tP$<!tG%3ZS1=Q1;O1!s6%4:S1>f3f8g005Rg006iS1?!sB%7IS1@g007gS1A!tZ$AQ!tN%BO1S1CO1S1DO1Q!sV$Q1@!sF$A!u-'!s2%!u+&EO1S1FO1!s$%g008LS1GQ10O1O3O3O1S1HO3g008lS1I!sr$4!s%@9!sr'!s$%S1J!s1,Kf9O2Q1Ig009HS1Lf:!tk'!t\&MO2g009e!sL$Q1Lf;Q1MO2f<!s>$;FS1Nf7f<Q1M!tb$<]f8!u'$>5S1Og00?NS1Pf9f=Q1?g00@gS1Qg00B?S1Rg00CWS1SQ1:f8O2O1Q1GQ1Q!u^$4Q1If=f>O2S1Tg00D=S1UQ1Lf?!to$!xD$V!tR$DYS1W!u}'!u+&X!w%-AQ1E!ue'YO1S1ZO2S1[!uG&@!sZ$f9!sq$E6S1\!u^&?g00EPS1]f>O1O2fA!ux+Ag00F0S1^Q1Vf:O2O2f?O2!sg$FMS1_f>fDfAf=f<O5Q1IfCf>O2Q!t#'!u:&]g00GcS1`Q1;f>O2O1O2!t\'O2fB!t<+BQ1]fA!s;$!t4'HCS1afGfDfCfB!vH$Q1Lg00I\S1bQ1VO2S1cfHO2!z&$<g00K;!wE%LR!|e%O2S1dg00M2S1e!s9%fKfHO4!z_$dQ!s;+GQ1LfGQ1]fFO1O2O4!wi$dO1S1fO3O3fEf0!xg$MRQ1PfFf1O3Q1IfMg00NiS1gf3!z`:D!zT3hO2!uk$f4Q1WQ!x13A!xM/i!sZ'jO1S1kO2S1l!v8$OFS1m!}H%O`S1nf5!sl$8O1S1o!sH$P@S1p!tr%6fN!s9%^fQfNfMfLf9f8O6g00R:!v#3QfN!v<5MQ1LfMQ1]fL!v<'!v4$O1f:Q1afRfOfNfMO4g00SRS1q!xt+fOQ1]fNO1O2S1rfS!up%PfO!u{%!sO+rQ1K!}W'SmS1s!sH'!sE&g00UMS1t!sJ'VhS1u!sJ%!uR$XCS1vfTfSfRQ1Lf:g00YYS1w!wR1!~M,xO1S1yO1S1z!s7%{O2!ul2Q1gf:Q1hO2f:!uh&f9O6f0!uS,QQ1]fP!zr$U!uP%RfQ!uP2LfRQ1]fQ!uy%|!u^'Q1sfR!uY/|Q!uT&Q1u!s@%!sm2SQ1]fR!sm%}!sm/S!sm/}!sm/!s@&vfXfWfVQ1Lf>Q!u`:>!u`$S1~f>!uc'=!uc1UQ1]fT!}v%!tK,U!tK/LfVQ1]fU!sK%!tV,V!uC+>fUfTfSO3!s4$UQ1pfT!u^1Q1LfTQ1]Q!#39$SO2O1S20O!#3<,S21f!#5-$fXfT!t&+UQ21Q1lO2Q1NfUfTQ1LQ20!s],O3!vt'_fAf\fBfUfTO5fFQ1>fWfVfU!te/W!te5W!te,V!te%2!te13f^!te%[fW!te/3!te+XfW!te$2!te7!tI'XO2S24!tL3X!tL,W!tL%5!tL16f_O2S27Q1If\fX!tO/6!tO$S28Q1NfYfX!tR$5!sc/9!tU%Q1_fEf`fFfYfXO5f0!ta&Z!v+5[!t^,Z!t^%:!t^1;fb!v+%_f[!t[/;!v++\f[!tX$:!v+3!t:3\!t:,[!t:%<!t:1=fcO2S2>Q1If`f\!t=/=!ur&?Q1Nf]f\!t@$<!sc/@O3!up%IfdfJf]f\!up%!tO-^!tO,]!#:c3!#>s$fbf^!x6/!s^$_!s^,^!u/%A!u/1B!v'+`f_!ti$A!v'1!su0`!su,_!su%C!su/!u`&DQ1Nfaf`!su$C!t</EO3Q1_fMfhf!sH$!xP+!t+$b!t+,a!u[3!tu+dfc!sU$!sP'b!tV%F!u+/g00Z7S2GQ1>fPfdfc!|g/dO2S2H!xP3d!sx,!x8$IO1S2J!vJ1KfkO2S2LQ1IfQ!sn%MO2S2N!xY'K!uw&OQ1NfPfd!uw$J!si/PO3S2QO2S2RO2S2SO2g00ZRS2T!#;:2kfh!#;O4gQ1LfgQ1]ffO!#;O-S2Ufe!ua%fOf=!sT$qQ1Ifef0O2Q1Uf0Q1Lfe!vX0d!#D9$!vU+!~d%2Gg00[kS2V!si&mf!wE$Uf1fj!sJ$1Q1qQ!sE+i!sE+Q1LfiQ1]fh!ub%W!sT%S2Xg00\DS2Y!ud$\`S2Z!tQ&eO2S2[O1S2!wQ%pQ1]Q!s7%]O2S2^g00]ES2_Q1XQ1ZO2S2`!x5%Q1XO2S2a!s]'Z!tS$!s1$[O2!#K$$!#K-%2b!sK'!sY$cQ2Yg00]mS2d!s}%f1O3pB0000i202HapB0120S2eQ!sS$!sd'!s~/!sF$fQ!tg&!y,$gQ!t\,k!t\,l!t\3h!s|&!tL&k!tL,!tF'i!tF1l!tF3jg00^QS2kfXQ1oO2S2l!sR%fX!~h$!s\$!s>$m!s4'nfZ!s9$!t[3np-0p-!#Oq/!s%-?g00_BS2og00_nS2pg00`ZS2q!#D%$aCS2r!s1&lS2sQ!s%1g00bKS2tO1O1S2uO1S2vO1S2wO1S2xO1S2yO2S2zQ!sv$Q!sq$Q2wO2S2{!s:1vO2S2|!s4'tO2S2}O3S2~O3!~K$bjS3!{N$GQ2oO1O3Q1=!s0$g00cVS31Q10Q3!#Pm%d4S32Q10f4O2S33f2!s@%Q!s;%7O2S34f7g00dRS35!#Ov$4O4f1!sN05O2S36f3!s5&6O2S37O4O4g00e0S38!s_$g00eNS39g00f2S3:!s;'f]S3;g00g<S3<Q3<g00g\S3=g00h<S3>Q!sQ&Q3;Q!sG$Q!sB%`S3?!sB:iDS3@!uX%ioS3A!x/$EO2S3Bg00jRS3CQ!s<&!#IW%2S3D!t~$k9S3EO7S3Fg00kYS3G!t27f9O6S3HO7g00l=S3IQ3<O1Q39!sS7Q!tv9Q!tq$!tV'!vb$JQ3Cg00l_S3K!sB-4Q1i!tr%Lg00mBS3M!s>$hO2S3NO3O4Q3EO7Q!tUfiO2S3OQ3CQ3B!s}nA!w++P!t&$O!t&&S3Q!t,_g00meS3R!t8-!z;$SQ!v@&MO2S3TO3S3U!tF$J!tF+V!uMa!t,%KO2S3W!t$$S!t$+X!t$'g00nHS3Y!sn9!{>8Q!z,::O6!t_BDg00nlS3ZQ3P!tY+[O7O6O8!s$,g00oS!sm,=O2S3\g0105f0f2g010gS3]g011AS3^g011aS3_O2Q1mQ!s6$2Af0f2O2Q3_O3dg012m!v$$pf1O3O4S3`i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__p!t0%;i2<4__p!t0%<!#8@?qQ1If5f!zu$af7O2Q1If1Q1gf7Q!#V8+6!s@'5!s/&Q1Lf7!#]G$4!s7&Kf8O2Q1qf>Q1Uf7f8O2O2g013LS3b!#9{-!s+D124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0Q1Ift!tQ%Uf8Q1Lfm!#A3/l!#A34fZfmfrfsfqf8ftf7fVf^fcfgfiO?i2=7__arith!x2$=i2>7__sat65!s7$>i2?!s7&6!s7$?i2@!s7&7!s7$@i2A!s7&8!s7$Ai2B!s7&9!s7$Bi2C4cstr!s4$CQ2GQ2XQ2YQ2ZfhO1!#AX'!#B?$Q!#A|'fO2S3c!sG-Q3cO1S3dO2Q2`Q2bQ2eQ2fQ2gQ2hQ2iQ2jQ2kfYQ1o!#>n&fYO2Q!#>m-[!#?$$3eO2S3f!wX/g013iS3g!#?8%S3hQ2VQ1!{z%oQ1pO3S3iO1S3j!s<%!#M{$1^Q1og014JS3k!t,&O2Q3eO2O3!#?u%3lg014gS3m!sG$Q!}M$5Ng0164!#B0+!tC$neS3o!#IM$3fQ1UQ3e!sy&g016ZS3pg0176S3qf\!sY&reQ3r!{^:!s%/?Q2oQ2p!#?i0!#@k2Q2yO1S3sO1S3tO1S3uO1S3vO1S3wO1S3xO2S3y!sj03uO2S3!#@}03tO2S3!#@}'!#AB1!sk$|!s:'!sL+|!sL1!s}$}!t}4t!#9s$~Q2}O3S40O3S41O3S42O3!s$,Q!#Ao$!uj73wO2S43!s:&!u/+!t|6!th43}!tD&4O3S45O3S46!t@@!t5,|!s`&7!tjAvO2S48!s[,3~!t&-!#D5&!t?&!#D;%Q!#D6,!s+'!#Cf$f4!#CM%9O2S49O4!#DC18O2S4:f;!s5&;O2S4;!#DC0!s+%4f5!sJ&:O2S4<O4f3Q!#DF$Q!#DA%!#<j;!s=:Y!#=@[oO2S4=g018US4>!s<'pO2S4?!#;u%O6S4@!#>T+!#@dEyO2S4AQ4>Q3RQ10g019<S4B!x2$=!sK'FO2O3!#A>,x!zI$4C!#C='O8S4D!#?t_4?Q3CQ3L!#>6&4E!suD>!vhV!u9%BO2S4F!t?$D!#DP'!#@%@Q3Z!v@%Q4F!s/&3L!wJ'!#Uf'4G!za$!v3&!#EMBg019_S4H!u>V!tO%JQ3PO3S4I!uA$W!uAI!u%+4!s%FA!#vo3z!#n>0!s$;S4JO2!#F-/O7S4K!y:aA!#IK/S4L!suaCQ4>Q!|J+S4M!#Gv`!#K9$K!tx'!#LC+S4N!t$C!xs^!zS+LO3Q4GO3S4O!w?0!u|B!yS$4F!wl-P!u~aB!sw0S4!#M5_Q!#Ld%!#N+'4R!suD!#L+'Q!#L#Q!tV@J!#36/S4S!#39F4I!vv+O6O8S4TO8S4U!#L>-!s$%Q3\Q3`!#K7$!#K'$!#Jz$!#Jr$!#Jj$!#Jb$!#JZ$!#JR$!#JJ$!#JB&D4__x!s:%Di2E4__x!sB%Ei2F5__x1!#]%$Fi2G!s5$!#Jn$GQ1!#AzB3iQ!#I[&S4!#DK%f9!#D5'f;O2f:!#D#+!#EZ%!#JO$Q1If8f3!#I0$3Q1L!#I5$9!#c03!#rS'3f5O!#rs+4Jf!#l2%If<!$&U$!tM$>Q!#z/&:Q1~O!#~h0=!#~z$!#jq'!#LE,f9O2f=!sx%T!s;&<!#LZ$=!sL&K!s0%!u1$;f<!u1%<Q1Lf;!s`%O2Q!#LcQ!#M%lD!s+$E!s+$F!s+$Gf0Q3kf^!#>a%WQ1n!s3+X!#n%-pO2O1fqfvfxfwQ1]fsO1f<ftf3f9f;fNfWfXfZfafbfkfmOF!#M1$!#gB+sf;!v&%;Q1LfsQ1]fr!x/+1ei2H2H!z|%Hi2I2H0!s2$Ii2J1H!s1$J!#Mr$!#Mg$!#M\$!#MQ$!#MF&K5cstr!s^%K!#MM%3p!#_n$1:CS4Y!#ja2mfj!#jv4iQ2W!#jk+4Zf1O2ei2L2Hx!{Y$Li2M1!s1%Mg01;\S4[Q2UfdQ2PO3eO8Q2GQ2HQ2Sf9!s1$NQ2Rg01=1S4\Q2LQ2MQ2ZQ2IO1S4]!#M|%2JO2S4^!#Na>V!w\&_!|0&V!#Nd1X!#fS64`!}H4!#Gi03|Q2~O3S4a!#GV1S4b!#GS83f2Q36!#Fn$2Q10f3O2S4cO4S4d!#FWC!#5|E!#BE$xO2S4e!#6/'f!#8V`S!#<M+3JQ3NO3S4g!t'+h!#>I`e!#8'1i!tza!#=0$PQ3TO3S4j!#_D04k!t'a!#`;$!#^`'4l!su+4S!#9Gb!z$4If0!#[I%f4Q1gf1!#f1$4mO2S4n!#\'$3!#6['5!#6F$6O2S4o!#6I%!s3$p!#\L$6!{A1!#5bRf0fpfrfqfkfXfQfTf\fefgO:!#4V$!#3b@!#3S$O3!~,$OQ2Qf1g01=KS4qQ!#vl&Q2PfOf0Q4]Q!}~>4_Q!}I&!|v%!|q,!|Y$1O2S4r!|T`4?Q3Z!#CG-!yE'!s[C!#gE-4s!xsC!u:$UQ1p!#yK$I!#d1$2S4t!wS/f0fkf@O2!w'M!v^L!va6!#TT,2O2S4uf1!#U+&O4S4v!#4L`!#GX,3JQ3D!#GX'wQ3Zg01>cS4x!sD$!#M<$XO2S4yQ13Q1j!#6O$z!wZP!t9,!s/%D!t=$O3Q3CQ!sq+!}bI!vO'!$&;&!z#$!#Q1-{!$&1%!}?$1Q1Lf!$23-2!#yn2!|s&f0!#>]+jO2O1fkf8O3!x[MfIO:O4!s$%i2N3CK!#E;$Ni2O2SH!s2$Of1f0O2n20010!s#$12!s/&!sF$Ji2P3SEP!s3$P!sS+1!sS;Q2S!s2%Q!sRER3C!sS&R!sS=Q1_f@f[fAfTfSO5Q1qQ1>fAfUfT!$,A-UO!$2h3U!v],TO2O1S4|!w]1}f\!#6=$B!$::&!st$4}!$/$'Af!xB$4|!$0w0!sS%vf]!$4E%fC!$;r:C!$>T$C!$;o&B!$;o$>fCfWfV!u7%!$7f'!$76$E!$76+!$7'$DfXQ!$6s&O!$8J,Y!ui5Y!ui,X!ui%~!ui050f`!ui%FfY!st-50!ui+EfY!ui$~!ui3Q1vfa!$4%%fG!ug;G!ug%G!ug'F!ug%!u#$[!u#+!$6|$I!$6|+!$6q$Hf\Q!$6a$!uQ5]!uQ,\!uQ$5!|s152fd!uQ%Jf]!uQ/!$4>+If]Q1LQ51!uQ1Q1vfe!$4[%fK!uO;K!uO%K!uO'J!$A%,2Bff!tJ%Lf_!uI+DQ1NfLf`Q2E!$7D3a!uD,`!uD%3O!$6A6Mfa!u%$3!u%/Q1vfifh!$3i$O!u#;O!u#%O!u#'N!wP+!tP$cQ2F!tA52Qg01?FQ1PfffQfj!s~$QQ1RQ!$QJ$eO!$QJ/S54f\g01@e!#I]2lfi!#Ir4hQ1LfhQ1]fgO!$5j-fffQ!sI$qQ1Ifk!$5_/kQ1]g01BD!tY3f!tY1O1!#L]&S5!#At$MfPQ10Q55Q2G!#M?+nf!yD$6!$5}$kO!$5}4j!$5}/jQ1]f!$%V$57!sT%S58Q!$5x$1C`S59!s^&l!t$%:!sa+lQ1]Q3tO1S5;O2S5<O2S5!#Qu%!sM1VO2S5>!u3%?g01DGS5@Q5:Q5=!sP20f!#60$MQ1VO1S5AO2S5B!tZ$E0S5CQ5:O1g01ENS5D!#:7,!s^-U!s=&5C!uz%0O2O1i2S1y!sH$S!sN%S5Ef1f1Q3]!#Ap&5FQ5<Q5Bg01F3S5!#WB7L!t80!s19L!sS&!t$$g01FY!s7%g01G<Q1L!ta&4O2i2T1m!s]$Ti2U1n!s1$US5Hflfl!th&lO2Q5;Q5Ag01G`S5IQ11!t_-!#3=$!tW9!uS&Q1]f0O1O2!uo'JQ3tQ1V!sD'VO2O<OBO<O6f0O4S5KQ5?!#xa+gO2S5LO1S5M!#P<&]Q!s7%NO2S5O!#Q+>!#x#%5P!#Cj%Z!#Q+1!#vO%5QO2S5R!#Q2/5S!$#E;!#Pj?!#C8'5T!#pb27f5!sF,f3!s2,O!#pbD!#`FVO!#OA/!$,t:8O6S5U!$2HbJ!#g%,F!#g%/5!$0{D!#dVDV!#d%|HQ!$082!#bpc;!s+$!$,v=qQ1If4!~U%Wf6!#:{$1Q1gf6!$,s,4!s@&Q1Lf6!$4}$5X!#Q&'Kf7O2S5YQ1qf<Q1U!$-J$!#`-N!#_bH!$,_/vf9O2S5ZQ1Uf9Q1Lft!#6\%[O2f\ftfufsf9fvf7fXfefifkO=!#GxLi2V3Hx!#^B$VQ2GQ58Q2YQ!~p'fj!$+i-jO!$+i/hO2S5\O1S5]!#3-,\!#9P$!#]1?!$+O%5!#]1&[!#3'1]!sF&`O2S5a!#3'0bQ3g!#3L%Q!$+T']!#gE'Q3k!se&O2Q5`!#gN,3m!s?$Q!$+%&5aQ1UQ5`!$+|'pQ3q!#cR&5ceQ5c!y_7!s%5!$'z<3xO1S5dO1S5eO2S5fQ!$$%'S5g!s`95dO2S5h!#_U,q!#9A$HE!s-&n!tD$VO2Q2{O3!$$L%!s}+i!s}&!s/,!t745f!$%p2!$%D+{Q45!$&L/S5j!so'!s/=!ut55e!yC%!s|%y!$'13!$H403sO2Q!$,3-!tI&k!t7'k!tR=g!ug4!up/!$'U0!s$;!$'m>4f4Q4<!$'^,49f<!#V5%<O2!$'Q54:f5Q4;!$'G,S5l!#9fB!$$bD!$$5\F!#sEF!#V5%B!#W6&VO2S5m!$#HL!#yNW!#y5%!#vp&!sSBA!#y525n!tcD!#~EC!#}pD!#}CD!#|cE!#{/C!#zZD!w#X!$'6$B!w#H!xq+!$0c$5m!#j|&7O2S5o!}O%!$&E/!#@Q_4GQ3CQ5o!#@F'p!su+!#zU6!#>ii:!s+$D!s+$E!s+$F!s+$Gi2W5__x1!#G]$WQ!#8KF!#z?':!#z?+<O2f;!$?@,5q!#;,%9O2S5r!#?r%7!#zE/7!#Hd$2O!#yQ0:!#u[$!#yQ1f<!$z1$S5s!#zg+!#@I%!#zg+4!sI%tQ1If>f:O2S5u!t{&@!$A`$5vQ1If;Q1gf@!#A;%S5w!tO0?f@!tO08!#AU'8f:!$zM&!t0%@!u2-f:!u|$?!sT+?!v:$Vf@O2!#}U%!s@%!t#%!$|g,?!#lD$@!#BQ'!s0$!vP$>!sv%Uf?Q1L!t?%!#B\P!s+Y!#{va!s+$W!#{|$!#?R$Q1n!s0&S5x!$iM-rO2O1fsfqfxfzfyQ1]fuO1f=fv!#{{%CfPfYfZf\fcfdfffgfmfoO!#{/$!#|%,u!$#,/uQ1]ftO!#|%+!sU$!#{j$I!s+$J!#DXE!#{g%!#DW%!#{m$Q!#{h4nfk!#Xt4jQ57!#Xi+1O2e!|p$L!s+$MO6O7Q1OQ1PfQfjQ5!#|n$IWp,3RIPfmflfkQ!$xR${O2S5yQ!#[a4S!#s0$5zfS!t7&S5{fRfffeQ2TQ4ZfgfRflQ1HfQf!#C]$!$h-%0O2S5|!#Z;'!$Ng&2uO1S5}!#_u-~!z,&!#Yr-o!$hn+lO!#Yo4k!#Yo/k!#Gj'S60!sT%S61Q2YO2Q!#Yj$!#Zc%Q1LfnQ5~O2S62O2S6!#_S%!sE01L!%%v&!tn%6!~N$O2S65Q5@Q56Q63!sX5!#V',XO1S66!sh/7O2S68O2Q5CQ56O1Q!#Yg<!#YB%5FQ62Q68Q!#Y3^5Hfnfn!#XL%nO2Q5~Q67!sybQ5}Q66Q!#Y4M5JQ2uQ1X!#Xt&XO2O!$v%'!s-+!sC&!#cB'B!#Y>,69Q65Q5]Q!#Ll=5_Q5b!#Q]6!#Gn1{Q44!$Jr3!#E}74c!#XS-!#XP23f4!sC-4!#XPf!#W{86O6S6:!#E?MS!$>M&yQ!$Ea/S6;!#?>D!#X1E!#Wg|4S!u{;7O6S6<!#X&-!#@=W!#Wt=qf4!~1+2Q!~S'!#Ws'4!#5_$6!$8l&Lf4!#Wm$6>f!#<b&Kf5O2S6?!#Xc'5O2f9!#<7H!#;S<!#W[,Uf9ftO2Q5Zf]fvf9fwf7fYfjfl!$%uN!#9a%2GQ61Q2YQ!|l%2Zfk!#W:-k!#W:0iO2S6@!$\}-6@!sH%!#W4<!#VK%!#C&$\!#W1-4XO2S6A!uz/Q3g!#V^%!#V|+^!#V|+4WO2!s]$!#Vu-^!#Vu-6AQ1UQ4X!#Vu0_!#>N$6BeQ6B!x`1!s%;!#370!#Si+!#Ty&2|!#Uq16C!s[3!#Ve'48Q44!sP-D!sP&!s/,C!$X$;!#R9~!#R9D!#3u?S!#ee0!#3_G!#P`~!#P`p!#P>C!#Mf,!sj;R!#O#_!$L^%!$TTO!$T]-yO!$TJD6EO2S6F!$/124T!#P/~!#P/8!s+$!#O~H5qQ!#OP'5!#OP/5!#7[+5sQ5tQ5uQ5vQ5wQ1If=!#MI'!#M/%!#MX+=!#M/$>!s7+>!s7$Q6E!#7}'!sS$qQ1TQ1Uf>!s[$!#N_$!#M;~!#M5ma!#M5'!s0%!$#;-sO2O1ftfrfyf{fzQ1]fvO1f=fw!#M2%DfQfZf[f]fefhfnfofpO!#LM$!#M0,v!#M0/v!#Mx%!#M0~!#M0'ofl!#M04kQ60!#M0<Q4[Q4ZflQ5~O3e!s4+1!$sQ+Q1HO!$sR0!$J/$\Q2!#kG=lQ2n!zi'!$:r1!$:ShJ!$D{$6G!$F$06H!}u+6H!$9@P!{X$!%#G%6I!#Mm$!$93&!s:$Jf2!$9%8ftfsfg!$8tNQ4q!#P@,MfQf_!vpL!vm3!$B:`!$Ge%!$B:3!$AeI!~s$0O2Q!$A[3sfi!$A[O!uu~!uu>!yV%!#8J4!s[F!$@?K!vG&6I!#6G'6J!$?e3!vP$h!vPOfKO:g01K0!y`'QfPf^fKO7f0!}U~!#Kb$!vEG!}`,!#=T${O2S6KO3S6L!}k0!}]IS6M!}`+!$Ct&!}U'!t$$N!}U9S6Of0frfZfS!}XP!}E~!}E?!vR'5mO3S6PQ3ZQ!$HQ$!$HF%Y!%bu%!#5D$!#B~+6Q!$LMJLf!#q0%6RQ!%b^$U!ve&!s;$S!%CP24!v]$b!zYP>f:!#fb/fQ2]O!#fc-m!x,$fS!$=Z$!sP-gQ3d!sP0nO2S6!$bw&T!xZ&UfgO2O2f6Q6Tg01LI!sg,hQ5N!sg0oO2S6V!sg&U!sg&WfhO2S6XQ5MQ!$34=5PQ5S!z5'!$N]:4uf1Q4c!#X<E!#nh?wQ!$Wn/6Y!xJ,Y!#EIN!t}-IQ4{!#TB'!v<$1!s5%!v;+3!|A7!s+$6f0fv!#AS+n!#b&$Zfof7O4!xyMO!tp%Jf0O1Q1IfTfgO2Q4\Q6VQ!wEJ6MQ!}z$of\f7!}zO!tJ/!$N',21100!$Lc$f2f!#`I$qQ!#ex0M!#e`4Q1gfU!#XJ%[!#ek+U!#e=&\Q2Y!uFG!#`$>46!#_u@5T!z%K!#R&8!#^|H4j!#v{K!$bGD!$`mD!$`@,!$tOm4g!#TH1!#^r~!#^r1!yU+4nQ1IQ6>f5O2Q!#^M&Q6=!#^Nu8!$S_&uf8O2fvfuf8f\f7fXfifk!#^TNQ3p!#J}6Q6[fU!$LG&1O2S6]!#Ji35{flQ1MO3!sZ%!$Hq%!$Jy'!$H=$Q2GQ!|<`!$l`7!#iJ&2}O3!#iL<!$l>E!#eg9i!yX$!{2Df!|@~!|@e5U!#j\G!$dc'6^!$A;k!$A5@qQ5W!${,$If1!#gc$_Q1If5Q1gf2!#6t%`O2S6aQ4oQ4pQ1qf;Q1Uf6f5!#V|P!#VLB!$@i-Q1gf\!$U&$8O2S6b!|x$Q5[O2ft!|r-U!|t&<!|tS!|R9kQ1V!|R0g!$TM/gQ1LQ3d!#TA,2!|fk!#s+4zQ4a!#s+H!$L?'!#rm-!$vW'!#:T]!zq@5o!#860!$K|F!}\g!#9s@e!$3=/!#;j~!#;jBHQ!}{3!$L:~!$L:+3af6O2Q6_Q6aQ1I!%RA$Q1IQ5Xf7O2Q!$Kj$=Q1Uf7f6!#awV!#aMH!~,,!}t'1LfoQ1LQ6Z!|P1fo!~24`!~4$>!~4ifQ1LQ2]!#_0/g01LcQ5zfS!#TaN!#D]'1!}NB!%I6%1Q4u!#Kea!%`4$!%#H'!|+`!#RC%!#lB'A!s%O4!sVRJ!#loD!s$AS6cO2!#T>%d!#Nb/!u{,!#[t?d!vX0!}6K!xZ'!#|d%0!$UY+!zz$c!#T]%e!#OF&6eQ6`!%#63!#c+0ZfVf[!#N|N!t<$cQ5zO2eO3!#fs~!#fsA!$\8,3DQ!%iX7!sfL!$yr&6KO3!#s`9!%Hp'C!x|5fO2!%Ng,!x9Q0Q4!#XH%1Q1g!#JK%{O2Q!s|$!#h'8ZftfV!#]Qw!wmt6P!#kT1g!we+6g!#kTR6R!#`s&6S!#k@<Q1bf[!#`g~!#`gjJ!#gZ/!#3AIL!#h7Uf!$yN&IQ6N!#h66ZfU!#k`O3gQ5y!$,f0Q6U!$,g+3k!s5$!$,B$1n!s3,!$,w,!s;'Q3n!#YD&p!sR$W!$,l%hO2Q1UQ6h!sb&!s`%g01NAS6i!sN'Q1U!%ds%2S6j!sp$!s7%nQ!&:<${O2S6k!sz&!u|'l!sW$!sz/hS6mQ!sN&Q3i!uK&3kQ!&8U$!sl$n!t@&p!u='g01ONS6oQ!sA'!s_+!tM%X!s_&!%eZ$Q6!s_+!v@$!s<&!sT+Y!$y:%!s;&3hQ3lQ!%fX%!vF+5RQ1UQ5Q!v30Q6i!$2o&!uz/5!%#L$Q5`!ue0Q6m!$2l'!t~'4W!uM-Q6o!$b1%!uG/!$2M%f_!u;-!s:&Q10Q5x!}_'!s%/?Q2og01P4S6q!#J^$g01P`S6r!s1%QI!sM$w!$CU'sQ3|O3!$2l+!#T}%}Q!sX$Q6s!$2~'O3Q!sz'!%e0+!sL+2!sl,3}!$3Z+2pQ40Q3!$FH$!#_<A!#Ah%6!$q9Q!#H}9!%alJP!%aa'Q!%a\+OO3Q3D!#9[/!#BLA!#KiV?Q3ZQ4=!#4?3!#XN9s!#56D!su-!u+^!vZL!%DD&6KO3!ve7SO3Q3J!veO!#XiA!%]u-!#?^K!s[/!#N>`Q!|}2!$Zw'3!#72'f5O2f!#6x/!#6m+!#DW$Uf2!#3S0!sl'Q!%EF${O2!st,6!#m8$!st+!t=%4!$Z9$6tQ6!#~3+!#N]Of0f2f9fbf1f8f7f=f>f\O!%x3$=i2X2!%Qh%Xi2Y2q!s2%Yi2Z2H!%xh$Zi2[2H!%y,$[i2\2H!%yJ$\i2]2H!%yg$]i2^2H!#Fi$^i2_1!%y+$_i2`1q!s1$`i2a2H!#>x$ai2b2H!wL%b!s+$!$0q/OMi2c3SL'!s5$ci2d3CK!%':$d!s+$!%=$21!%<#4e4S!%=%&e!%<$1!sT4!s+$Q!sLCi2f3CS!tU%f!sS=i2g4KEEP!u2$gQ1vf[fZfYQ1LfA!%46:A!#^2$A!#fm&@O6ei2h2_!%?g$hi2i3DA!$bd$i!urEj3DA!%^[$j!uK?2!sS$k3PCW!s3$ki2l2L!{v%li2m2L!|0%mi2n2L!tL%ni2o2L!t'%oi2p2WM!s2$pi2q2MU!s2$qi2r2m'!s2$ri2s4usp!s4%sg01QjfIfHfGfFfEfDfCO7ei2t2H!vw%ti2u2DA!s2$ui2v2S!$<d$vi2w2V!sJ%wi2x3SOK!s3$xi2y3DV!sX%yi2z2N!sL%zi2{2V!v_%{i2|2QV!s2$|i2}2S!#V%$}i2~2PX!s2$~i302C!s{$30i312AB!s2$1i322A!sz$32i333A6!vA$33i342C!s?%4i356nslots!s6$5i363str!s3$6i371!sN%!#3a$Ti382dn!s8$8i391!uZ$39i3:3usp!s3$:i3;2!uM%3;i3<1!s1%<i3=2lo!s2$=o").
Qed.

(** a text with no '%', static or above the stack pointer: the interceptor's own call *)
Lemma pcom_v_txt : forall lo A VA usp (m : mem) (l : list Z), (1 <= length l)%nat -> txt_ok l = true ->
  cstr_at m A (zb8 l) -> (A + Z.of_nat (length l) + 1 <= lo \/ usp <= A) -> A + Z.of_nat (length l) + 1 <= 2^47 ->
  chk_ok m A (Z.of_nat (length l) + 1) -> pctx m ->
  lo <= usp - IVSN_DEPTH -> kHighShadowEnd + 8 <= lo -> usp <= 2^47 -> usp mod 16 = 0 -> 0 <= VA < 2^63 ->
  pcom_ok lo A VA (usp + -IVSN_FRAME) [(usp - IVSNW_DEPTH, usp)] m.
Proof using RIP.
  intros lo A VA usp m l L1 OK CS AB AH CK PX LO HS Q47 Q16 VA0. unfold IVSN_DEPTH, IVSN_FRAME in *.
  apply (pcom_ok_txt RIP lo A VA (usp + -2160) [(usp - IVSNW_DEPTH, usp)] m l);
    first [ exact L1 | exact OK | exact CS | exact AH | exact CK | exact PX
          | (destruct AB; [left | right]; lia)
          | (intros ?x ?Hx; cbn [outside]; split; [destruct AB; lia | exact I])
          | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | lia | (unfold kHighShadowEnd in *; lia) ].
Qed.

(** a text with no '%': the vfprintf interceptor's call *)
Lemma vf_v_txt : forall lo A VA usp D dn (m : mem) (l : list Z), (1 <= length l)%nat -> txt_ok l = true ->
  cstr_at m A (zb8 l) -> (A + Z.of_nat (length l) + 1 <= lo \/ VA <= A) -> usp <= VA ->
  A + Z.of_nat (length l) + 1 <= 2^47 -> 65536 <= A ->
  (D + Z.of_nat dn <= A \/ A + Z.of_nat (length l) + 1 <= D) ->
  chk_ok m A (Z.of_nat (length l) + 1) -> pctx m ->
  dst_apart lo usp D dn -> kHighShadowEnd + 8 <= lo -> 0 <= VA < 2^63 ->
  vf_silent lo A VA usp D dn m.
Proof using RIP.
  intros lo A VA usp D dn m l L1 OK CS AB QV AH A64 DA' CK PX DA HS VA0.
  unfold vf_silent. intros usp' m' MU WM L1' L2 L3 L4.
  pose proof (pc_apart_vsn lo usp D dn DA HS) as PCW.
  assert (AP : forall x, A <= x < A + (Z.of_nat (length (zb8 l)) + 1) -> outside [(lo, usp); (D, D + Z.of_nat dn)] x).
  { intros x Hx. rewrite length_zb8 in Hx. cbn [outside]. split; [destruct AB; lia|]. split; [destruct DA'; lia | exact I]. }
  apply (pcom_ok_txt RIP lo A VA (usp' + -48) [(usp' - IVFW_DEPTH, usp')] m' l);
    first [ exact L1 | exact OK | exact AH
          | (apply (cstr_keep _ m m' A _ MU CS); exact AP)
          | (apply (chk_keep _ m m' _ _ MU CK); first [lia | exact PCW])
          | exact (pctx_keep _ m m' MU WM PX PCW)
          | (destruct AB; [left | right]; lia)
          | (intros ?x ?Hx; cbn [outside]; split; [destruct AB; lia | exact I])
          | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | lia | (unfold kHighShadowEnd in *; lia) ].
Qed.

(** the empty format: the interceptor's own call *)
Lemma pcom_v_empty : forall lo A VA usp (m : mem),
  bytes_at bsegs m A [z8] -> 0 <= A -> (A + 1 <= lo \/ usp <= A) -> A + 1 <= 2^47 -> chk_ok m A 1 -> pctx m ->
  lo <= usp - IVSN_DEPTH -> kHighShadowEnd + 8 <= lo -> usp <= 2^47 -> usp mod 16 = 0 -> 0 <= VA < 2^63 ->
  pcom_ok lo A VA (usp + -IVSN_FRAME) [(usp - IVSNW_DEPTH, usp)] m.
Proof using RIP.
  intros lo A VA usp m BY A0 AB AH CK PX LO HS Q47 Q16 VA0. unfold IVSN_DEPTH, IVSN_FRAME in *.
  apply (pcom_ok_empty RIP lo A VA (usp + -2160) [(usp - IVSNW_DEPTH, usp)] m);
    first [ exact BY | exact A0 | exact AH | exact CK | exact PX
          | (destruct AB; [left | right]; lia)
          | (intros ?x ?Hx; cbn [outside]; split; [destruct AB; lia | exact I])
          | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | lia | (unfold kHighShadowEnd in *; lia) ].
Qed.

(** the empty format: the vfprintf interceptor's call *)
Lemma vf_v_empty : forall lo A VA usp D dn (m : mem),
  bytes_at bsegs m A [z8] -> 0 <= A -> (A + 1 <= lo \/ VA <= A) -> usp <= VA -> A + 1 <= 2^47 ->
  (D + Z.of_nat dn <= A \/ A + 1 <= D) -> chk_ok m A 1 -> pctx m ->
  dst_apart lo usp D dn -> kHighShadowEnd + 8 <= lo -> 0 <= VA < 2^63 ->
  vf_silent lo A VA usp D dn m.
Proof using RIP.
  intros lo A VA usp D dn m BY A0 AB QV AH DA' CK PX DA HS VA0.
  unfold vf_silent. intros usp' m' MU WM L1' L2 L3 L4.
  pose proof (pc_apart_vsn lo usp D dn DA HS) as PCW.
  apply (pcom_ok_empty RIP lo A VA (usp' + -48) [(usp' - IVFW_DEPTH, usp')] m');
    first [ exact A0 | exact AH
          | (apply (bytes_at_agree bsegs m m' _ _ BY); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx;
             cbn [length Z.of_nat Pos.of_succ_nat] in Hx; cbn [outside];
             split; [destruct AB; lia|]; split; [destruct DA'; lia | exact I])
          | (apply (chk_keep _ m m' _ _ MU CK); first [lia | exact PCW])
          | exact (pctx_keep _ m m' MU WM PX PCW)
          | (destruct AB; [left | right]; lia)
          | (intros ?x ?Hx; cbn [outside]; split; [destruct AB; lia | exact I])
          | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | lia | (unfold kHighShadowEnd in *; lia) ].
Qed.

(* ------------------------------------------------------------------------- *)
(* The whole call at each format                                              *)
(* ------------------------------------------------------------------------- *)

(* a side condition over the layout's constants and literal lengths *)
Local Ltac knum := unfold IVSN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, kHighShadowEnd, SHADOW_LO, SHADOW_HI, fmt_ok in *;
  unfold zlength in *; cbn [length] in *; lia.

Lemma txt_ok_of : forall l, Forall (fun c => 0 < c < 256 /\ c <> 37) l -> txt_ok l = true.
Proof.
  intros l F. unfold txt_ok. apply forallb_forall. intros c Hc. rewrite Forall_forall in F.
  destruct (F c Hc) as [[H1 H2] H3].
  rewrite (proj2 (Z.ltb_lt 0 c) H1), (proj2 (Z.ltb_lt c 256) H2), (proj2 (Z.eqb_neq c 37) H3). reflexivity.
Qed.

(** "%d" (t = 100) or "%c" (t = 99) of an int in the first va slot *)

(** "%f" of a promoted double in the first va slot *)

(** "%s" of the C string the first va slot points to, at or above the va area *)

(** a text with no '%' (possibly empty), static or at or above the va area, and no arguments *)

End WithRIP.
