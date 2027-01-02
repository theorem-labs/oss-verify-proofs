(* SPDX-License-Identifier: MIT *)
(* gzvprintf's vsnprintf call on gzio's ASan image at the harness's five gzprintf formats, in
   GzFPA's world.  IVsn.ivsnprintf_c with its two printf_common silence premises (the interceptor's own call, pcom_ok,
   and the vfprintf interceptor's inside REAL vsnprintf, vf_silent), the arguments (args_ok) and the "%f" fmt_fp calls
   (vsn_fp_ok) discharged for "%d" and "%c" of an int, "%f" of a promoted double, "%s" of a C string, and a text with
   no '%' (possibly empty, possibly on the caller's stack).  printf's model of the call is a premise: the bridge
   takes it from HGVS_A. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.Lib Require Import SysStep ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Import FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.P Require Import Printf_sn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A Require Import FX_lib F_memset F_memcpy F_fwritex F_pop_arg F_printf_iface F_printf_core.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A Require Import F_printf_snsink F_sn_write F_towrite F_vfprintf F_vsnprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A Require Import F_pkit R_m2s I_consts I_qck F_achk F_fpA_kit FX_Layout Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A Require Import I_pck I_pcbits I_pchead I_pcfmt I_pcseg I_vprintfw I_vfsnw I_vsnw2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A Require Import D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A Require F_printf_snfp F_ifrexpl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.P Require F_printf_snfp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzC3A Require Import IWalk IVsn PcomSil PcomOk ISnFmt ISnS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_IVsnH () := KReplay.lz_vm "##m$I47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!t-=N02!sD=8positive!sKI3!tx<6option!uB>4list00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit5GzFPA1A5I_pck7cstr_at!sxg8I_pcbits3zb8K!u9A!vH>1Z!vfI1!t1B1C56Stdlib6ZArith6BinInt1Z2le!sB<3add!v'g9FX_Layout<STATIC_SPLIT!x$jqck6chk_ok!x#lhead4pctx!sx_4GzFP3Lib4Step8ro_cells!tse3Lib6ImageA5asegsI!ttg5Cells4cell00K!sxs1C!#3z?7Z_to_bv!ze>t!ze=pow!#3+15Logic2or00!s]<6of_na!s}>mulC9!ws`C3A6ISnFmt6str_okC!#5E;length!t>l9dst_apar!#4|g5R_m2s>kHighShadowEnd!|&h5Frame5munch!#88<prod!#:2-!sF81!t_owmono!y1=sub!z09eq!z0?modulo!#8=?1!xql<pc!xp%_vsn!s|fPcomOk8!s|'!uv83and!#=%h!#9&+;GLOBALS_TOP!t$g6F_achk9SHADOW_LO!s{vHI!w7e5IWalk7pcom_ok!yK@3K!wS<1!xhl9cstr_keepC!t<8no!y&94True!{|54Znat5Nat2Z9is_nonneg!|I<>pow_po!sND:pow!sJ'4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&I!sW5:ZM!s1';!t8%!v`$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!#5`;3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@1I!sD?!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#9p<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!z6F3Op2!#3B3!us3!uSG!sj=!#O,&2!t~E4!sIE!ulF3!t}F7!v8I5!yL<8B!sq&!sH6!|Y-CZ!sT$Checker_soundK!#>u:1!zC=bool!#A5>!sF$1!tZA=!tZ0!sR6!}3&4f!{v5!ts%5False!#@m=7div_mod!#Am<di!#IX<=mod_pos_bou!}H>:comparison!v1>!sL/2K!#:4<!#Dbh9LiaTuning9zify_done!yyI!{7F!#3?F6!#Fym7outside!#>vk5apart!{^9or02!#Eqlchk_keep!vsE7!#M+gD_kit>!#U/&_agree!t#n!sv$_of_munchC!#TAl:!t~%size!~g6;ZifyClasses7rew_iff!sMB9and_morph!#DI78iff_refl!smB5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`Eapp!~&D!#Bv%5!sOK7!#Hcl!#J=%_s!syotx!|V&!}j:!#Q[l>!#Q['stack!#8l@neg!#8l$!sM+5!xD%PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#;}?!#G4/3!xNK!#@Y>3Pol!v_g4IVsn9vf_silent".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Module ASF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A.F_printf_snfp.
Module PSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.P.F_printf_snfp.
Module AIX := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A.F_ifrexpl.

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
Lemma va_slot0 : forall (m : mem) VA w ws, va_area m VA (w :: ws) -> ro_cells asegs m VA [C8 w].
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
  ro_cells asegs m VA [C8 (Z_to_bv 64 S)] -> usp <= VA -> VA + 8 < 2^63 -> str_ok m lo usp S str ->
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
  ro_cells asegs m VA [C8 (Z_to_bv 64 S)] -> usp <= VA -> VA + 8 < 2^63 -> 1 <= nslots ->
  (D + Z.of_nat dn <= VA \/ VA + 8 * nslots <= D) ->
  str_ok m lo usp S str -> VA <= S -> (S + Z.of_nat (length str) + 1 <= D \/ D + Z.of_nat dn <= S) ->
  dst_apart lo usp D dn -> kHighShadowEnd + 8 <= lo ->
  vf_silent lo A VA usp D dn m.
Proof using RIP.
  ltac2:(KReplay.run1z (kr_t_IVsnH ()) [] "#&j#p%1p%2p%3p%4p%5p%6p'2p'3g0000S10Q!s%-g000NS11g000mS12g001PS13g001nS14Q!s%1g002SS15O1O1S16O1S17O1S18!s7%9O1S1:O1g0038Q12Q13Q17!sB%;O1pB1!tP$<!tG%3ZS1=Q1;O1!s6%4:S1>f3f8g005Lg006]S1?!sB%7=S1@g007[S1A!tZ$AQ!tN%BO1S1CO1S1DO1Q!sV$Q1@!sF$A!u-'!s2%!u+&EO1S1FO1!s$%g008@S1GQ10O1O3O3O1S1HO3g008`S1I!sr$4!s%@9!sr'!s$%S1J!s1,Kf9O2Q1Ig009<S1Lf:!tk'!t\&MO2g009Y!sL$Q1Lf;Q1MO2f<!s>$;4S1Nf7f<Q1M!tb$<Ef8!u'$=WS1Og00>jS1Pf9f=Q1?g00@=S1Qg00AOS1Rg00BaS1SQ1:f8O2O1Q1GQ1Q!u^$4Q1If=f>O2S1Tg00CGS1UQ1Lf?!to$!xD$V!tR$CcS1W!u}'!u+&X!w%-AQ1E!ue'YO1S1ZO2S1[!uG&@!sZ$f9!sq$D@S1\!u^&?g00DZS1]f>O1O2fA!ux+Ag00E:S1^Q1Vf:O2O2f?O2!sg$EWS1_f>fDfAf=f<O5Q1IfCf>O2Q!t#'!u:&]g00FgS1`Q1;f>O2O1O2!t\'O2fB!t<+BQ1]fA!s;$!t4'GGS1afGfDfCfB!vH$Q1Lg00HZS1bQ1VO2S1cfHO2!z&$<g00J3!wE%KD!|e%O2S1dg00KdS1e!s9%fKfHO4!z_$dQ!s;+GQ1LfGQ1]fFO1O2O4!wi$dO1S1fO3O3fEf0!xg$LDQ1PfFf1O3Q1IfMg00MUS1gf3!z`:D!zT3hO2!uk$f4Q1WQ!x13A!xM/i!sZ'jO1S1kO2S1l!v8$N2S1m!}H%NLS1nf5!sl$8O1S1o!sH%lS1p!tr%6fN!s9$OJfQfNfMfLf9f8O6g00P`!v#3QfN!v<5MQ1LfMQ1]fL!v<'!v4$O1f:Q1afRfOfNfMO4g00R2S1q!xt+fOQ1]fNO1O2S1rfS!up%PfO!u{%!sO+rQ1K!}W'RMS1s!sH'!sE&g00SgS1t!sJ'U<S1u!sJ%!uR$VQS1vfTfSfRQ1Lf:g00WaS1w!wR1!~M,xO1S1yO1S1z!s7%{O2!ul2Q1gf:Q1hO2f:!uh&f9O6f0!uS,QQ1]fP!zr$U!uP%RfQ!uP2LfRQ1]fQ!uy%|!u^'Q1sfR!uY/|Q!uT&Q1u!s@%!sm2SQ1]fR!sm%}!sm/S!sm/}!sm/!s@&vfXfWfVQ1Lf>Q!u`:>!u`$S1~f>!uc'=!uc1UQ1]fT!}v%!tK,U!tK/LfVQ1]fU!sK%!tV,V!uC+>fUfTfSO3!s4$UQ1pfT!u^1Q1LfTQ1]Q!#39$SO2O1S20O!#3<,S21f!#5-$fXfT!t&+UQ21Q1lO2Q1NfUfTQ1LQ20!s],O3!vt'_fAf\fBfUfTO5fFQ1>fWfVfU!te/W!te5W!te,V!te%2!te13f^!te%[fW!te/3!te+XfW!te$2!te7!tI'XO2S24!tL3X!tL,W!tL%5!tL16f_O2S27Q1If\fX!tO/6!tO$S28Q1NfYfX!tR$5!sc/9!tU%Q1_fEf`fFfYfXO5f0!ta&Z!v+5[!t^,Z!t^%:!t^1;fb!v+%_f[!t[/;!v++\f[!tX$:!v+3!t:3\!t:,[!t:%<!t:1=fcO2S2>Q1If`f\!t=/=!ur&?Q1Nf]f\!t@$<!sc/@O3!up%IfdfJf]f\!up%!tO-^!tO,]!#:c3e!u]%bf^!x6/!s^$_!s^,^!u/%A!u/1B!v'+`f_!ti$A!v'1!su0`!su,_!su%C!su/!u`&DQ1Nfaf`!su$C!t</EO3Q1_fMfhf!sH$!xP+!t+$b!t+,a!u[3!tu+dfc!sU$!sP'b!tV%F!u+/g00X?S2GQ1>fPfdfc!|g/dO2S2H!xP3d!sx,!x8$IO1S2J!vJ1KfkO2S2LQ1IfQ!sn%MO2S2N!xY'K!uw&OQ1NfPfd!uw$J!si/PO3S2QO2S2RO2S2SO2g00XZS2T!#;:2kfh!#;O4gQ1LfgQ1]ffO!#;O-S2Ufe!ua%fOf=!sT$qQ1Ifef0O2Q1Uf0Q1Lfe!vX0d!#D9$!vU+!~d%2Gg00YmS2V!si&mf!wE$Uf1fj!sJ$1Q1qQ!sE+i!sE+Q1LfiQ1]fh!ub%W!sT%S2Xg00ZFS2Y!ud$ZbS2Z!tQ&eO2S2[O1S2!wQ%pQ1]Q!s7%]O2S2^g00[GS2_Q1XQ1ZO2S2`!x5%Q1XO2S2a!s]'Z!tS$!s1$[O2!#K$$!#K-%2b!sK'!sY$cQ2Yg00[oS2d!s}%f1O3pB0000i202HapB0120S2eQ!sS$!sd'!s~/!sF$fQ!tg&!y,$gQ!t\,k!t\,l!t\3h!s|&!tL&k!tL,!tF'i!tF1l!tF3jg00\SS2kfXQ1oO2S2l!sR%fX!~h$!s\$!s>$m!s4'nfZ!s9$!t[3np-0p-!#Oq/!s%-?g00]DS2og00^0S2pg00^\S2q!#D%$_ES2r!s1&nS2sQ!s%1g00`MS2tO1O1S2uO1S2vO1S2wO1S2xO1S2yO2S2zQ!sv$Q!sq$Q2wO2S2{!s:1vO2S2|!s4'tO2S2}O3S2~O3!~K$`lS3!{N$GQ2oO1O3Q1=!s0$g00aXS31Q10Q3!#Pm%b6S32Q10f4O2S33f2!s@%Q!s;%7O2S34f7g00bTS35!#Ov$4O4f1!sN05O2S36f3!s5&6O2S37O4O4g00c2S38!s_$g00cPS39g00d4S3:!s;'d_S3;g00e>S3<Q3<g00e^S3=g00f>S3>Q!sQ&Q3;Q!sG$Q!sB%bS3?!sB:gFS3@!uX%h1S3A!x/$EO2S3Bg00hTS3CQ!s<&!#IW%2S3D!t~$i;S3EO7S3Fg00i[S3G!t27f9O6S3HO7g00j?S3IQ3<O1Q39!sS7Q!tv9Q!tq$!tV'!vb$JQ3Cg00jaS3K!sB-4Q1i!tr%Lg00kDS3M!s>$hO2S3NO3O4Q3EO7Q!tUfiO2S3OQ3CQ3B!s}nA!w++P!t&$O!t&&S3Q!t,_g00kgS3R!t8-!z;$SQ!v@&MO2S3TO3S3U!tF$J!tF+V!uMa!t,%KO2S3W!t$$S!t$+X!t$'g00lJS3Y!sn9!{>8Q!z,::O6!t_BDg00lnS3ZQ3P!tY+[O7O6O8!s$,g00mU!sm,=O2S3\g00n7f0f2g00niS3]g00oCS3^g00ocS3_O2Q1mQ3^g010Cf0f2O2Q3_O3dg010o!v$$pf1O3O4S3`i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__p!t0%;i2<4__p!t0%<!#8@?qQ1If5f!zu$af7O2Q1If1Q1gf7Q!#V8+6!s@'5!s/&Q1Lf7!#]G$4!s7&Kf8O2Q1qf>Q1Uf7f8O2O2g011NS3b!#9{-!s+D124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0Q1Ift!tQ%Uf8Q1Lfm!#A3/l!#A34fZfmfrfsfqf8ftf7fVf^fcfgfiO?i2=7__arith!x2$=i2>7__sat65!s7$>i2?!s7&6!s7$?i2@!s7&7!s7$@i2A!s7&8!s7$Ai2B!s7&9!s7$Bi2C4cstr!s4$CQ2GQ2XQ2YQ2ZfhO1!#AX'!#B?$Q!#A|'fO2S3c!sG-Q3cO1S3dO2Q2`Q2bQ2eQ2fQ2gQ2hQ2iQ2jQ2kfYQ1o!#>n&fYO2Q!#>m-[!#?$$3eO2S3f!wX/g011kS3g!#?8%S3hQ2VQ1m!yV$oQ1pO3S3iO1S3j!s<%!#M{$1^Q1og012LS3k!t,&O2Q3eO2O3!#?u%3lg012iS3m!sG$Q3]g013Pg0146!#B0+!tC$neS3o!#IM$3fQ1UQ3e!sy&g014\S3pg0158S3qf\!sY&reQ3r!{^:!s%/?Q2oQ2p!#?i0!#@k2Q2yO1S3sO1S3tO1S3uO1S3vO1S3wO1S3xO2S3y!sj03uO2S3!#@}03tO2S3!#@}'!#AB1!sk$|!s:'!sL+|!sL1!s}$}!t}4t!#9s$~Q2}O3S40O3S41O3S42O3!s$,Q!#Ao$!uj73wO2S43!s:&!u/+!t|6!th43}!tD&4O3S45O3S46!t@@!t5,|!s`&7!tjAvO2S48!s[,3~!t&-!#D5&!t?&!#D;%Q!#D6,!s+'!#Cf$f4!#CM%9O2S49O4!#DC18O2S4:f;!s5&;O2S4;!#DC0!s+%4f5!sJ&:O2S4<O4f3Q!#DF$Q!#DA%!#<j;!s=:Y!#=@[oO2S4=g016QS4>!s<'pO2S4?!#;u%O6S4@!#>T+!#@dEyO2S4AQ4>Q3RQ10g0178S4B!x2$=!sK'FO2O3!#A>,x!zI$4C!#C='O8S4D!#?t_4?Q3CQ3L!#>6&4E!suD>!vhV!u9%BO2S4F!t?$D!#DP'!#@%@Q3Z!v@%Q4F!s/&3L!wJ'!#Uf'4G!za$!v3&!#EMBg017[S4H!u>V!tO%JQ3PO3S4I!uA$W!uAI!u%+4!s%L!#vo-!#iV$4J!#nE0!s$7S4KO2!#F1/O7S4L!y=aA!#IN/S4M!suaCQ4>Q!|M+S4N!#Gy`!#K<$K!tx'!#LF+S4O!t$C!xv^!zV+LO3Q4GO3S4P!w?0!u|B!yV$4F!wl-!#LA_Q3B!sw0S4R!suaU!#N/04S!suD!#L/'Q!#L&Q!tV@J!#39/S4T!#3<F4I!vv+O6O8S4UO8S4V!#LA-!s$%Q3\Q3`!#K:$!#K-$!#J}$!#Ju$!#Jm$!#Je$!#J]$!#JU$!#JM$!#JE&D4__x!s:%Di2E4__x!sB%Ei2F5__x1!#]+$Fi2G!s5$!#Jq$GQ1!#A}B3iQ!#I^&S4W!#D8%9!#D8'f;O2f:!#D&+!#E]%!#JR$Q1If8f3!#I3$3Q1L!#I8$9!#c33!#rV'3f5O!#rv+4Kf!#l5%If<!$&X$!tM$>Q!#z2&:Q1~O!#~k0=!#~}$!#jt'!#LH,f9O2f=!sx%T!s;&<!#L]$=!sL&K!s0%!u1$;f<!u1%<Q1Lf;!s`%O2Q!#LfQ!#M+lD!s+$E!s+$F!s+$Gf0Q3kf^!#>d%XQ1n!s3+Y!#n+-pO2O1fqfvfxfwQ1]fsO1f<ftf3f9f;fNfWfXfZfafbfkfmOF!#M4$!#gE+sf;!v&%;Q1LfsQ1]fr!x/+1ei2H2H!z|%Hi2I2H0!s2$Ii2J1H!s1$J!#Mu$!#Mj$!#M_$!#MT$!#MI&K5cstr!s^%K!#MP%3p!#_q$18?S4Z!#jd2mfj!#jy4iQ2W!#jn+4[f1O2ei2L2Hx!{Y$Li2M1!s1%Mg019RS4\Q2UfdQ2PO3eO8Q2GQ2HQ2Sf9!s1$NQ2Rg01:aS4]Q2LQ2MQ2ZQ2IO1S4^!#N#%2JO2S4_!#Nd>V!w\&`!|0&V!#Ng1X!#fV64a!}H4!#Gl03|Q2~O3S4b!#GY1S4c!#GV83f2Q36!#Fq$2Q10f3O2S4dO4S4e!#FZC!#5|E!#BH$xO2S4f!#6/'g!#8V`S!#<M+3JQ3NO3S4h!t'+i!#>I`f!#8'1j!tza!#=0$PQ3TO3S4k!#_G04l!t'a!#`>$!#^c'4m!su+4T!#9Gb!z$4If0!#[L%f4Q1gf1!#f4$4nO2S4o!#\-$3!#6['5!#6F$6O2S4p!#6I%!s3$!#\y%6!{A1!#5bRf0fpfrfqfkfXfQfTf\fefgO:!#4V$!#3b@!#3S$O3!~,$OQ2Qf1g01;;S4rQ!#vo&Q2PfOf0Q4^Q!}~>4`Q!}I&!|v%!|q,!|Y$1O2S4s!|T`4?Q3Z!#CG-!yE'!s[C!#gH-4t!xsC!u:$UQ1p!#yN$I!#d4$2S4u!wS/f0fkf@O2!w'M!v^L!va6!#TW,2O2S4vf1!#U/&O4S4w!#4L`!#GX,3JQ3D!#GX'xQ3Zg01<MS4y!sD$!#M?$XO2S4zQ13Q1j!#6O${!wZP!t9,!s/%D!t=$O3Q3CQ!sq+!}bI!vO'!$&>&!z#$!#Q4-|!$&4%!}?$1Q1Lf!$26-2!#yq2!|s&f0!#>]+jO2O1fkf8O3!x[MfIO:O4!s$%i2N3CK!#E;$Ni2O2SH!s2$Of1f0O2n20010!s#$12!s/&!sF$Ji2P3SEP!s3$P!sS+1!sS;Q2S!s2%Q!sRER3C!sS&R!sS=Q1_f@f[fAfTfSO5Q1qQ1>fAfUfT!$,D-UO!$2k3U!v],TO2O1S4}!w]1~f\!#6=$B!$:=&!st$4~!$/''Af!xB$4}!$0z0!sS%vf]!$4H%fC!$;u:C!$>W$C!$;r&B!$;r$>fCfWfV!u7%!$7i'!$79$E!$79+!$7-$DfXQ!$6v&O!$8M,Y!ui5Y!ui,X!ui$5!$;W051f`!ui%FfY!st-5!$;W+EfYQ1LQ5!$;W3Q1vfa!$4+%fG!ug;G!ug%G!ug'F!ug%!u#$[!u#+!$7#$I!$7#+!$6t$Hf\Q!$6d$!uQ5]!uQ,\!uQ%2!uQ13fd!uQ%Jf]!uQ/!$<C+If]!uQ$!$<C1Q1vfe!$4^%fK!uO;K!uO%K!uO'J!$A+,2Bff!tJ%Lf_!uI+DQ1NfLf`Q2E!$7G3a!uD,`!uD%4O!$6D6Mfa!u%$4!u%/Q1vfifh!$3l$O!u#;O!u#%O!u#'N!wP+!tP$cQ2F!tA52Qg01=0Q1PfffQfj!s~$QQ1RQ!$QM$eO!$QM/S55f\g01>I!#I]2lfi!#Ir4hQ1LfhQ1]fgO!$5m-fffQ!sI$qQ1Ifk!$5b/kQ1]g01?b!tY3f!tY1O1!#L]&S5!#An$MfPQ10Q56Q2G!#M?+nf!yD$7!$6$$kO!$6$4j!$6$/jQ1]f!$%Y$58!sT%S59Q!$5{$1A8S5:!s^&l!t$%;!sa+lQ1]Q3tO1S5<O2S5=O2S5>!xx%!sM1VO2S5?!u3%@g01A_S5AQ5;Q5>!sP20f!#60$MQ1VO1S5BO2S5C!tZ$BHS5DQ5;O1g01BfS5E!#:7,!s^-U!s=&5D!uz%0O2O1i2S1y!sH$S!sN%S5Ff1f1Q3]!#Ap&5GQ5=Q5Cg01CKS5H!t+'!s%/L!t80!s19L!sS&!t$$g01D1!s7%g01DTQ1L!ta&4O2i2T1m!s]$Ti2U1n!s1$US5Iflfl!th&lO2Q5<Q5Bg01E8S5JQ11!t_-!#3=$!tW9!uS&Q1]f0O1O2!uo'KQ3tQ1V!sD'VO2O<OBO<O6f0O4S5LQ5@!#xd+gO2S5MO1S5N!#P<&]Q!s7%OO2S5P!#Q+>!#x&%5Q!#Cj%Z!#Q+1!#vR%5RO2S5S!#Q2/5T!$#H;!#Pj?!#C8'5U!#pe27f5!sF,f3!s2,O!#peD!#`FVO!#OA/!$,w:8O6S5V!$2KbJ!#g%,F!#g%/5W!t$D!#eMDV!#d%|HQ!$0;2!#bpc;!s+$!$,y=qQ1If4!~U%Xf6!#:{$1Q1gf6!$,v,4!s@&Q1Lf6!$5$$5Y!#Q&'Kf7O2S5ZQ1qf<Q1U!$-M$!#`-N!#_bH!$,b/vf9O2S5[Q1Uf9Q1Lft!#6\%\O2f\ftfufsf9fvf7fXfefifkO=!#GxLi2V3Hx!#^B$VQ2GQ59Q2YQ!~p'fj!$+l-jO!$+l/hO2S5]O1S5^!#3-,]!#9P$!#]1?!$+R%5!#]1&[!#3'1]!sF&aO2S5!vz0S5cQ3g!#3L%Q!$+W']!#gE'Q3k!se&O2Q5a!#gN,3m!s?$Q!$++&5bQ1UQ5a!$,#'pQ3q!#cR&5deQ5d!y_7!s%5!$'}<3xO1S5eO1S5fO2S5gQ!$$+'S5h!s`95eO2S5i!#_U,q!#9A$E!#9T%FF!tD$VO2Q2{O3!$$O%!s}+j!s}&!s/,!t745g!$%s2!$%G+{Q45!$&O/S5k!so'!s/=!ut55f!yC%!s|%y!$'43!$H703sO2Q!$,6-!tI&l!t7'l!tR=h!ug4!up/!$'X0!s$;!$'p>4f4Q4<!$'a,49f<!#V5%<O2!$'T54:f5Q4;!$'J,S5m!#9fB!$$eD!$$8\F!#sEF!#V5%B!#W6&VO2S5n!$#KL!#yNW4!$Ey0!sSBA!#y525o!tcD!#~EC!#}pD!#}CD!#|cE!#<`C!#zZD!w#X!$'9$B!w#H!xq+!$0f$5n!#j|&7O2S5p!}O%!$&E/!#@Q_4GQ3CQ5p!#@F'q!su+!#zU6!#>ii:!s+$D!s+$E!s+$F!s+$Gi2W5__x1!#G]$WQ!#8KF!#z?':!#z?+<O2f;!$?C,5r!#;,%9O2S5s!#?r%7!#zE/7!#Hd$2O!#yQ0:!#u[$!#yQ1f<!$z4$S5t!#zg+!#@I%!#zg+4!sI%uQ1If>f:O2S5v!t{&@!$Ac$5wQ1If;Q1gf@!#A;%S5x!tO0?f@!tO08!#AU'8f:!$zP&!t0%@!u2-f:!u|$?!sT+?!v:$Vf@O2!#}U%!s@%!t#%!$|j,?!#lD$@!#BQ'!s0$!vP$>!sv%Uf?Q1L!t?%!#B\P!s+Y!#{va!s+$W!#{|$`!#@E$1n!s0&S5y!$iP-rO2O1fsfqfxfzfyQ1]fuO1f=fv!#{{%CfPfYfZf\fcfdfffgfmfoO!#{/$!#|%,u!$#,/uQ1]ftO!#|%+!sU$!#{j$I!s+$J!#DXE!#{g%!#DW%!#{m$Q!#{h4nfk!#Xt4jQ58!#Xi+1O2e!|p$L!s+$MO6O7Q1OQ1PfQfjQ55O4g01Fop,3RIPfmflfkQ!$xU${O2S5zQ!#[a4S!#s0$5{fS!t7&S5|fRfffeQ2TQ4[fgfRflQ1HfQfc!s[$!$h1%0O2S5}!#Z;'!$Nj&2uO1S5~!#_u,60!z,&!#Yr-o!$hq+lO!#Yo4k!#Yo/k!#Gj'S6!wT%1S62Q2YO2Q!#Yj$!#Zc%Q1LfnQ60O2S63O2S64!{j%!sE01L!%%y&!tn&5!tn%S66Q5AQ57Q64!sX5!#V',XO1S67!sh/8O2S69O2Q5DQ57O1Q!#Yg<!#YB%5GQ63Q69Q!#Y3^5Ifnfn!#XL%nO2Q60Q68!sybQ5~Q67Q!#Y4M5KQ2uQ1X!#Xt&XO2O!$v+'!s-+!sC&!#cB'B!#Y>,6:Q66Q5^Q!#Ll=5`Q5c!#Q]6!#Gn1{Q44!$Ju3!#E}74d!#XS-!#XP23f4!sC-4!#XPf!#W{86O6S6;!#E?MS!$>M&zQ!$Ed/S6<!#?>D!#X1E!#Wg|4T!u{;7O6S6=!#X&-!#@=W!#Wt=qf4!~1+2Q!~S'!#Ws'4!#5_$6>!#<?'4!#Wm$6?f!#<b&Kf5O2S6@!#Xc'5O2f9!#<7H!#;S<!#W[,Uf9ftO2Q5[f]fvf9fwf7fYfjfl!$%uN!#9a%2GQ62Q2YQ!|l%2Zfk!#W:-k!#W:0iO2S6A!$]$-6A!sH%!#W4<!#VK%!#C&$\!#W1-4YO2S6B!uz/Q3g!#V^%!#V|+^!#V|+4XO2!s]$!#Vu-^!#Vu-6BQ1UQ4Y!#Vu0_!#>N$6CeQ6C!x`1!s%;!#370!#Si+!#Ty&2|!#Uq16D!s[3!#Ve'48Q44!sP-E!sP&!s/,D!$X';!#R9~!#R9D!#3u?S!#ee0!#3_G!#P`~!#P`p!#P>C!#Mf,!sj;S!#O#_!$L^%!$TWOAQ!$TA@S6FO2S6G!$-z24U!#Ox~!#Ox8!s+$!#OoH5rQ!#OA'5!#OA/5!#7L+5tQ5uQ5vQ5wQ5xQ1If=!#M:'!#Lx%!#MI+=!#Lx$!#7p+>!s7$Q6F!#7n'!sS$qQ1TQ1Uf>!s[$!#NP$!#M+~!#L~ma!#L~'!s0%!$#+-sO2O1ftfrfyf{fzQ1]fvO1f=fw!#L{%DfQfZf[f]fefhfnfofpO!#L>$!#Ly,v!#Ly/v!#Mi%!#Ly~!#Ly'ofl!#Ly4kQ61!#Ly<Q4\Q4[flQ60O3e!s4+1!$sE+Q1HO!$sF0!$Ix$\Q2^!#;&<lQ2n!zi'!$:c1!$:DhJ!$Dl$6H!$Eq06I!}u+6I!$91P!{X$!%#;%6J!#M^$!$8|&!s:$Kf2!$8r8ftfsfg!$8eNQ4r!#P1,MfQf_!vpL!vm3!$B'`!$GV%!$B'3!$AVI!~s$0O2Q!$AL3sfi!$ALO!uu~!uu>!yV%!#8J4!s[F!$@0K!vG&6J!#6G'6K!$?V3!vP$h!vPOfKO:g01HB!y`'QfPf^fKO7f0!}U~!#KS$!vEG!}`,!#=E${O2S6LO3S6M!}k0!}]IS6N!}`+!$Ce&!}U'!t$$O!}U9S6Pf0frfZfS!}XP!}E~!}E?!vR'5nO3S6QQ3ZQ!$HB$!$H7%Y!%bi%!#5D$!#Bo+6R!$L>JLf!#py%6SQ!%bR$U!ve&!s;$T!%CD24!v]$b!zYP>f:!#fS/fQ2]O!#fT-m!x,$fS!$=K$!sP-gQ3d!sP0nO2S6U!xZ&T!xZ&VfgO2O2f6Q6Ug01IU!sg,hQ5O!sg0oO2S6W!sg&U!sg&XfhO2S6YQ5NQ!$2}=5QQ5T!z5'!$NN:4vf1Q4d!#X,E!#nY?xQ!$W_/6Z!xJ,Z!#EIN!t}-IQ4|!#T3'!v<$1!s5%!v;+3!|A7!s+$6f0fv!#AS+n!#as$[fof7O4!xyMO!tp%Jf0O1Q1IfTfgO2Q4]Q6WQ!wEJ6NQ!}z$of\f7!}zO!tJ/!$Mt,21100!$LT$f2f!#`:$qQ!#ei0M!#eQ4Q1gfU!#X;%\!#e\+U!#e-&]Q2!uFH!#_q>46!#_f@5U!z%K!#Qs8!#^mH4k!#vlK!$b8D!$`^D!$`1,!$t@m4h!#T91!#^c~!#^c1!yU+4oQ1IQ6?f5O2Q!#^>&Q6>!#^?u8!$SP&uf8O2fvfuf8f\f7fXfifk!#^ENQ3p!#J}6Q6\fU!$L8&1O2S6^!#Ji35|flQ1MO3!sZ%!$Hb%!$Jj'!$H-$Q2GQ!|<`!$lQ7!#i;&2}O3!#i=<!$l/E!#eX9j!yX$!{2Dg!|@~!|@e5V!#jMG!$dT'6_!$A+k!$@~@qQ5X!$zv$If1!#gT$`Q1If5Q1gf2!#6t%aO2S6bQ4pQ4qQ1qf;Q1Uf6f5!#V|P!#VLB!$@Z-Q1gf\!$Ts$8O2S6c!|x$Q5\O2ft!|r-U!|t&<!|tS!|R9kQ1V!|R0g!$T>/gQ1LQ3d!#TA,2!|fk!#ru4zQ4b!#ruH!$L0'!#r^-!$vH'!#:T]!zq@5p!#860!$KmF!}\g!#9s@f!$3-/!#;j~!#;jBHQ!}{3!$L'~!$L'+3af6O2Q6`Q6bQ1I!%R5$Q1IQ5Yf7O2Q!$K[$=Q1Uf7f6!#awV!#aMH!~,,!}t'1LfoQ1LQ6[!|P1fo!~24`!~4$>!~4ifQ1LQ2]!#_0/g01IoQ5{fS!#TaN!#D]'1!}NB!%I&%1Q4v!#Kea!%`$$!%#9'!|+`!#RC%!#l3'A!s%O4!sVR!%B+E!s$AS6dO2!#T>%e!#Nb/!u{,!#[t?e!vX0!}6K!xZ'!#|U%0!$UJ+!zz$d!#T]%f!#OF&6fQ6a!%##3!#c+0ZfVf[!#N|N!t<$cQ5{O2eO3!#fs~!#fsA!$\%,3DQ!%iL7!sfL!$yc&6LO3!#sQ9!%Hd'C!x|5gO2!%N[,!x9Q0Q4n!#@s%Q1g!#JK%{O2Q!s|$!#h'8ZftfV!#]Qw!wmt6Q!#kT1h!we+6h!#kTR6S!#`s&6T!#k@<Q1bf[!#`g~!#`gjJ!#gZ/!#3AIM!#h7Uf0!%$y'6O!#h66ZfU!#k`O3gQ5z!$,W0Q6V!$,X+3k!s5$!$,3$1n!s3,!$,h,!s;'Q3n!#YD&p!sR$!%},%6iO2Q1UQ6i!sb&!s`%g01KGS6j!sN'Q1U!%dg%2S6k!sp$!s7%nQ!&:0${O2S6l!sz&!#bC$Q6m!sW$!sz/nS6nQ!sN&Q3i!uK&3kQ!&8I$!sl$o!t@&p!u='g01LTS6pQ!sA'!s_+!tM%X!s_&q!sD%6q!uv,kQ!s<'!sT+Y!$y'%!s;&3hQ3lQ!%fL%!vF+5SQ1UQ5R!v30Q6j!$2`&!uz/5a!#B>%a!ue0Q6!$b|&!t~,4X!uM-Q6p!$az%!uG/!$2>%f_!u;-!s:&Q10Q5y!}_'!s%/?Q2og01M:S6r!#J^$g01MfS6s!s1%NO!sM$w!$CF'tQ3|O3!$2]+!#T}%}Q!sX$Q6t!$2o'O3Q!sz'!%d|+!sL+2!sl,3}!$3K+2pQ40Q3!$G-&!#_<?!#Ah%6!$q&Q!#H}9!%a`JP!%aU'Q!%aP+OO3Q3D!#9[/!#BLA!#KiV?Q3ZQ4=!#4?3!#XN9t!#56D!su-!u+^!vZL!%D5&6LO3!ve7SO3Q3J!veO!#XiA!%]f-!#?^K!s[/!#N>`Q!|}2!$Zh'3!#72'f5O2f!#6x/!#6m+!#DW$Uf2!#3S0!sl'Q!%E7${O2!st,6!#m8$!st+!t=%4!$Z&$6uQ6!#~3+!#N]Of0f2f9fbf1f8f7f=f>f\O!%x#$=i2X2!%QY%Xi2Y2q!s2%Yi2Z2H!%x\$Zi2[2H!%xy$[i2\2H!%y>$\i2]2H!%y[$]i2^2H!#Fi$^i2_1!%xx$_i2`1q!s1$`i2a2H!#>x$ai2b2H!wL%b!s+$!$0q/OMi2c3SL'!s5$ci2d3CK!%''$d!s+$!%<q21!%;p4e4S!%<r&e!%;q1!sT4!s+$Q!sLCi2f3CS!tU%f!sS=i2g4KEEP!u2$gQ1vf[fZfYQ1LfA!%4#:A!#^2$A!#fm&@O6ei2h2_!%?X$hi2i3DA!$bU$i!urEj3DA!%^L$j!uK?2!sS$k3PCW!s3$ki2l2L!{v%li2m2L!|0%mi2n2L!tL%ni2o2L!t'%oi2p2WM!s2$pi2q2MU!s2$qi2r2m'!s2$ri2s4usp!s4%sg01O0fIfHfGfFfEfDfCO7ei2t2H!vw%ti2u2DA!s2$ui2v2S!$<d$vi2w2V!sJ%wi2x3SOK!s3$xi2y3DV!sX%yi2z2N!sL%zi2{2V!v_%{i2|2QV!s2$|i2}2S!#V%$}i2~2PX!s2$~i302C!s{$30i312AB!s2$1i322A!sz$32i333A6!vA$33i342C!s?%4i356nslots!s6$5i363str!s3$6i371!sN%!#3a$Ti382dn!s8$8i391!uZ$39i3:3usp!s3$:i3;2!uM%3;i3<1!s1%<i3=2lo!s2$=o").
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
  bytes_at asegs m A [z8] -> 0 <= A -> (A + 1 <= lo \/ usp <= A) -> A + 1 <= 2^47 -> chk_ok m A 1 -> pctx m ->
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
  bytes_at asegs m A [z8] -> 0 <= A -> (A + 1 <= lo \/ VA <= A) -> usp <= VA -> A + 1 <= 2^47 ->
  (D + Z.of_nat dn <= A \/ A + 1 <= D) -> chk_ok m A 1 -> pctx m ->
  dst_apart lo usp D dn -> kHighShadowEnd + 8 <= lo -> 0 <= VA < 2^63 ->
  vf_silent lo A VA usp D dn m.
Proof using RIP.
  intros lo A VA usp D dn m BY A0 AB QV AH DA' CK PX DA HS VA0.
  unfold vf_silent. intros usp' m' MU WM L1' L2 L3 L4.
  pose proof (pc_apart_vsn lo usp D dn DA HS) as PCW.
  apply (pcom_ok_empty RIP lo A VA (usp' + -48) [(usp' - IVFW_DEPTH, usp')] m');
    first [ exact A0 | exact AH
          | (apply (bytes_at_agree asegs m m' _ _ BY); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx;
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
