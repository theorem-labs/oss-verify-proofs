(* SPDX-License-Identifier: MIT *)
(* gz_open's snprintf(q, n, "%s", s) through the ASan interceptor, text kept, in GzFPA's world:
   printf's model of "%s" (the text is the string), the string as printf_core's argument, and isnp_s, ISn.isnprintf_c
   at that format from the string's facts at the entry memory. *)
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A Require Import I_pck I_pcbits I_pchead I_pcfmt I_vprintfw I_vfsnw I_vsnw2 I_snpw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzC3A Require Import IWalk IVsn PcomOk ISnWalk ISn ISnFmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ISnS () := KReplay.lz_vm "#$3ZI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit5GzFPA3Lib5Fcsr05fcsr000I!tG+4Init9Datatypes6option!sH/!vM4Z!sf>3nat!sE>4list00C!uI^4GzFP3Lib4Step8rw_cellsC!vDh6ImageA5asegsK!u<A2I!u<g5Cells4cell00K!sxs5!u:B1!wPh3Mem8bytes_at!wOe1A6FX_lib2zb!}l>Z!}G?1Z!uRa!tX,_achk4chkrC56Stdlib6ZArith6BinInt1Z2le!sB<3add!tWg9FX_Layout<STATIC_SPLITC9!t%`C3A4ISnS4sarg!}l25Logic2or!}ff4Spec6Prelim7zlength!vQ<6of_natC!t]2Peano2l!s>3!#4j,!s~B3sub!uZ83and00!xM>t!sz=pow!|Rh5Frame3stk!xAe3ISn9ISN_DEPTH!z<q;GLOBALS_TOP!yG9eq!vj>6modulo!tbq9ssp!#8Td!#4}/7mem_inv!twg>F_printf_iface4frm0!xSe6ISnFmt9dst_apar!#6wg5R_m2s>kHighShadowEnd!#6Fnictx!svn7rod_chk!yfi_fpA_kit:!s|&_fp!t#q8frx!zg$!s}g:I_v!yn%w7pf!#A;i1A7I_vsnw28vsn!s{l!wu&9SHADOW_LO!s{vHI!~\h4Exec3evt!#7-h:isn_c_post!tmh6MState2MS!#9mnmkRC!#MY?7Z_to_b!#5fe!#KS+3fcvK!#KOB2!wM_6Common8PropExec7seg_rom!#Ali;sarg_str_ok!#7wk6!sv&!#4#fI_memcpyw6i!~%l!s{%setw9!s{%_ms!#4}istrnlen!t#+sn!#:rl9m2s!#P8j1A8I_pchead4p!#:oa!#R,2o!ts%!#Ops1!sxt4K!#Gr;!#N9hI_pcrr6p!w|%!#Vp;app!xAlbits3zb8!u6h!#Aw$2z8C!vG8notC4!#GM%5Lists4List2In!#G~75False00!ss87f_equal!#7k@;bv_unsigned!sm86eq_ind!tN84True!#_,-!sB41!sz89!u-$_i!#Dvh5I_pck7cstr!#Vjk_achk;chkr_chk!#6zi5I_qck6!sw%!vo,!xW%7ListDef6Forall!#MF=3o!{DhP9P!#KH$sn>!#T,%_nonneg!wz88!xv%_rK!#OH:!xZ-!uI13map!{=7:!tD&map!#B7h;isn!#Mm%c!#dQd4Spec;!vC%Model4parg!#_x`!t$@1K!y&B2!vd+9micromega;ZifyClasses7rew_iff!sMB5mkrel!yv34Znat5Nat2Z6inj_!#X04!sH-9is!yC'!ze;>pow_po!sND:pow!z7+!u-49SatDivModCZ_mod!sP&!s,&I!sW5:ZM!uj,!t8$!wi$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eK!#6j4!#ew,uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#:73!sF31!t@A=!t@0C!y7<4f!wz?:comparison!t_>!sL/2!~eC1!#OMm5munch!vg=prod!vg?!sF$1!#MSoarg_ok!}e@2!}GF8!{BE3!sIE2!tV@!sgF4!v:j7model_!#Kqg!#b\16SN_CAP!t$v;fpcall_stmt!t,v7SINK!#Oyi!t%28TOPO!t&{OUTFP!t&h!#?038fp_ca!#R1i;F_v!#B0&9vsn_fp_ok!#?DA;!#?k%_rev!#92H5!~+F5!|xE7K!#7u?!#>L/2!thD5Psatz06!sOK2!#5z;3nat!sEC1!u2N!#=$I!#N988!w`%fl!x4B6mkapp!#EGB3inj!sI68ZifyInst7Inj_Z_Z!#EgDapp!#^mk<pcom_ok_sn_s!s|l>vf_silent!s~$!#Lu8or!#I<-!s@22".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* every comparison and max of the goal that lia decides, rewritten to its value *)
Local Ltac zcmp :=
  repeat match goal with
  | |- context [Z.ltb ?a ?b] =>
      first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia]
  | |- context [Z.leb ?a ?b] =>
      first [rewrite (proj2 (Z.leb_le a b)) by lia | rewrite (proj2 (Z.leb_gt a b)) by lia]
  | |- context [Z.max ?a ?b] => first [rewrite (Z.max_r a b) by lia | rewrite (Z.max_l a b) by lia]
  end.

(** "%s"'s pieces: the string, after [cnt] bytes of output *)
Lemma conv_pieces_s_at : forall cnt s, 0 <= cnt -> zlength s < INT_MAX - cnt ->
  conv_pieces cnt {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 115; d_ty := T_PTR |} (PA_s s)
  = Some ([[]; s], cnt + zlength s).
Proof.
  intros cnt s Hc Hs. pose proof (zlength_nonneg s) as H0.
  unfold conv_pieces. cbn [d_fl d_w d_p d_xp d_t d_ty].
  unfold PrintfModel.T_PTR, T_PTR, LEFT_ADJ, ZERO_PAD, INT_MAX in *.
  cbn [Z.eqb Pos.eqb Z.land Z.lnot Z.pred Pos.pred_double negb andb Z.ltb Z.compare Pos.compare Pos.compare_cont].
  zcmp. cbn [andb negb].
  rewrite firstn_all2 by (unfold zlength in *; lia).
  unfold tail_pieces, pad_pieces. cbv zeta. unfold INT_MAX, LEFT_ADJ, ZERO_PAD.
  change (zlength (@nil Z)) with 0.
  cbn [Z.land Z.lor Z.lxor Z.lnot Z.pred Pos.pred_double Z.eqb Pos.eqb negb orb Z.sub Z.add Z.opp Z.pos_sub
       Pos.land Pos.lor Pos.lxor Pos.ldiff Z.ldiff].
  zcmp. cbv beta iota zeta. cbn [app]. f_equal.
Qed.

Lemma conv_pieces_s : forall s, zlength s < INT_MAX ->
  conv_pieces 0 {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 115; d_ty := T_PTR |} (PA_s s)
  = Some ([[]; s], zlength s).
Proof.
  intros s Hs. pose proof (zlength_nonneg s) as H0.
  unfold conv_pieces. cbn [d_fl d_w d_p d_xp d_t d_ty].
  unfold PrintfModel.T_PTR, T_PTR, LEFT_ADJ, ZERO_PAD, INT_MAX in *.
  cbn [Z.eqb Pos.eqb Z.land Z.lnot Z.pred Pos.pred_double negb andb Z.ltb Z.compare Pos.compare Pos.compare_cont].
  zcmp. cbn [andb negb].
  rewrite firstn_all2 by (unfold zlength in *; lia).
  unfold tail_pieces, pad_pieces. cbv zeta. unfold INT_MAX, LEFT_ADJ, ZERO_PAD.
  change (zlength (@nil Z)) with 0.
  cbn [Z.land Z.lor Z.lxor Z.lnot Z.pred Pos.pred_double Z.eqb Pos.eqb negb orb Z.sub Z.add Z.opp Z.pos_sub
       Pos.land Pos.lor Pos.lxor Pos.ldiff Z.ldiff].
  zcmp. cbv beta iota zeta. cbn [app]. f_equal.
Qed.

Lemma pieces_s : forall s, zlength s < INT_MAX ->
  printf_pieces [37; 115; 0] [PA_s s] = Some ([[]; []; s], zlength s).
Proof.
  intros s Hs. unfold printf_pieces. cbn [Datatypes.length].
  change (printf_pieces_loop 3 [37; 115; 0] [PA_s s] 0) with
    (let? (ps1, cnt') := conv_pieces 0 {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 115; d_ty := T_PTR |} (PA_s s) in
     let? (ps, r) := printf_pieces_loop 1 [0] [] cnt' in Some ([] :: ps1 ++ ps, r)).
  rewrite (conv_pieces_s s Hs). reflexivity.
Qed.

Lemma model_s : forall s, zlength s <= SN_CAP ->
  printf_model OUT_sn OUTFP_sn [37; 115; 0] [PA_s s] [] = ITree.Ret (Ok (zlength s, s)).
Proof.
  intros s Hs.
  unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A.F_printf_iface.SN_CAP,
    OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.P.F_printf_iface.SN_CAP in *.
  rewrite (printf_model_sn _ _ [[]; []; s] (zlength s)).
  - cbn [concat app]. rewrite app_nil_r. reflexivity.
  - apply pieces_s. unfold INT_MAX. lia.
  - cbn [concat app]. rewrite app_nil_r.
    unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A.F_printf_iface.SN_CAP,
      OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.P.F_printf_iface.SN_CAP. lia.
Qed.

(** a string of nonzero codes has no NUL byte *)
Lemma zb_nz : forall s, Forall (fun c => 0 < c < 256) s -> ~ In z8 (zb s).
Proof.
  intros s F H. unfold zb in H. apply in_map_iff in H. destruct H as (c & E & Hin).
  rewrite Forall_forall in F. specialize (F c Hin).
  apply (f_equal (@bv_unsigned 8)) in E. unfold z8 in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap in E.
  change (bv_modulus 8) with 256 in E. rewrite Z.mod_small in E by lia. rewrite Zmod_0_l in E. lia.
Qed.

(** a C string [s] at S as printf_core's "%s" argument: its bytes, its NUL and the readable bytes up to the next
    8-aligned address ([slack]), outside the frames [lo, usp), below 2^47, and checkable *)
Definition sarg (m : mem) (lo usp S : Z) (s : list Z) (slack : list byte) : Prop :=
  bytes_at asegs m S (zb s ++ Z_to_bv 8 0 :: slack) /\ Forall (fun c => 0 < c < 256) s
  /\ (- (S + zlength s + 1)) mod 8 <= zlength slack /\ 0 < S
  /\ (S + zlength s + 1 + zlength slack <= lo \/ usp <= S) /\ S + zlength s + 1 + zlength slack < 2^47
  /\ chkr m S (zlength s + 1).

Lemma sarg_str_ok : forall m lo usp S s slack, sarg m lo usp S s slack -> str_ok m lo usp S (zb s).
Proof.
  intros m lo usp S s slack (BY & NZ & PAD & S0 & SEP & SH & CK).
  assert (LZ : Z.of_nat (length (zb s)) = zlength s) by (unfold zb, zlength; rewrite length_map; reflexivity).
  pose proof (zlength_nonneg slack) as SL0.
  split.
  { split; [| exact (zb_nz s NZ)].
    replace (zb s ++ Z_to_bv 8 0 :: slack) with ((zb s ++ [z8]) ++ slack) in BY by (rewrite <- app_assoc; reflexivity).
    apply bytes_at_app in BY. exact (proj1 BY). }
  rewrite LZ. split; [exact S0|]. split; [lia|]. split; [lia|]. exact (chkr_chk_ok _ _ _ CK).
Qed.

(** after the interceptor's writes (its frames and the destination), the string is printf_core's argument *)
Lemma sarg_arg_ok : forall m m' lo usp D dn S s slack (a4 a5 a6 a7 : word),
  sarg m lo usp S s slack -> munch [(lo, usp); (D, D + Z.of_nat dn)] m m' ->
  (S + zlength s + 1 + zlength slack <= D \/ D + Z.of_nat dn <= S) -> (D + Z.of_nat dn <= SHADOW_LO \/ SHADOW_HI <= D) ->
  kHighShadowEnd + 8 <= lo -> lo + 232 <= usp ->
  args_ok lo lo 0 m' lo usp lo [Z_to_bv 64 S; a4; a5; a6; a7] [PA_s s].
Proof.
  intros m m' lo usp D dn S s slack a4 a5 a6 a7 (BY & NZ & PAD & S0 & SEP & SH & CK) MU SD DSH HS LU.
  unfold kHighShadowEnd, SHADOW_LO, SHADOW_HI in *.
  pose proof (zlength_nonneg s). pose proof (zlength_nonneg slack).
  assert (ES : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; lia).
  cbn [args_ok arg_ok]. split; [| exact I]. exists slack. rewrite ES.
  split.
  { eapply bytes_at_transport; [exact BY | exact MU |]. cbn [disjoint_from].
    unfold zb, zlength in *. rewrite length_app, length_map in *. cbn [length] in *. lia. }
  split; [exact NZ|]. split; [exact PAD|]. split; [exact S0|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  apply (chkr_munch _ m m' _ _ CK MU). intros ?x ?Hx. cbn [outside]. unfold SHADOW_LO, SHADOW_HI in *. lia.
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

(* a side condition over the layout's constants and literal lengths *)
Local Ltac knum := unfold ISN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, kHighShadowEnd, SHADOW_LO, SHADOW_HI in *;
  unfold zlength in *; cbn [length] in *; lia.

(** gz_open's snprintf(D, n, "%s", S): the interceptor's whole call, the text kept (ISn.isnprintf_c at that format) *)
Theorem isnp_s : forall (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (usp D n A : Z) (dn : nat) (junkd : list byte) (lo : Z) (canary : word)
    (S : Z) (s : list Z) (slack : list byte),
  rw_cells asegs m D [CB dn junkd] ->
  bytes_at asegs m A (zb [37; 115; 0]) -> chkr m A 3 -> 65536 <= A -> A + 3 <= STATIC_SPLIT ->
  sarg m lo usp S s slack -> (S + zlength s + 1 + zlength slack <= D \/ D + Z.of_nat dn <= S) ->
  zlength s <= 80 -> (length s < dn)%nat -> zlength s <= n - 1 -> 1 <= n < 2^31 ->
  stk asegs m lo usp -> lo <= usp - ISN_DEPTH -> GLOBALS_TOP <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
  dst_apart lo usp D dn -> D + Z.of_nat dn < 2^47 -> kHighShadowEnd + 8 <= lo -> ictx m ->
  (forall p n, lo <= p -> p + n <= usp -> chkr m p n) -> rod_chk m -> chkr m D n ->
  rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
  evt asegs (isn_c_post ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd (zlength s) s lo canary m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A) (Z_to_bv 64 S)
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x471c4) fc None m (seg_rom asegs)).
Proof using RIP.
  ltac2:(KReplay.run1z (kr_t_ISnS ()) [] "#%{\p%1p%2p%3p%4p%5p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19Q!s%mg002;Q!tb$2gS1:!tY$!tQ&;O1Q19O2g003L!sR%4`Q10Q11Q!ti%<O1S1=O1pB1!uY$>g005BS1?Q!s%'g005`S1@g006?S1AQ1=O1S1B!sD$9!s+$AQ1?O1Q1Bg006_g0082S1Cf;f9g009ES1Dg009eS1Eg00;7f6f5!tb$<IS1FQ1EO1O3O4g00<iS1GQ1Cf<f8g00>;S1HQ1D!tT%?IS1IQ!uW&:Q14O1!s$%S1J!sK%Q!sF&:!wX'!s2%!v'&KO1S1L!s[,M!t$,gS1NQ1F!u=$O3S1OO3S1PO3S1QO1!th$@ES1Rf=f9!t2'!s{&SO3g00AUS1T!s@$2!s%@7!s[%U!tS'O1S1V!s1,Wf:O2Q1Tg00B1S1Xf;Q1S!vH$BNS1Y!s0$CiS1Zf@f9f?f!vh%6g00E5S1[Q1TQ1X!s%%!v^$EOS1\Q1?f7O2O2!tn$3O1O2Q1\Q1=f6O2O2f?!tA$Q1Xf?g00FdS1]f<O1O2f8!s\%T!sU$?f8!si&!uG/;!u@/^!to$GDS1_g00G\S1`Q1?f9O2f>!so/:!sN$H<S1afA!td,!s<%YS1bQ!vk&3O1fB!s=$I4S1cfBg00IPS1d!tV'!wK&e!xg-K!s9%fO1S1gO2S1h!t$&ImQ1CfFf?fEO4Q1Tf@Q1afFg00K<S1i!ub&g00LLS1jfA!s5$fHQ1dQ!t/0:!ul+S1kO1S1lO2S1m!t2$MfS1n!yj%N@S1ofI!s_$6O1S1pO2Q1N!yE$N`fKfC!sX$P8Q1CfL!s2$QIfNO1g00RaS1qfGfMfLfIO4Q1cQ1XfMQ1]fJ!x-%m!w{'g00T4!t3$!~,$rO2S1sfI!sv$UMfQO1!~#'TfMf1!xZ+2f1O2fTO2Q1RfVf3f2O3!~b%!s+%i201npB1120i211p!s1$1g00V]fSO1Q1RfTfRfQ!uF$X0S1tfU!u2$YIS1ufV!s2$Z`fW!s/$\7fXO1f:Q1qfRfXfWfTO4Q1bQ!zs'fXQ1]fUO1O2S1vfS!wC%YfX!w]%!sO+vQ1W!u:&j!sC'!s@&g00]LS1w!x5'^aS1x!sJ%!v+$`6S1yQ1Cg00aDS1zfwfZfvfufqfpfkfjfifhfgfffefdfcfbf]fYfVfU!zs&QO2fQfTfSf[OIg00bUS1{g00cdS1|fwg00e3S1}Q18fZO2!t#$tfsfrfqfpQ!s>%YO2!s0&X!s0+W!s0+RO2fofnfmfl!t]8af`f_f^OOf]!sX%!}C-:!}I-:!#5Y0!s8/5!zv'~!}m,!s$42S20g00eYS21f\!x,$fiS22Q19O1S23f[g00gKS24Q1CO1O7O3f0!x7,ZQ1]fWO1O2fU!x4%[fZ!x42Xf[Q1]fX!t<%5!xB/[!xB-25Q!x=&Q1x!s@%!sm2\Q1]fY!sm%6!sm/\!sm/6!sm/!s@&yQ1CQ1zf{f^fzfy!wt$!wD7af]fZfY!xs&UO2fU!z~$_OIQ1{Q1|f{!x-&^O2!sp$xfw!xl%!s>&]!xP+\!s0+[!s0+VO2!y<'!xl?OOfaQ20Q21f`O1Q23f_Q!wG:^Q1]f[!#3,$!v/,^!|:/Xf_Q1]f\!sK%!v:,_!|9&h_fbf[fafY!ub$QO7g00j2!s;'Q1H!x&$5Q1bg00kBS27fcO1!s5%lWS28!s5,moS29fc!y^$oHS2:fc!#8;&10\S2;fdO1fAQ27fe!sZ&11nS2<Q1Cff!#9g3:!s+4!{M2!s5/!#8m$2=O1S2>!s2%?O1S2@O1S2A!{j=S2BQ1DQ1Eg013AS2C!}#4!|d/:!tm7!s%'!tF%!s$AS2DO2O1Q!#AB'S2E!#5u$!u|8!tD/!#@x0!uJAF!uJ%Q!uE0!#Aa1!vz;!tK-2=!t3=!s$,S2G!uJ3H!uJ>!uS5!vb/@!t8AI!uO7!s{2!vV2!t;/k!t+?!zj$!u=0J!u=12D!tLC!s%D:!s%Cf!u`'K!tyB!s$5!u32LO4!u0,G!{K+4S!u2$<!#Bk,!s]0MO4!#6|+28fg!}`$Q29!s0$2:fg!~2%Q2;fh!#Jk&f0!t9&hQ2BQ!{91iQ2FQ!y$1iQ2IQ!v|1iQ2DQ!u&-iQ2GQ!t[2!s?$j!su5j!su5j!su2j!su/!uP&k!uP+k!uP%k!uP,l!uP4l!tF5m!tF5m!tF2m!tF4!s=$n!s`5n!s`2n!s`,!t~&o!t~+o!t~%o!t~,p!t~4p!t15q!t12q!t12!s;$r!sK2r!sK'!tT&s!tT+s!tT%s!tT,t!tT4t!st2u!st2v!st+v!st%v!st&!sE%w!sE+w!sE%wO1!t9%xO1f0Q28fy!sI+z!sI%z!#;1$!s9${!s9%!s,$;f|!sZ%9f}!s=%~O1g015eS2NQ2:p+01@!s8$6@!s2&f0Q2N!u0%!s8$!{C+!s9/!uV%fFf:O4O4i223M2SpB0122i233_H0!s3$3f1f0O2n20010!s#$12!s/&i241H!sK$4i252_!s2%5!sW=!sR'62RI!s2$6i273SHC!s3$7!s_'11!s_;82RM!s2$8!sRE92G1!s2$9!sRE:2G2!s2$:!sRC!uS=Q2;fcO1Q2NQ!#Uw$df`g017RS2OQ1=g017oS2P!#U]&!#Uf'M!#U+,2QO3O1S2R!sC$=g019@S2S!sH$=O1O3!#W'$1:Ng01:gS2TQ1=Q2SQ2RO3S2UO1S2VfWQ2UQ1[Q1nQ1=!#64&JO2S2WQ2SO3S2XQ!s`,PQ2Q!tK%Yg01;>S2Zf0Q2Xg01;[S2[!sj$?g01<8S2\Q1<O1S2]Q!sr$f0O6!t5$?Q!sA$Q2WO2!s1'SO2S2^O3g01<bS2_!um'?Q1?p-!|z$Zg01=>S2`Q2Zi2;1zn0112;0003!w#&!s'$i2<1e!wF$<S2ag01=ZS2bQ1N!tN$!sl$>6Q2Zf0O2S2cpB2!xD$=1E!s1$=!sa$=f0O1Q2Y!v84MO2S2d!v8&e!v80!w`'!v=$f!t0$Q2eQ!v3'Q2]Q!s`$!u~5dO2Q2^O3Q!un&MQ2aQ!u&/Q!tv'!tq5f!sE$Zf0n!y{'!z;'0O1!z9-2!zb$1!sFC1!sF+Q2Ve!yV$>Ufdf`!yL$g01?gfefaQ1SfW!sD$A>!s6&O3fUQ1Zfff_fef]f\f[O6Q1b!{G&gf^Q!{B$Q1Hf]O1!zs%!vu'NO2S2gf\!zs%!#G\$BOS2h!#UD&bQ1c!v-%2Q1cf0Q1IQ1!{%$iO2S2jO2i2>1c!u1$>S2kf]O3Q!#Yp%og01C0S2l!#\9%^!#Ll%]O2S2mO!#\7,S2nO1Q1rO!#\A&\O2S2o!#6i$!tO%^O!#Nq/Q2nQ2oO2S2pf`O2Q1Tff!#Kc&!sY$2p!#X+%R!uy$1XQ2m!#?},3!#>9$O!#O'-p+01Efgp+01Dp+01Cf~f}!#NF+!#Mv,jfffcfb!uF&^O2f^faf`fh!#O4&!sq$!#NY%gO2S2q!s|,p+01Bp+01Ap+01@f~f}!sP&fO!#O5&e!s0+d!s0+_O2f|f{!#P'0!#O[4OOfj!#OI%i!#OI$h!#OI2!y/$if`!y/,_!y/+2gf^!x|+Q!xw%2kf`!xE-Q!x@+a!ux&`O2S2r!x@1s!x@1_O2S2t!x@/a!x@3sQ2tO2S2ufc!x@%ifa!x@/u!x@+jfa!sX$r!x@;!u0-a!u08!x&'aO2S2v!u01w!u01!uS$x!u0/b!u03wQ2xO2S2y!wu%Tfjfb!u0/y!u0+kfb!sX$v!u07!zH0Ifkp+01Hp+01G!yO,!xq8nfjfgff!uJ&bO2fbfefdfl!zN/I!y^&kO2S2z!t&1F!zo$!zb2!sV&jO!z@'i!s0+h!s0+cO2!{21!zb?OOfn!zZ&m!zZ%l!zZ2!w}+c!w}8e!uY&dO2S2{!w}1|!w}1cO2S2}!w}/e!w}3|Q2}O2S2~fg!w}%mfe!w}/~!w}+nfe!sX${!w}9!tv4!wQ'eO2S30!tv031!tv1dO2S32!tv/f!tv231Q32O2S33!w>%Tfnff!tv-33!tv+off!sX$0!tv5!ys0Mfop+01Lp+01K!xt1!x8:rfnfkfj!uN&fO2fffifhfp!yy/M!y'&oO2S34!t01Jp+01Ip!z51!sV&nO!ye'm!s0+lO2Q!#65$!zV3p!z-DOOfr!y~&q!y~%p!#5Z2!wv1h!uN&g!vH%!#Qt-!wp,!w:/1N!{t%!wm-!sp%i!sp&hO2S35O!#p<4!t1$S36fk!x:%qfi!x:/6!x:+rfi!x:$5!x:7!tS'j!tS8!wm'iO2S37!tS6h!tS%!w+%1Tfrfj!tS/8!tS+sfj!tS$7!tS3!ye0Qfsp+01Pp+01O!x`1!x'Fvfrfofn!u&&jO2fjfmflft!yq/Q!y,&sO2S39!t<1Np+01Mp!z,1!sV&!x,$!s0$q!s0+pO2Q!#5X$!zN3p!z,POOfv!y}&u!y}%t!y}3!wk$l!wk8m!ug&lO2S3:!wk6k!wk%;fo!wk%ufm!wk/;!wk+vfm!wk$:!wk5!tD4!w,'mO2S3<!tD6l!tD%=!vD$1Tfvfn!tD/=!tD+wfn!tD$<!tD1!y/0Ufwp+01Tp+01Sp!wv0!wARzfvfsfr!u4&nO2fnfqfpfx!y;/U!xO&w!#:3$!tE,Rp+01Qp!yL1!sS&v!y-+u!s0+tO2Q!#4o$!ym3p!yL\OOfz!yD&y!yD%x!#kB9!wq&p!uc&o!#4C0!wn&!w\$!{E%Tfxfp!~v/!sh'q!sh&pO2S3>!sk6!t%&!x@&zfq!x@$>!x@3!s|1!wK'qO2S3?!s|6p!s|0{fr!s|$?!s|/!y<0Yf{p+01Xp+01Wp!wz0!wEQf~fzfwfv!to&rO2frfuftf|!y</Y!xS&{!y<%!tE,Vp+01Up!yP1!sS&z!y2+yO2S3@!s3&xO2Q!#4=$!yt3p!yShOOf~!yK&}!yK%|!#3i5!w`'t!uo&s!yH8r!w]0~fu!s\$!sW$t!sU/O3g01CMS3AQ1?!{{%TQ1N!sQ&u!sl$3AQ1=!sB2!s6$O2g01DjS3BQ1@Q!$'@$wO2S3C!s6$nQ1?Q1]f0O1Q1]!sF&xO2S3DO1S3EO3pB0120g01EHS3F!sU%Q3C!u>%`!#Yg$Eb!s>$=!s+$}Q1<f0O!#[b$;S3GfwO4!tU$F>!sM&!s:&!#UU&!tG&=Q1H!#a'$O1!uS&wO2O3S3HeQ3Hg01F]p,3RI!xD$_p+01^p+01]p+01\p+01[p+01Zp+01Yp+01XQ3@p!yc@p!y?|!#3l$Q1QQ1Dg01GoS3Ig01IIS3JfxO1Q1FQ3IO1O3S3Kf{fz!uh&!wB$Lfxf{f{Q1Nf{fvfug01JcS3M!#U\,T!#U\&2j!w1&>S3NQ1JQ1PQ2N!xu'JO2S3O!zS$JQ2i!wM$KDS3PQ1_Q3Df}O2S3QQ1cQ3EQ1]f}O1O2S3Rg01KkS3S!y;$?Q1_!wk$cg01LPS3TQ3DQ3EQ!x~%3EO2f}!sd&!s:&!sq'O<S3UfnO4S3VQ!s}$M2S3Wf~O1!tq']f~!tC%XQ3W!z@&zO2S3YO1S3Z!sM+Q!s7%[O2S3\!sQ'!yJ${!sf%]O1S3^!sV-]!s>%_g01MWS3`Q1eQ1lO2S3a!#>H$Q1eO2S3!vm&!sB$!s?'mO2!$/^-S3c!sK'!sY$dQ2`g01N?S3e!s}%f1!|:$000i2?2Ha!wZ$?S3fQ!sS$!sd'!s~/!sF$gg01NcS3h!yu$Q1pO2S3i!sU%!s9$!~2,!sA$j!s4'o!zX$!s<$!tz3kQ!uc&gO2S3lQ!uX,g!uX,h!s\3m!tx&!uH&g!uH,!uB'n!uB1h!uB3oQ1Fg01OTS3pO1Q1AQ3pO1g01P@S3qQ1?!s3%^S3r!s3'Q<S3sg01Q`S3t!s;'RKS3ug01RjS3vQ3vg01SJS3wg01SjS3x!#e2$TUS3y!z'$NO2S3zg01U8S3{Q!s<&JO2O4g01U_S3|O7g01V?Q!t3&Q3wO2S3}g01Vaf0f2Q3Fg01WSS3~g01X3S40O2S41Q1nQ!s9%Sf0f2O2Q40O3dg01Y!}B%Nf1O3O4S42i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$BQ3Of0i2C7__arith!s<$Ci2D7__sat65!s7$Di2E!s7&6!s7$Ei2F!s7&7!s7$Fi2G!s7&8!s7$Gi2H!s7&9!s7$Hi2I5cstr1!s5$Ii2J!s5$0!s5$Ji2K4cstr!s4$Ki2L5ROOM!sC%L!v6%Y^g01ZDO2S43O4Q!#48$3NQ1MQ1O!#3u,MO2S4!$:7$MQ2iO2Q!~U$Q!~P&3XQ3ZQ3\Q3^Q3_Q3aQ3cQ3fQ3gQ3iQ3kQ3lQ3mQ3nQ!ya$Q!y\/Q!yW&Q!yR&Q3s!x;,uQ!y>$Q3wQ!y4$Q3zQ!xw,MO2O4Q3|O7Q3}Q42!wg%!w[%!wR&44f!ug%C!w<%!w1%!v~%!vs%!vh%!v_%!vV%!vN%!vE&!v62!$De'!v;-NO2S45!}5&!v;~!v;Kz!v3D5!v3fg01ZjS46!v8%O2O6O6O6Q41Q1>g01[K!#;g$\\S47!#:~$O2S48g01]<S4!$Jg$?f|p+01CO4Q1DQ48Q!s>'p!#^V$X!s-&!#9A&4:O4Q1FQ48!#r^$p+01Df0O3g01]\p+01Ef1f}!#=S0@!#PW$p!#>|'p!#>y'fsf0frfRQ!#;~%!sF$@!#6I$3[Q!#?h$@!tI%;Q!#;|3Q3TQ3YQ3[!#;w&[!#Fh$@!s`,!#;}'!sp+O<fpO4S4<Q4;Q3!tV$A!#;{,!s6&O2S4=!#;S/|!s;%>O1S4?!#;S+4>!s>%@!yo1hp!#bh$pO2S4A!#9l+IO2Q!#9a1K!sL&B!#9-14C!zX1?!z[3g01^oS4DQ1?f!tR$EQ!#8N+_MS4F!zj9!{%>g01`1S4G!vl$!~C%I!$0?E!s%/2!sVRV!$0bC!s$BS4HO2!t|'rO2O3S4IQ3{g01`TS4!#x3$3O2S4K!}O&S4LQ22Q3vO1Q4LO8!}_;i2M4__x!#}P$MS4!#DV$TQ1XQ4H!t:$S4!#s9%TQ4N!wK%O!#=Q,MS4Pf0p+01GflO2!~RL!~L1!t'%}O2S4QeQ4Qe!tR$sf}O2eQ!{-34=Q4?Q!zM24AQ!yd6!yg7a7S4RQ1?Q!ym%2O2S4Sf!#5^'O4S4T!#5c'!ywVQ4K!wa%aUS4U!s7$!wg%!$Pl%2S4V!z8-!$7`0!$760S4WO2S4XO3!xE+Y!xE+!tRAG!tX'!t75:Q!$WZ+O1S4ZO2O3Q3{Q4V!t5&!yF=!y>%i2N4__x!#J[$N!w0'Tf0Q1af1Q4WO!vt$!$DI&1Q4ZO2f!#EB-12M!s+$N!yR%M!yW%uO3!yW]1Xf}!t7$p+01DO2S4\eQ!s&&OCi2O3MU'!u$$Oi2P2m!s2%Pg01b8fx!#<?^!y|4Q!#4V+!yX]!x%'^!#?i'S4]!~3,]!wkC!wZ,^!}u$f1!s0$!wI/f0!#PI$p+01CO2fy!}wNI!wL93Lg01cGO2eO2!#:R&LO2!y:'!#UA$B!s%$9Q1AQ1EO1Q1>Q1t!#VG$uf1O1Q46Q47!s%'8Q1?!sh$!s'&S4^g01da!$a\&f:f9Q1^g01f@f:!$]Y$f4f3f9f8O8g01g[f8!~Y$i7f2O8S4_O2Q2hQ4^Q4_g01jS!#PJ$Q1QO2S4`!#T%$Q3IQ3J!yc%!#Sz,O3O3e!#LJ'000i2Q2m!$/U$Qi2R5frest!s5$Ri2S4lbfw!s4$Si2T2j!|B%Ti2U2j!#6t$Ui2V3fl!#M@$Vi2W3TOP!s3$Wi2X1!x<%Xi2Y2Fp!s2$Yg01koQ1QQ3KO2eg01mIS4aQ3Q!{$$U!{15!#=z,z!#40$bO1S4c!#=z,b!s>%d!#=z5G!#=T%e!#=z+G!#=z4I!#P]64f!#79DQ!#6mcg01n4S4g!#4o+S4h!|8,h!|8C!#4u0cf0!$]l$cf1!#4b:!#A|%G!#^9,p+01BO2O1S4if8!#4wZO4Q3Qe!s&,!x824cQ!wi24eQ!w'~!w'-Q3{Q!#:m%!#:]-!#:p%j!#:A,k!wA,k!wAQ!#98'!#cG+!#4h&af!#c]-!#9?;IQ4ifv!#9=^3EQ1ap!#H1$!uV,lO2!{e$3LQ4lO2S4meQ4m!wg]!#8~Rg01n[!w}Vj!w}$!#DD&!xRD4gg01o?S4nQ!#GE+eO2S4oQ11!$PE$!xW'O7S4p!xY,p!#:-G!$kO/!$9@+h!#oY'!sD,!}:'!sD&!#:V0!xZ$fu!#EG\!t9/p!#NQ'!xf&!#|B$4qeQ!s&&fk!}A~!}A5!#Cl,4Y!|QP4[!|>-!#Bf$!|9;Kp+01EfsO3S4r!ve[Tf{!|=&B!#C}'seQ4se!sB1!$ot$!|>~!|>2!#WlA!#HL9!s%?!$[+&2?O1S4tO1!s$CS4uO2!}50S4v!xF,v!#CFHQ4u!#N='uf1!{n7Efr!#N7_uf{O2S4weQ4w!#=z$jf{!ws~!wsR!#9q%n!s2$!#45$kO1O3S4x!vv+y!vv,y!#G>Lm!#9T'm!vv7Kfq!vv^!{^&mO2S4zeQ!s&&S4{!#3P^?Q1DQ3pg01obS4|g020NS4}Q1?g0217S4~!s1&`S50Q!s%'g022?S5!zT%52O1S5!#yC$!s`$Q!s[$Q53O2S54!s4'0Q!sV$2S55O3O3g022^S56O2!xM'O3!xO,!#SU$!s+$!#SL%f3!#Se%!s|$7O4f!sM+Sf3!#Sr+O4!#5bC!~>Wz!yI$JQ1?Q2=O2S58!yA'59!yA,!t$\!#3F%p!#gC+!#TCG!te&!~m'O8O8!t[`4I!u],1;O2S5:!t^3!#GwZ23J!#fd+S5;!sw`5:!#Dk+58Q!#Wv,!s}+5;O8!s$%!#;3Fi2Z4__x!$#G$ZQ!|',TQ1Nf2O2S5<Q3jQ5<!#KT-Q!#\T$2O2!#~{$f!%%t$Q1Tf4Q1af5!#:`%!sD&4!sD$!sg/!s+2!#<>'!s+$Z!#<D-Q4Bf3fjfpfsO7!#3IZ!$$o$o!#3O%!%'s&S5=eQ!s&&S5>!$ww$!#<F~!#<FTW!#;>25?!xW,?!#;>I1W!#;>&1W!#;>8Hf|!#;>^1Wf~O2S5@eQ!s&&S5AQ4a!sB$Xf~Q1]Q53O1S5BO2S5C!#>nK:Q!#>]@S5D!uO&!t4$SO2S5EQ5DO2S5FQ3S!{3-?f0i2[1x!v8$!#_5$?!#80$41Q1T!$cd$O1i2\1y!sJ$\!sP&5CQ5Eg024O!|+-!s%+X!t$$!s{'!s19X!sS&3F!t?%55!tJ+5XQ1X!tJ&4O2i2]1m!s]$]!s+$0f~f~!s^%f~O2Q5BQ1Sg026<!#oC&!s%%]!s%$!tL9@!$+;+0O!xl$!uM%3Q1S!sA'SO2O<OBQ5DQ5D!s;&5DO2O<!#@H~!#@HN!#e[1SO2O3S5G!#99+!t}$!|3'H!|3,H!|3KXf0!s~$Q!yj-1!s8,!|C7{!|C[S5IO4!|+/4`O1!t7&e!s>,\!tj$QO2O2S5J!sD,5JQ1YO2efUfQ!#X#~!#X#Q!wj'4VO3S5KQ4gQ!#E/+5!#pT+5L!#\5Q!wc$f1O2S5M!#EB%!s:$1!#:?$!$1G3!#\K5p+01Jfk!#Wu\c!#{#%A!$6_+5O!#Ek$5PeQ!s&'!wTW4MQ!#rX&Efj!#KG_Nf{O2S5QeQ5!#rX'{O2eS5Rf`f_ftf^f]fPf\f[fZfYg026a!$<|$f{f~p!$;D&!$<Z6CfyQ1HfxO1fM!#HGeQ4|!#G[%54!s/'5!#GY&1!~=%SO3Q!#GO@S!#G3'57!#G3P!#D=FV!#D2gV!#C9,:!#C97!s}:!#4u,!#DC@G!#sy1!#D'J!s+$!#C{,4OQ1Tf2Q1af3!#CH'TQ1Xf2!#5q33!s8$f4O2!#CXR!#6:$jfsf{O6!{R]5E!{R%TeQ!s&&S5UfLfNfO!#\P~!#\P>!#T'F!#fv4!#Xl4!%CH1S5VO2!#ac+!#][[!sm$!#5~5Q!#]Kh!t,%S5WeQ!s&&S5XQ5RQ4{Q5>ODg0287!#3s5A!$1z$!#3zC5AQ5IQ5Fe!s&$!xp$!#;M$Q!xf,BQ1?Q3L!ut$!$UN+fzf!$gU/!tI$!#[P%:fzO2S5Y!#AO%;!$V-2y!#vs%!$O]1w!vi$+01!%PY$Q5OfyO2!tC1!$J'%yO!$PF/S5Z!tN'5YO2fp!sX&5Z!t%&x!t%'BO2g029O!sy,{!sy&z!sy1!vI$O2S5!tL&!s6$!$45-!|8%\!$+-6!$H|'|O2S5]O1S5!$HL,5!$HL$5_!#uP/!#;E%`O1S5a!sS-`!s>%b!#uP5!$Fa$S5!#v#%!s9$!#uP4L!#uP65d!#9=9!#9@3!#94%2O2Q!#92E!#Y[/2!#Y[%4O2O4f1Q57!#99D!#XOa!#Af%!s+$5KQ4jO3S5eQ58!$+q%!#W3$:!yM+f!#XpO5eQ3{Q!s[+!#8aPi2^4__x4!s4$^!w91TQ1Nf3!#8V&!zx$N!zI,f4O2!sD0f!s5&!sG/!#8z@!s+$^!$&/%=p!$,Y$p!$oo$!$&A&E!s8%Ff=f:!#9;M!$&H5O3i2_2H!$##$_f0O1Q5Yg029iQ5[Q!|B95^Q5_Q5aQ!{Q25cQ!zk<!#9N2!#@N+!z%G!xYAK!xY0S5g!#H9+g!#>HX1TQ5M!#Z~$TQ5!x^$!#=q@F!#3u%J!#H9$Mf:O4!w]a!wW,!%1O8!$\_/xO1O2O1f0O6fcQ!#9m&OIp$1Di2`2LZ!s}$`i2a2H!$G5$a!s+$4i2b3_H!#8K$bi2c3SS!%<|$c!%:O11!%;C4d4SSE!$,7$d!sT+1!sT;e2S!s2%e!sREf3_!zQ&f!sSC!s+$3!sLH5!sL?!v'%g4CKA'!s4$gi2h2CS!s2$hi2i3PCX!s3$ii2j3SO!wp%ji2k3DA!wu%ki2l3DA!vl%l!v_Em3DA!u]%m!tiEn3VS!zg%ni2o3PF!%A3$oi2p3FRX!s3$pi2q4RODF!s4$qi2r3CHD!s3$ri2s3RO!s3%si2t4STK!si%ti2u2I!s2%ui2v2H!%CU$vi2w3DH!%BP$wi2x2DA!s2$xi2y3F!%B0%yi2z2M!sK%zi2{3SS!y&%{i2|3S16!s3$|i2}3SP!yr%}i2~3GLO!s3$~i302!s2%30i312ST!s2$1i323Hn!v>$32i332Hn!s2$3i344ROO!tM$34i352SL!s2$5i362S!uY$36i372S!t~$37i382A!uK$38i393A6!y$$39i3:3CK!sL%:i3;2BY!s2$;i3<3D!tX&<i3=5slack!s5$=i3>1s!s1$>i3?1!s~%?i3@6canary!s6$@i3A2lo!s2$Ai3B5junkd!s5$Bi3C2d!uC%Ci3D1!tN%!wa%0i3E1!u9%Ei3F3usp!s3$!xA%]i3G2fc!s8$Gi3H1!s=$3Hi3I2t!w0$3Ii3J2t5!s2$Ji3K2t!ub%Ki3L2t!zg$3Li3M3s1!vz%Mi3N3s1!zT$3Ni3O2s9!s2$Oi3P2s8!s2$Pi3Q2s7!s2$Qi3R2s!t<%Ri3S2s!t<%Si3T2s!t<%Ti3U2s!t<%Ui3V2s!{|$3Vi3W2a!sn%Wi3X2a!sn%Xi3Y2a!sn%Yi3Z2a!sn%Zi3[2s!tw%[i3\2s!tv%\i3]2t!sz%]i3^2t!sJ%^i3_2t!sJ%_i3`2t!v]%`i3a2g!s2%ai3b2ra!s2$bo").
Qed.
End WithRIP.
