(* SPDX-License-Identifier: MIT *)
(* gz_open's snprintf(q, n, "%s", s) through the ASan interceptor, text kept, in GzFPA's world:
   printf's model of "%s" (the text is the string), the string as printf_core's argument, and isnp_s, ISn.isnprintf_c
   at that format from the string's facts at the entry memory. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import SysStep ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.P Require Import Printf_sn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import FX_lib F_memset F_memcpy F_fwritex F_pop_arg F_printf_iface F_printf_core.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import F_printf_snsink F_sn_write F_towrite F_vfprintf F_vsnprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import F_pkit R_m2s I_consts I_qck F_achk F_fpA_kit FX_Layout Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import I_pck I_pcbits I_pchead I_pcfmt I_vprintfw I_vfsnw I_vsnw2 I_snpw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzC3A Require Import IWalk IVsn PcomOk ISnWalk ISn ISnFmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ISnS () := KReplay.lz_vm "#$:|I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only5GzFPA3Lib5Fcsr05fcsr000I!tQ+4Init9Datatypes6option!sH/!vW4Z!sf>3nat!sE>4list00C!uSh4GzFP3Lib4Step8rw_cellsC!vXr6ImageA5asegsK!uPA2I!uPq5Cells4cell00K!t&}5!uNB1!wxr3Mem8bytes_at!wwo1A6FX_lib2zb!~Z>Z!~5?1Z!ufk!tb,_achk4chkrC56Stdlib6ZArith6BinInt1Z2le!sB<3add!taq9FX_Layout<STATIC_SPLITC9!t3jC3A4ISnS4sarg!~n25Logic2or!~hp4Spec6Prelim7zlength!vo<6of_natC!tg2Peano2l!s>3!#5v,!s~B3sub!ud83and00!xk>t!sz=pow!}6r5Frame3stk!x_o3ISn9ISN_DEPTH!zn{;GLOBALS_TOP!yo9eq!w0>6modulo!tl{9ssp!#9~n!#61/7mem_inv!u3q>F_printf_iface4frm0!y,o6ISnFmt9dst_apar!#8?q5R_m2s>kHighShadowEnd!#7fxictx!t$x7rod_chk!zTs_fpA_kit:!t-&_fp!t1{8frx!{_$!t/q:I_v!z\%w7pf!#Cgs1A7I_vsnw28vsn!t,v!xO&9SHADOW_LO!t,~W_HI!#3|q4Exec3evt!#8vr:isn_c_post!u%r6MState2MS!#;{xmkRC!#Q/?7Z_to_b!#7Lo!#O%+3fcvK!#N}B2!wui6Common8PropExec7seg_rom!#DTs;sarg_str_ok!#9qu6!t$&!#5QpI_memcpyw6i!#3?u!t,%setw9!t,%_ms!#6Ysstrnlen!t1+sn!#=2v9m2s!#TJt1A8I_pchead4p!#=/k!#VS2o!u/%!#T&}1!t&~4K!#KR;!#RArI_pcrr6p!xV%!#[f;app!xsvbits3zb8!uJr!#D}$2z8C!ve8notC4!#K,%5Lists4List2In!#K^75False00!ss87f_equal!#9Q@;bv_unsigned!sm86eq_ind!tN84True!#dA-!sB41!sz89!u-$_i!#G|r5I_pck7cstr!#[Lu_achk;chkr_chk!#8Ls5I_qck6!t%%!w5,!xu%7ListDef6Forall!#QD=3o!{vrP9P!#O2$sn>!#XS%_nonneg!xJ88!yF%_rK!#SP:!y&-!uS13map!{e7:!tD&map!#Dcr;isn!#Qa%c!#j?n4Spec;!vW%Model4parg!#eHj!t2@1K!yRB2!w&+9micromega;ZifyClasses7rew_iff!sMB5mkrel!zF34Znat5Nat2Z6inj_!#\t4!sH-9is!ya'!{5;>pow_po!sND:pow!zU+!u-49SatDivModCZ_mod!sP&!s,&I!sW5:ZM!uj,!t8$!ws$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eK!#7X4!#kG,uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#:}3!sF31!t@A=!t@0C!y7<4f!wz?:comparison!t_>!sL/2!~eC1!#R'w5munch!vq=prod!vq?!sF$1!#Ouyarg_ok!}y@2!}[F8!{VE3!sIE2!tV@!sgF4!vDt7model_!#Mkq!#g416SN_CAP!t2~ce;fpcall_stmt!t7~ce7SINK!#RCs!t328TOPO!t4~!t4&OUTFP!t4r!#@238fp_ca!#Tgs;F_v!#CP&9vsn_fp_ok!#@PA;!#@w%_rev!#:>H5!~|F5!}pE7K!#9%?!#?X/2!thD5Psatz06!sOK2!#6|;3nat!sEC1!u2N!#>4I!#P388!w`%fl!x4B6mkapp!#FSB3inj!sI68ZifyInst7Inj_Z_Z!#FsDapp!#b/u<pcom_ok_sn_s!t-v>vf_silent!t0$!#N[8or!#J\-!s@22".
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
  unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.F_printf_iface.SN_CAP,
    OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.P.F_printf_iface.SN_CAP in *.
  rewrite (printf_model_sn _ _ [[]; []; s] (zlength s)).
  - cbn [concat app]. rewrite app_nil_r. reflexivity.
  - apply pieces_s. unfold INT_MAX. lia.
  - cbn [concat app]. rewrite app_nil_r.
    unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.F_printf_iface.SN_CAP,
      OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.P.F_printf_iface.SN_CAP. lia.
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
  ltac2:(KReplay.run1z (kr_t_ISnS ()) [] "#%zup%1p%2p%3p%4p%5p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19Q!s%mg002;Q!tb$2gS1:!tY$!tQ&;O1Q19O2g003L!sR%4jQ10Q11Q!ti%<O1S1=O1pB1!uY$>g005LS1?Q!s%'g005jS1@g006IS1AQ1=O1S1B!sD$9!s+$AQ1?O1Q1Bg006ig008FS1Cf;f9g009cS1Dg00:CS1Eg00;_f6f5!tb$=;S1FQ1EO1O3O4g00=[S1GQ1Cf<f8g00?7S1HQ1D!tT%@OS1IQ!uW&:Q14O1!s$%S1J!sK%Q!sF&:!wX'!s2%!v'&KO1S1L!s[,M!t$,mS1NQ1F!u=$O3S1OO3S1PO3S1QO1!th$AKS1Rf=f9!t2'!s{&SO3g00BeS1T!s@$2!s%@7!s[%U!tS'O1S1V!s1,Wf:O2Q1Tg00CAS1Xf;Q1S!vH$C^S1Y!s0$ECS1Zf@f9f?f7!vh$6g00FYS1[Q1TQ1X!s%%!v^$G3S1\Q1?f7O2O2!tn$3O1O2Q1\Q1=f6O2O2f?!tA$Q1Xf?g00HRS1]f<O1O2f8!s\%T!sU$?f8!si&!uG/;!u@/^!to$I2S1_g00IJS1`Q1?f9O2f>!so/:!sN%jS1afA!td,!s<$JGS1bQ!vk&3O1fB!s=%bS1cfBg00K>S1d!tV'!wK&e!xg-K!s9%fO1S1gO2S1h!t$&K[Q1CfFf?fEO4Q1Tf@Q1afFg00M4S1i!ub&g00NNS1jfA!s5$fHQ1dQ!t/0:!ul+S1kO1S1lO2S1m!t2$P2S1n!yj%PLS1ofI!s_$6O1S1pO2Q1N!yE$PlfKfC!sX$RNQ1CfL!s2$SifNO1g00UKS1qfGfMfLfIO4Q1cQ1XfMQ1]fJ!x-%m!w{'g00Vh!t3$!~,$rO2S1sfI!sv$XKfQO1!~#'TfMf1!xZ+2f1O2fTO2Q1RfVf3f2O3!~b%!s+%i201npB1120i211p!s1$1g00YefSO1Q1RfTfRfQ!uF$[BS1tfU!u2$\eS1ufV!s2$^FfW!s/$_gfXO1f:Q1qfRfXfWfTO4Q1bQ!zs'fXQ1]fUO1O2S1vfS!wC%YfX!w]%!sO+vQ1W!u:&j!sC'!s@&g00aFS1w!x5'beS1x!sJ%!v+$dDS1yQ1Cg00e\S1zfwfZfvfufqfpfkfjfifhfgfffefdfcfbf]fYfVfU!zs&QO2fQfTfSf[OIg00g7S1{g00hPS1|fwg00iiS1}Q18fZO2!t#$tfsfrfqfpQ!s>%YO2!s0&X!s0+W!s0+RO2fofnfmfl!t]8af`f_f^OOf]!sX%!}C-:!}I-:!#5Y0!s8/5!zv'~!}m,!s$42S20g00jOS21f\!x,$kiS22Q19O1S23f[g00lKS24Q1CO1O7O3f0!x7,ZQ1]fWO1O2fU!x4%[fZ!x42Xf[Q1]fX!t<%5!xB/[!xB-25Q!x=&Q1x!s@%!sm2\Q1]fY!sm%6!sm/\!sm/6!sm/!s@&yQ1CQ1zf{f^fzfy!wt$!wD7af]fZfY!xs&UO2fU!z~$_OIQ1{Q1|f{!x-&^O2!sp$xfw!xl%!s>&]!xP+\!s0+[!s0+VO2!y<'!xl?OOfaQ20Q21f`O1Q23f_Q!wG:^Q1]f[!#3,$!v/,^!|:/Xf_Q1]f\!sK%!v:,_!|9&mifbf[fafY!ub$QO7g00oF!s;'Q1H!x&$5Q1bg010`S27fcO1!s5%2?S28!s5,3aS29fcO1g015DS2:fc!#8;&16bS2;fdO1fAQ27fe!sZ'8>S2<Q1Cff!#9g3:!s+4!{M2!s5/!#8m$2=O1S2>!s2%?O1S2@O1S2A!{j=S2BQ1DQ1Eg019[S2C!}#4!|d/:!tm7!s%'!tF%!s$AS2DO2O1Q!#AB'S2E!#5u$!u|8!tD/!#@x0!uJAF!uJ%Q!uE0!#Aa1!vz;!tK-2=!t3=!s$,S2G!uJ3H!uJ>!uS5!vb/@!t8AI!uO7!s{2!vV2!t;/k!t+?!zj$!u=0J!u=12D!tLC!s%D:!s%Cf!u`'K!tyB!s$5!u32LO4!u0,G!{K+;7!u2$<!#Bk,!s]0MO4!#6|+28fg!}`$Q29!s0$2:fg!~2%Q2;fh!#Jk&f0!t9&hQ2BQ!{91iQ2FQ!y$1iQ2IQ!v|1iQ2DQ!u&-iQ2GQ!t[2!s?$j!su5j!su5j!su2j!su/!uP&k!uP+k!uP%k!uP,l!uP4l!tF5m!tF5m!tF2m!tF4!s=$n!s`5n!s`2n!s`,!t~&o!t~+o!t~%o!t~,p!t~4p!t15q!t12q!t12!s;$r!sK2r!sK'!tT&s!tT+s!tT%s!tT,t!tT4t!st2u!st2v!st+v!st%v!st&!sE%w!sE+w!sE%wO1!t9%xO1f0Q28fy!sI+z!sI%z!#;1$!s9${!s9%!s,$;f|!sZ%9f}!s=%~O1g01<SS2NQ2:p+01@!s8%n!s2&f0Q2N!u0%!s8$!{C+!s9/!uV%fFf:O4O4i223M2SpB0122i233_H0!s3$3f1f0O2n20010!s#$12!s/&i241H!sK$4i252_!s2%5!sW=!sR'62RI!s2$6i273SHC!s3$7!s_'11!s_;82RM!s2$8!sRE92G1!s2$9!sRE:2G2!s2$:!sRC!uS=Q2;fcO1Q2NQ!#Uw$df`g01>JS2OQ1=g01>gS2P!#U]&!#Uf'M!#U+,2QO3O1S2R!sC$=g01@BS2S!sH$=O1O3!#W'$1AZg01B3S2TQ1=Q2SQ2RO3S2UO1S2VfWQ2UQ1[Q1nQ1=!#64&JO2S2WQ2SO3S2XQ!s`,PQ2Q!tK%Yg01BJS2Zf0Q2Xg01BgS2[!sj$?g01CDS2\Q1<O1S2]Q!sr$f0O6!t5$?Q!sA$Q2WO2!s1'SO2S2^O3g01CnS2_!um'?Q1?p-!|z$Zg01DJS2`Q2Zi2;1zn0112;0003!w#&!s'$i2<1e!wF$<S2ag01DfS2bQ1N!tN$!sl$EBQ2Zf0O2S2cpB2!xD$=1E!s1$=!sa$=f0O1Q2Y!v84MO2S2d!v8&e!v80!w`'!v=$f!t0$Q2eQ!v3'Q2]Q!s`$!u~5dO2Q2^O3Q!un&MQ2aQ!u&/Q!tv'!tq5f!sE$Zf0n!y{'!z;'0O1!z9-2!zb$1!sFC1!sF+Q2Ve!yV$Eafdf`!yL$g01G=fefaQ1SfW!sD$H^!s6&O3fUQ1Zfff_fef]f\f[O6Q1b!{G&gf^Q!{B$Q1Hf]O1!zs%!vu'NO2S2gf\!zs%!#G\$J9S2h!#UD&bQ1c!v-%2Q1cf0Q1IQ1!{%$iO2S2jO2i2>1c!u1$>S2kf]O3Q!#Yp%og01JZS2l!#\9%^!#Ll%]O2S2mO!#\7,S2nO1Q1rO!#\A&\O2S2o!#6i$!tO%^O!#Nq/Q2nQ2oO2S2pf`O2Q1Tff!#Kc&!sY$2p!#X+%R!uy$1XQ2m!#?},3!#>9$O!#O'-p+01Efgp+01Dp+01Cf~f}!#NF+!#Mv,jfffcfb!uF&^O2f^faf`fh!#O4&!sq$!#NY%gO2S2q!s|,p+01Bp+01Ap+01@f~f}!sP&fO!#O5&e!s0+d!s0+_O2f|f{!#P'0!#O[4OOfj!#OI%i!#OI$h!#OI2!y/$if`!y/,_!y/+2gf^!x|+Q!xw%2kf`!xE-Q!x@+a!ux&`O2S2r!x@1s!x@1_O2S2t!x@/a!x@3sQ2tO2S2ufc!x@%ifa!x@/u!x@+jfa!sX$r!x@;!u0-a!u08!x&'aO2S2v!u01w!u01!uS$x!u0/b!u03wQ2xO2S2y!wu%Tfjfb!u0/y!u0+kfb!sX$v!u07!zH0Ifkp+01Hp+01G!yO,!xq8nfjfgff!uJ&bO2fbfefdfl!zN/I!y^&kO2S2z!t&1F!zo$!zb2!sV&jO!z@'i!s0+h!s0+cO2!{21!zb?OOfn!zZ&m!zZ%l!zZ2!w}+c!w}8e!uY&dO2S2{!w}1|!w}1cO2S2}!w}/e!w}3|Q2}O2S2~fg!w}%mfe!w}/~!w}+nfe!sX${!w}9!tv4!wQ'eO2S30!tv031!tv1dO2S32!tv/f!tv231Q32O2S33!w>%Tfnff!tv-33!tv+off!sX$0!tv5!ys0Mfop+01Lp+01K!xt1!x8:rfnfkfj!uN&fO2fffifhfp!yy/M!y'&oO2S34!t01Jp+01Ip!z51!sV&nO!ye'm!s0+lO2Q!#65$!zV3p!z-DOOfr!y~&q!y~%p!#5Z2!wv1h!uN&g!vH%!#Qt-!wp,!w:/1N!{t%!wm-!sp%i!sp&hO2S35O!#p<4!t1$S36fk!x:%qfi!x:/6!x:+rfi!x:$5!x:7!tS'j!tS8!wm'iO2S37!tS6h!tS%!w+%1Tfrfj!tS/8!tS+sfj!tS$7!tS3!ye0Qfsp+01Pp+01O!x`1!x'Fvfrfofn!u&&jO2fjfmflft!yq/Q!y,&sO2S39!t<1Np+01Mp!z,1!sV&!x,$!s0$q!s0+pO2Q!#5X$!zN3p!z,POOfv!y}&u!y}%t!y}3!wk$l!wk8m!ug&lO2S3:!wk6k!wk%;fo!wk%ufm!wk/;!wk+vfm!wk$:!wk5!tD4!w,'mO2S3<!tD6l!tD%=!vD$1Tfvfn!tD/=!tD+wfn!tD$<!tD1!y/0Ufwp+01Tp+01Sp!wv0!wARzfvfsfr!u4&nO2fnfqfpfx!y;/U!xO&w!#:3$!tE,Rp+01Qp!yL1!sS&v!y-+u!s0+tO2Q!#4o$!ym3p!yL\OOfz!yD&y!yD%x!#kB9!wq&p!uc&o!#4C0!wn&!w\$!{E%Tfxfp!~v/!sh'q!sh&pO2S3>!sk6!t%&!x@&zfq!x@$>!x@3!s|1!wK'qO2S3?!s|6p!s|0{fr!s|$?!s|/!y<0Yf{p+01Xp+01Wp!wz0!wEQf~fzfwfv!to&rO2frfuftf|!y</Y!xS&{!y<%!tE,Vp+01Up!yP1!sS&z!y2+yO2S3@!s3&xO2Q!#4=$!yt3p!yShOOf~!yK&}!yK%|!#3i5!w`'t!uo&s!yH8r!w]0~fu!s\$!sW$t!sU/O3g01K7S3AQ1?!{{%TQ1N!sQ&u!sl$3AQ1=!sB2!s6$O2g01L^S3BQ1@Q!$'@$wO2S3C!s6$nQ1?Q1]f0O1Q1]!sF&xO2S3DO1S3EO3pB0120g01M<S3F!sU%Q3C!u>%`!#Yg$MV!s>$=!s+$}Q1<f0O!#[b$;S3GfwO4!tU$N2!sM&!s:&!#UU&!tG&=Q1H!#a'$O1!uS&wO2O3S3HeQ3Hg01NQp,3RI!xD$_p+01^p+01]p+01\p+01[p+01Zp+01Yp+01XQ3@p!yc@p!y?|!#3l$Q1QQ1Dg01OmS3Ig01QQS3JfxO1Q1FQ3IO1O3S3Kf{fz!uh&!wB$Lfxf{f{Q1Nf{fvfug01S5S3M!#U\,T!#U\&2j!w1&>S3NQ1JQ1PQ2N!xu'JO2S3O!zS$JQ2i!wM$SVS3PQ1_Q3Df}O2S3QQ1cQ3EQ1]f}O1O2S3Rg01T=S3S!y;$?Q1_!wk$cg01TbS3TQ3DQ3EQ!x~%3EO2f}!sd&!s:&!sq'O<S3UfnO4S3VQ!s}$UDS3Wf~O1!tq']f~!tC%XQ3W!xw,z!s;%YO1S3Z!sR+Q3!#~U$3[!sS'?f{O2S3\O1S3]!sN-\!sN%^g01UiS3_Q1eQ1lO2S3`!#>E$Q1eO2S3a!sZ'lO2!s?'mO2!$/[-S3!w7&!sY&cQ2`g01VQS3!$2c$lf1!|7$000i2?2Ha!wW$?S3eQ!sS$!sd'!s~/!sF$fg01W5S3g!yr$Q1pO2S3h!sU%!s9$!~/,!sA$i!s4'o!zU$!s<$!tz3jQ!uc&gO2S3kQ!uX,g!uX,h!s\3l!tx&!uH&g!uH,!uB'm!uB1h!uB3nQ1Fg01WfS3oO1Q1AQ3oO1g01XRS3pQ1?!s3$Y0S3q!s3+NS3rg01Z2S3s!s;'Z]S3tg01[<S3uQ3ug01[\S3vg01\<S3w!#e/$\gS3x!z$$NO2S3yg01]JS3zQ!s<&JO2O4g01^1S3{O7g01^QQ!t3&Q3vO2S3|g01_3f0f2Q3Fg01_eS3}g01`ES3~O2S40Q1nQ!s9%ef0f2O2Q3~O3dg01aQ!tJ%f1O3O4S41i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$BQ3Of0i2C7__arith!s<$Ci2D7__sat65!s7$Di2E!s7&6!s7$Ei2F!s7&7!s7$Fi2G!s7&8!s7$Gi2H!s7&9!s7$Hi2I5cstr1!s5$Ii2J!s5$0!s5$Ji2K4cstr!s4$Ki2L5ROOM!sC%L!v6%b0g01bVO2S42O4Q!#45$3NQ1MQ1O!#3r,MO2S43!yx$MQ2iO2Q!~R$Q!~M&3XQ3ZQ3[Q3]Q3^Q3`Q3bQ3eQ3fQ3hQ3jQ3kQ3lQ3mQ!ya$Q!y\/Q!yW&Q!yR&Q3r!x;,tQ!y>$Q3vQ!y4$Q3yQ!xw,MO!u'${O7Q3|Q4!u|%@!w[%!wR&43f!ug%C!w<%!w1%!v~%!vs%!vh%!v_%!vV%!vN%!vE&!v62!$Db'!v;-NO2S4!$=I$N!v;~!v;Ly!v3D4!v3fg01c<S45!v8%O2O6O6O6Q40Q1>g01c]!#;d$e8S46!#:{$O2S47g01eXS48!s9%f|p+01CO4Q1DQ47Q!s>'p!#^S$X!s-&!#9>&49O4Q1FQ47!#r[$p+01Df0O3g01f8p+01Ef1f}!#=P0@!#PT$p!#>y'p!#>v'fsf0frfRQ!#;{$!#9j$zO2S4!#y=%!#6S$]Q4:O1S4;Q!#?w$@!t[%<Q!#<33Q3TQ4:Q4;!#;r%4;!#Fw$@!s`,!#<4'!sp+O<fpO4S4=Q4<Q3!th$A!#<2,!s6&O2S4>!#<5/|!s;%?O1S4@!#;e+4?!s>%A!z%1gp!#bw$pO2S4B!#9~+IO2Q!#9s1K!sL&C!#9@14D!zj1?!zm3g01gUS4EQ1?f!tR$FQ!#8`+h3S4G!z|9!{;>g01hWS4H!y}$!~U%I!$0NE!s%/2!sVRV!$0qC!s$BS4!vs$!t|%rO2O3S4JQ3zg01i:S4K!s>$3O2S4L!}a&S4MQ22Q3uO1Q4MO8!}q;i2M4__x!#}_$MS4N!sq$TQ1XQ4I!t:$S4O!#sH$TQ4O!wK%P!#=c,MS4Qf0p+01GflO2!~dL!~^1!t'%}O2S4ReQ4Re!tR$sf}O2eQ!{-34>Q4@Q!zM24BQ!yd6!yg7i]S4S!|Z$!ym$2O2S4Tf!#5p'O4S4U!#5u'!ywVQ4L!wa%j;S4V!s7$!wg%!$P{%2S4W!z8-!$7o0!$7E0S4XO2S4YO3!xE+Z!xE+!tRAH!tX'!t75:Q!$Wi+O1S4[O2O3Q3zQ4W!t5&!yF=!y>%i2N4__x!#Jj$N!w0'Tf0Q1af1Q4XO!vt$\!y`%f1Q4[O2f!#ET-12M!s+$N!yR%M!yW%uO3!yW]1Xf}!t7$p+01DO2S4]eQ!s&&OCi2O3MU'!u$$Oi2P2m!s2%Pg01j^fx!#<Q^!y|4Q!#4V+!yX]!x%'^!#?{'S4^!~3,^!wkC!wZ,^!}u$f1!s0$!wI/f0!#PX$p+01CO2fy!}wNI!wL93Lg01l7O2eO2!#OZ&LO2!y:'!#UP$B!s%$9Q1AQ1EO1Q1>Q1t!#VV$uf1O1Q45Q46!s%'7Q1?!sh$!s'&S4_g01m[!$ak&f:f9Q1^g01oDf:!$]h$f4f3f9f8O8g020if8O1g022Of2O8S4`O2Q2hQ4_Q4`g0245!#=@$Q1QO2S4a!#T8$Q3IQ3J!yc%!#T1,O3O3e!#L\'000i2Q2m!$/d$Qi2R5frest!s5$Ri2S4lbfw!s4$Si2T2j!|B%Ti2U2j!#6t$Ui2V3fl!#MR$Vi2W3TOP!s3$Wi2X1!x<%Xi2Y2Fp!s2$Yg025[Q1QQ3KO2eg027?S4bQ3Q!{$$U!{1;!#=S3G!#=,%c!#=S+G!#=S4I!#PH64d!#6jDQ!#6Fcg027jS4e!#4H+S4f!{i,f!{iC!#4N0cf0!$]T$cf1!#4;:!#AU%G!#]y,p+01BO2O1S4gf8!#4PZO4Q3Qe!s&,!wiD4cQ!w'~!w'-Q3zQ!#:F%!#:6-!#:I%h!#9r,i!wA,i!wAQ!#8i'!#c/+!#4A&af!#cE-!#8p;IQ4gfv!#8n^3EQ1ap!#Gb$!uV,jO2e!#4f$Q4jO2S4keQ4k!wg]!#8WRg028Q!w}Vh!w}$!#Cu&!xRD4eg0295S4lQ!#Fv+eO2S4mQ11!$P,$!xW'O7S4n!xY,n!#9_G!$k7/!$9$+h!#oA'!sD,!}:'!sD&!#:/0!xZ$fu!#Dx\!t9/p!#N2'!xf&!#|&$4oeQ!s&&fk!}A~!}A5!#CE,4Z!|QP4\!|>-!#B?$!|9;Kp+01EfsO3S4p!ve[Tf{!|=&B!#CV'qeQ4qe!sB1!$o\$!|>~!|>2!#WWA!#G}9!s%?!$Zl&2?O1S4rO1!s$CS4sO2!}50S4t!xF,t!#BwHQ4s!#Mn'sf1!{n7Efr!#Mh_sf{O2S4ueQ4u!#Mh$jf{!ws~!wsR!#9q%l!s2$!#45$kO1O3S4v!vv+w!vv,w!#FoLm!#9T'm!vv7Kfq!vv^!{^&mO2S4xeQ!s&&S4y!#3P^?Q1DQ3og029XS4zg02:DS4{Q1?g02:mS4|!s1%;VS4}Q!s%'g02<5S4~!zT$50O1S51O1O2Q!s`$Q!s[$Q51O2S52!s4&4}Q!sV$2S53O3O3g02<TS54O2!xM'O3!xO,!#S-$!s+$!#R}%f3!#S>%3O2S55O4f!sM+Tf3!#SK+O4!#5bC!~>Wy!yI$KQ1?Q2=O2S56!yA'57!yA,!t$\!#3F%p!#g-+!#StG!te&!~m'O8O8!t[`4J!u],1;O2S58!t^3!#Gw[=@!#fO+S59!sw`58!#Dk+56Q!#WO,!s}+59O8!s$%!#;3Fi2Z4__x!$#/$ZQ!|',TQ1Nf2O2S5:Q3iQ5:!#KT-Q!#\,$2O2!#~c$f!%%\$Q1Tf4Q1af5!#:`%!sD&4!sD$!sg/!s+2!#<>'!s+$Z!#<D-Q4Cf3fjfpfsO7!#3IZ!~T%o!#3O%!%'[&S5;eQ!s&&S5<!$w_$!#<F~!#<FTW!#;>25=!xW,=!#;>I1W!#;>&1W!#;>8Hf|!#;>^1Wf~O2S5>eQ!s&&S5?Q4!#DG$Xf~Q1]Q51O1S5@O2S5A!#>nK:Q!#>]@S5B!uO&!t4$SO2S5CQ5BO2S5DQ3S!{3-?f0i2[1x!v8$!$8I$?!#80$=gQ1T!$cL$O1i2\1y!sJ$\!sP&5AQ5Cg02>E!|+-!s%+X!t$$!s{'!s19X!sS&3F!t?%>k!tJ+?NQ1X!tJ&4O2i2]1m!s]$]!s+$0f~f~!s^%f~O2Q5@Q1Sg02@2!#nt&!s%%]!s%$!tL9@!$'{+0O!xl$!uM%1Q1S!sA'SO2O<OBQ5!s%$!s;%5BO2O<!#@H~!#@HN!#e41SO2O3S5E!#99+!t}$!|3'F!|3,F!|3KXf0!s~$Q!yj-1!s8,!|C7{!|C[S5GO4!|+/4aO1!t7&e!s>,\!tj$QO2O2S5H!sD,5HQ1YO2efUfQ!#X#~!#X#Q!wj'4WO3S5IQ4eQ!#E/+5J!wZ,J!#\5Q!wc$f1O2S5K!#EB%!s:$1!#:?$L!#EL3!#\K4p+01Jfk!#Wu\c!#zj%A!$6G+5M!#Ek$5NeQ!s&'!wTW4NQ!#r1&Efj!#KG_Of{O2S5OeQ5O!#r1&{O2eS5Pf`f_ftf^f]fPf\f[fZfYg02@W!$<d$f{f~p!$;+&!$<B6CfyQ1HfxO1fM!#HGeQ4z!#G[%5!#Gd&53!#GY&~!~=%QO3Q!#GO@T!#G3'55!#G3P!#D=FW!#D2gW!#C9,8!#C97!s}:!#4u,!#DC@E!#sR1!#D'J!s+$!#C{,4PQ1Tf2Q1af3!#CH'TQ1Xf2!#5q33!s8$f4O2!#CXR!#6:$jfsf{O6!{R]5C!{R%ReQ!s&&S5SfLfNfO!#\P~!#\P>!#T'F!#fv4!#Xl4!%C01S5TO2!#ac+!#][[!sm$!#5~5Q!#]Kh!t,%S5UeQ!s&&S5VQ5PQ4yQ5<ODg02B7!#3s5A!$1e$!#3zC5?Q5GQ5De!s&$!xp$!#;M$Q!xf,BQ1?Q3L!ut$!$U6+fzf!$g=/!tI$!#[P%9fzO2S5W!#AO%;!$Un2y!#vL%!$OE1w!vi$+01!%PA$Q5MfyO2!tC1!$Ik%yO!$P-/S5X!tN'5WO2fp!sX&5!$P,$=fx!t%'BO2g02CY!sy,{!sy&z!sy1!vI$O2S5!sQ&!s6$!$3f-!|8%Z!$'_=!$H=&}O2S5[O1S5!$#2$NQ1]Q5[!u/%]!#u%5!$E}$S5^!sU%!s9$!#u%4L!#u%65_!#8n9!#8q3!#YN%0O2Q!#8cE!#Y4/2!#Y4%4O2O4f1Q55!#8jD!#X$a!#A?%!s+$5IQ4hO3S5`Q56!$'{%!#Vd$:!x~+a!#XIO5`Q3zQ!s[+!#8:Pi2^4__x4!s4$^!w91TQ1Nf3!#8/&!zQ$L!yz,f4O2!sD0f!s5&!sG/!#8S@!s+$^!$%9%=p!$+c$p!$o0$!$%K&E!s8%Ff=f:!#8lM!$%R5O3i2_2H!#~1$_f0O1Q5Wg02D3Q5YQ!{s?5\Q!{Q25^Q!zk<!#9#2!#@#+!z%G!xYAI!xY0S5b!#Gj+b!#=yX1TQ5K!#ZW$TQ5Lf3!#8_6!#=J-F!#3N%J!#Gj$Mf:O4!w]a!wW,!%0h8!$[x/xO1O2O1f0O6fcQ!#9F&OIp$1Di2`2LZ!s}$`i2a2H!$FQ$a!s+$4i2b3_H!#7|$bi2c3SS!%<=$c!%9h11!%:\4d4SSE!$+A$d!sT+1!sT;e2S!s2%e!sREf3_!zQ&f!sSC!s+$3!sLH5!sL?!v'%g4CKA'!s4$gi2h2CS!s2$hi2i3PCX!s3$ii2j3SO!wp%ji2k3DA!wu%ki2l3DA!vl%l!v_Em3DA!u]%m!tiEn3VS!zg%ni2o3PF!%@L$oi2p3FRX!s3$pi2q4RODF!s4$qi2r3CHD!s3$ri2s3RO!s3%si2t4STK!si%ti2u2I!s2%ui2v2H!%Bn$vi2w3DH!%Ai$wi2x2DA!s2$xi2y3F!%AI%yi2z2M!sK%zi2{3SS!y&%{i2|3S16!s3$|i2}3SP!yr%}i2~3GLO!s3$~i302!s2%30i312ST!s2$1i323Hn!v>$32i332Hn!s2$3i344ROO!tM$34i352SL!s2$5i362S!uY$36i372S!t~$37i382A!uK$38i393A6!y$$39i3:3CK!sL%:i3;2BY!s2$;i3<3D!tX&<i3=5slack!s5$=i3>1s!s1$>i3?1!s~%?i3@6canary!s6$@i3A2lo!s2$Ai3B5junkd!s5$Bi3C2d!uC%Ci3D1!tN%!wa%0i3E1!u9%Ei3F3usp!s3$!xA%]i3G2fc!s8$Gi3H1!s=$3Hi3I2t!w0$3Ii3J2t5!s2$Ji3K2t!ub%Ki3L2t!zg$3Li3M3s1!vz%Mi3N3s1!zT$3Ni3O2s9!s2$Oi3P2s8!s2$Pi3Q2s7!s2$Qi3R2s!t<%Ri3S2s!t<%Si3T2s!t<%Ti3U2s!t<%Ui3V2s!{|$3Vi3W2a!sn%Wi3X2a!sn%Xi3Y2a!sn%Yi3Z2a!sn%Zi3[2s!tw%[i3\2s!tv%\i3]2t!sz%]i3^2t!sJ%^i3_2t!sJ%_i3`2t!v]%`i3a2g!s2%ai3b2ra!s2$bo").
Qed.
End WithRIP.
