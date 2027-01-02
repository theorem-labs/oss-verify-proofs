(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]





 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrP.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import F_malloc_free MallocModel_B F_ntf_A F_ntf_B.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RMallocRep RMallocTree RMallocKit_B RMallocKit_B3.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import STree Malloc MallocCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_RF_ntf_A () := KReplay.lz_vm "#%<7I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00!sH<4list00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6Malloc6mstate00C!sob4aptrI!wO=Z00C:!t1VD17b2DP:R!t5%Rep5rmrep!t~W3Lib3Mem7mem_inv!t__5DPImg5psegs!tZW!vU&9!uM+9meta_slot!xb25Logic2eq!wkY!t742wz!sn^=F_m!s/$_free3sxvC56Stdlib6ZArith6BinInt1Z3pow!}Q>Z02!u`83and00!s|<2le!s{@1!s`>tC!#3S?7Z_to_bv!zgj:RSSP_GUARD!|lc7m!w5$d!snc<get_!z#$rec!|Q[4Step8rw_cells!xm=add!w6A;bv_unsigned!xB@3!wX_8RF_ntf_A:rntf_frame!uq[5Frame3stk!sh[8RunConst4ATOP!v[=sub!tsa:munch_reflK!#9;@2!#9[<prod!#<N-!sF81!#92cconc!tsB1!v+a5!v+$!twc9META_SIZE!wbbwmono!wb$!uMb!so$!|tAD!|t-_in_range!sYA:bv_modulus!#5bi;rregions_wf!syj9rmrep_ctx!swj=!sw%global!uom!s{$area!syk<!tv&roup!szrshadow!#8g[Exec3evt!tc_<!tc&Kit_B=rntf_ret_post!#@E^!s,%Model_B6aor_!svY3Lib6MState2MS!#9>amkRK!#IyB2!#9`[PropExec7seg_rom!#E-9x!#Jdd4area00C3!#3[$4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!#Jc=N00!#4g&7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!#Cxcs!#3:$!y6D!#<lc6NSLOTS!#=[caad!#Evc8AREA_HDR!#AO<mul!#Hnjrarea_conc!#SMc!#:|$00C!wu;3f!#3vX!#?e/s_!#<4%!xbdr_base!t|=sn!x:d;round_up_pg!src5r_len!y'<6moduloC!#P]7not!xMc5rkind!#Xsd6r_kindK!t]i3!uf88eq_ind_rK!#8=8q!#38X!#G$'!|L'9conc_!~S$!#8E-7is_Some!tL:x!tLZCommon7RunDraw:atop!#FG$I4!y&&9micromega:ZM!s1';!y?%!t4$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!#8b;3nat!sEC!t5L5!sOK7!vvN!tL76VarMap1t03!sD@2!sD@1I!sD?!xj75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#SX<uni!t\?4!~8$1!t|F4K!t|L1!z9>5PExpr!{VF3Op2!spG3!sIE!slF5K!v`A1!t~I3!sMI5!w6F5!xa<8B!sJ&!sH6!{n-CZ!sT$Checker_sou!y>?bool!#Yp>!sF$1!t@A=!t@0!sR6!|-&4find!#B3i@!#PW$meta_chunk!#9cg:!sv%ells!#Krcmeta!#ji_!#iy09sxv!#YJ%!sy];!s,%Kit_BAamo_al!#ZN&tro!z\F!}+F7!#Au;7div_mod!#HC<di!#lU<=mod_pos_bound!sMAneg!sM25!ty$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA3>pow!th$nonneg!#R^74True!#n,=:pow!sf&K!|{@!#;,/3!wyF7!t^85False00!#yb@3Sem;!y>-K!sT@5Instr6awidth!#dx\!#VO'6v_addi!#az@9bv_!#lI&!#}XB1!#cHA!#qN%_obligation_1!v?;?!s<2>!uy$!sE+=ov_read_bytes!#}hH4sext!#d`Dextract!#o0=N0!u,L6BvBase@le!tx%_to_word!x'[3Mem4sx32!{P<9add_assoc!#Jv76!#Jv$!tN[5Cells6c!uC$K!sk`4cell!#^V\3Mem3le4!sf_@sext!x_'_!ss^4Step@!#vJ&!zX%a!#QfW!v>30!w'g!#P9h2pw!#S@cm_prev!smfnex!#Z#c5m_mem!slc7m_avail!#T=hmeta!#3$_!xf%7cell_atI!#PS?0!t3a5csize!}7_2wa!#[T<of_nat!}I`D!#v0'!#9r&!$$\C6!sK&!tEZ!#<L'9b_adds!zeZ!sq$StepFast<sf_load_goal!std;sf_evt_step!#?WF5instr06!sRHmsize03K!#=#Htree02!sSO!#>nZ:fetch!|g$!#NKA2!t0Z8is_ecallI!vrM!#DMA7DecodeC:d!s-$_any!xld?sf_install!yj$K!udY>machine_result01I!#FgC4core00K!sOJ1!#C[H9bvmap_setI!#DxY!u@'!$A8]!w$07sf!$+A_!#3H'4v_or!#O3<lor!#J|D5alu64!}qHaluop09!u,d6alu_or!#3aM:!w:d8sf_congT!#8|[Exec8!#5m+!#n@6and!#4-[>ms_svc_pendingI!}+i0!t\Z4st!$Ga\!$%m%;lift!tW&!#7;Zinterp_eff!{0E4exec!ykND!~n[access_report00!#5/D3eff!#5-<!t=Q!#Rn[memory_!st%!#7{i3!snj2!$+:<!$Rd+!{2[@range_meets_vvar!#=VZstore_ok!sfZ<write_to_mem!#UuQ=Z_to_!#Uz&!#}e;4negbK!zNI6!sNJ7!#9:Eis_x!#]`E2w0!tCJ1!#4&a8step_gen!~nN5!sRG;branch_cond!#D8<!#?h06bv_eqb!#:bk1!#JNg!u?&p!#[L<sym!sB85proj!#\N<3eqb!#nB'4Bool!s'$>negb_false_iff!#O<<eqb_eq!x#NE!ykJ8!{0Flow32!{0G1!#Q,`!#[P'!#3[&_!#R#a>!so%!#az$4'!v}<8eqb!#ET_!t<%!u6+!#lT$!srZ!#U|$:!v$&!#V%]!vs%!$`=%!vr&!#ba%!#l{<!x1aA!x14!vpjwrite!vpa8cell_up!#gl\TacA!uN%lb_of!xU&!#9n:6length!t<fu!t<-!st^5dfact!sh_?!y[&tx!#wB%!sr^4ib!#J8$!zI68eq_trans!sD87f_equ!#Zr\!v&$ib!z[^3Tac9!v&+!sl_!#it+frame_h!$K-8or!$0D7;ZifyClasses7rew_iff!sMB5mkrel!w<9if!#T2%!siA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!#<V64Znat5Nat2Z9is!#{8<!$#;14!#{/E6!y4\Mem:!#3I$_le4!$$N<add_0_r!zD_6wds_okI!|__wdesc!#q/\!sj-1!uA_>!$f8$!#Ju$w!#<s\Frame;!$bI$!#9s_3Tac;stk!ta&!#8^[!$W8+!$#g$w!#kW@8bv_swrap!#^+H32!#^+M!$%{d7w!u:%!#FOM;!tCW!$R}/pu!$qu$!soc;m_set!$sZh3bi!$a#lD!$95$!u^'!$qd\!$7R7!#Bk+congr!$R]<ap!%#G_3le8!u'^!$8\-;le4_lor_!$|X>=pow_lt_!$ml$!#JB<lor_comm!#3Y[Cells;!#J@%ytes!spa8!#G@%f!|#dupd!|#\!w<6<!sv'_pu!$gMb6w0_lit!#3wc8alu_addi!#3xM8C;!}O]!$|#'7CANSEC28!$kT&!~Ml8rfree_fp!$mHm!sx&!x}o;ivs_cover!#6,X!sy6:sextw_sxv!%1Lh;wz!$x4'!#6-k;sx32_wz_sxv".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the frame of [nontrivial_free] (96 bytes): scratch [struct meta] image,
    saved canary, s3, s2, s1, s0, ra *)
Section CANSEC1. Context {rc : runConstT}.
Definition rntf_frame (junk : list byte) (s3 s2 s1 s0 ra : word) : list cell :=
  [CB 48 junk; C8 CAN; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** open a local footprint (munch over the meta slot of address [cq] + wmono) at the current memory *)
End CANSEC1.
Ltac rmeta_open cq MUq WMq :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(cq, cq + 40)]%Z mX) as MUq;
    pose proof (wmono_refl psegs mX) as WMq end.

(** close it: establish [rmrep st' mX] by [rmrep_put_meta_frame] from the updated chunk [CH] *)
Ltac rmeta_close MRold MSq MUq WMq CH st' MRnew :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRnew : rmrep st' mX)
      by (eapply rmrep_put_meta_frame; [exact MRold | exact MSq | exact MUq | exact WMq |];
          eapply rw_cells_congr; [ | | | exact CH]; [reflexivity | reflexivity | cbn; ftauto]);
    clear MUq WMq CH end.

(** derive the meta chunk of [q] from [MR : rmrep st m] *)
Ltac rmeta_chunk MR MSq CH :=
  pose proof (rmrep_meta_chunk _ _ _ MR MSq) as CH;
  rewrite ?meta_cells_put_meta in CH; unfold meta_cells in CH;
  rewrite ?get_meta_rec_put_same in CH;
  rewrite ?conc_put_meta, ?pw_put_meta in CH;
  cbn [m_prev m_next m_mem m_avail m_freed m_last_idx m_freeable m_sizeclass m_maplen meta_word meta0
       m_set_prev m_set_next m_set_mem m_set_avail m_set_freed Z.mul Z.add] in CH;
  rewrite ?meta_word_meta0 in CH; unfold pw in CH; cbn [oconc] in CH; unfold wz in CH.

(** common epilogue        : ld a0,0(s1) (canary) ; ld a3,48(sp) ; bne -> __stack_chk_fail ; mv a0,a2 ;
    ld ra,88 ; s0,80 ; s1,72 ; s2,64 ; s3,56 ; addi sp,96 ; ret *)
Section CANSEC2. Context {rc : runConstT}.
Lemma rntf_ret : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc
    (m0 m : word -> option byte) (W : list (Z * Z)) (junk : list byte) (raw s0o s1o s2o s3o : word) st st' (lo : Z),
  rmrep st' m -> mem_inv psegs m ->
  s1 = Z_to_bv 64 RSSP_GUARD ->
  rw_cells psegs m (bv_unsigned sp + -96) (rntf_frame junk s3o s2o s1o s0o raw) ->
  stk psegs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  munch ((bv_unsigned sp - 96, bv_unsigned sp) :: W) m0 m -> wmono psegs m0 m ->
  ivs_covered (rfree_fp st lo (bv_unsigned sp)) W ->
  evt psegs (rntf_ret_post raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m0 st' a2 a1)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_nontrivial_free + 0x3a8))) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros MR' MI S1 FR ST LO LOLE MU WM COV.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof MR' as (_ & _ & (_ & _ & _ & _ & GUARD) & _).
  unfold RSSP_GUARD, rntf_frame in *. atop_facts. subst s1.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp)]%Z m) as MUs. pose proof (wmono_refl psegs m) as WMs.
  st1. st1. st1. if_cases K; zify_cond K. { exfalso. apply K. reflexivity. }
  st1. st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR2 : rmrep st' mX)
      by (eapply rmrep_transport_high; [exact MR' | exact MUs | exact WMs | intros l h [E|[]]; inversion E; subst; atop_facts; lia]) end.
  clear MR' MUs WMs.
  release_frame FR ST (bv_unsigned sp).
  apply (rpres_except_of_munch_cov (rfree_fp st lo (bv_unsigned sp))) in MU; [|exact WM|].
  2:{ cbn [ivs_covered]. split; [|exact COV]. intros x Hx. apply rfree_fp_stack. lia. }
  finish.
Qed.

(** a_or(&g->freed_mask, self) and return {0,0}:
                                                                                                       
           sext.w a3,a3 ; bne a3,a0 ; li a2,0 ; li a1,0 ; -> 15980 *)
Lemma rntf_aor : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc
    (m : word -> option byte) (junk : list byte) (raw s0o s1o s2o s3o : word) st (g : aptr) (i lo : Z),
  rmrep st m -> mem_inv psegs m -> meta_slot st g ->
  a1 = wz (sxv (2 ^ i)) -> 0 <= i < 32 ->
  s1 = Z_to_bv 64 RSSP_GUARD ->
  0 <= m_freed (get_meta_rec st g) < 2^32 ->
  rw_cells psegs m (bv_unsigned sp + -96) (rntf_frame junk s3o s2o s1o s0o raw) ->
  stk psegs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt psegs (rntf_ret_post raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m (aor_st st g i) (wz 0) (wz 0))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 (Z_to_bv 64 (conc st g + 28)) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_nontrivial_free + 0x380))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RF_ntf_A ()) [] "#-qAp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%yg002;Q!tn$2gS1:!te$!t]&;O1S1<Q19O2S1=Q10Q11Q!tg%>O1S1?!sf%3LS1@!sD'!u4&AO1pB1!uy$Bg003nS1CQ1AO1S1D!tP54NS1Eg005WS1Fg006\S1GQ1Gg007:S1Hp,2rcf3f:O3g008GS1Ig009KS1Jf;O2g00:SS1Kf5f4!s4$;bS1LQ19fSg00<<S1Mg00=DS1Ng00>QS1Og00>nS1P!ue/Qf4O2O1O1!t4$?LS1Rg00?gS1Sg00@CS1Tf5O2S1Ug00@aS1Vf5Q1P!v0&WO2O2Q!tE%Wg00A=S1XQ18g00AcO2O3Q1RQ1SQ1Tg00C5S1Yg00D=S1Zf9f8O2O1S1[O2Q1VQ1[Q1OQ1QQ1WO2S1\O2!uL$EJS1]Q1JfAg00FPS1^g00FmS1_Q18f`!sJ$GWS1`!yz2Q1:!uZ+aO1S1bO1S1cO1S1dO1S1eO1S1f!se$H5S1g!w4%@f;f<f=f>f?O7O4g00IES1hQ1JfBf8Q1^Q!tF%aO2Q1fO2O4Q!vF$JGS1i!si$O1f9O2Q1Sf:g00KMS1j!sZ&cO2!vW$!tH$k!uU&KjS1lg00M3S1mg00MSS1nQ!xv$O2S1og00N3S1p!s9%Q!ss+dO2S1qQ1kO2Q1qO4Q1mQ1oQ!sO'g00NSS1rf>f=O2S1s!u1$sQ!xj&!s%%!{P$tO1S1u!vF%vO2!uj$OXS1wQ1oO1S1xO3O3S1yfE!t~$P8S1zQ1yfEfEO3Q1l!tG2Q1rf?f>O2S1{!tB${g00Q<S1|!vK%xO3S1}fFO2Q1zQ1}fFfF!z8$RFQ1JfG!t3$SOS1~!s5$fG!sC$TSQ18fgO2!ye+!u}&gO2S20!yW%20g00UFQ18O1O2O2f>Q!|S'BfI!zI$g00UoS21!s<%C!sv$g00WBS22!s:&fJ!sP'XSS23!s<%J!sP'YhS24!sP4[;S25!s7$2g00\OS26!s4%!s$'g00]cS27Q1Jg00^dS28!sk%IfjfifhfHfGfFfEfYfXfWfVfUfTfSfRfMfLfAfDfKg00`;S29fDfCfBO3Q1MQ1TO1!s-'OIg00aKS2:g00bMS2;fkQ!}A$!zs,j!zs'2!tB$gfffefdfcfbfaf`f_!sV-rfD!v=%P!|\-!|_+2<O1S2=O1S2>O1S2?!sz$^f]f\f[fZ!u<4QfPfOfNOOfM!t2'P!}_1:!s2-!s8+!s%%!zZ%2@O1!s$%S2AO1S2B!s4'C!s?,DO2S2EfLg00cOS2FQ19O1S2G!v]$d1S2HQ1JO1O7O3f0Q!xu'E!ym%!xp'FfM!#4e$!xk'M!sF&4!sF35!s2$2Q26!s/%!s$'fAQ1KfGfF!xg$e:S2IQ1FQ1FQ2Ig00eTS2JQ2JQ2I!|B'RQ1LQ1@Q2JO1g00f[S2K!sV$Jg00foS2LQ1Fg00gCg00gaS2Mg00h?S2N!~J%hXS2OO4S2Pg00i1Q2MQ2Ng00iRS2QQ1GQ2Og00j0O6S2RQ2JO4S2Sg00jNS2T!t7$PQ!s?+Uf2g00jgS2VfKO1O6g00koS2WQ2Jf1O2S2X!#7~%!}B&f0O2S2YQ1Vf0g00lQS2ZO2O2S2[!uN$FfJg00mXS2\f2Q1^g00n]S2]g00ofS2^Q1|f0!sW%_O2S2`O3O2O2i201kpB0120O2i212ar!s4$1O2i221a!s3$2Q!|d$Q!|_'Nfofnfm!|G$KfJ!zS4RfQfFfIfPQ29fIfHfG!|Z7Q2:Q2;fp!|P3o!|P,nfmflfk!}v&!|Z&!|P0IfHO2Q!|'&!|s+!|5;OOfRQ2EfQQ2GfPQ!zi1!yQ$Q!yL?Q!yG'Q2SQ2Uf2Q2VfMO1O6Q!wu'!wT+LQ!w%'!v|'!vv'!t4S3Q2VfN!t49MQ2\f3Q2_O2!t;7!w~2Rfsfrfq!#31&!vL4VfUfJfMfTQ29!xK%!w~>t!w~3s!w~,rfqfp!y;&!x-+!w~0MfL!w~,!#5{3!x-3OOfVQ2EfUQ2GfT!w~2!vgL5Q2VfP!vg9OQ2\f5!vg6!t&J6Q2VfQ!t&%!}z$2!#Bw&!t1+PQ2\f6!t14!wj2Vfwfvfu!#7}'!v83ZfYfNfQfXQ29!x7%!wj>x!wj3w!wj,vfuft!y#&!wr+!wj0QfP!wj,!};2!wr5OOfZQ2EfYQ2GfX!|j3!v]B8Q2VfS!v]-4!v]4RQ2\f8!v]-!sxA9Q2VfT!sx-5!#GP'!#6P&1O2S2aQ1Vf1Q!#6K$!t9&SQ2\f9Q1^Q2]Q!#69$1O!#9n$3O!#5c2Zf{fzfy!#3o'!vE3^f]fRfUf\Q29!#44%!ww=|!ww3{!ww,zfyfx!y4&!x#+!ww0UfT!ww,o!#6<8!x#,OOf^Q2Ef]Q2Gf\!ww3!vw<;Q2VfV!vw-7!vw44O2Q1Vf4!vt1VQ2\f<!vt04!vt-!sg&UQ1Vf5!s`1WQ2\f=!s`05!s`'!wT2^p+01@f~f}!#3H'!u}3bfafVfYf`Q29!#3e%!wW<p+01A!wZ2!t0$!w],~f}f|!xr&!we+!w]0YfX!w],s!#5s8!we,OOfbQ2EfaQ2Gf`!w]3!w%'7O2S2bQ1Vf7!vJ1ZQ2\f@!vJ08!vJ'g010C!vF%\fAf=fFf5O6Q2Ig011US2cQ2c!|d-c!xk%2MQ2cQ2L!#A#$Q2QQ2cO4S2dQ2T!s:3eg012^S2fQ2MQ1GfB!tC$3;S2gf]!yJ+c!#@[$h!yM&L!#LA%]fBO!#@I$14ES2if0O1g015LS2j!sv,S2k!#RR/Q2kO!#Ky'^Q2k!#Fv0!s%+7!#FA&!#FG&lO2g015iS2mg0175S2nf0!sA%o!#3d+Gg018;S2pQ2kQ2lO2Q1T!tL$g018[S2qQ1Lg0194S2rg01:<S2s!u/&;CS2tO3O1!sr$V!tz$!uK$!t+-Q2p!s;&!t'/!u@%!s=&!t[$!#RV&!x9&2S2u!s1'O2i231!#C=$3!#?E%!x8@dQ2eQ!wi+CO3Q2gf^!wd%!wZ3^!#Kh$!t\,j!s],S2v!wP2v!wP0v!uI%!vl0!uf$v!ub-!u>/!u9%!~02cp+01Ep+01Dp+01C!#9n'!|X3gfff[f^feQ29!#:3$!~6AF!~66E!~6+!t?,p+01B!~g$!#3b+!~O&!~E0^f]!~E,!#7O3!~O3OOfgQ2EffQ2Gfe!#@a2!x'KE!x'%`!x'9`!#N5$!x'5EO3S2w!x'2w!x'0w!x';w!x':!u$JF!u$%a!~k-1!tW+!u/'a!#Wb$!u/$1!u//FO3S2x!u/2x!u/0x!u/&mQ2nf!~I&y!u;3x!~%0Q!}|$Q2rQ2s!t>%!}m51!}m71!}m9!s=$!tB$!}m3!vK+!{J1gp+01Ip+01Hp+01G!#=A'!y[3kfjf_fbfiQ29!{o%!{JAJ!{J6I!{J0!t?%!{v$p!|w1!{^6!{V0bfa!{V,!#;H3!{^3OOfkQ2EfjQ2Gfi!#?T8!yN?H!yN%c!yN-3!yN4dfI!yN+4!yN/IO3S2z!yN2z!yN0z!yN/4!yN%{!xa3z!yN=4!yN94!yN74!yN9!s=${!yN@!ud/e!#^q$!sa$5!ud/JO3S2|!ud2|!ud0|!ud/!#jx$2}!tw3|!ud=5!ud95!ud75!ud9!s=$}!ud=!|22kp+01Mp+01Lp+01K!#An'!z73ofnfcfffmQ29!|W%!|2AN!|26M!|20!t?%p+01Jp!}_1p!|F;!|80ffe!|8+p!#9?7!|F5OOfoQ2EfnQ2Gfm!|>6!xq$gfL!xq+7!xq/LO3!xn2!s@'MO3S2~!x{0~!x{/8!x{$30!x63~!x{=8!x{98!x{78!x{98O1Q!tB%!x{:!u?5NO3S31!u?/31!u?/9!u?%2!tR231!u?=9!u?99!u?79!u?99O1Q!tB%!u?7!{:2op+01Qp+01Pp+01O!#>a&!y67sfrfgfjfqQ29!#?%%!{=@R!{=6Q!{=0!tB%p+01Np!|j1p!{Q;!{=0jfi!{=0!#92@!{Q5OOfsQ2EfrQ2Gfq!{I3!x[1P!#P2'!w/%!s>'QO3S33!xe/<!xe%4!xe33!xe=<!xe9<!xe7<!xe9<O1Q!tB%!xe8!u/5RO3S35!u//=!u/%6!u/35!u/==!u/9=!u/7=!u/9=O1Q!tB%!u/5!zl2sp+01Up+01Tp+01S!#=w&!xeCwfvfkfnfuQ29!#>K%!zx@V!zx6U!zx0!tN%p+01Rp!|P1p!{4;!zx0nfm!zx0!#7xFp!{4:OOfwQ2EfvQ2Gfu!{+6!xc-TO!zi0?O!#E+5!sR'UO!zp>@!xg9@!xg7@!xg9!s=$!tU$@!tU'!xp6!ti8V!ti?A!ti9A!ti7A!ti9A!ti+A!ti;!zY2wp+01Yp+01Xp+01W!#<:&!xFK!x;$ofrfyQ29!#<o%!zb@Z!zb6Y!zb0!tW%p+01Vp!|F1p!zv;!zb0rfq!zb0!#7EFp!zvFOOf{Q2EfzQ2Gfy!#??7!xZ/X!xZ?D!xZ9D!xZ7D!xZ9D!xZ+D!xZ<!tD2E!tD9E!tD7E!tD9E!tD+E!tD9!yv2{p+01]p+01\p+01[!#:g&!wZO@f~fsfvf}Q29!#;G%!yy@^!yy6]!yy0!tZ%p+01Zp!{f1p!z5;!yy0vfu!yy0!#6FFp!z5OO!sn$@Q2Ef~Q2Gf}!#X62!xD-G!xD9H!xD7H!xD9H!xD+H!xD:!t$/I!t$7I!t$9I!t$+I!t$7!yD1!uj$p+01ap+01`p+01_!#9&&p!w$N!#^-%wfzp+01BQ29!#9h%!yM@b!yM6a!yM0!t`%p+01^p!{=1p!ya;!yM0zfy!yM0!#51Fp!yaO!yM%DQ2!yk$CQ2!sB$B!#4Z2!x7'K!x77L!x79L!x7+L!x78!sl2M!sl9M!sl+M!sl5!x{5!x7$ep+01dp+01!s:$!#7C2p!vbN!#[k%{f~p+01FQ29!#8%%!y/@f!y/6e!y/0!tl,bp!z}1p!yC;!y/0~f}!y/0!#4?Fp!yCO!y/%H!y/&G!y/&F!#:c;ifO!x/9P!x/+P!x/5g01<KS37Q1FQ2\ff!sZ$!#p[&^O2O2S38O2S39Q1F!t<&1rp!}c$0O2!v'%!s5%g!s5&PQ1cO1S3:!sl$vf_!#4>$S3;O3i241gpB0124Q37!ss$!sg'BffO2S3<Q38O2!s@$LQ1Gf0Q!s^%51z!s^$5g01<iS3=!sc&3<!s+$!t;'^!t;'>O2!t#'Q39!u_$=!zF%ffQ38!tL$!#_m&WQ2cfQO2S3?!s;'g01>R!#qt%i261o!tK$6g01>g!#n1&L!sh2RO2Q2hO3i271x!sV$7fQQ3=!sM+3?O2O4!#a,;fO3Q2g!tr$O1O6fMO6O4O6p+01AfUO6!wE0!#9k%2Q3>O3g01?A!xB&!~5$S!#rw9!s%V:!s%:!sA>!s%-2<O1S3!$;r%S3AO1S3BO1S3!$;l'!s?%D!s5/!s$Y!{=/S3E!u{$!s8'!v,~!v,&:Q!u:gS3F!#7A$G!s%:mg01@OS3Gg01A;S3Hg01AgS3I!#wd$BPS3J!s1%C9!sW$`!$AZ$2S3Kg01CZS3L!sF%DCS3MQ!s%:g01DbS3N!tb%OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO2S3WO3Q!tX$Q!t3$Q3TO2S3X!s:1RO2S3Y!s:'J!s+$K!sC'!};$Z!sm'g01EAS3[!s1&j!uG$vO2S3\!sW'PO2S3]O3S3^!s9'NO2S3_O3!s$'g01FSS3`O2Q1mQ3GQ3H!tL'W!ti1UO2S3a!s:1SO2S3b!s:'Z!s/'[!s+$!tU+OO2S3c!uu3MQ!v`$2S3dQ3_O3S3e!te,Q!t`%wQ3GO1!s7$1C!s2$g01G?S3f!si$!s+,g01G]S3gQ1Gf6O2S3hf3g01H;S3iQ1GO1O4f2!sW'!sL$8O2f4Q!sD+S3jO4f1!sz/!sO&7O2S3kf8!sR,f8!sA&5O2S3lO4O4g01HYS3m!sH$g01I7S3ng01I[S3o!s;'JFS3pg01JeS3qQ3qg01KES3rg01KeS3sQ!sQ&Q3pQ!sG$Q!sB$LIS3t!uZ%M4S3uQ1GQ13O2S3vg01MWS3wg01N>S3x!u+$!sG$2<O2S3yQ!s:$g01NaS3z!sE$:O2S3{g01ODS3|!s9$!s?$!yR%}!sf&1aO2S3~!wV&4g01OgS40O7S41Q2FQ3qO1Q3n!u%7Q!u@9Q!u;$Q!ts/15O2S42!s4'tO2S43O3S44g01PGS45!sA'4O2S46O4Q40O7!tNa!uc%TO2S47g01PnS48Q42!t&h!uR/:Q14O1S49O2S4:!tF&2lO2S4;O3Q45Q43!tC&S4<!tF`47!su$:!u:hyQ3w!u@&42Q4:O!tt,=!t$Bg01QUS4>!u8[3~!u8'!tqA~Q48!x7'P!w0$!#9r$b!#8x'4?O2S4@!u0+A!v4b46Q!zK,!$_u%2S4B!w83!ur^v!t{+C!y|HvQ3}O3S4D!xj$!tX'O7O8!s$1g01R9!su,rO2S4Eg01R[f0f2Q3=g01SMS4Fg01SmS4GO2S4HQ1LQ!s9$TMf0f2O2Q4GO3dg01U!#<%$Tf1O3O4S4Ii284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;i2<4__x!$1h$<i2=4__x3!s4$=i2>4__x4!s4$>i2?4__x5!s4$?i2@4__x6!s4$@i2A4__x7!s4$Ai2B4__x8!s4$BQ1!#>m:!#Gi%1^f4!#GM/3!#GM$!#JE&f6f8O2f3O!$d#$Tf7O2!s@&9!~/$f:O2S4J!s:$Tf:O!$<0$Gf9Q1^f:f;!#v~/!$bN$Vf9Q4?!#@\$S!$e3$!sH,8!t-+8Q1vO2f9O2O2!$hz$!s+P12;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0!#Lw%TO!$08/iO3Q2ifTO1!#H'%EfiO2fa!#Dn+!#Jf$!sC&p+01DO2S4Kf2f3f8fDfHfLfYfwO@i2C7__arith!xz$C!uj+!sd&!#X7$O2S4L!uz'Q4L!u{$!#IH%O2g01UX!#SX'!t>$L!sb+Af~O6Q1]Q!#P6$LQ4Kg01W0S4M!sT$Q!#W|$!tt'!$cl$!s9$!#Vo%2g01X@S4Ng01YGS4O!$i]$!sC&S4P!#Jb+TQ1NQ4PO1S4Q!y2%4Q!$j3&PQ17O1S4RO2S4S!xV$4OQ1Y!$3N$!sh0!s;'S4T!sl&TQ!sY%g01ZZ!#Oj+!#Xp$O2S4UQ2?O2S4Vp-0!s%%!{H:!#CX1!#C0'Y!#C93]!s/'c!#CK3dO3Q!#Da-!#B|3!#Bz&Q!#Bu3Q3lf7!#Ao,7!s='kf3!#BZ,4W!#BZ4h!s_02!#BP%4O2O4O4Q!#BH%!#7r:!#7,94Cg01\3S4X!sE7f9O6!#8uD!t%;!sy9:O6!#7sA!#>k'!#9I%YQ45!#:z%3FO!#?}&!tfF!#Bu`44Q45Q4Y!#?%I!#@?D!#>kC!vhR;O6S4ZQ!#=`/!#<\]!#<2'!#Bu$!|]$[O3S4\!#?iG4\Q48g01\WS4]!sq$!#?t$QO2S4^Q18O3S4_!#=&9Q4EQ4I!#;u$!#;i$!#;`$!#;X$!#;P$!#;H$!#;@$!#;8$!#;0$!#;$&D4__p!#<2$Di2E4__p!#<2$Ei2F4__p!#<2$F!#3$BRQ2Y!#:o$Rf9Q1Sf2Q!#Sl&LQ1Gf2Q1^f5!#;e/!$Sr%S4`!#;h'7f9O2S4af4O2Q4J!sb&8Q1^f9f:O2O3S4bQ1Rf?Q1Vf8Q!#B}$c!#;;,!sl$!wN&d!#5^%d!#5^%!#;:{D!s+$E!s+$F!$,A&ffO2Q!#Xp%!#6y&!#bS%2S4e!#:''G!#}T'Y!#;w0nO3S4fQ2ifY!#;z'JfnO2ff!#Yj,4ef5f6f7f8fIfQf^OA!#;Y%!#a01IfmO2S4g!wI0e!wG%hO!#aB+Q2pQ1^f0!vb$Q1P!#KD%iO!#cx$!x|$5!t',2ifX!u'/mO3O2S4j!sv2!sy%!tI/f!tI%k!#f^%Q!t02g01]:S4l!sb%Q4jQ!tt$!sQ,!#rH$1GQ4i!s]$S4mO1!#`K&^!s%&!vZ&4fO2Q!t9+S4n!sB$^Q4ig01][S4oQ4n!s}$O2Q2p!s3,O3!x~%g01^8S4!s@+!#mA%4iO2S4q!z;,!ub'!tJ&Z!v8/o!$37$!uy-g!{g%!tc&r!su&s!zt&s!tR&!tP,_S4tQ!sN&!sI$!up$!#t2&4i!tM3[!tM/p!tM4h!tM0u!tM&vO2Q1SQ4v!t&$!tM-_FS4wQ!sN&Q4m!wE'o!tB0\!tB/q!tB4i!tB0x!xd/!t5'lS4yQ!sA'!t5+!uQ2]!t5/r!t54j!t50z!sr&z!t5'Q4oQ!s<'!t&5^!t&/s!t&4k!t&-!si+4lQ2if_!#m2&!z[+2l!z[&{O1S4|!s<'if`O1!t=$^Q2lQ4o!s9'2l!zB'!s70!u/,!s?0!#t`&lO2S4}!zE02ifa!sL&S4~!yF&!$Ah$!xB'Q4t!sM/Q1V!t}&2S5!$`g$!s7$!ss%b!ss'51!y7%51!y70Q4w!sM/Q4{!y6,2ifcO!#pD,!sX'y!s@0!sX+!t?%d!vj+!s2$!x%/!sD/!sV+e!s8-4l!x/,{!$,E&!wD,!sA'|O3S52!wM052!wI-!s3+!wE/!s;&Q!w63!s{'}O3S5!tA%S5!$hF$Q54!w?4!sI&Q!w03!sm'~O3S5!$<W$S56!w9&6!w94!sI&!w51!sj&p+01@O3S57!wA7!s<'!w=0!s`-AO3S58!ts&8!wE/!s<'!sZ5B!$1Q'Gg01`RS59!%7A&!zi&1QO2S5:!#=B&WO2S5;!sB'\!#=90!sK'!sY$<g01a:S5=g01aVS5>!t#%f!y/$0000i2G2H!$~\$GQ5<Q5=!sf'!s}/!sC$!tc$4RO2Q!tX+!s4$!#7{%S!tU2!ss%!t@%4R!t@,!t:6!sb0!t:+p+01`!t<-p!$%w&!um%!#O~&bO2S5?!tK=p+01c!tM@!sq+cO2S5@!tZ1!#CB<!#OM/g01b:S5A!#mR3a!#k?+!s:+X!s:,!#Oq4!sL+]O3!s4-c!#Oh/!t7,!#m='a!sg4Y!t5,!#Pw-d!#PX-HQ3eQ3`!#7C%!#PbG!#O|$f:Q3h!#lE-!#kz,9O2S5Bf5!#PP,:!s2,!#P{4jf:Q3k!sL%!ss4:O2!sd/!#Qp-!#QBF!#dY;bfS5C!#L/U;Q3wQ47!#J{&6S5D!#N%+!s`@3!#fY+!#lh$4;!#Q7+49O!$dn$!s8&!{=$E!#f|'O8!#PnC!s=9!tlL:!tl=2!tl4:Q1aO1S5FO2S5G!tte!#PBC!#h?&4iO2S5H!#fwI!#fJCvQ48Q!su+!w,_!yaV5H!ya2!wpI!wj&!s+-4:Q4!~+$!s:%{!x/&3}Q3y!~G&4[O!z=45H!x=-5!xO'v!x<O!uU@G!uU0!sraE!srP!#W@\!#mj+!#XW9<O6S5I!tQ/!ywB!xQ0!#W/q!s+$Bi2H4__x9!s4$Hi2I5__x1!#;0$I!s+$D!#:dD4{g01cJS5J!#;D$S5K!#VF%5!#Cq'f:O2S5Lf6!#Cb,!sM15Lf8!#D#-!#OK+!#l/%f3!#N^/Q4mQ!t@'!#Q<1f7!#kP$!#Jb,6!#Jb-!#QB&f;O2!%3,$!sm/f:!#J`$5MQ5MQ1RQ2bf@O!#YM&7!#C\,!s+J!#l;O!s+$H!s+$I!#X9$f0Q!$;~$cQ1WO2f8f?fFf>f7!#D8/J!#l[$t!#lC%!#@I$Ef=fDfJfKfTf`p+01]OB!#WS$i2J7__sat14!s7$Ji2K!s7&5!s7$Ki2L!s7&6!s7$Li2M!s7&7!s7$Mi2N!s7&!zB%Ni2O!s7&!zM%Oi2P2r1!s2$Pi2Q2q!s2%Qi2R3H13!s3$Ri2S3H12!s3$Si2T3H1!sM%Ti2U3H10!s3$Ui2V2H!s~%Vi2W2r!s>%Wi2X2q!s2%Xi2Y2H!t[%Yi2Z2H!tx%Zi2[2H!u=%[i2\2H!uZ%\i2]2H!uw%]!s+$3i2^1q!s1$^i2_2H!tr%_i2`2H!tq%`i2a2H!tp%ai2b2H!tK%bi2c1H!s1$cQ4gfPO6Q4Uf6O6O3Q!#w:&cgS5Ng01dUS5O!$Ao%4VO!#wL&Q37Q19Q1MQ1N!#E2+H!%[?$Q19!$E-4Pp+021p+020p+01op!$Ax9!$IgJ!$Bu+Hp!$BW&RQ29p!$Bd1!$E=5S5P!$E@'22!$E@421O!$E@&S5Q!u%1np+01mp+01lp+01kp+01jp+01if!sK$gp!$F<1r!t_,O2S5R!#Vw$5SO2S5!u:$!$H:1!$FLKp!$F3:!$EO$T!$EO%S!$EO%R!$EO-i2d2a!#fY$d!x9%g01eBS5U!u0,4e!ty&VO2S5Wg01fJQ11Q1bO1S5Xg01g2S5YQ5XQ1Tg01gUS5Z!s4%O2O3S5[O2S5\O2S5]!yB$LQ1@!%SG$5^!s1$DQ5^g01hHS5_!#vL%Rf0Q3QO4Q2W!tc%iMS5`Q1>Q18g01j8S5a!s1&aS5bQ1>g01k?S5cf0O1O4O3S5dO2S5eQ2Gi2e2bsn10112700021112e00!t'+l?S5f!y-$Y!$|4%5gO1S5hO2S5iO3i2f1b!vD$fS5j!{Z'!v?'5VQ5\!{x$5jg01m@S5k!vT%Q!$I7$LQ1GQ5V!sR&!v5%g01mcS5l!sA$SQ1GQ1LQ!v--Q!v%+S!t8%f0O2S5m!v4%!uM$!uG;Q!uB+!${j$5nO1S5oO2S5pO!#et-@Q1DO1S5q!s^$Dg01n?S5rg01oDS5sQ!u{%tO1O2Q5q!to2f0!tT<!t5+6!vI&5h!xg&5^!tq%!uC%u!sP,fQ3=!ul$iO2Q!xW'Q!xR$Q!xM$Q5cg020IS5v!tf$!xS%g021IS5w!s9%6!vS,RQ5T!vI$g022VS5x!s>,RQ1mg023dS5yg024iS5zg025nS5{p+01Kg0276S5|!%%=$O1Q1mQ5yQ5zQ!sG,8=S5}!sG?9DS5~!sG3sQ1Mg02:JS60!z#%!sB,t!sl,!sK$;RS61!sK,wQ5y!$?E$!s$'S62Q!$D#<!s%CVO1!s$GS63Q5tQ3QQ5Tf5!$Lr%5yO1Q2W!u,%O2S64!#?S%!sA%g02<aS65Q62Q63O2Q64O3eQ3=g02=gS66!$DM$67Q1LQ!s4$g02>FS68Q!z'$!sR$!}O$2?JS69!|F$Rg02@IS6:Q63O1S6;O2O1S6<!tH&9Q5TQ6<O3eO<O6!sX$S!|x$f0O!#<5$c!#8-1Q5WO2!}o&S6=g02@iS6>!~++6!}G<QQ6=!}=P3!vl&2S6?O3e!t#>5]!t#A!sf$g02B;S6@!u;%Q5`Q5!uP$5[O3S6AO3S6Bg02B`!sD$X!s>$!uE'g02Ck!u>,BQ3Q!tT$d!}<$eS6CO5S6DQ!tw/!s5$Q5^e!|~$E9S6EQ1JQ5P!#<$'!#;cL!#>h2I!#>h$S6Fp!#;{+!#;V~!#;V<Q5YQ1>!$=<&:!$PB92!sA-:Q2>!|=3G!|P5HQ5ZQ1>Q6HO2O3S6Ig02FFg02G2Q4G!tE$<!tE$tO1S6J!sT$!s7$!ss$!sY$K!sL,2=O1S6L!sL&6LO2O3Q5[O5S6MQ4iQ2:g02G^S6NQ19Q!s+@g02HK!#<x$6O!zs%!vG%2Q6O!#<j&p!$_X$S6P!s;2lO2S6Q!sv'!sf-]!sf&S6R!sV-20O2S6S!tT1!s\-a!s\+T!|N&6FO2!sO6Y!sO+UO4!t//!~#$V!uc7!sd-c!sd+W!s;,j!t78[!sQ+XO4S6Y!s@,nO2S6Z!t2<_!s_+[!s;,fO2S6\!sT6W!sT+]!#`t%2G!w~=!s_-d!s_+^!s;,k!uA8\!sQ+_O4S6`!s@,oO2S6a!t2<`!s_+b!s;,gO2S6c!sT6X!sT+dO4O4S6e!sB%Q5Q!te,!t8:b!sb+fQ5i!sG6Z!sG+g!zE/mO2S6h!s}<^!s\+i!tZ'T!vA8V!sO+j!wM%O4p+01T!#9,&!%t^,!%rx+O2S6kp!#H+8S6l!#;v%1?O1S6m!t:$?Q6IO2S6n!#:W$6mg02I8S6oQ1JQ2EO2Q6nO3dQ3=Q4Fg02J:S6pO2S6q!#NQ&2JZS6rQ6IO1Q6p!sR&1@Q1ng02KZS6sQ1GO2S6tO1S6uQ2WQ6tQ1pQ!s?$Q6MQ4iO4O2S6v!tR&ug02LFS6w!s{&vO3dg02M!#Ny$!uF%!uS%!#9k%TQ6AO3Q3QQ6C!#Cc$g02NHS6x!tT%OPS6yQ1BO2S6z!tI$yQ1Bg02P9S6{g02PbS6|Q1<!wK$Kf0!{V=!s+%jQ6\!#4,$6hQ6i!~T/!wJ$}!sO'f!xS&!#9]1J!#>l$~O1S70O2Q6g!z^$71!sn,3O2S72Q6eO4S73!}:B!#5c%S74Q6QQ6RO4S75Q!#54+T!yn,hO2S76Q!#4[$S77!to'!#P{32!#P{'O2S78!sq'YQ!#3p+[!sc4rp!$n0'O2S79!$o/%S7:O2S7;Q6]O4S7<!{8&5p+01U!x4&2E!#T}&iO2S7=O3!{V%2G!sN%SO4!%WD%7Q6xg02QRS7>Q6lO2S7?f0g02RYQ7?O1O;!#U]0!#M[%O1S7@Q!#UZ6Q!uf$!#U_0!$pY6!#>,J!$qV+Ip!v-'S!#UZ%!$qE,!#UZ77AQ2:!w#&!xf/77Q!wK,!s+%WQ5uQ6XO4Q6ZQ!vs'!tN$Q!~d%T!~d&S!#Sj-!#LN&!#Sd$2SbQ7@Q6FO2S7BQ!#Rn%9f0!wS%g02ThS7C!#Ez%!vo+!#O0$7DO1S7EO2S7F!sH&70O2S7G!xc%H!#Md-!y>+!st+7@O2!s1&6F!z#'I!#Gh'7IQ7I!#C}%19Q7B!s5%g02UES7Jg02UmS7K!u5&3S7Lg02VY!uE'!$o>%9Q7LQ7IQ19eO3Q!#DY$7A!w#K!{F%!uY%M!w20S7N!w5D!#CI9!#CU1!sA8!s+2;O1S7OO1S7P!#CO'7Q!#Cb37R!s95S!#Cu%7SO2O3S7Tg02WaQ7!#CJ,1bO1S7U!#Cp+!sn$2O3!sI&!#D3-!tD$!sA,1PQ!tf%V!sI&7V!t5%WO4S7X!#D0$!w46!s8&!#4S5Q7HO2!#4N%Q78Q!w-/!#;B2!vb-2BO1S7YO1S7ZO1S7[!ux,\O2S7]!{w:Q3=Q!#;R'7TO2S7^!#;R&Q!#;M$6kO2Q7^O3dQ!#;=&Q6rQ7T!#;8-!#:x4!ut$O4O2S7_!#:x&Q6w!s^%7_!#:s$XMS7`!|&$9Q6xQ7>!vM,!s+<]Q6c!#9t%ZQ6[O4Q!#E=+W!#9g8KO2O1S7aO1S7bO2!{0$S7cO4S7d!#9j+!tz$eQ77O4S7f!#9jB!#;H$S7g!#;K&S7hQ!#;A-5u!#:w%!#9Z;3!#9Z/i!t11^!uA1Yf6!x=%jO1S7kO2S7lQ6_O4Q!#D^+b!#:/8!#fD$O2S7m!#:/'nO2S7oQ!#DH%7p!y{'VQ!yA%U!yA&!&$x-2i2g1tpB012gQ7JQ7KQ7EQ70O3Q7Hf0O!$DS&7DQ1G!#9]4R!ui$!#9b/!%'=7!#PiJ!%+:+Jp!u\'T!#9]%!%+%,!#9]8q!}N-!xY4!x72!vs/7Cf0!#7f&b!x$%!#@O'Q7iQ!vhI!$G{06~!vN,!tg^Q7j!&5u$!t_]g02YWS7r!#8t%!#4iR!tX,DQ6~!tY'!#4y/S7sO4S7t!tW%!#4E;S7u!tL$!#El&!#6l'5FO1S7v!#77+1:!#9<6!#9E-!#V:37PO1S7w!#8z4x!s95y!#UJ%7zQ5oQ7t!#C;&!#KM4!#6q-{O2S7|!uR%7;!uR4}g02Z]S7~!#[L'[8S80Q7uO1Q2GO3Q1Lg02\>S81Q7>O1g02]FS82!w^$uO2S83!#6,%7}O2S84O3!#f0%2GO2S8!yp$!sb,^BS86!tO'g02_MS87Q1Jg02`OS88Q7=g02a6Q5OQ4GQ4GQ7z!#;B&L!#;B,x!v'&89O5S8:Q6{Q!x85O5S8;!#F<$SO3O2!tV'Q1L!s1'f0!#8;,!xQ'7z!#`1+!#5A$8<O1!{q\Q7aO2O2S8=!{u4S8>O4S8?!x:%VQ!wp%UQ7o!{}32S8@O3i2h1m!|/$hQ37Q4F!vC$F!uG-Q81Q6z!s4-g02abS8AQ6zO1S8B!sG%O1S8Cg02biS8DQ1!s<$8BO1S8!$VH$h!s+$gQ!sC&DQ8Ef1Q6xQ8Bg02cQS8FQ!#O$,f0f1O4Q1wg02dXS8!%%#$2g02e]S8H!t%&Ig02feS8J!s6&KQ8IQ8KQ8K!#cz%8E!#cz$f3f1Q2MQ66f2Q3Ng02gmS8LQ66f0Q3NQ!s1e3NQ3Ui2i2p5i2j2p6n0112i00031012j!s'$00Q3Qi2k2p4!sE$k!sE'i!s'$00Q3Oi2l2p3!sE$l!sE'k!s'$00Q3!%+N$i2m2p2!sJ$m!sJ'l!s'$00Q3Ni2n2p1!sE$n!sE'm!s'$!sE&o2p0!sE$o!sE'n!s'$!sE&p1p!sD$p!sD'o1!sR%S8Mi2q1n!sD$q0002001112pS8NO4!xa%Q8Ef6f1!#p`'f3Q!#v%'1f4O2!xc%Q!x^%!y]$Q6zf0f1i2r<access_valuei2s?!s6%ed_range!#vX%200012012r12sS8OQ1mQ1n!|<$6O2S8PQ1p!s4%f3!xd&4!wu$M!u/4O4!tQ&1CQ8GO1f0f0!t36O3O3O2S8Q!yt$Ii2t6report!#jX+31112t0000Q4FQ8Eg02hRS8RQ1Jf1Q8NO3!z[%n010!s#$20000!#k@31!sd+iZS8SQ1Jf4f2!u<&3!u<:S8T!wE10g02jZS8Uf4f2g02k^S8VQ8TQ1_f3!&;t%3O2Q!uG'!u=8!tz0100i2u1ci2v1v!tO$g00081112u10!s':3112q1221204!s1+v12!$5[$h!#BM$i2wCinterp_eff_!x`&sp?1!wH$wS8W!v2$Dg02l[S8X!&1v$2m9S8YQ6{Q8?!#>A2O5!sH%aS8ZQ1>Q4F!#Rp$nIS8[Q89O1S8\g02o1S8]Q7n!wZ1S8^Q1?g02oVS8_Q6{Q6yQ1=Q4FQ6yQ8[Q7zO1S8`!s@$!#7],!s+6dQ76!#IF%aQ6bO4Q7!#aH'^!#IF8LO2O1S8aO1O2Q6_O4S8bO4S8c!#IC+5O2S8d!#8{=p+01iO2S8e!#8m%!#fiC!#K=1S8f!#K@6!#U;'NQ1Yf7!#:h$gQ8!#:,%h!#KE%!#J5=4!#J5,!#;:0!sZ+MQ8gO1S8!u7$jQ6RO4!#Bn;!#I~'!#Zh$O2S8k!#I~&8lO2S8m!#C'%O4S8nO4S8op+01W!#]0%7]Q7=O3S8p!yY%2GO5!xE$!#=P-!#~b%f0O3S8qQ8o!#<K$WQ!s\/!|901S8rf4i2x6c_regsi2y7c_f!s1%z4c_pci2{6c_fcsri2|!sM$s!|e%u00015012x12y12z12{12|!zA&8rf3!sLC9Q8rf2!sLC?Q8rf1!sL?!w-%!|I$Q8\Q8]Q8l!|71O2O5O!$1J$vO3!ux1p+01T!#8;$6zQ8OO2S8sQ8J!#>i%tQ8H!s1&u!#4'$3!#4'01n!#>G$!#B67yQ1=f1f4!vODf1!vNFf1!vMFf1!vLA6yQ5^f1f0!sK>f0!#Q$0}6resulti2~2m'n200112}00012112u12~S8vQ8J!#BX%H!s-$!vL2}!vL$8@!#a4-!$05&Q5rQ5sQ5nO1S8w!$0',!#Ca:Q8BQ8C!#Ar'!w:%!#=B'!#Bz&!|/4d!{z-!#EG$VQ8m!#Jm%!&k^$!#=&,Q8l!$#a$1wQ!#C^$S8xO3O2!#;@$Q8RQ1JQ7nQ3Q!#;zK8sQ8tQ!ya:!vbS!$2j'oQ!#dc$!v?'!#IO6f0Q!#H<G!wi0=!w:,4!$3L<Q5v!x&$!$3G$Q5w!s4%!$3B,SQ7:!$'M%x!s9,9!$2D2LQ5|!&2Z$!$2`4LQ5}!sB>~!sB3sQ1MQ60!#gM$!s=+8w!$2r-Q61!sF,!$2m58yQ63Q8wQ3QQ7:f6!$1c48wO2S8z!$1c/Q65Q!s`$O2Q8zO3eQ!$1N,Q68Q!{I$!$1I&Q!$1D$79Q!$17%8{!#hM+:Q8{!$17'!{uD!#?f&Q8XQ4GO1Q8YQ8;O1Q!#?C,!#5x%7:!zi1Q1?Q!#?%5`!#@E-!#9<$U!#9r78q!yt-!sO/!#9e2|!#5cEQ8|!#94G|!#94G|!#94F8^!#8rBSO2!}ti4O3eQ5NQ5OQ7:O2f2O6Q83g030>S8}Q1JQ!#Z8A!#lA3!#kx07yO!#Y828~!#kG%8~O2O3S90Q8:Q4i!#hG/90O2S91!#hG17]O2Q91!#hG290!#hG@!t,$O4O2S92!#hG-!s^$92O3dO>O6O!%cp$9Q7EQ!#uk'!#_d-!#BQ%dQ7e!s2'!#^205u!#Am'Q2GQ8>!#_M'!#58;!#53&!#q>1!t,&1!#Fw,`!#fU/7M!#f$%!t9%7sO4S93!t4&!#\V8!$5V<!#q#=!s/'!&vD$S94!x=3!xM495!xM&95!xM%6g031FS97g0322S98!#\7%!#`B-!s~$!#pn56J!s<+1!#`x$99Q!#qO$!s/$!t0%:O4S9;!#pi%!u|'!#3g%Xg032dS9<Q18Q7EQ7EO3O1S9=!#pJ9:Q7YO1S9>O1S9?!uL,@O2S9A!s[7:Q7ZO1S9B!sS,CO2S9D!#M619E!w]8!#q$196O2S9F!{_3|O2Q9F!{_46!{_A!v3$!{_%G!{_06O1Q9!%M[$33QS9H!ym$!#p}6!{U>7l!$%l&9I!{X,S9J!{[$!$S,$!#=l7i301ypB0130!wm&9=!#Jy&|Q5`Q99Q18Q9:O3O3!s?,7=!#5a2Q9Eg034[S9KQ9=Q7{Q9@Q9CQ4iQ99Q9:Q!%n<$!x'%L!s4'CO2O9O4g035iS9MQ4F!tN$pg036ES9N!v~&!yQ$6`S9OQ7FQ7FO2S9P!w6&S9Q!sL&9O!#lk&kO2S9RQ9RO2S9SQ4G!$`S-4FQ9P!$YH$!t+'Q9S!st&!sM%g037=S9TQ!t4$!$cR%R!t5+f1f0!$Z3&!$a/$2f1O3S9U!$aa/1f0!t2+9O!sJ$2!tZ-S9VQ9U!sF,3!%SV'!tS,_!t9%f0n20!w5'1!{&$!$yi&!#W&$qS9W!tv&9V!#c5,qS9Xf0Q!v&$!sF$!$w/$!$w,+g!tw$O2S9Y!$uH+!$hHD!%W='!$h:@S9Z!tD$!v,$0f0!uQ$!s>$[!#q`'8iO2O!$^p$CO!$_8$cO4Q9Qe!v9'=!w`$eO4!||'pQ9=O3Q5l!s4&4F!#u#4Sp+024!#u+/!%yC7!$FoJ!$F[+Kp!#T]&U!#u#%!$_5,O!%|Q9!}~/8cQ!#XK:8j!$6-&9\!}~&nO4S9!tV$W!}X%f0Q9AQ!#5&2p!#K{%!tf&!#:t3!#s>%qQ2:Q!~u&Q9Dp!~v9S9^!#~&G!#Wp/TO2S9_O2S9`!#~@37cO4Q7eQ!#4L-!tR%!#qb4!#7d-aO2S9b!uJ&GQ8!$4+$!#GA&m!#GA&9cQ5vQ8=O1S9dO3S9!&cw,S9fQ!#r'&Q80Q9^!#q~+!#GQ+2Q1JQ9^O2S9g!#6|%9fO2S9hO3Q!#qi/Q!#qd+Q8!z4$!#qZ%38?!#qZ+!#uj'3@O1S9i!#uj0:!#>#3!#>0-!#>N6!%x]&!v5%j!s3/k!s3,!s9'l!#rj%9m!#s05!sW$!sD$n!#>=&!$0,,!t&$!sD$oO6S9pQ6{!yF6O5S9q!$:d%!#sNF!y_AdQ!yI+!#bC+8bO4Q8dQ!{o1r!{o%!y&%V!y&,U!y&&8k!y&+s!y&$hO1S9tO3S9!&Gb-2S9v!|%&!#s=K!#Mc4f0!#Mb$6{Q!}X'!vA%!#V<$O!#j%$D!#:7+8l!$8d'!#AJ%[Q9nO1S9w!#]56S9xO2O2g038kS9yQ1>Q9xg039SS9z!sh-oO1S9{!sh$h!#]w11Q8_Q!#fv'9mO1S9|!u#/!#=i$9D!#a}$9}!vv'O5S9~!#gGG!#M?%]O2S:0!x5H!vI&!t:-!#?20O1O4S:!#QU&9xQ1?Q!uu%!#@1%!vL$!#do1!$,z$O2S:!&3%&S:3!v+1f0!v+,!u|%!uSBUQ8e!uH&SQ6T!#4r$!sB%!#fm-!#it-M!z;$:!&em$6RO4S:5!$Gj-6O2S:6!sk&!#hs8!$2r&!&^h$:7O1O2S:8!#hh%S:9!#j'C!#kzE!#j$&:7Q:4!vL%:!#kv%!#it=5!#it;gQ:8!$JM$!#~84:3!#}}'O4S:;!xp%X!xp&W!#V7+!wTC!su$g03:;O2S:<!wa4!w1$:6Q!vA'!t99!z'5!#U4&S:=i312okn01131!sI'!#UK4U!#UKi!#44'f!#44Yf0Q:1Q:=!u#1!tq}1DQ9dQ1D!tqF!#d;%S!#`f%U!#de'!#ei:!#8'4O5S:>!#80'8lf0O3O4Q!#eD%!#x,2!ueli321lpB0132!w]R!uj$!#hD:!uA0Q9tO3S:?!uE~!uE'!#f3+1B!#Ay'7nQ9dO3S:!%-<&BQ9eQ:@!#G~$1BQ9uQ1BQ!#gc7!}]C!#=d'!}PAS:A!}S&b!}S'!#mw0!tA,!sP5!u?&V!#>6%:2!#>6&:BQ5vQ::O1O3!ss/!#j:+!#i3+9vO2Q:?!$nw,!zm+T!#l/%4g03:`!s;,m!#h22MQ5|f6!#hN8MQ5}!sB>~!sB3!#hj&6!#CO$!s=,8<O1S:C!#hr2!sN+!#hr5:DQ63Q:CQ3QQ7nf7!#hr4:CO2S:E!#hr3!s`$O2Q:E!#hr5:C!#hr-9c!#hb+nQ9c!#hb&8VQ3QQ1_Q1>Q9zQ8=!u^$2g03<2!s4%6!#3HTT!#>=/!$%'3:F!#3e=!#>3-!#FM'}!}C%!#9uI]Q!#@m'!#LGF!t+/!#ic1:!#L8+:F!vJ3!uZ&!#CU$=!#CU2S:H!$-z%!#tD3!uv'!#tD'!#3\}hO3e!#FU+:FO2S:IQ:I!xQ$=>Q:I!xQJ!#nY69q!#G`47nO2!t-$!#D7%:FQ:HQ8_Q:GO1O4!#DY%:F!#DY+9x!#Cu1!#FMI!#?='!#FBd!#mK,!#?4?T!#=Ajh!#mY,nO2f3O6Q9gQ!#mT$!#ULA!#mTA9l!#Pu3:!#gA$>Q:JO2O3S:KQ9p!#mT2:KO2S:L!#ds19DO2Q:L!#ds2:K!#dsAp!#ds&:M!#ds-!s^$:M!#mT'g03=!#7Z/:Df7O5!%`q+7mO!&+w&7mQ6:g03>lS:NQ:!&gL&!&&J&3@5!#@O'9sQ5s!#Pa$:Op+01Ig03AGS:Pg03Ac!#@w+k!#8;2NQ5|f7!#8W8NQ5}!sB>~!sB3!#8s&7!#8s2!$H,$!s=&S:Q!#8|27!#8|>RQ63Q:!#81$OO1f8!#8~5QO2S:S!#8~4R!#8~%S!#8g%66!sm$!$_4$:O7Q1IQ1J!#A3'9sQ5r!t4$!$FP$3C2!vY&VQ:2!uy3OQ5|!''q$!v=5OQ5}!sB>~!sB3!vY'8!vY9!s=&S:T!vY38!vY?U!vY$TQ5sQ::O1S:Vf9!v\6TO2S:W!v\5U!v\&W!v\1T!zE$:PO;!&4#$!#A#':B!v]$VO1O3Q:2g03D>!sl%Q:V!&G|$3EES:X!#Rw%!#cr$O2S:YQ6:!%3yG6!%/m&!s$4S:ZO1S:[Q6;!|E%FSS:\Q1A!$0y%!$;h19!vT%!#R~,NO2!#>J$!sv$2O1f2Q4HO6!%cz&^Q:Y!#CQ$2g03G3S:]!u>&!#f7$O2S:^Q!tO'Q!tJ>:!tJ4O!tJ3S:_f3!tM,^!tM$^!tM$Q:_!~d&Q!&^6'!tV%!#gl$O2S:`!sP$S:a!tz$HAS:b!xK$GQ:a!sq$`!#W0$3O1Q2F!'vJ$:cQ1@!s1&dg03ICS:e!t',!%GI$O2S:f!t'&g!u]B=!u]4R!u]5hQ:fg03J!$|s$!&-X$!s1&1WO2!tl$G!tt&GO1Q:cO5S:if3f2!#dk%1GQ:g!uK$f!%E:$:jO!'@k-^Q:gQ:hO2S:k!sM&1W!#8e$lQ1RQ5=!s+&5=O2S:mO2S:nO2f1Q7~Q:lQ:ng03KRS:o!su,!%w5$^Q:j!$v7$:p!t$'^Q2?!s:&qO2S:rg03L0S:sQ!%V:+^f0!sI$pB012gS:t!tp$jf1O6Q9M!uG$rQ:pQ5k!uJ%Q4iO3O4O6Q7~Q5=Q:mQ:P!s2&5=Q:PQ:PO4S:uO4S:vO4!|w$LMS:wQ:f!t&$kQ:iO4eO7g03MOS:x!v2%!sE$i!sU$NU!#5@%\!xa,!#D8$O2S:y!xa&z!xX9>!xX4S!xX'S:{!}T%|Q:yQ:iQ!#ZS-;!#ZS%S:}Q!+$r%p!$e>/Wp!%7%&Yp+01ZO7S:~!#y'$JQ37!#Is&6g03ObS;0!|;,!t2+<!t2';1!zn$N!t8/\!t37!tQ$O!#:2$!&iJ,!%8N%2S;!#O8$S;3!#=A';3Q6:!'WG%;!un$!#uS$g03P<S;4!sM&:z!|A,:|!{g$;5O2S;6!~-%!~I,y!{o%;5!~I&S;7g03PcS;8!y\'SQ1Gf!#vi$7!s4%Q1Gg03QHQ1S!#wD$!$2<$3!sK&S;9Q;6!t0,!se-2?O1S;:O2S;;!s>/;5O1S;<O2g03QfS;=!{+-!{5,!tW0!s19^!sS&3=!ts%RL!t~+RoQ1^!t~&!%#S&!#y2&;>Q:zQ;;Q!tH_;>!z9$y!#6,%:yO2Q6;Q;:g03SSS;?Q66!s{,6:Q6:!ss:6!$;V$G!x[+!vw'@Q63Q2?!sD&2?O2O<S;AOBQ;5Q;<!s>&;!%E?&G!s=%O3eOBQ4SQ4S!sH&4!#@R&G!s=%O3eS;BO<f3O4Q;7Q!y`&TQ;3O2S;C!#::+;!#h&';DQ!y;=;9!sV$T!#91&TO2S;EQ;3!sj&;:O2!w3c;2Q;!#::&;2!w3'Q;AOBO<f5O4Q;D!u@$!&Lz0!#zf$O2S;FO2S;G!|i'FQ:[O2S;H!{o&IO2Q1RQ!sG/1v!#G>'S;Jg03T8Q;GQ;I!sL1!tw-vO1S;KO2S;L!s_$g03Ta!sZ$GQ3=p-0Q;!$/3$!s1%Q;GO3eO3!vxA;HQ;L!v\dFQ;F!v\'FO2Q:[Q;KQ!zdN;@Q:ZQ1v!xR'vO2O<!z#+;BO<O6f9O4Q!vI$UGS;M!#5m1^!#5c1!#6%']O7O1S;NO1!x%&6:Q;N!#5M$M!#>J>B!#8p3W!#>J0S;O!s{0O!|m$!&CP>!s%%!&OX1!&mu'!&Oa=^!s/'cQ!&kI-!&OMQ9Q5BO4f9Q!&O389!&O30jO!%|hF!%p|?Y!&c-,:!%th542!u>&!%sDe!t5&3Q5E!&f9$!&c0+!s}e!%vA$7OO2S;PQ!&gC&5E!t0g!%}'-43Q;P!v-L!%{W:Z!t?B2Q48Q!&eP'!&h[d45g03UlS;Q!s7$!&Np&1kO2S;R!xMj~!xB$y!sr2g03VO!s]85I!%|PL4Y!%|&$5H!yQ&!&Q101f!#a[%4!&P8w!s+$B!s+$H!s+$D!s+$E!#3QE!$:y$Q!&OM&4af3O2Q4JQ!&O1$=Q!&O#$Sf8Q1jf5!wY$!s7&f9O2Q;0fA!#CI'f8!&BW-^f7!#z<'!%vC~!%vC'!&OP%f!#G86AO2S;S!t^$!#G84a!#8:+!#8X'_p+01`!#G84!%Ar$O2S;T!#?c%!#7g$fwO!&P9&jO1O1Q57Q2ifjO1!s_/@O2!'D5$X!&P4,;TQ;SfHfIfZfb!'S#$Mp+01N!%wh'335cst!%u]$33i344cstr!s4$4i353HB!sA%5i364dHa!s4%6i374dHl!s4%7Q!#JI':}!uz&:~!uU&:zO2S;U!sF'zQ6:Q3Q!sA%}O2O2e!#;/&vQ:{O1O2g03W3!s2%6Q;0Q!sc%;6!sV'!#Xw1\Q69Q:zO1Q:|O3Q:}Q:~O4Q:XQ;2!#V>G?!#<;3T!#Wb38!#V;$;CQ:]!#Az$!s~E@!s~4U!#T_3;Vf9!#W>1;F!#W>$;V!#W>9!%_&$O2S;W!#MP%XO2Q!#W9';X!sl$W!#W9+:cQ:dQ!#V|-!%_w$O2S;!#Yz$S;Z!uCBC!uC4X!uC5[Q;YQ!#VL2;Z!t^$Y!#VL$;\!#VL1;ZQ;[O2S;]!sM&!#VL%;^Q!#V6+!s3$Q!#V1';Z!#V1';\!#Uu$;_!se&:qO2S;`Q!#Uy':t!t2$\!#Uf,;`Q;_Q5k!td%!#Uf+!#UD$Q:wQ;Y!s[$]!#U?&Q:x!tx%!uX%O4!uV$!u=';!#JR$T!#Iw%aO3S;b!u\1T!'%W$;cQ;cO3S;dQ:mO2S;eO2Q5=!uZ$bQ;e!to'aQ;Tg03X:S;fQ;TO1!t@%!s]$!#FL&cO2Q:u!u$%PO4g03X[S;g!t:$!+Sm0;TQ;c!+SW%Q1mg03Y^S;hg03ZbS;i!#[g&T!#[r+v!#[r4!#sx$;hO1O3S;jO3S;keQ;kg03[fS;!+U25p!%=@'O2S;m!u~$m!#Gg$!+U3%;np!$H%&c!sE&!zM%o!zD9E!zD4Z!zD/S;pQ;mQ:iQ;jf1!#X#$LQ4HO<Q1zQ!t;&!#3=%cQ69Q;oO1Q;pO3O3!x?&5=!z5$S;!&2X$!x1+!uC$!$I\$O2S;r!t|$r!x_&sO3S;t!x_1r!x_&uQ;uO3S;v!x_&wO2S;xQ5=O2!#\n&nQ:P!z:$S;y!xT$x!y%'tQ;w!y%'sQ;rQ;fQ;r!x|+v!x|-u!x|1O4Q;g!tT$!w\2j!#:X+CO2S;z!+[]$;z!+[]3!t>$u!wq&!yO$Q;hQ;i!#a{3!y?5!y5%{O3S;|eQ;|Q!y56!tW-DO2S;}!tW&}!tW5!wD%!$N#$O2S;~!w$$~!ya/O3S<!x^$e!s'$!sG&!yc$<1!yc9G!yc4\!yc0<2Q;~!yc${f3!yc%O!yc+!t;&!yc&eQ69Q<1O1Q<2O3O3g03]1!#a8%f!s'$!$-=%!u@%!$PF$O!$-I'<3!tp9H!tp4]!tp14p+01NO6Q1~!t<'!t`&fQ<3Q<4!t[&^;!sE&g!sk$Q!#@N-F!#``&<5!tp,!$R=$O2S<6!vc&7!tq9I!tq4^!tq18Q<6Q:if5p+01TO:Q1h!#=R+g!vV$7O1Q<8!$JD$]Q<5O4!sE&h!vT0!$S~$!vT+!t^9J!t^4_!#:F/3Q1B!|A$B!'M9$L!s0$!t>&i!t>0!$UC$!t>BK!t>4`!t>1!%Yg'!$Vr,hp+02Ip+02Hp+0!$kd$!%vf$p!%vc-2!wf$7p+026p+025p!$WQ3!%MW$!%wx+!w~$!t2$j!$Vr%!$W^,!$Vr7!$%^A!s+%OQ6h!$%d$!$7Y&!$E~'DO2S<!sO-8d!%Rq$<:!sL/HO2S<;!s{3!sE+9O!%lW%<<Q!$GT7a!|6%!'sW$!tc,}!s\&>!$Ec+p+02JO2S<?!u?9!sK+;!tB+@!s;,BO2S<!$l@'OQ7!sJ'B!t-/FO2S<C!t$<7!t$+D!uD1Y!'[3$S<EO1O2S<F!uA-a!sY&GO!%swN2<!t:+H!s;,CO2S<I!u<-!$Kc$S<JO4S<K!sO,GO2S<L!t'<8!t'+M!u?'!{d'<EQ<=O!$IV/OQ6S!sU&N!$J;?!+7_+O!%t0A2:!tP+OQ!vM0V!s=&P!w^/EO2S<Q!ss3:!$LS$S<R!t`4r!|0,!&He%!uG2Z!sa&S!w\%O4S<T!}$$!$?H%kQ2Gf1!$qeJ!$q\-!$qw4!sY2!s%'3AO1S<UO!#}/&<!&2E,S<W!s3,!s$9S<X!$14%<XO2O3S<YQ97Q!$r1'!$\a-!st$!%c^,T!sA-V!sA,99!$_n/12Q!'V0-S<Z!$rJ%<Z!t?%[O4S<\!$rJ%!v^'!$rJ&Q!$rE$9_Q9_O3O1S<]Q7]Q9A!$=L1<^!w65!$q>1<YO2S<!%bF&!$3I'bO2Q<_!$3I2<Y!$3I@!u#$O4O2S<`O!$3I,!s^$<`O3dQ!$q9=!s+5<S!#6:'<QQ<!&&e/IO2S<!$xx&<O!#3;/5?O1S<bO1O2Q<P!#5>0KO2S<!%~3&<KQ!~%+!}f,!#4#&M!wa%dO1S<eO2S<fQ!}\%!#3qL=!}B+gQ<9Q<:O4S<hQ!#7}'!#7b+!#3''dQ<!%^^%Q!#7J-!~r6J!~r;<@Q<fQ<BO4Q!#6q'!#6V+!~$1!&3`$!~$/!#6M&!$<v$m!#CL$lQ2Gf2!$Ij-p!$u/-!zR/8]O3O1!$^;&b!$u?+<[O!$u?+9b!$u?6<^Q9KQ<]Q9aQ7\Q9@!$u:%<[!#I&%7\O2Q9LO9O4Q!$u&$<]Q6pQ;E!#Jf&!+zX%Q9_O2S<iO3S<jdQ<jQ!&E;$1T!s+$!$tK'Of0!#zF$!$tQ%0125Q!$us,Q9O!#t^$O2S<k!$un&<l!sG&<kQ4GO3S<m!$tM%<mQ<l!s2&9TQ!sY$4HO4Q<i!&<r-!t+-<iQ<i!tP+!$qP&!uM$!$qP1<]!$qPBj!{I$!y3$p!#Af%1ip!#Au%!#Af+2:p+02!#:N$p!#Af=!&:`,bp!#BE&l!#A\%!&:7,!%gQ7<n!~@FG!~@,CQ<DO4Q!#?k'!#?J&!~3'@O1S<o!~3%B!#9N$p!|x,LO2S<q!sa'!|q8!~6'!'a<$<rO1S<sO2S<t!|x&!~6M>!~6+u!#4I&S<vQ!#4?5!~6+rQ<o!|p'P!~6@K!~6<HQ<tQ<JO4!#4e6!~61!wd%!~60!#4j%S<wO4S<x!xN$Q!$uM&!#965!xj$Q2Gf3!$uJ5!%~F%3_CQ<eQ5\O2S<y!tV$!%~F03`LS<zQ1>!uY+Q!w;%{!|b$O2O2S<|O!%~/6!s]3eO2S<}!s]-~!#KT%!sW4<}!&FP%O2Q<~!%~J+<y!s5&!&SJ+3a3S=0g03a[S=1Q9zQ<eO1!&D|&>!&D|$=2O3O3S=3g03bG!ug$[!%~h,=3Q<~!%~h/<nQ!w#'9A!vf5!#A'6!$tc4!#@k35F!#@83=!%3p3S=!%3`&=!%3`$=6g03cP!%3U5=!%3U0!sA+7!+`j$!uq%7!%|z/!z3&pQ!|zA<|!#:]'!|c%<w!#9E$n!zf'!$z3-!%3F+=8O2S=9!z87!#@E/=6O2S=:!#@E2AO2Q=:!#@E2=!%2]A!uY$O4O2S=;!#@E-!s^$=;O3dQ!%|ZR<N!#5-+LQ<MO4Q!#?[+H!#4?0!#Nn&dO2S=<O1S=!#Nq$<J!}d$=>!#3}+MO2S=!#5v'!#3v05u!#3^%!#4tL?!#4t&=@!#6}&S=A!#7$6!#To0O!wr%BQ==O2S=CO2S=D!#7='!#5-;L!#5-;g!v0,=BO1S=EO2S=FQ<:O4!#Ac;!#5A'!#UX$O2S=G!#5D,!z;&S=H!z8%oQ!yn%nQ2Gf4!%$R,=I!$@V&!%MB+=0Q!~k&sO1Q!~]%Q<|!%}B,<rQ!%}B6k!u_$p!#<t-!&OY%p!#<t-!&P@$!#<tD!&PV,c!ua+m!#<o%!#XH,O3S=J!#<r5=K!zj3=>Q!yX;!v{/!#6I&f0!#6n'!#:W'!yw%!vvCO!%}B-9Q<sQ!%D\'=KQ=IO!%CZ0!#60,!~^7!#P5N2!#6H?!s8'!#P,,=L!#6=-MO1!s$AS=N!#6`&N!#6`$O!#P,/!#6a/M!#6a/!&5$-!tD$!#P,;12Q3B!tD1P!#P2%=P!tD%QO4S=R!#P2&!#=f-!#H^+<sQ<sO3O1S=S!&@y+!%Bw19>O1S=T!t8,UO2S=V!#P\1=Wp!#7=COO2S=X!#7=1=9O2Q=X!#7=3O!#7=AR!#7='Y!#7=/OO1Q=Y!#P\A!{N>=F!{/9!#LX$!{-4!#LX0=S!#L/%=9!#LH+=Q!#LH,=9!#LH6=WQ9KQ=SQ=8Q2DQ=U!#LH%=!+/x$GQ2D!#zU'=U!%BY$!#LP%=SQ6p!#KZ2<{Q<{O2S=Z!#KZ&=[!sG&!$fW'!#6E$\Q=\O2S=]!%BJ4=Z!%BJ1=]!%BJ/Q9TQ!t/$9WQ9Xf0Q!ss$Q9ZQ!%>c,!#G~'P!yS%^O1S=_O!%>w6=[!#LM&!uJ$!#LM1=S!#LMBlp+02M!#6a/!&_<-p!#gN&<!#6aI!&`9+dp!#M6&n!#6\%!#h',!%>wF!s+5<>!#>B+;Q<<O4!#Ak,g!#>B8eO2O1S=`!#>?$:O!#Wa/NO2S=!{-'!#=>7=_O2S=b!#<w%!#>GL@!#>G'c!#@>&S=d!#@A6!#>G&=^Q=!'>@&!#@7$!#>5;M!#>5;uQ=b!#Zu$!#9}:!#=z'!wT%!#L=/!}y&!}s$20!#L7'2EQ!#4i2!xT$Q2Gf5!#L79Eg03d<!wG$g03eES=eQ7CQ1Y!'n$%!#?H+fO1g03fQS=!t`$dO1O2S=hQ=fO2S=!z@$fO3Q1E!,R9'0f5!%:l&g03gU!{3+!#=b$f4!t&$Q!sb%bp+01`f9f6g03i3Q1Jf4Q=G!$eV2fQ5|fOO1O!$er5fQ5}!sB>~!sB3!$f6&O!#8K$!s=,=D!sg/!$f&$!sK+!$f&5=jQ!'qi$fQ=iO2S=k!#Aa%7CQ==Q=BO2S=!#Yz$LQ1Dg03jKS=mQ1Ag03jhS=n!tt&gQ5|fP!tt%S=oQ!sJ$Q!sE/}!sE,p!sE6~!sE,q!sE&5v!u]&!&L6%S=r!s@,5mO1!sm,!u`%P!u`,1AO1S=sO3S=t!uf,!tF6|!yE&!zk'S=u!w2&!u96Q!sC>~!sC3!u5'!s>%1!s>2!zi%=uO1Q!zU%e!zU%v!sP-!uO'Q=eQ=vQ=u!#vk%1Q=s!x51w!#C@/D!t2/fOO1Q=<!sa%!%3p%1D!t0'!wp+!wZ+!wD'!w3'f0Q!va1!t:&3!#;@$D!v%3fQ5|Q=f!vF9f!vc$!sC=~!sC3!vc,f!vc6=h!vL8i!yD%x!vG4O2!s_$XQ18Q=lO2!~w$kh!vD,!{P$!%U&1!%Tx-!$I;P!'ElG!'o?$4^Q1>!$Ew,S=y!$H:'=y!$EyB!u,$RQ!,V,%Q!,ff$S=z!s;$!,Fp%!s;%!$Ci-f0!#>@%p!$&P$!#>9$Q7~!$Ro%=<O2Q1V!v5$\O2!'Sm+d!%XF4!$Q+$!%XAH!'B`%^!%XAAQ5<f0!#?u&g03m;!tM,W!tPa!+4C+3O1O!$Mb$!t]D1V!sX'Q1QO2!tj'!v&g!t^&WO2S={!v5D;!tI'!$Jy&!zol!'G183!'|LC!{/$!u0+S=|!$P8,=|!$MwG!'F9'Rf1!{+&!,on%!z{$W!zy1!$K4$!'sR&!#6=$2p!#Sa&_!#F=%CO6O4O4O6Q=Cg03mbQ!#XN%!#a<%Dg03nDS=}Q=jO1S=~Q=}!#=M6!#3X$!#=N9!sC?~!sC4!#=P%!#4R%!s>21Y!s>4zQ=x!#=R8!%9,$!#7s%!u0$=k!%9A'66Q:N!s7%!$<,&!$sz-;qO2S>0O2!$r0+>0!s2,;qQ:PQ;y!#C1$g03o!sr%efFO9O;g040!$7u%4NQ!#BU&f0!#:i0f!,]+&3S>1!v-$O3g04!$:=$!#B{$Q>1!''e$!#BU$Q=Jf4O3S>2eQ>2!&&R&UQ8]Q5\O2Q!#hw,9_!#D:&S>!'Bg&9_!sH+Q5Uf0!s[%!sP,!sM&!#E{+T!':Z&>3!#i:%9_O!'AB,<i!'02&>4Q6>!sW+!#gi&>4!t+$!#hw&5UQ9_!tC,eQ8]g0432O6Q7JQ=1Q8]Q6AO3S>5g0448!uN$!'-a&S>!s|+5!u@%eO3S>7!$5k4mp+02Np!#Mk-!'-%3p+02=p!#MkH!&o,+!|J$hp!#HG$9p!#t00!$5kU<P!#Mc+aQ<OO4!#U5,u!#Mc8fO2O1S>!,3Q$<R!#Mc0OO2S>!#V''d!#eu<YfQO1O1S>:O1O2S>;!#L^%O4S><!#MwJA!#Mw&>=!#Os&S>>!#Ov6!#Mw&>:Q>!,T'%!#Oo/!#Mw5N!#Mw,S>!$7&0=@Q>;!#vW;!#Mz0!wh%!#Mz/!#vf$>@!#M}&1Q=V!xR$Q2Gf6!#`'A:Q1dO!#]X->A!#^v%>AO2O3S>Bg045BS>CQ=1!%cv2!%zT$!$/}3!'G3$>DQ5[O4S>E!#n\/!wW5!w'29`!vk'>?Q!uM/!#nT4!#^N+O2S>F!ul5!#^:1>BO2S>G!#^:2VO2Q>G!#^:2>B!#^:@!uN$O4O2S>H!#^:-!s^$>H!#nQWB!|P,?Q<@O4S>IQ!#VN+@!|S9g!#JF%2!y[$!|P/PO2S>J!w-9!|P2!&r}%S>KO2S>L!wJ&S>MO4S>N!|SB<A!~V0S>O!~Y05u!~:0!|-6!~I$P!|1-!$:M0=cQ>!#qZ<!|11!#\Q$O2S>R!$zK&>S!#qb+>T!yh'2Q!yI%1Q2Gf7!#b+22g!#7A$f0O5Q>6Q!#7B6n!u1$p!#7G-!'>J62>p!#7GH!$F9+f!u@'20!#7B%!#n[,O3S>U!#7E;!ws5!wT29`!wT'>QQ>TO4S>V!v0?!#3A;!&gM0S>W!#3A&!$]A$>XQ!#3<$7WQ!~k+Y!#zI5!tt&!{P19`!#uC$>ZO4Q>JQ>M!#^j$!tz,!#jF5!#jO,2A!tk/!#3&&[!uU5!#3&2XO2S>\!#3&1>FO2Q>\!#3&3X!#3&AY!#3&']!#3&/XO1Q>]!#3&WJ!#3&+cQ<HO4Q!#;j+c!|y$M!~c1!':/+!xw2!~`2S!vE,^!y8&!#b}C<I!#4]/Q=aQ!ww$!~F;PO2S>_!#bJ8>=Q>^!#e[;!~C1!#A-$O2S>`!#;Q,:O!#bM,3Q!x\%2Q2Gf8!~=?g045!~%$Pp!~-4!#xw1!$QU%Q>K!$By$Q>KQ>SQ9_p+02Bp+02Ap+02@p+02?p!~YN!$R$?20f7!$[C2>RQ1^!s+$!$ao,>ap!'K_E>!$XY$f2fJp+01`fCf!%,G'!#R;2!'}H,2O2f1!+P-,>b!%#Q_3v!'qO/S>c!#PR'>c!$wKH!u''Sf0f!zv$d!%9K$2O2S>e!$u54!'c6%!+Xr0]!#PL&!uy:!u]h!$|V$4BQ!$|K,S>f!uh,f!uhTQ1jf1!$xm,1Q1jf2!s7&!ur7Q>_p!#IV&\!uk'f:f9Q7~!s{$RQ1SQ>`!$[H$V!+E8$>`!yw%!vq$gg047DS>h!yh+h!~9,QO2S>if1O4!tK-7Q5=!zl$gg048V!$&b02!sh%>i!zZ$f1!tl+e!wQ\!#X89>c!#Z5ABQ48Q4D!#_v+>j!wb,j!wbQRQ>d!#Wm%^f0!v]+!s?$eQ1V!+N|$1!s?+!wr7f!,+8&!}s%O2!+4X$212CO:i382HxpB013!+d|$7!$oP%49mQ!wc%!#oL$Q>PO3Q>aO2eOgOBi393sfEpB2139!${1$39i3:3MR'!s3$:!$#{+=EQ=EO3O1!$FP+O!,^4&!$<r+r!$,P'g04;@!$BX'O6Q<{g04<RS>k!$0V%!#e>~!#e>6!+U>+S>l!x;,l!x;CS>m!x5&!#e6&!+aa%!#e3,!%=\%>n!x&/S>of0Q=BfM!#e2&O2O6!w-'Q<]!vi/i3;4Heqm!sC$;i3<2m!$~t$<i3=2ST!s2$=i3>2WM!s2$>i3?2MU!s2$?i3@3dWD!s3$@i3A3MUg!s3$A!s9'B3dSC!s3$Bi3C9diet_hull!s9$Ci3D3dHd!s3$Di3E3dH!s@%Ei3F3dHa!s3$Fi3G2FR!s2$G!sr%!se%!s^%!sW%!sP'H2CH!s2$Hi3I2M!v}$3Ii3J2H!s\%JO6!yu,7kQ7k!yu45og04=cS>pQ!'D7$!yNY!#jj,!x]GqQ1GQ=zQ!x<3r!#jO$6!#8u$C!xC06Q7GQ>kQ6~Q>mQ!xg$7af5!sJ/Q7FQ>kQ7D!sH,jf4!y185hQ!ui%4O1Q>qQ!tI'5!'~o%!s[7!#6''CO6i3K3AMO!s?$Ki3L2RF!s2$Li3M2RS!s2$Mi3N2m!%-A$Ni3O2M!yn%Oi3P2G!s{%Pi3Q5ATOP!xb%Q!$'d4Hp!$P|4Gp!,JC4!,>TJ!'Ky+@p!,Al&J!#L`%!,K/-!,A0?j!#E?41iO!,A0-!$Ry0!'eFG!#EH2!t\%!#Yp'p!'eeNp+!,AJH!'f5$L!'f5%K!&\O%J!$%H-ei3R3HG!~F%Ri3S4RBC0pB013Si3T5RBAL!s5%T!%Qd$!&L$'1012!$&P%!{`$ci3U4RB!s4%3U!sTEV3NK!sS%V!sSEW4Sa!tW&W!sT+1!sT;X4Sa0!%U]$X!sTEY4Sa!u,&Y!sTEZ3Ca!sS%Z!sSE[4Hr!sT&[!sTE\3!sS'\!sS7!&mz$i3]1e!wu$]i3^3Eg!sX%^i3_3Hk!s3%_!voE`4Har!sT%`!sTEa2!t$&a!tg=!sR'b4ar!t$&b!sTEc3!tU'c!uj?d3MS!#:o$di3e2_H!sY$ei3f2WF!s2$f!u<?2!t:$g3S!#49%!#:|$>!s+$!{b%?i3h4LOLE!ss$hi3i2LO!s2$i!s+$=!s+$Gi3j2H!t?%ji3k2S!y|%ki3l2HI!s2$li3m2A!s>%mi3n3MSL!s3$n!s+$Ii3o2MR!s2$oi3p2lo!s2$pi3q1!t:%qpB0124i3r2st!s8$ri3s3s3!sP%si3t3s2!s3%ti3u3s!,H'$3ui3v3s0!s3%vi3w3raw!s3$wi3x4junk!s4$!,H%$hi3y2fc!s8$yi3z1!uN%zi3{2t6!s2${i3|2t5!s2$|i3}2t4!s2$}i3~2t!$'O$~i403s1!ug$40i413s!+>T$41i422s9!s2$2i432s8!s2$3i442s7!s2$4i452s!t<$45i462s!t<$46i472s!t<$47i482s!t<$48i492s2!s2$9i4:2a!sn%:i4;2a!sn%;i4<2a!sn%<i4=2a!sb%=i4>2a!sb%!%Gl$di4?2!}&%4?i4@2s!u=%@i4A2s!s>%Ai4B2t!s\%Bi4C2t!sJ%Ci4D2t!sJ%Di4E2tp!s2$Ei4F2g!s2%Fi4G2s!s2%Gi4H2ra!s2$Ho").
Qed.

(** re-merge the scratch part of the frame after the five [sd zero,8..40(sp)] *)
Lemma rntf_frame_remerge : forall m A (j0 : list byte) (z1 z2 z3 z4 z5 : word) rest,
  rw_cells psegs m A (CB 8 j0 :: C8 z1 :: C8 z2 :: C8 z3 :: C8 z4 :: C8 z5 :: rest) ->
  rw_cells psegs m A (CB 48 (j0 ++ le8 z1 ++ le8 z2 ++ le8 z3 ++ le8 z4 ++ le8 z5) :: rest).
Proof.
  intros m A j0 z1 z2 z3 z4 z5 rest H. pose proof H as [[WF _] _]. destruct WF as [L0 WFr]. cbn in L0.
  eapply rw_cells_congr; [| | | exact H].
  - cbn [cells_bytes cbytes]. rewrite <- !app_assoc. reflexivity.
  - reflexivity.
  - split; [| destruct WFr as (_ & _ & _ & _ & _ & X); exact X]. cbn [cell_wf]. rewrite !length_app, !length_le8, L0. reflexivity.
Qed.

(** free_meta(g): *g = {0} via a zeroed stack temporary, then queue(&ctx.free_meta_head, g):
                                                                                          
                                                          
                                                                                                      
                                                                             *)
Lemma rntf_fm : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc
    (m : word -> option byte) (junk : list byte) (raw s0o s1o s2o s3o : word) st (g : aptr) (lo : Z),
  rmrep st m -> mem_inv psegs m -> meta_slot st g ->
  fm_facts st g ->
  s1 = Z_to_bv 64 RSSP_GUARD ->
  rw_cells psegs m (bv_unsigned sp + -96) (rntf_frame junk s3o s2o s1o s0o raw) ->
  stk psegs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt psegs (rntf_ret_post raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m (fm_st st g) a2 a1)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 RCTX) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_nontrivial_free + 0x2e4))) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros MR MI MSL FMF S1 FR ST LO LOLE.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp); (conc st g, conc st g + 40); (RCTX, RCTX + 928)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (rmeta_slot_bounds st m g MR MSL) as GB.
  pose proof FR as [[[LJ _] _] _]. cbn in LJ.
  unfold RCTX, rntf_frame in *. atop_facts.
  rmeta_chunk MR MSL CH.
  (* ctx head chunk, for the free_meta_head load *)
  pose proof MR as (_ & (C1 & _) & _). unfold rctx_head_cells, rsecw, RCTX in C1.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp)]%Z m) as MUs.
  (* the zero temporary *)
  st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRf : rmrep st mX)
      by (eapply rmrep_transport_high; [exact MR | exact MUs | exact WM | intros l h [E|[]]; inversion E; subst; atop_facts; lia]) end.
  clear MUs.
  (* zero the record: ld/sd pairs *)
  rmeta_open (conc st g) MUg WMg.
  st1. st1. (* next *)
  st1. st1. (* prev *)
  st1. st1. (* mem *)
  (* reshape avail/freed into one 8-byte cell for the sd at 24 *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
  lazymatch type of CH with rw_cells _ _ ?A [?c0; ?c1; ?c2; C4 ?va; C4 ?vf; ?c5] =>
    assert (CH' : rw_cells psegs mX A [c0; c1; c2; CB 8 (le4 va ++ le4 vf); c5])
      by (eapply rw_cells_congr; [ | | | exact CH]; [cbn [cells_bytes cbytes app]; rewrite <- ?app_assoc; reflexivity | reflexivity | cbn -[le4 app]; rewrite ?app_length, ?length_le4; cbn; ftauto]);
    clear CH; rename CH' into CH
  end end.
  st1. st1. (* avail/freed *)
  st1. st1. (* word *)
  (* the 8-byte zero over avail/freed is the two C4 zero cells of [meta_cells st meta0] *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
  lazymatch type of CH with rw_cells _ _ ?A [?c0; ?c1; ?c2; C8 ?z; ?c5] =>
    assert (CH' : rw_cells psegs mX A [c0; c1; c2; C4 (wz 0); C4 (wz 0); c5])
      by (eapply rw_cells_congr; [ | | | exact CH]; [reflexivity | reflexivity | cbn; ftauto]);
    clear CH; rename CH' into CH
  end end.
  rmeta_close MRf MSL MUg WMg CH (put_meta g meta0 st) MR0.
  set (st0 := put_meta g meta0 st) in MR0.
  assert (MSL0 : meta_slot st0 g) by (apply meta_slot_put_meta; exact MSL).
  (* asserts !next, !prev *)
  rmeta_chunk MR0 MSL0 CH0.
  st1. st1. if_cases K1; zify_cond K1. 2:{ exfalso. apply K1. reflexivity. }
  st1. st1. if_cases K2; zify_cond K2. 2:{ exfalso. apply K2. reflexivity. }
  clear CH0 K1 K2.
  (* ld a3,16(s2) ; beqz *)
  st1. destruct (c_free_meta_head (ctx st)) as [head|] eqn:FMH.
  - (* link into a non-empty free list *)
    destruct (FMF head FMH) as (NEh & MSh & pv & Hpv & NEp & MSp).
    pose proof (rmeta_slot_bounds st m head MR MSh) as HB. pose proof (rmeta_slot_bounds st m pv MR MSp) as PB.
    unfold pw, wz; cbn [oconc]. st1. if_cases K; zify_cond K. { exfalso. rewrite ?unsigned_lit in K by lia. lia. }
    clear K.
    (* sd a3,8(a0) : g.next = head *)
    rmeta_open (conc st g) MUg WMg.
    rmeta_chunk MR0 MSL0 CH.
    st1.
    rmeta_close MR0 MSL0 MUg WMg CH (put_meta g (m_set_next (Some head) meta0) st0) MRa.
    set (stA := put_meta g (m_set_next (Some head) meta0) st0) in MRa.
    assert (MSha : meta_slot stA head) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSh).
    assert (MSga : meta_slot stA g) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSL).
    assert (MSpa : meta_slot stA pv) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSp).
    (* ld a3,0(a3) : head.prev *)
    rmeta_chunk MRa MSha CHh. rewrite get_meta_rec_put_other in CHh by exact NEh.
    unfold st0 in CHh. rewrite get_meta_rec_put_other in CHh by exact NEh. rewrite Hpv in CHh. cbn [oconc] in CHh.
    st1.
    clear CHh.
    (* sd a3,0(a0) : g.prev = pv *)
    rmeta_open (conc st g) MUg WMg.
    rmeta_chunk MRa MSga CH.
    st1.
    rmeta_close MRa MSga MUg WMg CH (put_meta g (m_set_prev (Some pv) (m_set_next (Some head) meta0)) stA) MR1.
    unfold stA in MR1. rewrite put_meta_put_meta_same in MR1. clear MRa MSha MSga MSpa stA.
    set (st1 := put_meta g (m_set_prev (Some pv) (m_set_next (Some head) meta0)) st0) in MR1.
    assert (MSh1 : meta_slot st1 head) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSh).
    assert (MSg1 : meta_slot st1 g) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSL).
    assert (MSp1 : meta_slot st1 pv) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSp).
    (* sd a0,8(a3) : pv.next = g *)
    munch_grow MU (conc st pv, conc st pv + 40). munch_grow MU (conc st head, conc st head + 40).
    rmeta_open (conc st pv) MUp WMp.
    rmeta_chunk MR1 MSp1 CH. unfold st1, st0 in CH. rewrite !get_meta_rec_put_other in CH by (exact NEp).
    st1.
    rmeta_close MR1 MSp1 MUp WMp CH (put_meta pv (m_set_next (Some g) (get_meta_rec st pv)) st1) MR2.
    set (st2 := put_meta pv (m_set_next (Some g) (get_meta_rec st pv)) st1) in MR2.
    assert (MSh2 : meta_slot st2 head) by (apply meta_slot_put_meta; exact MSh1).
    assert (MSg2 : meta_slot st2 g) by (apply meta_slot_put_meta; exact MSg1).
    (* ld s2,8(a0) : g.next (= head) *)
    rmeta_chunk MR2 MSg2 CH. unfold st2 in CH. rewrite get_meta_rec_put_other in CH by (intros E; apply NEp; symmetry; exact E).
    unfold st1 in CH. rewrite get_meta_rec_put_same in CH.
    cbn [m_prev m_next m_mem m_avail m_freed m_last_idx m_freeable m_sizeclass m_maplen meta_word meta0 m_set_prev m_set_next Z.mul Z.add oconc] in CH.
    st1. clear CH.
    (* sd a0,0(s2) : head.prev = g *)
    rmeta_open (conc st head) MUh WMh.
    rmeta_chunk MR2 MSh2 CH.
    st1.
    rmeta_close MR2 MSh2 MUh WMh CH (put_meta head (m_set_prev (Some g) (get_meta_rec st2 head)) st2) MR3.
    assert (EQ3 : fm_st st g = put_meta head (m_set_prev (Some g) (get_meta_rec st2 head)) st2).
    { unfold fm_st, queue_st. cbn [OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec.Malloc.get_head]. rewrite ctx_put_meta, FMH. unfold fm_link.
      rewrite !upd_meta_put. rewrite (get_meta_rec_put_other st g meta0 head NEh), Hpv. cbn iota. rewrite !upd_meta_put.
      rewrite get_meta_rec_put_same.
      rewrite (get_meta_rec_put_other (put_meta g meta0 st) g _ pv NEp). rewrite (get_meta_rec_put_other st g meta0 pv NEp).
      reflexivity. }
    rewrite <- EQ3 in MR3. clear EQ3.
    (*         *)
    st1.
    lazymatch goal with H : rw_cells psegs _ (bv_unsigned sp + -96) _ |- _ => apply rntf_frame_remerge in H; rename H into FR' end.
    eapply rntf_ret; [exact MR3 | assumption | exact S1 | exact FR' | exact ST | atop_facts; lia | lia | exact MU | exact WM |].
    cbn [ivs_covered]. unfold RCTX. repeat split; intros x Hx.
    + eapply rfree_fp_meta; [exact MR | exact MSh | lia].
    + eapply rfree_fp_meta; [exact MR | exact MSp | lia].
    + eapply rfree_fp_meta; [exact MR | exact MSL | lia].
    + apply rfree_fp_ctx. unfold RCTX. lia.
  - (* empty free list: self-links, head := g *)
    unfold pw, wz; cbn [oconc]. st1. if_cases K; zify_cond K. 2:{ exfalso. rewrite ?unsigned_lit in K by lia. lia. }
    clear K.
    rmeta_open (conc st g) MUg WMg.
    rmeta_chunk MR0 MSL0 CH.
    st1. st1.
    rmeta_close MR0 MSL0 MUg WMg CH (put_meta g (m_set_prev (Some g) (m_set_next (Some g) meta0)) st0) MRb.
    set (stB := put_meta g (m_set_prev (Some g) (m_set_next (Some g) meta0)) st0) in MRb.
    (* addi s2,s2,16 ; sd a0,0(s2) : ctx.free_meta_head = g *)
    clear C1. pose proof MRb as (_ & (C1 & _) & _). unfold rctx_head_cells, rsecw, RCTX in C1. rewrite FMH in C1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (munch_refl [(RCTX + 16, RCTX + 24)]%Z mX) as MUc; pose proof (wmono_refl psegs mX) as WMc end.
    unfold RCTX in MUc.
    st1. st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR3 : rmrep (set_head LFree (Some g) stB) mX) end.
    { eapply (rmrep_ctx_frameW stB _ _ _ _ MRb MUc WMc); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - left. unfold rctx_head_cells, rsecw, RCTX. cbn [ctx set_head upd_ctx s_ctx set_free_meta_head c_secret c_init_done c_mmap_counter c_free_meta_head c_avail_meta
              c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].
        unfold pw at 4. cbn [oconc]. unfold wz at 4. exact C1.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia. }
    clear MUc WMc C1.
    assert (EQ3 : fm_st st g = set_head LFree (Some g) stB).
    { unfold fm_st, queue_st. cbn [OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec.Malloc.get_head]. rewrite ctx_put_meta, FMH. unfold fm_single. rewrite upd_meta_put. fold st0. rewrite get_meta_rec_put_same. reflexivity. }
    rewrite <- EQ3 in MR3. clear EQ3.
    (*         *)
    st1.
    lazymatch goal with H : rw_cells psegs _ (bv_unsigned sp + -96) _ |- _ => apply rntf_frame_remerge in H; rename H into FR' end.
    eapply rntf_ret; [exact MR3 | assumption | exact S1 | exact FR' | exact ST | atop_facts; lia | lia | exact MU | exact WM |].
    cbn [ivs_covered]. unfold RCTX. repeat split; intros x Hx.
    + eapply rfree_fp_meta; [exact MR | exact MSL | lia].
    + apply rfree_fp_ctx. unfold RCTX. lia.
Qed.
End CANSEC2.
