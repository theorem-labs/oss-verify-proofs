(*                        for        (claim                   ): the UBSan (       ) twin of the r2 plain text
   D17b/DP/RF_ntf_A.v, made by                      (names only: D17b.DP -> D17b.DU, AddrP -> AddrU, DPImg -> DUImg). *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]





 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import F_malloc_free MallocModel_B F_ntf_A F_ntf_B.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocRep RMallocTree RMallocKit_B RMallocKit_B3.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import STree Malloc MallocCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_RF_ntf_A () := KReplay.lz_vm "#%<7I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00!sH<4list00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6Malloc6mstate00C!sob4aptrI!wO=Z00C:!t1VD17b2DU:R!t5%Rep5rmrep!t~W3Lib3Mem7mem_inv!t__5DUImg5psegs!tZW!vU&9!uM+9meta_slot!xb25Logic2eq!wkY!t742wz!sn^=F_m!s/$_free3sxvC56Stdlib6ZArith6BinInt1Z3pow!}Q>Z02!u`83and00!s|<2le!s{@1!s`>tC!#3S?7Z_to_bv!zgj:RSSP_GUARD!|lc7m!w5$d!snc<get_!z#$rec!|Q[4Step8rw_cells!xm=add!w6A;bv_unsigned!xB@3!wX_8RF_ntf_A:rntf_frame!uq[5Frame3stk!sh[8RunConst4ATOP!v[=sub!tsa:munch_reflK!#9;@2!#9[<prod!#<N-!sF81!#92cconc!tsB1!v+a5!v+$!twc9META_SIZE!wbbwmono!wb$!uMb!so$!|tAD!|t-_in_range!sYA:bv_modulus!#5bi;rregions_wf!syj9rmrep_ctx!swj=!sw%global!uom!s{$area!syk<!tv&roup!szrshadow!#8g[Exec3evt!tc_<!tc&Kit_B=rntf_ret_post!#@E^!s,%Model_B6aor_!svY3Lib6MState2MS!#9>amkRK!#IyB2!#9`[PropExec7seg_rom!#E-9x!#Jdd4area00C3!#3[$4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!#Jc=N00!#4g&7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!#Cxcs!#3:$!y6D!#<lc6NSLOTS!#=[caad!#Evc8AREA_HDR!#AO<mul!#Hnjrarea_conc!#SMc!#:|$00C!wu;3f!#3vX!#?e/s_!#<4%!xbdr_base!t|=sn!x:d;round_up_pg!src5r_len!y'<6moduloC!#P]7not!xMc5rkind!#Xsd6r_kindK!t]i3!uf88eq_ind_rK!#8=8q!#38X!#G$'!|L'9conc_!~S$!#8E-7is_Some!tL:x!tLZCommon7RunDraw:atop!#FG$I4!y&&9micromega:ZM!s1';!y?%!t4$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!#8b;3nat!sEC!t5L5!sOK7!vvN!tL76VarMap1t03!sD@2!sD@1I!sD?!xj75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#SX<uni!t\?4!~8$1!t|F4K!t|L1!z9>5PExpr!{VF3Op2!spG3!sIE!slF5K!v`A1!t~I3!sMI5!w6F5!xa<8B!sJ&!sH6!{n-CZ!sT$Checker_sou!y>?bool!#Yp>!sF$1!t@A=!t@0!sR6!|-&4find!#B3i@!#PW$meta_chunk!#9cg:!sv%ells!#Krcmeta!#ji_!#iy09sxv!#YJ%!sy];!s,%Kit_BAamo_al!#ZN&tro!z\F!}+F7!#Au;7div_mod!#HC<di!#lU<=mod_pos_bound!sMAneg!sM25!ty$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA3>pow!th$nonneg!#R^74True!#n,=:pow!sf&K!|{@!#;,/3!wyF7!t^85False00!#yb@3Sem;!y>-K!sT@5Instr6awidth!#dx\!#VO'6v_addi!#az@9bv_!#lI&!#}XB1!#cHA!#qN%_obligation_1!v?;?!s<2>!uy$!sE+=ov_read_bytes!#}hH4sext!#d`Dextract!#o0=N0!u,L6BvBase@le!tx%_to_word!x'[3Mem4sx32!{P<9add_assoc!#Jv76!#Jv$!tN[5Cells6c!uC$K!sk`4cell!#^V\3Mem3le4!sf_@sext!x_'_!ss^4Step@!#vJ&!zX%a!#QfW!v>30!w'g!#P9h2pw!#S@cm_prev!smfnex!#Z#c5m_mem!slc7m_avail!#T=hmeta!#3$_!xf%7cell_atI!#PS?0!t3a5csize!}7_2wa!#[T<of_nat!}I`D!#v0'!#9r&!$$\C6!sK&!tEZ!#<L'9b_adds!zeZ!sq$StepFast<sf_load_goal!std;sf_evt_step!#?WF5instr06!sRHmsize03K!#=#Htree02!sSO!#>nZ:fetch!|g$!#NKA2!t0Z8is_ecallI!vrM!#DMA7DecodeC:d!s-$_any!xld?sf_install!yj$K!udY>machine_result01I!#FgC4core00K!sOJ1!#C[H9bvmap_setI!#DxY!u@'!$A8]!w$07sf!$+A_!#3H'4v_or!#O3<lor!#J|D5alu64!}qHaluop09!u,d6alu_or!#3aM:!w:d8sf_congT!#8|[Exec8!#5m+!#n@6and!#4-[>ms_svc_pendingI!}+i0!t\Z4st!$Ga\!$%m%;lift!tW&!#7;Zinterp_eff!{0E4exec!ykND!~n[access_report00!#5/D3eff!#5-<!t=Q!#Rn[memory_!st%!#7{i3!snj2!$+:<!$Rd+!{2[@range_meets_vvar!#=VZstore_ok!sfZ<write_to_mem!#UuQ=Z_to_!#Uz&!#}e;4negbK!zNI6!sNJ7!#9:Eis_x!#]`E2w0!tCJ1!#4&a8step_gen!~nN5!sRG;branch_cond!#D8<!#?h06bv_eqb!#:bk1!#JNg!u?&p!#[L<sym!sB85proj!#\N<3eqb!#nB'4Bool!s'$>negb_false_iff!#O<<eqb_eq!x#NE!ykJ8!{0Flow32!{0G1!#Q,`!#[P'!#3[&_!#R#a>!so%!#az$4'!v}<8eqb!#ET_!t<%!u6+!#lT$!srZ!#U|$:!v$&!#V%]!vs%!$`=%!vr&!#ba%!#l{<!x1aA!x14!vpjwrite!vpa8cell_up!#gl\TacA!uN%lb_of!xU&!#9n:6length!t<fu!t<-!st^5dfact!sh_?!y[&tx!#wB%!sr^4ib!#J8$!zI68eq_trans!sD87f_equ!#Zr\!v&$ib!z[^3Tac9!v&+!sl_!#it+frame_h!$K-8or!$0D7;ZifyClasses7rew_iff!sMB5mkrel!w<9if!#T2%!siA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!#<V64Znat5Nat2Z9is!#{8<!$#;14!#{/E6!y4\Mem:!#3I$_le4!$$N<add_0_r!zD_6wds_okI!|__wdesc!#q/\!sj-1!uA_>!$f8$!#Ju$w!#<s\Frame;!$bI$!#9s_3Tac;stk!ta&!#8^[!$W8+!$#g$w!#kW@8bv_swrap!#^+H32!#^+M!$%{d7w!u:%!#FOM;!tCW!$R}/pu!$qu$!soc;m_set!$sZh3bi!$a#lD!$95$!u^'!$qd\!$7R7!#Bk+congr!$R]<ap!%#G_3le8!u'^!$8\-;le4_lor_!$|X>=pow_lt_!$ml$!#JB<lor_comm!#3Y[Cells;!#J@%ytes!spa8!#G@%f!|#dupd!|#\!w<6<!sv'_pu!$gMb6w0_lit!#3wc8alu_addi!#3xM8C;!}O]!$|#'7CANSEC28!$kT&!~Ml8rfree_fp!$mHm!sx&!x}o;ivs_cover!#6,X!sy6:sextw_sxv!%1Lh;wz!$x4'!#6-k;sx32_wz_sxv".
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
          F (Z_to_bv 64 (addr! (AddrU.f_nontrivial_free + 0x3a8))) fc None m (seg_rom psegs)).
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
          F (Z_to_bv 64 (addr! (AddrU.f_nontrivial_free + 0x380))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RF_ntf_A ()) [] "#-qKp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%yg002;Q!tn$2gS1:!te$!t]&;O1S1<Q19O2S1=Q10Q11Q!tg%>O1S1?!sf%3LS1@!sD'!u4&AO1pB1!uy$Bg003nS1CQ1AO1S1D!tP54NS1Eg005WS1Fg006\S1GQ1Gg007:S1Hp,2rcf3f:O3g008GS1Ig009KS1Jf;O2g00:SS1Kf5f4!s4$;bS1LQ19fSg00<<S1Mg00=DS1Ng00>QS1Og00>nS1P!ue/Qf4O2O1O1!t4$?LS1Rg00?gS1Sg00@CS1Tf5O2S1Ug00@aS1Vf5Q1P!v0&WO2O2Q!tE%Wg00A=S1XQ18g00AcO2O3Q1RQ1SQ1Tg00C5S1Yg00D=S1Zf9f8O2O1S1[O2Q1VQ1[Q1OQ1QQ1WO2S1\O2!uL$EJS1]Q1JfAg00FPS1^g00FmS1_Q18f`!sJ$GWS1`!yz2Q1:!uZ+aO1S1bO1S1cO1S1dO1S1eO1S1f!se$H5S1g!w4%@f;f<f=f>f?O7O4g00IES1hQ1JfBf8Q1^Q!tF%aO2Q1fO2O4Q!vF$JGS1i!si$O1f9O2Q1Sf:g00KMS1j!sZ&cO2!vW$!tH$k!uU&KjS1lg00M3S1mg00MSS1nQ!xv$O2S1og00N3S1p!s9%Q!ss+dO2S1qQ1kO2Q1qO4Q1mQ1oQ!sO'g00NSS1rf>f=O2S1s!u1$sQ!xj&!s%%!{P$tO1S1u!vF%vO2!uj$OXS1wQ1oO1S1xO3O3S1yfE!t~$P8S1zQ1yfEfEO3Q1l!tG2Q1rf?f>O2S1{!tB${g00Q<S1|!vK%xO3S1}fFO2Q1zQ1}fFfF!z8$RFQ1JfG!t3$SOS1~!s5$fG!sC$TSQ18fgO2!ye+!u}&gO2S20!yW%20g00UFQ18O1O2O2f>Q!|S'BfI!zI$g00UoS21!s<%C!sv$g00WBS22!s:&fJ!sP'XSS23!s<%J!sP'YhS24!sP4[;S25!s7$2g00\OS26!s4%!s$'g00]cS27Q1Jg00^dS28!sk%IfjfifhfHfGfFfEfYfXfWfVfUfTfSfRfMfLfAfDfKg00`;S29fDfCfBO3Q1MQ1TO1!s-'OIg00aKS2:g00bMS2;fkQ!}A$!zs,j!zs'2!tB$gfffefdfcfbfaf`f_!sV-rfD!v=%P!|\-!|_+2<O1S2=O1S2>O1S2?!sz$^f]f\f[fZ!u<4QfPfOfNOOfM!t2'!s~2!s%/2!s/-!sJ+;O1S2@O1S2AO1S2BO1S2C!t[%DO1!s$5S2EO2S2FfLg00cOS2GQ19O1S2H!vj$d1S2IQ1JO1O7O3f0Q!y&'E!yz%!x}'FfM!#4r$!xx'M!sF&4!sF35!s2$2Q26!s/%!s$'fAQ1KfGfF!xt$e:S2JQ1FQ1FQ2Jg00eTS2KQ2KQ2J!|O'RQ1LQ1@Q2KO1g00f[S2L!sV$Kg00foS2MQ1Fg00gCg00gaS2Ng00h?S2O!~W%hXS2PO4S2Qg00i1Q2NQ2Og00iRS2RQ1GQ2Pg00j0O6S2SQ2KO4S2Tg00jNS2U!t7$QQ!s?+Vf2g00jgS2WfKO1O6g00koS2XQ2Kf1O2S2Y!#83%!}O&f0O2S2ZQ1Vf0g00lQS2[O2O2S2\!uN$FfJg00mXS2]f2Q1^g00n]S2^g00ofS2_Q1|f0!sW%`O2S2aO3O2O2i201kpB0120O2i212ar!s4$1O2i221a!s3$2Q!|q$Q!|l'Nfofnfm!|T$KfJ!z`4RfQfFfIfPQ29fIfHfG!|g7Q2:Q2;fp!|]3o!|],nfmflfk!~'&!|g&!|]0IfHO2Q!|8&!}$+!|B;OOfRQ2FfQQ2HfPQ!zi1!yQ$Q!yL?Q!yG'Q2TQ2Vf2Q2WfMO1O6Q!wu'!wT+LQ!w%'!v|'!vv'!t4S3Q2WfN!t49MQ2]f3Q2`O2!t;7!w~2Rfsfrfq!#3>&!vL4VfUfJfMfTQ29!xK%!w~>t!w~3s!w~,rfqfp!y;&!x-+!w~0MfL!w~,!#603!x-3OOfVQ2FfUQ2HfT!w~2!vgL5Q2WfP!vg9OQ2]f5!vg6!t&J6Q2WfQ!t&%!}z$2!#C+&!t1+PQ2]f6!t14!wj2Vfwfvfu!#82'!v83ZfYfNfQfXQ29!x7%!wj>x!wj3w!wj,vfuft!y#&!wr+!wj0QfP!wj,!};2!wr5OOfZQ2FfYQ2HfX!|j3!v]B8Q2WfS!v]-4!v]4RQ2]f8!v]-!sxA9Q2WfT!sx-5!#G]'!#6P&1O2S2bQ1Vf1Q!#6K$!t9&SQ2]f9Q1^Q2^Q!#69$1O!#9n$3O!#5c2Zf{fzfy!#3o'!vE3^f]fRfUf\Q29!#44%!ww=|!ww3{!ww,zfyfx!y4&!x#+!ww0UfT!ww,o!#6<8!x#,OOf^Q2Ff]Q2Hf\!ww3!vw<;Q2WfV!vw-7!vw44O2Q1Vf4!vt1VQ2]f<!vt04!vt-!sg&UQ1!}`$!s`/WQ2]f=!s`05!s`'!wT2^p+01@f~f}!#3H'!u}3bfafVfYf`Q29!#3e%!wW<p+01A!wZ2!t0$!w],~f}f|!xr&!we+!w]0YfX!w],s!#5s8!we,OOfbQ2FfaQ2Hf`!w]3!w%'7O2S2cQ1Vf7!vJ1ZQ2]f@!vJ08!vJ'g010C!vF%\fAf=fFf5O6Q2Jg011US2dQ2d!|d-d!xk%2NQ2dQ2M!#A#$Q2RQ2dO4S2eQ2U!s:3fg012^S2gQ2NQ1GfB!tC$3;S2hf]!yJ+d!#@[$i!yM&L!#LN%]fBO!#@I$14ES2jf0O1g015LS2k!sv,S2l!#R_/Q2lO!#L-'^Q2l!#NK0!s%+7!#FG2mO2g015iS2ng0175S2of0!sA%p!#3d+Gg018;S2qQ2lQ2mO2Q1T!tL$g018[S2rQ1Lg0194S2sg01:<S2t!u/&;CS2uO3O1!sr$V!tz$!uK$!t+-Q2q!s;&!t'/!u@%!s=&!t[$!#Rc&!x9&2S2v!s1'O2i231!#C=$3!#?E%!x8@eQ2fQ!wi+CO3Q2hf^!wd%!wZ3^!#Ku$!t\,k!s],S2w!wP2w!wP0w!uI%!vl0!uf$w!ub-!u>/!u9%!~02cp+01Ep+01Dp+01C!#9n'!|X3gfff[f^feQ29!#:3$!~6AF!~66E!~6+!t?,p+01B!~g$!#3b+!~O&!~E0^f]!~E,!#7O3!~O3OOfgQ2FffQ2Hfe!#@a2!x'KE!x'%`!x'9`!#N5$!x'5EO3S2x!x'2x!x'0x!x';x!x':!u$JF!u$%a!~k-1!tW+!u/'a!#Wo$!u/$1!u//FO3S2y!u/2y!u/0y!u/&nQ2of!~I&z!u;3y!~%0Q!}|$Q2sQ2t!t>%!}m51!}m71!}m9!s=$!tB$!}m3!vK+!{J1gp+01Ip+01Hp+01G!#=A'!y[3kfjf_fbfiQ29!{o%!{JAJ!{J6I!{J0!t?%!{v$p!|w1!{^6!{V0bfa!{V,!#;H3!{^3OOfkQ2FfjQ2Hfi!#?T8!yN?H!yN%c!yN-3!yN4dfI!yN+4!yN/IO3S2{!yN2{!yN0{!yN/4!yN%|!xa3{!yN=4!yN94!yN74!yN9!s=$|!yN@!ud/e!#^~$!sa$5!ud/JO3S2}!ud2}!ud0}!ud/!#k,$2~!tw3}!ud=5!ud95!ud75!ud9!s=$~!ud=!|22kp+01Mp+01Lp+01K!#An'!z73ofnfcfffmQ29!|W%!|2AN!|26M!|20!t?%p+01Jp!}_1p!|F;!|80ffe!|8+p!#9?7!|F5OOfoQ2FfnQ2Hfm!|>6!xq$gfL!xq+7!xq/LO3!xn2!s@'MO3S30!x{/30!x{/8!x{$3!x63!sK'!x{78!x{98!x{78!x{98O1Q!tB%!x{:!u?5NO3S32!u?02!u?/9!u?%3!u?32!u?=9!u?99!u?79!u?99O1Q!tB%!u?7!{:2op+01Qp+01Pp+01O!#>a&!y67sfrfgfjfqQ29!#?%%!{=@R!{=6Q!{=0!tB%p+01Np!|j1p!{Q;!{=0jfi!{=0!#92@!{Q5OOfsQ2FfrQ2Hfq!{I3!x[1P!#P2'!w/%!s>'QO3S34!xe/<!xe%5!xe34!xe=<!xe9<!xe7<!xe9<O1Q!tB%!xe8!u/5RO3S36!u//=!u/%7!u/36!u/==!u/9=!u/7=!u/9=O1Q!tB%!u/5!zl2sp+01Up+01Tp+01S!#=w&!xeCwfvfkfnfuQ29!#>K%!zx@V!zx6U!zx0!tN%p+01Rp!|P1p!{4;!zx0nfm!zx0!#7xFp!{4:OOfwQ2FfvQ2Hfu!{+6!xc-TO3!x`/?O!#E+5!sR'U!sR'!xg7@!xg9@!xg7@!xg9!s=$!tU$@!tU'!xp6!ti8V!ti?A!ti9A!ti7A!ti9A!ti+A!ti;!zY2wp+01Yp+01Xp+01W!#<:&!xFK!x;$ofrfyQ29!#<o%!zb@Z!zb6Y!zb0!tW%p+01Vp!|F1p!zv;!zb0rfq!zb0!#7EFp!zvFOOf{Q2FfzQ2Hfy!#??7!xZ/X!xZ?D!xZ9D!xZ7D!xZ9D!xZ+D!xZ<!tD2E!tD9E!tD7E!tD9E!tD+E!tD9!yv2{p+01]p+01\p+01[!#:g&!wZO@f~fsfvf}Q29!#;G%!yy@^!yy6]!yy0!tZ%p+01Zp!{f1p!z5;!yy0vfu!yy0!#6FFp!z5OO!sn$@Q2Ff~Q2Hf}!#X62!xD-G!xD9H!xD7H!xD9H!xD+H!xD:!t$/I!t$7I!t$9I!t$+I!t$7!yD1!uj$p+01ap+01`p+01_!#9&&p!w$N!#^-%wfzp+01BQ29!#9h%!yM@b!yM6a!yM0!t`%p+01^p!{=1p!ya;!yM0zfy!yM0!#51Fp!yaO!yM%DQ2!s5$CQ2!sG$B!#4Z2!x7'K!x77L!x79L!x7+L!x78!sl2M!sl9M!sl+M!sl5!x{5!x7$ep+01dp+01!s:$!#7C2p!vbN!#[k%{f~p+01FQ29!#8%%!y/@f!y/6e!y/0!tl,bp!z}1p!yC;!y/0~f}!y/0!#4?Fp!yCO!y/%H!y/&G!y/&F!#:c;jfO!x/9P!x/+P!x/5g01<KS38Q1FQ2]ff!sZ$!#p[&^O2O2S39O2S3:Q1F!t<&1rp!}c$0O2!v'%!s5%g!s5&PQ1cO1S3;!sl$vf_!#4>$S3<O3i241gpB0124Q38!ss$!sg'BffO2S3=Q39O2!s@$LQ1Gf0Q!s^%51z!s^$5g01<iS3>!sc&3=!s+$!t;'^!t;'?O2!t#'Q3:!u_$=!zF%ffQ39!tL$!#_m&XQ2dfQO2S3@!s;'g01>R!#qt%i261o!tK$6g01>g!#n1&L!sh2RO2Q2iO3i271x!sV$7fQQ3>!sM+3@O2O4!#a,;fO3Q2h!tr$O1O6fMO6O4O6p+01AfUO6!wE0!#9k%2Q3?O3g01?A!xB&!~5$S!#rw9!s%V:!s%:!sA>!s%-2<O1S3!#FY$1S3BO1S3CO1S3!$;x/S3E!s5/!s$Y!{=/S3F!u{$!s8'!v,~!v,&:Q!u:gS3G!#7A$G!s%:mg01@OS3Hg01A;S3Ig01AgS3J!#wd$BPS3K!s1%C9!sW$`!$Ag$2S3Lg01CZS3M!sF%DCS3NQ!s%:g01DbS3O!tb%PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO2S3XO3Q!tX$Q!t3$Q3UO2S3Y!s:1SO2S3Z!s:'K!s+$L!sC'RO2S3[!sm'g01EAS3\!s1&j!uG$vO2S3]!sW'!}l$^O3S3_!s9'OO2S3`O3!s$'g01FSS3aO2Q1mQ3HQ3I!tL'X!ti1VO2S3b!s:1TO2S3c!s:'[!s/'\!s+$!tU+PO2S3d!uu3NQ!v`$2S3eQ3`O3S3f!te,Q!t`%wQ3HO1!s7$1C!s2$g01G?S3g!si$!s+,g01G]S3hQ1Gf6O2S3if3g01H;S3jQ1GO1O4f2!sW'!sL$8O2f4Q!sD+S3kO4f1!sz/!sO&7O2S3lf8!sR,f8!sA&5O2S3mO4O4g01HYS3n!sH$g01I7S3og01I[S3p!s;'JFS3qg01JeS3rQ3rg01KES3sg01KeS3tQ!sQ&Q3qQ!sG$Q!sB$LIS3u!uZ%M4S3vQ1GQ13O2S3wg01MWS3xg01N>S3y!u+$!sG$2<O2S3zQ!s:$g01NaS3{!sE$;O2S3|g01ODS3}!s9$!s?$!yR%~!sf&1aO2S40!wV&4g01OgS41O7S42Q2GQ3rO1Q3o!u%7Q!u@9Q!u;$Q!ts/15O2S43!s4'tO2S44O3S45g01PGS46!sA'4O2S47O4Q41O7!tNa!uc%TO2S48g01PnS49Q43!t&h!uR/:Q14O1S4:O2S4;!tF&2mO2S4<O3Q46Q44!tC&S4=!tF`48!su$;!u:hzQ3x!u@&43Q4;O!v9'S4>!t$Bg01QUS4?!u8\0!u8'!sSA0Q49!x7'P!w0$!#9r$b!#8x'4@O2S4A!u0+B!v4b47Q!zK,!$`&%2S4C!w83!ur]3w!t{+D!y|HwQ3~O3S4E!vX$!tX'O7O8!s$1g01R9!su,sO2S4Fg01R[f0f2Q3>g01SMS4Gg01SmS4HO2S4IQ1LQ!s9$TMf0f2O2Q4HO3dg01U!#<%$Tf1O3O4S4Ji284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;i2<4__x!$1h$<i2=4__x3!s4$=i2>4__x4!s4$>i2?4__x5!s4$?i2@4__x6!s4$@i2A4__x7!s4$Ai2B4__x8!s4$BQ1!#>m:!#Gi%1^f4!#GM/3!#GM$!#JE&f6f8O2f3O!$d4$Tf7O2!s@&9!~/$f!~A$K!s:$Tf:O!$<0$Gf9Q1^f:f;!#v~/!$b[$Vf9Q4@!#@\$S!$e@$!sH,8!t-+8Q1vO2f9O2O2!$i/$!s+P12;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0!#Lw%TO!$08/iO3Q2jfTO1!#H'%EfiO2fa!#Dn+!#Jf$!sC&p+01DO2S4Lf2f3f8fDfHfLfYfwO@i2C7__arith!xz$C!uj+!sd&!#X7$O2S4M!uz'Q4M!u{$!#IH%O2g01UX!#SX'!t>$L!sb+Af~O6Q1]Q!#P6$LQ4Lg01W0S4N!sT$Q!#W|$!tt'!$cy$!s9$!#Vo%2g01X@S4Og01YGS4P!$ij$!sC&S4Q!#Jb+TQ1NQ4QO1S4R!y2%4R!$j@&PQ17O1S4SO2S4T!xV$4PQ1Y!$3N$!sh0!s;'S4U!sl&UQ!sY%g01ZZ!#Oj+!#Xp$O2S4VQ2?O2S4Wp-0!s%%!{H:!#CX1!#C0'Z!#C93^!s/'d!#CK3eO3Q!#Da-!#B|3!#Bz&Q!#Bu3Q3mf7!#Ao,7!s='lf3!#BZ,4X!#BZ4i!s_02!#BP%4O2O4O4Q!#BH%!#7r:!#7,94Dg01\3S4Y!sE7f9O6!#8uD!t%;!sy9:O6!#7sA!#>k'!#9I%ZQ46!#:z%3G!z^$!#7}$!tfD!#Bu`45Q46Q4Z!#?%I!#@?D!#>kC!vhR;O6S4[Q!#=`/!#<\]!#<2'!#Bu$!|]$\O3S4]!#?iH]Q49g01\WS4^!sq$!#?t$QO2S4_Q18O3S4`!#=&9Q4FQ4J!#;u$!#;i$!#;`$!#;X$!#;P$!#;H$!#;@$!#;8$!#;0$!#;$&D4__p!#<2$Di2E4__p!#<2$Ei2F4__p!#<2$F!#3$BRQ2Z!#:o$Rf9Q1Sf2Q!#Sl&LQ1Gf2Q1^f5!#;e/!$Sr%S4a!#;h'7f9O2S4bf4O2Q4K!sb&8Q1^f9f:O2O3S4cQ1Rf?Q1Vf8Q!#B}$d!#;;,!sl$!wN&e!#5^%e!#5^%!#;:{D!s+$E!s+$F!$,A&ffO2Q!#Xp%!#6y&!#bS%2S4f!#:''G!#}T'Y!#;w0nO3S4gQ2jfY!#;z'JfnO2ff!#Yj,4ff5f6f7f8fIfQf^OA!#;Y%!#a01IfmO2S4h!wI0e!wG%iO!#aB+Q2qQ1^f0!vb$Q1P!#KD%jO!#cx$!x|$5!t',2jfX!u'/mO3O2S4k!sv2!sy%!tI/f!tI%l!#f^%Q!t02g01]:S4m!sb%Q4kQ4i!sQ0!#rH$1GQ4j!s]$S4nO1!#`K&^!s%&!vZ&4gO2Q!t9+S4o!sB$_Q4jg01][S4pQ4o!s}$O2Q2q!s3,O3!x~%g01^8S4!s@+!#mA%4jO2S4r!z;,!ub'!tJ&Z!v8/o!$37$!uy-g!{g%!tc&s!su&t!zt&t!tR&!tP,_S4uQ!sN&!sI$!up$!#t2&4j!tM3[!tM/p!tM4h!tM0v!tM&wO2Q1SQ4w!t&$!tM-_FS4xQ!sN&Q4n!wE'p!tB0\!tB/q!tB4i!tB0y!xd/!t5'lS4zQ!sA'!t5+!uQ2]!t5/r!t54j!t50{!sr&{!t5'Q4pQ!s<'!t&5^!t&/s!t&4k!t&-!si+4mQ2jf_!#m2&!z[+2m!z[&|O1S4}!s<'jf`O1!t=$_Q2mQ4p!s9'2m!zB'!s70!u/,!s?0!#t`&!~8$~!zE02jfa!sL&S5!%%n%5!$Ah$!xB'Q4u!sM/Q1V!t}&2S5!#{y&2m!ss&b!ss+!#K2$Q52!y70Q4x!sM/Q4|!y6,2jfcO!#pD,!sX'z!s@0!sX+!t?%d!vj+!s2$!x%/!sD/!sV+e!s8-4m!x/,{!$,E&!wD,!sA'|O3S53!wM053!wI-!s3+!wE/!s;&Q!w63!s{'}O3S5!$=q$S55!w?&5!w?4!sI&Q!w03!sm'~O3S5!$<W$S5!#P7%57!w94!sI&!w51!sj&p+01@O3S58!wA7!s<'!w=0!s`-AO3S5!#QN$Q59!wE/!s<'!sZ5B!$1Q'Gg01`RS5:!%7N&!zi&1QO2S5;!#=B&WO2S5<!sB'\!#=90!sK'!sY$=g01a:S5>g01aVS5?!t#%f!y/$0000i2G2H!$~\$GQ5=Q5>!sf'!s}/!sC$!tc$4SO2Q!tX+!s4$!#7{%T!tU2!ss%!t@%4S!t@,!t:6!sb0!t:+p+01`!t<-p!$%w&!um%!#O~&bO2S5@!tK=p+01c!tM@!sq+cO2S5A!tZ1!#CB<!#OM/g01b:S5B!#mR3b!#k?+!s:+Y!s:,!#Oq4!sL+^O3!s4-d!#Oh/!t7,!#m='b!sg4Z!t5,!#Pw-e!#PX-IQ3fQ3a!#7C%!#PbG!#O|$f:Q3i!#lE-!#kz,9O2S5Cf5!#PP,:!s2,!#P{4kf:Q3l!sL%!ss4:O2!sd/!#Qp-!#QBF!#dY;bfS5D!#L/U<Q3xQ48!#J{&6S5E!#N%+!s`@4!#fY+!#lh$4<!#Q7+4:O!$dn$!s8&!{=$F!#f|'O8!#PnC!s=9!tlL;!tl=2!tl4:Q1aO1S5GO2S5H!tte!#PBC!#h?&4jO2S5I!#fwI!#fJCwQ49Q!su+!w,_!yaV5I!ya2!wpI!wj&!s+-4;Q44O3!s:'|!x/&3~Q3z!~G&4\O3!xO35I!x=-5!xO'w!x<O!uU@H!uU0!sraF!srP!#oj]!#mj'!#XW9<O6S5J!tQ/!ywB!xQ0!#W/q!s+$Bi2H4__x9!s4$Hi2I5__x1!#;0$I!s+$D!#:dD4|g01cJS5K!#;D$S5L!#VF%5!#Cq'f:O2S5Mf6!#Cb,!sM15Mf8!#D#-!#OK+!#l/%f3!#N^/Q4nQ!t@'!#Q<1f7!#kP$!#Jb,6!#Jb-!#QB&f;O2!%3,$!sm/f:!#J`$5NQ5NQ1RQ2cf@O!#YM&7!#C\,!s+J!#l;O!s+$H!s+$I!#X9$f0Q!$;~$cQ1WO2f8f?fFf>f7!#D8/J!#l[$t!#lC%!#@I$Ef=fDfJfKfTf`p+01]OB!#WS$i2J7__sat14!s7$Ji2K!s7&5!s7$Ki2L!s7&6!s7$Li2M!s7&7!s7$Mi2N!s7&!zB%Ni2O!s7&!zM%Oi2P2r1!s2$Pi2Q2q!s2%Qi2R3H13!s3$Ri2S3H12!s3$Si2T3H1!sM%Ti2U3H10!s3$Ui2V2H!s~%Vi2W2r!s>%Wi2X2q!s2%Xi2Y2H!t[%Yi2Z2H!tx%Zi2[2H!u=%[i2\2H!uZ%\i2]2H!uw%]!s+$3i2^1q!s1$^i2_2H!tr%_i2`2H!tq%`i2a2H!tp%ai2b2H!tK%bi2c1H!s1$cQ4hfPO6Q4Vf6O6O3Q!#w:&cgS5Og01dUS5P!$Ao%4!%ZH$4HO3Q38Q19Q1MQ1N!#E2+H!%[L$Q19!$E-4Pp+021p+020p+01op!$Ax9!$IgJ!$Bu+Hp!$BW&RQ29p!$Bd1!$E=5S5Q!$E@'22!$E@421O!$E@&S5R!u%1np+01mp+01lp+01kp+01jp+01if!sK$gp!$F<1r!t_,O2S5S!#Vw$5TO2S5Up!$H:4!$FLKp!$F3:!$EO$T!$EO%S!$EO%R!$EO-i2d2a!#fY$d!x9%g01eBS5!$MS,4f!ty&WO2S5Xg01fJQ11Q1bO1S5Yg01g2S5ZQ5YQ1Tg01gUS5[!s4%O2O3S5\O2S5]O2S5^!yB$LQ1@!%SG$5_!s1$DQ5_g01hHS5`!#vL%Rf0Q3RO4Q2X!tc%iMS5aQ1>Q18g01j8S5b!s1&aS5cQ1>g01k?S5df0O1O4O3S5eO2S5fQ2Hi2e2bsn10112700021112e00!t'+l?S5g!y-$Y!$|4%5hO1S5iO2S5jO3i2f1b!vD$fS5k!{Z'!v?'5WQ5]!{x$5kg01m@S5l!vT%Q!$I7$LQ1GQ5W!sR&!v5%g01mcS5m!sA$TQ1GQ1LQ!v--Q!v%+S!t8%f0O2S5n!v4%!uM$!uG;Q!uB+!${j$5oO1S5pO2S5qO!#et-@Q1DO1S5r!s^$Dg01n?S5sg01oDS5tQ!u{%uO1O2Q5r!to2f0!tT<!t5+6!vI&5i!xg&5_!tq%!uC%v!sP,fQ3>!ul$jO2Q!xW'Q!xR$Q!xM$Q5dg020IS5w!tf$!xS%g021IS5x!s9%6!vS,RQ5U!vI$g022VS5y!s>,SQ1mg023dS5zg024iS5{g025nS5|p+01Kg0276S5}!%%=$O1Q1mQ5zQ5{Q!sG,8=S5~!sG?9DS60!sG3tQ1Mg02:JS61!z#%!sB,u!sl,!sK$;RS62!sK,wQ5z!$?E$!s$'S63Q!$D#<!s%CWO1!s$GS64Q5uQ3RQ5Uf5!$Lr%5zO1Q2X!u,%O2S65!#?S%!sA%g02<aS66Q63Q64O2Q65O3eQ3>g02=gS67!$DM$68Q1LQ!s4$g02>FS69Q!z'$!sR$!}O$2?JS6:!|F$Sg02@IS6;Q64O1S6<O2O1S6=!tH&9Q5UQ6=O3eO<O6!sX$T!|x$f0O!#<5$c!#8-1Q5XO2!}o&S6>g02@iS6?!~++6!}G<QQ6>!}=P3!vl&2S6@O3e!t#>5^!t#A!sf$g02B;S6A!u;%Q5aQ5Y!s2$\O3S6BO3S6Cg02B`!sD$Y!s>$!uE'g02Ck!u>,CQ3R!tT$e!}<$eS6DO5S6EQ!tw/!s5$Q5_e!|~$E9S6FQ1JQ5Q!#<$'!#;cL!#>h2I!#>h$S6Gp!#;{+!#;V~!#;V<Q5ZQ1>!$=<&:!$PB92!sA-:Q2>!|=3H!|P5IQ5[Q1>Q6IO2O3S6Jg02FFg02G2Q4H!tE$<!tE$tO1S6K!sT$!s7$!ss$!sY$L!sL,2=O1S6M!sL&6MO2O3Q5\O5S6NQ4jQ2:g02G^S6OQ19Q!s+@g02HK!#<x$6P!zs%!vG%2Q6P!#<j&p!$_X$S6Q!s;2lO2S6R!sv'!sf-]!sf&S6S!sV-20O2S6T!tT1!s\-a!s\+U!|N&6GO2!sO6Y!sO+VO4!t//!~#$W!uc7!sd-c!sd+X!s;,j!t78[!sQ+YO4S6Z!s@,nO2S6[!t2<_!s_+\!s;,fO2S6]!sT6W!sT+^!#`t%2H!w~=!s_-d!s_+_!s;,k!uA8\!sQ+`O4S6a!s@,oO2S6b!t2<`!s_+c!s;,gO2S6d!sT6X!sT+eO4O4S6f!sB%Q5R!te,!t8:b!sb+gQ5j!sG6Z!sG+h!zE/mO2S6i!s}<^!s\+j!tZ'U!vA8V!sO+k!wM%O4p+01T!#9,&!$\f=:Q!%s>&S6lO1S6mO1S6nO1S6o!~g+2S6pp!#HV8S6q!#<H%1?O1S6!#Bn$?Q6JO2S6s!#;%$6rg02I8S6tQ1JQ2FO2Q6sO3dQ3>Q4Gg02J:S6uO2S6v!#N{&2JZS6wQ6JO1Q6u!sR&1@Q1ng02KZS6xQ1GO2S6yO1S6zQ2XQ6yQ1pQ!s?$Q6NQ4jO4O2S6{!tR&zg02LFS6|!s{&{O3dg02M!#OK$!uF%!uS%!#:=%UQ6BO3Q3RQ6D!#D5$g02NHS6}!tT%OPS6~Q1BO2S70!tI$~Q1Bg02P9S71g02PbS72Q1<!wu$Lf0!|$=!s+%kQ6]!#4W$6iQ6j!~~/1O2S73!sO'g!x}&!#:/1JO2O1S74O1S75O2Q6h!{0$76!sn,3O2S77Q6fO4S78!}dB!#65%S79Q6RQ6SO4S7:Q!#5^+U!z@,hO2S7;Q!#5,$S7<!to'!#QM32!#QM'O2S7=!sq'ZQ!#4B+\!sc4rp!$nZ'O2S7>!$oY%S7?O2S7@Q6^O4S7A!{b&5p+01U!x4&2!%;I&4jO2S7BO3!|$%2H!sN%SO4!%Wn%7Q6}g02QRS7CQ6qO2S7Df0g02RYQ7DO1O;!#V/0!#N,%O1S7EQ!#V+6Q!uf$!#V10!$q'6!#>WJ!$r$+Ip!v-'S!#V+%!$qo,!#V+77FQ2:!w#&!xf/7<Q!wK,!s+%XQ5vQ6YO4Q6[Q!vs'!tN$Q!~d%T!~d&S!#T<-!#Lx&!#T6$2SbQ7EQ6GO2S7GQ!#S@%9f0!wS%g02ThS7H!#FL%!vo+!#OZ$7IO1S7JO2S7K!sH&75O2S7L!xc%M!#N6-!y>+!st+7EO2!s1&6G!z#'N!#H:'7NQ7N!#DO%19Q7G!s5%g02UES7Og02UmS7P!u5&3S7Qg02VY!uE'!$oh%9Q7QQ7NQ19eO3Q!#E'$7F!w#K!{F%!uY%R!w20S7S!w5D!#Cs9!#D#1!sA8!s+'2A!#Ci'7TO!#C|27U!s95V!#D7%7VO2O3S7Wg02WaQ7P!#D2,bO1S7X!#D2+!sn$2O3!sI&!#DM-!tD$!sA,1PQ2@O1S7Y!sI&7Y!t5%ZO4S7[!#DJ$!v|6!s8&!#4C5Q7MO2!#4>%Q7=Q!vv/!#;\2:Q!#;2+S7\O2S7]!{O:Q3>Q!#;&'7WO2S7^!#;&&Q!#:}$6pO2Q7^O3dQ!#:m&Q6wQ7W!#:h-!#:P4!u\$O4O2S7_!#:P&Q6|!s^%7_!#:K$XMS7`!{Z$9Q6}Q7C!v5,!s+<^Q6d!#9L%[Q6\O4Q!#E?+X!#9?8K!#9?$aO1S7bO2!z`$S7cO4S7d!#9B+!tz$eQ7<O4S7f!#9BB!#:x$S7g!#:{&S7hQ!#:q-5v!#:O%!#92;3!#92/!#An1_!uA1Yf6!x=%jO1S7kO2S7lQ6`O4Q!#D`+c!#9_8!#fF$O2S7m!#9_'nO2S7oQ!#DJ%7p!yc'VQ!yA%U!yA&!&$z-2i2g1tpB012gQ7OQ7PQ7JQ75O3Q7Mf0O!$DU&7IQ1G!#954R!ui$!#9:/!%'?7!#PkJ!%+<+Jp!u\'T!#95%!%+',!#958q!}6-!xY4!x72!vs/7Hf0!#7>&b!x$%!#@#'Q7iQ!vhI!$G}074!vN,!tg^Q7j!&5w$!t_]g02YWS7r!#8L%!#4QR!tX,IQ7!$OU%!#4a1S7sO4S7t!tW%!#4E;S7uQ2:Q!#ED'!#6T'5GO1S7v!#6w+1:!#8l6!#8u-!#9;,!&>X$!#8U-wO!#8h3x!#U?%7yQ5pQ7t!#B^&!#KB5:Q6nO1S7z!sd,{O2S7|!uM%7@!uM4}g02Z]S7~!#[I'[8S80Q7uO1Q2HO3Q1Lg02\>S81Q7CO1g02]FS82!wY$uO2S83!#6$%7}O2S84O3!#f,%2HO2S8!yk$!sb,^BS86!tO'g02_MS87Q1Jg02`OS88Q7Bg02a6Q5PQ4HQ4HQ7y!#:}&M!#:},w!v3&89O5S8:Q71Q!x35O5S8;!#Eg$SO3O2!tV'Q1L!s1'f0!#86+!xL+7y!#`-+!#5<$8<O1!{l\Q7aO2O2S8=!{p4S8>O4S8?!xB%VQ!wp%UQ7o!{x32S8@O3i2h1m!|&$hQ38Q4G!vC$G!uG-!s-$0!s4-g02abS8AQ70O1S8B!sG%O1S8Cg02biS8DQ1!s<$8BO1S8!$VE$h!s+$gQ!sC&DQ8Ef1Q6}Q8Bg02cQS8FQ!#NS,f0f1O4Q1wg02dXS8GO1O3O2g02e]S8H!t%&Ig02feS8J!s6&KQ8IQ8KQ8K!#cw%8E!#cw$f3f1Q2NQ67f2Q3Og02gmS8LQ67f0Q3OQ!s1e3OQ3Vi2i2p5i2j2p6n0112i00031012j!s'$00Q3Ri2k2p4!sE$k!sE'i!s'$00Q3Pi2l2p3!sE$l!sE'k!s'$00Q3!%+K$i2m2p2!sJ$m!sJ'l!s'$00Q3Oi2n2p1!sE$n!sE'm!s'$!sE&o2p0!sE$o!sE'n!s'$!sE&p1p!sD$p!sD'o1!sR%S8Mi2q1n!sD$q0002001112pS8NO4!xa%Q8Ef6f1!#p]'f3Q!#u~'1f4O2!xc%Q!x^%!y]$Q70f0f1i2r<access_valuei2s?!s6%ed_range!#vU%200012012r12sS8OQ1mQ1n!|<$!{>$PQ1p!s4%f3!xd&4!wu$M!u/4O4!tQ&1CQ8GO1f0f0!t36O3O3O2S8Q!yt$Ii2t6report!#jU+31112t0000Q4GQ8Eg02hRS8RQ1Jf1Q8NO3!z[%n010!s#$20000!#k=31!sd+iZS8SQ1Jf4f2!u<&3!u<:S8T!wE10g02jZS8Uf4f2g02k^S8VQ8TQ1_f3!&;q%3O2Q!uG'!u=8!tz0100i2u1ci2v1v!tO$g00081112u10!s':3112q1221204!s1+v12!$5X$h!#BH$i2wCinterp_eff_!x`&sp?1!wH$wS8W!v2$Dg02l[S8X!&1s$2m9S8YQ71Q8?!#><2O5!sH%aS8ZQ1>Q4G!#RC$nIS8[Q89O1S8\g02o1S8]Q7n!wZ1S8^Q1?g02oVS8_Q71Q6~Q1=Q4GQ6~Q8[Q7yO1S8`!s@$!#7],!s+6eQ7;!#IA%bQ6cO4Q77!sB'_!#IA8LO2O1S8aO1O2Q6`O4S8bO4S8!#dA+25O2S8d!#8{=p+01iO2S8e!#8m%!#ffC!#K81S8f!#K;6!#Tf'NQ1Yf7!#:h$gQ8!#:,%h!#K@%!#J0=4!#J0,!#;:09!v,,8gO1S8!u7$jQ6SO4!#Bi;!#Iy'!#Z;$O2S8k!#Iy&8lO2S8m!#B~%O4S8nO4S8op+01W!#\[%7]Q7BO3S8p!yY%2HO5Q71!#=P0!#~_%f0O3S8qQ8o!#<K$WQ!s\/!|901S8rf4i2x6c_regsi2y7c_f!s1%z4c_pci2{6c_fcsri2|!sM$s!|e%u00015012x12y12z12{12|!zA&8rf3!sLC9Q8rf2!sLC?Q8rf1!sL?!w-%!|I$Q8\Q8]Q8l!|71O2O5O!$1G$vO3!ux1p+01T!#8;$70Q8OO2S8sQ8J!#>i%tQ8H!s1&u!#4'$3!#4'01n!#>G$!#B66!v&$f1f4!vODf1!vNFf1!vMFf1!vLA6~Q5_f1f0!sK>f0!#P{0}6resulti2~2m'n200112}00012112u12~S8v!vR$CO1!vO$CO1!vL2}!vL$8@!#`_-!$02&Q5sQ5tQ5oO1S8w!$0$,!#Ca:Q8BQ8C!#Ar'!w:%!#=B'!#Bz&!|/4e!{z-!#EG$VQ8m!#Ju%!&kh$!#=&,Q8l!$#^$1wQ!#C^$S8xO3O2!#;@$Q8RQ1JQ7nQ3R!#;zK8sQ8tQ!ya:!vbS!$2g'!u#$!vM-!#IO6f0Q!#H<G!wi0>!w:,4!$3I<Q5w!x&$!$3D$Q5x!s4%!$3?,SQ7?!$'J%y!s9,>!$2A2LQ5}!&2W$!$2]4LQ5~!sB=60!sB3tQ1MQ61!#fx$!s=+8w!$2o-Q62!sF,!$2j58yQ64Q8wQ3RQ7?f6!$1`48wO2S8z!$1`/Q66Q!s`$O2Q8zO3eQ!$1K,Q69Q!{I$!$1F&Q!$1A$7>Q!$14%8{!#gx+?Q8{!$14'!{uD!#?f&Q8XQ4HO1Q8YQ8;O1Q!#?C,!#5x%7?!zi1Q1?Q!#?%5`!#@E-!#9<$U!#9r78q!yt-!sO/!#9e2|!#5cEQ8|!#94G|!#94G|!#94F8^!#8rBSO2!}ti4O3eQ5OQ5PQ7?O2f2O6Q83g030>S8}Q1JQ!#Z3A!#kl3!#kK07xO!#Y@28~!#k&%8~O2O3S90Q8:Q4j!#hB/90O2S91!#hB17]O2Q91!#hB290!#hB@!t,$O4O2S92!#hB-!s^$92O3dO>O6O!%cm$9Q7JQ!#u>'!#__-!#BQ%dQ7e!s2'!#^,05v!#Am'Q2HQ8>!#_H'!#58;!#53&!#pi1!t,&6!#Fw,a!#fP/7R!#e{%!t9%7sO4S93!t4&!#\V8!$5S<!#pR=!#p[,1:Q!&~7$!x4$94!xG3!s$3S95!xW&95!xW%6g031FS97g0322S98!#\A%!#`G-!s~$!#p[56K!s<+1!#`}$99Q!#q<$!s/$!t0%:O4S9;!#pV%!v-'!#3q%Xg032dS9<Q18Q7JQ7JO3O1S9=!#p75!#`T%mO1S9>O1S9?!uL,@O2S9A!s[6!#`~,9BO2S9C!#M819D!w_8!#p}196O2S9E!{a3|O2Q9E!{a46!{aA!v'$!{a%F!{a06O1Q9FO3dg033QS9!vB$!#pz7!{W>7l!$%A&9H!{Z,S9I!{]$!$S+$!#=n7i301ypB0130!we&9=!#J{&|Q5aQ99Q18Q9:O3O3!s?,7B!#5c2Q9Dg034[S9JQ9=Q7{Q9@Q9BQ4jQ99Q9:Q!%n;$!w{%K!s4'BO2O9O4g035iS9!vj$9=Q6ug036ES9M!v~&!yI$6`S9NQ7KQ7KO2S9O!w6&S9P!sL&9N!#lh&kO2S9QQ9QO2S9RQ4H!$`R-4GQ9O!$YG$!t+'Q9R!st&!sM%g037=S9SQ!t4$!$cQ%R!t5+f1f0!$Z2&!$a-$2f1O3S9T!$a`/1f0!t2+9N!sJ$2!tZ-S9UQ9T!sF,3!%SU'!tS,_!t9%f0n20!w5'1!{&$!$yh&!#W+$qS9V!tv&9U!#c7,qS9Wf0Q!v&$!sF$!$w-$!$w++h!tw$O2S9X!$uG+!$hGD!%W<'!$h9@S9Y!tD$!v,$0f0!uQ$!s>$Z!#q]'8iO2O!$^o$CO!$_7$cO4Q9Pe!v9'=!w`$eO4!||'uQ9=O3Q5m!s4&4!#t|5Sp+024!#u%/!%yB7!$FnJ!$FZ+Kp!#T_&U!#t|%!$_4,O!%|P9!}~/8cQ!#XM:8j!$5[&9[!}~&nO4S9!tQ%!}X%f0Q9AQ!#5&2p!#K}%!tf&!#:v3!#s;%qQ2:Q!~u&Q9Cp!~v9S9]!#~#G!#Wr/TO2S9^O2S9_!#~=37cO4Q7eQ!#4L-!tR%!#ql4!#81-`O2S9a!uJ&HQ8!$3Y$!#GC&m!#GC&9bQ5wQ8=O1S9cO3S9d!uB/eQ!#r,&Q80Q9]!#r$+!#GS+2Q1JQ9]O2S9f!#6|%9eO2S9gO3Q!#qk/Q!#qf+Q8!z4$!#q\%38?!#q\+!#ug'3AO1S9h!#ug0:!#>%3!#ug9!s5+!%x\&!v5%i!s3/j!s3,!s9'k!#rl%9l!#s25!sW$!sD$m!#>5&!$/j,!t&$!sD$nO6S9oQ71!yF6O5S9p!$:9%!#sPE!y_BeQ!yI+!#bE+8bO4Q8dQ!{o1q!{o%!y&%V!y&,U!y&&8k!y&+r!y&$hO1S9sO3S9t!#sD/9u!|%&!#s?K!#Me4f0!#Md$71Q!}X'!vA%!#V>$O!#j'$D!#:7+8l!$89'!#AB%[Q9mO1S9v!#]76S9wO2O2g038kS9xQ1>Q9wg039SS9y!sh-nO1S9z!sh$h!#]y11Q8_Q!#fx'9lO1S9{!u#/!#=i$9C!#b#$9!#XM%2HO5S9}!#gIG!#MA%!|J$~!x5H!vI&!t:-!#?20O1O4S:0!#QW%9wQ1?Q!uu%!#@1%!vL$!#dq1!$,w$O2S:1!#dq&:2!v+1f0!v+,!u|%!uSBVQ8e!uH&TQ6U!#4r$!sB%!#fo-!#iv-M!z;$:3!#iv$SO4S:!$S?/6O2S:5!sk&!#hu8!$2o&!&^g$:6O1O2S:7!#hj%S:8!#j,C!#k|E!#j&&:6Q:3!vL%9!#kx%!#iv=5!#iv;gQ:7!$Iz$!#~:4:!$-q+O4S::!xp%X!xp&W!#V9'!wTD!su$g03:;O2S:;!wa4!w1$:5Q!vA'!t99!z'5!#U6&S:<i312okn01131!sI'!#UM4U!#UMi!#44'f!#44Yf0Q:0Q:<!u#1!tq}1DQ9cQ1D!tqF!#d=%S!#`h%U!#dg'!#ek:!#8'4O5S:=!#80'8lf0O3O4Q!#eF%!#x/2!ueli321lpB0132!w]R!uj$!#hF:!uA0Q9sO3S:>!uE~!uE'!#f5+1B!#Ay'7nQ9cO3S:?!#b6%BQ9dQ:?!#G~$1BQ9tQ1BQ!#ge6!}]D!#=d'!}PAS:@!}S&a!}S'!#my0!tA,!sP5!u?&V!#>6%:1!#>6&:AQ5wQ:9O1O3!ss/!#j<+!#i5+9uO2Q:>!$nv,!zm+T!#l1%4g03:`!s;,m!#h42MQ5}f6!#hP8MQ5~!sB=60!sB3!#hl&6!#CO$!s=,8<O1S:B!#ht2!sN+!#ht5:CQ64Q:BQ3RQ7nf7!#ht4:BO2S:D!#ht3!s`$O2Q:D!#ht5:B!#ht-9b!#hd+nQ9b!#hd&8VQ3RQ1_Q1>Q9yQ8=!u^$2g03<2!s4%6!#3HTT!#>=/!$%,3:E!#3e=!#>3-!#FM'!#aC%!#9uI^Q!#@m'!#LGF!t+/!#ie1:F!}=+:E!vJ3!uZ&!#CU$=!#CU2S:!$Uy$3!#tF4!uv'!#tF'!#3\}gO3e!#FU+:EO2S:HQ:H!xQ$=>Q:H!xQJ!#n[69p!#G`47nO2!t-$!#D7%:EQ:GQ8_Q:FO1O4!#DY%:E!#DY+9w!#Cu1!#FMI:;!#FBk!#mM,!#?4?T!#=Ajg!#m[,nO2f3O6Q9fQ!#mV$!#ULA!#mVA9k!#Pu3:!$vk&:!$vk$:JQ9o!#mV2:JO2S:K!#ds19CO2Q:K!#ds2:J!#dsAo!#ds&:L!#ds-!s^$:L!#mV'g03=!#7Z/:Cf7O5!%`p+7mO!&+v&7mQ6;g03>lS:MQ:!$J`$2!&&I'3@5!#@O'9rQ5t!#Pa$:Np+01Ig03AGS:Og03Ac!#@w+k!#8;2NQ5}f7!#8W8NQ5~!sB=60!sB3!#8s&7!#8s2!$H/$!s=&S:P!#8|27!#8|>QQ64Q:PQ69Q:NO1f8!#8~5PO2S:R!#8~4Q!#8~%R!#8g%67!sm$P!u-$:O7Q1IQ1J!#A3'9rQ5s!t4$!$FR$3C2!vY&VQ:!uy4OQ5}!''p$O!sB7~!sB=60!sB3!vY'8!vY9!s=&S:S!vY38!vY?T!vY$SQ5tQ:9O1S:Uf9!v\6SO2S:V!v\5T!v\&V!v\1S!zE$:OO;!&3~$!#A#':A!v]$UO1O3Q:1g03D>!sl%Q:U!&G{$3EES:W!#Rw%!#cr$O2S:XQ6;!%3xG6!#sZ;S:YO1S:ZQ6<!|E%FSS:[Q1A!$0{%!$;j19!vT%!#R~,NO2!#>J$!sv$2O1f2Q4IO6!%cy&^Q:X!#CQ$2g03G3S:\!u>&!#f7$O2S:]Q!tO'Q!tJ>:!tJ4O!tJ3S:^f3!tM,^!tM$]!tM$Q:^!~d&Q!&^5'!tV%!#gl$O2S:_!sP$S:`!tz$HAS:a!xK$GQ:`!sq$_!#W0$3O1Q2G!'vV$:bQ1@!s1&cg03ICS:d!t',!%GH$O2S:e!t'&f!u]B=!u]4R!u]5gQ:eg03JOQ2XQ!&-W%!s1&1WO2!tl$G!tt&GO1Q:bO5S:hf3f2!#dk%1GQ:f!uK$e!%E9$:!'IC0^Q:fQ:gO2S:j!sM&1W!#8e$kQ1RQ5>!s+&5>O2S:lO2S:mO2f1Q7~Q:kQ:mg03KRS:n!su,!%w4$^Q:i!$ud$:o!t$'^Q2?!s:&pO2S:qg03L0S:rQ!%V9+^f0!sI$pB012gS:s!tp$if1O6Q9!uG%qQ:oQ5l!uJ%Q4jO3O4O6Q7~Q5>Q:lQ:O!s2&5>Q:OQ:OO4S:tO4S:uO4!|w$LMS:vQ:e!t&$jQ:hO4eO7g03MOS:w!v2%!sE$h!sU$NU!#5@%\!xa,!#D8$O2S:x!xa&y!xX9>!xX4S!xX'S:z!}T%{Q:xQ:hQ!#ZS-;!#ZS%S:|Q!+$~%p!$e;/Wp!%7$&Yp+01ZO7S:}!#y'$JQ38!#Is&7g03ObS:~!|;,!t2+<!t2';0!zn$M!t8/\!t37!tQ$O!#:2$!&iI,!%8M%2S;!#O8$S;2!#=A';2Q6;!'WF%;0O2!xJ&qg03P<S;!&kE&:y!|A,:{!{g$;4O2S;5!~-%!~I,x!{o%;4!~I&S;6g03PcS;7!y\'SQ1Gf!#vi$7!s4%Q1Gg03QHQ1S!#wD$!$2>$3!sK&S;8Q;5!t0,!se-2?O1S;9O2S;:!s>/;4O1S;;O2g03QfS;<!{+-!{5,!tW0!s19^!sS&3>!ts%RL!t~+RoQ1^!t~&!%#$&!#y2&;=Q:yQ;:Q!tH_;=!z9$x!#6,%:xO2Q6<Q;9g03SSS;>Q6!vs+GQ6;Q6;!ss:6!#Qb$G!x[+!vw'?Q64Q2?!sD&2?O2O<S;@OBQ;4Q;;!s>&;;!#<R%G!s=%O3eOBQ4TQ4T!sH&!xt%!sH$!s=$O3eS;AO<f3O4Q;6Q!y`&TQ;2O2S;B!#::+;!#h&';CQ!y;=;8!sV$!t>'!~<$;DQ;2!sj&;9O2!w3c;1Q;1!ui'1!w3'Q;@OBO<f5O4Q;C!u@$!&Ly0!#zf$O2S;EO2S;!&:-&;EQ:ZO2S;!v<%S;HO2Q1RQ!sG/1v!#G>'S;Ig03T8Q;FQ;H!sL1!tw-vO1S;JO2S;K!s_$g03Ta!sZ$FQ3>p-0Q;!$/3$!s1%Q;FO3eO3!vxA;GQ;K!v\dEQ;E!v\'EO2Q:ZQ;JQ!zdN;?Q:YQ1v!xR'vO2O<!z#+;AO<O6f9O4Q!vI$UGS;L!#5m1^!#5c1!#6%']O7O1S;MO1!x%&6;Q;M!#5M$L!#>J>B!#8p3W!#>J0S;N!s{0N!|m$!&CO>!s%%!&OW1!&mt'!&O`=_!s/'dQ!&kH-!&OLQ9Q5CO4f9Q!&O289!&O20kO4!%|gE!%p{?Z!&c,,;!%tg54!u>'!%sCe!t5&4Q5F!&f8%0!s}m!&kv%@O2S;OQ!&gB&5F!t0g!%}&-44Q;O!v-L!%{V:[!t?B3Q49Q!&eO'!&hZd46g03UlS;P!s7$!&No&1kO2S;Q!xMi40Q46Q3z!sr2g03VO!s]85J!%|OL4Z!%|%$5I!xG%!&Q011f!#a[%!%~}&!%x-v!s+$H!s+$D!s+$E!#3QE!$:y$Q!&OL&4bf3O2Q4KQ!&O0$=Q!&N~$Sf8Q1jf5!wY$!s7&f9O2Q:~fA!#CI'f8!&BV-^f7!#z<'!%vB~!%vB'!&OO%!'M^'!#G8-AO2S;R!t^$!#G84a!#8:+!#8X'_p+01`!#G84!%AG$O2S;!%nF$!#F@%TfwO!&P8&jO1O1Q58Q2jfjO1!s_/@O2!'D4$X!&P3,;SQ;RfHfIfZfb!'R~$Mp+01N!%wg'335cst!%u\$33i344cstr!s4$4i353HB!sA%5i364dHa!s4%6i374dHl!s4%7Q!#JI':|!uz&:}!uU&:yO2S;T!sF'yQ6;Q3R!sA%|O2O2e!#;/&wQ:zO1O2g03W3!s2%6Q:~Q!sc%;5!sV'!#Xw1\Q6:Q:yO1Q:{O3Q:|Q:}O4Q:WQ;1!#V>G?!#<;3T!#Wb38!#V;$;BQ:\!#Az$!s~E@!s~4U!#T_3;Uf9!#W>1;E!#W>$;U!#W>9!%_%$O2S;V!#MP%WO2Q!#W9';W!sl$V!#W9+:bQ:cQ!#V|-!%_v$O2S;!#Yz$S;Y!uCBC!uC4X!uC5ZQ;XQ!#VL2;Y!t^$X!#VL$;[!#VL1;YQ;!{[$\!sM&!#VL%;]Q!#V6+!s3$Q!#V1';Y!#V1';[!#Uu$;!vZ%XQ:pO2S;_Q!#Uy':s!t2$[!#Uf,;_Q;^Q5l!td%!#Uf+!#UD$Q:vQ;X!s[$\!#U?&Q:w!tx%!uX%O4!uV$!u=';!#G:$S!#Iw%`O3S;a!u\1S!'%V$;bQ;bO3S;cQ:lO2S;dO2Q5>!uZ$aQ;d!to'`Q;Sg03X:S;eQ;SO1!t@%!s]$!#FL&bO2Q:t!u$%OO4g03X[S;f!t:$!+Sy0;SQ;b!+Sc%Q1mg03Y^S;gg03ZbS;h!#[g&T!#[r+v!#[r4!#sx$;gO1O3S;iO3S;jeQ;jg03[fS;k!tC3!z$%!%==$O2S;l!u~$l!#Gg$!+U?%;mp!$H%&c!sE&!zM%n!zD9E!zD4Z!zD/S;oQ;lQ:hQ;if1!#X#$LQ4IO<Q1zQ!t;&!#3=%cQ6:Q;nO1Q;oO3O3!x?&5>!z5$S;p!x-$!x1+!uC$!$I\$O2S;q!t|$q!x_&rO3S;s!x_1q!x_&tQ;tO3S;u!x_&!s;$wQ5>O2!#\n&mQ:O!z:$S;x!xT$w!y%'sQ;v!y%'rQ;qQ;eQ;q!x|+u!x|-t!x|1O4Q;f!tT$!w\2j!#:X+CO2S;y!+[i$;y!+[i3!t>$t!wq&!yO$Q;gQ;h!#a{3!y?5!y5%zO3S;{eQ;{Q!y56!tW-DO2S;|!tW&|!tW5!wD%!$N#$O2S;}!w$$}!ya/O3S;~p!%n`&e!sG&!yc$<0!yc9G!yc4\!yc0<1Q;}!yc$zf3!yc%O!yc,!t;%!yc&eQ6:Q<0O1Q<1O3O3g03]1!#a8%f!s'$!$-=%!u@%!$PF$O2!$-I&<2!tp9H!tp4]!tp13p+01NO6Q1~!t<'!t`&fQ<2Q<3!t[&^;!sE&g!sk$Q!#@N-F!#``&<4!tp,!$R=$O2S<5!vc&6!tq9I!tq4^!tq17Q<5Q:hf5p+01TO:Q1h!#=R+g!vV$6O1Q<7!$JD$]Q<4O4!sE&h!vT0!$S~$!vT+!t^9J!t^4_!#:F/3Q1B!|A$B!'M8$L!s0$!t>&i!t>0!$UC$!t>BK!t>4`!t>1!%Y<'!$Vr,hp+02Ip+02Hp+02!%ve,p!%vb-2!wf$7p+026p+025p!$WQ3!%MT$!%ww+!w~$!t2$j!$Vr%!$W^,!$Vr7!$%^A!s+%PQ6i!$%d$!$7Y&!$E~'DO2S<8!sO,8!%00$S<9!sL/HO2S<!$8`1!%lV+29O!%lV%<;Q!$GT7a!|6%!'u_$!sf+73!s\&=O!$Gb/JO2S<>!u?9!sK+;!tB+?!s;,BO2S<@!t0-7!sJ&A!t-/FO2S<B!t$<7!t$+C!uD1Y!'[2$S<DO1O2S<E!v~-b!sY&FO!%svN2<!t:+G!s;,CO2S<H!u<-!$Kc$S<IO4S<J!sO,GO2S<K!t'<8!t'+L!u?'!{d'<DQ<<O!$IV/PQ6T!sU&M!$J;?!+7^+O!%t/A2:!tP+NQ!vM0W!s=&O!w^/EO2S<P!ss3:5!sR&Q!t`4r!|0,!&Hd%!uG2[!sa&R!w\%O4S<S!}$$!$?H%kQ2Hf1!$qgJ!$q^-!$qy4!sY2!s%'3BO1S<!%cS'S<!%cK,S<V!s3,!s$9S<W!$14%<!#H#$<XQ97Q!$r%'!$\a-!st$!%cC,T!sA-!%cy,99!$q12!'V/-S<Y!$rB%<!%cr$<ZO4S<!%cr&!v^'!$rB&Q!$r=$9^Q9^O3O1S<\Q7]Q9A!$=L1<]!w65!$q>1<XO2S<!%c=29aO2Q<!%c=3<X!$3I@<!%c='<!%c=/!s^$<_O3dQ!$q9=!s+5<R!#6:'<PQ<Q!zv/IO2S<`!sO'N!#3;/5@O1S<!%@u$<O!#5>0KO2S<!$yZ&<JQ!~%+!}f,!#4#&M!wa%cO1S<dO2S<eQ!}\%!#3qL=!}B+fQ<8Q<9O4S<gQ!#7}'!#7b+!#3''cQ<!&ep&!#7J-!~r6J!~r;<?Q<eQ<AO4Q!#6q'!#6V+!~$1!&3_$!~$/!#6M&!$<v$m!#CL$lQ2Hf2!$Ij-p!$u/-!zR/8]O3O1!$^;&a!$u?+<ZO!$u?+9a!$u?6<]Q9JQ<\Q9`Q7\Q9@!$u:%<Z!#I&%7\O2Q9KO9O4Q!$u&$<\Q6uQ;D!#Jf&!+zd%Q9^O2S<hO3S<idQ<iQ!&E:$1!&E:&!$tK%Nf0!#zF$!$tQ%0125Q!$us,Q9N!#t^$O2S<j!$un&<k!sG&<jQ4HO3S<l!$tM%<lQ<k!s2&9SQ!sY$4IO4Q<h!&<q-!t+-<hQ<h!tP+!$qP&!uM$!$qP1<\!$qPBj!{I$!y3$p!#Af%1ip!#Au%!#Af+2:p+02!#:N$p!#Af=!&:_,bp!#BE&l!#A\%!&:6,!%gN7<m!~@FF!~@,BQ<CO4Q!#?k'!#?J&!~3'AO1S<n!~3%A!#9N$o!|x,LO2S<p!sa'!|q8!~6'N!~6%qO1S<rO2S<s!|x&!~6M>!~6+t!#4I&S<uQ!#4?5!~6+qQ<n!|p'O!~6@K!~6<GQ<sQ<!yd$!#4e4!~61!wd%!~60!#4j%S<vO4S<w!xN$Q!$uM&!#965!xj$Q2Hf3!$uJ5!%}s%3_CQ<dQ5]O2S<x!tV$!%}s03`LS<yQ1>!uY+Q!w;%z!|b$O2O2S<{O!%}\6!s]3dO2S<|!s]-}!#KT%!sW4<|!&FO%O2Q<}!%}w+<x!s5&!&SI+3a3S<~g03a[S=0Q9yQ<dO1!&D{&>!&D{$=1O3O3S=2g03bG!ug$\!%~=,=2Q<}!%~=/<mQ!w#'9A!vf5!#A'6!$tc4!#@k35G!#@83=3!s954!#@K%=4O2O3S=5g03cP!%3M5!sc$!#@J+!sA+7v!s<%!uq$6!%|_/!z3&oQ!|zA<{!#:]'!|c%<v!#9E$n!zf'!%ly09>O1S=!+e|'S=8O2S=9!z@7!#@M/=5O2S=:!#@M2AO2Q=:!#@M2=5!#@M@!ua$O4O2S=;!#@M-!s^$=;O3dQ!%|_R<M!#56+KQ<LO4Q!#?c+G!#4G0!#Nv&dO2S=<O1S=!+CQ$<I!}l$=>!#4,+MO2S=?!sn'!#3~05v!#3f%!#4|L?!#4|&=@!#7,&S=A!#706!#Tw0!'p\$=BQ==O2S=CO2S=D!#7E'!#56;L!#56;f!v0,=BO1S=EO2S=FQ<9O4!#Ak;!#5I'!#U`$O2S=G!#5L,!zC&S=H!z@%oQ!yn%nQ2Hf4!%$Z,=I!$@^&!%ML+<~Q!~s&rO1Q!~e%Q<{!%}G,<qQ!%}G6k!u_$p!#<|-!&O`%p!#<|-!&PG$!#<|D!&P],c!ua+m!#<w%!#XP,O3S=J!#<z5=K!zj3=>Q!yX;!v{/!#6Q&f0!#6v'!#:_'!yw%!vvCO!%}G-9Q<rQ!%Df'=KQ=IO!%Cd0!#68,!~^7!#P=N2!#6P?!s8'!#P5,=L!#6E-MO1!s$AS=N!#6h&N!#6h$O!#P5/!#6i/M!#6i/!&4m-!tD$!#P5;12Q3!%|h/S=P!#P:%=P!tD%QO4S=R!#P:&!#=n-!#Hf+<rQ<rO3O1S=S!&@V+!t:/!#6|-TO2S=U!#P\1=Vp!#75COO2S=W!#751=9O2Q=W!#753O!#75AR!#75'X!#75/OO1Q=X!#P\A!{F>=F!{#9!#LX$!z~4!#LX0=S!#L/%=9!#LH+=Q!#LH,=9!#LH6=VQ9JQ=SQ=8Q2EQ=T!#LH%=!+/w$GQ2E!#zU'=T!%BY$!#LP%=SQ6u!#KZ2<zQ<zO2S=Y!#KZ&=Z!sG&!$fW'!#6=$[Q=[O2S=\!%BJ4=Y!%BJ1=\!%BJ/Q9SQ!t/$9VQ9Wf0Q!ss$Q9YQ!%>c,!#G~'P!yS%]O1S=^O!%>w6=Z!#LM&!uJ$!#LM1=S!#LMBlp+02M!#6Y/!&_;-p!#gN&<!#6YI!&`8+dp!#M6&n!#6T%!#h',!%>wF!s+5<=!#>:+:Q<;O4!#Ak,f!#>:8eO2O1S=_!#>7$9O!#Wa/NO2S=!{-'!#=67=^O2S=a!#<o%!#>?L@!#>?'b!#@6&S=c!#@96!#>?&=]Q=!+:f%!#@/%!#>,;M!#>,;tQ=a!#Zu$!#9u:!#=r'!wT%!#L=/!}y&!}s$20!#L7'2FQ!#4i2!xT$Q2Hf5!#L79Eg03d<!wG$g03eES=dQ7HQ1Y!'n#%!#?@+eO1g03fQS=!s:$dO1O2S=gQ=!sD$h!tt%3Q1E!,RE'0f5!%:l&g03gU!{3+!#=Z$f4!t&$Q!sb%bp+01`f9f6g03i3Q1Jf4Q=G!$eV2fQ5}fOO1O!$er5fQ5~!sB=60!sB3!$f6&O!#8K$!s=,=D!sg/!$f&$!sK+!$f&5=iQ!'qh$fQ=hO2S=j!&<R&HQ==Q=BO2S=!']C'Dg03jKS=lQ1Ag03jhS=m!tt&gQ5}f!$iW$1S=nQ!sJ$Q!sE/~!sE,o!sE560!sE,p!sE&5w!u]&P!#;&&q!s@,5nO1!sm,!u`%P!u`,1AO1S=rO3S=s!uf,!te6}!yE&!zk'S=t!w2&!u96Q!sC=60!sC3!u5'!s>%1!s>2!zi%=tO1Q!zU%e!zU%u!sP-!uO'Q=dQ=uQ=t!#vk%1Q=r!x51v!#C8/D!t2/fOO1Q=<!sa%!%3p%1D!t0'!wp+!wZ+!wD'!w3'f0Q!va1!t:&3!#;@$D!v%3fQ5}Q=e!vF9f!vc$!sC<60!sC3!vc,e!vc6=g!vL8h!yD%w!vG4O2!s_$XQ18Q=kO2!~w$kh!vD,!{P$!%U&1!%Tx-!$I;P!'EkG!'o>$4_Q1>!$Ew,S=x!$H:'=x!$EyB!u,$RQ!,V+%Q!,fr$S=y!s;$!,Fo%!s;%!$Ci-f0!#>@%p!$&P$!#>9$Q7!$@3$T!yK$Q1V!v5$\O2!'Sl+d!%XF4!$Q+$!%XAH!'B_%_!%XAAQ5=f0!#?u&g03m;!tM,W!tPa!+4B+!%E-$49!t]F1V!sX'Q1QO2!tj'!v&g!t^&WO2S=z!v5D<!tI'!$Jy&!zol!'G083!'|KC!{/$!u0+S={!$P8,={!$MwG!'F8'Rf1!{+&!,oz%!z{$W!zy1!$K4$!'sQ&!#6=$2p!#SY&_!#F=%CO6O4O4O6Q=Cg03mbQ!#XF%!#a<%Dg03nDS=|Q=iO1S=}Q=|!#=M6!#3X$!#=N9!sC>60!sC4!#=P%!#4R%!s>21Y!s>4{Q=w!#=R8!%9,$!#7s%!u0$=j!%9A'67Q:M!s7%!$<,&!$sz-;pO2S=~O2!$r0+=~!s2,;pQ:OQ;x!#C1$g03oN!sr$efFO9O;g040!$7u%4OQ!#BU&f0!#:i0f!,]'&3S>0!v-$O3g04!$:=$!sM%Q>0!''d$!#BU$Q=Jf4O3S>1eQ>1!&&T&VQ8]Q5]O2Q!#hw,9^!#D:&S>2!sP&9!'<P'9Q5Vf0!s[%!sP,!sM&!#E{+T!':Y&>!#:i$9Q9^O!'AA,<h!'01&>3Q6?!sW+!#gi&>3!t+$!#hw&5VQ9^!tC,eQ8]g0432O6Q7OQ=0Q8]Q6BO3S>4g0448!uN$!'-`&S>5!s|'4!u@%eO3S>6!$5k4mp+02Np!#Mk-!'-$3p+02=p!#MkH!&nZ+!|J$hp!#HG$9p!#t00!$5kU<O!#Mc+`Q<NO4!#U5,t!#Mc8fO2O1S>7!zw$<Q!#Mc0OO2S>!$6B&!#LZ8!#R6&QO1O1S>9O1O2S>:!#L^%O4S>;!#MwJA!#Mw&><!#Os&S>=!#Ov6!#Mw&>9Q>7!#LY&9!#Mw?N!#Mw,S>!$7&0=@Q>:!#vW;!#Mz0!wh%!#Mz/!#vf$>?!#M}&1Q=U!xR$Q2Hf6!#_{A:Q1dO!#]P->@!#^n%>@O2O3S>Ag045BS>BQ=0!%cv2!%zL$!$/}3!'G2$>CQ5\O4S>D!#n\/!wW5!w'29_!vk'>>Q!uM/!#nT5!u;'6l!u5'!+]f+2S>F!u~5!#^L1>AO2S>G!#^L2UO2Q>G!#^L2>A!#^L@!u`$O4O2S>H!#^L-!s^$>H!#n[WA!|b,>Q<?O4S>IQ!#V`+@!|e9g!#JX%2!ym$!|b/PO2S>J!w@9!|b2R!vr'KO2S>L!w\&S>MO4S>N!|eB<@!~h0S>O!~k05v!~L0!|@6!~[$P!|C-Q!t10=bQ>L!#qd;!|C1!#\c$O2S>R!$z]&>S!#ql+>T!yz'2Q!yI%1Q2Hf7!#b>22g!#7S$f0O5Q>5Q!#7T6n!u1$p!#7Y-!'>[62>p!#7YH!$FK+f!u@'20!#7T%!#ne,O3S>U!#7W;!ws5!wT29_!wT'>QQ>TO4S>V!v0?!#3S;2B!#3S0!$<R&>!$<R$>XQ!#3N$7ZQ!~}+Y!#z[5!tt&!{P19_!#uM$>ZO4Q>JQ>M!#^|$!tz,!#jP4!~n1[!uA5!~n3XO2S>\!~n2>FO2Q>\!~n4!$;rA!uQ$!~n%]!~n0XO1Q>]!~nXI!~n,bQ<GO4Q!#;h+b!|e$L!~O1Q!#``'!xc2!~L2S!vE,^!x|&!#b{C<H!#4I/Q=`Q!wc$!~2;PO2S>_!#bH8><Q>^!#eY;!~/1!#A+$O2S>`!#;O,9O!#bK,3Q!x\%2Q2Hf8!~%?g045!}m$Pp!}r4!#xm1!$QS%Q>K!$Bw$Q>KQ>SQ9^p+02Bp+02Ap+02@p+02?p!~EN!$Q~?20f7!$[A2>RQ1^!s+$!$am,>ap!'K\E>!$XW$f2fJp+01`fCf!+?d$!&-]5!'}E,2O2f1!+P',>b!%#O_3w!'qL/S>c!#PP'>c!$wIH!u''Sf0f!zv$d!%9I$2O2S>e!$u34!'c3%!+Xo0]!#PJ&!uy:!u]h!$|T$4CQ!$|I,S>f!uh,f!uhTQ1jf1!$xk,1Q1jf2!s7&!ur7Q>_p!#IT&\!uk'f:f9Q7~!s{$RQ1SQ>`!$[F$V!+E5$>`!yw%!vq$gg047DS>h!yh+h!~9,QO2S>if1O4!tK-7Q5>!zl$gg048V!$&X02!sh%>i!zZ$f1!tl+e!wQ\!#X69>c!#Z3ACQ49Q4E!#_t+>j!wb,j!wbQRQ>d!#Wk%^f0!v]+!s?$eQ1V!+Ny$1!s?+!wr7f!,+5&!}s%O2!+4U$212CO:i382HxpB013!+dy$7!$oN%49mQ!wc%!vq$fQ>PO3Q>aO2eOgOBi393sfEpB2139!${/$39i3:3MR'!s3$:!$#q+=EQ=EO3O1!$FN+O!,^1&!$<p+q!$,F'g04;@!$BV'O6Q<zg04<RS>k!$0L%!#e<~!#e<6!+U;+S>l!x;,l!x;CS>!$Ja$!#e4+!+a^%!#e1,!%=Z%>n!x&/S>of0Q=BfM!#e0&O2O6!w-'Q<\!vi/i3;4Heqm!sC$;i3<2m!$~r$<i3=2ST!s2$=i3>2WM!s2$>i3?2MU!s2$?i3@3dWD!s3$@i3A3MUg!s3$A!s9'B3dSC!s3$Bi3C9diet_hull!s9$Ci3D3dHd!s3$Di3E3dH!s@%Ei3F3dHa!s3$Fi3G2FR!s2$G!sr%!se%!s^%!sW%!sP'H2CH!s2$Hi3I2MI!s2$Ii3J2H!s\%JO6!yu,7kQ7k!yu45pg04=cS>pQ!'Cb$!yNY!#jh,!x]G!z\$=yQ!x<3r!#jM$6!#8u$C!xC06Q7LQ>kQ74Q>mQ!xg$7af5!sJ/Q7K!sH$I!sH,jf4!y185iQ!ui%4O1Q>qQ!tI'5!'~l%!s[7!#6''CO6i3K3AMO!s?$Ki3L2RF!s2$Li3M2RS!s2$Mi3N2m!%-?$Ni3O2M!yn%Oi3P2G!s{%Pi3Q5ATOP!xb%Q!$'b4Hp!$Pz4!,J@6!,>QJ!'KL+@p!,Ai&J!#LL%!,K+-!,A,?j!#E?41iO!,A,-!$Rw0!'eCG!#EH2!t\%O!,A3-!'ebKp+!,AGH!'f2$L!'f2%K!&\O%J!$%F-ei3R3HG!~F%Ri3S4RBC0pB013Si3T5RBAL!s5%T!%Qb$!&K~'1012!$&N%!{`$ci3U4RB!s4%3U!sTEV3NK!sS%V!sSEW4Sa!tW&W!sT+1!sT;X4Sa0!%U[$X!sTEY4Sa!u,&Y!sTEZ3Ca!sS%Z!sSE[4Hr!sT&[!sTE\3!sS'\!sS7!&mz$i3]1e!wu$]i3^3Eg!sX%^i3_3Hk!s3%_!voE`4Har!sT%`!sTEa2!t$&a!tg=!sR'b4ar!t$&b!sTEc3!tU'c!uj?d3MS!#:o$di3e2_H!sY$ei3f2WF!s2$f!u<?2!t:$g3S!#49%!#:|$>!s+$!{b%?i3h4LOLE!ss$hi3i2LO!s2$i!s+$=!s+$Gi3j2H!t?%ji3k2S!y|%ki3l2HI!s2$li3m2A!s>%mi3n3MSL!s3$n!s+$Ii3o2MR!s2$oi3p2lo!s2$pi3q1!t:%qpB0124i3r2st!s8$ri3s3s3!sP%si3t3s2!s3%ti3u3s!,H$$3ui3v3s0!s3%vi3w3raw!s3$wi3x4junk!s4$!,G~$hi3y2fc!s8$yi3z1!uN%zi3{2t6!s2${i3|2t5!s2$|i3}2t4!s2$}i3~2t!$'M$~i403s1!ug$40i413s!+>Q$41i422s9!s2$2i432s8!s2$3i442s7!s2$4i452s!t<$45i462s!t<$46i472s!t<$47i482s!t<$48i492s2!s2$9i4:2a!sn%:i4;2a!sn%;i4<2a!sn%<i4=2a!sb%=i4>2a!sb%!%Gj$di4?2!}&%4?i4@2s!u=%@i4A2s!s>%Ai4B2t!s\%Bi4C2t!sJ%Ci4D2t!sJ%Di4E2tp!s2$Ei4F2g!s2%Fi4G2s!s2%Gi4H2ra!s2$Ho").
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
          F (Z_to_bv 64 (addr! (AddrU.f_nontrivial_free + 0x2e4))) fc None m (seg_rom psegs)).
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
