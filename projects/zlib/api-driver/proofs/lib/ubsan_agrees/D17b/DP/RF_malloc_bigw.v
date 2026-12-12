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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A MallocKit_AB MallocKit_A2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import Malloc_fp F_malloc_bigw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RMallocRep RMallocTree RF_get_meta RMallocKit_B RMallocKit_B2 RMallocKit_B3 RF_mm_syscalls RMallocKit_A RMalloc_fp RF_enframe RMallocKit_A2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_RF_malloc_bigw () := KReplay.lz_vm "##w^I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Malloc:!s,%Tree3memI!uy=Z00!t6W3Lib4Step8rw_cellsC:!slU4D17b2DP5DPImg5psegsC56Stdlib6ZArith6BinInt1Z3addC!x]@;bv_unsigned!xd>Z03!sD,4Init9Datatypes4list02I!v1Z5Cells4cell00K!skf1!txB1!x'[5Frame3stk!w7<2le!wS=sub!w%@2!wqAD!wq-_in_rangeI!ub15Logic3and!}{@Z01!u9>t!tVA:bv_modulus!vh[8StepFast;sf_evt_stepI!~k:?!s<2>!~{$!sE+=machine_state00!v082eq!}k]6MState2MS!yPbmkR!#4O]9!s,%Rep2wz!uBb6ret_pc!|8<6option02!xP\PropExec7seg_rom!yjA7Z_to_bvK!#::C1!|3B!so&_obligation_1K!#9]?5Instr5instr!#5=3!yU,1I!vKC0!vmD1C!{JY:fetch_word!tT<4bool!tR>!sF%2!tPZ8is_ecall!tN=prod00I!w2M!tz>!sr$1!#>]ADecodeC:d!s-$_any!#4>c8sf_cong!yI<!vEB>!#4;&result!zlC6bv_add!#A=H4sext!uXd7sf_btgtC!{N78eq_ind_r!~Ud6!uO$i!uPA3Sem2w0!vBA9bv_!#;;$!#BS_D!#<%'!#3$&add!#6Dbw0_lit!u[E5alu64!#45Galuop!#@2\!wG+8alu!wI$!#5SM8K!zGItree02!sSO1!}PlT!xt`<!#?S&_gen!v8N6!sRHmsize04!#7%A1!~MI9bvmap_setI!#4:h!#7AA3Sem4core!sO=!#BhBaccess_report!#Bh3!#HV20!#:%Y=ov_read_bytes!w3<3nat!#Q=-!sE7!#85Z!u`2!#?GA!vx,1!#H$Dextract!#I3=N!#?,L6BvBase@le!vK%_to!#?'@!v4$!w_\memory_!v;%!skZ@range_meets_vvar!#<xi3!snj2!#MO;9add_assoc!#<J76!#<J$C!#R@_6c!x6$!sk[3Mem3le8!sf_8load_u64!#7/_@!#XR&!~%%at!v6a7cell!sld5csize!x+<sym!vW_2wa!yR<6of_n!u5]!vq$=wa_of!#@m&!#Cf;trans!#?Ec9b_add!#Ehg?sf_install_load!swhload8_direc!tpe=sf_addr_zto!vx:7f_equal!t:d6!t:$!#Afd7sf_refl!z1<7add_0!#Ia\!}}%!#Gs&lit_self!#L^End!sKEno!#G|E2w!vE\!#I7%;!#XU$_fol!#J&d1_lit!#E&M!#6?[!#\<$;stk_releaseI4!xS&9micromega:ZM!s1';!xh%!t0$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKin!#Xu=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!wg8!sp24!sIE!#jA=!v=$!t~F3!wG<8B!um&!sH6!zT-CZ!sT$Checker_sound!sXA=!sX0C!z+<4f!#BFc:!#@&$size!w^I!#48[4Exec8evt_done!#b\73and01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac fix_lit_store :=
  try (lazymatch goal with
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) =>
           change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)); mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) =>
           change (Z_to_le_bytes 4 z) with (le4 (Z_to_bv 64 z)); mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 1 ?z)) _) =>
           change (Z_to_le_bytes 1 z) with [Z_to_bv 8 z]; mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) =>
           change (le1 (Z_to_bv 64 z)) with [Z_to_bv 8 z]; mem_after_store
       end).

Ltac raw_store_finishR A bs' FR ST MU WM SOK :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX ?a ?bs) _) =>
    replace (write_to_mem mX a bs) with (write_to_mem mX (wa A) bs')
      by (f_equal; try reflexivity; try (rewrite le1_lit by lia; reflexivity); unfold wa, RCTX; f_equal; lia);
    let L := fresh "LEN" in
    assert (L : Z.of_nat (length bs') = Z.of_nat (length bs')) by reflexivity;
    rewrite ?length_le8, ?length_le4, ?length_le2 in L at 1; cbn [length] in L;
    apply (rw_cells_frame psegs mX _ _ A bs') in FR; [| unfold RCTX; lia | rewrite <- L; unfold RCTX; lia | rewrite <- L; unfold RCTX; cbn [cells_size csize Nat.add]; lia];
    apply (stk_write psegs mX _ _ A bs') in ST; [| unfold RCTX; lia | rewrite <- L; unfold RCTX; lia];
    apply (munch_write _ _ mX A bs') in MU; [| unfold RCTX; lia | rewrite <- L; unfold RCTX; lia | rewrite <- L; unfold RCTX; cbn [inside]; lia];
    apply (wmono_write psegs _ mX (wa A) bs') in WM;
    lazymatch goal with HI : mem_inv psegs mX |- _ =>
      apply (mem_inv_store psegs mX (wa A) bs') in HI;
      [| first [ exact SOK | rewrite <- ?L; replace (wa A) with a by (unfold wa, RCTX; f_equal; lia); exact SOK ] ]
    end;
    clear L SOK;
    let m' := fresh "m" in remember (write_to_mem mX (wa A) bs') as m' eqn:Em'; clear Em'
  end.

Section CANSEC1. Context {rc : runConstT}.
Lemma rzeros_bytes_at : forall m x k, 0 <= x -> x + Z.of_nat k <= 2^64 ->
  (forall o, 0 <= o < Z.of_nat k -> bytes_at psegs m (x + o) [b8 0]) -> bytes_at psegs m x (zeros k).
Proof.
  intros m x k X0 XK H. split; [lia|]. split; [unfold zeros; rewrite repeat_length; lia|].
  intros i Hi. unfold zeros in Hi |- *. rewrite repeat_length in Hi.
  rewrite nth_error_repeat by exact Hi.
  destruct (H (Z.of_nat i) ltac:(lia)) as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; lia)). cbn [nth_error] in HB.
  rewrite Z.add_0_r in HB. exact HB.
Qed.

(** clang's meta word for the big group: [((n + 4064 + 51) & ~2047) | 4064] *)
Lemma lor_land_2048_4064 x : 0 <= x -> Z.lor (Z.land x 18446744073709549568) 4064 = Z.lor (Z.land x 18446744073709547520) 4064.
Proof.
  intros Hx. apply Z.bits_inj'. intros i Hi. rewrite !Z.lor_spec, !Z.land_spec.
  change 18446744073709549568 with (Z.ldiff (Z.ones 64) (Z.ones 11)). change 18446744073709547520 with (Z.ldiff (Z.ones 64) (Z.ones 12)).
  rewrite !Z.ldiff_spec, !Z.testbit_ones by lia.
  assert (T4064 : Z.testbit 4064 i = ((5 <=? i) && (i <? 12))).
  { change 4064 with (Z.ldiff (Z.ones 12) (Z.ones 5)). rewrite Z.ldiff_spec, !Z.testbit_ones by lia.
    destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i 12); destruct (Z.ltb_spec i 5); destruct (Z.leb_spec 5 i); cbn; try reflexivity; lia. }
  rewrite T4064.
  destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i 64); destruct (Z.ltb_spec i 11); destruct (Z.ltb_spec i 12); destruct (Z.leb_spec 5 i); cbn;
    rewrite ?andb_true_r, ?andb_false_r, ?orb_true_r, ?orb_false_r; try reflexivity; try lia.
Qed.

Lemma rbig_word_eq rid n : 0 <= n < 2^32 ->
  Z.lor (Z.land (n + 4064 + 51) 18446744073709549568) 4064 = meta_word (big_meta rid n).
Proof.
  intros Hn. rewrite lor_land_2048_4064 by lia. rewrite land_m4096 by lia.
  unfold meta_word, big_meta. cbn [m_last_idx m_freeable m_sizeclass m_maplen]. rewrite big_ml_eq by lia.
  replace (n + 4064 + 51) with (n + 4115) by lia.
  assert (D : Z.land (n + 4115 - (n + 4115) mod 4096) 4064 = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    replace (n + 4115 - (n + 4115) mod 4096) with (4096 * ((n + 4115) / 4096)) by (Z.div_mod_to_equations; lia).
    destruct (Z.lt_ge_cases i 12).
    - rewrite Z.mul_comm. change 4096 with (2 ^ 12). rewrite Z.mul_pow2_bits_low by lia. reflexivity.
    - replace (Z.testbit 4064 i) with false; [apply andb_false_r|]. symmetry. apply Z.bits_above_log2; [lia|]. cbn. lia. }
  rewrite <- Z.lxor_lor by exact D. rewrite <- Z.add_nocarry_lxor by exact D. Z.div_mod_to_equations. lia.
Qed.

(* unused in this slice, removed at assembly: le4_sxv_succ *)

Lemma le4_swrap_succ c0 : 0 <= c0 < 2^32 -> le4 (Z_to_bv 64 (bv_swrap 32 c0 + 1)) = le4 (wz (u32 (c0 + 1))).
Proof.
  intros Hc. apply le4_congr. rewrite unsigned_lit_wrap. rewrite (wz_unsigned (u32 (c0 + 1))) by (unfold u32; Z.div_mod_to_equations; lia).
  unfold u32, bv_swrap, bv_wrap. change (bv_modulus 32) with (2^32). change (bv_half_modulus 32) with (2^31).
  Z.div_mod_to_equations. lia.
Qed.

(** W1:         after a FAILED mmap (a0 = -1 = s2): [return 0] via         *)
Lemma rbig_fail1_walk :
  forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw rav s0v s1v s2v s3v s4v : word) F fc (m : mem) (lo : Z),
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> 48 <= bv_unsigned sp ->
  evt psegs (fun ms' => ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v (wz 0) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                F (ret_pc rav) fc None m (seg_rom psegs)
                        /\ stk psegs m lo (bv_unsigned sp))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrP.f___libc_malloc_impl + 0x98))) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros FR ST LO SP48.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. }
  step. step. step. step. step. step. step. step. step.
  release_frame FR ST (bv_unsigned sp).
  apply evt_done. split; [reflexivity| exact ST].
Qed.

(** W4b:         after [__munmap]: [return 0] *)
Lemma rbig_fail2b_walk :
  forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw s1w rav s0v s1v s2v s3v s4v : word) F fc (m : mem) (lo : Z),
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> 48 <= bv_unsigned sp ->
  evt psegs (fun ms' => ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v (wz 0) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                F (ret_pc rav) fc None m (seg_rom psegs)
                        /\ stk psegs m lo (bv_unsigned sp))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw s1w a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrP.f___libc_malloc_impl + 0x264))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RF_malloc_bigw ()) [] "#%CCp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%~!s%3g002;Q!u-$2gS1;!t}$!tu&<O1S1=Q1:O2S1>Q10Q11Q!t|%?O1S1@g003Lg004VS1Ag0054g006:S1Bf1g007BS1Cg007_S1DQ19fXO2g008IS1E!v>1;!tB+FO1S1GO1S1HO1S1IO1S1J!s]%gS1Kg009GS1Lg00:LS1Mf4O1Q1KQ1LQ1Mf5!s3/6!s3/7!s3/8!s3/9O1g00;QS1NQ1LO1O3!s$-4g00<1S1OQ1Bf2f1Q1CQ!uA%YO2Q1JO2!sI$=3S1Pf2g00=OS1Q!sI&Z!u,$=lS1RQ!u?%SO2O2Q1PQ1S!sJ&[O2!sL$>JQ19f\!s2$?=S1TQ1Pg00?XS1U!sQ&\O2S1V!sH$@6Q1Vg00@RQ19O1!sj&A;S1WQ1Bg00BHS1XQ1Tg00COS1YQ1Xf0g00CiS1Zg00DkS1[f?f^f]f\f[fZfYf>f=g00EmS1\Q1UO1fWfVfUfTfSfRfQf<f;f:fMfLfKfJfIfHfGfFfEfDfCOOf9g00G5S1]f?O1f8g00H;S1^Q1:O1S1_f7g00H]S1`Q1BO1O7O3Q!vs%7f6!uV&^O2S1aO4O2i203ms'pB0120Q1[fAg00IfS1bQ19!wI,]!wI'2!u:+Xf@f?!u/2PfOfN!u/9fBOOS1cf8Q!t%&R!zO-;!s/'!zg2!s//!|0$dO1S1e!z}%fO1!s$9S1gO2S1hf7Q1_f6Q!v$&g00JLS1iQ1?!tL$;!s%-!tU/!tR2!s%;2!s+4!s%%F!te;!s$7S1j!s95kg00JoS1l!tx$kO2O3S1mg00KbQ1iQ1=Q1UQ1l!s/$RQ!sh$2O3!sA$1Q1eO1S1n!v~1!tt5!uRA!#3&&!s$IS1o!t]$nQ1o!t{%pO2S1q!tR$4O1S1rQ1ZQ!xk8!s%8!tn%!xN-S1sO1S1tO1S1uO1S1v!s@,wO2S1x!xZ2O7g00LNS1yg00LhS1zQ1@O1S1{g00MJS1|Q1@Q1mO2S1}O2Q1YQ!sA%lS1~Q1BQ1hO2Q1}O3dQ!sj$NnS20g00ONS21O2S2!sZ$!s9%nS23Q1mO1Q21!sW%Q1zg00PnS24g00QNS25Q1AO2S26O1S27Q1|Q26g00R:S28Q!sD$Q1qQ1rO4O2S29!ta%27g00RZS2:!t,&9O3dg00SK!#9D$TUS2;Q1X!v|$[fBQ!}l,a!}e$S2<O2S2=!#4%,Af@fX!}mMOOS2>f9f0f8Q1_f7!w#,O2i211ypB0121g00U]S2?!tM$hg00VBS2@!y%$9Q1pO3O3Q1xg00VmQ1gQ1w!sA$p!vI$AQ1wO2O5O4g00X6S2A!uT%XTS2Bg00Y\S2Cg00ZAS2D!{I$GO1S2EQ1iQ2E!{r&!s/$!z;$2FO2S2GO2Q1:!xF$:f0!v7'UO2S2HO3i221b!u0$2S2IQ!t@$Q2H!sX+Q2Bf0Q!sk$2HO3!sP%!sM&!w&,U!sH$O2Q2I!u?$:Q2HO2Q!#690!s:%!sO%S2Jg00ZiS2K!sd+6!t@'J!t9$e!tO+Q2H!tP,eQ!uy$\;O6g00]AS2Lg00]iS2MQ2CQ2@!uw$9Q2FO3S2NO3S2Og00^US2P!sG$E!sA$!t<,O!ue%eO3Q1W!{W$XQ1TQ!#:]%!yg&@f_!#:U,?f>Q!#:N&!yX1=f<f;!yX9OOf:Q1]f@O1f9Q1_f8Q!#:748f7!#9^%_O2S2QO4S2RO2!#:3$S2SQ2>f9Q1x!zB2Q!#7r2!#9-1dO1S2TO1S2U!#4]/2VQ!#6Z$2V!yH%Wg00__S2XQ2M!#6`&R!sf&Y!#6h%2Y!#6c'!#6~-!z2$Q2FO4S2ZQ1rQ1Zg00`KS2[!w-$!s+?g00a8!#=M$2\Q1|Q1:fCO2S2]Q2\O4!s8&SO2S2^!s8/YO2S2_!sp'!s`'KO2!sK$S2`O4S2a!s=&]O2S2b!tK1!sY'O!sY+c!s8&WO2S2d!sN3G!sN+eO4S2fO4S2g!sB&BO2S2h!uY7!sd'Q!sd+i!s8&@O2S2j!sN3I!sN+k!ua+[O2S2l!s~9M!sV+m!s8&!~=$n!sN3EO2S2o!sQ&pO4S2qO4S2rO4Q1_!wh=!se'R!t5+s!s8&AO2S2t!sN3J!sN+u!u5+\O2S2v!s~9N!sV+w!s8&VO2S2x!sN3F!sN+yO4S2zO4S2{!sB%Q2=O2S2|!u5?P!se+}!s['HO2S2~!sO3H!sO'30!u6+ZO2S31!t#9L!sV+2!s8&TO2S33!sN3DO2S34!sQ&5O4S36O4S37O4S38O4S39f9!#DB6!#=y'O2S3:!#9u3Q1yQ1!u~%@Q2WO2S3;!#=_&Q!#=Z%xO2Q3;O3dQ!#=E&Q23Q2W!#=@-!#<{&Q!#<v'!}~$O4O2S3<!#<v&Q2:!s^%3<!#<q$aeS3=Q!#O@$!#<r'!yb<!s+$35Q33!}~%31Q32O4S3>!vC&^O2S3?!sU'!wp&fXO2S3@Q30O4S3AO4S3BQ2]Q2{O4S3C!z|B!#3:%S3DQ2hQ2`O4Q2bQ!}s$3E!xy&!#:I'2Q!#>n$3FO2O2S3G!st1!}o'0O2S3HQ!}W$2lQ2qO4O4O4f:Q3:!#8,42i231tpB0123!#9h$f0O5g00boQ1BQ2SQ!xj$!xK4!#7~92!#8/3!s5+!#8J42Q!#8C-S3I!#8P-!s9%J!s95K!#8g%3KO2O3S3Lg00d9S3Mg00deS3Ng00eQS3O!#8t,3O1!#H[+!s{$!sa$P!sI-!#U='3Q!sQ-I!#I-+2EQ1R!u$$S3R!#@]%3R!so%SO5S3T!#9Q'f1S3U!si$:Q3Pf?Q39O5!|P6!v'%uO1S3V!uY+2S3W!|XA3LO2S3X!|X23:O2Q3X!|X33L!|XA!u,$!|X%Y!|X/!s^$3Y!su$!#BY$BQ2=Q2D!un$SO2S3Z!#CF&g00faS3[Q1XO1Q3[Q24g00giS3\!sG$z!#Xz&5!w$%]O1pB1000S3!|c$_Q!sb,g00hRS3`Q3_O1S3aQ3[!s1&b!#I$$iYS3cQ3]O1S3d!sD$aO1S3eg00j9S3f!#@;$0g00k>S3gQ!s%7g00k]S3h!yt5iO4S3jQ2;Q3ag00l<S3kQ3_Q28Q3\Q3^g00mCS3lQ!xO-g00mlS3mQ19g00nUS3n!s1%o3S3of0O1O4S3p!#4%A2pQ2n!#4%$2lQ2mO4S3q!~2&_O2S3r!~H,2_!~>$S3sO4Q34Q3E!#;oC!#5,%S3tQ2]Q32O4Q3?Q!#4`$u!#3q2!#Co$`O2S3v!#3{%w!#Gl$!s{/sQ2~Q2uO4Q2vQ2z!#3n$S3xO5S3yf;Q!#K1$3!s~+rO2S3zO3f:Q1_O5f9O4Q1KQ24Q1:g0103S3{O2S3|Q28!vx${f1Q3iO4Q1Ng010RS3}O1O3S3~O3O2Q20Q3eg011WS40Q1Bf0Q3iO3g012_S41!y/%42g013gS43!s6&4n010!s#$20000S45i241xi252bsn10112400021112501!xy$_Q!zO$Q3_f0f1i261ai27<access_valuei28?!s6%ed_range!ss&6000120127128O2S46Q43!{9%47Q41!s1&8i291ri2:6report!sc%900031112:0000Q24!zD%!|>'f0!#:w+3\Q1>f1f4i2;1ci2<6c_regsi2=7c_f!s1%>4c_pci2?6c_fcsri2@!sM$svn0112;00015012<12=12>12?12@!t%+3!sKC:f1f2!sKC@f1f1!sKCzQ1:O1f1f0!sP>f0!#:h0A6resulti2B2m'n200112A!wF$112;12BS49Q43!#3r$41!s-$!w/2A!w/%!vt+!#7n,@!{_&!#=m-3EQ!#<w42~!#<m/S4:O4S4;O4O5f:Q3W!#<u5S4<!#Qz:2<Q3Z!#dX$:Q1Y!#6&,Q!#68/Q3aQ3bQ1zQ3dQ3eQ!#4u&Q!#4p0Q3lQ!}U$3W!}?/!|b&45!{i646Q47Q48!zR8!vpJ!uV,g014oS4=!#XO$Q3RO3Q1YQ1A!#Xc&EQ15O1S4>O2!uv'RO2!~7$5R!sN&2QQ4>O2S4?!s7$!v4NfQ1B!#<z&f0O2S4@!#3k$!vK<!xq,Q!#7lDyQ2x!#7l%vQ2w!#Hu'`O2S4A!#69+31Q2uO4S4BO4Q2oQ3u!#7iC!#8m%S4CQ34Q2mO4Q3rQ3s!t2'!#7f2aO2S4D!#7f$4E!#7f33D!zg$!#EK,!s$$5f<Q3Wf;!y1%!zx$FQ1KQ!#7=,!v[&1O2!#7E&Q!#7@$!#7=+Q40Q1BQ!vz%3Q42Q!#6w2!y~z!}p8AQ3xO5!{Z,f9!}21GO3i2C1z!z_$C!}7$zQ3dO1S4HQ1|Q3dg015nQ1Mf@!#C'$Q4H!z4N!#7N$!yt+!vo:Q1CQ4D!{>$!vxE!sX+3v!sX-!w0~!w04!vT%D1o!vT$D!#4e$f@Q!#4T0!wV80!wV@!t$$!#5b%1y!sp+4<O2Q3mQ19Q3n!s+$og0173!wY&4g018!s3%6!~D&!#iA&4?O2S4I!vq$g0198!sC%3F!#uM+;!#uZ-<!s3/=!s3/>!s3/?!s3/@O1Q!#v15S4JQ!#E[9!s%mi!#FF34K!s95L!s95M!s95N!uC'3iQ4If6!#jH$!uN$Q1|!uc,O2S4O!#KI%!sE%g01:FQ4JQ4NO2Q4OO3e!x,${Q3i!sO%!s1$g01;!sk+1O3eg01<PS4P!#D4$<l!{;$Fg01=kS4QQ4NO1S4RO2S4SO1Q4Ig01>KQ4?Q4Sg01?VS4TQ1A!s7$?Q4S!#h~%4?O2Q4P!s1$S!s@$P!#91+1CQ1JQ4R!|E$4SQ4=!#Sd$Q4RO3O4O4O6!s-$<O6!t\%Q3RO2f0O6i2E1HpB212E!#gk3=O2S4U!#=C&2K!#=P'6!#G1%2=!#g++3SO3O3g01@4S4V!sA$E!s;%6!#fl:!#8c43>Q!#W8+!#8u&!#9f$<!#[A&4WQ!#WF&4XO4Q!#`c+!#:%&!sW%>O2S4Y!#:3%Z!#II&S4[O4S4\!#:983D!sc&!|o$]Q2`O4S4^Q!#cS:;!tc&Q2dQ2eO4S4_O4S4`Q!#LK+!s]7!vw$a!uE&b!#;3&!#i]$O2S4c!#X<6!#iG<!#i-,4d!t@1gQ4]Q2rO4S4eQ1_Q38O4f9Q!#T@3!#XMB!#XV1!#XM78O1S4fO1S4gO1S4hO1S4!~$6!#ys44k!#XQ%4!#yn$4lQ3MQ3NQ!#XB/5O1S4m!#Wr+4!#yz%S4n!sL&!#X8-!tH$!#X8/17O1S4o!#X8%4!#y+$4pO5S4q!#X8$!vS&!vH%!s2&[Q2|Q37O4S4!vd$s!#ao7!#X=/4t!#X=3S4u!#X@/4lO2S4v!#X@2WO2Q4v!#X@24l!#X@@4!#wj'4w!#X@-!s^$4wO3dg01A?S4x!}<$!tb%f7!}z64p!#81$yQ3iQ3dQ3p!ym$5S4zf>!yf$;!#D{;4nf0!|Z1B!}Q${O4S4{Q1_Q!#JO'!#SN%WQ3zO3!{7$O5f8O4!{+&4!#<R%4uO2S4|g01BPS4}Q1Bf7Q2<!#:A+:!#:N-!#;7[!#;&6~Q4Mf>Q4yf5!#8~7>!$0c&1CaS50Q4y!#Ib,6O1S51O2S5!#Ie&4QQ4M!#BD$T!vJ$y!#L|/4oO2S53O2S54!s?&52!sS84U!zw%2Q54Q!#6d'4pO3!#7E%!sD$6g01E0S5!#}x$!#Gm%O1S56Q53!tw'!#9$$!ss$S57!#9D%57Q53Q!#L9'4oO3O4O6!sx%MS58Q1aQ51!sB$M!#:7%51O2O5O5O:g01FUS59Q4|O1O;!#8E%4dQ!|D$!{}4!#eIK!#3z=IO1O1S5:!s,%;!#3a35<!s95=!#3t%5=!~a$5>!#3t6;!$+t$5!y9$!#3[&!st$!sZ$@!#3y5!tM$!#3y0HO1S5A!#3y%5A!sb%BO5S5C!#3y/!#7T/!s8/iQ4a!#T&05DO4S5E!|_$rO4S5F!#e_8!vD%tO1S5GO1S5H!uy+2S5I!#4P45J!#4P/5>O2S5K!#4P14tO2Q5K!#4P25>!#4P@!ud$O4O2S5L!#4P-!s^$5LO3dQ!#4KD5B!}R$5MQ3iQ4zf=!#4?A5@!#4?'!#4-$!vw/!#=j%fO4S5NQ3GQ4:O4S5O!#4P/4t!#4PA5JO2S5PQ!#4K,4~Q4Lf=Q5M!#3A9=!#3A$Q50Q5M!#3<,!yA$QO2S5R!#3<,L!#3<,5M!#3</5AO2S5SO2S5T!#3<&R!sS84U!z:%2Q5T!#3<+5B!#3<'!sD$6Q!#37'56Q5S!#3//!sf%S5U!#3/&UQ5S!#3/+5A!#3/&Q!#3&%!#ET$L!#3&&Q!#3&&Q59Q5P!~}1!{%$!zR4!#?yE!~n/!~}14f!~J%V!~]5W!s95X!~p'X!}X%Y!~p72Q5?O1!~m0W!~m'Z!~m7V!~m46O1S5[!~m'[!sb%\O5S5]!~m0!~=%!#?h-!zz0WQ2~Q30!#wz%6O4S5^O4S5_O4S5`!#@/7!~]1a!~]6b!~]1YO2S5c!~]25IO2Q5c!~]4Y!~]B]!~]+d!~]0YO1Q5d!~]J\!~]%e!~]&<!~]CZ!#?v74[O4S5fQ1_Q!~L25I!~LCbO2S5g!~L3Kf<Q5e!~L:<!~L-e!~L-7O1S5hO2S5i!~L-K!~L/e!~L1[O2S5jO2S5k!~L'i!sS84U!yq%2Q5k!~L-\!~L,[!~L5j!~L1!sf$S5l!~L'lQ5j!~L-[!~L3h!~L$K!~L'h!~L0g!~L2`f9Q!zA4!#>KE!~L=18!}~%m!~95n!s95o!~L'!#Iy$5p!#>>85?O1S5q!~O0n!~O'r!~O7m!~O0!#Kr$!s/$!sZ%sO5S5t!#>66!s+%aQ2bQ4_O4Q4]Q!#=}$u!zf$!~6$v!#|^:!#=u$wO!~>-x!~>6y!~>1pO2S5z!~>3aO2Q5z!~>4p!~>Bt!~>+{!~>0pO1Q5{!~>Js!~>%|!~>&;!~>Cr!~>+!~,%!s2&N!#n~24b!#n~35}O4S5~!~]1a!~]CyO2S60!~]23if;Q5|!~]:;!~]-|!~],2UO1S61O2S6!#JA,3i!~]/|!#JA0mO2S63O2S6!#JA&62!sS84U!z/%2Q6!#JA,5s!#JA+m!~]46!#J41!sf$S65!~]&65Q6!#J4-m!~]261Q1JQ3i!~]&61!~]/60!~]2vf9Q5x!#V~W!#J#&5q!~--66!~A467!~A&67!}1$68!~A62T!~9/!sl$!sR$9!~933QO!$Af%5S6:!#=?0u!#E/3!#\X$!~6/!#[<&:!#[s'xQ2yO4O4S6;Q2|Q5^!s3%<!#=Q8!~9/6=!~956>!~9068O2S6?!~93xO2Q6?!~9368!~9A!uf$!~9$6@!~9/!s^$6@!~9ANO3S6A!~-&:!~-B69!#H}+\Q1_Q!}V3x!}VB6>O2S6B!}V3hf:Q6A!}V::!}V,6AQ2<!}C-h!}C-6A!}C01UO2S6CO2S6DQ2=!sK64U!$H4$2Q6D!};,2F!};+!sD$!};2C!};0!sf%S6E!};'EQ6C!};,1U!};21J!};$h!};&1J!};0B!};1!z%$!yb4!};:;!}84!}P:!#T5$O1S6!$\>3S6G!s95H!}\'H!}0%IQ!$L<-!#<I-!sd$!$L9+!sA0F!#H50S!#<d%1S!s{%JO4S6K!}l<6;Q3?!}8&!#SO;!uW%s!u822S6L!$:7@6IO2S6M!}A26=O2Q6M!}A4I!}ABK!}A+N!}A0IO1Q6NO3dQ!$Cd:!#ie-4`Q3HQ5}!#g|%6L!$'C5!$A5&LQ2M!#=;/6JO3O3S6Of^!{\'O!vR'aO2S6P!s?6!{;%!|B$QO2S6RQ6P!sK62<!wz$S6!s'$TQ6R!sK64U!xG%2Q6TQ2P!|g&6J!|g,S!|g5!#R%0!sf%S6!#R%&6UQ6!#R%,1S!|g,!sk/QQ1ag01G^S6VQ1aO1!#^U%H?S6Wf^!s6$5!$>Y'f?Q2GO2S6XQ!$Z>&g01IMS6YQ19f0g01J2S6ZQ19g01JWS6[O2S6\O3!#lV%!$/c8!$CA$O2S6]!s~+Q!sy$Q2Bf@!$Yr$!s|$f0!{{%!ss5A!$&+%?O2S6^!s6$!sm-4@!sf%Q6]O2S6_!sj3!$#3$:f?!tN2f0Q!sS5!u4+]!#eA$!$]r,!sM11y!sM,O2!sx&?!sx$g01K<!s>$6!#A/&^O2Q6W!s:'CQ6^!yu$Q6VQ6!wO$!uH0!yR+6^!$^:&!tx'?O1!$]T+!sT%6X!sD36[g01LG!#uK&f?!#:w%`Q4Vf?Q!$]<2!sm&`Q!x;'!up%!$]K=!#>k/!s+$3q!#sG+4b!$@l&O4Q2tQ5NO4S6a!#tn9tQ2j!$@['4XO4S6bQ!$0u+!#?}04Y!#t1$6cQ4c!$@G3f;Q1]fAO1!$$`4!$^B&9f8Q3v!#<x'0!#3u9r!#3u%S6d!#3x6!#9m3!#Zf-!$Ei1S6e!#9'&e!#8-$fg01M!$^@'!$mz,4g!#9&/1!$Le2!|X%!#C_$3S6g!#8q%!tr$!#vj9!#8'0fO2S6h!#8'2LO2Q6h!#8'3f!#8'Ag!#8''i!#8'/fO1Q6i!#8'>!xz/!x[56c!$Ek6f;f0!$-#5!#8F%!#3W%!{T$@!{T$Q!#4H,!$Rn$1N9!$d4&3FQ4Jf5f6Q1!#3e$Ng01OCS6jO1Q3cQ6jO1g01OoQ1Ag01PMS6kQ1Af2O2f1g01PkQ1A!$-o%QIS6l!s5$g01Qgg01RKS6m!s8'S6S6ng01SUS6oQ6og01T5S6pg01TUS6qQ!sQ&Q6nQ!sG$Q!sB$U9S6r!tL%UdS6s!tt$3O2S6tg01VGS6ug01Vn!wP$!sD%2!#6h'vg01WQS6w!s>$SO2S6x!$~9$1X4S6yO7Q1^Q6oO1Q!tO9Q!tJ$Q6tQ!t5$XTS6z!s7$vQ!s{&JO2S6{O3O4Q6yO7O8g01Y7!sr,pO2S6|g01YYf0f2!yY$0Q3!$-,%20g01ZKf0f2O2Q3O!#x?$[7!t%$Uf1O3O4S6}i2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wit!s5$Hi2I4__x1!y&$Ii2J4__x!y8%J!xW'Pf0Q1Qf1!#=&&1Pf1Q1Cf!$|f&!$R3$pB112I!s+$Jf0Q3vf8f5O3i2K7__arith!t@$KO8!$jy-C!yn$Qg01[VQ4!$XF$2O4!yw%Q!yr/Q!ye%1O2Q!yR&!wOCg01\_Q!wL&z!wc'{O3Q!xI%!wL$Q6|Q6}!vL%!v@%!v7%!v/%Q!#;~%Af0Q1CQ1Cf0!uk$!#EN%!uj%f0Q4DO1!uU%!sU%Q3v!uR$wQ4Q!$4o;4N!#EA11O1S6~!#4\$!wA%CQ4EQ6~O2!s4$!vU$;f:f0O4!#==$f1Q4Df0O6!sC&:f9Q4D!zt$]F!#9}I!#9P/0Q3@!$a?%?Q2}!$CN'bO2S70!#9Q22j!#9Q$71Q2vQ32O4!$TG$!#9~7!$DO'hQ2wO4S72Q4AQ4B!s[$!$D1Ad!sa&]Q2c!tb+aO2S73!sR34]!$VL+`O4S74!sW+c!$Ty2!t-+t!sZ%4c!$E6/O4O4f>Q1]fDO1f=Q1_f<!#;f5<f;!#BK%cO2!#;m,!w4D2e!uP,b!uP%73Q!u#$2!#xp04C!tr$!tj0S75!vU3!vq%!s2%6c!$H;&O4S76Q!x+271Q2~!$X_/!ud$=Q1]fCO1f<Q1_f;!#V~,77g01^L!yb%Q77!uU,!tV/!t784c!t7P8!vx+;f:!vx&b!~t%y!tJ$8O2f0O4O4i2L2ST!}/$L!$:<$i2M2FR!s2$MOBi2N3sfE!s5$NOB!s$1!s<'i2O3SP!sZ%Oi2P4SP48!x1$Pi2Q2LO!s2$Q!s+$L!s+$Mi2R2l!$D/$Ri2S1m!s1$Si2T2fc!s2$Ti2U1F!s1$Ui2V3s4v!s3$Vi2W3s3!s3%Wi2X3s2!s3%Xi2Y3s1!s3%Yi2Z3s0!s3%Zi2[3ra!s3%[i2\3s1w!s3$\i2]2n!s2%]i2^3ra!%5F$^i2_2t6!s2$_i2`2t5!s2$`i2a2t!#3C$ai2b2t!#Hj$bi2c3s1!#8U$ci2d3s10!s3$di2e2s9!s2$ei2f2s!v:%fi2g2s7!s2$gi2h2s!t<%hi2i2s!t<%ii2j2s!t<%ji2k2s!t<%ki2l2s!|5%li2m2a!sn%mi2n2a!sn%ni2o2a!sn%oi2p2a!sn%pi2q2a!sn%qi2r2a!sn%ri2s2a!u7%si2t2a!u6%ti2u2t!sJ%ui2v2t!sJ%vi2w2t!sJ%wi2x2t!$4t$xi2y2g!s2%yi2z2s!s2%zo").
Qed.

(** W4a:         after [__malloc_alloc_meta] returned 0: [__unlock], up to the [__munmap] call (ra =        ) *)
Lemma rbig_fail2a_walk :
  forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw xw ndw : word) F fc (m : mem),
  rw_cells psegs m RMLOCK [C4 (wz 0)] ->
  evt psegs (fun ms' => ms' = MS (mkR (Z_to_bv 64 (addr! (AddrP.f___libc_malloc_impl + 0x264))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) xw ndw a2 a3 a4 a5 a6 a7
                                     s2 ndw xw s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 rmunmap_entry) fc None m (seg_rom psegs))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) (wz 0) a1 a2 a3 a4 a5 a6 a7
               s2 ndw xw s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (addr! (AddrP.f___libc_malloc_impl + 0x18c))) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros LK. unfold RMLOCK in *.
  step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. }
  step. step. step.
  eapply evt_cut. { eapply runlock_spec; rewrite unsigned_lit by lia; [reflexivity| exact LK]. }
  intros ms' ->.
  replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f___libc_malloc_impl + 0x258)))) with (Z_to_bv 64 (addr! (AddrP.f___libc_malloc_impl + 0x258))) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]).
  step. step. step. apply evt_done. unfold rmunmap_entry. reflexivity.
Qed.

Definition rseq_post (sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 nw xw rav s0v s1v s2v s3v s4v : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (st' : mstate) (m : mem) (n : Z) : machine_state -> Prop :=
  fun ms' => exists (a0 a1 : word) m',
    ms' = MS (mkR (Z_to_bv 64 (addr! (AddrP.f___libc_malloc_impl + 0x18c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK)
                  a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) (Z_to_bv 64 (n + 20)) xw s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 ralloc_meta_entry) fc None m' (seg_rom psegs)
    /\ munch [(RCTX + 848, RCTX + 880); (RCTX + 912, RCTX + 913)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp + -48)
    /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav]
    /\ rmrep st' m'.

(** W2: from         after a SUCCESSFUL mmap (a0 = x <> -1): lock test, [step_seq], up to the alloc_meta call *)
Lemma rbig_seq_walk : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw xw rav s0v s1v s2v s3v s4v : word) F fc (m : mem)
    (lo n : Z) (st : mstate),
  rmrep st m -> 0 <= c_seq (ctx st) < 256 ->
  bv_unsigned xw <> 2^64 - 1 ->
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> ATOP <= lo -> mem_inv psegs m ->
  evt psegs (rseq_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 nw xw rav s0v s1v s2v s3v s4v F fc lo (step_seq st) m n)
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK)
               xw a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) (Z_to_bv 64 (n + 20)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f___libc_malloc_impl + 0x98))) fc None m (seg_rom psegs)).
Proof.
  intros until st. intros MR SEQ XNE FR ST LO ILO MI.
  pose proof (munch_refl [(RCTX + 848, RCTX + 880); (RCTX + 912, RCTX + 913)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (bv_unsigned_in_range _ xw) as XR. change (bv_modulus 64) with (2^64) in XR.
  pose proof MR as (_ & (_ & _ & _ & US & _ & C6) & (_ & NL & _) & _).
  unfold RNEED_LOCKS, RCTX, RMLOCK, ralloc_meta_entry in *. atop_facts. unfold ctx_tail_cells in C6.
  replace (AddrP.d___malloc_context + 912) with (addr! (AddrP.d___malloc_context + 0x390)) in C6 by reflexivity. replace (AddrP.d___malloc_context + 848) with (addr! (AddrP.d___malloc_context + 0x350)) in US by reflexivity.
  (* beq a0,s2 not taken *)
  step. if_cases K0; zify_cond K0. { exfalso. apply XNE. rewrite K0. reflexivity. } clear K0.
  (* mv s4,a0 ; need_locks *)
  step. step. step. rewrite ?zxb_b8 by lia. step. if_cases K1; zify_cond K1. 2:{ exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K1 by lia. lia. } clear K1 NL.
  (* lbu a0,920(s1) ; li a1,255 ; bne a0,a1 *)
  step. rewrite ?zxb_b8 by lia. step.
  (* the common tail: sb a0,920(s1) ; jal alloc_meta -- as a join lemma over the memory and the new seq *)
  assert (TAIL : forall (a1' : word) (mj : mem) (stj : mstate) (ns : Z),
    0 <= ns < 256 -> rmrep stj mj -> ctx_tail_cells stj = ctx_tail_cells st ->
    rw_cells psegs mj (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
    stk psegs mj lo (bv_unsigned sp + -48) -> mem_inv psegs mj ->
    munch [(AddrP.d___malloc_context + 848, AddrP.d___malloc_context + 880); (AddrP.d___malloc_context + 912, AddrP.d___malloc_context + 913)]%Z m mj -> wmono psegs m mj ->
    evt psegs (rseq_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 nw xw rav s0v s1v s2v s3v s4v F fc lo (upd_ctx (set_seq ns) stj) m n)
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 AddrP.d___malloc_lock)
               (Z_to_bv 64 ns) a1' a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) (Z_to_bv 64 (n + 20)) xw s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f___libc_malloc_impl + 0x184))) fc None mj (seg_rom psegs))).
  { intros a1' mj stj ns NS MRj CTj FRj STj MIj MUj WMj.
    pose proof MRj as (_ & (_ & _ & _ & _ & _ & C6j) & _). rewrite CTj in C6j. unfold ctx_tail_cells in C6j. unfold RCTX in C6j.
    replace (AddrP.d___malloc_context + 912) with (addr! (AddrP.d___malloc_context + 0x390)) in C6j by reflexivity.
    pose proof (rw_cells_store_ok_at psegs _ _ _ 0 (C1 (b8 (c_seq (ctx st)))) 1 (Z_to_bv 64 (addr! (AddrP.d___malloc_context + 0x390))) C6j eq_refl eq_refl
                  ltac:(unfold wa; f_equal; lia)) as SOK.
    clear C6j.
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
      pose proof (rmrep_set_seq stj mX ns MRj NS) as MR1; unfold RCTX in MR1 end.
    raw_store_finishR (AddrP.d___malloc_context + 912) [b8 ns] FRj STj MUj WMj SOK.
    (* jal alloc_meta *)
    step.
    apply evt_done. unfold rseq_post, RCTX, RMLOCK, ralloc_meta_entry. do 3 eexists. split; [reflexivity|].
    split; [exact MUj|]. split; [exact WMj|]. split; [assumption|]. split; [assumption|]. split; [exact FRj|]. exact MR1. }
  step. if_cases K2; zify_cond K2; rewrite ?wz_unsigned, ?unsigned_lit in K2 by lia.
  - (* seq <> 255: addi a0,a0,1 *)
    step. rewrite (wz_unsigned (c_seq (ctx st))) by lia.
    eapply evt_mono; [eapply (TAIL _ m st (c_seq (ctx st) + 1)); [lia| exact MR| reflexivity| exact FR| exact ST| exact MI| exact MU| exact WM]|].
    intros ms' PO. rewrite (step_seq_eq st). replace (c_seq (ctx st) =? 255) with false by (symmetry; apply Z.eqb_neq; lia). exact PO.
  - (* seq = 255: the four sd zero ; li a0,1 ;         *)
    pose proof (rw_cells_of_u8arr psegs _ _ _ US) as USC. rewrite unmap_seqs_length in USC. clear US.
    step. fix_lit_store. step. fix_lit_store. step. fix_lit_store. step. fix_lit_store.
    assert (UZ : u8arr psegs m1 (addr! (AddrP.d___malloc_context + 0x350)) (zeros 32)).
    { apply (u8arr_of_rw_cells psegs m1 (addr! (AddrP.d___malloc_context + 0x350)) 32). apply (rw_cells_congr psegs m1 (addr! (AddrP.d___malloc_context + 0x350)) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] [CB 32 (zeros 32)]); [reflexivity| reflexivity| cbn; split; [reflexivity| exact I]| exact USC]. }
    clear USC.
    set (stz := upd_ctx (fun c => set_unmap_seq_map ∅ c) st).
    lazymatch goal with MUc : munch _ m m1, WMc : wmono psegs m m1 |- _ =>
    assert (MRz : rmrep stz m1);
    [ eapply (rmrep_ctx_frameW st stz _ m1 _ MR MUc WMc); try reflexivity;
      [ intros lo' hi' [E|[E|[]]]; inversion E; subst; unfold RCTX; lia
      | right; split; [reflexivity| intros lo' hi' [E|[E|[]]]; inversion E; subst; unfold RCTX; lia]
      | right; split; [reflexivity| intros lo' hi' [E|[E|[]]]; inversion E; subst; unfold RCTX; lia]
      | right; split; [reflexivity| intros lo' hi' [E|[E|[]]]; inversion E; subst; unfold RCTX; lia]
      | left; unfold stz; rewrite unmap_seqs_empty; unfold RCTX; exact UZ
      | right; split; [reflexivity| intros lo' hi' [E|[E|[]]]; inversion E; subst; unfold RCTX; lia]
      | left; unfold RCTX; replace (AddrP.d___malloc_context + 912) with (addr! (AddrP.d___malloc_context + 0x390)) by reflexivity;
        unfold ctx_tail_cells, brk_word, ctx, stz; cbn [s_ctx upd_ctx c_seq c_brk set_unmap_seq_map]; unfold brk_word, ctx in C6; exact C6 ] |] end.
    (* li a0,1 ;         *)
    step. step.
    lazymatch goal with MUc : munch _ m ?mX, WMc : wmono psegs m ?mX, FRc : rw_cells psegs ?mX (bv_unsigned sp + -48) _, STc : stk psegs ?mX _ _, MIc : mem_inv psegs ?mX |- _ =>
      eapply evt_mono; [eapply (TAIL _ mX stz 1); [lia| exact MRz| reflexivity| exact FRc| exact STc| exact MIc| exact MUc| exact WMc]|] end.
    intros ms' PO. rewrite (step_seq_eq st). replace (c_seq (ctx st) =? 255) with true by (symmetry; apply Z.eqb_eq; lia). exact PO.
Qed.

Section SUCC.
Variables (st : mstate) (m : mem) (g : aptr) (rid : N) (x n c lo : Z).
Let G := conc st g.
Hypothesis MR : rmrep st m.
Hypothesis TK : ticks_ok st.
Hypothesis G0 : get_meta_rec st g = meta0.
Hypothesis MSL : meta_slot st g.
Hypothesis RR : (s_regions st) !! rid = Some (mkRegion RKGroup x (n + IB + UNIT)).
Hypothesis GN : forall off, (s_groups st) !! (rid, off) = None.
Hypothesis AN : forall off, (s_areas st) !! (rid, off) = None.
Hypothesis SHN : (s_shadow st) !! rid = None.
Hypothesis HC : c_mmap_counter (ctx st) = c.
Hypothesis CR : 0 <= c < 2^32.
Hypothesis NR : MMAP_THRESHOLD <= n < 2^32.
Hypothesis CLO : ATOP <= lo.

Lemma rbig_succ_walk :
  forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' gw s0v s1v s2v s3v s4v rav : word) F fc,
  bv_unsigned gw = G ->
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists (a0' a1' : word) m',
      ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK)
                   a0' a1' a2 a3 a4 a5 a6 a7 gw (wz 0) (wz x) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (addr! (AddrP.f___libc_malloc_impl + 0x324))) fc None m' (seg_rom psegs)
      /\ munch [(G, G + 40); (x, x + 8); (RCTX + 12, RCTX + 16)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp + -48)
      /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav]
      /\ rmrep (big_st st g rid n (u32 (c + 1))) m' /\ ticks_ok (big_st st g rid n (u32 (c + 1))))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK)
             gw a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (n + 20)) (wz x) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f___libc_malloc_impl + 0x18c))) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros HG FR ST LO MI. unfold MMAP_THRESHOLD in NR. unfold IB, UNIT in RR.
  set (r0 := mkRegion RKGroup x (n + 4 + 16)) in RR.
  pose proof (munch_refl [(G, G + 40); (x, x + 8); (RCTX + 12, RCTX + 16)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof MR as (WF & (CX1 & _) & _ & AR & GRP & SH). pose proof WF as (RS & WR & DJ & WA & WG).
  pose proof (rmeta_chunk_facts st m g MR MSL) as (CH & Gpos & GC & GI1 & GI2 & GRG & (rid0 & rg0 & Hrg0 & Krg0 & GL0 & GH0)).
  fold G in CH, Gpos, GC, GI1, GI2, GRG, GL0, GH0. rewrite G0 in CH. unfold meta_cells in CH. cbn [m_prev m_next m_mem m_avail m_freed meta0 pw oconc] in CH.
  change (meta_word meta0) with 0 in CH.
  destruct (WR rid r0 RR) as (X0 & _ & XL & XC & XRF). cbn [r_base r_len r0] in X0, XL, XC, XRF.
  pose proof (round_up_pg_ge (n + 4 + 16)) as XRU.
  destruct (rreserved_disjoint2 _ _ XRF ltac:(lia)) as [XI1 XI2].
  (* the region's first 9 bytes: zero, writable *)
  destruct (SH rid r0 RR eq_refl) as [XW XB]. cbn [r_base r_len r0] in XW, XB.
  assert (HDR : rw_cells psegs m x [C8 (wz 0); C1 (b8 0)]).
  { apply rw_cells_of_bytes; [cbn; repeat split; reflexivity| |].
    - cbn [cells_bytes cbytes app]. change (le8 (wz 0) ++ [b8 0]) with (zeros 9).
      apply rzeros_bytes_at; [lia| cbn; atop_facts; lia|].
      intros o Ho. cbn in Ho. refine (proj1 (XB o 0 ltac:(lia) _)).
      unfold get_shadow. rewrite SHN. apply cell_read_shadow0.
    - cbn. eapply wr_at_sub; [exact XW| lia| lia]. }
  (* G vs x *)
  pose proof (GRG rid r0 RR eq_refl) as GX. cbn [r_base r_len r0] in GX.
  rewrite <- HG in CH.
  unfold RCTX, RMLOCK in *. atop_facts.
  (* beqz a0 *)
  step. if_cases K; zify_cond K; rewrite ?wz_unsigned in K by lia. { exfalso. lia. } clear K.
  (* ctx prefix chunk for the counter *)
  unfold rctx_head_cells, rsecw in CX1. rewrite HC in CX1.
  pose proof (rw_cells_prefix psegs m _ [C8 (wz (SECRET * c_init_done (ctx st))); C4 (wz (c_init_done (ctx st))); C4 (wz c)] _ CX1) as CX3. clear CX1.
  assert (GW0 : gw = wz G) by (rewrite <- HG; symmetry; apply Z_to_bv_bv_unsigned).
  (* mv s2,a0 ; li s3,0 *)
  step. step.
  (* S1: sd s4,16(a0) *)
  pose proof (munch_refl [(G, G + 40)]%Z m) as MUa. pose proof (wmono_refl psegs m) as WMa.
  step.
  assert (PWX : pw st (Some (rid, 0)) = wz x).
  { unfold pw, oconc, conc, get_region. cbn [fst snd]. rewrite RR. cbn [r_base r0]. rewrite Z.add_0_r. reflexivity. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (CHA : rw_cells psegs mX (conc st g) (meta_cells st (big_metaA rid)));
    [ unfold meta_cells; cbn [m_prev m_next m_mem m_avail m_freed big_metaA]; rewrite PWX;
      change (meta_word (big_metaA rid)) with 0; change (pw st None) with (wz 0); fold G; rewrite <- HG; exact CH
    | pose proof (rmrep_put_meta_frame st m mX g (big_metaA rid) MR MSL MUa WMa CHA) as MRA ] end.
  clear MUa WMa CHA.
  (* S2: sd a0,0(s4) *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(x, x + 8)]%Z mX) as MUb; pose proof (wmono_refl psegs mX) as WMb end.
  cbv delta [wz]. step.
  set (stA := put_meta g (big_metaA rid) st) in MRA.
  destruct (rmrep_hdr_havoc stA _ (rid, 0) MRA TK) as [MRB0 TKB].
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRB1 : rmrep (hdr_havoc (rid, 0) stA) mX) end.
  { eapply (rmrep_transport_unowned _ _ _ _ MRB0 MUb WMb).
    intros lo' hi' a [E|[]] Ha. inversion E; subst lo' hi'. intros RF.
    destruct RF as [R1|[R2|[R3|[R4|[(ak & ar & Hak & Rak)|[(b & gh & Hb & Rb)|[(q & rq & v & Hq & Kq & Rq & Cq)|[R5|R6]]]]]]]].
    - unfold RCTX in R1. lia.
    - unfold RMLOCK in R2. lia.
    - unfold RNEED_LOCKS in R3. lia.
    - unfold RPAGE_SIZE in R4. lia.
    - change (s_areas (hdr_havoc (rid, 0) stA)) with (s_areas st) in Hak. change (conc (hdr_havoc (rid, 0) stA) ak) with (conc st ak) in Rak.
      destruct (rarea_conc st ak ar WF Hak) as (rga & Hra & Ca & Sa0 & Sa1 & _ & NK & _).
      assert (NE : fst ak <> rid) by (intros EQ; destruct ak as [ak1 ak2]; cbn in EQ; subst ak1; rewrite (AN ak2) in Hak; discriminate).
      pose proof (rarea_lr_lo st ak ar rga WF Hak Hra). destruct (DJ _ _ _ _ Hra RR NE) as [D|D]; cbn [r_base r_len r0 lr_lo r_kind] in D; lia.
    - change (s_groups (hdr_havoc (rid, 0) stA)) with (s_groups st) in Hb. change (conc (hdr_havoc (rid, 0) stA) b) with (conc st b) in Rb.
      destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _).
      assert (NE : fst b <> rid) by (intros EQ; destruct b as [b1 b2]; cbn in EQ; subst b1; rewrite (GN b2) in Hb; discriminate).
      pose proof (lr_lo_group rb Kb). destruct (DJ _ _ _ _ Hrb RR NE) as [D|D]; cbn [r_base r_len r0 lr_lo r_kind] in D; lia.
    - change (s_regions (hdr_havoc (rid, 0) stA)) with (s_regions st) in Hq.
      destruct (N.eq_dec q rid) as [->|NE].
      + rewrite RR in Hq. inversion Hq; subst rq. cbn [r_base r0] in Cq.
        destruct (cell_read_hdr_havoc_fresh stA (rid, 0) (a - x) SHN ltac:(reflexivity) ltac:(cbn; lia)) as [h Hh].
        cbn [fst snd] in Hh. rewrite Z.add_0_l in Hh. rewrite Hh in Cq. discriminate.
      + pose proof (lr_lo_group rq Kq). destruct (DJ _ _ _ _ Hq RR NE) as [D|D]; cbn [r_base r_len r0 lr_lo r_kind] in D; lia.
    - unfold RGOT_SSP in R5. lia.
    - unfold RSSP_GUARD in R6. lia. }
  clear MRB0 MUb WMb.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRB : rmrep (put_group (rid, 0) (Some g) 0 (hdr_havoc (rid, 0) stA)) mX) end.
  { eapply (rmrep_put_group_new _ _ (rid, 0) g 0 r0 (b8 0) MRB1); [apply GN| exact RR| reflexivity| cbn; lia| cbn [snd r_len r0]; lia| reflexivity| |reflexivity].
    change (conc (hdr_havoc (rid, 0) stA) (rid, 0)) with (conc st (rid, 0)). change (pw (hdr_havoc (rid, 0) stA) (Some g)) with (wz G).
    unfold conc, get_region. cbn [fst snd]. rewrite RR. cbn [r_base r0]. rewrite Z.add_0_r. rewrite <- GW0. exact HDR. }
  clear MRB1.
  (* lui a0,0x1 ; addiw a0,a0,-32 ; add a1,s0,a0 ; addi a1,a1,51 ; andi a1,a1,-2048 ; or a0,a1,a0 *)
  step. step. step. step. step. step.
  rewrite (unsigned_lit (n + 4115)) by lia.
  assert (LR : 0 <= Z.land (n + 4115) 18446744073709549568 <= n + 4115) by (split; [apply Z.land_nonneg; lia| apply land_le_l; lia]).
  rewrite (unsigned_lit (Z.land (n + 4115) 18446744073709549568)) by lia.
  replace (n + 4115) with (n + 4064 + 51) by lia. rewrite (rbig_word_eq rid n) by lia.
  pose proof (meta_word_big_range rid n ltac:(lia)) as MWR.
  (* S3-S5: sd a0,32(s2) ; sw zero,28(s2) ; sw zero,24(s2) *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(G, G + 40)]%Z mX) as MUc; pose proof (wmono_refl psegs mX) as WMc end.
  change (Z_to_bv 64 (meta_word (big_meta rid n))) with (wz (meta_word (big_meta rid n))).
  step. step. step.
  set (stB := put_group (rid, 0) (Some g) 0 (hdr_havoc (rid, 0) stA)) in MRB.
  lazymatch goal with H : rw_cells psegs ?mX (bv_unsigned gw) _ |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (CHC : rw_cells psegs mX (conc stB g) (meta_cells stB (big_meta rid n)));
    [ change (conc stB g) with G; rewrite <- HG; unfold meta_cells; cbn [m_prev m_next m_mem m_avail m_freed big_meta];
      change (pw stB (Some (rid, 0))) with (pw st (Some (rid, 0))); rewrite PWX; change (pw stB None) with (pw st None); exact H
    | pose proof (rmrep_put_meta_frame stB _ mX g (big_meta rid n) MRB MSL MUc WMc CHC) as MRC ] end.
  clear MUc WMc CHC MRB.
  (* lw a0,20(s1) ; addi a0,a0,1 *)
  step. rewrite (sx32_wz_sxv c) by lia. step.
  (* S6: sw a0,20(s1), raw *)
  lazymatch goal with H : rw_cells psegs ?mX AddrP.d___malloc_context _ |- _ =>
    pose proof (rw_cells_store_ok_at psegs _ _ _ 12 (C4 (wz c)) 4 (Z_to_bv 64 (addr! (AddrP.d___malloc_context + 0xc))) H eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as SOK;
    clear H end.
  st1. rewrite le4_swrap_succ by lia.
  set (stC := put_meta g (big_meta rid n) stB) in MRC.
  assert (VR : 0 <= u32 (c + 1) < 2^32) by (unfold u32; Z.div_mod_to_equations; lia).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (rmrep_set_mmap_counter stC mX (u32 (c + 1)) MRC VR) as MRD; unfold RCTX in MRD end.
  clear MRC.
  raw_store_finishR (AddrP.d___malloc_context + 12) (le4 (wz (u32 (c + 1)))) FR ST MU WM SOK.
  (*         *)
  step.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [exact MRD| exact TKB].
Qed.
End SUCC.
End CANSEC1.
