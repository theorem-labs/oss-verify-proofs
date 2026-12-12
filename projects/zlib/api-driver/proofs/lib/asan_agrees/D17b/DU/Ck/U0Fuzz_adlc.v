(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export] *)
(* RELOCATED (from the old checksum_fuzzer ubsan target) -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law cku2du) by                                       from                                  + SPEC                                                       literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]
 *)
(* PORTED by                                  port-file        zu0      nu0 from                                        
   Addresses/idents were rewritten mechanically; see the port report. *)
(* [comment removed for export]








 *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Ck Require Import U0FuzzBase U0Fuzz_code U0FuzzIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks Require Import CkTables CkModel CkMathAdler.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_U0Fuzz_adlc () := KReplay.lz_vm "#$K]C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!t~=Z!sD/4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8PropExec4getrK!tjD!v#>1Z!ux/!tj-4True01C!t'@4BvWf!sIA7Z_to_bv!uw83and00C56Stdlib6ZArith6BinInt1Z2le!u0@1!s`>tI!uL=0!uh29Datatypes4list01I4!s~&9micromega:ZM!s1';!t;%!wr$!xH4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!v]<8B!u'&C!yN@CZ!sT$Checker_soundK!~v;1!wT=bool!{&?!sF$1!tZA=!tZ0C!zD<4findC9!#4QS3cks8CkTables6AMAGIC!ub:x01I!#5ZT6CatSim6msteps00C:!siT5WorldMTgt_checksum_fuzzer_dsl_ubsan1M?loaded_segments!#7V_mkstC<!sgT4D17b2DU2Ck;U0Fuzz_adlc3FXG2q!#6><3add!t<q3hi1!sxt2!sxrlo!trslo2!xeV<RefMemcpyLib8keeps_c!yV`6regupd!x_<6shiftr!sF=modulo!sF<4lan!t+=3div!sC=mulK!#=z;1K!~@d2!#5g;6option!#5i=!sH'!x4W7WalkTac>step_blt_ft_pcC;!yxgcodeDW_adler32_combine_x0!t,nF!t,6!#93A2!tMnD!uT7!y?78eq_ind_r!|0_5c_l!#7JW5FuzzZ>z!sf$_0_false!#CB?2!#@~E8!#@SD!zRXSeqExec9getr_zero!#KD=N00!#Hq@;bv_unsigned!sPA5bv_eq!#4p_v_addi!#OoH6!t=$b!t>_7v_auipc!#61Al!unA9bv_!v>&!tZ^:step!t]&!#3D~x4!#3D~_x4!x+;?!s<2>!x<$!sE+8is_ecall!#3d~!tm$!#3d56!#3d$!#P^?3!#4$_v_lui!sh_8!y6$lui!y4~e_x8!y4~!t,rD!t,~!v;9c!v;~!t,r!v;6c!#6%asrliw!#59d!sm%!u`lE!wn61!#AXmEF!t-~odeED!t-~!v>;4!v>~!t-sD!t-~!v>;8!v>~!t-s!v>78!~I`!#9`$d!w&~e_x1!#5Da:!t-%Base7amag_bs!w{~!u#f!w{D!#7F_3rdn!#Nv;3nat!#l83!sE21!#R~C1!wwmrd_amag!#NH[7z!#JH%!#T`\@getr_!#Y%$s_hit!#leA!#V`<4prod!#eI>!sF$!v\m9!{U&_v!#Ehaadd!#Ehdad!#3/~e_x2!#=c~!t-sD!t-8!#QYadd!#BVf!sm%!wq~_x2!#?>~!t-s!wq74!#4@[4sx32!#d-<sub!}ccn!}cgn!}c~!}c$!#Ap~!t-sD!t-~!v>;c!v>~!t-sD!t-~!v>:3!#8;~!t-sD!t-~!v>;!#6`~!t-sD!t-~!v>;!#4-~!t-s!v>7!#Nx`v_mulhu!#>kd!sm%!wq~_x3!#5a~!t-s!wq7cC3!#m,$7tactics<f_equal_help!#h6;sym!#?L[8z!xP&!#{xd1!#MR]A!#MR/mis!#vR\6z!#KNZ!sf-n!sf]<!#PX%w_!#C%X!tT,!#lNX!xF,!#dF$!yL75proj!#xXWFuzzLib6lkeep!wkW!$,|/<callee_sav!#uBW!t]'?!$-l&_!tf\!sq':!sh%_up!t__;!sl&refl!vCc?not_in_regs_dec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [p04 fxgen] generic FP state instead of the pin [#[local] Existing Instance fx0.] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : FPState}.

(* ========================================================================= *)
(** ** pure: the value the machine computes, and its identification with the model *)
(* ========================================================================= *)

Definition NEGB : Z := 18446744073709486095.     (* 2^64 - BASE *)
(* DCE: removed Definition NEG2B *)    (* 2^64 - 2 BASE *)
(* DCE: removed Definition NEGB16 *)   (* 2^64 - BASE * 2^16 *)

Section PURE.
  Variables (adler1 adler2 len2 : Z).

  Definition lo1 : Z := Z.land adler1 65535.
  Definition lo2 : Z := Z.land adler2 65535.
  Definition hi1 : Z := Z.shiftr (adler1 mod two32) 16.
  Definition hi2 : Z := Z.shiftr (adler2 mod two32) 16.
  Definition q0 : Z := len2 * AMAGIC / two64.
  Definition tq : Z := Z.shiftr (len2 - q0) 1 + q0.
  Definition qq : Z := Z.shiftr tq 15.
  Definition rem : Z := len2 - qq * 65521.
  Definition pr : Z := rem * lo1.
  Definition q2 : Z := Z.shiftr (pr * 2147975281) 47.
  Definition s2m : Z := pr - q2 * 65521.
  Definition S1 : Z := lo1 + lo2 + 65535 - 15.
  Definition S2 : Z := hi1 + hi2 + 65535 - rem + s2m - 14.
  Definition c1 : Z := if 65520 <? S1 then S1 - 65521 else S1.
  Definition f1 : Z := if 65520 <? c1 then c1 - 65521 else c1.
  Definition c2 : Z := if 131041 <? S2 then S2 - 131042 else S2.
  Definition f2 : Z := if 65520 <? c2 then c2 - 65521 else c2.
  Definition adlc_val : Z := Z.lor (f2 * 2 ^ 16) f1.

  Lemma lo1_range : 0 <= lo1 <= 65535.  Proof. unfold lo1. apply land_range. lia. Qed.
  Lemma lo2_range : 0 <= lo2 <= 65535.  Proof. unfold lo2. apply land_range. lia. Qed.
  Lemma hi1_range : 0 <= hi1 < 65536.
  Proof.
    unfold hi1. pose proof (mod32_range adler1).
    apply (shiftr_range _ 16 16); [lia|lia|]. change (2 ^ (16 + 16)) with two32. lia.
  Qed.
  Lemma hi2_range : 0 <= hi2 < 65536.
  Proof.
    unfold hi2. pose proof (mod32_range adler2).
    apply (shiftr_range _ 16 16); [lia|lia|]. change (2 ^ (16 + 16)) with two32. lia.
  Qed.

  Section HYPS.
  Hypothesis Ha1 : 0 <= adler1 < two64.
  Hypothesis Hn : 0 <= len2 < 9223372036854775808.

  Lemma qq_val : qq = len2 / BASE.
  Proof.
    clear Ha1. unfold qq, tq, q0. change two64 with (2 ^ 64). apply adler_magic_div. lia.
  Qed.

  Lemma rem_val : rem = len2 mod BASE.
  Proof. clear Ha1. unfold rem. rewrite qq_val. change 65521 with BASE. apply mod_BASE_sub. Qed.

  Lemma rem_range : 0 <= rem < 65521.
  Proof. clear Ha1. rewrite rem_val. apply Z.mod_pos_bound. unfold BASE. lia. Qed.

  Lemma pr_range : 0 <= pr < 65521 * 65536.
  Proof. unfold pr. pose proof rem_range. pose proof lo1_range. clear Ha1 Hn. nia. Qed.

  Lemma q2_val : q2 = pr / BASE.
  Proof. unfold q2. change 2147975281 with AMAGIC2. apply adler_magic2_div. pose proof pr_range. lia. Qed.

  Lemma s2m_val : s2m = pr mod BASE.
  Proof. unfold s2m. rewrite q2_val. change 65521 with BASE. apply mod_BASE_sub. Qed.

  Lemma s2m_range : 0 <= s2m < 65521.
  Proof. rewrite s2m_val. apply Z.mod_pos_bound. unfold BASE. lia. Qed.

  (** ranges of the magic intermediates, for the walk *)
  Lemma q0_le : 0 <= q0 <= len2.
  Proof.
    clear Ha1. unfold q0. pose proof (adler_magic_ranges len2 ltac:(lia)) as R. cbv zeta in R.
    change two64 with (2 ^ 64). lia.
  Qed.
  Lemma tq_range : 0 <= tq < two64.
  Proof.
    clear Ha1. unfold tq, q0. pose proof (adler_magic_ranges len2 ltac:(lia)) as R. cbv zeta in R.
    change two64 with (2 ^ 64). lia.
  Qed.
  Lemma qq_range : 0 <= qq <= len2 /\ 0 <= qq * 65521 <= len2.
  Proof.
    clear Ha1. rewrite qq_val. pose proof (adler_magic_ranges len2 ltac:(lia)) as R. cbv zeta in R. unfold BASE in *. lia.
  Qed.
  Lemma prA_range : 0 <= pr * 2147975281 < two64.
  Proof. pose proof pr_range. clear Ha1 Hn. nia. Qed.
  Lemma q2_range : 0 <= q2 * 65521 <= pr.
  Proof.
    rewrite q2_val. pose proof pr_range. unfold BASE.
    split; [apply Z.mul_nonneg_nonneg; [apply Z.div_pos; lia | lia] |].
    rewrite Z.mul_comm. apply Z.mul_div_le. lia.
  Qed.

  Lemma hi_land : forall a, 0 <= a -> Z.shiftr (a mod two32) 16 = Z.land (Z.shiftr a 16) 65535.
  Proof.
    intros a Ha. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
    rewrite !Z.shiftr_div_pow2 by lia. change two32 with (2 ^ 16 * 2 ^ 16).
    rewrite Z.rem_mul_r by lia.
    rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia.
    rewrite (Z.div_small (a mod 2 ^ 16)) by (apply Z.mod_pos_bound; lia). lia.
  Qed.

  Lemma csub_if : forall x, csub x = (if 65520 <? x then x - 65521 else x).
  Proof. intros x. unfold csub, BASE. destruct (Z.leb_spec 65521 x), (Z.ltb_spec 65520 x); lia. Qed.

  Lemma csub2_if : forall x, (if 2 * BASE <=? x then x - 2 * BASE else x) = (if 131041 <? x then x - 131042 else x).
  Proof. intros x. unfold BASE. destruct (Z.leb_spec (2 * 65521) x), (Z.ltb_spec 131041 x); lia. Qed.

  Theorem adlc_val_model : 0 <= adler2 -> adlc_val = adler32_combine_model adler1 adler2 len2.
  Proof.
    intros Ha2.
    unfold adler32_combine_model.
    destruct (Z.ltb_spec len2 0); [lia|].
    cbv zeta. rewrite <- rem_val.
    rewrite <- (hi_land adler1), <- (hi_land adler2) by lia.
    change (Z.land adler1 65535) with lo1. change (Z.land adler2 65535) with lo2.
    change (Z.shiftr (adler1 mod two32) 16) with hi1. change (Z.shiftr (adler2 mod two32) 16) with hi2.
    change (rem * lo1) with pr. rewrite <- s2m_val.
    rewrite !csub_if, csub2_if.
    unfold adlc_val, adler_comb, f1, c1, f2, c2, S1, S2.
    rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.lor_comm. unfold BASE.
    replace (lo1 + (lo2 + 65521 - 1)) with (lo1 + lo2 + 65535 - 15) by lia.
    replace (s2m + (hi1 + hi2 + 65521 - rem)) with (hi1 + hi2 + 65535 - rem + s2m - 14) by lia.
    reflexivity.
  Qed.
  End HYPS.
End PURE.

(** the branch-free conditional subtract: [C + ((0 - flag) & L)] with [L == -k (mod 2^64)] *)
Lemma zv_add_wrap : forall X L k, (L + k) mod two64 = 0 -> Z_to_bv 64 (X + L) = Z_to_bv 64 (X - k).
Proof.
  intros X L k H. apply zv_eq. replace (X + L) with ((X - k) + (L + k)) by lia.
  rewrite Z.add_mod, H, Z.add_0_r, Z.mod_mod by lia. reflexivity.
Qed.

Lemma csel_lemma : forall C (c : bool) L k, (L + k) mod two64 = 0 ->
  Z_to_bv 64 (C + Z.land (0 - (if c then 1 else 0)) L) = Z_to_bv 64 (if c then C - k else C).
Proof.
  intros C c L k H. destruct c.
  - change (0 - 1) with (-1). rewrite Z.land_m1_l. apply zv_add_wrap. exact H.
  - change (0 - 0) with 0. rewrite Z.land_0_l, Z.add_0_r. reflexivity.
Qed.

Section ADLC.
  Variables (m rom : word -> option byte) (retw : word).
  Hypothesis Hret : ret_ok retw.
  Hypothesis Himg : img_ok m.

  Ltac solve_cs := apply (proj2 (keeps_cs_lkeeps _ _)); solve_lkeeps.
  Ltac post := repeat split; gres; rwR;
    first [ reflexivity | assumption | lia | solve_cs ].
  (** the [auipc] result as a [Z_to_bv 64 lit] (FuzzZ.znf1's auipc case is a no-op) *)
  Ltac fix_auipc := match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.
  (** a closed address [Z_to_bv 64 (lit + lit)] folded *)
  Ltac addr_fold := match goal with |- rdn _ _ (Z_to_bv 64 ?e) _ = _ => let v := eval cbv in e in change e with v end.

  (**         ->        : argument splitting, the rodata u64, [mulhu] *)
  Lemma adlc_A : forall regs (a1 a2 n : Z),
    getr regs 10 = Z_to_bv 64 a1 -> getr regs 11 = Z_to_bv 64 a2 -> getr regs 12 = Z_to_bv 64 n ->
    0 <= a1 < two64 -> 0 <= a2 < two64 -> 0 <= n < 9223372036854775808 ->
    exists r, msteps USEGS (mkst regs ((waddr! AddrU.f_adler32_combine) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_combine + 0x40)) : word) m rom)
      /\ getr r 12 = Z_to_bv 64 n
      /\ getr r 10 = Z_to_bv 64 (q0 n)
      /\ getr r 14 = Z_to_bv 64 65536
      /\ getr r 15 = Z_to_bv 64 268496896
      /\ getr r 16 = Z_to_bv 64 (hi1 a1 + hi2 a2 + 65535)
      /\ getr r 17 = Z_to_bv 64 (lo1 a1 + lo2 a2 + 65535)
      /\ getr r 5 = Z_to_bv 64 18446744073709486080
      /\ getr r 6 = Z_to_bv 64 (lo1 a1)
      /\ getr r 1 = getr regs 1
      /\ keeps_cs regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U0Fuzz_adlc ()) [] "#&U$p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g003LS1>Q!s%$g003jS1?Q1<g004DS1@f3g005ES1AQ!tC$5hS1B!t1$!tV$CO1S1Dg006FS1Eg006bS1FQ15Q1DO2dO3S1GO2g007ES1HQ1;f2O2S1IO3Q!t5$Q1@f4Q!t'$Q1BQ11!s~&JO1S1KQ1EQ!st&K!st&LO2Q!se15!se-!us%1!uv+MO1S1NO1S1O!sr-O!sr&P!sr&g007kS1Qg008FS1Rg008bS1Sf5O2S1Tg009@S1Uf!t2/!s%~!s%p:O1!s$,S1V!s1,W!s@/!s$7S1X!sIC!s$AS1Y!s,%ZO!xd$[Q1[Q1QQ1TQ!vl+YO1S1\O2O2Q!yV$9\S1]g00:8S1^g00:XS1_O1g00;DS1`Q!s3'dS1aQ1>!s3$<BS1b!s3+`S1cg00=DS1d!s;'=oS1eg00>NS1fQ1fg00>nS1gg00?NS1hQ!sQ&Q1eQ!sG$Q!sB$@2S1i!{~%@]S1j!|4$SO2S1kg00A@S1lQ!s<&!zz%!z;%1!wC'1!s5-1!w[-1!s%42!s\1!sn22!sh4!t'2!s%8!sG+!{s&mO1S1nO1!s$~!s$$S1oO2S1pO4g00AgS1qO7Q!w&9Q!v}$Q1pg00BGS1r!vm'ZO2S1sO4Q1qO7O7g00Bn!sg,gO2S1tg00CPf0f2g00DBS1ug00D\S1vg00E<S1wO2S1xQ1?Q!s9%\f0f!y~$wO3dg00FH!x>%f1O3O4S1yi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2!{1$RQ1SQ1oO2Q1UQ1o!u0$O2f0i237__arith!sT$3i247liafas!se%4!se+g00FgS1z!sj&z!sj&S1{eQ1{g00GnQ1=!s%$Qg00HHS1|g00IKS1}g00K4S1~p,2fxf;Q1AQ1;!#5a01!yh1!s55MO1S20!x$$2!x5/22!xF1Q1EO3S23p,1mp,3romO5Q!tI'0!tI@!zU12!yE124O1S25O1S26!s;,7!t=&8!t=/S29O3!vW$!#8L&0!#8L&O!sV&:O2Q!#9`$8O2S2;!sV;D!sV&<!sV'g00L5S2=f8O1O2!s];!uU%m!tr%>!sj&?!sj'!sF$WO1S2@O2S2A!sl>nO1S2B!sg&C!sg02!s%F!x;/!#7{+2D!vx/!s$22S2E!t_>9O1S2F!t_&G!v4-MFS2HQ2Hg00McS2If:O1g00O5S2Jf9O1O2!#5U&!s%D!#4+3S2K!s1,LO1S2MO2!wD@1Q18O1S2NO1S2!xc'P!v^+!tx'PGS2Q!tx&QYS2R!tx&!t-D!zK$S!s~&T!w^T!wj;!s%v2LO1!s$~!s$%2S2U!vL>MO1S2V!vL&W!wL,!wA$!w-@3!#3W'XO2Q1@f;Q2XO2S2YO3g00RkS2Zf;f0!wu$!s$4i251rpB0125g00T4S2[Q!s%Lf:!tV,20O1S2\!tY&]!x\=!wE2!s8%9!vX=S2^O2S2_O3S2`Q2?Q2AO3S2aQ2CQ2!t;$bQ2G!|s+U7S2cg00UWS2df9!tP$XO1S2eO2Q2FO2S2fO2S2gO3S2hQ2P!w0'cQ2df8Q!sN-iO2S2jO3S2kQ2TQ2UO3S2lQ!uS,zO2S2mO3S2n!tQ+!|G$fQ!sc%oO2S2pO3S2q!t8-MO2S2rO3S2sQ2W!u0+V7S2tf9!sF&uO2S2vO3S2wQ2<!sa'tf8!sF&xO2S2yO3S2z!tJ1o!}Q&S2{O3S2|!sd-HQ2uQ!s`%}O2S2~O3S30!th-HQ2}!se'31O3S32!se+g00VUS33g00W2S34f7!uw$!#<S&35O3S36g00WOS37Q1|Q1}!#:t':Q!#;50S38!sB'Q36Q!#:;13!#:;1!sI$:O2S3:!tZ%f7O2S3;O3S3<!sO4<O2S3=!uI'=f7!|O5!sN$?O2S3>!ye%3?!sE4CO2S3@!yy%3A!sE4GO2S3B!vW-HQ2If9O1Q2J!#;@$!#5y7!sb$PO2S3C!sb1Q!sb%R!sbCTO2S3D!zK%3E!sE4WO2S3F!t%'!s{$!sm8XO2S3GQ1@f:!s3&HO3S3IQ2Zf:Q36O2S3JO2S3K!#382S3Lg00WjS3MQ1}Q!x7,!~l&!~S:22O1S3NO1S3OO1S3P!~>+3Q!#Pa&;Q3Q!#Pa$3R!#AS/39Q1ug00XmS3SQ1<O1S3Tg00YOS3U!s6$O2S3Vg00Z1!yk%1}!z22g00[;Q1P!#4`&S!#Q~,S!tC&W!sC$0!#4z$3X!#Bb02Q1CO1S3Y!u/,Z!sj&3XQ3Z!sj$Q3Rg00\ZQ1u!#GS$^9S3[O2S3\g00^Yg00`8S3]!wP$!#3K$SO2S3^!s7$!#H/%`VS3_!#7p%:O2f0O2Q3[O3i261bpB0126Q!si%3;!s^+Q3_f0Q3^!sR&!sM%g00aXf7!tu$]Q1>Q1^Q1_O1Q!#Og+b`Q1>f!v^$`Q!#Od+c>S3a!#K08c!s=9!#K^?kQ1lg00cb!s4$3O2S3b!#K[%S3c!scA3bQ!#L>+\O2!#L;'S3dQ3UQ1fO1Q3dO8Q1tQ1y!#K;$!#K/$!#J~$i274__x1!v2$7!sm$!#JP%f0O2S3eQ1Uf0!t&%2S3f!sE,!v5$gQ1Uf1!sE&pB1000pB1127f0f9f3O2!#K^&8;!#K^%_de!#LX$8!#=$$:!#4l%hf4O6!s7%!zD-O3S3iO2g00dEf:O1O6g00eJS3jQ16f0O1Q16f1O1!}z'6f2O1f1f0!#Z[%>g00ehS3kf3f2O2Q!s/$!~T$S3l!t~%!sN%Q3kf2f1!sI%!ym$!sh&6f3O1!sA$3!sV%S3mQ3l!sB&4O1!t$$!sB&g00fRf2!tO%f0n20010!s#$12!s-%0i292b2!w5$9i2:2b!wA%:i2;1n!s1$;S3nQ!uW43m!vw$9!s+$:!s+$;S3of0!#9u$g6S3pQ23!}N$7O1S3qO2S3r!#3}%3Q!vk&s!}4$>Q3QO2!up+!sH$r!ur$!s1$sO2O3dO4i2<1H!ws$<O@Q!#5&$!#5#+3s!#Nc6Q1vQ1=g00h9S3t!x7$!x=$2\!#3[+2\!#3[%uQ3WO3f:!#Af$3ug00hfS3v!#31$ijS3wg00jJS3xQ10Q3YO1S3yQ1AQ3y!#Hw&!#40&2LO1S3z!#40+{!#40&yQ3{!t?&|O2Q1O!#95$n!wb'20001Q3pQ3RQ!vU%}!#6`23Vg00k2!#6>,!#7+-g00l9S3~Q3uQ3|g00mX!#5;'o7S40Q3~O1O2g0107O<Q3nQ!x$&!#8d31Q!#8L,4!#F<%42!tl$s!tl%43!x2&41!x2242!x2+43!x2&!x,%!#;#&!t<$!s}$!#9K%41!v8%44Q3}O3g011VS45Q1<Q42!sY$!#@:-Q2[f<Q2]Q3v!t]$wQ3xQ!wW+!w8$O3!w%-f0!y98!#GnO!t>$2_O3S46!#Fa&!#F^&!#Cd,cQ2df;!#Ey,47O2S48O3!#FF2:!sK/9O2S4:O3!#FC&!t;$m!t$0HQ47Q!sO%;!~u$2PQ2rO3!#Ev'Q2tf!#F9%4<O2S4=O3!#En/:!sC&>O2S4?!t'3;!#@_+!#Ee-4<Q!sW%@!tC'!sA,@!sY633Q34f9!#EO-O3!#Dl24A!#;E&!zC/2_!x?+g0122S4BQ1JO1!x6&S4C!z0&2^!z022_!z0,C!z072_Q4CO3Q!yi%2_!yi8=Q2]f0O3Q42!yFe=!yF'!#L~'4D!yF;<!xy/EO2S4F!w1%!yN%!y%?EQ!yw%G!y%<<!xd&HO2S4I!wq%!y1%!sn/G!xl:HQ!yb%J!xl5J!xl<:!xlBK!xl,!#7s-Q46!wA;1vQ1=Q!#7o/>!#7o,>!#3D%LQ3WO3Q46Q2[!st$Lg012PS4M!#3'22F!#7=+2F!se&N!#3:&1!#7=/1!#7=$44!#5O%O!tq04AQ3Vg013RS4P!#7@&!tK$4!#7A-14WS4QQ4LQ4Ng0166!#7A$Q40Q4Q!#7<%7U!#7<@!#7?$OO1S4R!#7D+!#@/%4T!ts$2!ts&U!#7D&S!#7D2T!|:,U!#7D=S!#7D,!#HL%4VQ4O!|T+4T!|T7Q2[f>!#6&+WQ2?Q!wE:!#7J+1!#7Je!t9%!#7=-S4X!|x3=!|x/YO2S4Z!|x&F!|xCYQ!}Q%[!|x<=!|x&\O2S4]!|x&I!sn3[!|x:\Q!}Y%^!|x5^!|x<;!|xB_!|x,!#L?,2dQ3w!wJ$OO2S4`!sf&!x=8!vu$!#5l$T!{^1_!}|;D!sQ3!}|>B!}|-B!y|&a!}|&D!tN$DQ4a!yX61BQ2DO1S4b!~#,4b!sh&c!~#AV!|2&d!uG1KQ3VQ!}z/DQ4V!}z094S4e!t^$cg01:S!}z-e!}z&<2!#B8B!}r/f!}r&g!tf$T!tf&h!}r'f!}r3g!}r,h!}r>f!}r-f!v2&iQ4d!}r,g!}r:Q2[f?!#:Y4jQ2C!wK6!wC$!}}n!t6%!}r%k!}r3>!}r/lO2S4mO3S4n!}u$Z!}uClQ!~N%o!}u<>!}u&pO2S4q!}u&]!sn3o!}u:pQ!~V%r!}u5r!}u<<!}uBs!}u>4b!}u&t!}u@jQ2C!}u%g!{T1s!}u;X!sQ3!}u>F!}u-!#<4&!#Md$S4vQ4X!tQ$XQ4ug01=QS4wQ1@Q4XQ1G!{/&5Q4uO2S4xO2!}a8i!{y&y!#4&1!#<b$>US4z!}f,XQ4i!}f0?\S4{Q4uQ1G!tR%A<!}i-{!}i&B\O=!#<eA!#<h$NO1S4|O1S4}!}y,~!}y%50!t~$g!t~%51!}y'~!}y250!}y+51!}y>~!}y-~!vx%52Q4y!}y+50!}y=Q2[f@!}|3!|i+5!{9$!wR%53Q2<!wR+2GO2S54O!#MJ`5!#F_3?!}q-55O2S56O3S57!}q$mO3S58!}t@55Q!~P$59!}t<?!}t%5:O2S5;!}t&q!sn39!}t95:Q!~U$5<!}t45<!}t<=!}tA5=!}t3@f?!#ir$5>!x&8!w_'f0Q54O2S5?O3Q5!wO1!s|5HQ1;f>O2S5@!s|C!wG%A!s|F4m!sr=f0!sgA!#3U0n!sQ3!#3U=!$9p,2!$9p%5B!#3U$5CQ4nQ2[!sw$B!z|&4nQ1LO2Q!#3E:5!#G4%5D!#5R1Q3VQ!#3@-nQ52!#3@/D<S5EQ5BQ1L!#3@$E\!#3@+5E!#3@%G<!#3@@1Q!#30,5!$#W%5G!ti$0!ti&H!#30%5F!#302G!#30+H!#30<5!#7&';!sj$!vS$IQ5D!#30+G!#30?Q2[fA!#33:!~$3@!~$/JO2S5KO3S5L!~$$!#3X$L!x<&1K!uf&MO2Q!#3[`!t-%56O!#={'S5N!#308JQ!#3g$O!#30;!#W\$S5PO2S5Q!~5%!#38$!sn/O!#309PQ!#3i$R!#304R!#30;>!#30AS!#304@Q5!tt$!#M{8!v/&!~~$G!}?1!sr3!~t;!sh%A!shF!~j;LQ2P!~j%!sg=!~j058!sQ3!~j>!#r\,2!#Q6%5U!#J8$58!tN$8Q5U!#J88!#=L'!#e_,5V!#JG+5V!sw&W!#JG?5I!}Z&X!#5B1!#JG158Q5I!#3E/H\S5YQ5UQ5Wg01J!#?\,5Y!#3B%K\!#UCE4|O1S5Z!u;,[!|b&\!tn$G!tn&]!#3J&[!#3J2\!#3J+]!#3J=[!#3J,[!#u}$5X!#3G+\!#3GBQ2[fB!#3JJA!#3J-^O2S5!s[$PQ!#3R$`Q2T!xE6!x-$!#K2d!t,%!#?P-S5a!~Y1^Q!#50$b!#3I;A!#3I%cO2S5d!#3I%Q!#3I2b!#3I9cQ!#4&$e!#3I4e!#3I;?!#3IAf!#JI>!$:Q$!#JN$5g!#JN>!v=$!~3%\!{[1f!~3;N!sQ3!~373uQ3iO3Q5N!t4$NQ3u!wC$!}'6\!{;&h!#3[1!#Ii$M<!},,!tH1g01N@!t7$u!{=$0Q1NO1S5i!|c3!s+%2N!|d'!|j'j!{k&5iQ5j!{k$g01O`S5kQ2mg01Q1Q3\g01RQ!w&&!#gn%?Q3SQ1`Q!$V`%8!sv'lO1S5mg01T1S5nQ1}p,1mQ3pf0Q3xQ5iQ1A!t:%!{?&!~u$U1S5oQ!s%7g01UP!u&1O1S5pO4g01UoS5qQ5lQ5kO2S5r!x|9HQ2^!uR$!xl&?Q5mQ!ti+f0Q5pO4Q!sd,g01VQ!w$%4HimgO2Q3pQ2_!sj$g01Wb!sw+6Q1@!xL$]!s@$XcS5sfAg01YoS5tg01ZO!v?$5O1S5uQ1<O2S5vg01ZoS5wQ!s9$!}P&4S5xQ5tQ5vQ!s@,PQ56O4!s=4GQ5K!s=6CQ2E!s=6?Q2A!s=6]Q2_O4Q1^Q5vO1O3O3O3S5y!s/%!sE%Q3\Q1uQ3TQ5q!xi%!}>$6O6g01[OOA!#D5@!#7i-z!#7i%{Q5!#[/&5z!#7^2{!#7^+!#[/=!sr$!#7^&z!#:r%|Q5h!#7a+{!#7aEQ2[fC!#7dJB!#7d-}O2S5~!#7d%!sc$!#6Z160!#7LQ60!#6C0}Q5^O2S61O2S62O3S6!#798B!#79$64O2S65!#79%d!#79161!#79864Q5cO2S66!#79366!#79;@!#79@67!#60:aQ5{!#60=4vQ5aQ2[Q5a!#KB$\bS68!|n$aQ4uO2!s1&5B!tG%!#6B5|!#6B$69!#7j1!#6B$]dS6:!#6E+aQ5|!#6E/^iS6;Q4uQ4uQ5Bg01`I!#@O+6;!#@O%ai!#Y,F2Q24O1S6<O1S6=!{l+6!$Ov%6?!t~${!t~&@!{w&6>!{w26?!{w+6@!{w=6!#rt';!sj$dO3S6AQ69!{w+6?!{wIQ2[fD!{zKC!{z-6BO2S6C!{z&~!{z7DQ2GQ!x@%!s2$!x@%6D!$>u$6EO!#MAT!sz%!zt,BQ!}R$6!t`$GO3S6H!|E'S6I!|H0C!|H&JO2S6K!{M%!|P%!sw/F!|H:JQ!}%%L!|H5L!|H<A!|HBM!#L22~!w{8!vg'f0Q!vS%Q6?!vT0!so5_!so@Q6C!$62%!soC62!so=f0!sgA!~k06!sQ4!~k15CQ63!t%$3!}B%cIS6N!yF$3Q4LO2!#?2/1BQ2KO1S6O!#@Z+6!#Y@%6P!#35:6A!}5&Q!u&17!#35$dM!#32'63Q6A!#32/eTS6RQ5BQ4LQ6Pg01g4!#32,R!#32%hT!#XwB!~z/!#zp%6T!tk$?!tk&!#zp&6!#zp26!#zp+6!#zp=6!#zp,6!#P`%6VQ6Q!~z,T!~zLQ2[fE!~}KD!~}/WO2S6X!|:%!#3,$!#d#=6WQ!#3V$YO2S6ZO3S6[!s_$!xp%[Q2?!xp2!xh$O3O2S6\!#3NR!t&%!#3&$]!#3&/D!#3&%^O2S6_O3S6`Q2<Q!#35$!t~/Y!#3,9^Q!#3f$a!#3,4a!#3,;B!#3,Ab!}K22A!}K9!vQ&f0Q!v2%Q6!#z>0!so4!tS$g01j4Q2dg01k2Q2@!zm$3!$Ny$eO2!s/$!t=<!~b%!t5=!~b1I!sQ3!~b1!#Xf/V!#Xf,!#Wm%6c!#Xf$6I!tN$IQ6cg01kOS6d!y=$I!#p~$!s1%!#>t<6!#{^%6e!#4i1!~e%lQS6f!~h,IQ6!#{c0mVS6gQ6cQ1G!#4X$o!$-b,6g!~h%20V!#>tC1Q!#>l$h!~p,i!~p&j!tv$!#{n%6k!~p'i!~p3j!~p,k!~p>i!~p-i!vj&lQ6e!~p,j!~pOQ2[fF!~sKE!~s/mO2S6n!~s&X!~sCmQ!#3L$oO2S6pO!#G7'S6qQ2WQ!xd&q!#r8$!s1&PO2S6r!~pP!st%!~b+E!~b&sO2S6tO3S6u!~b$!~m$v!tp1!#{l96sQ!#3I$w!~e5w!~e<C!~eBx!#dl4E!#pv$6y!}X9!vE&f0Q!v1%Q6j!{Y1!sy32r!so@Q1@fF!tA$!#>}&!svB!uU$fDO2S6z!tqC2rO2S6{!s|F6_!sr=!#4?$!sg=!#4?0`!sQ3!#4?7G!#qQ$6|Q6`!t7$`Q1G!z='`!#qQ$!s1%!#3{=l!~'&!$Ks06bQ3VQ!#3v-`Q6l!#3v-226S6~Q1GQ1LQ5Bg023V!#3v,!$Kp%256!#?`C!#3n+70!#3n$7!ti%j!ti%72!#3n%70!#3n171!#3n'72!#3n<!s}$!#3n%70!#3n$73Q6}!#3n'71!#3nQQ2[fG!#3qJF!#3q,74O2S75!#3q%n!#3qA74Q6mO2S76O2S77O!#T&8!#J:$S78O2S79O3S7:!~x$!xw$7:Q5M!xw%7:!#46$7;!#46L!sq&tO3S7<!tj1!#TH&S7=O3S7>!#3q/78Q6sO2S7?!#3q37?!#3q;D!#3q@7@!#3q4F!#q_$7!#?b8!v$'f0Q!ul%Q71!um0!sy4!#3q9!vq-fG!tA$!#3q%!svC!#3g9!sv&{!shG_!sh=f0!sgA!#3]0v!sQ3!#3]04vQ6vQ2[Q6vQ4u!#S$&v!#XB'6v!#3O=73!}d&B!#5:1Q3VQ!#X=,6vQ7!$g[/26VS7C!#X=,28!#@G,7C!#3O%9!#@GD2Q25O1S7!%#@'S7E!#3W%F!tq$1!tq&G!#3W&E!#3W2F!#3W+G!#3W=E!#3W,E!#3W%HQ7B!#3W+F!#3WTQ2[fH!#3ZJG!#3Z-IO2S7J!|u%!#3b$!#3Z>IQ!#43$KO2S7L!#3Z9!$P_$S7!s'$N!}`%!#3b$O!#Y4+!s2$!#3b%O!#3b%P!#3bI!sn%!td,K!#3T'QO3S7R!#3T0MQ!#54$SO2S7TO3S7U!#3Z0S!#3Z;E!#3ZAV!|}277!|}9O!#X;'!uZ%Q7F!},1V!#3PI!v_'7L!#3I&!soB7=!so=!~_%!sg=!~_07>!sQ3!~_16|Q7>!t%$>Q1!xS+>Q6c!xS&>Q1G!~_<H!|l&W!#4<1!~_27>Q7H!~_0;6S7X!t?$cQ1Gg02<!#?0,7X!~_&>!#?0C!~W/Y!~W&Z!ti$F!ti&[!~W'Y!~W3Z!~W,[!~W>Y!~W-Y!~W&\Q7W!~W,Z!~WXQ2[fI!~ZKH!~Z/]O2S7^!~Z&J!~ZC]Q!#33$_O2S7`!~Z:H!~Z&aO2S7b!~Z&N!sq3_!}g+cO3S7dQ2<!yH'dQ!%0/$!s1%<O2S7e!~uG!sk%!t1,aQ!#4-$fO2S7gO3S7h!~T1f!tR+iO3S7j!~Z3F!~ZBk!|x3N!|x9!uS&f0Q!u?%Q7Z!{K1!so49!so@Q7b!~Z'!soCT!so=!~Z%!sg=!~Z1U!sQ3!~Z15CQ7U!t%$UQ5B!x8'U!#Wa'!s=$!~Z<!#~s%7l!#471!~Z3UQ7!#~q/2?VS7mQ5B!#W\&2A!#>;-m!~Z&B!#>;C!%B-,7n!~Z&o!ti$Z!ti&p!~Z'n!~Z3o!~Z,p!~Z>n!~Z-n!~Z&qQ7l!~Z,o!~Z[Q2[fJ!~]KI!~]/rO2S7s!~]&^!~]CrQ!#36$tO2S7u!~]:I!~]&vO2S7w!~]&b!sq3t!}1+xO!#Vd07vQ!#3A$yO2S7zO3S7{Q2P!yi'{!#Xf'!s=$O2S7|!~{D!sh%!t1,y!tL+}O3S7~!~W3G!%5P/80O3S81!~]382!|{3!$YM8!u5'f0Q!ty%Q7o!tz0!so4!#>9:!u~'7z!~]'!soB7i!so=!~]%!sg=!~]1j!sQ3!#>94j!t%$j!#<r$D6S83!wl$jQ!%\,$!s1$3u!~b<q!|w%84!#4?1Q3Vg02E!~d-jQ7q!~d0FAS85Q1GQ1PQ3ug02Ga!~d,85!~d&IA!~d128!tF$o!tF&!#3?$>Q27!~?228!~?+86!~?=27!~?,27!$<4$84!~<+28!~<^Q2[fK!~?KJ!~?-87O2S8!$yv%!~G%!~?>87Q!~p$8!$So<!$rU$S8:O2S8!$So%!~D%!sn/!$So98:Q!~u$8!$So48!$So+S8=Q2<Q!yU%8=Q!%Q_$!s1%]O2S8>!~NA!se%!~,/H!#=^0S8?!~&4!#Uq5J!%23$8!#Uq8!ts'f0Q!t_%!sy2Q!sy42m!so@Q1@fK!%8^'!svF!uX$fGO2S8B!tqC2m!syAg02Ja!sk$=Q2[Q7~!#BV$8CQ8CQ80Q83Q8B!sl$S8D!|7$<Q1=!%4&%8C!|n$K>Q1<Q8DQ80g02KZfGQ1!$4P$!%:86Q!%:++Q!%:#9!%8L,!%:29!%9PI!%^]+S8E!%9=<!v%$7!s^$fQ1QQ!%8g'!#8U%F!%8j1IfC!%8j&!s+$8!u]Y8E!u]+!tlI1QQ!%:q'!$CR$!ti3Q1zfA!tj'O4O4O8Q1?Q1=Q81!xN+Q8DO3!#4N%=Q8!sE$!yZ%29!#4QXL!#4QJK!#4Q-!%$K'8!%$~B8GQ!#5#$H!#4N;!#U^$S8I!#4'&8!$U228H!#4K9IQ!#5+$!%${48!%${<I!#JA?!|m-L\Q1}Q8@O2Q!~S0!}{$HO2!}Y&f0O6!#9S%8AfD!$B7$7~Q2]O2Q5sfJ!$AQ57}!$@d5<Q7z!$Ah77x!sT9b!s=6WQ7w!s=6!w>$4S8K!t,7u!$BA8mO4S8L!s@'!$Ch67^!t~9sO4Q!$Bm&!s$3S8M!t+%!$C$3m!wW$6!v_,:O2g02M_S8NfJQ8MQ2:Q3VO4O6Q86!w=,O7Q68Q7gQ2r!sW$NlS8O!#P9'!st%hQ2P!wU%I!vh7g!u>9c!w>9N!w>9!wU,!w,9`!sF,!vtAJ!t\9^!vt<S8P!xQ%!vr4r!#5^$Q!vu+h!#H[$!v#$8P!us%!s\37g!wP+7p!w-4NQ79O2Q8O!#`3&!t$&R!t$+H!u47Q!vj99!vj9N!vjBL!vjK5!vj9J!vj:S8R!te%!v249!z\0R!#X?$!uc$8R!u%%!sY4N!ve,[!ve47!wc$!ve$6!zh/<!zh+G!vN66t!vN99!vNB7!vNJ6n!vN95!vN8S8S!z6,!y{-<!#gL$!u:$8S!tO%!v<47!v<,G!v<1dQ6z!#|t$8Tg02Ol!$4}&8UO6Q7AfA!t6%6u!vJ+F!v36!vJ-!v386p!v3KX!v38!vJ%!v32S8V!v176u!#w;$8NfFQ8VQ5M!#4x&72!us08TQ!u\$6y!u\+]!u\+E!uE@Z!uEKC!uE9X!uE4S8W!uC8]!~I%8NfEQ8WQ2<!uC'6k!x81NQ2AQ4!$7,&g02PlQ2@!s8'!$7G&!#O,&H!s?3!y8$!%TN$Q6H!$<&$5sfD!u47G!utJ5~!ut9C!ut2!#AG$!#6O3A!#6O$X!v&$6U!~535~Q5_!~5%!$Rh%!u4&0!x3+C!tuI_!tu8!u4%!tu+S8Y!sS%!tv35_!#4]-60!}G+CQ8Y!so%!sY4~!sY+6@!uN05h!s504MQ5gO1g02R2S8Z!s3$O6Q5]!sL1wQ5@!#D^%[g02S2f>!%,V&]!#HB3!&-o%!#HG'!%]QC!%\l&2F!%\l'!#HU:Q1UQ1S!sP$f!s?%!#Is$4O3S8\O6Q5Tf;!$^N%7!}]+@!wD76!wD&!}v-5H!}v1[Q!sz%>!sz'4k!|<+?Q5y!|<-51!vv34tO1Q8Z!s-$O6Q4!w?44`!sG&`!sG%!z?14C!#Ec,4!#Ep,O7O7Q37Q!%ka-3=Q35O3S8]Q1QQ!%k4$!%js-3BQ2{O3S8^!s:-CQ31O3S8_!sT$!%ib,3FQ2vO3S8`Q3KO2S8aO2S8bO2S8cO2S8dO2S8eO2S8fO2!#Rm%3hQ1!#Z0%f0Q2;!#HJ&S8g!sH';Q8g!#Qs%3;O2Q!%`>%3:Q8Nf:!wi4<Q3!#>/6PQ31!s=6<Q2!~k92{!sT9y!s=6WQ2vO!#9^?2!#9^J2j!t\9gO!#Gu<O3S8h!#G?,37Q8]Q8f!v_'5!w%/!#Lu-8!#d_0i!#WQ'!w4&5O2Q3=Q5sf:Q8h!vy%!#39235!#39'37Q3?Q8e!#Y0&A!tF/2A!t+22AO2Q3>!t+,!#6j&!#6W%37Q3AQ8d!st'E!st0E!st3EO2Q3@!st,CQ2E!#7`3E!tz/8^Q8c!t+'{!vB5!%r`$49Q2fO2S8j!#hL&8k!tJ3{O2Q3B!tJ,GQ2{!tJ4{!tJ0_Q8b!wf'1!tJ<>Q2uO2S8l!tJ+m!wj31O2Q3C!tJ,PQ31!wj41!wj0EQ8a!un'U!vt0U!uP3UO2Q3D!t+,TQ2U!uP4U!uP0`Q3K!t+'v!t+/4?!t+3vO2Q3F!t+,WQ2v!t+4v!u20IQ3J!vV'H!u20Y!v83HO2Q3G!#3'$8hQ2X!|-&g02T4Q3Jg02TOS8ng02UQS8of;!#Y-P;!#Y->!%`g$PQ2g!#Xl>8j!#Xa2!%`2$!um$!sN$8k!#Wd-8l!#Yl'!sn$<Q8iO3S8pO!%lt%Q8nQ8o!%xy$3Q2Zf;Q8p!%p,&g02V^!%y=%g02WiS8q!sT&2!~;&!s7+0!y`&!s7'!&$?$2~!s7,z!{N&!s7+w!#5v$!s7,s!x@&!s7+q!#Dx%!s7+n!#5r$!s7,l!#Un%!s7+!&'i%!s7,!{I$2j!s7,b!#5v$!s7,!&,Y%!s7,!&,u%!s7'f:!x#%g02Xo!s8$!v,$Z6S8rQ2]Q8oQ1xO3S8sO7Q8rQ2?!s9'!s6&C!s62G!sY,t!s9&P!s9,u!s9&T!s\/!t%$!sS$!sE'W!s{2<!sh,v!sS+v!sX+vO7O4!s$5Q3LeO4O4i2=2HMpB212=i2>2H!%r>$>i2?3Ha!#bt$?i2@3Ha!%rc$@i2A3R1!s@%Ai2B3R1!s@%Bi2C3R10!s3$C!s+$;i2D2!sl&Di2E2!sk&Ei2F4regs!s4$Fo").
Qed.

  Section ARGS.
    Variables (av1 av2 n : Z).
    Hypothesis Ha1 : 0 <= av1 < two64.
    Hypothesis Ha2 : 0 <= av2 < two64.
    Hypothesis Hn : 0 <= n < 9223372036854775808.

    (**         ->        : MOD63(len2), rem * sum1 % BASE, the two sums *)
    Lemma adlc_B : forall regs,
      getr regs 12 = Z_to_bv 64 n -> getr regs 10 = Z_to_bv 64 (q0 n) -> getr regs 14 = Z_to_bv 64 65536 ->
      getr regs 15 = Z_to_bv 64 268496896 -> getr regs 16 = Z_to_bv 64 (hi1 av1 + hi2 av2 + 65535) ->
      getr regs 17 = Z_to_bv 64 (lo1 av1 + lo2 av2 + 65535) -> getr regs 5 = Z_to_bv 64 18446744073709486080 ->
      getr regs 6 = Z_to_bv 64 (lo1 av1) ->
      exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_combine + 0x40)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_combine + 0x98)) : word) m rom)
        /\ getr r 10 = Z_to_bv 64 65520
        /\ getr r 13 = Z_to_bv 64 (S1 av1 av2)
        /\ getr r 11 = Z_to_bv 64 (S2 av1 av2 n)
        /\ getr r 12 = Z_to_bv 64 NEGB
        /\ getr r 1 = getr regs 1
        /\ keeps_cs regs r.
    Proof.
      intros regs R12 R10 R14 R15 R16 R17 R5 R6.
      pose proof (q0_le n Hn) as Hq0. pose proof (tq_range n Hn) as Htq. pose proof (qq_range n Hn) as Hqq.
      pose proof (prA_range av1 n Hn) as HprA. pose proof (q2_range av1 n Hn) as Hq2.
      pose proof (pr_range av1 n Hn) as Hpr. pose proof (s2m_range av1 n Hn) as Hs2m.
      pose proof (lo1_range av1) as Hl1. pose proof (lo2_range av2) as Hl2.
      pose proof (hi1_range av1) as Hh1. pose proof (hi2_range av2) as Hh2. pose proof (rem_range n Hn) as Hrem.
      eexists. split.
      - stepz F_adler32_combine_x40 D_adler32_combine_x40.
        stepi F_adler32_combine_x44 D_adler32_combine_x44; znorm. zval (Z.shiftr (n - q0 n) 1) ltac:(apply zv_srli; lia).
        stepz F_adler32_combine_x48 D_adler32_combine_x48. change (Z.shiftr (n - q0 n) 1 + q0 n) with (tq n).
        stepz F_adler32_combine_x4c D_adler32_combine_x4c. stepz F_adler32_combine_x50 D_adler32_combine_x50. stepz F_adler32_combine_x54 D_adler32_combine_x54. stepz F_adler32_combine_x58 D_adler32_combine_x58.
        stepz F_adler32_combine_x5c D_adler32_combine_x5c.
        stepi F_adler32_combine_x60 D_adler32_combine_x60; znorm. zval (Z.shiftr (tq n) 15) ltac:(apply zv_srli; lia).
        change (Z.shiftr (tq n) 15) with (qq n).
        stepz F_adler32_combine_x64 D_adler32_combine_x64. stepz F_adler32_combine_x68 D_adler32_combine_x68. change (n - qq n * 65521) with (rem n).
        stepz F_adler32_combine_x6c D_adler32_combine_x6c. change (rem n * lo1 av1) with (pr av1 n).
        stepz F_adler32_combine_x70 D_adler32_combine_x70. stepz F_adler32_combine_x74 D_adler32_combine_x74.
        stepi F_adler32_combine_x78 D_adler32_combine_x78; znorm. zval (Z.shiftr (pr av1 n * 2147975281) 47) ltac:(apply zv_srli; lia).
        change (Z.shiftr (pr av1 n * 2147975281) 47) with (q2 av1 n).
        stepz F_adler32_combine_x7c D_adler32_combine_x7c. stepz F_adler32_combine_x80 D_adler32_combine_x80.
        change (pr av1 n - q2 av1 n * 65521) with (s2m av1 n).
        zval (s2m av1 n) ltac:(rewrite (mod_small_32 (s2m av1 n)), sx32_small by lia; reflexivity).
        stepz F_adler32_combine_x84 D_adler32_combine_x84. stepz F_adler32_combine_x88 D_adler32_combine_x88.
        zval (s2m av1 n) ltac:(rewrite (mod_small_32 (s2m av1 n)) by lia; reflexivity).
        stepz F_adler32_combine_x8c D_adler32_combine_x8c. stepz F_adler32_combine_x90 D_adler32_combine_x90. stepz F_adler32_combine_x94 D_adler32_combine_x94.
        apply mst_refl.
      - unfold S1, S2, NEGB. post.
    Qed.

    (**         ->        : the first conditional subtract of sum1 (a real branch) *)
    Lemma adlc_C : forall regs (S1v : Z),
      getr regs 10 = Z_to_bv 64 65520 -> getr regs 13 = Z_to_bv 64 S1v -> getr regs 12 = Z_to_bv 64 NEGB ->
      65520 <= S1v < two32 ->
      exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_combine + 0x98)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_combine + 0xb4)) : word) m rom)
        /\ getr r 13 = Z_to_bv 64 (if 65520 <? S1v then S1v - 65521 else S1v)
        /\ getr r 10 = Z_to_bv 64 65520 /\ getr r 12 = Z_to_bv 64 NEGB
        /\ getr r 11 = getr regs 11 /\ getr r 1 = getr regs 1
        /\ keeps_cs regs r.
    Proof.
      intros regs S1v R10 R13 R12 HS1.
      destruct (Z.ltb_spec 65520 S1v).
      - eexists. split; [|split].
        + stepb_tk F_adler32_combine_x98 D_adler32_combine_x98 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
          stepz F_adler32_combine_xb0 D_adler32_combine_xb0.
          apply mst_refl.
        + gres. unfold NEGB. apply zv_add_wrap. reflexivity.
        + post.
      - eexists. split; [|split].
        + stepb_ft F_adler32_combine_x98 D_adler32_combine_x98 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
          stepz F_adler32_combine_x9c D_adler32_combine_x9c. stepz F_adler32_combine_xa0 D_adler32_combine_xa0.
          apply mst_refl.
        + gres. f_equal. lia.
        + post.
    Qed.

    (**         -> ret: the remaining conditional subtracts (branch-free) and the recombination *)
    Lemma adlc_D : forall regs (C1 S2v : Z),
      getr regs 1 = retw ->
      getr regs 10 = Z_to_bv 64 65520 -> getr regs 13 = Z_to_bv 64 C1 -> getr regs 11 = Z_to_bv 64 S2v ->
      getr regs 12 = Z_to_bv 64 NEGB ->
      0 <= C1 < two32 -> 0 <= S2v < two32 ->
      exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_combine + 0xb4)) : word) m rom) (mkst r retw m rom)
        /\ getr r 10 = Z_to_bv 64
             (Z.lor ((let c2 := if 131041 <? S2v then S2v - 131042 else S2v in
                      if 65520 <? c2 then c2 - 65521 else c2) * 2 ^ 16)
                    (if 65520 <? C1 then C1 - 65521 else C1))
        /\ keeps_cs regs r.
    Proof.
      intros regs C1 S2v R1 R10 R13 R11 R12 HC1 HS2.
      remember (if 65520 <? C1 then C1 - 65521 else C1) as F1 eqn:HF1d.
      remember (if 131041 <? S2v then S2v - 131042 else S2v) as C2 eqn:HC2d.
      cbv zeta.
      remember (if 65520 <? C2 then C2 - 65521 else C2) as F2 eqn:HF2d.
      assert (HC2 : 0 <= C2 < two32) by (rewrite HC2d; destruct (Z.ltb_spec 131041 S2v); lia).
      eexists. split; [|split].
      - stepi F_adler32_combine_xb4 D_adler32_combine_xb4; znorm. zval (if 65520 <? C1 then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_adler32_combine_xb8 D_adler32_combine_xb8. stepz F_adler32_combine_xbc D_adler32_combine_xbc. stepz F_adler32_combine_xc0 D_adler32_combine_xc0.
        stepz F_adler32_combine_xc4 D_adler32_combine_xc4. zval F1 ltac:(rewrite HF1d; apply csel_lemma; reflexivity).
        stepz F_adler32_combine_xc8 D_adler32_combine_xc8. stepz F_adler32_combine_xcc D_adler32_combine_xcc. stepz F_adler32_combine_xd0 D_adler32_combine_xd0.
        stepi F_adler32_combine_xd4 D_adler32_combine_xd4; znorm. zval (if 131041 <? S2v then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_adler32_combine_xd8 D_adler32_combine_xd8. stepz F_adler32_combine_xdc D_adler32_combine_xdc. stepz F_adler32_combine_xe0 D_adler32_combine_xe0.
        stepz F_adler32_combine_xe4 D_adler32_combine_xe4. zval C2 ltac:(rewrite HC2d; apply csel_lemma; reflexivity).
        stepi F_adler32_combine_xe8 D_adler32_combine_xe8; znorm. zval (if 65520 <? C2 then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_adler32_combine_xec D_adler32_combine_xec. stepz F_adler32_combine_xf0 D_adler32_combine_xf0. stepz F_adler32_combine_xf4 D_adler32_combine_xf4. stepz F_adler32_combine_xf8 D_adler32_combine_xf8.
        stepz F_adler32_combine_xfc D_adler32_combine_xfc.
        zval (F2 * 2 ^ 16) ltac:(rewrite (csel_lemma _ _ _ (65521 * 2 ^ 16)) by reflexivity;
                                 rewrite HF2d; destruct (65520 <? C2); f_equal; lia).
        stepz F_adler32_combine_x100 D_adler32_combine_x100.
        stepret F_adler32_combine_x104 D_adler32_combine_x104 retw ltac:(rwR; reflexivity).
        apply mst_refl.
      - gres. reflexivity.
      - solve_cs.
    Qed.

    (** the whole function *)
    Theorem adlc_run : forall regs,
      getr regs 1 = retw ->
      getr regs 10 = Z_to_bv 64 av1 -> getr regs 11 = Z_to_bv 64 av2 -> getr regs 12 = Z_to_bv 64 n ->
      exists r, msteps USEGS (mkst regs ((waddr! AddrU.f_adler32_combine) : word) m rom) (mkst r retw m rom)
        /\ getr r 10 = Z_to_bv 64 (adler32_combine_model av1 av2 n)
        /\ keeps_cs regs r.
    Proof.
      intros regs R1 R10 R11 R12.
      pose proof (lo1_range av1) as Hl1. pose proof (lo2_range av2) as Hl2.
      pose proof (hi1_range av1) as Hh1. pose proof (hi2_range av2) as Hh2.
      pose proof (rem_range n Hn) as Hrem. pose proof (s2m_range av1 n Hn) as Hs2m.
      destruct (adlc_A regs av1 av2 n R10 R11 R12 Ha1 Ha2 Hn) as (r1 & M1 & A12 & A10 & A14 & A15 & A16 & A17 & A5 & A6 & A1 & K1).
      destruct (adlc_B r1 A12 A10 A14 A15 A16 A17 A5 A6) as (r2 & M2 & B10 & B13 & B11 & B12 & B1 & K2).
      destruct (adlc_C r2 (S1 av1 av2) B10 B13 B12 ltac:(unfold S1; lia)) as (r3 & M3 & C13 & C10 & C12 & C11 & C1 & K3).
      rewrite B11 in C11.
      assert (HC1 : 0 <= (if 65520 <? S1 av1 av2 then S1 av1 av2 - 65521 else S1 av1 av2) < two32).
      { unfold S1. destruct (Z.ltb_spec 65520 (lo1 av1 + lo2 av2 + 65535 - 15)); lia. }
      rewrite A1, R1 in B1. rewrite B1 in C1.
      destruct (adlc_D r3 _ (S2 av1 av2 n) C1 C10 C13 C11 C12 HC1 ltac:(unfold S2; lia)) as (r4 & M4 & V4 & K4).
      exists r4. split; [|split].
      - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
        eapply msteps_trans; [exact M3 | exact M4].
      - rewrite V4. rewrite <- (adlc_val_model av1 av2 n Ha1 Hn) by lia. reflexivity.
      - eapply keeps_cs_trans; [exact K1|]. eapply keeps_cs_trans; [exact K2|].
        eapply keeps_cs_trans; [exact K3 | exact K4].
    Qed.
  End ARGS.
End ADLC.

Theorem u0_adler32_combine : U0_adler32_combine_stmt.
Proof.
  intros regs m rom retw a1 a2 len2 R1 Hret R10 R11 R12 Ha1 Ha2 Hn Himg.
  exact (adlc_run m rom retw Hret Himg a1 a2 len2 Ha1 Ha2 Hn regs R1 R10 R11 R12).
Qed.
End FXG.
