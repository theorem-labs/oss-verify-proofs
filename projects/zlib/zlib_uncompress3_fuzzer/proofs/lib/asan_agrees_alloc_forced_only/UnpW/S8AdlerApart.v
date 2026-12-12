(* reloc-zl14c 4f7a5fba6d5d3989f69c29c1295787fb *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress3_fuzzer_repro.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.StepTac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.WalkTac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.RefMemcpyLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.AgentLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.SumWalkTac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.FuzzLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.FuzzZ OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.FuzzCk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.FuzzMem OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.S8AdlerBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.S8Adler_code OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.S8AdlerIface OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.FuzzAdlerLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.S8AdlerA OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.S8AdlerB OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.S8Adler.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S8AdlerApart () := KReplay.lz_vm "##n?C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only8PropExec4getrK!tkD!v$>1Z!uy/!u1-4True01C!t'@4BvWf!sIA7Z_to_bvC56Stdlib6ZArith6BinInt1Z6eq_dec!v^26Specif7sumbool!v~/!u960C!u973not!w]:x!ww49Datatypes6option!xA:3and00I!xBt6CatSim6msteps00C:!t0s5WorldWSrcO_!sk$!sp:_repro1M?loaded_segments!{-~4mkstC9!t-s3cks7CkModel?adler32_z_model!uDu7FuzzMem8bytes_at!{Y=to_nat!tQu<RefMemcpyLib8keeps_c!x#v5Frame9frame_modK!|Z;4list02!|z<4prod00K!sFA1!vh<3sub!tKB1!~z88eq_ind_r!t%<2le!#65?!tc=2l!xi=3add!#4B8or!#4B=!uA%!#9A~3rdn!vh<3nat!#8v3!sE21K!#6OB1!~@u4UnpW8S8AdlerA6a1_runI4!wC&9micromega:ZM!s1';!wX%!tM$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!y2=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!#@]72eq01!va=!#?J$K!sFA1!tZA=!tZ0C!yQ<4find!#9u|7byte_at!u}:x!}_4!#@f,1!#8yz>!#8y'_refl!~gz7!~g&2M1!t0~dler6M1_img!t4z;!t4&Base6img_ok!uF~dler;M1_readable!#EPt!t9$<!#7L&part3FXG>M1_!#Aa%part!#70?2!#6jE8!sJF5!#51D2!#51H5!#;5C2!~a6;ZifyClasses;rew_iff_re!#M4=of_n!#Dy=3max!t6B5mkrel!#A<8!tM%fl!siB6mkapp!uGC3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#?S?0!t6?@!vR%_!#H4$_eq!v\<8max_specK!#8$?!#>q/!y6E5Psatz06!sOK2!tLN1!|5@3!{iF6!sJF3!{jI1!sqF7!}$E3!#G775False!xX8!yD/8or_morph!t6E4C;!#50~!#50+5RUN_A9pro_run_a!#R8~el4lo16!t1~del4hi16!#@AyLib6lkeeps!#;&~ler4LPRO!#KI~lerB8body_run!t7~!t7$2KP!#7y77and_ind!sC86or_i!#GH:or!#F`,5Lists4List2In!sW<2!wz~!wz%EPI!}m~!}m6;epi_short_a!tH~!tH6:epi_long_aC!#b>z<!#b>$_trans!#\o~Lib<callee_save!zN:!#Y|$!y[~dler8M1_frame".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition S8_adler32_apart_stmt : Prop :=
  forall regs m rom (retw : word) (usp a adr v len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 v ->
    0 <= v < 2 ^ 64 -> v mod 2 ^ 32 = len ->
    0 <= a < 2 ^ 64 -> 1 <= adr -> adr + len < 2 ^ 64 -> 32 <= usp < 2 ^ 64 ->
    store_ok RSEGS m (Z_to_bv 64 (usp - 32)) 32 = true ->
    (1 <= len -> adr + len <= usp - 32 \/ usp <= adr) ->
    img_ok m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps RSEGS (mkst regs (0x176a4 : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at RSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 32), 32%Z)].

(* [comment removed for export] *)
Lemma M1_bytes_apart : forall m usp s0v s1v s2v adr n, 32 <= usp < two64 -> 0 <= adr ->
  adr + Z.of_nat n <= two64 -> (adr + Z.of_nat n <= usp - 32 \/ usp <= adr) ->
  bytes_at RSEGS (M1 m usp s0v s1v s2v) adr n = bytes_at RSEGS m adr n.
Proof.
  intros m usp s0v s1v s2v adr n Husp Ha Hn Hd. unfold M1. pose proof two64_pow as TW.
  rewrite !bytes_at_wbytes; rewrite ?lenW8', ?u64_lit by lia; try (change (Z.of_nat 8) with 8); try lia.
  reflexivity.
Qed.

Section RUN_A.
  Variables (m rom : word -> option byte) (retw : word) (usp a adr len : Z).
  Hypothesis Hret : ret_ok retw.
  Hypothesis Ha : 0 <= a < two64.
  Hypothesis Hadr : 1 <= adr.
  Hypothesis Hlen : 0 <= len.
  Hypothesis Hnw : adr + len < two64.
  Hypothesis Husp : 32 <= usp < two64.
  Hypothesis Hstk : store_ok RSEGS m (Z_to_bv 64 (usp - 32)) 32 = true.
  Hypothesis Hbelow : 1 <= len -> adr + len <= usp - 32 \/ usp <= adr.
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b].

  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps ].
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].

  (* [comment removed for export] *)
  Ltac sd_z F D az oktac :=
    chain_step;
    [ reflexivity
    | eapply step_sd_at with (a := Z_to_bv 64 az);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi; zbv
      | gres; rwR; reflexivity
      | oktac ]
    | step_simpl ].

  (* [comment removed for export] *)
  Ltac ld_z F D vv az R :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := vv);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with az by lia end; exact R
      | apply bytes_le_to_Z_8 ]
    | step_simpl; gres ].

  (* [comment removed for export] *)
  Lemma pro_run_a : forall regs,
    getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len -> len <> 1 ->
    exists r, msteps RSEGS (mkst regs (0x172e0 : word) m rom)
                           (mkst r (0x17358 : word) (M1 m usp (getr regs 8) (getr regs 9) (getr regs 18)) rom)
      /\ getr r 2 = Z_to_bv 64 (usp - 32) /\ getr r 11 = Z_to_bv 64 adr /\ getr r 12 = Z_to_bv 64 len
      /\ getr r 14 = Z_to_bv 64 (lo16 a) /\ getr r 13 = Z_to_bv 64 (hi16 a)
      /\ lkeeps LPRO regs r.
  Proof.
    intros regs R2 R10 R11 R12 H1.
    eexists. split.
    - stepz F_17194 D_17194. rewrite (hi16_machine a) by lia.
      stepz F_17198 D_17198.
      stepz F_1719c D_1719c.
      stepi F_171a0 D_171a0; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_tk F_171a4 D_171a4 ltac:(condZ).
      stepb_ft F_171f8 D_171f8 ltac:(condZ).
      stepz F_171fc D_171fc.
      sd_z F_17200 D_17200 (usp - 8) ltac:(apply (stk_slot m usp Husp Hstk); [apply mem_grows_refl | lia | lia]).
      sd_z F_17204 D_17204 (usp - 16) ltac:(apply (stk_slot m usp Husp Hstk); [apply grows_w, mem_grows_refl | lia | lia]).
      sd_z F_17208 D_17208 (usp - 24) ltac:(apply (stk_slot m usp Husp Hstk); [apply grows_w, grows_w, mem_grows_refl | lia | lia]).
      apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Lemma epi_short_a : forall regs s0v s1v s2v,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 (usp - 32) ->
    exists r, msteps RSEGS (mkst regs (0x173d0 : word) (M1 m usp s0v s1v s2v) rom)
                           (mkst r retw (M1 m usp s0v s1v s2v) rom)
      /\ getr r 2 = Z_to_bv 64 usp /\ getr r 8 = s0v /\ getr r 9 = s1v /\ getr r 18 = s2v
      /\ lkeeps LEPI regs r.
  Proof.
    intros regs s0v s1v s2v R1 R2.
    pose proof (M1_rd_s0 m usp s0v s1v s2v Husp) as E0.
    pose proof (M1_rd_s1 m usp s0v s1v s2v Husp) as E1.
    pose proof (M1_rd_s2 m usp s0v s1v s2v Husp) as E2.
    eexists. split.
    - ld_z F_17284 D_17284 s0v (usp - 8) E0.
      ld_z F_17288 D_17288 s1v (usp - 16) E1.
      ld_z F_1728c D_1728c s2v (usp - 24) E2.
      stepz F_17290 D_17290.
      stepret F_17294 D_17294 retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - post.
  Qed.

  Lemma epi_long_a : forall regs s0v s1v s2v,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 (usp - 32) ->
    exists r, msteps RSEGS (mkst regs (0x17690 : word) (M1 m usp s0v s1v s2v) rom)
                           (mkst r retw (M1 m usp s0v s1v s2v) rom)
      /\ getr r 2 = Z_to_bv 64 usp /\ getr r 8 = s0v /\ getr r 9 = s1v /\ getr r 18 = s2v
      /\ lkeeps LEPI regs r.
  Proof.
    intros regs s0v s1v s2v R1 R2.
    pose proof (M1_rd_s0 m usp s0v s1v s2v Husp) as E0.
    pose proof (M1_rd_s1 m usp s0v s1v s2v Husp) as E1.
    pose proof (M1_rd_s2 m usp s0v s1v s2v Husp) as E2.
    eexists. split.
    - ld_z F_17544 D_17544 s0v (usp - 8) E0.
      ld_z F_17548 D_17548 s1v (usp - 16) E1.
      ld_z F_1754c D_1754c s2v (usp - 24) E2.
      stepz F_17550 D_17550.
      stepret F_17554 D_17554 retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Theorem adler32_z_run_a : forall regs,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    exists r m',
      msteps RSEGS (mkst regs (0x172e0 : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at RSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 32), 32%Z)].
  Proof.
    ltac2:(KReplay.run1z (kr_t_S8AdlerApart ()) [] "#,msp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g005FS1AQ!t8$5iS1B!s{$g006GS1Cg006cS1DQ15Q!sA&O2dO3S1EO2p,4retwO3Q!s|$Q1@f1Q!sr$!sR$!tm,FQ1CQ!sk&F!sf&GO2g007FS1HQ1<p,3uspO2S1I!su/2!su1!v1$JO1S1K!sx-K!sx&LO2Q!ss&1aO2!sn/3!sn-1!sn&MO1S1N!sn-N!sn&O!sn,3adrO2S1P!ss/4!tc12!sy$!u`&QO1S1RO1S1S!t$-S!t$&T!t$-lenO2S1UO3g007lS1V!s;%!w,,g008LS1WQ1?g008lS1X!sI23S1Yg009JS1ZQ1YO1S1[O2Q1WQ1YQ1[g009cS1\Q1>!s%$\!xi%:=S1]Q!yi&8!u-%^O1pB1000S1_Q1_g00:_S1`g00;:S1ag00<\S1bg00>nS1cp,2fxf9!v#$<!v#-2!v0-!s%%2!s+'!s/%!w;$dO1S1e!tG%fO1!s$5S1gQ1CO3S1hp,1mp,3romO5Q!tG'1!z8&f0!sA'S1iO3Q1`!zH6K!sq&jO2S1k!wF%g00@NS1lp,!uR$B<S1mQ1b!t;&adrg00C_S1n!wo&1O4S1oO2O2S1pO3S1qQ!v;$D?S1rf9f!wt%EgS1sp,1m!|f$GIS1tg00Gi!t`$XO2S1ug00HI!s6%!tX+HiS1v!{g%!vi$!}t$wO2S1xO2S1yQ1wO4g00IFS1zQ1u!xg%{O3S1|O2O2O2i202m'pB0120O2i211r!s3$1O2f0Q!y:$IfS1}!tD$!yR%Q1Xg00JDS1~g00J`S20f0O2S21g00K>S22g00KZS23!v/%f1O2!xW7!s%~!s%g;!yu7!s$~!s$&S24O2S25Q1~!w7'f2!y:$L7S26Q1~Q!vw+3O2Q1xO2Q1~!xs%!#3}'27O2!}L&28!x&$`Q21Q22f0f4O2O2!~1$^!s%$?Q1]g00LQS29Q1^O1S2:O1S2;g00M1S2<!{E&!z4%!tL,!yV$S2=g00NPS2>g00NoS2?O1!z2$ONQ2:Q1tQ1^f0Q1z!t%$O3O2S2@O3i221b!z$$!sk$A!t{%i231ipB1123S2B!}H,=!}H'S!}H%2CO2S2D!t`%f!vO$EO3Q!#4^/_!s%$`Q1aQ1b!~^+@Q!~w1S2FQ1iO3S2G!~b-!~J&Q!~E%Q!~@2Q1nf7!~7$2H!|T$!#3E$rf@!{Q%|O2S2IO2O2!|f'!|a'i243R12!uX$4i253Hrd!s3$5i266Hbelow!s6$6i273Hn!s3%7i284Hlen!s4$8i293!s3$0129!x~$0!#8H+Q22!wh+!s<,S2JQ24!y?$!}|,!sC,KQ!yo&J!ye%!yT,!yQ1!sZ,O2Q!wz'!wu%!wr,<Q!wd%L!vb'!sZ+3g00P0!wN$!wI,!ty1f1f=!#7H%p,1ap,4Hretf<f:f9f0p,2HaQ1zg00QWS2MO1Q29Q2MO1g00RCS2NQ1X!s3%aS2O!s3'S?S2Pg00ScS2Q!s;'TNS2Rg00TmS2SQ2Sg00UMS2Tg00UmS2U!#5<$VXS2V!#5R,O2S2Wg00W;S2XQ2W!{P$WbS2YO7g00XBQ!t0&Q2TO2S2Zg00Xdf0f2g00YVS2[g00Z0S2\g00ZPS2]O2Q1?Q!s6$[0f0f!vy$]O3dg00[\Q1XQ20f1O3O4S2^i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<Q2Kf0i2=7__arith!s<$=O@!|7-!|-3>!#=/&g!#?k&<Q1gO2dO3Q1=eS2_!#<E70!w{,!|i-`!#<G10Q!#BH+!|j+t!w0%\;!|r0O3Q1z!vh$O3!#3n$aO3Q1rf>f0!#:X$!|b'!uC>?!~K2Q!t`7jO2Q2aO3S2bQ1rf?!t-1!#3ZFA!#3Z3cQ!#?;1!#3WC!yw+1O4!uf%dO3S2e!#3`%A!#3`'!#3]6f0!uu02c!u_+!uJ%A!uJ'!u25BQ!#A_A!sC/!uI2!wY'Bf1!#9I'!vIBE!t=4!vF&!u`+E!u`D!sw0D!wB4f!sB+3!u9C@f4!xn$S2g!uC+E!#;f&!sL-5!sL&h!sL+Ff5!ugII!ugDI!ugD!tU'7!zk,!s_%8O2g00]]S2i!tWDL!tW7S2j!tZ0L!#:_,k!t]5f9Q2i!t/;K!y`;:!#HA3!wK2:!uN&d!s>&rfKf:!v24p,1mg00^7S2l!tI2J!tI;9!xpE9!xJ&m!tN$S2n!tQ&Jf9O2S2oQ!#Hf$p,1mQ1{O3S2pO2S2qO2f5Q2lQ2nQ2qQ1}Q1=Q2a!s{$?Q1=f0!sv$!#@p$Q2[!s?$!~a?2>Q!#Aq$!}`&2mf1O6!t0$oQ2pf0g00^R!tU'2O4!s$'i2>1K!t6$>i2?1V!s1$?f1f0O2n210100001012!s/$00i2@1H!sK$@i2A1M!s1$A!sV+1!sV3!sQ%!xo&!sL$i2B1xn20!sQ-12B!t%$C1epB212C!sV$4!s+$5!s+$6!s+$7!s+$8!#M2$f0p,!#@f$,3Hnwp,!#A8&,3Hrdf3O;i2D2H1!sZ$Df0O1!#QP$`9S2r!vY&uspQ1@f8!#S_,8O1S2s!#SJ+2s!#SJ$2tO2!sR31Q17O1S2uO1S2v!sZ-v!sZ&w!sZ52Q2u!#Hx$x!sW-x!sW&yO2O5!#Rf$a[!ts19Q2tO2S2z!s3&wO2S2{!s3&yO2S2|p,4Huspp,4Hstkp,4HimgO8g00cAQ!uk02zQ2{Q2|O5O1g00dk!t:1:Q!ue':Q!u;':!t4$!z-%!wH%!w0%O!#J@1!#Va&O!#JD02;Q2<Q1bQ!wC3=!t:+=!t:+=!t:$O5S2}Q2=!{D,Q2@!{|'!#E:&!#Do&!#Wl&20O!#W/$?Q!#W]'20O3S2~Q1ZQ2~O1S3!sJ&2~Q30!tk$9!#BU$!|e$f4!#<F'!#T4+Q1oO3f0Q2~!}d$XQ20!s+$1Q25Q28Q!#K6-CQ2CO2Q!#Js$Z!tX%f!#]]+3S31O1!#Mm17!vOMH!yd&!zd$O3S3!s`$!s>-v!s>&3!s>2x!s>&4!y{$!vvJ!v;3=!#L41Q2HO3i2E4HrdM!s[$E!s+$D!#Km$!#Kf$!#K\$!#KU$!#KM$!t;$!#KF&!wz$!#KA-20O2S35!#K<3!sO%6Q1~Q35!#K4A20O2O2S36!#K2;B!wn%!#QO%0!#NI$!wv&!#M,-!#W\$Q36!wfIGQ!wX'GQ!wJ'GQ!w<P2[!w<1!#88,1!{5$1O4!#:x%E!#56$!#60e9f6f3O=!sX$Cf0O1Q30g00fV!uU1>!uU$S37!s3&3O2S38!s3&4O2S39!|N4!wa$zQ!#N21hMS3:Q1Xf1O2S3;Q!#N2+hkS3<!#L{+RQ2S!s%$Tg00iOS3=!sB7Q2P!s=9U!x>$!#NG$wO2S3>Q2Xg00j3S3!xZ$1!u:$@O4Q2YO7!snA3@g00jVS3A!sy&2!uj$B!sc&O7S3Cg00k=S3DQ2SO1Q3CO8Q2ZQ2^!#N7$!#N'$!#Mz$i2F4__x!#:C$F!{$&1~Q1wf!{z%f0!t/$O2!s?,!#TV$f1!s?&!yO-Ff0!#Zh&4HuspO2!#Nr$!wE6Q!w6,Q!w19!vmBWQ2XQ!vR,!uc'!wJF!~;%E!sf0!v@=!v8-!#]i+0!~u%20f1!uw6adrp,4Hadr!uw'S3Fg00k_S3G!#^A-g00lJS3H!#88-1S3IO2S3!#XA+!sT/jS3KQ2!#;&'S3LO2S3M!sR$g00mGS3N!tz$!t}%Xf!#A7$B!s4%!#Qb$mlS3OQ1~!#AE$O1i2G1y!sM$G!sS%S3PQ3JQ3Mg00nJ!su'!s%-23!t%0!s18!sJ$!sS$[!tE%o0!tP+oSQ23!tM&4O2i2H1m!s]$Hi2I1!#[b$I!#>$'adr!sk%!#Sb%2Q3IQ3Lg0107S3Qg010\S3R!tm,3HQ3H!te:3R!sr%Q3Hf0O1!#4s%B!#32-3LQ3Q!sI$!sz+n!si0H!sC$KQ!#g`$!s<%g011;!#?}'len!u%+!#?s$<O<OBS3SQ24!s%$!tR$!|O$<g011h!xC0TQ26Q1`Q22!s=0U!#8i%3L!s:&3!}M'!#?b/!sJ&Q20!#V{%3VQ3LQ1Xp-0!s%%Q!x>0tQ2Mg012JS3Wg0136S3!wn%13_S3Y!tw$>!s%4?!zj%ZO1S3[!#f}%2S3\Q!sc$Q!s^%3ZO2!s1&2?O2O3O3g014HS3]O2!~q'O3!#7:+154S3^!sa$!s+%:Q1Xf3O2f2Q!#^^%O4f1!sD04O2S3_f4!sG,O4!#3bAg015RS3`!#327!#8+8g0166S3a!sB7f6O6S3b!#7_A!#89$!#xk%2S3cg016ZS3d!sA'7O2S3e!#7o'Q!#9]V3eQ2XQ3E!#5n'!u#97O6S3f!t4%!#8u&!vH;7AS3g!tXX3d!tX,O6!t8BQ!t3]2W!t3M!vr9!vE:8O6!xCH!zA$hQ3AQ!#<w,!tYC!t#?g017eS3i!t2$@Q3eO3!t+0!t&_Q!#;B%e!#<&O!tZ,cO3S3j!si$!uc+8!s$,!#<7@i2J4__x!#64$Ji2K4__x!#E[$Ki2L4__x!#Dt$Li2M4__p!#@%$Mi2N4__p!s^%Ni2O4__p!s^%O!#5-826Q1`f4!#Lm%1f2!#6,+f2Q20O2f5!#@g$!sG$3Q20O3g018HS3k!#IH&!sA$4!#HX+Q!sA,`f9Q22f6!#AV&22Q23f4f6O2!#=Q+0f!~3$l!#=^$f6f7!sD&!#>s'!s+A12F!s+$J!s+$K!s+$L!s+$!#LZ$N!s+$Of0!#Bz$!$+|'3m!un'!#Q3$3nQ3U!#vd'lenf1!#<<$f2f3f9!#Tg'!#Hf$4HlenO=!#@J$i2P3z13!s3$Pi2Q3H!s3&QO4Q3G!#L}&!#q3$S3oQ27!#M;+M!s<&p!s<$g018eQ!sI$Q!s9$Q!#@<<!#?j&Q3SQ1xQ1x!#;z%1xO2O<Q3OQ27O1O6Q3TQ!#;#0Q!#:|3Q3W!#:5&!#:>1[!#:>+!#:r%2O3O3Q!#:>8!#9m/2O2!#:#+_f3!#9uMQ!#9pOQ!#9PCcQ3dQ3h!#90ah!#901!#8mF!#7[Xh!#8h~!#8h&h!#8hR!#KL\h!#7<3`!u#V!#6_'hO3Q2Xg019MQ!#9Z+1!#>w'qQ3>O3S3r!tE'!s~Aq!#LX/S3sO7O8!#97f!umi!#9@$!uB+!tm%!#9CH!#9;$!#93$!#9'$!#8{$!#8s$!#8bE3!#8b,3!#8b44Q20!#8B-31!#8N,!#Ot+6!#5F'23f4f7O2Q1vf6Q1w!sr%~f6f!#S1,Q3l!sU,5!sd$1vf7!sU-7!tT%!#8ldf0Q!#8H&!#K_$usp!#8H2!#Y{'!#8D$!w#%!#8J$P!#86&O;i2R2Hz!vw$Rf0O1i2S1sn200112S00021112C1112I!s[$S!#`H42!#c]:g01:0!$%\%8f7f4O6!#{]==Q!#}\:!$<D6!$<;11Q1fO1S3t!$4%53u!#~s+3u!#~s+3vQ2}!#q690Q1GO2S3wQ1y!sA5OO2Q!$A9$!s>1TO2Q1U!s>5!$AT-1!$AT,3xO1S3yO1S3z!#k{+3z!tr$O!#ax%g01;hp,1a!#3'${!t,>1Q1QO1S3|O1S3}!sx-}!sx3=K!sx,~!wp$>nS40g01@OS41f=f!#Ps%!s$'!y8$!$$f@>!#uF:!x/'!wO$O3S42!#cb037Q38Q39O5!wT=!uZ%F!sg&3O2S44!wb$S45!sR9N!sR&6!ws&S47!sO2!#e|$UO3S48!sj8!w\$O3S49O2Q3{O3S4:!sO9}!sO&;O2Q3~O3S4<Q40Q41f>!vh9!#}<8!$7U%qQ!$6g8!$&02F!w%-!vs31@f@!#gW'@!#gW'@!#dz$4=!w33!ve%!vB%!v,%!ub%!u?+@!u?3!tW-c!$'#+!tW7A!tW+A!tW+A!tW&>!xd<1Q!xV%?!}:51Q!xE+!s>2!xB+!sV3!x1'!s>3!wx'!u\&Af1!u\/!$&'>2f!$/v+q!s+$rfD!$+VPC!|A;3!ve7C!ve+C!ve+C!ve&@!ve<4!ve&A!ve54!ve:4!ve:4!ve:4!ve4Df4!ve1!sT-5!t_&B!t_55!t_:5!t_:5!t_:5!t_4Ef5!t_,!$/IFH!$/I:!xZ+H!$/IM!uh%C!uh58!uh:8!uh:8!uh:8!uh4Hf8!uh/!sR-9!tB:9!tB:9!tB:9!tB4If9!tB'!#579j!va&!$1?6!vS1;!tt72L!tm5<!tm:<!tm4Lf<!tm,!sy+D!sy5=!sy:=!sy4Mf=!sy%!yjGP!yjDP!yjL?!ws:@!u1:@!u14Pf@!u1'!sN-A!sf:A!sf4QfA!#?:$!uoET!uoDT!uoLC!to:D!to4TfD!#I~'!sL'E!sL4Uf!$M{IX!u;DX!u;LG!tU4XfHO3g01B3!yB&!t5%!$/>-fOfN!#Zi$Q3F!#IN%fIp,1af=f9f5f1fQOA!uA1=!s%$!$:t43vfR!#9l31f0!s<,!uR%26!u'%f!#HT7!#HN-1Q!#HL74D!#HL+4D!#HL'O3!s~H!t/1!$^b$!s$7S4E!t5-E!t5-!xn21!$H{6mQ1b!uo$!#L52!x7$3Q40g01C\S4FfK!#>^+i2T3pc!$\T$T!#GH7!wF<LQ42fS!wF8S!wFB!vn$O3S4G!va4!uz$O3S4HO3O2S4I!up-!$Hy6!t:$!ui<Q4FfL!ud,!u]1!|>G]!|>D]!$IvF!vc<NQ42fU!vc8U!#FZ1!v$DU!v$CN!v$5!ti>OQ42fV!ti42f0!s<,!ti6@f2!$Dc$!tp6V!tpCO!#j$$!tp,!wjGa!wjDa!wjD!uv6QQ42fX!uv44f0!s<,!uv52g!uo7X!uoCQ!#EB+!tX5RQ42fY!tX45f1!s<,!|x21Q!|j-1Q!|\%!tt-h!tt7Y!ttCR!#EW&!w]Ge!w]De!#K/PTQ42f[!u}47f3!s<,!u}24!u}/4!u}4!$Dm$!zk:\!v+CU!#Es&!tA05!tA/5!w@5m!t:7]!t:CV!#Ek$!w>Gi!w>Di!w>C!uC+7!uC/7!v^7<!v^<`!uJCY!#FH$!su0=!su<a!suCZf=O!#A:Gm!v?Dm!#F@M!t~;c!t~C]f@O3!$QU%1@f^!#^B,3O1!#;L%JO2S4K!sI$!wJ$!$`\&!$@j&S4L!si,nQ4JO2Q4LfmQ4KfEQ4Jg01E?S4M!#x?$p,1aO2S4NQ22!ty$24O2S4O!x_'6Q15O1S4PQ4JQ4JO3S4Q!sB&4P!#`203O1!ts+R!sR&S!sR77!sM+T!sM&U!sM74!sM+V!sM&W!sM7Q!sM+X!sM&Y!sM63x!sM+Z!sM&[!sM,32!s:$!s7-3!s7246!s\&\!s:,2C!s:&]!v093xO1S4^!tG+_!sU&`!sU79!sM+a!sM&b!w-:8!w--c!sR&d!u1-4!u12!sc/!$Rk$!sc&e!sc&f!sR72Q1J!sR-g!sR&h!tc:!sR/i!sR&j!s~:M!sR-k!sR&l!sR7d!sM+m!sM&n!sy:R!sy-o!sR&p!ty:!sR/q!sR&r!s~93|!sR-s!sR&t!x\:!sR/u!sR&v!s~:y!sR-w!wv>!sO0x!sO<2Q4^!sO-y!sx>!sO0z!sO%3k!#5,$!s$7S4{!sC?|O2S4}Q4NQ4OQ4MQ3mQ22!$XD&4O2S4~Q4}Q3mQ4~g01E\S5!#6&%fAQ4GO3S51!s6,HO3S52Q4}Q51g01F8S53Q4QQ4|Q2[Q4PQ4JO2S54O3S55i2U2H!$0L$UQ52Q5!$NH$Uf9O6i2V2H!#5g$Vi2W2H!#7Q$W!$Hx&5i2X2H!$'F$X!s+$@p,2HaO5g01FRS56!t<%Q41O3S57eO2O6!#V-%JO2f0!sB$M!un&26Q!#5l-4!#3C+!#5W$!#56$!|v%!|P%!|&%!{\%!{;%!zm%!zG%!yy%4v!w_>S58O2S59!w@04~Q59!s/'0Q51!v5$9!s/$!vf$58Q!v[%:!vU-:!vU,!vO%!vI2!vC6Q!v>,FO3S5;!v>&!#;J&AQ!%8F1!#:-&_Q43O2!#:[,Q1y!#:W&fWQ1@fB!sH$f1!vd$!w#-!vy&JQ43O3S5<!w51!s:$=!s:-R!s:$!s7-T!s73e!s73g!s73i!s73k!s73m!s73o!s73q!s73s!s73u!s7%!xY;S5>O2S5?O2S5@!x\4@!x\,!vo%B!|c&A!s6,!|c$BQ5@Q5Ag01FiS5CQ5<Q5?Q53Q5=Q5>!|l'3!$2n$S5D!y6'BQ!s2'f:!y6U3!y6$!y32BQ1GO2!#gZ$!u}%1=f?!#E,-?!u'$!#C?,!#C62EfAfi!#Im3!#A@&!sA,O!#_2,44Q1IO3S5E!#E5/0!$YV$5FQ1@fr!s3$O3!sH33O2S5G!sH&3!sH74O2S5H!sH&4!#YU+GCS5IfE!#sk0i2Y2r!{\%YS5JO2f7!up&@!u}&!|>$4G!t-$!up0cQ42fj!uq4Ff0!s<,!vY@Hf2fl!vY=l!vY1!vK/!vA%u!vN&K!uz/!v:%u!vG&L!sA0H!sA&!v@$M!#Fj$5IfH!v11!v'%O2i2Z2M!%0B$Z!s:$TS5N!u92bQ42!xR,S5O!y-,Q4G!xl/g01Hgf!u-$s!$l>$5P!s3&wO2S5Q!s3&yO2S5Rf4f3!{J&ZfAf0f=O!$`_$@!$o5$!wh'H!wh,HQ!tl+!tU1H!tU2JafFQ5PQ5QQ!t7C!$r6,2!s/$!s'$!xA>Df@fh!xA=h!{t73w!{t$!{,2!$m1&q!s0$!sE5w!sE+w!sE7y!sE+y!#LD&5IfD!xX9!uG&5J!#N_Ft!#N_Ct!#_[F!s}3GfCfk!vX=k!{sCt!#363!{p%t!#3+3!{m%t!~z,Q5IfG!v81!tn5HfD!}c61!}c:!#5>%?!xH51!#|Q$!}k1!s>%3O2Q!}h1!s>%4O2Q!}e0!$##,!wxGx!wxDx!#[2PJfFfn!v&4!%+e&!sA,!v&0A!v&54!$#U'x!#8<64!$#j'x!#8964!v8%!sE%!x:/K!#~Y-!tP-B!tP55!tP+y!tP75!tP+y!tP75!tP+y!tP1L!#~J+!wgG|!wgD|!#XBH4C!uY58!uY+|!uY78!uY+|!uY78!uY+|!uY1O!#~;+!sW09!t=+}!t=79!t=+}!t=79!t=+}!t=1P!#~6&!vnFp+01A!vqC!sK$!#\8K;!uL'p+01@!uO7<!uO'!tL%!uR6<!uR'!sH&!uU/S!#~v&!sX0=!sz/B!sz7=!sz/B!sz1T!#~w$!vOJE!vOGE!#_aM!u1-D!u144=!sA&E!u&1W!#~p$!sO->!sO&F!sO1XfAO3!uQJI!uQG!%8]I4@!t^&H!t^1[fDO3Q!%8^Dp+01L!t^GL!t^>fE!%8^<p+01!%8a;F!%8aBF!#d`%p!s>&!tY$KfF!tY4!{&%!%8`2p+01!%8c2S5S!tN+E!%8f&+01A!sG,T!tT2E!%8j$5U!tW$S5V!tZ,JfEO2S5W!%8m&!~I%{O3S5XO2S5YO2g01LZS5ZQ1bQ!tJ-y!$:O5!t~%!#Gl$[!s6,3O2S5\!s6,4O2S5]!$:^+S5^Q5TfuQ!t3&^!t3+\fX!uR0Q5TfTfAO6!%9I$5VQ5Y!#T1+\!u^&_!s6$?!#T4%p!#ge'5`!sR'!%:`4!t4&!#i;2S5aO2O2Q!sa%!$Lu'o!s1,?!sw3!%E{$!tF$i2[1l!tK$[!%<&&pO2Q5af}O6Q5_fLO6Q5Uf0Q1j!#Ui81jO3S5b!#UU/!s:%c!#UX/!s:%!#dZ,4V!s:&e!s:-X!s:&!#dE,4Z!s:&g!s:,1j!s:&!#dA,46!s:$!s7,2C!s724;!s739!s73_!s73a!s73c!s73e!s73g!s73i!s73k!s73m!s73o!s73q!s73s!s73u!s73w!s73x!s73y!s73z!s7%!#br>!s$1S5iO2S5!{;$kO2S5lO2S5mO2S5nO2S5oO2S5p!#Y13p!#Y12\!#Y1%q!s6,HO3S5rQ5pQ5qQ5CQ5bQ5o!s/$cQ5n!s/$dQ5m!s/$eQ5l!s/$fQ5k!s/$gQ5jQ53Q5hQ5i!#YY%1jO2O3!s$/S5s!{c$UQ5rQ!s2'fT!#YcS1jQ5I!#Yc&2lQ5WQ5XQ4P!sE%f0g01N@!w00Jf1!s603!s62R!s62T!s6132!s62!sf234!sf2e!s62g!s62i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!yoCQ!#8`'Hf!#B]+Mf2O2O3!#=%$!v[%2O3g01OlS5t!s8%Q4P!sc,J!%/\$!sc$Of0O2!#6_%B!#70+`!#iE%u!#70/!sX%!sA$!#7:+v!s\,}!s\&wQ!s<-p+01N!s?&xQ5v!#6G%5xO2Q5wfd!#h}/!#kv1!#kh,!{s,`!{s&y!s6,!{s$zQ4}Q5y!#k3'Q5z!#k?+X!zsO!#jr%5ufO!tl0!#iJAy!t@$9!s/$:!tR-:!tRW!#i-&@fI!#lF$4!#lF8!#l5/W!s+$Y!s+$!#y:,1j!#ld+\!s+$!#xe,4;!#qI149!sT,`!s+$b!s+$dQ!#p~?5{O2S5|!v@4|!v@4|!s/$!#ld${!#ld%}!vN-}!vNW!#ld&!#3o'f3f0!sg&!#^c$!uW,3f2!ug0R!s62T!s6132!s62!sf234!sf2e!s62g!s62i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!#3TC!v//!#lg0R!s62T!s6132!s62!sf234!sf2e!s62g!s62i!s62k!s62m!s62o!s62q!s62s!s62uf3!v/DQ!#5v,!#PR+Of4!#6[03f4O3Q!#6V%3Q!#6V-L!#6V,Q!#6V6I!#6L4Q!#o@%!sO$2!sO5Q1If0!%Z^2I!t5+!#p#$p+01N!#33$K!s7$fCO6f5!{f<R!u:$!xM/4!xM2!s613!s624!sf2e!s62g!s62i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!xMB!uu/5!uu25!uu2!s613!s624!sf2e!s62g!s62i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!uu?Q!zb-6!zb-6!{B1Rf6!{B,RQ!{B/N!{B-S!#>r8dQ4RO2S5~!{L5S!sA$!#>r'60!#>\/B!s_%61Q!s?2R!s?&2Q60!{b&62O2Q61fh!to$!#|s7RO3S6!v>/R!s:&4!xb/!s:&5!s:-V!s:&6!s:-X!s:&7!s:-Z!s:&8!y&-2!s:$!s7-3!s7246!s\&9!s:,2C!s:&:!sN-_!s:&;!s:-a!s:&!$#A-c!s:&!$#A,34!tC3e!sK&>!s:-g!s:&?!s:-i!s:&@!s:-k!s:&A!s:-m!s:&B!s:-o!s:&C!s:-q!s:&D!s:-s!s:&E!s:-u!s:&F!s:-w!u;3x!s73y!s73z!s7%!$2K?6G!sA=HO2S6IO2S6J!#@N26J!#EV2d!#EV$6K!s6,HO3S6LQ6JQ6KQ5CQ63Q6IQ53Q64Q6H!$$Q&!{2$MO3O3S6N!#@~%6LQ!s2'f\!#@~TRQ41!#Mo&5~fS!{|3!{n0!zQ%S6!s@%!{t$!{f%!y5%!y#%!xq%!xc%!xU%!xG%!x9%!x'%6F!w1:S6PO2S6QO2S6!ud$S!vm4S!vm,6K!uu$S!vS-R!s/$OQ6Q!v\'PQ!vQ%O3S6T!vS-T!vS`!$+%+@fM!w`$f8!vZ9!vF0!~x$!~j%!~\/1j!zO+!~=%!~/0;!zl39!sT,!~C$!~5%6=Q!za?UO2S6VO2S6W!vr4W!vr4W!vr-V!vi'U!vi&S6X!vg-X!vg_!#H<+7!#?T;Tf6!#5p/2!s623!s624!s614e!s62g!s62i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!#<M?!uc/7!uc2!s613!s624!s614e!s62g!s62i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!uc=Q!#>P,8!#>P,8!#?00Tf8!#?0+TQ!#?0-P!#?0,U!#?08fQ4TO2S6Y!#?04U!sA$!#?0+Z!#>o/D!s_&[Q!s?2T!s?&\Q6Z!#?0&\O2Q6[fj!to$!#?07TO3S6!#S1-R!s:&^!x`/!s:&_!s:-V!s:&!$L},4X!s:&a!s:-Z!s:&!#gF,32!s:$!s7-3!s7246!s\&!#gh,2C!s:&!#gh-_!s:&!#gh-a!s:&!#gh-c!s:&!#gh,34!tC3e!sK&!#gy-g!s:&i!s:-i!s:&!$M8,4k!s:&k!s:-m!s:&!$M4,4o!s:&m!s:-q!s:&!$M5,4s!s:&o!s:-u!s:&!$M1,4w!u;3x!s73y!s73z!s7%!#?0@q!s?;rO2S6sO2S6tO2S6u!#7P3u!#?32f!#?3%v!s6,HO3S6wQ6uQ6vQ5CQ6]Q6t!s/$^Q6sQ53Q6_Q6r!#?<&!{>$x!#;i&y!#8$&wQ!s2'f^!#8$TT!#?>,6YfU!|23!{|0!z_%S6z!s@$!|&$!{t%!yC%!y5%!y#%!xq%!xc%!xU%!xG%!x9%6p!w?8S6{O2S6|O2S6}O2S6~O2S70!v{370!#;M,vQ6wQ70!va-~!s/$zQ6}!vj'|!vj'{Q!v_'O3S71!va,!s2'!vaZ!#?L-O!wp$f:!vh9!vT0`!s+$a!s+$!$Xx-j!zk+!~Y%!~K0;!{039!sT,!~_$!~Q%6gQ!z}<7!s'$3O2S74O2S75!w$45!w$45!w$,74!vw&73!vw&72!vw+S76!vu-6!vu_!#?Z+9!#?Z:32f8!#6B0!s624!s614e!s62g!s62i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!#<e=!uQ/9!uQ2!s614!s614e!s62g!s62i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!uQ;Q!#>V,:!#>V,:!#?6/32f:!#?6'32Q!#?6-R!#?6,W!#?6-fEf;!y7<3!sw$!vT/:!vT2!s61g!s62i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!vT<!u?/;!u?2;!u?2!s61g!s62i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!u?9Q!x3-<!x3-<!xk13f<!xk,!#eI0T!xk-Y!xk0Cf=!xk<4!sw$!vB/!s61g!s62i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!vB:!u,/=!u,2!s61g!s62i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!u,7Q!wg->!wg->!xG14f>!xG,4Q!xG/V!xG-[!xG0Af?!#Py;e!sw$!v0/!s61i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!v08!ts/?!ts2!s61i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!ts5Q!wC-@!wC-@!#OA0ef@!#OA+eQ!w{/X!w{-]!#OA8nQ4eO2S77!#OA4]!sA$!#OA'78!#O$/L!s_&9Q!s?2\!s?&:Q78!#OA%7:O2Q79fr!to$!#OA7eO3S7!#e9-R!s:&!#e9-T!s:&!$eT-V!s:&!#e$-X!s:&!#e$-Z!s:&!#e$,32!s:&!#e$,33!s:&!#e$-6!s:&!#e$,2C!s:&!#e$-_!s:&!#e$-a!s:&!#e$-c!s:&G!tF-4!s:&H!sN-e!s:&I!s:-g!s:&J!s:-i!s:&K!s:-k!s:&L!s:-m!s:&M!s:-o!s:&N!s:-q!s:&!wj/s!s:&P!s:-u!s:&!$nO-w!s:$!s7-x!s73y!s73z!s7%!#BL<S7RO2S7SO2S7TO2S7UO2S7VO2S7WO2S7XO2S7YO2S7ZO2S7[O2S7\O2S7]O2S7^O2S7_O2S7`O2S7a!#Gl3a!#Ok2n!#Ok$7b!s6,HO3S7cQ7aQ7bQ5CQ7;Q7`!s/$<Q7_!s/$=Q7^!s/$>Q7]!s/$?Q7\!s/$@Q7[!s/$AQ7Z!s/$BQ7Y!s/$CQ7X!s/$DQ7W!s/$EQ7V!s/$FQ7U!s/$GQ7T!s/$HQ7SQ53Q7IQ7R!#Q#&!||$dO3S7e!$8;-!s$3S7f!#Ih%7cQ!s2'ff!#IhTe!#QB,77f]!~33!}}0!|]'g!s@$!~'$!}u%!{;%!{,%!zw%!zi%!z[%!zM%!z?%!z1%7Q!y76S7hO2S7iO2S7jO2S7kO2S7lO2S7m!xU4m!xU,7b!u{$m!x;-l!s/$gQ7k!xD'j!xD'i!w9'hQ7d!vo/n!vo-n!vo`!#QP-W!xA$fB!vv9!vb0>!s+$?!s+$!#5/,1j!w<&o!s@$C!s+$!#4W-;!sF&!#Z;-9!s:&q!sT$E!s+$F!s+$GQ!}1%rO2S7sO2S7tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2S7}O2S7~O2S8!#Uy380!wZ380!wZ-~!wQ'}!wQ'|!s/$>Q7{!s/$?Q7z!s/$@Q7y!s/$oQ7x!s/$CQ7w!s/$DQ7v!s/$pQ7u!s/$qQ7t!s/$EQ7s!s/$FQ7r!s/$GQ7SQ!|VB81!xe,!s2'!xeY!#S@+A!#Ay;gf!$B$0i!s62k!s62m!s62o!s62q!s62s!s62u!s6$!#?t5!ta/A!ta2!s61k!s62m!s62o!s62q!s62s!s62u!s6$!ta3Q!#@u,B!#@u,B!#AU0gfB!#AU+gQ!#AU-Z!#AU,_!#AU8pQ4gO2S82!#AU4_!sA$!#AU'83!$AX2!s_$4Q!s?2^!s?&5Q83!#AU%85O2Q84ft!to$!#AU7gO3S8!$%>-R!s:&!$%>-T!s:&!#u`,4V!s:&!$$t,4X!s:&!#uk-Z!s:&!#7b,32!s:&!#Ba,33!s:&!#Ba-6!s:&!#Ba,2C!s:&!#Ba-_!s:&!$$c-a!s:&!$$c-c!s:&!#Ba,34!s:&!$$c-e!s:&!#50-g!s:&!#Ba-i!s:&!#Ba-k!s:&!#Ba,4m!s:&!#Ba-o!s:&!#Ba-q!s:&!#Ba-s!s:&!#Ba-u!s:&!#Ba-w!s:$!s7-x!s73y!s73z!s7%!#AU:S8MO2S8NO2S8OO2S8PO2S8QO2S8RO2S8SO2S8TO2S8UO2S8VO2S8WO2S8XO2S8YO2S8ZO2S8[O2S8\O2S8]!#7M3]!#AX2p!#AX$8^!s6,HO3S8_Q8]Q8^Q5CQ86Q8\!s/$7Q8[!s/$8Q8Z!s/$9Q8Y!s/$:Q8X!s/$;Q8W!s/$<Q8V!s/$=Q8U!s/$>Q8T!s/$?Q8S!s/$@Q8R!s/$AQ8Q!s/$BQ8P!s/$CQ8O!s/$DQ8NQ53Q8EQ8M!#Aa&!}0$`!#7l$a!#83@!'2c$UQ8_Q!s2'fh!#83Tg!#Ac,82f_!~A3!~30!|k'c!s@$!~9$!~'%!{I%!{;%!{,%!zw%!zi%!z[%!zM%!z?%8L!yE4S8dO2S8eO2S8fO2S8!v&$hO2S8iO2S8j!xc4j!xc,8^!u~$j!xI-i!s/$cQ8h!xR'g!xR'f!wG'e!wG'dQ!w<%!v},k!v}-k!v}`!#Aq-Y!xQ$fD!w+9!vp09!s+$:!s+$!#5K,1j!wJ&l!s@$>!s+$!#4s-;!sF&!#uj-9!s:&n!sT$@!s+$A!s+$BQ!}J%oO2S8pO2S8qO2S8rO2S8sO2S8tO2S8uO2S8vO2S8wO2S8xO2S8yO2S8zO2S8{O2S8!$NF38|!we4|!we-{!w\'z!w\'y!s/$9Q8x!s/$:Q8w!s/$;Q8v!s/$lQ8u!s/$>Q8t!s/$?Q8s!s/$mQ8r!s/$nQ8q!s/$@Q8p!s/$AQ8o!s/$BQ8OQ!|dC}!xe-}!xe_!#Aq+C!#Aq;ifB!#?~1!s61m!s62o!s62q!s62s!s62u!s6$!#?~3!tO/C!tO2!s61m!s62o!s62q!s62s!s62u!s6$!tO1Q!#@m,D!#@m,D!#AM0ifD!#AM+iQ!#AM-\!#AM,a!#AM8rQ4iO2S8!$DI5a!sA$!#AM'9!$D00P!s_%91Q!s?2`!s?&2Q9!$DI&92O2Q91fv!to$!#AM7iO3S9!v0/R!s:&!$DI1!s:$!$DI1!s:$!$DI1!s:$!$DI1!s:$!$DI1!s:$!#B1,33!s:&!#B1-6!s:&!#3d,2C!s:&!#]l-_!s:&!#B1-a!s:&!#]l-c!s:&!#4<,34!s:&!#B1-e!s:&!#B1-g!s:&!#]l-i!s:&!#B1-k!s:&!#B1-m!s:&!#B1-o!s:&!#B1-q!s:&!#B1-s!s:&!#B1-u!s:&!#B1-w!s:$!s7-x!s73y!s73z!s7%!#AM8S9JO2S9KO2S9LO2S9MO2S9NO2S9OO2S9PO2S9QO2S9RO2S9SO2S9TO2S9UO2S9VO2S9WO2S9XO2S9YO2S9ZO2S9[!#7+29[!#AP2r!#AP$9\!s6,HO3S9]Q9[Q9\Q5CQ93Q9Z!s/$4Q9Y!s/$5Q9X!s/$6Q9W!s/$7Q9V!s/$8Q9U!s/$9Q9T!s/$:Q9S!s/$;Q9R!s/$<Q9Q!s/$=Q9P!s/$>Q9O!s/$?Q9N!s/$@Q9M!s/$AQ9L!s/$BQ9KQ53Q9CQ9J!#AY&!}<$^!#7V%9_!#7u?9`!#7u%9]Q!s2'fj!#7uTi!#A[-~fa!~O3!~A0!|y'a!s@$!~G$!~9%!{W%!{I%!{;%!{,%!zw%!zi%!z[%!zM%9I!yS2S9bO2S9cO2S9dO2S9eO2S9fO2S9gO2S9hO2S9i!xq4i!xq,9\!v%$i!xW-h!s/$aQ9g!s/$4Q9f!s/$5Q9e!wU'd!wU'c!wU'bQ!wJ'!w3,j!w3-j!w3`!#Ai-[!xa$fF!w:9!v~06!s+$7!s+$!$GT1!wX$k!s@$;!s+$!#57-;!sF&!$8i-9!s:&m!sT$=!s+$>!s+$?Q!}c%nO2S9oO2S9pO2S9qO2S9rO2S9sO2S9tO2S9uO2S9vO2S9wO2S9xO2S9yO2S9zO2S9{!wp4{!wp4{!wp-z!wg'y!wg'x!s/$6Q9w!s/$7Q9v!s/$8Q9u!s/$kQ9t!s/$;Q9s!s/$<Q9r!s/$lQ9q!s/$mQ9p!s/$=Q9o!s/$>Q9n!s/$?Q9MQ!|rC|!xe-|!xe_!#Ai+E!#Ai;k!%1]$!#8J+!s62o!s62q!s62s!s62u!s6$!#@01!t=/E!t=2!s61o!s62q!s62s!s62u!s6$!t=/Q!#@e,F!#@e,F!#AE0kfF!#AE+kQ!#AE-^!#AE,c!#AE8tQ4kO2S9}!#AE4c!sA$!#AE+~!$^O2kO2S:0Q!s?2b!s?&1Q9~!#AE%:1O2Q:0fx!to$!#AE7kO3S:!$dH/!s:&!vB/T!s:&!#AY-V!s:&!#AY-X!s:&!#AY-Z!s:&!#AY,32!s:&!#AY-3!s:&!#\d-6!s:&!#AY,2C!s:&!#mH-_!s:&!#3H-a!s:&!#AY-c!s:&!#AY,34!s:&!#No-e!s:&!#AY-g!s:&!#AY-i!s:&!#AY-k!s:&!#AY-m!s:&!#AY-o!s:&!#AY-q!s:&!#AY-s!s:&!#AY-u!s:&!#AY-w!s:$!s7-x!s73y!s73z!s7%!#AE6S:IO2S:JO2S:KO2S:LO2S:MO2S:NO2S:OO2S:PO2S:QO2S:RO2S:SO2S:TO2S:UO2S:VO2S:WO2S:XO2S:YO2S:ZO2S:!#AH3:!#AH3t!#AH$:\!s6,HO3S:]Q:[Q:\Q5CQ:2Q:Z!s/$3Q:Y!s/$4Q:X!s/$5Q:W!s/$6Q:V!s/$7Q:U!s/$8Q:T!s/$9Q:S!s/$:Q:R!s/$;Q:Q!s/$<Q:P!s/$=Q:O!s/$>Q:N!s/$?Q:M!s/$@Q:L!s/$AQ:K!s/$BQ:JQ53Q:CQ:I!#AQ&!}H$!#=,'S:!#7_@:!#AS&:]Q!s2'fl!#7_Tk!#AS,9}fc!~]3!~O0!}/'a!s@$!y6$!~G%!{e%!{W%!{I%!{;%!{,%!zw%!zi%!z[%:H!ya0S:bO2S:cO2S:dO2S:eO2S:fO2S:gO2S:hO2S:iO2S:!#\63:!#\6,:\!v+$j!xe-i!s/$aQ:h!s/$3Q:g!s/$4Q:f!wc'e!wc'd!wc'c!wc'bQ:^!wA5k!wA-k!wA`!#Aa-]!xq$fH!wH9!w405!s+$6!s+$!#6',1j!wf&l!s@$:!s+$!#5S-;!sF&!#\L1!s:$n!sT$<!s+$=!s+$>Q!}|%oO2S:pO2S:qO2S:rO2S:sO2S:tO2S:uO2S:vO2S:wO2S:xO2S:yO2S:zO2S:{O2S:!#\L3:|!w{4|!w{-{!wr'z!wr'y!s/$5Q:x!s/$6Q:w!s/$7Q:v!s/$lQ:u!s/$:Q:t!s/$;Q:s!s/$mQ:r!s/$nQ:q!s/$<Q:p!s/$=Q:o!s/$>Q:MQ!}$C}!xe-}!xe_!#Aa+G!#Aa;mfF!#@:1!s61q!s62s!s62u!s6$!#@:/!t'/G!t'2!s61q!s62s!s62u!s6$!t',Q!#@],H!#@],H!#A=0mfH!#A=+mQ!#A=-`!#A=,e!#A=8vQ4mO2S:!#[\5e!sA$!#A=';0!$`\2mO2S;1Q!s?2d!s?&2Q;!#[\&;2O2Q;1fz!to$!#A=7mO3S;!v+/R!s:&!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1m!#A=2m!#A=2m!#A=2m!#A=7S;JO2S;KO2S;LO2S;MO2S;NO2S;OO2S;PO2S;QO2S;RO2S;SO2S;TO2S;UO2S;VO2S;WO2S;XO2S;YO2S;ZO2S;[O2S;\O2S;!#v43;!#v43v!#A@$;^!s6,HO3S;_Q;]Q;^Q5CQ;3Q;\!s/$4Q;[!s/$5Q;Z!s/$6Q;Y!s/$7Q;X!s/$8Q;W!s/$9Q;V!s/$:Q;U!s/$;Q;T!s/$<Q;S!s/$=Q;R!s/$>Q;Q!s/$?Q;P!s/$@Q;O!s/$AQ;N!s/$BQ;M!s/$CQ;L!s/$DQ;KQ53Q;EQ;!#[t'!}T$!#r9,S;!#lo@;!#vU&;_Q!s2'fn!#7ITm!#AK,:~fe!~k3!~]0!}='c!s@$!~c$!~U%!{s%!{e%!{W%!{I%!{;%!{,%!zw%!zi%;!#[x-S;dO2S;eO2S;fO2S;gO2S;hO2S;iO2S;jO2S;kO2S;lO2S;!$9F3;!$9F,;^!v/$m!xs-l!s/$cQ;k!s/$4Q;j!s/$5Q;i!wq'h!wq'g!wq'f!wq'e!wq'dQ!wf/!wO,n!wO-n!wO`!#AY-_!y%$fJ!wV9!wB06!s+$7!s+$!#\<1!wt$o!s@$;!s+$!#\<1!sF$!$9r1!s:$q!sT$=!s+$>!s+$?Q!~=%rO2S;sO2S;tO2S;uO2S;vO2S;wO2S;xO2S;yO2S;zO2S;{O2S;|O2S;}O2S;~O2S<!$9r3<0!x-3<0!x--~!w}'}!w}'|!s/$6Q;{!s/$7Q;z!s/$8Q;y!s/$oQ;x!s/$;Q;w!s/$<Q;v!s/$pQ;u!s/$qQ;t!s/$=Q;s!s/$>Q;r!s/$?Q;OQ!}6B<1!xe,!s2'!xeY!#AY+I!#AY;ofH!#@D1!s61s!s62u!s6$!#@D,!sq/I!sq2!s61s!s62u!s6$!sq'Q!#@U,J!#@U,J!#A50ofJ!#A5+oQ!#A5-b!#A5,g!#A58xQ4oO2S<!$8:5g!sA$!#A5'<!$7y0V!s_&4Q!s?2f!s?&5Q<!$8:&<5O2Q<4f|!to$!#A57oO3S<!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1o!#A52o!#A52o!#A52o!#A55S<MO2S<NO2S<OO2S<PO2S<QO2S<RO2S<SO2S<TO2S<UO2S<VO2S<WO2S<XO2S<YO2S<ZO2S<[O2S<\O2S<]O2S<^O2S<_O2S<`O2S<!$Rx3<!$Rx3x!#A8$<b!s6,HO3S<cQ<aQ<bQ5CQ<6Q<`!s/$7Q<_!s/$8Q<^!s/$9Q<]!s/$:Q<\!s/$;Q<[!s/$<Q<Z!s/$=Q<Y!s/$>Q<X!s/$?Q<W!s/$@Q<V!s/$AQ<U!s/$BQ<T!s/$CQ<S!s/$DQ<R!s/$EQ<Q!s/$FQ<P!s/$GQ<O!s/$HQ<NQ53Q<IQ<!$8j'!}`$d!#6l0!$J#@<!$SW&<cQ!s2'fp!#73To!#AC,<2fg!~y3<!$8r1!z#$g!s@$!~q$!~c%!|%%!{s%!{e%!{W%!{I%!{;%!{,%!zw%<!$8r+S<hO2S<iO2S<jO2S<kO2S<lO2S<mO2S<nO2S<!v>$pO2S<qO2S<r!yC4r!yC,<b!v2$r!y%-q!s/$gQ<p!s/$7Q<o!s/$8Q<n!x#'m!x#'l!x#'k!x#'j!x#'i!x#'hQ!wt1!w],s!w]-s!w]`!#AQ-a!y9$fL!wd9!wP09!s+$:!s+$!$9R1!x&$t!s@$>!s+$!$9R1!sF$u!s:-9!s:&v!sT$@!s+$A!s+$BQ!~V%wO2S<xO2S<yO2S<zO2S<{O2S<|O2S<}O2S<~O2S=0O2S=1O2S=2O2S=3O2S=4O2S=!%#>3=5!x93=5!x9,=4!x0&=3!x0&=2!s/$9Q=1!s/$:Q=0!s/$;Q<~!s/$tQ<}!s/$>Q<|!s/$?Q<{!s/$uQ<z!s/$vQ<y!s/$@Q<x!s/$AQ<w!s/$BQ<SQ!}DB=6!xe,!s2'!xeY!#AQ+K!#AQ;qf!%e:0s!s62uf!&WT-!s_0K!s_2!s61u!s6$!s_%Q!#@M,L!#@M,L!#A,0qfL!#A,+qQ!#A,-d!#A,,i!#A,8zQ4qO2S=!$lp5i!sA$!#A,'=!$lW0X!s_&9Q!s?2h!s?&:Q=!$lp&=:O2Q=9f~!to$!#A,7qO3S=!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!wj/s!s:&!$lp1!s:$!$lp1q!#A,2q!#A,2q!#A,2q!#A,3S=RO2S=SO2S=TO2S=UO2S=VO2S=WO2S=XO2S=YO2S=ZO2S=[O2S=\O2S=]O2S=^O2S=_O2S=`O2S=aO2S=bO2S=cO2S=dO2S=eO2S=fO2S=g!#5X3g!#A02z!#A0$=h!s6,HO3S=iQ=gQ=hQ5CQ=;Q=f!s/$<Q=e!s/$=Q=d!s/$>Q=c!s/$?Q=b!s/$@Q=a!s/$AQ=`!s/$BQ=_!s/$CQ=^!s/$DQ=]!s/$EQ=\!s/$FQ=[!s/$GQ=Z!s/$HQ=Y!s/$IQ=X!s/$JQ=W!s/$KQ=V!s/$LQ=U!s/$MQ=T!s/$NQ=SQ53Q=OQ=!$m`'!}l$j!#6V2kO!#6s;O3S=!&/v$UQ=iQ!s2'fr!#6uTq!#A;,=7fi!#3/2=!$ml1!z5$m!s@$<!s+$!~q$!|7%!|%%!{s%!{e%!{W%!{I%!{;%!{,%=!$ml&S=nO2S=oO2S=pO2S=!v&$rO2S=sO2S=tO2S=uO2S=vO2S=wO2S=xO2S=y!yQ4y!yQ,=h!v5$y!y7-x!s/$mQ=w!s/$<Q=v!s/$=Q=u!x5't!x5's!x5'r!x5'q!x5'p!x5'o!x5'nQ!x&3!wk,z!wk-z!wk`!#AI-c!yI$fN!wr9!w^0>!s+$?!s+$!$nh1!x8${!s@$C!s+$!$nh1!sF$|!s:-9!s:&}!sT$E!s+$F!s+$GQ!~o%~O2S>0O2S>1O2S>2O2S>3O2S>4O2S>5O2S>6O2S>7O2S>8O2S>9O2S>:O2S>;O2S><!xD3><!xD3><!xD,>;!x;&>:!x;&>9!s/$>Q>8!s/$?Q>7!s/$@Q>6!s/${Q>5!s/$CQ>4!s/$DQ>3!s/$|Q>2!s/$}Q>1!s/$EQ>0!s/$FQ=~!s/$GQ=YQ!}RB>=!xe,!s2'!xeY!#AI+M!#AI;sfL!#@X1L!#@X+!sM/M!sM2M!sM&Q!#@E,N!#@E,N!#@}0sfN!#@}+sQ!#@}-f!#@},k!#@}8|Q4sO2S>>!#@}4k!sA$!#@}'>?!#@d/Z!s_&@Q!s?2j!s?&AQ>?!#@}%>AO2Q>!sD$A!tr$!#A$7sO3S>!#?L-R!s:&!#XG-T!s:&!{{/V!s:&!#?L-X!s:&!#?L-Z!s:&!#?L-2!s:&!#?L,33!s:&!#?L-6!s:&!#?L,2C!s:&!#?L-_!s:&!#?L-a!s:&!#?L-c!s:&!#?L,34!s:&!v6/e!s:&!#?L-g!s:&!#?L-i!s:&R!s:-k!s:&!''Q,4m!s:&T!s:-o!s:&!''R,4q!s:&V!s:-s!s:&!''S,4u!s:&X!s:-w!s:$!s7-x!s73y!s73z!s7%!$0r/>YO2S>ZO2S>[O2S>\O2S>]O2S>^O2S>_O2S>`O2S>aO2S>bO2S>cO2S>dO2S>eO2S>fO2S>gO2S>hO2S>iO2S>jO2S>kO2S>lO2S>mO2S>nO2S>o!#5:3o!#A'2|!#A'$>p!s6,HO3S>qQ>oQ>pQ5CQ>BQ>n!s/$CQ>m!s/$DQ>l!s/$EQ>k!s/$FQ>j!s/$GQ>i!s/$HQ>h!s/$IQ>g!s/$JQ>f!s/$KQ>e!s/$LQ>d!s/$MQ>c!s/$NQ>b!s/$OQ>a!s/$PQ>`!s/$QQ>_!s/$RQ>^!s/$SQ>]!s/$TQ>\!s/$UQ>[!s/$VQ>ZQ53Q>WQ>Y!#A4&!}{$r!#6C4sO3!s$=S>t!#6b%>qQ!s2'ft!#6bTs!#A6,>>fk!#3=2!#3//!}g'u!s@$C!s+$D!s+$!|E$!|7%!|%%!{s%!{e%!{W%!{I%!{;%>X!zA$S>vO2S>wO2S>xO2S>yO2S>zO2S>{O2S>|O2S>}O2S>~O2S?0O2S?1O2S?2O2S?3!y_3?3!y_,>pQ>qQ?3!yE,?2!s/$uQ?1!s/$CQ?0!s/$DQ>~!xC'}!xC'|!xC'{!xC'z!xC'y!xC'x!xC'w!xC'vQ!x85!wy+?4!wy,!s2'!wyZ!#AD-e!yY$fP!x$9!wl0E!s+$F!s+$!#7C,!#9A$3S?5!s@$J!s+$!#6k-;!sF&!#aG-9!s:&7!sT$L!s+$M!s+$NQ>aO2S?8O2S?9O2S?:O2S?;O2S?<O2S?=O2S?>O2S??O2S?@O2S?AO2S?BO2S?CO2S?DO2S?E!xO4E!xO4E!xO-D!xF'C!xF&?B!s/$EQ?A!s/$FQ?@!s/$GQ??Q5CQ?5Q?>!s8$JQ?=!s/$KQ?<!sA$6Q?;!s/$7Q?:!sA$LQ?9!s/$MQ?8!s/$NQ>aQ!}`B?F!xe-F!xe_!#AD+O!#AD;ufN!#@e&!s;/O!s;$Q!#@@,P!#@@,P!#@x0ufP!#@x+uQ!#@x-h!#@x,m!#@x8~Q4uO2S?G!#@x4m!sA$!#@x'?H!#@_/\!s_&IQ!s?2l!s?&JQ?H!#@x%?JO2Q?Ip+01C!tr$!#@x7uO3S?!{//R!s:&!#>t-T!s:&!#>t-V!s:&!#WB-X!s:&!t2/Z!s:&!#>t,32!s:&!#>t,33!s:&!#>t-6!s:&!#>t,2C!s:&!#>t-_!s:&!#>t-a!s:&!#>t-c!s:&!#>t,34!s:&!#>t-e!s:&!'CJ,4g!s:&Z!s:-i!s:&!&I7,4k!s:&!'C%,4m!s:&!%l9-o!s:&!%u7-q!s:&!%u7-s!s:&!%u7-u!s:&!%u7-w!s:$!s7-x!s73y!s73z!s7%!$0G,?bO2S?cO2S?dO2S?eO2S?fO2S?gO2S?hO2S?iO2S?jO2S?kO2S?lO2S?mO2S?nO2S?oO2S?pO2S?qO2S?rO2S?sO2S?tO2S?!zb$vO2S?wO2S?xO2S?!#TU3?y!#@{2~!#@{$?z!s6,HO3S?{Q?yQ?zQ5CQ?KQ?x!s/$LQ?w!s/$MQ?v!s/$NQ?u!s/$OQ?t!s/$PQ?s!s/$QQ?r!s/$RQ?q!s/$SQ?p!s/$TQ?o!s/$UQ?n!s/$VQ?m!s/$WQ?l!s/$XQ?k!s/$YQ?j!s/$ZQ?i!s/$[Q?h!s/$\Q?g!s/$]Q?f!s/$^Q?e!s/$_Q?d!s/$`Q?cQ53Q?aQ?b!#A+&!vK$|!#6,6}O3!s$=S?~!#6L%?{Q!s2'fv!#6LTu!#A-,?Gfm!#3K2!#3=/!}u&@0!s@$L!s+$M!s+$!|S$!|E%!|7%!|%%!{s%!{e%!{W%!{I%?a!#A-$@1O2S@2O2S@3O2S@4O2S@5O2S@6O2S@7O2S@8O2S@9O2S@:O2S@;O2S@<O2S@=!yj3@=!yj,?zQ?{Q@=!yP,@<Q5CQ@0Q@!#:m$LQ@:!s/$MQ@9!xN&@8!xN&@7!xN&@6!xN&@5!xN&@4!xN&@3!xN&@2!xN&@1!xN&3kQ!xC7!x++@>!x+,!s2'!x+Z!#A9-g!yf$fR!x39!ww0N!s+$!sD%!#7\,1j!xQ&?!s@$S!s+$!#7+-;!sF&!$,/-9!s:&A!sT$U!s+$V!s+$WQ?!xU$BO2S@CO2S@DO2S@EO2S@FO2S@GO2S@HO2S@IO2S@JO2S@KO2S@LO2S@MO2S@NO2S@O!xZ4O!xZ4O!xZ-N!xQ'M!xQ'L!s/$NQ@K!s/$OQ@J!s/$PQ@IQ5CQ@?Q@H!s8$SQ@G!s/$TQ@F!sA$@Q@E!s/$AQ@D!sA$UQ@C!s/$VQ@B!s/$WQ?kQ!}kB@P!xe-P!xe_!#A9+Q!#A913k!#@o/hfR!#@7,R!#@o$n!,++$000i2\2Hx!se$\f0O1n20!sB'!'8`%!,'r'!sF:1!sF31!sF~!sF~!sF~!sF~!sFo!s+$BQ5Weg01PH!&z$,5[Q5\Q5]!zZ'6!,3,-]2K!#FG$]i2^3U1!+~@$^!,30<!sF$@i2_2U9!s2$_!sR'!tj&!sR6`2U!s~%`!sREa2U!&~D$a!sREb2M!u3%b!sRC!s+$Y!sL7!,4S&c3EP!+Hr$ci2d2T!+tQ$di2e2T1!s2$ei2f2K!tk%fi2g2V!s2%g!vKEh3Hpc!s3$h!,6RGZ!sLHT!uF=!tG'i2r!ts%i!sR?212Ci2j2K!$FS$ji2k3S1!vy%k!s_+!uT<l3S1!#U`$l!wzEm3S1!ta%m!sSEn3S1!tb%n!sSEo2S!t#%o!v\Ci2p3M1!+$I$p!sSEq2r!tS%q!vcEr2EB!s2$r!s+$Ei2s5HimgM!s5$si2t2M!s2%!#^,$D!#7>'12S!'I@$!+P?0!sL$4i2u3R!v%&ui2v3R1!tm%vi2w2R!un%wi2x2R!sK%xi2y4reg!$7%$yo").
Qed.
End RUN_A.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem s8_adler32_apart : S8_adler32_apart_stmt.
Proof.
  intros regs m rom retw usp a adr v len R1 Hret R2 R10 R11 R12 Hv Hvl Ha Hadr Hnw Husp Hstk Hbelow Himg Hrd.
  destruct (wrap_run regs m rom v R12 Hv) as (r0 & M0 & S12 & Er0).
  assert (Hlen : 0 <= len) by (subst len; apply Z.mod_pos_bound; lia).
  rewrite Hvl in S12.
  assert (G : forall x : reg, x <> 12%bv -> getr r0 x = getr regs x).
  { intros x Hx. subst r0. rewrite !getr_other by (exact Hx). reflexivity. }
  destruct (adler32_z_run_a m rom retw usp a adr len Hret Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd r0
              ltac:(rewrite G by (intros E; discriminate E); exact R1)
              ltac:(rewrite G by (intros E; discriminate E); exact R2)
              ltac:(rewrite G by (intros E; discriminate E); exact R10)
              ltac:(rewrite G by (intros E; discriminate E); exact R11) S12)
    as (r & m' & M & V & K & Fm).
  exists r, m'. split; [|split; [exact V | split; [|exact Fm]]].
  - eapply msteps_trans; [exact M0 | exact M].
  - intros x Hx. rewrite (K x Hx). apply G. intros ->. cbv in Hx. intuition discriminate.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End FXG.
