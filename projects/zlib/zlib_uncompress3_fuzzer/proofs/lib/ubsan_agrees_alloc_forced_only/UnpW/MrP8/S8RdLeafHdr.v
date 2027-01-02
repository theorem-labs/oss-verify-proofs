(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import base decidable list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.LinuxProcessSem Require Import Vdso.   (* a worker port727: vdso_run_init *)
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StdModel OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.AgentLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ModelAmb OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8ReadBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8ReadStage OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8World OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8StdioDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8ExitBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8TargetPre.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Walk Arr SysStep ITree Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KInv. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KLink. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KEv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocBlocks. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.Malloc_iface. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM02. Import MM02. Import MM02.Malloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import PImg RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Mr Require Import MrRulesS8.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8 Require Import S8HeapPre S8HBase S8HConv S8SoDefs S8TrTail S8SoOk S8RdLib S8RdInv S8RdRules S8RdLoop S8RdEnd S8RdTop S8RdLeaf S8LfHdr S8LfJoin.
Import ListNotations.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S8RdLeafHdr () := KReplay.lz_vm "#$2/I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW4MrP87S8RdInv7rd_base00C9!t=t3Lib5Frame5munchC;!uH~;S8RdLeafHdr7LEAFHDR3WHD!uN~me5wmonoC4ELinuxProcessSemantics?!s<23Run<run_segmentsC!xQz7PlainS84PImg5psegsC8!t9t6RunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!}G25Logic3and!|%~rame3stkC56Stdlib6ZArith6BinInt1Z3sub!#4@=Z!#3sH1!uR82ex00!#45;4list!uq|4Step8rw_cell!{m|!#5@/:main!t>~!},-:RM!sG$Rep6RERRNOK!w,A2I!yxzCells4cell00K!t2~!t2&2!u^B1!yez3Mem7mem_inv!xK~!xK$;!xK&Tree8rauxv_ok!{$~!{$$HBase;pristine_in!t?~P88S8LfJoin9exit_ivs2!#3H9q00!#=k~!uq+2OP3rdnC!#CF?7Z_to_bv!zC<3nat!zb>!sE$1K!#BwB1!#>,J>Riscv!sE+@word_to_le_bytes!x2~!x2$SoDefs;so_!yO'!}5~5wr_at!#7p~!#7p'6rd_ivs!#D|~!#D|8SPr!#=@;2le!~c~!~c,=same_on_!#Gx$!tA~!tA+7!tA&!#A=~e7outsideI!#@|>0!#458or00!w_>t!u/~me@disjoint_!u8&!zV~!zV9<whd_!tT'!ubv6Common7RunDraw:atop_rang!#3Vz8RunConst4ATOPI4!xH&9micromega:ZM!s1';!x]%!tK$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#HG<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!#;;-!}+6!t:E3Op203K!uIA1!v0<8B!tz&C!xY@CZ!sT$Checker_soundK!#?~:1!w#=bool!#[/-!sF81!tZA=!tZ0C!yo<4find!#4J;6of_natC!#?Y;length!#A,@;bv_unsigne!t844Znat5Nat2Z9is_nonneg!t]<>pow_po!sND3pow!#7074True!#72=:pow!t'&!}`@3!sD@2!}`F8!sJF6!|#E4!sIE!t\G5!|PI5!#ERC2!t^E3!w}=add!zh+5Lists4List2In!|;=prod!|;?!sF$!#V_85False00C!sC77f_equal!sC86eq_indK!}9@!#8H/2!w$D5Psatz!xc8!sO8!xi?3Pol!#63A3!t6K2!u\N!#70I1!zQF3!y`E7!wb85proj!#Tw~2wa!tG83not!#N9Y5wview!s|88!z%%_r!#9@73and01!#H4~87S8HConv9stk_wmono!#:r9x!#Y5{!#FG$B!#_u&_transpor!#G_{Cells:!t;%size!#<-5;ZifyClasses;rew_iff_rev!sQB5mkre!#3[88!sh%fl!siEapp!#5h;3nat!#5g3!#KO+1!s@<2!tFB9and_morph!sOB6!to$!suC3inj!sI68ZifyInst7Inj_Z_Z!smB8or!tcIeq_iff!#Rb~!#Rb+!#`y%!#Rb$!w7,!#:r$7ListDef6Forall02!tb~!tb,6wv_ou!#CQ<3fs!sC>snd!#6P}3mrd!vDC!#=Y,!sG90!#t[~!#t[':RAUXV_CELL!#h~~!#h~%!#8$v6!#gE$4MM159!#lv'2wz!xO~8bytes_a!#7Wz3Arr4u64s!#j{~!#j{2:!#j{$list!|&~3le8!#Wm~onst6SECRET!#Hg<mul!#=q~eB!y6'!#=q,!#np~!#np'rdn_!#at&!#96@7!#=z%!#j3~!#j3+6so_dom".
Open Scope bv_scope.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* kitfix4 alias stage: Module OSp := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec expanded *)
(* kitfix4 alias stage: Module OTP := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8TargetPre expanded *)
(* kitfix4 alias stage: Module OAL := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.AgentLib expanded *)
(* kitfix4 alias stage: Module OSL := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws expanded *)

(* [comment removed for export] *)
Lemma rz_kept_hd {RCa1 : RunCtx}  : forall (R R' : bvmap 5 word) pc M mo T,
  (forall r : reg, In r hd_kept -> OP.getr R' r = OP.getr R r) ->
  (let g := fun k : Z => reg_get R (Z_to_bv 5 k) in let g' := fun k : Z => reg_get R' (Z_to_bv 5 k) in
   realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR (g' 1) (g 2) (g 3) (g 4) (g' 5) (g' 6) (g' 7) (g 8) (g 9) (g' 10) (g' 11) (g' 12) (g' 13) (g' 14) (g' 15)
                                   (g' 16) (g' 17) (g' 18) (g' 19) (g' 20) (g' 21) (g' 22) (g' 23) (g' 24) (g' 25) (g' 26) (g' 27)
                                   (g' 28) (g' 29) (g' 30) (g' 31))
                              bvmap_empty pc fc0 None M (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo) T) ->
  realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (OP.mkst (fx := OP.fx0) R' pc M (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo) T.
Proof.
  intros R R' pc M mo T KEPT H. apply rz_mkR. unfold mkR_of. cbv zeta in H.
  assert (IN : forall k : Z, In k [2; 3; 4; 8; 9] -> In (Z_to_bv 5 k : reg) hd_kept).
  { intros k Hk. unfold hd_kept. cbn [In] in Hk |- *.
    destruct Hk as [<-|[<-|[<-|[<-|[<-|[]]]]]]; repeat (first [left; apply bv_eq; reflexivity | right]). }
  rewrite (KEPT _ (IN 2 ltac:(clear; cbn; tauto)) : reg_get R' (Z_to_bv 5 2) = _),
          (KEPT _ (IN 3 ltac:(clear; cbn; tauto)) : reg_get R' (Z_to_bv 5 3) = _),
          (KEPT _ (IN 4 ltac:(clear; cbn; tauto)) : reg_get R' (Z_to_bv 5 4) = _),
          (KEPT _ (IN 8 ltac:(clear; cbn; tauto)) : reg_get R' (Z_to_bv 5 8) = _),
          (KEPT _ (IN 9 ltac:(clear; cbn; tauto)) : reg_get R' (Z_to_bv 5 9) = _).
  exact H.
Qed.

Section LEAFHDR.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
Context {rc : runConstT}.
Variable sp0 : word.
Hypothesis Hvsp : valid_sp sp0.
Hypothesis HATOP : ATOP = bv_unsigned sp0 - 8388608.
(* a worker port727 (): over the launch input, as RdTop (a worker's form): RdTop's hdr_cont is stated over
   inp / rdraw (its GPOST's AmbIn and file system are the launch's), so the leaves are too. *)
Variables (inp : ProcInput) (rdraw : EntryDraw) (tid : word) (content : list byte).
Local Notation stdin0 := (ModelAmb.amb_of inp (vdso_run_init (ed_vdso rdraw))) (only parsing).
Local Notation fs0 := (in_fs inp) (only parsing).
Hypothesis Htid : 0 < bv_unsigned tid < 2 ^ 22.

Let SP : Z := bv_unsigned sp0.
Let L : Z := Z.of_nat (length content).
Abbreviation GPOST := (G_post stdin0 fs0 tid).

Lemma SPr : 0x7fff80000000 <= SP <= 0x800000000000.
Proof. destruct Hvsp as (A & B & _). unfold sp_window_lo, sp_window_hi in *. unfold SP. lia. Qed.
Lemma SP16 : SP mod 16 = 0.
Proof. destruct Hvsp as (_ & _ & C). exact C. Qed.

(* [comment removed for export] *)
Definition WHD : list (Z * Z) := [(SP - 512, SP - 128); (0x22cf0, 0x22dd8)].

Lemma fm_ivs_hd : fm_ivs (hd_regions SP) = WHD.
Proof.
  pose proof SPr as SPR. unfold fm_ivs, hd_regions, WHD. cbn [map fst snd].
  rewrite !unsigned_lit by lia. repeat f_equal; lia.
Qed.

Lemma whd_disjoint : forall A n, 0 <= n ->
  (SP - 128 <= A \/ (A + n <= SP - 512 /\ (A + n <= 0x22cf0 \/ 0x22dd8 <= A))) -> disjoint_from WHD A n.
Proof. intros A n Hn H. pose proof SPr as SPR. unfold WHD. cbn [disjoint_from]. lia. Qed.

Lemma whd_write_ok : forall LB, Forall (rclient_write_ok LB) WHD.
Proof.
  intros LB. pose proof SPr as SPR. unfold WHD.
  repeat (apply Forall_cons; [|try apply Forall_nil]); unfold rclient_write_ok; cbn [fst snd].
  - left. lia.
  - right; left. unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. lia.
Qed.

(* [comment removed for export] *)
Lemma hd_transport : forall M M', rd_base SP tid M -> munch WHD M M' -> wmono (run_segments psegs rc_inp rc_sp rc_mb) M M' ->
  stk (run_segments psegs rc_inp rc_sp rc_mb) M' (SP - 6144513) (SP - 128)
  /\ (exists junk, rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M' (SP - 128) (main_cells SP junk))
  /\ (exists errv : word, rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M' RERRNO [C4 errv])
  /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) M' /\ rauxv_ok M' SP
  /\ pristine_in exit_ivs2 M'
  /\ OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M' (Z_to_bv 64 0x72f88) 4 = Some (word_to_le_bytes 4 tid)
  /\ so_pristine M'.
Proof.
  ltac2:(KReplay.run1z (kr_t_S8RdLeafHdr ()) [] "#,|pp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;S1:Q10Q11Q15!sH%;O1S1<pB1!t=$=Q1=g002]S1>p,4RCa1p,2rcp,2SPp,3tidf1O5Q!sD=2g004LS1?g005oS1@f3f2O3g007dS1Ag009Gg00:@g00;k!sl&O1g00=L!s4/>l!s4+O4S1Bf4f3!sm$@LS1Cg00@gS1DQ1Bf4g00BHS1E!tU$g00BeS1Fg00CCS1GQ!vQ4!s%'G!s54G!s;'!s2/!vy&HO1S1IO1!s$IS1JO2S1KQ!td&Q1F!ss$!wV$LO1S1MO2S1NO4Q!uC$ChS1Og00DBS1PQ!w[%QQ1Qg00DbS1RQ1Bf5Q1Ng00FGS1S!s{$f0O2S1TO4i204junkpB0120O2Q1CQ1OQ19!s%$!sc%g00H7S1Ug00IiS1Vg00JIS1Wg00KmS1Xf0!w=$MQS1YQ1WO1O3S1ZO4i214errv!t&$1!t&$g00N1S1[!wC$!s8'OTS1\!y'/f4!ts$!uX'QIS1]g00S:S1^!s],TjS1_Q1:Q1QO1S1`g00UDS1a!xG'W0S1bQ18!v_'!x%5G!s%1!sD/!s8%!x/&c!w`'d!wm/eO1S1f!s2%g!s,%h!sD,iO2S1jg00WVS1kQ!s%'g00X5S1l!sK%mO1S1nO1S1oO4g00XTS1p!x&%Y6Q1o!|#%O2O2S1q!{%$Z>S1rf4O1O2!s$/!};%!s+%f0Q!{D%:Q1KQ1N!t$$\0Q1Bf;!yk3!v%/3!u1's!s/'tO2Q1tO4!y$$Q!s%$!y$$=Q1NQ1TO4!yL,!sG1>!sG1!yh3?Q1UQ1Z!sE&!y0$!y$$?O2Q!xx2@!xx+]g00]QS1ufAO2Q1_Q1`Q!x[%BQ1jQ1oO4Q1qO3Q1?Q1@fCfBO3Q1AQ1BfDfCO3!{@$!v6$D!v6'!{S'!u0-E!uQ5!{w4E!u5'S1!{B/!u;&D!s3&!u>1D!u>&S1w!sD$]Q1^!sQ+!uB-D!uB2rfD!xZ?i226rb_tidpB1122i236rb_img!s6$3i246rb_aux!s6$4i255rb_mi!s5$5i266rb_err!s6$6f0!v$,@!v$'!uu3B!x+5!sG1C!sG1!v6&CO2Q1w!up$ufE!x12F!x17GfF!x1+HfG!x1/H!x1>I!x1FI!u:5!x-'H!x-8H!#4@+!x'&H!x'5H!x'4H!x'?!wy%!wo%!we%!w\%f0!tw$v!t_&F!{|5G!{|,Q1u!tY%!tV-I!vl7JfI!vl+KfJO3g00_=!#6I$a2S1x!~r4!s%tG!s%IcO1!s$9S1yO1S1z!sF;!s$KS1{!v_%2Q1x!#5f8!s%~!s%4L!tb%|!ts3}!s73~!s71!s$H2S20O2g00aN!yY&Q1@fMfLf2f1O6g00cA!s?&g00dnS21Q1@O1fMfLO4g00fSS22g00g1S23Q1xQ1Nf!|c%g00gKS24f0!#9M/|O1S25O2S26O2Q23Q!sH%!#9g4!#<g-2!s2-G!#E8%O1O1S27O1S28!uR7S29O2S2:Q!zz3!sp/!s%$!sf'S2;!si3<f0O2S2=!}U%S2>g00ggQ1@f1!s{$3O1f1g00iUS2?!s:,g00kSS2@!}F$O1!~h$!|Pn!|%;2Q1y!v#5!s$SS2Ag00m@S2B!u6&!{p$Q!s5+!u?~!u?&!}zdO2S2CO2S2DQ1Yg00neS2EO1Q1PQ2E!wf$oQS2FQ22!s3%oS2G!s3&10MS2Hg0111S2I!s;'1\S2Jg012;S2KQ2Kg012[S2Lg013;S2MQ22g013fS2N!s1%4IS2OO2S2Pg014gS2QQ!sA$!y9'O2S2RO4g015NS2SO7g015nQ!t@&Q2LO2S2Tg016Pf0f2g017BS2Ug017\S2Vg018<S2W!#8&$!s6%\f0f2O2Q2WO3dg019HQ22Q2Of1O3O4S2Xi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9!xc$O!u#,f0i2:7__arith!sI$:i2;1H!s1$;Q!{U,2DQ2U!u}%9gS2Yg01:GS2ZQ1;p,7contentO2S2[O1S2\!u:&2p,1LQ2\O3S2]eS2^Q2]!sn+:gQ18p,3sp!}G$_!sZ,2SPQ2_O3S2`eS2aQ2`g01;QS2bQ!t-%c!u>&2\O2S2dg01<6S2e!{+'!#I<$2f!s6'I!s6%gO2S2hQ24!sa$fO2S2i!so'gO2!s?%g01<^S2jQ2f!s<$S2k!#=[0S2l!s['!si$mg01=;S2ng01=WS2o!s`%f1O3pB0000i2<2HapB012<S2pQ2mQ2n!si'!t'/!sF$q!xO$2Q1YQ!{E11>;S2r!vY%>YS2sQ22f2O2f1Q!{\&O4S2tQ!{\,?7S2u!z=,JQ!{M$Q!{H$?[S2v!sB7Q2H!s=9!{v&@?S2w!s1&bS2x!tz$3O2S2y!{t'MO2O3S2zQ2QQ!sG&2!|/+{O4Q2SO7S2|g01AES2}!tUTQ2{g01AiS2~Q!t[$Q!tK+25O2S30O3S31!t8'32Q!ubVQ2{Q2~!s}'9O2S33!sx+4!saB!s[%<O2S35!u}$!um+36O7S37O7S38O7g01BPS39Q2KO1!tt<|Q!vCVg01C2S3:!uA'RO3S3;Q2QQ!v8+!v5X!sj&!v&'Q36O7!s$$8Q2TQ2X!#48$!#4+$!#3{$i2=4__x1!{i$=i2>4__x2!s4$>!{T&!#?O%Ef0!yU$S3<f!#Hr%24f1!s?%!xI%=O2S3>!#?L%1!w_&?!|]$!sZ$S3@!#=p$!sz,1!sz&Af2O2S3B!#=R$g01CUS3Cf!#7f-3D!sW%!t:%E!sl+3D!t8$!t5&!sm$F!#IV112=!s+$>f0f8!#Yj$7O3!#6R&?6__sat2!s6$?i2@!s6%!sF%@i2A4cstr!s4$Ai2B6heq_SP!s6$Bi2C5heq_L!s5$C!#7B$O4!#7D1!#6Z$aQ2`Q2cQ2dQ2hQ2lQ2pQ!#3Z$!#3W1Q!#3G$!uk$G!#3;&!y~W!}2$QQ2y!yk+!sSC~Q!zT&y!zT$!s^&O7!yV;!yN%!u:$CQ1xf0f0O2!#E;$3C!#E@%3!#N6&!wP%f0f8O1!wC%!w9%!w/%!w#%!vu%!vl06!#7F$i2D1!#7Q$D!tp$>Q21Q1@f1!xW0D!zt'2g01D2S3Hg01DIS3I!s<%O2S3Jg01DiS3K!s9%f2f1O4S3LQ1uO3S3M!uB&3!{N$24f1f!#Ef$3N!{B&!#3{$Q3FO2S3O!zF$_Q3JQ!sx'!#C9KGQ16O1S3P!#B:<S3Q!#H~9!#^a3!sm5S3R!s3/SO4S3T!tu+f5f4O4S3UO3S3V!u=CGQ!ss1W!u\7!#GC-GQ27O1S3X!sX'Y!se/Z!s,%[O4S3\Q3UO3!tO:GQ!sR']!s6&!t:,!uy1!t8'!s$1S3^O4S3_!t2$S3`!t5<!s};!uK2!#_y&!s$;S3a!v8=2Q1e!sY7bO4S3c!u}?!tk2g!sf1d!tA=f!sJ'!tG-S3fO4S3g!t?E!vw%!sa0h!{EOd!tv1iO1S3j!s2%k!s?/lO4S3m!t^K!sa0n!ur93jO1S3o!tN1pO4S3q!t5H!sk%!sf2r!ur:GQ3i!sJ'!y6-S3tO4S3u!uNK!sa0v!sE3!zY3!sA5!s2%4!sf%w!so'xO1S3yO1S3!#OP'S3{!t9,!s7%|O4S3}!v9M1GQ!sk5~!u&:!zy-!tS'S40O1S41!si242O4S43!}d%44!#6[HGQ!sn%S45!sq/6!t\3!sE17O4S48!wbJ!wC,!s/-3!#UW,S49O!uA2:!|8L!t4'!w{'!s$=S4;O4S4<!u,$g01EIS4=!#c^0!s$'Q1C!#XZ%2Of4!#:j$4Q!#MV$1F!#tt$4>O2S4?O2O2S4@!sH&6O2S4AO2f2!v3'!#9',6f5O4S4B!tL%fS4CQ3JQ22!sN$!#<T%Q22f0f0i2E1pi2F1zn200112E00012012F12Fi2G1epB012GS4D!t207f6O4S4Ef0O6!#Q0$Q3Sf6O3Q!t<=1!t27!t,'F!t,08f!xi$Gf1!t,,Qf8O3S4H!s6,9!uX$FCS4!t6$3QQ!#@u,9!vm%9f:O2S4J!#S#&Q3Sf;!#j;%!w@';!sQ%;Q!w,%!s2%26!#Ex1<i2H2lo!u#$H!sc&!tc$!sW$8f9O2S4K!t6/:O3S4LQ!tl&S!tl+Q3Q!tB+f0!xw4<!sA%<!t]&S4M!s5%!t`%S4N!t]'I2hi!t]$I!s~,!ud$OQ24f:Q3S!uE%!#FiAeQ2fQ!y}%PQ!#U+'4>!#U+&!tV$!#Tt/4Q!#T7%!#T_$4>!#T_+!#TY%4R!#TY/!sh0!sF$S!#H1-p-0!y?+!vD$VQ2Eg01F_S4Tg01GKS4!#XG%H4S4V!s1&]!s-%I>!#KH&4Wg01I\S4X!sl$kQ1oO1S4YO2O3Q!sh$Q!sA&oO2S4Z!s:1mO2!s71kQ1lO1O!s6+lO2O3O3S4[O3!z9$JES4\O!#J='O3S4]!#JB+r!uD$!s+%sQ22f4!}g$!#Vo'f!#Jf&3O2O4S4^!#Jh+u!#U,YK1S4_!#V6&4O2S4`!#SB&4aQ!#S1'!t,:!#L-V!#T[$AO2!#WW,G!wV+b!tL&g01KXS4c!sp7f6O6S4dO7S4e!tq}3QO2S4f!#N+S!sd&SO2!vg+gO7S4h!tyD!t&?4bQ4_!#Yu%4`!#d8,~O1S4i!y~$!t='j!t8,}!v3mP!v$0S4k!v'Fg01L<!xd-fO2Q18O3S4l!#Q>,!vrF!#\e${Q30!#Qx,O8S4mO8O8!#X[<!#R'$!#XK$i2J4__x3!s4$Ji2K4__x!#z@$Ki2L4__p!#Y'$L!#3d3_Q22f1f!~%$n!#6v&Af3O2f5O2S4o!#6M+!#8]%!xp&!sb'5Q1Ef6Q!wo%S4pQ1CQ!#=2&1Ef5Q25O!#X/,S4q!#zh1!#XD1!s+$J!s+$K!s+$Lf0Q2CQ2_!#m|+!#Xd$Df6f8f9p,5HATOPO9!#TU4i2M!#Xn$4!s6$Mi2N!s6%5!s6$N!#Tu:!#7`$f;f0f1O7!s4$!s:':f0f6!s:'f0!#Us%!s0-i2O2IN!sF$Of0O1!#C4,\Q4B!#CE/_!s7$S4r!s:-c!sK3g!s73m!s73q!s73u!s73}!s7243!tH&s!s:-8!sK3<!s7%!#C9;!uP0E!uP3EO3S4t!uP1E!uP3E!uP3E!uP3E!uP3E!uP3E!uP3!tH$u!uP1E!uP3E!uP<!#?h/6!{\%6!#AG,6!#?e%f0!uu-G!#Cv-4DQ3\!#CI+9f8O4S4v!#DP-[f8!sX0F!sX0:f9O4S4w!#C{-W!#A{$x!s6,;O3!#B0&WQ!#Cv,!#B/'<O2S4y!#Bf+[f=!#Cv1=!sQ%=!#B?'z!s5%!#Cy4!#Cs0Wf:!s`%:f;O2S4{!t3/<!tf,[!tf+Q3W!t<+!#Cp5!#BA$f>!w-->!#Cm'|!tQ-!#Cg'W!uU%}!#D@$3[O!#CgE4PQ4QQ4RQ!#BS@!#@I,!#?qD!#?4D!#=c~3W!#?V%!#:^+~!#=cM[!#=c+50O7S51!ty+!#9xN!#9p$!#9h$!#9`84nQ!#9C+W!#9C,!w~%!#8elF!#8eD!#8[$!#8QG=!#8Q5<f0f8!#8Q>!#8K7_Q4GO3S52!#5h0G!#5h2G!#5h2G!#5h2G!#5h2G!#5h2G!#5h2!tH$3!#5h0G!#5h2G!#5h<!u=0vO3S54!u=1v!u=3v!u=3v!u=3v!u=3v!u=3v!u=3!tH$5!u=1v!u=3v!u=:!#3u/!#Qa&!#5N&56!s5%!#8$2_Q4wO3S57!#8'0_!#7Q+;f:O4S58!#8'-^f:!#8'2!sX-<f;O4S59!#8'-]f<O3!s3,=!#6@+]Q!#8$,!#6?'>O2S5:!#6s+^f?!#8$1?!sQ%?!#6O,?!#7}C]!#Sx'f=O2S5;!t0/>!tc,^!tc+Q3]f?O2S5<!t0$!#8$5@!sx%@!tW-@!#8$&5=!#8$6]!#8\+3^O!#7}~!#7}~!#7}`]!#7}25>!#7}M^!#7}'O7S5?!#7z~!#7z&]!#7z,!w{%!#7zlH!#7zo?!#7z5>f0f:!#7zSc!~|$!#5O0w!#5O2w!#5O2w!#5O2w!#5O2w!#5O2wO3S5@!#5O0w!#5O2w!#5O:!u#/58!u#2!s72m!s73q!s73u!s73}!s7243!s7$S5A!u#0!sK2<!s7%!u#5!#3C/!#E<&!#3C,:!#7K3cQ59!#HM2c!#6n+=f<O4S5B!#7H-b!#E{$!#7H-!sX->f=O4S5C!#7H-af>!#7H+af?!#5c+aQ!#7H,!#6u&f@O2S5D!#6>+bfA!#7H1A!sQ%A!uR-A!#7HCa!#5r'!#6u$E!t0/@!tc,b!tc+Q3a!t9+!#7E5B!sA%B!tT-B!#7E'F!#7E6a!#7y+3bO!#7E~!#7E~!#7E`a!#7E1!#7BMb!#7B,!#7?~!#7?&a!#7?,!wu%!#7?lJ!#7?oA!#7?5@f0f<!#7?Sg!~p%!#5,/9!#5,29!#5,29!#5,29!#5,29O3S5G!#5,09!#5,29!#5,8!tl0!#Zp2!s72q!s73u!s73}!s7243!s7$S5H!tl1!#Zp25!#Zp6Q4N!#6L+gQ5C!#6L2g!#5r+?f>O4S5I!#6L-f!#DJ$!#6L-!sX-@f?O4S5J!#6L-df@!#6L+dfA!#4g+dQ!#6L,!#4f'BO2S5!#sX,f!$e0'!#4v&C!sQ%C!#4v,C!#6LCd!#4y'fAO2S5L!t0/B!tc,f!tc+Q3d!t9+!#6L5D!sA%D!tT-D!#6L'M!#6L6d!#7$+3fO!#6L~!#6L~!#6L`d!#6L\f!#6L~!#6L5d!#6L,!wu%!#6LlL!#6LoC!#6L5Bf0f>!#6LSm!~p%!#4M/C!#4M2C!#4M2C!#4M2CO3S5N!#4M0C!#4M2C!#4M6!tY0I!tY3I!tY3I!tY3I!tY3IO3S5O!tY1I!tY3I!tY4Q4|!#5~+mQ5J!#5~2m!#5L+Af@O4S5P!#5~-l!#C$$!#5~-!sX-BfAO4S5Q!#5~-h!$sT$!s3'C!#4A+hQ!#5~,!#4@'DO2S5R!#4t+lfE!#5~1E!sQ%E!#4P,E!#5~Ch!#4S'fCO2S5S!t0/D!tc,l!tc+Q3h!t9+!#5~5F!sA%F!tT-F!#5~'T!#5~6h!#6Z+3lO!#5~~!#5~~!#5~`h!#5~\l!#5~~!#5~5h!#5~,!wu%!#5~lN!#5~oE!#5~5Df0f@!#5~Sq!~p%!#4:/J!#4:2J!#4:2!s718!s73<!#3m%!#470!tC0P!tC3P!tC3P!tC3P!tC3P!tC3P!tC2Q5=!#5R+qQ5Q!#5R2q!#4x+CfBO4S5U!#5R-p!#B-$!#5R-!sX-DfCO4S5V!#5R-nfD!#5R+nfE!#3m+nQ!#5R,!#3l'F!#3l$!t='G!#5O1G!sN%G!#fq'W!s5%!#5RBn!#4#'fEO2S5X!t3/F!tc,p!tc+Q3n!t<+!#5R5H!sA%H!#5R,H!#5R'Y!#5R6n!#6-+3pO!#5R~!#5R~!#5R`n!#5R\p!#5R~!#5R5n!#5R,!wu%!#5RlP!#5RoG!#5R5Ff0fB!#5RSu!~p%!#3|/Q!#3|2Q!#3|2Q!#3|2Q!#3|2!t00U!t03U!t03U!t03U!t03U!t00Q5F!#5++uQ5V!#5+2u!#4R+EfDO4S5Z!#5+-t!#A4$!#5+-!sX-FfEO4S5[!#5+-r!%2{$!s3'G!#3G+rQ!#5+,!#3F'H!#5+-t!%/r$!#3S,I!sN%I!#3S,I!#5%Cr!#3V'fG!t,1H!t],t!t]+Q3r!t6+!#4~5J!sA%J!tQ-J!#4~'\!#4~6r!#5Z+3t!#4~~!#4~~!#4~ar!#4~\t!#4~~!#4~5r!#4~,t!#4~qR!#4~oI!#4~5Hf0fD!#4~S}!~j%!#3c/V!#3c2V!#3c2V!#3c0!su0Z!su3Z!su3Z!su3Z!su-Q5M!#4X+}Q5[!#4X2}!#3~+GfFO4S5]!#4X-|!#@:$!#4X-!sX-HfGO4S5^!#4X-v!~l$!s3+I!~y,vQ!#4X,!~x+J!#3Q-|fK!#4X1K!sN%K!#3,,K!#4XCv!#30'fI!t,1J!t],|!t]+Q3v!t6+!#4X5L!sA%L!tQ-L!#4X'_!#4X6v!#54+3|!#4X~!#4X~!#4Xav!#4X\|!#4X~!#4X5v!#4X,|!#4XqT!#4XoK!#4X5Jf0fF!#4XR43!~j%!#3P/[!#3P2[!#3P-!sb0]!sb3]!sb3]!sb+Q5T!#42'43Q5^!#42143!#3X+IfHO4S5`!#42,42!#?F$!#42,!sX/JfIO4S5a!#42-~!~F$!s3+K!~S,~Q!#42,!~R+L!#3',42fM!#421M!sN%M!~_-M!#42C~!~b+fK!t,1L!t]+42!t]+Q3~!t6+!#425N!sA%N!tQ-N!tQ,!#4/3~!#4c,2!#4/~!#4/~!#4/a~!#4/1S5b!#42L!vT$!$4z+c!#45~!#45&~!#45+!w{&!#45lV!#45oM!#455Lf0fH!#45S8!~m%!#3@/^!#3@+!sO0`!sO3`!sO&Q5Y!#3g+8Q5a!#3g28!#35+KfJO4S5d!#3g-7fJ!#3g2!sX-LfKO4S5e!#3g,46!}{$!s3+M!~0,6Q!#3g,!~/+N!~`/7fO!#3g1O!sN%O!~<-O!#3gB!tR$!~B%fM!t,1N!t],7!t]+Q46!t6+!#3g5P!sA%P!tQ-P!#3g<46!#4@,7!#3g~!#3g~!#3g`46O!#@pZ!vQ$!#@p~!#@p146!#3a,7!#3aqX!#3aoO!#3a5Nf0fJ!#3aS<!~g&=!#3N/<Q5d!s<$Q5\!#3;+<Q5e!#3;2<!~a,MfLO4!#38-;!#=[$!#38-!sU-NfMO4!#35-:!}I$!s3+O!}V,:Q!#35,!}U+P!~-/;fQ!#351Q!sN%Q!}b-Q!#35C:!}h+fO!t,1P!t],;!t]+Q4:!t6+!#355R!sA%R!tQ-R!#35=:!#3f,;!#35~!#35~!#35a:!#351S5f!#38M;O2S5g!#?y,h!#3>~!#3>&:!#3>,;!#3>qZ!#3>oQ!#3>5Pf0fL!#3>I4=!~r$_f0n010!s#%!sE,n21!s<'211000!s'$!sF01!sF~!sF~!sF~!sFd!#3x/3!zG%3!#3x,3!#3x%f8f4g01L_S5iQ4@Q4Af0O3f7f4!#3m\!{},!%PI3t!%+UC!#3'8!%&\94O6S5jQ32!#>I,!t#:3!sH-v!t2O5O6S5kQ38O7!#30OLi2P4__p!%WV$P!v61Cf2Q3>O2Q3OQ23f5Q!%WW$3Q1Ef!%\z$O!%ow&3!%V?-3O!#cp%!#3J?L!s+$Pf0Q!%q;$=O2Q4zf=!#3C$9f:O6!#37XO2!#<=%_Q1<fUg01M:S5lf4O1O1fVQ!s1'O3g01NXS5m!sQ%g01O1S5nQ1B!sL,3Q39!&3L$5oO3O1Q!sT'Q!sO-5!sO$!sG%!ud%!#<<%!tP$!sI+1fW!s1+O3!sp3W!sp3!sG86!t94!t4&WQ1bQ18f6O2O1!sG$f!sA'XQ5lf7!tO$Y!s1+!tO5ZQ5lf8!tO>!sG$9!sG-S5p!tR%g01OnQ1<f[!tT&9O2S5qO1S5rQ1<!tV&0!s]$i2Q1!%=:$QfBf;f:f9f8f7O5fZQ5qO1f1O6i2R2_H!sK$Ri2S1E!s1$Sf1f0O2n20!#3R&12!s/&i2T2a0!xn$Ti2U1R!s1$Ui2V2Hf!sc$V!s+$!#@E$O!s+$D!s+$I!s+$H!#;f+3MQ3NQ3O!u'&T!uH&3O2S5s!vy&!#;i9D!s+$I!s+$Hg01PLS5t!&'i%O!&'i=P!&'i0S5uO2S5v!sP'!&'o,P!&'o0S5wO2S5x!sP$[!t5$O2S5y!s6$!&&B0O!|f$O4S5z!sD$]Q1^!sT%{!zi'!&&N&O!&&N/S5|Q1rfOO1O2S5}O2S5~O2S60O2S61O2S62O2g01Pg!t>&fP!uc'fE!%`TM!#4#%!#742!%`M-!#C9r1{!#C91!#6]:3O6S63O7S64!#7G+!t-?5g!s~$!%l+01JO2O3S65!#Cl&!#7NF!#CF&!#;n$1{f0O!%c^$66Q1xQ4;!%g&%JO2S67!#J?/=!#B~+0!#6T$:O3S68!#6U9!#6I5f4O8Q5tQ5vQ62g01RVS69Q1QQ5uf@g01S0S6:Q1BQ1@!xd%NQ!&B0&@O2S6;f?f5f4Q2?Q1NQ2Yg01T`S6<Q6;O1O1S6=!y70g01VHS6>!#>P$Q2YQ!&>i,!s%~!s%~!s%C4!%``%S6?O1!s$~!s$VS6@O1S6A!#=n%O!%T83H!sR/BO2S6Cg01W3S6!%gi&1xQ22f0i2W1x!{4$W!s9%!%J5$WXS6EQ1x!#7}$O1i2X1y!sM$X!sS%S6F!xv$O!%|D$Q2OO2S6GQ6AQ6Bg01X6S6Hg01X[S6I!#7h+2Y!s%$2f!#EW$W!s1/6I!sr'Yf0O1O2!t8'JQ6@Q6B!sD&6BO2O<O<!#DK4!%J:$!#4B+!#3l?!%CJ$N!sx+!#\6&!~T9Q6Cf!#:b$:O!%>Y$;!w@&6=O2eg01Y:S6K!#Af$Q1NO!#mq'CQ1N!sK$S6!#zX$Q23Q1xQ6L!#Bv,!sX$!#TJF!%piA!#78-!ut@!%{i$z!ulB!#5B$!yD&3<Q3<!#Va%=f!#4d$!#O3%!%oPH3O4O:O4Q5tQ5xQ61Q69Q19Q5wf;Q!#4Y0UQ1VQ1WQ1Xf;O1Q!&Nj+6Mf:!#4d'UQ2YQ6<Q6M!{M%N!v[1!#4Z/oO1S6O!|=04O1S6PO2S6QQ!{|3!{w,!{M+6GQ6OQ6PQ6HQ!{8LJQ1oQ6P!zx'PO2O<S6R!z{p!u9$S!z~DQ!z~;N!z~&TS6T!z~'U!z~0U!sK$S6U!z~0U!z~0U!z~%S6V!{%=6>!s{-!#4_'GQ!&QC,6WQ6OO2S6X!t:$S6Y!t='X!%|`$6Z!t@&6WO2S6[O2S6\!t|/6W!v1&]!sh&^!sh']!sh&_Q!s]%`O2g01YnS6aQ6YQ6\Q6^Q6`!x{A6XQ6]g01ZWS6b!xt-!#Ey'C!xz:!s1-!sJ$!s%$!%Z6%[!|r$!s1%`Q3C!#6t%4O2i2Y1m!s]$Yi2Z1n!s1$ZS6c!u^$W!yo'WO2!z\'ROBS6dQ26!s%$!#6N$!u~$eO<g01\DS6fQ6ZQ6[Q!v$$!ueFQ6dQ29!s%$!sv%!ve$g!sv%lS6h!sm$[Q2Up-0!v{$O3O6O6!#Dwm!#Cc-!#E&U!%~5%N!vK'S6iQ6SO3S6jQ!&,nc!sj&3!#nIG!&0d$6i!#b+'!#EBQ66!{Q&6]Q3EO2Q6`!#E/6Q!#Dy<!~^&!#7B/!|M1!~K$k!~K0k!~K%!xJ$2eQ6Ve!#7u/yQ60g01]R!&I/,PfOf9f5Q!#GG+FQ1}O1S6lf!&%}+QO2O2f3f1!#KUP!s%+Q!}3/1VQ2EQ4T!%bh&V!s+$WQ4ZO!%cI1nO2S6mQ!%bk$Q!%bf0!#iMM!#gjB4_Q!%a{+6n!#iz{!#M297O6S6o!ttB{Q2~Q4f!#uj4!ts;j!#^GY8O6S6p!u9;!&;2<34!sx;9O!&7i'!#kM_B012Pi2[4__p!%^R$[i2\4__p!#T{$\!z0=_Q22f0f!y\$oQ1Cf7!#_Z$!{?%Q4pQ23f:Q!#`,$5Q1Ef4!#`,%S6q!#`0%5!|k$f;!#`$7!#`4<!#lX/!#`@$!s+$[!s+$\!#`L$2<f8!#=<$1N!s0'6l!%FL$!#m00!&8J&4f6f7!#m0'<!#3M:!#3K4!#I#%!#Zf$Dg01_ES6rQ3Jg01_fS6s!#W''O2S6t!#wZ'Q26Q1NO4S6uQ1VQ3!%zD,29Q2<O4S6vQ1YQ3JO1S6wO3Q!#3Z&g01aRS6!#K~%Q6uO3!#3b'g01aoS6y!sB-!#dD,1Q6l!v+%4;f1!wV%zfH!#[X%S!#[X/!#Da$KO2S6{!#4z&!$7t$S6!$E`,1K!#5-+!#IF$S6}Q1C!#bv71!#`[-1OQ1;!s%$!#cs%bLS6~!#b7'2!#4D$pQ1;f0O2S70O3i2]1b!w0$]!yK012DO2!t@3U!#da+!t@%f0Q!uA%!u6%!tu8Y!tuBQ!tp%Z!tp,70O3!ta<!t;AZ!t;I[!t;G!u?88!ut2!tY=]!tYI^!tYIi!t,3\Q5lf;!t,D!tT$<!t,4f0f;!#P2Q2!#pUm!#@i@1Q2!&JO,!#9mF!#Q8'S71!#9p-!tLV6!&Ku0Q71!#B8I!&I@&!#A9%=!&@f'Q3<O!$&Z&xQ67!$K0,A!xW2!#7=%f0fB!#6C$A!&Gg&!#67HO3i2^3ST!#:/$^i2_3_H!#HX$_!#jx<!sF$!#|7$R!sL?212;i2`4Hout!sT$`!#7O-Q!#7?,Q6uO3eQ6rQ3JQ6tQ6vQ6w!v;,!#6g+v!#6g,Q!#6b+v!#6b%6z!#h+d!%~;%!#Rv$f!s6'3G!&V5-O4!{/D!&SFV!%|x$HO2S72!$+6+6!$|@+!#h0F72!#B1K!||X3!t30!sSA!u=%35!t`563!#AnI!$-''!&jD%!#<,,!$3i+xQ29!|N,2!|N$f3!#@T9Lf0Q5pf9f7f8!#K[%!|=H!{%CvO3eg01ck!{'%O2O6O6g01dL!{<&1@O3e!#j\%zQ5~Q1O!{#&1O!z=$2!zE&!s-$OQ2VQ2V!sK-C!#rP%Tg01dmS73!#]E$g01f]S74g01hAS75f3O1!#]T/76!'+V%1imS77!si$f3g01kQS78g01m1S79f2!~&$3S7:O1S7;!#?k$!sU&!&PF+5O1S7<O2S7=g01nhQ75g020G!}+&O1O1S7>!#@P+!$1w/O2S7?!s@%!#4^$3!#Y9,f3g021nS7@Q7<Q2YQ2ZQ19Q7:O2O1O2S7AO2Q4?!sX'!sg$Q7=!sh/!tq%6O1S7B!sS0Q2O!#@Q$C!y\%!$,#$O2O2S7D!s/'E!s/%i2a3rnd!xQ$aO2i2b1r!s3$bO2i2c2vs!s4$cO2i2d2a!'$o$d!#v[2P!#v[%f8!xOUVQ73Q!w|&!wH&Vf3Q!wZ1VQ7=Q!w0$!u/'!u$'!t{'!tu'!tLRWQ!yp'Q74Q75!$%Q$!yf,!tS/Wf4!te2W!te+1CQ!x[14!wq/4Q!x>,!wI'!u=?!v~3T!v~'0!uJGY!uJ36!uJ=Yf6!uJ2Y!uJ=6!uJ/6!uJL!tz?Z!tz37!tz=Zf7Q78Q79f3!}t'FO1!sH0!u2=7!u2/7Q!}-3F!}-%!uGG!wc3X!wc,!uY8\!uY39!uY=\f9!uY&5!uY'G!uY1\!uY=9!uY/9!uY4G!uYG!u66]!u63:!u6=]f:!u6&6f2!u6%H!u61]!u6=:!u6/:!u64H!u6E!wa3\!wa-!uH-_!uH3<!uH=_f<!uH&8f4!uH%I!uH1_!uH=<!uH/<!uH4I!uH?!t},`!t}3=!t}=`f=!t}&!yY$O3S7J!t}1!#ir$Q!#:u$K!u/:!#9_/=!u/4J!u/1!s_,Q7K!s`/1Q!#:951O2S7L!#@L$!#:9+!uo/!x31`!#5S,!v-$b!v-3?!v-=cf@!v-&<f8f4O3S7M!v-1c!#7G%!v-$N!v-:@!uL/@!v-4M!v-=N!#8V1!v-+4@!um3!t`'dfA!u&&=f9f5O3S7O!u&1dQ3Cf5!u&&P!u&:A!tH/A!u&4O!u&=P!s`/5!x275!#EU$5!x/6!x,3d!x,,!u3%ffC!uU&?f;f7O3!uR1gQ3Cf8!uR&Q!uR:D!tp/D!uR49f@f<f8O3!uZ=Q!sh/8!uZ-56!w\9h!#6T%!tf$R!tf:E!s|/E!tf6Af=f9!tf?R!sh/9!wB7!&UN&!wB4!w@3h!w@3jQ3Cf;!u9$!u6:H!tL/H!u66Df@f<!u6>!#5>$!#U&-!s8%!{],M!u#-69Q!#J2Vo!#Da4o!#Da3o!#DaK!#FR$fIQ69!tTOn!#452L!#45<nfL!tm2n!#9+<L!vZ/L!#DiQfE!vt$!u&:m!u&3K!u&=mfK!}^&G!#?r&S!}a1m!u:=!#8U/K!y_4S!#BMLfA!y=-!u>'l!u>3J!u>=lfJ!u>&FfB!u>%T!u>1l!u>=J!u>/J!u>4T!u>Ef=Q5t!u,&k!u,3I!#Qt2U!tf/kfI!u0&EfAf=O3S7VO1S7WO4S7X!sN-Q!#=<$<O2S7Y!u@$S7Z!uC5I!uC/I!uC4V!#4D<Y!s`/=!~,/z!uf,S7[O2S7\O2!$31+l!uj%7Uf9fQfPQ2?Q73Q!$2r$7U!#SG$]!$2r<6?O1S7^O!$2r&!uY%_!$2jI7^Q7<!$2jQ6?!v3$UQ22!#4v$<S7`!$2jn!u9%a!$2jB7_!$2j+i2e2H!s4%e!v#']O2eQ!$2k'7!#VZ-!w7$]O2S7b!$#F-7b!$2k-7!$Vd%S7c!$2kR!&mF040O!$A/27dQ7^O2S7e!$/=$7f!tQ'e!$-V$7g!tT'dO2S7hO2S7i!u80d!vF&j!sh&k!sh'j!sh&lQ!s]%mO2Q6aQ7fQ7iQ7kQ7m!y3A7eQ7jQ!$2u^6c!tm$d!y;'dO2!z$&7`OBS7n!$26%6eO<Q6fQ7gQ7hQ!u#$!tiG7n!$1~%6gO<Q6h!sc$h!$1n%7h!$1n2b!#=2+IfEfAO3S7oO2S7pO1S7qQ!|Y+7p!#\G$r!$mRA!$2V~!$2VC!x~%sQ7aO3S7t!$2Vd!sj&!$2VN7s!$2Vc7j!$2V$7mO!$P_@Y!#o%/!$`,/i2f!&]l$!$`U$fi2g5cstr!~f%g!s+$!$3-6e!|T1!~f$u!~f0u!~f%!yb$2eQ7c!$3-%Q5tQ7XQ7\g022KS7v!#7j+fIQ7Wf5fQQ2?fI!#9&&;Q7WO2O1S7w!#nICb!sX'8Q7o!zH%xO1!z]-xO1O2!{60JfFfBO3O2S7yO1S7z!sT-y!si%{!{3;!{0Y4k!$s;+k!xiCS7|!yx$CQ7L!xS/S7}f0!vA-8Q79fPfLfHO!'9>$1f6O2!xe;!x['h!x[$!$I1$h!xa/!x_6!$LB&!#=w3wO2S7~!xk0~!$h8-I!#8R$!x'C7qQ!#3=?!$lzu5j!$]-Xy!#z?05k!#ry0|!$lJN!s+$!$lB5!w$$f0f1O!&u0$2Q3B!$2]9!$kk,!w]'S!#Ml5OfKfG!#Ml1S80!#Ba-3CfG!#Mo3G!#Qn-WO2S8!sf%7?f!$\5%:O5!z$A!yqA!~w$9!~w$ZQ7[Q!~r/Q7YQ7>f1!~s$Q7Y!{Y->O2S82O1S83!~wF82!~g+83O2Q7zQ!~7>7|Q!|o$83!|UE!s+$!|LK!#Fd0Q7Y!t\$S84!|N/84!#A{/Y!|Ol!|U~!|U85k!$@6;d!}1^!'Ox'7aO3S8!#{S&Q6o!#<>%7!$g#H!$XK$8!$fiO!}m1B012[!s+$!$>X6!~#&f3Q1Cf4!~1'Q7K!&uy$!xE&1xQ3AQ3Cf!#J&%2!~EA!s+$!$=p+81Q80!#N;'S!}N%G!}N'7!zyF!}NBf0O4!s$/!ud$;i2i2A!#Q3$i!$-VAei2j2A!&y<$j!sREk2C!sR%k!sRC!s+$a!sL712W!sx-l4aux!#yg$l!sTEm5aux!#z0%m!sUC!s+$d!sL=Q5tQ5{Q5}Q!#Iw+HQ3JQ3LQ1^O3Q3!&5',!'6y-4f3O4S86!%GT-!$AC'3WQ29O4S87Q!sH:2<!'>=8!'mb388O4S89!sn;!'=s2!s/$!'Kg-!sk%:Q3[O4S8;!sn3_!s7243!t8;!'>C2!'Jk&!'>l38<O4S8=!sn%!&%Q1!$x\$UQ!$xR'f1Q3V!%dZ0TQ4!&T}/Sf5!%>D13TQ4E!';:07O3Q4H!%V~&!';$/8O2Q4KO2Q4L!tN&\!$z+%:O2!$z%2!%V_3Qf7!#e@$7f8!u9'!td%9!%=g'!':R'!'9H%!$0u&!t;$]!t;&;!t;+S8>!t8-!':3,!#fR'!'&d$f=Q3QQ3Sf:Q6K!zA-T!wf0\!s73_!s73c!s73g!s73m!s73q!s73u!s73}!s7243!s738!s73<!s7%!&MU4!y3&2U!uX%O2O3!}<'TQ1uO3e!$k3m!#Ij9!%>#,h!#9^B!yt+Q3Q!$<J+3SO2S8!#kk+3Q!$@-,!x?$!#9--f0fAf7!#@I/!$6KA!$YmS!v$Y!#>4963Q4gO!%5pC!#>[C~!#T5+S8@Q5jO7S8A!#SgIB!#HY01Cf1Q!w8$23Q3?f3O2S8!#HS4!%5:/2<!#ui$!wf$AO2!wL$!$:qM!'`T&f:!%AA59f0f5!%MYR87!'Nx189!s73;!s7+!'[=$!'P]-8=!sC%!&9;:87!'1q189!s73;!s7+!'3t$!'2X-8=!'2G4Q!#50$!%5C&5!#50'!%OQ'87!'0S%!#8#,87Q4G!#8#,29!#7\$!#8#,87Q4v!'/>09O3Q4x!#6g&!'/1/:O2Q!',s,29!&vf&1<f^!tj&<!#81EWf9O2Q!'Lj,29!'0M,29!#8'&!',d$!#8'/_!t5&=!#8',C!#8'6W!'MT+29O2O2f?Q3WQ3[f<Q6T!vT&3TQ3\!#6d/\!s7$S8D!s:-_!sK3c!s73g!s73m!s73q!s73u!s73}!s7243!s738!s73<!s7%!#8-8S8EO2Q6KQ8DQ8E!#8:&\!'JI$!#8<&\!#8<$S8F!#8?~!#5=>4~Q8@!#5=,51!#8[MW!#8[$!$40,W!#8Q,[!u}%G!#8T1C!#8T~!#8Tu!v=0!#7`_!vG$!#7VEC!#7V%WfCO2!vN$!#7VV<!#7V5;f0f7!#7VS9!'>p18;!s7+!'@b$!'?F-8=!'?54!sr1G!sr3!s7&!'2l$!'1P-8=!'1?2Q!#45$Y!#45%7!#7059!'/\%!#70-9Q4w!#70,88f9!#7029Q58!#70,2<!'[U$!s3'!'=]+2<!#7:-<O2Q!',0,88!&vX&1<f`!tt&>!#7:D!t=$2Q!'@-,88!'/_,88!}+,2<!&v4+!#7A-a!t<&?!#7A,H!#7A52<!'@w+88O2O2fA!#7A%>Q!#47~!#47@!#naE!%]z+8I!#BWF!#pk$88O2S8J!$V^4!#5AK2=!#Fo$!vL%Q!#5$3E!#5$~!#5$r8IQ63!#FVD5jQ8IO7S8K!#5GZQ2!$c6%3f3Q3@O2S8L!#5Q=!&`I$!#Ox%E!w2$!vw$!#5QV>!#5Q5=f0f9!#5QS;!'<B'!'={$!'<_-8=!'<N2!s_1!'-R%57!s+$@!s_1!'-^-!}w%Q5r!#4x1;!',+%!#4x-;Q59!'MQ0;!#4x2;Q5B!#4x,8:!'LW$!s3'!':X+8!%m=/>O2Q!'&`-[!&u+&1<fb!#3b%@!#4xD!t=$2Q!'<~-[!',7-!'Ls,8:!&t`+!#4x-c!t<&A!#4x,!&su68:!'=o+!#?T$fC!#4x%@!#4x~!#4x^!#4B%:O2S8N!#5'1OQ50!#BiY8:f0O2S8P!#TI%[!#4X8G!#4X~!#4XsO!#4X0!#49]8Pf1O2Q!#4/BG!#4/'G!va$!vN$!#4/V@!#4/5?f0f;!#4/R3_!'8y'!'98-8=!'9#0!sW1!''K%!''b-8=!''Q-Q8>f!'IL,5!&cS0D!s:$C!'I:0=!#3l13_Q5I!'I'0?!&:{+]!'6|-!'I'/@O2Q!'$$-^!&rr&1<fd!~V&B!#3lA5<Q!'9C-^!'&P-!'H[0!&rG'!#3e-e!t5&C!t5/!#Qw3]!':1+!'CI$fEQ3]!u#$!#Qw0_!#PU/\!s7$S8Q!wY0!s:%R!s:-c!s_3g!s73m!s73q!s73u!s73}!s7243!s738!s73<!s7%!#Qz6S8SO2S8TO2Q6TQ8QQ8TQ6KQ8RQ8S!#R-&_!#R-$!#R0+_!#cF~!#cF,!'I>,5?!#QiM]!#5~$U!#5~%!'Hk$!sB+!#Qs+!s?$!#6<1I!#6<~!#6<r5>!#6<lU!#6<GI!#6<'I!v^$!vN$!#6<VB!#6<5Af0f=!#6<L!'8H-8=!'87-!sD$N!sD1!''-&Q8Cf0Q5O!&I~25J!&Io0?O!&Io35P!&I`0A!&I`-!'6;,!&I`/BO2Q!'#e,42!&s'&1<ff!#4T%D!#`_E~fAO2Q!'8a,42!'&<,!&IE1!&r_'!#5j-g!t<&E!#5j?~!'9O,2O2O2fGQ3~!u-$!#5j/43!#5j143O3S8!+E@-_!s:&W!#5j/!s:%X!#5m/!s:%Y!#5p/!s:%Z!#5s/!s:%[!#5v/!s:%\!#5y/!s:%]!#5|/!s:%^!#6#/!u;14<!s7%!y[%S8_O2S8`O2S8aO2S8bO2S8cO2S8dO2S8eO2S8fO2S8g!#6<%VQ8g!s/$WQ8f!s/$XQ8e!s/$YQ8d!s/$ZQ8c!s/$[Q8b!s/$\Q8a!s/$]Q8`Q6KQ8^Q8_!#6{%43!#6{&!s$1!#71%43!#71~!#71-!&KM+5c!#71M~!#71$h!#71$!&Jz%!sB+!#71'!s?%!#711K!#71~!#71sb!#71lh!#71GK!#71'K!v^$!vN$!#71VD!#715Cf0f?!#SPS=!'9:+!s<1!'+?$Q8H!#RW+=!''8%!#RW-=Q5Q!#`Q-<!#C|$!#RW-=Q5U!&@n0C!&@n-!'7A+!&@n0DO2Q!'%?,8<!&u'&1<fh!#5n%F!#7+D!t=$2Q!'9g,8<!''n,8!#am+Q4:!&tb+!#7+-i!t<&G!#7+>4:!':U+8!%45$IQ4:Q4;fF!#7+0<!#7+2<O3S8i!#7+0!s:$j!#7+0!s:$k!#7+0!s:$l!#7+0!s:$m!#7+0!s:$n!#7+0!s:$o!#7+0!s:$p!#7+0!s:$q!#7+0!s:$r!#7/0!s:$s!yb$S8tO2S8uO2S8vO2S8wO2S8xO2S8yO2S8zO2S8{O2S8|O2S8}!#75%iQ8}!s/$jQ8|!s/$kQ8{!s/$lQ8z!s/$mQ8y!s/$nQ8x!s/$oQ8w!s/$pQ8v!s/$qQ8u!s/$rQ8tQ6KQ!te$!#7G&<!#7G8!#7K-<!#r`&~!#WU~!#WU>!&CvN8<O2S90!#dz5!$+rM4!#WR$91!#8G$8!$Hl-4:!#8G,;O2O2S9!#8J2M!#8J~!#8Jsf!#8Jk91!#8JGM!#8J'M!vz$!vN$!#8JVF!#8J5Ef0fA!&F:O8M!&F:3!sU$!&F:4!sF4!&BZ5!sF~!sFm!#7V$!&7U65{eQ5tQ!&4J'Q4I!&4o+P!&4o&S93!s<$_Q1`Q93f!%S'&Qg024;!%hV&!,2A&PfOQ1iQ1of!#I^,1i!$6f,CQ1i!%t&$94O!%hbBg025l!sl,4O2S95Q24f4Q9!s3$!%:,%!s;'!t+&PO2S97!}g%8Q6aQ95Q96!sL2!$mJ-PO1S99O2S9:O2Q6h!sW$5!$f/%95O2Q1_!s1%Q95O3eO3!$g,+24!$h6/4!s=&6EQ24!&']&!sC$!&'X%f4f4!$hF$f4O2Q94Q9:!$iCb1i!uH$U!w:$iO2S9;Q6OQ99Q6ROBO<O6f3O4Q98!#3m:p!$Ml'!s%%!%lP2Z!%lY26mO3!%lEd!#i&[!u[%<!%XWS!$R:$9<!%tD$9=!%PIK!%mkf!%l@D6o!v2;!%k}<6p!+|P,!%ked!s+$[!y+:!}?'!#;]'!|t%!#E9$f1f4!&JU%xQ2Af4O2f6O!%kb&9Q1CQ6q!%km%xQ2<!$TS+!#9:'!s+5!$TS0!%kQ;!#9d$9!$Zw'1N!$H^$!%kA19!$Th$4f5!%kA,;!#:,:i2n3Hx!$ks$n!#::52i2o2H!&7<$o!}Q'!#4x-!$[t-!$[V3!$ys2!{rWPQ2QQ9<!{gH9<Q2~Q!+Q|/!y<9!x0'O!|t$Q24Q1i!%3o%!$zn&i2p!$o?$!s6%pi2q!s6%!#<g$q!v?%!v'1!$~R$94!%$$%xQ97!$dS$9>!$vR@94Q97!#5xh!#5m$!&'E%Q4?Q4?!#64%!uV$<!wxQ!w4@=Q2Q!w4,!w2<9>!vr'!vh%!v^%!&2Z&O:Q1qf6O6Q22g026S!#Q~'!wi$88!}@,8:!#F8,8<!s?,!+lk>!+m^,3x!$U`0!$Ul/9?!#P#,R!#P#%2!$4^/!t_'2!tF%!#yM$O2f4!#{K%3!#{K~!#{K^8J!#{@09@!#KIF8N!$1:]!vH%0O2S9A!#K>%!x+%!#{j3:f7O2S9B!y9-!#K$~!#K$c9@!#K$lA!#K$G:!%+{$9C!s3%8:O2!vT$!#K'Oi2r2H!+m}$r!|q$!|U+!{5+!{i%f4!#X+%3Q!#S'~!#S'@!#4#@0!{52D!#SXL!uZ$!#SU_8!,R[$9E!{=%!#3>%!#S<0Q!{5~!{5sD!{5mE!{5E!{''9?!{'W!z},!#P=>i2s1!{P%s!#O^%e!$n@0i2t4NONE!s}$ti2u3OUT!s3$ui2v2SO!s2$vi2w3SP!&a[$wi2x2WM!s|$xi2y2MU!s2$yi2z4TIDC!s4$zi2{3IMG!s3${i2|3AU!#M&$|i2}2M!#QN$}i2~3ERR!s3$~!s+$1!$lp'!#TF$1!$m>16i303FR!tN$3!s9%0!sY=i316rb_frm!sV$1i322UP!s2$2i332ST!s2$3f7f6f5f4f3!%m@%8i346rb_stki355rb_upn5!w+$!t2'8113413513112612512412312!$r&$;i362M'!t-$6i371!u%%7o").
Qed.

(* [comment removed for export] *)
Lemma hd_img_of_base : forall M, rd_base SP tid M ->
  forall i, 0x10000 <= i < 0x21cb0 \/ 0x21cb8 <= i < 0x22ee0 -> M (Z_to_bv 64 i) = None.
Proof.
  intros M BASE i Hi. pose proof (rb_img _ _ _ BASE) as IMG. pose proof (rb_mi _ _ _ BASE) as MI.
  destruct Hi as [Hi|Hi].
  - destruct (Z_lt_le_dec i 0x21000) as [A|A]; [apply mem_inv_none; [exact MI | lia]|].
    apply (IMG 0x21000 0x21cb0 i); [clear; cbn; tauto | lia].
  - apply (IMG 0x21cb8 0x22ee0 i); [clear; cbn; tauto | lia].
Qed.

(* [comment removed for export] *)
Lemma hdr_leaf : forall (P : list byte -> Prop) (msg : list byte),
  hdr_diag_stmt P msg -> P content ->
  forall (pb : bptr) (buf cap : Z) (M : word -> option byte) (s : PState) (mo : Model)
         (x18 x24 x25 x26 x27 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    rd_inv SP tid content GPOST pb buf cap L M s mo -> 65536 <= cap <= 2 ^ 26 -> L < cap ->
    realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR y1 (Z_to_bv 64 (SP - 128)) (Z_to_bv 64 0x10800) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 2) (Z_to_bv 64 buf)
                                   y10 y11 y12 y13 y14 y15 y16 y17 x18 (Z_to_bv 64 L) (Z_to_bv 64 3) (Z_to_bv 64 cap)
                                   (Z_to_bv 64 0x22f29) (Z_to_bv 64 0) x24 x25 x26 x27 y28 y29 y30 y31)
                              bvmap_empty (Z_to_bv 64 0x149d0) fc0 None M (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo) (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.t_die msg fs0).
Proof.
  intros P msg HD HP pb buf cap M s mo x18 x24 x25 x26 x27 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 RI HCAP HL.
  pose proof SPr as SPR. pose proof SP16 as SPA.
  pose proof (rd_blk_range _ _ _ _ _ _ _ _ _ _ _ RI) as (BR1 & BR2 & BR3 & BR4).
  pose proof RI as [HH HOWN (bs & BLK & PRE) [LEN1 LEN2] BASE].
  pose proof HOWN as [(Ld & _ & HKL & _) [_ HG]]. unfold G_post in HG.
  pose proof (kl_halt _ _ _ HKL) as Hh.
  pose proof (ns_nolazy _ _ _ _ _ _ _ (nodes_sound (run_segments psegs rc_inp rc_sp rc_mb)) mo (kl_minv _ _ _ HKL)) as Hl.
  assert (FD2 : fd_lookup (m_fds mo) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2))) by (rewrite HG; reflexivity).
  (* [comment removed for export] *)
  assert (CONT : OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M (Z_to_bv 64 buf) (length content) = Some content).
  { pose proof (rw_cells_bytes_at _ _ _ _ BLK) as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
    assert (LBS : length bs = Z.to_nat cap) by (destruct BLK as [[[W _] _] _]; exact W).
    pose proof (bytes_at_rdn (run_segments psegs rc_inp rc_sp rc_mb) M buf bs 0 (length content) B ltac:(unfold L in *; lia)) as X.
    rewrite Z.add_0_r in X. cbn [skipn] in X. unfold L in PRE. rewrite Nat2Z.id in PRE. rewrite PRE in X.
    rewrite firstn_all in X. exact X. }
  (* [comment removed for export] *)
  eapply ShapeAlg.rz_conseq.
  2:{ unfold OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.t_die. apply OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.AgentLib.t_emit_congr. apply (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws.t_emit_W_nil 1). apply OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws.t_exit_has_nil. }
  lazymatch goal with |- realizes _ (mkCfg (MS ?RR _ _ _ _ _ _) _) _ =>
    eapply (HD SP buf content (bv_unsigned CAN) RR M mo) end.
  - constructor.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + split; [exact SPR | exact SPA].
    + fold L. lia.
    + fold L. lia.
    + exact (stack_writable_of_base SP SPR tid content M BASE).   (* a worker port727: window, no ATOP *)
    + exact (hd_img_of_base M BASE).
    + exact (lf_got _ _ _ HH).
    + exact (lf_guard _ _ _ HH).
    + pose proof (bv_unsigned_in_range _ CAN) as X. change (bv_modulus 64) with (2 ^ 64) in X. exact X.
    + exact CONT.
  - exact HP.
  - exact FD2.
  - exact (minv_reader _ (kl_minv _ _ _ HKL)).   (* a worker port727: the far-end reader *)
  - exact Hh.
  - exact Hl.
  - apply OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws.t_emit_has_nil.
  - (* [comment removed for export] *)
    intros R' M' KEPT FM (wp & rp & FC).
    destruct (munch_of_frame_mod _ _ _ FM) as [MU WM]. rewrite fm_ivs_hd in MU.
    destruct (hd_transport M M' BASE MU WM) as (ST' & (junk & FRM') & (errv & ERR') & MI' & AUX' & PR' & TIDC' & SOP').
    assert (HH' : RHEAP s [(pb, buf, cap)] M') by (eapply RHEAP_frame_proof; [exact HH | exact MU | exact WM | apply whd_write_ok]).
    eapply (rz_kept_hd _ _ _ _ _ _ KEPT). cbv beta zeta. simp_regs.
    lazymatch goal with |- realizes _ (mkCfg (MS ?RR _ _ _ _ _ _) _) _ => forget_regs R' end.
    unfold main_cells in FRM'.
    eapply (main_join_rz_g SP SPR so_ok so_ok_exit so_ok_frame
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              M' mo s pb buf cap fs0 0%nat 2 (bv_unsigned tid) (SP - 6144513) junk _ _ _ _ _ _ _ _ errv wp rp);   (* a worker port727: window *)
      [ reflexivity | reflexivity | reflexivity | reflexivity | right; reflexivity | exact HH'
      | eapply OWN_weaken; [exact HOWN|]; split; rewrite HG; reflexivity
      | exact AUX' | exact ST' | lia | lia | exact ERR' | exact MI' | exact FRM' | exact PR' | exact FC | lia
      | rewrite Z_to_bv_bv_unsigned; exact TIDC' | left; split; [reflexivity | exact SOP'] ].
Qed.

(* [comment removed for export] *)
Variable AI : nat -> list bptr -> PState -> Model -> Prop.

Theorem leaf_short : hdr_cont sp0 inp rdraw tid content AI (L < 6) (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.t_die OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.msg_short fs0).
Proof.
  intros j pb buf cap M s mo x18 x24 x25 x26 x27 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 RI _ HCAP HL HP.
  eapply (hdr_leaf _ _ hdr_diag_short); [unfold L in HP; lia | exact RI | exact HCAP | exact HL].
Qed.

Theorem leaf_overrun :
  hdr_cont sp0 inp rdraw tid content AI (6 <= L < 6 + OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8TargetPre.hdr_cfglen content) (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.t_die OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.msg_overrun fs0).
Proof.
  intros j pb buf cap M s mo x18 x24 x25 x26 x27 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 RI _ HCAP HL HP.
  eapply (hdr_leaf _ _ hdr_diag_overrun); [unfold L in HP; split; lia | exact RI | exact HCAP | exact HL].
Qed.
End LEAFHDR.
