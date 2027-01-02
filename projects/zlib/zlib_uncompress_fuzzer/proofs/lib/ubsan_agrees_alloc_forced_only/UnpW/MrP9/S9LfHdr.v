(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ModelAmb.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import WsegFast PropExec CatExec CatSim SeqExec StoreOk Frame StreamSim ShapeAlg Nodes AgentLib SpecConsts SymExec SymExec2 SymExec2Sound SymRun SymDrive SymDriveX LibKnowFrame SymAux RefMemcpyLib RefNodes Hoare. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S9ExitBase S9StdioDefs S9StdioWrite S9LibStdioCall S9ReadBase S9TargetPre S9Header_defs.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Spec.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9 Require Import S9SoDefs S9PrintfFirst.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S9LfHdr () := KReplay.lz_vm "#$~8I:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW4MrP97S9LfHdr6hd_pre00C9!t;s=SymExec2Sound4SX2S7regs_okC!uP~!uP'5sr_HDI47Corelib4Init5Logic2eq00I45stdpp9bitvector;definitions2bv00K!sc+7Numbers7BinNums1N02!sD=8positive!sKI3C8!v,s8PropExec4getrK!uaD1!tvG!sK>1Z!ua/!w1-4True01C!tP@7Z_to_bvC56Stdlib6ZArith6BinInt1Z3sub!sC<6of_natC!tM19Datatypes6length!xx83and00!t%<2leI!uj?!s`=6modulo!vP@1!uf=add!tc>t!s_=pow!~$u!|k$;S9TargetPre?stack_writableZ!|t9or00I!w\<option!|s/!sH:2!sj<4list00!|M~3rdnC4ELinuxProcessSemantics?!s<23Run<run_segments!#5<t5WorldVSrcO_!sk$!sp9_repro1M?loaded!t_,!vGt6RunCtx6rc_inp!t-|5rc_s!t,~rc_mb!zG<3nat!#553!sE21!{,D1!y^K>Riscv!sE+@word_to_le_bytes!#6f72eq01!~Xu8!#=Z&3SX22ev!#3by:S9ReadBase@!#>a%_by_indexI!w>@0!#8E15Peano2l!#8],5Lists7ListDef3nth!u<~!u<&8all_regs!wY~3SX26edenotI!t4~SX24expr00K!t4~!t4+1!~Du7SeqExec9getr_zeroC!|Q78eq_ind_r!sD23Nat3addC;!#F3~!#F3%Entry5hd_EJ!#<C7!#B-$0C4!#>?%9micromega;ZifyClasses;rew_iff_rev!sQB5mkrel!#?724Znat5Nat2Z6inj_ltK!#<s@1I!t55:ZM!t@,!s}$!vT$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'!vg7!su%5eKind!#?a<uni!t\?4kind01K!tXL!sQ77EnvRing5PE!|%$!stD3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#Cl=!sF%1!t@A=!t@0C!y7<4find!#8+y=S9Header_defs1J!#8$~SX26adenot!#6r~SX25saddr01!#8%~!#8%'2!#L|?3!#P2@;bv_unsigned!#WR~!#WR+u_smal!#5q>9is_nonneg!#5$?2!#4bE8!sJF5!~^I3!#3PD2!sIE7!{F~!{F%_base!t4~!{F$a_off!{D~!{D,3K!#IV95Riscv5Instr5aluop!#@sv9SymDriveX>!#DB$_add_lit!#5e~!#5e'3spx!#?OA7!#?z%!#?vDapp!}'>8inj_succ!}&@!{kF3!}%F3I!#S9{!s,%00C!yM@7Prelude5bvmapI!#PQI5State5Model!#XnwShapeAlg4TSet!tdQ7FdEntry!up=!s^99fd_lookup!s^Q5m_fdsK!trY1!t:Q@m_channel_r!|'$!seQ8m_halte!#B+=prod!vXTm_vm_lazy!yVRevent!#GJ,!#SP$4List2In!#l3~!#l3&7hd_kept!{%u5Frame9frame_mod!uD~!uD+:hd_regions!#nV9x!#q?v!#WC&ExitBase:file_cleanI!~y}8realizes00K!#dpM6config!#;iv!#o{+mkst!#g\~fx!#hc~7seg_rom!#7~}6t_emi!vBv4Spec1W!t#z9msg_short!~,~!~,3s_ok!#BC~!#BC'4ENVh!#6t~!#6t-vals!t:~!t:+=hd_know!w}&!#O@~!#O@'!t>$!$#l~!$#l+6kn_HD!vh~!vh,>!w|&_!#{6$!#p<uSymRun7!t3$ev!uJ~9=S9PrintfFirst9rz_run_lf!{d~!{d,HD_FUEL!t:~!t:+8HD_STOPS!#3G~!#3G+scr!#l4~3SX29sym_state!#uj=!#gZ$2!#nu~SX26se!#K/$K!t6~!t6-1!uF~!uF$k!uF~!uF/!t6&5!t6~!t6/6!t6~!t6/7!t6~!t6/4!t6~!t6/!z-~!z-$8sidecond!z0~!z0%7scripts!uI~!uI%!#4L,0I!uJ~!uJ/!#ob=prod!$'=~!x5&ym_exec!#eB~SX25carry!t3~!t3$s_logK!$'c96Forall!vqw!#Dv58sc_denot!#jI~SX26s!$+yy!uJ69mem!uK{!va7log_flat!#GG~!#GG-block_frame!#GGxAux;log_covere!#\E~!#\E';hd_s!#\F&9!t>x>S9LibStdioCall9stdio_res!#]F{!t@2:!t@%callK!uY~!uY81!#LX~!#LX0E!u],!$&6$_po!#]Aw!#s4&8blobs_ev!#=x~SX23env!#7=v!x%75sc_wb!t:~!t:3p!#ssD4!#}RH!#c|vAgentLib7u64!#x_}!v724sc_l!$EA8or!xx~!xx4sp!ug~!ug2s!#qOQTASK_SIZE!#_P~!#_P'!#dK'_img!$#h~8kimg_rdn!#s@69nth_error!xr~!xr2fd!$Z|;3app!#6^}9junk_val!#=0z;S9!ua$Defs7sw_post00!#?]~!#?]/w!#B&%!~G76!$G7$!#BF{?same!#kH$sou!t7~9!t7+!|D~X<env_app!t7z!#f<%:sr_vars_l!#|C{D!#|C'_trans_same!$Vt9x!#a\3!$e/,1!}O~9kread_rdn!t3~5!t3$!#~&2!$Va%e!$f}4!$MM3e!#ND~!#ND'4flat!{A~X;!$Ec$_lit0!#S3~SX24s_pc!#?D~!#?D1!#:d~!#:d1kn!#@X~!#@X0f!t9~!t9-7sc_buf!#C%~!#C%,8!t<%sz!t=~!t=-6sc_ret!#|4~!#|4,r_diag_stmt".
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import SX2. Import SX2S.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition hd_regions (sp0 : Z) : list (word * Z) :=
  [(Z_to_bv 64 (sp0 - 512), 384); (Z_to_bv 64 0x22c70, 232)].

(* [comment removed for export] *)
Definition hd_kept : list reg := [2; 3; 4; 8; 9]%bv.

Record hd_pre {RCa1 : RunCtx}  (sp0 buf : Z) (content : list byte) (can : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop := HD_PRE {
  hd_sp    : getr R 2 = Z_to_bv 64 (sp0 - 128);
  hd_s1    : getr R 9 = Z_to_bv 64 buf;
  hd_s3    : getr R 19 = Z_to_bv 64 (Z.of_nat (length content));
  hd_sp0   : 0x7fff80000000 <= sp0 <= 0x800000000000 /\ sp0 mod 16 = 0;
  hd_buf   : 0x94000 <= buf /\ buf + Z.of_nat (length content) <= 0x7fffff800000;
  hd_L     : Z.of_nat (length content) < 2 ^ 26;
  hd_stack : stack_writableZ M sp0;
  (* [comment removed for export] *)
  hd_img   : forall i, 0x10000 <= i < 0x21c30 \/ 0x21c38 <= i < 0x22e60 -> M (Z_to_bv 64 i) = None;
  hd_got   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) M (Z_to_bv 64 0x21c30) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0x93218));
  hd_can   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) M (Z_to_bv 64 0x93218) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 can));
  hd_can64 : 0 <= can < 2 ^ 64;
  hd_cont  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) M (Z_to_bv 64 buf) (length content) = Some content
}.
Arguments HD_PRE {RCa1}.  (* a worker (A1) tool *)

Definition hdr_diag_stmt {RCa1 : RunCtx}  (P : list byte -> Prop) (msg : list byte) : Prop :=
  forall (sp0 buf : Z) (content : list byte) (can : Z) (R : bvmap 5 word) (M : word -> option byte) (model : Model) (K : TSet),
    hd_pre sp0 buf content can R M -> P content ->
    fd_lookup (m_fds model) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
    m_channel_reader model = true ->   (* a worker port727 *)
    m_halted model = None -> m_vm_lazy model = [] ->
    K [] ->
    (forall R' M',
       (forall r : reg, In r hd_kept -> getr R' r = getr R r) ->
       frame_mod M M' (hd_regions sp0) ->
       (exists wp rp : word, file_clean M' 0x22c70 wp rp) ->
       realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R' (Z_to_bv 64 0x14ac0) M' (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) K) ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x149c8) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) (t_emit (Spec.W 2 msg) K).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition sr_HD : list expr :=
  [ELit 0; J 1; spx (-128); J 3; J 4; J 5; J 6; J 7;
   J 8; EVar 2; J 10; J 11; J 12; J 13; J 14; J 15;
   J 16; J 17; J 18; EVar 3; J 20; J 21; J 22; J 23;
   J 24; J 25; J 26; J 27; J 28; J 29; J 30; J 31].

Definition kn_HD0 : list kentry :=
  [KAlign (EVar 0) 16; KRange (EVar 0) 0x7fff80000000 0x800000000000;
   KWr (SA (EVar 0) (-6144513)) 6144513;
   KWr (SA (ELit 0) 0x22000) 0x72000;
   KImg 0x10000 0x21c30;
   KWord (SA (ELit 0) 0x21c30) 8 (ELit 0x93218);           (* [comment removed for export] *)
   KImg 0x21c38 0x22e60;
   KWord (SA (ELit 0) 0x93218) 8 (EVar 9);                 (* [comment removed for export] *)
   KRange (EVar 2) 0x94000 0x7fffff800000].
(* [comment removed for export] *)
Definition kn_HDs : list kentry := kn_HD0 ++ [KRange (EVar 3) 0 5].
(* [comment removed for export] *)
Definition kn_HDl : list kentry :=
  kn_HD0 ++ [KRange (EVar 3) 6 67108863;
             KWord (SA (EVar 2) 0) 1 (EVar 6); KWord (SA (EVar 2) 1) 1 (EVar 7);
             KRange (EVar 6) 0 255; KRange (EVar 7) 0 255].

Definition HD_FUEL : nat := 5000.
(* [comment removed for export] *)
Definition HD_STOPS : list Z := [0x1b5b8; 0x14ac0].

Definition hd_sregions : list sregion := [(SA (EVar 0) (-512), 384); (SA (ELit 0) 0x22c70, 232)].

Lemma hd_itinerary {RCa1 : RunCtx}  :
  let a := sym_exec (run_segments RSEGS rc_inp rc_sp rc_mb) HD_FUEL true HD_STOPS scr0 (SS 0x149c8 sr_HD [] kn_HDs 43) [] in
  let b := sym_exec (run_segments RSEGS rc_inp rc_sp rc_mb) HD_FUEL true HD_STOPS scr_taken (SS 0x149c8 sr_HD [] kn_HDl 43) [] in
  (s_pc (fst (fst a)), snd (fst a)) = (0x1b5b8, [])
  /\ (s_pc (fst (fst b)), snd (fst b)) = (0x1b5b8, [SCBr true BC_LTU (EVar 3) (EAlu ALU_ADD cfglen_x (ELit 6))]).
Proof. vm_compute. split; reflexivity. Qed.

Lemma w2le1_byte : forall (x : byte), word_to_le_bytes 1 (Z_to_bv 64 (bv_unsigned x)) = [x].
Proof.
  intros x. pose proof (bv_unsigned_in_range _ x) as Hx. change (bv_modulus 8) with 256%Z in Hx.
  unfold word_to_le_bytes. cbn [Z_to_le_bytes]. f_equal.
  rewrite u_small by lia. apply Z_to_bv_bv_unsigned.
Qed.

Section Entry.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
  Variables (sp0 buf : Z) (content : list byte) (can : Z) (R : bvmap 5 word) (M : word -> option byte).
  Hypothesis HP : hd_pre sp0 buf content can R M.
  Let L : Z := Z.of_nat (length content).

  Definition hd_vals : list word :=
    [Z_to_bv 64 sp0; Z_to_bv 64 0; Z_to_bv 64 buf; Z_to_bv 64 L; Z_to_bv 64 0; Z_to_bv 64 0;
     Z_to_bv 64 (hdr_b0 content); Z_to_bv 64 (hdr_b1 content); Z_to_bv 64 0; Z_to_bv 64 can; Z_to_bv 64 0] ++ junk_vals R.

  Let E : env := ENVh content hd_vals.

  Lemma hd_vals_length : length hd_vals = 43%nat.
  Proof. unfold hd_vals. rewrite length_app, junk_vals_length. reflexivity. Qed.

  Lemma hd_EJ : forall i, (i < 32)%nat -> ev E (11 + i) = getr R (Z_to_bv 5 (Z.of_nat i)).
  Proof.
    intros i Hi. unfold E, ENVh, hd_vals. cbn [ev]. unfold vals_ev.
    change (11 + i)%nat with (length [Z_to_bv 64 sp0; Z_to_bv 64 0; Z_to_bv 64 buf; Z_to_bv 64 L; Z_to_bv 64 0; Z_to_bv 64 0;
                                      Z_to_bv 64 (hdr_b0 content); Z_to_bv 64 (hdr_b1 content); Z_to_bv 64 0; Z_to_bv 64 can; Z_to_bv 64 0] + i)%nat.
    rewrite app_nth2_plus. unfold junk_vals. rewrite (nth_map_seq (fun i => getr R (Z_to_bv 5 (Z.of_nat i)))) by exact Hi.
    reflexivity.
  Qed.

  Lemma hd_regs_ok : regs_ok E sr_HD R.
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9LfHdr ()) [] "#&CTp%1p%2p%3p%4p%5p%6p'2p,2HPg0000S10p,4RCa1p,3sp0p,3bufp,7contentp,3canp,1Rp,1MO7Q!sVPg001]p,1Eg003JS11p,1RO3S12f0g0054S13g005NS14g0061S15g006OS16Q!s%1g0074S17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g007YS1?p,1Rg0099S1@Q!t%$9\S1A!sx$!sp&BO1S1Cg00:AS1D!s@/Eg00:_S1FO3O2S1Gg00;;S1HQ1=g00;a!uw%Q!s[&!tL$IO1O2O2S1JO3Q13Q1>Q!tS%Q1@Q1C!sR$AQ!u4%KO1Q!t&'LQ!s}$!vk%O2S1M!sf@KO1!sc-NQ!tb'<>S1Og00<^Q14Q15Q19!uA%P!wg,O2S1QO1S1RO2O3g00=>S1SQ1Sg00=YS1T!uG'!s%}A!s%O!wS&UO1S1VO1S1WO1!s$7S1X!s?9!s$MS1Y!xB%O2Q1T!xM1!s%~!s%=I!tr7ZO1!s$aS1[!zc%\Q!}4$>5S1]g00>S!ui-!|e$^O2g00?3S1_O3S1`O2Q1SQ1\Q1`!s/$!yBS!}/%KO1S1a!ttC!{r'Q1Tg00?QS1b!s9%Q1RO2!w]m!z6;!ydd!w&%cg00?nS1dQ1Rg00@JS1eQ1E!u6'A!s+'!{M&fO1S1g!s2%h!sh%ig00@g!#6s'1M!zb&3S1jQ!x#$BZ!wT-ZO1f!{#$df!z{5A!t@'!uu5:!u85S1k!s3/lO2!xo&!xf2AQ!sO/!tL=!tO2A!s5-AQ!#7t$m!tT5!s$-2!tP%3g00C4S1nQ1PO!v1$!#5X$f1O2O1g00CVS1o!sC$O3pB1000i201ipB1120S1pQ13Q1ng00D8S1q!sO$S1rO1S1sg00DXS1tg00F7g00G0g00IA!wE&!t+$Ja!s4/L@!s4+O4S1u!t],Q1l!|N$M_S1vQ!s%7g00N>S1wO!v~$xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O4g00N]S20Q1rg00O?S21Q1~!t;'D!w,:!s8+!sA2!}8DO2S2!w8$O3S2!#:,$sQ1tQ!uZ&22Q1~O4Q!t^$Q!tY-!#>A$O!sa+4!yJ'_!s@'Q1d!s1%Q!{s,<!t?%5!{[$26!t=41MQ1Q!t='!#:m-O3S27Q12i217hd_cont!xW$1i228hd_can64!s8$2i236!s8%!s6$3i246hd_go!sX%4i256hd_img!s6$5i268hd_stack!s8$6i274hd_L!s4$7i286hd_buf!s6$8f0!#5s&cQ1iQ1jQ1pQ23Q24Q26Q27g00PGS28Q1>!vI+sp0O2S29!{?$Q1>g00PaS2:p,1EQ1wO2S2;Q29O3Q!s^&M!sP'Q!sK'xO2S2<Q1M!sK,!t'%1LO2S2=!sW4yO2S2>Q2=O3g00RC!s<%1!#Ad%T6S2?g00TUS2@f0Q!z{:!s%U~O1S2AO1S2BO1S2CO1S2DO1S2EO1S2FO1S2GO1S2HO1S2IO1S2JO1S2KO1S2LO1S2MO1S2NO1S2OO1S2PO1S2QO1S2RO1S2SO1S2TO1S2UO1S2VO1S2WO1S2XO2S2YQ2?Q2Y!#B4/g00TmS2ZQ14Q1!t]$[f1g00UIS2\!#BQ&_Q1FO3S2]O4!~,$W4S2^!vP$2Zg00XZS2_f1Q11g00Z@S2`Q1_O1O4O2O3i292H!#3~$9f1Q2@Q1wQ2X!sn$[fp,1RO1!#Cn02]O2Q!t-'!sq&2O3e!sL2ZQ2[!sr$\Q!tg%!sZ+ZQ2_Q1wQ11Q!tY0epB0129!u|$?!tX$vf0O1!t\$!t'8vf1O1!t/<!sD%!t33!u`&0!t-%Q1w!t/&S2ag00]JS2b!#FR-H!w#$O!sQ'!#;z%2c!sJ$!#F|87!#Fw+2df0O3i2:1b!uR$:!{c&2cO2!{Q&g00]hS2eQ2C!t3+2!wD$^?S2f!tr+1Fg00_oS2gg00`KS2hQ2aQ1d!tA,DQ1;O1S2iO2S2jg00a6S2kQ2?Q1]!ud$OQ1dg00a[S2l!s~,!se&28Q1]!s4'O2Q2XQ2i!s<&!sy%mO<g00b=S2ng00b]S2oO1Q1qQ2oO1g00cIS2pQ1]!s3%gS2q!s3'dES2rg00diS2s!s;'eTS2tg00f3S2uQ2ug00fSS2vg00g3S2w!#>w$g^S2x!th0S2yg00hAS2zQ!sA%!tm%{O4g00hhS2|O7g00iHQ!t;&Q2vO2S2}g00ijf0f2Q28g00j\S2~g00k<S30!yx%!s6%\f0f2O2Q30O3dg00lH!tO$_f1O3O4S31i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=Q2jf0i2>7__arith!s<$>O4i2?7liafas!sO%?O2O6!#5^&d!{4&g00lgS32!z@0!|{:!{5'!{w;!x`&!},E!}0&O1S33!}5>!|r&O1S34!tD;34!}9Ax!t-%!}+$g00nN!uk%104g011[S35!u+$g013AQ1IO1S36O2S37O2S38!}=-Gf0O3!|t'!}z$29!sE/!#?k&bg013_S39Q1=f0O2Q36!#>E$!sb01J!sb+f0!sa+Q!s\$Q29O2S3:!s`7]!#Kg&]!tG'J!sd+f0!sX+i2@1z!s]$@!#;V-Q1b!sf&!sO&2Q3:g014I!s=&!}\&R!wX&]p,1LQ1RO3S3;eS3<Q3;g0166S3=Q1QO1S3>!#@f$!sZ$S3?Q1Fi2A4cstr!z2$Ai2B5heq_L!s5$BQ2g!|a$nQ!~<116[Q1]f1O2S3@Q!~9+179S3A!|w,tQ!~&$Q2vg017]S3B!sB7Q2r!s=9w!tJ$!~N%YO2g018AS3Cg018hS3D!s>$!xg$EO4Q2|O7!spA3EQ3C!sv'[O2!s[&O7Q1oQ2uO1Q!tn^_O2S3FQ3CQ!t\M2zg019K!sl-EO2Q1=O3!ti+O8Q2}Q31!#3b$!#3V$!#3M$i2C4__x1!yM$C!sd$!#F3$Y!#L>$Tf0!u\%!#Lp'_f1!#LW$1Q!#F4$!#K0$!}6$Cf0!yj%fEO2!#4@$i2D;!#4>%_de!#4z$D!#4B$GfIO6Q2;f9!#4P'!|`-!{}'!#4_%19nQ37!#:f&1;T!s4+!#4g,GQ38O3e!s[,=9g01>_Q!~O&Q2`Q36O1O3!sk$?Kp,1E!sC+36O3!tX/!sl+A6!s\%!#5z;x!#5u;x!#5pG33O1S3G!#5l>34O1S3H!#5h;H!#5h@y!#?v$3IQ!#?q9y!#?l%3!#4R+!#_j7!#T_$3K!#?t&3L!#5y-8Q1>Q3J!#?o'Q!#?j%y!yX$2fQ1yQ1FQ2gQ2hQ3IQ1dQ3K!#<Z$3MQ!#??3Q2lQ1y!sI$8!{T$K!#?'+mO<!#3X2Q!#>i%!#3Q&!}%G!sy%zQ2{!|~+!|89Q3Mf0!#<T&!#<I33L!wV'32!vk'!yC:y!yC<y!yCIGO1S3N!yC@HO1S3O!yC<O!yCAz!yC&P!yC;z!yC'Q!yC>8O1S3R!y>+S!y>5Q!y>4z!y>+z!y>-P!y>$R!y>&T!y>:z!sI$!y>%R!y>uR!y>LT!y>?S!y>/z!y>?z!y><z!y>INO1S3U!y>@OO1S3V!y><V!y>A{!y>&W!y>;{!y>'X!y>>BO1S3Y!y>+Z!y>5X!y>4{!y>+{!y>-W!y>$Y!y>&[!y>:{!sI$!y>%Y!y>uY!y>L[!y>?Z!y>/{!y>?{!y><{!y>IUO1S3\!y>@VO1S3]!y><]!y>A|!y>&^!y>;|!y>'_!y>>fO1S3`!y>+a!y>5_!y>4|!y>+|!y>-^!y>$`!y>&b!y>:|!sI$!y>%`!y>u`!y>Lb!y>?a!y>/|!y>?|!y><|!y>I\O1S3c!y>@]O1S3d!y><d!y>A}!y>&e!y>;}!y>'f!y>>!{5$g!y>+h!y>5f!y>4}!y>+}!y>-e!y>$g!y>&i!y>:}!sI$!y>%g!y>ug!y>Li!y>?h!y>/}!y>?}!y><}!y>IcO1S3j!y>@dO1S3k!y><k!y>A~!y>&l!y>;~!y>'m!y>>9O1S3n!y>+o!y>5m!y>4~!y>+~!y>-l!y>$n!y>&p!y>:~!sI$!y>%n!y>un!y>Lp!y>?o!y>/~!y>?~!y><~!y>IjO1S3q!y>@kO1S3r!y><r!y>@2A!#[M,Q1M!xz-!#K{,fVQ2<fF!#O_+!tR/2A!tJ;2A!u[IqO1S3s!u[@rO1S3t!u[<t!u[AB!{s&u!{s:2B!{s'v!{s>6!#Bf%wO1S3x!{{+y!{{5v!{{32B!{{'2B!{{-u!{{$x!{{&z!{{92B!sI$!{{%x!{{ux!{{Lz!{{?y!{{-!vn&!{{92B!yF<B!yFIsO1S3{!yF@tO1S3!#=d;3|!yFAC!yF&}!yF;C!yF'~!yF>A!yF%40O1S4!#nY'42!yF5~!yF4C!yF+C!yF-}Q1dQ41!yF%43!yF:C!sI$!yF$41!yFt!sy%!yFG43!yF>42!yF/C!yF?C!yF<C!yFI{O1S44!yF@|O1S45!t7;45!yFAD!yF%46!yF;D!yF&47!#3f@fO1S48O1S49!yF+:!yF447!yF4D!yF+D!yF,46!yF$9!yF&;!yF:D!sI$!yF%9!yFu9!yFL;!yF?:!yF/D!yF?D!yF<D!yFH44O1S4<!yF?45O1S4=!yF<=!yFAE!yF&>!yF;E!yF'?!yF>gO1S4@!y>+A!y>5?!y>4E!y>+E!y>->!y>$@!y>&B!y>:E!sI$!y>%@!y>u@!y>LB!y>?A!y>/E!y>?E!y><E!y>I<O1S4C!y>@=O1S4!zO<4D!y>AF!y>&E!y>;F!y>'F!#3^@UO1S4GO1S4H!yF+I!yF5F!yF4F!yF+F!yF-E!yF$H!yF&J!yF:F!sI$!yF%H!yFuH!yFLJ!yF?I!yF/F!yF?F!yF<F!yFICO1S4K!yF@DO1S4L!yF<L!yFA!#p+$S4M!yF;G!yF'N!yF>VO1S4O!y>+P!y>5N!y>4G!y>+G!y>-M!y>$O!y>&Q!y>:G!sI$!y>%O!y>uO!y>LQ!y>?P!y>/G!y>?G!y><G!y>IKO1S4R!y>@LO1S4S!y><S!y>AH!y>&T!y>;H!y>'U!y>;^!y6+V!y65U!y64H!y6+H!y6-TQ1dQ1^!y6&W!y6:H!sI$!$&_$^!y6t!sy%!y6HW!y6?V!y6/H!y6?!#z?;2H!y6IRO1S4X!y6@SO1S4Y!y6<Y!y6AI!y6&Z!y6;!$\{&4[!#3N=mO1S4\!y>+]!y>5[!y>4I!y>+I!y>-ZQ1dQ4\!y>&^!y>:I!sI$!#3N$\!#3Nt\!y>L^!y>?]!y>/I!y>?I!y><I!y>IXO1S4_!y>@YO1S4`!y><`!y>AJ!y>&a!y>;J!y>'b!y>>aO1S4c!y>+d!y>5b!y>4J!y>+J!y>-a!y>$c!y>&e!y>:J!sI$!y>%c!y>uc!y>Le!y>?d!y>/J!y>?J!y><J!y>I_O1S4f!y>@`O1S4g!y><g!y>A!#A&%!y;%2=!xz-N!#bC,iQ2>fY!#bC9K!u[<K!u[IfO1S4h!u[@gO1S4i!u[<i!u[AL!{s&j!{s;L!{s'k!{s>6Q3!$ZR$4l!{x+m!{x5k!{x4L!{x+L!{x-j!{x$l!{x&n!{x:L!sI$!{x%l!{xul!{xLn!{x?m!{x/L!{x?!#Gg;2L!yCIhO1S4o!yC@iO1S4p!yC<p!yCAM!yC&q!yC;M!yC'r!yC>A!yC+s!yC+t!yC5r!yC4M!yC+M!yC-q!yC$s!yC&u!yC:M!sI$!yC%s!yCus!yCLu!yC?t!yC/M!yC?M!yC<M!yCIoO1S4v!yC@pO1S4!$YI;4w!yCA!$9~$S4x!yC;N!yC'y!#3`?4!$P%$4z!yC+{!yC5y!yC4N!yC+N!yC-x!yC$z!yC&|!yC:N!sI$!yC%z!yCuz!yCL|!yC?{!yC/N!yC?N!yC<N!yCIvO1S4}!yC@wO1S4!#y0;4~!yCAO!yC%50!yC;O!yC&51!#3`?!yC&52!yC'53!yC451!yC4O!yC+O!yC,50Q1dQ52!yC%54!yC:O!sI$!yC$52!yCt!sy%!yCG54!yC>53!yC/O!yC?!$DK;2O!yCI}O1S55!yC@~O1S56!t7;56!yCAP!yC&7!yC;P!yC'8!#3`@8!yC%!#nt'5!#nt458!yC4P!yC+P!yC-7!yC$!#nt%5!#nt:P!sI$!yC%!#ntt5!#ntK5!#nt>5!#nt/P!yC?P!yC<P!yCH55O1S5!#nt?56O1S5!#nt;5!#ntAQ!yC&!#nt;Q!yC'?!#3`@!yC&!#ny'5!#ny45!#ny4Q!yC+Q!yC->!yC$!#ny%5!#ny:Q!sI$!yC%!#nyt5!#nyK5!#ny>5!#ny/Q!yC?Q!yC<Q!yCI<O1S5!#ny?5=O1S5!#ny;5!#nyA!#cE$S5!#ny;R!yC'!#ny;h!y6+G!y65!#ni4R!y6+R!y6-EQ1dQ1h!y6&H!y6:R!sI$!#bA$h!y6t!sy%!y6HH!y6?G!y6/R!y6?R!y6<R!y6ICO1S5I!y6@DO1S5!#Vz;5J!y6AS!y6&K!y6;S!y6'L!#3S?!%4@%5M!yC+N!yC5L!yC4S!yC+S!yC-KQ1dQ5M!yC&O!yC:S!sI$!#3S$M!#3StM!yCLO!yC?N!yC/S!yC?!#m];2S!yCIIO1S5P!yC@JO1S5!#4d;5Q!yCAT!yC&R!yC;T!yC'S!yC>6Q4G!yC%T!yC+U!yC5S!yC4T!yC+T!yC-R!yC$T!yC&V!yC:T!sI$!yC%T!yCuT!yCLV!yC?U!yC/T!yC?T!yC<T!yCIPO1S5W!yC@QO1S5X!yC<X!yCA!$_t$S5Y!yC;U!yC'Z!#3`?!yC'[!yC+\!yC5Z!yC4U!yC+U!yC-Y!yC$[!yC&]!yC:U!sI$!yC%[!yCu[!yCL]!yC?\!yC/U!yC?U!yC<U!yCIWO1S5^!yC@XO1S5_!yC<_!yCAV!yC&`!yC;V!yC'a!#3`?1V!yC%b!yC+c!yC5a!yC4V!yC+V!yC-`!yC$b!yC&d!yC:V!sI$!yC%b!yCub!yCLd!yC?c!yC/V!yC?!$jA;2V!yCI^O1S5e!yC@_O1S5f!yC<f!yCA!#4d$S5g!yC;W!yC'h!yC>!{:$i!y>+j!y>5h!y>4W!y>+W!y>-g!y>$i!y>&k!y>:W!sI$!y>%i!y>ui!y>Lk!y>?j!y>/W!y>?W!y><W!y>@!y;%eO!%?>%!%0B&B_!sA&!s%~vf2!~}%lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;!|B&dQ1b!s%~1bQ1Of2O!%?b'O2!s0~!s0~!s0~!s0I!~O$6<!~O96;Q1]!%9l$!sX+i2E1x!{r$ES6=Q!s%~=!xR&O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1g01CFS6]!#96%1]!s%$v!vb$OQ6=g01CkS6^Q6:Q6\Q!sO=Q6^Q69Q6[!sJC8Q6Z!sJC7Q6Y!sJC6Q6X!sJC5Q6W!sJC4Q6V!sJC3Q6U!sJC2Q6T!sJC1Q6S!sJC0Q6R!sJB5~Q6Q!sJC}Q6P!sJC|Q6O!sJC{Q6N!sJCzQ6M!sJCyQ6L!sJCxQ6K!sJCwQ6J!sJCvQ6I!sJCuQ6H!sJCtQ6G!sJCsQ6F!sJCrQ6E!sJCqQ6D!sJCpQ6C!sJCoQ6B!sJCnQ6A!sJCmQ6@!sJClQ6?!sJB!#>0$Q6>!sNAf2!#;X&!#bZ%!#69$2O<!s$a!#Cj,f1O4Q6<Q3=f3O1!%J2&Of3O1O2Q3>Q3?p-0Q1!%Iq6DOS6_Q1]Q!s+%3@f!#DQ'O4!s2/!#D_'!%J18!#Dv@!%Gr%!%I[$8O2S6`!#Dy&!%H|'!s}Ug01DmS6a!u5$!s+~!s+~1]Q6`Q2yO3!s'~!s'e!#Ir-!ww&g01EP!wb7f3O6O8!%LY<pB012Ci2F4__p!%L_$F!z]&!%LF$!%qw$!#ENT!s%Qf!#Ey~!#Ey~!#Ey~!#EyTf3!%Q-'!%Q4'!s+$Ff0!#TP9!s%~vf6O1!s$aS6b!#Q3:6b!#Q33Q1Of6O1f2f3!#RP%>i2G5cstr!#Rg$G!s+$Ai2H3Hi!s9%H!s+$B!#Qm$!s+$0f0O1i2I1nn0112I0102011112I!sF$If0O1!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA'f0O!#9_$!|}&O4i2J2E3!}?$Ji2K2E!%^e$Ki2L2E!}]%Li2M3_H7!sY$Mi2N3_H6!s3$Ni2O3_H5!s3$Oi2P3_H4!s3$Pi2Q3_H!#`z$Qi2R3_H2!s3$Ri2S3_H!tU%Si2T3_H0!s3$Ti2U2_H!s2$Ui2V3SP!s?%Vf1f0O2n210100001012!s/$00i2W6hd_s!#<-%Wi2X3R1!uT%Xi2Y2R!s2%Yi2Z2R!tP%Zf;f:f9f8f7f6f5f4f3f2!t1$<i2[5!su$i2\!s/$1i2]!s/$3i2^!t8%0n7!tJ%!t[%001<112[12\12]12^128127126125124123122121i2_1!%o|$_o").
Qed.

  Lemma hd_know0 : know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) E M kn_HD0.
  Proof.
    destruct HP as [_ _ _ [SP0 SP16] [HB HBL] HL HST IMG GOT CANC CAN64 _].
    assert (Z0 : bv_unsigned (Z_to_bv 64 0) = 0) by reflexivity.
    assert (E0 : ev E 0 = Z_to_bv 64 sp0) by reflexivity.
    unfold kn_HD0. repeat (apply Forall_cons); [ .. | apply Forall_nil ].
    - apply kalign_intro; [lia|]. cbn [edenot]. rewrite E0, u_small by lia. exact SP16.
    - apply krange_intro. cbn [edenot]. rewrite E0, u_small by lia. lia.
    - cbn [kentry_ok]. unfold flat, estart. cbn [a_base a_off edenot]. rewrite E0, u_small by lia.
      split; [lia|]. intros d m Hd Hm.
      replace (sp0 + -6144513 + d) with (sp0 - 6144513 + d) by lia. apply HST; lia.
    - cbn [kentry_ok]. unfold flat, estart. cbn [a_base a_off edenot]. rewrite Z0.
      split; [lia|]. intros d m Hd Hm. apply store_ok_data; rewrite u64_lit by lia; lia.
    - apply kimg_intro; [lia | lia | intros i Hi; apply IMG; lia].
    - eapply (kword_intro (run_segments RSEGS rc_inp rc_sp rc_mb) E M (ELit 0) (Z_to_bv 64 0)); [reflexivity | reflexivity | lia | lia | rewrite Z0; lia | rewrite Z0; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | rewrite Z0; exact GOT].
    - apply kimg_intro; [lia | lia | intros i Hi; apply IMG; lia].
    - eapply (kword_intro (run_segments RSEGS rc_inp rc_sp rc_mb) E M (ELit 0) (Z_to_bv 64 0)); [reflexivity | reflexivity | lia | lia | rewrite Z0; lia | rewrite Z0; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | rewrite Z0; exact CANC].
    - apply krange_intro. change (edenot E (EVar 2)) with (Z_to_bv 64 buf). rewrite u_small by lia. lia.
  Qed.

  Lemma hd_know_short : (length content < 6)%nat -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) E M kn_HDs.
  Proof.
    intros Hlt. unfold kn_HDs. apply Forall_app. split; [exact hd_know0|].
    repeat apply Forall_cons; try apply Forall_nil.
    apply krange_intro. change (edenot E (EVar 3)) with (Z_to_bv 64 L). unfold L. rewrite u_small by lia. lia.
  Qed.

  Lemma hd_content_byte : forall j, (j < length content)%nat ->
    rdn (run_segments RSEGS rc_inp rc_sp rc_mb) M (Z_to_bv 64 (buf + Z.of_nat j)) 1%nat
    = Some (word_to_le_bytes 1 (Z_to_bv 64 (bv_unsigned (nth j content (Z_to_bv 8 0))))).
  Proof.
    destruct HP as [_ _ _ _ [HB HBL] _ _ _ _ _ _ CONT].
    intros j Hj. pose proof (rdn_nth (run_segments RSEGS rc_inp rc_sp rc_mb) M (length content) _ content j CONT Hj) as H.
    rewrite w_add_nat in H. rewrite u_small in H by lia. rewrite w2le1_byte. exact H.
  Qed.

  Lemma hd_know_long : (6 <= length content)%nat -> know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) E M kn_HDl.
  Proof.
    intros Hge. pose proof HP as [_ _ _ _ [HB HBL] HL _ _ _ _ _ _].
    pose proof (bv_unsigned_in_range _ (nth 0 content (Z_to_bv 8 0))) as B0.
    pose proof (bv_unsigned_in_range _ (nth 1 content (Z_to_bv 8 0))) as B1.
    change (bv_modulus 8) with 256%Z in B0, B1.
    assert (E2 : ev E 2 = Z_to_bv 64 buf) by reflexivity.
    unfold kn_HDl. apply Forall_app. split; [exact hd_know0|].
    repeat apply Forall_cons; try apply Forall_nil.
    - apply krange_intro. change (edenot E (EVar 3)) with (Z_to_bv 64 L). unfold L in *. rewrite u_small by lia. lia.
    - cbn [kentry_ok]. split; [lia|]. split; [apply flat_intro; change (edenot E (EVar 2)) with (ev E 2); rewrite ?E2; rewrite ?u_small by lia; lia|].
      unfold adenot, v_addi. cbn [a_base a_off edenot]. change (ev E 2) with (Z_to_bv 64 buf).
      change (ev E 6) with (Z_to_bv 64 (hdr_b0 content)). unfold hdr_b0. rewrite u_small by lia.
      replace (buf + 0)%Z with (buf + Z.of_nat 0)%Z by lia.
      apply hd_content_byte. lia.
    - cbn [kentry_ok]. split; [lia|]. split; [apply flat_intro; change (edenot E (EVar 2)) with (ev E 2); rewrite ?E2; rewrite ?u_small by lia; lia|].
      unfold adenot, v_addi. cbn [a_base a_off edenot]. change (ev E 2) with (Z_to_bv 64 buf).
      change (ev E 7) with (Z_to_bv 64 (hdr_b1 content)). unfold hdr_b1. rewrite u_small by lia.
      replace (buf + 1)%Z with (buf + Z.of_nat 1)%Z by lia.
      apply hd_content_byte. lia.
    - apply krange_intro. change (edenot E (EVar 6)) with (Z_to_bv 64 (hdr_b0 content)). unfold hdr_b0. rewrite u_small by lia. lia.
    - apply krange_intro. change (edenot E (EVar 7)) with (Z_to_bv 64 (hdr_b1 content)). unfold hdr_b1. rewrite u_small by lia. lia.
  Qed.
End Entry.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma hd_regions_denot : forall (E : env) (sp0 : Z),
  0x7fff80000000 <= sp0 <= 0x800000000000 -> ev E 0 = Z_to_bv 64 sp0 -> map (rdenot E) hd_sregions = hd_regions sp0.
Proof.
  intros E sp0 SP0 H. unfold hd_sregions, hd_regions, rdenot, estart. cbn [map fst snd a_base a_off edenot]. rewrite H.
  change (bv_unsigned (Z_to_bv 64 0)) with 0. rewrite u_small by lia.
  replace (sp0 + -512) with (sp0 - 512) by lia. reflexivity.
Qed.

Lemma hd_regions_flat : forall (E : env) (sp0 : Z),
  0x7fff80000000 <= sp0 <= 0x800000000000 -> ev E 0 = Z_to_bv 64 sp0 -> regions_flat E hd_sregions.
Proof.
  intros E sp0 SP0 H r Hr. unfold hd_sregions in Hr. cbn [In] in Hr.
  destruct Hr as [<-|[<-|[]]]; unfold flat, estart; cbn [fst snd a_base a_off edenot]; rewrite ?H;
    change (bv_unsigned (Z_to_bv 64 0)) with 0; rewrite ?u_small by lia; lia.
Qed.

(* [comment removed for export] *)
Lemma hd_block_frame : forall (E : env) (sp0 : Z) base log,
  0x7fff80000000 <= sp0 <= 0x800000000000 -> ev E 0 = Z_to_bv 64 sp0 ->
  log_covered hd_sregions log = true -> log_flat E log ->
  frame_mod base (mem_denot E base log) (hd_regions sp0).
Proof.
  intros E sp0 base log SP0 H Hc Hlf. rewrite <- (hd_regions_denot E sp0 SP0 H).
  apply log_covered_frame; [exact Hc | apply (hd_regions_flat E sp0 SP0 H) | exact Hlf].
Qed.

(* [comment removed for export] *)
Lemma hd_sw_frame {RCa1 : RunCtx}  : forall (sp0 : Z) M M' bufp bufsz,
  0x7fff80000000 <= sp0 <= 0x800000000000 ->
  sw_post M (sp0 - 192) 0x22c70 bufp bufsz M' -> frame_mod M M' (hd_regions sp0).
Proof.
  intros sp0 M M' bufp bufsz SP0 [Pagree Pgrows _ _ _].
  split; [|exact Pgrows]. intros a Ho. unfold hd_regions in Ho. cbn [outside] in Ho. unfold in_rng in Ho.
  rewrite !u64_lit in Ho by lia. apply Pagree; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma msg_short_img {RCa1 : RunCtx}  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) (fun _ => None) (Z_to_bv 64 0x10502) 31 = Some Spec.msg_short.
Proof. vm_compute. reflexivity. Qed.
Lemma msg_overrun_img {RCa1 : RunCtx}  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) (fun _ => None) (Z_to_bv 64 0x10368) 31 = Some Spec.msg_overrun.
Proof. vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
Ltac hd_stdio_then_join vals content sp0 msg msg_img msg_addr HL P0 SP0 HR0 FMa Hfd Hrdr Hh Hl HKnil HCONT HR HK :=
  lazymatch type of HR with regs_ok _ ?sr ?Rb => lazymatch type of HK with know_ok _ _ ?Mb ?kn =>
    let sc := eval vm_compute in (stdio_call 43 sr kn) in
    lazymatch sc with
    | Some ?res =>
        let SC := fresh "SC" in
        assert (SC : stdio_call (length vals) sr kn = Some res) by (rewrite HL; vm_cast_no_check (@eq_refl _ (Some res)));
        lazymatch goal with |- realizes _ (mkCfg _ ?model) (t_emit _ ?K) =>
          apply (stdio_call_sound_post vals (blobs_ev [content]) sr kn Rb Mb model res [] msg K HR HK SC) end;
        cbn [sc_f sc_fd sc_ret sc_wb sc_wp sc_bufp sc_bufsz sc_s sc_l sc_sp sc_sr sc_kn]
    end end end;
  [ cbn [edenot]; lia
  | cbn [edenot length Z.of_nat]; lia
  | cbn [edenot]; rewrite u64_lit by lia; reflexivity
  | change (@length byte msg) with 31%nat; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia
  | left; rewrite edenot_add_lit; unfold adenot, v_addi; cbn [a_base a_off edenot ev ENVh]; rewrite P0;
    rewrite (u64_lit sp0) by lia; rewrite !u64_lit by lia; lia
  | left; rewrite edenot_add_lit; unfold adenot, v_addi; cbn [a_base a_off edenot ev ENVh]; rewrite P0;
    rewrite (u64_lit sp0) by lia; rewrite !u64_lit by lia; lia
  | cbn [edenot]; rewrite !u64_lit by lia; lia
  | cbn [edenot]; rewrite !u64_lit by lia; unfold TASK_SIZE; lia
  | cbn [edenot]; rewrite !u64_lit by lia; unfold TASK_SIZE; lia
  | reflexivity
  | cbn [edenot]; change (@length byte msg) with 31%nat;
    lazymatch type of HK with know_ok _ _ _ ?kn =>
      rewrite (kimg_rdn (run_segments RSEGS rc_inp rc_sp rc_mb) (ENVh content vals) _ kn ltac:(let i := kidx kn (is_kimg_cov msg_addr 31) in exact i)
                 _ _ msg_addr 31 HK eq_refl) by (cbn; lia) end;
    apply msg_img
  | exact Hfd
  | exact Hrdr
  | exact Hh
  | exact Hl
  | exact HKnil
  | ].

Theorem hdr_diag_short {RCa1 : RunCtx}  : hdr_diag_stmt (fun content => (length content < 6)%nat) Spec.msg_short.
Proof.
  ltac2:(KReplay.run1z (kr_t_S9LfHdr ()) [] "#&F]p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g01F4g00>5S10Q10g00D8S11g005NS12g0061S13g006OS14Q!s%$g0074S15O1O1S16O1S17!s2%8O1S19!so$1GVQ!s_$9\S1:!s_$!sW&;O1S1<Q12Q13Q!sz'Q17O1S1=O1S1>O1S1?O1S1@O1S1AO2S1BQ1Ag00C4S1CQ!t6%DpB1000S1Eg01HBg01I8g0!s8$Ff8f7f6f5f4f3f2O7g00TUS1Gg00<^S1HQ18f6O2g00M_S1IQ!s%1g00N>S1J!t~%KO1S1LO1S1M!s7%N!s_$54S1OQ1Cg01JXS1PO1g01KPS1Qg01LHS1Rf3O1g00;;S1SQ1@g00:AS1T!v&/UO2S1V!sv$N]S1WQ1Pg01M<S1XQ1VO1O2O3Q1Og00j\S1Yg01N4S1Zf4!t$$k<S1[!sG$Q1CQ1AO1S1\g01O3S1]f5!sJ$CVS1^!sB&_!sR&1g01OjS1`Q1AQ!v~%aO1S1bg01PJS1cf6!sb$b=S1dQ!sB%eO3f6Q1dg01QBS1fO1O1Q1BQ1E!x8$<O1S1gg01R8Q1gf0g01ROS1h!t@&Ag007YS1if3f1O2Q1if>f!uT$!x3%i201rpB1120g01T;S1jf<f1g01U]S1kfAO1O3g01WLS1l!u+%Q!s/'g01WfS1mfEf4Q!v}&!s%+:!s%'!s82!s/%!z2$nO1S1o!wV%p!s,%qO1!s$%S1r!s1'O1S1sf1f0O5i212rppB0121O2i222w!s4%2O2g01YSS1tg00F7S1ug00G0S1vg00IAS1wfD!vy$JaS1x!s2&L@S1yfDO1O4S1zg01[9S1{g01[nS1|g01]NS1}f4Q!y]$!uY4!uM54!uh-!||$~O1S20!u:$2!uE+!s$1S22O2f3g01^mS23Q1zO1O5f=O2f<!wl'!s+/i232M'!wy$3i242R!s2%4f7Q1Ff@f?f>f=f<f;f:O!s9$A!s;/Q1tQ1uQ1vQ1wfBO1Q1x!s,%yfB!u~$24Q1{Q1|Q1}f=!uo7:!uo1!s5$!uR=5O2S26f<Q23Q24!uP$;!wr$`PS27g01b2Q1Ug01cKS28O2S29f:O2O3f0!z~%Q1ifHg0099S2:Q1<!sT$0:_S2;O3O2Q!~@';aS2<fL!tz'?O1S2=!}~$2!{q'Q1ifIQ!sl&T!u1$6O1S2>O1Q!st/fL!sZ1J!sZ02>O1S2?!sZ2g00<>S2@Q!#59$LO2!#3J$g00=>S2AQ2Ag00=YS2B!y^:!s%n:!s%O!#5g$2CO1S2DO1S2E!x:;F!s?9!s$MS2GfOO2Q2BfO!u|~!u|&!s%=!y/$!tj4HO1!s$aS2IO2O2!yO$0g00>SS2J!u`&=O1S2KO2g00?3S2L!yP$!y,$Q2BQ2GfP!v6%PQ!sk/Q2JfPQ2KO2Q2LO3!sT&!vXQ!}W%!zs$M!u8EN!tW&g00?QS2OfPQ!{;+O!{;%!x$m!zQ:!z#5S2PO1!s$QS2QO2!w6%nS2R!u<,PO2O1g00@JS2SQ1U!uE'!#7e'!{w&TO1S2UO1S2VO1O2S2W!st$@gS2XfTfNfSO3!xV%BZS2Y!wb,2HO1S2Zf0O2Q2Rf0!#;a9!v#8!zW8[!s3/\!y4$!xw6:Q!sO1]!tO=!tR2:Q!#<m$!s$5S2^O2O2O2S2_!zP$DfQ!#5z%!v1$`O1Q1^!#DE$2a!#?:+51ipB1125!#AX&9O1S2bg00DXS2c!#9x+V!#9x$!s,$yfVO1O4fP!#9l%2\O2S2d!#DK&N!t_%eO4Q1WQ19g00O?S2fQ2e!#:E9!w'5!sA12MO1S2g!ua'h!uz9O1S2iO2S2j!v#%k!#8i$2bQ!u?/W!u?%!s,$yfW!u?$QQ2jQ!u#,Q!tz-fS!vv%!~2+2LfT!wu%TQ!zU,?!z8%l!~p'!tC2Y!tC%!s,$yfY!#=V$mfS!t2&WO2!{Z&VO2!tT'!s2$3!#>E/Z!sm%!s,$yfZ!sm%n!#>E+UQ26fTQ23Q2nO1O5fSO2Q27Q29fRO2O3i267hd_cont!xd$6i278hd_can64!s8$7i286!s8%!s6$8i296hd_go!sX%9i2:6hd_img!s6$:i2;8hd_stack!s8$;i2<4hd_L!s4$<i2=6hd_buf!s6$=f0!#6H+R!#6H$R!#6H3S!#6H32N!uB%BQ2OfS!#3&+R!#5@%!#3J$Q!#3E-SO2O1Q2WO2Q2XfWfQfV!~f$Q!|0+TQ!{~$!{v,!{q,!x-%!wi$2d!y1%!yf12nfT!yL>V!yL5!tW$RfWQ!y<<\!xM%!s,$yf\!zY$V!sw&Z!y9+Y!y9-Y!#@H$1dlf]f\f[fZfYfXfWfTO8g001]S2og01f[S2pfZg01hES2q!sP,O5O2g003JS2rfX!sq$j1f^!ss0UfTO9g01kcS2s!t{,^!t{%!s,$yf^O1O4Q2pf[Q2q!se,O5O2fXg01mPS2tO4Q2q!t+,O5Q11!#N6$2ug01o;f_!sD'O5!#O:$T6S2v!uo$Af0O2Q!#Q?3!s%{2eO1S2w!#3b-xO1S2yO1S2z!s7%{O1S2|!sI/}O1S2~O1S30O1S31O1S32O1S33!sF$34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O3g00PGS3!#OB$!y,$`O2S3B!|J&Ag020nS3Cf1Q1JO2Q3BO3f4Q2oQ2pf_f!|0$rf]O3g022OS3D!x=,c!x=%!s,$yfcO1O4S3Eg024CS3Fg025oS3Gg027\S3HQ25Q2rQ2tQ3@g029FS3I!#7|6:!#800!s+'2U!v,%JO!#7o:3Kg02;1S3Lg00XZS3Mg00Z@S3NQ2LO1Q3LQ3MQ3N!tC-:!#95;3JO1S3O!t9;PO1S3Q!sy%g01=9S3Rg01>_S3Sg011[S3TQ1JO1Q3Ng013AS3U!u`-!s%$2TO1S3V!s{,WO1S3XO1O3S3Y!t}'TQ!y[$3Z!s7-yO1S3[!s7-z!uU/3K!s4,TQ2{!uq3!#A9$3\!s<02EO1S3]O1S3^!s?-sO1S3_!vY4!#<k1!vb/:Q1>!vT9O1S3`O1S3a!sv'^!wZ7!xw/!w]1!#=[=3bO1S3c!um-~!u{/30!s401!s402!s4,!t_+_!sF-!}7$d!s7-!}C$e!s7-!}O$f!s7-!}[$g!s7-!}g$h!s7-!}s$i!s7-!~#$j!s7-!~3$k!s7-<!u+0=!s40>!s40?O1Q1dQ3MO1O3!s$aS3lQ3Lg02;QS3mg02=9S3ng0104S3oQ!|j'!#B|;:Q1qO1S3pO1S3!s0$rO1S3s!x+-2S3tQ2eQ3cO3!u;$mQ3nQ!t';4Q!sc/S3uO2S3v!sfO14Q!tS%w!tS1x!sk$!sZ%!spG:Q!#]]/3yO2S3z!skU!s+$!v:%{O1S3!#8l-3}O2S3~!uUM!|I-3!#In'S40!s1,1O2S42Q1!},+:!s%~!s%>!#O\4S43!s93!s$WS44!vH3!#72&!#7&,!#XX,2S45!w$$e!s^F14Q2DO1S46!sf/7!sf$d!sfG!#Kd$CO1S48!u,-2S49!sk$_!tSI48O1S4:O1S4;O1S4<!sl'=!sl$^!sl@!#:w%2S4>!sTF!ul&V!tz/?!s^$\!ugI!#;'+!sc%@!sc$Q!vLJ:!#eE$4AO!xK$B!sn,C!w|O!sf%!sc,D!wyP~!sc1E!sc$TQ1LO1S4F!v]G0O1S4G!si,H!si&33O1S4I!siG?!tQ/J!tQ'KO1S4K!sfC!#Ri&O2S4L!sa&2|O1S4M!tID!#l5$4N!sd%O!#59&2O1S4PO3Q1dQ3m!#9bLS4Q!#9J$>aS4Rg02@I!tC+2KO2S4SQ3LQ!sA$B1S4T!sD,GQ2IO3S4U!sG+CYS4V!u,3!#@-7!x:+!s52!s%$!ym+!s$>S4WO!#^a%!s0%S4X!tV%Q!tQ&!#9g;!s%2!vi$!s$7!#_fO:Q4:!sn:!sv+S4Y!vI+EAS4ZQ2Z!#Ys$4[!s?+FiS4\!u7/2\O2!xT'iO1O3S4]!u`'ZQ2]Q2^O2!s7'!s`1i!s`&TQ2w!#;I&4RQ4TQ4KQ2NQ2Q!s:0FQ2!#lE$;!sS$1dQ4R!y`'S4^!yO1Q3@O5S4_Q1dg02HQS4`O1g02J;Q1dQ1Y!#A,+!s6'O3S4a!tw-!#?O'S4b!s=-!#>~'S4c!s=-!#>P0S4d!sB-!#>#0S4e!sB-!#=F'S4f!s=,!#<c$44O3S4g!s=-!#9r/!s:&!#9F/!s:&!#8m/!s:&!#8;/!s:&>!s:6!#7U/!s:&!#7+/!s:&C!tZ6D!tZ6EQ2eQ!#5N&!s:&H!s:$I!s:0J!s:$K!s:0L!s:$M!s:0O!s:$P!s:,!~`&Q!~H'Q!|y,!{7&Q!{#'Q!zZ23y!zZ,Z!#AT2!#C{-Q3u!sP<4Q!#Bf-Q3}!sP>1:Q3{!},/Q41!sU9:Q!#Bh+!|R%!{I3!s$9S4h!sC?i!|F$`!{],Q2pf`f3O2S4jf]Q23Q3EO1f^f\!#`i%[O2Q3AQ1`Q1`g02KdS4kQ11!sk$O2S4lg02MOS4mO2S4ng02O8S4oQ4lQ4mQ4oQ!sT,Q!}E$!s_%4Q4aO4S4p!#V[$!s_%XS4qQ3EQ3FQ1[Q3GQ3HQ3I!#Ud%!#90%!#Ul$O5!sp+7Q4pO3d!tr+!t<$RO1!tr/rQ11!~C%2S4s!td$!s9+Q4o!sY3Q!vE,O4!~~+4S4t!t|&sg02Q@S4ug02ReS4vQ4_O1S4wQ2t!#3V+Q4tO3df5f4g02TJS4xQ4`g02TkS4yQ3Ef]Q4jO!wA$zQ4zfVfU!$'W%!#YI$bf5O2g02VYS4{!t0$f1O3Q!#^e-f!#YN$!s,$yff!#^e&cf6O2f1Q4iO4Q1OQ1Ef2g02X?S4|Q2pfdf7O2faQ4wO3O3g02YnS4}Q2pfef8O2Q4wO2g00]JS4~Q1EQ!s\%ff9O2S50fcQ4QO3Q1EQ1jfdf0Q1kfiO1O3i2>2MapB012>g02[\S51Q50fh!sY$fEf7!wm$YQ1[O2S5!#\F$Yg02]OS53g02_4S54Q4QO2Q1[O3df0O8f4f1O6Q1jfcf4Q1kfh!v{%~Q2vQ3@Q2v!#mt$g02`dS55O1g02bVS56fkf0Q3l!u}&WQ55g02dGQ1sQ1UQ3PQ3c!s%'!#[?&aQ3^Q!#YI-3@O1S57!s7'!#Zg%!sI-!#Yd'!#Y\,!#`|13@!~O,S58O1S59!sS0!s:%:O1S5;!s?1!s:$<O1S5=!s?'!#Z+'^!s/4!tH15<!tC,>O1S5?!t&1!s:$!uU$A!s?1!s:$BO1S5C!s?1!s:$DO1S5E!s?1!s:$FO1S5G!s?1!s:$HO1S5I!s?1!s:$JO1S5K!u=4!#YI'!#YA'!#Y9'!#Y1'!#Y%'!#Xy'!#Xq'!#Xi'k!tA0!s%A5!#ad9S5!#aG,!u1%LO1S5M!s<3MO1S5N!s<3NO1S5O!#Y[DS5P!sA;!s$3S5!zC$4RQ!#?h+!#@0'!#?''!#?g'!#?T'gQ!#8i0S5RO<S5SO2S5TO3i2?1n!}q$?!}[$CQ55O1Q5T!#f}%!s6'6fjQ3@!|e+5TO3d!#ja%:O2S5Uf9O6!sX45U!sX0g02f9fkf;g02h9S5VQ3LQ19fhQ1d!#xt$5WO3O1S5X!s^%f7f6fdQ5S!sG$!|=$YQ28fcf5f4f0Q2;g00_oS5ZQ10Q1dg00b]S5[!#7{$5[O1g016[Q10f1O2S5\g00cgS5]Q10O1g00dES5^g00diS5_!s;'eTS5`g00f3S5aQ5ag00fSS5bg00g3S5c!$A_$8h!tB$5O2S5dg018AS5eQ5dO4g00hhS5fO7g00iHQ!t$&Q5bO2S5gg00ijf0f2Q!#5a+0k\f0f2!#5W&g00lHQ10Q2Lf1O3O4S5hi2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x1!xJ$C!sr$Bf0f0O2pB112Cf0g013_S5iQ1@!#|1%3!to$jO2S5kO1S5li2D7__arith!s|$Di2E7liafas!t5%EQ2BQ!si$g00W4S5mg02i]S5nQ3Cf;O1Q5XO2S5oQ3cO2O2S5pQ5pO2e!s^+Q5mQ5og02kBQ5SO1!sL%q!sC2ln!sC-r!sf$;Q!xd'Q!x_/Q5\Q!xN&Q5^!wB,`Q!x:$Q5bQ!x0&2nZS5sQ10Q5dQ5d!z]$o=S5tg00g^S5u!wG%O2S5vO4Q5fO7Q5gQ5!v%%@!w<%!w3%!w',!#ye%<!w1%Q2LO3!w6%Q5l!va%!vV&!sO'Q!v0&!#yZ'Q5YO2S5wO1S5xO3e!sP-rQ5qO2Q!s=%4~Q10Q3]!tD+f0!sj,28O2S5yO1S5zO3i2F1z!tr$F!~C$0Q5zO2Q!xi0]!vz%{g02odS5|Q3]!w&'!w#1g00cIS5}!vv&!|Y'17]S5~!w69!wM>Q5vQ5eQ!w3%3]O2S60!w3+!s^?60g00hAS61g019KS62!st$!sn$1UO2S63Q1@O3S64!sv&!x,=!#|>'!tP$Q2R!us$lO2O2f0!w|/O2S65!#5>%0!za/Q3^!v^$66Q5z!w{,!{'031G!{',67!sO&!w&8Q!v}2!{0B1DmS68!vl&60O3Q5eQ!v/%63Q13Q46O1O3!{'B!$%?$!u|,!$,^&!sc$2S69!v+3!sW&5xQ2@!#ol$6:O2Q69!~>&!sB%!z%$!s:$g0332S6;!~Z$p!{8$!v`/YO2S6<O2S6=!tE$<O1S6>O2S6?!$'+$6=!|8%4~!$K`$nNS6@!sa$!#Z{,XO2S6AO2S6BQ1A!#3m0nQ3Cf<O1Q!#9p'iQ!#9h$O2S6C!#4R%!tg+f0O2S6DQ!tS%EO2i2G1b!|V$G!tS%!#{w%jO2S6F!t='k!uP,!$49%OQ6D!th$!xi%G!sx&HO2!ss-0fj!~F$!sh9f0!uQ&I!sj%J!sj&K!sj&F!~n'b!sk%f0!sj6k!tS+!sd&L!sd22Ofj!t6&M!t[&3bQ2<f0!sW&N!sW'p-0Q!#6{?g0179S6O!zv9!#3/V!#76$GO2Q!#<V%!{4$S6Pg01EP!s`7f3O6O7S6QQ1^Q5a!|VB!#43&bO2S6R!t3$s!|Q$!|h%d!sF'XO2O3S6S!s6&6>!s6%T!#3m&8!#8t@i2H4__p!#=/$H!vf&!$4,'!z1$Uf!zO$V!wF+Q2Of!{B'W!wQ&XO2!$3#,C!s+$Hf!xj$kQ2IO2fkfHO3S6Y!}j%!x{06M!y]%ZQ5|Q!xZ%!#<6=!x4Q6P!w,Bd!#8@+2IO2S6[!#7H'S6\!wr,!#9D[6S!#99HSQ61Q!#8n,!x%CS6]!ws&6U!|r&!}E&^!#99+6!$6R$Q6!$6S&!wl/S6_f0!w_$2S6`!w_%O2S6aO6Q5kQ5|!x^$!#8aH!v=]R!v=IR!v=2!#<,Eb!#<,%b!#<,;bO6!zH&6FO2S6cQ5|!#5P$!z?U!yCh!#3P'!ztD!yCSd!vd$!y1,f1!$<\$1!y/8eQ!y#/fO6Q3Cf;Q1JO2S6gf9O6!#;~2!#9T'!#?M/19nS6hQ6A!#?P$g01;TS6i!s7+!#8K'j!#HU&!sy-6B!sE+kO2eQ6<g01?KS6lQ5!#<S/3S6mO6O3Q2Y!sj$r!#=e1g033LQ5SO1S6n!|2%o!t#&p!#=d%oQ5qO2!t4$;!#>m&!#>N-aO2S6qO2S6rQ66O2S6sQ!#>I,6r!#>I&Q!#>%'!si/6C!si$!#Ff'!s9&!$KY%Q6E!#<l/AQ!#=W'!sk+!#G@%`O2S6tO2S6uQ5{O2S6vQ!#=R;6vQ!#=&4`!sC&2Of0!si&wQ!#<k3!#IA$!tO%3`!#8X$x!sM5!#=0'!sM$!#GZ%yQ!#=1M!|]<!#;nI!#;W%!#;T$!v<$zQ60O3S6{Q5eQ!#;PK!#;H/!#;4$6yQ!#:w8Q!#:e'6ZQ!#6,${Q65O6Q6uQ5|Q3`!#65~!#65$z!#65Hz!#65T`!#65%`!#65;|O6Q6cQ!~v$!~l,6sQ!}}+6sQ!}j'Q!}R0!#3#2358!#KN%S6}O2S6~Q67O2S70Q!}R-6~!}R%!{%26w!tq$!zw96x!sC/!#LHdQ!yg&4!#L$E6y!tJ$!#Kh1!y;-!va$!vF%2l!vR&70!s2&!#Gc2g036cS71!uCpR!uC$[!uCF3b!#CH$!#N,33bQ71O2eQ5kQ6b!#8a'!s:%!#7-$!s2%!w}5!uC-!w}5!u`r{!u`L6y!u`:6y!u`'!x18!uh+70!s2&3AQ2b!$RT%5YO2S7!$R/8k!#pK$!s,$yfkO1O4S73f6!#8=%!#YX$wO4Q72!#Y]%!sg%73Q1AQ2apB0000Q6tQ34O4!tB$OQ2bf0!$Sx&8O2S74O3i2I1o!vs$Ig037[!tA$!so$f6!se'g039MQ73Q2pfhf;O2f6Q4iQ2}!$&d$Q3`Q34f4!#eq%4RO1g03;2Q4R!sM%!$g/$!wxe!#H\%Z!#Ms$!#5@,!#V%=Z!#8K$75!x'275e!y[m!tg&\O2!ycJ\!#WL93`Q6:O2!sG$eO=!#Zc$!xH'f6Q6qQ5yO4Q74!#Z]%!sB/}!sB-f`!#i]%1PO1Q1QQ1RfdO1!yU%g03;P!#6\&76O2!y'$PQ1XQ76O1O2O3ef!$[1$YQ1Z!s_%[O3ef^!s;$\Q1]!s;%_O3ef]!s;$bQ1c!s;%eO3ef\fcQ1dQ!$}b$e!#y2+5nQ3Cg03=<S77Q1Af=g03=YS78f1O1O3O!#XF,j!#XF+79Q5Q!#yY3n!|4%!s,$yfn!|4%:!t2%Q!t,%>Q78f2!t$3k!t$-;f1Q5R!{L$?>S7<fof:!#Z,2?!sc/l!sc-=Q3YO!}y$sQ5mQ7=Q3cO2!s1'!$/~%2!%+T$3@kfpfof;f3Q5j!#G?&LO2S7>fLg03B[S7?Q1A!tF,@!tF/m!tF-@!tF$Q1AQ7<fqf<Q6D!tQ&!s_%A!s_/n!s_-A!to,A!to-4O7!#DX$f0Q6@Q7@Q6AO2S7BQ6lQ7@!#G{/O6Q7<fpf;!vD&7B!uv,@!t,,@!t,-3O7Q!uQ%3CfAQ1J!u2+rf=Q6G!se$jQ7>f5!tW-!#]N$pO2S7Cf?!tE%qf!#Jw97CO2!#\$+!sv+4!tH&0!s\/fqO2S7DO2Q10Q7<fsf>Q6J!s[,6!tS&Ff0fqQ5|fqQ6dQ6ef0frfOO2!}p%O2!ta%rf=!ta2fq!tX65!tX7Q2Ofr!#Y&$7E!sV%!t`$tf?f0!sb,7!t_,Q7EQ5|Q7EQ6]Q6_f0fsfP!ta3sf>Q7E!uG0Q!#nD\Q6SQ5tQ!#nE+!#i6$TQ3WO1S7FO2!#f5C!#Gr$Q!#n:'6I!#`?$!sc%!#rK&ftO1!u?%!#mf&Ofs!v<$Q2<fs!sT&!vd&2Oft!sB%!vQ%vfA!vQ/9!vQ+1Q2<ft!sc$f0O6i2J1H!t4$Ji2K4POST!s4$K!s+5O8Q1j!}f$1kfoO1O3!#3\%AQ78f5!s7$2uQ!$b5$!yf%O!{K&0!{K%7DO3Q!$ad-s!#4a$!s,$yfs!#4a$GQ3F!$2r&PQ5QQ5RQ1IQ5OO1S7!$3-$2!#}R%!$'u'4P!#}d&RQ3S!}W,NQ3U!$~<&3!sI'!$+73!$'k'!$'['!$'K'4M!s/'!$%4'!$']&!$'+'!$&t'!$&d'!$&T'!$&D'!$&4'!$%|'4!s8'4FQ!$#:M7IQ!$5w&5RQ7HO5S7JQ!$8:&4a!vL$!$8H1!#5\$1!#5\-p!#5\,Kf6Q23Q7GO1f7flfkQ3AQ4nQ!$8'9!t=,!$8'&7L!$6,%nQ4qQ!x/%!$7~-!x5%!u,2!sk+7Q7L!$7~%!$7YF!uV,!$7Y/7M!tR&sQ4uQ4vQ7JO1S7N!sV&!$7O%7M!$7O%Q4xQ4`Q4yQ7Gf6Q7KO3O2S7OQ7Offf!#=92f!#;v/r!vZ+Q4{!t6$!#<z3v!{?%!s,$yfv!tz$!sp%4!sp/s!sp+!#<e%!|A$Ef2Q4|!sV&5!sV/t!sV,:Q7NO3O3Q4}!sP&6!sP/u!tr,7N!#Yl%E!s|,7!sR/v!xz-Pf<!wo'!$8G'=!$8G$y!$8G$L2MdpB012LQ51Q7Pfx!sY,fUf6!$%Y'Q53Q54!st+!$877<!$87$xO1O3fjf6f5g03C7!tt&8!tt/w!tt&S7QO2S7RQ2rQ7Ifuf6Q1h!$&v,3D`!sA%Q!%@b$!$&{$3FCfJQ78f>O1Q7QQ2rfuQ!$9P2Yg03GlS7Sf0Q2r!u$&!ub$?!uL,7S!sX$!sE'!$/y&JO2fIO6fGO7f4O9g03IPS7Tftf=f5!v]&Q!s6$Ef=!s6&f@f9O6f0O6g03K=S7UQ!%Ag0Q1mf|f7Q!%@]&!tZ$!#O^&2Q5jQ!sY,mf{f6!#8@$!sQ,Q7>g03KWS7VQ!#Mn4z!zd%!s,$yfz!|V%Wf5!#?4+1s!$F$/1n!$6+'7XO2S7YO2S7ZQ1M!$z\-1M!sg&1TQ4!wx$[!#>=$S7\!$zh$!#Hz+!t<64GO1S7]O2S7^O2S7_!${c45!%&y$7`O3S7a!sxE;O1S7bO2S7cO2S7!$|x%!se%e!seD17O1S7fO2S7gO2S7h!t_57>!t_%iO3S7j!su>2KO2S7kO2S7l!tT&!sZ$mO2S7nO2S7oO2g03L2S7pQ7WQ7Rf5Q5R!$@G'7Y!$e}%7[O1S7qf3!#Px%!$RA$WQ3MQ7qO2S7r!#<p%!sA%g03MWS7sQ7W!su4O5Q7rO3d!#Oj$g00`KS7tg03O8S7uQ1I!#<<$1M!#\Y$1!$s7$!s-$6O1S7vO2S7wg00a6S7x!|\$0Q7uQ2@Q2Bg03ORS7y!sm,!se&!$-U$!s4&O2S7zQ1MQ7v!s?&!s|%{O<Q!#S,e!t4-|!#QZ+!t1%}!#Q]B7w!#QU&O4!#QW&;Q5ZQ7tQ7uQ1MQ2e!v8%7vQ!y>%~Q!u~4Q7y!uV&7{!yI$f!u_'fO2S80!u_c7}!uO-!sy$1!uOD~!uO:!#eh}!$-r'!#h`,1sO2S82!u3'XO2O3O3S8!#Gn+!t>V83!#fS/!u&^!y8-!#k&D83Q7}!$1E%!#t$,!#g{G!$1A$7YO2S84O!%=K$RQ84Q2l!s4&!sM$7v!z+%2OQ84!s4&l!#6`$!#Y@4!t&-!#Tu'7RQ6h!$`0-!tA%!|/$O2Q6iQ!s2%S86!tT,6!tT22@Q1MO1S87!t\,6Q!s4%!t\+eg03P4S88Q7RQ85Q87O3eO=!#5w16@!sE%O2!#9@4!t}%7q!sx&!#L^$AQ6@!#>b%9O!#>b,x!#@X+89!sw&A!#;?5|!#;?$!s,$yf|O1O4S8:f7f0!tO8!t8%:!t8/y!t8-;!tm-!#T]'7Zg03Q^S8<Q89!w#$!#]V-!tX+{!tX%!s,$yf{!tX%=f6Q!#<D65m!sr$!v&,!#cp$7\!#cY-7\!tT&I!#e6%7\O2Q2cQ8:f7!s}'!#Oa$M3Hrd!y?$M!s+%Q7VQ7aQ7oQ!#9s9^Q2eQ3c!#9k63cO2S8>O2S8?!#9n,Q!#9i4^Q2eO5Q8>!#9i'!#6H&!#8p%!#6M&!#8x&!#4}$@!#6R9!#9M17z!#6\%!#6Qe|Q5eQ!#6FD8@!#6F2S8A!uP02e!#8r+f!uF&B!uF9!u3'!u<l81!u<JB!u<5C!#8_~!#8_6!#8T+]!#8T&D!#8T_D!#8Tj!v_+S8E!#8WGDQ81!#8W`^O2S8F!#7%+F!#8W2!y^$G!#6|&F!s7$!#8Zc!tD$H!#8Z,!s2$S8I!tW,I!#8Z42eO1S8JO2S8K!t_'IQ8J!#8]0Q!#8X%HQ8J!#8X=HO2!#Ik5!t{$!$C7$O2S8L!#8[-89!s\%!#8=-!#7x%2eO4S8M!sr38;!sr+!#7]&S8Nf0Q7_Q!#7[%^!#7[0!#7>$!#KU6mQ89!th-O!#7A+`!#7A/`!#7A&S8P!#7D&`O2S8Q!#7G+!t-%f0O6!#7:$!s+%Q7VQ7eQ7n!#7@:c!#7@'!#6}Bc!#6}-8AQ!~C~!~CDb!~C'R!~C`R!~CH!}nJR!}ndcO2S8S!|=,S!|=+!}c,S!}ci!t9$T!}c-!s2$S8U!tL,U!tL,!}P+U!}P<T!}PAT!}P'!}55TO2Q!|O%d!|O'c!|O7!#T+%!|418PQ!{k/d!{k=jQ7m!{k;gQ!$|o+!#@27!#q:&S8VO2S8W!|8Ag!|8&V!|8~!|8D81!|0%X!|0`X!|0oX!|0dgO2S8Y!zb,Y!|06Y!|0i!t9$Z!|0-!s2$S8[!tL,[!|06[!|0<Z!|0AZ!#:Z=!z='!#8u$\!|P3Z!#:_-!#:P8!sh/!#:U+]f0Q7h!}+'g!}+7h!#:U;!tc1^!}L,i!#:Z/i!#:Z+_!#:Z&iO2S8`!}m,h!}m:!}d9k!}d1!}DCk!}D~!}DL!$-[%K!#:V&a!}L`a!}Loa!}LdkO2S8b!{~,b!}L6b!}Li!t9$c!}L-!s2$S8d!tL,d!}L6d!}L<c!}LAc!#:V'!}+4cO2Q!|P%l!|P'k!|P7!#f-%!|018_Q!{g/l!{g8O4!s$-5i2N3FM!#S~$N!%jv/y!#Uc$!s,$yfy!#Uc$e!%jv+5!$3x'SFS8fQ7JO1O2f4Q23Q8eO1O5frO2fqO3ei2O3LF!#q_$Oi2P3EQ!s3%Pi2Q2HK!s2$Qi2R2HR!s2$!s+%Li2S2R!sP%SOMi2T3P0'!ty$Ti2U5vals!s5%Ui2V3FMc!s3$V!sW$!s{&!su%i2W2Mc!s2$Wi2X2R!s2%X!#vX+79g03TjQ5S!#v?+7:Q7;f1g03VV!$6R$4Q!$3K27=Q!$Pn$g03X!$sH$!s=%g03Ym!$70%!s8+[[!s8&f2O7!w40p!w4%!s,$yfp!w4%g!w4,4!w4+]J!sj'3!w1$g!w1$iO2fh!&0?6pB112!$'M$4eOPi2Y2SC!vF$Yi2Z3FMa!s3$Z!t\0i!t\%!s,$yfi!t\%h!xj4Q8fQ4_!xe-h!tZ$!}k$7Q29faO2!xm$[3LF!%0o$[i2\3EQ!s3%\!wj/!s+$>i2]2R!sD%]OMi2^3HR!~2%^i2_2P!s2%_i2`2HL!s2$`i2a4vals!s4$!uD%Q!s+$Ri2b4_H10!su$bi2c3_H9!s3$ci2d3_H8!s3$di2e3_H!$,k$ei2f3_H6!s3$fi2g3_H!#tn$gi2h3_H4!s3$hi2i3_H!#9|$ii2j3_H!#u`$ji2k3SP!tC%kf1f0O2n210100001012!s/$00i2l6hd_s!$e`%li2m3_H!s3%mi2n3_H!sj%ni2o2_H!s2$of;f:f9!&?N0!t2$<i2p5!sv$i2q!s/$1i2r!s/$3i2s!t9%0n7!tK%!t\+<112p12q12r12s12=12<12;12:12912812712!#3F$Ji2t5HCONT!tY$ti2u5HKnil!s5$ui2v2H!s2%vi2w2Hh!s2$wi2x4Hrdr!s4$xi2y3Hf!~2%yi2z3Hlt!s3$zi2{2HP!s2${i2|1!}w%|i2}5mode!t$%}i2~1M!s1$~i301!yL$30i313can!s3$1i327conten!t$$32i333buf!s3$3i343sp!vx$34g03_7f0Q19Q1G!%sQ%0O2Q1!$Ws%32Q28O3ei354RCa!wc$35o").
Qed.

Theorem hdr_diag_overrun {RCa1 : RunCtx}  :
  hdr_diag_stmt (fun content => (6 <= length content)%nat /\ Z.of_nat (length content) < 6 + hdr_cfglen content) Spec.msg_overrun.
Proof.
  intros sp0 buf content can R M model K HP [Hge Hov] Hfd Hrdr Hh Hl HKnil HCONT.
  pose proof HP as [_ _ _ [SP0 _] _ HLL _ _ _ _ _ _].
  pose proof (hd_regs_ok sp0 buf content can R M HP) as HR.
  pose proof (hd_know_long sp0 buf content can R M HP Hge) as HK.
  pose proof (hdr_cfglen_range content) as CR.
  set (vals := hd_vals sp0 buf content can R) in *.
  assert (HL : length vals = 43%nat) by apply hd_vals_length.
  assert (P0 : vals_ev vals 0 = Z_to_bv 64 sp0) by reflexivity.
  assert (P3 : vals_ev vals 3 = Z_to_bv 64 (Z.of_nat (length content))) by reflexivity.
  assert (P6 : vals_ev vals 6 = Z_to_bv 64 (hdr_b0 content)) by reflexivity.
  assert (P7 : vals_ev vals 7 = Z_to_bv 64 (hdr_b1 content)) by reflexivity.
  pose proof HR as HR0.
  (* [comment removed for export] *)
  run_block_lf HR HK HD_FUEL HD_STOPS scr_taken 43%nat.
  { (* [comment removed for export] *)
    unfold sc_denot. fold cfglen_x. cbn [edenot].
    rewrite (cfglen_val content vals P6 P7). change (ev (ENVh content vals) 3) with (vals_ev vals 3). rewrite P3.
    rewrite alu_add. unfold v_add. cbn [branch_taken]. unfold bv_ltu.
    rewrite (u_small (hdr_cfglen content)) by lia. change (bv_unsigned (Z_to_bv 64 6)) with 6%Z.
    rewrite !u_small by lia. apply Z.ltb_lt. lia. }
  clear HR HK. intros Ra Ma HR HK EQa LFa. cbn [s_pc s_regs s_log] in HR, EQa, LFa |- *.
  assert (FMa : frame_mod M Ma (hd_regions sp0)).
  { rewrite EQa. apply hd_block_frame; [exact SP0 | exact P0 | vm_compute; reflexivity | exact LFa]. }
  clear EQa LFa.
  (* [comment removed for export] *)
  hd_stdio_then_join vals content sp0 Spec.msg_overrun msg_overrun_img 0x10368 HL P0 SP0 HR0 FMa Hfd Hrdr Hh Hl HKnil HCONT HR HK.
  (* [comment removed for export] *)
  clear HR HK. intros Rc Mc HR HK POST.
  assert (FMc : frame_mod Ma Mc (hd_regions sp0)).
  { eapply hd_sw_frame; [exact SP0|].
    rewrite edenot_add_lit in POST. unfold adenot, v_addi in POST. cbn [a_base a_off edenot ev ENVh] in POST.
    rewrite P0 in POST. rewrite (u64_lit sp0) in POST by lia. rewrite !u64_lit in POST by lia.
    replace (sp0 - 192) with (sp0 + -192) by lia. exact POST. }
  clear POST.
  set (vals' := vals ++ junk_vals Rc) in *.
  assert (P0' : vals_ev vals' 0 = Z_to_bv 64 sp0) by reflexivity.
  run_block_lf HR HK HD_FUEL HD_STOPS scr0 75%nat.
  clear HR HK. intros Rd Md HR HK EQd LFd. cbn [s_pc s_regs s_log] in HR, EQd, LFd |- *.
  assert (FMd : frame_mod Mc Md (hd_regions sp0)).
  { rewrite EQd. apply hd_block_frame; [exact SP0 | exact P0' | vm_compute; reflexivity | exact LFd]. }
  clear EQd LFd.
  apply HCONT.
  - (* [comment removed for export] *)
    eapply (same_regs_sound _ sr_HD _ R Rd hd_kept); [ | | exact HR].
    + vm_compute. reflexivity.
    + subst vals'. apply env_app_regs; [rewrite HL; vm_compute; reflexivity | exact HR0].
  - (* [comment removed for export] *)
    eapply frame_mod_trans_same; [|exact FMd]. eapply frame_mod_trans_same; [exact FMa | exact FMc].
  - (* [comment removed for export] *)
    exists (Z_to_bv 64 0x93678), (Z_to_bv 64 0). repeat split; krd_solve HK.
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
