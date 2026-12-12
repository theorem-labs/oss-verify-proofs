(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import WsegFast PropExec CatExec CatSim SeqExec StoreOk Frame StreamSim ShapeAlg Nodes AgentLib SpecConsts SymExec SymExec2 SymExec2Sound SymRun SymDrive SymDriveX LibKnowFrame SymAux RefMemcpyLib RefNodes Hoare. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import U9ExitBase U9StdioDefs U9StdioWrite U9LibStdioCall U9ReadBase U9TargetPre U9Header_defs.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Spec.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9 Require Import U9SoDefs U9PrintfFirst.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U9LfHdr () := KReplay.lz_vm "#$~3I:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW4MrP97U9LfHdr6hd_pre00C9!t;s=SymExec2Sound4SX2S7regs_okC!uP~!uP'5sr_HDI47Corelib4Init5Logic2eq00I45stdpp9bitvector;definitions2bv00K!sc+7Numbers7BinNums1N02!sD=8positive!sKI3C8!v,s8PropExec4getrK!uaD1!tvG!sK>1Z!ua/!w1-4True01C!tP@7Z_to_bvC56Stdlib6ZArith6BinInt1Z3sub!sC<6of_natC!tM19Datatypes6length!xx83and00!t%<2leI!uj?!s`=6modulo!vP@1!uf=add!tc>t!s_=pow!~$u!|k$;U9TargetPre?stack_writableZ!|t9or00I!w\<option!|s/!sH:2!sj<4list00!|M~3rdnC4ELinuxProcessSemantics?!s<23Run<run_segments!#5<t5WorldQTgtO_!sk9_!sg$1M?loaded!tZ,!vBt6RunCtx6rc_inp!t-|5rc_s!t,~rc_mb!zB<3nat!#503!sE21!{$D1!yYK>Riscv!sE+@word_to_le_bytes!#6a72eq01!~Su8!#=U&3SX22ev!#3]y:U9ReadBase@!#>\%_by_indexI!w>@0!#8@15Peano2l!#8X,5Lists7ListDef3nth!u<~!u<&8all_regs!wY~3SX26edenotI!t4~SX24expr00K!t4~!t4+1!~Du7SeqExec9getr_zeroC!|Q78eq_ind_r!sD23Nat3addC;!#F-~!#F-%Entry5hd_EJ!#<>7!#B%$0C4!#>:%9micromega;ZifyClasses;rew_iff_rev!sQB5mkrel!#?224Znat5Nat2Z6inj_ltK!#<n@1I!t55:ZM!t@,!s}$!vT$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'!vg7!su%5eKind!#?\<uni!t\?4kind01K!tXL!sQ77EnvRing5PE!|%$!stD3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#Cg=!sF%1!t@A=!t@0C!y7<4find!#8+y=U9Header_defs1J!#8$~SX26adenot!#6r~SX25saddr01!#8%~!#8%'2!#Lw?3!#P,@;bv_unsigned!#WM~!#WM+u_smal!#5q>9is_nonneg!#5$?2!#4bE8!sJF5!~^I3!#3PD2!sIE7!{F~!{F%_base!t4~!{F$a_off!{D~!{D,3K!#IV95Riscv5Instr5aluop!#@sv9SymDriveX>!#DB$_add_lit!#5e~!#5e'3spx!#?OA7!#?z%!#?vDapp!}'>8inj_succ!}&@!{kF3!}%F3I!#S9{!s,%00C!yM@7Prelude5bvmapI!#PQI5State5Model!#XiwShapeAlg4TSet!tdQ7FdEntry!up=!s^99fd_lookup!s^Q5m_fdsK!trY1!t:Q@m_channel_r!|'$!seQ8m_halte!#B+=prod!vXTm_vm_lazy!yVRevent!#GJ,!#SP$4List2In!#l-~!#l-&7hd_kept!{%u5Frame9frame_mod!uD~!uD+:hd_regions!#nQ9x!#q:v!#WC&ExitBase:file_cleanI!~y}8realizes00K!#dkM6config!#;iv!#ov+mkst!#gW~fx!#h^~7seg_rom!#7~}6t_emi!vBv4Spec1W!t#z9msg_short!~,~!~,3s_ok!#BC~!#BC'4ENVh!#6t~!#6t-vals!t:~!t:+=hd_know!w}&!#O@~!#O@'!t>$!$#g~!$#g+6kn_HD!vh~!vh,>!w|&_!#{1$!#p<uSymRun7!t3$ev!uJ~9=U9PrintfFirst9rz_run_lf!{d~!{d,HD_FUEL!t:~!t:+8HD_STOPS!#3G~!#3G+scr!#l4~3SX29sym_state!#uj=!#gZ$2!#nu~SX26se!#K/$K!t6~!t6-1!uF~!uF$k!uF~!uF/!t6&5!t6~!t6/6!t6~!t6/7!t6~!t6/4!t6~!t6/!z-~!z-$8sidecond!z0~!z0%7scripts!uI~!uI%!#4L,0I!uJ~!uJ/!#ob=prod!$'=~!x5&ym_exec!#eB~SX25carry!t3~!t3$s_logK!$'c96Forall!vqw!#Dv58sc_denot!#jI~SX26s!$+yy!uJ69mem!uK{!va7log_flat!#GG~!#GG-block_frame!#GGxAux;log_covere!#\E~!#\E';hd_s!#\F&9!t>x>U9LibStdioCall9stdio_res!#]F{!t@2:!t@%callK!uY~!uY81!#LX~!#LX0E!u],!$&6$_po!#]Aw!#s4&8blobs_ev!#=x~SX23env!#7=v!x%75sc_wb!t:~!t:3p!#ssD4!#}RH!#c|vAgentLib7u64!#x_}!v724sc_l!$EA8or!xx~!xx4sp!ug~!ug2s!#qOQTASK_SIZE!#_P~!#_P'!#dK'_img!$#h~8kimg_rdn!#s@69nth_error!xr~!xr2fd!$Zw;3app!#6^}9junk_val!#=0z;U9!ua$Defs7sw_post00!#?]~!#?]/w!#B&%!~G76!$G7$!#BF{?same!#kH$sou!t7~9!t7+!|D~X<env_app!t7z!#f<%:sr_vars_l!#|C{D!#|C'_trans_same!$Vt9x!#a\3!$e&,1!}O~9kread_rdn!t3~5!t3$!#~&2!$Va%e!$fx4!$MM3e!#ND~!#ND'4flat!{A~X;!$Ec$_lit0!#S3~SX24s_pc!#?D~!#?D1!#:d~!#:d1kn!#@X~!#@X0f!t9~!t9-7sc_buf!#C%~!#C%,8!t<%sz!t=~!t=-6sc_ret!#|4~!#|4,r_diag_stmt".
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
  [(Z_to_bv 64 (sp0 - 512), 384); (Z_to_bv 64 0x23f10, 232)].

(* [comment removed for export] *)
Definition hd_kept : list reg := [2; 3; 4; 8; 9]%bv.

Record hd_pre {RCa1 : RunCtx}  (sp0 buf : Z) (content : list byte) (can : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop := HD_PRE {
  hd_sp    : getr R 2 = Z_to_bv 64 (sp0 - 128);
  hd_s1    : getr R 9 = Z_to_bv 64 buf;
  hd_s3    : getr R 19 = Z_to_bv 64 (Z.of_nat (length content));
  hd_sp0   : 0x7fff80000000 <= sp0 <= 0x800000000000 /\ sp0 mod 16 = 0;
  hd_buf   : 0x95000 <= buf /\ buf + Z.of_nat (length content) <= 0x7fffff800000;
  hd_L     : Z.of_nat (length content) < 2 ^ 26;
  hd_stack : stack_writableZ M sp0;
  (* [comment removed for export] *)
  hd_img   : forall i, 0x10000 <= i < 0x22ed0 \/ 0x22ed8 <= i < 0x24100 -> M (Z_to_bv 64 i) = None;
  hd_got   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) M (Z_to_bv 64 0x22ed0) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0x944b8));
  hd_can   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) M (Z_to_bv 64 0x944b8) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 can));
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
       (exists wp rp : word, file_clean M' 0x23f10 wp rp) ->
       realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R' (Z_to_bv 64 0x14aec) M' (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) K) ->
    realizes (run_segments RSEGS rc_inp rc_sp rc_mb) (mkCfg (mkst R (Z_to_bv 64 0x149f4) M (seg_rom (run_segments RSEGS rc_inp rc_sp rc_mb))) model) (t_emit (Spec.W 2 msg) K).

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
   KWr (SA (ELit 0) 0x23000) 0x72000;
   KImg 0x10000 0x22ed0;
   KWord (SA (ELit 0) 0x22ed0) 8 (ELit 0x944b8);           (* [comment removed for export] *)
   KImg 0x22ed8 0x24100;
   KWord (SA (ELit 0) 0x944b8) 8 (EVar 9);                 (* [comment removed for export] *)
   KRange (EVar 2) 0x95000 0x7fffff800000].
(* [comment removed for export] *)
Definition kn_HDs : list kentry := kn_HD0 ++ [KRange (EVar 3) 0 5].
(* [comment removed for export] *)
Definition kn_HDl : list kentry :=
  kn_HD0 ++ [KRange (EVar 3) 6 67108863;
             KWord (SA (EVar 2) 0) 1 (EVar 6); KWord (SA (EVar 2) 1) 1 (EVar 7);
             KRange (EVar 6) 0 255; KRange (EVar 7) 0 255].

Definition HD_FUEL : nat := 5000.
(* [comment removed for export] *)
Definition HD_STOPS : list Z := [0x1c858; 0x14aec].

Definition hd_sregions : list sregion := [(SA (EVar 0) (-512), 384); (SA (ELit 0) 0x23f10, 232)].

Lemma hd_itinerary {RCa1 : RunCtx}  :
  let a := sym_exec (run_segments RSEGS rc_inp rc_sp rc_mb) HD_FUEL true HD_STOPS scr0 (SS 0x149f4 sr_HD [] kn_HDs 43) [] in
  let b := sym_exec (run_segments RSEGS rc_inp rc_sp rc_mb) HD_FUEL true HD_STOPS scr_taken (SS 0x149f4 sr_HD [] kn_HDl 43) [] in
  (s_pc (fst (fst a)), snd (fst a)) = (0x1c858, [])
  /\ (s_pc (fst (fst b)), snd (fst b)) = (0x1c858, [SCBr true BC_LTU (EVar 3) (EAlu ALU_ADD cfglen_x (ELit 6))]).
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
    ltac2:(KReplay.run1z (kr_t_U9LfHdr ()) [] "#&CMp%1p%2p%3p%4p%5p%6p'2p,2HPg0000S10p,4RCa1p,3sp0p,3bufp,7contentp,3canp,1Rp,1MO7Q!sVPg001]p,1Eg003JS11p,1RO3S12f0g0054S13g005NS14g0061S15g006OS16Q!s%1g0074S17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g007YS1?p,1Rg0099S1@Q!t%$9\S1A!sx$!sp&BO1S1Cg00:AS1D!s@/Eg00:_S1FO3O2S1Gg00;;S1HQ1=g00;a!uw%Q!s[&!tL$IO1O2O2S1JO3Q13Q1>Q!tS%Q1@Q1C!sR$AQ!u4%KO1Q!t&'LQ!s}$!vk%O2S1M!sf@KO1!sc-NQ!tb'<>S1Og00<^Q14Q15Q19!uA%P!wg,O2S1QO1S1RO2O3g00=>S1SQ1Sg00=YS1T!uG'!s%}A!s%O!wS&UO1S1VO1S1WO1!s$7S1X!s?9!s$MS1Y!xB%O2Q1T!xM1!s%~!s%=I!tr7ZO1!s$aS1[!zc%\Q!}4$>5S1]g00>S!ui-!|e$^O2g00?3S1_O3S1`O2Q1SQ1\Q1`!s/$!yBMA!s+-KO1S1a!tX%b!tw?!{u'Q1Tg00?QS1c!s9%Q1RO2!w`m!z9;!ygd!w,%dg00?nS1eQ1Rg00@JS1fQ1E!u6'!v9+!{P&gO1S1h!s2%i!sh%jg00@g!#6v'1M!ze&3S1kQ!x&$BZ!wW-ZO1f!{&$ef!z~5A!ui-!ur/!s2%9O1S1l!u@5S1m!s3/nO2!xz&!xq2AQ!sO/!tT=!t`5!s%+a!tL5!s$-2!tH%3g00C4S1oQ1PO!v1$!#5[$f1O2O1g00CVS1p!sC$O3pB1000i201ipB1120S1qQ13Q1og00D8S1r!sO$S1sO1S1tg00DXS1ug00F7g00G0g00I<!wE&!t+$J\!s4/L;!s4+O4S1v!t],Q1n!|Q$MZS1wQ!s%7g00N9S1xO!vv$yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20O4g00NXS21Q1sg00O:S22Q20!t;'!wP2!xG/!w12!}-@O2S23!w0$3S24!vH$tQ1uQ!uP&23Q20O4Q!tT$Q!tO-!#>:$!wi%O3S25!y8'_!s@'Q1e!s1%Q!{i,<!t?%6!{Q$27!t=41MQ1Q!t='!#:f-O3S28Q12i217hd_cont!xM$1i228hd_can64!s8$2i236!s8%!s6$3i246hd_go!sX%4i256hd_img!s6$5i268hd_stack!s8$6i274hd_L!s4$7i286hd_buf!s6$8f0!#5l&dQ1jQ1kQ1qQ24Q25Q27Q28g00PBS29Q1>!vI+sp0O2S2:!{5$Q1>g00P\S2;p,1EQ1xO2S2<Q2:O3Q!s^&M!sP'Q!sK'yO2S2=Q1M!sK,!t'%1LO2S2>!sW4zO2S2?Q2>O3g00R>!s<%1!#A]%T1S2@g00TPS2Af0Q!zq:!s%T20O1S2BO1S2CO1S2DO1S2EO1S2FO1S2GO1S2HO1S2IO1S2JO1S2KO1S2LO1S2MO1S2NO1S2OO1S2PO1S2QO1S2RO1S2SO1S2TO1S2UO1S2VO1S2WO1S2XO1S2YO2S2ZQ2@Q2Z!#B,/g00ThS2[Q14Q1!tb$\f1g00UDS2]!#BJ&_Q1FO3S2^O4!}{$VoS2_!vP$2[g00XUS2`f1Q11g00Z;S2aQ1_O1O4O2O3i292H!#3t$9f1Q2AQ1xQ2Y!sn$[ap,1RO1!#Cg02^O2Q!t-'!sq&2O3e!sL2[Q2\!sr$]Q!tg%!sZ+[Q2`Q1xQ11Q!tY0epB0129!u|$@!tX$wf0O1!t\$!t'8wf1O1!t/<!sD%!t33!u`&0!t-%Q1x!t/&S2bg00]ES2c!#FK-H!w#$O!sQ'!#;p%2d!sJ$!#Fu87!#Fp+2ef0O3i2:1b!uR$:!{c&2dO2!{Q&g00]cS2fQ2D!t3+2!wD$^:S2g!tr+1Fg00_jS2hg00`FS2iQ2bQ1e!tA,DQ1;O1S2jO2S2kg00a1S2lQ2@Q1]!ud$OQ1eg00aVS2m!s~,!se&29Q1]!s4'O2Q2YQ2j!s<&!sy%nO<g00b8S2og00bXS2pO1Q1rQ2pO1g00cDS2qQ1]!s3%bS2r!s3'd@S2sg00ddS2t!s;'eOS2ug00enS2vQ2vg00fNS2wg00fnS2x!#>m$gYS2y!th0S2zg00h<S2{Q!sA%!tm%|O4g00hcS2}O7g00iCQ!t;&Q2wO2S2~g00ief0f2Q29g00jWS30g00k7S31!yx%!s6%Wf0f2O2Q31O3dg00lC!tO$_f1O3O4S32i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=Q2kf0i2>7__arith!s<$>O4i2?7liafas!sO%?O2O6!#5^&e!{4&g00lbS33!z@0!|{:!{5'!{w;!x`&!},E!}0&O1S34!}5>!|r&O1S35!tD;35!}9Ay!t-%!}+$g00nI!uk&oog011VS36!u+$g013<Q1IO1S37O2S38O2S39!}=-Gf0O3!|t'!}z$2:!sE/!#?a&cg013ZS3:Q1=f0O2Q37!#>E$!sb01J!sb+f!#@D'cQ!s\$Q2:O2S3;!s`7]!#K`&]!tG'J!sd+f0!sX+i2@1z!s]$@!#;V-Q1c!sf&!sO&2Q3;g014D!s=&!}\&R!wX&]p,1LQ1RO3S3<eS3=Q3<g0161S3>Q1QO1S3?!#@f$!sZ$S3@Q1Fi2A4cstr!z2$Ai2B5heq_L!s5$BQ2h!|a$oQ!~<116VQ1]f1O2S3AQ!~9+174S3B!|w,uQ!~&$Q2wg017XS3C!sB7Q2s!s=9x!tJ$!~N%YO2g018<S3Dg018cS3E!s>$!xl$FO4Q2}O7!spA3FQ3D!sv'[O2!s[&O7Q1pQ2vO1Q!tn^_O2S3GQ3DQ!t\M2{g019F!sl-EO2Q1=O3!ti+O8Q2~Q32!#3b$!#3V$!#3M$i2C4__x1!yM$!#4A$!#F3$Y!#L+$Tf0!u\%!#L^'_f1!#LE$1Q!#F4$!#J~$!}6$Cf0!yj%fEO!t;%>i2D;!#4>%_de!#4z$D!#4B$GfIO6Q2<f9!#4P'!|`-!{}'!#4_%19iQ38!#:f&1;O!s4+!#4g,GQ39O3!#5<+1=4g01>ZQ!~O&Q2aQ37O1O3!sk$?Fp,1E!sC+37O3!tX/!sl+A!sB$!#5z=y!#5u;y!#5pG34O1S3H!#5l>35O1S3I!#5h;I!#5h@z!#?v$3JQ!#?q9z!#?l%3K!#56,!#_c5!#TU$3L!#?t&3M!#5y-9Q1>Q3K!#?o'Q!#?j%z!yX$2gQ1zQ1FQ2hQ2iQ3JQ1eQ3L!#<Z$3NQ!#??3Q2mQ1z!sI$9!{T$L!#?'+nO<!#3X2Q!#>i%!#3Q&!}%G!sy%{Q2|!|~+!|89Q3Nf0!#<T&!#<I33M!wV'33!vk'!yC:z!yC<z!yCIHO1S3O!yC@IO1S3P!yC<P!yCA{!yC&Q!yC;{!yC'R!yC>8O1S3S!y>+T!y>5R!y>4{!y>+{!y>-Q!y>$S!y>&U!y>:{!sI$!y>%S!y>uS!y>LU!y>?T!y>/{!y>?{!y><{!y>IOO1S3V!y>@PO1S3W!y><W!y>A|!y>&X!y>;|!y>'Y!y>>BO1S3Z!y>+[!y>5Y!y>4|!y>+|!y>-X!y>$Z!y>&\!y>:|!sI$!y>%Z!y>uZ!y>L\!y>?[!y>/|!y>?|!y><|!y>IVO1S3]!y>@WO1S3^!y><^!y>A}!y>&_!y>;}!y>'`!y>>gO1S3a!y>+b!y>5`!y>4}!y>+}!y>-_!y>$a!y>&c!y>:}!sI$!y>%a!y>ua!y>Lc!y>?b!y>/}!y>?}!y><}!y>I]O1S3d!y>@^O1S3e!y><e!y>A~!y>&f!y>;~!y>'g!y>>UO1S3h!y>+i!y>5g!y>4~!y>+~!y>-f!y>$h!y>&j!y>:~!sI$!y>%h!y>uh!y>Lj!y>?i!y>/~!y>?~!y><~!y>IdO1S3k!y>@eO1S3l!y><l!y>@20!y>&m!y>:20!y>'n!y>>9O1S3o!y>+p!y>5n!y>320!y>'20!y>-m!y>$o!y>&q!y>920!sI$!y>%o!y>uo!y>Lq!y>?p!y>-!vf&!y>920!x,;20!y>IkO1S3r!y>@lO1S3s!y><s!y>AB!#[M,Q1M!xz-L!x[,fVQ2=fF!#O_+!u[0B!u[<B!u[IrO1S3t!u[@sO1S3u!u[<u!u[AC!{s&v!{s;C!{s'w!{s>6!#Bf%xO1S3y!{{+z!{{5w!{{4C!{{+C!{{-v!{{$y!{{&{!{{:C!sI$!{{%y!{{uy!{{L{!{{?z!{{/C!{{?C!yF<C!yFItO1S3|!yF@uO1S3!#=d;3}!yFAD!yF&~!yF;D!yF&40!yF>A!yF%41O1S42!yF'43!yF440!yF4D!yF+D!yF-~Q1eQ42!yF%44!yF:D!sI$!yF$42!yFt!sy%!yFG44!yF>43!yF/D!yF?D!yF<D!yFI|O1S45!yF@}O1S46!t7;46!yFAE!yF%47!yF;E!yF'8!#3f@gO1S49O1S4:!yF+;!yF58!yF4E!yF+E!yF,47!yF$:!yF&<!yF:E!sI$!yF%:!yFu:!yFL<!yF?;!yF/E!yF?E!yF<E!yFH45O1S4=!yF?46O1S4>!yF<>!yFAF!yF&?!yF;F!yF'@!yF>hO1S4A!y>+B!y>5@!y>4F!y>+F!y>-?!y>$A!y>&C!y>:F!sI$!y>%A!y>uA!y>LC!y>?B!y>/F!y>?F!y><F!y>I=O1S4D!y>@>O1S4!zO<4E!y>AG!y>&F!y>;G!y>'G!#3^@UO1S4HO1S4I!yF+J!yF5G!yF4G!yF+G!yF-F!yF$I!yF&K!yF:G!sI$!yF%I!yFuI!yFLK!yF?J!yF/G!yF?G!yF<G!yFIDO1S4L!yF@EO1S4M!yF<M!yFA!#p+$S4N!yF;H!yF'O!yF>VO1S4P!y>+Q!y>5O!y>4H!y>+H!y>-N!y>$P!y>&R!y>:H!sI$!y>%P!y>uP!y>LR!y>?Q!y>/H!y>?H!y><H!y>ILO1S4S!y>@MO1S4T!y><T!y>AI!y>&U!y>;!$Vd&4V!y>;^!y6+W!y65V!y64I!y6+I!y6-UQ1eQ1^!y6&X!y6:I!sI$!$&_$^!y6t!sy%!y6HX!y6?W!y6/I!y6?!#z?;2I!y6ISO1S4Y!y6@TO1S4Z!y6<Z!y6AJ!y6&[!y6;J!y6'\!#3N=lO1S4]!y>+^!y>5\!y>4J!y>+J!y>-[Q1eQ4!$9#%4_!y>:J!sI$!#3N$]!#3Nt]!y>L_!y>?^!y>/J!y>?J!y><J!y>IYO1S4`!y>@ZO1S4a!y><a!y>AK!y>&b!y>;K!y>'c!y>>aO1S4d!y>+e!y>5c!y>4K!y>+K!y>-b!y>$d!y>&f!y>:K!sI$!y>%d!y>ud!y>Lf!y>?e!y>/K!y>?K!y><K!y>I`O1S4g!y>@!wj$h!y><h!y>A!#A&%!y;%2>!xz-N!#bC,iQ2?fY!#bC9L!u[<L!u[IgO1S4i!u[@hO1S4j!u[<j!u[AM!{s&k!{s;M!{s'l!{s>6Q3!$ZH$4m!{x+n!{x5l!{x4M!{x+M!{x-k!{x$m!{x&o!{x:M!sI$!{x%m!{xum!{xLo!{x?n!{x/M!{x?!#Gg;2M!yCIiO1S4p!yC@jO1S4q!yC<q!yCAN!yC&r!yC;N!yC's!yC>A!yC+t!yC+u!yC5s!yC4N!yC+N!yC-r!yC$t!yC&v!yC:N!sI$!yC%t!yCut!yCLv!yC?u!yC/N!yC?N!yC<N!yCIpO1S4w!yC@qO1S4!$YI;4x!yCA!$9~$S4y!yC;O!yC'z!#3`?4!$OZ$4{!yC+|!yC5z!yC4O!yC+O!yC-y!yC${!yC&}!yC:O!sI$!yC%{!yCu{!yCL}!yC?|!yC/O!yC?O!yC<O!yCIwO1S4~!yC@xO1S5!#y0;50!yCAP!yC%51!yC;P!yC&52!#3`?!yC&53!yC'54!yC452!yC4P!yC+P!yC,51Q1eQ53!yC%55!yC:P!sI$!yC$53!yCt!sy%!yCG55!yC>54!yC/P!yC?!$DK;2P!yCI~O1S56!yC?50O1S57!yC<7!yCAQ!yC&8!yC;Q!yC'9!#3`@!%+4$5!#nt'5!#nt459!yC4Q!yC+Q!yC-8!yC$!#nt%5!#nt:Q!sI$!yC%!#ntt5!#ntK5!#nt>5!#nt/Q!yC?Q!yC<Q!yCH56O1S5!#nt?57O1S5!#nt;5!#ntAR!yC&!#nt;R!yC'@!#3`@!yC&!#ny'5!#ny45!#ny4R!yC+R!yC-?!yC$!#ny%5!#ny:R!sI$!yC%!#nyt5!#nyK5!#ny>5!#ny/R!yC?R!yC<R!yCI=O1S5!#ny?5>O1S5!#ny;5!#nyA!#cE$S5!#ny;S!yC'!#ny;i!y6+H!y65!#ni4S!y6+S!y6-FQ1eQ1i!y6&I!y6:S!sI$!#bA$i!y6t!sy%!y6HI!y6?H!y6/S!y6?S!y6<S!y6IDO1S5J!y6@EO1S5!#Vz;5K!y6AT!y6&L!y6;T!y6'M!#3S?!%46%5N!yC+O!yC5M!yC4T!yC+T!yC-LQ1eQ5N!yC&P!yC:T!sI$!#3S$N!#3StN!yCLP!yC?O!yC/T!yC?!#m];2T!yCIJO1S5Q!yC@KO1S5!#4d;5R!yCAU!yC&S!yC;U!yC'T!yC>6Q4H!yC%U!yC+V!yC5T!yC4U!yC+U!yC-S!yC$U!yC&W!yC:U!sI$!yC%U!yCuU!yCLW!yC?V!yC/U!yC?U!yC<U!yCIQO1S5X!yC@RO1S5Y!yC<Y!yCA!$_t$S5Z!yC;V!yC'[!#3`?!yC'\!yC+]!yC5[!yC4V!yC+V!yC-Z!yC$\!yC&^!yC:V!sI$!yC%\!yCu\!yCL^!yC?]!yC/V!yC?V!yC<V!yCIXO1S5_!yC@YO1S5`!yC<`!yCAW!yC&a!yC;W!yC'b!#3`?1V!yC%c!yC+d!yC5b!yC4W!yC+W!yC-a!yC$c!yC&e!yC:W!sI$!yC%c!yCuc!yCLe!yC?d!yC/W!yC?!$jA;2W!yCI_O1S5f!yC@`O1S5g!yC<g!yCA!#4d$S5h!yC;X!yC'i!yC>WO1S5j!y>+k!y>5i!y>4X!y>+X!y>-h!y>$j!y>&l!y>:X!sI$!y>%j!y>uj!y>Ll!y>?k!y>/X!y>?X!y><X!y>@!y;%fO!%?>%!%0B&BZ!sA&!s%~wf2!~}%mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<!|B&eQ1c!s%~1cQ1Of2O!%?b'O2!s0~!s0~!s0~!s0I!~O$6=!~O96<Q1]!%9l$!sX+i2E1x!{r$ES6>Q!s%~>!xR&O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6!%:^$CAS6^!#96%1]!s%$w!vb$OQ6>g01CfS6_Q6;Q6]Q!sO=Q6_Q6:Q6\!sJC9Q6[!sJC8Q6Z!sJC7Q6Y!sJC6Q6X!sJC5Q6W!sJC4Q6V!sJC3Q6U!sJC2Q6T!sJC1Q6S!sJC0Q6R!sJB5~Q6Q!sJC}Q6P!sJC|Q6O!sJC{Q6N!sJCzQ6M!sJCyQ6L!sJCxQ6K!sJCwQ6J!sJCvQ6I!sJCuQ6H!sJCtQ6G!sJCsQ6F!sJCrQ6E!sJCqQ6D!sJCpQ6C!sJCoQ6B!sJCnQ6A!sJCmQ6@!sJB!#>0$Q6?!sNAf2!#;X&!#bZ%!#69$2O<!s$a!#Cj,f1O4Q6=Q3>f3O1!%J2&Of3O1O2Q3?Q3@p-0Q1!%Iq6DJS6`Q1]Q!s+%3Af!#DQ'O4!s2/!#D_'!%J18!#Dv@!%Gr%!%I[$8O2S6a!#Dy&!%H|'!s}Ug01DhS6b!u5$!s+~!s+~1]Q6aQ2zO3!s'~!s'e!#Ir-!ww&g01EK!wb7f3O6O8!%LY<pB012Ci2F4__p!%L_$F!z]&!%LF$!%qe$!#ENT!s%Qf!#Ey~!#Ey~!#Ey~!#EyTf3!%Q-'!%Q4'!s+$Ff0!#TP9!s%~wf6O1!s$aS6c!#Q3:6c!#Q33Q1Of6O1f2f3!#RP%>i2G5cstr!#Rg$G!s+$Ai2H3Hi!s9%H!s+$B!#Qm$!s+$0f0O1i2I1nn0112I0102011112I!sF$If0O1!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA'f0O!#9_$!|}&O4i2J2E3!}?$Ji2K2E!#:G$Ki2L2E!}]%Li2M3_H7!sY$Mi2N3_H6!s3$Ni2O3_H5!s3$Oi2P3_H4!s3$Pi2Q3_H!#`z$Qi2R3_H2!s3$Ri2S3_H!tU%Si2T3_H0!s3$Ti2U2_H!s2$Ui2V3SP!s?%Vf1f0O2n210100001012!s/$00i2W6hd_s!#<-%Wi2X3R1!uT%Xi2Y2R!s2%Yi2Z2R!tP%Zf;f:f9f8f7f6f5f4f3f2!t1$<i2[5!su$i2\!s/$1i2]!s/$3i2^!t8%0n7!tJ%!t[%001<112[12\12]12^128127126125124123122121i2_1!%o|$_o").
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
  sw_post M (sp0 - 192) 0x23f10 bufp bufsz M' -> frame_mod M M' (hd_regions sp0).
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
  ltac2:(KReplay.run1z (kr_t_U9LfHdr ()) [] "#&FIp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g01Eog00>5S10Q10g00D8S11g005NS12g0061S13g006OS14Q!s%$g0074S15O1O1S16O1S17!s2%8O1S19!so$1GQQ!s_$9\S1:!s_$!sW&;O1S1<Q12Q13Q!sz'Q17O1S1=O1S1>O1S1?O1S1@O1S1AO2S1BQ1Ag00C4S1CQ!t6%DpB1000S1Eg01H=g01I3g0!s8$Ff8f7f6f5f4f3f2O7g00TPS1Gg00<^S1HQ18f6O2g00MZS1IQ!s%1g00N9S1J!t~%KO1S1LO1S1M!s7%N!s_$54S1OQ1Cg01JSS1PO1g01KKS1Qg01LCS1Rf3O1g00;;S1SQ1@g00:AS1T!v&/UO2S1V!sv$NXS1WQ1Pg01M7S1XQ1VO1O2O3Q1Og00jWS1Yg01MoS1Zf4!t$$k7S1[!sG$Q1CQ1AO1S1\g01NnS1]f5!sJ$CVS1^!sB&_!sR&1g01OeS1`Q1AQ!v~%aO1S1bg01PES1cf6!sb$b8S1dQ!sB%eO3f6Q1dg01Q=S1fO1O1Q1BQ1E!x8$<O1S1gg01R3Q1gf0g01RJS1h!t@&Ag007YS1if3f1O2Q1if>f!uT$!x3%i201rpB1120g01T6S1jf<f1g01UXS1kfAO1O3g01WGS1l!u+%Q!s/'g01WaS1mfEf4Q!v}&!s%+:!s21!s%2!z2$nO1S1oO1!s$%S1pO1S1qO1S1r!s7%s!sB'O1S1tf1f0O5i212rppB0121O2i222w!s4%2O2g01YNS1ug00F7S1vg00G0S1wg00I<S1xfD!v|$J\S1y!s2&L;S1zfDO1O4S1{g01[4S1|g01[iS1}g01]IS1~f4Q!y`$!u\-:!uY':!s21!uq/;O1S20O1S2!u:%22!uG,!s$/S23O2f3g01^hS24Q1{O1O5f=O2f<!wo'!s+/i232M'!w|$3i242R!s2%4f7Q1Ff@f?f>f=f<f;f:O!s9$A!s;/Q1uQ1vQ1wQ1xfBO1Q1y!s,%zfB!u~$25Q1|Q1}Q1~f=!uo7!xA54Q!uR=6O2S27f<Q24Q25!uP$;!wr$`KS28g01amQ1Ug01cFS29O2S2:f:O2O3f0!{%%Q1ifHg0099S2;Q1<!sT$0:_S2<O3O2Q!~C';aS2=fL!tz'?O1S2>!~%$2!{t'Q1ifIQ!sl&T!u1$6O1S2?O1Q!st/fL!sZ1J!sZ02!t%$@!sZ2g00<>S2AQ!#5<$LO2!#3M$g00=>S2BQ2Bg00=YS2C!|<4!s%t:!s%O!#5j$2DO1S2EO1S2F!x:;G!s?9!s$MS2HfOO2Q2CfO!u|~!u|&!s%=!y/$!tj4IO1!s$aS2JO2O2!yO$0g00>SS2K!u`&=O1S2LO2g00?3S2M!yP$!y,$Q2CQ2HfP!v6%PQ!sk/Q2KfPQ2LO2Q2MO3!sT&!vXK!#4?,!zs%N!tt%O!u;AP!tZ&g00?QS2QfPQ!{>+O!{>%!x'm!zT:!z&5S2RO1!s$QS2SO2!w9%nS2T!u<,PO2O1g00@JS2UQ1U!uE'!vO+!{z&VO1S2WO1S2XO1O2S2Y!st$@gS2ZfTfNfSO3!xY%BZS2[!we,2IO1S2\f0O2Q2Tf0!#;g9:!s/1!s2%nO1S2]!uB5^!s3/_!y:$!x}6:Q!sO1`!tR=!t^5!s%'!y?%O1S2a!tT1!s~,bO2O2O2S2c!zh$DfQ!#6:%!vF$dO1Q1^!#D`$2e!#?U+51ipB1125!#As&9O1S2fg00DXS2g!#:8+V!#:8$!s,$zfVO1O4fP!#:+%2_O2S2h!#Df&!{;&iO4Q1WQ19g00O:S2jQ2i!#:]3!#=H7!s/-2OO1S2k!uk9!t6%lO2S2m!ur%n!#8t$2fQ!u2/W!u2%!s,$zfW!u2$QQ2mQ!tr,Q!tm-f!zc$O2!~=+2MfT!wz%TQ!z],?!z@%o!~{'!tC2Y!tC%!s,$zfY!#=a$pfS!t2&WO2!{b&VO2!tT'!s2$3!#>P/Z!sm%!s,$zfZ!sm%q!#>P+UQ27fTQ24Q2qO1O5fSO2Q28Q2:fRO2O3i267hd_cont!xW$6i278hd_can64!s8$7i286!s8%!s6$8i296hd_go!sX%9i2:6hd_img!s6$:i2;8hd_stack!s8$;i2<4hd_L!s4$<i2=6hd_buf!s6$=f0!#6S+R!#6S$R!#6S3S!#6S32P!uB%CQ2QfS!#32+R!#5H%!#3R$Q!#3M-SO2O1Q2YO2Q2ZfWfQfV!~n$Q!{{+TQ!{q$!{i,!{d,!x-%!wi$2h!y1%!yf12qfT!yL>V!yL5W!yL%WQ!y<<\!xM%!s,$zf\!zY$V!sw&Z!y9+Y!y9-Y!#@S$1dgf]f\f[fZfYfXfWfTO8g001]S2rg01fVS2sfZg01h@S2t!sP,O5O2g003JS2ufX!sq$ilf^!ss0UfTO9g01k^S2v!t{,^!t{%!s,$zf^O1O4Q2sf[Q2t!se,O5O2fXg01mKS2wO4Q2t!t+,O5Q11!#ND$2xg01o6f_!sD'O5!#OH$T1S2y!uo$Af0O2Q!#QM3!s%{2iO1S2z!#3b-{O1S2|O1S2}!s7%~O1S30!sI-3!s'$2O1S33O1S34O1S35O1S36!sF%7O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO3g00PBS3DQ1A!y,&`O2S3E!|J&Ag020iS3Ff1Q1JO2Q3EO3f4Q2rQ2sf_f!|0$uf]O3g022JS3G!x=,c!x=%!s,$zfcO1O4S3Hg024>S3Ig025jS3Jg027WS3KQ26Q2uQ2wQ3Cg029AS3L!#7o6!#:Z3!#7r+DO1S3MO1S3N!v`/!#A43S3Pg02:lS3Qg00XUS3Rg00Z;S3SQ2MO1Q3QQ3RQ3SQ!#Lv2!#9H93NO1S3T!t63!t>,UO1S3V!s~%g01=4S3Wg01>ZS3Xg011VS3YQ1JO1Q3Sg013<S3Z!u[14Q2VO1S3[!s{,\O1S3]O1O3S3^!u&'YQ!yk$3_!s7-|O1S3`!s7-}!uZ/3P!s4,YQ2~!uv3!#AQ$3a!s<02FO1S3bO1S3c!s?-tO1S3d!v^4!ww2!vp/:Q1>!vV=eO1S3f!sv'c!w_7!y//!wq2:Q!#=p?3gO1S3h!ur,32!v$/33!s404!s405!s4,!td+d!sF-!}L$i!s7-!}X$j!s7-!}d$k!s7-!}p$l!s7-!}|$m!s7-!~0$n!s7-!~<$o!s7-!~H$p!s7-?!u+0@!s40A!s40BO1Q1dQ3RO1O3!s$aS3qQ3Qg02;LS3rg02=4S3sg00ooS3tQ!|t'!#C+8rO1S3uO1S3v!wt-2S3wQ2iQ3hO3!u'$rQ3sQ!ss;4Q!sc/S3xO2S3y!sfO14Q!tS%z!tS1{!sk$!sZ%!spG:Q!#]m/3|O2S3}!skU!s/+q!sn%~O1S4!#8v-41O2S42!uZM:!s~1p!sr/3!s1,4O2S45Q1M!}+':!s%~!s%>!#Os4S46!s93!s$WS47!vM3!#71&!#7%,!#Xr,2S48!w,$j!s^F14Q2EO1S49!sf/:!sf$i!sfG:Q3M!t}-2S4;!sc$d!scC3TO1S4<!s\'=!s\$c!tAI2W!tA1>!scL2X!s^/?!s^$a!u^J[!tC1@!sc$V!scI1:!#eV$4AO!xB$B!sn,C!wsO!sf%!sc,D!wpO20!sc1E!sc$YQ1LO1S4F!v]G!u3$G!si,H!si&36O1S4I!siG@!tQ/J!tQ'KO1S4K!sf=2a!sW%L!t?'0O1S4M!t?C!#W^'2S4N!#5,&3O1S4OO3Q1dQ3r!#9FLS4P!#9-$>\S4Qg02@D!t@+2LO2S4RQ3QQ!sA$AlS4S!sD,HQ2JO3S4T!sG+CTS4U!u&3!#?o7!x,'!s53!s%$!y`+!s$>S4VO!#^b%!s0%S4W!tV%Q!tQ&!#9[;!s%9o!s|%X!t?:!#_tB3!#`~82S4Y!v=+E<S4ZQ2\!#YS$4[!s?+FdS4\!u'/2_O2!xH'lO1O3S4]!uT'ZQ2`Q2bO2!s7'!s`1l!s`&YQ2z!#;1&4QQ4SQ4KQ2PQ2S!s:0FQ2M!uQ$;!sS$1dQ4Q!yT'S4^!yC1Q3CO5S4_Q1dg02HLS4`O1g02J6Q1dQ1Y!#@]+!s6'O3S4a!tw-!#?7'S4b!s=-!#>f'S4c!s=-!#>80S4d!sB-!#=g0S4e!sB,!#=%+S4f!s=-5Q1MQ47O3S4g!s=-!#9P/!s:&!#8|/!s:&!#8S/!s:&!#81/!s:&>!s:6!#7</!s:&!#6k/!s:&C!tZ6D!tZ6EQ2iQ!#55&!s:&H!s:$I!s:0J!s:$K!s:0L!s:$M!s:0N!s:$O!s:,!~T&Q!~<'Q!|m,!{7&Q!{#'Q!zZ23|!zZ,Z!#A72!#Cc-Q3x!sP<4Q!#BI-Q41!sP>1:Q3~!},/Q44!sU9:Q!#BF+!|R%!{I3!s$9S4h!sC?i!|F$`!{],Q2sf`f3O2S4jf]Q24Q3HO1f^f\!#`V%[O2Q3DQ1`Q1`g02K_S4kQ11!sk$O2S4lg02MJS4mO2S4ng02O3S4oQ4lQ4mQ4oQ!sT,Q!}E$!s_%4Q4aO4S4p!#VH$!s_%SS4qQ3HQ3IQ1[Q3JQ3KQ3L!#UQ%!#8|%!#UY$O5!sp+7Q4pO3d!tr+!t<$QO1!tr/rQ11!~C%2S4s!td$!s9+Q4o!sY3Q!vE,O4!~~+4S4t!t|&sg02Q;S4ug02R`S4vQ4_O1S4wQ2w!#3V+Q4tO3df5f4g02TES4xQ4`g02TfS4yQ3Hf]Q4jO!wA$zQ4zfVfU!$'R%!#Y6$bf5O2g02VTS4{!t0$f1O3Q!#^R-f!#Y;$!s,$zff!#^R&cf6O2f1Q4iO4Q1OQ1Ef2g02X:S4|Q2sfdf7O2faQ4wO3O3g02YiS4}Q2sfef8O2Q4wO2g00]ES4~Q1EQ!s\%ff9O2S50fcQ4PO3Q1EQ1jfdf0Q1kfiO1O3i2>2MapB012>g02[WS51Q50fh!sY$fEf7!wm$YQ1[O2S5!#\3$Yg02]JS53g02^oS54Q4PO2Q1[O3df0O8f4f1O6Q1jfcf4Q1kfh!v{%~Q2yQ3CQ2y!#mT$g02`_S55O1g02bQS56fkf0Q3q!u}&WQ55g02dBQ1tQ1UQ3UQ3h!s%'!#Zy&fQ3cQ!#X~-3CO1S57!s7'!#ZD%!sI-!#YA'!#Y9,!#`i13C!~O,S58O1S59!sS0!s:%:O1S5;!s?1!s:$<O1S5=!s?'!#Ya'c!s/4!tH15<!tC,>O1S5?!t&1!s:$@O1S5A!s?1!s:$BO1S5C!s?1!s:$DO1S5E!s?1!s:$FO1S5G!s?1!s:$HO1S5I!s?1!s:$JO1S5K!u=4!#Xy'!#Xq'!#Xi'!#Xa'!#XY'!#XQ'!#XI'!#XA'p!tA0!s%A5J!#7=-!wv/LO1!u11LO1S5M!s<3MO1S5N!s<3NO1S5O!#Y3DS5P!sA;!s$3S5QQ!#9#%!#?h'!#@0'!#?''!#?g'!#?T'gQ!#8i0S5RO<S5SO2S5TO3i2?1n!}q$?!}[$CQ55O1Q5T!#fj%!s6'6fjQ3C!|e+5TO3d!#jN%:O2S5Uf9O6!sX45U!sX0g02f4fkf;g02h4S5!|e$19fhQ1d!#xT$5WO3O1S5X!s^%f7f6fdQ5S!sG$!|=$YQ29fcf5f4f0Q2<g00_jS5ZQ10Q1dg00bXS5[!#7{$5[O1g016VQ10f1O2S5\g00cbS5]Q10O1g00d@S5^g00ddS5_!s;'eOS5`g00enS5aQ5ag00fNS5bg00fnS5c!$AZ$8c!tB$5O2S5dg018<S5eQ5dO4g00hcS5fO7g00iCQ!t$&Q5bO2S5gg00ief0f2Q!#5a+0kWf0f2!#5W&g00lCQ10Q2Mf1O3O4S5hi2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x1!xJ$!sr%Cf0f0O2pB112Cf0g013ZS5iQ1@!#{i%3gO2S5jO2S5kO1S5li2D7__arith!s|$Di2E7liafas!t5%EQ2CQ!si$g00VoS5mg02iXS5nQ3Ff;O1Q5XO2S5oQ3hO2O2S5pQ5pO2e!s^+Q5mQ5og02k=Q5SO1!sL%q!sC2li!sC-r!sf$<Q!xd'Q!x_/Q5\Q!xN&Q5^!wB,`Q!x:$Q5bQ!x0&2nUS5sQ10Q5dQ5d!z]$o8S5tg00gYS5u!wG%O2S5vO4Q5fO7Q5gQ5!v%%@!w<%!w3%!w',!#yR%=!w1%Q2MO3!w6%Q5l!va%!vV&!sO'Q!v0&!#yG'Q5YO2S5wO1S5xO3e!sP-rQ5qO2Q!s=%4~Q10Q3b!tD+f0!sj,29O2S5yO1S5zO3i2F1z!tr$F!~C$0Q5zO2Q!xi0b!vz%{g02o_S5|Q3b!w&'!w#1g00cDS5}!vv&!|Y'17XS5~!w69!wM>Q5vQ5eQ!w3%3bO2S60!w3+!s^?60g00h<S61g019FS62!st$!sn$1UO2S63Q1@O3S64!sv&!x,=!#|''!tP$Q2T!us$oO2O2f0!w|/O2S65!#5>%0!za/Q3c!v^$66Q5z!w{,!{'031B!{',67!sO&!w&8Q!v}2!{0B1DhS68!vl&60O3Q5eQ!v/%63Q13Q49O1O3!{'B!$%+$!u|,!$,K&!sc$2S69!v+3!sW&5xQ2A!#oD$6:O2Q69!~>&!sB%!z%$!s:$g032mS6;!~Z$p!{8$!v`/^O2S6<O2S6=!tE$<O1S6>O2S6?!$&q$6=!|8%4~!$K[$nIS6@!sa$!#Zo,]O2S6AO2S6BQ1A!#3m0nQ3Ff<O1Q!#9p'iQ!#9h$O2S6C!#4R%!tg+f0O2S6DQ!tS%EO2i2G1b!|V$G!tS%!#{d%jO2S6F!t='k!uP,!$3q%QQ6D!th$!xi%G!sx&HO2!ss-0fj!~F$!sh9f0!uQ&I!sj%J!sj&K!sj&F!~n'g!sk%f0!sj6k!tS+!sd&L!sd22Qfj!t6&M!t[&3gQ2=f0!sW&N!sW'p-0Q!#6{?g0174S6O!zv9!#3/V!#76$HO2Q!#<V%!{4$S6Pg01EK!s`7f3O6O7S6QQ1^Q5a!|VB!#43&gO2S6R!t3$s!|Q$!|h%d!sF']O2O3S6S!s6&6>!s6%T!#3m&8!#8t@i2H4__p!#=/$H!vf&!$3r'!z1$Uf!zO$V!wF+Q2Qf!{B'W!wQ&XO2!$2l,C!s+$Hf!xj$kQ2JO2fkfHO3S6Y!}j%!x{06M!y]%ZQ5|Q!xZ%!#<6=!x4Q6P!w,Bd!#8@+2JO2S6[!#7H'S6\!wr,!#9D[6S!#99HSQ61Q!#8n,!x%CS6]!ws&6U!|r&J!vf%^!#99+6!$6?$Q6!$6@&!wl/S6_f0!w_$2S6`!w_%O2S6aO6Q5kQ5|!x^$!#8aH!v=]R!v=IR!v=2!#<,Eg!#<,%g!#<,;bO6!zH&6FO2S6cQ5|!#5P$!z?U!yCh!#3P'!ztD!yCSd!vd$!y1,f1!$<I$1!y/8eQ!y#/fO6Q3Ff;Q1!|0$gf9O6!#;~2!#9T'!#?M/19iS6hQ6A!#?P$g01;OS6i!s7+!#8K'j!#HU&!sy-6B!sE+kO2eQ6<g01?FS6lQ5o!#<S-3S6mO6O3Q2[!sj$r!#=e1g033GQ5SO1S6n!|2%o!t#&p!#=d%oQ5qO2!t4$;!#>m&!#>N-fO2S6qO2S6rQ66O2S6sQ!#>I,6r!#>I&Q!#>%'!si/6C!si$!#Ff'!s9&c!uz'E!#<l/AQ!#=W'!sk+!#G@%eO2S6tO2S6uQ5{O2S6vQ!#=R;6vQ!#=&4e!sC&2Qf0!si&wQ!#<k3!#IA$!tO%3e!#8X$x!sM5!#=0'!sM$!#GZ%yQ!#=1M!|]<!#;nI!#;W%!#;T$!v<$zQ60O3S6{Q5eQ!#;PK!#;H/!#;4$6yQ!#:w8Q!#:e'6ZQ!#6,${Q65O6Q6uQ5|Q!#GpL!#65\z!#65Hz!#65Te!#65%e!#65;|O6Q6cQ!~v$!~l,6sQ!}}+6sQ!}j'Q!}R0!#3#2353!#KN%S6}O2S6~Q67O2S70Q!}R-6~!}R%!{%26w!tq$!zw96x!sC/!#LHdQ!yg&4!#L$E6y!tJ$!#Kh1!y;-!va$!vF%2o!vR&70!s2&!#Gc2g036^S71!uCpR!uC$[!uCF3g!#CH$!#N,33gQ71O2eQ5kQ6b!#8a'!s:%!#7-$!s2%!w}5!uC-!w}5!u`r{!u`L6y!u`:6y!u`'!x18!uh+70!s2&3DQ2f!$RA%5YO2S7!$Qt8k!#pK$!s,$zfkO1O4S73f6!#8=%!#YX$wO4Q72!#Y]%!sg%73Q1AQ2epB0000Q6tQ37O4!tB$OQ2ff0!$Se&9O2S74O3i2I1o!vs$Ig037V!tA$!so$f6!se'g039HQ73Q2sfhf;O2f6Q4iQ31!$&d$Q3eQ37f4!#eq%4QO1g03:mQ4Q!sM%!$g#$!wxe!#H\%\!#Ms$!#5@,!#V%=\!#8K$75!x'275e!y[m!tg&_O2!ycJ_!#WL93eQ6:O2!sG$eO=!#Zc$!xH'f6Q6qQ5yO4Q74!#Z]%!sB/}!sB-f`!#i]%1PO1Q1QQ1RfdO1!yU%g03;K!#6\&76O2!y'$PQ1XQ76O1O2O3ef_!#ft$Q1Z!s_%[O3ef^!s;$\Q1]!s;%_O3ef]!s;$bQ1c!s;%eO3ef\fcQ1dQ!$}]$e!#y2+5nQ3Fg03=7S77Q1Af=g03=TS78f1O1O3O!#XF,j!#XF+79Q5Q!#yY3n!|4%!s,$zfn!|4%:!t2%Q!t,%>Q78f2!t$3k!t$-;f1Q5R!{L$?9S7<fof:!#Z,2?!sc/l!sc-=Q3^O!}y$tQ5mQ7=Q3hO2!s1'!$/~%2!%+O$3@ffpfof;f3Q5j!#G?&MO2S7>fLg03BVS7?Q1A!tF,@!tF/m!tF-@!tF$Q1AQ7<fqf<Q6D!tQ&!s_%A!s_/n!s_-A!to,A!to-4O7!#DX$f0Q6@Q7@Q6AO2S7BQ6lQ7@!#G{/O6Q7<fpf;!vD&7B!uv,@!t,,@!t,-3O7Q!uQ%3FfAQ1J!u2+rf=Q6G!se$jQ7>f5!tW-!#]N$pO2S7Cf?!tE%qf<!#Jw87CO2!#\$+!sv+4!tH&0!s\/fqO2S7DO2Q10Q7<fsf>Q6J!s[,6!tS&Ff0fqQ5|fqQ6dQ6ef0frfOO2!}p%O2!ta%rf!#]Z3q!tX65!tX7Q2Qfr!#Y&$7E!sV%!t`$tf?f0!sb,7!t_,Q7EQ5|Q7EQ6]Q6_f0fsfP!ta3sf>Q7E!uG0Q!#nD\Q6SQ5tQ!#nE+!#i6$TQ3\O1S7FO2!#f5C!#Gr$Q!#n:'6I!#`?$!sc%!#rK&ftO1!u?%!#mf&Qfs!v<$Q2=fs!sT&!vd&2Qft!sB%!vQ%vfA!vQ/9!vQ+1Q2=ft!sc$f0O6i2J1H!t4$Ji2K4POST!s4$K!s+5O8Q1j!}f$1kfoO1O3!#3\%AQ78f5!s7$2xQ!$az$!yf%O!{K&0!{K%7DO3Q!$aQ-s!#4a$!s,$zfs!#4a$GQ3I!$2r&UQ5QQ5RQ1IQ5OO1S7HQ3LQ23!#}R%!$'u'4O!#}d&WQ3X!}W,SQ3Z!$~4&!s['!$+74!$'k'!$'['!$'K'4M!s/'!$%4'!$']&!$'+'!$&t'!$&d'!$&T'!$&D'!$&4'!$%|'4!s8'4FQ!$#:M7IQ!$5w&5RQ7HO5S7JQ!$8:&4a!vL$!$8H1!#5\$1!#5\-p!#5\,Kf6Q24Q7GO1f7flfkQ3DQ4nQ!$8'9!t=,!$8'&7L!$6,%nQ4qQ!x/%!$7~-!x5%!u,2!sk+7Q7L!$7~%!$7YF!uV,!$7Y/7M!tR&sQ4uQ4vQ7JO1S7N!sV&!$7O%7M!$7O%Q4xQ4`Q4yQ7Gf6Q7KO3O2S7OQ7Offf!#=92f!#;v/r!vZ+Q4{!t6$!#<z3v!{?%!s,$zfv!tz$!sp%4!sp/s!sp+!#<e%!|A$Ef2Q4|!sV&5!sV/t!sV,:Q7NO3O3Q4}!sP&6!sP/u!tr,7N!#Yl%E!s|,7!sR/v!xz-Pf<!wo'!$8G'=!$8G$y!$8G$L2MdpB012LQ51Q7Pfx!sY,fUf6!$%Y'Q53Q54!st+!$877<!$87$xO1O3fjf6f5g03C2!tt&8!tt/w!tt&S7QO2S7RQ2uQ7Ifuf6Q1h!$&v,3D[!sA%Q!%@]$!$&{$3F>fJQ78f>O1Q7QQ2ufuQ!$9P2Yg03GgS7Sf0Q2u!u$&!ub$?!uL,7S!sX$!sE'!$/y&JO2fIO6fGO7f4O9g03IKS7Tftf=f5!v]&Q!s6$Ef=!s6&f@f9O6f0O6g03K8S7UQ!%Ab0Q1mf|f7Q!%@U&!tZ$!#O^&2Q5jQ!sY,mf{f6!#8@$!sQ,Q7>g03KRS7VQ!#Mn4z!zd%!s,$zfz!|V%Wf5!#?4+1tQ1TQ4XO1S7XO2S7YO2S7ZQ1M!$z:-1M!sX&1TQ46O1S7[!#>-$S7\!$zF$!#Hk+!t,7GO1S7]O2S7^O2S7_!${A45j!su%`O3S7a!sxD3TO1S7bO2S7cO2S7d!sx%!se%e!seD17O1S7fO2S7gO2S7h!t_57>!t_%iO3S7j!su>2LO2S7kO2S7l!tT&!sZ$mO2S7nO2S7oO2g03KmS7pQ7WQ7Rf5Q5R!$@8'7Y!$eL%7[O1S7qf3!#Pi%!$R2$WQ3RQ7qO2S7r!#<a%!sA%g03MRS7sQ7W!su4O5Q7rO3d!#O[$g00`FS7tg03O3S7uQ1I!#<,$1M!#\J$1!$r]$!s-$!xM$vO2S7wg00a1S7x!|M$0Q7uQ2AQ2Cg03OMS7y!sm,!se&!$-F$!s4&O2S7zQ1MQ7v!s?&!s|%{O<Q!#Rve!t4-|!#QK+!t1%}!#QNB7w!#QF&O4!#QH&<Q5ZQ7tQ7uQ1MQ2i!v8%7vQ!y>%~Q!u~4Q7y!uV&7{!yI$f!u_'fO2S80!u_c7}!uO-!sy$1!uOD~!uO:!#eY}!$-c'!#hQ,1tO2S82!u3'XO2O3O3S8!#G_+!t>V83!#fD/!u&^!y8-!#jsD83Q7}!$16%!#sq,!#glG!$12$7YO2S84O!%=-$TQ84Q2o!s4&!sM$7v!z+%2QQ84!s4&o!#6`$!#Y14!t&-!#Tf'7RQ6h!$_y-!tA%!|/$O2Q6iQ!s2%S86!tT,6!tT22AQ1MO1S87!t\,6Q!s4%!t\+eg03OoS88Q7RQ85Q87O3eO=!#5w16@!sE%O2!#9@4!t}%7q!sx&!#LO$AQ6@!#>S%9O!#>S,x!#@I+89!sw&A!#;05|!#;0$!s,$zf|O1O4S8:f7f0!tO8!t8%:!t8/y!t8-;!tm-!#TN'7Zg03QYS8<Q89!w#$!#]G-!tX+{!tX%!s,$zf{!tX%=f6Q!#<D65m!sr$!v&,!#ca$7\!#cJ-7\!tT&I!#e#%7\O2Q2gQ8:f7!s}'!#OR$M3Hrd!y?$M!s+%Q7VQ7aQ7oQ!#9s9^Q2iQ3h!#9k63hO2S8>O2S8?!#9n,Q!#9i4^Q2iO5Q8>!#9i'!#6H&!#8p%!#6M&!#8x&!#4}$@!#6R9!#9M17z!#6\%!#6Qe|Q5eQ!#6FD8@!#6F2S8A!uP02i!#8r+f!uF&B!uF9!u3'!u<l81!u<JB!u<5C!#8_~!#8_6!#8T+]!#8T&D!#8T_D!#8Tj!v_+S8E!#8WGDQ81!#8W`^O2S8F!#7%+F!#8W2!y^$G!#6|&F!s7$!#8Zc!tD$H!#8Z,!s2$S8I!tW,I!#8Z42iO1S8JO2S8K!t_'IQ8J!#8]0Q!#8X%HQ8J!#8X=HO2!#Ik5!t{$!$C$$O2S8L!#8[-89!s\%!#8=-!#7x%2iO4S8M!sr38;!sr+!#7]&S8Nf0Q7_Q!#7[%^!#7[0!#7>$!#KU6mQ89!th-O!#7A+`!#7A/`!#7A&S8P!#7D&`O2S8Q!#7G+!t-%f0O6!#7:$!s+%Q7VQ7eQ7n!#7@:c!#7@'!#6}Bc!#6}-8AQ!~C~!~CDb!~C'R!~C`R!~CH!}nJR!}ndcO2S8S!|=,S!|=+!}c,S!}ci!t9$T!}c-!s2$S8U!tL,U!tL,!}P+U!}P<T!}PAT!}P'!}55TO2Q!|O%d!|O'c!|O7!#T+%!|418PQ!{k/d!{k=jQ7m!{k;gQ!$|`+!#@27!#q'&S8VO2S8W!|8Ag!|8&V!|8~!|8D81!|0%X!|0`X!|0oX!|0dgO2S8Y!zb,Y!|06Y!|0i!t9$Z!|0-!s2$S8[!tL,[!|06[!|0<Z!|0AZ!#:Z=!z='!#8u$\!|P3Z!#:_-!#:P8!sh/!#:U+]f0Q7h!}+'g!}+7h!#:U;!tc1^!}L,i!#:Z/i!#:Z+_!#:Z&iO2S8`!}m,h!}m:!}d9k!}d1!}DCk!}D~!}DL!$-L%L!#:V&a!}L`a!}Loa!}LdkO2S8b!{~,b!}L6b!}Li!t9$c!}L-!s2$S8d!tL,d!}L6d!}L<c!}LAc!#:V'!}+4cO2Q!|P%l!|P'k!|P7!#f-%!|018_Q!{g/l!{g8O4!s$-5i2N3FM!#S~$N!%jT/y!#Uc$!s,$zfy!#Uc$e!%jT+5!$3i'SAS8fQ7JO1O2f4Q24Q8eO1O5frO2fqO3ei2O3LF!#qP$Oi2P3EQ!s3%Pi2Q2HK!s2$Qi2R2HR!s2$!s+%Li2S2R!sP%SOMi2T3P0'!ty$Ti2U5vals!s5%Ui2V3FMc!s3$V!sW$!s{&!su%i2W2Mc!s2$Wi2X2R!s2%X!#vI+79g03TeQ5S!#v0+7:Q7;f1g03VQ!$6C$4Q!$3<27=Q!$P_$g03X!$s9$!s=%g03Yh!$6y%!s8+[V!s8&f2O7!w40p!w4%!s,$zfp!w4%g!w4,4!w4+]E!sj'3!w1$g!w1$iO2fh!&0$6pB112!$'>$4eOPi2Y2SC!vF$Yi2Z3FMa!s3$Z!t\0i!t\%!s,$zfi!t\%h!xj4Q8fQ4_!xe-h!tZ$!}k$8Q2:faO2!xm$[3LF!%0`$[i2\3EQ!s3%\!wj/!s+$>i2]2R!sD%]OMi2^3HR!~2%^i2_2P!s2%_i2`2HL!s2$`i2a4vals!s4$!uD%Q!s+$Ri2b4_H10!su$bi2c3_H9!s3$ci2d3_H8!s3$di2e3_H!$,\$ei2f3_H6!s3$fi2g3_H!#t_$gi2h3_H4!s3$hi2i3_H!#9|$ii2j3_H!#uQ$ji2k3SP!tC%kf1f0O2n210100001012!s/$00i2l6hd_s!$eQ%li2m3_H!s3%mi2n3_H!sj%ni2o2_H!s2$of;f:f9!&?:0!t2$<i2p5!sv$i2q!s/$1i2r!s/$3i2s!t9%0n7!tK%!t\+<112p12q12r12s12=12<12;12:12912812712!#3F$Ji2t5HCONT!tY$ti2u5HKnil!s5$ui2v2H!s2%vi2w2Hh!s2$wi2x4Hrdr!s4$xi2y3Hf!~2%yi2z3Hlt!s3$zi2{2HP!s2${i2|1!}w%|i2}5mode!t$%}i2~1M!s1$~i301!yL$30i313can!s3$1i327conten!t$$32i333buf!s3$3i343sp!vx$34g03_2f0Q19Q1G!%s/%0O2Q1!$Wd%32Q29O3ei354RCa!wc$35o").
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
    exists (Z_to_bv 64 0x94918), (Z_to_bv 64 0). repeat split; krd_solve HK.
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
