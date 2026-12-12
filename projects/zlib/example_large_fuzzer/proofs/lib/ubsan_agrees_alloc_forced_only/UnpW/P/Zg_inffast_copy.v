(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.P Require Import Z_ikit Z_infl_defs Z_infl_defs2 Z_infl_pure Z_infl_c_pure Z_infl_c_tab Zg_infl_iface Zg_inffast_defs.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_inffast_copy () := KReplay.lz_vm "#%\wI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z;InflateFast7fromptr00C!t6t6ZIface3arrI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00C:!vFq4UnpW1P?Zg_inffast_copy3CPS!t9~!t92M!un25Logic3and!y/u3Lib3Arr5u8arr!uZx3Lib5Image5psegs!vgz6Z_irep5il_NO!t2z;Z_infl_defs4ix_L!t6~!t6':iout_bytes!t<~!t<'8ix_rest!#40u<!#5@%State<icset_outbuf!{;xMem7mem_inv!z0~rep4iwin!u9w5Frame5munch!#4+~!#4+%defs3ffW!uA~wmonoC56Stdlib6ZArith6BinInt1Z2le!#9P=Z01!s`<3add!sC<6of_natC!#9C;length!#6s72or00!s@9eq!#;O?Z02!#=[{7arr_len!#:1~!#:1-OBT!t9~!t9/4srcn!y7>t!xq=pow!#5v~!#5v,input!#5vxfastModel5cblit!#7'~ate9is_window!|K=to!|K$!~rv4Exec3evtC;!yr~!yr,2W37w3_post!#6L~!#6L-FFLK!#JP~t3ffs01K!#K\~!#K\+!#I'G1C!#J^?7Z_to_bv!#3V~!#3V,5ffromI!~v~!~v&5ix_ok00C!#I17no!~%v5ZProg3blk!#3,~ate=!#3,'_blkK!#NSB2!#Nu;4bool!#Ns{!wU/7ix_haswK!tYA1!#=9~r_get!#:1~!#:1&xo_stackC!{M~!{M-l!#CH<3sub!~^A;bv_unsigned!t~~!t~/sp!#Iv~ep4il_S!#</<modulo!xv~!xv2te!ue~!#Sg%A!#QA~!#QA&5xo_ni!uC~!uC&NI!uC~!uC0o!#;<~!#;<,;ffrom_range!zW34Znat5Nat2Z9is_nonneg!z|<>pow_po!sN'!#Lx74True00!sj<:pow!t6'4!sJ&9micromega9SatDivModCZ_mod!sP&!tgC7div_mo!#O\<3mul!sC=div!sC<=mod!uj$boundK!#Oc:1!#;,;:comparison!#P1-!sL>2K!vw=1!#HJv9LiaTuning9zify_done!#;r<list02I!x'5:ZM!s1';!vd%!tn$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#Tf?3!t6K2!vP<3nat!sEC1!vBN1!wbB!zJ=!sF%!wV76VarMap1t!ug8!sD,1!sD@!y+7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|37!sJF4K!uHL1!zi>5PExpr!sI8!st13Op2!y9?!us$!t8F2!sIE3!sIE5!v@F5!uJI!t<F4!t<F3!sJF6!yq<8B!sJ&!sH6!}f-CZ!sT$Checker_sound!sXA=!sX0!sR6!|V&4f!{A5!#8o$5False!#Mg~!#Mg'A!#nD+_!#d^7!#541!#Rg87f_equal!sC88eq_ind_r!#;7v6MState2MS!#iU|3mkR!#LB~!#LB,gp!t7~!t7/t!#MS~rep8win_addr!t5~rep7cp!t4%!#Xx~te:i!|+$codeC!#_z~t6x_las!#\Cu:!#hS%Ctx6ffx_of!u?~ast5x_end!w]~tate;is_dist!w^~!w^&5x_beg!t2~ast7x_lmask!t4~!t4%d!t4y!#^`%6wrap32!xi~tate8is_wnext!t6~!t6+size!t6~!t6+have!#8N~!#8N%4ix_F!#9^~!#9^,fc!vWs6Common8PropExec7seg_rom!#Yz~!#Yz0_src_read!#?Yv3Mem2waC4ELinuxProcessSemantics?!s<2>Riscv!sE+=ov!th$!#CX$!#lAC1!{<y!#{4'4fval!xo~!xo$6v_addi!#hn@9bv_!#hl$K!$@VC!#uAAD!#uA%_obligation_!#TW=prod!#[u=!sF%1!x^;5!xN$7Prelude4zext!tlA:bv_extract!#X\=N!t@=!yx36BvBase@le!#JE%to_wor!{c|3zxb!t&{Azext!v='!uE$!#bg<add_0!#K{x4StepD!#p=&_!yf'add!xJA6!sK'!yBHs!#;du!}239b_add!t8w3Lib8StepFast<sf_load_go!#3Vt!t80;sf_evt_stepK!w-@5Instr5instr06!sRHmsize!#Zp>bool02K!xNItree!sSQ1!#9LY:fetch!~T%!shY8is_ecallI!vrM0!{NBDecodeC:d!s-$_any!y0~st?sf_install!zJ$K!v$Y>machine_result01!v0A3Sem4core00K!sOJ!#9BI9bvmap_setI!#?RY!u@'state!$Q9x!}N0pair_eq1!t7~st8sf_congT!uE~!uE02!#F7~!#F7,?ff_out_store_ok!#f%H5!~O[!t5'!sfZ<write_to_mem!#@9Q=Z_to_!#@>&!#@6{le1!#>[{>!v]%!#BO$1'!zJ~st=sf!y'&goal!#;;M7!te~st@!#6n,!tm$!~U~!~U%trans!t4~st:!#?D%!{:$!#jI56!#jI$!zqxArr;u8arr_!|i$!t2{3up!#J9{=!$ZV%!x~&!#4o4;ZifyClasses;rew_iff_rev!sQB5mkre!#n{9!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappK!#t4?!$#N/!$%1K5!sOK7!#wiD7!{I<sy!#ZLx!y>$Tac5dfact!t1~ac?!#60$ctx_introK!t;~c4ib!$$U$!vn63and01!#vw;!#5&$!#RC:9add_assoc!wV~ac5ib_ok!t1~ac9!wV+!#4'v!#xV$;munch!#6=$!$8M8or01!}rB9and_morph!tw}6inside!v$~wmono!#9?x!$MA0se!$^'~!$^'$c!$n,&!#j1~!#j1$@!$&M,!#:c$!#Is~!#Is+=!u[+_setI!vp~ate5icall!$|s~!$|s/B!$s9-_twic!vt~!vt08ob!#[pS5!sRG;branch_cond02!$n`;4negb!#UDH6bv_eqb!#F\~t:!#Gj&MR!#Hz~!#TQ'!#U_~!#bR$!wM&pc!$JP<!vsz7ZBridgeBinr64!$Xi'_!$lku!t=/6zr!t1$!$9L7proj!#:}+4Bool!s'$=negb_true_iff!#jp<eqb_neqC!#]^C5alu64!|cHaluop!#tvt!#i^28alu_addi!~HN8!}n<3snd!sC=fst!t4N3!{k~st7sf_btg!$rF|8evt!$Pt6!$SV&x!$L23!s@,!#9W~!#9W&defs:PC_FF_COND!t@~!t@0FFL!#Jv$2!t@~!t@/5ff_sp!#BIt!$:;/f_hold!t3~ast4f_inC3!#vE$7tactics<!$E6%_hel!u[~Fast5f_o!$~Dv!vg2bits!#>8H5bvmap!#7]5>negb_fals!#7^@6eqb_eq!#B2~!#B2,9srcn_succ!vb~ast9from!t6%!uO~!uO-:f!t@,!#MIz;!%1w%_s!$sh{=!#L<%c_pure;le1_wz!$&%$!t?y6Z_dkit9bv8_small!#<$;7nat!#dmv!$4C16fr_add!%,t~!%,t08opc!%,u$!#VY@7!#cx%!$lI=8inj!zAx!$<D3!$6S$w!$-O@8bv_swrap!#DBH32!sNFlow!$Dlt!uU4w!uU%!#C/M;!$nQ=ax!$Xe8iff_sym!x?>7inj!xb$!#g|=@!%@7$_!%6q$_eq!tX<8max_spec!w-E2w0!#DC{6ev!tu$!}~t!$Q|,5f!$V\~!$V\$5il_Aw!#5n~it=!|Q'32_id!#k\D6!zE=opp".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition ffrom (X : ictx) (fr : fromptr) : Z := faddr (il_Aw (ix_L X)) (il_NO (ix_L X)) fr.
(* [comment removed for export] *)
Definition srcn (s : inflate_state) (out : Z) (fr : fromptr) (n : Z) : Prop :=
  match fr with FWin i => is_window_blk s <> None /\ 0 <= i /\ i + n <= 32768 | FOut j => 0 <= j /\ j < out end.

Lemma srcn_succ : forall s out fr n, srcn s out fr n -> 1 <= n -> srcn s (out + 1) (from_succ fr) (n - 1).
Proof. intros s out [i|j] n H Hn; cbn in *; [destruct H as (A & B & C); split; [exact A| lia] | lia]. Qed.

Lemma ffrom_succ : forall X fr, ffrom X (from_succ fr) = ffrom X fr + 1.
Proof. intros X [i|j]; cbn; unfold ffrom; cbn; lia. Qed.
Lemma ffrom_add : forall X fr k, ffrom X (fr_add fr k) = ffrom X fr + Z.of_nat k.
Proof. intros X fr k. unfold ffrom. apply faddr_add. Qed.

Lemma icset_outbuf_twice : forall c a b, icset_outbuf (icset_outbuf c a) b = icset_outbuf c b.
Proof. intros. reflexivity. Qed.
Lemma ic_outbuf_set : forall c a, ic_outbuf (icset_outbuf c a) = a.
Proof. intros. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section CP.
Variables (X : ictx) (s : inflate_state) (c : icall).
Local Notation L := (ix_L X).

Definition CPM (ob : arr) (out : Z) (m : mem) : Prop :=
  u8arr psegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) /\ mem_inv psegs m.

(* [comment removed for export] *)
Definition CPS : Prop :=
  ix_ok X /\ (is_window_blk s <> None -> ix_hasw X = true) /\ (is_window_blk s <> None -> arr_len (is_window s) = 32768)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256)
  /\ Z.of_nat (length (ix_rest0 X)) < 2^31.

(* [comment removed for export] *)
Lemma ff_src_read : forall ob out fr n me m a,
  CPS -> u8arr psegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) -> iwin me L s -> munch (ffW X) me m -> wmono psegs me m ->
  0 <= out <= Z.of_nat (length (ix_rest0 X)) ->
  (forall i, 0 <= i < out -> 0 <= arr_get ob i < 256) ->
  srcn s out fr n -> 1 <= n -> a = wa (ffrom X fr) ->
  ov_read_bytes psegs m a 1 = Some [Z_to_bv 8 (fval (is_window s) ob fr)] /\ 0 <= fval (is_window s) ob fr < 256.
Proof.
  intros ob out fr n me m a (XO & Whas & Wlen & Bwin & R31) OUT Gwin MUf WMf Hout OBT SR Hn ->.
  destruct fr as [i|j]; cbn [fval]; cbn in SR.
  - destruct SR as (NWB & Hi & Hin). pose proof (Whas NWB) as HASW. ix_open XO. pose proof (xo_win _ XO HASW) as XW.
    apply (iwin_munch me m L s (ffW X)) in Gwin; [| exact MUf | exact WMf | intros _; unfold ffW; cbn [disjoint_from]; isep ].
    unfold iwin in Gwin. destruct (is_window_blk s) eqn:EWB; [|exfalso; apply NWB; reflexivity].
    pose proof (Wlen NWB) as WL.
    assert (RB : 0 <= arr_get (is_window s) i < 256) by (apply Bwin; lia). split; [|exact RB].
    apply (u8arr_read psegs m (il_Aw L) (av8 (is_window s) 32768) i); [exact Gwin| apply av8_nth; lia| lia| unfold ffrom; cbn; reflexivity].
  - assert (RB : 0 <= arr_get ob j < 256) by (apply OBT; lia). split; [|exact RB].
    apply (u8arr_read psegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) j); [exact OUT| | lia| unfold ffrom; cbn; reflexivity].
    rewrite (iout_bytes_nth (ix_rest0 X) (icset_outbuf c ob) out j) by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma ff_out_store_ok : forall ob out m a,
  u8arr psegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) -> 0 <= out < Z.of_nat (length (ix_rest0 X)) ->
  a = wa (il_NO L + out) -> store_ok psegs m a 1 = true.
Proof.
  intros ob out m a OUT Hout ->.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB.
  apply (u8arr_store_ok psegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) out); [exact OUT| rewrite LOB; lia| reflexivity].
Qed.
(* [comment removed for export] *)
Definition OBT (ob : arr) (out : Z) : Prop := forall i, 0 <= i < out -> 0 <= arr_get ob i < 256.
Lemma obt_step : forall ob out v, OBT ob out -> 0 <= out < arr_len ob -> 0 <= v < 256 -> OBT (arr_set ob out v) (out + 1).
Proof.
  intros ob out v H Ho Hv i Hi. destruct (Z.eq_dec i out) as [->|NE].
  - rewrite arr_get_set_same by lia. exact Hv.
  - rewrite arr_get_set_other by lia. apply H. lia.
Qed.

(* [comment removed for export] *)
Lemma ffrom_range : forall out fr n, CPS -> srcn s out fr n -> 0 <= n -> out + n <= Z.of_nat (length (ix_rest0 X)) ->
  0 < ffrom X fr /\ ffrom X fr + n <= ix_lo X.
Proof.
  intros out fr n (XO & Whas & Wlen & Bwin & R31) SR Hn Hon. ix_open XO. destruct fr as [i|j]; cbn in SR; unfold ffrom; cbn [faddr].
  - destruct SR as (NWB & Hi & Hin). pose proof (xo_win _ XO (Whas NWB)). lia.
  - lia.
Qed.
End CP.

(* [comment removed for export] *)
Ltac out_write OUT LOB ob out v :=
  let OUT2 := fresh "OUT" in
  lazymatch type of OUT with
  | u8arr _ ?m (il_NO (ix_L ?X)) (iout_bytes _ (icset_outbuf ?c _) _) =>
      (* [comment removed for export] *)
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ ?a ?bs) _) =>
        replace (write_to_mem m a bs) with (write_to_mem m (wa (il_NO (ix_L X) + out)) bs) by (f_equal; unfold wa; word_eq_tac) end;
      pose proof (u8arr_write psegs m (il_NO (ix_L X)) _ out (Z_to_bv 8 v) OUT ltac:(rewrite LOB; lia)) as OUT2; clear OUT;
      store_done;
      rewrite iout_bytes_store in OUT2 by (rewrite ?ic_outbuf_set, ?arr_len_set; lia);
      rewrite icset_outbuf_twice, ic_outbuf_set in OUT2;
      clear LOB;
      pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c (arr_set ob out v)) (out + 1) ltac:(lia)) as LOB;
      apply (f_equal Z.of_nat) in LOB;
      rename OUT2 into OUT
  end.

(* [comment removed for export] *)
Ltac cp_load HS OUT Gwin MUf WMf OBT SR fr ob out n ae RV :=
  let RD := fresh "RD" in
  lazymatch goal with X : ictx, s : inflate_state, c : icall |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    destruct (ff_src_read X s c ob out fr n _ m (wa ae) HS OUT Gwin MUf WMf ltac:(lia) OBT SR ltac:(lia)
                ltac:(unfold wa; first [ f_equal; lia | f_equal; rewrite ?ffrom_succ, ?ffrom_add; cbn [Z.of_nat Pos.to_nat Pos.iter_op Nat.add]; lia
                                        | unfold ffrom; cbn [faddr from_succ]; word_eq_tac ])) as [RD RV];
    zs; cbv beta; rewrite (bv8_small _ RV); clear RD
  end.
(* [comment removed for export] *)
Ltac cp_store OUT LOB ob out v RV :=
  let SOK := fresh "SOK" in
  lazymatch goal with X : ictx, c : icall |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    pose proof (ff_out_store_ok X c ob out m (wa (il_NO (ix_L X) + out)) OUT ltac:(lia) eq_refl) as SOK;
    zs; rewrite le1_wz_byte by exact RV;
    out_write OUT LOB ob out v; try clear SOK
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section W3.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs).

Definition w3_post (hold bits fin : Z) (obF : arr) (outF : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x7 x21 x25 x26 x27 m',
    ms' = FFL X s c r (mkF fin outF hold bits 0 0 0 (FOut 0) obF) PC_FF_COND x1 x7 x21 x25 x26 x27 m'
    /\ munch (ffW X) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ CPM X c obF outF m' /\ OBT obF outF.

Local Ltac w3_fin OUT OBT MUf WMf :=
  apply evt_done; unfold w3_post; do 7 eexists;
  split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg|];
  split; [exact MUf|]; split; [exact WMf|]; split; [assumption|]; split; [split; [exact OUT| assumption]| exact OBT].

(* [comment removed for export] *)
Lemma ff_w3t : forall fr ob out len hold bits fin obF outF (x1 x21 x27 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono psegs me m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> (len = 1 \/ len = 2) -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr len ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt psegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) 0x1fdd4 x1 (wz (il_NO (ix_L X) + out)) x21 (wz (ffrom X fr)) (wz len) x27 m).
Proof.
  ltac2:(KReplay.run1z (kr_t_Zg_inffast_copy ()) [] "#1fZp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3g0000g001XS10g0035S11Q!s%00Q11g003SS12g0046S13g004TS14Q!s%1g0059S15O1O1S16O1S17!s2%8O1S19O1S1:O1S1;Q!s%'g005^S1<Q12Q13Q17O1S1=O1S1>O1pB1000S1?Q1?g006@p,1Xp,1sO2S1@g007kS1A!s;&cf=f<f1O5g009VS1Bg00:1S1Cg00;OS1Df2g00=4g00>XS1Ep,1X!tk%Fg00@@S1Gg00AnS1H!sA%g00CZS1I!t&$>O2f=O3O4g00EFS1JQ1Df2O2g00FfS1Kf4Q!sy'!to$3g00HIS1Lg00IiS1M!sB%f5f4!sB$KTS1NQ1Df6f5!s7$M4S1Og00MPS1PfAO2Q!s5%nS1QfBfA!t9$NKS1Rg00NkS1SQ1>Q!tz'O2S1TO1S1U!sN$OKS1Vg00OeS1WQ11fBg00P?S1XQ!wd$3Q!s=&Q1X!x%$!wy&YO3O2!sB%g00P]S1ZQ11fEO2Q1U!tu$R>S1[fFfE!t6$SiS1\p,1sfFfHfEO4Q1BQ1OQ1PfEO2S1]g00UUS1^fEg00V1S1_Q1Y!tC$!x{$`O2S1aO2O2!s_$]Q1^fEQ!sK,!yM$bO2S1c!sK/OfEQ!th$g00VN!ux,d!sK%WQ10!t?$X:S1eg00Y_S1f!w]$1fLfKfJg00[HS1gfIO1O5!v,+EQ1QfKfJO2!ub$[hS1hQ1Dg00]ES1ifJfIfHfGfFfBO6g00_7S1j!zR'p,1cp,1rg00`bS1kfHfLfJfIQ1P!s%%g00bFS1lQ1PO1fMO9!wC'4g00cnS1m!s4$!s++m!s24!s%+!wu&n!s,%oO1S1pO1S1qO1!s$%S1r!s,%s!s8'O1S1t!v4$dSS1uQ1:Q1QQ1FfLO2O2fDQ!s:$g00e9S1vp,1XfN!vm%uQ1:fKO2fCfAO=O3!}L%!s+qf0Q1CQ1Df4Q1FQ1G!{?+Q!}6&@O2f?O3O4Q!}1%5O2Q1Kf7!}+2Q1LQ!|z+8f7O3Q!|u%9f8O3!zY&D!|k$Q1QfE!s2%UO2Q1V!xs,!|42EQ!|#/!z8%fH!{z&Q1[fI!s4%!{p%IfKfH!{p/HO2S1wQ1^fHQ!{S-!s8'c!s8/OfHQ!{,0HQ1eQ!z{+OfNfMQ1gfL!zv0HQ1QfNfMO2O3fCQ1@Q1Bg00ffS1x!ve'Bg00hQS1y!sZ$<g00hjS1zO1g00jFS1{!t1%g00l3S1|Q1zO1O3O1S1}Q1Wg00lUS1~g00m5!#5u'n`S20!y#'S21!u<$}!vE/!u1+O2S22!{W+!s%:9!ze$23!s,%4!zy,O1!t4,5!t4$1!v~,0O2Q1^f0Q22!vi+O!|~%o@!tR/f1O3S26!sU$Q26Q1XQ23O1S27O2O2!t-%i201ipB1120S28Q1^Q1U!#4?,oO1S29O2S2:O2S2;O2S2<O2S2=O2S2>Q1hQ1DQ1i!wp%fLfKfGO6Q!#3+4Q1kfMfQfOfN!#3#'Q!~z'RO9Q1tfJQ!}^/Q!}^$I!s:'!}Y%S!}Y-PO2fHfFO=O3f0Q!xh+2>Q1BQ21Q2=!tm,SfRfQfPfOfK!tm<QfUfSfR!tm5V!tm%N!tm0U!tm$M!tm1W!tm-TO2fLfJ!tm&!t^&BQ25Q2<!tg,WfVfUfTfSfO!tg<UfYfWfV!tg5Z!tg%R!tg0Y!tg$Q!tg1[!tg-XO2S2?fPfN!tj'!ta%BQ28Q2;!tj,[fZfYfXfWfS!tj<Yf]f[fZ!tj5^!tj%V!tj0]!tj$U!tj1_!tj-\O2S2@fTfR!tj'8Q2;g010a!sR$=!{V'g012MS2A!}R'146S2Bg014SS2CQ1:g015=p!#;q&2D!{d$4O1S2E!|D/!}WA!s%2!#:C-!#:1$2FO1S2G!}p0!s$6S2HQ!tz'O2S2I!tM&2Dg016fQ!#B|,2J!tk&^Q1QQ2J!tq4nO1S2KO1S2LO1S2MO1S2NO1S2OO2!}p-pO1S2PO2S2QO2S2R!#@t&18I!s|'7O1S2SO2S2TQ1PO3S2UO2S2VO2O2O2g018i!w;$>!t`,Pg01:U!t~0WO!#9T%Q2W!t{1!vG%4Q2N!v-22!v'-!t7$<9!t7$?!t71=b!t70X!#5B,Q1d!tE,X!s4%!sz/!s|$?F!s|$@!s|-Q1FO2S2Y!sa&1FQ1!uj$Z!we0[!se$@o!{W'fdfffcfXfJg01BbS2\Q1TO1S2]!t\'!sk$^g01CGS2!wJ$!wB%`!tE'YO2S2a!sU&2P!#7:$1PQ2Q!#70&!#8>&b!sz'!sY$cg01CoS2dg01DKS2e!t&%f1O3pB0000i212HapB0121S2fQ2cQ2d!t6'!t'/!sF$gQ!tl%1bO2S2hQ!ta+1b!ta+1c!ta3i!s|&!tL%1b!tL,!tF'j!tF0!sh0!sF$kg01DoQ2JQ!z/%l!tp'J!x5&P!s?$!s1'TO2S2m!tS1n!u1&!#:,$o!u1,29!vl,:!u13p!u1029!u15q!vQ1:!u13r!vQ'`O2S2s!vQ-`!vQ,a!tF3t!vQ1`!tF5u!vQ1a!tF3vg01E`!vQ,wQ!#@Z%1Q2S!}f&xO1!s9'JQ1Qg01FAS2yQ2Sg01F^!sc,zO2!vt$!#?=+{g01G;!sH%g01GbS2|g01H<g01H!x{,2SO2eO3S2}Q1BQ2mQ1^Q2T!s=$O2S2~g01IHS30g01Id!t>+31eS32Q31p-0Q!#Sg21g01KLS33g01KlS34g01LXS35g01MDS36!sI%MmS37!s1%NV!s-%O7S38!#6y$2S39g01OUS3:!sC%P>S3;g01P]S3<!sH%=O3Q!sE$Q3<O2S3>O3g01Q<S3?O2S3@Q33Q34Q3@g01QhS3AQ34O1O3O3S3Bg01RHS3C!s:$g01RhS3D!sr$!s+,g01SFS3EQ11O1f6g01SdS3FQ11f3O2S3GO4f6!sW/Q!sC%6O2S3Hf6Q!sa&O4S3If6!sD&5O2S3JO4O4f!t<0!sT'!sO+4O2S3K!t2/!s=$2O2S3L!t+/O4S3MO4g01TBS3N!s<$g01T`S3Og01UDS3P!s;'UoS3Qg01VNS3RQ3Rg01VnS3SQ3OQ!sL&Q3QQ!sB$Q3Sg01WNS3T!sB:X2S3U!sB;VS3!xH&YAS3!{A&O2S3Xg01YdS3YQ!s<%1PO2S3Z!u8$ZKS3[O7O6S3\Q1|Q3RO1Q!t29Q!t,'ZkS3]!so$!#Pp'!#=V$3^O1S3_O2S3`Q3Yg01[NS3a!s\%\1S3b!vu$XQ!se&!sb%6O1S3cO1O2O3!s@&2KO2S3dO3O4Q!tm$8!tj,!vV;\TS3e!u-9!uE>!t?'GO2S3fg01]8S3gg01]_S3h!sG,14Q!uT%iO2S3j!vh&2EO2S3k!tv+S3lQ!tSX!st%HO2S3mQ3gQ3f!sx+n!sxYj!sm$`!sm+o!sm:g01^BS3p!sB7f8O6S3q!t8BdQ3YQ3Z!t8+rO7!s$%!wzE^fS3s!wz[1!~8$tQ!{>,X!#4|'u!t\+v!sqB!sf/YO2S3w!sa+xO7S3y!{|HQ3Z!w6$t!sc+zO8O8O8g01_J!s^,!}F${g01_lf0f2Q2|Q1~Q20O!#T`$~g01`^f0f2O2Q20O3dg01aJ!tk$Pf1O3O4S3|i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__p!sz%;!#:67Q2xg01aiS3}!#;l%3~!#Vp%4Q1QQ2yQ2Sf6O2f5!#<8,40!#El$f2Q2Bf3!|p$O2S4!#T`&2Hf!s6$!#F;%f3f4O2S43Q1Bf7!t,&5Q1PO3!#F7$O2S44!#Z=+2!#Z=32Q1YO3S45O2S46!#>~$f3O2S47!#?j-!#?4,5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;f0Q2RQ2zQ2TQ2JQ2D!#G9'fqf3fAf[O:i2<7__arith!wp$<!tL&pO2ei2=2H1!s=$=i2>2H0!s2$>i2?1H!s1$?i2@7__sat32!s7$@i2A!s7&3!s7$Ai2B!s7&4!s7$Bi2C!s7&5!s7$Ci2D!s7&6!s7$Di2E!s7&7!s7$Ei2F!s7&8!s7$Fi2G!s7&9!s7$Gi2H!s7%4!tr%Hi2I4cstr!s4$IQ2]Q2^Q2`Q2bQ2fQ2gQ2hQ2iQ2jQ2kQ2lQ2nQ2oQ2pQ2qQ2rQ2sQ2tQ2uQ2v!yc,!#?4%Q!#?$%!#=8&Lf1Q3GO4S48Q!#<x%!#3t9!}uBa!~k'!#:8'!#3P$49O3S4:!~;$!#;:'!sA&;!~K'4<!#3''4<O8Q3{Q3|!ut$!w`%!wU%!|e%!|]%!|U%7!|>-OQ1Qf0f!t#$=!~^$!s9%!#?g$4>f3!#FQ/!zC0f0Q1UfnfofYO!xX%<!y$%!xu%!xj%!x_%!xT%!xI%!x>%!x3%!x$%!wx%O9!#OH,!#VT$fO2S4?!#P3'4?fc!#Q-4bFS4@!#eR3!sa$Afe!xv`2wQ2{Q2}Q2~Q!#G1<!yB'!#E^$5Q36!s5$!w,$39!#F;&;!s%'<O1O1S4BO1S4CO2S4DO3S4E!s]'!sT$4BO2S4FQ3>O3O3S4GQ3?O2S4H!t4&4H!zY'O3S4IO3S4J!zc3!#EJ58Q3JO4f2!s=5FQ11f7O2S4KO4S4L!#F5;8Q3HO4S4Mf3!#G:58O2S4Nf4!#F4+f8!#F@-O4!|>D!s=:!#DUHQ3`Q3Y!|f'!#C~1mQ3cO1S4OO2O3S4PQ!#CqN!#AE;!#BY<!#Ay<!#AL:Q!#AG9:O6S4QQ!#@rKQ!#@mV4;!vY$!#@R&!sSH!#@D&O7S4R!tcD!#5aG4;O3S4SQ3gQ49!#5A'T!t'Dz!sH,!vz:z!#BrD!tB-O7!#B%$S4UO8!#6\N!#@U$!#@M$!#@E&J4__x!s@%Ji2K4__x!sH%K!#@Y>!#3^%!#@N&6!#@N+8O2f7!#@N-V!#@#%4Q2Bf5!#@N'W!#@N+4!#_`&f5f6O2S4XQ1Bf9!t&&7!#@K1Y!#@K+4!#@K+S4Z!s;,YO3S4[O2S4\!#9'%3f5O2!#AP$!#_;%!s3%^!#a%'f5O2S4_Q4X!#Yb0!#A&]J!s+$K!#A6$S4`!#A9=rQ1Ufsf3fBf\f]f^O>!#:T$!tm,rO2Q1O!sO$O2O2e!sF$=!s+$!sR%?!s+$!#;$Z4Q1Wg01d;S4aQ!$%C%!#y,,4Afe!#wZ$TO3g01dZS4bQ4!|$$1R!sW6!#;2%gO2ffO3O2S4cQ1Tf0O6!#t~&RQ4cO1!$%?%1e7S4dQ10!#wF/ifhfgQ1gffO1O5!sD$!#mS&ffefdf0fbf^O6g01eUS4eg01g3S4ffa!#m,+2DQ38!#iY04Q2GO1S4g!#gZ-O2S4hg01hQS4ip!#le&j:S4j!uI'!sy$!#[h+4k!t4'XQ2KO1S4lO2S4m!#nQ/h!t$%n!s;%g01kc!#hD'Q!#xt&O2S4oO2S4p!sM+mJS4q!sP+g01o0!sR'O2S4r!t3&2JO2S4s!#oE%fO2S4t!sA'WO2S4u!v$-Xf!#{Q$!t\'!s;%g020Zg022?!#q3-O3S4v!t<'w!uI/g023cQ!sC,x!tK&eO!#pt%Q!u/025G!u//y!tI-!#l>4!s%13_!#lG1!wq-z!ta272!ta-{f`!vg'28V!s?&S4|!s;+:<!s;+}!so-QQ4og02;bQ2Bg02=BS4~!u3%!#SQ+O1O!#MJ+2O2S50!sh'!#DH$jO2S51!v''fgO2S52f_!sK'YO2S53!tX+>j!xq+54!s<+@R!s<,5!vt'~!s:,6OOg02B:S57!z[01tO2S58g02CbS59!sB'|Q1;O1S5:f]g02EKS5;Q1DO1O7S5<O3i2L3obFpB012LQ4d!}U$QfgffO2!s2$!}'0!}X0jfifhQ1gfgO1O5f0f^O6Q!sz%M4out!s{%Mg02G3S!#v/$!y|'fhfgfifff]f\g02HfS5>!vb'iO2S5?O1S5@f[fW!#za$!#GV&\!#3u<iO2fhO3O2S5AO1S5!#r,'RQ5A!vY%C!#H?~!#H?&!#Fq94M!#F_+K!#EU-S5DO4S5E!#FX'4L!#FC14Nf5!#F9~!#F9@j!#F9+4PQ3`!#Es,S5F!#EvZ!#]hE4Q2FO1S5GO2S5HQ3gQ!#bb%fQ!#bD-5I!t3YmQ3gQ5H!sm+J!smYf!tg$j!sm+K!sm;4Q!#JBG!#aq'5L!#G}&S5M!#SY+!#C}c!#Cu$!#Cm-Q!#@,?uQ1Ufvf3fEf_f`fa!#@,4u!#@,$u!#@,ri2N5cstr!#Y@$N!s+$IfNfM!~l&5BQ!~1~!~1$3B!~'3M!#pG<J!#qI4Hf3!}p-6!}pQ!|l\!{y=!{L=!zw=3qQ!zJ/N!tcD!#gLJu!#gL/!#LF$!{@d!#K{940Q44Q!#cZ%!#=X$!#\3/!#c\pu!|=%O:!u3$<!tC/t!#I6r!{~&Q2|Q1;!#>J%5?O!$@F&;Q5@Q5@O3eOD!}i$WQ1<Q3CQ1>O1S5OO1S5Pg02JAS5QQ1Df\Q5@!#[X'4g02KFS5RQ5OQ33Q1>!t0$=g02KhS5S!#>L+hfiO3S5TO2Q3A!t'&UO3O2O3!$0%+!sE$1^Q5TQ!$>$$!#Od%WQ5PQ!tM%]Q5>Q5!yH$!tR'Q!tM4Q!tH/ifjO3S5VO2Q!t@6V!t@&V!t@&!#@`+gfffe!#@`/kfjfiQ1gfh!#K:$QfifhO2f_O6Q4eQ4ffbQ4hQ!#JB&Q!#J='4kQ!#Ir1i!#DN$WQ4pQ4rQ4sQ52Q!#H`1e!t^$5WQ4wQ4xQ4tQ4yQ4zQ4{faQ4|Q4}Q!#E72kO!$:/+hO2f`Q53Q54Q55Q56OOQ!#DB'58Q!#D2'5:f^Q!#C}'!$?y$!w8-_Q!#B[+lO2!w@NkflO3!w=9!sL-lfmO3S5X!wO&X!wO'4dQ1;g02MLS5Y!u]1nO2S5ZO2S5[g02O3S5\Q13Q3iO1S5]g02O[S5^Q5]Q1Pg02P>S5_!s4%O!sT$`O2S5aO2!{x$Wg02Q1S5bQ1<!#G3%cQ1;O2S5dg02QQS5eQ!s9$Q1<Q5OQ5c!v8&bf0!v&1!t~$R1S5fQ1=!#H}$R\S5g!s1%SES5h!|'%ScS5if0O1O4O3S5jO2S5kQ5:i2O1xi2P2bsn10112O00021112P00Q4hO4Q!t[+!t>$!v6&2C!t?$!wH4nfoO3S5lO2S5mO2S5n!vy%hO4S5oO3i2Q1bpB012QS5p!w9%!zB,5ZQ5!$Lt$!sB&1Q5!$JI$WQ5dQ!v5<!z?&0O2S5q!v@/kQ5:!uN<!t]$R1z!t]$RQ4d!zA$!yw@mfn!#IH$r!yz$S5sO2Q5P!tn;f0!tQ@S5t!tT&S1o!tT$S!zC+TcS5uQ5rO1S5v!yM%!t10!wS$!uh%w!ss&x!ss$!v{%Q2|!sU5!x&05r!#5F%!sc%y!#7E$!sZ55v!sJ&Q5yO3eQ!z%'Q!y|$Q!yw$Q5iQ5s!ys%g02V?S5z!u2$O6!wi&aQ5[!w_,f1O6!x^&1PO2g02WiS5{Q5Z!sY$!#4B+C!t1$[O2!y-&g02XJS5|!y@+6g02Z8S5}!sO%g02Z]S5~!}2$:Q5`O3S60O3S61g02[HS62Q5[Q5]!sA$!#[F$!ui-g02]2S63!u$%6!#4#'!x<$j!vx$PS64O5!vS%65!v2&!sl%!s5$Q5de!u{$^\S66!#8$%!#7n%!#8$,ofnfmQ1gfl!#8$&mflO2fcO6S67Q4fff!#8$JmO2O2S68!#8$+!{t%kO2S69!#822!#8V$6:Q68!#85%!sT%jO2S6;!#8?+e!#8?9o!sf%<!s]&lO2S6=fd!#8EIb!#8E&Q5^Q13!$`T$6>Q1X!$JM,!s%2m!sA4!#Z/$iO1S6?!#Z02S6@!s95AQ5_Q6>Q6AO2O3S6Bg02`ES6Cg02a1S6Dg02a]S6E!te&2FO1S6FQ4l!s_$FQ1XQ!s~$!sd$GQ5^!s;'?O1S6H!sL&6HO2O3Q5`O5S6I!uK$6O1S6JQ4eg02b=S6KQ1;Q!s+@g02bj!#8e$6L!}:'6O2Q6L!#8B&Q4w!s6&S6M!s9&68O2!sm'!s]'4}!sM+N!sb,!yi&O2S6O!tM1!s^+z!s^+P!t,'9O2S6Q!sP2fd!sO&O4!t-'ffO2S6R!uT7!t,'6;!uD2rO2S6S!sM4<!t'+!sO'!{9$T!s|8fe!u&+U!sg':!v1554!sM+V!u,':!wW=!v0+x!u%2p!t%60!t~4!}k&!sR,!s|2{!s|2u!s|63!u#+WO4O4S6X!sT'hO2S6Y!u,@y!sc+Z!s9'sO2S6[!w34=O2S6\!u62mO2S6]!t&:|!t&+^!s9&!#;y%!#9X%f0O2O!$48$QS6_Q5mO1S6`O2S6a!u\45!ss+b!w]%O4Q!#b-2!#ev1sO1S6c!~E+2S6d!#3r8O7S6eQ2|Q!$sQ$6>O1S6fO1S6gQ5RQ6fQ6BO2S6h!#;I$6gg02cWS6iQ1DQ5!|f$hO3d!$7u%6EO2S6jQ!$7x%2dYS6kQ6BO1Q6E!sM'<Q5bg02eYS6lQ1!tk$!ut$n!t?$mQ5eQ!s?$Q6IQ6JO4O2S6o!tM&ng02fES6p!s{&oO3dg02g6S6q!t`$!uL%fbQ!#;<$6<Q!#;%$r!#:M'64Q6`!#3R$hcS6s!t\%ikS6tQ1?O2S6u!tQ$tQ1?g02jTS6vg02k=S6wQ6F!wa$Gf0!{~=!#3|&!#9~-nO2S6x!#8m$yQ6NO4Q!#3g+PQ6\Q6U!#3-,g!{|3!y$'6Q!{z%!~p5!#:#/p!#@M%!zp&!~u56R!|j/!#;J-j!sa'!~a&S6z!~d-XQ!|c3ZQ!|?5!#;E$m!tQ-S6{Q!|;,^Q6yQ!{3,O5!#;Z,!#@;$8!tb&6JO2S6|O3!z|/O5fcO4!|M&OQ6sg02kmS6}Q6eO2g02m4S6~!#C/%!#@?$bQ!xp0O5S70Q6aQ4hQ4hf0O7g02n]S71!u5$;Q6sQ6}Q4e!u$'!uz15w!s2'!uL1!#35%_!#GC5ofpO3S72!#nV%!~$7!}Y2c!#Ol,2i2T1t!uf$T!u&%g030CS73!u\&!uD2O5O;!#JB&!|Y$!#SN'lfkfj!#BL/pfofnQ1gfm!#BL&nfmO2fd!#SN$!uw8!xs,!uw75qO2S74!u[S!#Hl$R!u$%g031lS75p!%$3&ofnfcQ5>Q6xO1S76f^Q2|Q11Q7!#Y3&1f0Q72O3S77eQ77!#nDEqO2fpO3O2S78O1!#nA+78!wk$!#n>~!#n>:!#mq,!$5K3!#mv&7!#bx-!#n=+J!#ng/79O!#n-~!#n-4!$5A45GO1S7:O!wZ$;!#nL17<!#byB!#jg,!sH:!$2ND!$1k~!$1k+g033cS7=!$34,7>!u\%?!#dX$!#ltrS7@!ym@VQ4YQ4\Q4]Q!$/a$4_Q1^!$1,%7A!$/`y7B!#e==}Q1Uf~f3fMfgfhfi!#nY4}O2Q1^!sO$O2!#ePyi2U6heq_v!#nf$U!#e`%76O2O9!#@F&34JS7CQ1DfcQ76!#Y&,20O3!#Z6%!#^D+QQ1FfoO2S7DO2S7EQ!#]c+Q!#]^%?O1S7F!#]^$7GQ5eQ!s4$Q1~Q7FQ!t9%e!#]V3?g035JS7Hfef0g036NS7I!#:d'!#WP%!#Vg,!#<e$2O2S7JO4O!s/$K!$2'$|!tR&Ln010!s#$201!#][,!t]%!tC$Q7Hfe!uR0p!sq%Mg037KS7NQ7JO1S7O!#68$P!#UF$7Q!#YU&S7R!#]R27D!#]R&!sB&1Q7D!zj$WQ!v-<Q!#]E0!tj,5qQ!uN&!uF9!tY+!#]N$OQ7!$|a%f1O2S7SO1S7TQ5O!tLA7M!tL97Mf0!tK50!tK/i2V1l!tP$V!ud$~Q20Q1~!t>8f0Q7P!u?CQQ2|!sa0!t^+dQ7EQ7T!t_$!wN%UO2!u:&!sB$!#\F+0O6Q!yV@7S!yL'Vg038gS7WQ7S!#\d$!x2$1PO2Q5{Q7D!#\y67E!#\y'Q5|!xb+6!#CZ%7E!#HY$7XQ62Q7E!#\W0!uS-g03:OS7Y!u9&X!u$+7V!#\K&7ZQ7U!#\K%7GQ!s5$Q7GeO3!~-&4h!#p`'4hQ4hO3eS7[!s8/Q1;eO3S7\Q!#\x'!#\f%!#AR,sfrfqQ1gfp!#AR&qfpO2fgO6!#G+0!s+/!#Iv6q!vv%]O2!#Is4!#GZ-!#\0$7^!#Gx1fhO!#VJ3jO2S7_!tO7!#HU0n!#HU'!#JTBs!#JTB!tG%i!#QE&7`!#J^5m!#J^1!#J[Y!#3z%a!t8&bO4!#E?5!sQ%3O2S7c!#G{/S7d!#EI;f!#_M-!#_E8!#_Q7!#_Z32M!#_%%7e!#_<2!s$3S7f!#_L%7f!#AE$gg03<:S7hQ6D!#^q+1nO1S7i!#_?+!t%$2O3!sI&!#_Z'4l!#_4&4S7jQ6JQ4eQ!uk/!wY&!#Um'mQ!#Ue+S7kO2S7l!v5/Q7HffQ7]Q7NQ7cO1S7mO3S7n!#U~,7oQ2|Q!#Un'7gO2S7p!#Un&Q!#Ui$6dO2Q7pO3dQ!#U^&Q6kQ7g!#UY-!#UA4!u:$O4O2S7q!#UA&Q6p!s^%7qO3dg03<fS7r!#U<-f!#3a&]!#3a%s!#32+!#5??c!#5?&tQ7nQ1?Q6sQ!#UM,Q6v!|f7!s+%!~=7rO2S7uO2S7v!~@77aQ7`!}q-!wE$w!}q97^!}bHt!}bC7_!|I&x!}[6n!}[2S7y!}^Z!#5/%z!t;&{!}^>!xL$|O2S7}!}a&S7~!s,$80!#UW26dQ!#UL50!#UL/Q6}Q7oO2Q6~!#;\%!#9&$fQ!xv/tO5S81!tW$?Q7nO2S82!#S/%1O7Q!#UH:!v/25wQ!tz%!tw,!|N5gQ7v!|N$|O1S83O3S84!#Ts-!#Tn1>TS85Q!#:-'4hQ73!u?&81Q!tt/f0O6O5O;Q2|!u<'!|i$?Q7nQ7n!#;O%!s5'Q1?eO3g03@:S8!#:z&!#U<%!#:z,tfsfrQ1gfq!#:z&rfqO2fhO6Q!wW/!u^284Q!uL,f0!#B@%!#xb,f4!$#K%S87Q5O!#Vy+qfpfo!tQ0uftfsQ1gfr!tQ'sfrO2fi!#Vy/!s+5!}97sO2S88O2S89!}98zQ7x!}9-lO2S8!#iS07b!}'Cu!}'Dw!{n%8;!}'6o!#;`hr!}$$8<!tT+!|}:5O2S8=O2S8>!#Z$7!z~5hQ89f0O3!#Z23V!z7'!{J&87O3S8?!zD,HfgQ5>Q7uO1!sC$Q8?!z@$AbS8@!sH&hQ5>Q88O1!yC0!tt$A!yF&BO3S8CQ1?!yK,rfqfp!yK0vfuftQ1gfs!yK'tfsO2fj!yKVtO2S8D!w\%!yH38<Q8;!yH-mO!#ej07{!yECv!yEC8:!#e\:p!yBis!tN0!y?:6!yg%E!y<Ff0!y24Sg03B>S8FQ1Dfh!%VD9tO2fsO3S8GfsQ8Afc!$Q3&U!s+$!#UW&t!#UW$t!#p+,R!#`t%!#dz-tfuO3S8H!#a-'5Q8HO3S8IeQ8I!#a-EvO2fuO3O2S8J!#a--8J!#a-nQ7@Q!#X`>p+01CQ1Up+01Df3fRflfmfn!#Xf3!sN$!v8$!sX'O!#Xlz!#Xb%!$`w'8GO2O1f<O6O8!%[o$Q8CQ1Fg03CbS8K!sJ%!}C&Q8AO4O4g03E>S8LQ1Dfi!~R$DO1S8M!~U06O2S8N!~U&Ofcf5O6!%\P$Q7HfiQ8MQ8OO3O2!xm6vfwO3S8P!xm+7Q8PO3S8QeQ8Q!xmFxO2fw!xm%R!xm0R!xm]p-0!#_w5!$w62!$w,,4CO1S8SO1S8TO2S8U!sJ'=Q3>O3S8VO3Q3?!$B@$!$vd%8W!$v_E5!$v_1G!$VN-S8X!$vU-!sY,!s6%K!sR1Y!~j$!#giB!$SOVZQ7=!$J++!$sz:7O6O7S8Z!$M0~!$M05q!$u7I!%5+D!#g6+8[!#jpI!s^%:!s^+\!#gec;i2W4__p!#6O$W!zh9!%%,&f0!%3]$S8]!$qa%3Q2Bf4!$r,&8^!$r,+!|P$_!sM&4!s\%`f!$Ia%S8aQ47!|k'Q!%3u$!$NBY;!s+$Wf0Q2VQ2[!#6F8FfNfQfm!$NE&!#5cl!u8&Q1F!#D/$!#4A5wfxO3S8b!#4A'8Q8bO3S8ceQ8cg03FdS8!%My$Q!sq&wO2S8eQ1R!#`0'1S8fO2S8gQ1aO!%,F&8e!$hR+S8h!sA$g03GOS8i!x%'OQ11f!%O6$O!s4%!#v?$H4S8jQ1Of1f0O2O1i2X1y!sM$X!sS%S8kQ8gQ8hg03HRS8l!y+41!t|$!t+-!s19Q!sS&!v8$g03I8!tS+I[!%1B$0O2O4O2i2Y1m!s]$Yi2Z1n!s1$ZS8mQ8eQ8!$,`$1Q8eO2Q8f!uq'g03J?!$t3&!s%%R!s%$!t\84a!sl&1Rf0O1!#P@'!#Oy&!s{&!sK'!$lP'<S8nOBQ1aQ1!sh+aO2S8oO<!#9LEyO2fx!#9L$p!#9L/p!#9LF!#?/-!#9X-!#yC5!#rW>!#9j&g03Jd!%1|A8TO1S8qO1S8rO1S8sO2S8tO3!#:K/8SO2S8uQ4EO3O3!#:i'g03KP!s-%L9Q!%MF%Q3>!sd23;Q8s!uu$!s<%8t!t'1r!s@+!s7&q!sQ,u!s/&!%3]'4FQ3=O3!s$1Q3?!#3t$v!#<[%8vQ!%SF-8w!#;yE4!%2o$8x!%3]39Q4NO!%R_<9!s6'FQ11f9O2S8y!#}5<9!#<J-z!#<JG!#}5a!%3P,7;!%32h!#=@8;O6S8{!%0,I!#~_%6O2S8|O3!%Nt/!#<eE!tg:l!u%R<O6!sX<o!#@dXa!w;'!%QK$OO2S8}O3Q7=g03LbS8~!sG$wQ13Q1pO1O3S90!#A:'!%5pK!%4Ug49Q4;!wC%8|!tR'!ylI!sf%:Q3uO3S91!si$!uP+:O3S92!$fe/O8S93!$%8li2[4__x!s@%[!s+$;!s+$W!#5sE!%47&7Q!%47'9O2f8!%47,94Q1Bf:!#<o$f1f4!%N#%!%4&&6Q2Bf7Q!%qv'f!#Ni%f7f8O!%pB+f8!xp$Q2Q!#>T'9!%4P/!%4M+5!#9|'3!s8,YO3O2S95!tV&!$'A$96f7!#>Z'96!#>Z,97!%f|3!$'^i[!#Bb-S98f0Q2IQ2Y!#R37!#R-%Fp+01GQ1Ff3fRfUfofpO!#Bk$<!#A<-!sQ$O2S99!u@,!u=$!#R<w!%IX%U!#Bf/vO2S9:Q8f!tH'!v{':!#Re+!#Qp-8!$d1+!t{'S9;eQ9;g03MES9<!z%$!#C@$PO2S9=Q8eQ5{Q8eO1O4g03MaS9>!xW%Q8eQ9=O3!%'C$5b!ze%O2S9?O1S9@Q1<Q!s1%Ag03ODS9B!u-&yO2S9C!tr9;!tr-S9DQ9Cg03Q!#i{$!%cK$!s1'!w;,|!~M%!s-'9@O5S9Ef3f2g03RUS9F!u$&9C!v=$C!uT&G!$g0%!%7R$!s?$9DO2S9H!sM'!za,IO3S9JQ1BQ2d!s+&2dO2S9KO2S9LO2f1Q9FQ9JQ9Lg03S0S9M!tA$I!sr$G!sr/N!t,'QQ1P!s?/OO2S9PQ4b!~W-Qf0!sI/QpB012TS9R!t}$Gf1O6Q!x#%9PQ9Ng03SNS9S!u\%!}S,O4O6Q9FQ2dQ9KQ30!s2&2dQ30Q30O4O4S9T!#XS%T1S9U!t-$CQ9HQ9EO4eO7g03UTS9V!vF%!s+$E!sU$W;S9WQ33Q9?Q5e!u/'FQ2ZO4Q3A!xt$O3S9X!#jd$!xr$zO2S9Y!xi0<!#kC&9Zfg!#Kp5{f|O3S9[!#4B'<Q9[O3S9\eS9]Q9\!#FhE}O2f|!#4L$^O1S9_!#Fk+9^!w$%`!sg,!tl/?O2S9a!to&bO2S9cO1S9d!sg-c!sg%e!#GWY!#85%!%XB=!#Ba'9f!#B]B8!#BF+8\!#:_H!x#'!uF$4=!#7R%PQ4>!%W'6f0p+01IQ1FfBO!st%!#QoYi2\5cstr!%^7$\!s+$!#Q~0!xL%!#Q<1{O2S9gQ8fO2S9h!#Q/-9g!|@/i!sA%!#Q&<8kQ9hQ9iQ!#PS^8mQ9gQ9!zv'9g!#Ol/Q8nOBS9j!#N`%!#NU,9_Q9`Q9dQ!yM\!#M~U!#Jx9!#Jc7!sA&y!%750S9k!#Jx=4KO4f3Q!#JG$S9l!%Vt~!%Vt@4g!%sg$!#J]-S9m!s~+!#Ccn!s+$!#C[/Q!#?XHKp+01L!#?X$WfZftfu!#?X:KO2S9n!{E/o!#?[u!}:0!#?a19Y!}%&p!#?Z0Y!#=f+9Z!#=T$qO2S9r!sM%g03XaS9s!#m1&FQ9YO2S9tQ1OQ9pQ2ZO2O2S9uQ3}!~N-!sS+gO2S9v!sS$h!sS$S9w!#F0$!s<&i!s<&xO2g03Y;S9yQ9vQ9w!s+$xQ8jQ9vO1!~fG9jQ2Z!s%$!~&$!s~%zO<O6!}k~!}hA!$S3,!|]E!{F-!#Q?k!%_4U8{!%^q~11Q8|!%^qM!sS&w!#T[L!#Q?G!#U\&!%m-'!s}C!#jl-!#TWVt!#k'/!sSA!#R?$4S!uj+!#R3&!#5Ky!{&A9!&QW%f5Q2Bf6Q!&D4/2H!&Sf$!#Q]$!#P8$Bf:!#hb'!%^^/9{Q!#Pk'4!#Pk$|!se$4!#lA&5Q96!#>N$97!#Q9$!#lJ%!#Ps|!#{t@K!#8:%!#85%ZftfufvO!#7L$<!#5?,n!u,&o!#5i%!#8$~!#8$%O3Q1VQ9uQ3}O2eQ1VQ1BQ!#7@%r!tU&!sB%g03YdS9}Q9XQ9YQ9qO3eO9Q1LQ9XfpQ7HfoQ5>Q9YO1Q9ZO3O3g03[ES9~Q1Dfqfp!sD$gO1S:0!#H+/=!#Ir&:1fgO6!&Y8%qQ7HfpQ:0Q:1O3O3Q7HfqQ5>!#D0%|!%7k$!sm->!sm+2O3Q1?Q8@Q5OQ!#~+$!#J,5~O2S:3f}O3Q1gf}O1Q9aO4Q5O!&[a%1Q1Ff0O!{|%VS:4f9!sm2Q:3g03\kS:5!#gz$^LS:6Q:3O1S:7f}f?O4O2Q1Qf}!#kv,3S:8g03`5S:9!st,:3f}f?!#Lh5~p+01@O3S::!#Lk'?Q::O3S:;eS:<Q:;!#LkDp+01AO2S:=!su&O2S:>O1S:?Q!#L3':>O1O2S:@!$+y~!$+y2M!|'&Nf3f\fvfwfx!$+y7MO!$+y&M!$+y~!$+y%4dQ10f~Q10Q1^f~!&_k%0O2S:AO2i2]1!&Ij$]Q!wG/:?Q!v[m!#p>F!$'&+!%zd+!#pE&4FO3Q8VO3S:B!#n/%S:C!s^&:C!#n,-!#n&G4KO4f2Q8z!#Is,9k!#m?+H!#m?-O4O4S:D!#@<B!$j+D!$%Zq!#@<;!%Od,:E!#>]_49Q3Y!#hk+S:F!#j7~11Q!%wX$!t?-G!su+7>!#>4~!#>4F9{!#4b%3f5O3S:H!#=T%9|f7O2S:IQ7A!#=-~!#=-:!#3|%M!~8%p+01OO2!#46+ufvfw!#=8+^!sR2N!#4-~12UQ:7g03aiS:J!#:J&O6O6O6!#::%0Q1FQ:8O4Q8@g03c^S:KQ1I!#8;,@O2S:LQ:5Q11Q:6Q:LO1f~f@O4S:MO2Q:K!sq&2!$@J1f0Q1Q!sh$!#Px,:NO3!#;P%0f0!t5&Q:MO2S:Og03eES:P!tI+Q:M!$cf$!#<6'!#:0/:OQ1Qf~!#;Y-!u?$Q10!tx$=O!&~E$!sd$3!$B98!uO%!#\v$AfB!#<V%!s4$!u,/Q!u,+]!sR&Q!vp%!s2$O2!ts+2!t5?!sS$!uP$fA!t8$!v,%Q!&4j4!sV,B!th-S:RQ:Q!#=r4!sN+CO3S:S!#=u'BQ:SO3S:TeQ:T!&5\~!&5\0!&46J!s6$4N!%`x0f2Q5D!#8h,4Lf3Q!$|{~!$|{G4!$|{$:U!#[P$`!$#/M!$|u~!$|uO!$;}D!$$0+uO3S:V!#8W'W!sdA:V!&0E3S:X!$}Px!$}MP!#Ei%Q!#yY,2S:Y!#M5$:Y!$Nz$!#9,u!#O/AO!#9+%Pf3f^fxfyfz!#F&3!#45%O!u//Z!u/&Z!&hx$:[!&-^s!s+$UO4Q1WQ!&-_7:RQ:QO!&-`&Q!&-[F!#4{+Cp+01BfC!#6e,B!#7e/2S:\!&-}3:\O!&-}&3g?S:]p+01D!sv$fDfi!#5f8!sF$EO3S:^!#5f'DQ:^O3S:_eQ:_!#LZD!u-,F!ss$fF!u--E!u-3`O!$:S,:`O!%4p~!%4p,1!&EL<8!}|$aQ4G!#I,'b!#I,&b!#I,7!#H7f!#FtD!#FGf!#Er-?!#Er~!#ErI!#Ef$:I!#\+'Q1Pf!''9$!#\x$!#3mE!#Ez~p+01R!#EN+T!#Ez$Sf3fafzf{f|f}!#mE+!#S4,R!#S4'!sd-S!#^E$!#F6}fFO6Q1[!}8,!~M'O4!}6&!$&7,O2Q7[Q!%#p,p!#3q'p!#CO$e!~y0G!~1,Q1g!t+$!$d9%!s:$!s7%2fz!%$3Q!sc$!v8%!%$3?!tl$O2O2S:c!$bU1f!%S{&O!$df+}O2S:d!tR7L!s|3BO!$c5&!$e1A!u|$O!%$<G!%SP':e!$e>4p!#F|%!$eAd!w;&S:fO2S:g!$eJBF!tA%!%$?+:h!$eJ;7!%$?GmQ!%$K/!%$`7!%$E$LO1S:iO1O1S:j!s,%k!%$E8!s$,S:!%#`$>Q:l!#`I$mg03hog03i[!%$N,4Q3_O1S:nO1!%$S+!t,$!%$S+1X!tR&o!sI&:o!sD'13!sf&p!s^$UO1S:qQ5_Q:pQ:q!tG%rO4S:s!%%%%!vU/1~!%2[$jMS:tg03jkS:!xY$:fQ53O3O1S:v!xl'!'-K1!vM%rO1S:w!uf%x!uq,yO2S:z!s`:4Q:wO1S:{O1S:|!s[,!{]$~!%800S;0!xH9O7S;1Q!%&<-:mO2S;2O!%&<07lO2Q;2!%&<2:m!%&<@!vM$O4O2S;!'AE%!%&<$!s^$;3!%&<$kXS;4!${M+!vx4Q:v!%&M&lQ5~Q:p!vz$rO3O3S;5!sB,6|O3S;6!%://1S;7!uq;O2S;8Q;8!tJ&;1O2!$},;!s+6!#4x099!#4n8:gQ:e!#4D,~O!%Xp9:c!#4/JH!#4/B:d!$r=9!#5B'!#3},S;9!%Uz9!#4$EEO2S;:!$rIDG!#3},S;!$u4%!xT2tQ!|D%;:!|D';<Q;5Q!x@3!x=08!%$v:f0O5g03m@S;=!t_$!x>1!uk26YQ!td2f0!t6BXQ;7Q;0g03nfQ:vQ7kQ:yQ:}Q6JQ:pQ:r!#H,%:y!$`H':}O2O9O4O5Q:vQ1~!s=$~f!&sQ'Q;<f0O3!%BP%1~!v2,!w7+GO2S;>!v?&!sS%h!#=R+!#=7/!#=R0Kp+01Jp!$8D$g!y]%!#=R+I!yn&f~!$zkT!sf$!#=U@;>O!%iz2p!#^a$!#=K1!z_&!tH7!z:4FO2S;?!#=NLK!#=NGp!#=0$!|O>E!#=NkHO2S;@!|LEJ!#=K1!|I2f1Q:zQ!#8B2!z}0;!$|,-i2^1!#G#$^f1!z$3;?!}4+A!%PE$!$bp%Y!#Ot&Q1Y!%}Z&3O2S;BO3S;CdS;DQ;C!$|N%;!'N0$!t%&g040PS;E!s]&!uv+!yL$S;F!$gL$S;G!t?$!|l$Rf1Q1Y!#R,'!to$!sg+!vR$1Y!s[%H!tt%8@!tF$F!tF/Q;Ef0!sO+I!t+/!$A6$g040m!s0'2\!|+%!#R=ML!yn$fL!#R=,K!#R=1;!$~#/;!$~#G!$3}`!&D<O!#s@&5!#b%/!s?+G!&D<2S;K!#RHd!&B|P!#_|9!&h`D7=Q!$[W+!&C@~!&C@/BQ47Q1^f3!'ZZ%!#Qb]!#^KAXf3fg!#60$!&CI'!#Q8,W!#Q8'W!tY&!$X'x!}z$L!}_1!|X%!}0'M!}0$g044?S;N!sN3J!&\a$;OO1S;P!~+%!#;U%E!|`&!sF$QQ6E!$^j&!sG'O!s:$S;R!s{-QO1S;SQ!'\W+g044ZQ;OO1f0O4Q;R!w}'B!t6+!$s-$S;T!sv$!'DW'f2f1O3S;U!'mq';V!sC,1f0O3S;WO1!sn,2f1O2S;X!tf&Y!t}&;Y!s],3f2O3S;Z!sz'g045;!tO%f1n20!#7l&12!s-%!$@s$!$v8%!u1&;V!y7$X!s+$O!#4|$LQ1Y!t}%[!t;+!s>'O3S;\!$t%'!#a$1Op+01PO3S;]!#a$'OQ;]O3S;^eS;_Q;^!#5lNQ!sv$fQ!#5l,P!#5l2`O1S;a!#5o,`O!vW$b!&S0~!&S0/!#4wf!'C<8Q3xO6!#5Zpv!#`6k!#4n<!{;&!yD&cQ!'7k&Q1BQ!%&\$!%&R$8`Q1Bf8!sV&6!$h%93!x`+3!s8,!'j4$4Z!#`Tc!#5pA]f3f@flp+01GO;!v@$<!{w,\!ti,!%:'~!t>+M!v%-!%>}%!$VW%1!'2d%!|?%0O!'mq$S;d!vf,!$dZ+3Q;cO2S;e!'mO%p+01Rp+01Tf2O4S;fQ1!'1y0p+0!su%gO!$YS&;gf3!'1|1S;hQ1yQ4[O1!#Jj/S!t-+Q!#Jj2Wp+01V!t,$Q1gf5!#Jg,Uf5!#dP$KO6S;i!#JjV!u%$jO2S;kO!#aGDSO2S;lO2S;m!#I@5L!#K$7NO2S;n!ta7!#Hq3RO!#aPMWO2S;o!#K'IM!sL&S;p!#K-8Q!#K-1S;q!#K1M8>!t+&r!#Jw=V!#Jw'S;s!t4't!#J}+:z!#Jd/G!%Gk0112^i2_3RFR!s3$_i2`2S!s2%`i2a4Hlen!s4$ai2b3Hol!s3$bi2c3!s@$012cQ:[!{S+!{~,!#3A0!s>,YO3S;uO2!{i-!z5$S!sY+4!{l7TO2S;vO2S;w!{o'v!#:0+!{u0Q1yQ;uO1!%v+7!sr+xO2S;yQ5\Q5]Q!&U:%!tr&!&U:%!#;5+S;zO2S;{O!%vZ-;!%vR$;|Q5e!s4%f!&Oe%;}!s9+!tI,;j!sx-2S;~!sR%<!#L?&QS<1!%tj2;xQ;{!uI$<1Q2|Q!t:-!sK0!t#-!s|&!u}$WQ;|Q<2Q<2O3!%vU,!#N@%yO2!t+'5|!t9+6g045\S<3g046DS<4Q;yQ!&N7';zO3S<5O3S<6g0470S<7!sG$]!sA$!#Dp$!tt/<6!%sU$<2Q;|eO3!#nf/!#4NK!uW+1S<8!#4W+!un,S<9p!#4`$!|4&!|wP!}r0!sy,!#^S+S<;Q6]Q!|o'!|lE!#k59!#k>4!%l]1mQ4OO1S<<!#jc3<=!s95>!#jv%<>!zc$<?g048YS<@Q<4!%k|21XQ!si$!#jj+!%lZ-!t?$2O3Q;zO4S<A!#jA%!vjA!v3%!#4D1;~!#X6:!v}+!ua'!#jF,<BO2S<C!#4Y:!#iU/<?O2S<D!#iU1:zO2Q<D!#iU2<?!#iU@!ua$O4O2S<E!#iU-!s^$<!s^$71Q;!}1$!#gvR!#3v'VO2S<FO2S<G!#;UETO2S<HO2S<IQ;p!#;=0OO2S<J!tI7LQ;m!#;'JXO2S<KO2S<L!#;->;n!#9v$<M!#:|8RO2O2S<N!#;#-<O!#hX0RQ1;g049EQ!#5x%O3O2S<P!yY>g049b!sU/!#:|$<Q!yh3!yF2H!#gn5!#46+3Q<4Q;kQ<5O3!#4A%0f0O5!#|,5T!#4J+!#4E2X!#4J+Q<8O5S<R!#4;%V!#3@-!sc$LO6S<!vs'!v62!|RA!w-+<F!s|/UO2S<V!|m0S<W!v-E!#4;3mQ!#x88!#4G1!s%54!s+14Q:n!}w'X!#4M2!s$5S<Y!s95Z!#4r&Z!#4r$[g04:?S<\!#x@&P!#4T,Y!#4o+13Q7:O1S<]!#3Z/1!#6d4!uI2q!ti9^!s3/_Q5_Q<]Q<_!tc%`O2S<a!#5k%!w9/!#5'2!tL2!w%/p!tF7!t=%bO2S<c!{3;S<d!#5V0[O2S<e!#5V1<CO2Q<e!#5V3[!#5VAa!#5V'f!#5V/[O1Q<fO3dQ!#x$-!ur/!#w[$<CQ5~Q<]!s2$`O3O3S<g!}N=S<hQ<h!sw&<d!#wU^!#6]'WO2S<iO2S<j!#6]EU!#4d$kQ<M!#6Z0PO2S<l!tF7LQ<I!#6ZJY!t,%m!#6W><J!#6W%n!#6W8S!#JU2<o!#x-8!#3DAi!#DG-!#3>'S<p!#6F1!wv1I!#w6>Q!#w17!tn26YQ!t2%S<q!#w4:!t45XQ<gQ<cg04:kS<rQ<BQ<b!}<$`!#^3%!|7%sO5O4O5g04<PS<t!{c$TQ<dg04>2S<u!uz$;g04>LS<!&pq$;Q!s/K?!s%$B!{o$!zKX]O2S<wO2S<x!zKF[!yD%y!yl2p!#>E&!&$j%<{!vl%|!sE,VO2S<}!tg7!#R_3!$}p$<~!{%K_O!#vd-S=0!#Rb>UO2S=1!tu%=2!{69!{z$O2S=3!#vpA!{6Bw!{68!{32!#6F0O!#Ds,!+<l7!tn$!#=Z%!#OZ,S=4!wf$!v^$Q1!+=01!#>U2_p+0!#kn$]!#>U$=5O9g04>fS=6f6f5f4f3f2f1f0O=!%@C%!+K;+!~Q$!#~G$B!$q/$!s81JQ1Df0O2S=7!s6$A!u=&cQ=5Q=4!}M$1[!s3%!v8%!s$%i2d2m'!|j$dO2i2e3x!#b2%eO2i2f3x!#bG%fO2i2g3x!#b\%gO2i2h3x2!'s/$hO2i2i2!'Yv%iO2i2j2!'tG%jp+01OQ!}''!|u~!|u2\O2S=8O2S=!&&Q7<~!zi6SO2S=!%{=$S=;!{B%<Q=1!|SH!#7~$==!|SK^!|S2>!|S,<{!|59X!|5'?!#8H+=@!|8W=8!|8UN!|8GX!|8&\!|8/A!|3$!vC$!|8D!|3%!si%!|8%BO9Q=6p!#bW$!|6DR!|64!s8+!|+5BQ=A!|++BQ=A!|+/!{~'!{w'!{p'!{i'!{b'!{\%Q<G!{LL!{Cd[O2S=CO2S=D!{C7==!{C6RO2S=E!{C&F!yR%GQ<z!{CH!z8$S=H!{CK]!sV%I!{F-J!{F,=;!{F9W!{F'K!{F-L!{FXC!{FUM!{FGW!{F&[!{F/M!{A$!vF$!{FD!{A%!si%!{F%N!{F+TQ=D!{GDQ!{G4Q!{G=NQ=M!{G+NQ=M!{GUp+01N!{AC!{8dZO2S=OO2S=P!{88H!{86QO2S=!&s:$S=R!xJ$=:!{5H!z#$S=S!{5K\O2S=TO2S=U!#I,5=F!{59!+OJ%!#@a_=O!{/UL!{/GV!{/&Z!{//Vp!#Wi'!{/D!{&%!si%!{/%W!{/+SQ=!$X/$!{2BP!{24P!{2=WQ=V!{2+WQ=V!{2MQ<L!{$:!zwdYO2S=XO2S=Y!zw8!yr-<l!zj&Z!zj%E!zjH!u]$S=[!zjK!#JP$=\!zg7R!zg9U!zggX!zgUK!zgGU!zg&Y!zg/]p!#_M+!zgC!zb%!si%!zg%^!zg+RQ=Yp+01QQ=\!zh@O!zh4O!zh=^Q=]!zh+^Q=]!zhEQ<:!z`1!zWd!zR$_O2S=`!zW8[Q<n!zF%Q!zF9<k!z1KZO2S=aO2S=b!z47Z!z49T!z4g_!z4UJ!z4GT!z4&!{<-S=cp!#sz,!z4B!z/%!si%!z4%d!z4+QQ=`p+01PQ=bQ<:!z5>N!z54N!z5=dQ=c!z5+dQ=c!z5=p+01M!z/$!y~4!#Z0,!vX3I!vXGS!vX&W!vX/!t?$U!vw&!vXB!vS%!si%!vX%f!vX+PQ<!#P`&mQ<:!v/'!v[9M!v[4M!v[=fQ=e!v[+fQ=e!v[5fHQ!%n#$6}Q<d!ux=RQ!#lN$!#m=$!uf5<RO9S=g!uI&OQ<G!u>$Q<L!uI&MfH!uI:LfHO3S=h!uL0!s;&i!s;$JQ1DfHO2S=j!uY2<RQ<SfHO5S=kQ1[!s6%O2S=lO2S=mO2S=nO2S=oO2g04@XS=p!uW4!u+@!s>%!'KC=<G!'K1+<HQ4uQ<NQ<V!'Jm%;l!'Jc'!t$%!'Jf'!t1,!'JL-!#h7,!zb&fHQ2|!#u_+Q1W!s3'!s8%3!&7%$;Q<G!sD'Q<GQ<G!s@+!tG$!s`/N!s8%!s`,L!s`,LQ<L!s@-:!s@,:Q<:!sz0M!sz/!vG$M!s`,1uQ1:g04BJ!u=%O2S=q!ss+4hQ=qO3eS=!$[t$!'HW-!sI'!w6+!s@'3eS=s!sU'j!sU3j!we2!sU$t!sU'k!sO,kQ4k!sC$u!sC'm!sC,mQ4m!sC$v!sC'p!sC,pQ4p!sC$w!sC'r!sC,rQ4r!sC$x!sC's!sC,sQ4s!sC$y!vw'H!vw,H!vK+D7S=zQ=gO1O2!vi,4u!so,uQ4u!so${!so'!xH+Q<!+y^,2Xg04E\S=|!su'2O3eg04G?S=}Q1!#n=$uQ1:O1S=~Q=~Q<U!#<V$!|O$!t+$1Q1;!$AA%=~O2S>0!$G4N!#5D%!$HB1!#dI%3O4O2Q=eO3O2S>1O!$V%,>1O!%%@\!$Fl%!%t<1!%t#-!%\hBY!%4C,!%^m&3uO3O3S>!$S[&!%tFN!$7n$QQ4=!#92,>3!%{i%Q!$@v,2O2S>4!$9W%!%t^/bQ1FO!t8%!&GMeO8!yG'!+|R/g04G\S>5!yG/!z@'w!z@,wQ4wO3eS>6!sC'x!sC,xQ4x!sC$7!sC&;l!sC+;l!{N+I@S>8!{N5y!so,yQ4y!so$9!sC'z!sC,zQ4z!sC$:!sC'{!sC,{Q4{!sC$;!sC'|!sC,|Q4|!sC$<!sC'}!sC,}Q4}!sC$=!sC&5!$ho&;Q50Q50!sC$>!sC'3!sC,3Q53!sC$?!sC'4!sC,4Q54!sC$@!sC'5!sC,5Q55!sC$A!sC'6!sC,6Q56!sC$BQ2|g04Je!'KU$O2S>C!#8x'!sV%!s7-!s@,3eS>DQ2|Q6f!#9F'!sU%!s7-!s@,3eS>Ep$1?Q9FQ=hQ=ofJ!s1$iQ=nfI!s1$jQ=mfP!s1$kQ=lQ9F!%E^%H!%E^9<RO2Q<SO3O4Q=jfEfPO4fB!#FO&!s$3!$,c5<!#?a&LQ<dO7eO4!$H}%<TQ<dO3eOBi2k3sf!{]%kO!{w%k!}=$^!s+$_!s+$`!s+$!%XL$bp!#BD$fxfwftfYf1O;i2l2E!%}e$l!s+$^!s+$?!s2-^!s>1012^!ws$~Q;A!$Y8$!$g3:;G!$Zd%!$fb6;H!sc%!$fJ4;I!s]/!&$K%!$\c,;M!tE&!$\L&;P!$Zh%!s4%Q!$[U,!s:'O!s:$S>F!s7'S!$\O,g04KQ!$[z+>F!#4v&!$[z'T!$]@$;U!$[`%>GQ;W!sC'X!t&&H!tA&>HQ;Z!t$+L3!$[5CY!s+$!'oM$1Q>GpB1!s;$112ZQ;[Q;\Q!$Z6-;aQ!$Y1Z!$Uf2!%:s1:a!&M4%!&``/!%K-8!&K\+!$gd&4!$g}/!sU2L!+WR/!s\+K!s\1!%KEEx!$YAC!%HhV]!s+$cO2S>I!+7>+5H!+7>/>!+6OYmQ3gQ>I!sm+K!smX!+9#%!+s@'>L!&JS:6O6!%wq2x!$\>[!$\24WQ11!$py$3Q1BQ!+l&$!+kx$43!&E[$O2Q45!$[3K;!&^r%!$Zy3Zf=fiO!+hx$!&^jm!$ZJ,Y!$ZE+YQ11Q;dQ;eQ;fQ;hQ4[!#6s%!$X%$!$S2/~!#SV/!$S2/i2m2E2!uO$m!$S1$!$S'$!$R{$!$Rt$!vx$c!$[V+O!$vq%!,JJ-Q!#^h,3!s9-YO3S>MO!$Ru6Y!$Rp$!$RW/Y!$RR2>Mg04LS!sb'Tp!#_c$Yf!&aj5p!#UD&VO3S>!#HE&1fUQ>NO3S>OeQ>O!#GGN!#`y$fWO4S>P!#;k&2S>Q!#G4/Q!#G4]!&<D3!#3d$!#G3H!+7g%w!#FrAQ!%P?+!w#$f0!zaqO6!xK&!y5&T!#GV+g04NDS>R!w[%1Q2B!y>/2O4Q!+K^0!wA,!#^-$fVO4S>SQ<9Q!sk%WO!#H\'p+01KfG!%w]%;o!#I3-TO1S>!xy$If!%DU%I!#TU%!yH4!t8$WO3S>V!yH+VQ>!yZ$WeS>XQ>W!#MlTfX!#MV/YO1S>Z!yK-Y!tw%[!#M\{O!#8IU!#Mm'wO3S>\!&p}0>]!#7G':X!&C@SQ!%$}%S>^f!up$!&F`%!s3%`Q1!%Z7,!+U:,S>aO2S>bQ1OQ>af3O!$zU4!#NH,!%LC%bfBp+01M!+t,e!%KH0Af0Q!x~/>ZQ!x0\!~Xgu!~XO!vq'!~]sQ!#WT'!#WL$>T!#kj%!}i,O2S>cQ>0!#:[%>TQ1!#S~,<!%,o,S>df!%/1'!w2l!|96!&h,$!t@$e!w:I:VQ3YQ!%d0'!{fA!uW,9QQ9Q!#V1&f0!#n~,dO2S>fO1!wUr!tE%>TQ>TO3eQ>cg04Ol!tC'WO2!',P$WQ1;Q>UQ5>Q>cO1!+Ev-!+@$'GQ>U!'Yh0!+8z<Q>S!x_-3S>g!+@#7!s=$1^Q>g!+EX;H!tb$dO!+A>KQ>P!tI&X!tI%h!tI9h!tI&h!+Ea2p!#m='p!#@%$!#m1<1gQ1YO1S>i!$f-'WQ1Y!$s`$M!%?I-!$J[4!#u@/!$f%$WO4S>j!#sr52?!#s]9!#CS1!$K6-!+E/2J!#;b%=a!#<a,!vtM!#:p'!uv%fYO4!w,&ZO1O!+ENC!sf,!#tC$fZ!sf+[!wm%k!wV&k!+Eh/Q5YQ=UQ!$nT-!+AA<M!'ex0!+A6?!+C^M!u2,!$,F$f\!u2+]!u2%lO2S>mO2S>!+Cx,>!+?v'S>!+Cs3=T!$nU&!sB%!+B[B!tR,!$#1$f[!tR+\!wF%S>q!&9L$>r!+Bu/tQ!tW+!+B?%Q5uQ>qO1S>s!vr-x!sN,!+AwE>q!#MB&!ua$t!#Ac$!sZ5>s!+Aw&>t!+Aw>>rO1O4O3Q5z!tj$!+Ar'L!vR0!#eR,!xX,f!'cr5=U!$rW/!w5'!'cr&=UQ<5O3S>uQ62Q=U!$r:0!u=/!+$,$LQ>u!'$n'!+A:+>v!uM&!s[%!s5$!+A:$!$eB/!#39/!$<9<!#3L,[!#3L'QO6S>!$XY&!$?/:!#3;8@!#3;,S>x!#3>=M!$dt;!$de4!s+1!%]w$!$`t'>y!$a/3>z!$d'%>zO2O3S>{Q6CQ6DQ!+?W$!'_,%:O1S>|!$d4+!so$!sU$}!sL&!+?O'1XQ:i!sD%Q;zO5S>~!$r$/!vI&!$DF,!$C>-!s+&!$+u&6_Q>mO1S?0O2S?!$U9$Q!$CB,Q5:Q!vY1!z#&!$rA-!%]+'O2S?2!$Bo:S?3Q!$ci->{O2S?!#hH%!$rA+~O2Q?4!$ci2>{!$ci@!uz$O4O2S?!#h}%!$ci$!s^$?5!su$!+6?/M!{p'I!{p%?6!{F-Q?0!v;$!'_[4!+5x&>}!+5x'!$N|:!zS8!v\$!,lM$!$`8&?7O4S?8!+3,6:~!'\T6N!'\T3?3O2Q!+2p1MQ!uI0O5S?9Q?1!+0R+!$ekA!$S<-!$R7-!yW5!#7S=!~=%f]!#7S'^!#7S$O1!$3k%Q!$Rf,!$d,2?7!#>'0!yq2N!$cI:Q!+3<'!uh2!+3<,>!+3</p!$2K1!$R-=!#4S,\!#4S'R!%YD4!v]D74!uw8?8!uiJ!#J5'!u@$!#>k+9!%-l0Y!%-g&YO2O3S?:O2S?;!#?4';|Q!%-G7<w!sX%2S?<!#8:$?=!#=e'?>!#=e38Q?;!{;$?>Q!%-B:=8!sz&!sw&!'Z>%;|Q??Q??!%-=5=9O2!t#'5|!t4+6!$x8%=9!%-3+?:O3S?@O3S?AQ<7!sB$]!s<$!%--4?A!#=%$??!%--5!$?Q-!$a8=!xv-]!xv+S!%uh1<|Q!$f='!$e8<Q7S!{t+!$dk+S?B!#3^S^O!$<-:!y_2O!#;7Am!$u33!$uH7mQ!-<v$O1S?C!#;@3?D!s95E!#;S%?E!zM%FQ!%-G:!sd$!%-G8!t:$2O3Q?:O4S?G!#;E/!vUP?<O!%-GH!#;/${O1S?HO!#;4,I!vu9!%-L1?FO2S?J!#;11?!|>$J!#;12?F!#;1@!uf$!#;1$K!#;1-!s^$?K!%-Lh^O2S?LO2S?MO!$oHD\!z6$=2!vb%R!$5z%WO2S?N!tC7LQ<y!$EoJ`!#H7%6!%BH?Q7J!|R'!uF22!$F]&!sl%!#9b6!%-$'!y:%!%,[4!xU2P!#9p5!%,[1<xQ?@!%,[&?=!%,[$!+Cs'!#;g+!#3T$f^O4S?OQ=4fO!&^x'!$lW$1S?PfL!#f'4Q?O!#<A%_O1O3S?!'7l+1Q?QO3S?ReQ?R!#fe8_!vx%3S?!&FK+_Q?SO3S?TeQ?T!#fbNa!ss$fa!%U^,`!#][,?UO3O2S?V!#m>-?VO!$5L~!#fn8!#f3,!#g8:!&ClC!&C1E!+A^/?WO7O8S?!#gKIS?Y!uU&>_Q!#g0$>bQ1^!#fnCS?Z!#fq'kfKp+01V!#fqri2n!+?B$!#`4$n!$1z%?P!+?B+!+7@%OQ?P!#W1,!+?=0?M!#Wv-!+:?:Q!+>m4Q7H!s=$7tO!+;c<!+994Q!|a,!z\%!$Q#/S?[O1S?\Q7mO!+9['?]!#@{+^!#@{2?L!#S`&!sB%5OQ7O!+<]AQ!#6_,!#6b&_O!#lJ-?_O2S?`!uj,S?a!u:/?`f0!um>!u$+VQ8@!wO,P!#8#-!uu&^!uu1bO2S?c!w2-!%z5&f0Q?a!#Xa'=}Q4a!t#/?cO3!t45?L!uJ/dO2S?eO3!#KO'!s-'=}Q1;!sw%!$0I%!sp&O2S?fQ?fQ?cQ?!$;q'!sN,!sT&?fO2!#k22?bQ?dQ>0!#6'5!#4Z'!#CI$f_!#KW'`!#6<$g!#5]'2Q?gO3S?heQ?h!#6<8`p+01aO3S?i!s]+`Q?iO3S?jeQ?j!#6<Nb!ss$fb!#6<,!#c$,S?k!#6<$l!#6</lO!$Db~!$Db>>2Q3YQ91!$DIMS?m!tC&!#kT%4Q>3!$C~0S?n!$8<$l!$D%o!s+$U!s+$nO8O8Q2|Q4a!{Q+2O8Q20!$:7,2!zE+Q?e!{x,!$:I%!+FdA!}b+R!~J6`O2S?o!}/1pQ83!#4wOR!#4w+?U!#>Z$q!sj$S?rO2S?s!#4k%t!}k/1;Q5OQ1?i2o4dat!$-D$oS?uQ7HfQO1!s,'?\Q?`!#7x&u!}K'!sB$!|y/5>!|y$[Q?_!|yB!|4$_f`!|y+a!|y%v!|B+3Q?vO3S?weQ?w!|y9a!|1$O3S?!$HE&1faQ?xO3S?yeQ?y!|yOc!ss$fcO4S?z!||+b!||/{O3S?|O2S?}!}#0}O1S?~!}&\?mQ!{H'm!{H~!#ty$!xI&Q?\O2!#92&O2!{'%!sB%RQ?qO2Q?u!{23!z%$f0Q7NQ8=O1S@0!xl$!zN:S!zN-k!zN$@1Q@0O3S@!#U<&!#k@'!+OF$?t!ta%RQ?pO2f0O!,z:$?Q?a!s3-7KQ7WQ7J!+NC6?M!#iO/!#<z&!#iO&?M!#`]$@3Q62Q?M!#iO0!ua/!+<:$PQ@!#:;+7K!#iO&@!ue7PQ5>Q?bO1Q!+Uq$!sQ&5!+Nf+@4Q@5!+Nf%!%PA4!#\5-!#VX1b!{R+`!#VX-`!#VX'V!&MBL?oO2S@6!#NuE^O2O2S@7!#Mb+?N!#M~%!#O--YO2S@8!#O-8!sx2]!#Ni'!#O@Eb!#O@B7}!#O8=\!#O8>!#X{EQ1QQ?o!#]$%!#U\/S@9!#Oa;R!#m@D!%Pn4!#Y/7!s5$7:!#Xk,@:!#X~2!s$3S@;!#Y6%@;O2O3S@<Q!+Mx-!#Xs-!st$!#Y6+!#ms'>|!#mP&4S@=!#Y1%!uh/!v<&!#lO,!#XA+S@>O2S@?!v2/Q?r!#lS,@@!#XH/@<O2S@A!#XH2IO2Q@A!#XH2@<!#XH@!t}$O4O2S@B!#XH-!s^$@BO3dQ!+MV0R!~t&@6!~t&C!~J,!+MV?|O!+MV$@DQ?rQ!+MVc!~<$O2S@!';S$!}NC_!tJ%F!|O2p!$x`$!}X6ZO!&AA9@7!}CKc!}C:;r!}59]!}52S@G!}8W@E!}83S@H!s,%I!#ot2?I!+MJH@@O!+MJ3RQ!xj-@DO5S@JQ?s!+M?E!uN25wQ!to%!tl,!{u2@2!#nW;!+L}:!tZ2!+L}1?!$k=&?Q?rQ?r!+L}+!s5$!+L}$Q8!#9`,!#hw-!#9`1!#A:$!zO$!#9`-a!#9`'WO6Q!wB/!uT5!uW,!+M5'8B!+Lx-p!#D+'!tV$!tQ3d!tV,!tQ/b!tQ+X!&J{XbO2S@K!|pH`!sL%!|5+8!|c6[!|c<F!|cA>f!#:u@8E!#:u=^!#:ue@K!#:u6!xA<7HfT!#CP,{!#CP$Lf0!+M@@SQ@1Q8BO3S@!$uq&?Q@MQ@MO3Q!+GU$T!sw$|Q?{Q8NfQ!$Su&!+G;/!xl&c!#HT,@NO2Q1^Q@N!+GO@Q?z!#Jy%dO1O3S@!$y#&1f6Q@OO3S@PeQ@P!#Jy8!zE$eO3S@!#di+dQ@QO3S@ReQ@R!#JyNf!ss$ffO4S@S!#Jy'!+52-@TO3O2S@U!#Jv-@U!#Tw]?YQ!#a'+20fP!zt%4!#JzvQ?~fO!+GL,!yJ$@LQ8OO3Q1F!'HK%?|Q1gQ?{O1Q8N!z2$!+GM$U!yu,@N!yu%V!'II/7!'II&@Wf]!+GR0UQ@VQ@WO!+GR7!wG,e!xA$fe!#P|'f!y%%X!xJ+8Q@XO3S@YeQ@Y!y%9!x4$gO3S@Z!s]+fQ@ZO3S@[eQ@[!y%Oh!ss$fh!#Zw,!'i%-@\!x~%]!x~0]!x~]!'g88!+Gy:!$fB%2Q8Y!$f0,8X!+GR+J!&OS0!$evD!+FF[!$e3<!$d^<>L!+FFK!+EqP!${<'S@^!&B&c!+'~?8]Q!+Dr2Q1Q!-7r,2S@_O2S@`O!+E,y22Q1Ff}p!';=&]!+E3r!s+$n!uW+!#hR+d!#^I-!~88@!$Lp&g!~#%a!}H+9Q@aO3S@beQ@b!~#9g!}7$O3S@c!s]+gQ@cO3S@deQ@d!'sn1Q@\O2S@e!'il$@f!'so-@!#7l/g!'soE@fQ@g!'sob@eQ@!+D]&@e!'so4!'sl4!#4DGi!v8$fi!#4D,h!uV/!-,K$@i!#4D/iO!&\|[!{a%!&M|9!$t10!+Uy'!+AQ+D!+AQ+8V!+AI/!$tRI!'uA'J!-ls/@j!$tU4K!sH1kf3Q3I!#5NF!$r0:q!'O4F!$rz'!+>W[!$tI=!$s&89!+>W<>L!$u=X!$cr$fQ!+>L%Q!+>4+4Q!'m3K!t0E49!$d|$@l!'kT/S@m!#80I!sl$>2!'Av$@nQ3gQ!+=b1!&S?eB012Wi2p4__p!#G\$pS@o!{o?1Bf!,}b$Q!-f_$!#~%$Q1BQ4W!&SK%BQ4XQ1!+<i&6!+<i+f9!#6A$!#4^&!&SF$2!-Jj$!#4o$!$&l,!+<2<!&SWI!#9I$!s+$pS@pf0Q2U!'{C&!'5&523Q1F!'ca$BfSO!#9O$!%7;f!'iL%!s+$n!#7q0TO2S@q!+;84@qQ!+9D79!+;85@reQ@rQ!+;3'!#:Z-f!#q}/@s!+8w$@tQ@sQ5{Q@sO1O4Q!+;H'@sQ@tO3O1Q9@Q9AQ!+;$&Q@hO2S@uQ9qQ@uQ!+:&$Q!+9}'@u!u&$u!t+&v!$[_%W!t_&!s^$O2S@w!sM'!#7j+xO3S@yQ!+9g+!s3$Q!+9b$@x!sW$!&LF,S@z!sx'OO2S@{!+9R+9RQ@uQ@v!+97,@{Q@zQ9S!ti%!sl+!+92%TO4O4Q9U!s]$uQ@w!+8f&Q9VQ!ub-O4Q9WQ9Xp+01_f[!v~0!&,h/S@|Q:1f]!#Ir>j!s\$fj!#Ir'k!#>q$!%:K&1f=Q@}O3S@~eSA0Q@~!#>t8kp+01lO3SA!%GO&1fkQA1O3SA2eSA3QA2!#<Z2!y_/@O2SA4!yb&SA5O1SA6!#<5+A!w4%A7!#=@Hnp+01mfnO4SA8O2SA9!v>&m!x%-A:!t:%;O1SA<!t:-;!sE%=!&sJY!#=7%!$5yS@^!#70'@^!+9HU>!#4e&P!%Cs$>!&p&0!%Co028Q1FfCO!s{%!#3\^!+9F5!s+$nQ!yE%!xi%!#Db1!wT%k!zl0A>!#Dq$A?!#Dq-A>!wy/@!#DqEA?QA@!#DqbA>QA!%B^$1QA>!+9b5AA!#Dt4A6QA7QA<Q!yR\@oQ!#8gE8!#`D%Dp+01GfX!#8je!'{>7!x6&!#8Q%|!we&B!#8h0|!#8h+:1O2O1SACO2SAD!sM&!+4A-@|O2SAEQ1OQAB!+4A&AFQ3}!yC4!sY'A>O2SAG!sY$?!+31$AH!#=w$!s<&@!s<&IO2Q9yQAGQAH!s+$IQ8jQAG!+4BB!yF%AA!+4B%!+47/!x@e!z:+!~o3!-vZD@m!#TMN!#ERVt!#Td/!sSA!#Cy$!+/R1!#CyL!};-O!%QC%YO2SAJ!-w<'P!s0%B!/$6$!%&]$Q!&oK,2SAKO2SAL!~z,!$;7,!sW$!+sN$!$C0<!#B~$!#a-'8Q1Ff!#qy%!-}Q$!|QzO3Q1VQ!{O$!++o+!{n&D!++o/Q!++j$@|QAC!++j,p+01_Q7Hf[Q5>Q@|O1!+'x&9~!%cM%`f\!$BK2!&cX/O1SAMQ:2f]O6!%d'+`Q7Hf\Q!s@$!++p&]Q5>QA>O1Q9bO!++TE!#<f+mp+01lfmO4SANO2SAO!tX&l!x4/PO3Q1gQAPO1QA4O4Q!++e6AO!s}%Q:6QAOO1SAQQAPf@!#T'%QA!&{6/SARQ!++X-AO!sS$!#A05AN!#@w%nO1O3SA!$NC+@QASO3SATeSAUQAT!#@w8np+01oO3SA!%6d+nQAVO3SAWeSAXQA!%6dN20!sv$fpO4SAYO!#VV&!%8S-AZ!#@6$[O1SA!-nJ$!#@6$[!sE%]!#izg:fZp+01e!#izy4dQ10QAN!++[$QA:Q:A!#n\%]!#oB&!'Yy&mO!-ah$^QA:f0!#o&'!w[%!w#/A\Q!ut[!#YLA:B!#XxF@kf2Q3I!#X^,@j!-TV-O4SA^!#XQZ!%MOD17O2SA_!%MO+>I!%MO-!%ML]A_!sj_!%O2$!-^P'!#h;'SA`!#Wo_!++c$!#Wa+Aa!su`!%>V%!su,b!su+?W!'+9~1Q!''u3!'qc$O2SAc!#3Z%2f3O3SA!#G]%!/;W$!-ys$Ae!|%$Kf4O!':XcV!#E74!}>+2;O2!~x$p!'KD&bfZ!#i\zZQ11QANO2g04Q^SAf!#9H3O6QAQ!+$$%!sP$!+'s4AR!+%Z$!+'n$A9!#98,9O1QA:fAO4SAg!+'aC!#7+%!+U^-A!#fi-Ai!+'q6AgO2SAjQ!+'l$QA8QAg!+'j>AjQ1QQA!&u&,!+'k0!#<L2o!tb$foO4SAkO2O!++0LQAZ!'tG'QA!&9j-Al!+++-QAk!w$+k!++$JQAkQAh!+,6%!v8%!+'|;QAY!tZ+SAmQAl!#=96Y!#=9$21!#=9$!,W9&1fCQAnO3SAoeQAo!#=672!#qR$O3SA!%vM&1fqQApO3SAqeQAq!#=3&!$d,~!$d,w!#w#E!#e{$:V!#e{$Ar!#IOGArQ!/274!#V|M!$d\'!#Vz&Q>!$Y<-As!#H~$As!%LdH2<f\p+01g!/Akf!#3k-!'~7=!zH$O!'~7U!#CN+!#CS$fq!'q{&2!+s\-AtfD!}5+t!~N02SAu!'~T3AuO!'~T$Q:]!t1,2!t6$frO4SAv!t4&!/Sf-AwfEf!#B+222!#B+%!$2R/2!$d,-AxO2Q1^QAx!$2RAAv!}O&3!}O%!%vD&1fEQAyO3SAzeQAz!}O93p+024O3SA!%vA&1fsQA{O3SA|eQA|!#G\J!v/,5!sy$fu!w:+!#~>-A}fHO4SA~O2SB0!w@$!+P0,SB!%?`$B2!#wT-B!#i=$!#E$m4I!#3+'!#D9D!#AVD!#A%D!#@T-X!#@T~1QAcQAdQAeQ47!yu,@_!yc%@_!%hb$!#@07!#@6p@!#@6$?p!&37&gf_p+01j!'E-&!#3H]!#@;=vO2Q!#@6&!}R-O6!0+M$!'}w%QAvQAw!0;N$QQA!&jA/!#k_=!|=%2fs!#k_&2!,TU$B!%~J&1fFQB3O3SB4eQB4!}&94!|4$O3SB!%~G&1ftQB!s8$6eQB6!}&U6!sy$fv!}&+!+94-B7fIO4SB8!#5A$B7!#5A1B9!||09O!$ji_!#<u2!%XOJ>\Q3YQ!#;d,!%XOH>^Q1QQ9Q!uJ/!{+%!#jp$@!%XPr!s+$n!#tf'!y#$Q1!#U{$QA!'>T-!%p\'!#F8%2!#^t-B!#E7,!sK$CQ1Df8!#CY2B0f0!#D:'Rf4!sp,YO2SB;!#:@$!sb$7!#D=?!yA+!z<$3ftO4QB:fGO4O2QB;!#DN$!t}$B!#3P$[QB8!#U>+f2!#7s+!tH$<!%M;$[QA~QB<!+/76!t8&!v?&!$L`/28p+027!zx$Q>iO5SB=!t-&6!t-&>p+01lO6SB?!$LfR26O2SB@O2SBA!$LiD24O2SBBO2SBC!$L,1!#XE&!$Ly4oO2SBD!$L|8!t,2!|p$EO!$a;J28O2O2SBFO!%1XC!s`%!#4V7!vy&!#4#1!s<$8!xY$!#4l$8!%U@%BGO!%2J=!0=D$SBH!$NDaB@!xJ&IO2SBJ!$NJ/SBK!$NM:f:!$bA;!'5v-m!$b8<!s%5!sD'!'6?GBL!s95M!$bU%BMO2O3SBNQ!'6:7!sa$!$bR%!'622mQ!'5U/BO!'5U%B!/[1$BPO2SBQ!$bn%!v=/!&Q71:!$bK,BRQ!$bK-BNO2SB!#d{%!$bK'@?O2QBS!$bK2BN!$bK@!tZ$O!|<$T!sx&nQ6p!s^%BT!'4c2!u$/!$bS%?!'4c+BPO3O3SBU!uA;O2SBVQBV!sw&BR!'4cf2!s}$WO2SBX!~xF5!{^%Y!~u6n!~u720O2SBZ!~u9BC!~`K9!tE%[!~``!#6`$!~`3!s<$9O3O4SB\!~c&9!#@Q$]O2SB^!~f@!'c4%!$ci+B_!$aA2!~fHW!$ci3B!-5C%!yG'!y-2;!$aw:!'5s<!ti26YQ!t2%SBa!t5+f0!t4BXQBUQ<cQ<rQ@>!'5n%BPQ!'5c&Q!'5^$B?QBR!''TT!&c\k2=O2SBbO!$`vE2!%Oa$!y]1p!#;K&c!{966O!+,'G2:!zs%d!{KK?O!$j}8!s]8!{H8>!uq$!{H3!s<$?!#;&,?!#;&$!{?@9O!$bBdBb!$bB@!#7\1A!%LH,!&^s:2!$57%2=!#<#%e!x1$!w5$Q1!&ah@2?!vB-!#BA$!&ah$!'5oF23!&a\2!s8,!&a\3BfQB!&a\'!s3$!u|%!s$%!|V$!'+_K!s-&jp+01o!'57~!'5782<O2SBg!|X9Bd!|F63O2SBh!|F65!|FJ!#8;%i!|FK>!|Fd=!u_$!|F3!s<$>!|F->!|FF8!|Fgg!|FP@!|FG8!|F&<!|F&jp!#p@%29!|FD>!vB-!|F%k!&k0&25!|IF2!|I42!|I=kQBj!|I+kQBj!|I]QBA!'6&~!'6&/2;O2SBlO2SBm!|98i!|96!{N$n!|9,Bc!|/H!#L~%o!|/K=!|/d<!uX$!|/3!s<$=!|/-=!|/F7!|/gl!|/P?!|/G7!|/&;!|/&pp+029!w5$!|/D=!vB-!|/%q!|/+4QBm!|0D1!|041!|0=qQBp!|0+qQBp!|0UQBG!'6i~!{w$:O2SBrO2SBs!{w8o!{w61O2SBt!{w-h!{wH!yj$SBu!{wK<!{wd!#?X%!{w2!s<$<!{w-<!#VL&v!{z@6!{zgr!{zP>!{zG6!{z&!/q@%Bwp!#M]+!{zC<!vE-!{z%x!{z+3QBsQBv!{{B0!{{40!{{=xQBw!{{+xQBw!{{MQBF!'7\y29O2SByO2SBz!{j8u!z1,BZ!{]-!+,#G!yM%SB{!{]K;!sV%|!{``!#>r%!{`2!#M`%!{`,;!{`'}!{`@5!{`gy!{`P=!{`G!%37%29!{`&~p!#ay+!{`C;!vE-!{`$C0!{`+2QBzQB}QB|!'8U?o!',i3o!{a<C0QB~!{a'!s3$!{aEQ53!'8Up28O2SC1O2SC!#JH8{!{P-D!{P-t!{P9BY!{;K!#Sl$C3!{;`!#=~%!{;2!s<$:!{;-:!{;&C4!{;@4!{;fC1!{;P<!{;G!#p9&!&%Z$SC5p!#u~'!{;D:!vE-!{;%6!{;+1QC2QC4QC3Q53!{<>n!{<4n!{<=6QC5!{<+6QC5!{<=p+01m!'9\8!#]q,!vQ3;!vQG3!vQ&7!vQ&!~a$!$'U$!vQD!vL%!sd%!vQ%8!vQ+0QBXQB^QB[Q53!v$'!vT9m!vT4m!vT=8QC7!vT+8QC7!vT5f:!'9U+BR!uq=2QB>p!#tb'!ud5B=O9SC!';x&oQBAQBGQBF!uG&mf:!uG:lf:O3SC:!uJ0!s;&;!s;$JQ1Df:O2SC<!uW2B=QB>f:O5SC=Q1[!s6%O2SC!s'$?O2SC@O2SCAO2Q!'9N5!t}>!s<%!'9L=BA!'9L+BBQ4uQBHQBJ!'9L%BE!'9L'QBG!'9J+!t/,!'9JA!'&W%!tU$!$%:%!s3%!s8%!''Y'B!%RG%!s1$QBA!s@-!'9d+BGQB!'9d+QBF!s@,FQBFO3eQ!'&7&p!$Q?&!t?'!v$$mO3eQ=rQ=sQ=tQ=uQ=vQ=wQ=xQ!'6-'BB!s{,B!#4g%=zQC9!#r>$eQ!'5g'B!'6X+BH!#6'-Q=|!sV'!sX%!%p{0BI!#9V$!xQ$Q!'5ALQB\!}m,!$#E'CBQB]!$:;&C!,9i2CC!$'x-CCO!%oc~!%oc>!->X+wO3!'5R/@l!$RQ,!'5DX!$&r$f0QAJ!$+D+!$?}&p+02B!'5,xB!17u/Q>5!xe0>6Q!'4L'BE!yB,E!s[&>8!yl->9Q>:Q>;Q><Q>=Q>>Q>?Q>@Q>AQ>BQ>DQ!'0>+C:QCAf<!s1$;QC@f;!s1$<QC?fB!s1$=QC>!'0>+:!$+]9B=O2QB!#a@$C<f2fBO4f!%@?%!s$5!$'q5B=!#6J$1lQBR!'0>-B?QBRO3e!'0/&i2q4OBT!wG%qi2r3OUT!s3$!0cU$?!s?'s3L!sZ&s!s+%i2t4OUT!&gQ$t!s+4Yi2u3WM!0k{$ui2v3MU!s3%vi2w3dS!xD%wi2x9diet_hul!'1$$xi2y3dHd!s3$yi2z3dH!s@%zi2{3dHa!s3${i2|2M!$2/$|!tG-?Q@0g04SCSCD!,pK%6!$q}%kOBi2}4sfE!u+%}!s<%i2~3SOK!s3$~!v7+302!&+A$30Q>ng04U4SCEQ>lf1!$N~$!vn$>wQ?3!vn/313RV0pB0131i322RD!s2$!#HJ$2n21!%uk$10121!'/Y&212]i333SR!t?%!%0n$!-Yg$!'4e;1!'4e'0!$<|%m!s+$!'4_Gn0112Q01!,#;$f0!$6_%!sJ%Q!uC,44OBT!tc%!$JR$s!s+-!xc0i352m!uB$!0k2%u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$!x+&Q!-zk%Q8BO3!%pG,83QCD!,v'$!x8/!s-$!x0&!s+$~i362!/IX$36Q5nQCEQ5!wt167Q6e!wt072RV!wg$7!wmIfafHO6fbfI!tn&!v//_!-{H+bfaf`f_f^fZO6SCFQ!0,s$]!#>->!#4_,!0O1$SCG!/tq1Q=zQ1kf`fdfbfa!#AY3feO9SCHO1O!0-H2Q=|Q!s?%O2!#5p3!s>'!/uT,Q>8!s>&!/uW+\!/uW24?O2SC!1GK%fcO2SCJf[!/uOIY!%Y}-e!vX&CF!#DM6CHQ1tf]QCGf\QCIQCJf[fYO=O3ei383XNo!xc$8i393XNi!s3$9i3:3XA!w_$3:i3;3XS!zi$3;i3<3R31!x_$<i3=4Bwin!s4$=!xm'0!xm6012?i3>4W!+Z]%3>!sT+1!sT;?4Whas!sT$?!sTE@2XO!sR$@!sR?2!sR$A5E!0N?&3Ai3B4E!0OJ%3Bi3C4Rf!uI&Ci3D2Rb!s2$Di3E2Rh!s2$E!tC$`i3F3OBT!s9$Fi3G3Lo!sR%Gp!#3x,i3H2Ho!s>$H!s8$u!s+$vi3I4G!v['I!s:$|!s+$r!vgEJ2HS!s^$!,Lk$Yi3K2me!s8$!,Lw$!s2$2!t|$2!0#P$M!s+$Li3L3!uU'Li3M4bit!w&%Mi3N4hold!s4$N!sU$ci3O3out!s9$Oi3P2!uX&Pi3Q2fr!s2$Qo").
Qed.

Local Ltac ffreg2 :=
  first [ ffreg
        | f_equal; rewrite ?ffrom_add, ?ffrom_succ; unfold ffrom; cbn [faddr Z.of_nat Pos.to_nat Pos.iter_op Nat.add]; lia
        | try match goal with H : win_addr _ _ = il_Aw _ |- _ => rewrite H end; unfold ffrom; cbn [faddr]; ffreg ].

(* [comment removed for export] *)
Lemma ff_w3l : forall k fr ob out len hold bits fin obF outF (x7 x21 x25 x27 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono psegs me m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> len <= 3 * Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr len ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt psegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) 0x1fda0 (wz (ffrom X fr)) x7 x21 x25 (wz len) x27 m).
Proof.
  intros k. induction k as [|k IH]; intros fr ob out len hold bits fin obF outF x7 x21 x25 x27 me m HS [OUT MI] Gwin MUf WMf Ho Hol H3 Hk Lob OBT SR Rh Rb Rfin EobF EoutF; [lia|].
  pose proof HS as (XO & Whas & Wlen & Bwin & R31). ix_open XO. unfold FFL, ff_sp. cbn [f_hold f_in f_out f_bits].
  pose proof (ffrom_range X s out fr len HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold ffW in MUf.
  (* [comment removed for export] *)
  cp_load HS OUT Gwin MUf WMf OBT SR fr ob out len (ffrom X fr) RV.
  set (v0 := fval (is_window s) ob fr) in *.
  cp_store OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out fr len SR ltac:(lia)) as SR1.
  (* [comment removed for export] *)
  cp_load HS OUT Gwin MUf WMf OBT1 SR1 (from_succ fr) (arr_set ob out v0) (out + 1) (len - 1) (ffrom X fr + 1) RV0.
  set (v1 := fval (is_window s) (arr_set ob out v0) (from_succ fr)) in *.
  cp_store OUT LOB (arr_set ob out v0) (out + 1) v1 RV0.
  pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
  pose proof (srcn_succ s (out + 1) (from_succ fr) (len - 1) SR1 ltac:(lia)) as SR2.
  (* [comment removed for export] *)
  cp_load HS OUT Gwin MUf WMf OBT2 SR2 (from_succ (from_succ fr)) (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) (len - 1 - 1) (ffrom X fr + 2) RV1.
  set (v2 := fval (is_window s) (arr_set (arr_set ob out v0) (out + 1) v1) (from_succ (from_succ fr))) in *.
  do 3 zs.
  cp_store OUT LOB (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2 RV1.
  pose proof (obt_step _ _ v2 OBT2 ltac:(rewrite !arr_len_set; lia) RV1) as OBT3.
  pose proof (srcn_succ s (out + 1 + 1) (from_succ (from_succ fr)) (len - 1 - 1) SR2 ltac:(lia)) as SR3.
  replace (len - 1 - 1 - 1) with (len - 3) in SR3 by lia.
  set (ob3 := arr_set (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2) in *.
  assert (EobF3 : obF = cblit (is_window s) (from_succ (from_succ (from_succ fr))) ob3 (out + 1 + 1 + 1) (Z.to_nat (len - 3))).
  { subst obF ob3 v0 v1 v2. replace (Z.to_nat len) with (S (S (S (Z.to_nat (len - 3))))) by lia. reflexivity. }
  assert (Lob3 : arr_len ob3 = Z.of_nat (length (ix_rest0 X))) by (subst ob3; rewrite !arr_len_set; exact Lob).
  clearbody ob3. clear OBT OBT1 OBT2 SR SR1 SR2 EobF RV RV0.
  do 3 zs. br_cases K.
  - (* [comment removed for export] *)
    eapply evt_eq; [| eapply (IH (from_succ (from_succ (from_succ fr))) ob3 (out + 1 + 1 + 1) (len - 3));
      first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF3 | exact OBT3 | exact SR3 | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
  - (* [comment removed for export] *)
    zs. br_cases K0.
    + (* [comment removed for export] *)
      assert (E3 : len = 3) by lia.
      do 2 zs. apply evt_done; unfold w3_post; do 7 eexists.
      split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2|].
      split; [exact MUf|]. split; [exact WMf|]. split; [assumption|].
      rewrite EobF3, EoutF, E3. change (Z.to_nat (3 - 3)) with 0%nat. cbn [cblit].
      replace (out + 3) with (out + 1 + 1 + 1) by lia.
      split; [split; [exact OUT| assumption]| exact OBT3].
    + eapply evt_eq; [| eapply (ff_w3t (from_succ (from_succ (from_succ fr))) ob3 (out + 1 + 1 + 1) (len - 3));
        first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF3 | exact OBT3 | exact SR3 | lia] ].
      eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
Qed.

(* [comment removed for export] *)
Lemma ff_w3s : forall fr ob out len hold bits fin obF outF (x7 x21 x25 x27 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono psegs me m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 0 <= len <= 2 -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr len ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt psegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) 0x1fe04 (wz (ffrom X fr)) x7 x21 x25 (wz len) x27 m).
Proof.
  intros fr ob out len hold bits fin obF outF x7 x21 x25 x27 me m HS [OUT MI] Gwin MUf WMf Ho Hol Hlen Lob OBT SR Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31). ix_open XO. unfold FFL, ff_sp. cbn [f_hold f_in f_out f_bits].
  pose proof (ffrom_range X s out fr len HS SR ltac:(lia) ltac:(lia)) as RFR.
  unfold ffW in MUf.
  do 3 zs. br_cases K.
  - (* [comment removed for export] *)
    eapply evt_eq; [| eapply (ff_w3t fr ob out len); first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF | exact OBT | exact SR | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
  - (* [comment removed for export] *)
    assert (E0 : len = 0) by lia.
    do 2 zs. apply evt_done; unfold w3_post; do 7 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2|].
    split; [exact MUf|]. split; [exact WMf|]. split; [assumption|].
    rewrite EobF, EoutF, E0. change (Z.to_nat 0) with 0%nat. cbn [cblit]. rewrite Z.add_0_r.
    split; [split; [exact OUT| assumption]| exact OBT].
Qed.

(* [comment removed for export] *)
Lemma ff_w3 : forall fr ob out len hold bits fin obF outF (x7 x21 x25 x27 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono psegs me m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 0 <= len -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr len ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt psegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) PC_FF_W3 (wz (ffrom X fr)) x7 x21 x25 (wz len) x27 m).
Proof.
  intros fr ob out len hold bits fin obF outF x7 x21 x25 x27 me m HS [OUT MI] Gwin MUf WMf Ho Hol Hlen Lob OBT SR Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31). ix_open XO. unfold FFL, ff_sp, PC_FF_W3. cbn [f_hold f_in f_out f_bits].
  pose proof (ffrom_range X s out fr len HS SR ltac:(lia) ltac:(lia)) as RFR.
  unfold ffW in MUf.
  do 2 zs. br_cases K.
  - (* [comment removed for export] *)
    eapply evt_eq; [| eapply (ff_w3s fr ob out len); first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF | exact OBT | exact SR | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
  - eapply evt_eq; [| eapply (ff_w3l (Z.to_nat len) fr ob out len); first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF | exact OBT | exact SR | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition opc_post (pc' : Z) (hold bits fin : Z) (frF : fromptr) (obF : arr) (outF : Z) (x7 x26 x27 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x21 m',
    ms' = FFL X s c r (mkF fin outF hold bits 0 0 0 (FOut 0) obF) pc' (wz (ffrom X frF)) x7 x21 (wz 0) x26 x27 m'
    /\ munch (ffW X) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ CPM X c obF outF m' /\ OBT obF outF.

Local Ltac opc_tac IH :=
  let RV := fresh "RV" in let K := fresh "K" in
  intros fr ob out cnt hold bits fin frF obF outF x7 x21 x26 x27 me m HS HM Gwin MUf WMf Ho Hol Hc Hk Lob OBT SR Rh Rb Rfin EfrF EobF EoutF;
  let OUT := fresh "OUT" in let MI := fresh "MI" in destruct HM as [OUT MI];
  pose proof HS as (XO & Whas & Wlen & Bwin & R31); ix_open XO; unfold FFL, ff_sp; cbn [f_hold f_in f_out f_bits];
  pose proof (ffrom_range X s out fr cnt HS SR ltac:(lia) ltac:(lia)) as RFR;
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB; apply (f_equal Z.of_nat) in LOB;
  unfold ffW in MUf;
  cp_load HS OUT Gwin MUf WMf OBT SR fr ob out cnt (ffrom X fr) RV;
  set (v0 := fval (is_window s) ob fr) in *;
  do 2 zs;
  cp_store OUT LOB ob out v0 RV;
  pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1;
  pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1;
  assert (Lob1 : arr_len (arr_set ob out v0) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob);
  assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out v0) (out + 1) (Z.to_nat (cnt - 1)))
    by (subst obF v0; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity);
  assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
    by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity);
  do 2 zs; br_cases K;
  [ (* [comment removed for export] *)
    eapply evt_eq; [| eapply (IH (from_succ fr) (arr_set ob out v0) (out + 1) (cnt - 1));
      first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | lia] ];
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2
  | (* [comment removed for export] *)
    assert (E1 : cnt = 1) by lia;
    apply evt_done; unfold opc_post; do 2 eexists;
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits];
            first [ffreg2 | rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; ffreg2 ] |];
    split; [exact MUf|]; split; [exact WMf|]; split; [assumption|];
    rewrite EobF1, EoutF, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [cblit];
    split; [split; [exact OUT| assumption]| exact OBT1] ].

Lemma ff_opc1 : forall k fr ob out cnt hold bits fin frF obF outF (x7 x21 x26 x27 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono psegs me m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt psegs (opc_post 0x1fd54 hold bits fin frF obF outF x7 x26 x27 me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) 0x1fd3c (wz (ffrom X fr)) x7 x21 (wz cnt) x26 x27 m).
Proof. ltac2:(KReplay.run1z (kr_t_Zg_inffast_copy ()) [] "#/Xvp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g01d;S10g04V\Q10g0000S11g001XS12g0035S13Q!s%01Q12Q13g003SS14g0046S15g004TS16Q!s%1g0059S17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>Q!s%-g005^S1?Q14Q15Q!s\%@O1S1AO1pB1!ty$BQ1Bg006@p,1Xp,1sO2S1Cg007kS1D!s;&cf?f>f1O5S1Eg00Fff3g00>XS1Fp,1XO1!s_$3S1Gg00HIS1Hg00IiS1I!sE%f4f3O3S1Jg00KTS1Kg00;OS1Lf5f4O3S1Mg00M4S1Ng00MPS1OfBO2S1PQ!s8%nS1QfCfBO2g00NKS1Rg00NkS1SQ1Ag00AnS1T!t9%O2S1UO1S1VO2S1W!sg%P?S1XQ17O1fCO2S1YQ1NfDQ1RfHO1!s{$OeS1Z!wZ%P]S1[Q13fGO2Q1VO3S1\g00R>S1]fHfGO2S1^g00SiS1_p,1sfHfJfGO4S1`g009VS1aQ1NQ1O!sR%bg00UUS1cfGg00V1S1dQ1X!xJ$!xB&e!s6$!x4$fO2S1gO2O2S1hQ1aQ1bQ1cfGQ1dQ!sN&!xa$iO2S1j!sN%k!sN'NfGQ!u1$g00VN!v-,l!sN%mQ1ZQ11fGg04W=S1nfNg00[HS1ofKO1O2O3S1p!sK$2!tz$X:S1qg00Y_S1r!xQ$1fOfNfMQ1ofLO1O5O3S1s!sX$3fGQ1QfNfM!sn%tg00[hS1uQ1Lg04XcS1v!um'6g00cnS1w!s4$!s+8!s%2!vG&x!s,%yO1S1zO1S1{O1S1|!s<%}!s,%~!s,$20O1!s$%S21fMfLfKfJfIfHfGfEfDfCO;g00_7S22!{_'p,1cp,1rg00`bS23fKfOfMfLQ1O!s%%g00bFS24Q1OO1fPO9!uF+!t{16Q!tZ%!s$/S25g00dSS26Q1=g00e9S27p,1XfQO2O2fGfFQ!sB$fNO2S28!tt$BO=O3!}`%!s+~!s+-i201mpB1120i212me!s2$1i223x27!s3$2i233x26!s3$3i243x21!s3$4i252x!sL%5i264outF!s4$6i273ob!s3%7i283fr!s3%8i293fin!s3$9i2:4bits!s4$:i2;4hold!s4$;i2<3cnt!s3$<i2=3ou!s3%=i2>2ob!s2$>i2?2fr!s2$?S29i2@1kpB012@!#6u'!#727!#66-Q1B!s%$CQ1EQ1GQ1JQ1MQ1PQ1WQ!#3A+g01P]S2:O1O2Q1\Q1^Q1`Q1hQ1kQ1mQ1pQ1sQ1tg04ZVS2;Q1NfNQ1RQ!sX'!s5$OO2S2<g03GOS2=!tb'NQ13f0i2A1x!u2$A!s9%!~7$3H4S2>Q1Nf1f0O2O1i2B1y!sM$B!sS%S2?fNfNg01GbS2@Q13fNO2!tI'!t%$!s|'OO1g03J?S2AQ10!v4-R!s%$!sP-!s1-0Q!s{$Q1Rf0O1O2!tD'BQ2:Q1O!sD'!uQ$CO<O<f9O4Q2<g01BbS2DQ1UO1S2E!#5z$Q1VO2S2Fg01CGS2GQ1eQ1iO2S2HQ1c!sG$eO2S2I!sU'iO2!s?'jO2!z{/S2J!sK'!sY$Kg01CoS2Lg01DKS2M!t&%f1O3pB0!{T$C2Ha!u6$CS2NQ2KQ2L!si'!t'/!sF$OQ!tl&fO2S2PQ!ta,f!ta,g!ta3Q!s|&!tL&f!tL,!tF'R!tF1g!tF3Sp-0!xi$1QhS2Tg01KlS2UO1g01RHS2VQ!s3'hS2W!sP%SdS2XQ13f1O2S2Yf1g01SFS2ZQ13O1O4g01TBS2[!s5$g01T`S2\g01UDS2]!s;'UoS2^g01VNS2_Q2_g01VnS2`g01X2S2aQ!sQ&Q2^Q!sG$Q!sB%VS2b!tU%ZkS2c!x|$!#;3%2S2dg01]8S2eg01YAS2f!yD,g!tg$ZKS2hO7g00l3S2iQ2_O1Q2\!t<7Q!tS9Q!tN$Q!t%&X!tI+jQ2eQ2dO4Q2hO7Q!t&&g01^BS2k!sp7f3O6O8O8g01_J!sG,`O2S2lg01_lf0f2Q2@g00lUS2mg00n`S2nO2Q1ZQ2mg01`^f0f2O2Q2nO3dg01aJ!ui%f1O3O4S2oi2D4__ffpB212Di2E8__varmap!s8$Ei2F5__wit!s5$Fi2G4__x1!yW$Gi2H4__p!s4%H!yB%Q1Nf0!vs$!yl$!#A1%!uz$pf!#9G212G!s+$Hf0Q1uQ1LQ1vQ21fTfSfRfQfPfOfN!#</$O;Q!#;v4Q23fRfVfTfS!#;q'Q!#;l&WO9Q25!#:x$Q!#;7%XO2O2fNfM!#;7%UO2!t,$IO=O3fUf6fAO4i2I7__arith!ul$Ii2J7__sat28!s7$Ji2K!s7&9!s7$Ki2L!s7%30!s7$Li2M!s7&1!s7$Mi2N4cstr!s4$Ni2O2H!sQ%O!}I+!s+~!s+-12!s+%!w|%!#6A$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?Q10Q29!#;6v>S2qfIO1!#;:AQ1ag00:1S2rQ1LfBg00=4Q!#JJ&O1S2sg00@@S2tQ!#I-&g00CZS2up,1cfPO2fOO3O4g00EFS2v!sm$O2!z^0N!#C]/FfEfD!z^<LfP!#F6$!z^3Q!z^6R!z^$HfG!z^&OO2!t,$C!z^$@Q!uL%DQ2sQ!u7-Q!u2&RO2fQO3O4Q!u,%EO2S2wfE!v~$ag00ffS2x!sZ&!s7$hQS2yQ1ZQ1?g00hjS2z!v-$jFS2{!#HE$Q2iQ2zO1O3O1S2|!#3b&0m5!tK'n!#DW&S2}Q1aQ!sK%13!#J/$Q!#I6&O2S2~!#F6,!s%8<!wk$30!s,%!#FH0!t4'32Q1a!t$$!#L[&0O2S33Q1cf0Q2~O2O2!sB+g00o@!tU/f1O3S34!#;~$34Q1XQ30O1S35O2!#;F&i2P1ipB112PS36Q1cQ1V!#Lu,yO1S37O2S38O2S39O2S3:O2S3;O2S3<!yA0!#4w-M!yI%!yA<QfUfSfR!yA5V!yA6W!yA$MfL!yA&TO2!t,$H!yA$0Q!xW+3<!w[$}Q3;!th0WfVfU!#6i'!tn$!th<UfYfWfV!th5Z!th6[!th$QfP!th&XO2S3=!#7q$!tk'!t\%aQ32Q3:!te0[fZfYfX!tm&!tk$!te<Yf]f[fZ!te5^!te6_!te$UfT!te&\O2!t,$P!tb&!tY&aQ36Q39!tb0_f^f]f\!tj&!th$!tb<]faf_f^!tb5b!tb6c!tb$YfX!tb&`O2!t,$T!tb'6Q39g010a!sU$=!{?'g012MS3>!#4o&146S3?g014SS3@Q1=g015=p!#T5&3A!{M$!|b$B!|,/!}CA!s%2!#Pt-!#Rt$3CO1S3D!s2%E!#Q#'3FO1!s$5S3GQ!u$'O2S3H!tS&3Ag016f!#7K-3I!tq&cQ1QQ3I!tw4xO1S3J!s~'KO1S3LO2!}Y-zO1S3MO2S3N!#AF$13g018I!ss'9O1S3OO2S3PQ1OO3S3QO2S3RO2O2O2g018i!w8$>!tW,Og01:U!tu0S!#@t%QQ3S!tr1!vD%6Q3K!u}22!uz-!t7$<9!t7$?!t71=b!t70T!#5$,Q1l!tE,T!s4%!sz/!s|$?!sc$f@!s|-Q2sO2S3U!sa&2s!#Ln$3V!w\0W!se$@o!{A'fhfjfgfZfOQ!#PX$gQ1RQ2qfl!th%X!tZ$fgQ1QQ1RflO1!#Fu+O2S3YQ!#Pk2pB!#Pf&2?fgfg!#Nt$fgO2Q3X!#O`0Q1Qf0!#Gm,3Z!sA%S3[!t;&O1S3\O1Q!#PTM2B!u5&Q3\!s^'!sa'2q!sa&3[g04[=S3]fl!uN'!#Q2'l!uS$<O<O<fRO4S3^Q3YQ2DfmO1!wj'Rfm!u%%_Q2EQ2F!#O$%!zR%`!#O$+3MO!#O$&3N!#O$13a!#O$/3M!#O$33b!#O$/!sh0!sF$cQ2HQ2JQ2NQ2Og01DoQ3IQ!{`%d!s\'I!yf&O!s?$!s1'PO2S3e!t_1f!u='7O2S3g!u=-7!u=,8!u=3h!u=17!u=5i!u=18!u=3jQ2PQ2QQ2RQ2S!wo$TQ2UO1Q!#Q9%Q2YQ!#Pa%!#NnX!#N^$!#P?$!uR$k!#Ni%S3l!#Nl&!siBgQ2eQ!s^-mO8Q2lQ2o!#Mr$!#Mf$!#M]$!um$G!{z'!#M:%0O2S3n!uy%f!yQ$o!#M?-f0ftf`O2!#KY&Q!#J~%!s7%Qi2R!s7&3!s7$Ri2S!s7&4!s7$Si2T!s7&5!s7$Ti2U!s7&6!s7$Ui2V!s7&7!s7$Vi2W!s7&!#Lg$Wi2X!s7&!#Lg$Xi2Y!s7%4!#L<$Yi2Z5cstr!s5%Z!#L]&[3Hk!s9%[Q!|=0!|-+3`Q3aQ3bQ!zr1Q3dQ3fQ3gQ3hQ3iQ!xy5!}p&!y#3W!s<$XQ13f2O2S3pf1!s5&3O2S3qO4S3r!yK_g01[NS3sQ13Q3kQ2dO3S3t!y^-w!#4e'u!y'+v!yc+3v!y6Ci2\4__x!#Na$\i2]4__x!#Ni$]!uo,1NQ1Qf0!yH%w!ub%x!s<&1!s5%yf3!|_0!#S{$\!s+$]f0Q1VftfufaO!y@%I!yh%!y]%!yR%!yG%!y<%!y1%!x~%!xs%!xh%!x_/!xX%O9!#9s,!#A#$jO2S3z!#:^+z!#8F$!#;Y0bFS3{!#LL3!sa$|fi!#9~%h!#9~%m!#8S$}!#9~$h!#9~%m!#9~2~!#9~@hfh!#9~%hO2Q3}!sH/!#9c$!t6%40!#9cVmO1Q40!#9c=Q3]fm!u-'!#9^'m!#9^,SO4Q3~Q2Dfn!#9[-nO1O2!|P_!#ZT&!s%0g01KLS41Q2Ug01LXS42g01MDS4!sD&OUS44!u:&!s%&:!v>%5O1S46O2S47Q!sT$Q!sO%45O2S48!s4&2:O2S49O3O3S4:g01Q<S4;O2!}}'O3S4<!~&3!s+/!#b+$f6!~1&!t?$=O4S4>f2!~Z04O2S4?f6!sY'O4O4f1!sm23!sY0!tx$@!sY1O4S4A!#34Ag01\TS4B!#9uU!#c0&3CO1S4CO2S4DQ2eg01]_S4E!sJ,3DO2S4F!#b?%3BO2S4G!#UI$hO7S4HQ!tNX!st%GO2S4IQ2eQ4D!sx+J!sxX4F!#5_,!#G9'!#JT$4KO1S4LO2S4M!t5+NQ!#d598O6S4OO7O7O7S4PQ!#em_jQ2eQ!#75+4Q!su`!#8J'3uO3S4R!#fb/S4S!t'C3m!sH+!w&:3m!tPBk!tB0O7S4TO8!s$%!#9S@!#9K$!#9C$i2^4__x!#a6$^i2_4__x!#a>$_i2`4__x!#aF$`!s+$HS4U!#3=7!#Ki$f3Q3?f4!z[$O2S4V!#ON&Gf3O2S4W!sM&4!|w%Xf6!#K|$S4Y!#AE-!sR$Z!#:g%2f4O2!s9%[!#AX%!s3$\!#M+'!~G%]Q4X!#ET0!s+2!#;C1!s+$^!s+$_!s+$`!#h^$S4^f0Q3RQ3IQ3A!#:>'fuQ1VfvfAfafbfcO;!#;vq4Q1ZQ10Q1SQ1A!#`p/3|fiO3O2Q1UO3g01dZS4_!#9A&R!sW6!#;{%kO2fjO!vJ$`Q1Uf0O6!#`'&RQ4`O1Q1VO3g02G3p!#Ws,flfkfmfjf_f^g02HfS4a!#=Y&mO2S4bO1S4cf]fI!#Xc$!#='%j!#='%o!~G%d!#='$j!#='%o!#='14e!#='@jfj!#='%jO2Q4d!#='4!t6&fO!#='UoO1Q4f!#='Ao!u-'!#=''o!#=',UO4S4gQ4eQ2Dfp!#=--pO1O2S4h!#Oc&D!wi=oO2fn!wi%iO1S4j!sl+Q4i!sm%k!#GDY4UQ!{/:xQ1VfyfDfdfeff!{/ai2a5cstr!#oP$a!{>5fSfRQ!vF0!v7+4jQ!uT\1!#OmV!#O5,3l!#5{BS4lQ13Q3nQ2p!#3I-S4mf0fxfd!#NM&!s+$!~`Y!vN6!z'$>!#a`%4b!#`?$ZQ1>Q4cQ4cO3eODQ1a!#k~$Q2VQ1AO1S4nO1S4og02JAS4pQ1Lf^Q4c!#B{'4g02KFS4qQ4nQ41!zL$6Q1@g02KhS4r!#j@+lfmO3S4s!#Bn$!t'%tO3O2O!#k:+Q!sE$1cQ4sQ!#jY$!#\Y%ZQ4oQ!tM%_Q!#3<+nO2O1!tZ,Q!tU4Q!tP/mfnO3S4uO2Q!tH6u!tH&u!tH&!#f&/kfjfifhfgfffefcfbfaO;g01eUS4vg01g3S4w!#e\0o!sk$!s9%1Q!#bo$O7S4x!#bS06Q!#cq$!#`Z+O2S4yg01hQS4zp!#eb&j:S4{!~B'!x2%x!#Oq&4|!t6'XQ3JO1S4}O2S4~fe!s>%g01kc!#a1'Q!#q;&O2S50O2S51!sM+mJS52!sP+g01o0!sR'O2S53!t6&3IO2S54!#h-%k!u^+3SO2S55!ul-Tfi!u~12sfm!v82Tg020Zg022?!#in-O3S56!tH'7!sh/g023cQ!sC,8!tW&j!s}+!u;025G!u;/9!tI-!#e74!s%44KO1S5:!wj0!wr/5;!ti272!ti-<fd!v{'28V!s?&S5=!s;+:<!s;+>!so,1QQ50g02;bQ3?g02=BS5?!#v9%!#;3+1O2!#;A/5@!v#&lO2fcfb!sv'eO2S5A!tA+>j!xn,B!s<+@R!s<,C!ve'?!s:,DOOg02B:S5E!zE025O2S5Fg02CbS!w0$!sB$iQ1>O1S5Hf`g02EKS5IQ1LO1O7O3f0!~00a!~0-p!~0PofpO3!~,9!sL-pfqO3S5J!~?%5J!~?&g01e7S5KQ1>g02MLS5!#uL%!tZ'rO2S5MO2S5Ng02O3S5OQ15Q4LO1S5Pg02O[S5QQ5PQ1Og02P>S5R!s4%O!sT$!{s$TO2Q1>Q1Zg02Q1S5UQ1?!v9&VQ1>O2S5Wg02QQS5XQ!s9$Q1?Q4nQ5V!v=&df0!v/1!t~$R1S5YQ1!#qM$2R\S5Z!s1%SES5[!#7$$ScS5\f0O1O4O3S5]O2S5^Q5Hi2b2bsn10112A00021112b00Q4yO4Q!tV+!t9$!v1&3@Q1@!wH6rfsO3S5_O2S5`O2S5a!~;$4yO4S5bO3i2c1bpB012cS5cQ!w4$!{M,5MQ5T!sW$!sB&3Q5MQ13Q1ZQ5WQ!v0<!{M&0O2S5d!v;-!uT$!uN<!t]$d1z!t]$dQ5K!zA$!yw@qfrO3O2S5e!yz$S5fO2Q4o!tn;f0!tQGe1o!tQ$eQ!z;'TcQ5eO1S5g!yB%!t'0!wM$!ub%h!sm,!vr%Q2@!sR5!wy05eO2!wY-i!#>4$!sZ55g!sJ&Q5iO3eQ!ys'Q!yn$Q!yi$Q5\Q5f!ye%g02V?!u+$O6!w]&cQ5N!wS,f1O6!xR&1OO2g02WiS5jQ5M!sY$!xr+3!t4%NO2!xz&g02XJS5k!y4+6g02Z8S5l!sO%g02Z]S5m!|y$=Q5SO3S5nO3S5og02[HS5pQ5NQ5P!sA$!#Ka$!uf-g02]2S5q!u$&o!u$'!x0$]!vu$bS5rO5!vP&s!v/&!sl&sQ5iQ5We!ux$^\S5t!#>d+ofnfmfl!#>l%gfffeO;S5uQ!#>Z2s!#7U$vQ4yQ!#=z&Q!#=u'4|Q4~fiQ51Q53Q!#<U'oO2S5wQ!#<M1m!sq%x!s;,2sfq!s;%yQ57Q!#;d'nO2S5zQ59Q5;Q5<fhQ5=Q5>Q!#9+'pO2S5{fgffQ5AQ5BQ5CQ5DOOQ!#8@'5FQ!#80'5HfdQ!#7{%Q5QQ15!$T9$5|Q1X!#}k,6Q!#z_2!s+'!#6G$!$P%'S5~!#<O2S60Q5RQ5|Q60O2O3S61g02`Eg02a1S62g02a]S63!tN&3CO1S64!tN&4!s4$5O1S66Q5RQ!s?%!t3$!sq$7Q5Q!s;&17O1!sI,!#<>%3Q5SO5S68!s:$8O1S69Q4vg02b=S6:Q1>Q!s+@g02bj!#89$6;!|t'DO2Q6;!#7n&Q57!s6&S6<!~G&iO2S6=!so'!s_+>!sO+>!sd+!yQ'O2S6?!tO1!s^+;!s^+@!s9'wO2S6A!sP2ff!sO&O4!tl,vO2!uT7!t'+z!uD23O2S6B!sM4{O2S6C!tU&D!u5,|O2S6E!t&9!#75%!#4u%f0O2!$Mp%cS6FQ5`O1S6GO2S6H!tP0x!u$,!tM+B!uy+I!uU&5H!x%=!s]+8!uS21!t%6@!vS+!uJ'!}{&!vW3!sX+<!s|25!s|6A!wQ-S6J!t%'yO2S6K!u&@9!ua+L!s9'4O2S6M!sP2fg!sO+N!u2,~O2S6O!t%:=!sX+P!s9'y!u26C!sM+Q!u7%O4Q!#D`11!$2?4~O1S6RO1S6S!#H'+S6T!#3u8O7S6UQ2@Q!$fJ$5|O1S6VO1S6WQ4qQ6VQ6!se$X!#;3$6Wg02cWS6YQ1LQ5FO2Q6XO3dQ2@Q2mQ6!zt$Z!$?&&2dYS6[Q61O1Q63!sM&1?Q5Ug02eYS6\Q1!sX$]O1S6^!t?$]Q5XQ!s?$Q68Q69O!w;$_!tM&^g02fES6`!s{&_O3dg02g6!t]$!uI%fdQ!#:~%vQ5nO3S6a!#:7'5rQ6G!#3W$hcS6b!tY%ikS6cQ1BO2S6d!tN$cQ1Bg02jTS6eg02k=Q64!wc$7f0!{V=!#3~&jO2S6fQ6>O4Q!#3T+@Q6CQ6N!zH%g!xS&!#:j/tO2S6hO2S6iO2S6j!z^96A!{\%!~|5!#9r$!#:P$6k!yR&lO4S6mQ!~{56=!sH&n!tZ0!#;R$n!#@y$S6oQ!~I6JQ!|K3LQ!|#5h!z~+pO4Q!{t,P!t>32sfr!#B9%!{Q%S6qO4S6rO4O5!#;y,!xD%!$cS%Q69O2S6sO3!{@/O5feO4!$\$&Q6bg02kmS6tQ6UO2g02m4S6u!#C5%!#@H$dQ!y70O5S6vQ6HQ4yQ4yf0O7g02n]S6wQ!$LA$6bQ6tQ4v!uw1gQ!wv,!w47!ui%6F!#G@5sf!#N2$1!#4~&!w;;5hQ6q!~e1!~62e!~6,O2i2f1t!v#$f!uC%g030CS6x!uu&!u]2O5O;!#JX&_Q13!#ZT/p!#Bp/hfgffO;!u{Z5d!y/+y!ub4r!uTJ3!#KA&!ty$!#L{$5LQ6iQ5OQ5PQ!#P\%!#?w+!s4,!#@B$zO2S6{!#Pa&Q5U!s/$>O2S6|Q5X!s4%f!#K4$S6}!s9+!zu-!}l%uO2S6~!#V</7!s]&71!#J|&S72!#Np26hQ6{!{[$72Q2@Q!tE-!sK0!t#-!s|&3!#5d%|Q73Q73O3e!}r-@!|&$iO2!t+'5k!t9+6g045\S74g046DS75!vN$!#Iu&6zO3S76O3S77g0470S78!sG$P!sA$!#Iu$!tt/77!#LU$73Q6|eO3Q!#I8-q!yJ0ifhfgO;!y#1!s+/!#6:&kO2S79!#6:5kQ6p!~z$7:!#3F/6~O2S7;!#>d2D!#5v;rO2S7<O2S7!#5W%7!t:$!zk:!sZ%!wD%!#?S,!#6&-o!#4j&!{-$S7?!#6&Gn!#5jCs!#5j/O4S7@!|'>f!#J`-!#JX5!s/5!#Jp4:O1S7A!#JY37B!s95C!#Jl%7C!|]$7Dg048YS7EQ75!#J+:!sn$2O3!sF<A!sF&6zO4S7FQ69!#3i2!xk+70O2Q!w1'!v71!#AQ2wQ!#AA/7G!vV9O7!}<$!#A-&7DO2S7H!#A-&Q!#A%$6TO2Q7HO3dQ!#@v&Q6[Q7D!#@q-!#@Y4!uB$O4O2S7I!#@Y&Q6`!s^%7I!su$wQ6|!s%$!#9V7!|:7lO2S7J!|:57=!yu$O4S7K!sQ%g049bQ!#5%%O3O2S7L!sz1l!|><sO2S7MO2S7N!#Ho&!|;A2!|;?p!|;-S7OO4S7P!|>2!u$+E!u$1Q!|U7!tO'6f!~'&R!|fDtO2S7S!#?U-7T!#<D0!y92g!#<D-!#<?%!#5[+4Q75Q7;Q76O3!#5f%1f0O5!#]%&4[aQ7<!#:53!#j<1{O1S7U!|n,VO1S7W!#:W%7W!|s%X!u'$!#:O$6|Q!#:43g04]IS7Y!~^$Qfs!#o?,7ZO2S7[O2S7\!#9=%]!#^9'5KQ13fr!#ae%!#:#4!sx+0!sx/^!#:1'Q!sr+d!#:h8!sg+r!sg,!#:o,_O2!#:W%!#7?$`g040mS7afrg042\S7bfr!$$Q%r!$$Q%w!vF%cO2!s<&QQ1Rfw!$$Q17d!$$Q@rfr!$$Q%rO2Q7c!$$Q4!t6&e!$$QVwO1Q7e!$$QAw!u-'!$$Q'w!u3$!$$Q$]O4Q7dQ2Dfx!$$N-xO!$>V+!$$K>wO2fv!|M%f!sf-Q7f!sg$!#}o@!#}c-!#}{,p-0!$2}93Q41Q2UQ42!$>Z/2qQ46O1S7gO2S7h!sB'8!sK3!%$N$S7iQ49O3S7jO3S7kO3Q!$>y17l!$>yE7Q4=O4!$>l'4?f7!$>b8!s+/XQ13f7O2S7m!sU/!s20!sS'4@!s=/S7!#6p%o!$$pB!$=WWgg033cS7p!$KC,9!vL%q!$yk'!$:jD7qQ3kO3!$>A/O7S7r!$:iB!u':!$?v=!$>+89O6S7s!su<!$>d;:O6S7t!$>d%7u!$=m`uQ7pg03LbS7vQ!$AU'1eO2S7wQ15Q1y!y~%x!$>&&7y!$>&Cl!$?Qe2d!we+!$@S+7z!$AJ`g!$@E07{!$?{e7pQ!vY%7wQ1=O3S7|!yd-}!$@1&!$@5P!s+$^!s+$_!s+$`i2g4__x!$zE$g!s+$Hi2h4__p!#<v$h!#4:>!$QR&f6O!$QF%f6f0!$?N$O2S7~!$@7&Q3?f5!$@^&80Q1af8!sB&5f6O2S81f9!#:O$S82Q1cf4Q38O2S83Q!$@Q'5f4O2!sT%4!$@A%!s3$5Q1aQ85Q1cf6Q!%Av$!$@N=!$@ZTg!$@`$!s+$h!$8Z%H!#QR%p+01DO2!$8k1Q1Vp+01Bp+01AfHfLfMflfmfnO?!wa$!$5Dq!vW$6!#??@Q7`!#>W5Q7_O3eQ5m!sK$=g04^0S86Q75g04^XS87Q7<O1!#Qx%5|Q7XO3S88O3O3S89g04_@Q7<Q7X!tP789!t3'!#Qt5r!#Qv/jfifh!#Qt1!#H%&!#E1,!#Uf$v!$+y0O2S8:Q!#Fc36KQ7TO4S8;!#EOF!#O:6!#OC:w!#O:0!s>-7V!#O$,8<O!#O;28=!s95>!#ON%8>O2O3S8?g04`h!#O$+5}O1S8@!#O'+!sk$!#OK+!sA0<!sA&!wn%A!#OF6KQ8:!#K`D7\O2!#KS,7O!#\-&!vm1!#Op2!#Os$RO1S8!#R1+2S8C!#Ie:!#Ox/8?O2S8D!#Ox17GO2Q8D!#Ox28?!#Ox@!ut$O4O2S8E!#Ox-!s^$8E!#OxYmO2S8F!#Ox5NQ7RO4O4S8G!zu:w!zu5!#r907>!wO07L!#OtH3O2S8I!#Ow<qO!#Ow,8JO!#c{2!#O]@79!tT+!#OZ?uO2S8KO2S8L!#O]+8M!#O]0!xv2h!#O]>!#4C&Q86Q75Q87Q7MO1Q!#4'$!#M'&!#Om'3Q7!$NS$!#e%,s!#3k/kfjfi!#e%48GQ!wM9y!w?%!vO66KQ!uON!#Nu%g031lp!%YI&uftfgQ4aQ7SO1S8NfR!#Kc%!#i,-ufvO3S8O!z|%13f2Q8OO3S8PeS8QQ8P!#No%t!#No%y!#3W$R!#No$t!#No%y!#No18S!#No@tft!#No%tO2Q8R!#No4!t6&TO!#NoUyO1Q8T!#NoAy!u-'!#No'y!#No,_O4S8UQ8SQ2Dfz!#Nr-z!#3s$V!#NuEyO2fxO!|I$WO1S8X!#Nx+8W!sm%Y!$g6mQ!$ec,!$d5CQ!$`3D!$_^D!$^{~!$^{,7p!#Fx,8ZO7O8S8[!#Eod!#Ea$S8\!vm:YQ4ZQ4[Q!$]W$4]Q1c!$^N%8]!$]Vg8!$UM7p+01C!#Ce%DfNfnfofp!$]\e!#C\5i2i6heq_v!$xD$i!$R2%8NO2O9!#~?&34JS8_Q1LfgQ8!$:/,Q2nO!#qk,8LQ!$B{+Q!$Bv%BO1S8`!#qH$8aQ5XQ!s4$Q2mQ8`Q!s|%i!$Bn3Bg035JS8bfif0g036NS8!$S%'!$<v&!$<5,!#:B$4O2S8dO4!#40$eO3O2Q2i!tR&fn010!s#$201!$Bx,!t]%!tC$Q8bfi!#9f/v!sq%gg037KS8hQ8dO1!~/%i!#^3$8j!#rz'8k!#rz28K!$Bl&!sB&3Q8!s+$1ZQ!v'<Q!$B_/!tg-5dQ!uK&!uC9!tY+!$Bh$nQ8hQ8IO1S8lQ4n!tBA8g!tB98g!#f5$!tA10!tA/i2j1l!tF$jQ5KQ2mQ2nQ2m!t>8f0Q8i!u5CcQ2@!sa0!t^+hQ8LQ8l!$Kh$!wD$mO2!u:&!sB$!$Ab+0O6Q!yI@8I!y?'ng038g!vI$!$B?$8K!%R8$5jQ8K!$B:68L!$B:'Q5k!xU+6!$$j%8L!$-0$8oQ5p!s4$!$Ap-!uP-g03:OS8p!u6&!$Ap+8n!$Ad&8qQ8m!$Ad%8aQ!s5$Q8aeO3!}a&4yO!$\e'yQ4yO3eS8r!s8/Q1>eO3S8s!#M1/uft!#@J,mflfk!#x#FoO2S8t!#Eq4!#DZ-u!vv%u!#Cf,J!#Cf%!#Dj4!#F6%y!#F62!tS7!#Ei0tO!#n_'!#o[9Q1Qfv!#QH1!#FlG5O2S8v!#Fl<s!#Fl,O!$/{P8F!#oH$8w!#FlCw!vf%x!#y3,O4S8y!#D@;j!#y3A!#y,=!sG/!sY'65!#PQ-z!#Pd2!s$3S8{!#Pt&{!#Pt$|g03<:Q62!#PT%4}!#PT,z!#Po/!$E$'66!$DX&4S8}!#Pj%!uj/!#Ot2wQ!#Ol0~!v1/Q8bfjQ8xQ8hQ8vO1O3S90!$;<,91!#P&0|O2S92!#P&18CO2Q92!#P&3|!#P&A}!#P&&93!#P&/|O1Q93O3dg03<f!$:R-j!#3H&x!#3H$94!~q,!#4{?v!#4{%95Q90Q1BQ6bQ!$:c,Q6e!|^7!s+%!~9'pO2S96!~9A!#;W$97Q8w!~'>z!~'I8u!}tDw!}tW6O2S98!}t=t!}t2S99!$:tSn!t,&S9:!}~DxO2S9;O2S9<!#Ql+9=!s,%>!$:x28CQ!$:m50!$:m/Q6tQ91O2Q6u!#;j%!#9;$jQ!yH-95O5S9?!t_$BQ90O2S9@!$87%1O7Q!$:i:!v+25hQ!tz%!#3},!|r4kQ9<Q8hQ98O1S9AO3S9B!#S~5!$9v&>TQ!#:<'4yQ6x!u<&9?Q!tq/f0O6O5O;Q2@!u9'Q1Z!s1%Q90!#;]%!s5'Q1BeO3g03@:!#;,+v!#;//nfmflO;Q!w</!uC29BQ!u1,f0!#B%%!$]e,f6!$dN%S9CQ4n!#Uc/w!t>0ofnfm!$;f5!s+/!}3'qO2!}0A!#8[$9DQ9:!}0>{!}0I97!}0Dx!}0W7!sQ+!},6uO!#;{\t!|{&E!|{DyO2S9FO2S9G!#;~/!z|?lQ9Gf0O3!#YG3!%$g$B!{H+9CO3S9H!zE+!s>$4aQ9;O1!sC$Q9H!zA$AbS9I!sH&l!sH$FO1!y\07O2S9J!y_&KO3S9LQ1B!yd0x!yf0pfofn!ydJr!ydCx!wP$9E!ya>|!yaJD!yaDy!yaW8!ya?v!ya]96!tN+!y^@zO2S9M!t4%!y[Df0!yQ4eg03B>Q1Lfl!%l69zO2fyO3S9NfyQ9JfW!#P1%1V!s+$!%5H&zO2Q1cfz!$ZP,d!#`V5zf{O3S9!#`V+7Q9OO3S9PeQ9!#`S&y!#`S%!&41$9Q!#`S$yQ!#`S$~!#`S19R!#`S@yfy!#`S%yO2Q9Q!#`S4!t6&S!#`SV~O1Q9S!#`SA~!u-'!#`S'~!#`S,dO4Q9RQ2Dp+01@!#`S,!s6&!$0JG~O2f}O3O2S9T!$0J-9TO!$0JD!%/;:8\Q!#[B<H!#[B%IfSfsftfu!#[Bx!#[8%!%9N'9NO2O1f>O6O8!%t1$Q9LQ2sg03CbS9U!sJ%Q1ofyO1Q9JO4O4g03E!{K$mQ4aQ9MO1S9V!#5>/8!#;t'WfWf5O6!%td$Q8bfmQ9VQ9W!#ZF$!{74|f}O3S9X!{7+9Q9XO3S9YeQ9!%:$&{!{7%p+01A!z&%Z!{:%{!{:%!s?&!{=1[!{=A{f{!{=&{O2Q9Z!{=4!t<-!%bsV!tb'9\!{CA!sN$!u:-!{I'!tM'!{L'fO4Q9[!{L&B!{L2B!{LI!sz%2!{~%!{R$]!{R0]!{R]!$'b8!$8p:7gO1S9^O2S9_Q7j!$8D49`!$8DE5Q4?!$8D$!$7V'1!sO;@O4f5!s=&3qf5!%Ov0!$7mxQ7p!%az+!$5C:7O6!&2b+!tNo!%Nt$!%P~$4MQ!%Ph-9a!sxY!%P]$F!sm+b!smYM!%P]+5:O2S9c!sx+dQ!%P,&!v1C!$51,!$5iE3t!t1+e!#mhcH!s+$!$4=:!$47&0O2f5O2Q1aQ!%MM$!%MC$4X!#Gf$O2Q4\!}2'Qf!%X'$9f!#n/9!#n%B!$2q0W!#9e5KQ2sfRfUfwO:!u`$!#9^y!uG&Q2sf!$]%$!#8B4}f~O3S9g!#8B':Q9gO3S9heQ9hg03FdS9!sq%Q!sq&}O2S9!%KW%!#f{$1S9kO2S9lQ1!so$!sS$9j!#8R+S9m!sA%!#8U>Q9lQ9mg03HRS9n!x:43!tP$!#837!s1/Q!sS&!ua$g03I8!s7%g03I[!%f:$0O2!#U2'0i2k1n!s1$kS9oQ9jQ9!%M3%Q9jO2Q9k!u='!#9mS!#Uk$!sd+!#9C$!#;]'<S9pOBQ1gQ1!%wQ%!vA$S9qO<!#<Z%|!#<Z+B!w,%r!#<Z$|!#<Z+B!#<Z2s!#<Z@|f|!#<Z%|O2Q9r!#<Z7!t<&tO!#<ZXBO1Q9t!#<ZDB!u:-!#<Z-B!#<Z,gO4Q9s!#<Z%C!#<Z1C!#<ZLB!#<Z$A!#<Z$u!#<Z/uO!$NRa!$NUS9^O1S9vO!s?'9_!s/&!$Nd+7Q7kO3!s$%!#=%1!#<~E4!$ND'!#<~A7Q7mO4f3Q!$M^%9w!#<oY7s!%`cI!$M_%8O2S9x!$M&%!#:f&!#<m[!#<5<7t!sZ<d!#;zW!u?%9c!%f\&L!$<I$!$Hh-5Q1!&=0$!#?V@;O6!#<O$!umFQ!$LUiuO3S9yQ2eQ9!$M|&!#=SH!x-&tQ2jO3S9zQ2eQ!$KD+8!$+Ji!$K3%!s+$hi2l4__p!#U5$lS9{!||B1af7!#9t$f0f3O2f4O2!#>4$1Nf5Q3?f6!$K4&9|Q1af!%vF$Nf6!#[c$}!#>p&Qf7!xF$Q3NO2f:!#>b$O!&MP/4O2S9~!t<&!$,y$:0!$L`+Q:!&0--:1!&U]3!$K:d!s+$lS:2f0Q3QQ3HQ3U!$K88Kp+01LQ2sfSfVfvfwO>!w]$!$K7r!%{,$!#>l0|O2S:3Q9kO2!uz$e!v>'!%e6,!#Qt-:!%L:+1!sY&S:4eQ:4g03MES:5!xX$!#?F$OO2S:6Q9jQ5jQ9jO1O!sL$!%Z`$3Q9jQ:6O!{5$iQ5U!y<%O2S:7O1S:8Q1?Q:7O1g03OD!t}%!#NM$2S:9!tl9=!tl-S::Q:9g03Q1Q4q!t'$OO2!s1'!xj'Q2i!|`&!s-&:8O5S:;f3f2g03RUS:<!t}&:9!v7$9!uN&=!%O3%!$@O$!s?$::O2S:>!sM'!yv,?O3S:@Q1aQ2L!s+&2LO2S:AO2S:BO2f1Q:<Q:@Q:Bg03S!|O$:?!so$=!so/C!t&'QQ1O!#??/:DQ4_!|z,!&8A%f!te$=f1O6Q!wa%:DQ:Cg03SN!uA%!sk+3O4O6Q:<Q2LQ:Ag01IHS:E!s7&2LQ:EQ:E!#a-&g03T1!t&$9Q:>Q:;O4eO7g03UT!v#%!s+$;!sO$W;Q41Q:7Q5X!tk&2sQ3VO4Q2T!xO$O3S:Fftfs!xS,!v6$G!xJ0>!#Y-&:Hfo!#GQ4p!$Ti&CO3S:I!#GW'>Q:IO3S:JeS:KQ:J!#CB$p!#VI%!#AH%FO1O1S:L!~}$!sB&!#CH&F!#CH1:M!#CH?!sd$!si%!tr$!uD&Q:L!#CQ7!tH&NO!#CQXFO1Q:N!#CQDF!uC-!#CQ-F!#CQ,kO4S:OQ:M!#CT%G!#CT1G!zA%P!#CWHFO2S:Qp+01EO!~3$RO1S:S!#C]+:R!sv%T!sp,!x]/C!~%+S:UO1S:V!sa-U!sa%W!#DCX!vD'!&5Q7!&5G$!#Bt&S:X!#BNB9e!#=7'9e!#<QH!yT-OQ3wO!&>z'y!&3v6f0p+0!#7T$DO!&:D$!%np[m5cstr!%l+$m!s+$!#QV<!|=%!#Pl0p!#Hy$S:YQ9kO2S:Z!#Pb-:Y!#4Z-[!#PbE:ZQ:[Q!#P]^9oQ:YQ:Y!{=&:Y!#O{09pOBS:\!#O-%9qO<Q!{J3!{8+:SQ:TQ:VQ!yo\9{Q!#>-EP!x>+Xf[f{f|!#>-e!x;<!#>41:G!x#&]!#>,0G!#<?+:H!#<,$^O2S:_!sM%g03Xa!#q9%2sQ:GO2S:`Q1NQ:]Q3V!#5o$ag01aiS:b!yQ-!sX+YO2S:c!sX$Z!sX$S:d!#D'$!s<&[!s<&eO2g03Y;Q:cQ:d!s+$eQ2>Q:cO1!ycG:\Q3VQ3V!y#&!tk$<O6!xe~!#Pm<!$PM+!#Nv[!#MP<!#b2<9dQ7s!$rs%:f!#K`_!&2Y$!#KR'S:g!#LWh9xO3S:h!$r1/!#cNM!#P#Wk!#ce/!sSA!#MW$4R!#RW'!#MYs!$qU=80!|G&3Gf4!|3%81!#d:&S:iQ!#LH'!&<d$:j!sM$4]!#MF%4Q:0!#7;$:1!#Ln$!&32%!#LPj!#wO:P!#58%QQ2s!#51$f}O<!v?$!#53~iO3g00OKS:kQ:aQ:bO2eQ:kQ1aQ!#4S%_!#4S%!sB%g03YdQ:FQ:GQ:^O3eO9Q1HQ:FftQ8bfsQ4aQ:GO1Q:HO3O3g03[EQ1Lfuft!sA$YO1S:l!#@=/?!#Et'mfoO6Q1K!sW$Q8bftQ:lQ:mO3O3Q8bfuQ4a!#<;+CO2!$/-1@!#A/&3Q1BQ9IQ4nQ!#yb$!#BG8EO2S:np+01DO3Q1o!s0%!$C]$@fAO2O4Q4n!&oi%1Q2sf0O!&:Q$jf9!sz2Q:ng03\kS:o!#ej$^LS:pQ:nO1S:q!t$$fAO!zQ$Q!s4$!#G@,3S:rg03`5!sw,!te&fA!#H}8Ep+01FO3S:s!#H}'AQ:sO3S:teS:uQ:t!#H}+D!#H}+I!#G[$v!#H}'D!#H}+I!#H}2w!#H}CD!si%!#H}'DO2Q:v!#H}7!tH&xO!#H}XIO1Q:x!#H}DI!uC-!#H}-I!#H},nO4S:yQ:w!#:r%J!#H}1J!#Bd$z!#H}HI!#eV$H!#H?${O1S:|!su+Q:{!ss%}!$'dvR!#3;%Sf]f}f~p+01@!$'g~Q5KQ1!ud$EQ12Q!|T&!&vt$!$2r$i2n1!'3'$nQ!zD%!w/3!vu+:|Q!v4[!#hdIg01MmS:~!s1%NV!sH$!%>l';0Q47O3Q!%7v5!#hUG7mO4f2Q7n!&OE=4=!%820O4S;1!#@]Y!%50<!&MH<4N!#@]+;2!#@]`dg01YdS;3!#@b,;4!#f]~13Q!&LQ$!t?-5!su+8Z!#??~!#??/:i!#6b%2f4O3S;6!#?,%:jf6O2S;7Q8]!#>_~!~E&R!|x%p+01T!#3{$Sf]f{f}f~!#>ie!#R,=qg03aiS;8!#<$,O6O6O6!#;c%0Q2sQ:rO4Q9Ig03c^S;9Q2uQ:QQ:o!v`$pQ:Q!#:Z%fBO4S;:O2Q;9!sf&2!$?~1f0!#;m%F!#Ru,;;O3!#<n%Pf0!#7$%Q;:O2S;<g03eE!#Y8'Q;:O3!tl+1!$A+2;<!t,&E!#<t-!u4$Q12Q:p!#8,,GO2O1Q12!sr&3!$Ax8!u]%!#Vn$GfD!#>#,G!u8/=!u8+n!sR&Q!vs,GO2!u%+2!t5?!sS$!u^$fC!t8$!v8%Q!&cI4!sV,H!th-S;>Q;=!#?@8!sN$IO3S;?!#?@'DQ;?O3S;@eQ;@!#?=+G!#?=+LO1O1S;A!#?='G!#?=+L!#?=1;B!#?=C!uS$G!#?=+GO2Q;A!#?=7!tH&CO!#?=XLO1Q;C!#?=DL!uC-!#?=-L!#?=,qO4Q;B!#;1%M!#?:1MO!&dev!$|U~!$|U|!$5aF!#|B'jO3S;!&aS';E!sdA;D!%E2/!#Q3mH!$}/G!xa&Qf!&,C,S;F!#Pa$;Ff5!#PZg!#PT;T!#8x%Uf_p+01@p!#jq&B!&\$r!s+$i!&\-=;>Q;=O!&\/&Q!&\&F!#4\+Ip+01HfE!#6F,H!#7Q/2S;G!&\L3;GO!&\L&3g?p+01J!ss$fFfp!#5D8!sF$KO3S;!$Y?&3fFQ;HO3S;IeQ;I!#5D+I!#5D+N!#3z$J!#5D'I!#5D+N!#5D2K!#5DC!uc$I!#5D+IO2Q;J!#5D7!tH&L!#5DYNO1Q;L!#5DDN!uC-!#5D-N!#5D,sO4Q;K!#5D%O!#5D1OO!$4,G!x_,!ve$MfJO4S;M!xb+M!|S/N!xe%!t9/Q;!t7%!#Jc~Q:~Q13Q;0Q7hO3Q4:!#JL<!#IQD!#HRD!#Gxf!#GK-[!#GK~!#GK2!#G?$;7!#_6'Q1O!$E5$c!%Qn$!%PxE!#GSjW!#GS+Y!#GS$Xfbp!#5f&Cp!#Wd&EO=!v#$!#GawfHO6Q1]!{N,!#4?&O4!{I&I!#34-g04LSp,1s!sQ+L!sV%!#4m9!$-}$O3S;P!#4m'GQ;PO3S;QeQ;Q!#4m+J!#4m+O!#3K$R!#4m'J!#4m+O!#4m2S!#4mC!tv$J!#4m+JO2Q;R!#4m7!tH&T!#4mYOO1Q;T!#4mD!#44,!#4m/O!#4m,tO4Q;S!#4m%P!#4m1P!#4mROp+01NfK!#:N,N!#4j-U!#4j$V!#4j/V!#4j\Q4lQ4m!#Ja$!%YJ&!{+}O6Q!'wc$!uQ&J!uQ,g04NDS;Wp!#GB%3!#:p$!yZ-4!$gq&!}D'LO!'YJ$!zl$0Q1V!%89&fs!'T-%!vu+!{d$KfH!#K{$Xg04Q^!sA5!#>@&;X!ss$!#];$Q1q!|90!#9W$!s`$!#fh%KO1O5!sP$ZQ12f0!sX/Q!uH%!z/$MQ;NQ1o!uQ&L!uQ-1S;YO5!u5&7Q9!#U|$0!zP$!sV'K!xu/ZO1S;[O1S;\!tS-3S;]!$4{'g04aTS;^Q1OQ;ZO2S;_!sh/`Q!sA$!sa%2S;aO3!}W$0!vq'0O1!{u$!#\b$!|7%g04b1!#A]'f1!sI$f0O1O!sZ&f1f0O3g04b!'p8&!uJ%!'p3&;bQ;\Q;`!}1AQ;[Q;_!sJ$3!~;-o!~50R!wp$^!$Vz%!t-'cg04c1S;dQ;ZQ;Z!}l&;Z!}e%!vJ,Q;a!t-D;cQ;dp!#5t&K!#4G+!vO$e!sw$!#5m'K!#5m+P!#4K$f!#5m'K!#5m+P!#5m2g!#5mC!tL&;eQ;f!#5c7!t>&h!#5cYPO1Q;h!#5cDP!u9-!#5c-P!#5c,uO4Q;g!#5c%Q!#5c1Q!#5cRPp+0!&e<0!s<+QO3!#5y,O!#II2i!#5v/i!#3g%c^S;j!{[&OO2!#tM%1c!s9-!~_&^!s9,S;k!s0%3O!$Ff%!t@&!sU-kQ!sF%O2!sa,P!#4L$!t?$!}y&Q!}7/l!tO1Q!s7$!tM-!s7$S;mQ;l!tI,Q;l!tG0m!tG2!t7&R!yz/Q13!$i[^!#Qd9!$S|:vO1S;nO2S;o!$Sv&i!#F~29_O3S;p!%{Q$;q!$T,+!s|;;!'>&$!sm2;oO3!$U3,!'<A$;r!ss4;r!t+8;oQ;q!#HR3!$Ud%!#k~D3!$kU&4>!$UP;6!$kP$!'<=/!'<8D^fS;s!#I$8!#kc9O!$&TC;3!$j:%9x!#XX%t!$Uf+!#YTV;!'Ie$g!$'PG!tO%!sS+!$T<F!uxQ!#[OB7p!$T:,;4!ujZ9x!uj1!#ox$!#M}C!t8V!$mK$!wx&c!$o4-!suY!$o1$M!sj_9c!$o-+3JO2!u{+t!x?I!$3|-!#__A;3!#__,!#_]lB012h!s+$lS;u!#54>:kQ1af6!#E1'3?f!%2V,S;v!#78-v!#78,!'~>$!#77$!#8',f3!sG+2f3!sc,f!$R/$!%26%1aQ9|!$3<+5O2S;w!s<$}!$Xo&Q!#J++!#Rm$!#8U$Ff5O3!#aCd!s+$!$XC&;x!#Rr$!u,%<!'gQ$;y!'^$&?p+01]!#9^/!#a|4]f<f:f;f=fhp+01I!#S$/!$FmIo!'Y[%!'6a$oi2p!s7&!#Kn$pi2q3z!'[@%qi2r3H!s3&ri2s3z!'[k%si2t3H!s3&!+'X$!$4:7Q;]Q9I!#HJ%;YO1S;zQ10!#IQ$!#J%2!#@-$p+01Nf0O5!#In5PO1!#OB2!#@]2!#>k%3O4Q;U!#Ie+!#]H/{O1S;|!#J@'kQ2@!t]2!#K-,!#^I1!t>3!#@M$O3S;}O4Q;NQ;YO!ya$op!#N9$f0O6i2u1H!v2$up+01Ffm!#M3%2!s5$!tH6N!tH/!#M5$fI!#WC'!#L[,Q;[O5!#Ms%1Q1n!t]$!tL,O2!s=$ZQ11f0Q1n!vg-;|O2S;~!u{&8!#IR&}!|j+JQ;}O3S<0eQ<0!#M\/;|O1S<1!t5&M!#Kw'3Q1Q!#BM&{O2S<!~E/<!#D7,MO2S<4!#M:A;bQ<1Q<3!#LLB|Q<2!#KDHQ;{Q;!%10%!tp$!#L4,MO1Q<4!#L4L!w[$M!#L4+!uI$5!#L40M!#L4+RO1O1S<!$eE$!sB&!#L4&R!#L41<7!#L4C!tL&<5Q<6!#L47!t>&8O!#L4XRO1Q<8!#L4DR!u9-!#L4-R!#L4,wO4Q<7!#L4%S!#L41S!#L4R!#Lj$fN!#Kv,Q!#Kv1<9!#Kv-<9!|6%!#Kq&Q!#Kq4QO!#Kq3QO2S<:!s0%!#Kq/Q!#JP-<:!#Kq5RO!#Kq3S!{n/;!#Kq1!s7$!tM-!s7$S<<Q<;!#;_,<;!tG0<!#Kq8T!#KqgQ;uQ!#:O&!#:B1_!#:BA_!#:B'jp+01K!#:BT!s+$!#@%$!+>9$q!s+$!+:N$s!s+$!#9h=!s-$!#4Y&;z!#5`,3!#:$%<1!#9x&!#6-&Qf0O2!#5s+QO1!#9/+!#ae,!yv%!#9%,1Q;~!#89'M!#89$!tN$up+01H!$Ft$ZQ1!$'G$!t/,OO1Q;Y!%bb$!%u0&!%J6,!tE$O2S<=O2S<>Q!&gb,!&T96!$\x/OO2S<?!#3T0@!%lU$<A!%sM'<B!%sM2<=!&fC&<BQ!&gI:<=!xk0!s|%C!zR%6|Q<CQ<C!&gI5<>O!&gI-!t9'6!&Ww%<>Q76O3S<DQ78Q<>!&g+<<D!%q}$<C!&<64p!#;n'p!#['&!#lB$p!$03'p!$H/&!%&x%!%nID!s]$O2S<E!%RI?!tJ$!w2%F!%Px1p!$Gc%6!%nY?p!#42&!v|,O!%n\D!ud$!sP%!%R|@p!#A_$!%S#T!t+-!%S#3!w,$O!%cl1<G!%clR!w[$!t3&S<HO4S<I!%S=;<?O2S<J!%S6H;!&huJ!%nP,!+36+S<!+0>21S<L!%n;%<LO2O3S<MQ!&hT-!%n9-<!+b&%!sA63E!sA&6zO4S<N!&@&/!v_;!v38<@!v$:!wm&!&?t,!+aA,<OO2S<P!vJ9!&?o1<MO2S<!#;e%!%nk+~O2Q<Q!%nk2<M!%nk@!ua$O4O2S<R!sx&^Q6`!s^%<R!&?oX!~=$!%\yA!{f$!}V%SQ<H!}>AR!}>I<F!}+GO!}+/S<T!}/KM!}/BL!}/4U!&@YM!vW+F!}/+VO4S<W!yz07L!yr8!yP2<!&i$D<J!&i$,<Af0O5Q8rQ!%~k0p!#rj0p!#7k9Fp!#7k'!#7f'!ur2!|B,W!%_f>!#;y'P!x_5!%{P+<X!upE!%{P?!&M[4!&MaC6Q!+l<$!}d%Y!#4/-Z!#4@0!s$5S<[!#4R&[!#4R$\g03hog03i[!&M?5!sx$!&v#,O!sA-Y!sA,15Q5:O1S<]!#3\,!u,'!&mc+!tP%^Q5RQ<]Q<^!tP%_O4S<`!#5=%!vo/2m!&,w$jMS<ag03jkS<bQ1=Q<!+G@%!%,-$<cO3O1S<d!'0`+21O2S<e!&2N0S<f!zY;S<g!#5-0\O2S<h!#5-1<PO2Q<h!#5-3\!#5-A`!#5-'i!#5-/\O1Q<i!%|s$kX!#5&+!uz4Q<aQ!up'g04d@S<jO3!%wU'<PQ5mQ<]!s2$_O3O3S<k!sB,6sO3S<l!&4_/1S<m!}^=S<nQ<n!t_&<gO2Q!'3:A!s+/!#6w,IO2S<o!#6zCO!|d$<V!#6w@S!#6wIS!#6wFP!#6w0p!#6wE8!#6p?M!#6p3q!%za2!s}0!#6p0<E!%m$E!#4@'Q!#4@9S<r!#720!yS3pQ!yN&<kQ!y#3!x|0=!%|#:f0O5g03m@!tq$!xz1!uh26KQ!t^2f0!t3BBQ<mQ<fg03nfQ<dQ<OQ25Q21Q69Q<]Q<_!#VB%25!%Ti'21O2O9O4O5Q<dQ2mQ2@Q2m!#No$!}W$!ut0cO3O1f0O3!&=t%!sF/!y5/R!y5/!s]/!%ur,p!#Vk'p!#b{0p!#:D/!#:?,!%v8Hp!$0:%!|DCR!{j/;Q<o!#JcEVO2S<s!#JfUQO!#JfIS!|g1t!#@`J!t/-!|n8P!|n2!#JfVJ!t[-!|uFT!#>7=!|r2f1Q5FQ!#9g2!{T0@!%wE-i2v1KpB112vf1!zG?Q!zG6S<u!&K}$2C!#[4%1O!#SQ&cO2S<vO3S<wdS<xQ<w!$7,%<v!sO$!t8&g040PS<y!s]&!t@/T!$jI,<z!x4%{!+|4$S<|!+dr%012df1!$2'$6!u6-!sw'!xf$1O!s[%}!t|%9I!tV${!tV/Q<y!+q:%O1S<~!t+/0Q<zQ7a!s+$bQ<z!#dd+T!#dd+YO1O1S=!$}Q$!sB&!#dd&Y!#dd1=1!#ddC!z$$T!#f2+TO2Q=0!#dn7!tH&2!#dnYYO1Q=2!#dnDY!uC-!#dn-!#BZ$!#dn$~O4Q=1!#dn%Z!#dn1ZO!#dnQYp+01XfU!#dn,X!vf-3O2S=3!#dn-=3O1!''Gv!'&:,!'$YD!&~vD!&}AD!&|If!&{iD!%0aa!$^e2fQ!$u3-O3S=4!$+RG=4Q7p!%WU,!#~8'O!%W[s!xS@~Q82Q!&z\$84Q!&zB$!yq&Qf6!#4:,=!$P^$Q=5!&zZ~!&zZ:e!&zZ:cp+01bfifmfnp!#x>'p+01P!&zc|S=6!#6u1<z!#6D&=7Q2nO3g044?S=8!sL0!~,%U!vt,!#MW$=9O1S=:!#7M$!sV&!sS'V!sS4;Q63!$%5&!sT&=9!s:$S=<!t=,=;O1S==!+vs,g044ZQ=9O1f0O4Q=<!xu'a!tC+!$E\$S=>!sv$Q!+x@%3f2f1O3S=?!,Gy'=@!sC,1f0O3S=AO!#<8'y!sW$2S=B!tf&C!t}&=C!s],3f!|=$D!sz'g045;!tO%f1n20!#=a&12!s-%!#7j$B!#7{'!|T$@!yH$B!s+$A!$tl'W!zv/E!,-D%S=F!tK+Q!s<$O3S=GO1g04de!#E,/W!w@$!wr$p!#:5&Sp!#EF/!#EA,!#E,LQO2S=H!#E0CWO2S=IO2S=J!#A|5NO!#h}F[!#As-S=KO2S=L!#ECIVO2S=M!#EFHX!#EF/=N!#EFJ!t2$O!#EI?U!sy%P!#ELa!t3'S=Q!#EOIY!vZ1RO2S=S!#EU9!'v|1E!#f#-!+xD6!uO$!vZ&!%PJ-=!ui$!z7%Q1!+x`1!#>\+Z!s^$fVO4S=UO9S=V!+xx2!#tr%[!s|%!ya$!#n~$Q=O!sO&!#v8$!#?<,S=YO2S=!t'$!$1W%EO=g04@XS=[!u<4!tC%!s}-!s`/Q=L!'|0=!sY%!'|3'=IQ55Q=PQ=S!'{]%=M!'{S'Q=O!'{T+=!#8#+N!'{P-!wP-!wM&fEg04G?S=!%Vs$!xO&O1S=]Q=]Q=KQ=W!#CR&>!#4F&]O2S=^!#Hz%=!&k#&13!|c1\!y/1_f0!#GU&!sw&!$3C1!v5$[O3S=`O!$1+&VQ=`O3S=aeS=bQ=a!#G~+Y!#G~+^!#F\$c!#G~'Y!#G~+^!#G~2d!#G~CY!si%!#G~'YO2Q=c!#G~7!tH&!'KkV!tk'=e!#G~D^!uC-!#G~-^O!#G~'p+01DO4S=fQ=d!#H+%_!#H+1_!wO%g!#H/N^p+01]fZ!#H/,]!#H/2hO1S=i!#H2,h!t7%j!$'6Y1!+KG@!$CgD!$|x'!+KMA=k!zy,3ZQ3ZO3!#Bb$S=lf0g04fES=mg04gh!+~u-=n!#5Q%jO3O!$>y$!&1xy!|c'=mQ!tC+[O!,F@-=oQ=o!&Z6&!}C$=KO3eQ=Wg04OlS=p!#;&,O6O8!sO$>Q=LQ=XO3e!yf$!#<]&!sB%p!#=L&Q!sF+Q=!$0{&>Q=OQ=O!s@-Z!s@,NQ=Z!sz0O!sz/!$XC%3eS=q!sI,N!sI/!}t$N!t',26!'?f$BJ!wC&2S=r!t>+4yQ=r!sv$s!sV&!++}+!sI'!#6W'!s@'3eS=t!sU'{!sU3{!#7-1!sU$u!sU'|!sO,|Q4|!sC$v!sC'~!sC,~Q4~!sC$w!sC&5!t1,51Q5!s}%x!sC'3!sC,3Q53!sC$y!sC'4!sC,4Q54!sC$z!wB'IO2S={!wE'I!vN+D7S=|Q=V!}Z%!vl'55!sr,5Q55!sr$}!sr'P!x6,P!#?C-g04E\S=~!su'!sw$!#8}'!#8u%R!#>N$Q=TO2Q=^Q!#7S$!#4;2!#4%'=iQ!~|_!#3#5!%kN-!$Px?zQ;!+h0-!%\^&2jO3S>0!&'z,!%kmL!}\'3w!}O,Q!,01$Qf!#9u,S>!wU$!#OM-!$p'$hQ2s!$p%~!~T,S!#F|,sg04G\S>2!xH0!yA&7!yA,7Q57O3eS>!&{H&58!sC,8Q58!sC$4!y^'M!y^,M!zO+I@S>5!zO59!so,9Q59!so$6!sC';!sC,;Q5;!sC$7!sC'<!sC,<Q5<!sC$8!sC'=!sC,=Q5=!sC$9!sC'>!sC,!s4$3eS>:!sC'@!sC,@Q5@!sC$;!sC'A!sC,AQ5A!sC$<!sC'B!sC,BQ5B!sC$=!sC'C!sC,CQ5C!sC$>!sC'D!sC,DQ5D!sC$?Q2@g04JeQ64!'1B$>@!#CC'!sV%!s7-!s@,3eS>AQ2@Q6V!#Ci'!sU%!s7-!s@,3eS>Bp$1?p+01\!#G3+Q=UQ=TQ=Yp!#OFDQ=Op!#OI0fEp+01KQ:<!%Cn%E!%Cn9=UO2Q=T!}'%wfBfMO4p+01IfGfF!#3J~1!+ciW!%>1+;E!,3KF3!%wi&>1!%w^0!~T&!vq$!~V~i!#7,~!#7,$!vg6!,1tD!,0|,!$fX@sQ!#CY$!+}@%!#7L$!'`61!#a6N!u',!,1A&Q>1Q;v!']2$!#_k:f0!#^|%g!w|+T!,1Ie!w|~!w|<g01E`Q3!,?P$!#Z~+3O!$MV$!$|m&3IQ1Qg01FAQ3Og01F^!sZ'O2Q3P!#:c%000g01G;!sB%Q2@g01H<g01HbO!,?['OO2e!&4w$3eQ1cQ3P!sn':Eg01Id!t$'S>CeQ>C!}QXg01WN!#hlT=4!$mP/S>DO6!#jsN!#ip?j!$k'+!%IW&>E!$hF,!#3ED!wR%7^!#_b$>FQ:b!#T/%2pQ!$NI+!z~$!#gm4!#3j$jfBp+0!%-<$21!,DE%!s^&!#X#$i!#R}-ei2w2H!#LA$w!s+$O!s+$u!s+$!#4L~!#4Lw!#DS>\!yFU!%xo$>0!#DQ'!xwG>E!%Nj0!&1wPf0Q>1O2Q1NQ3?!#Dz-f2!&2%8!#UA%l!#YI$gf=O!&20_!s+$!%>7<=f?f>!x6g!&/W:!#=?W7}!wa+7}!|xHaQ!,c,&!#qd$!s8$oQ1cf1!#qv2!|i+fp!#Qt$!ss$!#=U~!#=Uz!vwU!#xQ9!'tgQ5|!#M|'O7S>G!ws+>G!wsSj!ws4j!ws9ep!$:T$!ss$!#BJ~!#BJ}!#4|T4T!#}T+T!#4$P!w'%N!,L/$!w&,N!,L&$!#4&:lp+01dp+01L!#3~~f;f<!w6~!%3\G!%S7+iO3!%34$>H!%S::!%c<f!|qC;3Q9y!#:9O!s[%!#H4$>0!#@;&u!#H4%!#@:K!#H0-!s+$!%b5N1!#{[$Q1Qf!'~_$!%GZ&2!#sk$f!&SR-3?!%bP-!#E]+!#I0:!s+$!%b7M!#IW+afrp+01IO!,YF$!#Z4xR!$j?%v!s+$u!s2-v!s>1012vQ!#~l%u!$#S$!$;4;|!$%#%!$:S7}!sc%!$:;5~!s]/0Q<zQ!$'<,=7!s^%!$'#'=:!s7%!s4&;!$%n,!s:'9!s:$S>I!s7'=!$&h,g04KQ!$&;+>I!y&'!$&;&=>!$'f$=?!sW%S>JQ=A!sC'B!t&&K!tA&>KQ=D!t$+L3!$%NC!s+%!#ll$3Q>J!y,$!yW%kQ=FQ=G!#<j~!#<jW>D!#Kaj!%;7%j!#KSO>FQ2p!}Q,!}:&3!#K>:gf!$x8$!#8T~!t\%p!#}3/3g04<P!$,u/Xp!#]ZC!$L=,!$,uLRO2S>L!$,uCXO2S>MO2S>NQ=Q!$,]3=_O2S>O!$,B:=J!$,,FY!$18,>PO2S>Q!$,0JWO2S>R!$,0?!&N<$>S!$,0aP!$,0&>T!$,0IZO!$##->UO2S>V!$,09<e!$,0/F!$^+,>Wg04>2S>!$e_%g04>!'I1$B!#3w%!$[&LTO!$QaDZO!$Qa/=!+wE$S>Y!$3J@^O!$uIVY!wc%Z!y=G[!$uLVYO!$Qa@XO!$Qa[>L!$QWN\O!$QWF!xv2H!$3$F!wE$!~v$!$2O$!$2p3!{l%9Q2!,=H'!w|+WO2!%k>$Tf1Q<cp!%0b+0O!&l0&HQ!-]L&p+01P!$YQ$a!&I9$!s80!-8,$0O2S>[!sH$!-^l'p!#4m'!%=c$]!s7,!v'%!s$%i2x2m'pB012x!$\T%4Q>RQ>X!{VZS!{V7>ZQ>T!{3A]!}q1\O2S>]!{9;>N!z|GZ!z|Q3=!zu@W!zuT>Y!zgJ[!zgWG!zgGWp!#:Z&!$Qn$!zg8U!zg/<s!&;I%Q3=!z]&!$`O$!z]<O!z]4!s8+!zS7!#<=$!zS-!s7%!zS/!zM%fFQ!&u@$6tQ>W!uZ=!&Hy$p!#=O'!uZ8TO9S>^!}F7!$@U$>_p+01RQ>R!uk&!#=x$fF!uk:NfFO3S>`!un0!s;&a!}P,FO2S>b!u{5!#?5$fF!u{+!s7%!tY%cO2S>dO2S>eO2Q!$=w5!u?%!u%:Q>O!$=wAR!$=w+>MQ55Q>SQ>V!$=w&I!$=w+>R!$=w+>Q!t1-!$=w@F!%G4'!#xn%\!%7x-!$B4,O1S>fO!%GI'>Q>]!we0!&Lj$!#K'%8!%p?&!#h[%!#KP$!s[5!tE,]!tE'!-3A-O1S>g!z#&!t#%<!$,r3_!$C20\!#4A$hQ!$?h+_!tM'3Q>\!$?MB[!sk%3S>!$u6%13fWQ>iO3S>jeS>kQ>j!$?M+Z!$?M+_O1O1S>!-84$!sB&Q!$<I+!#3:-S>m!$?MCZ!si%2!$?M&ZO2Q>l!$?M7!tH&nO!$?MX_O1Q>n!$?MD_!uC-2!$?M,_!uK$!$?M'EO4S>oQ>m!#Mn%`!$?M1`!wg%p!$?MN!|K$^f[!$?M,^!vo-3O2S>qO1S>r!$?M+>q!t7%s!#O,Y=kQ=lf0!$<K/k!$=h~!$=h:\!$=h/>tQ>t!$=h,_Q=_O3eQ>hQ!$=c+\!$=c/>O!}&:\O1Q2!'4n&3ep+01Yf0O6p+01Uf<!%Bp%!sg$>_!$=P/!%4B%!s3&!s8%!$1n'>!sD+Q>RQ>R!$8`5>PQ1OQ=^Q!|^%!yF3!y4+>rQ!x/\!#T6~!#T6$>D!#SdSQ1Qf2!$\u0!#Sl;hf@p+01T!#Sl~!y;,QQ<c!xR0P!xR/P!s8%3eQ=qQ=sQ=tQ=uQ=vQ=wQ=xQ=yQ!$?]'>!$81+>!$81%Q=|Q>!$KU$3eQ!$?;'>S!sP,!$9q,3TQ=~!sV'!$?66>U!#Bm+S!$?8$!y^}!&;iJ;pQ>H!%r2&9`!#gE,!&wcD!$?z@x!#Zo/!z^C!&wXa3uQ;3Q:h!#h9O!$Am$!&uE+!&uA~!&uA,ZQ13!#gh,3Q!%i='!%i3'8!#Hr%!sR%4Q:j!%_e-9f!#hM,:jO!%i?8!&<|cp!#hF&bp+01iQ2sf?f!&:~$!&hx~!~:,V!#O',sQ>2!|k0>3Q>4Q!$JF3Q>5!}j->6Q>7Q>8Q>9Q>:Q>;Q><Q>=Q>>Q>?Q>AQ!$>g$Q:<Q>`Q>efH!s1$aQ>dfG!s1$bQ>cfN!&4G4!#:&,!#>-'[p+01ZfWO4S>u!#P/'!#;K,vQ>f!&4g%!#H|-!#66$TfGO5Q1]!s4&!#Kk'7!#Ek&!sv%p!$b|&3!sk1!tk6]!tk/\!tp$fXO4S>w!#Yr'!tk-x!#Gf+!u'-O1O5S>yf0!tl&Q>y!'y9,6!#GW5!tcF>wQ>xQ>gO5S>z!tZ'!#Va${!t6+zQ>{!t7+<Q:<!s~/>uQ>v!#LJ%!s3%O2!$By+F!$By9>uO2Q>vO3O4Q>bfCfNO4f@O4!u'D\O1!t4%Q2:O5S>|!tL/|!tL$O2!#?p0Sfz!s/%Tf=O6!#Sq&O4O4!#g+ZQ>WO<eO4i2y2E!#CV$y!s+$!#qaGn0112c01!%8y$f0!#D@%!sJ%cOBi2z3sf!#5C$zOB!s-%i2{5EfrF!sR%{i2|5Eob!s5&|i2}4Lob!s4%}i2~3SR!s3%~i304OBT!s4$30i313L!sz%!-tQ$31i324OUT0!s4$2!s+/i332m!s>%3i343WMf!s3$4i353MU!s3%5i363dSC!s3$6i379diet_hull!s9$7i383dHd!s3$8i393dH!s@%9i3:3dHa!s3$:i3;2MI!s2$;!tM%!+1@&Q9KO3!%`}+Q9Ag04SCf6f8O2O6!&k|%zOBi3<4sfE!u$%!s<&i3=3SOK!s9$=Q7[g04iLQ7ZQ!+cR$!+`a/!+`R'8XQ!+_o]!%'K~!%'K~!%'K~!%'K<g04k8!v<$xO2Q2eQ!%':P!&/@&!%':~!%':Ug04k[Q38O1Q!%'2,38O!%'2~!%'26F!%'2:!%en$fJfNfO!+b0%!%'%w!s+$i!}_$!#4y%!#5%'3>2!+bF$3>Q5ag04U4Q5_f1!+}m$uQ1LQ5uQ6UO3e!sZ,?2RVpB013?i3@2RD!s2$@!#}i$n21!#}g$1012!#}p%!s^$n!t4$!#5G'A3RF!uQ$3A!+<O/ffefd!-3C$f`!-r[$O;S>}Q4v!,sh+3zO2S>~!#_]=f`!,s`1Q=|Q23fdfhfffe!#c93fiO9S?0O1O2!,t'1Q=~Q!s?%O2!#Ba2!s>+!,t1,Q>5!s>&!,t4+_!,t42gO2S?1f^f]!,t4I[!%BL-e!vP&>}!#e{6?0Q25Q>~f`f_Q!t3%f[O=O3ei3B3XN!}J$3Bi3C3XNi!s3$Ci3D3XAs!s3$Di3E3XSt!s3$Ei3F3R31!xQ$Fi3G4Bwin!s4$G!x_'0!x_6012ui3H4Wle!sT%H!sT+1!sT;I4Whas!sT$I!sTEJ2XO!sR$J!sR?!#>1&3;i3K3OUT!s3$K!u1=i3L5E!/EZ$013Li3M4Eob!s4%Mi3N4Efr!s4%Ni3O4Rf!v+&Oi3P2Rb!s2$Pi3Q2Rh!s2$Qi3R2SR!s2$Ri3S3OB!tR%Si3T3Lo!sX%Ti3U2Hk!s2$Ui3V2Hc!s2$Vi3W3Hol!s3$Wi3X2Ho!s2$X!s+$4!s+$5i3Y4G!w]'Yi3Z2HM!s2$Zi3[2HS!s2$[pB!/3H~2?i3\2IHpB013!#8#$@!'>e'@o").
Qed.

Lemma ff_opc2 : forall k fr ob out cnt hold bits fin frF obF outF (x7 x21 x26 x27 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono psegs me m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt psegs (opc_post 0x1fc94 hold bits fin frF obF outF x7 x26 x27 me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) 0x1fc7c (wz (ffrom X fr)) x7 x21 (wz cnt) x26 x27 m).
Proof. intros k; induction k as [|k IH]; [intros; lia| opc_tac IH]. Qed.

Lemma ff_opc3 : forall k fr ob out cnt hold bits fin frF obF outF (x7 x21 x26 x27 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono psegs me m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt psegs (opc_post 0x1fd90 hold bits fin frF obF outF x7 x26 x27 me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) 0x1fd78 (wz (ffrom X fr)) x7 x21 (wz cnt) x26 x27 m).
Proof. intros k; induction k as [|k IH]; [intros; lia| opc_tac IH]. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition opp_post (hold bits fin : Z) (obF : arr) (outF : Z) (x1 x26 x27 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x21 m',
    ms' = FFL X s c r (mkF fin outF hold bits 0 0 0 (FOut 0) obF) 0x1fcb8 x1 (wz (il_Aw (ix_L X) + is_wnext s)) x21 (wz (il_Aw (ix_L X) + is_wnext s)) x26 x27 m'
    /\ munch (ffW X) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ CPM X c obF outF m' /\ OBT obF outF.

Lemma ff_opp : forall k i ob out cnt hold bits fin obF outF (x1 x21 x25 x26 x27 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono psegs me m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out (FWin i) cnt -> i + cnt = is_wnext s -> is_wnext s < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FWin i) ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt psegs (opp_post hold bits fin obF outF x1 x26 x27 me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) 0x1fca0 x1 (wz (ffrom X (FWin i))) x21 x25 x26 x27 m).
Proof.
  intros k; induction k as [|k IH]; [intros; lia|].
  intros i ob out cnt hold bits fin obF outF x1 x21 x25 x26 x27 me m HS [OUT MI] Gwin MUf WMf Ho Hol Hc Hk Lob OBT SR Hi Hwn Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31). ix_open XO. unfold FFL, ff_sp. cbn [f_hold f_in f_out f_bits].
  pose proof (ffrom_range X s out (FWin i) cnt HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold ffW in MUf.
  assert (NWB : is_window_blk s <> None) by (cbn in SR; exact (proj1 SR)).
  assert (EWA : win_addr (ix_L X) (is_window_blk s) = il_Aw (ix_L X)) by (destruct (is_window_blk s); [reflexivity| exfalso; apply NWB; reflexivity]).
  pose proof (xo_win _ XO (Whas NWB)) as XW. cbn in SR.
  rewrite EWA. rewrite (wrap32_id (is_wnext s - 1)) by lia. unfold ffrom at 1. cbn [faddr].
  cp_load HS OUT Gwin MUf WMf OBT SR (FWin i) ob out cnt (il_Aw (ix_L X) + i) RV.
  set (v0 := fval (is_window s) ob (FWin i)) in *.
  zs.
  cp_store OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out (FWin i) cnt SR ltac:(lia)) as SR1. cbn [from_succ] in SR1.
  assert (Lob1 : arr_len (arr_set ob out v0) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob).
  assert (EobF1 : obF = cblit (is_window s) (FWin (i + 1)) (arr_set ob out v0) (out + 1) (Z.to_nat (cnt - 1)))
    by (subst obF v0; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  do 3 zs. br_cases K.
  - eapply evt_eq; [| eapply (IH (i + 1) (arr_set ob out v0) (out + 1) (cnt - 1));
      first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
  - assert (E1 : cnt = 1) by lia.
    apply evt_done; unfold opp_post; do 2 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2|].
    split; [exact MUf|]. split; [exact WMf|]. split; [assumption|].
    rewrite EobF1, EoutF, E1. change (Z.to_nat (1 - 1)) with 0%nat. cbn [cblit].
    split; [split; [exact OUT| assumption]| exact OBT1].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma ff_do3t : forall ob out len dist hold bits fin obF outF (x1 x7 x21 x25 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono psegs me m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 0 <= len <= 2 -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> 1 <= dist <= out -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out - dist)) ob out (Z.to_nat len) -> outF = out + len ->
  evt psegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin (out + 2) hold bits 0 0 0 (FOut 0) ob) 0x1fcf4 x1 x7 x21 x25 (wz len) (wz dist) m).
Proof.
  intros ob out len dist hold bits fin obF outF x1 x7 x21 x25 me m HS [OUT MI] Gwin MUf WMf Ho Hol Hlen Lob OBT Hd Hd32 Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31). ix_open XO. unfold FFL, ff_sp. cbn [f_hold f_in f_out f_bits].
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold ffW in MUf.
  assert (SR : srcn s out (FOut (out - dist)) len) by (cbn; lia).
  zs. br_cases K0.
  - (* [comment removed for export] *)
    assert (E0 : len = 0) by lia.
    do 2 zs. apply evt_done; unfold w3_post; do 7 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2|].
    split; [exact MUf|]. split; [exact WMf|]. split; [assumption|].
    rewrite EobF, EoutF, E0. change (Z.to_nat 0) with 0%nat. cbn [cblit]. rewrite Z.add_0_r.
    split; [split; [exact OUT| assumption]| exact OBT].
  - zs.
    cp_load HS OUT Gwin MUf WMf OBT SR (FOut (out - dist)) ob out len (il_NO (ix_L X) + (out + 2) + - dist + -2) RV.
    set (v0 := fval (is_window s) ob (FOut (out - dist))) in *.
    cp_store OUT LOB ob out v0 RV.
    pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
    zs. br_cases K1.
    + (* [comment removed for export] *)
      assert (E1 : len = 1) by lia.
      do 2 zs. apply evt_done; unfold w3_post; do 7 eexists.
      split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2|].
      split; [exact MUf|]. split; [exact WMf|]. split; [assumption|].
      rewrite EobF, EoutF, E1. change (Z.to_nat 1) with 1%nat. cbn [cblit]. subst v0.
      split; [split; [exact OUT| assumption]| exact OBT1].
    + assert (E2 : len = 2) by lia.
      pose proof (srcn_succ s out (FOut (out - dist)) len SR ltac:(lia)) as SR1. cbn [from_succ] in SR1.
      do 2 zs. rewrite zb_lxor_ones by lia.
      cp_load HS OUT Gwin MUf WMf OBT1 SR1 (FOut (out - dist + 1)) (arr_set ob out v0) (out + 1) 1
              (18446744073709551615 - dist + (il_NO (ix_L X) + (out + 2))) RV0.
      set (v1 := fval (is_window s) (arr_set ob out v0) (FOut (out - dist + 1))) in *.
      cp_store OUT LOB (arr_set ob out v0) (out + 1) v1 RV0.
      pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
      zs. apply evt_done; unfold w3_post; do 7 eexists.
      split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2|].
      split; [exact MUf|]. split; [exact WMf|]. split; [assumption|].
      rewrite EobF, EoutF, E2. change (Z.to_nat 2) with 2%nat. cbn [cblit from_succ]. subst v0 v1.
      replace (out + 2) with (out + 1 + 1) by lia.
      split; [split; [exact OUT| assumption]| exact OBT2].
Qed.

(* [comment removed for export] *)
Lemma ff_do3l : forall k ob out len dist hold bits fin obF outF (x1 x21 x25 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono psegs me m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> len <= 3 * Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> 1 <= dist <= out -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out - dist)) ob out (Z.to_nat len) -> outF = out + len ->
  evt psegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin (out + 2) hold bits 0 0 0 (FOut 0) ob) 0x1fccc x1 (wz (1 + - dist)) x21 x25 (wz len) (wz dist) m).
Proof.
  intros k; induction k as [|k IH]; [intros; lia|].
  intros ob out len dist hold bits fin obF outF x1 x21 x25 me m HS [OUT MI] Gwin MUf WMf Ho Hol H3 Hk Lob OBT Hd Hd32 Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31). ix_open XO. unfold FFL, ff_sp. cbn [f_hold f_in f_out f_bits].
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold ffW in MUf.
  assert (SR : srcn s out (FOut (out - dist)) len) by (cbn; lia).
  zs.
  (* [comment removed for export] *)
  cp_load HS OUT Gwin MUf WMf OBT SR (FOut (out - dist)) ob out len (il_NO (ix_L X) + (out + 2) + (1 + - dist) + -3) RV.
  set (v0 := fval (is_window s) ob (FOut (out - dist))) in *.
  cp_store OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out (FOut (out - dist)) len SR ltac:(lia)) as SR1. cbn [from_succ] in SR1.
  (* [comment removed for export] *)
  cp_load HS OUT Gwin MUf WMf OBT1 SR1 (FOut (out - dist + 1)) (arr_set ob out v0) (out + 1) (len - 1) (il_NO (ix_L X) + (out + 2) + (1 + - dist) + -2) RV0.
  set (v1 := fval (is_window s) (arr_set ob out v0) (FOut (out - dist + 1))) in *.
  cp_store OUT LOB (arr_set ob out v0) (out + 1) v1 RV0.
  pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
  pose proof (srcn_succ s (out + 1) (FOut (out - dist + 1)) (len - 1) SR1 ltac:(lia)) as SR2. cbn [from_succ] in SR2.
  replace (out - dist + 1 + 1) with (out - dist + 2) in SR2 by lia.
  (* [comment removed for export] *)
  cp_load HS OUT Gwin MUf WMf OBT2 SR2 (FOut (out - dist + 2)) (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) (len - 1 - 1)
          (il_NO (ix_L X) + (out + 2) + (1 + - dist) + -1) RV1.
  set (v2 := fval (is_window s) (arr_set (arr_set ob out v0) (out + 1) v1) (FOut (out - dist + 2))) in *.
  zs.
  cp_store OUT LOB (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2 RV1.
  pose proof (obt_step _ _ v2 OBT2 ltac:(rewrite !arr_len_set; lia) RV1) as OBT3.
  set (ob3 := arr_set (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2) in *.
  assert (EobF3 : obF = cblit (is_window s) (FOut (out + 1 + 1 + 1 - dist)) ob3 (out + 1 + 1 + 1) (Z.to_nat (len - 3))).
  { subst obF ob3 v0 v1 v2. replace (Z.to_nat len) with (S (S (S (Z.to_nat (len - 3))))) by lia. cbn [cblit from_succ].
    replace (out - dist + 1 + 1 + 1) with (out + 1 + 1 + 1 - dist) by lia. replace (out - dist + 1 + 1) with (out - dist + 2) by lia. reflexivity. }
  assert (Lob3 : arr_len ob3 = Z.of_nat (length (ix_rest0 X))) by (subst ob3; rewrite !arr_len_set; exact Lob).
  clearbody ob3. clear OBT OBT1 OBT2 SR SR1 SR2 EobF RV RV0.
  do 2 zs. br_cases K.
  - eapply evt_eq; [| eapply (IH ob3 (out + 1 + 1 + 1) (len - 3) dist);
      first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF3 | exact OBT3 | exact Lob3 | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
  - eapply evt_eq; [| eapply (ff_do3t ob3 (out + 1 + 1 + 1) (len - 3) dist);
      first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF3 | exact OBT3 | exact Lob3 | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
Qed.

(* [comment removed for export] *)
Lemma ff_do3 : forall ob out len dist hold bits fin obF outF (x1 x7 x21 x25 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono psegs me m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> 1 <= dist <= out -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out - dist)) ob out (Z.to_nat len) -> outF = out + len ->
  evt psegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) PC_FF_OUT x1 x7 x21 x25 (wz len) (wz dist) m).
Proof.
  intros ob out len dist hold bits fin obF outF x1 x7 x21 x25 me m HS [OUT MI] Gwin MUf WMf Ho Hol H3 Lob OBT Hd Hd32 Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31). ix_open XO. unfold FFL, ff_sp, PC_FF_OUT. cbn [f_hold f_in f_out f_bits].
  unfold ffW in MUf.
  do 3 zs.
  eapply evt_eq; [| eapply (ff_do3l (Z.to_nat len) ob out len dist);
      first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF | exact OBT | exact Lob | lia] ].
  eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
Qed.
End W3.
