(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_tr_cb3 Z_tr_scan1 Z_tr_st1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_tr_st12 () := KReplay.lz_vm "#$-qI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1P6Z_drep4dlay00!t-tZ<DeflateState=d!s3%_state!t=~!t=%7tree_id00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!t-=N02!sD=8positive!sKI3!tx<6option00C!vqt6ZIface3arrC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!uFG1!t|tP9Z_tr_emit2EMC!x$@7Z_to_bv!vs25Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!t-A;bv_unsigned!sp<3pow!yT>Z02!vBs3Lib3Mem7mem_inv!t-w5Image5psegs!t-xFrame5munchK!{z;4list02!|B<4prod!}r/!sF8!zbv!#6r%5dl_As!y0=add!tJ~l_Ab!vYB1!x%~wmono!#4[t5Trees>send_tree_loop!t5u9SendModel4upd4!}w@1C!#9U;fst!uy{;!ut$counts!tO=snd!v;~l<!wN,ok!#6e73and!#6f=2le!sB>t!#7`8or00C!t;8not!{9w4Exec3evt!#:mzst12<st_trip_pos!u<x6MState2MS!u=u8!u='3stRK!#@SB!#;9s6Common8PropExec7seg_rom!y<88eq_ind_r!sD86!sD%!#9K<bool!{8>3eqb!y=~2>!~V-_nz!vh~!vh$5v_xor!ud<4lxorK!#B>:!#9Vw7ZBridgeBinr64!#B_'_lit!t=~e6zr!t1$4!v$&9micromega9SatDivModCZ_mod_nonneg!s,&!vY<>pow_pos!sN&!#5A74True!z'>:pow!sf9!zo,:comparison!sp>7!sL%eI!uV5:ZM!s1';!s\%!vy$!#Mm=!#?D$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eK!~L@uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_soundK!#7r@1!sxA=!sx0C!zt<4find!#SG@3Sem5alu64K!sN@5Instr5aluop06!#;s~Exec7alu_xor!#6<v8StepFast;sf_evt_step!#K<|3mkRK!#ZlC1!#U,@D!#V5%_obligation_1!wwHinstr0:K!#Y<G4tree02!sSO1!#B8C1!z?;?!s<2>!t,$!sE+:fetch_wor!|<C2!t0Z8is_ecallI!vhM0!#\~ADecodeC:d!s-$_any!{&~st8sf_congTK!uyY>machine_result01I!snY=!sn'!#e<%!#3#~Exec7v_sltiu!|EA9bv_!#^JBb2z!sC=ltb!#`^Abv_wrap!#Cm~7zr_l!#5cy!t2';!vn&_b2z!#8WM5!#etH4sext!y%~!y%$9alu!u;%!#5oM8!td~!td$6v_subw!y\A8bv_s!y]$!zH<sub!#Ji~6zr_b2z!#>jH32!y9N2!szFlow3!#T/~!wP%w!wP$!y3N=!y3~!y3'xori!t5~!t5$8!#B+%i!urN3!#:U~!#:U'!#A,A6bv_!#h`u!tY07sf_btg!#_-~28st_latch!#Q5?1K!#b9:2!s@<1!#g,?!x3t1P:!uK%can19!#[8%mn!#PVE!tY~!tY/x!x5~2=!#]~-0!~{~!~{'addi!#6=D2w0!|0w4StepD!#]b'!#KH&add!#8LM1!#52~!#52'addi!zBF6!#UjH1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma st_step_keep : forall f X t mc n prevlen nextlen count mx mn,
  1 <= mn -> n <= mc -> count + 1 < mx -> nextlen = Len X t (n + 1) ->
  send_tree_loop (S f) X t mc n prevlen nextlen count mx mn = send_tree_loop f X t mc (n + 1) prevlen (Len X t (n + 1)) (count + 1) mx mn.
Proof.
  intros f X t mc n prevlen nextlen count mx mn Hmn Hn Hc E. rewrite send_loop_S by exact Hmn. cbv zeta.
  rewrite (proj2 (Z.leb_le _ _) Hn), (proj2 (Z.ltb_lt _ _) Hc), (proj2 (Z.eqb_eq _ _) E). reflexivity.
Qed.

Lemma st_step_emit : forall f X t mc n prevlen nextlen count mx mn,
  1 <= mn -> n <= mc -> (mx <= count + 1 \/ nextlen <> Len X t (n + 1)) ->
  send_tree_loop (S f) X t mc n prevlen nextlen count mx mn
  = send_tree_loop f (sbs_run X (st_calls X mn nextlen prevlen (count + 1))) t mc (n + 1) nextlen (Len X t (n + 1)) 0
      (fst (tree_counts nextlen (Len X t (n + 1)))) (snd (tree_counts nextlen (Len X t (n + 1)))).
Proof.
  intros f X t mc n prevlen nextlen count mx mn Hmn Hn Hc. rewrite send_loop_S by exact Hmn. cbv zeta.
  rewrite (proj2 (Z.leb_le _ _) Hn).
  replace ((count + 1 <? mx) && (nextlen =? Len X t (n + 1))) with false.
  2:{ symmetry. apply andb_false_iff. destruct Hc as [Hc|Hc]; [left; apply Z.ltb_ge; exact Hc| right; apply Z.eqb_neq; exact Hc]. }
  destruct (tree_counts nextlen (Len X t (n + 1))); reflexivity.
Qed.

Lemma st_ok_keep : forall P f X t mc n prevlen nextlen count mx mn,
  n <= mc -> count + 1 < mx -> nextlen = Len X t (n + 1) ->
  send_tree_ok P (S f) X t mc n prevlen nextlen count mx mn -> send_tree_ok P f X t mc (n + 1) prevlen (Len X t (n + 1)) (count + 1) mx mn.
Proof.
  intros P f X t mc n prevlen nextlen count mx mn Hn Hc E H. cbn [send_tree_ok] in H. cbv zeta in H.
  rewrite (proj2 (Z.leb_le _ _) Hn), (proj2 (Z.ltb_lt _ _) Hc), (proj2 (Z.eqb_eq _ _) E) in H. exact H.
Qed.

Lemma st_ok_emit : forall P f X t mc n prevlen nextlen count mx mn,
  n <= mc -> (mx <= count + 1 \/ nextlen <> Len X t (n + 1)) ->
  send_tree_ok P (S f) X t mc n prevlen nextlen count mx mn ->
  sbs_ok P X (st_calls X mn nextlen prevlen (count + 1))
  /\ send_tree_ok P f (sbs_run X (st_calls X mn nextlen prevlen (count + 1))) t mc (n + 1) nextlen (Len X t (n + 1)) 0
       (fst (tree_counts nextlen (Len X t (n + 1)))) (snd (tree_counts nextlen (Len X t (n + 1)))).
Proof.
  intros P f X t mc n prevlen nextlen count mx mn Hn Hc H. cbn [send_tree_ok] in H. cbv zeta in H.
  rewrite (proj2 (Z.leb_le _ _) Hn) in H.
  replace ((count + 1 <? mx) && (nextlen =? Len X t (n + 1))) with false in H.
  2:{ symmetry. apply andb_false_iff. destruct Hc as [Hc|Hc]; [left; apply Z.ltb_ge; exact Hc| right; apply Z.eqb_neq; exact Hc]. }
  destruct (tree_counts nextlen (Len X t (n + 1))); exact H.
Qed.

(* [comment removed for export] *)
Lemma tree_counts_0 : forall c, tree_counts c 0 = (138, 3).
Proof. reflexivity. Qed.
Lemma tree_counts_nz : forall c n, n <> 0 -> tree_counts c n = (if c =? n then 6 else 7, if c =? n then 3 else 4).
Proof. intros c n H. unfold tree_counts. rewrite (proj2 (Z.eqb_neq _ _) H). destruct (c =? n); reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Definition st_trip_post (L : dlay) (s : deflate_state) (t : tree_id) (T mc n1 nextlen' : Z) (f : nat) (R : deflate_state)
    (ra sp gp tp s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists s6 s7 s8 wbb PB' PD' BB' BV' prevlen' count' mx' mn' pcx m',
    ms' = MS (stR L T (mc + 1) n1 nextlen' ra sp gp tp (wz prevlen') (wz count') (wz count') (wz mx') (wz mn') (wz prevlen') s6 s7 s8 s9 s10 s11)
             F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (Wem L) m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
    /\ EM m' L s PB' PD' wbb (wz BV') /\ bv_unsigned wbb mod 2^16 = BB' mod 2^16
    /\ R = send_tree_loop f (upd4 s PB' PD' BB' BV') t mc n1 prevlen' nextlen' count' mx' mn'
    /\ send_tree_ok 65536 f (upd4 s PB' PD' BB' BV') t mc n1 prevlen' nextlen' count' mx' mn'
    /\ 0 <= BV' <= 16 /\ 0 <= PD' /\ 0 <= count' < mx' /\ (mx' = 138 \/ mx' = 6 \/ mx' = 7) /\ (mn' = 3 \/ mn' = 4)
    /\ -1 <= prevlen' <= 15
    /\ ((pcx = 0x1caa0 /\ n1 <= mc) \/ (pcx = 0x1cf44 /\ n1 = mc + 1)).

(* [comment removed for export] *)
Lemma st_latch : forall (L : dlay) (s : deflate_state) (t : tree_id) (T mc n1 nextlen' : Z) (f : nat) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV prevlen' count' mx' mn' : Z) (wbb : word)
    (ra sp gp tp s1 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv psegs m ->
  munch (Wem L) m0 m -> wmono psegs m0 m ->
  R = send_tree_loop f (upd4 s PB PD BB BV) t mc n1 prevlen' nextlen' count' mx' mn' ->
  send_tree_ok 65536 f (upd4 s PB PD BB BV) t mc n1 prevlen' nextlen' count' mx' mn' ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= count' < mx' -> (mx' = 138 \/ mx' = 6 \/ mx' = 7) -> (mn' = 3 \/ mn' = 4) -> -1 <= prevlen' <= 15 ->
  0 <= n1 <= mc + 1 -> mc + 1 < 2^31 ->
  evt psegs (st_trip_post L s t T mc n1 nextlen' f R ra sp gp tp s9 s10 s11 F fc m0)
      (MS (stR L T (mc + 1) n1 nextlen' ra sp gp tp (wz prevlen') s1 (wz count') (wz mx') (wz mn') s5 s6 s7 s8 s9 s10 s11) F (wz 0x1ca94) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HBB MI MU WM ER OK RBV RPD Rc Rmx Rmn Rpl Rn Rmc. unfold stR.
  zs2. zs2. zstep. br_cases_s K.
  - apply evt_done. unfold st_trip_post, stR. exists s6, s7, s8, wbb, PB, PD, BB, BV, prevlen', count', mx', mn'. do 2 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact EMH|]. split; [exact HBB|].
    split; [exact ER|]. split; [exact OK|]. split; [exact RBV|]. split; [exact RPD|]. split; [exact Rc|].
    split; [exact Rmx|]. split; [exact Rmn|]. split; [exact Rpl|]. right. split; [reflexivity| lia].
  - apply evt_done. unfold st_trip_post, stR. exists s6, s7, s8, wbb, PB, PD, BB, BV, prevlen', count', mx', mn'. do 2 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact EMH|]. split; [exact HBB|].
    split; [exact ER|]. split; [exact OK|]. split; [exact RBV|]. split; [exact RPD|]. split; [exact Rc|].
    split; [exact Rmx|]. split; [exact Rmn|]. split; [exact Rpl|]. left. split; [reflexivity| lia].
Qed.

Lemma st_tail : forall (L : dlay) (s : deflate_state) (t : tree_id) (T mc n1 curlen nextlen' : Z) (f : nat) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV pcx : Z) (wbb : word)
    (ra sp gp tp s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv psegs m ->
  munch (Wem L) m0 m -> wmono psegs m0 m ->
  R = send_tree_loop f (upd4 s PB PD BB BV) t mc n1 curlen nextlen' 0 (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  send_tree_ok 65536 f (upd4 s PB PD BB BV) t mc n1 curlen nextlen' 0 (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= curlen <= 15 -> 0 <= nextlen' < 65536 -> 0 <= n1 <= mc + 1 -> mc + 1 < 2^31 ->
  ((pcx = 0x1cb64 /\ nextlen' <> 0) \/ (pcx = 0x1cf38 /\ nextlen' = 0)) ->
  evt psegs (st_trip_post L s t T mc n1 nextlen' f R ra sp gp tp s9 s10 s11 F fc m0)
      (MS (stR L T (mc + 1) n1 nextlen' ra sp gp tp (wz curlen) s1 (wz 0) s3 s4 s5 s6 s7 s8 s9 s10 s11) F (wz pcx) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_tr_st12 ()) [] "#&//p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g001PS10g003?g004hS11Q!s%-g005FQ!sG$5eS12g006HS13g006fS14Q!s%1g007KS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g0080S1=Q12Q13Q17O1O1O1pB1000S1>g008R!t[/Q1<!s%Mg009oQ!tx$:[S1?!to$!tg&@O1S1AQ1<O2!tK'!tk$BO1S1CQ!tI$;@f0fQfPfFfEfAg00<_S1DQ1;fCO2O7g00=ES1E!vB%=_S1Fg00>?S1GQ1;fBO2g00>iS1Hg00?FS1I!tO/JQ1IQ!v4%KO2S1LO2Q1FfEQ1LO2O3g00?dg00ADS1Mf2!sr$Bdg00DDS1Ng00DdS1O!v3%O2S1Pg00EDS1Q!w{+EdS1RfTO1g00GCS1SQ!s5%Q!tV&4Q!v0&!s++!th&T!wK%!s$&2O4Q1NQ1PQ!t&'Q!sq1?!st-!s%/!s8%!w-$U!t#%V!t#0!t'$Q!te7!tk8!sj&W!sj5!to4g00G`S1X!s}%SQ!s0'!t/2!s%5:!t'4!s$$S1YO2O4g00I?S1ZQ1PO1O3O3O3fJf3!wr$I_Q1MfKf4O3Q1EQ10fMg00K?S1[fNg00LfS1\fUfKfJfIfHO5fTfR!yr$Og00NGS1]g00NeS1^!u:+OBS1_fPfOO2S1`!t5$PfS1a!wL'`O3O:!s=$QCS1bQ1YfOQ1\fVfL!t6%O5fUfS!t6%Q1]Q!t&'Q1_fQfPO2S1cO3Q!sx,cO3O;g00RlS1dg00SGS1eQ1]fJO2Q1efJQ1KO2!s2$Q1]fMO2Q1d!s3&TO2S1fQ1efT!y,'?!yl/gO1S1hO1S1i!si%dQ1fg00ScS1jfTQ!w&$!sv-W!tA%WQ1SfX!sx$5!x[$!sK$jQ1SfY!s<,Q1HQ!|`&?Q!t4%kO1S1lO2S1m!|K$T?S1n!t,$EQ11fO!{m44!zw1?!sA1!u5$o!uA%pO1S1qO1S1r!y9,sO1S1t!yK/u!wb$TYS1v!tC&WQ1]O3S1w!u&%!tZ7!|V/!s52p!t%,x!s1,y!s1,zO3Q1w!v@%!ua-PQ1uO3Q!tT+X!tT&{!tT1PQ!sg%{!vM$U2S1|Q1Mg00VOS1}f`f_f^f]f\f[fYfXfWfOfNfMfLfDfCfBfAf@fVOCg00X8S1~g00YVS20f`f]Q1Sf\!ws,!sg$!sc&Q!#6N$ZO2fK!s2%Q1]O2S21!|7%fGfFfE!t1%OEfA!sV&QO2f@g00[5S22Q1<O1S23f?g00[WS24Q1MO1O7O3f0!uV,Q!u}2Y!u}%25!u}1R!sM2Z!sM&6O1Q!v0$Q1}fbfa!v/+[fZfY!~%%fN!t|,fXOCQ1~Q20fbf_Q1Sf^!uy-]f[!sY'!uI&\O2fMQ21!}s'!ur,OEfC!sK&SO2fBQ23fAQ!u\-S27f0!t}&TQ!z6&]?S28!~4$u!s+$!uF'^!uF&9!uF/ffefdfc!uN$!uL%UfTfSfR!tX-\!uF+ffcQ1Sfb!uF-af_!sY'!ty&`O2S2:fQQ21!v9&M!uQ,OEfG!sN&1O2fFQ23fE!uI1;!#>C$i203pcxpB0120!u<,]!u<&<O1g00]]S2=Q1PQ1_f_f^O2!s2$EQ10f]Q1[f^Q1\fe!wp&XO5S2>fd!x3'!#5p-f0O3S2?!#5i'!s6%@O:O3i211p!tU$1f>!#9a-^9S2A!s1&YS2B!tP%S2C!v=$TO1S2D!s1$gO1S2En010!s#$20000Q!sa$Q!sS&!#6+'2F!s6$6O1S2G!sX1O4S2Hg00_6S2I!ws$0O3O6!ue&\Q1[f]Q1\fd!uc%fWO5S2Jfc!zp'!#8W/2H!#8N-2H!#9H$Q!vk+`f_!vk&bQ1Yf_Q1\ff!~a$ZfYO5S2Kfe!yM&`Q1]Q2?Q2@O;!vE4!u]'B!sx%S2LQ2DQ!v';LQ2FQ!un7MQ2I!u<$1!ui%!tc$^Q!x<;Q2M!uU0MO3O;Q28!#DI$`a!z@&aO2S2NQ2:O2Q1<!vg$<f0!sC%g00bGS2Ofb!sM%PO2S2QO3i221b!u]$2!sw$1f!t4%E!sh$DQ1;Q2Of0Q1G!s1$NO2S2RO2O2Q!sd%31z!sd$3!sd&`!sd6bf0!sX+!sS%g00beS2S!sM0af`O2O2S2TO2!t>':O2S2Ug00c?S2Vf`g00dnS2W!s0$fQS2XfZQ1LO2S2Y!#<^%Z!#=m&!s>&Z!s4'Ff\!#Ej$2!}H%!#Hk%2[Q2X!t>%fXO2S2!sL%S2]!s_&2\O2Q!sm-!sR&ZO2S2^!sx8_g00gBS2`!#=b&:O1S2!w>$bQ1j!sm$JO2S2c!t1'a!#>K%]!#>?%!sS%d!t#'S2e!s/'f!tV'!sg$gg00gjS2hg00hFS2i!sc%f1!w0$000i242Ha!w<$4S2jQ2gQ2h!tD'd!u/-!sF$kQ!u&&lO2S2lQ!to+1l!to,m!td,m!s/'n!t#&!tO%1l!tO,!tI'o!tI0!sk,!tI'p!tI'KO2S2q!tI-K!tI,L!tI,r!s/'s!tI1K!tI5t!sH'Z!tA1uf1Q2Sg00hjg00iP!vu'O2Q2ceS2vO1S2wQ2rf4Q!s3%xQ2mf7!s3&yQ2e!{T$Zg00j1S2zO1g00j]S2{Q!s3&k=Q11f1O2S2|g00k[S2}Q11!sB$l9S2~g00l]S30!s;'mHS3!s-$gS32Q32g00nGS33g00ngS34Q!sQ&Q31Q!sG$Q!sB$oKS35!sB;oS36Q11g010ZS37!u&$]O2S38g011=S39g011d!s>$5O2S3:O4g012GS3;O7S3<Q!t&9Q!s}$Q3:g012gS3=Q!t'&YO2O4Q3;O7O7Q22Q32O1Q!u29Q!t+EQ3=g013N!s4$!t/%JO2Q1;O3!t4+S3>O8g0141!sq,3O2S3?g014Sf0f2Q2SQ2Ag015ES3@O2Q1E!s6&ef0f2O2Q3@O3dg016!#8;$]f1O3O4S3Ai254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!z>$8S3B!su$!#J-&0O2S3CQ1jf0!#JJ31O2S3DQ1jf1!}T$O2S3E!zs-8S3Ff0flfGO2i297__arith!tE$9i2:7__sat17!s7$:i2;!s7&5!s7$;i2<!s7&3!s7$<i2=!s7&2!s7$=!s='>!s=&4!s7$>!se'?!s=&6!s7$?!t5'@!s=&8!s7$@i2A!s7&9!s7$AO2O2O6Q2RQ2VfaQ2WfaQ2YQ2[Q2]Q2_Q2bQ2fQ2jQ2kQ2lQ2nQ2oQ2pQ2qQ2sQ2tQ2uQ!}?$Q!}8$Q!}1-!|w$Q!}#&Q2|Q!|n&Q2~!yk9!zD]9!z<'i!{E+S3GO7S3H!{K,>O8Q3?Q3A!yB%!y6%!y,%!x}'I!x}&3CQ1ef0!sv%2S3JQ!xZ3Kf0fmfHO!wc%!vk%:!wR%!wo%!w{/!wp/!we/!wZ%!wO0!#=60!w^$U!#5M$TO3eg0170S3Lg017XS3MQ!#?:$3S3Ng018D!s6&!so,3NQ2TQ1<eO3g019lS3O!#H]%hfg!#Ha'!#C=$WfVfUfT!#J;,^OCg01;US3P!sD'!#MW&SQ1Rfh!#[02?!#R53@O1S3QO1S3RO!#X?/O1S3S!v|%!s{+KO2S3U!ut'GO2S3V!#Aw%bO2S3WfS!sQ'!tK$O2S3X!sG&eO2S3Y!tm+fd!#T~-S3Z!u/8?!s%4k!tn/[O1S3\O1S3]!sl%^Q2!#Mb&cO2S3_!v,>!#UE1!#\C3S3!#B2$3!#DR%!t_63\!sO%b!s\+2S3cQ21!#Zv&!#L`+!sj16O1S3dO1S3!v5$f!sD-oO1S3gO2S3h!s<,3Q!t&%i!s9'iO2S3jOOfI!s8'uO2S3kfHQ23fG!#M]&g01=3S3lQ1B!u5-!#X74!#XR1!s2/q!uY%m!v=5n!s95og01=VS3pQ1BQ3oO2O3S3qg01>IQ3MQ3lQ1AQ3eQ3pQ1A!uO$n!xo$3!sA&1IQ17O1!sF-m!sF03g!sA&3gO2!#9X$rQ2GQ1~g01?5S3s!|c$!s+?g01?b!#V,$3tg01@OS3u!sD$jO2Q3tO4S3vQ!s9&_O2S3w!s<$!s9'VO2S3x!sx't!s=%fN!sb+y!sQ'fUO2S3z!tP1!sV'R!sV+{!t#'YO2S3|!sO3J!sO&O4!s~+WO2S3}!uV7!s[&Q3c!t,+~!s9&2QO2!t&3L!sL'40!uV,T!sN,!sT1P!sT+1!sR'^!sz4Q3h!sM+2!u+&23!wX=!s]+a!s]&!s6'WO2S43!tR3M!t'+!v,,TO2S45!u&9Q!sV+6!t#'Z!u&6f!sM+7!w--VO2S48!u+?21O2S49!sb&:!su'X!w15K!t0+;!uZ,UO2S4!t%9fO!sW+=!t;'N!u06i!sM+>!w4%O4!~q,!#b/1tO1S4?!}e+2S4@!#351O7Q2SQ1=Q1CO1S4A!t4$CQ3qO2S4B!#C~$4Ag01A1S4CQ1MQ3kO2Q4BO3d!#DR'B3S4DO2S4E!#DU'BSS4FQ3qO1Q4D!sR&1=Q1Og01CSS4G!#o#$4HO1S4IQ3uQ4HQ1QQ!s?$Q!~A$O4O2S4J!tR&Ig01D?S4K!s{&J!#ET$E0S4LQ!#rV%1FVS4Mg01G^S4NQ1~!zD=!s+%!~T'!#96$dO2S4OO2S4P!zW&xQ4=O4Q!y%3!wx'S!wQ+Q!so0fO2S4RO2S4SQ4;O4O4S4T!sZ&XO2S4U!sv1!}h&f0O2S4VQ!{P,!#:j/iO1Q!#=6%4!|:$X!sf&!{P+!sT4!#;j$4YO2Q42O4S4Z!}UL!sr4!#;a$4[!}l+wQ!#5P$!#5F'{!sa2fe!#>//4\O2Q!|}'!#4{0!|W+!sa&!tA$O2S4]O2Q40O4Q!|C+41Q43Q!{b'S4^O4fJQ4@fIQ23fH!#b+,2i2B1tpB012BQ3LQ3MQ3WQ2NO3Q2Qf0O5!#[Z&1HeS4_Q2Qg01JMS4`Q13!|P$TO1S4aO1S4bQ3lQ4!#d%'Q3p!s4-O2O3S4c!#Kc$!#\831K5S4dg01KRS4eQ2OfcfbO2S4f!sf,S4gO1S4hO2S4i!#[=%2S4j!tp%!v4&4dQ4e!#[1&QO2g01Ko!~T'!sm&kO2!s/%lQ4j!}&$1!sE,!#ds$!u:+4kO3S4mdQ4mQ2=!s@/!#]'1!tG/!s8%2OfdfcO2S4nO2O2f0!tE%!sV04n!tg/oO1S4pO2S4q!#]m&!#^B$Q4f!t>8f0!v}-1O2Q!s_/S!xx$i!#^8'!s^&!}-$rO2Q2VQ4fg01LUfcfbQ2WfcQ2X!#]h%S4s!#PO%!#]A1f!#]674tQ2XQ!#]R%S4u!#[U&^!#]~7\O2S4v!sn8w!#NxY3IQ3Kf0fofJO2S4x!#LMlQ2WfbQ4sQ4tQ4uQ!tp]BQ3Ff0fnfI!#N<o4O2O6Q4kf0O6i2C1H!s@$C!yC&4l!z-02P!yG1S4yO3eQ!~7$!s@,g01N9!s80O6Q3Lg01OaS4z!~c%PMS4{!~?$;Q4cO3S4|O3S4}g01Q8Q2QQ4b!s>$!#O:'4}Q4y!#O:$Q!#O5'i!#O7,!#hu$X!#Nq%!#oy+_OC!#5_0TQ!#8k9Q!{?$44O4Q4XQ!#7o+!#5W:Q!#Iy;!s/8!#J903QO1S4~O1S50!#Ii351!s952Q!#Iw$52O2O3S53g01RbS54Q4z!#Iz5!si$!#IZ,!sA/0!sA&4cO4S55!#Ib$!vCLi!vC?!#A[2?Q!#AS/56!#9;3Q2SQ!#AK'53O2S57!#AK&Q!#AF$4@O2Q57O3dQ!#A6&Q4FQ53!#A1-!#@q4!uP$O4O2S58!#@q&Q4K!s^%58!su$!#@g%Q4MQ!#@]J|!#@H+1!#<V43tQ45!#@A$59!#@A/gO2O2S5:Q40O4O4S5;!#?z%YO2S5!t62~Q4VQ!#Le+!#>j/j!#@4'O2S5=!sY'{!sQ;]!sQ%!#@-$5>!#@-Wj!#@-'!#@'&4PQ4=O4S5?!#CC+!#C'0Q1Sf!#<p,!t}%@!#@-&!yv2!#@-4j!s[%!z&&!sN+6Q3w!#@'%S5AO4S5BO4fKQ56fJQ23fI!#@--!#@%+4zQ4rQ4|O3Q4i!#@%/SNQ3V!#;1%!#?A4U5S5CQ1Bg01U\S5DQ2GQ4p!uD'E!#?0&!#<X&h!#<X2!sc$Q!s^$!#s|$O2Q!s]+!#<V&!sQ4Q4h!t1'F!#<q'4iO2S5GQ2VQ4hg01V9S5HQ4g!#6a%!tD:Q5G!tE'FO3eQ4{Q1B!uR%W\S5Ig01XDS5Jg01Y0S5KQ3VO1S5LQ5KQ4i!$6N$S5Mg01YX!vG'!t<+5MQ5F!#7<2j!#7>,!#za$!$-U$V!$$9,`!#7<15;Q!{i5!#3w%qO2!{q%5=Q!z}%S5NQ23Q!xh;!#7?6?!#7K0!#7<-!#]M1!#7f7!$9w'S5O!#7<-PO!#7O3Q!s95R!#7b&R!#7b$Sg01[?Q5J!#Z@+!#8Y$T!#7L,Q!#7g/2E!sA-P!#8&<O!sA%O4S5U!#8#/!vQ%!w:0?!#N5:Q5E!~E'!}g05AO4!w9$!#852!vF+s!ug%!$?7+2S5W!}O4!#8B0SO2S5X!#8B156O2Q5X!#8B3S!#8BAU!#8B'Y!#8B/SO1Q5Y!#8BY4S!#8B+6O4S5Z!#;e3tQ3z!#8E%[!#8E/hO2S5\O2S5]Q4!#\`-ZO2S5^!{Z9!#BT/OfefdO2!#BZ-S5_O2S5`O2!#SE$!#7W4k!#R%+5aO2S5b!t2&!#7J3!sT+!#R%$5c!#8y'dO4S5eO4S5f!#9#Sk!#R/+5g!#R/'|Q41O4S5h!#;}6V!v^&i!#9;2g!#9;-S5jO2S5k!zU'!#3=1!#9>4k!zD%l!#3L%S5m!#9D+3{Q4P!#9D'n!{D$LQ5WfKQ23fJ!#9A5!#6=&Q5IQ5JQ!#5~%q!#5~$Q5E!#9Q/[kQ4qQ4`Q!#R<'!}}%!s/$!~i%oO!#R26Q2OQ5_!sK$S5pO2S5q!#9`2p!#9`22Of0!s}%2Q5q!#9X72OQ4p!sJ&S5r!#9P+qO2S5sQ2VQ4pQ5HQ4o!#9K52OQ5s!t0+rO3e!#UJ%4qQ!#IC'5oO3S5tO3S5ug01]R!sD$b!s>$!#9,+uQ5r!#9,2k!#9/,!$;9$Z!$@^1KfaOCS5v!x'&!zT5!yn8!x}/!#;^/!|Q$wO!#@b,!yl05nO4S5x!y$9!#IrE!s;Do!#8o+y!#9&4z!s95{!#9=&{!yR%|Q54!#lp+!tZ%3d!sR%}!#8b,z!#8}<y!sA&5oO4S5~!#J%5!vx&!#5H7!#8z$q!v]+!#58'5^Q5e!#E=$5xO4S60!$E$&!#J:/!#8v+S61O2S62!}/4!#8y0|O2S63!#8y2WO2Q63!#8y3|!#8yA~!#8y&64!#8y/|O1Q64!#8yY5:!#8y'3{O4S65!#4P+!#500f!#|U$66Q3yO4O4S67!#8h%[O2S6!#=01!#8h9ffe!#8h169O2S6:O2!#Ke%!#7@3l!#J]-6;!tj'9!sQ;!#J]/6<O4S6=!#J`Ul!#J`4S!#<<$6>!yr<!}l569!si%O!#o@/!#8y'h!#K616?!~0+!#<Y0!#8v4l!#K6&=O4S6@!#K9,QQ3|!#8s&6AO4S6BO4fMQ62fLQ23fK!#K983MQ5`Q5tO3Q5qf0O5!#5B%5vQ!{v$!{T4!#3[3!#F<14!s%1?!s%=!sM2!s/%h!#3X2!s$=S6C!s95D!#4,%6DO2O3S6Eg01_;S6F!#4/&]!#3_+!sf$!#3z&3Q3RO1S6G!#D`3!tm-!#~-,!tB-HQ3pQ6GQ6H!tB%IO2S6J!#4U%!#3\91!#6r14Q!$Ue+!t+1KO2S6L!#3z@6EO2S6M!#3z162O2Q6M!#3z26E!#3z@!u1$!#3z$N!#3z-!s^$6N!#q#$_gS6OQ!#3|@!#3]-!|B82OQ69!#=C%!|:'!#3q'Q68Q!}{'!{2%f0!{16i2D1y!{6$Dg01aMS6PQ1;Q62Q4{Q6G!s2$IO3O3Q6Lg01b2S6QQ61Q6K!wy$I!#j<%!w,%RO5O4!#@K%!$K;'efdO2S6S!$K;71!$Rf,l!#>],!$15$!$PB%!$+?,bOCS6T!vNY!$IH%3tO4S6U!vH?Q6L!vI5!#k60!uU%6S!$MD6!uL,!ty[!v\,ffeO2S6V!v\7S6W!xgB!tB0!#7%G!#Wg'!s{%!#6Y-6!#P$$!v<A6SQ2A!u5$EQ10fdQ1[feQ1\fl!$P3&O5S6Xfk!#D6&Q1]!ud%f0!uZ9Y!sE,!w15S6ZO:O3!$QD%fQ1\fm!$Rr&O5S6[fl!yj'!t7,1!t79\!sE,!t77]O;!uK$!xj&f2!sM%i2E1cn0112E!sR,^!#:n%6^O2O3i2F2OKpB112Fi2G2ER!s2$G!$[~%0fcQ1[fdQ1\fk!$V$&O5S6_fj!#Y[&!u3$DQ2F!ud-eQ!vf4!sH$;!}J&!tQ%2FO2!#:P%F!s+$G!tC1!t44EQ2G!t4A!sH$!t42G!t43!v1$201020101f6f5!#o;%2!vd/!|P/!v`0`!v`'`O2!$Xc%!sY+V!sY9a!#3T/m!#3V,!#mT$\!$ad1Mfc!$_<$!}V5!s+0vQ5]!#Ur+QO4S6b!#?Q2!}u;gffO2!z,7!#@l7fj!#@_$cQ4=!#VD,\O2S6d!t>1!#DZ9!t>%!#DZ,!#@}$6!#DT7m!#DT/e!t%&!#X&0!sQ/!#DT0fO!#h3Vm!#DQ35:!#Gl%g!#5j+6U!#C{2i!#C{2h!#4H&!#Gl1!#C{4m!u|'1O4S6i!#C{+59Q4SQ!$1w,NQ6LfMQ23fL!#514g01cWS6j!#:F5!$h`+!|/$6W!zh5!xi-!zG+XQ6:!$fh%Q!$e}4fGfFf6f5fCfB!sp$!#6U,eQ1[ffQ!#5526YQ!#5f$S6k!}u&gQ1\fn!tt'O5fm!u4'!sW$\Q6]O;S6l!$O6'!$Sm$6m!$We%!#5B'!#606n!~S%1!~S$!#5$/!#8F%!#4O8!to$o!#7Z'!#7K3!#4t$S6pQ2Xfb!#~p$6q!$#T%b!$#T1d!#~d66r!$^^+`O2S6s!sl&t!s_&6s!$#^7bO2!su8u!#}]G!$O@1g01e<S6v!$OB%!$OJ%!$O3:!$O0?8Q39Q38O!$O$%6w!sVE!$X#&2DO2S6xO!$X&'!$OP9Q1dQ!xd,DO2O2f0!sA$9!$#fT!#9c3!x~;!#9c&S6y!x~=!#9f$S6zQ6qQ6rQ6tQ!wXYQ!wSJ!v~PEO2S6{!v~RE!v~k!#<U17f6!#<U'!#3:'6kQ6lQ1n!#<g%6n!#Ma&!#M^'7!#MF+|O1S6}O3!sV02D!%&9%!s4%EO3!~X66oQ6pg01eZS6~!#={&DQ!ss12D!ss$S70!s7-EO3S7!$,,$f4S72Q70Q71!#?G%!zJ$3!#7+%!yl'6yQ6zQ!t5,E!t53E!t5&3!s7-!t5$4O2Q6~Q73Q74!t0'E!t05!vvV!#DE/!#6%175Q2F!vb+75Q2GO3!v`9Q7!#AX'F!s[$S76!s7-GO3S77!u0'FO2!v8BG!tG/2G!sg$!sd'G!sd3!ul>2Xf_!#6C$78!#71%_!#711a!#6:679!#71+]O2S7:!sl&;!s_&7:!#717_!#7187<!~WI!$_NWH!$fwC!~t@7!$i#$fNS7=!$>'&39Q3:!~{&Q3GO7!$_RB!sp$J!#<}%!sn&f1O2Q1ef!$`V%!$nD-8Q!$:%/!#3LMS7>f?f>Oa!#H8&aO2f0O!t[%CQ5wg01flfefdQ2X!$='%S7?!xj&!$<f1f`!ws8@Q2XQ!$<w%S7A!sU&4v!x`8^!x`:B!x`Gp-0Q!$e3pg01hS!sB7f3O6!$m:-<!xACi2H4__p!$jz$HS7C!t{'dQ3C!xJ$3D!xA/!s+$HS7Df0Q1efn!xd$fnfIO3!xY[EQ7?Q7@Q7AQ!vnIQ7CQ!tO%jfmQ1YO2fmfH!tO]FO4O6Q5pg01i7!yk$7EQ!s<%OBOBi2I3sfE!sT$IOB!s-9!s+$F!s+$G!#OO+!#HQ-!%5:$!#Gy&!%1=+[OCS7G!%/h%efbQ1Sfa!#Jp+!s`$!s\&!#NH%_O2fPQ21!#Hd4OES7HfFQ3kfEQ23fD!#JI-ei2J2NZ!xX$JfU!|^%012Cf1f0O2n20!#8f$1012!#8o%!sF&0O1!%5E/zO3Q25O!%530!s;$6Q!%390!s;$!%34$zQ11Q29Q2!%17%!t&$0Q2<!sG']Q!#yH%!%0k'!%'F,0!sF$!%?N,`f0O2S7I!%'O-7I!%,~%!%,l&!%,],1!sg3af1O2S7J!sg0JO3O;!$sF+2O2Q1jf2!$s_'|!$C@53!$C@=1~Q3P!sB'Q4WQ3UQ3VQ3_fTQ4]Q4RQ4\Q4!$ix%f3O2Q4OQ4[Q!$gW$!#N<3Q3fQ3hQ3iQ3jOO!$@>+zO2S7K!$R?43i2K3Rnl!}l$K!#=h-i2L8nextlen'!wP$L!wA&!%2G%!%28+!vV$!vY1_!#NG$7L!vZ0L!wC0!x+/!si6`!si&!%0W/7M!wE'!#Ed'!w?&!%3?'b!s^$!%7,+`Q1[faQ1\fh!%?+&O5S7N!#R^&!tI&!%3F$:!#?8%1f2!%3H+6}Q2FO4S7Og01j^S7PfbO1!%5O'_Q1[f`Q1\fg!%@3%ZO5!#~a&!uO37OO3S7Q!uH-!s7$R!%5S0c!u:,!vI$bQ1\fi!%A=&O5!#[\&!u20!%5R&2Q7OQ7Pfc!tr%!sg$aQ!ug47QQ7R!%4C+1lHS7Sg01moS7T!$+A/6}!$+A%6}O2O3S7UO2S7VO!$+D56}O2S7W!$+9&S7X!$V}/1S!tH$V!wx$7X!$+%%7W!#n$$!s1$Q7WO3e!sV-!$WR$!}@$Y!sa&g01nTS7Z!ss+!$N=$20BS7[Q7T!$'s+7UO3O3S7\g020nS7]!sD$b!s>%!$'s&7\Q7W!$'s=Q1]!$'t<Q3P!s?'Q5a!}t'YfVQ5lQ5\Q5jQ5cQ21Q4RQ5g!}m&U!#Y/2!}m2LQ7K!$'Vf!s%46|!#sd,7^!#sw37_!s95`!#vT%7`!xl%aQ54Q7[!#vR%!$'N-!sd$!$qM,!#vm,!t:$2O3Q7UO4S7b!$'NV!y>$3tO4S7c!$'Q0!#b;148!$9'$5bQ5d!#`w6!$0U-59Q!$6j5!$6B29!#_P-!#wz7!$/H+2S7d!#wY@7aO2S7e!#wY17KO2Q7e!#wY27a!#wY@!vk$O4O2S7f!#wY-!s^$7f!$+UD67Q!$'S5}!$&}$6;Q6<O4S7g!#qK@5[Q!$$Y5!$$41!ve+S7hO4S7iO4fMQ7d!$$4<!}R$!$9i+Q7SQ!#4L12F!$9g&F!z^%jO2S7k!#4L62FO2S7l!#4L+m!#4L6k!#4L$m!#4L&l!#4L+lQ7l!#4L/7Y!sV+Z!sc+6Q3LQ!#472j!#47$nQ!#42+j!#42-nQ7l!#422!#f&,Q1]!#yK=7o!x,1!wB%!#wM,7c!#va07gO4S7pQ23Q!wK;!#3wB!$$[7!s%-4a!#3G&q!#3Z4!$$}3S7s!#3m&s!x5%t!#3m0!$JW,!sd$!#3m9q!#3m&jO4S7u!#3m/!uf%!{#;!s+&!#3s'l!#3s'v!{@17h!{$%wfM!~f4!v92x!u]5xO2S7y!{W4!~}1tO2S7z!~}3dO2Q7z!~}4t!~}Bu!~}+{!~}0tO1Q7{!$8TJ!#s<-7cQ!#rD+!#r:44U!#qj$6eQ!#pv$S7|!w@4g!$9+/!#ow5!#oR2!#3A+}!#oU%7y!#oU4!#3>'nQ7l!$4A,7oQ!ww$!wA4!$4Ao!s+/!%hA4!s$8S7~!s9480!{r&80!{r$81Q!$427!sa$!{o&!$4&/?!s+7!s/$3[O!tW;82!$49%82!tD%3O2S84!|Q&!v\$!$%r5!zw081O2S85!zw3yO2Q85!zw381!zwA!tI$!zw$86!zw/!s^$86O3dQ!$3L7!z'A7v!z'1!yd'f0!yc;DQ!$2t$7y!$2t+83!$2t%Q6QQ7x!$2o%83Q!$2d%!#vg0!#7c&!#vh2}Q2F!#vN+fW!#vMA3f2fCfBf4Q78Q79Q7;Q!#b/J!#m`@g022WS87!#alY!#Il$88g023;S89Q8!#rJ&Q!szW88Q89Q!#rS'!sSH!#o$+!#o&>!#m&'}!#k716}!#m;/}!#m;'!#oKZ!whsQ!wc]2FO2S8:Q89Q8:!vrI!sS$!sd&G!%P$-!vx>76Q77!vO_!#fN%OB!#^w>!}G$K!s+$!#lc%f^f0f>f=f9O9!#Yt%!#^j$7HfFQ7K!#]}8M2ZE!sf$M!#]}R!sD-2110001!#]A'Ci2N3Rmc!s3$Ni2O2Rn!s2$O!u,%i2P3Rcl!s3$Pi2Q3RPD!s3$Qi2R3RBV!s3$R!uT/i2S2WM!s2$Si2T2MU!s2$Ti2U2MI!s2$Ui2V3HBB!s3$Vi2W3EMH!s3$Wi2X1m!s1$Xi2Y2f!th%Yi2Z1!t-%Zi2[3s1!#fZ$[i2\3s1!uB%\i2]2s9!s2$]i2^2s8!s2$^i2_2s!#gA$_i2`2s!vZ%`i2a2s5!s2$ai2b2s4!s2$bi2c2s!#H?$ci2d2s!t;%di2e2t!%iL$ei2f2g!s2%fi2g2s!s2%gi2h2r!%^I$hi2i3wb!%d#$i!s+$0i2j2!vS&ji2k2!uz&ki2l2!vx&li2m2P!s>%mi2n2m!uU%ni2o1!w0%oi2p1f!s1$!tE%Li2q6curle!x+%qi2r2n!u,%ri2s2!xP&si2t1T!s1$!%2@%i2u1s!s1$ui2v1L!s1$vo").
Qed.
