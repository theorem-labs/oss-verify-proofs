(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/BA/R_poison.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 1 of its 304 lines of code is new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr Walk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_small R_m2s R_thread R_cache_defs F_memset R_setshadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_R_poison () := KReplay.lz_vm "#$YzI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z!sD/!sf24list00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1A8R_poison:ps_args_ok!tJ25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!wr>Z01!s`>t!s`@2!t]82or00C!tw8not!sY9eq!u7>3div!vsi3Lib4Step8rw_cells!s~m6ImageA5aseg!s}j1A6Shadow4shadK!z6A2I!uAl5Cells4cell00K!s}x5!x\<6to_nat!udB1!|tt8ps!y%&!zF<subC!#5o?;bv_unsigne!wu=3nat!#5R-!sE71!w<y1!{Um5Frame3stk!vN=add!wmk5R_m2s>kHigh!{z%End!uDs5munch!#8-<prod!#;?-!sF8!w&t5wmono!s|m3Mem7mem_inv!|Tt=ps_shad_range!y1=mul!#7ymExec3evt!uEtA!s,%_small_post!#9#mMState2MS!}LtmkR!#4W@7Z_to_bvK!#ABB2!tji6Common8PropExec7seg_rom!#8T<modulo!#3Ep:kLowMem!#3Ak!t#';kHigh!t$q!zB+Bg_got_c!v`$_fla!#?El!u4%9m2s!#ADn1A;R_setshadow?!s0+!t2q!v>+<g_can!s3&!#;~x4!u'tPg_cf_clear_!v<&mmap_threshol!y]l!#Dp%3SHB!xLwA!z[%real_memset!t4w=g!t0~!t0$Amus!t-'_entry!#L078eq_ind_r!#5myv_auipc!#5m<shiftl!#8'@9bv_!#EZ&!#TuB1!sqAD!#8v%_obligation_1K!#O%:!#A1m4StepF!#Gr&_!tU'add_r!u%A6!sM%!#V5H4sext!vlEconcat!xbzb!xb&!vZl8!vZ$ast;sf_evt_stepK!v-@5Instr5instr02K!vZItree!sSQ1!#?VC1!w~;?!s<2>!t,$!sE+:fetch_word!#I6<bool!#I6>!sF$2!tPZ8is_ecallI!w0M0!zdBDecodeC:d!s-$_any!y<v8sf_congTK!uoY>machine_result01I!snY=!sn'state00!zpN6!sRHmsize04!xnB1!w%v?sf_install_load!#3x@:bv_extrac!#_e>N!|:M6BvBase@le_bytes_to!|8&!vT?3Sem4cor!wQD!sO,1!#6tH9bvmap_!#=ak!w24load8_direc!t1w=sf_addr_ztobv!#=C<of_nat!#?/;trans!#9Kx9b_addsext!#=%qD!#=%6!w%v6!w%$4!t$v7sf_refl!#3eM5!sRG;branch_cond!{oK6bv_eqb!#7{}!tWB3Sem2w0!tOv<sf_!v0&pc!{i86eq_sym!sB<ind!#\-<!vTl!|H36v_srli!#HPAr!vPm7ZBridgeBinr64!#ge'_lit!t3u6zr!t#$4!uT&9micromega9SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW2!v^;>pow_pos!sNC3pow!#s274True!#s4=:pow!t'C7div_mo!yv==mod!tt$boun!#E$<:comparison!#E-=!sL/2K!uJ=!#?`m9LiaTuning9zify_doneI!x25:ZM!s1';!ux%!tD$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK7!sOK2!uFN1!sR66VarMap1t03!sD@2!sD@1I!sD?!w:75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKi!{:>4uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!yS8!sp2!#vz<!ur%!t[F5!t[I!vDG!sqJ3!sqF!sJG6!uSE3!sIE7!yt<8B!t8&!sH6!}%-CZ!sT$Checker_sound!sXA=!sX0!sR6!|Y&4find!#A+D5alu64!#D3Galuop07!#\@Iz!#HCk!#@%28alu_srli!#F9M9K!vs@!#5P/3!zHD!#6M%4!y7>3Pol!#[--!$2U5!zeG7!zBE4!#>]75False!$6Dj!wI35v_add!yLN1!tVy7alu!tXL!xx%:!#GV{addi!{X~add!{XO8!xh|sub!#H`t9zr_!#Jqr!$#@%A!#Jj-_wrap!zwN2!zw~sub!#HH;?!v'%_div_pow2!sO<9mod!$&v$!#I]@pos!#I~Au!sh=6eq_dec!#3p16Specif7sum!#gy&!#UvQ2C!#?i;negb!#Rr75proj2!#;?'4Bool!s'$>negb_false_iff!t[T5!#WSLltu!#Np<lt!xE=6ltb_l!$/dt<!{J/!#3+M3!#XAu7sf_btgt!z,=add_0_r!tJv!#^n$2!t$m!$2h$;stk_release!t&nCells:cells_size!#CT5;ZifyClasses;rew_iff_rev!sQB5mkrel!#eI8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#NK;3nat00!#{7End!sKEnot!#aDF1!$Qu=N!t[C5bv_eq!~Et6ret_pc!~?N!$1%t7ps_tail!uStC!#ji&!$It,!#855=negb_true_iff!#3k<eqb_neq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_begin_rw sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call asegs m mm MU WM end end.
Import ListNotations.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope bv_scope.
Notation mem := (word -> option byte).

Definition ps_entry : Z := 0x5970c.
Definition g_can_poison : Z := 0xcecdc.
Definition g_got_common_flags : Z := 0xc6140.
Definition g_cf_clear_shadow_mmap_threshold : Z := 0x161020.

Definition ps_cells (m : mem) : Prop :=
  rw_cells asegs m g_got_common_flags [C8 (Z_to_bv 64 0x160fa8)]
  /\ m2s_cells m /\ setshadow_cells m
  /\ rw_cells asegs m g_can_poison [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m g_cf_clear_shadow_mmap_threshold [C8 (Z_to_bv 64 0xffffffffffffffff)].

Definition ps_args_ok (a n : Z) : Prop :=
  (a mod 8 = 0 /\ n mod 8 = 0 /\ 0 < n)%Z /\
  ((0 <= a /\ a + n <= kLowMemEnd + 1) \/ (kHighShadowEnd < a /\ a + n <= kHighMemEnd + 1))%Z.

Definition poison_small_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a n v lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(shad a, shad a + n / 8); (bv_unsigned sp - 64, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' (shad a) [CB (Z.to_nat (n / 8)) (repeat (Z_to_bv 8 v) (Z.to_nat (n / 8)))]
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma land7_ps : forall x, (0 <= x)%Z -> Z.land x 7 = (x mod 8)%Z.
Proof. intros x Hx. change 7%Z with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma ps_shad_range : forall a n, ps_args_ok a n ->
  (0x7fff8000 <= shad a /\ shad a + n / 8 <= kHighShadowEnd + 1 /\ 8 * (n / 8) = n /\ 0 < n / 8)%Z.
Proof.
  intros a n ((Ha & Hn & Hn0) & HR). unfold shad, SHB, kLowMemEnd, kHighShadowEnd, kHighMemEnd in *.
  pose proof (Z.div_mod a 8 ltac:(lia)). pose proof (Z.div_mod n 8 ltac:(lia)).
  assert (shad ((a + n)) = (a + n) / 8 + SHB)%Z by reflexivity.
  assert (E : ((a + n) / 8 = a / 8 + n / 8)%Z).
  { replace (a + n)%Z with ((a / 8 + n / 8) * 8)%Z by lia. rewrite Z.div_mul by lia. reflexivity. }
  pose proof (Z.div_le_upper_bound (a + n) 8 (2^44) ltac:(lia) ltac:(lia)).
  split; [pose proof (Z.div_pos a 8 ltac:(lia) ltac:(lia)); lia|]. split; [lia|]. split; lia.
Qed.

Lemma ps_tail : forall ra sp gp tp t0 t1 t2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m0 m : mem) (a n v lo : Z) (shj : list byte),
  ps_args_ok a n -> (0 <= v < 256)%Z ->
  rw_cells asegs m (shad a) [CB (Z.to_nat (n / 8)) shj] ->
  stk asegs m lo (bv_unsigned sp) -> (kHighShadowEnd + 8 <= lo)%Z ->
  munch [(shad a, shad a + n / 8); (bv_unsigned sp - 64, bv_unsigned sp)]%Z m0 m -> wmono asegs m0 m -> mem_inv asegs m ->
  evt asegs (poison_small_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a n v lo m0)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (shad a)) (Z_to_bv 64 v) (Z_to_bv 64 (n / 8)) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0xbf604) fc None m (seg_rom asegs)).
Proof.
  intros until shj. intros HA Hv SH ST HLOH MU WM MI.
  pose proof (ps_shad_range a n HA) as (SR1 & SR2 & SR3 & SR4). unfold kHighShadowEnd in *.
  eapply evt_mono; [eapply memset_callZ with (junk := shj); [exact SH| exact MI| lia| lia| lia| lia] |].
  intros ms' PO. unfold memset_postZ in PO.
  destruct PO as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & m' & E & MU2 & WM2 & MI2 & RW).
  subst ms'. unfold poison_small_post.
  do 16 eexists. split; [reflexivity|].
  split; [eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]; unfold sub_fp; cbn [outside]; intros; lia]|].
  split; [eapply wmono_trans; eassumption|].
  split; [exact MI2|].
  split; [rewrite Z.mod_small in RW by lia; exact RW|].
  eapply stk_transport_disjoint; [exact ST| exact MU2| exact WM2|]. cbn [disjoint_from]. destruct ST as [? _]. split; [right; lia| exact I].
Qed.

Lemma ps_j54ad0 : forall ra ra' sp gp tp t0 t1 t2 a3 a4 a5 a6 a7 s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m0 m : mem) (s0o s1o s2o s3o s4o s5o : word) (a n v lo : Z) (shj junk : list byte),
  ps_args_ok a n -> (0 <= v < 256)%Z -> (v <> 0 \/ n / 8 < 0xffffffffffffffff)%Z ->
  rw_cells asegs m (shad a) [CB (Z.to_nat (n / 8)) shj] ->
  ps_cells m ->
  rw_cells asegs m (bv_unsigned sp - 64) [CB 8 junk; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  stk asegs m lo (bv_unsigned sp - 64) -> (lo <= bv_unsigned sp - 64)%Z -> (kHighShadowEnd + 8 <= lo)%Z ->
  munch [(shad a, shad a + n / 8); (bv_unsigned sp - 64, bv_unsigned sp)]%Z m0 m -> wmono asegs m0 m -> mem_inv asegs m ->
  evt asegs (poison_small_post ra sp gp tp s0o s1o s2o s3o s4o s5o s6 s7 s8 s9 s10 s11 F fc a n v lo m0)
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 64)) gp tp t0 t1 t2 s0 (Z_to_bv 64 2147450880) (Z_to_bv 64 a)
             (Z_to_bv 64 (a + n - 8)) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x59990) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_R_poison ()) [] "#1Cxp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%sg002;Q!tk$2gS1;!tb$!tZ&<O1S1=Q1:O2Q10Q11Q!t^%>O1S1?!sc%3LS1@!sD'!u-$AO1S1BO1pB1!uv$CQ1C!tF83nS1DQ!s%'g004LS1EQ1BO1S1FQ1Fg004lS1Gf5f4O2g006HS1Hg006cS1Ig007?S1Jf4O2S1Kg007]S1Lf4g0089S1M!w$'!v]$NO1S1OO1S1PO2!ss$8WS1Qg0091S1Rg009JS1SQ1Df5Q1JO3O1Q1Lg009dS1Tf6Q1M!uV&UO2!s3$;!s%~!s%~!s%%!xP&VO1S1W!s2%XO1!s$3S1YO1S1Z!s@5!s$OS1[O!sMH\!w`&:AS1]g00;YS1^f?g00=0S1_f8O1g00>DS1`g00>dS1ag00@;S1bg00ARQ1Tf7Q1UO2O1!yH&B2S1cQ1aO1O3O4g00BRf@O1Q1]Q1^fAg00ClS1dg00DIS1eQ19f^!xN&!yM$fO2Q1`Q1aQ!t2$E3S1gQ!s%7g00ERS1h!u@%iO1S1jO1S1kO1S1lO1S1mO1S1nO1S1of5!s}'g00F1S1pf;O1!t7'pf<!s3/=!s3/>!s3/?!s3/@!s3/`O1Q!un,!s$14g00GHS1qQ1^fBf8Q1dQ!up%_O2Q1fO2O4Q1If9!s?,`!s?'2Q!}-$H\S1rg00I9S1s!w7$f:!w5$JVQ!wb$KlS1t!~6%O2S1ug00LLS1v!~L'_!u?%r!s0+Tf=!x#%!tK$`Q1uQ!sT,!tU'bO2S1w!tX$Q1wO4!uY$u!uY%fFfEO3g00LlQ1^fGfF!s4$NB!s4$!tk$OXfAf@f;O3Q1HQ1IQ!#3%+!s%J!{oDS1xQ1_fAO1O2!t3'r!s8&Q1Tf@!u[$S1yO2!s?$s!tR$3O1O2S1z!sZ&S!#5d$Q7S1{Q1UQ1yO2f@O3Q1LQ1J!s5$!s$%!t0'!tB$B!tB4B!tB%A!tB&|O2Q!t20Q!t,&|O2fA!t,,|!t'%g00QTS1}Q1^g00RgS1~fifgfffefIfHfGfFfEfDfWfVfUfTfSfRfMfLfCfB!w,$KOGg00TJS20g00U^S21fhg00W2S22Q1!yt-g!yt+!t'$dfcfbf\Q!sL&xO2S23!s4%fCO2Q!sd,rfCfBO2!yO&!sI&AO2faf`f_f^f]f[fZfYfX!tt0QfPfOfNOOfM!ss'!xw2;!s/-!s2;<O1S24!xc$25!xl&26!s/'7O1S28!s2%9O1S2:!y9+2;O2S2<fLg00WXS2=Q1:O1S2>fJg00X:S2?Q1^O1O7O3f0!xO,D!xO4E!xO%D!xO%2@!xO:2@O2fD!xO+2@!yT1!sq$F!sq%E!sq&A!sq;AO2fE!sq,A!so%}Q1^Q1~fmfkfjfi!xv$KfJ!y>$!wH/QfP!yN+OOGQ20Q21flQ!y#2k!y#,jfifh!z4$`Q!xt+G!xt2GfF!xt3EO2!ya+a!xz&\!x|7OOfQQ2<fPQ2>fNQ!wB5!v=$H!v=%G!t3'!|V8TfH!v]&BO2fH!vD,B!w5+!sU1I!sU&CO2fI!sU,C!vq/qfofnfm!zs'!vy$!uE/UfT!w1+S!vq+p!vq3o!vq,nfmfl!wo$d!vq,K!vq2KfJ!vq3IO2!wS+e!vw&`!vy7OOfUQ2<fTQ2>fR!vq3!uy1K!t2&fK!#4/+TfL!s<'HQ1GfNfM!v]&!#5s+YXS2DfO!sN$Q1J!#7y%!t&$2DfN!s>/LQ1JfN!{Z'Q!{]'JfOO2!xP%!~l$2S2EQ1rg00Z8!#7<,2F!x'+LQ1s!s['!sR'[QS2G!sU/H!t7'!x/'vftfsfr!#4-/d!v]-ZfY!xI+X!x/+u!x/3t!x/,sfrfqfpfofi!x/,P!x/2P!tx%!x//N!xk0!x7'd!x95OOfZQ2<fYQ2>fW!x/0I!w-0Q!w-,S2!sA1P!wI4PO2!{n12DfR!x/12I!sR&Q!ws4S!ws+SfRO2S2JQ!wa3!sI&2JQ!wL5zfxfwfv!~^0!ux/^f]!wd+\!wL+y!wL3x!wL,wfvfu!xJ$m!wL,T!wL2T!tc%!wL/RO2!x-+n!wR&i!wT7OOf^Q2<f]Q2>f[!wL/!#Mp$!|[+2DfT!wO/K!vi$K!vi&T!w;4U!wa4U!w32W!w3+WfVO2S2L!w34!sI&2L!w36~f|f{fz!~x0!u_/bfa!wK+`!w3+}!w33|!w3,{fzfy!x1$q!w3,X!w32X!tc%!w3/VO2!wm+r!w9&m!w;7OOfbQ2<faQ2>f_!w3AW!v^4X!v^2Z!v^+ZfYO2S2M!v^4!sI&2M!v^-H!#K]%bg00\kS2N!#IG'!u^'M!#@33;!#@&,;!#@302Q!#@#$S2OO!#F2>2PO2S2QO1S2R!#JT+S2SO4Q1Hg00^OS2TfbO1!s5%_gS2U!s5&!u$-aKS2V!#LD'bi!u&$A!#5r+!#KY-S2WO4!sb-d@S2X!ud4\O2S2YO1S2Z!sa/[O4!z02p+01Cp+01Ap+01@f~!#5$/!xe/ffe!zQ+d!z9'p+01B!z<2!st$!z?+!s}'}!{@$u!zB,\!zB2\f[!zB3ZO2!z|+!#8[&q!zJ7OOffQ2<feQ2>fc!#6u/Q!vJ&dQ2NQ!w_&Q2Tfe!wK%2U!s0'!sM%eQ2VQ!w%-eQ2XQ!vV/!sc$f!sc+f!sc/f!sc2f!sc/!w90Gp+01Ep+01D!wH$!#4p/!u_/jfi!wT+h!w</F!w<6E!w<0D!xJ+B!xO-y!wH,`!wH2`!#Q}$!wH/^O2!x&+!#8W&u!wP7OOfjQ2<fiQ2>fg!#@H12Tfh!vF/i!#JU9!s+/!sA/;!s51!#Yx$2\O1S2]O1S2^O1S2_O1S2`!}W3aO1S2b!s:1c!~{C;!tD7!sA12]O1!s$CS2d!}r%!#49F!ur8!sM-!ue%eO1S2f!t;9gO1S2h!s:-!tJC!s~%g!sn0!sZE!t1/S2i!#4L0!s$%S2j!|v%!x]'2d!s{2g00f2!#5/2k!|G+iQ2i!tU32G!tk8JO2S2lO1S2m!sB&2m!t^1S2nO4!}q&Ufj!zG/j!}g2j!}g<Kp+01Ip+01H!}v$!#;L/!{~/nfm!~#+l!}g/J!}g6I!}g0!t$%!~;$p!~}+f}!}g,d!}g2dfc!}g3b!sq%!~U4!#??&y!}{7OOfnQ2<fmQ2>fk!#=Y8!v>$kQ2cQ!xK1lQ2dQ!x%-lQ2iQ!w8,!s;%m!sK2m!sK'!w[&n!w[/n!w[2n!w[<Op+01Mp+01Lp+01K!#8e/!uf/rfq!ws+p!w[/N!w[6M!w[0!t$%p+01Jp!xq0B!w^,h!w^2h!#Z7$!w^/f!st%!xL3p!#<m3}!wo7OOfrQ2<fqQ2>fo!wg>o!w/2p!w/2q!w//q!w/2q!w/1!sW$r!sW/r!sW2r!sW,!w^0Sp+01Qp+01Pp+01O!#8{-!uc6vfu!w|+t!wd/R!wd6Q!wd0!t-%p+01Np!xz0F!wd,l!wd2l!#Xt$!wd/j!st%!xU7!#=@2p!|g4!wx0OOfvQ2<fuQ2>fs!#;N2Uft!vn/ug00gES2o!#5t4hkS2p!#5w2q!w@+uQ2p!s[5jM!sX3r!}a/v!x,2v!x,:Wp+01Up+01Tp+01S!#35-!v+Bzfy!#>T'x!x9/V!x96U!x90!t:%p+01Rp!yU0J!x9,p!x92p!#Z<$!x9/n!st%!y&7!#7j2p!}B:!xM6OOfzQ2<fyQ2>fw!}7>wQ2oQ!wo-xQ2pQ!wM1y!wM2y!wM/!sK'z!sK2z!sK'!wp0[p+01Yp+01Xp+01W!#3>-!ucA!uO$!#8Q&|!wp/Z!wp6Y!wp0!t:%p+01Vp!y@0N!wp,t!wp2tfs!wp3r!st%!xa7!#8#2p!}N:!x+BOOf~Q2<f}Q2>f{!#_52!vv$|!w-2}!w-'g00l3S2s!#|_$lQS2tQ2<g00mog00nOS2uQ11!#AM&<O1S2vO1S2wO1S2xg00o7S2yQ2x!#Av,;Q2e!#Ao&zO1S2{g00oZS2|Q2xQ2{O2O3S2}O2Q1MQ!#FY$~O2S30O2Q1:Q1SQ1:f0!vv'!#k@N2_!#Cl/1O1S3!s742O2S33O3i201bpB0120S34Q!uz$!tC'rQ30Q2;!x5$34g010MS35Q1:Q33O2!tq%Q33Q33O3e!s[0!yc$Q2<O!#p2%10gS36Q2;Q30O2O6g012MS37!sL%g0132S38Q1>Q19g013]Q1>!vm$1!v9%39Q2}Q22Q3!#D4$O5O3S3:O3S3;g014ES3<Q2<Q2}O2O6!th';Q33Q1:eO3g015cS3=!|\,_p+01]p+01\p+01[!#8&-p!zOD!z;%!}4/AOGS3>!|e&^!|e6]!|e+S3?!tF,p+01Zp!~80R!|h,xO2S3@!|k0xfw!|k+S3A!sO&vO2S3!{t$!}b7!#=:2p!#6-9!},BO!s_$CQ2<p!#AJ$>p+01@!|z'Q2y!x0$!$'{-!zj2!zd/z!zG%C!zP'D!zt5EQ2|Q1>Q3E!|<$3Fg017BS3G!t9$=!|H$eO1S3H!sO$!s7$!sn$2O3!xz$S3!#z]$4O1S3JQ20g017nS3K!y6$!s+?g018[!#sy$3Lg019HS3MQ1:!v#%2Q3LO4Q!s8+UO2S3N!s;2XO2S3O!s{'L!s?,L!sf&S3PO4S3Q!s@,\O2S3R!t\1!s_-PO2S3S!sb&T!s>%Q3AO2S3U!sU6H!t6+VO4!th/^O2S3W!uq7!sd-SO2S3X!sg&Y!t;&23O2S3Z!sU6J!t;+[!t9/ZO2S3\!t3<NO2S3]!s_&^!uH'!t3$_!sU6F!t3+`O4O4S3aO4Q2>!x9=!sb-TO2S3b!se&c!s>,RO2S3d!sW6K!t;+e!uH/[O2S3f!t5<OO2S3g!s_&h!uH'BO2!sR6G!t0+i!uE%j!sV'?O2S3k!uHBQO2S3l!sh&m!sa'@!t98I!t9+nO4S3o!s@,YO2S3p!t3<M!s_+q!s;,VO2S3r!sT6E!sT+sO4S3t!uM%uO4S3vp!#3C$!#:o1;Q!#~3+O2S3wp!#3b6O7Q35Q1@Q1?O1S3x!t@$?Q3FO2S3y!#:'$3xg019jS3zQ1^Q2<O2Q3yO3dQ35g01:lS3{g01;LS3|O2S3}!sZ$!s9$lS3~Q3FO1Q3|!sW%!t9$tg01<lS40!$0n$41O1S42Q3MQ41Q1vQ!s?$Q3IQ3JO4O2S4!#;\%42g01=XS44!s{%43O3dg01>IS45Q!$=-%1?eS46g01@mS47Q20!{'=!s+%sQ3r!#3h%pQ3qO4S48!w?,]O2S49!sR'!x{'!#9/-y!#qM$U!#=&$S4:Q3n!we$4;!sm,_O2S4<!tG1cQ3ZQ3eO4S4=Q!{`,!{B&f0O2S4>Q!{%%!}EE!#5|$S4?Q3XQ3PO4Q!#5G+T!u,/fwO2S4!{4$V!tv%A!uL4!#<K&^!#<K'O2S4B!tI:d!tI&C!t50yO2S4DO2Q3[O4S4EQ!#4]+^!v7,WO2S4FQ3`O4S4G!t^%HO4p+01DQ!zs%C!zs&A!#ES,2i211tpB0121!#?w$f0O5Q!#?p$3>Q!{|'!{]:!#<A32Q!#D62!#D,1;!#<Y5!s%3!$?i,S4I!s3/JO!#<r24K!s95L!#=,%4LO2O3S4Mg01B4S4Ng01B`S4Og01CLS4P!#==+!tZ&4O1S4QO1S4RO1S4S!#=M+!t6$!st$T!s\&!#=k-!tg$2O3Q2yQ39!s8$IO1S4UQ2|Q39Q4U!sb%VO5S4WQ3J!|^:QQ!#<L9!#H66!vx5!s%-!#hL2!vB3XO2S4Y!#5d&4ZQ3U!{-&Q3WQ3aO4S4[!|:$uO4S4\!#5s8!#5v$9O1S4!#hR+2S4^!#5{9S4_Q35Q!#5v'4MO2S4`!#5v&Q!#5q$3wO2Q4`O3dQ!#5\&Q3~Q4M!#5W-!#5?4!vw$!#5?$a!#5?&Q44!s^%4a!#5:$ClS4bQ1^!tb'!to%!#I`$33Q38!x-$9Q4VO3O3S4cQ1oQ1Fg01EO!#Is$F8!s-&Vf0O1O4i222bs!|Q$2S4dQ4YQ1:Q46!#7F$GVS4eQ1CO2S4f!tz$eQ1Cg01H?S4gg01HhS4h!y]$:Q4Tf!y,14;Q!#5D'!#532_!#5%%S4i!#5+$4HO4O5!~P&!uG%w!wx&3JO2S4jO3!~f'!sN%AO4O2i231x!u5$3Q46Q47Q4_O2S4kg01IXS4lQ1!x=$@!#OL6;Q2a!yq3m!#[S+4YO1S4n!#[L+Q1hQ4YQ4cf!#;w'aO1!x|$aQ4n!#NL%K;S4oQ4cQ4mQ1rQ4mg01L\S4pQ1hO1!sI$M<S4q!v5$c!#O@+!#O=$33O2!}$%2!#O[,!s9'g01MZS4r!x\$!xV%g01O:S4s!sK+6g01P^S4t!tO$h!tx$D!#lM$4uO3O5O:g01R8S4vQ4kO1O;!#60+!|9'!{j:!#60B!#S:94R!}y5w!s95x!#5P&x!#3v$yQ4NQ4OQ!#5A-2\O1S4z!#4k,w!#51&{!sL&!#5O'4S!#5+-J!#4|%1J!sU%|O5S4}!#4|/!#3:%!zc%jQ!#DQ+o!#4v9!uxA!#5#-4!ue3!s$5S4~O2S50O2S51Q!#Cd$O4S52!#4l8;Q!#4d+S53O2S54!#4g:55!#4g0yO2S56!#4g14^O2Q56!#4g3y!#4gA}!#4g&57!#4g/yO1Q57O3dQ!#4b;4Y!#4b,|O3S58O3S59Q1oQ4dQ50!#4;%!#4',Q4gQ!#3y+{f!#:$648Q!#C4'4ZQ!#Bk'Q4<Q4iO4S5:!#3y84^Q!#3n9!#3i/55O2S5;Q!#3d,4!$+h,50O1S5<!#3>050Q59f6!#3>45<!~J$4oQ59!sm$rQ4XQ!#34'Q!#3/$59!#3/24YO2!{3%!#3/,4X!s9'4r!v|$!vv%Q4s!sA+6Q4t!s3$hQ!~m'Q4vQ5;!~h1!z5'!yk:!~h=!s5A!#Ao=!sA%5O1S5=!{|-5>!s3/?O1!s$AS5@!#3M%5@!~G$5Ag01SSS5Bg01T?!#3'&!#3I,!s{$!#30%1=!#30%!sA&>!sA-1!#X^$5C!#@X3;Q!u%/O1S5DQ2|Q5CQ5D!tS%EO4S5F!#3t%!vz'3{!#Ks$U1S5GQ19Q50Q2lO3S5H!#3q9!#3_46O1S5I!v$9JO2S5K!#A-6!sz'28O1S5LO1S5MO1S5N!sc,OO2S5Pn010!s#$20000S5Qp!#PO<!#3f'5AO2S5R!#3f154O2Q5R!#3f25A!#3f@!vT$!#3f$S!#3f-!s^$5S!#AO$U^S5T!#33&!#OV,!~G%!~h&AQ!#L''4EQ51Q!#K1$O4S5U!~d$f0p!#K0<41y!~c$4!w}%Q!wx'g01W:S5VO3!#3K%54Q38Q5C!s2$EO3!s?/4jO3!vq-101Q5Qg01W_S5WQ5HQ53Q5JQ5OQ3J!yU$E!#=U%5JO2!s1'OO2O9O4g01Y?S5XQ3{Q5HQ3|!sF&!#9=$Y!$>&%4~!#36%!#9O$ZO3S5[dQ5[g01Y[S5\!sK'D!#T`'Z7S5]f!#h6'lO2S5^O2!wk$i251z!u~$5Q4u!t2&1JQ5^O3S5_dS5`Q5_Q!s}%1J!s}+Q5]Q4~f0!sm&!sh&3}Q5^f0O6i261HpB2126Q5Zf0O6!s3&!sc+5ZQ!tS+e!s='H!s5%O4!ye'|Q5HO3Q5\!s4&3{!#rD/ap!#hk&^p!#hp&!#tM0p!#f@C!#rT%!#r~%!yG$OGS5a!#VcE`Q4F!#Vc%\Q3^!#Kt%!#:E&!#VS4zfy!#VS%S5bO2S5c!#SO%O4S5d!#SE+`O2S5e!#;I0?Q3ZQ3PO4S5f!#U[0_!#MA%!#VLD!#X`$S5gQ3bQ3qO4Q49Q3o!#`>&!#V%5_!#V%,!su1Y!#Um/zO2S5hO2!#XH$5iQ51!sO'hQ3O!#X>'S5jO4S5k!w?$!}/%f0Q5KQ!#4H2!w[$!}o&B!#yL00120!#q1$g01ZTS5lQ4D!u%$1!#D}$5mQ2yQ5m!#:l&!$:t$5nQ2|Q5mQ5n!#7i$oO2S5pO!#sG4g01\1S5qfz!sR%2S5r!tG0Dfy!{o&!vS+5qf0!sT+sQ!sW+5!}{$!sL-y!sL+tO2!#>9&DO2S5ug01\QS5vfyg01^6S5w!s0$_OS5xfx!$IW%IQ1J!#]2$I!}F$!yc$y!s4&2Dfz!#]K%!#|l$!s+%g01`@S5zfy!sk/yO2S5{Q!sc+1Tf{!sc9a1S5|!#9g&!vl&}!y-$S5~!$Xp%5}O2S60!sr'fO2!s?%g01aYS61Q!sX'6!t-2S63!s[&!si%4g01b6S65g01bRS66!s`%f1!vp$000i272Ha!v|$7S67Q64Q65!si&!t'0!sF$8Q5xf}!vF%69!uq&!t7$:!uq,2Dp!#Pb$!sL$;O2S6<!tr1=g01c6S6>!sr&Q1R!#6'&U!$RA$6?O1S6@!s<%f~Q1r!$\@+~!#}v'D!s2&S6A!zD$6B!w++cWS6C!sE$!#eZ$d>g01ddO2S6D!$\u&!s`$EeS6F!$mG+JQ6AO2S6GQ1LQ6!$jx$O2g01eJS6Hg01efS6I!uW/JeQ6JQ6!|k&!s:%KQ!u2'p+01C!u5/!s7&!sM$L!u;$!s8/MO2!$'r&S6NQ6C!sC'Q6FO3S6O!tv-MO2S6P!tv$M!tv&S6QQ6HQ!to%!$g\%6ReS6SQ6Rp-0Q1!$|}+Q1`g01gDS6Tg01h0S6Ug01h\S6VQ1Dg01iES6W!s1&nQ!su+Xg01jWS6Y!s9$mO2S6ZO3Q!s\$Q!s<&lO2S6[!s:1iO2S6\!s4'hO2S6]O3S6^O3O3g01k@S6_O2S6`Q1`Q6TQ6`Q1cQ6T!$AW$Q1E!s2$g01klS6a!t$$a!tm%lJS6bQ1Df!uy$cf4Q!s5%4O2S6dO4f1!sQ%!s=&3O2S6ef4g01lhS6fQ1DO1O4O4g01mFS6g!s7$g01mdS6hg01nHS6i!s;'o3S6jg01oRS6kQ6kg0202S6lg020RS6mQ!sQ&Q6jQ!sG$Q!sB$16S6n!t}$21aS6o!u|$JO2S6pg022DS6qg022kS6rQ1DQ2\O2S6sO4g023NS6tO7S6uQ2=Q6kO1Q6h!t57Q!tL9Q!tG'3nS6v!u~$o!x>,wQ6sO3S6xg024QS6yQ!tP%1!v\$zO4Q6tO7!tHBg0258S6{!tdTQ!uu$5\S6|!tF'<O2S6}!tF&S6~g026CS70!sk7f6O6!tkG6gS71!tT9!u&XQ!t},3O2S72!t}'73!wKC7KS74Q1DQ72Q6zO3S75Q6|Q!s:%!w_&!%,SR2Q1Y!#LT6!s$1S76O2!t1-!$iG$77O3S78!u7&O7!v0Y!u-\!sVS!s%/OO1S79!uU,:O1!s$aS7;O2S7<Q6qQ!xB-=!usA!x/9[O1S7>O2Q!w#%?!w#+!znD!z;EqQ!}O+S7@!su,!x$9!zRB!zG$qg027nS7A!u;,5}O2S7BQ19O3S7C!u6+S7DO8S7EO8!s$%g028Q!t,,lO2S7Fg0293f0f2Q35Q3{Q4PO2S7G!#M]&29ef0f2O2Q4PO3dg02:Q!vW$Jf1O3O4S7Hi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;i2<4__x!#]0$<i2=4__x!#Ds$=i2>4__x4!s4$>i2?4__p!s^%?S7I!#;m3LQ1Jf!~D$J!#@4&{Q1Uf4O2f2!#>x%Kf6O!$gH03!#DI%rf3f4O2S7KQ1rQ76!}0/LO!$L0%1LQ7;!sY'!sP&>!sP/M!#JT%!t[%5O2S7N!t:,5!s@$f5Q62!#EG2!s+812;!s+$<!s+$=!s+$>!s+$?S7Of0Q!#O=$DQ1PO2!#@B%!$~w%7Pp!$@U&Ep+01Ffgfhf~fZf[O:i2@7__arith!w[$@!tq+!sV$O2S7Q!t&&E!tz&ei2A2H4!sU$Ai2B2H3!s2$Bi2C2H2!s2$Ci2D2H1!s2$Di2E2H0!s2$E!#Re$i2F7__sat1!sU%Fi2G!s7&!sr%Gi2H!s7&!t7%Hi2I!s7&5!s7$Ii2J!s7&!#Sb$J!w6$6!#K\1Q5u!#K7%Q5tO3eg02;0S7Rg02;XS7SQ4Dg02<DQ5m!sW$oO3S7TO3S7Ug02<oS7VQ4DQ5o!t&-7UQ5t!$>%$!#b>%5aQ!#O:&5!w4%!#Ny2!#b>9!s/2!#6a-!s+-2fO1S7WO1S7!%=g3S7!#9=3S7Z!#ai%7ZO2O3S7[g02>NS7\Q7S!#{w5!si$!#ag,MQ2vO1S7]!sI-X!sI&5oO4S7^!#{|55dQ!#Tc'!#TR2M!s;$r!$&}'!#TZ$5j!$%J$E!#aT5!#`I+O2S7_!vs8!#`517[O2S7!#z^25PO2Q7!#z^37[!#`5@!uY$O!~e$!#z^/!s^$7aO3dQ!$0m&!#`32!s+<iQ3O!#X~%fQ3hO4S7b!#yI,!#Y%6{fzO!#Y%%7cO2S7d!#Vc%O4S7e!#Y%+aO2S7!$8v05gQ3Z!$1r$7gQ!$1e-4>!#mW%!#Y%C!#Z~%S7hQ3N!#[%'4E!#Y%=!%?>+!#Y%2c!#Y%/{!sG%PO4S7!#X~-TQ3p!y<+S7!y9&FQ!xr%E!xr&C!#cS-!$/X%7RQ7SQ5hQ7TO3Q5rf0O5!$K&%5lQ5cQ!#X<7Q5qQ7c!#W<&7k!#X80Q5bQ1!#X9&5sQ!sF+!#X#2Q5b!sj+lO!#X$&5!wz$mQ5v!sF$w!s+$x!#W-&!#V|-2D!#V|7Q5z!#Wy%!#9/%zO2!#WY/|!s[8~Q63Q67Q!#UU$!#Sy%7n!sj&~O2S7o!#UU2A!sp6S7pQ6>!sg&!#S$/@!#S$2!#Sc%7qO2Q6;!#Rs+!#Rp%@!#Rp&Q1HQ6<Q1LQ6;!t@&!#R_+!%@f%7reQ7r!#TP%C!tK5D!tK3!#M0%7s!#TM'!s8't!tX4D!tX/!uw%7tO2S7uQ1LQ7t!tc4!#<6&veQ7v!#?R3!#TG%Q6Tg02?:S7w!#SK$g02?fS7x!s1%@O!s-%A0!#>_'y!#S_&oO2S7zO3S7{!#T-&Z!s/&!se$Q!sQ,g!#vD%S7|O3S7}Q6]O3S7~O3O3Q6U!se'W!s+$X!sD%80!#U+0gQ1oO1S81O2!sV37z!#Um+[Q6\!$q,&Q6_!{@$82!#U?%82!#U?6Q!#U:,Q!#TS%f2!#Tw/6O2S83f5Q!#Tr,!#UB+df3!s?/Q!#U-%!#HC;!#PJ:ANS84!#HvUwQ6yQ6p!#G^&6S85!#Hx+!#H^By!#Jn&v!sr'!#Um$vO2O3!#Q1&!#ee%2S86O3!t6'8!#J|C!#VE_Q6xQ!#Uz+2!tP+7!#V#H!#Pl;~Q!#U898O6S88!t#E!#U6P!#M&C!#TQ&87O3S89Q6|Q!#S'E!#P9B!so&!#Osq!wC+S8:!su`86!zr0S8;!#PjB!#XvDg02B2S8<!uu'wO3S8=!yD'!t]A=Q6qQ!#Q1,!#Q%&!s$%Q7FQ7!#uo$8!#Oz$!#Oq$!#Oi$!#Oa$!#OY$!#OQ&K4__x5!s4$Ki2L4__x6!s4$L!#Oe$!#7686?g02BUS8>!#:f%8?!#hg%1!#91'!#4:$@f3!#8p,7N!#P>%!s>$!#8p+!sR%Af9!#PA+K!#P:%4f5O2S8BQ!#P&24!#=J$8BQ!#Or1!sr$C!t^&8!#j\$8D!#:++!#D$$7f8O2S8!#9s%8F!se%8F!#P@J!#PLHK!s+$L!#PX$!#PU'E!#PU-!%M7$S8G!s6&F!s6&H!#Bn%D!sK/Ip!$`T&Gf3fhfip+01@f[f\faO>!#Pq1!u`%!sX+E!#Fh&8J!uc&J!#Q%&!#P{$!#Pu$!#Po$!#Pi$!#Pc-!#PX$!#PM$!#PB$!#P7$!#P+>7!#ue%2Q7lO3e!#Dq&cQ7TO3S8KQ7VQ5c!#Oe08KQ7l!#Oe/!#|{$bp+01`p!#}$/!$rO3p!$dEC!v%%!$xF&p+01DOG!#Go/7eQ!#Ia'!#IP1!#Hc-5qf{!uT$S8LO2S8MO2!$T3&8N!#Ip$!#H+C!#QmE!#Qg61;Q7WO1S8!%@33S8P!s95Q!#Qe%8QO2O3S8RQ!#Q`-1MQ24O1S8!$O#,!sl$!#Qh+!sA0O!#Q`-8T!$N^;!#N:77k!#Mv'Q7fQ!vG5!$3C5;Q5MO1S8U!uJ+2S8V!vn8!#Qh18RO2S8W!#Qh17_O2Q8W!#Qh28R!#Qh@!ua$O4O2S8X!#Qh-!s^$8X!#QhWVQ3p!#Qh%RQ3TO4S8Y!#U<+4ZQ4>Q3PO!$fn/bO2S8Z!w11hQ3Z!$+P2C!zl3|!zl&[O2S8\!$+I+8]!$'aD!#S^$S8^Q3rQ3h!$@j$5iO4S8_!#Qa;a!#Qa,S8`!s{04?!#Qd/|O2O2!#SS$8a!#Qd,mQ3\!|d$S8b!t{%c!y@%GQ!xq%F!xq&D!#Qg;7d!#Qg$7k!#Qg+g02C2Q23Q!}l$!$wH4rQ1xQ8[!u/%d!#Qi&S8e!$vR21x!#Q@%8MO2S8!$rq$8gQ!sP88L!sE%hQ8e!#R=%8hO!$vz&8hQ8hO3eQ8gQ36Q8LQ1xO2O6!si-!$5w$3O2Q!t8%Q4s!s~$f!sN$7Rg02DNS8i!uP&3S8jg02E:!u`'!#6b+jQ8h!#6b5cp!$4d&!#6g+!%&86p!$t1C!$su$!$w'-E!#6e1!s+%!{V2!zq1!#=A%|f{!#:Y%!{$&kO2S8l!#X,%O4Q8ZQ8]O4S8mQ2>Q!y9D!#6t<!#af4!$@N012!#`8$1S8n!#6f4o!s95p!#6y&p!#6y$qg02FXS8rQ8i!#6[%!#a=-!si$!#a`/4QO1S8s!sI-n!sI0!#bF'3HO2O3O4S8t!#79/!v2%!s2&_Q!}=;8d!}6&Q51Q!|z%!vd'!#792;Q!#710u!w'8!#712qO2S8v!#7118VO2Q8v!#713q!#71At!#71'w!#71/qO1Q8w!#71WnQ3\!#71$49Q3m!#:>$!zVA}!%Ye$!zV,xO2S8y!vg&!#7Z-cO2S8z!{_1^Q3Z!#6I'!s@&Y!#7Z2}!t$&{O2S8|!#<&'O4S8}!#7ZB!#9P$S8~Q4FQ3TO4Q5eQ7iO4S90!#7Z;b!#7Z-91!s{05gQ4>!#9]$!#7H'4CQ3f!$k4$92!yL,HQ!y,%G!y,&E!#7E8!#4Y%\O3Q8d!#7E/GDS93Q8lQ2uQ39!$YK&!#r]$!$YP&!%Xt'3S94O2S95!#7s98x!sS,S96O2S9!$=A'S98!#7Q28kQ95O2O2Q98!#be/!sB%!tF,2S99!#7f'99Q99!%/b/!#8h%lO2!sv'4s!t'+6!uv&8l!$W:+94O3S9:O3S9;g02HaS9<!sG$!sA%!#7e'9;Q99!#7e5dp!#GN&!#7j+!%:|9p!%6z9!#7m+!%L]%!%/o%p+01F!#7h'!z;/90Q!y>5!yu0!#;C${!yk'=!yY+!yHH!#GJB2!s;=;!#pw$9>O1S9!$Ty3S9@!s95A!#7W%9!$;F$9Bg02J@S9C!#7W+!#5`$4Q!sW%D!#7A+!sv$!#G\89!$UJ&94O4S9E!#7I0!vl@!~/,!vr$97O!%-/%!vg<!#7W2!#Gm'LO1S9FO1S9G!uj+2S9H!w>8!#7g19BO2S9I!#7g2uO2Q9I!#7g29B!#7g@!uw$O!}j$J!#7g-!s^$9J!#7gW[Q3f!#Gr%WQ4C!#>U$!#4S%!#7g9~f}!#7g/9K!#E]$^!#7d0dO2S9L!t<08~Q3Z!#6S'!s@&c!#7d2~!s}&MO2S9N!#@>'O4S9O!#7dB!#:'$S9PQ3O!#:-'8aO4S9Q!#7d;c!#7d/R!t%94>!vE&!}Z49!#Y?%S9S!#:8$!#HW+YQ3R!$MT$9T!z&,IQ!yS%H!yS&F!#85;8yQ9:O3Q97!#85/JlQ97Q8|!#7_7dQ2DQ1rQ9K!#7e-U!{@4!s%~!s%T!$60d!s$KS9VO2!wy&S9W!#vV12DQ96Q62O2Q1!$Oq01d!$Yb'9!%}y&!se+!w`%DQ8{!s]5!sz$U!sz$f0!s]3!#;m/!sQ%6Q!tp$!#8G$S9XO!#w\&8|O2S9YQ5vQ8{g02LHf}Q5nQ5wf}Q5x!#vr%S9Z!#aS%|!#w:$6G!#v9/9[Q5z!$MQ&9\Q!$MG-7q!#vf19]!#w[1p!$Jz+9^!$0`+BO2S9_Q5yQ7u!sg1`Q6KQ6NQ6OQ6QQ6SQ6R!#v?%F!#v?4G!#v?+8GO2Q8I!#u}3G!#u}48IO2S9aQ1LQ8I!#u}3!&/O%9beQ9bQ7IQ!$3^,H!#b/-!&/I%9cp!#=\&!sf$Jfkflp+01Cf^f_O:!#ac1!sN$O2S9d!sz&I!#aSnQ9ZQ9[Q9\Q9]!wD&!#zo%9e!tN,@O2S9f!#|#2!wm%!x?3g!#ux&!#ut+!#u0$!#u++!$EGE!$=,$nO!$@$&!#j_:!t_&!#7u$hf!$6+$@S9i!uo5O4!#So$!|p%7O2S9jg02MdQ96O1!#dR11dQ9jQ9Y!|]%X!#dR$g02OGS9k!#5q%3S9lg02P3!#6%&!#D6+lQ9X!#D65ep!#Tz&!#D;+!%S3<p!%T:>Np!%I|'!$c:-G!#D9'!#:h-9QQ!#9k:!#9c-9!xf$m!#@V'!#9c+9TO4S9n!#9UC!#TpE!s8+2!s8:!#e2-;!&KA$9!#Tp%S9p!#6f-q!#6y4r!s95s!#Dh&s!#Dh$tQ8rQ9k!#Dc&U!#D;,r!#DV/!#Dq/q!#U481MQ!tb$!#U9$9u!#Dn/!#?3:9P!#Db&WO2!#?&/Q9RQ!w,/!#D`2;Q!#DP+S9vO2S9w!wO8!#DS2tO2S9x!#DS19HO2Q9x!#DS3t!#DSAu!#DS'y!#DS/tO1Q9y!#DSWeQ3R!#U<%<Q3YO4Q!#TE'!#DS9!|1$f~!#DV0z!#DV$h!#DV0eO2S9{!wI4Z!#VM2?!t72!t1$!t$&!#d7+O!$jPE!#Fo$S9}Q4>!#Fr1!#NC0f}!#FX3!#Dm5dO!$8j:!t@+!#Db09z!#Rl-O2!#E/;!&LO%!#GX%!#E+'cQ49!#G;'!zK%JQ!z%%I!z%&G!#E%89kQ9mQ9NO3Q9Wf0O5!$5^&Q69Q6=Q5z!$5l&!$6H-!#;g$!$4t%9~!$7=2x!sD-:0!#:6+AO2S:1Q5yQ6P!#9|/:2!#9|C85!#9J;8?!#9?':3!#9?53Q6B!uM+7nQ7pQ5zp!#<%'Q!#;q-!uP%!#@`%:4!uP29^Q9`!sc&!$dG%:5!uV,CO2S:6!#Au,P!#<\1:7Q!tp7!s+$I!tv%!#Df$!w#'!$jo$!{9$:8O2S:9!#D~&!$8j$xf0O2Q1rQ:4!#i]$!#Dv&5|!s_'Q60Q9h!$h$%!sk%:!uK0!$jw$!$kG$5n!$kG+!sp$!$k>0!se%;!se+127!v2&:5Q:7!xh&!#~J%:<Q7QQ5yQ9a!u{1=!v`&F!sv$!v],FO2S:>Q:;!wR0H!sL$!$>m3p!#}d+:?!sj,GO2S:@!wI,9c!wI3A!#EE%!s~%!$lO+:!$$q%:BO1!#EX+!&M\${!sD$!#DD%!t]%!#B3%!s5%S:C!#Eo3IQ:8Q6DQ::e!#Es-:CO2Q1LQ:C!so'!#Ep'!v~'DeQ:D!tt&K!#G;4LQ!$>T1!&K9$S:E!td+!s8'F!td4L!#GU4:!w>$G!tc$!#HR$!tc/!$l/$S:HeQ:H!tc&!s:'I!tf0N!tf3!&L9$S:J!tf+!s8'K!tf,S:L!ti&N!$mc':M!tl-KO2S:N!tl$!&N0&S:O!to,!&M_$S:PeS:QQ:PQ1!$@E8!$>v,Z!$>;,!$?f7jO2S:RO3S:S!sH'|Q80O3S:T!$>i,!t#&!$AA&!sm-!$n63kO2S:!tO':RQ7}!sn'!td+]Q7|!$?j'!$?^D!$?d/6Q83O4f2!$?=+!$?T1!$@&,5O2S:Vf6!$?i-!$?kZQ!$>xJ!$>c%4O2S:W!$?'587O3S:XQ!$>nP!$j@a2]O2S:Y!$8@G:YQ6qQ!$bd$7BQ11Q1!%#Z&O3S:Z!$<o+!u'C!vg:!$COU:Z!$CO1!wRI!wG5:ZQ72O3Q:Y!wDO!$>=D!$p;+:[!suC!$=h-!$A6D!$iD%xO2S:\!u3%!uJ+87Q:\!u?-!$=+Z!s+$K!s+$LQ!#3\4!$<Z'5!#5O'f2O2S:]!$<Z/1HQ8AQ1Lf6!#8?&:BQ!$=G&!sh&7!#9\'f3O2f8!se-!$<0'6!&Nt%!#>:,5O2Q1rf6!#>9'1!$;T-!s+5!$;fCf0!#7O%R!tz$p!#R''!s=+!#6j$^!#80%!s6'_!s6+:8O2f6f8f9fgflO;!#Bv$!u+/!sQ&Q!v+'1r!s8+!ss%`!uE&ei2M2H7!sh$Mi2N2H!#Xm$Ni2O2H!$dM$O!s+$!#YK_i2P!$e7%!t9%Pi2Q!s7&!y<%Q!u40:9!u&%9~!tu'!#K@%A!#C,%ag02QQS:b!s;'Q9eQ9g!#@A%!#G<$Q!#G+$!#;$$6LO2S:c!#@n0xp!#E9,dQ!#E+-!wQ%!#BC$!#@k2e!t5&!$Um%:f!#AP+DO2S:g!sm,8H!sc3hQ!#Y~6!vJ%!#v4'!u~+aO2Q!$-X$A!#5Y$ieQ:i!#F>'!#O\+!#Xq$!#O_%S:j!#BV%!#FE'!#hm%f0!#Lr+Q9VO2S:k!vy&C!vy&lO2Q:4!#e91!#I$&!s|9!tX0!#ZP$!tX+m!sZ&!tD0f0!t31:0Q:2!vt&!#J5&nQ!#cb$!#I\%s!vg3o!x-&!wL'pQ!w?/!x-%F!x-8q!t8&!#Gi&r!#Gi%!wy&G!sV3s!#4F3!#@y0!#?Y+!#@W,6]!#@R4!sX+!#@R':U!#@R':RQ!$Yr&_!#@%Fd!#?o7:V!$XEQ!$OvD!#?'172O3S:tQ6}!#8L'!#:c_:XQ6yQ!%,@JQ!${6-!#;yV}!#=d/!#B6I!ur$!$Qz'77O3S:uQ6w!#;W$!s?%!#;]%6Q6zO3!sB$!#;b1!#;`XQ!z:3SQ1Df2!#;T+0O2f4O2!#:T':]f4O3!$Q4'f7!#:q/{Q1dQ8B!}F-1UO2!#yY%6f7!s7&!#;-?!#;$=f0Q!$Nu-Q8HQ8Gf7fif\faO!ug%@!#5U:!tr0!#Su$9~!#3B/!#7}$j!%KL$!sQ/6LQ:4!sQ/S:v!~<&wQ!#4^6f0!uo&!#4F/Q7sO2Q6L!#5T1:v!sj0:k!sN:1r!sQ$!tR,x!s^/f0!s]4!#U,-:<Q!#Tc,!u2%yQ:>!#Y,2!#pi%:z!#4U2{!y8'!#['2!#36$cf!#[6'O4S:|!#n9H!{B/:u!{a&}!#D:'!$a-+!{CFQ!{$-!w~&!z6%0f1!xU1!s0'!{C$1!zK$!z3+f0Q8GQ!uu%!yd@2DQ:x!xE$g02R:!s3%g02R]p!%AL&!wF5:yQ:{!#T0%!#XH$!#T,/H!#T,+:z!#Sx'!wY'~!#U`3H!#U`5~O2S;0Q1LQ:!%Eb'!#So'!#uf%;1eQ;1!tV&I!tV5JQ!#U]1!%Ef%;!#Y'+!s8'3!tc4J!tc5;3O2Q1LQ;3!t`4!#Uf$S;4eQ;4p-0!$^c&!y|3bQ1Df1O2S;5!#9kB!$f&S!$gB93O6O7S;6!$ee=!s`:4O6!#PU/73!#7FG?i2R4__p!#fZ$R!v+-!%1q,0O2S;7f!'0[&LQ7;!{-$!$`E%!sJ$!vF$8!#6P3?!s+$R!',0&p!$:B'O2S;9Q7M!sg%;9Q7L!#JX$NfbO!%-T$@!#E\+!sU$:!#{R_!|%<!#zgcqQ6w!#z_B6E!#h;&!tn;O4Q:cQ:dQ:eQ:fQ:h!#D<%!#68%;;!#68%;!#:[/S;<Q:?Q!#b},!|h4I!|h,9c!#b`,!s}%=!#b`5!|[5=O2S;>!|^$=!|^4!}N'?eQ;?!tV&J!tV5K!~@3!}>'@!tc+!s8'A!tc4K!tc6AO2S;B!tc$A!tc4!#cR%;CeQ;C!$z5=!#FA,z!$x?2!#_k%nO2!#FR+UQ!#`Z/S;!sn5!$zF3:R!sA'}Q80!$y,/S;E!sf&!s/,D!#GQ-O!$y8D:V!#`F283!#`&~!#`&&s!#Gr+:t!#_iP!$r5a!#H0%}!#H|J!%LAbVO2S;F!t<'!$wct!tXGsO!#bNF!#LI%sQ6}O3S;G!$x5I!szA<Q6q!tOK!tA&!$x_N!#`sP!v`\:}!u7H:}!ud$oQ1DQ9V!$3a'!$wRb!#Lj$!s+$!$wB?!#aU61O2!#aR0LQ1Jf2O2!#J~,Uf3O2f5!$w<-8O2S;H!$w<,;!s@%rf8f7O2S;I!$w<3!#vW%;I!$w<28O2Q!$w+/rQ1dQ8E!#Fb6S;!$tP%;J!v`%!$w5~01MQ1P!#>y$Mp!$5N'!#9G%!#rD%;KQ:!#K4&!s9'Lf6fp!&j7$Hfcfdfi!$w$5!#IF%!sd,!#tr%;M!#IU8S;N!uq&N!uq&!#@B$!#bOF!#bI:6!#_'$TQ:w!tK$g02S>Q:v!#Ie>!#~m>O6Q:m!%v3,!#^k$B!#^k$;OQ!#ba$BQ5n!#]\%:nQ:oQ:pQ:qQ:rQ:s!#a#=S;P!t0$5qQ:j!sy&QQ:b!s4%Q!sD&!#Qs1;Q!#Ql2;OO2Q9~O3!#Q>&!$iB$O1!s3$!%wJ,jp+01hp+01gp+01fp!&^9C!&i|;Sp!$Y7/!yV$!$<[1LOGS;R!$4WEhQ5e!$0\$8zQ7h!$3m-gO2S;S!$3S&!$4d<!tN%O!$4g-;!'@$$3Y!$4g0iO2S;U!$2P9W!$3j$;VQ3ZQ4?O4Q!$5:'8~!$4x5!$B-$S;W!t9%m!#x5$S;X!%FJB<!t7&Y!$4N2!xR&T!|4/Z!xU&W!#3k%5g!uG/fO2S;[!t&&!$;M'!sw$!wV$!sY$4CO4S;\!$5f=hO!$SU,;]!v?:!sc-;Z!uk%!u>$^!$7#/0O2S;_O2S;`Q3c!$5\-8^Q7f!$xL$;a!$5_+N!$5_%M!$5_%K!%y]3!#Z&'4!{;,!ys/!w9;;YQ;`!vP%;[Q!ux$!uS2!u21!|K&!&dz$2!u4+!t{Rg02S!#k}$Q1JO2g02T?S;b!#IU+!s>$3S;cQ1RQ;c!~&$!sF/B!sF&d!sF$dO1!}~0k!{/$p!~'0!&i>@!&v=,p!~'5!$F|+!$G`6M!&v7$!{5<!s+%T!xG$LO4Q9LQ8^!z`/hO2S;!$uOA!tK,!}{1f!wM+!sx/jO2S;g!xW33Z!xW+!s:%!{t1!}j&E!$Lr$!{|'O!$?aD!#4L%S;h!su07s!sk$7hO4Q!#4R'9}!}73C!#453!}46iO!$?tQ;f!$?tC!%0U$!{/&4?!}=0~Q8Z!#4^'!{=%O!{=&N!{=&L!{=/!'Kf&!uG$!zZ&!#t6'!&3Q$HQ;7Q1Lf0Q!'uY$S;jQ1Q!$7b'f1!s]$O1Q1LQ8GQ!'qD$!{=0op+01mp+01lp!{L'!&2O@!&tv,p!&sV4!$OO+!$O;%2p!{v'Q!{:HcQ9{!vw%!z}+3L!$G|&S;kO4S;l!zT,lO2S;m!sO&!{N>!t\%!{N1!%8H$8!$ed1!sA$o!y#98z!tU&pQ3ZQ9PO4Q!{y+;V!{_6I!{_+S;q!|8$S;rO4S;sO4S;t!{kB9L!t=&u!t%0:zO2S;vO2S;wQ9}O4S;x!u6,kO2S;y!tc'!&3n02!|L+!{~>m!{~&S;!t6${O2S;|!to9!|/3n!|/II!sG%S;}Q8~!$I#/!t#'49!up&~Q;[!|W$S<0O4S<1!|I'S!|I&R!|I&P!|I/i2S6HsmallpB112Si2T2Hv!s2$Ti2U1vpB012U!#Gn,!#J/%1J!|X&!|U/!sG&!|V'H!|V'!$Xa-np!|Q0jp+!&{<B!|Q<Wp!$Xz/!$pL%!&<\,P!%-h7!s+0Y!yR'Q;S!y9%<2Q!y++!|6>!t<%!|60<3!yL4p!y=%S<4!y-98Z!x,%<5Q3Z!xR%!#D-';!#C[6H!#8o,?O4O4S<6O4S<7!#?H9p!sj08GO2S<8O2!}I$S<9!}L7lO2S<:!}:$!{c>l!#Bq-<;!uU9!{]2<3!{]IH!#8f%8!%$p/;kQ9{!#<\%S<<!s,%=!xr$!{I&Q!{I&O!$]5A!$]87!%3,7!s812^O1S<>O1O1S<?O1S<@O1S<A!$Z>%<B!$\{2!s$3S<C!$]3%<CO2O3S<DQ5Bg02T_!$\W%2~!$\W+!sv$2!&Pn7!tL%E!sD'5CQ<EQ!&PH$!s<%S<FO4S<G!$]6%!vF'!&PH%2UQS<H!&KQ%2lQ2lO3O1S<!$\o6!v$,!v''5IO1S<!&nT'S<!&nL,S<LO2S<!'yS7;Q9FO1S<!&P;+<OO2S<!&P;2<Q!x;8!$]y1<DO2S<!&P;29wO2Q<RO3dS<S!$]|/<D!$]|&S<T!$^#8!vM$O4O2S<UO!$^#,!sa$<U!sa$VQ!&P?7!#:A4;xQ!#9T-<:!~w';|Q!#7D$S<Wp+01S!&PM$!#7F6!#r&$!&PH&!wx/5VO3O1!&P/%9w!&PH+<FO3O3S<X!sB,4jO3S<Y!&PN1<QQ5WQ<IQ9vQ<LQ<!&PI&<FQ!&Ov$!x8%Z!s4'!wq$[O9O4Q!&PJ$<IQ3|Q!&Nv:<HQ5]f0f0O2!w>&!#KD'UoS<\!sM/!#9O&S<]!sR&S<^!sG']Q4PO3S<_!#^q%<_Q<^!s2%g02VJQ!s[$7GO4!&Oz%!#X[%!t-/5^Q5^!tW+!&Om&!u7$!&Om1<I!&Om<2!wn$np!#D7/!%Q[@!&P=+!#:d6!#WS+!#;4$!$W%&p+01ROGS<`!#D6D4?Q;[!#:`%UQ;~O4S<aQ!#9f'!#:`=!$sp&!#:`-b!#6v$~!#:`0oO2S<c!{D1uQ3ZQ9}O4Q!#Az9!#:O%J!#C_+<d!{i$S<eO4S<f!#LIC!#F^%S<!%4509cO2S<hO2S<iQ;kO4S<jQ!#FY';hQ<:!#F&/!#:[5!ub$k!#CC$<lO2S<mO2S<n!tV9!#:d2b!#XN,<o!#:g>!&{g$2S<p!#G&$!#:j+VQ;S!#Fe$<qO4S<rO4S<sO4S<t!y0$Q!&Qj&<MQ!#5w4u!yO$!#37%Q!#U93!&Qm%Q2tQ<PQ!'ESE!#8-&!'E$3<vO2S<w!s~'S<x!%<R230!~y$O2Q<x!%#c%<!%CR%!s1$Q<w!'Dv8<!'{Z&36Q<O!'Dq%!#4c%<PQ3:O3S<yQ3<Q<P!'D10<yQ<w!$vl/<`Q!vV'<P!v:8!#>H3;!#:},!#>&,!'@H'<zO!v'4{!#=S&!'I^$<|Q!'@C'!%8r-!sa$2!'@;&<}!%YP;!}_8<wO2S<~!};'<cQ!|9'!y6$=0!u^%!#=?4<!&+8-=1!y9:!#<20|O2S=2!#<21<PO2Q=2!$s,2<|!$s,@<!&r/'=3!#<+/|O1Q=3!$s,V5gQ;!'AP$Q;gQ;VO4S=4Q!#Q''!%YN$9!%YN020O2S=5!w/1gQ3ZQ;kO4!#3//!#4\4K!#4\+=6!#3L%S=7!#4YC!#7%%S=8!s{0;!so$9O2S=:Q;~O4Q!#J#2L!#]0&S=;Q<:!#6y/!#4g5oO2S=<!#4g$==!|M%!t^7!#4a1!#8E-!#Mt$!#8E-!#4},=>!#4}>!'2+$2S=?!#8H$!#4}+YQ;e!#8'$=@!vR%A!#Q4$UQ!zH%T!zH&R!$sL5!~-$!'6@,<`Q!{L'!{,:!#IN<!#I01;!s54!~V22!s54W!~L&=!#ID'S=C!~d-=!'LA4=E!s95F!#32%=FO2O3S=G!'#{2!#38-!sg$!sM$H!sD7!'Lk'!%MS&=CO1S=IQ!%MV$=I!sb%JO5S=K!#3tP2QO2S=L!#3t;M!#3t8!v[127!ul'NO1S=!%iC+2S=!#758O7S=Q!#49/=GO2S=!#IE2=1O2Q=!&rZ3=G!#49@!u|$!#49$!&rZ/!s^$=SO!'#B6Q!#9r&w!%O-+=JO3O3S=T!'#?%2QQ1!'#??=H!'#?7!#4c1<~!#4c&=5Q!#3d&=A!'#<&U!tX&=1!'#<'T!'#<'R!'#<3=!x1$U!'#<+Q!wo6!'|01=VQ2SQ1hQ2QQ=Tf[Q!'#E32R!~h$4oQ=TQ=VQ1rQ=V!'#E3=!y1+!%S+&<wO2!zP%!'#E,<v!s9'4r!w#$!vy%Q4s!sA+6Q4t!t6$!'#E0=U!'#E,<`Q!zO'=P!~w~!~Y,O1S=W!vX/!s9%!&DL4=Y!~N'Y!}C%Z!~N@!&Cl%S=[!sD7W!~N4BO1S=\!~N'\!sb%]O5S=^!~NRYO2S=_!~N<`!~N9;Q!~4,S=aO2S=b!~7<c!~71ZO2S=d!~73PO2Q=d!~74Z!~7B!&D\'=e!~70ZO1Q=e!~7@2Q!~7-]!~7%f!~7'Y!~7C[!~7G=L!~7IP!~7IcO2S=g!~7A!{K6!#7:$!+:V@=hQ2[!~_$YQ=ffB!~_6Z!~_+fQ=h!~_$h!~_5f!~_32QO2!za%!~_-2P!s9'4r!wO$!wI%Q4s!sA+!~_%h!~_4g!~_2!z`&!z>:!#a$N;!s>7!s;19!'2c%S=i!v[/jO1!s$AS=k!~n'k!}c%l!#`w$VlQ!%?-4!sv$!%\^8!tF$!#`t+1M!xG$S=m!#`|%=m!t,%nO4S=o!~j&!vB'!#`|&W^S=pQ19Q<hQ2YO3S=qQ!#`1:=N!u</rO2S=s!#Q51=tp!#JzE=lO2S=u!~V3bO2Q=u!~V4l!~VBo!~V+v!~V0lO1Q=vO3d!#_}8!}b?_!}b:S=w!}c$f!#N$&!#F79!#_}&=q!~5'b!#_m+=nO!'17+=b!'176=tQ5WQ=qQ=aQ<LQ=r!#_g%=nQ!#_\'=r!'1&$!#_Y%=qQ4P!sA&1\O!$>4'\!}2'YO2S=xO3S=ydQ=y!#_~&\!#_~'g02XKS=z!sW'!#Km$@O2S={O2S=|f0!&bX%!$-X/;2!#`h+=zf0!tL%!sM-!$@A$1H!sJ,1!sp+Q1Lf2f1O2S=}!$@F'!sF&!sU+!sG$!sx&1!y|$~Q=}!sF,3!&dA'!#a2'Xh!sk%f0n20!vz'1!zb$000i2V1m!tl$Vi2W1n!s1$W!tw&=~pB112V!s+$Wf0Q;@Q1\!$Sn%!$Q2%>!%>w,KO2S>1!$q92!&yR&!$@E-S>!$rK&!$Q-%>3!sm,LO2S>4!sm,:J!sc35Q5x!#Np+;9!#Nd7>!%Z0$S>7!sn&>6O!''/&!s?%8!tv+!#Oe2!#c6$!#Oe9>9!$C,5S>:!v7&!$Ag%>;!uH,OO2S><!v73Q!v78!$g$&!+X,$S>>!sm,PO2S>?!v7-_!sc3@!yy'!$tQ4RQ6^!$sa3S>A!$S38c!$sK-!$S3+!$SJ%3Q6!&[;$>B!$se_!$N<$;F!$gt%!&oj&7<Q77!$R|'S>C!$R[`\Q6|Q!$QE'S>D!$shN!u5@2!$Li+1\!$Li+!$L_Q!wz-IQ1rf2!%D\&7;!z4/E!z|&xf3O2Q7JQ1Lf3!tF$!xr/!s++!$J51f0!#WE%R!#Cv&:`fxf|fg!#lz%!$_O;!s+$JO3!#mH&eQ19Q=9O2g02YHS>FQ;2!{a&!$]p%>G!zr,JO2S>HQ5yQ:!%cW0>I!{O&!#3O&JQ!#3B-;M!{B3K!%cZ1!}j3!#mu$!}j;L!$Ax$!~h&LO2Q!~]>!%[\$!sq;M!~]6!uw&!+br%!}[0^!sP3z!~[,!vF,QO2S>N!$rI2S!v:&O!sj2!yH+!}v-!}Bb!$ep$!&zS'!|2C!}KE!|v-!&x:&!{zXL!$jq%!|+&3f1O2Q!{t-4O!$S{&!+8h&KQ1Lf4!&KaD!|1;S!|1%RQ:_ftfyf}fhO7!|3G!s+$P!s+$QO2O6Q=x!#vj3!#?<'<hO2Q=x!#=F%!#vm&=q!s5%!#vm'4PQ=q!#vm'4PQ!#vm12!#vr'op!#vw&!&$y@!&J41!#vw1!$DG+!#wG$Q!$3',TOGS>P!#h`D7hQ;!$O6%;yQ;YO4S>QQ!#us'!#E-%}!#h`0!|j$!%d~0=8Q3Z!#g91=;!#h`5L!#h`+>S!#Te%S>T!#h`D!+,$%>U!s{&={O2S>VQ;VO!#G/,<5Q<:!#ja/!#hD420O2S>W!#hD$>X!#hDW!w8%!#3~:Y!#hD>L!#hD%>!#l0%!#hD+hQ;UQ8^O4S>!&F@$>\O4S>!xe$VQ!#v@,!#L12!xw$!#IO%S!#v=;93Q2!&3~&4|O2S>^O!#vH0l!#uo'>_!#uo21JQ>^!uN$>_!#uo%2lO!#uo&!$0C%!#uo,5^!sV'4s!sc+!&2{&2lQ58O3S>`Q9<Q2l!'_G&!#uj'>`Q2!&S30>PQ!v$'<M!ug8!#S29!s//!#Rl&<?O1O1S>a!s,%b!#RN3>c!#RN%>cO2O3S>dQ!&09-!#R1-!sd$!#RL+!$4`'2~!s<$4|O4S>e!#]m;!|}2<:!|}'>RQ!{~'!xv%fp!+K=-!#RE0!$3z/>gO2S>h!y+:!#R4/>dO2S>iO!#v01MO2Q>iO3dS>j!#R7/>d!$3<'>k!#R:8!ub$O4O2S>!y6&!#R:$!sa$>l!sa$m!#v9S8^Q;U!#4W%mQ;hO4S>nQ!#un'!#v9$;k!#4W0!|u$!$Ha0>UQ3Z!#3;4!#4W4M!#4W,!$$}$S>qO4S>r!#4ZD!$Q:%>s!s~0:EO2S>tO2S>u!#6i%v!xj,;p!xj-!#4h:1O2S>!,:T$S>xO2S>yO2S>z!tV9!#4n=!$1N$!#4n:{!#4n>M!#4n&|!#8>$!#4n'=;Q;gQ8~O4S>}O4S>~O4S?0!#v7$WQ!zO%V!zO&T!#v75!~S$!#v7,>PQ!{['!{4:Q!$%=5!#^E7!s%1<@!|6$?!~R1?2O!~e3?3!~e&?3!~e$?4g02ZfQ!$?h4!sc$!~d'1Q9>O1S?5!~l&!s/$!sg%6O2S?7!~l&!~1;!#`g3!$?D$S?8O1S?9O1S?!&1E,S?;O2S?<!~NG?4O2S?=!~N2>hO2Q?=O3dS?>!~N0?4!~N+??!~N9!uD$!~N$?@!~N/!sa$?@!sa$A!#]eD!~+2<:!~+&S?BQ>oQ>rO4S?CQ2>Q?0O4S?D!yl$!#]k$!yk=4!#]I%>hQ38Q?5Q19Q?6O3O3S?EQ?<g02[RQ>gQ?;Q?5Q?!'s_$DQ?;O2O5S?FO4!#<++={Q!#;y2>t!#;y'?G!#;y2;@!#;I&!sB&DQ;!#UN$S!~P$_!se,!&3o&={!#<A'={Q={O3e!sp&!$bz%\mS?HQ;@O1!&Y8-=|!#<[,!tE'!#<[&={!#<[$?IQ9<Q={!#<[3?IQ={!&'5423p+021!#F40!&&o@!&YY1!#F41!$cU+!#4,$!#Q/&p+01UOGS?JQ!xE&Q!{4%!xF4!#=yB!s5+;Q1NO1S?!#;]%S?L!~:5M!~:'M!}Q%N!#=y/!$K@-!sd$!$K@,!#ib'U!#=y+?O!#=y/!zi%!{G0!#8;0>u!$Sf$?PO4Q>zQ!#6+$QO4S?!v}$W!#>#8?:O1S?S!u>+2S?T!vI8!~W3NO2S?U!~W2?<O2Q?U!}Z$V!~W1N!~W,W!~W:O!~W+!&g_/!sa$?X!sa$Y!#>#T~Q;!+Jx$Q<4Q=;O4S?ZQ!#K5'!~y&!#JV$?[!#>&+3O2S?!+NB0>sQ3ZQ;Y!#xg$!w@+!#>&4N!#>&+?]!w]&^O4S?_O4S?`!#>,B!#?~$S?a!t%0;!&@P$?b!#@<$?c!#56+;u!#@<2!#>&5!sc$d!#>&$?eO2S?!s0$g!tS9!sl/>6!#=V>N!#=V%?h!#A=$!#=V'<5Q;y!#@x$?iO4S?jO!$^r%XQ!y{%W!y{&U!#=S5!#3r$>tQ58O3Q>t!#=^,?JQ!{:'!zk:Q!$$vD!~?5!sA8!s%%V!~B'k!~O/l!~b5m!s95n!~u'n!~u%o!+5U51!&ZL%!~}&m!~}%S?p!sI&5}!sD-lO!$%51?kO1S?qQ!$%5$?q!sb%rO5S?s!#JF5?BQ?\!#;G%tQ2>Q!#3+$u!#3+8;Q!~|1v!~|:S?w!#3#0oO2S?!&592?TO2Q?x!~&$y!#3#0o!#3#+z!#3#9s!#3#'{!#3#/oO1Q?{!sa$|!$$o4T!#=J&y!$$o+?rO3S?}O3S?~!$$r$!~R$Q!$$t@?p!$$t'!}|5!}G2?b!$MS$@0O4Q?gQ?jO4S@1!$$z&!$V>&?T!$V>$@2!{w'!$%B%!$$}3?wO2S@3!$$}+TQ>x!+4L&bQ!#<=$HO!,aJ'p!}S&!s60O!s62P!s62Q!s62R!s62S!s6123O!,`[;S@4Q!,bo9!s%~!s%>8!}Q3@5!}d4@6!s957!s958!s959!s95!#9>$Q?~p+01!$+q5!va+!#BH$oQ?~Q1rQ>x!}z$S@;!s4&4pQ@:O1S@<!$,-'?~!#C3+!#b3$>yO2S@=!~]%!$,1&@;!$,%$>y!~x$r!$,%$!t/&O6g02]NS@>!s8%Q@:!#F+&!tM$?O4!$,<&@3!$,<,?JQ!#33&!~l:!#6}B2!#6k0!sJ-<AO1S@!&bN4@A!s95B!#6W%@BO2O3S@C!#6W3!$+r,!sg$!sM$D!#6R5@@!#6R2<>O1S@E!#6R%@!$fs$@FO5S@G!#Bw0!$v;9>sQ3X!#TE$@HQ<cQ?PO4S@I!#Bz'@JO4S@Kp!#Bz:!#6z$9O1S@LO1S@M!ur+2S@Np!#7+9@O!#7+/@CO2S@P!#7+2vO2Q@PO3dS@Q!#7+/@C!#7+'@R!#7+8@!$fD'@!$D'/!sa$@S!sa$T!#7+H@FO3S@UO3S@V!#7+'!#Jb$!#7+=@D!$8z1!#C=-!tf$WQ?_O4S@XQ2>Q!#6r5v!#6r%Yp!#6rA@OO2S@Z!#6r1@4Q@9!tx%@V!~:?1S!~:,@V!~+&@EO2S@[!~:-!xR$\!~:+@!#To'rQ@=!z:%!~/+[!~//@F!~/+!sL$6Q!~&%@EQ@9!~&&!t=%]!~&-Z!~&1!zA'!yj:!#B%K!#Xv4!sS12wO1S@^!}x/!+|b4@!+[h3S@a!~F'a!};%b!$D%3!&~5,!sg$!sM$c!~F7_!~F3@^O1S@d!~F'd!sb%eO5S@f!#Ar;!~F0UQ3d!$Y2$@gQ;oQ>qO4S@hO4S@i!z>$!~F$j!~F9;Q!~61k!~6<l!~61bO2S@m!~62@NO2Q@m!}9$n!~61b!~6,o!~6:f!~6+p!~60bO1Q@p!sa$q!~6JeO3S@rO3S@s!~6,R!~6Cc!~6+@!%=$9?aQ3!#Ln%@tQ=5Q@0O4S@u!#B?+v!~K3@N!~K&w!~KDlO2S@x!~K68!u5%@s!~K@R!~K-s!~K'dO2S@y!~K-8O1S@z!~K,s!~K1d!~K/y!~K0e!~K,d!~K/dQ@8!~K'!t=${!~K-x!~K2!zF&!z#:!#=OE!~</!~K2O!}f%|!}y5}!s95~!~4'!#cO$A0!~43!&[5-!sg$!sM$1!~47|!~4317O1SA2!~4&A2!sb%3O5SA4!~40!}Y%!s2&IQ!#ip2mQ!#hd,>}O4SA5O4SA6O4SA7p!#YM<@LO1SA!#DU+2SA9!~9;A:!~90A0O2SA;!~93kO2QA;O3dSA<!~90A0!~9+A=!~99!uk$!~9$A>!~9/!sa$A>!sa$?!~9IA3O3SA@O3SAA!~9,!$ZVBA1!#=I4@!'Ax&!#AU%^O4SABO4SACQ2>Q!~$6k!~$%AD!~$CA:O2SAE!~$6!wz$QQAA!~$@Q!~$,AA!}r&A2O2SAF!~$-!yz$G!~$+AA!~$0!z3$!~$'AF!~$/A3!~$+!sL$!~$'A2Q@!+hP$D!t=&H!~$,AE!~$1!z='!yn:!#=ME!~$7>a!}`4A!+W+3SA!#ng$>QA!+eK$AK!}s3!+tT-!sg$!sM$L!}s6!t@$!}s02^O1SAM!}s'!#d|$ANO5SAO!#{=<!#l],3T!#l],APQ?\Q@hO4SAQQ2>Q!}s%!#dB9;Q!}k1S!}k<T!}k1KO2SA!#d=2A9O2QAU!|n$!#d=0AK!}k,!#d=9A!#d='A!#d=/!sa$AX!sa$Y!}kJNO3SAZO3SA[!}k,P!}kCL!}k+A!#hL,!#<\$!wB/4CQ!#a3,?iO4SA\O4SA]!}y3A9!}y&^!}yDTO2SA_!}y66!u2%A[!}y@P!}y-!#H:&AMO2SA`!}y-6O1SAa!}y,[!}y1M!}y/`!}y0N!}y,M!}y/MQ@!#rR&!t=%b!}y-_!}y2!zC&!y|:!#SLH;!}y312Q?KO1SAc!}n5d!s95e!~%'e!|v%f!+qT6w!#b}-!sl$!sR$g!~-6!tE$!#<{0!w+$h!~-'h!sb%iO5SAj!~-0!}V%!yp/!#8i$!s8&h!#oJ&!#oG$!#<x$kO4SAlp!#SK=!#SN$!-4^$AmO1SA!'Jq+2SAo!~@<p!~@1fO2SAq!~@3SO2QAq!}C$r!~@1f!~@,s!~@:j!~@+t!~@0fO1QAt!sa$u!~@JiO3SAvO3SAw!~@,O!~@Cg!$eL7!#p--3m!#p-,AxQ@WQ!#=;$yQ2>Q!~@6S!~@&z!~@DpO2SA{!~@6!sW$OQAw!~@@!'^^$2SA|!~C$w!~C'hO2SA}!~C-5O1SA~!~C,w!~C1h!~C/}!~C0i!~C,h!~C/hQ@5!~C'hO2SB0!~C-{!~C2!z[&!z#:!#SeH!~C79oO1SB1!~04B!$,M4B!$,M&B!$,M$B4!~C69>!~C/B!$,V%SB5!~C6!tE$!~C-!,2q&!#z_$SB6O5SB7!#=C5!#<|$!~;&g!$5I+3^Q!$5+%!~=$2>QAk!$1_&!#=:5!}x/B8!}x;B9!}x0B4O2SB:!}x3oO2QB:O3dSB;!}x0B!$-&+B<!}x9B!$-&'B=!}x/!sa$B=!sa$>!}xIB6O3SB?O3SB@!}x,N!}xBB5!#=:+y!#6<3t!#AJ/!#nP%O4SBAQ?gQA\O4SBB!}x4o!}x%BC!}xCB9O2SBD!}x5!#nJ$NQB@!}x@!#y0&BEQ4oQB@!}j&1UO2SB!#H8,1!{P$!#H8+B@!}x0!$^J$!s9&B!#H8/B6!}x+!sL$!}x'1UQ1o!}x&!t=%!#H8,BD!}x$!$0u'>y!'R{0f!{S'f!{S%IO2SBJO!'Rq8?e!#|`$BKO2SB!&HM&0SBM!$1T2>xQB!+}z$BM!ti$!sB1!%T{$SBN!y~%1:QBNQBN!$Fb/@=!si'!uj%!s3$!$1,&!z'0IO3SBOO3SBPQ9<!vL'!&[L+:QBPQBN!$1;54p!$PI&!$1@+!%GO+!$1@6!'S/1!$1@1!%[q+!$Pv$!$g8&p+01V!%[g1!#9v$!#>Y7!$&F%!{E%QQ2>QBB!$#S&!#3$$!$#S3!#6y9;!#6|3!s%5;Q!+Tk$SB!,4q4BS!s95T!#6~&T!yI%U!$29/!#6X/S!#6X+!sA3!#\O$3QBIO4SBV!#6]/B!#Ar,B!,I&&BLO2!~E$!v$'!#WR7A!$$C-2SBW!vL8!$1v1B!|D$X!#6K1B8O2QBXO3dSBY!#6K0U!#6K+Z!#6K9V!#6K'[!#6K/UO1QB[!sa$\!$1vS9PQ;y!$Hw%oQ<5O4SB]Q!$HT'4CQ<:Q;!,ZJ025O2SB^!#6E83!$1e3O!$1e%SB_O2!#6b'`!$HfD!$3^%3N!$3^$Ba!#BV/!t7/:!~5%!#Bf%BbQ4!t$2!%~K1!|s$!#AX%!$3x$!$U,+pQ;m!|;&SBc!y3'YQ!xg%X!xg&V!xg,!$0b1?fQBOO3QBLf0O5!$cF%!&0}%BdQ;!'J>,;K!$eb1B!&i7&!&~h%B!&i7,NO2SBg!$cO2!$o4%Bh!sp3iQ5xQ!$p`%!$et&9!$et@!#4L$O!$K+8Bj!$et<!$eJ%!$e=-!$q@$!$e=$O!$e~6R!$e~1RO2SBk!uU3T!sg71!&RB4!&R8-!$mpB!&u~'<!s8'!$n#$fO2SBlO3QBl!&dn+!$e/?SBmQ!$DN%Df0Q1r!'R4%fO!%h+%!&Xm%SBn!'RK&p+028O2O1!$c}F!t$%Q?dQBK!&_@+!sm'3O2SB!u1%!$c=,6!#9|'3!#:%&!&3#7!#:%+dp!'Hu4!#:%+!%[6+!#:Q$!&R#&p+01XOGSBp!#3kE}Q;m!$>c%cQ;pO4SBq!#s0,YQ<:!}=$!#3k-6O2SB!,`^&!~Z>!#3k$P!%mp+!~d'sO4SB!%vzB!#5S&3rQ<5O4!#5P/!t4/;!&?G$!#5`$SBuQ;!'tp0!'_\1!vZ%!#Y\&;!'][/;uQ<4!#5^'v!#3h&Z!#3h%Y!#3h%!-T+/!$K<%2s!$Au&Q1:!xe&!wG/!ue/BuQ4>Q!t-O0g02^hSBw!#F-%!yM$LQ1dQBo!|,&!$5h3JO2!$5Hn1T!s62U!$5h15!$5h=Byp!&0+&D!#4H%!#6F&zQB!&t13!#69&{O2SB|!#6<0}!#4T%!%#Z%B~Q!%#M-:`!#6l1C0Q5xQ!$to%!#6l&M!#6l@!}<%!#6l9C1!#6l<!#68%!#6'-!uG%T!#6l<S!#6l1SO2SC2!#6l2U!#6l:!#6o4!&ht-!%$/V2Q6|!&qn&7!#6p-SC3!$u5'C!&a2H<SC4!tu'If0Q1df1!#J/%Q1If1Q1df!-+n'!uQ'!$tR'SC5!#7C-9!''~,H!$}3%!$}YB8Q1q!|B2rQBxQ4pg02`DSC6QBy!#Dn$O4g02a_SC7!#8'%!tG+4O2SC8!#9;$QC8!}#%C9Q4p!$<a;@!'fd3SC:O1SC;O2SC<O3SC=!t5&!t$%C!#NU$SC>O3g02bJSC?!vX'S!wr%1Df!'F9$3!s9-!+W<$bo!#;1%1f0O3SC@O!+pk$!+q#$3SCAQC8QC!#|\&C8O2QC<QC>g02cMSCB!t9'!s%/r!t@0!s19!&Wc$D!s~%g02d3!tb+dVQ1r!%6G$!#T/'V!s+$WSCCQC9QC!$1a&C9O2QC;Q1fg02e:g02e_SC!tZ-4p!w3$!tR8C!tL&Q4pf0O1!#UA'C:Q1f!#S1&fO2O<SCEOBO<Q>;Q>=Q>>Q>@Q5xQ!#Av%!|~&Bj!~{A!#=>$!~{;F!%5~$CGO2SCH!#3%5!~M&!~@/!#3%$U!#3%<T!#3%1TO!~~4V!sd7BmQ!#@m0:!#@mJO4QC=!&wG+!$ST-5O2SCI!#B$$C;O!%=V$!|r'Yp+01Of0O!z7%5f1QCIf0O6!sI,Xp+01NQCI!$aG-50!$aG0g02f>SCJQ19f0g02fcSCKQ19g02gHO2SCLO3Q50!%nU2!#VM&4~!$`T&!sw'Q!sr&Q!sm$!#P],!&+b&!su/g02gmSCMQ10f0O1Q10f1O!-B;$SQ10f2O1!|w%!#3/'!%?+%!s/$!#b\$CN!#7K&!sI'!%?o$!s/$0!t?$!ss%3O1f!&wV&000SCOQC!'#m$0f4O1!t$$!%@%+hKf2!tJ%!%@':X2b!{h%Xi2Y2b!~f%Y!}-%Q!uJ4COpB112X!s+$Y!%@D'1!,Oo$2ho!,[C$CPQ!,N?'5Z!$HG%CPO2O3d!&pY%!#Yu&50QCP!#G9%:!,^0%1!#\K%!wx-!#[n$5!%C1%!sP%50O3eQCP!%+o,!xA+5Z!$eo,!xN'!%r5&50!$eo$CQQ4rQ50Q!$eo'SCR!xo/QCQQCLO3SCS!ti%eO3SCT!#[n/!{L$7!#I#'5p!&J$C!&Un+ep!#I+4!$f5+!#?>$!%@$&p+01[!&8WC;VQ<c!#G/$>oQ=8O4Q!#HI'5gQ<:Q<5!#Hl09!%&d:<4!#Gw%OQ;uO4!#]$+!+#~3!t{$!#Ur&CU!#GN%O4!#UoDo!t1&pQ<gO4SCVQ!#W4'!'c\1:!'Ot$=;!u417O2SC!-3307h!#I75!$E7&;p!#I7->UQ=5!#Kv%O4O4SC!w{$]!#H/%\!#H/%Z!#_0;!$,10!$u-0!#=\$!%_v&C!%_v$CZg02j!-8q'!$tw-1!#^O/!,`/'4zO!$ib%3SC[!#^J%!tv'50!tv8!#]Z1CZO2SC!%Nf%!#]Z+WO2QC\O3dSC]!#]Z/C!%^<'SC^!#]Z8!tX$O4O2SC_O!#]Z,!sa$C_!sa$`!#]ZS;YQ=5!y%%?\Q>UO4Q!xK+7hQ<:!x-$!xn/:!z|+!yR>!z`%T!#Pg+!y\%!z]D!|X'3\!|X5!t-/>!&#_%!|h28!|h28!&XS6T!zW'u!zW0sQ>R!|T+!#O]$^!$vr$]!x[&[!#]N5CSQ50f0O5g02k3SCa!#4O924!yP%22QCUp!%:|4mp!#4sa!$t>@!&3E+!#594Ofsf<p+01Jf1p!&X{5O]OBi2Z3sf!&hr$Zi2[2ST!s2$[!#8T$i2\2FR!s2$!/98&BoO2g02lLSCbp!$\:%6!#IR%1fO2!#99+O!&j'$ZOB!s$1!s<,!s0%!#ZI/!tx$!v]2!+QE@!v5A!w,,!%{l$!v?&Hp+01!/2?%!%[c%!%6R%!%[d63eQ!%_T$=9Q2YO3!uZ/!uJ/!&Uu~!&Uu3!u@&!&Uv-!&>|%!&/X%!&OE7eQ<I!wi1012S!s+$!vD$Df0f~f}O8i2]2V!#I`$]!#@F$RQ;iO1!#=H-!uP%jp!&`m/!&No6!&`m+!&No6!{v,!xS,!-U\6N!&N{Dm!&MV&Q9{!&MS1!&;>48!++d%Cc!#@m$?O4!&:[-!s+%;hQ3Z!&^t?!#5k%F!#5k+!&^|$!#5k:!%DC17!&S;$8^O!&ZV,;k!sJ/p!'Sr%CdO!&b;0!#5V&!&+~,jO!&`%QCc!#H]/!$vs;F!#6]%5g!#6]-9PQ8z!&bx'O4SCe!x7$!&N>%O!zB&M!#>6'<!&G{%Q20Q!sR'!&FK1Cd!&KE&Cf!&;47Cg!t&8O7Q<SQ<TQ!&Ha:!s+;4C!&]5&Q;[!&]21!&Ae=!&h~$!#QG-SCh!vB+!&3`-!xg,Z!xW@!ya&G!ya-c!ya?!%=M18H!ya%!&V3=p+!,E2$Ci!{X,!ya;k!yaTh!yaIG!ya&7!#g&/9}Q9L!|J+O4SCjp+01Q!#=C$P!x\&N!#=C34!yV6!&L{%<XQ!&LT3CgQ5WQCf!&LT5<ZQ!&L>/CfQ4P!&L>@!%k<-!x}&SCk!+A}%1!%k=3!wE$!si2f0!-&,$!sT0!&L}0!s]&JO2SCl!sO&!sF&!sC%F!sC&mQ3|!#Qk&!sG&Cl!s:$!su,Cm!t9+!#R:%n1Q!s}$!#[<%!%la&5]!%lA%!sf%!&j8&2f1!}S%n!t6'RQC@O1!s\,!#Sw$!tX,SCoQCn!sF,!#Tb$!sF,g02nR!%lh>!xV%!#\M%!tt%CopB1!s;$1123!y:%FQ1J!#[4%!'L<%!'}N$;>!#Zz5H!#Zz1H!#Zz-;!#h54Q<o!#]D-<o!#]D1>Y!#hm6>0Q>2Q>3Q>5Q:IQ:LQ:MQ:OQ!'yN$!'AF$!/HF%!'AF-PQ!'AF'BhO2QB{O!'A+2P!'A+-B|Q1LQB!,@V&!'@y+!'ix%CpeQCpQ6>Q!#jd%!&ex+9V!&ex'!#dD$F!tJ&9VQ1TQ!#_?%O2QCG!tR0!s@%Q!,m8'9VO2!+#}%CHQ1LQCG!s`'!t\$!#`]2!#Bx$O!#`]7!#`Z%qeQCq!'N@9!'N6D!'uUV!#{R$!,9~-Cr!%arB;!'uz+Cr!%apI!'8/'!#{m&JO3!'qx,HQ;8!'7j+f2!sF1!s+2!'Me'!'5L'U!'5L'UfA!yB$!'ML+R!y{,T!xg&!'45$M!s+$N!s+$!'oje!#m=%6O4!#]K&iO2SCsQ>!#Ca$Q;;Q!'Kf'!%jK1=>!|x/=>!|x3{!#rg<!%wI$Q!%w9$:N!~V6!$,M$!$,J0L!$&+P!'DxO!,b/G!$&N&P!'?:,!%h`+D!yjCQ1DQ;j!yN%Q1Lf1!%gv212;!#5y$!+f~$O!'\<A!x1%!s+$!%gH-!&_4;!xP&dO2!&_<&!%gM-Cf!%gM4Cf!%gM<!&rp~p!'8C4POGSCt!#DT+!&pH4!&o|7CkO2SCu!#Cr&<;Q<<O4SCvO4SC!&v^%!&Z5$!&i-5O!%bv3Ci!%Mp3C!,Rp'SC!&Y\2!u4$!#eo&!sD&!#?D/!%Mt$C!,S;2Ci!#fv'CiQCi!%Mt$p!#?F'Q?!,9S$!%Ms0Cs!#g&+!tH-!$Cn&Ci!#g+%yQ9<QCiQ!%Mu2CyQCi!$C`/CtQ!vC+M!vC8Q>dQ!%ak=!&w;1Cu!&jk&<4Q<6!#GW$!wR%!$5q%!%Y6$!&mZ6>jQ>kQ!%_xI;lQ!'%k-4>!&b8&;oQ;s!#Hw4!&lc1!#HY1GO2O2SC{!&lx1SC|!&}A&!u,%!&ly<!$;i&Ck!%EM$Ck!%EM,CtQ!uuBQ?4Q!%Z''!sR'!%Q1$!vI7?>Q??Q!%WsF!vF2C{!&Y2&C}!vI'SC~!wl$|O4SD0!ue$!&o_D?EQ?<Q!%W<0<8!|J4;v!|J+D1!#tT28G!{5'!sB&DQ8G!|F0!se+!|F'<8!|F+<8Q<8!%W<%8G!|D'Q8G!|B1!#5j$!s^$!#pN+!tH'!|H'<8!|H%D2Q9<Q<8!|H4D2Q<8!+[N5!#\L~!#5~4QOGSD3Q!wk&!y6&!wl4Q?NQ!%UZ1!xP%!{v>;w!&[k$D!{d/D5O4SD6!t;&T!t;8O7Q?VQ?WQ!%SgI!&oi<!uf$!}>$D7!%w5&D8!&Lw&SD9!#8]3!&ms0!~a,<nQ<rO!#h3%T!u0&!&k[6!}q1;v!}q%;v!}q-D3Q!uxBQ?oQ!%MD7C}Q<c!|p%D:Q2>Q!vn%;!st&v!vn:SD<Q?yQ?zQ!%KY6P!#x@%;{Q?}O3SD=!$[y+o!wB'!%KKD!vlD<i!%xN$D>!vo,SD?!$[y&TQ!%K=$S!$[k'Q!$[k3D<O2SD@!$[k+PQ;z!$<S2DO!$<S0J!$;k1K!s62L!s62M!s62!%K}BoO!$<S<DAQ@!&vU$QD=f}!$]S:!,8P$2Q4oQD=Q1rQ;z!%Fv$DB!s4&!%H=,D=!#492;{O2SDC!%H=0DB!$]S$;{Q!%H=,!t#&!$]S$!s3$Q@:Q!%H,-D@!$hB,D3Q!ytBQ@CQ!%E\1D:!#]j8;uQ3g!%\p$DDQ;yQD!}G$E!~|,FO4SDG!t>%!%>A$!{48HQ@QQ@RQ!%Ca6!{4-@UO3SDI!$o%L!%CS3D8Q=5!#33%J!|~$!zm/Yp!zmCHO2SDK!zm2DA!%C8%OQDIf}Q!$n2$DI!xX'EO2SDL!s4'!%Bi+D!'1$'rQDC!%Bi0DL!x[/!%Bi&!st&!x[+!%Bi$!%B^-DK!x[2!wCAQ@bQ!%?q7!#4G$!x[0pQ3]!%_W$DMQ;gQ;!~M$NO4SDO!vi$!x[$!&`i%!%8Q$!x[8QQ@nQ@oQ!%>-6!x[/rO3SDR!$idL!%=x,!xJ%!zo5<gQ3S!%Y0$DSQ;mQD>O4SDT!#4l+U!x}-w!x}DQO2SDV!x}68!u#%DRf}Q!$i7$DR!xo'dO2SDW!s4'!%=C+DR!x}1!%=C-DW!x}0e!x},d!x}/dQ@8Q!%=8-DV!x}2!weAQA0Q!%:b1D!+o=,!~8%!vu0qQ!'Eu,<0O4SDXO4SDYO4SD!#{4$!%3K%!xz8[QA<QA=Q!%8o6!xz-A@O3SD\!xz,M!xzB!%8a3!~W%!s2&DQ;yQ<eO4SD]O4SD^!z}$!xi-!%8S$!xi@[O2SD_!xi67!tn%D\!#8l<M!#8l,\!xw&A2O2SD`!s4'!$o6+D\!y,0!%8H/D`!y,/!%8H&!st&!y,+!%8H$!%8=-D_!y,2!wpAQAKQ!%5t=!#J^-3P!#J^,DaQ<cQ!#3%$b!w&$!y,$c!t;&S!y,<dQAVQAWQ!%416!y,/ZO3SDe!y,,L!y,C!%3{+!xc%!s2&!~_$!uO0^Q!'1m,<qO4SDfO4SDg!y;-^!y;D!~I$h!y;66!t|%De!y;=L!y;-e!y,'MO2SDi!s4'!%3b+De!y;1!%3b-Di!y;0N!y;,M!y;/MQ@6Q!%3W-Dh!y;2!w~AQAfQ!%1%1!xc%!}=0D!#}K,e!#Jq&!#Jn$!#3?$jO4SDk!t8&o!y8<lQArQAsQ!%/%6!y8/vO3SDm!y8,K!y8C!%-s8!#KY-3qQ!#KD,nQ=5Q!#3M$o!{I$!y8/z!y8DlO2SDp!y86!sW$KQDm!y8=K!y8-m!y&'hO2SDq!s4'!%-W+Dm!y81!%-W-Dq!y80i!y8,h!y8/hQ@5Q!%-L-Dp!y82!w~AQB4Q!%'~7!#3-$!s2&M!#`O+3[Q!'[V%O!#|F%D!,h1%S!$w]%!y28rQB;QB<Q!%&;6!y2-B?O3SD!%VA,J!y2B!%&,,!xZ%!u:0S!#5[/!#M2%O4SDtQ<nQ!#3D$u!y2,!%%w$!y2@rO2SDv!y25!$bY%QDs!y2=J!y2-s!x|&1UO2SDw!s4&!%%i,Ds!y201!%%i-Dw!y2/!%%i&!st&!y2+!%%i$!%%^-Dv!%%^0;{Q!%%=;<l!$Z6$DxO2SDy!#[U+z!&3k3z!%$R&DzQ!%%=1;z!%%=&D!&3^+D{QD{!%%=/DC!%%=,!sv'!#['&;{QBOO3SD|Q9<!uj'!%%/-D|QD!&3D60p!'J<~!#[02R!$5u1Dn!#@l2!#6a'!'HF%!zI%}!|R$u!#XD&!|R%!&w,4BUQ!%##1D!,R;,Dt!#Z1%DyO2!{?$!sv+W!sv8O7QBYQBZQ!$}7I!&rJ-3^!#[F2!',a$!&RS%!$o|'!}52!'=V'!$7@;8Q3l!'MH$D~!#8&/=!'<v'!$|42hQ!';B,!';1$!';-&!up%!';->!#a{%m!${d$Dy!${d,!+Lu%9dQ5yQ;B!#u_5!+A}%!&c7$!#u_$:E!#vS3!$$f&!sH&>Y!#w326!#w36BdQBeQBfQBi!$]c'C8!$wHO<kQDx!$wH'=!+Rn$!&[R~!&[R1p!|50TOGSE0!yq9!&Q6-3h!yq3!~u%!%I{&!zA'!y62!&Zg'O4SE1!yt3!%?]2V!zh&SE2!$v23TQ!&Xd,>[O4SE3!yi'V!yi&!&X7<!$ue+!#`c$!w7%!uo/!tl/E2Q4>Q!t-O0Q!$u`'!$l|$Q==!#`$2F!#`$1!#_`b!$v=A21!#`$=E4!,d>$@Q>GQ>IQ>JQ>K!{|${!{|0{!{|3L!{|8zQB}QB~QC0QC4QC5f0QC!yu$!zc$DO!$p%S!vc&1rQ==Q4pQC6QE4!$o|&Q!$ow'>WQ1rQ>XQC;O2SE5O3SE6!sB31fO2SE7O3Q!$o#FCAQ>WQ>W!$kn%>WO2QE5QE7Q!$nR^CCQ>XQ>X!s|'X!$mu&Q!$lp&!$5f,>7Q>:!$m&/!$jV36!$jVME6!$jV+>x!$jA4!~z$K!$jA/>w!$jA0Tp+01JQ>wO4QCRQ!$b~15p!%+p-!$Qa$!%+p;Pp!$TuC!#qt+!#>N6W!$L\7!%9?1!#4Z1!#OH$!%9Q%B^Q!%8`0BbQ?\Q!%6~$SE8p!%7%>QCZQ!$^b'!sR'!$^b$!%7U5QC]QC^Q!$]>I!%-f1!u:2N!u:%!%-x$BrQB!#}'/BuQ@W!%'H-!#yh$!%'G6!$Zi3Q!$Zd$!x5620!uR&nQB!wf$!$-;1ip!xYb!#wc@!$Rd+!#DG7f!&;n$p+01F!$Zi$!-'5+O]!$V{&!s+$!$ZV%!s+$!#[i&=<O2QC!ti$o!$ZK&==!$ZKe!#FT$!vD2!$1Y;!u6$!utA!vl,!0+86!0iY%!$J4%!$,M%!$J563e!$J&,i!$PZ%!$XC3]f0O1i2^1si2_1en200112^01021112_1112W!sX$^Q!+@8'5qQ:m!$@;6Q:l!vm%Q1!,$Z$lO2f1O6i2`2E!$6l$`i2a2E!#4|$ai2b2D!s>%bi2c2D!s>%c!w8,!s-A!wN0!z'$!y~2!09|,p!$6=C!$YZ$!03-&p+01B!w3%!/Ee%!-jz%!/Ef63eQ5H!$^OG^p!{j1!0;k-p!$\#C!+H7$!0A5&p+01@!04P-]!#O2&!$Qv,\O!%-`'!z9?QQ23Q4!0&\0wfvO2!#RR/fuO!%>6@!#O?@!uI7!$]z2!0&V$B!0&V%AQ2>f~!w00i2d3THR!z}$di2e2CP!s2$e!$MR$n2011000010121!$MP,6i2f2RM!s2$fi2g3G!s3&g!s_+0!s_9!t#Eh2H!sr%hi2i4SHB!s@%i!s`'1!s`<j3GOT!s3$j!sSC!tUEk2CF!s2$k!sr=i2l2!v\&li2m3Hn!se%mi2n2H!'>M$n!v0C!s+$7!vVL!sF4i2o3HA!+l^$oi2p3SR!#?v$pi2q3SR!#H6$q!t/Ci2r3SR!#;%$r!sSEs3SR!%#w$s!w2?!$lb$t2MI!sR$ti2u2W!xM%ui2v2MU!s2$vi2w4HLOH!s4$wi2x3HLO!s3$!/ix$[!s+$\i2y2P!$h'$yi2z2S!sW%!/Nt$!$hC%i2{2HA!s2${i2|4junk!s4$|i2}3shj!s3$}i2~2lo!s2$~!s+$!tX%Wi301apB0130i313s5!sJ$31i323s4!s3%2i333s3!s3%3i343s2!s3%4i353s1!s3%5i363s0!s3%!xV%Vi372m!vd$37i382fc!s2$8i391!z-$39i3:2t!sU$3:i3;2t5!s2$;i3<2t!xI$3<i3=2t!xH$3=i3>3s1!wS$3>i3?3s1!t/%?i3@2s9!s2$@i3A2s8!s2$Ai3B2s7!s2$Bi3C2s!t<%Ci3D2s!t<%Di3E2s!t<%Ei3F2s!t<%Fi3G2s!y=$3Gi3H2s!t:%Hi3I2a!sz%Ii3J2a!sz%Ji3K2a!sz%Ki3L2a!sz%Li3M2a!sz%Mi3N2t!sz%Ni3O2t!uC%Oi3P2t!t-%Pi3Q2tp!s2$Qi3R2g!s2%Ri3S2s!s2%Si3T3ra'!s3$Ti3U2r!x8%Uo").
Qed.

Lemma disjoint_from_sub : forall W L n A k, disjoint_from W L n -> (L <= A)%Z -> (0 <= k)%Z -> (A + k <= L + n)%Z ->
  disjoint_from W A k.
Proof.
  induction W as [|[lo hi] W IH]; intros L n A k H H1 H2 H3; cbn in *; [exact I|].
  destruct H as [H4 H5]. split; [lia| eapply IH; eauto].
Qed.

Ltac tr_hull MU WM HD H :=
  apply (rw_cells_transport asegs _ _ _ _ _ H MU WM); cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  eapply disjoint_from_sub; [exact HD| unfold img_hull_lo; lia| lia| unfold img_hull_lo, img_hull_hi; lia].

Lemma ps_cells_framed : forall (m m' : mem) W, ps_cells m -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W img_hull_lo (img_hull_hi - img_hull_lo) -> ps_cells m'.
Proof.
  intros m m' W PS MU WM HD.
  destruct PS as (CF & (GOT & SHB0 & HM) & (GRM & RM) & CP & THR).
  unfold g_got_common_flags, g_can_poison, g_cf_clear_shadow_mmap_threshold, g_got_real_memset, g_real_memset in *.
  refine (conj _ (conj (conj _ (conj _ _)) (conj (conj _ _) (conj _ _)))).
  - tr_hull MU WM HD CF.
  - tr_hull MU WM HD GOT.
  - tr_hull MU WM HD SHB0.
  - tr_hull MU WM HD HM.
  - tr_hull MU WM HD GRM.
  - tr_hull MU WM HD RM.
  - tr_hull MU WM HD CP.
  - tr_hull MU WM HD THR.
Qed.

Definition ps_K54ad0 (Q : machine_state -> Prop) (ra' sp gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (a n v : Z) : Prop :=
  forall t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    evt asegs Q
      (MS (mkR ra' sp gp tp t0 t1 t2 s0 (Z_to_bv 64 2147450880) (Z_to_bv 64 a) (Z_to_bv 64 (a + n - 8)) (Z_to_bv 64 v)
               a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x59990) fc None m (seg_rom asegs)).

Ltac ps_cells_destr PS :=
  let CF := fresh "CF" in let GOT := fresh "GOT" in let SHB0 := fresh "SHB0" in let HM := fresh "HM" in
  let GRM := fresh "GRM" in let RM := fresh "RM" in let CP := fresh "CP" in let THR := fresh "THR" in
  destruct PS as (CF & (GOT & SHB0 & HM) & (GRM & RM) & CP & THR);
  unfold g_got_common_flags, g_can_poison, g_cf_clear_shadow_mmap_threshold, g_got_real_memset, g_real_memset,
    musl_memset_entry, kLowMemEnd, kHighShadowEnd, kHighMemEnd, SHB in *;
  move CF at bottom; move GOT at bottom; move GRM at bottom; move RM at bottom; move CP at bottom; move SHB0 at bottom;
  move HM at bottom; move THR at bottom.

Lemma ps_j54a7c_k : forall (Q : machine_state -> Prop) ra' sp gp tp t0 t1 t2 a3 a5 a6 a7 s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 (F : bvmap 5 word) fc (m : mem) (a n v : Z),
  ps_args_ok a n -> ps_cells m -> mem_inv asegs m ->
  ps_K54ad0 Q ra' sp gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m a n v ->
  evt asegs Q
    (MS (mkR ra' sp gp tp t0 t1 t2 s0 (Z_to_bv 64 2147450880) (Z_to_bv 64 a)
             (Z_to_bv 64 n) (Z_to_bv 64 v) a3 (Z_to_bv 64 2147450879) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x5993c) fc None m (seg_rom asegs)).
Proof.
  intros until v. intros HA PS MI K.
  destruct HA as ((Ha & Hn & Hn0) & HR).
  ps_cells_destr PS.
  zstep. rewrite land7_ps by lia. zstep. ifF.
  do 2 zstep.
  replace (a + n + -8)%Z with (a + n - 8)%Z by lia.
  zstep.
  destruct HR as [HL|HH].
  - ifT. apply K.
  - ifF.
    do 8 zstep.
    assert (C1 : negb (bv_ltu (Z_to_bv 64 (-1)) (Z_to_bv 64 (a + n - 8))) = true).
    { unfold bv_ltu. rewrite (unsigned_lit_wrap (-1)), (unsigned_lit (a + n - 8)) by lia.
      change ((-1) mod 2^64)%Z with 18446744073709551615%Z. apply negb_true_iff, Z.ltb_ge. lia. }
    rewrite C1; cbv iota.
    do 5 zstep.
    zstep. ifF. zstep. ifF.
    apply K.
Qed.

Lemma ps_j54880_k : forall (Q : machine_state -> Prop) ra' sp gp tp t0 t1 t2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : mem) (a n v : Z),
  ps_args_ok a n -> ps_cells m -> mem_inv asegs m ->
  ps_K54ad0 Q ra' sp gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m a n v ->
  evt asegs Q
    (MS (mkR ra' sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 n) (Z_to_bv 64 v)
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x59740) fc None m (seg_rom asegs)).
Proof.
  intros until v. intros HA PS MI K.
  pose proof HA as HA0. pose proof PS as PS0.
  destruct HA as ((Ha & Hn & Hn0) & HR).
  ps_cells_destr PS.
  zstep. rewrite land7_ps by lia. zstep. ifF.
  do 8 zstep.
  replace (Z.land ((Z.b2z (2147450880 <? 2147450879) + -1) mod 18446744073709551616) 2147450879)%Z with 2147450879%Z
    by reflexivity.
  destruct HR as [HL|HH].
  - ifT. eapply ps_j54a7c_k; eassumption.
  - ifF.
    do 8 zstep.
    assert (C1 : negb (bv_ltu (Z_to_bv 64 (-1)) (Z_to_bv 64 a)) = true).
    { unfold bv_ltu. rewrite (unsigned_lit_wrap (-1)), (unsigned_lit a) by lia.
      change ((-1) mod 2^64)%Z with 18446744073709551615%Z. apply negb_true_iff, Z.ltb_ge. lia. }
    rewrite C1; cbv iota.
    do 5 zstep.
    zstep. ifF. zstep. ifT.
    do 3 zstep.
    zstep. ifF. zstep. ifT.
    eapply ps_j54a7c_k; eassumption.
Qed.

Lemma ps_entry_k : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : mem) (a n v lo : Z),
  ps_args_ok a n -> (0 <= v < 256)%Z -> ps_cells m ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64)%Z -> (kHighShadowEnd + 8 <= lo)%Z -> mem_inv asegs m ->
  (forall (m1 : mem) (junk : list byte),
     rw_cells asegs m1 (bv_unsigned sp - 64) [CB 8 junk; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     stk asegs m1 lo (bv_unsigned sp - 64) ->
     munch [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
     ps_K54ad0 Q ra (Z_to_bv 64 (bv_unsigned sp - 64)) gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m1 a n v) ->
  evt asegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 n) (Z_to_bv 64 v) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ps_entry) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros HA Hv PS ST HLO HLOH MI K.
  pose proof HA as HA0. pose proof PS as PS0. unfold ps_entry.
  pose proof (ps_shad_range a n HA) as (SR1 & SR2 & SR3 & SR4).
  destruct HA as ((Ha & Hn & Hn0) & HR).
  ps_cells_destr PS.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  carve_frame 64%nat ST.
  zidle_begin_rw sp 64%Z MUz WMz.
  do 8 zstep.
  do 1 zstep.
  zidle_end MUz WMz.
  replace (bv_unsigned sp + -64)%Z with (bv_unsigned sp - 64)%Z in * by lia.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (PSm : ps_cells mm) by (unfold ps_cells, m2s_cells, setshadow_cells, g_got_common_flags, g_can_poison,
      g_cf_clear_shadow_mmap_threshold, g_got_real_memset, g_real_memset, musl_memset_entry, SHB, kHighMemEnd;
      refine (conj _ (conj (conj _ (conj _ _)) (conj (conj _ _) (conj _ _)))); assumption) end.
  clear PS0.
  destruct (Z.eq_dec v 0) as [V0|V0].
  - ifT. eapply ps_j54880_k; try eassumption. eapply K; eassumption.
  - ifF. do 4 zstep. ifF. eapply ps_j54880_k; try eassumption. eapply K; eassumption.
Qed.

Lemma poison_small_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (a n v lo : Z) (shj : list byte),
  ps_args_ok a n -> (0 <= v < 256)%Z -> (v <> 0 \/ n / 8 < 0xffffffffffffffff)%Z ->
  rw_cells asegs m (shad a) [CB (Z.to_nat (n / 8)) shj] ->
  ps_cells m ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64)%Z -> (kHighShadowEnd + 8 <= lo)%Z ->
  mem_inv asegs m ->
  evt asegs (poison_small_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a n v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 n) (Z_to_bv 64 v) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ps_entry) fc None m (seg_rom asegs)).
Proof.
  intros until shj. intros HA Hv Hsmall SH PS ST HLO HLOH MI.
  pose proof (ps_shad_range a n HA) as (SR1 & SR2 & SR3 & SR4).
  unfold kHighShadowEnd in *.
  eapply ps_entry_k; try eassumption.
  intros m1 junk FR ST1 MU1 WM1 MI1 t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6'.
  pose proof (rw_cells_transport asegs _ m m1 _ _ SH MU1 WM1 ltac:(cbn [disjoint_from]; simpl_sizes; lia)) as SH1.
  pose proof (ps_cells_framed m m1 _ PS MU1 WM1 ltac:(cbn [disjoint_from]; unfold img_hull_lo, img_hull_hi; lia)) as PS1.
  eapply ps_j54ad0; try eassumption.
  eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
Qed.
