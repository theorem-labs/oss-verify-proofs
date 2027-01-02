(*           (                ,    ): the 11-15 image bound literal of `rng RNG` is written in the approved span form
   `rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)` (as the r2 imports SendTree6a_1 / LmatchApi6a and BtFrameFk6a) *)
(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (ASan longest_match, from unit-d's parked part A,          ): part B of the walk for
   LmatchApi6a.longest_match_run6aF: what the loop states give (the window and prev cells, the shadow of the state,
   the window and prev, all kept under LINVa's agree_out), the match_start store, and the chain body: from the chain
   loop's head (+0x1dc) to a reject (+0x55c) or to the compare loop's head (+0x270). D6U/Lmatch6u_run.body_step's
   run, on the ASan code: each window byte behind its shadow byte, plus the scan side's two shadow bytes (s5 / s7).
   r1 (unit-d, with part A's S17 fix): the Zify override Local, so it does not reach the files that require this one. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz LmatchModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Lmatch6u_run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import LmatchApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Lmatch6aA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Lmatch6aB () := KReplay.lz_vm "##bhI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr23D6A9Lmatch6aA3svA00C!szp5LINVa!u^25Logic3and00C9!t=T2E16MemRel9!s7$_out!u+q3LFa!tg`4cell!tbg6Segs6a8s6a_segsC56Stdlib6ZArith6BinInt1Z3add!zu>Z!zPI1K!zP;3nat!sj/!sE71!tO@3!wjq2a1!sws8!sws9!zUra18!sxt!trt20!sxt1!sxt2!sxt3!sxt4!sxt5!sxt6!sxt7!#9wqnicev!#7sX8DSLayout8p_windowC:!snT8ZlibSpec6zmodel<DeflateState;ds_strstart!#9g_6mapped!#8m<sub!vwg4DS6a9ds6a_SIZEC!#=o7not!#>072eq!#B:-!#A&92C8!tvT7CatExec6wbytes!viY:SymEx2Expr2zwC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tO%!{&p6lma_hi!xK<2leC;!t?a7!{O%A:HIGHMEM_LO!u:g;!u:%Api6a:LM_FRAME6a!ze=pow!yQ9or!#He?Z!#@I3!#E;,!#@d<4list02!#HV;4prod!zr>!sF%!t-C1!~9`@!s7$_out_!{D&!v\;>pow_pos_nonneg!yF>!}V94True00!s^<:pow!t&&K!~>;1!vj<:comparison!t2>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!vi$!#M;-!wE80K!sr56VarMap1!xk$!sD>!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!{O%!t|D5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#KF<!v>%!uvG!t5F3!wl<8B!sm&C!z]@CZ!sT$Checker_sou!xI?bool!#3j>!sF$1!t@A=!t@0C!{9<4find!#=L78eq_ind_r!tw<3nat!}p>6of_nat!v}E7C!t0;6length!#>?]D!sh%_!#<|0!#6}^;sub_frang!sobA!so-_later!#8e`!su/here!st`?cell_write_sam!ssa@!ss-other!y&E4!#7J?3!sD@!~TG6!uG`=!#H+$!#<n&!z]VStoreOk<!sh%_grows".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* part A's read hook: MemRel's cell / cells reads behind ShadowSym's shadow bytes *)
Local Ltac symex_read_hook ::= first [ sh_rd | lma_cells_rd ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variables (RNG : footprint) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (ds : deflate_state) (ra : word).
Hypothesis HA : LMA RNG mem S sp p ds ra.
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation w := (ds_window ds).
Local Abbreviation pv := (ds_prev ds).
Local Abbreviation WL := (arr_len (ds_window ds)).
Local Abbreviation PL := (arr_len (ds_prev ds)).
Local Abbreviation strstart := (ds_strstart ds).
Local Abbreviation strend := (ds_strstart ds + 258).
Local Abbreviation LINV := (LINVa mem S sp p ds).

Let Hwb := lma_wb _ _ _ _ _ _ _ HA.
Let Hpb := lma_pb _ _ _ _ _ _ _ HA.
Let HS := lma_S _ _ _ _ _ _ _ HA.
Let HW := lma_W _ _ _ _ _ _ _ HA.
Let HPV := lma_PV _ _ _ _ _ _ _ HA.
Let Hdisj_spS := lma_dspS _ _ _ _ _ _ _ HA.
Let Hdisj_spW := lma_dspW _ _ _ _ _ _ _ HA.
Let Hdisj_spP := lma_dspP _ _ _ _ _ _ _ HA.
Let Hdisj_SW := lma_dSW _ _ _ _ _ _ _ HA.
Let Hdisj_SP := lma_dSP _ _ _ _ _ _ _ HA.
Let Hstr := lma_str _ _ _ _ _ _ _ HA.
Let Hwm := lma_wm _ _ _ _ _ _ _ HA.

(** * The footprint facts, as part A states them *)
Lemma HRFb : rng RNG (sp - 144) 144.
Proof. exact (lma_rf _ _ _ _ _ _ _ HA). Qed.
Lemma HRSb : rng RNG S 5968.
Proof. exact (lma_rS _ _ _ _ _ _ _ HA). Qed.
Lemma HRWb : rng RNG W WL.
Proof. exact (lma_rW _ _ _ _ _ _ _ HA). Qed.
Lemma HRPb : rng RNG PV (2 * PL).
Proof. exact (lma_rP _ _ _ _ _ _ _ HA). Qed.
Lemma HRIb : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (lma_ri _ _ _ _ _ _ _ HA). Qed.
Lemma HRSdb : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. apply lma_shz_rng_div; [lia | lia | exact (lma_rSs _ _ _ _ _ _ _ HA)]. Qed.
Lemma HRWdb : rng RNG (W / 2 ^ 3 + 2147450880) ((W + WL - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof. apply lma_shz_rng_div; [lia | lia | exact (lma_rWs _ _ _ _ _ _ _ HA)]. Qed.
Lemma HRPdb : rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * PL - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof. apply lma_shz_rng_div; [lia | lia | exact (lma_rPs _ _ _ _ _ _ _ HA)]. Qed.

Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lma_div_lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_prev p] => acc_div HRPdb
      | context [p_window p] => acc_div HRWdb
      | _ => acc_div HRSdb
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRFb
      | context [p_prev p] => acc_by HRPb
      | context [p_window p] => acc_by HRWb
      | context [S] => acc_by HRSb
      | _ => acc_by HRIb
      end
  end.

(** * What a loop state gives *)
Lemma LFa_disj_sh : forall P len, amem_rng P len -> 0 < len ->
  disj_franges (LFa S sp) (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  intros P len HP Hl y Hy Hin. unfold LFa in Hin. cbn [in_franges] in Hin.
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as Hhi. pose proof (lma_aS _ _ _ _ _ _ _ HA) as AS.
  unfold LM_FRAME6a in Hhi.
  destruct Hin as [Hin|[Hin|[]]].
  - assert (AF : amem_rng (sp - 144) 144) by (unfold amem_rng; right; lia).
    exact (shadow_rng_apart (sp - 144) 144 P len AF HP Hl y Hy ltac:(cbn [in_franges]; left; exact Hin)).
  - assert (AM : amem_rng (S + 176) 4) by (unfold amem_rng, ds6a_SIZE in *; lia).
    exact (shadow_rng_apart (S + 176) 4 P len AM HP Hl y Hy ltac:(cbn [in_franges]; left; exact Hin)).
Qed.

Lemma LINV_shz : forall m ms sv, LINV m ms sv ->
  shz0 s6a_segs m S ds6a_SIZE /\ shz0 s6a_segs m W WL /\ shz0 s6a_segs m PV (2 * PL).
Proof.
  intros m ms sv (Hag & _).
  pose proof (lma_zS _ _ _ _ _ _ _ HA) as ZS. pose proof (lma_zW _ _ _ _ _ _ _ HA) as ZW.
  pose proof (lma_zP _ _ _ _ _ _ _ HA) as ZP.
  pose proof (lma_aS _ _ _ _ _ _ _ HA) as AS. pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW.
  pose proof (lma_aP _ _ _ _ _ _ _ HA) as AP.
  split; [|split].
  - eapply shz0_agree; [exact Hag | apply LFa_disj_sh; [exact AS | unfold ds6a_SIZE; lia] | exact ZS].
  - eapply shz0_agree; [exact Hag | apply LFa_disj_sh; [exact AW | lia] | exact ZW].
  - eapply shz0_agree; [exact Hag | apply LFa_disj_sh; [exact AP | lia] | exact ZP].
Qed.

Lemma LINV_win : forall m ms sv, LINV m ms sv -> cells s6a_segs m W 1 1 WL (wb w).
Proof.
  intros m ms sv (Hag & _).
  assert (H0 : cells s6a_segs mem W 1 1 WL (wb w)).
  { intros i Hi. unfold wb. rewrite Z.mod_small by (apply Hwb; lia). exact (lma_win _ _ _ _ _ _ _ HA i Hi). }
  refine (cells_agree_out s6a_segs (LFa S sp) mem m W 1 1 WL (wb w) Hag _ _ _ _ H0); try lia.
  unfold LFa, LM_FRAME6a in *. apply disj_franges_cons; [lia|]. apply disj_franges_cons; [unfold ds6a_SIZE in *; lia|].
  apply disj_franges_nil.
Qed.

Lemma LINV_prev : forall m ms sv, LINV m ms sv -> cells s6a_segs m PV 2 2 PL (pb pv).
Proof.
  intros m ms sv (Hag & _).
  assert (H0 : cells s6a_segs mem PV 2 2 PL (pb pv)).
  { intros i Hi. unfold pb. rewrite Z.mod_small by (apply Hpb; lia). exact (lma_prev _ _ _ _ _ _ _ HA i Hi). }
  refine (cells_agree_out s6a_segs (LFa S sp) mem m PV 2 2 PL (pb pv) Hag _ _ _ _ H0); try lia.
  unfold LFa, LM_FRAME6a in *. apply disj_franges_cons; [lia|]. apply disj_franges_cons; [unfold ds6a_SIZE in *; lia|].
  apply disj_franges_nil.
Qed.

(* the match_start store keeps the invariant, with the stored value *)
Lemma LINV_write_ms : forall m ms sv v,
  LINV m ms sv -> LINV (wbytes m (zw (S + 176)) (Z_to_le_bytes 4 v)) v sv.
Proof.
  ltac2:(KReplay.run1z (kr_t_Lmatch6aB ()) [] "#+9ap%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15!sY%;O1S1<pB1000g002]S1=g003;Q!s-$4OS1>p,3memp,1Sp,2spp,1pp,2dsf3f2f1O8g005cS1?g006>S1@g007E!sU+O2S1A!si%f4O3Q!sN$8WS1Bg009YS1Cf4g00:mS1Dp,1Sg00;JS1E!u]2;hS1FQ1F!s7$!uf&GO1S1HO1!s4%I!s,%JO2S1Kg00<MS1LQ!s%'g00<l!sQ%O1S1Mf3O5Q1?Q1BQ1Cf4Q1D!t|$g00=KS1N!v?$S1OO2S1PQ!sn-Q1M!sl,Qg00=iS1Rf2O1!sv8Q1NQ!wT%SO2S1TQ!sZ$?:S1U!sZA!us+F!ue+V!s,%WO1S1XO2S1Y!st%@KS1Z!stA!xy$[O2S1\!sZ%A\S1]!tPJG!ue'^O1S1_O2S1`!sl%BnS1a!slD!u#$bO1S1cO2S1d!sb%D@S1e!uzM!u},f!t]'gO1S1hO2S1i!sy%ERS1j!syA!{u$kO2S1l!sZ%FdS1m!tUM4!xk,nO1S1oO2S1p!sq%H6S1q!sqD^!sd%rO2S1s!s_%IHS1t!s_AIO1S1uO2S1v!sZ%JZS1w!t;Db!t;%xO2S1y!s_%KlS1z!ugMV!ug'O1S1{O2S1|!sn%M>S1}!snD!w6$~O1S20O2S21!sb%NPS22p,2ds!tUKfO1S23!tX+24O2S25Q1QQ1Dg00OdS26p,1pO1Q1E!zq%2S27!t'@g!sq%8O2S29!sq%Q1DQ!so'g00Pl!ts'2Q!#4@%F!uJ$!s$$2S2:!t/$g00RHS2;f4g00SLS2<!t6&!sY%n!t6%=O2S2>Q2=O3Q1?Q2;f4!#5F%SiS2?O3Q1:g00U<S2@g00UUS2AQ1<!#69%0!t_$UoS2BQ1;O1S2CO3O1S2DQ2@Q!sP$f6f1O1Q!s?%!#7y$i201xpB1120O2!s$GQ!#8=<g00VQS2Ef5g00WSQ1KO1S2Fg00XWS2GQ1Mf2O2O3f2f3O8f0Q1@Q!#8H'6!uk%!wP%7Q1KQ1Mf6!we/7Q1P!wK$Rf5!y+17Q1T!s@$U!s@6Y!s@$Z!s@6\!s@$]!s@6`!s@$a!s@6d!s@$e!s@6i!s@$j!s@6l!s@$m!s@6p!s@$q!s@6s!s@$t!s@6v!s@$w!s@6y!s@$z!s@6|!s@$}!s@5!|~$Q!|y87Q!|M%!|217Q!{p%!{?&Q2;f7Q!zs17p,1SQ!zn&Q!z=/9!z=4!z8Q!tS'8!y5&!th08!y5,6!u@18!y5,!s@5!y5'!s@5!y5'!s@5!y5'!s@5!y5'!s@5!y5'!s@5!y5'!s@5!y5'!s@5!y5'!s@5!y5'!s@5!y5'!s@5!y5'!s@4!y5>8!y588!y558!y528!y5<:!y5^!#4E=Q2Ef9Q2FQ!#41$6O2O3f6f7!#41$!u,$:!yg&9!uB/;!yg,9!ur1;!yg,!s@5!yg'!s@5!yg'!s@5!yg'!s@5!yg'!s@5!yg'!s@5!yg'!s@5!yg'!s@5!yg'!s@5!yg'!s@5!yg'!s@5!yg'!s@4!yg>;!yg8;!yg5;!yg2;!yg<=!yg`!tQ'<!xv,:!u%1<!xv,!s@5!xv'!s@5!xv'!s@5!xv'!s@5!xv'!s@5!xv'!s@5!xv'!s@5!xv'!s@5!xv'!s@5!xv'!s@5!xv'!s@5!xv'!s@4!xv><!xv8<!xv5<!xv2<!xv<>!xv\!#3]A=!#3]+:O2O3f:f;!#3],>!yP,<!u[1?!yP,=!s@4!yP'!s@5!yP'!s@5!yP'!s@5!yP'!s@5!yP'!s@5!yP'!s@5!yP'!s@5!yP'!s@5!yP'!s@5!yP'!s@5!yP'!s@4!yP>?!yP8?!yP5?!yP2?!yP<A!yP^!tO'@!xZ,>!u#1@!xZ,!s@5!xZ'!s@5!xZ'!s@5!xZ'!s@5!xZ'!s@5!xZ'!s@5!xZ'!s@5!xZ'!s@5!xZ'!s@5!xZ'!s@5!xZ'!s@4!xZ>@!xZ8@!xZ5@!xZ2@!xZ<B!xZZ!#3&AA!#3&+>O2O3f>f?!#3&,B!y4,@!uY1C!y4,A!s@4!y4'!s@5!y4'!s@5!y4'!s@5!y4'!s@5!y4'!s@5!y4'!s@5!y4'!s@5!y4'!s@5!y4'!s@5!y4'!s@4!y4>C!y48C!y45C!y42C!y4<E!y4\!tM'D!x>,B!t}1D!x>,!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@5!x>'!s@4!x>>D!x>8D!x>5D!x>2D!x><F!x>X!~JBE!~J,B!~J$BfC!~J-F!xp,D!uW1G!xp,E!s@4!xp'!s@5!xp'!s@5!xp'!s@5!xp'!s@5!xp'!s@5!xp'!s@5!xp'!s@5!xp'!s@5!xp'!s@4!xp>G!xp8G!xp5G!xp2G!xp<I!xpZ!tK'H!wz,F!t{1H!wz,!s@5!wz'!s@5!wz'!s@5!wz'!s@5!wz'!s@5!wz'!s@5!wz'!s@5!wz'!s@5!wz'!s@4!wz>H!wz8H!wz5H!wz2H!wz<J!wzV!}jBI!}j,F!}j$FfG!}j-J!xT,H!uU1K!xT,I!s@4!xT'!s@5!xT'!s@5!xT'!s@5!xT'!s@5!xT'!s@5!xT'!s@5!xT'!s@5!xT'!s@4!xT>K!xT8K!xT5K!xT2K!xT<M!xTX!tI'L!w^,J!ty1L!w^,!s@5!w^'!s@5!w^'!s@5!w^'!s@5!w^'!s@5!w^'!s@5!w^'!s@5!w^'!s@4!w^>L!w^8L!w^5L!w^2L!w^<N!w^T!}2BM!}2,J!}2$JfK!}2-N!x8,L!uS1O!x8,M!s@4!x8'!s@5!x8'!s@5!x8'!s@5!x8'!s@5!x8'!s@5!x8'!s@5!x8'!s@4!x8>O!x88O!x85O!x82O!x8<Q!x8V!tG'P!wB,N!tw1P!wB,!s@5!wB'!s@5!wB'!s@5!wB'!s@5!wB'!s@5!wB'!s@5!wB'!s@4!wB>P!wB8P!wB5P!wB2P!wB<R!wBR!|RBQ!|R,N!|R$NfO!|R-R!wt,P!uQ1S!wt,Q!s@4!wt'!s@5!wt'!s@5!wt'!s@5!wt'!s@5!wt'!s@5!wt'!s@4!wt>S!wt8S!wt5S!wt2S!wt<U!wtT!tE'T!v~,R!tu1T!v~,!s@5!v~'!s@5!v~'!s@5!v~'!s@5!v~'!s@5!v~'!s@4!v~>T!v~8T!v~5T!v~2T!v~<V!v~P!{rBU!{r,R!{r$RfS!{r-V!wX,T!uO1W!wX,U!s@4!wX'!s@5!wX'!s@5!wX'!s@5!wX'!s@5!wX'!s@4!wX>W!wX8W!wX5W!wX2W!wX<Y!wXR!tC'X!vb,V!ts1X!vb,!s@5!vb'!s@5!vb'!s@5!vb'!s@5!vb'!s@4!vb>X!vb8X!vb5X!vb2X!vb<Z!vbN!{:BY!{:,V!{:$VfW!{:-Z!w<,X!uM1[!w<,Y!s@4!w<'!s@5!w<'!s@5!w<'!s@5!w<'!s@4!w<>[!w<8[!w<5[!w<2[!w<<]!w<P!tA'\!vF,Z!tq1\!vF,!s@5!vF'!s@5!vF'!s@5!vF'!s@4!vF>\!vF8\!vF5\!vF2\!vF<^!vFL!zZB]!zZ,Z!zZ$Zf[!zZ-^!vx,\!uK1_!vx,]!s@4!vx'!s@5!vx'!s@5!vx'!s@4!vx>_!vx8_!vx5_!vx2_!vx<a!vxN!t?'`!v&,^!to1`!v&,!s@5!v&'!s@5!v&'!s@4!v&>`!v&8`!v&5`!v&2`!v&<b!v&J!yzBa!yz,^!yz$^f_!yz-b!v\,`!uI1c!v\,a!s@4!v\'!s@5!v\'!s@4!v\>c!v\8c!v\5c!v\2c!v\<e!v\L!t='d!uf,b!tm1d!uf,!s@5!uf'!s@4!uf>d!uf8d!uf5d!uf2d!uf<f!ufH!yBBe!yB,b!yB$bfc!yB-f!v@,d!uG1g!v@,e!s@4!v@'!s@4!v@>g!v@8g!v@5g!v@2g!v@<i!v@J!t;'h!uJ,f!tk1h!uJ,!s@4!uJ>h!uJ8h!uJ5h!uJ2h!uJ<j!uJF!xbBi!xb,f!xb$ffg!xb-j!u|,h!uE1k!u|,i!s@3!u|>k!u|8k!u|5k!u|2k!u|<m!u|H!t9'l!u-,j!ti1l!u-?l!u-8l!u-5l!u-2l!u-<n!u-D!x&Bm!x&,j!x&$jfk!x&-n!u`,l!uC1o!u`?o!u`8o!u`5o!u`2o!u`<q!u`F!t7'p!tj?p!tj8p!tj5p!tj2p!tj<r!tjB!wJBq!wJ,n!wJ$nfo!wJ-r!uD?s!uD8s!uD5s!uD2s!uD<u!uDD!t5't!tK8t!tK5t!tK2t!tK<v!tK@!vgBu!vg,r!vg$rfs!vg-v!t}8w!t}5w!t}2w!t}<y!t}B!t3'x!t35x!t32x!t3<z!t3>!v0By!v0,v!v0$vfw!v0-z!te5{!te2{!te<}!te@!sc$|!ss2|!ss<~!ss<!uXB}!uX,z!uX$zf{!uX$2;f~!tM1p+01!$93;p+01!$96<!sg,A!sg?C!sg:!u:A!tI$!u=,~!u=$~!t|$!u@&!t&$!tG?!$/r:g00YTp,3RNG!tO;p,2rap,2HAO8!$co$ZiS2Hg00[EQ!$cm%g00\XO2S2IO2Q2H!s:'^3S2J!$d1&!$l%$2K!s6$!$l<$HO1S2LO1S2MO1S2NO2S2OO2S2PO2p,9Hdisj_spSg00^PS2Q!t%'p,1S!t7$Q1!$2]'2S2RQ2IO2O2p,2HS!wX$Hg00^jS2S!sX%S2TQ2HQ2RQ2JQ!tX/23O1S2UO1S2VO1S2WO2S2XO2O2g00_HS2YQ1@g00_cS2Zg00`CQ1=Q1=O2S2[g00`cS2\!s9%!yi&4S2]Q2ZQ2[Q!s@+1!t@%4O1S2^O4g00aCS2_Q2[O1S2`O3S2aO3S2b!wQ%!xh&H!xh+p+01EO2S2cO3S2dO3S2e!#3I'Q2d!$X1$!sL%5S2f!sB1!$Kn%!x|$O1O5S2g!sG1!$@3%!sG-h!sG1!$50%!sG-i!sG1!$&e%!sG-j!sG1!#xz%!sG-k!sG1!#oo%!sG-l!sG1!#gD%!sG-m!sG1!#_Q%!sG-n!sG1!#X>%!sG-o!sG1!#Qc%!sG-p!sG1!#Kh%!sG-q!sG1!#FM%!sG-r!sG1!#Aj%!sG-s!sG0!#=g3S2t!sG1!#:G'S2u!s@1!#7W'S2vQ1?Q2;!s=$!#5?$S2w!s:+!|H$!$|S0!$|K&!s+$2L!$rV+!$q++xO3S2y!#3i1!zi&J!zi0GO2S2zf1O4!#4#5S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>!}m$acQ!|X'p!|U$1KQ2cp+01Ag00c1S3?Q2KQ!~J$3@g00cYS3AQ2SQ2KO2S3BQ2H!s4$WO2Q!s?&XO2!u;%S3C!s/'D!sN'!s\$Eg00d5S3Fg00dQS3G!t2%f1O3pB0000i212HapB0121S3HQ3EQ3F!si'!t-+!vC$1S3IQ!tt&NO2S3JQ!td,N!td,O!td,K!s/'L!t#&!tO&N!tO,!tI'M!tI1O!tI3N!tI&1EQ2UO1S3OO2S3P!tQ,3O!tQ,JQ2K!s7$S3Q!t\,R!s/'S!t\03O!t\5T!t\0!sk,!t\'Uf1g00e5S3Vg00eOg00f5!w='O2Q3BeS3WO1S3XQ3Rf4Q!s3%YQ3Kf7!s3&ZQ3Cp-0Q1=Q2_g00fVS3[O1g00gBS3\Q!s3'bS3]Q1=f!zG$^g00h@S3_Q1=!sE$h^S3`g00iBS3a!s;'imS3bg00jLS3cQ3cg00jlS3dg00kLS3eQ!sQ&Q3bQ!sG$Q!sB$l0S3f!sB;TS3g!%0Q$m?S3h!u,$SO2S3ig00mbS3jg00nIS3kQ1=Q1!|;$lO4g00nlS3mO7g00oL!t+7f3O6S3nO7Q2BQ3cO1Q!tT9Q!tO$Q3iQ3jg0100S3o!s7$lQ!t^%1JO2S3pO3S3qO4Q3mO7O8g010S!su,dO2S3rg0115f0f2Q3Vg011gS3sg012GS3tO2Q2AQ!s6%gf0f!x>$tO3dg013S!un%f1O3O4S3ui224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!y~$5i264__p!s4%6!xz&1?!z4%f0O2f1!#?>$2SQ1Df1!uW&v!zL05!s+$6f0!#?g-xO2!}u%!#Av$HSO3i277__arith!tZ$7i286__sat5!s6$8i29!s6%3!s6$9i2:!s6%1!s6$:i2;!s6%0!s6$;!s<'<!s<%2!s6$<!sb'=!s<%4!s6$=!t0%S3wg0142S3xg014PS3yQ1MQ3y!u1%Q1Kg014oS3zf0O!{U${!#AQ,8O1S3|O2S3}O2i2>1n!vV$>S3~Q3@Q3DQ3HQ3IQ3JQ3LQ3MQ!#3:'!s\$40!#32,|!#32'3}!#3#'4!#8a%S42!#3#0|!#3#343!#3#0}!#3#144Q3PQ3SQ3TQ3UQ!~d$Q3YQ41Q3ZQ3Kf:!~c%45!~c/!~Q$Q!~Y&Q3^Q!~E&Q3`!{v9!~#8Q3n!|OB!|D12xO2S46O3!|e%5OS47!sG$!sD%KO2S48Q11Q2VO!{]$!|g%!}dK!t;%q!su'^O2S49O3S4:Q3jQ!t9%48Q1!s:$;!}m+Q3rQ3u!|e%!|Y%!|P%!|H%!|@2f1!yX%f0!{a,!#H`&Q3v!tD$!wk3!|F-T!|5-!|&'?!z~%7!s6$?!z~%!{B%!{^%!{j/!{`/!{V/i2@!sl%6!s6$@!sr%S4<g0162Q1;Q2cO2S4=g016R!#Gy,4>O6Q3xQ!|-'g017bQ2bQ1KQ!|'&3!{c%g018kQ2]Q2a!sC%Q1MO1S4?g01::Q1KQ2^Q2`Q1KQ4?!|5=!zj73K!zj$C!zZC!xl@qQ3jQ!#74'!xCA!t7$!x5&1JO2S4@Q4@!w{$125f0p,1SO!#4;$7!wWY!t,$KQ1KO2e!v'~!v':!{X&:!v'QQ4@!|D&AQ4A!v+tD!y1%O2S4B!s4&2^O2O2eO7O5Q4=Q4>O6O9Q2YQ2fQ3>g01;HQ1C!#FD'!zu&Q3w!#:I&KO2eS4CQ4<Q2HQ4B!}1$eS4DO7!sm$gQ3=g01<US4E!sp,!#Ox0!#GF$fx!wmY!#6Qs!{K@!#?c$!#L%1!s%DF!s%R!sh5~!#M$4!s$]S4FO2!#8Q$=cQ!#8o/=O2O3S4G!zw+nO7S4H!#C5M!#9j21O!sy%I!#8>X!ym$FQ2<f0!tl$S4J!#Ac$S4K!#Af/OO2S4L!#8F:Pp,2spf<O3S4M!|Xc2SQ1P!#3^>40Q42Q43Q!#>[BQ!#>T~!#>T<l!#<~01Q2M!#>-/S4N!#>1N4I!|#-5O1S4!wS$PO3S4Q!t9$!#>'^f0Q2OO2O2S4R!#5~&LQ!t1%S!#>%=!yN%>O2!xi%?O3S4T!xi-!#>$Y!s+$!#=v%!#6U&PQ3zQ1QO1S4UO2S4V!#5]$Q4C!#=q,~Q4D!#6c&S4W!#>3-Q2Q!t~$VQ1KO2S4XQ2HQ3{!y|$O2!#>=$!#5tG!#a?%!y_1g01>F!wt$]Q1=f2O2f!s:$d!xD$O4S4Y!z#Bg01?BS4Z!#6/U!z%$!#P7%!#eb%2S4[!#3f'!ytF[Q!#F1%Q!#4F'O7S4\!za+!tgW!zW%!t0+3pO3S4]!teO]Q!#F[$^!th$!#55'!{JDi2A4__x!xE%A!wy'Q!{P$!#Ol&1Df1!#F^$4J!{a%_!y:'SQ1Df2!#Al%`!#Fy'4`!#>y%aQ4L!yL%!{{2A!#?/$!{t%8O3S4b!{t%i2B7!#O>$!{C%Bi2C!s7&!{`%Ci2D!s7%3!#Ow$Di2E!s7&!#?}$Ei2F!s7&!uh%Fi2G!s7&!us%GQ2QQ!{?%4B!{?&e!#?Z'=Q2YQ2hQ3<Q!#>f-!#g?0!#>f%t!#>f~!#>f5!#;D`S!#;D$c!#5WV!#;$1SO2S4d!#5E6Q!#:rhT!#:r~!#:rJ!#9qQcQ!#9^$e!#9^\!#9M+d!#9M%f!#9M9Q!#97zTQ!#9/$g!#9/+!#8p8g!#8p%h!#8p&T!#8pfQ!#8PCQ!#6mb!wf%!#6_H!#6Q%c!#6QK!#6I/!#6%+fQ!#5w&4aQ4d!#5l8Q!#5]&!s+$B!s+$C!s+$D!s+$E!s+$F!s+$!#4s$h!#4s&T!#4s6iQ3;!#4s/!#tk0!#4s%p!#4s~!#4ssX!#4s$i!#4seXO2S4j!#4s}Y!#4s~!#4syi!#4s%k!#4sfj!#4s%l!#4s~!#4s6Y!#4s%m!#4sBm!#4s%n!#4s&Y!#4s~!#4smk!#4sTi!#4sbl!#4s/j!#4sjn!#4s&Y!#4s6jQ3:!#4s/!$&?0!#4s%l!#4s~!#4ss[!#4s$o!#4se[O2S4p!#4s}\!#4s~!#4syo!#4s%q!#4sfp!#4s%r!#4s~!#4s6\!#4s%s!#4sBs!#4s%t!#4s&\!#4s~!#4smq!#4sTo!#4sbr!#4s/p!#4sjt!#4s&\!#4s6kQ39!#4s/!$7k0!#4s%h!#4s~!#4ss_!#4s$u!#4se_O2S4v!#4s}`!#4s~!#4syu!#4s%w!#4sfv!#4s%x!#4s~!#4s6`!#4s%y!#4sBy!#4s%z!#4s&`!#4s~!#4smw!#4sTu!#4sbx!#4s/v!#4sjz!#4s&`!#4s6lQ38!#4s/!$E?0!#4s%d!#4s~!#4ssc!#4s${!#4secO2S4|!#4s}d!#4s~!#4sy{!#4s%}!#4sf|!#4s%~!#4s~!#4s6d!#4s$50!#4sA50!#4s$51!#4s&d!#4s~!#4sm}!#4sT{!#4sb~!#4s/|!#4si!wB%4B!wB&!#4s2mQ37!#4s/!$Rk0!#4s%`!#4s~!#4sshO2O3S52!#4sehO2S53!#4s}i!#4s~!#4sx52!#4s$54!#4se53!#4s$55!#4s~!#4s6i!#4s%6!#4sB6!#4s%7!#4s&i!#4s~!#4sl!wf&!#4sN!|B,!#4sY55!#4s-53!#4sj7!#4s&i!#4s6nQ36!#4s/!$`?0!#4s%\!#4s~!#4ssk!#4s$8!#4sekO2S59!#4s}l!#4s~!#4sy8!#4s%:!#4sf9!#4s%;!#4s~!#4s6l!#4s%<!#4sB<!#4s%=!#4s&l!#4s~!#4sm:!#4sT8!#4sb;!#4s/9!#4sj=!#4s&l!#4s6oQ35!#4s/!$mk0!#4s%X!#4s~!#4sso!#4s$>!#4seoO2S5?!#4s}p!#4s~!#4sy>!#4s%@!#4sf?!#4s%A!#4s~!#4s6p!#4s%B!#4sBB!#4s%C!#4s&p!#4s~!#4sm@!#4sT>!#4sbA!#4s/?!#4sjC!#4s&p!#4s6pQ34!#4s/!${?0!#4s%T!#4s~!#4ssr!#4s$D!#4serO2S5E!#4s}s!#4s~!#4syD!#4s%F!#4sfE!#4s%G!#4s~!#4s6s!#4s%H!#4sBH!#4s%I!#4s&s!#4s~!#4smF!#4sTD!#4sbG!#4s/E!#4sjI!#4s&s!#4s6qQ33!#4s/!%0k0!#4s%P!#4s~!#4ssu!#4s$J!#4seuO2S5K!#4s}v!#4s~!#4syJ!#4s%L!#4sfK!#4s%M!#4s~!#4s6v!#4s%N!#4sBN!#4s%O!#4s&v!#4s~!#4smL!#4sTJ!#4sbM!#4s/K!#4sjO!#4s&v!#4s6rQ32!#4s/!%>?0!#4s%L!#4s~!#4ssx!#4s$P!#4sexO2S5Q!#4s}y!#4s~!#4syP!#4s%R!#4sfQ!#4s%S!#4s~!#4s6y!#4s%T!#4sBT!#4s%U!#4s&y!#4s~!#4smR!#4sTP!#4sbS!#4s/Q!#4sjU!#4s&y!#4s6sQ31!#4s/!%Kk0!#4s%H!#4s~!#4ss{!#4s$V!#4se{O2S5W!#4s}|!#4s~!#4syV!#4s%X!#4sfW!#4s%Y!#4s~!#4s6|!#4s%Z!#4sBZ!#4s%[!#4s&|!#4s~!#4smX!#4sTV!#4sbY!#4s/W!#4sj[!#4s&|!#4s6tQ30!#4s-!%Y?1!#4s%D!#4s~!#4sr20!#4s$\!#4sd20O2S5]!#4s|21!#4s~!#4sy\!#4s%^!#4sf]!#4s%_!#4s~!#4s521!#4s%`!#4sB`!#4s%a!#4s%21!#4s~!#4sm^!#4sT\!#4sb_!#4s/]!#4sja!#4s%!wB%!#4s2uQ2~!#4s/!%fk%!#4l%@!#4l~!#4ls4!#4l$b!#4le4O2S5c!#4l}5!#4l~!#4lyb!#4l%d!#4lfc!#4l%e!#4l~!#4l65!#4l%f!#4lBf!#4l%g!#4l&5!#4l~!#4lmd!#4lTb!#4lbe!#4l/c!#4ljg!#4l&5!#4l6vQ2}!#4l/!%t?%!#4l%<!#4l~!#4ls8!#4l$h!#4le8O2S5i!#4l}9!#4l~!#4lyh!#4l%j!#4lfi!#4l%k!#4l~!#4l69!#4l%l!#4lBl!#4l%m!#4l&9!#4l~!#4lmj!#4lTh!#4lbk!#4l/i!#4ljm!#4l&9!#4l6wQ2|g01?fS5n!#4n%>Q2!'Tt$cf8O6!sL$yQ2{Q!sG&!%r^%!sH&4O6!&%R$g01A1Q2zp!&%N%f1f5f1f0O2O5i2H2Hx!um$H!s+$0O4!s$IQ1?Q!&1k$!&1U$!&1:$!&0w$!&0\$!&0A$!&/~$!&/c$!&/H$!&/,$!&-j$!&-O$!&-4$!&,q$!&,V$!&,;$!&,#$!&+k%!&+]12?O3Q2{O2!s$Ie!&:7?dp+01E!#b>$8ei2I3HS'!wp$Ii2J4DspS!s4$Ji2K3Hhi!s3$Ki2L3Hgr!vV$Li2M3Hm!|P%M!v}%n20110!s#$12!s/&i2N1!w0%Ni2O3Hm!%xP$O!sX=!sS'P3Cse!s3$P!sS'1!sS<Q3Cw!{4%Q!t$ER2C!%vN$R!sRES3C27!s3$S!sSET3C26!s3$T!sSEU3C!}7&U!sSEV3C!}j&V!sSEW3C2!%pB$W!sSEX3C2!x4%X!sSEY3C2!x/%Y!sSEZ3C2!s3%Z!sSE[3C19!s3$[!sSE\3C18!s3$\!sSE]2C!t#%]!sRE^2C!s~%^!sRE_2C!v%%_!sRE`3Hms!s3$`!sSEa3Hag!s3$a!sSEb1v!s1$bi2c2s!s2%ci2d2!t>&di2e1m!s1$eo").
Qed.

Let F1 : nat -> Z -> Z := fun f => match f with 0%nat => wb w | _ => pb pv end.
Let HF0 : forall x, 0 <= F1 0%nat x < 256 := fun x => wb_range w x.
Let HF1 : forall x, 0 <= F1 1%nat x < 65536 := fun x => pb_range pv x.
Let wb_get : forall i, 0 <= i < WL -> wb w i = arr_get w i := wb_get w Hwb.
Let wb_eqI : forall i j, arr_get w i = arr_get w j -> wb w i = wb w j := wb_eqI w.
Let wb_neI : forall i j, 0 <= i < WL -> 0 <= j < WL -> arr_get w i <> arr_get w j -> wb w i <> wb w j
  := wb_neI w Hwb.

Local Ltac side_closer :=
  first [ assumption
        | solve [ sh_rd ]
        | solve [ rewrite Z.mod_small by lia; sh_rd ]
        | solve [ symexF_acc ]
        | unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ] ].

(** * The chain body: +0x1dc to a reject (+0x55c) or the compare loop's head (+0x270) *)
(* the window reads: at W + cur (and + 1), at W + cur + best (and - 1), at W + strstart (and + 1) *)
Definition lmBa : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 1%nat]
      [(addr! (AddrA.f_longest_match + 0x270)); (addr! (AddrA.f_longest_match + 0x55c))]
      [AV (EAdd (EVar 36) (EVar 33)) 0 1 0 (EVar 33);
       AV (EAdd (EAdd (EVar 36) (EVar 33)) (EVar 34)) 0 1 0 (EAdd (EVar 33) (EVar 34));
       AV (EAdd (EVar 36) (EVar 37)) 0 1 0 (EVar 37)].

Local Ltac lrunA dirs cur best se se1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6a_rom] =>
  symexF s6a_segs lmBa 60%nat dirs
    [RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
     RVal (EAdd (EVar 36) (ELit 5))]
    [(5, EVar 36); (11, EVar 33); (30, EVar 34); (8, EVar 38); (29, EVar 39); (12, EAdd (EVar 36) (EVar 37));
     (14, EAdd (EAdd (EVar 36) (EVar 37)) (ELit 1)); (17, ELit 2147450880); (21, EVar 40); (23, EVar 41);
     (2, EAdd (EVar 42) (ELit (-144)))]
    [(33%nat, 2 ^ 31); (34%nat, 259); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 256); (39%nat, 256);
     (40%nat, 2 ^ 63); (41%nat, 2 ^ 63); (42%nat, 2 ^ 63 + 1)]
    NoRegions
    [0; cur; best; 0; W; strstart; se; se1; (W + strstart) / 2 ^ 3 + 2147450880;
     (W + strstart + 1) / 2 ^ 3 + 2147450880; sp] NoVals F1 F0' RNG
    (mkst regs ((waddr! (AddrA.f_longest_match + 0x1dc)) : word) m s6a_rom) R HR Hfr Hms;
  first
    [ side_closer
    | lazymatch goal with Hms' : mstepsF _ _ _ (mkst ?R' _ _ _) |- _ =>
        exists R'; split; [exact Hms'|];
        split; [ first [ intros; discriminate
                       | intros _; repeat split;
                         let A := fresh "A" in
                         lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as A; rewrite A end;
                         lma_zw_solve ] |];
        lma_fr_weak Hfr
      end ]
  end.

Lemma body_stepA : forall regs m ms sv cur best se se1,
  LINV m ms sv ->
  getr regs 5 = zw W -> getr regs 11 = zw cur -> getr regs 30 = zw best -> getr regs 8 = zw se ->
  getr regs 29 = zw se1 -> getr regs 12 = zw (W + strstart) -> getr regs 14 = zw (W + strstart + 1) ->
  getr regs 17 = zw 2147450880 -> getr regs 21 = zw ((W + strstart) / 2 ^ 3 + 2147450880) ->
  getr regs 23 = zw ((W + strstart + 1) / 2 ^ 3 + 2147450880) -> getr regs 2 = zw (sp - 144) ->
  1 <= cur < strstart -> 0 <= best <= 258 -> 0 <= se < 256 -> 0 <= se1 < 256 ->
  let rej := negb (arr_get w (cur + best) =? se)
             || negb (arr_get w (cur + best - 1) =? se1)
             || negb (arr_get w cur =? arr_get w strstart)
             || negb (arr_get w (cur + 1) =? arr_get w (strstart + 1)) in
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_longest_match + 0x1dc)) : word) m s6a_rom)
           (mkst R (if rej then ((waddr! (AddrA.f_longest_match + 0x55c)) : word)
                   else ((waddr! (AddrA.f_longest_match + 0x270)) : word)) m s6a_rom)
    /\ (rej = false -> getr R 26 = zw 0 /\ getr R 19 = zw (W + 5 + cur) /\ getr R 10 = zw (W + cur))
    /\ (forall r : reg, reg_in r [9; 10; 15; 16; 19; 26]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m ms sv cur best se se1 HI H5 H11 H30 H8 H29 H12 H14 H17 H21 H23 H2 Hcur Hbest Hse Hse1.
  pose proof (LINV_win m ms sv HI) as Hcw.
  destruct (LINV_shz m ms sv HI) as (ZS & ZW & ZP).
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cw5 & _).
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as Hhi. unfold LM_FRAME6a, HIGHMEM_LO in Hhi.
  pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW. unfold amem_rng, SHB, HIGHMEM_LO in AW.
  clear HI.
  pose proof (wb_get (cur + best) ltac:(lia)) as E1.
  pose proof (wb_get (cur + best + -1) ltac:(lia)) as E2. replace (cur + best + -1) with (cur + best - 1) in E2 at 2 by lia.
  pose proof (wb_get cur ltac:(lia)) as E3. pose proof (wb_get strstart ltac:(lia)) as E4.
  pose proof (wb_get (cur + 1) ltac:(lia)) as E5. pose proof (wb_get (strstart + 1) ltac:(lia)) as E6.
  (* the run's lia goals see only what they use *)
  clear wb_get ZS ZP Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW.
  cbn zeta.
  destruct (Z.eqb_spec (arr_get w (cur + best)) se) as [C1|C1]; cbn [negb orb];
   [ destruct (Z.eqb_spec (arr_get w (cur + best - 1)) se1) as [C2|C2]; cbn [negb orb];
     [ destruct (Z.eqb_spec (arr_get w cur) (arr_get w strstart)) as [C3|C3]; cbn [negb orb];
       [ destruct (Z.eqb_spec (arr_get w (cur + 1)) (arr_get w (strstart + 1))) as [C4|C4]; cbn [negb orb];
         [ lrunA [false; false; false; false; false; false; false; false; false; false] cur best se se1
         | lrunA [false; false; false; false; false; false; false; false; false; true] cur best se se1 ]
       | lrunA [false; false; false; false; false; false; true] cur best se se1 ]
     | lrunA [false; false; false; true] cur best se se1 ]
   | lrunA [false; true] cur best se se1 ].
Qed.

(** * One round of the compare loop: +0x270 to +0x270 (8 more bytes equal, room left) or to the length's
    computation (+0x4f8, ra = the scan pointer). Each byte: the scan side's shadow, the match side's shadow, the
    compare: U's three branches per byte, so U's direction lists carry over as they are *)
Definition lmCa : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 1%nat]
      [(addr! (AddrA.f_longest_match + 0x270)); (addr! (AddrA.f_longest_match + 0x4f8))]
      [AV (EAdd (EAdd (EVar 32) (EVar 33)) (EVar 35)) 0 1 0 (EAdd (EVar 33) (EVar 35));
       AV (EAdd (EAdd (EAdd (EVar 32) (ELit 5)) (EVar 34)) (EVar 35)) 0 1 0
          (EAdd (EAdd (EVar 34) (EVar 35)) (ELit 5))].

Local Ltac norm_idx :=
  repeat match goal with
  | |- context [?x + Zpos ?a + Zpos ?b] =>
      let c := eval vm_compute in (Zpos a + Zpos b) in
      replace (x + Zpos a + Zpos b) with (x + c) by lia
  end.

Local Ltac crunA dirs k cur :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6a_rom] =>
  symexF s6a_segs lmCa 120%nat dirs
    [RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
     RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
     RVal (ELit 0); RVal (ELit 0)]
    [(12, EAdd (EVar 32) (EVar 33)); (26, EVar 35); (10, EAdd (EVar 32) (EVar 34));
     (19, EAdd (EAdd (EVar 32) (ELit 5)) (EVar 34)); (17, ELit 2147450880); (24, ELit 250)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 2 ^ 31); (35%nat, 2 ^ 31)] NoRegions
    [W; strstart; cur; k] NoVals F1 F0' RNG
    (mkst regs ((waddr! (AddrA.f_longest_match + 0x270)) : word) m s6a_rom) R HR Hfr Hms;
  first
    [ side_closer
    | lazymatch goal with Hms' : mstepsF _ _ _ (mkst ?R' _ _ _) |- _ =>
        let A := fresh "A" in
        eexists R', _, _, _; split; [reflexivity|]; ltb_tf;
        split; [exact Hms'|];
        split; [first [intros; discriminate | intros _; symex_reg HR (26%bv : reg) as A; rewrite A; lma_zw_solve] |];
        split; [first [intros; discriminate | intros _; symex_reg HR (1%bv : reg) as A; rewrite A; lma_zw_solve] |];
        lma_fr_weak Hfr
      end ]
  end.

Lemma cmp_roundA : forall regs m ms sv k cur,
  LINV m ms sv ->
  getr regs 12 = zw (W + strstart) -> getr regs 26 = zw k -> getr regs 10 = zw (W + cur) ->
  getr regs 19 = zw (W + 5 + cur) -> getr regs 17 = zw 2147450880 -> getr regs 24 = zw 250 ->
  0 <= k <= 248 -> 0 <= cur < strstart ->
  exists R sc' mt' (ok : bool),
    lm_cmpk 8 w (strstart + k + 2) (cur + k + 2) = (sc', mt', ok)
    /\ mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_longest_match + 0x270)) : word) m s6a_rom)
              (mkst R (if ok && (sc' <? strend) then ((waddr! (AddrA.f_longest_match + 0x270)) : word)
                       else ((waddr! (AddrA.f_longest_match + 0x4f8)) : word)) m s6a_rom)
    /\ (ok && (sc' <? strend) = true -> getr R 26 = zw (k + 8))
    /\ (ok && (sc' <? strend) = false -> getr R 1 = zw (W + sc'))
    /\ (forall r : reg, reg_in r [1; 9; 15; 16; 20; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m ms sv k cur HI H12 H26 H10 H19 H17 H24 Hk Hcur.
  pose proof (LINV_win m ms sv HI) as Hcw.
  destruct (LINV_shz m ms sv HI) as (ZS & ZW & ZP).
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW. unfold amem_rng, SHB, HIGHMEM_LO in AW.
  clear HI wb_get ZS ZP Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW.
  cbn [lm_cmpk]. norm_idx.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 3)) (arr_get w (cur + k + 3))) as [E1|N1].
  2: { pose proof (wb_neI (strstart + k + 3) (cur + k + 3) ltac:(lia) ltac:(lia) N1) as Nw1.
       crunA [false; false; true] k cur. }
  pose proof (wb_eqI _ _ E1) as Ew1.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 4)) (arr_get w (cur + k + 4))) as [E2|N2].
  2: { pose proof (wb_neI (strstart + k + 4) (cur + k + 4) ltac:(lia) ltac:(lia) N2) as Nw2.
       crunA [false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E2) as Ew2.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 5)) (arr_get w (cur + k + 5))) as [E3|N3].
  2: { pose proof (wb_neI (strstart + k + 5) (cur + k + 5) ltac:(lia) ltac:(lia) N3) as Nw3.
       crunA [false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E3) as Ew3.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 6)) (arr_get w (cur + k + 6))) as [E4|N4].
  2: { pose proof (wb_neI (strstart + k + 6) (cur + k + 6) ltac:(lia) ltac:(lia) N4) as Nw4.
       crunA [false; false; false; false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E4) as Ew4.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 7)) (arr_get w (cur + k + 7))) as [E5|N5].
  2: { pose proof (wb_neI (strstart + k + 7) (cur + k + 7) ltac:(lia) ltac:(lia) N5) as Nw5.
       crunA [false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E5) as Ew5.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 8)) (arr_get w (cur + k + 8))) as [E6|N6].
  2: { pose proof (wb_neI (strstart + k + 8) (cur + k + 8) ltac:(lia) ltac:(lia) N6) as Nw6.
       crunA [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
              false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E6) as Ew6.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 9)) (arr_get w (cur + k + 9))) as [E7|N7].
  2: { pose proof (wb_neI (strstart + k + 9) (cur + k + 9) ltac:(lia) ltac:(lia) N7) as Nw7.
       crunA [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
              false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E7) as Ew7.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 10)) (arr_get w (cur + k + 10))) as [E8|N8].
  2: { pose proof (wb_neI (strstart + k + 10) (cur + k + 10) ltac:(lia) ltac:(lia) N8) as Nw8.
       crunA [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
              false; false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E8) as Ew8.
  destruct (Z_lt_le_dec (k + 10) 258) as [L|L].
  - crunA [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
           false; false; false; false; false; false; false; false; false; false; true] k cur.
  - crunA [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
           false; false; false; false; false; false; false; false; false; false; false] k cur.
Qed.

End Walk.
End FXG.
