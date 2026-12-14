(**         (dulift-5 on P, 10-30): the P twin of g-residue's /       's             (        ): the J6P call theorem
    for an inflate() entry in SYNC mode. The Section is ICall6p's Section INF with SAFE replaced by SAFES (no LXS4, whose
    live_mode excludes SYNC), less the model / callee Hypotheses no lemma here uses. The machine walk is
    InflSyncE6p.sync_call6; this file wraps it as ICall6p wraps inflate_call6p: the context cvF, its ictx, and the entry
    memory CMEM_entry (                   , their LXS4 uses replaced by the window bits of SRNGq). dispatch_sync and
    inflate_p_sync are       's model lemmas, word for word (image-free). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import Infl6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import IRep6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require Import InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require Import InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require Import InflWb0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import FlGen6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import FlInf6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require ICall6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflatePadObliv InflatePadOk.   (*        PAD_OBLIV *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflSyncE6p.
Import InflLv Infl6A.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ICallS6p () := KReplay.lz_vm "##['C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3J6P8ICallS6p3FXG3INF8st_factsI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltK!s]+7Numbers7BinNums1Z01C:!ty]7FlGen6p4ip_p!tl82eq00I!tO?!u1=6modulo!u5@2!sD=8positive!sKI3!va>e!sB<3add!t+G1!v<9or!v</!s@$9Datatypes4bool00C4ELinuxProcessSemantics?!s<2>Riscv!sE+8store_ok!xO[2DP5DPImg5psegsC45stdpp9bitvector;definitions7Z_to_bv!ws>N02!xY=to_na!zh-!v%81C!{g8not!{'kw!xW=pow!t4V8ZlibSpec6zmodel<InflateState8is_wbitsC9!t#T2E16MemRel6mapped!u0=sub!v>g7ip_strm!u|f6ZIface<zc_avail_ou!x1h5ra!{WY!to:>zlength_nonneg!t#m8zc_inp!ulX!sy:7!tz&K!#7,:!#88g:FL_IMG_TOP!sug8FL_RO_LO!ssg6FL_FRA!#3'76eq_ind!w5f;!}x&InvC3UIc!syf>!sy-all8zcall!{/i!#3v/7is_mode!s~s4SYNC!#==?3!{Nm6zs_ms!}Bn7zc!#5-j!x79NOK!#C?;1I!#<E?2bv00!#<h@;bv_unsigned!|T`ICall6pD!#9E$_of_!#?$&6p!#9S;>pow_pos!#5x%!#@t74True!#Cn=:pow!#6`&4!sJ&9micromega9SatDivModCZ_mod!sP&!t?9!#>p+:comparison!tI>7!sL%e!#?_<list02I!tf5:ZM!s1';!s|%!w7$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!z'=!ur%!yX=6option!|-F!tZ$3!tZE!sIF4!x8<8B!v^&!sH6!|,-CZ!sT$Checker_sound!sXA=!sX0C!zu<4find!u8E7!yCF6!sJF5!#Dr8or02!{5=prod00K!sFA1!uZ+5Lists4List2In!t?<!{fG3I!y^C0!#Z-o6wb_pow".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation RSX := DPImg.psegs.

(**        (the lift's SYNC case, 10-30): the model at a SYNC entry. inflateStateCheck passes SYNC and the loop's first
    dispatch is arm_SYNC (return Z_STREAM_ERROR), so the state and the call come back as they went in *)
Lemma dispatch_sync : forall iv fl w, is_mode (w_s w) = SYNC -> dispatch iv fl w = ARet Z_STREAM_ERROR w.
Proof. intros iv fl w H. unfold dispatch, abind, gs. cbv beta iota. rewrite H. reflexivity. Qed.

Lemma inflate_p_sync : forall iv ans s zc fl, is_mode s = SYNC -> 0 <= zc_avail_out zc ->
  inflate_p iv ans s zc fl = ((s, zret_of_icall (icall_of_zcall zc) Z_STREAM_ERROR), None).
Proof.
  intros iv ans s zc fl HS HNO. unfold inflate_p. cbv zeta.
  replace (inflateStateCheck s) with false by (unfold inflateStateCheck; rewrite HS; reflexivity).
  replace (is_mode s =? TYPE) with false by (rewrite HS; reflexivity).
  cbv beta iota. unfold inf_loop. rewrite iterZ_step.
  - cbv beta. rewrite dispatch_sync by (cbn [LOAD wset_r w_s]; exact HS). reflexivity.
  - cbn [LOAD wset_r w_c icall_of_zcall ic_avail_in ic_avail_out]. pose proof (zlength_nonneg (zc_input zc)). lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section INF.
  (* ICall6p's Section INF; its model / callee Hypotheses (LOOP6 .. ASKWB) are left out: no lemma here uses them *)
  Variables (regs : bvmap 5 word) (mem : word -> option byte) (q : iptrs) (s : inflate_state) (zc : ZCall) (f : Z).
  Variables (sp ra inp outp zcl fa ff : Z).
  Local Abbreviation p := (ip_p q). Local Abbreviation strm := (ip_strm q). Local Abbreviation WB := (ip_w q).
  Local Abbreviation input := (zc_input zc). Local Abbreviation n := (zlength (zc_input zc)). Local Abbreviation NO := (zc_avail_out zc).

  Hypothesis G10 : getr regs 10 = zw strm.
  Hypothesis G11 : getr regs 11 = zw f.
  Hypothesis G2 : getr regs 2 = zw sp.
  Hypothesis G1 : getr regs 1 = zw ra.
  Hypothesis RA : ra_ok ra.
  Hypothesis SP16 : sp mod 16 = 0.
  Hypothesis HZC : zcl + FL_FRA <= sp.
  Hypothesis SP47 : sp <= 2 ^ 47.
  Hypothesis HTOP : FL_IMG_TOP <= zcl.
  Hypothesis BOK : blocks_ok mem zcl (iblocks q (2 ^ is_wbits s)).
  Hypothesis IC : rod6p_clear mem.
  Hypothesis STRM0 : 0 < strm.
  Hypothesis STRM47 : strm + 112 <= 2 ^ 47.
  Hypothesis STRM8 : strm mod 8 = 0.
  Hypothesis INP0 : IPAD < inp.
  Hypothesis OUTP0 : 0 < outp.
  Hypothesis SOKf : store_ok RSX mem (Z_to_bv 64 (sp - FL_FRA)) (Z.to_nat FL_FRA) = true.
  Hypothesis SOKz : store_ok RSX mem (Z_to_bv 64 strm) 112%nat = true.
  Hypothesis SOKo : store_ok RSX mem (Z_to_bv 64 outp) (Z.to_nat NO) = true.
  Hypothesis AP : all_apart ((sp - FL_FRA, FL_FRA) :: (strm, 112) :: (outp, NO) :: (inp - IPAD, n + IPAD) :: iblocks q (2 ^ is_wbits s)).
  Hypothesis IMG : forall a k, In (a, k) [(sp - FL_FRA, FL_FRA); (strm, 112); (outp, NO); (inp - IPAD, n + IPAD)] -> a + k <= FL_RO_LO \/ FL_IMG_TOP <= a.
  Hypothesis BI : inp + n < 2 ^ 63.
  Hypothesis BO : outp + NO < 2 ^ 63.
  Hypothesis NO31 : NO < 2 ^ 31.
  Hypothesis N31 : n + IPAD < 2 ^ 31.
  Hypothesis IR : FL_IREP mem q s.
  Hypothesis WIFF : WB = 0 <-> is_window_blk s = None.
  Hypothesis HLD : holds RSX mem inp input.
  (*        PAD_OBLIV: the 4 bytes below inp are pd (a SYNC call reads none of them) *)
  Variable pd : list Z.
  Hypothesis HPAD : holds RSX mem (inp - IPAD) pd.
  Hypothesis PADB : InflatePadOk.pad_bytes pd.
  Hypothesis ZS : izs_cells FL_MSGA mem strm inp n outp NO (zc_strm zc) p fa ff.
  Hypothesis ZDT : cell DPImg.psegs mem (strm + 88) 4 (zs_data_type (zc_strm zc)).
  Hypothesis FA : 0 < fa < 2 ^ 64.
  Hypothesis FF : 0 < ff < 2 ^ 64.
  (*                SAFE (FL_ISAFE, with LXS4) replaced by *)
  Hypothesis SAFES : UIc s /\ zcall_ok zc /\ is_mode s = SYNC /\ - 1 <= zs_msg (zc_strm zc) <= 27 /\ 0 <= f <= 6.

  (* the window bits, from SRNGq (ICall6p.wb_pow reads them from LXS4) *)
  Lemma wb_pow : 0 <= is_wbits s <= 23 /\ 1 <= 2 ^ is_wbits s <= 2 ^ 23.
  Proof.
    destruct SAFES as (U & _). pose proof (sr_wb s (proj1 (proj1 U))) as H.
    split; [exact H|]. split; [change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia | apply Z.pow_le_mono_r; lia].
  Qed.

  (* from here to CMEM_entry: ICall6p's text, with SAFES for SAFE *)
  Definition cvF : icv :=
    ICV sp regs strm p (inp - IPAD) outp WB (n + IPAD) NO (arr_len (is_window s)) f (zs_total_out (zc_strm zc)) fa ff 0 0.

  Lemma consts : FL_ZCALLOC = AddrP.f_zcalloc /\ FL_ZCFREE = AddrP.f_zcfree /\ FL_FRA = 1024 /\ FL_IMG_TOP = AddrP.img_hi /\ FL_RO_LO = AddrP.img_lo
                 /\ FL_ISTATE_N = 7176 /\ FL_WIN_N = 32768 /\ FL_IFR = 416 /\ FL_ZWD = 272.
  Proof. repeat split. Qed.

  Lemma st_facts : 0 < p /\ p mod 16 = 0 /\ p + 7176 <= zcl /\ (p + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= p)
    /\ store_ok RSX mem (Z_to_bv 64 p) (Z.to_nat 7176) = true
    /\ (WB <> 0 -> 0 < WB /\ WB mod 16 = 0 /\ WB + (2 ^ is_wbits s) <= zcl /\ (WB + (2 ^ is_wbits s) <= AddrP.img_lo \/ AddrP.img_hi <= WB)
                   /\ store_ok RSX mem (Z_to_bv 64 WB) (Z.to_nat (2 ^ is_wbits s)) = true).
  Proof.
    pose proof BOK as B. unfold blocks_ok, iblocks in B. apply Forall_cons_iff in B as [BS BW]. cbn [fst snd] in BS.
    unfold blk_okz, FL_ISTATE_N, FL_WIN_N, FL_IMG_TOP in BS, BW. destruct BS as (A16 & P1 & PZ & PIM & SOP).
    repeat (split; [assumption|]). intros HWB.
    destruct (Z.eqb_spec WB 0) as [E|E]; [exfalso; exact (HWB E)|].
    apply Forall_inv in BW. cbn [fst snd] in BW. destruct BW as (W16 & W1 & WZ & WIM & SOW). repeat split; assumption.
  Qed.

  Lemma ap_facts : sep (sp - 1024) 1024 strm 112 /\ sep (sp - 1024) 1024 outp NO /\ sep (sp - 1024) 1024 (inp - IPAD) (n + IPAD) /\ sep (sp - 1024) 1024 p 7176
    /\ sep strm 112 outp NO /\ sep strm 112 (inp - IPAD) (n + IPAD) /\ sep strm 112 p 7176
    /\ sep outp NO (inp - IPAD) (n + IPAD) /\ sep outp NO p 7176 /\ sep (inp - IPAD) (n + IPAD) p 7176
    /\ (WB <> 0 -> sep (sp - 1024) 1024 WB (2 ^ is_wbits s) /\ sep strm 112 WB (2 ^ is_wbits s) /\ sep outp NO WB (2 ^ is_wbits s) /\ sep (inp - IPAD) (n + IPAD) WB (2 ^ is_wbits s) /\ sep p 7176 WB (2 ^ is_wbits s)).
  Proof.
    pose proof AP as A. unfold iblocks, FL_FRA, FL_ISTATE_N, FL_WIN_N in A.
    destruct (Z.eqb_spec WB 0) as [E|E]; cbn [all_apart apart_from_all app] in A; unfold ExSmallIface.apart, sep in *.
    - destruct A as ((A1 & A2 & A3 & A4 & _) & (A5 & A6 & A7 & _) & (A8 & A9 & _) & (A10 & _) & _).
      repeat match goal with |- _ /\ _ => split end; try assumption. intros X. exfalso. exact (X E).
    - destruct A as ((A1 & A2 & A3 & A4 & A4' & _) & (A5 & A6 & A7 & A7' & _) & (A8 & A9 & A9' & _) & (A10 & A10' & _) & (A11 & _) & _).
      repeat match goal with |- _ /\ _ => split end; try assumption. intros _. repeat match goal with |- _ /\ _ => split end; assumption.
  Qed.

  Lemma maps : mapped mem (sp - 416) 416 /\ mapped mem strm 112 /\ mapped mem p 7176 /\ (0 < NO -> mapped mem outp NO)
    /\ (WB <> 0 -> mapped mem WB (2 ^ is_wbits s)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ICallS6p ()) [] "#%6Op%1p%2p%3p%4p'2g0000g001FS1!s-$aS11g002=S12g002[S13p,1qO1O2S14Q!sL$3dS15g004>S16g004\S17Q!sO'g005<S18g005ZS19Q!s%'g006?S1:O1O1S1;O1S1<O1S1=O1S1>O2S1?Q12O3S1@!t6%6dS1Ag007@S1B!t-+Q18!sy/7]S1CQ!t5-!s%'C!s%$!t<&DO1!s$%S1E!s1'!s7'FO2S1Gp,3zclO2S1H!tL%8BS1IQ1AQ1G!tA/!s%@!uA$JO1S1K!t-,L!t?3MO2!s~$!s{JC!s+'!s/+!uK&NO1S1OO1S1P!t11!s$3S1Q!v]+O2O2S1RQ10Q!x3$8\S1Sg009<S1Tg00:<S1Up,3memg00;CS1Vg00;iS1WQ1KO1S1X!sr-g00<GS1YQ1FO1O4g00<gS1ZO3S1[g00=GS1\Q15Q!y>$=`S1]!x3'2O3O1S1^!tW$1Q12Q!sB'O2S1_!tn%Q16Q17!s@+Q!y=%`!y=&a!sK$AQ1B!sH+g00>iS1b!v{'!vH&cg00?FS1dp,1s!t0%eO2S1f!xd,g!ss$!x_%fQ!wj+Q!te-O2S1h!td$SQ1TQ!vE'Q1VQ1X!sN-Q1YQ1eO1O4Q!v%%iO2S1jO2S1kO2S1!t>$mpB1000S1nO2S1oO2S1pO2S1qO2S1rO2!t]$4Q1r!zL%@_S1s!w]+AcS1tp,2sp!y\7O!xj1uO2S1vQ1uO3S1w!s~$!sp,B@S1x!|g-EO1S1yO3S1z!sP/!}4-FO3S1{!w}+g00CLS1|p,2zc!vy%}!s]+p,4outpQ!sE,3S1~!up&20Q1^!t0-!xS+eO3S21!sL'2O2S23O2S24O2S25O2S26f!v;,Q1@Q1qQ!s:%!s1$10Q1HQ1p!s:&!s1$10Q1RQ1o!s:&!s1$10Q1[Q1n!s:&[Q1np,2RAg00Dcp,2raO1!sK$!y|%2!s9%2Q11!s0$Q1bQ1c!vT$KO1S27O2S28!y=$29!z{+!sQ&cO2!zt%2:!t=%29Q2:g00Em!|'%GFS2;!vc+!t?%g00HYQ16Q!s@-S2<!},$IkS2=!t1$QO2!|q+JES2>Q1QO3Q!sD&M!sD-KTS2?Q1M!sD,8Q1LO1S2@!sL-LaS2AQ2@O3g00MlS2B!tQ$>!sW$Af0!|B'i201zpB0120p,4HTOPQ1Qf2O6!|G%!sM'Q!sf&A!sf%Q1B!s@%f0O2!{%$O2!sk'3HZCQ2@f1O!sP0Q2@!sQ+!st1!}A;!|&%f0O2!}D$f0!}C+!t~+SOKfQ2@!t~%!snA!tN$S2C!~8%2@!ss,,5SAFES!}Y%NHS2D!#3g$!s7%O[S2E!x#&!#4~'g00Q6!sL%g00RNO3!yy+g00ScQ1:!s@$TAg00UR!xf'1S2F!y,%2F!w}$P!#4@$!z[-1f!sG$p,1f!sH$N!sH%!zO%GO2S2H!sV%!tt+2H!zJ&!s7-10Q!u',2G!sG&!s8-g00Vd!s5$f1!tN-!~B-2!~x$!s5'!|5-JO1S2IO2S2JO2S2K!{/$X?S2LQ1wQ25g00XZS2MQ1XO1S2N!t''vg00Y=S2OQ1Xf0O2S2P!t3%2PQ1BQ!#53$!u_$g00YgS2Q!x5&2CQ2@g00[@S2R!tT$!#8P+2S!#9n&cO2S2T!u='!sH-U!sH'eO2!#4=&V!s/'W!sW'!se$Xg00[hS2Yg00\DS2Z!t</f1!z7$000i212Ha!zC$1S2[Q2XQ2Y!so'!t4+pB1!sF$\Q!u+&8!#>>&CQ!#@Y$S2]O1S2^O1S2_O2S2`Q!u8+2_!wH&2!wA&!sH%a!u:,b!s/'c!tO&!t}%2_!tw,!tq'd!tq0!sk,!tq'e!tq&!xE%f!tT-I!tT+2J!tI,g!s/'h!tI1I!tI5i!tI1J!tI3j!v<7C!#>5,2k!s,%lO1S2mO1S2nO2S2o!ts-n!vI3!sH$p!t~,q!s/'r!t~1n!t~5s!t~1p!t~3tg00\hS2u!#<;,>O2S2v!xo'!#B5'!s7'!sE$w!s4'?!sx-!tb$xQ2u!#>D%!sP$y!~i'!#6%%!s`+7!sL,!sj3z!x/'7O2S2{!v:-7!x/,8!v/,|!s/'}!v/17!v/5~!v/18!v/230!x/,!{5$31O2S32!tQ,31!we2!sH%3!t\+34!s/'5!t\031!t\436!t\0!sk,!t\'7Q2uQ!#AB/<O1S38O2S39!vg'x!wh238!ws,7!sd,38!w/43:f2Q2=g00]Yg00^?Q!#3B%O2Q2TeS3;O1S3<Q34f5Q!s3%=Q2|f:!s3&>Q2qf=!s3&?Q2gf@!s3&@Q2bfC!s3&AQ2VQ16!s%+g00^`S3Bg00_@S3Cg00_lS3Dg00`XS3E!sI%aAS3F!s1&jS3GQ3Gg00bIS3H!|Q$3IO2S3JQ!sV$Q!sQ$Q3GQ!sD$2!s6'HO2S3KO3O3S3Lg00bhS3MO2g00cTS3NQ3CO1O3g00d4S3O!s5$g00dTS3P!sf$P!tO%e2S3QQ16f3O2S3Rf4g00ePS3SQ16O1O4S3Tf1Q!sZ-!s+'!s[$4O2S3Uf4Q!sV+!s202!s2,O4S3Vg00enS3W!s:$g00fLS3Xg00g0S3Y!s;'g[S3Zg00h:S3[Q3[g00hZS3\g00i:S3]Q!sQ&Q3ZQ!sG$Q!sB%^S3^!uJ%jIS3_!wW$2O2S3`g00jlS3ag00kSS3b!sA$C!z0$O2O4g00l6S3cO7S3dg00lVS3eQ3[O1Q3X!t<7Q!tS9Q!tN$Q3`Q3aQ!t4&;O2S3fO4Q!t,%gQ!t$`!uK%QO2S3hg00m8S3iQ!uF,:O!}g$j!t=+k!t=_g00m_S3l!tH$j!tK&2@O2S3mO3S3nQ!tK,:O2S3o!tF+p!tF,!vHCig00nBS3q!s7$oQ!t&%r!sq&O8!s$%g00ne!sp,\O2S3sg00oGf0!~G$Q1SQ1ZO!#G}$Sg0109f0f2O2Q1ZO3dg010e!y$%f1O3O4S3ti224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#Gr$6i274__x!#Fm$7i284__x4!s4$8Q!~}-!#6\$!|y%uQ3uQ1AQ1Q!s6%!#:5$Bf4!w&&w!s=%x!#5F&t!s@+y!#5B0!s+2125!s+$6!s+$7!s+$8f0!#;L,!#65%!#Id$!#I1$op,5STRM0fTfSO8S3zi297__arith!uv$9i2:7__sat62!s7$:i2;!s7&0!s7$;i2<!s7%58!s7$<i2=!s7&6!s7$=i2>!s7&!sj%>i2?!s7&!sj%?i2@!s7%4!sj%@i2A!s7&9!s7$A!sN'B!s_&1!s7$B!sv'C!s=&3!s7$Ci2D!s7&4!s7$Di2E!s7&5!s7$E!th'F!s=&7!s7$F!u8'G!s=&!tL%G!s+$;i2H!uq&!tL%H!s+$:Q2SQ2WQ2[Q2\Q2`Q2cQ2dQ2eQ2fQ2hQ2iQ2jQ2oQ2rQ2sQ2tQ2vQ2xQ2yQ2zQ2{Q2}Q2~Q30Q32Q35Q36Q37Q39Q3:Q3<Q34Q3=Q2|Q3>Q2qQ3?Q2gQ3@Q2bQ!#9~$!#8C%Q!#8<%!#6z&Q!#6n%!}BFQ3m!}/&Q3sQ3!{`%!wq%!vn%4!#?D&@O2f!wy%!v7%:!v7%!vT%!vq%!s+$>!s+$?!s+$@!s+$A!s8-B!sJ-C!s+$D!s+$E!sh-F!sz-!wE&!s+$!w:~!w:N16!w=5QQ16f1O2S3{!wB,!#8=VoQ3ig011DS3|!#8N,cO2S3}Q1WQ2mO1O3S3~!w|+!#6uG!#7y$r!#6j$40!xg$!t/%}Q1XO3S41!#6~'!xw;!#5]$!t^$Af0Q2p!#Bx%BQ1tf1!#4X$4!y?%S43!#Ee25f0p,2spp,4SP47O!t%%!ya~!ya~!yan!s%+3BQ3CQ3D!#D13IO1S44O2!s?'JQ!#D2$Q3MO2!zI'O3!zK,V!zADd!#>cC!#@DD!#?OD!#>Q'g011g!{sU!ze&!{h%MO2!{X+!{P@h!s[$!#?4'!#?6'!{<A!#=k$!#=c$!#=[5!#=Q$3vQ3x!#i9&BQ3y!{R$!#iA-3y!#K]2!#=AFQ3z!tZ$!{s~!{sGf<f1!{w~!{wM!#6]3!#KE,2O2f!#;-'O4S45!{TBg012KS46!#73U!#Ew'!zA%uO2S47O3S48!#G-,!#X[%2S49!z_H49Q3a!#77%48Q47O3!zj+!|a+!t}XrQ3iQ!tTP40!|5-!|/G!{x'!#al$tf0!v4&:!#c0$1f1Q1BQ4:!#ae'!sQ&42!#Hg$1f2Q43!|20!{x+f0Q!#b^$G!#hZ%fFO!tQ%!{~~!{~GO:i2I2Hx!uy$Ii2J1!s1%JQ1weQ2LQ1zQ24Q!#d|+!#WK&!#ds1!#XH'yO2S4;!#W?$!#dw&!sD-!#@n~!#@nY!#@da!#R}$!#P;'4<!#P;M!s^/=!zdCS4!#pS$1Q12f0!#\$&f!}U$?!z1/S4@f0!#M-,!#Ly$!#?{~!#?{~!#?{o!#Jrf!#6/$!{N$A!#J}H1y!#J}~!#J}~!#J}~!#J}%!}5b!#Is$oQ4AO3S4B!wh$!#J^P!s[%!#JBQQ1Bf0!xG$!#JJ,f!#5V$!#J<5!}D-6STRM!#JB~!#JBNp,3IMG!#7G-g012oS4CQ15g013I!#;\$O2S4Dg013iS4E!#;o&!#z~&AO2Q2AO4S4FQ!sD,!#8`,4S4GO3g014IS4HQ4DQ4GQ3B!s/1!s_&!$'{44S4I!sK2!tJ$3in!$-?$;O1S4JO2Q1BQ2<Q4J!#Gu$NQ4DO1O3S4KO3S4LO3S4M!tU%`S4NQ15!tO&4GO3Q!tf+4L!$$o$!s4$O2O3O3O3!#G?%4;Q2?O2S4OQ1AQ2>!#lA,!$#C+!#7L$IQ!sK$!xi-!#>X$0120f0Q1QfBO!sM,Q1Q!sN-S4P!su,?!su&!tM$f0O2Q4P!so/M!so'!tn%1M!sH&f0i2K3IM!xd%K!s+0,4SOKzf1f0O:!#>8$!#>3&z!#>3${Q23!#>3,3!#>35G!#=z1!$1Y+!#3k~!#3kE4>Q!#;G$!t`&fo!#;A~!#;A~!#;A~!#;A]FO2S4Q!#;AIF!#;A~!#;A~!#;At1!#X]B44O1S4RO2Q3L!#XR=!#P@$!#tv,U!#tH0!#<?iQO3S4S!xf$j!#<?3!#sOa2kO2S4T!s}hf!#>29!srW!#rc$f!#>~PS!#>~1!#Z2e!#?G'FO2f!$$V'f4O2Q1Af4!#?Z'3wf5!#?d'4!sU$!#?d0!#p_M!#@0'2sp!$;A%!#6A'g!#Jd&!#ch%fSO!#o7$!#Zu~!#ZuFMfI!#:e6{eQ2LQ20Q22Q1}!#:h'!#?C&!#Qs/!#?X42S4U!#:|/!sI4!#;%~!#;%L!te&p,5OUTP!#OH~!#OH~!#OHop-0Q!#K+W!#]+94=g015:!sB7f3O6S4V!#]p-!#TrCi2L4__p!#|d$L!t{&!$@S&f0!~K&!#T}0!s+$Lf0Q2K!z?,fI!#\-~!#\-L!#e&~!#e&[!#dfC!#;IJ9O3S4WQ3a!#sW,WQ2^O1!#c_'!#8rIW!#8r/S4X!#brP1Q1Bf0!#[2$YQ2a!#Q$+f2!#Q#5!#bS'!yF+!#31'2BO!yP~!yPN!#Q1$!#6X44C!#NX&FQ4I!#NX+IQ4MO3!sE-G!sE3LO3Q!#O>+I!sE3K!#O>+I!#O>&!#O@+U!#O@%Z!#O@$!tf&!#O>7Z!$Q?%!sH+!#O<-CO!sK,Q1Q!sL+S4[!#O:8U!#O:$[!#O:0C!#O:+U!#O:%[!#Gp'!#O35o!#;L6~ei2M4HNO'!s8$MQ1^!#O;,]!#O;5fO2O2fIf2O1Q1m!sP$_Q1lQ1\!#Uf$5^Q2MQ1W!$8{$1S4\O1S4]!#;l$f3O1Q3eQ!s;%^O3O1f!sg+0Q1aQ1k!sp%Q!sY+7O1Q!sQ,!sH%0Q1gQ1j!sQ3;!sQ0!sH%0Q1hQ1i!sQ3?!sQ0hQ1ig016@!sV$0Q2U!uv$!$M5%Q18Q2lO1S4_O2O2S4`!v?'8Q1:!$[X$!||%e!$D6%4_O2S4aO2S4bO2S4c!#ly$4`Q4c!tX3D!tX/!sH%!#S9+!$\b+!#6E`R!td,d!$F>+4!$NH+4!$N=+4e!s/'f!$F3/4!$N=44g!$F3/4!$N=24hQ2u!$dM14i!sT&!$bo,!$J$+`!#Ep0S4j!#8RLf9!$E;$4kQ4ef>!s3&lQ2qfA!s3&mQ2gfD!s3&nQ2bfG!s3&o!#Uo/!ti&f\!#Ah&i2N!$4o%!$5\$Ni2O!s7&!#6&$O!#4h,G!#5@,!#5|~!#5|$B212Oi2P!t]&!$7]$P!s+$N!yL`4dQ4fQ4gQ4hQ4iQ!wQOQ!wJ$Q!wC$Q!w<$Q!w5$Q!w-$!#Bar!#=B@!#W9$!}a%O2!#pb/Q!#B{Q!#Bs6!t#%!#BxB4bQ1efJ!#<G/N!x%%!x;-!yO~!yO;!s+$!yDs!y>/!yP%!yD:f6!}5$!yHDQ!#RY/!#Xq?3GQ4RO1!xZ%!#XsD!s+%Rf2!$Nk56O2f6!$N\,5!#Y:-!#YS-6!#YSk!#D5$!#V^5!{w:<!#Ygk!$wb%;!vY%!#Zmr1N!szi4T!#Zjm!#I<$fQ3mO3Q3iQ!#\]44X!#ZK&!#ZOVi2Q4__x!s@%Qi2R4__x!sH%RQ!{851AQ4Y!$+X%!#}N%!s0&7O2S4pQ4pQ1Af7!#sV-7!$E0$!$[,&Bf6f7!#[$D!#[4C!s+$Q!s+$Rf!$Ly7!#[I,e!#;v+Tf\p+01K!#[S2nO!#45$!#5OF!#4}$!#5O~!#5O3f6f5fGfFO:i2S3Hpw!wj$Si2T2_H!s2$Tf1f0O2n20010!s#$12!s/&i2U1!t$%Ui2V3SOW!sX$Vi2W3WIM!s3$W!se'1!se4!sF$Ui2X2WZ!s2$X!t9+1!sR;Y3W1!y^%Y!sSEZ2W!#VL$Z!sR=i2[1a!u:$[!sQ$!#J?&21ei2\3HWB!s7$\O4!s$%i2]3HN!vb%]i2^3_H!t>%^i2_2ZC!s2$_!vR21!tj3!vx8!sL0212[i2`4SOK!$Vu$`i2a3HZ!xh%ai2b4HTO!x4%bi2c4KFR!yD%ci2d3KR!tq%di2e4K!sO'ei2f2N!t+%f!tR%i2g3RA!u[%g!t_BUi2h1!xR%hi2i3SOP!s3$i!v}2!ue4i2j3P!y#&j!y#+!sS<k2P!y#%k!t#El3P!y#&l!sSEm2P!y#%m!sR?212Uo").
Qed.

  Lemma wn_facts : (WB = 0 -> arr_len (is_window s) = 0) /\ (WB <> 0 -> arr_len (is_window s) = (2 ^ is_wbits s)).
  Proof.
    destruct IR as ((SC & L1 & L2 & L3 & WC & WI & WL) & MR & RG). destruct SAFES as (U & _).
    split; [| exact WL].
    intros E. destruct U as ((SR & _ & WS) & _). rewrite (proj1 WIFF E) in WS. exact (proj1 WS).
  Qed.

  Lemma ictx_cvF : ictx cvF.
  Proof.
    pose proof st_facts as (P1 & P16 & PZ & PIM & SOP & W). pose proof RA as [RAB RA2]. pose proof (zlength_nonneg input) as N0.
    pose proof ap_facts as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & AW).
    pose proof wn_facts as [WN0 WN1].
    pose proof consts as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD).
    destruct SAFES as (U & ZC & LX4 & MSG & Hf). pose proof (zcall_NO zc ZC) as HNO. destruct ZC as (_ & _ & _ & _ & Zto & _).
    rewrite KTOP in HTOP. rewrite KFRA in HZC.
    pose proof (IMG strm 112 ltac:(right; left; reflexivity)) as IMGz.
    pose proof (IMG outp NO ltac:(right; right; left; reflexivity)) as IMGo.
    pose proof (IMG (inp - IPAD) (n + IPAD) ltac:(right; right; right; left; reflexivity)) as IMGi. rewrite KTOP, KRO in IMGz, IMGo, IMGi.
    pose proof (ICall6p.ret_ok_ra ra RA) as RET. change (Z_to_bv 64 ra) with (zw ra) in RET. rewrite <- G1 in RET.
    assert (Hfa : 0 <= fa < 2 ^ 64 /\ 0 <= ff < 2 ^ 64) by (clear - FA FF; lia).
    pose proof wb_pow as (_ & Hpw).
    assert (HW : (arr_len (is_window s) = 0 /\ WB = 0)
                 \/ (arr_len (is_window s) = (2 ^ is_wbits s) /\ 0 < (2 ^ is_wbits s) <= 2 ^ 23 /\ 0 < WB /\ WB mod 16 = 0 /\ WB + (2 ^ is_wbits s) <= zcl /\ (WB + (2 ^ is_wbits s) <= 65536 \/ AddrP.img_hi <= WB)
                     /\ sep (sp - 1024) 1024 WB (2 ^ is_wbits s) /\ sep strm 112 WB (2 ^ is_wbits s) /\ sep outp NO WB (2 ^ is_wbits s) /\ sep (inp - IPAD) (n + IPAD) WB (2 ^ is_wbits s) /\ sep p 7176 WB (2 ^ is_wbits s))).
    { destruct (Z.eq_dec WB 0) as [E|E]; [left; split; [exact (WN0 E) | exact E] | right].
      destruct (W E) as (W1 & W16 & WZ & WIM & SOW). destruct (AW E) as (B1 & B2 & B3 & B4 & B5).
      split; [exact (WN1 E)|]. split; [clear - Hpw; lia|]. repeat match goal with |- _ /\ _ => split end; assumption. }
    clear BOK AP IR WIFF HLD HPAD ZS IMG SOP SOKf SOKz SOKo IC W AW WN0 WN1 U LX4 Hpw.
    unfold cvF. remember (arr_len (is_window s)) as WN eqn:EWN. clear EWN.
    Local Ltac wcase HW t0 t1 := destruct HW as [(EWN & EWB) | (EWN & WNB & W1 & W16 & WZ & WIM & B1 & B2 & B3 & B4 & B5)]; [rewrite ?EWN, ?EWB; t0 | rewrite ?EWN; t1].
    constructor; cbn [cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq];
      unfold offimg, IMG6P_TOP, INF_FRAME, INF_SCRATCH, sep; unfold sep in *;
      [ exact RET
      | clear - HZC HTOP SP47 SP16; lia
      | clear - STRM0 STRM47 STRM8; lia
      | clear - P1 PZ HZC SP47 P16; lia
      | clear - INP0 BI N0 N31; lia
      | clear - OUTP0 BO HNO NO31; lia
      | wcase HW ltac:(clear; lia) ltac:(split; [clear - W1; lia|]; split; [clear - WZ HZC SP47 WNB; lia|]; right; split; [exact WNB|]; split; [exact W1 | exact W16])
      | exact Hf
      | exact Zto
      | clear - Hfa; lia
      | exact I
      | exact IMGz
      | exact PIM
      | intros _; exact IMGi
      | intros _; exact IMGo
      | wcase HW ltac:(clear; lia) ltac:(exact WIM)
      | clear - A1; lia
      | clear - A4; lia
      | intros _; clear - A3; lia
      | intros _; clear - A2; lia
      | wcase HW ltac:(clear - HZC HTOP; lia) ltac:(clear - B1; lia)
      | clear - A7; lia
      | clear - A6; lia
      | clear - A5; lia
      | wcase HW ltac:(clear - STRM0; lia) ltac:(clear - B2; lia)
      | intros _; clear - A10; lia
      | intros _; clear - A9; lia
      | wcase HW ltac:(clear - P1; lia) ltac:(clear - B5; lia)
      | clear - A8; lia
      | intros _; wcase HW ltac:(clear - INP0; lia) ltac:(clear - B4; lia)
      | intros _; wcase HW ltac:(clear - OUTP0; lia) ltac:(clear - B3; lia)
      | exact SP47
      | clear - PZ HZC; lia ].
  Qed.

  Lemma CMEM_entry : CMEM cvF s (InflatePadObliv.cpad pd (cpad (icall_of_zcall zc))) mem.
  Proof.
    pose proof st_facts as (P1 & P16 & PZ & PIM & SOP & W). pose proof (zlength_nonneg input) as N0.
    pose proof wn_facts as [WN0 WN1]. pose proof maps as (MF & MZ & MP & MO & MW).
    destruct SAFES as (U & ZC & LX4 & MSG & Hf). pose proof (zcall_NO zc ZC) as HNO.
    destruct IR as ((SC & L1 & L2 & L3 & WC & WI & WL) & MR & RG).
    destruct ZS as (C0 & C8 & C16 & C24 & C32 & C40 & C48 & C56 & C64 & C72 & C80 & C96). unfold cell8, cell4 in *.
    constructor; cbn [cvF cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input
                      icall_of_zcall ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
    - exact IC.
    - change (cv_hd cvF) with 0. rewrite (iset_head_id0 s (ICall6p.sr_head6p s (proj1 (proj1 U)))). exact SC.
    - exact L1.
    - exact L2.
    - exact L3.
    - intros HWN. assert (E : WB <> 0) by (intros E; apply HWN; exact (WN0 E)). exact (WC E).
    - (*        PAD_OBLIV: the pad pd below inp (HPAD), then the input (HLD) *)
      intros i Hi. destruct (Z_lt_le_dec i IPAD) as [Lo|Hi4].
      + rewrite InflatePadOk.arr_get_padp_lo by (clear - Hi Lo; lia).
        destruct PADB as (PL & _). assert (ZL : zlength pd = 4) by (unfold zlength; rewrite PL; reflexivity).
        pose proof (ICall6p.holds_cells mem (inp - IPAD) pd ltac:(clear - INP0; lia) ltac:(rewrite ZL; clear - BI INP0 N0; lia) HPAD i ltac:(rewrite ZL; clear - Hi Lo; lia)) as P.
        cbv beta in P. exact P.
      + rewrite InflatePadObliv.arr_get_padp by (clear - Hi4; lia). rewrite arr_get_pad4.
        rewrite ICall6p.arr_get_of_list by (clear - Hi Hi4; lia).
        pose proof (ICall6p.holds_cells mem inp input ltac:(clear - INP0; lia) ltac:(clear - BI; lia) HLD (i - IPAD) ltac:(clear - Hi Hi4; lia)) as P.
        replace (inp - IPAD + 1 * i) with (inp + 1 * (i - IPAD)) by (clear; lia). exact P.
    - intros i Hi. exfalso. clear - Hi. lia.
    - unfold izs6p. cbn [cvF cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input icall_of_zcall ic_next_in ic_avail_in ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_msg ic_data_type].
      rewrite !Z.add_0_r. replace (inp - IPAD + (0 + IPAD)) with inp by (clear; lia). unfold FL_MSGA in C48. unfold cell.
      repeat match goal with |- _ /\ _ => split end; assumption.
    - unfold INF_FRAME, INF_SCRATCH. replace (sp - 224 - 192) with (sp - 416) by lia. exact MF.
    - exact MZ.
    - exact MP.
    - destruct (Z.eq_dec NO 0) as [E|E]; [intros x Hx; exfalso; clear - Hx E; lia | apply MO; clear - E HNO; lia].
    - intros HWN. assert (E : WB <> 0) by (intros E; apply HWN; exact (WN0 E)). rewrite (WN1 E). exact (MW E).
  Qed.

  (**       's statement (      , + ra 10-30) on P *)
  Theorem inflate_fl_sync :
    exists (regs' : bvmap 5 word) (mem' : word -> option byte),
      frame_mod mem mem' [(Z_to_bv 64 (sp - FL_IFR), FL_IFR)]
      /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_INFLATE) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 ra) mem' (seg_rom RSX))
      /\ getr regs' 10 = Z_to_bv 64 Z_STREAM_ERROR /\ getr regs' 2 = Z_to_bv 64 sp
      /\ getr regs' 1 = Z_to_bv 64 ra
      /\ rkeep regs regs' FL_KEEP.
  Proof.
    destruct SAFES as (U & ZC & HS & MSG & Hf) eqn:ESAFE. clear ESAFE.
    pose proof U as (UR0 & _ & _ & _). pose proof UR0 as (_ & (Bb & Bh) & _).
    pose proof consts as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD).
    pose proof (zlength_nonneg input) as N0.
    assert (HFA : 0 < cv_fa cvF) by (cbn; clear - FA; lia).
    assert (HFF : 0 < cv_ff cvF) by (cbn; clear - FF; lia).
    destruct (sync_call6 cvF ictx_cvF s (InflatePadObliv.cpad pd (cpad (icall_of_zcall zc))) mem CMEM_entry HS Bb
                ltac:(clear - Bb Bh; pose proof (Z.pow_lt_mono_r 2 (is_bits s) 64); lia)
                ltac:(cbn; unfold zlength; lia) ltac:(cbn; reflexivity) ltac:(cbn; reflexivity) ltac:(cbn; reflexivity)
                HFA HFF G2 G10 G11)
      as (R' & M' & RUN & A10 & A2 & Hkeep & A3 & A4 & Hg & HE).
    cbn [cvF cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in RUN, Hkeep, A2, A3, A4, HE.
    exists R', M'.
    split.
    { split; [| exact Hg].
      intros a Hout. apply HE. cbn [outside] in Hout. destruct Hout as [H1 _]. unfold in_rng in H1.
      change (Z_to_bv 64) with zw in H1. rewrite KIFR in H1. rewrite KTOP in HTOP. rewrite KFRA in HZC.
      rewrite u_zw_small in H1 by (clear - HZC HTOP SP47; lia). unfold INF_FRAME, INF_SCRATCH. clear - H1. lia. }
    split; [rewrite G1 in RUN; exact RUN|].
    split; [exact A10|]. split; [exact A2|].
    split; [rewrite (Hkeep 1%bv (in_eq _ _)); exact G1|].
    intros rg Hrg. unfold FL_KEEP in Hrg. cbn [In] in Hrg.
    destruct Hrg as [<-|[<-|Hrg]]; [exact A3 | exact A4 |]. apply Hkeep. cbn [In]. clear - Hrg. tauto.
  Qed.

  (**        (the lift's SYNC case, 10-30): ICall6p.inflate_fl_R's conclusion at a SYNC entry, SAFES for SAFE. The
      model returns the entry state and stream with Z_STREAM_ERROR, nothing consumed or written (inflate_p_sync); the
      machine (inflate_fl_sync) writes only its 416-byte frame, so the entry's cells carry over *)
  Theorem inflate_fl_R_sync : forall ans,
    snd (inflate_p ivar_16 ans s zc f) = None ->
    let s' := fst (fst (inflate_p ivar_16 ans s zc f)) in let r := snd (fst (inflate_p ivar_16 ans s zc f)) in
    exists (regs' : bvmap 5 word) (mem' : word -> option byte) (nout : Z),
      0 <= nout <= NO
      /\ frame_mod mem mem' ((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, nout) :: wz (iblocks q (2 ^ is_wbits s)))
      /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_INFLATE) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 ra) mem' (seg_rom RSX))
      /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 sp
      /\ getr regs' 1 = Z_to_bv 64 ra
      /\ rkeep regs regs' FL_KEEP
      /\ (   nout = zlength (zr_output r) /\ - IPAD <= zr_consumed r <= n
          /\ FL_IREP mem' q s'
          /\ izs_cells FL_MSGA mem' strm (inp + zr_consumed r) (n - zr_consumed r) (outp + nout) (NO - nout) (zr_strm r) p fa ff
          /\ holds RSX mem' outp (zr_output r)
          /\ (WB = 0 <-> is_window_blk s' = None)
          /\ cell DPImg.psegs mem' (strm + 88) 4 (zs_data_type (zr_strm r))).
  Proof.
    intros ans _. cbv zeta.
    pose proof SAFES as (U & ZC & HS & MSG & Hf).
    pose proof (zcall_NO zc ZC) as HNO. pose proof (zlength_nonneg input) as N0.
    rewrite (inflate_p_sync ivar_16 ans s zc f HS ltac:(lia)). cbn [fst snd].
    destruct inflate_fl_sync as (R' & M' & (FM1 & FMg) & RUN & A10 & A2 & A1 & AK).
    pose proof ap_facts as (A_fz & _ & _ & A_fp & _ & _ & _ & _ & _ & _ & A_W).
    pose proof st_facts as (P1 & P16 & PZ & PIM & SOP & WF).
    pose proof consts as (_ & _ & KFRA & _ & _ & _ & _ & KIFR & _).
    rewrite KFRA in HZC.
    (* the frame as franges; every entry cell lies below it or above sp *)
    assert (Hag : agree_out [(sp - 416, 416)] mem M').
    { intros x Hx. apply FM1. cbn [outside]. split; [| exact I]. intros Hin. apply Hx. unfold in_rng in Hin.
      change (Z_to_bv 64) with zw in Hin. rewrite KIFR in Hin. rewrite u_zw_small in Hin by lia.
      cbn [in_franges]. left. lia. }
    assert (DJ : forall a k, (sp <= a \/ a + k <= sp - 1024) -> disj_franges [(sp - 416, 416)] a k).
    { intros a k Ha x Hx [Hin|Hin]; [lia | exact Hin]. }
    unfold sep in A_fz, A_fp.
    exists R', M', 0.
    split; [lia|].
    split.
    { split; [| exact FMg]. intros a Hout. apply FM1. cbn [outside] in Hout |- *. destruct Hout as [H1 _].
      split; [exact H1 | exact I]. }
    split; [exact RUN|].
    split; [cbn [zr_rc zret_of_icall]; exact A10|].
    split; [exact A2|]. split; [exact A1|]. split; [exact AK|].
    cbn [zret_of_icall zr_output zr_consumed zr_strm icall_of_zcall ic_next_in ic_outbuf ic_next_out zstrm_of_icall
         ic_total_in ic_total_out ic_adler ic_data_type ic_msg zs_total_in zs_total_out zs_adler zs_data_type zs_msg].
    split; [rewrite arr_slice_length; reflexivity|].
    split; [lia|].
    destruct IR as ((SC & L1 & L2 & L3 & WC & WI & WL) & MR & RG).
    split.
    { unfold FL_IREP, ISREP6p. split; [| exact (conj MR RG)].
      split.
      { unfold is6_scalars in *.
        eapply (fields_agree_out DPImg.psegs _ mem M' _ is6_layout _ is6_SIZE SC is6_layout_within Hag);
          [apply DJ; unfold is6_SIZE; lia | lia | unfold is6_SIZE; lia]. }
      split; [eapply (cells_agree_out DPImg.psegs _ mem M'); [exact Hag | apply DJ; lia | cbn; lia | lia | lia | exact L1]|].
      split; [eapply (cells_agree_out DPImg.psegs _ mem M'); [exact Hag | apply DJ; lia | cbn; lia | lia | lia | exact L2]|].
      split; [eapply (cells_agree_out DPImg.psegs _ mem M'); [exact Hag | apply DJ; lia | cbn; lia | lia | lia | exact L3]|].
      split; [| exact (conj WI WL)].
      intros HW. pose proof (WL HW) as EL. destruct (A_W HW) as (B1 & _). destruct (WF HW) as (W1 & W16 & WZ & _).
      unfold sep in B1. rewrite EL.
      eapply (cells_agree_out DPImg.psegs _ mem M'); [exact Hag | apply DJ; lia | cbn; lia | lia | lia |].
      rewrite <- EL. exact (WC HW). }
    rewrite !Z.add_0_r, !Z.sub_0_r.
    unfold izs_cells in ZS |- *. unfold cell8, cell4 in ZS |- *. cbn [zs_total_in zs_total_out zs_adler zs_msg].
    split; [| split; [unfold holds; reflexivity|]; split; [exact WIFF|]].
    - destruct ZS as (C0 & C8 & C16 & C24 & C32 & C40 & C48 & C56 & C64 & C72 & C80 & C96).
      repeat match goal with |- _ /\ _ => split end.
      all: match goal with
           | |- rdn _ _ (Z_to_bv 64 ?a) ?w = Some (Z_to_le_bytes _ ?v) =>
               change (cell DPImg.psegs M' a w v); apply (cell_agree_out DPImg.psegs [(sp - 416, 416)] mem M' a w v Hag);
               [apply DJ | | | unfold cell; assumption]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia
           end.
    - apply (cell_agree_out DPImg.psegs [(sp - 416, 416)] mem M' (strm + 88) 4 _ Hag);
        [apply DJ | | | exact ZDT]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Qed.
End INF.
End FXG.
