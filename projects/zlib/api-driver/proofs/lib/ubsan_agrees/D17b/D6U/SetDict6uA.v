(*         (ZD2_U, deflateSetDictionary,           ): deflateSetDictionary's window fills and insert loop on the dsl
   ubsan image (D6U, msteps over s6u_segs), part A: the representation SRI between fill_window calls and the call
   itself (FillWin6uD.fill_window_correct, its fw_pre rebuilt at each call from the first call's). setdict sets
   wrap = 0 before the first fill, so every fill reads the dictionary without a checksum (rb_wrap 0). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import FillWin6uB. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import FillWin6uC. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6U Require Import RbWrap6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import FillWin6uD.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_SetDict6uA () := KReplay.lz_vm "#$&0I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!ua=Z!sD/!to23nat00C<!tlU4D17b3D6U:SetDict6uA3FXG2SD3SRI!syr2SCC9!sxU2E18DSLayout;dsl_scalarsC:!tl^6Segs6u8s6u_segs!y|>Z!yWI1C8!t^U7CatExec6wbytes!v=Z:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3addC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tm$!z@25Logic2eq00C!|%f6ZIface3arrC!|xs9ds_window!t%t7ds_prev!t#xhead!#3}s5cstrm!w{i!u$4strm!{,Z6MemRel;sub_frange!~Ba:FillWin6uA2LF!{}<6of_nat!sF<2le!~|@1!#5'b8dsl_SIZE!~][!u^&Mem5fp_sp!}^83and00!~{=pow!tNe4fp_S!smiW!wW>t!w9dp!~m'!v-<mul!#45x_size!xYiPV!v#c6p!#4k$!t]hHD!t]fhead!w?t<ds_hash!wBj7fp!#5?^!ue/!sm_Z!{4'z!#3GoIN!t_c5zp_in!#>Sm7arr_len!y/t8cs_input!t$h!vf'!u0$wf_wsr!wYiwf!tnxhsr!s~t5wf_ni!wot:cs_next!ynj!u%4a!u%u;cs_avail!u&w8wf_inlen!#BK`@!s7$_out_!#KI$K!#Pt:4list02!#Q<;4prod!#T]-!sF81!t-B1!uEa>!uE,refl!#=t24Znat5Nat2Z9is_nonneg!#>A;>pow_po!sN'!#B474True!#B5=:pow!sf&K!#MT:1!vr<:comparison!t2>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!vq$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2K!#Wq?!sEB1!u2N!vy=!z,%!u~76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!w88!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!z/=!v>%!uvG3!sj<!#av&2!tWE3!x6<8B!t7&!sH6!{c-CZ!sT$Checker_sou!xk?bool!#7X>!sF$1!t@A=!t@0C!{[<4findC!#5Y68eq_ind_r!v>E7C!w'<length!#_j^D!si%_!#^1/!#<La!#Wq,_here!sua9!#:|'!vg83not!uwXStoreOk<!#>@$_grows!#F6d9apart_get!sre:fw_region!tgf8fp_!tj$!zl6;ZifyClasses;rew_iff_rev!w73Peano2l!siC5mkre!#?m>6inj_lt!#4yH5!#Jke!uo&!uD'5Lists7ListDef3nth!#lcq=SRI_transport!{fa:in!|\'!#78E6!sJF2!#iI8or!#p}3!s@%5False00!u>a5cells!#R}rget!x&r;szst_keep_W!uhaAdisj!#5`'cons!#8;D5!#6za!tA0nil!#W{Z!#t&/!#al$A!w/r<!w/,!#`ad9dsl_prev!tt~!#`xd!tt$headA!sp[!#\[&;z!#xb,!{g|Z!tuc9zsl!#\Y%!w]|IN".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Notation zstR := (zst s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Section SD.
(* the memory, the frame's sp (setdict's, after its 64-byte prologue) and the state at the first fill_window call *)
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Hypothesis HFW : fw_pre s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc 272 mem S sp p zp ds.
Hypothesis Hwrap0 : ds_wrap ds = 0.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6u ROM.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis HUB : ub_pre S p zp.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6uA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6U_LO <= x < IMG6U_HI -> False.

(** what stays put across setdict's fills and inserts (FillWin6uA.CSTL at the first call's state) *)
Definition SC (s : deflate_state) : Prop := FillWin6uA.CSTL ds s.

(** the representation between the calls: the state's cells, only fill_window's write set changed since [mem] *)
Definition SRI (m : word -> option byte) (s : deflate_state) : Prop :=
  zstR m S p zp s /\ agree_out LFW mem m /\ (forall x, mem x <> None -> m x <> None) /\ ROM m.

Lemma SRI_init : SRI mem ds.
Proof.
  split; [exact (fp_zst _ _ _ _ _ _ _ _ _ _ _ HFW)|]. split; [apply agree_out_refl|].
  split; [intros x Hx; exact Hx | exact HROM].
Qed.

Lemma SC_init : SC ds.
Proof.
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as W.
  unfold SC, FillWin6uA.CSTL. split; [exact (wf_wl _ _ _ W)|]. split; [exact (wf_pl _ _ _ W)|].
  split; [exact (wf_hl _ _ _ W)|]. repeat split; reflexivity.
Qed.

(** fill_window's precondition at a later state, from the first call's *)
Lemma fw_pre_of : forall m s, SRI m s -> SC s -> fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD ->
  fw_pre s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc 272 m S sp p zp s.
Proof.
  intros m s (Hz & Hag & Hgr & Hrom) HC HW HL.
  destruct HFW as [Z0 W0 L0 M1 M2 M3 M4 M5 M6 B1 B2 B3 B4 B5 B6 B7 AP].
  pose proof HC as (Cwl & Cpl & Chl & Cin & Cwr & Cws & Chs).
  constructor.
  - exact Hz.
  - rewrite Cws, Chs. exact HW.
  - exact HL.
  - intros x Hx. apply Hgr. apply M1. exact Hx.
  - intros x Hx. apply Hgr. apply M2. exact Hx.
  - rewrite Cws. intros x Hx. apply Hgr. apply M3. exact Hx.
  - rewrite Cws. intros x Hx. apply Hgr. apply M4. exact Hx.
  - rewrite Chs. intros x Hx. apply Hgr. apply M5. exact Hx.
  - intros x Hx. apply Hgr. apply M6. exact Hx.
  - exact B1.
  - exact B2.
  - rewrite Cws. exact B3.
  - rewrite Cws. exact B4.
  - rewrite Chs. exact B5.
  - exact B6.
  - rewrite Cin. exact B7.
  - unfold fw_regions in *. rewrite Cws, Chs, Cin. exact AP.
Qed.

(** fill_window from its entry, at a state the setdict walk reaches *)
Lemma sd_fw : forall regs m s (ra : word),
  SRI m s -> SC s -> fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> BSI s -> ret_ok ra ->
  getr regs 1 = ra -> getr regs 2 = zw sp -> getr regs 10 = zw S ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_fill_window) : word) m s6u_rom) (mkst R ra m' s6u_rom)
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r)
    /\ SRI m' (fill_window s) /\ SC (fill_window s) /\ fw_wf ws hs (fill_window s) /\ BSI (fill_window s).
Proof.
  intros regs m s ra HRI HC HW HL HBS Hret H1 H2 H10.
  pose proof (fw_pre_of m s HRI HC HW HL) as HFWs.
  pose proof HRI as (Hz & Hag & Hgr & Hrom).
  pose proof HC as (Cwl & Cpl & Chl & Cin & Cwr & Cws & Chs).
  assert (HLFs : FillWin6uA.LF S sp p s = LFW) by (unfold FillWin6uA.LF; rewrite Cws, Chs; reflexivity).
  destruct (fill_window_correct m S sp p zp s ra regs ROM Hret HFWs
              ltac:(unfold rb_wrap; rewrite Cwr, Hwrap0; left; reflexivity) HD2 PV2 Hrom ROM_local MEMCPY MEMSET ADLER HUB
              ltac:(rewrite Cin; exact HINP) ltac:(rewrite HLFs; exact HLFimg) H1 H2 H10 HBS)
    as (R & m' & Hms & A2 & Hfr & Hz' & HW' & HK' & HB' & Hag' & Hgr' & Hrom').
  rewrite HLFs in Hag'.
  exists R, m'. split; [exact Hms|]. split; [exact A2|]. split; [exact Hfr|].
  split.
  { split; [exact Hz'|]. split; [eapply agree_out_trans; [exact Hag | exact Hag']|].
    split; [intros x Hx; apply Hgr', Hgr, Hx | exact Hrom']. }
  split.
  { unfold SC, FillWin6uA.CSTL in *. destruct HK' as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
    rewrite K6, K7 in *. rewrite Cws, Chs in *. repeat split; congruence. }
  split; [rewrite Cws, Chs in HW'; exact HW' | exact HB'].
Qed.

(* ===================================================================== *)
(** ** SRI across the loop's own writes (FillWin6uA's RI_transport / RI_upd* without fill_window's frame) *)

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Ltac open_fw := open_fwpre HFW.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac in_LF := unfold FillWin6uA.LF; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].

Lemma SRI_transport : forall m m' s s' (G : franges),
  SRI m s -> agree_out G m m' -> (forall x, in_franges G x -> in_franges LFW x) ->
  (forall x, m x <> None -> m' x <> None) ->
  dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc m' S p s' ->
  dsl_windowA s6u_segs m' p s' -> dsl_prevA s6u_segs m' p s' -> dsl_headA s6u_segs m' p s' ->
  zsl_scalars s6u_segs m' strm zp S (ds_strm s') -> zsl_input s6u_segs m' zp (ds_strm s') ->
  SRI m' s'.
Proof.
  intros m m' s s' G (Hz & Hag & Hgr & Hrom) HagG HGLF Hgr' Hsc' Hw' Hp' Hh' Hzs' Hin'.
  split; [unfold zst; split; [exact Hsc'|]; split; [exact Hw'|]; split; [exact Hp'|]; split; [exact Hh'|];
          split; [exact Hzs'|exact Hin']|].
  split; [intros x Hx; rewrite (HagG x) by (intros HG; exact (Hx (HGLF _ HG))); exact (Hag x Hx)|].
  split; [intros x Hx; apply Hgr', Hgr, Hx|].
  apply (proj1 ROM_local m m' Hrom). intros x Hx. apply HagG. intros HG. exact (HLFimg _ (HGLF _ HG) Hx).
Qed.

Lemma szst_keep_S : forall m m' s G, SRI m s -> agree_out G m m' -> disj_franges G S dsl_SIZE ->
  dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc m' S p s.
Proof.
  intros m m' s G (Hz & _) Hag Hd. open_fw.
  eapply (dsl_scalars_agree s6u_segs _ _ _ G); [exact (proj1 Hz) | exact Hag | exact Hd | lia | unfold dsl_SIZE; lia].
Qed.

Lemma szst_keep_W : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G W (2 * ws) ->
  dsl_windowA s6u_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & Hw & _). unfold dsl_windowA in *. rewrite Hl in Hw |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | | cbn; lia | lia | lia | exact Hw].
  replace (1 * (2 * ws)) with (2 * ws) by lia. exact Hd.
Qed.

Lemma szst_keep_PV : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G PV (2 * ws) ->
  dsl_prevA s6u_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (_ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & Hpv & _). unfold dsl_prevA in *. rewrite Hl in Hpv |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hpv].
Qed.

Lemma szst_keep_HD : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G HD (2 * hs) ->
  dsl_headA s6u_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (_ & _ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & _ & Hh & _). unfold dsl_headA in *. rewrite Hl in Hh |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hh].
Qed.

Lemma szst_keep_Z : forall m m' s G, SRI m s -> agree_out G m m' -> disj_franges G strm zsl_SIZE ->
  zsl_scalars s6u_segs m' strm zp S (ds_strm s).
Proof.
  intros m m' s G (Hz & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & Hzs & _).
  eapply (zsl_scalars_agree s6u_segs G); [exact Hzs | exact Hag | exact Hd | lia | unfold zsl_SIZE; lia].
Qed.

Lemma szst_keep_IN : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G INP ILEN ->
  zsl_input s6u_segs m' zp (ds_strm s).
Proof.
  intros m m' s G (Hz & _) (_ & _ & _ & Hinp & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & _ & Hin).
  unfold zsl_input in *. rewrite Hinp in Hin |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | | cbn; lia | lia | lia | exact Hin].
  replace (1 * ILEN) with ILEN by lia. exact Hd.
Qed.

(** a store into one of the state's scalar fields fill_window also writes *)
Lemma SRI_updS : forall m s (off : Z) (w : nat) v s',
  SRI m s -> SC s ->
  dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) S p s' ->
  ds_window s' = ds_window s -> ds_prev s' = ds_prev s -> ds_head s' = ds_head s -> ds_strm s' = ds_strm s ->
  sub_franges LFW (S + off) (Z.of_nat w) -> 0 <= off -> off + Z.of_nat w <= dsl_SIZE ->
  SRI (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) s'.
Proof.
  ltac2:(KReplay.run1z (kr_t_SetDict6uA ()) [] "#$lmp%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19g002;Q10Q11Q!sJ':O1S1;pB1000g002]S1<g004>S1=g004\S1>Q1=Q!s<$5;S1?f5f4O2g006Nf5O1g007`g008lS1@g00:9S1A!tn2:WS1BQ!u04Q!s;,B!s+'!u=&CO1!s$1S1DO1S1E!s<3FQ!t<1!sk$BQ!sO5G!sO7!s+%DO!t;4Hg00;<S1If7g00<?S1Jg00=DS1Kp,1Sf5O2!uq$=aS1Lf4f3O2O3p,1Sp,1pf2O8g00>^S1Mg00?8S1Ng00@GS1Of3O1Q1Of7O1O3Q1MQ!sA$AbS1Pf4O1Q1Pf8!sA0C;S1Qf5O1Q1Qf9!sA&g00DTS1Rg00EmS1Sf6O1Q1Sf:O1O3g00GFS1Tg00HP!tb%2spp,1pp,2dsO4Q!u;&:!x5$I[S1U!t$%g00J;S1Vg00JWS1Wf;O2Q1VQ1Kf<Q1Uf;O1!sY$K5S1X!s0$L>Q1@Q1FQ1GQ1H!w%75!vw1Yp,3mem!te3z!tj%p,3HFWO<g00MFS1Z!tK$Y!sO$!tX$!s0$g00MaS1[!t<'!yI&\!s6$B!s%1!sB&]!tM'^O1S1_O2S1`O2!u8$N!u82!toIQ!tj&Wp,1SO2S1a!vF%p,1SQ1XO2Q!t/+OE!t/Zg00PLS1bQ1Wg00PhS1cp,1pO1!w['Q!s7'g00R1S1dQ1\g00RNS1e!xY%1O2S1f!t\/Si!ue`g00U1S1g!tW3!s7&Q!t;1V8!t;cW@S1h!t;3!s7&Q!ug'XGS1i!ug-j!tR/Ye!tRcZoS1k!tR3k!w@+\6S1lO2S1m!tC,]?!tCc^GS1n!sI$!tD%b!tD$!s8'g00_MS1oQ1=g00``Q!s~$!uv$!ux$p!ux/b:Q!x~+Q!vG+!s,$g00cR!tyWS1qO4!t~'!~S/7!|x'rO1!tE,!vV&!tT,!#3-1!s%%r!#310!s^$!u8$dZ!u8<Q!tW23!sH/!tE&i!tE2!vE&!t%$f2!t%C!wW&gI!w'/S1t!se$he!thIWg00j<!sh1u!xF&uQ1[Q!#4m%6O1S1vO2S1w!to&kY!toFKQ1tQ!sw%p!s\$m3g00nBS1xg00nbQ1=Q1=O2S1yg00oBS1z!s9%!#8Y&IO2S1{Q1UfHO1O4g00obS1|Q1yO1S1}O3S1~fKfKQ1{Q1LfHfGO2S20g010BQ1~fKO2g011OS21fHO1!uj%!su'2S22g0124S23!u_$_O2S24!us$WQ1\O2S25!sY'_!v4&W!{#$!#@#$S26!s/'7!sN'!s\$8g012\S29g0138S2:!t,%f1O3pB0000i202HapB0120S2;Q28Q29!si'!t-+pB1!sF$<Q!to&vO2S2=Q!td,v!td,w!td,>!s/'?!t#&!tO&v!tO,!tI'@!tI1w!tI3Af1g013\S2Bg0146g014\!u_'O2Q25eS2CO1S2DQ2>f4Q!s3%EQ26p-0!x;'xg015=S2Fg015iS2Gg016US2HQ1=g017>S2I!s1&gS2JQ2Jg018FS2K!zQ$2LO2S2MQ!sV$Q!sQ$Q2JQ!sD$2S2N!s9'KO2S2OO3O3g018eS2PO2Q1|Q2FO1O3S2Qg019QS2R!s8$g01:1S2S!tG%:OS2TQ1=f2O2S2U!um$:mS2VQ1=O1O4S2Wg01;KS2X!s8$g01;iS2Yg01<MS2Z!s;'=8S2[g01=WS2\Q2\g01>7S2]g01>WS2^Q!sQ&Q2[Q!sG$Q!sB$?;S2_!sB;_S2`!tt%@JS2a!vq$WO2S2bg01@mS2cg01ATS2d!sA$3O2S2eO4g01B7S2fO7g01BWS2g!t/7f4O6!sH$C;S2hQ2\O1Q2Y!sP7Q!tp9Q!tk$Q2bQ2cQ!tQ&!#A5%2S2iO4Q2fO7Q!t&+!skDg01C]S2j!s7$eQ2iO3S2k!sn&O8O8g01D@!sl,]O2S2lg01Dbf0f2Q!zi$ETS2mg01F4S2nO2Q1MQ!s6%Tf0f!zx$nO3dg01G@!vn%f1O3O4S2oi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!|`$4i254__x2!s4$5i264__p!sB%!{w/!#6|%f0O2!t[$!s4%!s0+Q1Kf2f!x6$p!}H-!}N'4!s+$5!s+$6f0!#6i$!#Ci$!#Jj:2!#ES,!#Er'2q!#:x-!#;&,2r!#=?%fQp,1SfBfEO5i277__arith!up$7i286__sat6!s6$8i29!s6%4!s6$9i2:!s6%3!s6$:!s<';!s<%5!s6$;!sb'<4cstr!s4$<g01G_S2sQ1>fHQ1>!#9C&!#8c$JO2S2tQ1Uf0!#<:$!#:E'7O1S2uO2S2vO2i2=1n!w@$=Q!#8M%22Q24Q27Q2;Q2<Q2=Q2?Q2@Q2A!#6`%2uO2!#6]+2!#;Q&WQ2v!#6]+w!s/%!#6Z/2u!#6Z2!#6W/!se,!#6W$Q2DQ2wQ2EQ2>f7Q2CO1!#600=Q2QQ!#4W%Q2S!s7$Uf1Q!#4R$!y0$xO4S2yQ!#4>%!}j<!#3x7Q!~j:5O6!}WB!}L+a!s/$rO2S2zO3!}m%H=S2{!s>$!#4S$\O2S2|Q11Q1^O!|n$!}z%!~l-!#3pV!tR%i!#3s&B!#3s'}O3S2~Q2cQ2z!#3~P!sy%kQ!si$30!si$!u@%|Q18!u0,8O8Q2lQ2o!~|%!~p%!~g%!~_%!~W'>4__x!s:%>!~]4=Q1Zf3!{<%f0Q!|}+!~^%2p!s8&!{[$2pf4O2!yX1!~g7>!~m,aQ1UfSO1fT!|>$EfGO6!}i'?!}3%8!s6$?!}3%!}O%!}[/!}Q1@!sZ%7!s6$@!s`-<g01H`S31Q1:Q20O2S32g01I@!#Bh%33O6Q!}}/TQ1xQ1yQ!#Cn'!}~%IO1O4Q1}O3Q!~7,!v[%=g01JQQ!#D3'Q1}!s3-!~6FDQ2>!|w$6!wA'!#>O$!|l,W!|R,!y:@k!y+$!#:#&!xuG!t@'!xV%f1O2S34Q34!x9$!x,+f0!#6e$O!sh%7!w[G!wE%!uvY!uy6y!uyI!|#%30!uyN!{h%!tI-!{;$34f2O2S35Q35!v'1!{2%f0Q1UfPO1!v8&3!v8SO7Q32Q33O6O9g01K`Q1~fKQ1IfKQ1JQ1{O1Q20O3S36O3Q19g01LhS37Q1MQ1;fMf0O1Q2hQ1:O1S38O3O1S39g01MAQ1LfKfJO2S3:fN!st$!#:6$LO2O1S3;f1f0O5i2A2Hx!uu$Ai2B1!s1%BQ19Q39Q!t8'Q1IfNQ3;Q3:f1O4Q!t9%!~A-Bg01NJS3<g01O!#\d$!#R`7O6S3!#G<'Q2L!|q,1WQ1WO4S3>g01Pc!#S]W3?g01QnS3@g01RYS3A!t9-!#;k%!#RD&\O2S3Bg01S1S3C!~U$=Q3AQ1UQ1bg01SVS3D!se+!s]'2B!tz$A!#7r&3E!u;$\!s?'!s|$FO!{Y$J!#O0-J!sU%G!{hI!{_3!#IU$!~_Ja!tq2Hg01T8S3IQ2|!{yBQ3Bf0!{'T4Q3@Q3AQ2L!vN$!s%/LO1S3JO1S3KO1S3!s5$MO1S3N!wU&!#AH$]O1S3OO2S3PQ!wS4Q3D!w'&3FQ3NQ3O!w4&!sX%Q!w4,!v}~!v},|Q3I!w'&!tO%R!vsDP!vsY!vp$31Q1yQ3=O2S3SO2eO7g01T_S3Tg01UgS3UQ1y!zf+3=Q3>O4S3VQ!s?&L!s:'O2Q3<Q!}4-3JQ3>Q3?!x+'!s=+!|82A!#g2,3WO2S3X!wk:!|;23E!t2$W!wu'!sb$Y!wu%K!|'/!#S$$3Z!x+~!x+&3H!x+-!t^$[!x+DX!{y^3JQ!{Q'3W!yF&\!v\9!vI%3Y!{I&!{>'!wY$!v8~!v8+[Q3IQ!{3F\!{3[3JQ!{$&Q3TQ!z`+3J!z`=K!z`9K!z`54O1S3]O2S3^!z[MKQ3]!z['!sb$_!w:%L!z[/L!z[%`!z[~!z[7!t^$a!wTD^!z[_K!z[,]!z[&b!z[:!vI$3_!z[2LO1Q!v8~!v8,a!z[Jb!z[\K!z[9K!z[=L!z[9!#?O2AQ2qO1S3cO2S3d!z[MLQ3c!z['!sb$e!w:%M!z[/M!z[%f!z[~!z[7!t^$g!wTDd!z[_L!z[,c!z[&h!z[:!vI$3e!z[2MO1Q!v8~!v8,g!z[Jh!z[\L!z[9!#=r=M!z[9M!#684CO1S3iO2S3j!z[MMQ3i!z['!sb$k!w:%N!z[/N!z[%l!z[~!z[7!t^$m!wTDj!z[_M!z[,i!z[&n!z[:!vI$3k!z[2NO1Q!v8~!v8,m!z[Jn!z[\M!z[9M!z[,g01VCfRQ1IfR!#Q@,PO2S3oO1Q1LfOfNO2O3S3pfQfM!#Yv23oQ1UfO!#Yv'S3qfLf6!#n+$W`!sU3!t-&QO2S3r!#TQ%!s`&f0O2fGf1Q21fQ!zk/QO1O!#WF<!#Uo+!#W=5!#c~$!s+%TQ1=f4O2f2Q!#qK+3sf1Q2xO4S3t!#d8Ag01XiS3u!xA9!#dT9!#[VE}!xo&S3v!sVB}!|Y$!#bH'!#cC$4O2S3w!#dI,S3xg01YM!sp7O5!#cW,3x!#bjH!#Yx$i2C4__x!s:%C!w=/g01Z1S3y!#nT%!#Z9&zQ1bf2!#ZK%3O2!#~6$1ZKO2!#n~&Kf1!sR%{f3!}j$f3!sV${f4!sV%!#c1?C!#['$WO1f7fX!yn$6O5!|9-!|#5!#bZ$<O!#pm$A!#YH$f5fJQ2sQ1NQ1O!z9%Ng01ZhS3|Q1@Q1IfSQ1JQ3r!{w%PfO!{w%}!$3o'!#W++!#78&oQ1=f0O2S3~g01[l!s5'40O7i2D1!#}R$Dg01]?fRQ3pfQQ!|I$Kf6g01^ZS41!|k,Q1!t:/fQ21!s<%!|1'OO1O2S4!|4J=Q1xQ2FQ2G!#{X/3KO2S43!s:'MQ2NO3O3Q!#{L$!sX1!sM,!sa%JO2Q!#|$$Q!#{{0O3S44!}G2!}'%!}L-5O2f3!}L,O4S45!#nVB!}?;!#klE}Q!#n0%Q2e!}3'4!#nvIg01_!s1%|Q2i!uV%7!}~0!#n[g3w!~>&2qO2S48!t}&!#nS&S49Q!#|Zd3w!su+:!~t,!vvV!ux&!v|'3wO3S4;!#:w'!ueE4;Q!uZ+!wY,<!#p>$!#4TN!#4L$i2E4__x!s:%ES4!{c2=Q3y!#4-%2Q2rO2!}P%>!#p^'1dQ1\f1O2!#|L$!#pY&f4f5O2S4?!#te$4@!}7%!s;%A!s{,3!sg&4!sa%Kf5f6O2S4B!so'Q4Bf7O!#}7$4C!#qN3!#5I=!s+$ES4D!#5R$UO1fV!#}O$!$5b+!#3-%f:fIfJO8!#5gFg01`MS4E!#3k-O2O7O8Q1OfMO1fIO6g01a\Q1@Q3pp,1pfMO4e!#66&P!#66%Q!#61$3}!$A1,\Q2LQ3~Q40O7!#5L'bh!#5L2Q!#5G3g!#5G3!#58=4=Q!v4@!ss&f9!v4MQ4E!$CH0!v/%P!v/$H!v/$dD!v/:Q!v/5h!v/@eN!v/E!sh+j!v/\!$>2+!ss&f8!v/R!tS,!v/'Q!v/$G!v/$fj!v/7RQ1S!v/%Rg01h4!v1'!$D\%!#mG%1Sf0O6i2F1c!v5$Fg01i@!v50!v36!sj&Q1l!v3F!~c/!#:6,!#D'C!#9e^i!#9e4!#9bH!#mG,!$0b-]!$07,4FO2O3S4G!t,$i!#9yh4;!$%89!$7<\}!sr3!#9]W!u\%~!vcO~Q3w!wC2!#9LZQ!#9871!#98'!#95'4FO2!#94$!#8_&f4O2S4H!$&u+Wf4O2!#9$-4FO2Q4?!#8p+?f6!#8p$!#8mN!~M4!|'&f7!~C$7!~CH!td&mQ3o!t]+!#OM+2!s{+O2O2e!~q$!}9,!~q$7Q1S!~q$F!$'D%!~]1j[!~]%!~T$f0O4!~K+ke!#5ZD!$OQ&Q1p!~NR!~Q1!#E8[46Q3v!{|E!#C$D!#BSa!#PM$!#BE+!#Ae\!#A]$Q!#AZ44>Q3zO2Q4@Q!#@n'4HQ4BO2Q!#@FV!z]4p!x>,f6!#9~Q!xw-!#:#&!z4+O?i2G3AP!$'}$Gi2H3AP!u|%Hi2I3AP!v7%Ii2J3AP!#YV$Ji2K2AP!s2$Ki2L3Hg!$>M$Li2M3Hag!s3$MQ1?Q36fFO2ei2N4Lil!se%Ni2O4Lai!s4%Oi2P4Ln!s4&Pi2Q3Lhs!s3$Qi2R3Lw!s3%Ri2S3LIN!s3$Si2T5Lstrm!s5$Ti2U3LHD!s3$Ui2V3LPV!s3$Vi2W2LW!s2$Wi2X2LS!s2$Xi2Y3Ls!$DW$Yi2Z3Ho!#RJ$Zi2[3Ho!$D8$[i2\4Hsub!s4$\i2]3Est!s3$]i2^2Eh!s2$^i2_2Ep!s2$_i2`2Ew!s2$`i2a4Hsc'!s4$ai2b2H!y[%bi2c3HRI!s3$ci2d2s!sK%di2e1v!s1$ei2f1!so%fi2g3off!s3$gi2h1s!s1$hi2i1m!s1$io").
Qed.

Local Ltac sri_field upd :=
  intros m s v HRI HK; pose proof HRI as (Hz & _); open_fw;
  eapply SRI_updS; [ exact HRI | exact HK
    | apply upd; [exact (proj1 Hz) | lia | unfold dsl_SIZE; lia]
    | reflexivity | reflexivity | reflexivity | reflexivity
    | in_LF | lia | unfold dsl_SIZE; cbn; lia ].

Lemma SRI_strstart : forall m s v, SRI m s -> SC s ->
  SRI (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 v)) (set_strstart s v).
Proof. sri_field (dsl_upd_strstart s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma SRI_lookahead : forall m s v, SRI m s -> SC s ->
  SRI (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 v)) (set_lookahead s v).
Proof. sri_field (dsl_upd_lookahead s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma SRI_ins_h : forall m s v, SRI m s -> SC s ->
  SRI (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 v)) (set_ins_h s v).
Proof. sri_field (dsl_upd_ins_h s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.

(** the head and prev arrays rewritten in place *)
Lemma SRI_updHD : forall m m' s h',
  SRI m s -> SC s ->
  agree_out [(HD, 2 * hs)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  arr_len h' = hs -> cells s6u_segs m' HD 2 2 hs (arr_get h') ->
  SRI m' (set_head s h').
Proof.
  intros m m' s h' HRI HC Hag Hgr Hlen Hc. open_fw.
  apart 1%nat 4%nat. apart 2%nat 4%nat. apart 3%nat 4%nat. apart 4%nat 5%nat. apart 4%nat 6%nat.
  eapply (SRI_transport m m' s (set_head s h') [(HD, 2 * hs)] HRI Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold FillWin6uA.LF. cbn [in_franges]. do 8 right. left. lia.
  - apply (szst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (szst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (szst_keep_PV m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_headA. cbn [ds_head set_head]. rewrite Hlen. exact Hc.
  - apply (szst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (szst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

Lemma SRI_updPV : forall m m' s pv',
  SRI m s -> SC s ->
  agree_out [(PV, 2 * ws)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  arr_len pv' = ws -> cells s6u_segs m' PV 2 2 ws (arr_get pv') ->
  SRI m' (set_prev s pv').
Proof.
  intros m m' s pv' HRI HC Hag Hgr Hlen Hc. open_fw.
  apart 1%nat 3%nat. apart 2%nat 3%nat. apart 3%nat 4%nat. apart 3%nat 5%nat. apart 3%nat 6%nat.
  eapply (SRI_transport m m' s (set_prev s pv') [(PV, 2 * ws)] HRI Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold FillWin6uA.LF. cbn [in_franges]. do 7 right. left. lia.
  - apply (szst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (szst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_prevA. cbn [ds_prev set_prev]. rewrite Hlen. exact Hc.
  - apply (szst_keep_HD m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (szst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (szst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(* (proved without touching the section's hypotheses, so they take only [ds]) *)
Lemma SC_set_head : forall s h', SC s -> arr_len h' = hs -> SC (set_head s h').
Proof. intros s h' HC Hl. unfold SC, FillWin6uA.CSTL in HC |- *. dsred. tauto. Qed.
Lemma SC_set_prev : forall s pv', SC s -> arr_len pv' = ws -> SC (set_prev s pv').
Proof. intros s pv' HC Hl. unfold SC, FillWin6uA.CSTL in HC |- *. dsred. tauto. Qed.
Lemma SC_ins_h : forall s v, SC s -> SC (set_ins_h s v).
Proof. intros s v HC. unfold SC, FillWin6uA.CSTL in HC |- *. dsred. tauto. Qed.
Lemma SC_strstart : forall s v, SC s -> SC (set_strstart s v).
Proof. intros s v HC. unfold SC, FillWin6uA.CSTL in HC |- *. dsred. tauto. Qed.
Lemma SC_lookahead : forall s v, SC s -> SC (set_lookahead s v).
Proof. intros s v HC. unfold SC, FillWin6uA.CSTL in HC |- *. dsred. tauto. Qed.

End SD.
End FXG.
